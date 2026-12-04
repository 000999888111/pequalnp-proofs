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
namespace PEqualNP.Outside.V_meta_124893__k15_aux
open Bool renaming rec → AA, true → AB, false → AC, and_left_comm → BA, and_assoc → BC, and_self → BJ, toNat_true → BK, or_true → BV
open Nat renaming rec → AD, zero_lt_succ → AF, testBit_mod_two_pow → AM, testBit_div_two_pow → AN, succ_lt_succ → AU, testBit_shiftRight → BB, le_succ_of_le → BP, pow_mul → BQ, zero_or → BR, xor_assoc → BT, mul → BU, pred → BW, pow → BX
open List renaming rec → AE, toFinset_cons → AG, range → AH, eq_nil_of_length_eq_zero → AI, any_map → AP, any_eq_false → AQ, getD_cons_zero → AV, getD_cons_succ → AW, map_append → AY, append_of_mem → AZ, getElem?_eq_none → BD, mem_append_right → BE, mem_flatMap → BF, filter_cons → BG, perm_middle → BH, mem_singleton → BO, getElem?_map → BS
open Finset renaming insert_eq_of_mem → AJ, disjoint_empty_right → AK, union_subset_union_right → AL, mem_image_of_mem → AO, filter_insert → AR, singleton_injective → AS, mem_union → AT, empty_subset → AX, insert_erase → BL, notMem_empty → BM, insert_comm → BN
open Nat renaming beq_eq → BY, ble_eq → BZ
open Nat renaming lor → CA, land → CB, beq → CC, ble → CD, add → CE, succ → CF, shiftRight → CG
open Bool renaming false_eq_true → CH, or_eq_true → CI, and_eq_true → CJ, and_eq_true_iff → CK
open List renaming mem_map → CL, mem_cons → CM, mem_append → CN, mem_reverse → CO, any_append → CP, any_nil → CQ, all_cons → CR, all_append → CS, all_reverse → CT, length_append → CU, length_cons → CV, length_nil → CW
abbrev CX := Bool
abbrev CY := List
noncomputable section
open Nat (beq_eq ble_eq)
open Or (inl inr)
abbrev W:=CY
abbrev ac:=CX
abbrev ad:=Finset
lemma ae:(AC=AB)=False:=Bool.false_eq_true
lemma af(a b:CX):((a||b)=AB)=(a=AB\/b=AB):=Bool.or_eq_true a b
lemma ag{a b:CX}:((a&&b)=AB)↔(a=AB/\b=AB):=Bool.and_eq_true_iff
lemma ah(a b:CX):((a&&b)=AB)=(a=AB/\b=AB):=Bool.and_eq_true a b
lemma ai:(!AB)=AC:=rfl
lemma aj:(!AC)=AB:=rfl
lemma ak(b:CX):(AB&&b)=b:=Bool.true_and b
lemma al(b:CX):(AC&&b)=AC:=Bool.false_and b
lemma an(b:CX):(AB||b)=AB:=Bool.true_or b
lemma ao(b:CX):(AC||b)=b:=Bool.false_or b
lemma ap(b:CX):(b&&AB)=b:=Bool.and_true b
lemma aq{α:Type*}{l1 l2:CY α}{p:α->CX}:(l1++l2).any p=(l1.any p||l2.any p):=List.any_append
lemma ar(x y i:ℕ):(x&&&y).testBit i=(x.testBit i&&y.testBit i):=Nat.testBit_and x y i
lemma au(x y i:ℕ):(x|||y).testBit i=(x.testBit i||y.testBit i):=Nat.testBit_or x y i
lemma aw{x y:ℕ}(h:∀i,x.testBit i=y.testBit i):x=y:=Nat.eq_of_testBit_eq h
lemma ax(n i:ℕ):(2^n-1).testBit i=decide (i<n):=Nat.testBit_two_pow_sub_one n i
lemma ay(x y i:ℕ):(x^^^y).testBit i=xor (x.testBit i) (y.testBit i):=Nat.testBit_xor x y i
lemma az{α β:Type*}{f:α->β}{l:CY α}{b:β}:b∈l.map f↔∃a∈l,f a=b:=List.mem_map
lemma aF{α:Type*}[DecidableEq α]{s:CY α}{a:α}:a∈s.toFinset↔a∈s:=List.mem_toFinset
lemma aN{α:Type*}{a b:α}{l:CY α}:a∈b::l↔a=b\/a∈l:=List.mem_cons
lemma bc{α:Type*}{p:α->CX}:[].any p=AC:=rfl
lemma bd{α:Type*}(s t u:CY α):s++t++u=s++(t++u):=List.append_assoc s t u
lemma be{α:Type*}{a:α}{as:CY α}:(a::as).reverse=as.reverse++[a]:=List.reverse_cons
lemma bf{α:Type*}{a:α}{l:CY α}:(a::l).Nodup↔a∉l/\l.Nodup:=List.nodup_cons
lemma bg{α:Type*}{a:α}{as:CY α}:(a::as).length=as.length+1:=rfl
lemma bh{α:Type*}[DecidableEq α]{a b:α}{s:Finset α}:a∈insert b s↔a=b\/a∈s:=Finset.mem_insert
lemma bi{α:Type*}{s:Finset α}{p:α->Prop}[DecidablePred p]{a:α}:a∈s.filter p↔a∈s/\p a:=Finset.mem_filter
lemma bj{α:Type*}{a b:α}:a∈({b}:Finset α)↔a=b:=Finset.mem_singleton
lemma bk(a b c:ℕ):a|||b|||c=a|||(b|||c):=Nat.or_assoc a b c
lemma bl(a b:ℕ):a|||b=b|||a:=Nat.or_comm a b
lemma bn(a b c:ℕ):a&&&b&&&c=a&&&(b&&&c):=Nat.and_assoc a b c
lemma bo(a b:ℕ):a&&&b=b&&&a:=Nat.and_comm a b
lemma bp{α:Type*}{a:α}{s t:CY α}:a∈s++t↔a∈s\/a∈t:=List.mem_append
lemma bq(b:CX):(b||false)=b:=Bool.or_false b
lemma br(b:CX):(b&&AC)=AC:=Bool.and_false b
lemma bs{α β γ:Type*}{f:β->γ}{g:α->β}:(f∘g)=(fun x=>f (g x)):=rfl
lemma bt{α:Type*}{l:CY α}{p:α->CX}:(l.all p=AB)↔∀x∈l,p x=AB:=List.all_eq_true
lemma bu{α:Type*}[BEq α][LawfulBEq α]{a:α}{l:CY α}:l.contains a=AB↔a∈l:=List.contains_iff_mem
lemma bv{α:Type*}[DecidableEq α]{a:α}{s:Finset α}(h:a∉s):(insert a s).card=s.card+1:=Finset.card_insert_of_notMem h
lemma bw{α:Type*}[DecidableEq α](s:Finset α){t:Finset α}{a:α}(h:a∈t):a∈s∪t:=Finset.mem_union_right s h
lemma bx{α:Type*}[DecidableEq α]{s:Finset α}(t:Finset α){a:α}(h:a∈s):a∈s∪t:=Finset.mem_union_left t h
lemma bz{α:Type*}{l:CY α}{p:α->CX}:l.any p=AB↔∃x∈l,p x=AB:=List.any_eq_true
lemma bL{α β:Type*}{f:α->β}{a:α}{l:CY α}:(a::l).map f=f a::l.map f:=rfl
lemma bR{α:Type*}[DecidableEq α]{l:CY α}(h:l.Nodup):l.toFinset.card=l.length:=List.toFinset_card_of_nodup h
lemma ca{α:Type*}{p:α->CX}{l:CY α}{a:α}:a∈l.filter p↔a∈l/\p a=AB:=List.mem_filter
lemma cb{α β:Type*}(f:α->β){l:CY α}:(l.map f).length=l.length:=List.length_map f
lemma cc{α:Type*}{l:CY α}{n:ℕ}(h:n<l.length):l[n]∈l:=List.getElem_mem h
lemma cd{α:Type*}(a:α):({a}:Finset α).card=1:=Finset.card_singleton a
lemma ce{α:Type*}[DecidableEq α](a:α){s t:Finset α}(h:s⊆t):insert a s⊆insert a t:=Finset.insert_subset_insert a h
lemma cf{α:Type*}[DecidableEq α](s t:Finset α):(s∪t).card<=s.card+t.card:=Finset.card_union_le s t
lemma cg{α:Type*}[DecidableEq α](a:α)(s:Finset α):a∈insert a s:=Finset.mem_insert_self a s
lemma ch{α:Type*}{a:α}(y:α){l:CY α}(h:a∈l):a∈y::l:=List.mem_cons_of_mem y h
lemma ci{α:Type*}{a:α}{as bs:CY α}:(a::as)++bs=a::(as++bs):=rfl
lemma cj(b:CX):((!b)=AB)=(b=AC):=Bool.not_eq_true' b
lemma cl{m n k:ℕ}(h:m<k*n):m/k<n:=Nat.div_lt_of_lt_mul h
lemma cm(x:ℕ):x&&&x=x:=Nat.and_self x
lemma cn(n m:ℕ):n^(m+1)=n^m*n:=Nat.pow_succ n m
lemma co(n m:ℕ):n*m=m*n:=Nat.mul_comm n m
lemma cp(i:ℕ):(0:ℕ).testBit i=AC:=Nat.zero_testBit i
lemma cq{α:Type*}(l:CY α):[]++l=l:=rfl
lemma cr{α:Type*}[DecidableEq α]{s1 s2:Finset α}:s2⊆s1∪s2:=Finset.subset_union_right
lemma cs(x:ℕ):x|||0=x:=Nat.or_zero x
lemma ct{α:Type*}[DecidableEq α](a:α)(s:Finset α):(insert a s).card<=s.card+1:=Finset.card_insert_le a s
lemma cu{α:Type*}[DecidableEq α]{a b:α}{s:Finset α}:a∈s.erase b↔a≠b/\a∈s:=Finset.mem_erase
lemma cv{α:Type*}[DecidableEq α]{a b:α}{s:Finset α}(h:a∈s):a∈insert b s:=Finset.mem_insert_of_mem h
lemma cw{α:Type*}{l:CY α}{n:ℕ}{d:α}:l.getD n d=(l[n]?).getD d:=List.getD_eq_getElem?_getD
lemma cx{α:Type*}{l:CY α}{i:ℕ}(h:i<l.length):l[i]?=some l[i]:=List.getElem?_eq_getElem h
lemma cy{a b:ℕ}(h:¬a<b):b<=a:=Nat.le_of_not_lt h
lemma cz{α:Type*}[DecidableEq α]{s t:Finset α}:Disjoint s t↔∀{a},a∈s->a∉t:=Finset.disjoint_left
lemma da{a:ℕ}{l:CY ℕ}:(a::l).sum=a+l.sum:=List.sum_cons
lemma db{n:ℕ}:n<=1↔n=0\/n=1:=Nat.le_one_iff_eq_zero_or_eq_one
lemma dc{n m:ℕ}(h:n+1<m+1):n<m:=Nat.lt_of_succ_lt_succ h
lemma dd{α:Type*}(a:α):a∈({a}:Finset α):=Finset.mem_singleton_self a
lemma de{α:Type*}(s:Finset α):s⊆s:=Finset.Subset.refl s
lemma df{b:CX}:b=AC↔b≠AB:=Bool.eq_false_iff
open Nat (lor land xor beq ble sub add succ shiftRight)
open Bool (false_eq_true or_eq_true and_eq_true and_eq_true_iff)
open List (mem_map mem_cons mem_append mem_reverse any_append any_nil all_cons all_append all_reverse length_append length_cons length_nil)
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
section Live
variable {α:Type} [DecidableEq α] (bop:α->α->ad α) (uop:α->ad α) (goal:α)
def k7:ℕ->ℕ->ad α->Prop
 | 0,_,av=>goal ∈ av
 | k+1,nu,av=>k7 k nu av \/
   (∃ a ∈ av,∃ b ∈ av,a≠b/\∃ z ∈ bop a b,k7 k nu (insert z av)) \/
   (0 < nu/\∃ a ∈ av,∃ z ∈ uop a,k7 k (nu - 1) (insert z av))
def m8:ℕ->ℕ->ad α->ad α->Prop
 | 0,_,d,av=>av ⊆ d
 | u+1,un,d,av=>m8 u un d av \/
   (∃ a ∈ d,∃ b ∈ d,a≠b/\∃ z ∈ bop a b,m8 u un (insert z d) av) \/
   (0 < un/\∃ a ∈ d,∃ z ∈ uop a,m8 u (un - 1) (insert z d) av)
def He (isU:ac) (A:ad α) (z:α):Prop :=
 match isU with
 | false=>∃ a b,a≠b/\A={a,b}/\z ∈ bop a b
 | true=>∃ a,A={a}/\z ∈ uop a
def q8 (isU:ac) (s:ad α) (z:α) (s':ad α):Prop:=∃ A d:ad α,He bop uop isU A z/\z ∉ s/\s=A ∪ d/\s'=insert z d
def j0:ℕ->W α->ad α->Prop
 | _,[],s=>s={goal}
 | nu,z::zs,s=>∃ s',
   (q8 bop uop AC s z s'/\j0 nu zs s') \/
   (0 < nu/\q8 bop uop AB s z s'/\j0 (nu - 1) zs s')
variable {bop uop goal}
lemma C4 {k d nu2:ℕ} {av:ad α} (h:k7 bop uop goal k d av) (f:d<=nu2) :
  k7 bop uop goal k nu2 av:=by
 induction k generalizing d nu2 av with
 | zero=>exact h
 | succ k ih =>
  rcases h with e | ⟨a,ha,b,hb,g,z,hz,tail⟩ | ⟨hpos,a,ha,z,hz,tail⟩
  . exact inl (ih e f)
  . exact inr (inl ⟨a,ha,b,hb,g,z,hz,ih tail f⟩)
  . exact inr (inr ⟨by omega,a,ha,z,hz,ih tail (by omega)⟩)
lemma R9 {k n d nu2:ℕ} {av:ad α} (h:k7 bop uop goal k d av)
  (f:k<=n) (e:d<=nu2):k7 bop uop goal n nu2 av:=by
 have h1:k7 bop uop goal k nu2 av:=C4 h e
 induction f with
 | refl=>exact h1
 | step _ ih=>exact inl ih
lemma F3 {k nu:ℕ} {av1 av2:ad α} (h:k7 bop uop goal k nu av1) (d:av1 ⊆ av2) :
  k7 bop uop goal k nu av2:=by
 induction k generalizing nu av1 av2 with
 | zero=>exact d h
 | succ k ih =>
  rcases h with e | ⟨a,ha,b,hb,g,z,hz,tail⟩ | ⟨f,a,ha,z,hz,tail⟩
  . exact inl (ih e d)
  . exact inr (inl ⟨a,d ha,b,d hb,g,z,hz,ih tail (ce z d)⟩)
  . exact inr (inr ⟨f,a,d ha,z,hz,ih tail (ce z d)⟩)
lemma Z5 {u un:ℕ} {d av1 av2:ad α}
  (h:m8 bop uop u un d av1) (f:av2 ⊆ av1):m8 bop uop u un d av2:=by
 induction u generalizing un d with
 | zero=>exact f.trans h
 | succ u ih =>
  rcases h with e | ⟨a,ha,b,hb,i,z,hz,tail⟩ | ⟨g,a,ha,z,hz,tail⟩
  . exact inl (ih e)
  . exact inr (inl ⟨a,ha,b,hb,i,z,hz,ih tail⟩)
  . exact inr (inr ⟨g,a,ha,z,hz,ih tail⟩)
lemma Gc {u un m mn:ℕ} {d av:ad α}
  (hr:m8 bop uop u un d av) (hb:k7 bop uop goal m mn av) :
  k7 bop uop goal (u+m) (un+mn) d:=by
 induction u generalizing un d with
 | zero=>simpa using C4 (F3 hb hr) (Nat.le_add_left mn un)
 | succ u ih =>
  rw[Nat.succ_add];rcases hr with e | ⟨a,ha,b,hb',g,z,hz,tail⟩ | ⟨hpos,a,ha,z,hz,tail⟩
  . exact inl (ih e)
  . exact inr (inl ⟨a,ha,b,hb',g,z,hz,ih tail⟩)
  . have f:un - 1+mn=un+mn - 1:=by omega
    exact inr (inr ⟨by omega,a,ha,z,hz,f ▸ ih tail⟩)
lemma Fn {u un:ℕ} {d av:ad α} (h:m8 bop uop u un d av) :
 m8 bop uop (u+1) un d av:=inl h
lemma Fp {u un:ℕ} {d av:ad α} (h:m8 bop uop u un d av)
  {a b z:α} (ha:a ∈ av) (hb:b ∈ av) (i:a≠b) (hz:z ∈ bop a b) :
  m8 bop uop (u+1) un d (insert z av):=by
 induction u generalizing un d with
 | zero =>
  exact inr (inl ⟨a,h ha,b,h hb,i,z,hz,ce z h⟩)
 | succ u ih =>
  rcases h with e | ⟨x,hx,y,hy,g,w,hw,tail⟩ | ⟨f,x,hx,w,hw,tail⟩
  . exact inl (ih e)
  . exact inr (inl ⟨x,hx,y,hy,g,w,hw,ih tail⟩)
  . exact inr (inr ⟨f,x,hx,w,hw,ih tail⟩)
lemma Fq {u un:ℕ} {d av:ad α} (h:m8 bop uop u un d av)
  {a z:α} (ha:a ∈ av) (hz:z ∈ uop a) :
  m8 bop uop (u+1) (un+1) d (insert z av):=by
 induction u generalizing un d with
 | zero =>
  exact inr (inr ⟨AF un,a,h ha,z,hz,ce z h⟩)
 | succ u ih =>
  rcases h with e | ⟨x,hx,y,hy,f,w,hw,tail⟩ | ⟨hpos,x,hx,w,hw,tail⟩
  . exact inl (ih e)
  . exact inr (inl ⟨x,hx,y,hy,f,w,hw,ih tail⟩)
  . have g:(un - 1)+1=un:=by omega
    exact inr (inr ⟨AF un,x,hx,w,hw,by simpa[g] using ih tail⟩)
lemma Fk {u un:ℕ} {h s s':ad α} {z:α} {isU:ac}
  (hr:m8 bop uop u un h s) (hs:q8 bop uop isU s z s') :
  m8 bop uop (u+1) (un+isU.toNat) h s':=by
 rcases hs with ⟨A,f,g,_,d,rfl⟩;have e:f ⊆ s:=d ▸ cr
 cases isU with
 | false =>
  rcases g with ⟨a,b,i,rfl,hz⟩;have ha:a ∈ s:=d ▸ bx _ (by simp);have hb:b ∈ s:=d ▸ bx _ (by simp);simpa using Z5 (Fp hr ha hb i hz) (ce z e)
 | true =>
  rcases g with ⟨a,rfl,hz⟩;have ha:a ∈ s:=d ▸ bx _ (by simp);simpa using Z5 (Fq hr ha hz) (ce z e)
lemma Fl {d nu2:ℕ} {zs:W α} {s:ad α}
  (h:j0 bop uop goal d zs s) (g:d<=nu2) :
  j0 bop uop goal nu2 zs s:=by
 induction zs generalizing d nu2 s with
 | nil=>exact h
 | cons z zs ih =>
  rcases h with ⟨s',⟨f,e⟩ | ⟨hpos,f,e⟩⟩
  . exact ⟨s',inl ⟨f,ih e g⟩⟩
  . exact ⟨s',inr ⟨by omega,f,ih e (by omega)⟩⟩
lemma Ga {k nu:ℕ} {av:ad α} (h:k7 bop uop goal k nu av) :
  ∃ zs:W α,zs.length<=k/\∃ s ⊆ av,j0 bop uop goal nu zs s:=by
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
    . exact ⟨zs,BP e,t,sub,Fl i (by omega)⟩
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
lemma Ff {nu:ℕ} {zs:W α} {s:ad α} (h:j0 bop uop goal nu zs s) :
  k7 bop uop goal zs.length nu s:=by
 induction zs generalizing nu s with
 | nil=>change s={goal} at h;rw[h];exact dd goal
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,e,i,_,d,rfl⟩,g⟩ | ⟨j,⟨A,e,i,_,d,rfl⟩,g⟩⟩
  . have hb:=ih g;have f:insert z e ⊆ insert z s:=ce z (d ▸ cr);rcases i with ⟨a,b,k,rfl,hz⟩
    exact inr (inl ⟨a,d ▸ bx _ (by simp),
     b,d ▸ bx _ (by simp),k,z,hz,F3 hb f⟩)
  . have hb:=ih g;have f:insert z e ⊆ insert z s:=ce z (d ▸ cr);rcases i with ⟨a,rfl,hz⟩;exact inr (inr ⟨j,a,d ▸ bx _ (by simp),z,hz,F3 hb f⟩)
lemma o2 {nu:ℕ} {zs:W α} {s:ad α} (h:j0 bop uop goal nu zs s) :
  s.card<=zs.length+1:=by
 induction zs generalizing nu s with
 | nil=>change s={goal} at h;simp[h]
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,d,⟨a,b,_,rfl,_⟩,e,rfl,rfl⟩,g⟩ |
            ⟨_,⟨A,d,⟨a,rfl,_⟩,e,rfl,rfl⟩,g⟩⟩
  . have f:z ∉ d:=fun hm=>e (bw _ hm);have ht:=ih g;rw[bv f] at ht;have hu:=cf ({a,b}:ad α) d;have h1:=ct a {b};simp only[cd] at h1;simp only[bg];omega
  . have f:z ∉ d:=fun hm=>e (bw _ hm);have ht:=ih g;rw[bv f] at ht;have hu:=cf ({a}:ad α) d;simp only[cd,bg] at hu ⊢;omega
lemma Yq (D:α->Prop) (hd:D goal)
  (g:∀ a b,∀ z ∈ bop a b,D z->D a\/D b)
  (f:∀ a,∀ z ∈ uop a,D z->D a)
  {nu:ℕ} {zs:W α} {s:ad α} (h:j0 bop uop goal nu zs s):∃ w ∈ s,D w:=by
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
lemma Yr (D:α->Prop) (hd:D goal)
  (e:∀ a b,∀ z ∈ bop a b,D z->D a\/D b)
  {zs:W α} {s:ad α} (h:j0 bop uop goal 0 zs s):∃ w ∈ s,D w:=by
 induction zs generalizing s with
 | nil=>change s={goal} at h;exact ⟨goal,by simp[h],hd⟩
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,DM,⟨a,b,_,rfl,hz⟩,_,rfl,rfl⟩,f⟩ | ⟨d,_,_⟩⟩
  . obtain ⟨w,hw,hD⟩:=ih f;rcases bh.mp hw with rfl | hw
    . rcases e a b w hz hD with ha | hb
      . exact ⟨a,bx _ (by simp),ha⟩
      . exact ⟨b,bx _ (by simp),hb⟩
    . exact ⟨w,bw _ hw,hD⟩
  . exact absurd d (Nat.not_lt_zero 0)
lemma Ab (D:α->Prop) (hd:D goal)
  (i:∀ a b,∀ z ∈ bop a b,D z->D a\/D b)
  {nu:ℕ} {zs:W α} {s:ad α} (h:j0 bop uop goal nu zs s) (hc:s.card=zs.length+1) :
  ∃ w ∈ s,D w:=by
 induction zs generalizing nu s with
 | nil=>change s={goal} at h;exact ⟨goal,by simp[h],hd⟩
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,d,⟨a,b,_,rfl,hz⟩,e,rfl,rfl⟩,g⟩ |
            ⟨_,⟨A,d,⟨a,rfl,_⟩,e,rfl,rfl⟩,g⟩⟩
  . have f:z ∉ d:=fun hm=>e (bw _ hm);have ht:=o2 g;rw[bv f] at ht;have hu:=cf ({a,b}:ad α) d;have h1:=ct a {b};simp only[cd] at h1
    have hcard':(insert z d).card=zs.length+1:=by
     rw[bv f];simp only[bg] at hc;omega
    obtain ⟨w,hw,hD⟩:=ih g hcard';rcases bh.mp hw with rfl | hw
    . rcases i a b w hz hD with ha | hb
      . exact ⟨a,bx _ (by simp),ha⟩
      . exact ⟨b,bx _ (by simp),hb⟩
    . exact ⟨w,bw _ hw,hD⟩
  . have f:z ∉ d:=fun hm=>e (bw _ hm);have ht:=o2 g;rw[bv f] at ht;have hu:=cf ({a}:ad α) d;simp only[cd,bg] at hu hc;omega
end Live
section Por
variable (bop:ℕ->ℕ->ad ℕ) (uop:ℕ->ad ℕ) (goal:ℕ)
def J1 (isU:ac) (ls:ℕ) (s:ad ℕ) (z:ℕ) (s':ad ℕ):Prop:=∃ A d:ad ℕ,He bop uop isU A z/\(ls=0\/ls ∈ A\/ls < z)/\z ∉ s/\s=A ∪ d/\s'=insert z d
def n3:ℕ->ℕ->W ℕ->ad ℕ->Prop
 | _,_,[],s=>s={goal}
 | nu,ls,z::zs,s=>∃ s',
   (J1 bop uop AC ls s z s'/\n3 nu z zs s') \/
   (0 < nu/\J1 bop uop AB ls s z s'/\n3 (nu - 1) z zs s')
variable {bop uop goal}
lemma n7 {nu ls:ℕ} {zs:W ℕ} {s:ad ℕ} (h:n3 bop uop goal nu ls zs s) :
  j0 bop uop goal nu zs s:=by
 induction zs generalizing nu ls s with
 | nil=>exact h
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,d,f,_,hz,hs,hs'⟩,e⟩ | ⟨g,⟨A,d,f,_,hz,hs,hs'⟩,e⟩⟩
  . exact ⟨s',inl ⟨⟨A,d,f,hz,hs,hs'⟩,ih e⟩⟩
  . exact ⟨s',inr ⟨g,⟨A,d,f,hz,hs,hs'⟩,ih e⟩⟩
lemma Yw {nu ls:ℕ} {zs:W ℕ} {s:ad ℕ}
  (h:n3 bop uop goal nu ls zs s) (hc:s.card=zs.length+1) :
  n3 bop uop goal 0 ls zs s:=by
 induction zs generalizing nu ls s with
 | nil=>exact h
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,d,i,j,e,hs,rfl⟩,g⟩ | ⟨_,⟨A,d,i,_,e,hs,rfl⟩,g⟩⟩
  . have f:z ∉ d:=fun hm=>e (hs ▸ bw _ hm);have ht:=o2 (n7 g);rw[bv f] at ht;rcases i with ⟨a,b,k,rfl,hz⟩;have hu:=cf ({a,b}:ad ℕ) d;have h1:=ct a {b};simp only[cd] at h1
    have hcard':(insert z d).card=zs.length+1:=by
     rw[bv f];rw[hs] at hc;simp only[bg] at hc;omega
    exact ⟨insert z d,inl ⟨⟨{a,b},d,⟨a,b,k,rfl,hz⟩,j,e,hs,rfl⟩,ih g hcard'⟩⟩
  . have f:z ∉ d:=fun hm=>e (hs ▸ bw _ hm);have ht:=o2 (n7 g);rw[bv f] at ht;rcases i with ⟨a,rfl,_⟩;have hu:=cf ({a}:ad ℕ) d;rw[hs] at hc;simp only[cd,bg] at hu hc;omega
lemma Zx {k j:ac} {s0 s1 g5:ad ℕ} {z1 z2:ℕ}
  (h1:q8 bop uop k s0 z1 s1) (h2:q8 bop uop j s1 z2 g5)
  (v:¬ J1 bop uop j z1 s1 z2 g5) :
  (∃ s' ⊆ s0,q8 bop uop k s' z1 g5) \/
  (z2 < z1/\∃ sm,q8 bop uop j s0 z2 sm/\q8 bop uop k sm z1 g5):=by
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
def G1:W ℕ->W ℕ->Prop
 | [],[]=>False
 | a::xs,b::ys=>a < b\/(a=b/\G1 xs ys)
 | _,_=>False
lemma Yv (d:W ℕ) {xs ys:W ℕ} (h:G1 xs ys) :
  G1 (d++xs) (d++ys):=by
 induction d with
 | nil=>exact h
 | cons a d ih=>exact inr ⟨rfl,ih⟩
lemma aK:∀ (t:ℕ) (P:W ℕ->Prop),
  (∃ xs,xs.length=t/\P xs) ->
  ∃ xs,xs.length=t/\P xs/\∀ ys,ys.length=t->P ys->¬ G1 ys xs:=by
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
def r8 (bop:ℕ->ℕ->ad ℕ) (uop:ℕ->ad ℕ):ℕ->W ℕ->ad ℕ->ad ℕ->Prop
 | un,[],s0,s=>un=0/\s=s0
 | un,z::zs,s0,s=>∃ sm,
   (q8 bop uop AC s0 z sm/\r8 bop uop un zs sm s) \/
   (0 < un/\q8 bop uop AB s0 z sm/\r8 bop uop (un - 1) zs sm s)
lemma Zh {u1 u2:ℕ} {p q:W ℕ} {s0 s1 g5:ad ℕ}
  (h1:r8 bop uop u1 p s0 s1) (h2:r8 bop uop u2 q s1 g5) :
  r8 bop uop (u1+u2) (p++q) s0 g5:=by
 induction p generalizing u1 s0 with
 | nil=>rcases h1 with ⟨rfl,rfl⟩;simpa using h2
 | cons z p ih =>
  rcases h1 with ⟨sm,⟨hs,d⟩ | ⟨hpos,hs,d⟩⟩
  . exact ⟨sm,inl ⟨hs,ih d⟩⟩
  . have e:(u1 - 1)+u2=(u1+u2) - 1:=by omega
    exact ⟨sm,inr ⟨by omega,hs,e ▸ ih d⟩⟩
lemma Zy {un:ℕ} {isU:ac} {p:W ℕ} {s0 s1 g5:ad ℕ} {z:ℕ}
  (h1:r8 bop uop un p s0 s1) (h2:q8 bop uop isU s1 z g5) :
  r8 bop uop (un+isU.toNat) (p++[z]) s0 g5:=by
 apply Zh h1
 cases isU with
 | false=>exact ⟨g5,inl ⟨h2,rfl,rfl⟩⟩
 | true=>exact ⟨g5,inr ⟨Nat.zero_lt_one,h2,rfl,rfl⟩⟩
lemma Yi {u1 u2:ℕ} {p q:W ℕ} {s0 s1:ad ℕ}
  (h1:r8 bop uop u1 p s0 s1) (h2:j0 bop uop goal u2 q s1) :
  j0 bop uop goal (u1+u2) (p++q) s0:=by
 induction p generalizing u1 s0 with
 | nil=>rcases h1 with ⟨rfl,rfl⟩;simpa using h2
 | cons z p ih =>
  rcases h1 with ⟨sm,⟨hs,d⟩ | ⟨hpos,hs,d⟩⟩
  . exact ⟨sm,inl ⟨hs,ih d⟩⟩
  . have e:(u1 - 1)+u2=(u1+u2) - 1:=by omega
    exact ⟨sm,inr ⟨by omega,hs,e ▸ ih d⟩⟩
lemma Ys {un:ℕ} {p:W ℕ} {e s0 s:ad ℕ}
  (j:s0 ⊆ e) (h:r8 bop uop un p s0 s) :
  m8 bop uop p.length un e s:=by
 have go:∀ (p:W ℕ) (u un0 un1:ℕ) (s1 g5:ad ℕ),
   m8 bop uop u un0 e s1->r8 bop uop un1 p s1 g5 ->
   m8 bop uop (u+p.length) (un0+un1) e g5:=by
  intro p;induction p with
  | nil =>
   intro u un0 un1 s1 g5 hr f;rcases f with ⟨rfl,rfl⟩;simpa using hr
  | cons z p ih =>
   intro u un0 un1 s1 g5 hr f;rcases f with ⟨sm,⟨i,g⟩ | ⟨hpos,i,g⟩⟩
   . have hr':=Fk hr i;have d:=ih (u+1) un0 un1 sm g5 (by simpa using hr') g;simpa[bg,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using d
   . have hr':=Fk hr i;have d:=ih (u+1) (un0+1) (un1 - 1) sm g5 (by simpa using hr') g;have k:(un0+1)+(un1 - 1)=un0+un1:=by omega
     rw[k] at d;simpa[bg,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using d
 simpa using go p 0 0 un s0 s j h
lemma Yl:∀ (L:W ℕ) (un:ℕ) (z1:ℕ) (f s:ad ℕ),
  r8 bop uop un (L++[z1]) f s ->
  ∃ (g:ac) (d:ℕ) (e:ad ℕ),
   d+g.toNat=un/\r8 bop uop d L f e/\q8 bop uop g e z1 s:=by
 intro L;induction L with
 | nil =>
  intro un z1 f s hr;simp only[cq] at hr;rcases hr with ⟨sm,⟨hs1,rfl,rfl⟩ | ⟨m,hs1,h0,rfl⟩⟩
  . exact ⟨AC,0,f,rfl,⟨rfl,rfl⟩,hs1⟩
  . exact ⟨AB,0,f,by simp only[BK];omega,⟨rfl,rfl⟩,hs1⟩
 | cons u us ihp =>
  intro un z1 f s hr;rcases hr with ⟨sm,⟨l,h⟩ | ⟨m,l,h⟩⟩
  . obtain ⟨g,d,e,j,i,k⟩:=ihp un z1 sm s h;exact ⟨g,d,e,j,⟨sm,inl ⟨l,i⟩⟩,k⟩
  . obtain ⟨g,d,e,j,i,k⟩:=ihp (un - 1) z1 sm s h;exact ⟨g,d+1,e,by omega,⟨sm,inr ⟨AF _,l,by simpa using i⟩⟩,k⟩
lemma Zf {m t:ℕ} {ze s0:ad ℕ} {g:W ℕ} (hs0:s0 ⊆ ze)
  (z0:∀ zs,zs.length < t->∀ s ⊆ ze,¬ j0 bop uop goal m zs s)
  (z:∀ ys,ys.length=t->(∃ s' ⊆ ze,j0 bop uop goal m ys s')->¬ G1 ys g) :
  ∀ (k:W ℕ) (l:W ℕ) (h f:ℕ) (s:ad ℕ),
   h+f<=m ->
   l++k=g ->
   g.length=t ->
   r8 bop uop h l s0 s ->
   j0 bop uop goal f k s ->
   n3 bop uop goal f (l.getLastD 0) k s:=by
 intro k;induction k with
 | nil=>intro l h f s _ _ _ _ zl;exact zl
 | cons z2 k ih =>
  intro l h f s hsum j v x zl
  have mk_step:∀ (n:ac) (i:ℕ) (d:ad ℕ),
    n.toNat+i<=f ->
    q8 bop uop n s z2 d ->
    j0 bop uop goal i k d ->
    J1 bop uop n (l.getLastD 0) s z2 d /\
    n3 bop uop goal i z2 k d:=by
   intro n i d hnu2 p e
   have zn:J1 bop uop n (l.getLastD 0) s z2 d:=by
    cases zj:l.reverse with
    | nil =>
     have hp:l=[]:=List.reverse_eq_nil_iff.mp zj;subst hp;rcases p with ⟨A,zt,zz,hz,hs,hs'⟩;exact ⟨A,zt,zz,inl rfl,hz,hs,hs'⟩
    | cons z1 prev_rev =>
     have hp:l=prev_rev.reverse++[z1]:=by
      have:=congrArg List.reverse zj;simpa using this
     have zq:l.getLastD 0=z1:=by rw[hp];simp
     rw[zq];by_contra zx
     obtain ⟨q,zf,zg,hu_eq,u,zu⟩ :=
      Yl prev_rev.reverse h z1 s0 s (hp ▸ x)
     rcases Zx zu p zx with ⟨s',hs'sub,o⟩ | ⟨x1,sm,zc,zb⟩
     . have zm:m8 bop uop prev_rev.reverse.length zf ze s' :=
        Z5 (Ys hs0 u) hs'sub
       have w:j0 bop uop goal (q.toNat+i) (z1::k) s':=by
        cases q with
        | false=>exact ⟨d,inl ⟨o,by simpa using e⟩⟩
        | true=>exact ⟨d,inr ⟨by simp only[BK];omega,o,by simpa using e⟩⟩
       have zr:k7 bop uop goal (1+k.length) (q.toNat+i) s':=by
        simpa[Nat.add_comm] using Ff w
       have zi:k7 bop uop goal (prev_rev.reverse.length+(1+k.length)) m ze :=
        C4 (Gc zm zr) (by omega)
       obtain ⟨zs',hzs'_le,s_w,zv,zk⟩:=Ga zi
       have zp:zs'.length < t:=by
        rw[<- j,hp] at v;simp only[CU,bg,CW] at v;omega
       exact z0 zs' zp s_w zv zk
     . let ys:=prev_rev.reverse++(z2::z1::k)
       have y:j0 bop uop goal (n.toNat+(q.toNat+i)) (z2::z1::k) zg:=by
        have h1:j0 bop uop goal (q.toNat+i) (z1::k) sm:=by
         cases q with
         | false=>exact ⟨d,inl ⟨zb,by simpa using e⟩⟩
         | true=>exact ⟨d,inr ⟨by simp only[BK];omega,zb,by simpa using e⟩⟩
        cases n with
        | false=>exact ⟨sm,inl ⟨zc,by simpa using h1⟩⟩
        | true=>exact ⟨sm,inr ⟨by simp only[BK];omega,zc,by simpa using h1⟩⟩
       have zh:j0 bop uop goal m ys s0 :=
        Fl (Yi u y) (by omega)
       have zd:ys.length=t:=by
        rw[<- j,hp] at v;simp only[ys,CU,bg,CW] at v ⊢;omega
       have zy:G1 ys g:=by
        have x2:g=prev_rev.reverse++(z1::z2::k):=by rw[<- j,hp];simp
        rw[x2];exact Yv prev_rev.reverse (inl x1)
       exact z ys zd ⟨s0,hs0,zh⟩ zy
   have hreach':r8 bop uop (h+n.toNat) (l++[z2]) s0 d:=Zy x p;have heq':(l++[z2])++k=g:=by simpa[bd] using j
   have hlast':(l++[z2]).getLastD 0=z2:=by simp
   have r:=ih (l++[z2]) (h+n.toNat) i d (by omega) heq' v hreach' e;rw[hlast'] at r;exact ⟨zn,r⟩
  rcases zl with ⟨d,⟨p,e⟩ | ⟨zw,p,e⟩⟩
  . obtain ⟨zo,za⟩:=mk_step AC f d (by simp) p e;exact ⟨d,inl ⟨zo,za⟩⟩
  . obtain ⟨zo,za⟩:=mk_step AB (f - 1) d (by simp;omega) p e;exact ⟨d,inr ⟨zw,zo,za⟩⟩
lemma aB {k nu:ℕ} {g:ad ℕ} (h:k7 bop uop goal k nu g) :
  ∃ zs:W ℕ,zs.length<=k/\∃ s ⊆ g,n3 bop uop goal nu 0 zs s:=by
 classical
 obtain ⟨m,q,s0,hs0,l⟩:=Ga h
 have j:∃ t:ℕ,∃ zs:W ℕ,zs.length=t/\∃ s ⊆ g,j0 bop uop goal nu zs s :=
  ⟨m.length,m,rfl,s0,hs0,l⟩
 let t:=Nat.find j;have o:t<=k:=le_trans (Nat.find_min' j ⟨m,rfl,s0,hs0,l⟩) q;have i:∃ zs:W ℕ,zs.length=t/\∃ s ⊆ g,j0 bop uop goal nu zs s:=Nat.find_spec j
 have e:∀ zs,zs.length < t->∀ s ⊆ g,¬ j0 bop uop goal nu zs s:=by
  intro zs r s hs n;exact Nat.find_min j r ⟨zs,rfl,s,hs,n⟩
 obtain ⟨zs,d,⟨s,hs,n⟩,f⟩ :=
  aK t (fun xs=>∃ s ⊆ g,j0 bop uop goal nu xs s) i
 refine ⟨zs,d ▸ o,s,hs,?_⟩;have p:=Zf hs e f zs [] 0 nu s (by omega) rfl d ⟨rfl,rfl⟩ n;simpa using p
end Por
section Lists
lemma cA {β:Type} (L:W β) (f:β->ac) (c:ℕ)
  (h1:(L.take c).all f=AB) (h2:(L.drop c).all f=AB):L.all f=AB:=by
 rw[<- List.take_append_drop c L,CS,h1,h2];rfl
lemma cK {β:Type} (L:W β) (f:β->ac) (s c:ℕ)
  (h1:((L.drop s).take c).all f=AB) (h2:(L.drop (s+c)).all f=AB) :
  (L.drop s).all f=AB:=by
 have h2':((L.drop s).drop c).all f=AB:=by rwa [List.drop_drop]
 rw[<- List.take_append_drop c (L.drop s),CS,h1,h2'];rfl
lemma Yf {β:Type} {L:W β} {f:β->ac} {c:ℕ}
  (h1:(L.take c).all f=AB) (h2:(L.drop c).all f=AB):L.all f=AB :=
 cA L f c h1 h2
lemma q7 {β:Type} {L:W β} {f:β->ac} {s c:ℕ}
  (h1:((L.drop s).take c).all f=AB) (h2:(L.drop (s+c)).all f=AB) :
  (L.drop s).all f=AB :=
 cK L f s c h1 h2
lemma a4 {α:Type} {P:α->Prop}:∀ x ∈ ([]:W α),P x:=fun _ h=>nomatch h
lemma cC {α:Type} {P:α->Prop} {a:α} {l:W α} (ha:P a) (hl:∀ x ∈ l,P x) :
 ∀ x ∈ a::l,P x:=fun _ h=>(aN.mp h).elim (fun e=>e ▸ ha) (hl _)
lemma Q4 {α:Type} {f:α->ℕ} {goal:ℕ} {ws:W α}
  (hn:(ws.map f).Nodup) (hs:(ws.map f).toFinset={goal}) :
  ∃ a,ws=[a]/\f a=goal:=by
 have hc:=bR hn;rw[hs] at hc
 cases ws with
 | nil=>simp at hc
 | cons w ws =>
  cases ws with
  | nil=>exact ⟨w,rfl,by simpa using hs⟩
  | cons=>simp at hc
lemma Gy {α:Type} {a b:α} {ws:W α} (ha:a ∈ ws) (hb:b ∈ ws) (e:a≠b) :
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
lemma i3 (a b:ℕ):CB a b=a&&&b:=rfl
lemma i8 (a b:ℕ):CA a b=a|||b:=rfl
lemma r9 (a b:ℕ):xor a b=a^^^b:=rfl
lemma g4 {α:Type} (f t:α) (c:ac) :
  (AA (motive:=fun _=>α) f t c)=if c=AB then t else f:=by
 cases c<;>rfl
def c6 (x l:ℕ):ℕ:=(x>>>(5*l))&&&31
lemma S4 (x l:ℕ):c6 x l=(x/32^l) % 32:=by
 unfold c6;have e:(31:ℕ)=2^5 - 1:=by decide
 have d:(32:ℕ)^l=2^(5*l):=by
  have:(32:ℕ)=2^5:=by decide
  rw[this,<- BQ]
 rw[Nat.shiftRight_eq_div_pow,e,Nat.and_two_pow_sub_one_eq_mod,d]
lemma p0 (x:ℕ):c6 x 0=x % 32:=by rw[S4];simp
lemma o9 (x l:ℕ):c6 x (l+1)=c6 (x/32) l:=by
 rw[S4,S4,Nat.div_div_eq_div_mul,cn,co]
lemma u7 (x y l:ℕ):c6 (x&&&y) l=c6 x l&&&c6 y l:=by
 unfold c6;apply aw;intro r;simp only[ar,BB]
 cases x.testBit (5*l+r)<;>cases y.testBit (5*l+r)<;>cases (31:ℕ).testBit r<;>rfl
lemma p3 (x y l:ℕ):c6 (x|||y) l=c6 x l|||c6 y l:=by
 unfold c6;apply aw;intro r;simp only[ar,au,BB]
 cases x.testBit (5*l+r)<;>cases y.testBit (5*l+r)<;>cases (31:ℕ).testBit r<;>rfl
lemma Z8:∀ (L x y:ℕ),x < 32^L->y < 32^L ->
  (∀ l < L,c6 x l+c6 y l < 32) ->
  x+y < 32^L/\∀ l < L,c6 (x+y) l=c6 x l+c6 y l:=by
 intro L;induction L with
 | zero =>
  intro x y hx hy _;have j:x=0:=by simp at hx;omega
  have i:y=0:=by simp at hy;omega
  subst j i;exact ⟨by decide,fun l hl=>by omega⟩
 | succ L ih =>
  intro x y hx hy d;have hx':x/32 < 32^L:=cl (by simpa[cn,co] using hx);have hy':y/32 < 32^L:=cl (by simpa[cn,co] using hy);have h0:x % 32+y % 32 < 32:=by simpa[p0] using d 0 (AF L)
  have e:∀ l < L,c6 (x/32) l+c6 (y/32) l < 32:=fun l hl=>by
   simpa[o9] using d (l+1) (AU hl)
  obtain ⟨hlt',f⟩:=ih (x/32) (y/32) hx' hy' e;have h:(x+y)/32=x/32+y/32:=by omega
  have g:(x+y) % 32=x % 32+y % 32:=by omega
  refine ⟨?_,fun l hl=>?_⟩
  . have:32^(L+1)=32*32^L:=by rw[cn,co]
    omega
  . cases l with
    | zero=>rw[p0,p0,p0,g]
    | succ l=>rw[o9,o9,o9,h];exact f l (dc hl)
lemma l9:∀ (L x y:ℕ),x < 32^L->y < 32^L ->
  (∀ l < L,c6 y l<=c6 x l) ->
  x - y < 32^L/\∀ l < L,c6 (x - y) l=c6 x l - c6 y l:=by
 intro L;induction L with
 | zero =>
  intro x y hx hy _;have m:x=0:=by simp at hx;omega
  have j:y=0:=by simp at hy;omega
  subst m j;exact ⟨by decide,fun l hl=>by omega⟩
 | succ L ih =>
  intro x y hx hy g;have hx':x/32 < 32^L:=cl (by simpa[cn,co] using hx);have hy':y/32 < 32^L:=cl (by simpa[cn,co] using hy);have h0:y % 32<=x % 32:=by simpa[p0] using g 0 (AF L)
  have d:∀ l < L,c6 (y/32) l<=c6 (x/32) l:=fun l hl=>by
   simpa[o9] using g (l+1) (AU hl)
  obtain ⟨hlt',e⟩:=ih (x/32) (y/32) hx' hy' d
  have hge_div:y/32<=x/32:=by
   by_contra n;have o:x/32 < y/32:=Nat.lt_of_not_le n
   have:∀ (k a b:ℕ),a < 32^k->b < 32^k->(∀ l < k,c6 b l<=c6 a l)->b<=a:=by
    intro k;induction k with
    | zero=>intro a b ha hb _;simp at ha hb;omega
    | succ k ihk =>
     intro a b ha hb h;have ha':a/32 < 32^k:=cl (by simpa[cn,co] using ha);have hb':b/32 < 32^k:=cl (by simpa[cn,co] using hb);have hhd:b % 32<=a % 32:=by simpa[p0] using h 0 (AF k)
     have htl:=ihk (a/32) (b/32) ha' hb' (fun l hl=>by simpa[o9] using h (l+1) (AU hl))
     omega
   exact absurd (this L (x/32) (y/32) hx' hy' d) (Nat.not_le_of_gt o)
  have i:(x - y)/32=x/32 - y/32:=by omega
  have f:(x - y) % 32=x % 32 - y % 32:=by omega
  refine ⟨lt_of_le_of_lt (Nat.sub_le x y) hx,fun l hl=>?_⟩
  cases l with
  | zero=>rw[p0,p0,p0,f]
  | succ l=>rw[o9,o9,o9,i];exact e l (dc hl)
def f9:ℕ->ℕ
 | 0=>0
 | L+1=>16+32*f9 L
def k9 (K:ℕ):W (ℕ×ℕ)->ℕ
 | []=>0
 | (_,lb)::DM=>(16+K - lb)+32*k9 K DM
lemma u5:∀ (L x:ℕ),x < 32^L ->
  (x&&&f9 L=f9 L<->∀ l < L,16<=c6 x l):=by
 intro L;induction L with
 | zero =>
  intro x hx;have g:x=0:=by simp at hx;omega
  subst g;simp[f9]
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
  rw[e];unfold f9;have hm:(16+32*f9 L) % 32=16:=by omega
  have hd:(16+32*f9 L)/32=f9 L:=by omega
  rw[hm,hd,ih (x/32) hx'];have f:∀ v < 32,(v&&&16=16<->16<=v):=by decide
  rw[f (x % 32) (Nat.mod_lt x (by decide))];constructor
  . rintro ⟨h0,i⟩ l hl
    cases l with
    | zero=>rw[p0];exact h0
    | succ l=>rw[o9];exact i l (dc hl)
  . intro h;exact ⟨by simpa[p0] using h 0 (AF L),
     fun l hl=>by simpa[o9] using h (l+1) (AU hl)⟩
lemma Q6 (K:ℕ) (d:W (ℕ×ℕ))
  (hK:K<=14) (h:∀ p ∈ d,1<=p.2/\p.2<=1+K) :
  k9 K d < 32^d.length /\
  ∀ l < d.length,c6 (k9 K d) l=16+K - (d.getD l (0,0)).2:=by
 induction d with
 | nil=>exact ⟨by simp[k9],fun l hl=>by simp at hl⟩
 | cons p e ih =>
  have hp:=h p (by simp);obtain ⟨hlt,f⟩:=ih (fun q hq=>h q (ch _ hq));have hval:16+K - p.2 < 32:=by omega
  unfold k9;refine ⟨?_,fun l hl=>?_⟩
  . simp only[bg,cn,co];omega
  . cases l with
    | zero=>rw[p0];simp only[AV];omega
    | succ l =>
     rw[o9];have g:((16+K - p.2)+32*k9 K e)/32=k9 K e:=by omega
     rw[g];simpa[AW] using f l (dc hl)
lemma u4 {x y L:ℕ} (hx:x < 32^L):x&&&y < 32^L :=
 lt_of_le_of_lt Nat.and_le_left hx
lemma Bd {u v:ℕ} (hu:u<=1) (hv:v<=1):(u|||v)<=1/\((u|||v)=1->u=1\/v=1):=by
 rcases (by omega:u=0\/u=1) with rfl | rfl<;>rcases (by omega:v=0\/v=1) with rfl | rfl<;>decide
lemma S8 {u v:ℕ} (hu:u<=1) (hv:v<=1):(u&&&v)<=1/\((u&&&v)=1->u=1/\v=1):=by
 rcases (by omega:u=0\/u=1) with rfl | rfl<;>rcases (by omega:v=0\/v=1) with rfl | rfl<;>decide
lemma aS {x y:ℕ} (hx:x<=1) (hy:y<=1) :
  (x=0/\y=0->(x&&&y)=0/\x+y=0) /\
  (x=1\/y=1->x+y=(x&&&y)+1):=by
 rcases (by omega:x=0\/x=1) with rfl | rfl<;>rcases (by omega:y=0\/y=1) with rfl | rfl<;>decide
lemma Zo {aa ab ba bb:ℕ} (h1:aa<=1) (h2:ab<=1) (h3:ba<=1) (h4:bb<=1) :
  ((aa|||ab)&&&(ba|||bb))<=((aa|||ba)|||(ab&&&bb)):=by
 rcases (by omega:aa=0\/aa=1) with rfl | rfl<;>rcases (by omega:ab=0\/ab=1) with rfl | rfl <;>
 rcases (by omega:ba=0\/ba=1) with rfl | rfl<;>rcases (by omega:bb=0\/bb=1) with rfl | rfl<;>decide
lemma aA {aa ab ba bb:ℕ} (h1:aa<=1) (h2:ab<=1) (h3:ba<=1) (h4:bb<=1) :
  ((aa|||ab)&&&(ba|||bb))<=((aa&&&ba)|||(ab|||bb)):=by
 rcases (by omega:aa=0\/aa=1) with rfl | rfl<;>rcases (by omega:ab=0\/ab=1) with rfl | rfl <;>
 rcases (by omega:ba=0\/ba=1) with rfl | rfl<;>rcases (by omega:bb=0\/bb=1) with rfl | rfl<;>decide
lemma aT {u v x y:ℕ} (h1:u<=1) (h2:v<=1) (h3:x<=1) (h4:y<=1) :
  ((u|||x)|||(v&&&y))<=1:=by
 rcases (by omega:u=0\/u=1) with rfl | rfl<;>rcases (by omega:v=0\/v=1) with rfl | rfl <;>
 rcases (by omega:x=0\/x=1) with rfl | rfl<;>rcases (by omega:y=0\/y=1) with rfl | rfl<;>decide
lemma aY {u v x y:ℕ} (h1:u<=1) (h2:v<=1) (h3:x<=1) (h4:y<=1) :
  ((u&&&x)|||(v|||y))<=1:=by
 rcases (by omega:u=0\/u=1) with rfl | rfl<;>rcases (by omega:v=0\/v=1) with rfl | rfl <;>
 rcases (by omega:x=0\/x=1) with rfl | rfl<;>rcases (by omega:y=0\/y=1) with rfl | rfl<;>decide
lemma t4 {x y L:ℕ} (hx:x < 32^L) (hy:y < 32^L):x|||y < 32^L:=by
 have d:(32:ℕ)^L=2^(5*L):=by
  have:(32:ℕ)=2^5:=by decide
  rw[this,<- BQ]
 rw[d] at hx hy ⊢;exact Nat.or_lt_two_pow hx hy
def n4:ℕ->ℕ
 | 0=>0
 | n+1=>1+32*n4 n
lemma Ai (L:ℕ):n4 L < 32^L:=by
 induction L with
 | zero=>decide
 | succ L ih =>
  unfold n4;rw[cn,co];omega
lemma I5 (L l:ℕ) (hl:l < L):c6 (n4 L) l=1:=by
 induction L generalizing l with
 | zero=>omega
 | succ L ih =>
  unfold n4
  cases l with
  | zero=>rw[p0];omega
  | succ l =>
   rw[o9];have d:(1+32*n4 L)/32=n4 L:=by omega
   rw[d];exact ih l (dc hl)
lemma Yk (L:ℕ):f9 L=16*n4 L:=by
 induction L with
 | zero=>rfl
 | succ L ih =>
  unfold f9 n4;rw[ih];omega
lemma Zs (L:ℕ):CG (f9 L) 4=n4 L:=by
 change (f9 L)>>>4=n4 L;rw[Nat.shiftRight_eq_div_pow,Yk];have d:(2:ℕ)^4=16:=by decide
 rw[d,Nat.mul_div_cancel_left _ (by decide)]
lemma J7 (x y l:ℕ):c6 (x^^^y) l=c6 x l^^^c6 y l:=by
 unfold c6;apply aw;intro r;simp only[ar,ay,BB]
 cases x.testBit (5*l+r)<;>cases y.testBit (5*l+r)<;>cases (31:ℕ).testBit r<;>rfl
lemma Gl {x y L:ℕ} (hx:x < 32^L) (hy:y < 32^L):x^^^y < 32^L:=by
 have d:32^L=2^(5*L):=by
  have:(32:ℕ)=2^5:=by decide
  rw[this,<- BQ]
 rw[d] at hx hy ⊢;exact Nat.xor_lt_two_pow hx hy
lemma Fv:∀ (L x y:ℕ),x < 32^L->y < 32^L ->
  (∀ l < L,c6 x l=c6 y l)->x=y:=by
 intro L;induction L with
 | zero =>
  intro x y hx hy _;simp at hx hy;omega
 | succ L ih =>
  intro x y hx hy d;have hx':x/32 < 32^L:=cl (by simpa[cn,co] using hx);have hy':y/32 < 32^L:=cl (by simpa[cn,co] using hy);have h0:x % 32=y % 32:=by simpa[p0] using d 0 (AF L)
  have hdiv:x/32=y/32:=ih (x/32) (y/32) hx' hy' (fun l hl=>by
   simpa[o9] using d (l+1) (AU hl))
  omega
lemma aZ {aa ab ba bb:ℕ} (h1:aa<=1) (h2:ab<=1) (h3:ba<=1) (h4:bb<=1)
  (ha:¬(aa=1/\ab=1)) (hb:¬(ba=1/\bb=1)) :
  let d:=(aa&&&(1^^^(ba|||bb)))|||(ba&&&(1^^^(aa|||ab)))
  d<=1/\d+((aa|||ab)&&&(ba|||bb))=(aa|||ba)|||(ab&&&bb):=by
 rcases db.mp h1 with rfl | rfl <;>
 rcases db.mp h2 with rfl | rfl <;>
 rcases db.mp h3 with rfl | rfl <;>
 rcases db.mp h4 with rfl | rfl <;>
 first | exact False.elim (ha ⟨rfl,rfl⟩) | exact False.elim (hb ⟨rfl,rfl⟩) | decide
lemma bI {aa ab ba bb:ℕ} (h1:aa<=1) (h2:ab<=1) (h3:ba<=1) (h4:bb<=1)
  (ha:¬(aa=1/\ab=1)) (hb:¬(ba=1/\bb=1)) :
  let d:=(ab&&&(1^^^(ba|||bb)))|||(bb&&&(1^^^(aa|||ab)))
  d<=1/\d+((aa|||ab)&&&(ba|||bb))=(aa&&&ba)|||(ab|||bb):=by
 rcases db.mp h1 with rfl | rfl <;>
 rcases db.mp h2 with rfl | rfl <;>
 rcases db.mp h3 with rfl | rfl <;>
 rcases db.mp h4 with rfl | rfl <;>
 first | exact False.elim (ha ⟨rfl,rfl⟩) | exact False.elim (hb ⟨rfl,rfl⟩) | decide
lemma Al (a b:ℕ):a<=a|||b:=by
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
lemma Ah (a b:ℕ):a&&&b<=a:=by
 have h:a=(a&&&b)|||a:=by
  apply aw;intro r;simp only[au,ar]
  cases a.testBit r<;>cases b.testBit r<;>rfl
 conv_rhs=>rw[h]
 exact Al (a&&&b) a
lemma Fw (a b:ℕ):a&&&b<=b:=by
 rw[bo];exact Ah b a
end BitPacked
section MaskOps
def e8 (M a b:ℕ):ad ℕ:=({a&&&b,a|||b}:ad ℕ).filter (fun z=>z≠0/\z≠M)
def g3 (M a:ℕ):ad ℕ:=({M^^^a}:ad ℕ).filter (fun z=>z≠0/\z≠M)
def j8 (M:ℕ) (av:ad ℕ) (x:ℕ):Prop:=x=0\/x=M\/x ∈ av
lemma Gv (M a b:ℕ):e8 M a b=e8 M b a:=by
 simp[e8,bo,bl,Finset.pair_comm]
lemma r7 (M a b:ℕ):(a&&&b)&&&M=(a&&&M)&&&(b&&&M):=by
 apply aw;intro r;simp only[ar]
 cases a.testBit r<;>cases b.testBit r<;>cases M.testBit r<;>rfl
lemma t7 (M a b:ℕ):(a|||b)&&&M=(a&&&M)|||(b&&&M):=by
 apply aw;intro r;simp only[ar,au]
 cases a.testBit r<;>cases b.testBit r<;>cases M.testBit r<;>rfl
lemma J2 {M M':ℕ} (d:M'&&&M=M') (a:ℕ):(M^^^a)&&&M'=M'^^^(a&&&M'):=by
 apply aw;intro r;have hm:=congrArg (fun n=>n.testBit r) d;simp only[ar,ay] at hm ⊢;revert hm;cases M'.testBit r<;>cases M.testBit r<;>cases a.testBit r<;>simp
lemma z8 {M x:ℕ} (h:x&&&M=x):x|||M=M:=by
 apply aw;intro r;have hm:=congrArg (fun n=>n.testBit r) h;simp only[ar,au] at hm ⊢;revert hm;cases x.testBit r<;>cases M.testBit r<;>simp
lemma Fr {M M':ℕ} (av:ad ℕ) {a b z:ℕ}
  (ha:j8 M' av (a&&&M')) (hb:j8 M' av (b&&&M'))
  (hz:z ∈ e8 M a b) :
  j8 M' av (z&&&M') \/
  (∃ a' ∈ av,∃ b' ∈ av,a'≠b'/\(z&&&M') ∈ e8 M' a' b'):=by
 simp only[e8,bi,bh,bj] at hz
 by_cases h0:z&&&M'=0
 . exact inl (inl h0)
 . by_cases h1:z&&&M'=M'
   . exact inl (inr (inl h1))
   . rcases hz.1 with rfl | rfl
     . rw[r7] at h0 h1 ⊢;rcases ha with ha0 | ha1 | e
       . simp[ha0] at h0
       . left;rw[ha1,bo,r7];simpa[cm] using hb
       . rcases hb with hb0 | hb1 | d
         . simp[hb0] at h0
         . left;rw[hb1,bn,cm];exact inr (inr e)
         . by_cases he:a&&&M'=b&&&M'
           . left;rw[he,cm];exact inr (inr d)
           . exact inr ⟨a&&&M',e,b&&&M',d,he,
              bi.mpr ⟨by simp,h0,h1⟩⟩
     . rw[t7] at h0 h1 ⊢;rcases ha with ha0 | ha1 | e
       . left;rw[ha0,BR];exact hb
       . rw[ha1,bl,z8 (by rw[bn,cm])] at h1;exact absurd rfl h1
       . rcases hb with hb0 | hb1 | d
         . left;rw[hb0,cs];exact inr (inr e)
         . rw[hb1,z8 (by rw[bn,cm])] at h1;exact absurd rfl h1
         . by_cases he:a&&&M'=b&&&M'
           . left;rw[he,Nat.or_self];exact inr (inr d)
           . exact inr ⟨a&&&M',e,b&&&M',d,he,
              bi.mpr ⟨by simp,h0,h1⟩⟩
lemma Fs {M M':ℕ} (d:M'&&&M=M') (av:ad ℕ) {a z:ℕ}
  (ha:j8 M' av (a&&&M')) (hz:z ∈ g3 M a) :
  j8 M' av (z&&&M')\/(∃ a' ∈ av,(z&&&M') ∈ g3 M' a'):=by
 simp only[g3,bi,bj] at hz;rcases hz with ⟨rfl,_⟩;rw[J2 d];rcases ha with ha0 | ha1 | e
 . left;right;left;simp[ha0]
 . left;left;simp[ha1]
 . by_cases h0:M'^^^(a&&&M')=0
   . exact inl (inl h0)
   . by_cases h1:M'^^^(a&&&M')=M'
     . exact inl (inr (inl h1))
     . exact inr ⟨a&&&M',e,bi.mpr ⟨dd _,h0,h1⟩⟩
def g2 (M' w:ℕ):ac:=decide (w&&&M'=0\/w&&&M'=M')
lemma u6 (M' w:ℕ):g2 M' w=AB<->(w&&&M'=0\/w&&&M'=M'):=by
 unfold g2;simp
lemma Fd {M M' f:ℕ} (z2:M'&&&M=M')
  (zd:f&&&M'≠0) (zc:f&&&M'≠M') :
  ∀ (zs:W ℕ) (nu:ℕ) (s:ad ℕ) (av:ad ℕ),
   j0 (e8 M) (g3 M) f nu zs s ->
   (∀ w ∈ s,j8 M' av (w&&&M')) ->
   ∃ m,m+(s.filter (fun w=>g2 M' w=AB)).card<=zs.length /\
    k7 (e8 M') (g3 M') (f&&&M') m nu av:=by
 intro zs;induction zs with
 | nil =>
  intro nu s av z0 n;change s={f} at z0;subst z0
  have zf:g2 M' f=AC:=by
   cases h:g2 M' f
   . rfl
   . rcases (u6 M' f).mp h with h0 | h1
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
    have e:∀ w ∈ d,j8 M' av (w&&&M'):=fun w hw =>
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
     intro j l;rw[u6] at j l ⊢;simp only[e8,bi,bh,bj] at hz;rcases hz.1 with rfl | rfl
     . rw[r7];rcases j with h1 | h1<;>rcases l with h2 | h2<;>simp[h1,h2]
     . rw[t7];rcases j with h1 | h1<;>rcases l with h2 | h2<;>simp[h1,h2]
    by_cases t:g2 M' a=AB\/g2 M' b=AB\/g2 M' z=AB
    . have i:j8 M' av (z&&&M'):=by
       rcases t with j | l | y
       . rcases (u6 M' a).mp j with h0 | h1
         . simp only[e8,bi,bh,bj] at hz;rcases hz.1 with rfl | rfl
           . rw[r7,h0];left;simp
           . rw[t7,h0,BR];exact p
         . simp only[e8,bi,bh,bj] at hz;rcases hz.1 with rfl | rfl
           . rw[r7,h1,bo,bn,cm];exact p
           . rw[t7,h1,bl,z8 (by rw[bn,cm])];right;left;rfl
       . rcases (u6 M' b).mp l with h0 | h1
         . simp only[e8,bi,bh,bj] at hz;rcases hz.1 with rfl | rfl
           . rw[r7,h0];left;simp
           . rw[t7,h0,cs];exact k
         . simp only[e8,bi,bh,bj] at hz;rcases hz.1 with rfl | rfl
           . rw[r7,h1,bn,cm];exact k
           . rw[t7,h1,z8 (by rw[bn,cm])];right;left;rfl
       . rcases (u6 M' z).mp y with h0 | h1
         . exact inl h0
         . exact inr (inl h1)
      have hinv':∀ w ∈ insert z d,j8 M' av (w&&&M'):=fun w hw =>
       (bh.mp hw).elim (fun he=>he ▸ i) (e w)
      obtain ⟨m',hm',hb'⟩:=ih nu (insert z d) av u hinv';refine ⟨m',?_,hb'⟩;simp only[bg]
      cases j:g2 M' a<;>cases l:g2 M' b
      . simp only[j,l,ae,↓reduceIte] at g hcard_s';omega
      . simp only[j,l,ae,↓reduceIte] at g hcard_s';omega
      . simp only[j,l,ae,↓reduceIte] at g hcard_s';omega
      . have y:=r j l;simp only[j,l,y,↓reduceIte] at g hcard_s';omega
    . push Not at t
      obtain ⟨j,l,y⟩:=t;have hfa':g2 M' a=AC:=df.mpr j;have hfb':g2 M' b=AC:=df.mpr l;have hfz':g2 M' z=AC:=df.mpr y;simp only[hfa',hfb',hfz',ae,↓reduceIte,Nat.add_zero] at g hcard_s';rcases Fr av k p hz with i | ⟨a',ha',b',hb',hab',hz'⟩
      . have hinv':∀ w ∈ insert z d,j8 M' av (w&&&M'):=fun w hw =>
         (bh.mp hw).elim (fun he=>he ▸ i) (e w)
        obtain ⟨m',hm',hbm'⟩:=ih nu (insert z d) av u hinv';exact ⟨m',by simp only[bg];omega,hbm'⟩
      . have hinv':∀ w ∈ insert z d,j8 M' (insert (z&&&M') av) (w&&&M'):=by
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
    have e:∀ w ∈ d,j8 M' av (w&&&M'):=fun w hw =>
     n w (hs ▸ bw _ hw)
    have q:a ∈ s:=hs ▸ bx _ (by simp);have k:=n a q;have zb:z=M^^^a:=(bj.mp (bi.mp hz).1)
    have o:g2 M' z=g2 M' a:=by
     rw[zb,Bool.eq_iff_iff,u6,u6,J2 z2];constructor
     . rintro (h0 | h1)
       . right;have:=congrArg (M'^^^·) h0;simpa[<- BT] using this
       . left;have:=congrArg (M'^^^·) h1;simpa[<- BT] using this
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
    . have i:j8 M' av (z&&&M'):=by
       rcases (u6 M' z).mp (o ▸ j) with h0 | h1
       . exact inl h0
       . exact inr (inl h1)
      have hinv':∀ w ∈ insert z d,j8 M' av (w&&&M'):=fun w hw =>
       (bh.mp hw).elim (fun he=>he ▸ i) (e w)
      obtain ⟨m',hm',hb'⟩:=ih (nu - 1) (insert z d) av u hinv';exact ⟨m',by simp only[bg];omega,C4 hb' (by omega)⟩
    . rcases Fs z2 av k hz with i | ⟨a',ha',hz'⟩
      . have hinv':∀ w ∈ insert z d,j8 M' av (w&&&M'):=fun w hw =>
         (bh.mp hw).elim (fun he=>he ▸ i) (e w)
        obtain ⟨m',hm',hb'⟩:=ih (nu - 1) (insert z d) av u hinv';exact ⟨m',by simp only[bg];omega,C4 hb' (by omega)⟩
      . have hinv':∀ w ∈ insert z d,j8 M' (insert (z&&&M') av) (w&&&M'):=by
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
def w9:W ac->ℕ
 | []=>0
 | b::l=>b.toNat+2*w9 l
lemma Aw (l:W ac) (i:ℕ):(w9 l).testBit i=l.getD i AC:=by
 induction l generalizing i with
 | nil=>simp[w9]
 | cons b l ih =>
  cases i with
  | zero=>simp only[w9,Nat.testBit_zero,AV];cases b<;>simp
  | succ i =>
   rw[Nat.testBit_add_one,AW,<- ih i];congr 1;simp only[w9];cases b
   . simp
   . simp;omega
lemma T5 (w p:ℕ):CC (CB w (BX 2 p)) 0=!w.testBit p:=by
 change (w&&&2^p==0)=!w.testBit p;cases hb:w.testBit p
 . simp only[aj,beq_iff_eq];apply aw;intro k;rw[Nat.testBit_and,Nat.testBit_two_pow];by_cases hk:p=k
   . subst hk;simp[hb]
   . simp[hk]
 . simp only[ai,beq_eq_false_iff_ne];intro h0;have:=congrArg (·.testBit p) h0;rw[Nat.testBit_and,Nat.testBit_two_pow] at this;simp[hb] at this
def r4 (d:W (ℕ×ℕ)) (w:ℕ):ℕ:=AE (motive:=fun _=>ℕ) 0 (fun pq _ ih=>AA (motive:=fun _=>ℕ) (CE 1 (BU 2 ih)) (BU 2 ih) (CC (CB w (BX 2 pq.1)) 0)) d
def r3 (d:W (ℕ×ℕ)) (w:ℕ):ℕ:=AE (motive:=fun _=>ℕ) 0 (fun pq _ ih=>AA (motive:=fun _=>ℕ) (CE 1 (BU 2 ih)) (BU 2 ih) (CC (CB w (BX 2 pq.2)) 0)) d
lemma eO (d:W (ℕ×ℕ)) (w:ℕ):r4 d w=w9 (d.map fun pq=>w.testBit pq.1):=by
 induction d with
 | nil=>rfl
 | cons pq tl ih =>
  change AA (motive:=fun _=>ℕ) (CE 1 (BU 2 (r4 tl w))) (BU 2 (r4 tl w)) (CC (CB w (BX 2 pq.1)) 0)=_;rw[T5,ih,bL,w9];cases w.testBit pq.1<;>simp
lemma eN (d:W (ℕ×ℕ)) (w:ℕ):r3 d w=w9 (d.map fun pq=>w.testBit pq.2):=by
 induction d with
 | nil=>rfl
 | cons pq tl ih =>
  change AA (motive:=fun _=>ℕ) (CE 1 (BU 2 (r3 tl w))) (BU 2 (r3 tl w)) (CC (CB w (BX 2 pq.2)) 0)=_;rw[T5,ih,bL,w9];cases w.testBit pq.2<;>simp
lemma Gj {α:Type} (l:W α) (f:α->ac) (r:ℕ) :
  (l.map f).getD r AC=if h:r < l.length then f l[r] else AC:=by
 simp only[cw,BS];by_cases h:r < l.length<;>simp[h]
lemma t6 (d:W (ℕ×ℕ)) (w r:ℕ) :
  (r4 d w).testBit r=if h:r < d.length then w.testBit d[r].1 else AC:=by
 rw[eO,Aw,Gj]
lemma t5 (d:W (ℕ×ℕ)) (w r:ℕ) :
  (r3 d w).testBit r=if h:r < d.length then w.testBit d[r].2 else AC:=by
 rw[eN,Aw,Gj]
lemma cR (d:W (ℕ×ℕ)) (a b:ℕ):r4 d (a&&&b)=r4 d a&&&r4 d b:=by
 apply aw;intro r;rw[ar,t6,t6,t6];split_ifs<;>simp
lemma dF (d:W (ℕ×ℕ)) (a b:ℕ):r4 d (a|||b)=r4 d a|||r4 d b:=by
 apply aw;intro r;rw[au,t6,t6,t6];split_ifs<;>simp
lemma cP (d:W (ℕ×ℕ)) (a b:ℕ):r3 d (a&&&b)=r3 d a&&&r3 d b:=by
 apply aw;intro r;rw[ar,t5,t5,t5];split_ifs<;>simp
lemma cX (d:W (ℕ×ℕ)) (a b:ℕ):r3 d (a|||b)=r3 d a|||r3 d b:=by
 apply aw;intro r;rw[au,t5,t5,t5];split_ifs<;>simp
lemma cS {M:ℕ} {d:W (ℕ×ℕ)} (hM:∀ pq ∈ d,M.testBit pq.1=AB) (a:ℕ) :
  r4 d (M^^^a)=(2^d.length - 1)^^^r4 d a:=by
 apply aw;intro r;rw[ay,ax,t6,t6]
 by_cases hr:r < d.length
 . simp[hr,hM _ (cc hr)]
 . simp[hr]
lemma cQ {M:ℕ} {d:W (ℕ×ℕ)} (hM:∀ pq ∈ d,M.testBit pq.2=AB) (a:ℕ) :
  r3 d (M^^^a)=(2^d.length - 1)^^^r3 d a:=by
 apply aw;intro r;rw[ay,ax,t5,t5]
 by_cases hr:r < d.length
 . simp[hr,hM _ (cc hr)]
 . simp[hr]
def J9 (M d:ℕ) (cells:W ℕ):W (ℕ×ℕ):=(cells.filter fun b=>M.testBit b&&d.testBit b).flatMap fun p=>(cells.filter fun b=>M.testBit b&&!d.testBit b).map fun q=>(p,q)
def Az (pq:ℕ×ℕ):ac:=CC (pq.1/6) (pq.2/6)||CC (pq.1 % 6) (pq.2 % 6)
def u0 (M d:ℕ) (cells:W ℕ):W (ℕ×ℕ) :=
 let pos:=cells.filter fun b=>M.testBit b&&d.testBit b
 let neg:=cells.filter fun b=>M.testBit b&&!d.testBit b
 (pos.flatMap fun p=>(neg.filter fun q=>Az (p,q)).map fun q=>(p,q)) ++
 (pos.flatMap fun p=>(neg.filter fun q=>!Az (p,q)).map fun q=>(p,q))
lemma Ag (M d:ℕ) (cells:W ℕ) (pq:ℕ×ℕ) :
  pq ∈ u0 M d cells<->pq ∈ J9 M d cells:=by
 simp only[u0,J9,bp,BF,az,ca];constructor
 . rintro (⟨p,hp,q,⟨hq,_⟩,rfl⟩ | ⟨p,hp,q,⟨hq,_⟩,rfl⟩)
   . exact ⟨p,hp,q,hq,rfl⟩
   . exact ⟨p,hp,q,hq,rfl⟩
 . rintro ⟨p,hp,q,hq,rfl⟩
   cases ha:Az (p,q)
   . right;exact ⟨p,hp,q,⟨hq,by simp[ha]⟩,rfl⟩
   . left;exact ⟨p,hp,q,⟨hq,ha⟩,rfl⟩
lemma Ar (M d:ℕ) (cells:W ℕ) :
  ∀ pq ∈ u0 M d cells,
   M.testBit pq.1=AB/\d.testBit pq.1=AB /\
   M.testBit pq.2=AB/\d.testBit pq.2=AC:=by
 intro pq e;rw[Ag] at e;simp only[J9,BF,az,ca,ah,cj] at e;rcases e with ⟨p,⟨_,i,g⟩,q,⟨_,h,f⟩,rfl⟩;exact ⟨i,g,h,f⟩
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
inductive n6 where
 | nil:n6
 | cons:J->ℕ->n6->n6
inductive e6 where
 | nil:e6
 | cons:J->ℕ->ℕ->e6->e6
inductive d7 where
 | nil:d7
 | cons:J->ac->ℕ->d7->d7
section FastEval
def i0 (n:ℕ) (f:ℕ->ac):ac:=f n
def P6 {α:Type} (n:ℕ) (f:ℕ->α):α:=f n
lemma f3 (n:ℕ) (f:ℕ->ac):i0 n f=f n:=rfl
lemma Bn {α:Type} (n:ℕ) (f:ℕ->α):P6 n f=f n:=rfl
lemma e9 (x y:ac):AA y AB x=(x||y):=by cases x<;>rfl
lemma A8 (x y:ac):(if x=AB then AB else y)=(x||y):=by cases x<;>rfl
lemma g0 {c t:ac} (h:AA AC t c=AB) :
 c=AB/\t=AB:=by cases c<;>simp_all
lemma g1 {c t:ac} (hc:c=AB) (ht:t=AB) :
 AA AC t c=AB:=by rw[hc];exact ht
def i4 (ls a b s:ℕ):ac:=AA (AA (AA (AA AB AC (CD s ls)) AB (CC b ls)) AB (CC a ls)) AB (CC ls 0)
def B1 (ls a s:ℕ):ac:=AA (AA (AA AB AC (CD s ls)) AB (CC a ls)) AB (CC ls 0)
lemma cT (ls a b s:ℕ) (h:ls=0\/ls=a\/ls=b\/ls < s):i4 ls a b s=AB:=by
 unfold i4;simp only[g4];rcases h with rfl | h | h | hlt
 . simp
 . subst h;simp[BY]
 . subst h;simp[BY]
 . have hble:CD s ls=AC:=by
    cases hb:CD s ls
    . rfl
    . have:=ble_eq.mp hb;omega
   split_ifs<;>simp_all
lemma cF (ls a s:ℕ) (h:ls=0\/ls=a\/ls < s):B1 ls a s=AB:=by
 unfold B1;simp only[g4];rcases h with rfl | h | hlt
 . simp
 . subst h;simp[BY]
 . have hble:CD s ls=AC:=by
    cases hb:CD s ls
    . rfl
    . have:=ble_eq.mp hb;omega
   split_ifs<;>simp_all
lemma o4 (ls a b s:ℕ):i4 ls a b s=AB<->ls=0\/a=ls\/b=ls\/ls < s:=by
 unfold i4;simp only[g4]
 by_cases h0:CC ls 0=AB
 . simp[beq_eq.mp h0]
 . simp only[h0,ae,↓reduceIte];have h0':ls≠0:=fun he=>h0 (beq_eq.mpr he)
   by_cases ha:CC a ls=AB
   . simp[beq_eq.mp ha]
   . simp only[ha,ae,↓reduceIte];have ha':a≠ls:=fun he=>ha (beq_eq.mpr he)
     by_cases hb:CC b ls=AB
     . simp[beq_eq.mp hb]
     . simp only[hb,ae,↓reduceIte];have hb':b≠ls:=fun he=>hb (beq_eq.mpr he)
       cases d:CD s ls
       . have e:ls < s:=by
          by_contra hge;have:CD s ls=AB:=ble_eq.mpr (by omega);rw[this] at d;cases d
         simp[h0',ha',hb',e]
       . have hle:s<=ls:=ble_eq.mp d;simp[h0',ha',hb',show ¬ ls < s by omega]
def e7 (d:ac) (w:J):ℕ:=AA (motive:=fun _=>ℕ) w.s0 w.s1 d
def d4 (d:ac) (ws:W J):ℕ:=AE (motive:=fun _=>ℕ) 0 (fun w _ ih=>CA (e7 d w) ih) ws
lemma A5 (d:ac):d4 d []=0:=rfl
lemma n8 (d:ac) (w:J) (ws:W J):d4 d (w::ws)=(e7 d w)|||d4 d ws:=rfl
lemma z9 (d:ac) (l1 l2:W J):d4 d (l1++l2)=d4 d l1|||d4 d l2:=by
 induction l1 with
 | nil=>simp[A5]
 | cons x xs ih=>simp[n8,ih,bk]
lemma Ao (d:ac) (l:W J):d4 d l.reverse=d4 d l:=by
 induction l with
 | nil=>rfl
 | cons x xs ih=>rw[be,z9,ih,n8,n8,A5,cs,bl]
lemma m0 (d:ac) (ws:W J) (r:ℕ) :
  (d4 d ws).testBit r=ws.any (fun w=>(e7 d w).testBit r):=by
 induction ws with
 | nil=>simp[A5]
 | cons w ws ih=>simp[n8,ih]
def a9 (ws:W J):ℕ:=AE (motive:=fun _=>ℕ) 0 (fun w _ ih=>CA w.s0 ih) ws
def c0 (ws:W J):ℕ:=AE (motive:=fun _=>ℕ) 0 (fun w _ ih=>CA w.s1 ih) ws
def G3 (d:ac):W J->W ℕ
 | []=>[]
 | _::tl =>
  let e:=G3 d tl
  match tl,e with
  | [],_=>[0]
  | w2::_,g5::_=>CA (e7 d w2) g5::e
  | _,[]=>[0]
lemma bN (d:ac):∀ ws:W J,
  G3 d ws=match ws with | []=>[] | _::tl=>d4 d tl::G3 d tl:=by
 intro ws;induction ws with
 | nil=>rfl
 | cons _ tl ih =>
  cases tl with
  | nil=>rfl
  | cons w2 tl2 =>
   conv_lhs=>unfold G3
   simp only[ih];rfl
lemma m4 (ws:W J):a9 ws=d4 AC ws:=by
 induction ws with
 | nil=>rfl
 | cons w ws ih=>change CA w.s0 (a9 ws)=CA w.s0 (d4 AC ws);rw[ih]
lemma j6 (ws:W J):c0 ws=d4 AB ws:=by
 induction ws with
 | nil=>rfl
 | cons w ws ih=>change CA w.s1 (c0 ws)=CA w.s1 (d4 AB ws);rw[ih]
def r0:W J->n6
 | []=>.nil
 | w::tl=>.cons w (a9 tl) (r0 tl)
def f4:W J->e6
 | []=>.nil
 | w::tl=>.cons w (c0 tl) (a9 tl) (f4 tl)
def G0 (l:n6):W J:=n6.rec (motive:=fun _=>W J) [] (fun w _ _ ih=>w::ih) l
def l7 (l:e6):W J:=e6.rec (motive:=fun _=>W J) [] (fun w _ _ _ ih=>w::ih) l
lemma Af (ws:W J):G0 (r0 ws)=ws:=by
 induction ws with
 | nil=>rfl
 | cons w tl ih=>change w::G0 (r0 tl)=w::tl;rw[ih]
lemma j3 (ws:W J):l7 (f4 ws)=ws:=by
 induction ws with
 | nil=>rfl
 | cons w tl ih=>change w::l7 (f4 tl)=w::tl;rw[ih]
def Bm (ws:W J) (k:ℕ->e6->ac):ac:=AE (motive:=fun _=>(ℕ->ℕ->e6->ac)->ac) (fun k=>k 0 0 .nil) (fun w _ ih k=>ih fun d e tl=>let g:=CA w.s0 d;let f:=CA w.s1 e;k g f (.cons w e d tl)) ws (fun d _ l2=>k d l2)
lemma T0 (ws:W J) (k:ℕ->e6->ac) :
  Bm ws k=k (a9 ws) (f4 ws):=by
 have go:∀ (l:W J) (k2:ℕ->ℕ->e6->ac),
   AE (motive:=fun _=>(ℕ->ℕ->e6->ac)->ac)
    (fun k=>k 0 0 .nil)
    (fun w _ ih k =>
     ih fun d e tl =>
      let g:=CA w.s0 d;
      let f:=CA w.s1 e;
       k g f (.cons w e d tl))
    l k2=k2 (a9 l) (c0 l) (f4 l):=by
  intro l;induction l with
  | nil=>intro _;rfl
  | cons w tl ih =>
   intro k2;rw[ih];rfl
 exact go ws (fun d _ l2=>k d l2)
def f5 (ck:J->ac):W J->d7
 | []=>.nil
 | w::tl=>.cons w (ck w) (c0 tl) (f5 ck tl)
def k8 (l:d7):W J:=d7.rec (motive:=fun _=>W J) [] (fun w _ _ _ ih=>w::ih) l
lemma m5 (ck:J->ac) (ws:W J):k8 (f5 ck ws)=ws:=by
 induction ws with
 | nil=>rfl
 | cons w tl ih=>change w::k8 (f5 ck tl)=w::tl;rw[ih]
def Bj (pz h:ℕ) (ws:W J) (k:ℕ->d7->ac):ac:=AE (motive:=fun _=>(ℕ->ℕ->d7->ac)->ac) (fun k=>k 0 0 .nil) (fun w _ ih k=>ih fun e d tl=>let g:=CA w.s0 e;let f:=CA w.s1 d;AA (k g f (.cons w AC d tl)) (k g f (.cons w AB d tl)) (CC (CB (sub pz w.c) h) h)) ws (fun e _ i=>k e i)
lemma S5 (pz d:ℕ) (ws:W J) (k:ℕ->d7->ac) :
  Bj pz d ws k=k (a9 ws) (f5 (fun w=>CC (CB (sub pz w.c) d) d) ws):=by
 have go:∀ (l:W J) (k2:ℕ->ℕ->d7->ac),
   AE (motive:=fun _=>(ℕ->ℕ->d7->ac)->ac)
    (fun k=>k 0 0 .nil)
    (fun w _ ih k =>
     ih fun f e tl =>
      let h:=CA w.s0 f;
      let g:=CA w.s1 e;
       AA
        (k h g (.cons w AC e tl))
        (k h g (.cons w AB e tl))
        (CC (CB (sub pz w.c) d) d))
    l k2=k2 (a9 l) (c0 l) (f5 (fun w=>CC (CB (sub pz w.c) d) d) l):=by
  intro l;induction l with
  | nil=>intro _;rfl
  | cons w tl ih =>
   intro k2;rw[ih];simp only[f5]
   cases CC (CB (sub pz w.c) d) d<;>rfl
 exact go ws (fun f _ i=>k f i)
def Ay (ws:W J) (k:ℕ->d7->ac):ac:=AE (motive:=fun _=>(ℕ->ℕ->d7->ac)->ac) (fun k=>k 0 0 .nil) (fun w _ ih k=>ih fun d e tl=>k (CA w.s0 d) (CA w.s1 e) (.cons w AC e tl)) ws (fun d _ f=>k d f)
lemma Gm (ws:W J) (k:ℕ->d7->ac) :
  Ay ws k=k (a9 ws) (f5 (fun _=>AC) ws):=by
 have go:∀ (l:W J) (k2:ℕ->ℕ->d7->ac),
   AE (motive:=fun _=>(ℕ->ℕ->d7->ac)->ac)
    (fun k=>k 0 0 .nil)
    (fun w _ ih k=>ih fun d e tl=>k (CA w.s0 d) (CA w.s1 e) (.cons w AC e tl))
    l k2=k2 (a9 l) (c0 l) (f5 (fun _=>AC) l):=by
  intro l;induction l with
  | nil=>intro _;rfl
  | cons w tl ih=>intro k2;rw[ih];rfl
 exact go ws (fun d _ f=>k d f)
def T4 (ws:W J) (k:ℕ->n6->ac):ac :=
 AE (motive:=fun _=>(ℕ->n6->ac)->ac)
  (fun k=>k 0 .nil)
  (fun w _ ih k=>ih fun d tl=>let ns:=CA w.s0 d;k ns (.cons w d tl))
  ws k
lemma S9 (ws:W J):∀ k,T4 ws k=k (a9 ws) (r0 ws):=by
 induction ws with
 | nil=>intro _;rfl
 | cons w tl ih=>intro k;change T4 tl _=_;rw[ih];rfl
def f7:W J->ℕ
 | []=>0
 | w::tl=>w.s1|||f7 tl
def e4:W J->ℕ
 | []=>0
 | w::tl=>(w.s1&&&f7 tl)|||e4 tl
lemma J6 (l1 l2:W J):f7 (l1++l2)=f7 l1|||f7 l2:=by
 induction l1 with
 | nil=>simp[f7]
 | cons w tl ih=>simp[f7,ih,bk]
lemma S1 (l1 l2:W J):e4 (l1++l2)=(f7 l1&&&f7 l2)|||e4 l1|||e4 l2:=by
 induction l1 with
 | nil=>simp[f7,e4]
 | cons w tl ih =>
  simp only[ci,e4,f7,J6,ih];apply aw;intro r;simp only[au,ar]
  cases w.s1.testBit r<;>cases (f7 tl).testBit r<;>cases (f7 l2).testBit r<;>cases (e4 tl).testBit r<;>cases (e4 l2).testBit r<;>rfl
lemma R6 (l:W J):f7 l.reverse=f7 l:=by
 induction l with
 | nil=>rfl
 | cons w tl ih=>rw[be,J6,ih];simp[f7,bl]
lemma At (l:W J):e4 l.reverse=e4 l:=by
 induction l with
 | nil=>rfl
 | cons w tl ih =>
  rw[be,S1,R6,ih];simp only[f7,e4,cs,Nat.and_zero];rw[bo,bl]
lemma Au (ws:W J) (r:ℕ) :
  (f7 ws).testBit r=ws.any (fun w=>w.s1.testBit r):=by
 induction ws with
 | nil=>simp[f7]
 | cons w tl ih=>simp[f7,ih]
lemma I6 (ws:W J) (r:ℕ) :
  (e4 ws).testBit r=AC ->
   ∀ w1 ∈ ws,∀ w2 ∈ ws,w1.s1.testBit r=AB->w2.s1.testBit r=AB->w1=w2:=by
 induction ws with
 | nil=>intro _ _ h;cases h
 | cons w tl ih =>
  intro h w1 e w2 d h1 h2;simp only[e4,au,ar,Bool.or_eq_false_iff,Bool.and_eq_false_iff] at h;rcases aN.mp e with rfl | hw1'<;>rcases aN.mp d with rfl | hw2'
  . rfl
  . exfalso
    have hs:(f7 tl).testBit r=AB:=by
     rw[Au,bz];exact ⟨w2,hw2',h2⟩
    rcases h.1 with ha | hb
    . rw[h1] at ha;cases ha
    . rw[hs] at hb;cases hb
  . exfalso
    have hs:(f7 tl).testBit r=AB:=by
     rw[Au,bz];exact ⟨w1,hw1',h1⟩
    rcases h.1 with ha | hb
    . rw[h2] at ha;cases ha
    . rw[hs] at hb;cases hb
  . exact ih h.2 w1 hw1' w2 hw2' h1 h2
def t8 (ws:W J) (s d:ℕ) (k:ℕ->ℕ->ac):ac:=AE (motive:=fun _=>ℕ->ℕ->ac) (fun s d=>k s d) (fun w _ ih s d=>ih (CA s w.s1) (CA d (CB s w.s1))) ws s d
lemma u8 (ws:W J):∀ s d k,
  t8 ws s d k=k (s|||f7 ws) (d|||(s&&&f7 ws)|||e4 ws):=by
 induction ws with
 | nil=>intro s d k;simp[t8,f7,e4]
 | cons w tl ih =>
  intro s d k;change t8 tl (CA s w.s1) (CA d (CB s w.s1)) k=_;rw[ih];congr 1
  . simp only[f7,i8,bk]
  . simp only[f7,e4,i8,i3];apply aw;intro r;simp only[au,ar]
    cases s.testBit r<;>cases w.s1.testBit r<;>cases d.testBit r<;>cases (f7 tl).testBit r<;>cases (e4 tl).testBit r<;>rfl
def Gw (ws:e6) (s d:ℕ) (k:ℕ->ℕ->ac):ac:=e6.rec (motive:=fun _=>ℕ->ℕ->ac) (fun s d=>k s d) (fun w _ _ _ ih s d=>ih (CA s w.s1) (CA d (CB s w.s1))) ws s d
lemma bB (ws:e6):∀ s d k,Gw ws s d k=t8 (l7 ws) s d k:=by
 induction ws with
 | nil=>intro _ _ _;rfl
 | cons w _ _ tl ih=>intro s d k;exact ih _ _ k
def m6 (d:ℕ) (w:J):ac:=CC (CB d w.s0) 0||CC (CB d w.a0) 0
def x4 (d:ℕ) (w:J):ℕ:=if CC (CB d w.s0) 0 then (if CC (CB d w.a0) 0 then w.s1 else w.a0) else w.s0
def n5 (d:ℕ):W J->ℕ
 | []=>0
 | w::tl=>x4 d w|||n5 d tl
lemma R3 (d:ℕ) (l1 l2:W J) :
  n5 d (l1++l2)=n5 d l1|||n5 d l2:=by
 induction l1 with
 | nil=>simp[n5]
 | cons w tl ih=>simp[n5,ih,bk]
lemma Ae (d:ℕ) (l:W J):n5 d l.reverse=n5 d l:=by
 induction l with
 | nil=>rfl
 | cons w tl ih=>rw[be,R3,ih];simp[n5,bl]
lemma aE (d:ℕ) (ws:W J) (r:ℕ) :
  (n5 d ws).testBit r=ws.any (fun w=>(x4 d w).testBit r):=by
 induction ws with
 | nil=>simp[n5]
 | cons w tl ih=>simp[n5,ih]
def n9 (d:ℕ) (ws:W J) (e:ℕ) (k:ℕ->ac):ac:=AE (motive:=fun _=>ℕ->ac) k (fun w _ ih e=>AA (AA AC (ih (CA e w.s0)) (CC (CB d w.a0) 0)) (AA (ih (CA e w.a0)) (ih (CA e w.s1)) (CC (CB d w.a0) 0)) (CC (CB d w.s0) 0)) ws e
lemma S0 (d:ℕ) (ws:W J):∀ e k,
  n9 d ws e k=(ws.all (m6 d)&&k (e|||n5 d ws)):=by
 induction ws with
 | nil=>intro e k;simp[n9,n5]
 | cons w tl ih =>
  intro e k
  change AA (motive:=fun _=>ac)
   (AA AC (n9 d tl (CA e w.s0) k) (CC (CB d w.a0) 0))
   (AA (n9 d tl (CA e w.a0) k) (n9 d tl (CA e w.s1) k) (CC (CB d w.a0) 0))
   (CC (CB d w.s0) 0)=_
  simp only[g4,ih,CR,m6,x4,n5,i8,bk]
  cases CC (CB d w.s0) 0<;>cases CC (CB d w.a0) 0<;>simp
def K2 (d:ℕ) (ws:e6) (e:ℕ) (k:ℕ->ac):ac:=e6.rec (motive:=fun _=>ℕ->ac) k (fun w _ _ _ ih e=>AA (AA AC (ih (CA e w.s0)) (CC (CB d w.a0) 0)) (AA (ih (CA e w.a0)) (ih (CA e w.s1)) (CC (CB d w.a0) 0)) (CC (CB d w.s0) 0)) ws e
lemma bA (d:ℕ) (ws:e6):∀ e k,K2 d ws e k=n9 d (l7 ws) e k:=by
 induction ws with
 | nil=>intro _ _;rfl
 | cons w _ _ tl ih =>
  intro e k
  change AA (motive:=fun _=>ac)
   (AA AC (K2 d tl (CA e w.s0) k) (CC (CB d w.a0) 0))
   (AA (K2 d tl (CA e w.a0) k) (K2 d tl (CA e w.s1) k) (CC (CB d w.a0) 0))
   (CC (CB d w.s0) 0)=_
  simp only[ih];rfl
def l4 (f:ℕ) (ws:W J):ac:=t8 ws 0 0 fun _ d=>let e:=xor f d;n9 e ws 0 fun g=>CC g f
lemma J5 (d:ℕ) (ws:W J) :
  l4 d ws=(ws.all (m6 (d^^^e4 ws))&&CC (n5 (d^^^e4 ws) ws) d):=by
 unfold l4;rw[u8,S0];simp
def Aj (k h g f:ℕ) (i j:W J) (e:e6):ac :=
 t8 i g 0 fun s1 d1 =>
 t8 j s1 d1 fun g5 d2 =>
 Gw e g5 d2 fun _ d3 =>
  let d:=xor k d3;
   let go (l:ℕ):ac :=
    n9 d i l fun c1 =>
    n9 d j c1 fun c2 =>
    K2 d e c2 fun c3=>CC c3 k
   AA
    (AA AC (go h) (CC (CB d f) 0))
    (AA (go f) (go g) (CC (CB d f) 0))
    (CC (CB d h) 0)
def B2 (e d f g ks0 ka0:ℕ):ac:=let o0:=CA d f;AA (AA (let o1:=CA d g;AA (CC (CA o1 ka0) e) AB (CC (CA o1 ks0) e)) AB (CC (CA o0 ka0) e)) AB (CC (CA o0 ks0) e)
def e5 (e f d:W J):W J:=e.reverse++(f.reverse++d)
lemma Q5 (g:ℕ) (nw:J) (e f:W J) (d:e6) :
  Aj g nw.s0 nw.s1 nw.a0 e f d =
   l4 g (nw::e5 e f (l7 d)):=by
 unfold Aj;rw[u8,u8,bB,u8,J5]
 have i :
   ((((0|||(nw.s1&&&f7 e)|||e4 e) |||
    ((nw.s1|||f7 e)&&&f7 f)|||e4 f) |||
    (((nw.s1|||f7 e)|||f7 f)&&&f7 (l7 d))|||e4 (l7 d))) =
   e4 (nw::e5 e f (l7 d)):=by
  simp only[e5,e4,S1,J6,At,R6];apply aw;intro r;simp only[au,ar,cp]
  cases nw.s1.testBit r<;>cases (f7 e).testBit r<;>cases (e4 e).testBit r <;>
  cases (f7 f).testBit r<;>cases (e4 f).testBit r <;>
  cases (f7 (l7 d)).testBit r<;>cases (e4 (l7 d)).testBit r<;>rfl
 rw[show xor g _=g^^^e4 (nw::e5 e f (l7 d)) from congrArg (g^^^·) i]
 set h:=g^^^e4 (nw::e5 e f (l7 d))
 simp only[g4,bA,S0,e5,CR,CS,CT,
  m6,x4,n5,R3,Ae,bk,BC]
 cases CC (CB h nw.s0) 0<;>cases CC (CB h nw.a0) 0 <;>
 simp
def Ax (ws:d7) (s d:ℕ) (k:ℕ->ℕ->ac):ac:=d7.rec (motive:=fun _=>ℕ->ℕ->ac) (fun s d=>k s d) (fun w _ _ _ ih s d=>ih (CA s w.s1) (CA d (CB s w.s1))) ws s d
lemma Gi (ws:d7):∀ s d k,Ax ws s d k=t8 (k8 ws) s d k:=by
 induction ws with
 | nil=>intro _ _ _;rfl
 | cons w _ _ tl ih=>intro s d k;exact ih _ _ k
def A4 (d:ℕ) (ws:d7) (e:ℕ) (k:ℕ->ac):ac:=d7.rec (motive:=fun _=>ℕ->ac) k (fun w _ _ _ ih e=>AA (AA AC (ih (CA e w.s0)) (CC (CB d w.a0) 0)) (AA (ih (CA e w.a0)) (ih (CA e w.s1)) (CC (CB d w.a0) 0)) (CC (CB d w.s0) 0)) ws e
lemma Gh (d:ℕ) (ws:d7):∀ e k,A4 d ws e k=n9 d (k8 ws) e k:=by
 induction ws with
 | nil=>intro _ _;rfl
 | cons w _ _ tl ih =>
  intro e k
  change AA (motive:=fun _=>ac)
   (AA AC (A4 d tl (CA e w.s0) k) (CC (CB d w.a0) 0))
   (AA (A4 d tl (CA e w.a0) k) (A4 d tl (CA e w.s1) k) (CC (CB d w.a0) 0))
   (CC (CB d w.s0) 0)=_
  simp only[ih];rfl
def Q1 (j m k l:ℕ) (e:J) (h i:W J) (f:d7):ac :=
 t8 h (CA k e.s1) (CB k e.s1) fun s1 d1 =>
 t8 i s1 d1 fun g5 d2 =>
 Ax f g5 d2 fun _ d3 =>
 let d:=xor j d3;
  let go (g:ℕ):ac :=
   AA
    (AA AC
     (n9 d h (CA g e.s0) fun c1 =>
      n9 d i c1 fun c2 =>
      A4 d f c2 fun c3=>CC c3 j)
     (CC (CB d e.a0) 0))
    (AA
     (n9 d h (CA g e.a0) fun c1 =>
      n9 d i c1 fun c2 =>
      A4 d f c2 fun c3=>CC c3 j)
     (n9 d h (CA g e.s1) fun c1 =>
      n9 d i c1 fun c2 =>
      A4 d f c2 fun c3=>CC c3 j)
     (CC (CB d e.a0) 0))
    (CC (CB d e.s0) 0)
  AA
   (AA AC (go m) (CC (CB d l) 0))
   (AA (go l) (go k) (CC (CB d l) 0))
   (CC (CB d m) 0)
lemma z5 (i:ℕ) (nw d:J) (f g:W J) (e:d7) :
  Q1 i nw.s0 nw.s1 nw.a0 d f g e =
   l4 i (nw::d::e5 f g (k8 e)):=by
 unfold Q1;rw[u8,u8,Gi,u8,J5]
 have j :
   ((((CB nw.s1 d.s1|||(CA nw.s1 d.s1&&&f7 f)|||e4 f) |||
    ((CA nw.s1 d.s1|||f7 f)&&&f7 g)|||e4 g) |||
    (((CA nw.s1 d.s1|||f7 f)|||f7 g)&&&f7 (k8 e))|||e4 (k8 e))) =
   e4 (nw::d::e5 f g (k8 e)):=by
  simp only[e5,e4,f7,S1,J6,At,R6,i3,i8];apply aw;intro r;simp only[au,ar]
  cases nw.s1.testBit r<;>cases d.s1.testBit r<;>cases (f7 f).testBit r <;>
  cases (e4 f).testBit r<;>cases (f7 g).testBit r<;>cases (e4 g).testBit r <;>
  cases (f7 (k8 e)).testBit r<;>cases (e4 (k8 e)).testBit r<;>rfl
 rw[show xor i _=i^^^e4 (nw::d::e5 f g (k8 e)) from congrArg (i^^^·) j]
 set h:=i^^^e4 (nw::d::e5 f g (k8 e))
 simp only[g4,Gh,S0,e5,CR,CS,CT,
  m6,x4,n5,R3,Ae,i8,bk,BC]
 cases CC (CB h nw.s0) 0<;>cases CC (CB h nw.a0) 0 <;>
 cases CC (CB h d.s0) 0<;>cases CC (CB h d.a0) 0 <;>
 simp
def Q0 (k h g f:ℕ) (i j:W J) (e:d7):ac :=
 t8 i g 0 fun s1 d1 =>
 t8 j s1 d1 fun g5 d2 =>
 Ax e g5 d2 fun _ d3 =>
 let d:=xor k d3;
  let go (l:ℕ):ac :=
   n9 d i l fun c1 =>
   n9 d j c1 fun c2 =>
   A4 d e c2 fun c3=>CC c3 k
  AA
   (AA AC (go h) (CC (CB d f) 0))
   (AA (go f) (go g) (CC (CB d f) 0))
   (CC (CB d h) 0)
lemma P8 (g:ℕ) (nw:J) (e f:W J) (d:d7) :
  Q0 g nw.s0 nw.s1 nw.a0 e f d =
   l4 g (nw::e5 e f (k8 d)):=by
 unfold Q0;rw[u8,u8,Gi,u8,J5]
 have i :
   ((((0|||(nw.s1&&&f7 e)|||e4 e) |||
    ((nw.s1|||f7 e)&&&f7 f)|||e4 f) |||
    (((nw.s1|||f7 e)|||f7 f)&&&f7 (k8 d))|||e4 (k8 d))) =
   e4 (nw::e5 e f (k8 d)):=by
  simp only[e5,e4,S1,J6,At,R6];apply aw;intro r;simp only[au,ar,cp]
  cases nw.s1.testBit r<;>cases (f7 e).testBit r<;>cases (e4 e).testBit r <;>
  cases (f7 f).testBit r<;>cases (e4 f).testBit r <;>
  cases (f7 (k8 d)).testBit r<;>cases (e4 (k8 d)).testBit r<;>rfl
 rw[show xor g _=g^^^e4 (nw::e5 e f (k8 d)) from congrArg (g^^^·) i]
 set h:=g^^^e4 (nw::e5 e f (k8 d))
 simp only[g4,Gh,S0,e5,CR,CS,CT,
  m6,x4,n5,R3,Ae,bk,BC]
 cases CC (CB h nw.s0) 0<;>cases CC (CB h nw.a0) 0<;>simp
def Be (d:ℕ) (ws:W J)
  (k0:ac) (k1:ℕ->ac) (k2:ℕ->ℕ->ac) (k3:ac):ac :=
 AE (motive:=fun _=>ℕ->ℕ->ac)
  (fun v1 v2 =>
   AA (AA (k2 (BW v1) (BW v2)) (k1 (BW v1)) (CC v2 0)) k0 (CC v1 0))
  (fun w _ ih v1 v2 =>
   AA
    (AA
     (AA
      (AA k3 (ih v1 (CF w.tt)) (CC v2 0))
      (ih (CF w.tt) 0) (CC v1 0))
     (ih v1 v2) (CC (CB d w.a0) 0))
    (ih v1 v2) (CC (CB d w.s0) 0))
  ws 0 0
lemma Gn (d:ℕ) (ws:W J) (k0:ac) (k1:ℕ->ac) (k2:ℕ->ℕ->ac) (k3:ac) :
  Be d ws k0 k1 k2 k3 =
   match ws.filter (fun w=>!m6 d w) with
   | []=>k0
   | [u1]=>k1 u1.tt
   | [u1,u2]=>k2 u1.tt u2.tt
   | _::_::_::_=>k3:=by
 have go:∀ (l:W J) (f:W J) (v1 v2:ℕ),
   (f=[]/\v1=0/\v2=0 \/
    (∃ u1,f=[u1]/\v1=CF u1.tt/\v2=0) \/
    (∃ u1 u2,f=[u1,u2]/\v1=CF u1.tt/\v2=CF u2.tt)) ->
   AE (motive:=fun _=>ℕ->ℕ->ac)
    (fun v1 v2=>AA (AA (k2 (BW v1) (BW v2)) (k1 (BW v1)) (CC v2 0)) k0 (CC v1 0))
    (fun w _ ih v1 v2=>AA (AA (AA (AA k3 (ih v1 (CF w.tt)) (CC v2 0)) (ih (CF w.tt) 0) (CC v1 0)) (ih v1 v2) (CC (CB d w.a0) 0)) (ih v1 v2) (CC (CB d w.s0) 0))
    l v1 v2 =
   match f++l.filter (fun w=>!m6 d w) with
   | []=>k0
   | [u1]=>k1 u1.tt
   | [u1,u2]=>k2 u1.tt u2.tt
   | _::_::_::_=>k3:=by
  intro l;induction l with
  | nil =>
   intro f v1 v2 e;rcases e with ⟨rfl,rfl,rfl⟩ | ⟨u1,rfl,rfl,rfl⟩ | ⟨u1,u2,rfl,rfl,rfl⟩<;>rfl
  | cons w tl ih =>
   intro f v1 v2 e;dsimp only;rw[BG];have g:(!m6 d w)=!((CC (CB d w.s0) 0)||(CC (CB d w.a0) 0)):=rfl;rw[g]
   cases hs:CC (CB d w.s0) 0
   . cases ha:CC (CB d w.a0) 0
     . simp only[ao,aj,↓reduceIte];rcases e with ⟨rfl,rfl,rfl⟩ | ⟨u1,rfl,rfl,rfl⟩ | ⟨u1,u2,rfl,rfl,rfl⟩
       . exact ih [w] (CF w.tt) 0 (inr (inl ⟨w,rfl,rfl,rfl⟩))
       . have:=ih [u1,w] (CF u1.tt) (CF w.tt) (inr (inr ⟨u1,w,rfl,rfl,rfl⟩));simpa only[ci,cq,Nat.beq,g4,↓reduceIte] using this
       . simp only[ci,Nat.beq,g4];rfl
     . simp only[ao,ai,ae,↓reduceIte];exact ih f v1 v2 e
   . simp only[an,ai,ae,↓reduceIte];exact ih f v1 v2 e
 unfold Be;exact go ws [] 0 0 (inl ⟨rfl,rfl,rfl⟩)
def C8 (z:ℕ) (ws:W J):ac:=AE (motive:=fun _=>ac) AC (fun x _ ih=>AA ih AB (CC z x.tt)) ws
lemma dG (z:ℕ) (ws:W J):C8 z ws=(ws.map J.tt).contains z:=by
 induction ws with
 | nil=>rfl
 | cons x xs ih =>
  change AA (motive:=fun _=>ac) (C8 z xs) AB (CC z x.tt)=_;rw[g4,ih,bL,List.contains_cons];have hq:CC z x.tt=(z==x.tt):=rfl;rw[hq];cases z==x.tt<;>simp
def t9 (d z:ℕ) (ws:W J):ac:=AA (AA (AA AB AC (C8 z ws)) AC (CC z d)) AC (CC z 0)
def n1 (z:ℕ) (ws:W J):ac:=AA (AA AB AC (C8 z ws)) AC (CC z 0)
def n2 (d z:ℕ) (ws:W J):ac:=AA (AA AB AC (C8 z ws)) AC (CC z d)
lemma Gk {d z:ℕ} {ws:W J} (h0:z≠0) (h1:z≠d) (hm:z ∉ ws.map J.tt) :
  t9 d z ws=AB:=by
 unfold t9;simp only[g4,dG]
 have b0:CC z 0=AC:=by
  cases h:CC z 0
  . rfl
  . exact absurd (beq_eq.mp h) h0
 have b1:CC z d=AC:=by
  cases h:CC z d
  . rfl
  . exact absurd (beq_eq.mp h) h1
 have bm:(ws.map J.tt).contains z=AC:=by
  cases h:(ws.map J.tt).contains z
  . rfl
  . exact absurd (bu.mp h) hm
 simp only[b0,b1,bm,ae,↓reduceIte]
lemma Yt {d z:ℕ} {ws:W J} (h:t9 d z ws=AB) :
  n1 z ws=AB:=by
 unfold t9 at h;unfold n1;simp only[g4] at h ⊢
 cases h0:CC z 0<;>cases h1:CC z d<;>cases hm:C8 z ws<;>simp_all
lemma Zb {d z:ℕ} {ws:W J} (h:t9 d z ws=AB) :
  n2 d z ws=AB:=by
 unfold t9 at h;unfold n2;simp only[g4] at h ⊢
 cases h0:CC z 0<;>cases h1:CC z d<;>cases hm:C8 z ws<;>simp_all
def i6 (xs d:W J) (k:W J->ac):ac:=AE (motive:=fun _=>W J->ac) (fun d=>k d) (fun x _ ih d=>ih (x::d)) xs d
lemma k6 (xs:W J):∀ d k,i6 xs d k=k (xs.reverse++d):=by
 induction xs with
 | nil=>intro _ _;rfl
 | cons x xs ih=>intro d k;change i6 xs (x::d) k=_;rw[ih];simp
def v3 (d:ℕ) (ws:W J):ac:=AE (motive:=fun _=>ac) AC (fun a t _=>AE (motive:=fun _=>ac) (CC a.tt d) (fun _ _ _=>AC) t) ws
lemma Gt (d:ℕ) (ws:W J):v3 d ws=(ws.map J.tt==[d]):=by
 cases ws with
 | nil=>rfl
 | cons a t =>
  cases t with
  | nil=>simp[v3];rfl
  | cons _ _=>simp[v3]
def v5 (nb:ac) (d e:ℕ) (ws:W J):ac:=AE (motive:=fun _=>ac) AC (fun a t _=>AE (motive:=fun _=>ac) (AA (AA AC (CC a.tt e) nb) AB (CC a.tt d)) (fun b t2 _=>AE (motive:=fun _=>ac) (AA (CC (CA a.tt b.tt) d) AB (CC (CB a.tt b.tt) d)) (fun _ _ _=>AC) t2) t) ws
def y4 (nb:ac) (f d e:ℕ) (ws:W J):ac:=AE (motive:=fun _=>ac) AC (fun a t _=>AE (motive:=fun _=>ac) (AA (AA AC (CC a.tt e) nb) AB (CC a.tt d)) (fun b t2 _=>AE (motive:=fun _=>ac) (let ab:=CB a.tt b.tt;let aob:=CA a.tt b.tt;AA (AA (AA (AA (AA AC (AA (AA (let na:=xor f a.tt;let nbw:=xor f b.tt;AA (AA (AA (CC (CA a.tt nbw) d) AB (CC (CB a.tt nbw) d)) AB (CC (CA na b.tt) d)) AB (CC (CB na b.tt) d)) AB (CC aob e)) AB (CC ab e)) nb) AB (CC aob d)) AB (CC ab d)) AB (CC b.tt d)) AB (CC a.tt d)) (fun c t3 _=>AE (motive:=fun _=>ac) (let ab:=CB a.tt b.tt;let aob:=CA a.tt b.tt;AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (CC (CB (CA b.tt c.tt) a.tt) d) AB (CC (CA (CB b.tt c.tt) a.tt) d)) AB (CC (CB (CA a.tt c.tt) b.tt) d)) AB (CC (CA (CB a.tt c.tt) b.tt) d)) AB (CC (CB aob c.tt) d)) AB (CC (CA ab c.tt) d)) AB (CC (CA aob c.tt) d)) AB (CC (CB ab c.tt) d)) AB (CC c.tt d)) AB (CC b.tt d)) AB (CC a.tt d)) (fun _ _ _=>AC) t3) t2) t) ws
def g9 (ws:W J):ℕ:=AE (motive:=fun _=>ℕ) 0 (fun _ _ ih=>CF ih) ws
lemma w7 (ws:W J):g9 ws=ws.length:=by
 induction ws with
 | nil=>rfl
 | cons _ _ ih=>change g9 _+1=_+1;rw[ih]
def j1 (d tt g h f e i:ℕ) (a b:J) (k:J->ac):ac:=AD (motive:=fun _=>ac) AC (fun tt _=>AD (motive:=fun _=>ac) AC (fun g _=>AD (motive:=fun _=>ac) AC (fun h _=>AD (motive:=fun _=>ac) AC (fun f _=>AD (motive:=fun _=>ac) AC (fun e _=>AD (motive:=fun _=>ac) AC (fun i _=>AD (motive:=fun _=>ac) AC (fun x _=>AD (motive:=fun _=>ac) AC (fun y _=>AD (motive:=fun _=>ac) AC (fun zc _=>AD (motive:=fun _=>ac) AC (fun znc _=>k ⟨tt,g,h,f,e,i,x,y,zc,znc⟩) (CE (xor d zc) 1)) (CE (CA x y) 1)) (CE (CB a.b b.b) 1)) (CE (CA a.a b.a) 1)) (CE i 1)) (CE e 1)) (CE f 1)) (CE h 1)) (CE g 1)) (CE tt 1)
def j2 (d tt g h f e i:ℕ) (a b:J) (k:J->ac):ac:=AD (motive:=fun _=>ac) AC (fun tt _=>AD (motive:=fun _=>ac) AC (fun g _=>AD (motive:=fun _=>ac) AC (fun h _=>AD (motive:=fun _=>ac) AC (fun f _=>AD (motive:=fun _=>ac) AC (fun e _=>AD (motive:=fun _=>ac) AC (fun i _=>AD (motive:=fun _=>ac) AC (fun x _=>AD (motive:=fun _=>ac) AC (fun y _=>AD (motive:=fun _=>ac) AC (fun zc _=>AD (motive:=fun _=>ac) AC (fun znc _=>k ⟨tt,g,h,f,e,i,x,y,zc,znc⟩) (CE (xor d zc) 1)) (CE (CA x y) 1)) (CE (CA a.b b.b) 1)) (CE (CB a.a b.a) 1)) (CE i 1)) (CE e 1)) (CE f 1)) (CE h 1)) (CE g 1)) (CE tt 1)
def Bf (k i d ls pz:ℕ) (e:ac) (g:ℕ->ℕ->W J->ac) (ws:W J)
  (a:J) (l j:W J):ac :=
 let tt:=xor k a.tt;
 AA AC
  (let f:=sub pz a.c;
   AA AC
    (AA AC
     (let baseZ0:=CA (CA (a9 l) (a9 j)) a.a0;
      AD (motive:=fun _=>ac) AC (fun tt _ =>
      AD (motive:=fun _=>ac) AC (fun m _ =>
      AD (motive:=fun _=>ac) AC (fun n _ =>
       i6 l j fun r =>
        let nw:J:=⟨tt,m,n,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩
        AA (AA AC
          (let h:=sub f a.c;
           AA AC
            (AA AC
             (AD (motive:=fun _=>ac) AC (fun h _=>g tt h (nw::a::r)) (CE h 1))
             (CC (CA baseZ0 a.s0) i))
            (CC (CB h d) d))
          e) AB
         (AA AC
          (AD (motive:=fun _=>ac) AC (fun f _=>g tt f (nw::r)) (CE f 1))
          (CC baseZ0 i)))
       (CE (xor i a.hi) 1)) (CE (xor i a.lo) 1)) (CE tt 1))
     (t9 k tt ws))
    (CC (CB f d) d))
  (B1 ls a.tt tt)
def C7 (k j h e ls pz:ℕ) (d:ac) (g:ℕ->ℕ->W J->ac) (ws:W J):W J->W J->ac:=fun l f=>AE (motive:=fun _=>W J->ac) (fun _=>AC) (fun a i ih f=>AA (ih (a::f)) AB (AA AC (Bf k j h ls pz d g ws a f i) (CC (CA e a.s1) j))) l f
def J0 (t e d pz:ℕ) (n:ℕ->ℕ->W J->ac) (ws:W J) (a b:J) (q k:ℕ) (p s:W J) (l:n6) (tt:ℕ):ac:=let i:=CB a.lo b.lo;let j:=CB a.hi b.hi;let g:=xor i j;let h:=CB i g;AA AC (let f:=sub pz (CA (CB a.a b.nc) (CB b.a a.nc));AA AC (AA AC (let o:=xor g h;j1 d tt i j h g o a b fun nw=>i6 s (G0 l) fun m=>i6 p m fun r=>AD (motive:=fun _=>ac) AC (fun f _=>n nw.tt f (nw::r)) (CE f 1)) (n1 tt ws)) (CC (CB f e) e)) (CC (CA (CA q k) h) t)
def J3 (o u e d pz:ℕ) (n:ℕ->ℕ->W J->ac) (ws:W J) (a b:J) (s k:ℕ) (q t:W J) (l:n6) (tt:ℕ):ac:=let i:=CA a.lo b.lo;let j:=CA a.hi b.hi;let g:=xor i j;let h:=CB i g;AA AC (let f:=sub pz (CA (CB a.b b.nc) (CB b.b a.nc));AA AC (AA AC (let p:=xor g h;j2 d tt i j h g p a b fun nw=>i6 t (G0 l) fun m=>i6 q m fun r=>AD (motive:=fun _=>ac) AC (fun f _=>n nw.tt f (nw::r)) (CE f 1)) (n2 o tt ws)) (CC (CB f e) e)) (CC (CA (CA s k) h) u)
def J4 (o n g d ls pz:ℕ) (j:ℕ->ℕ->W J->ac) (ws:W J)
  (p:n6) (f:W J) (e:ℕ):ac :=
 n6.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>AC)
  (fun a _ m ih f e =>
   AA (ih (a::f) (CA e a.s0)) AB (n6.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>AC)
     (fun b h i ih2 l k =>
      AA (AA (ih2 (b::l) (CA k b.s0)) AB (let tt:=CA a.tt b.tt;AA AC (J3 o n g d pz j ws a b k h f l i tt) (i4 ls a.tt b.tt tt))) AB (let tt:=CB a.tt b.tt;AA AC (J0 n g d pz j ws a b k h f l i tt) (i4 ls a.tt b.tt tt)))
     m [] e))
  p f e
def F8 (z1 w d e j sz _pz:ℕ) (h:ℕ->ℕ->W J->ac) (ws:W J)
  (u:ac) (a b:J) (z2 y:ℕ) (z z0:W J) (t:n6) (tt i o v:ℕ):ac :=
 let l:=xor o v;
 let n:=CB o l;
 let f:=CA (CA z2 y) n;
  let s (k:J->W J->ac):ac :=
   AA AC
    (let x:=xor l n;
     AA
      (j1 e tt o v n l x a b fun nw =>
       i6 z0 (G0 t) fun m=>i6 z m fun r=>k nw r)
      (j2 e tt o v n l x a b fun nw =>
       i6 z0 (G0 t) fun m=>i6 z m fun r=>k nw r)
      u)
    (AA (n1 tt ws) (n2 z1 tt ws) u)
  AA (AA (AA (AA AC
    (let g:=sub (sub i a.c) b.c;
     AA AC (s fun nw r=>AD (motive:=fun _=>ac) AC (fun g _=>h nw.tt g (nw::a::b::r)) (CE g 1)) (CC (CB g d) d))
    (CD (CF sz) j)) AB (AA AC
    (let p:=sub i b.c;
     AA AC (s fun nw r=>AD (motive:=fun _=>ac) AC (fun p _=>h nw.tt p (nw::b::r)) (CE p 1)) (CC (CB p d) d))
    (CC (CA f b.s0) w))) AB (AA AC
    (let q:=sub i a.c;
     AA AC (s fun nw r=>AD (motive:=fun _=>ac) AC (fun q _=>h nw.tt q (nw::a::r)) (CE q 1)) (CC (CB q d) d))
    (CC (CA f a.s0) w))) AB (AA AC (s fun nw r=>AD (motive:=fun _=>ac) AC (fun i _=>h nw.tt i (nw::r)) (CE i 1)) (CC f w))
def S2 (m s d e f sz ls pz:ℕ) (l:ℕ->ℕ->W J->ac) (ws:W J) (t:n6) (i:W J) (g:ℕ):ac:=n6.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>AC) (fun a _ r ih i g=>AA (ih (a::i) (CA g a.s0)) AB (n6.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>AC) (fun b j k ih2 q p=>AA (AA (ih2 (b::q) (CA p b.s0)) AB (let tt:=CA a.tt b.tt;AA AC (let h:=sub pz (CA (CB a.b b.nc) (CB b.b a.nc));AA AC (let n:=CA a.lo b.lo;let o:=CA a.hi b.hi;F8 m s d e f sz pz l ws AB a b p j i q k tt h n o) (CC (CB h d) d)) (i4 ls a.tt b.tt tt))) AB (let tt:=CB a.tt b.tt;AA AC (let h:=sub pz (CA (CB a.a b.nc) (CB b.a a.nc));AA AC (let n:=CB a.lo b.lo;let o:=CB a.hi b.hi;F8 m s d e f sz pz l ws AC a b p j i q k tt h n o) (CC (CB h d) d)) (i4 ls a.tt b.tt tt))) r [] g)) t i g
def A6 (ls:ℕ)
  (n o:J->J->ℕ->ℕ->ℕ->ℕ->W J->W J->e6->ℕ->ac)
  (l2:e6):ac :=
 let q (a:J) (f:W J) (p:e6) (d e:ℕ):ac :=
  e6.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>AC)
   (fun b g h i ih l j k =>
    AA (AA (ih (b::l) (CA j b.s1) (CA k b.s0)) AB (o a b j g k h f l i (CA a.tt b.tt))) AB (n a b j g k h f l i (CB a.tt b.tt)))
   p [] d e
 let u (a:J) (f:W J) (p:e6) (d e:ℕ):ac :=
  e6.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>AC)
   (fun b g h i ih l j k =>
    AA (ih (b::l) (CA j b.s1) (CA k b.s0)) AB (AA
      (let tt:=CA a.tt b.tt;
       AA (o a b j g k h f l i tt) AC (CD tt ls))
      (AA (o a b j g k h f l i (CA a.tt b.tt)) AB (n a b j g k h f l i (CB a.tt b.tt)))
      (CC b.tt ls)))
   p [] d e
 let v (a:J) (f:W J) (p:e6) (d e:ℕ):ac :=
  e6.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>AC)
   (fun b g h i ih l j k =>
    AA (AA (ih (b::l) (CA j b.s1) (CA k b.s0)) AB (o a b j g k h f l i (CA a.tt b.tt))) AB (AA
      (AA
       (let tt:=CB a.tt b.tt;
        AA (n a b j g k h f l i tt) AC (CD tt ls))
       AC (CD b.tt ls))
      (n a b j g k h f l i (CB a.tt b.tt))
      (CC b.tt ls)))
   p [] d e
 let s (a:J) (f:W J) (p:e6) (d e:ℕ):ac :=
  e6.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>AC)
   (fun b g h i ih l j k =>
    AA (ih (b::l) (CA j b.s1) (CA k b.s0)) AB (let tt:=CA a.tt b.tt;
      AA (o a b j g k h f l i tt) AC (CD tt ls)))
   p [] d e
 let t (a:J) (f:W J) (p:e6) (d e:ℕ):ac :=
  e6.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>AC)
   (fun b g h i ih l j k =>
    AA (AA (ih (b::l) (CA j b.s1) (CA k b.s0)) AB (o a b j g k h f l i (CA a.tt b.tt))) AB (AA
      (let tt:=CB a.tt b.tt;
       AA (n a b j g k h f l i tt) AC (CD tt ls))
      AC (CD b.tt ls)))
   p [] d e
 AA
  (e6.rec (motive:=fun _=>ac) AC
   (fun a _ _ m _ =>
    AA
     (e6.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>AC)
      (fun a _ _ m ih f d e =>
       AA (ih (a::f) (CA d a.s1) (CA e a.s0)) AB (AA
         (AA
          (v a f m d e) (u a f m d e) (CD a.tt ls))
         (q a f m d e)
         (CC a.tt ls)))
      l2 [] 0 0)
     (AA (e6.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>AC)
       (fun a2 _ _ r ih f d e =>
        AA (ih (a2::f) (CA d a2.s1) (CA e a2.s0)) AB (AA
          (t a2 f r d e) (s a2 f r d e) (CD a2.tt ls)))
       m [a] a.s1 a.s0) AB (q a [] m 0 0))
     (CC a.tt ls))
   l2)
  (e6.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>AC)
   (fun a _ _ m ih f d e =>
    AA (ih (a::f) (CA d a.s1) (CA e a.s0)) AB (q a f m d e))
   l2 [] 0 0)
  (CC ls 0)
def w5 (ls:ℕ)
  (k l:J->ac->J->ac->ℕ->ℕ->W J->W J->d7->ℕ->ac)
  (l1:d7):ac :=
 let n (a:J) (ka:ac) (e:W J) (m:d7) (d:ℕ):ac :=
  d7.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>AC)
   (fun b kb f g ih i h =>
    AA (AA (ih (b::i) (CA h b.s1)) AB (l a ka b kb h f e i g (CA a.tt b.tt))) AB (k a ka b kb h f e i g (CB a.tt b.tt)))
   m [] d
 let r (a:J) (ka:ac) (e:W J) (m:d7) (d:ℕ):ac :=
  d7.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>AC)
   (fun b kb f g ih i h =>
    AA (ih (b::i) (CA h b.s1)) AB (AA
      (let tt:=CA a.tt b.tt;
       AA (l a ka b kb h f e i g tt) AC (CD tt ls))
      (AA (l a ka b kb h f e i g (CA a.tt b.tt)) AB (k a ka b kb h f e i g (CB a.tt b.tt)))
      (CC b.tt ls)))
   m [] d
 let s (a:J) (ka:ac) (e:W J) (m:d7) (d:ℕ):ac :=
  d7.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>AC)
   (fun b kb f g ih i h =>
    AA (AA (ih (b::i) (CA h b.s1)) AB (l a ka b kb h f e i g (CA a.tt b.tt))) AB (AA
      (AA
       (let tt:=CB a.tt b.tt;
        AA (k a ka b kb h f e i g tt) AC (CD tt ls))
       AC (CD b.tt ls))
      (k a ka b kb h f e i g (CB a.tt b.tt))
      (CC b.tt ls)))
   m [] d
 let p (a:J) (ka:ac) (e:W J) (m:d7) (d:ℕ):ac :=
  d7.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>AC)
   (fun b kb f g ih i h =>
    AA (ih (b::i) (CA h b.s1)) AB (let tt:=CA a.tt b.tt;
      AA (l a ka b kb h f e i g tt) AC (CD tt ls)))
   m [] d
 let q (a:J) (ka:ac) (e:W J) (m:d7) (d:ℕ):ac :=
  d7.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>AC)
   (fun b kb f g ih i h =>
    AA (AA (ih (b::i) (CA h b.s1)) AB (l a ka b kb h f e i g (CA a.tt b.tt))) AB (AA
      (let tt:=CB a.tt b.tt;
       AA (k a ka b kb h f e i g tt) AC (CD tt ls))
      AC (CD b.tt ls)))
   m [] d
 AA
  (d7.rec (motive:=fun _=>ac) AC
   (fun a ka _ j _ =>
    AA
     (d7.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>AC)
      (fun a ka _ j ih e d =>
       AA (ih (a::e) (CA d a.s1)) AB (AA
         (AA
          (s a ka e j d) (r a ka e j d) (CD a.tt ls))
         (n a ka e j d)
         (CC a.tt ls)))
      l1 [] 0)
     (AA (d7.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>AC)
       (fun a2 ka2 _ o ih e d =>
        AA (ih (a2::e) (CA d a2.s1)) AB (AA
          (q a2 ka2 e o d) (p a2 ka2 e o d) (CD a2.tt ls)))
       j [a] a.s1) AB (n a ka [] j 0))
     (CC a.tt ls))
   l1)
  (d7.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>AC)
   (fun a ka _ j ih e d =>
    AA (ih (a::e) (CA d a.s1)) AB (n a ka e j d))
   l1 [] 0)
  (CC ls 0)
def J8 (d:ℕ) (k:ℕ->ℕ->W J->ac) (ws:W J) (a b:J) (n o:W J) (j:d7) (tt g:ℕ):ac:=AA AC (let f:=CB a.lo b.lo;let i:=CB a.hi b.hi;let e:=xor f i;let h:=CB f e;let l:=xor e h;j1 d tt f i h e l a b fun nw=>i6 o (k8 j) fun m=>i6 n m fun r=>AD (motive:=fun _=>ac) AC (fun g _=>k nw.tt g (nw::r)) (CE g 1)) (n1 tt ws)
def K1 (l d:ℕ) (k:ℕ->ℕ->W J->ac) (ws:W J) (a b:J) (o p:W J) (j:d7) (tt g:ℕ):ac:=AA AC (let f:=CA a.lo b.lo;let i:=CA a.hi b.hi;let e:=xor f i;let h:=CB f e;let n:=xor e h;j2 d tt f i h e n a b fun nw=>i6 p (k8 j) fun m=>i6 o m fun r=>AD (motive:=fun _=>ac) AC (fun g _=>k nw.tt g (nw::r)) (CE g 1)) (n2 l tt ws)
def C5 (s f e:ℕ) (p:ℕ->ℕ->W J->ac) (ws:W J) (a b d:J) (j:ℕ) (o q:W J) (k:d7) (tt u n t g:ℕ):ac:=let i:=sub u d.c;AA AC (let h:=CB n g;let l:=xor g h;AA AC (AA AC (AA AC (j1 e tt n t h g l a b fun nw=>i6 q (k8 k) fun m=>i6 o m fun r=>AD (motive:=fun _=>ac) AC (fun i _=>p nw.tt i (nw::d::r)) (CE i 1)) (n1 tt ws)) (Q1 s h g l d o q k)) (B2 s j h l d.s0 d.a0)) (CC (CB i f) f)
def C6 (t s f e:ℕ) (p:ℕ->ℕ->W J->ac) (ws:W J) (a b d:J) (j:ℕ) (o q:W J) (k:d7) (tt v n u g:ℕ):ac:=let i:=sub v d.c;AA AC (let h:=CB n g;let l:=xor g h;AA AC (AA AC (AA AC (j2 e tt n u h g l a b fun nw=>i6 q (k8 k) fun m=>i6 o m fun r=>AD (motive:=fun _=>ac) AC (fun i _=>p nw.tt i (nw::d::r)) (CE i 1)) (n2 t tt ws)) (Q1 s h g l d o q k)) (B2 s j h l d.s0 d.a0)) (CC (CB i f) f)
def As (l f e:ℕ) (k:ℕ->ℕ->W J->ac) (ws:W J) (a b:J) (q s:W J) (j:d7) (tt p i n g:ℕ):ac:=let d:=sub (sub p a.c) b.c;AA AC (let h:=CB i g;AA AC (AA AC (let o:=xor g h;j1 e tt i n h g o a b fun nw=>i6 s (k8 j) fun m=>i6 q m fun r=>AD (motive:=fun _=>ac) AC (fun d _=>k nw.tt d (nw::a::b::r)) (CE d 1)) (n1 tt ws)) (CC (CA l h) l)) (CC (CB d f) f)
def Av (n l f e:ℕ) (k:ℕ->ℕ->W J->ac) (ws:W J) (a b:J) (s t:W J) (j:d7) (tt q i o g:ℕ):ac:=let d:=sub (sub q a.c) b.c;AA AC (let h:=CB i g;AA AC (AA AC (let p:=xor g h;j2 e tt i o h g p a b fun nw=>i6 t (k8 j) fun m=>i6 s m fun r=>AD (motive:=fun _=>ac) AC (fun d _=>k nw.tt d (nw::a::b::r)) (CE d 1)) (n2 n tt ws)) (CC (CA l h) l)) (CC (CB d f) f)
def E9 (m e d pz:ℕ) (i:ℕ->ℕ->W J->ac) (ws:W J) (a b:J) (k f:ℕ) (j l:W J) (h:d7) (tt:ℕ):ac:=AA AC (let g:=sub pz (CA (CB a.a b.nc) (CB b.a a.nc));AA AC (J8 d i ws a b j l h tt g) (CC (CB g e) e)) (CC (CA (CA k f) (xor (CB a.lo b.lo) (CB a.hi b.hi))) m)
def F2 (j n e d pz:ℕ) (i:ℕ->ℕ->W J->ac) (ws:W J) (a b:J) (l f:ℕ) (k m:W J) (h:d7) (tt:ℕ):ac:=AA AC (let g:=sub pz (CA (CB a.b b.nc) (CB b.b a.nc));AA AC (K1 j d i ws a b k m h tt g) (CC (CB g e) e)) (CC (CA (CA l f) (xor (CA a.lo b.lo) (CA a.hi b.hi))) n)
def R0 (l e d pz:ℕ) (j:ℕ->ℕ->W J->ac) (ws:W J) (a b g:J) (s p:ℕ) (q r:W J) (i:d7) (tt:ℕ):ac:=let k:=sub pz (CA (CB a.a b.nc) (CB b.a a.nc));AA AC (let n:=CB a.lo b.lo;let o:=CB a.hi b.hi;let m:=xor n o;let f:=CA s p;let h:=CA f m;AA (AA AC (C5 l e d j ws a b g f q r i tt k n o m) (CC (CA h g.s1) l)) AB (AA AC (J8 d j ws a b q r i tt k) (CC h l))) (CC (CB k e) e)
def R1 (k m e d pz:ℕ) (j:ℕ->ℕ->W J->ac) (ws:W J) (a b g:J) (t q:ℕ) (r s:W J) (i:d7) (tt:ℕ):ac:=let l:=sub pz (CA (CB a.b b.nc) (CB b.b a.nc));AA AC (let o:=CA a.lo b.lo;let p:=CA a.hi b.hi;let n:=xor o p;let f:=CA t q;let h:=CA f n;AA (AA AC (C6 k m e d j ws a b g f r s i tt l o p n) (CC (CA h g.s1) m)) AB (AA AC (K1 k d j ws a b r s i tt l) (CC h m))) (CC (CB l e) e)
def o7 (j e d pz:ℕ) (k:ac) (i:ℕ->ℕ->W J->ac) (ws:W J) (a:J) (ka:ac) (b:J) (kb:ac) (s r:ℕ) (p q:W J) (h:d7) (tt:ℕ):ac:=let l:=sub pz (CA (CB a.a b.nc) (CB b.a a.nc));AA AC (let n:=CB a.lo b.lo;let o:=CB a.hi b.hi;let m:=xor n o;let f:=CA s r;let g:=CA f m;AA (AA (AA (AA AC (As j e d i ws a b p q h tt l n o m) k) AB (AA AC (AA AC (C5 j e d i ws a b b f p q h tt l n o m) (CC (CA g b.s1) j)) kb)) AB (AA AC (AA AC (C5 j e d i ws a b a f p q h tt l n o m) (CC (CA g a.s1) j)) ka)) AB (AA AC (J8 d i ws a b p q h tt l) (CC g j))) (CC (CB l e) e)
def o8 (j k e d pz:ℕ) (l:ac) (i:ℕ->ℕ->W J->ac) (ws:W J) (a:J) (ka:ac) (b:J) (kb:ac) (t s:ℕ) (q r:W J) (h:d7) (tt:ℕ):ac:=let m:=sub pz (CA (CB a.b b.nc) (CB b.b a.nc));AA AC (let o:=CA a.lo b.lo;let p:=CA a.hi b.hi;let n:=xor o p;let f:=CA t s;let g:=CA f n;AA (AA (AA (AA AC (Av j k e d i ws a b q r h tt m o p n) l) AB (AA AC (AA AC (C6 j k e d i ws a b b f q r h tt m o p n) (CC (CA g b.s1) k)) kb)) AB (AA AC (AA AC (C6 j k e d i ws a b a f q r h tt m o p n) (CC (CA g a.s1) k)) ka)) AB (AA AC (K1 j d i ws a b q r h tt m) (CC g k))) (CC (CB m e) e)
def Bh (l e d pz:ℕ) (h:ℕ->ℕ->W J->ac) (ws:W J)
  (a:J) (ka:ac) (b:J) (kb:ac) (j f:ℕ) (i k:W J) (g:d7) (tt:ℕ):ac :=
 AA
  (AA (E9 l e d pz h ws a b j f i k g tt)
       (R0 l e d pz h ws a b b j f i k g tt) kb)
  (AA (R0 l e d pz h ws a b a j f i k g tt)
       (o7 l e d pz AC h ws a AB b AB j f i k g tt) kb) ka
def Bl (i m e d pz:ℕ) (h:ℕ->ℕ->W J->ac) (ws:W J)
  (a:J) (ka:ac) (b:J) (kb:ac) (k f:ℕ) (j l:W J) (g:d7) (tt:ℕ):ac :=
 AA
  (AA (F2 i m e d pz h ws a b k f j l g tt)
       (R1 i m e d pz h ws a b b k f j l g tt) kb)
  (AA (R1 i m e d pz h ws a b a k f j l g tt)
       (o8 i m e d pz AC h ws a AB b AB k f j l g tt) kb) ka
def Am (v s o k ls pz:ℕ) (r:ℕ->ℕ->W J->ac) (ws:W J) (l1:d7):ac :=
 let dA:=E9 s o k pz r ws
 let dO:=F2 v s o k pz r ws
 let m (a:J) (e:W J) (l:d7) (d:ℕ):ac :=
  d7.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>AC)
   (fun b _ f g ih i h =>
    AA (AA (ih (b::i) (CA h b.s1)) AB (dO a b h f e i g (CA a.tt b.tt))) AB (dA a b h f e i g (CB a.tt b.tt)))
   l [] d
 let t (a:J) (e:W J) (l:d7) (d:ℕ):ac :=
  d7.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>AC)
   (fun b _ f g ih i h =>
    AA (ih (b::i) (CA h b.s1)) AB (AA
      (let tt:=CA a.tt b.tt;
       AA (dO a b h f e i g tt) AC (CD tt ls))
      (AA (dO a b h f e i g (CA a.tt b.tt)) AB (dA a b h f e i g (CB a.tt b.tt)))
      (CC b.tt ls)))
   l [] d
 let u (a:J) (e:W J) (l:d7) (d:ℕ):ac :=
  d7.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>AC)
   (fun b _ f g ih i h =>
    AA (AA (ih (b::i) (CA h b.s1)) AB (dO a b h f e i g (CA a.tt b.tt))) AB (AA
      (AA
       (let tt:=CB a.tt b.tt;
        AA (dA a b h f e i g tt) AC (CD tt ls))
       AC (CD b.tt ls))
      (dA a b h f e i g (CB a.tt b.tt))
      (CC b.tt ls)))
   l [] d
 let p (a:J) (e:W J) (l:d7) (d:ℕ):ac :=
  d7.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>AC)
   (fun b _ f g ih i h =>
    AA (ih (b::i) (CA h b.s1)) AB (let tt:=CA a.tt b.tt;
      AA (dO a b h f e i g tt) AC (CD tt ls)))
   l [] d
 let q (a:J) (e:W J) (l:d7) (d:ℕ):ac :=
  d7.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>AC)
   (fun b _ f g ih i h =>
    AA (AA (ih (b::i) (CA h b.s1)) AB (dO a b h f e i g (CA a.tt b.tt))) AB (AA
      (let tt:=CB a.tt b.tt;
       AA (dA a b h f e i g tt) AC (CD tt ls))
      AC (CD b.tt ls)))
   l [] d
 AA
  (d7.rec (motive:=fun _=>ac) AC
   (fun a _ _ j _ =>
    AA
     (d7.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>AC)
      (fun a _ _ j ih e d =>
       AA (ih (a::e) (CA d a.s1)) AB (AA
         (AA
          (u a e j d) (t a e j d) (CD a.tt ls))
         (m a e j d)
         (CC a.tt ls)))
      l1 [] 0)
     (AA (d7.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>AC)
       (fun a2 _ _ n ih e d =>
        AA (ih (a2::e) (CA d a2.s1)) AB (AA
          (q a2 e n d) (p a2 e n d) (CD a2.tt ls)))
       j [a] a.s1) AB (m a [] j 0))
     (CC a.tt ls))
   l1)
  (d7.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>AC)
   (fun a _ _ j ih e d =>
    AA (ih (a::e) (CA d a.s1)) AB (m a e j d))
   l1 [] 0)
  (CC ls 0)
def G4 (n m h e o ls pz:ℕ) (l:ℕ->ℕ->W J->ac) (ws:W J) (l1d:d7):ac :=
 AA
  (let ck (w:J):=CC (CB (sub pz w.c) h) h
   let drA:=E9 m h e pz l ws
   let drO:=F2 n m h e pz l ws
   let doA:=Bh m h e pz l ws
   let doO:=Bl n m h e pz l ws
   t8 ws 0 0 fun _ d =>
   Be (xor m d) ws
    (Bj pz h ws fun _ p=>w5 ls doA doO p)
    (fun v1 =>
     w5 ls
      (fun a _ b _ j f i k g tt =>
       AA (AA (drA a b j f i k g tt) (doA a (ck a) b (ck b) j f i k g tt) (CC b.tt v1))
        (doA a (ck a) b (ck b) j f i k g tt) (CC a.tt v1))
      (fun a _ b _ j f i k g tt =>
       AA (AA (drO a b j f i k g tt) (doO a (ck a) b (ck b) j f i k g tt) (CC b.tt v1))
        (doO a (ck a) b (ck b) j f i k g tt) (CC a.tt v1))
      l1d)
    (fun v1 v2 =>
     w5 ls
      (fun a _ b _ j f i k g tt =>
       AA (drA a b j f i k g tt)
        (AA (drA a b j f i k g tt) (doA a (ck a) b (ck b) j f i k g tt) (CC b.tt v2))
        (CC a.tt v1))
      (fun a _ b _ j f i k g tt =>
       AA (drO a b j f i k g tt)
        (AA (drO a b j f i k g tt) (doO a (ck a) b (ck b) j f i k g tt) (CC b.tt v2))
        (CC a.tt v1))
      l1d)
    (Am n m h e ls pz l ws l1d))
  (Bj pz h ws fun _ p =>
   w5 ls (o7 m h e pz AB l ws) (o8 n m h e pz AB l ws) p)
  (CC o m)
def I8 (j g e pz:ℕ) (s:ℕ->ℕ->W J->ac) (ws:W J)
  (a b:J) (u p:ℕ) (q t:W J) (k:d7) (tt:ℕ):ac :=
 let l:=CB a.lo b.lo
 let o:=CB a.hi b.hi
 let f:=xor l o
 let d:=CA u p
 AA AC
  (let i:=sub pz (CA (CB a.a b.nc) (CB b.a a.nc))
   AA AC
    (let h:=CB l f
    let n:=xor f h
    AA AC
     (AA AC
      (AA AC
       (j1 e tt l o h f n a b fun nw =>
        i6 t (k8 k) fun m=>i6 q m fun r =>
         AD (motive:=fun _=>ac) AC (fun i _=>s nw.tt i (nw::r)) (CE i 1))
       (n1 tt ws))
      (Q0 j h f n q t k))
     (AA (CC (CA d n) j) AB (CC (CA d h) j)))
    (CC (CB i g) g))
  (CC (CA d f) j)
def I9 (u j g e pz:ℕ) (s:ℕ->ℕ->W J->ac) (ws:W J)
  (a b:J) (v p:ℕ) (q t:W J) (k:d7) (tt:ℕ):ac :=
 let l:=CA a.lo b.lo
 let o:=CA a.hi b.hi
 let f:=xor l o
 let d:=CA v p
 AA AC
  (let i:=sub pz (CA (CB a.b b.nc) (CB b.b a.nc))
   AA AC
    (let h:=CB l f
    let n:=xor f h
    AA AC
     (AA AC
      (AA AC
       (j2 e tt l o h f n a b fun nw =>
        i6 t (k8 k) fun m=>i6 q m fun r =>
         AD (motive:=fun _=>ac) AC (fun i _=>s nw.tt i (nw::r)) (CE i 1))
       (n2 u tt ws))
      (Q0 j h f n q t k))
     (AA (CC (CA d n) j) AB (CC (CA d h) j)))
    (CC (CB i g) g))
  (CC (CA d f) j)
def Bc (zc s d g ls pz:ℕ) (v:ℕ->ℕ->W J->ac) (ws:W J) (l2:e6):ac :=
 let bOneG (z0:ac) (a b:J) (t l u n:ℕ) (o p:W J) (f:e6) (tt e x z1:ℕ):ac :=
  let i:=xor x z1
  let j:=CB x i
  let w:=CA (CA u n) j
  let z2 (q:ℕ) (k:J->W J->ac):ac :=
   AA AC
    (AA
     (j1 g tt x z1 j i q a b fun nw=>i6 p (l7 f) fun m=>i6 o m fun r=>k nw r)
     (j2 g tt x z1 j i q a b fun nw=>i6 p (l7 f) fun m=>i6 o m fun r=>k nw r)
     z0)
    (AA (n1 tt ws) (n2 zc tt ws) z0)
  AA
   (AA
    (AA AC
     (let y:=sub e b.c
      AA AC (z2 (xor i j) fun nw r=>AD (motive:=fun _=>ac) AC (fun y _=>v nw.tt y (nw::b::r)) (CE y 1)) (CC (CB y d) d))
     (CC (CA w b.s0) s))
    AB
    (AA AC
     (let z:=sub e a.c
      AA AC (z2 (xor i j) fun nw r=>AD (motive:=fun _=>ac) AC (fun z _=>v nw.tt z (nw::a::r)) (CE z 1)) (CC (CB z d) d))
     (CC (CA w a.s0) s)))
   AB
   (let h:=CA t l
    AA AC
     (let q:=xor i j
     AA AC
      (AA AC
       (z2 q fun nw r=>AD (motive:=fun _=>ac) AC (fun e _=>v nw.tt e (nw::r)) (CE e 1))
       (Aj s j i q o p f))
      (AA (CC (CA h q) s) AB (CC (CA h j) s)))
     (CC (CA h i) s))
 let za (a b:J) (t l u n:ℕ) (o p:W J) (f:e6) (tt:ℕ):ac :=
  let e:=sub pz (CA (CB a.a b.nc) (CB b.a a.nc))
  AA AC (bOneG AC a b t l u n o p f tt e (CB a.lo b.lo) (CB a.hi b.hi)) (CC (CB e d) d)
 let zb (a b:J) (t l u n:ℕ) (o p:W J) (f:e6) (tt:ℕ):ac :=
  let e:=sub pz (CA (CB a.b b.nc) (CB b.b a.nc))
  AA AC (bOneG AB a b t l u n o p f tt e (CA a.lo b.lo) (CA a.hi b.hi)) (CC (CB e d) d)
 A6 ls za zb l2
def K7 (i h e d g ls pz:ℕ) (f:ℕ->ℕ->W J->ac) (ws:W J) (j:d7):ac :=
 AA
  (w5 ls (fun a _ b _=>I8 h e d pz f ws a b)
          (fun a _ b _=>I9 i h e d pz f ws a b) j)
  (Bm ws fun _ l2=>Bc i h e d ls pz f ws l2)
  (CC g h)
def K8 (zb v d g ls pz:ℕ) (z:ac) (j:ℕ->ℕ->W J->ac) (ws:W J) (l2:e6):ac :=
 let bOneG (w:ac) (a b:J) (t i:ℕ) (o p:W J) (f:e6) (tt e h l:ℕ):ac :=
  let q:=xor h l;
  let n:=CA (CA t i) q;
   let u (k:J->W J->ac):ac :=
    AA AC
     (let x:=CB h q;
      let z0:=xor q x;
       AA
        (j1 g tt h l x q z0 a b fun nw =>
         i6 p (l7 f) fun m=>i6 o m fun r=>k nw r)
        (j2 g tt h l x q z0 a b fun nw =>
         i6 p (l7 f) fun m=>i6 o m fun r=>k nw r)
        w)
     (AA (n1 tt ws) (n2 zb tt ws) w)
   AA (AA (AA (let s:=sub (sub e a.c) b.c;
     AA AC
      (u fun nw r =>
       AA
        (j tt s (nw::a::b::r))
        (AA AC (j tt s (nw::a::b::r)) (l4 v (nw::a::b::r)))
        z)
      (CC (CB s d) d)) AB (AA AC
     (let z1:=sub e b.c;
      AA AC (u fun nw r=>j tt z1 (nw::b::r)) (CC (CB z1 d) d))
     (CC (CA n b.s1) v))) AB (AA AC
     (let z2:=sub e a.c;
      AA AC (u fun nw r=>j tt z2 (nw::a::r)) (CC (CB z2 d) d))
     (CC (CA n a.s1) v))) AB (AA AC (u fun nw r=>j tt e (nw::r)) (CC n v))
 let y (a b:J) (t i _ _:ℕ) (o p:W J) (f:e6) (tt:ℕ):ac :=
  let e:=sub pz (CA (CB a.a b.nc) (CB b.a a.nc));
   AA AC
    (let h:=CB a.lo b.lo;let l:=CB a.hi b.hi;
     bOneG AC a b t i o p f tt e h l)
    (CC (CB e d) d)
 let za (a b:J) (t i _ _:ℕ) (o p:W J) (f:e6) (tt:ℕ):ac :=
  let e:=sub pz (CA (CB a.b b.nc) (CB b.b a.nc));
   AA AC
    (let h:=CA a.lo b.lo;let l:=CA a.hi b.hi;
     bOneG AB a b t i o p f tt e h l)
    (CC (CB e d) d)
 A6 ls y za l2
def S6 (j i k g e nk:ℕ) (f:ℕ->ℕ->W J->ac) (ls pz:ℕ) (ws:W J):ac:=let sz:=g9 ws;let d:=CF nk;AA (AA AC (T4 ws fun h l0=>AA AC (AA (S2 j k g e d sz ls pz f ws l0 [] 0) (J4 j k g e ls pz f ws l0 [] 0) (CC sz (CF d))) (CC h k)) (CD sz (CF d))) AB (v3 i ws)
def T1 (h l j g f nk:ℕ) (i k:ℕ->ℕ->W J->ac) (ls pz:ℕ) (ws:W J):ac:=let sz:=g9 ws;let e:=CF nk;AA (AA AC (AA (AA (AA (Bm ws fun d l2=>AA (C7 h j g d ls pz AB i ws ws []) AB (K8 h j g f ls pz (CC (CF (CF sz)) e) k ws l2)) (Ay ws fun d l1d=>AA (C7 h j g d ls pz AB i ws ws []) AB (G4 h j g f d ls pz k ws l1d)) (CC (CF sz) e)) (Ay ws fun d m=>AA (C7 h j g d ls pz AC i ws ws []) AB (K7 h j g f d ls pz k ws m)) (CC sz e)) (T4 ws fun d l0=>AA AC (J4 h j g f ls pz i ws l0 [] 0) (CC d j)) (CC sz (CF e))) (CD sz (CF e))) AB (v3 l ws)
def w4 (h d f i g:ℕ):ℕ->(ℕ->ℕ->W J->ac)×(ℕ->ℕ->W J->ac):=let e:=CG g 4;AD (motive:=fun _=>(ℕ->ℕ->W J->ac)×(ℕ->ℕ->W J->ac)) (fun _ _ ws=>v3 d ws,fun _ _ ws=>v3 d ws) (fun k ih=>AD (motive:=fun _=>(ℕ->ℕ->W J->ac)×(ℕ->ℕ->W J->ac)) (fun _ _ ws=>v5 AC d f ws,fun _ _ ws=>v5 AB d f ws) (fun k1 _=>AD (motive:=fun _=>(ℕ->ℕ->W J->ac)×(ℕ->ℕ->W J->ac)) (fun _ _ ws=>y4 AC h d f ws,fun _ _ ws=>y4 AB h d f ws) (fun k2 _=>Prod.rec (motive:=fun _=>(ℕ->ℕ->W J->ac)×(ℕ->ℕ->W J->ac)) (fun ih0 ih1=>(S6 h d i g e (CF (CF k2)) ih0,T1 h d i g e (CF (CF k2)) ih0 ih1)) ih) k1) k)
def k4 (g d e h f:ℕ) (k:ℕ) (nb:ac) (ls pz:ℕ) (ws:W J):ac:=if nb then (w4 g d e h f k).2 ls pz ws else (w4 g d e h f k).1 ls pz ws
lemma Q8 (f e g h d k:ℕ) :
  w4 f e g h d (k+3) =
   (S6 f e h d (CG d 4) (k+2)
    (w4 f e g h d (k+2)).1,
    T1 f e h d (CG d 4) (k+2)
    (w4 f e g h d (k+2)).1
    (w4 f e g h d (k+2)).2):=by
 rfl
def A9 (d:ℕ) (chkT chkS:ac) (ls pz:ℕ) (c:W J):W i1:=if chkT then (if CC (d4 AC c) d then [⟨ls,pz,c⟩] else []) else if chkS then (if l4 d c then [⟨ls,pz,c⟩] else []) else [⟨ls,pz,c⟩]
def j9 (v g f:ℕ) (d:ac) (e sz ls pz:ℕ) (ws:W J)
  (a b:J) (sa sb pmCut:ℕ) (r u:W J) (h:ac):W i1 :=
 let tt:=if h then CA a.tt b.tt else CB a.tt b.tt
 if !i4 ls a.tt b.tt tt then [] else
 let l:=if h then sub pz (CA (CB a.b b.nc) (CB b.b a.nc))
       else sub pz (CA (CB a.a b.nc) (CB b.a a.nc))
 if !CC (CB l f) f then [] else
 if !(if h then n2 v tt ws else n1 tt ws) then [] else
 let x:=if h then CB a.a b.a else CA a.a b.a
 let y:=if h then CA a.b b.b else CB a.b b.b
 let zc:=CA x y
 let k:=CG f 4
 let znc:=xor k zc
 let p:=if h then CA a.lo b.lo else CB a.lo b.lo
 let q:=if h then CA a.hi b.hi else CB a.hi b.hi
 let m:=xor p q
 let j:=CB p m
 let n:=xor m j
 let nw:J:=⟨tt,p,q,j,m,n,x,y,zc,znc⟩
 let other:=CA pmCut (d4 d u)
 let i:=CA other (if d then m else j)
 (if CD (sub sz 1) e&&CC i g &&
   (!(d&&CC sz e)||(CC (CA other j) g||CC (CA other n) g))
  then A9 g AC (d&&CC sz e) tt l (nw::r) else []) ++
 (let t:=sub l a.c
  if CD sz e&&CC (CB t f) f &&
   ((d&&CC sz e)||CC (CA i sa) g) &&
   (!(d&&CC (CF sz) e)||B2 g other j n a.s0 a.a0)
  then A9 g (d&&CC sz e) (d&&CC (CF sz) e) tt t (nw::a::r) else []) ++
 (let s:=sub l b.c
  if CD sz e&&CC (CB s f) f &&
   ((d&&CC sz e)||CC (CA i sb) g) &&
   (!(d&&CC (CF sz) e)||B2 g other j n b.s0 b.a0)
  then A9 g (d&&CC sz e) (d&&CC (CF sz) e) tt s (nw::b::r) else []) ++
 (let o:=sub (sub l a.c) b.c
  if CD (CF sz) e&&CC (CB o f) f
  then A9 g (d&&CC (CF sz) e) (d&&CC (CF (CF sz)) e) tt o (nw::a::b::r) else [])
def k5 (h i f:ℕ) (d:ac) (e sz ls pz:ℕ) (ws:W J) (a:J) (sa:ℕ) (j:W J) :
  W J->W J->ℕ->W i1
 | [],_,_=>[]
 | b::g,k,pmCut =>
  let sb:=e7 d b
  let r:=e5 j k g
  j9 h i f d e sz ls pz ws a b sa sb pmCut r g AC ++
  j9 h i f d e sz ls pz ws a b sa sb pmCut r g AB ++
  k5 h i f d e sz ls pz ws a sa j g (b::k) (CA pmCut sb)
def i5 (g i f:ℕ) (d:ac) (e sz ls pz:ℕ) (ws:W J):W J->W J->ℕ->W i1
 | [],_,_=>[]
 | a::DM,h,preCut =>
  let sa:=e7 d a
  k5 g i f d e sz ls pz ws a sa h DM [] preCut ++
  i5 g i f d e sz ls pz ws DM (a::h) (CA preCut sa)
def F7 (h g d:ℕ) (e sz ls pz:ℕ) (ws:W J) (a:J) (f:ℕ) (r k:W J):W i1 :=
 let tt:=xor h a.tt
 if !B1 ls a.tt tt then [] else
 let i:=sub pz a.c
 if !CC (CB i d) d then [] else
 if !t9 h tt ws then [] else
 let l:=xor g a.lo
 let m:=xor g a.hi
 let nw:J:=⟨tt,l,m,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩
 let baseZ0:=CA (CA f (d4 AC k)) a.a0
 (if CD sz e&&CC baseZ0 g then [⟨tt,i,nw::r⟩] else []) ++
 (let j:=sub i a.c
  if CD (CF sz) e&&CC (CB j d) d&&CC (CA baseZ0 a.s0) g
  then [⟨tt,j,nw::a::r⟩] else [])
def v6 (g i f:ℕ) (e sz ls pz:ℕ) (ws:W J):W J->W J->ℕ->W i1
 | [],_,_=>[]
 | a::DN,h,d =>
  F7 g i f e sz ls pz ws a d (h.reverse++DN) DN ++
  v6 g i f e sz ls pz ws DN (a::h) (CA d a.s0)
def v4 (f g e nk:ℕ) (p:ac×i1):W (ac×i1) :=
 let sz:=g9 p.2.ws
 let d:=CF nk
 if !p.1||CC sz (CF d) then
  if CC (d4 AC p.2.ws) g then
   (i5 f g e AC d sz p.2.ls p.2.pz p.2.ws p.2.ws [] 0).map (fun s=>(AC,s))
  else []
 else
  (i5 f g e AB d sz p.2.ls p.2.pz p.2.ws p.2.ws [] 0).map (fun s=>(AB,s)) ++
  (v6 f g e d sz p.2.ls p.2.pz p.2.ws p.2.ws [] 0).map (fun s=>(AC,s))
lemma m2 {α:Type} (c:ac) (l:W α) (f:α->ac) :
  (if c=AB then l else []).any f=(c&&l.any f):=by
 cases c<;>simp
lemma m3 (d:ℕ) (chkT chkS:ac) (ls pz:ℕ) (c:W J) (f:i1->ac) :
  (A9 d chkT chkS ls pz c).any f =
   if chkT then (CC (d4 AC c) d&&f ⟨ls,pz,c⟩)
   else if chkS then (l4 d c&&f ⟨ls,pz,c⟩)
   else f ⟨ls,pz,c⟩:=by
 unfold A9;cases chkT<;>cases chkS<;>cases CC (d4 AC c) d<;>cases l4 d c<;>simp
lemma Q2 (nw a b:J) (e f d:W J) :
  d4 AC (nw::a::b::e5 e f d) =
   CA (a9 (e.reverse++a::(f.reverse++b::d))) nw.s0:=by
 simp only[e5,m4,n8,z9,Ao,e7,i8];apply aw;intro r;simp only[au]
 cases nw.s0.testBit r<;>cases a.s0.testBit r<;>cases b.s0.testBit r <;>
 cases (d4 AC e).testBit r<;>cases (d4 AC f).testBit r<;>cases (d4 AC d).testBit r<;>rfl
lemma z6 (nw a:J) (e f d:W J) :
  d4 AC (nw::a::e5 e f d) =
   CA (CA (CA (CA (a9 e) (a9 f)) (a9 d)) nw.s0) a.s0:=by
 simp only[e5,m4,n8,z9,Ao,e7,i8];apply aw;intro r;simp only[au]
 cases nw.s0.testBit r<;>cases a.s0.testBit r <;>
 cases (d4 AC e).testBit r<;>cases (d4 AC f).testBit r<;>cases (d4 AC d).testBit r<;>rfl
lemma Zz (o l e d ls pz:ℕ) (j:ℕ->ℕ->W J->ac)
  (ws:W J) (a b:J) (k:ℕ) (m n f:W J) :
  (AA AC
   (J0 l e (CG e 4) pz j ws a b k (a9 f) m n (r0 f) (CB a.tt b.tt))
   (i4 ls a.tt b.tt (CB a.tt b.tt))) =
  (j9 o l e AC d (CF d) ls pz ws a b a.s0 b.s0 k (e5 m n f) f AC).any
   (fun s=>j s.ls s.pz s.ws):=by
 unfold J0 j1 j9 e5;simp only[g4,k6,Af,m4,al,ae,↓reduceIte];have hble0:CD (sub (CF d) 1) d=AB:=ble_eq.mpr (by change d.succ - 1<=d;omega)
 have i:CD (CF d) d=AC:=by
  cases h:CD (CF d) d
  . rfl
  . have:=ble_eq.mp h;omega
 have g:CD (CF (CF d)) d=AC:=by
  cases h:CD (CF (CF d)) d
  . rfl
  . have:=ble_eq.mp h;omega
 cases i4 ls a.tt b.tt (CB a.tt b.tt)
 . simp
 . simp only[↓reduceIte,ai,ae]
   cases CC (CA (CA k (d4 AC f)) (CB (CB a.lo b.lo) (xor (CB a.lo b.lo) (CB a.hi b.hi)))) l
   . cases CC (CB (sub pz (CA (CB a.a b.nc) (CB b.a a.nc))) e) e <;>
     cases n1 (CB a.tt b.tt) ws<;>simp[i,g]
   . simp only[↓reduceIte]
     cases CC (CB (sub pz (CA (CB a.a b.nc) (CB b.a a.nc))) e) e
     . simp
     . simp only[↓reduceIte,ai,ae]
       cases n1 (CB a.tt b.tt) ws<;>simp[i,g,m3]
lemma aH (g m e d ls pz:ℕ) (k:ℕ->ℕ->W J->ac)
  (ws:W J) (a b:J) (l:ℕ) (n o f:W J) :
  (AA AC
   (J3 g m e (CG e 4) pz k ws a b l (a9 f) n o (r0 f) (CA a.tt b.tt))
   (i4 ls a.tt b.tt (CA a.tt b.tt))) =
  (j9 g m e AC d (CF d) ls pz ws a b a.s0 b.s0 l (e5 n o f) f AB).any
   (fun s=>k s.ls s.pz s.ws):=by
 unfold J3 j2 j9 e5;simp only[g4,k6,Af,m4,al,ae,↓reduceIte];have hble0:CD (sub (CF d) 1) d=AB:=ble_eq.mpr (by change d.succ - 1<=d;omega)
 have j:CD (CF d) d=AC:=by
  cases h:CD (CF d) d
  . rfl
  . have:=ble_eq.mp h;omega
 have i:CD (CF (CF d)) d=AC:=by
  cases h:CD (CF (CF d)) d
  . rfl
  . have:=ble_eq.mp h;omega
 cases i4 ls a.tt b.tt (CA a.tt b.tt)
 . simp
 . simp only[↓reduceIte,ai,ae]
   cases CC (CA (CA l (d4 AC f)) (CB (CA a.lo b.lo) (xor (CA a.lo b.lo) (CA a.hi b.hi)))) m
   . cases CC (CB (sub pz (CA (CB a.b b.nc) (CB b.b a.nc))) e) e <;>
     cases n2 g (CA a.tt b.tt) ws<;>simp[j,i]
   . simp only[↓reduceIte]
     cases CC (CB (sub pz (CA (CB a.b b.nc) (CB b.b a.nc))) e) e
     . simp
     . simp only[↓reduceIte,ai,ae]
       cases n2 g (CA a.tt b.tt) ws<;>simp[j,i,m3]
lemma R2 (i l d e ls pz:ℕ) (f:ℕ->ℕ->W J->ac) (ws:W J) :
  ∀ m g n,
   J4 i l d (CG d 4) ls pz f ws (r0 m) g n =
    (i5 i l d AC e (CF e) ls pz ws m g n).any (fun s=>f s.ls s.pz s.ws):=by
 have o:∀ a g m k j,
   n6.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>AC)
    (fun b p h ih2 k j =>
     AA (AA (ih2 (b::k) (CA j b.s0)) AB (i0 (CA a.tt b.tt) fun tt=>AA AC (J3 i l d (CG d 4) pz f ws a b j p g k h tt) (i4 ls a.tt b.tt tt))) AB (i0 (CB a.tt b.tt) fun tt=>AA AC (J0 l d (CG d 4) pz f ws a b j p g k h tt) (i4 ls a.tt b.tt tt)))
    (r0 m) k j =
   (k5 i l d AC e (CF e) ls pz ws a a.s0 g m k j).any (fun s=>f s.ls s.pz s.ws):=by
  intro a g m;induction m with
  | nil=>intro _ _;rfl
  | cons b h ih =>
   intro k j;change AA (motive:=fun _=>ac) (AA (motive:=fun _=>ac) _ AB (i0 (CA a.tt b.tt) fun tt=>AA AC (J3 i l d (CG d 4) pz f ws a b j (a9 h) g k (r0 h) tt) (i4 ls a.tt b.tt tt))) AB (i0 (CB a.tt b.tt) fun tt=>AA AC (J0 l d (CG d 4) pz f ws a b j (a9 h) g k (r0 h) tt) (i4 ls a.tt b.tt tt))=_;rw[e9,e9,ih];simp only[k5,e7,aq];rw[Bool.or_assoc];congr 1
   . rw[f3];simpa only[e5,bd] using Zz i l d e ls pz f ws a b j g k h
   . congr 1;rw[f3];simpa only[e5,bd] using aH i l d e ls pz f ws a b j g k h
 intro m;induction m with
 | nil=>intro _ _;rfl
 | cons a q ih =>
  intro g n
  conv_lhs=>unfold J4
  change AA (motive:=fun _=>ac) (J4 i l d (CG d 4) ls pz f ws (r0 q) (a::g) (CA n a.s0)) AB _=_;rw[e9,ih];simp only[i5,e7,aq];congr 1;exact o a g q [] n
lemma Gg (h o d e sz ls pz:ℕ) (l:ℕ->ℕ->W J->ac) (ws:W J)
  (y:sz<=e) :
  ∀ r i n,
   S2 h o d (CG d 4) e sz ls pz l ws (r0 r) i n =
    (i5 h o d AC e sz ls pz ws r i n).any (fun s=>l s.ls s.pz s.ws):=by
 have x:CD (sub sz 1) e=AB:=ble_eq.mpr (by change sz - 1<=e;omega);have w:CD sz e=AB:=ble_eq.mpr y
 have v:∀ (g:ac) (a b:J) (j:ℕ) (i k f:W J),
   (AA AC
    (i0 (sub pz (if g then CA (CB a.b b.nc) (CB b.b a.nc) else CA (CB a.a b.nc) (CB b.a a.nc))) fun m =>
     AA AC
      (i0 (if g then CA a.lo b.lo else CB a.lo b.lo) fun p =>
       i0 (if g then CA a.hi b.hi else CB a.hi b.hi) fun q =>
        F8 h o d (CG d 4) e sz pz l ws g a b j (a9 f) i k (r0 f)
         (if g then CA a.tt b.tt else CB a.tt b.tt) m p q)
      (CC (CB m d) d))
    (i4 ls a.tt b.tt (if g then CA a.tt b.tt else CB a.tt b.tt))) =
   (j9 h o d AC e sz ls pz ws a b a.s0 b.s0 j (e5 i k f) f g).any (fun s=>l s.ls s.pz s.ws):=by
  intro g a b j i k f;unfold F8 j1 j2 j9 e5
  simp only[f3,g4,A8,k6,Af,m4,x,w,
   al,ak,aj,an,ao,ap]
  cases g<;>simp only[↓reduceIte,ae]
  . cases i4 ls a.tt b.tt (CB a.tt b.tt)
    . simp
    . simp only[↓reduceIte,ai,ae]
      cases CC (CB (sub pz (CA (CB a.a b.nc) (CB b.a a.nc))) d) d
      . simp
      . simp only[↓reduceIte,ai,ae]
        cases n1 (CB a.tt b.tt) ws
        . simp
        . simp only[↓reduceIte,ai,ae,aq,m2,m3,Bool.or_assoc];have hd:∀ (b1 c:ac),(if b1=AB then c else AC)=(b1&&c):=by intro b1 c;cases b1<;>simp
          simp only[hd,BC];congr 1;congr 1
          . rw[BA]
          . congr 1
            . rw[BA]
  . cases i4 ls a.tt b.tt (CA a.tt b.tt)
    . simp
    . simp only[↓reduceIte,ai,ae]
      cases CC (CB (sub pz (CA (CB a.b b.nc) (CB b.b a.nc))) d) d
      . simp
      . simp only[↓reduceIte,ai,ae]
        cases n2 h (CA a.tt b.tt) ws
        . simp
        . simp only[↓reduceIte,ai,ae,aq,m2,m3,Bool.or_assoc];have hd:∀ (b1 c:ac),(if b1=AB then c else AC)=(b1&&c):=by intro b1 c;cases b1<;>simp
          simp only[hd,BC];congr 1;congr 1
          . rw[BA]
          . congr 1
            . rw[BA]
 intro r;induction r with
 | nil=>intro _ _;rfl
 | cons a u ih =>
  intro i n
  conv_lhs=>unfold S2
  change AA (motive:=fun _=>ac) (S2 h o d (CG d 4) e sz ls pz l ws (r0 u) (a::i) (CA n a.s0)) AB _=_;rw[e9,ih];simp only[i5,e7,aq];congr 1;clear ih
  have z:∀ rem2 k j,
    n6.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>AC)
     (fun b t f ih2 k j =>
      AA (AA (ih2 (b::k) (CA j b.s0)) AB (i0 (CA a.tt b.tt) fun tt =>
        AA AC
         (i0 (sub pz (CA (CB a.b b.nc) (CB b.b a.nc))) fun m =>
          AA AC
           (i0 (CA a.lo b.lo) fun p=>i0 (CA a.hi b.hi) fun q =>
            F8 h o d (CG d 4) e sz pz l ws AB a b j t i k f tt m p q)
           (CC (CB m d) d))
         (i4 ls a.tt b.tt tt))) AB (i0 (CB a.tt b.tt) fun tt =>
        AA AC
         (i0 (sub pz (CA (CB a.a b.nc) (CB b.a a.nc))) fun m =>
          AA AC
           (i0 (CB a.lo b.lo) fun p=>i0 (CB a.hi b.hi) fun q =>
            F8 h o d (CG d 4) e sz pz l ws AC a b j t i k f tt m p q)
           (CC (CB m d) d))
         (i4 ls a.tt b.tt tt)))
     (r0 rem2) k j =
    (k5 h o d AC e sz ls pz ws a a.s0 i rem2 k j).any (fun s=>l s.ls s.pz s.ws):=by
   intro rem2;induction rem2 with
   | nil=>intro _ _;rfl
   | cons b f ih2 =>
    intro k j;change AA (motive:=fun _=>ac) (AA (motive:=fun _=>ac) _ AB (i0 (CA a.tt b.tt) _)) AB (i0 (CB a.tt b.tt) _)=_;rw[e9,e9,ih2];simp only[k5,e7,aq,bd];congr 1
    . rw[f3];have hF:=v AC a b j i k f;simp only[ae,↓reduceIte,e5] at hF;exact hF
    . congr 1;rw[f3];have hT:=v AB a b j i k f;simp only[↓reduceIte,e5] at hT;exact hT
  exact z u [] n
lemma Aq (i l e j f sz ls pz:ℕ) (d:ac)
  (k:ℕ->ℕ->W J->ac) (ws:W J)
  (t:sz<=f) (u:d=CD (CF sz) f) :
  ∀ o g,
   C7 i l e j ls pz d k ws o g=AB ->
    (v6 i l e f sz ls pz ws o g (a9 g)).any (fun s=>k s.ls s.pz s.ws)=AB:=by
 have p:CD sz f=AB:=ble_eq.mpr t;intro o;induction o with
 | nil=>intro _ h;cases h
 | cons a m ih =>
  intro g h;change AA (motive:=fun _=>ac) (C7 i l e j ls pz d k ws m (a::g)) AB _=AB at h;rw[e9,af] at h;simp only[v6,aq,af];rcases h with h1 | h2
  . left;unfold F7;simp only[Bf,g4,k6,m4] at h1
    by_cases hw:CC (CA j a.s1) l=AB
    . simp only[hw,↓reduceIte] at h1
      by_cases hp:B1 ls a.tt (xor i a.tt)=AB
      . simp only[hp,↓reduceIte] at h1
        by_cases hg:CC (CB (sub pz a.c) e) e=AB
        . simp only[hg,↓reduceIte] at h1
          by_cases hf:t9 i (xor i a.tt) ws=AB
          . simp only[hf,↓reduceIte,A8,af] at h1
            simp only[hp,hg,hf,ai,ae,↓reduceIte,aq,
             m2,List.any_cons,bc,bq,p,ak,
             <- u,m4,af]
            rcases h1 with hd | hk
            . left
              by_cases hb:CC (CA (CA (d4 AC g) (d4 AC m)) a.a0) l=AB
              . simp only[hb,↓reduceIte] at hd;exact ag.mpr ⟨hb,hd⟩
              . simp only[hb] at hd;cases hd
            . right
              by_cases ha:d=AB
              . simp only[ha,↓reduceIte] at hk
                by_cases n:CC (CB (sub (sub pz a.c) a.c) e) e=AB
                . simp only[n,↓reduceIte] at hk
                  by_cases q:CC (CA (CA (CA (d4 AC g) (d4 AC m)) a.a0) a.s0) l=AB
                  . simp only[q,↓reduceIte] at hk;exact ag.mpr ⟨ag.mpr ⟨ag.mpr ⟨ha,n⟩,q⟩,hk⟩
                  . simp only[q] at hk;cases hk
                . simp only[n] at hk;cases hk
              . simp only[ha] at hk;cases hk
          . simp only[hf] at h1;cases h1
        . simp only[hg] at h1;cases h1
      . simp only[hp] at h1;cases h1
    . simp only[hw] at h1;cases h1
  . right
    have r:a9 (a::g)=CA (a9 g) a.s0:=by
     change a.s0|||a9 g=a9 g|||a.s0;exact bl _ _
    rw[<- r];exact ih (a::g) h2
abbrev H9 (doAnd doOr:J->J->ℕ->ℕ->ℕ->ℕ->W J->W J->e6->ℕ->ac) (a:J) (pre:W J) (l:e6) (mid:W J) (DI DJ:ℕ):ac :=
 e6.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>AC)
  (fun b DH DG DN ih mid DI DJ =>
   AA (AA (ih (b::mid) (CA DI b.s1) (CA DJ b.s0)) AB (i0 (CA a.tt b.tt) fun tt=>doOr a b DI DH DJ DG pre mid DN tt)) AB (i0 (CB a.tt b.tt) fun tt=>doAnd a b DI DH DJ DG pre mid DN tt)) l mid DI DJ
abbrev O3 (ls:ℕ) (doAnd doOr:J->J->ℕ->ℕ->ℕ->ℕ->W J->W J->e6->ℕ->ac) (a:J) (pre:W J) (l:e6) (mid:W J) (DI DJ:ℕ):ac :=
 e6.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>AC)
  (fun b DH DG DN ih mid DI DJ =>
   AA (ih (b::mid) (CA DI b.s1) (CA DJ b.s0)) AB (AA
    (i0 (CA a.tt b.tt) fun tt=>AA (doOr a b DI DH DJ DG pre mid DN tt) AC (CD tt ls))
    (AA (i0 (CA a.tt b.tt) fun tt=>doOr a b DI DH DJ DG pre mid DN tt) AB (i0 (CB a.tt b.tt) fun tt=>doAnd a b DI DH DJ DG pre mid DN tt))
    (CC b.tt ls))) l mid DI DJ
abbrev O2 (ls:ℕ) (doAnd doOr:J->J->ℕ->ℕ->ℕ->ℕ->W J->W J->e6->ℕ->ac) (a:J) (pre:W J) (l:e6) (mid:W J) (DI DJ:ℕ):ac :=
 e6.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>AC)
  (fun b DH DG DN ih mid DI DJ =>
   AA (AA (ih (b::mid) (CA DI b.s1) (CA DJ b.s0)) AB (i0 (CA a.tt b.tt) fun tt=>doOr a b DI DH DJ DG pre mid DN tt)) AB (AA
    (AA (i0 (CB a.tt b.tt) fun tt=>AA (doAnd a b DI DH DJ DG pre mid DN tt) AC (CD tt ls)) AC (CD b.tt ls))
    (i0 (CB a.tt b.tt) fun tt=>doAnd a b DI DH DJ DG pre mid DN tt) (CC b.tt ls))) l mid DI DJ
abbrev L4 (ls:ℕ) (doOr:J->J->ℕ->ℕ->ℕ->ℕ->W J->W J->e6->ℕ->ac) (a:J) (pre:W J) (l:e6) (mid:W J) (DI DJ:ℕ):ac :=
 e6.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>AC)
  (fun b DH DG DN ih mid DI DJ =>
   AA (ih (b::mid) (CA DI b.s1) (CA DJ b.s0)) AB (i0 (CA a.tt b.tt) fun tt=>AA (doOr a b DI DH DJ DG pre mid DN tt) AC (CD tt ls))) l mid DI DJ
abbrev L2 (ls:ℕ) (doAnd doOr:J->J->ℕ->ℕ->ℕ->ℕ->W J->W J->e6->ℕ->ac) (a:J) (pre:W J) (l:e6) (mid:W J) (DI DJ:ℕ):ac :=
 e6.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>AC)
  (fun b DH DG DN ih mid DI DJ =>
   AA (AA (ih (b::mid) (CA DI b.s1) (CA DJ b.s0)) AB (i0 (CA a.tt b.tt) fun tt=>doOr a b DI DH DJ DG pre mid DN tt)) AB (AA (i0 (CB a.tt b.tt) fun tt=>AA (doAnd a b DI DH DJ DG pre mid DN tt) AC (CD tt ls)) AC (CD b.tt ls))) l mid DI DJ
abbrev T6 (doAnd doOr:J->J->ℕ->ℕ->ℕ->ℕ->W J->W J->e6->ℕ->ac) (l:e6) (pre:W J) (DE DF:ℕ):ac :=
 e6.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>AC)
  (fun a _ _ DM ih pre DE DF=>AA (ih (a::pre) (CA DE a.s1) (CA DF a.s0)) AB (H9 doAnd doOr a pre DM [] DE DF)) l pre DE DF
abbrev T7 (ls:ℕ) (doAnd doOr:J->J->ℕ->ℕ->ℕ->ℕ->W J->W J->e6->ℕ->ac) (l:e6) (pre:W J) (DE DF:ℕ):ac :=
 e6.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>AC)
  (fun a _ _ DM ih pre DE DF =>
   AA (ih (a::pre) (CA DE a.s1) (CA DF a.s0)) AB (AA
    (AA (O2 ls doAnd doOr a pre DM [] DE DF) (O3 ls doAnd doOr a pre DM [] DE DF) (CD a.tt ls))
    (H9 doAnd doOr a pre DM [] DE DF) (CC a.tt ls))) l pre DE DF
abbrev T8 (ls:ℕ) (doAnd doOr:J->J->ℕ->ℕ->ℕ->ℕ->W J->W J->e6->ℕ->ac) (l:e6) (pre:W J) (DE DF:ℕ):ac :=
 e6.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>AC)
  (fun a2 _ _ rest2 ih pre DE DF =>
   AA (ih (a2::pre) (CA DE a2.s1) (CA DF a2.s0)) AB (AA (L2 ls doAnd doOr a2 pre rest2 [] DE DF) (L4 ls doOr a2 pre rest2 [] DE DF) (CD a2.tt ls))) l pre DE DF
lemma R5 (v z o k sz ls pz:ℕ) (r:ℕ->ℕ->W J->ac) (ws:W J)
  (p u:J->J->ℕ->ℕ->ℕ->ℕ->W J->W J->e6->ℕ->ac)
  (z1:∀ a b d e f,
   ws=d.reverse++a::(e.reverse++b::f) ->
   i4 ls a.tt b.tt (CB a.tt b.tt)=AB ->
   p a b (CA (c0 d) (c0 e)) (c0 f) (CA (a9 d) (a9 e)) (a9 f) d e (f4 f) (CB a.tt b.tt)=AB ->
   (j9 v z o AB k sz ls pz ws a b a.s1 b.s1 (CA (c0 d) (c0 e)) (e5 d e f) f AC).any (fun s=>r s.ls s.pz s.ws)=AB)
  (zf:∀ a b d e f,
   ws=d.reverse++a::(e.reverse++b::f) ->
   i4 ls a.tt b.tt (CA a.tt b.tt)=AB ->
   u a b (CA (c0 d) (c0 e)) (c0 f) (CA (a9 d) (a9 e)) (a9 f) d e (f4 f) (CA a.tt b.tt)=AB ->
   (j9 v z o AB k sz ls pz ws a b a.s1 b.s1 (CA (c0 d) (c0 e)) (e5 d e f) f AB).any (fun s=>r s.ls s.pz s.ws)=AB) :
  A6 ls p u (f4 ws)=AB ->
   (i5 v z o AB k sz ls pz ws ws [] 0).any (fun s=>r s.ls s.pz s.ws)=AB:=by
 have m:∀ (x:J) (xs:W J),CA (c0 xs) x.s1=c0 (x::xs):=fun x xs=>by
  change c0 xs|||x.s1=x.s1|||c0 xs;exact bl _ _
 have t:∀ (x:J) (xs:W J),CA (a9 xs) x.s0=a9 (x::xs):=fun x xs=>by
  change a9 xs|||x.s0=x.s0|||a9 xs;exact bl _ _
 have j:∀ (d e:W J) (b:J),CA (CA (c0 d) (c0 e)) b.s1=CA (c0 d) (c0 (b::e)):=fun d e b=>by
  change (c0 d|||c0 e)|||b.s1=c0 d|||(b.s1|||c0 e);rw[bk,bl (c0 e) b.s1]
 have q:∀ (d e:W J) (b:J),CA (CA (a9 d) (a9 e)) b.s0=CA (a9 d) (a9 (b::e)):=fun d e b=>by
  change (a9 d|||a9 e)|||b.s0=a9 d|||(b.s0|||a9 e);rw[bk,bl (a9 e) b.s0]
 have i:∀ x y:ℕ,CD x y=AC->y < x:=by
  intro x y h;by_contra zr;have:=ble_eq.mpr (cy zr);rw[this] at h;cases h
 unfold A6;dsimp only
 have zd:∀ a d g e,
   ws=d.reverse++a::(e.reverse++g) ->
   (ls=0\/a.tt=ls) ->
   H9 p u a d (f4 g) e (CA (c0 d) (c0 e)) (CA (a9 d) (a9 e))=AB ->
   (k5 v z o AB k sz ls pz ws a a.s1 d g e (CA (c0 d) (c0 e))).any (fun s=>r s.ls s.pz s.ws)=AB:=by
  intro a d g;induction g with
  | nil=>intro _ _ _ h;cases h
  | cons b f ih =>
   intro e l zl h;change AA (motive:=fun _=>ac) (AA (motive:=fun _=>ac) _ AB (i0 (CA a.tt b.tt) fun tt=>u a b (CA (c0 d) (c0 e)) (c0 f) (CA (a9 d) (a9 e)) (a9 f) d e (f4 f) tt)) AB (i0 (CB a.tt b.tt) fun tt=>p a b (CA (c0 d) (c0 e)) (c0 f) (CA (a9 d) (a9 e)) (a9 f) d e (f4 f) tt)=AB at h;rw[e9,e9,f3,f3,af,af] at h;simp only[k5,e7,aq,af];rcases h with h1 | h2 | h3
   . left;left;exact z1 a b d e f l (o4 _ _ _ _ |>.mpr (by tauto)) h1
   . left;right;exact zf a b d e f l (o4 _ _ _ _ |>.mpr (by tauto)) h2
   . right;rw[j,q] at h3;rw[j];exact ih (b::e) (by simpa[be,bd] using l) zl h3
 have zs:∀ a d g e,
   ws=d.reverse++a::(e.reverse++g) ->
   O3 ls p u a d (f4 g) e (CA (c0 d) (c0 e)) (CA (a9 d) (a9 e))=AB ->
   (k5 v z o AB k sz ls pz ws a a.s1 d g e (CA (c0 d) (c0 e))).any (fun s=>r s.ls s.pz s.ws)=AB:=by
  intro a d g;induction g with
  | nil=>intro _ _ h;cases h
  | cons b f ih =>
   intro e l h;change AA (motive:=fun _=>ac) _ AB _=AB at h;rw[e9,af] at h;simp only[k5,e7,aq,af];rcases h with h1 | h2
   . simp only[f3,g4,A8] at h1
     by_cases za:CC b.tt ls=AB
     . simp only[za,↓reduceIte,af] at h1;have zp:b.tt=ls:=beq_eq.mp za;rcases h1 with ha1 | ho1
       . left;left;exact z1 a b d e f l (o4 _ _ _ _ |>.mpr (inr (inr (inl zp)))) ha1
       . left;right;exact zf a b d e f l (o4 _ _ _ _ |>.mpr (inr (inr (inl zp)))) ho1
     . simp only[za,ae,↓reduceIte] at h1
       cases n:CD (CA a.tt b.tt) ls
       . simp only[n,ae,↓reduceIte] at h1;left;right;exact zf a b d e f l (o4 _ _ _ _ |>.mpr (inr (inr (inr (i _ _ n))))) h1
       . simp only[n,↓reduceIte] at h1;cases h1
   . right;rw[j,q] at h2;rw[j];exact ih (b::e) (by simpa[be,bd] using l) h2
 have zt:∀ a d g e,
   ws=d.reverse++a::(e.reverse++g) ->
   ls < a.tt ->
   O2 ls p u a d (f4 g) e (CA (c0 d) (c0 e)) (CA (a9 d) (a9 e))=AB ->
   (k5 v z o AB k sz ls pz ws a a.s1 d g e (CA (c0 d) (c0 e))).any (fun s=>r s.ls s.pz s.ws)=AB:=by
  intro a d g;induction g with
  | nil=>intro _ _ _ h;cases h
  | cons b f ih =>
   intro e l zh h;change AA (motive:=fun _=>ac) (AA (motive:=fun _=>ac) _ AB _) AB _=AB at h;rw[e9,e9,af,af] at h;simp only[k5,e7,aq,af];rcases h with h1 | h2 | h3
   . left;left;simp only[f3,g4] at h1
     by_cases za:CC b.tt ls=AB
     . simp only[za,↓reduceIte] at h1;exact z1 a b d e f l (o4 _ _ _ _ |>.mpr (inr (inr (inl (beq_eq.mp za))))) h1
     . simp only[za,ae,↓reduceIte] at h1
       cases zi:CD b.tt ls
       . simp only[zi,ae,↓reduceIte] at h1
         cases zb:CD (CB a.tt b.tt) ls
         . simp only[zb,ae,↓reduceIte] at h1;exact z1 a b d e f l (o4 _ _ _ _ |>.mpr (inr (inr (inr (i _ _ zb))))) h1
         . simp only[zb,↓reduceIte] at h1;cases h1
       . simp only[zi,↓reduceIte] at h1;cases h1
   . left;right;rw[f3] at h2;have z0:ls < CA a.tt b.tt:=lt_of_lt_of_le zh (Al a.tt b.tt);exact zf a b d e f l (o4 _ _ _ _ |>.mpr (inr (inr (inr z0)))) h2
   . right;rw[j,q] at h3;rw[j];exact ih (b::e) (by simpa[be,bd] using l) zh h3
 have zn:∀ a d g e,
   ws=d.reverse++a::(e.reverse++g) ->
   L4 ls u a d (f4 g) e (CA (c0 d) (c0 e)) (CA (a9 d) (a9 e))=AB ->
   (k5 v z o AB k sz ls pz ws a a.s1 d g e (CA (c0 d) (c0 e))).any (fun s=>r s.ls s.pz s.ws)=AB:=by
  intro a d g;induction g with
  | nil=>intro _ _ h;cases h
  | cons b f ih =>
   intro e l h;change AA (motive:=fun _=>ac) _ AB _=AB at h;rw[e9,af] at h;simp only[k5,e7,aq,af];rcases h with h1 | h2
   . simp only[f3,g4] at h1
     cases n:CD (CA a.tt b.tt) ls
     . simp only[n,ae,↓reduceIte] at h1;left;right;exact zf a b d e f l (o4 _ _ _ _ |>.mpr (inr (inr (inr (i _ _ n))))) h1
     . simp only[n,↓reduceIte] at h1;cases h1
   . right;rw[j,q] at h2;rw[j];exact ih (b::e) (by simpa[be,bd] using l) h2
 have zo:∀ a d g e,
   ws=d.reverse++a::(e.reverse++g) ->
   ls < a.tt ->
   L2 ls p u a d (f4 g) e (CA (c0 d) (c0 e)) (CA (a9 d) (a9 e))=AB ->
   (k5 v z o AB k sz ls pz ws a a.s1 d g e (CA (c0 d) (c0 e))).any (fun s=>r s.ls s.pz s.ws)=AB:=by
  intro a d g;induction g with
  | nil=>intro _ _ _ h;cases h
  | cons b f ih =>
   intro e l zh h;change AA (motive:=fun _=>ac) (AA (motive:=fun _=>ac) _ AB _) AB _=AB at h;rw[e9,e9,af,af] at h;simp only[k5,e7,aq,af];rcases h with h1 | h2 | h3
   . left;left;simp only[f3,g4] at h1
     cases zi:CD b.tt ls
     . simp only[zi,ae,↓reduceIte] at h1
       cases zb:CD (CB a.tt b.tt) ls
       . simp only[zb,ae,↓reduceIte] at h1;exact z1 a b d e f l (o4 _ _ _ _ |>.mpr (inr (inr (inr (i _ _ zb))))) h1
       . simp only[zb,↓reduceIte] at h1;cases h1
     . simp only[zi,↓reduceIte] at h1;cases h1
   . left;right;rw[f3] at h2;have z0:ls < CA a.tt b.tt:=lt_of_lt_of_le zh (Al a.tt b.tt);exact zf a b d e f l (o4 _ _ _ _ |>.mpr (inr (inr (inr z0)))) h2
   . right;rw[j,q] at h3;rw[j];exact ih (b::e) (by simpa[be,bd] using l) zh h3
 have ze:∀ g d,
   ws=d.reverse++g ->
   ls=0 ->
   T6 p u (f4 g) d (c0 d) (a9 d)=AB ->
   (i5 v z o AB k sz ls pz ws g d (c0 d)).any (fun s=>r s.ls s.pz s.ws)=AB:=by
  intro g;induction g with
  | nil=>intro _ _ _ h;cases h
  | cons a w ih =>
   intro d l zl h;change AA (motive:=fun _=>ac) _ AB _=AB at h;rw[e9,af] at h;simp only[i5,e7,aq,af];rcases h with h1 | h2
   . left;have z2:c0 d=CA (c0 d) (c0 []):=by change c0 d=c0 d|||0;simp
     have zk:a9 d=CA (a9 d) (a9 []):=by change a9 d=a9 d|||0;simp
     rw[z2,zk] at h1;rw[z2];exact zd a d w [] (by simpa using l) (inl zl) h1
   . right;rw[m,t] at h2;rw[m];exact ih (a::d) (by simpa[be,bd] using l) zl h2
 have zj:∀ g d,
   ws=d.reverse++g ->
   T7 ls p u (f4 g) d (c0 d) (a9 d)=AB ->
   (i5 v z o AB k sz ls pz ws g d (c0 d)).any (fun s=>r s.ls s.pz s.ws)=AB:=by
  intro g;induction g with
  | nil=>intro _ _ h;cases h
  | cons a w ih =>
   intro d l h;change AA (motive:=fun _=>ac) _ AB _=AB at h;rw[e9,af] at h;simp only[i5,e7,aq,af];rcases h with h1 | h2
   . left;have z2:c0 d=CA (c0 d) (c0 []):=by change c0 d=c0 d|||0;simp
     have zk:a9 d=CA (a9 d) (a9 []):=by change a9 d=a9 d|||0;simp
     rw[z2,zk] at h1;rw[z2];rw[g4] at h1
     by_cases zc:CC a.tt ls=AB
     . simp only[zc,↓reduceIte] at h1;exact zd a d w [] (by simpa using l) (inr (beq_eq.mp zc)) h1
     . simp only[zc,ae,↓reduceIte] at h1;rw[g4] at h1
       cases n:CD a.tt ls
       . simp only[n,ae,↓reduceIte] at h1;exact zt a d w [] (by simpa using l) (i _ _ n) h1
       . simp only[n,↓reduceIte] at h1;exact zs a d w [] (by simpa using l) h1
   . right;rw[m,t] at h2;rw[m];exact ih (a::d) (by simpa[be,bd] using l) h2
 have zm:∀ g d,
   ws=d.reverse++g ->
   T8 ls p u (f4 g) d (c0 d) (a9 d)=AB ->
   (i5 v z o AB k sz ls pz ws g d (c0 d)).any (fun s=>r s.ls s.pz s.ws)=AB:=by
  intro g;induction g with
  | nil=>intro _ _ h;cases h
  | cons a2 zg ih =>
   intro d l h;change AA (motive:=fun _=>ac) _ AB _=AB at h;rw[e9,af] at h;simp only[i5,e7,aq,af];rcases h with h1 | h2
   . left;have z2:c0 d=CA (c0 d) (c0 []):=by change c0 d=c0 d|||0;simp
     have zk:a9 d=CA (a9 d) (a9 []):=by change a9 d=a9 d|||0;simp
     rw[z2,zk] at h1;rw[z2];rw[g4] at h1
     cases n:CD a2.tt ls
     . simp only[n,ae,↓reduceIte] at h1;exact zo a2 d zg [] (by simpa using l) (i _ _ n) h1
     . simp only[n,↓reduceIte] at h1;exact zn a2 d zg [] (by simpa using l) h1
   . right;rw[m,t] at h2;rw[m];exact ih (a2::d) (by simpa[be,bd] using l) h2
 intro h;rw[g4] at h
 by_cases h0:CC ls 0=AB
 . simp only[h0,↓reduceIte] at h;exact ze ws [] rfl (beq_eq.mp h0) h
 . simp only[h0,ae,↓reduceIte] at h
   cases ws with
   | nil=>cases h
   | cons a w =>
    change AA (motive:=fun _=>ac) _ _ (CC a.tt ls)=AB at h;rw[g4] at h
    by_cases zc:CC a.tt ls=AB
    . simp only[zc,↓reduceIte] at h;rw[e9,af] at h;simp only[i5,e7,aq,af];rcases h with h1 | h2
      . left;exact zd a [] w [] rfl (inr (beq_eq.mp zc)) h1
      . right;have zu:c0 [a]=a.s1:=by change a.s1|||0=a.s1;simp
        have zv:a9 [a]=a.s0:=by change a.s0|||0=a.s0;simp
        have zq:CA 0 a.s1=c0 [a]:=by change 0|||a.s1=a.s1|||0;simp
        rw[<- zu,<- zv] at h2;rw[zq];exact zm w [a] rfl h2
    . simp only[zc,ae,↓reduceIte] at h;exact zj (a::w) [] rfl h
lemma Q7 (z z2 p l sz ls pz:ℕ) (u:ℕ->ℕ->W J->ac) (ws:W J)
  (zy:(ws.map J.tt).Nodup)
  (q w:J->J->ℕ->ℕ->ℕ->ℕ->W J->W J->e6->ℕ->ac)
  (zf:∀ a b d e f,
   ws=d.reverse++a::(e.reverse++b::f) ->
   (j9 z z2 p AB l sz ls pz ws a b a.s1 b.s1 (CA (c0 d) (c0 e)) (e5 d e f) f AC).any (fun s=>u s.ls s.pz s.ws)=AB ->
   i4 ls a.tt b.tt (CB a.tt b.tt)=AB /\
   q a b (CA (c0 d) (c0 e)) (c0 f) (CA (a9 d) (a9 e)) (a9 f) d e (f4 f) (CB a.tt b.tt)=AB)
  (zr:∀ a b d e f,
   ws=d.reverse++a::(e.reverse++b::f) ->
   (j9 z z2 p AB l sz ls pz ws a b a.s1 b.s1 (CA (c0 d) (c0 e)) (e5 d e f) f AB).any (fun s=>u s.ls s.pz s.ws)=AB ->
   i4 ls a.tt b.tt (CA a.tt b.tt)=AB /\
   w a b (CA (c0 d) (c0 e)) (c0 f) (CA (a9 d) (a9 e)) (a9 f) d e (f4 f) (CA a.tt b.tt)=AB) :
  (i5 z z2 p AB l sz ls pz ws ws [] 0).any (fun s=>u s.ls s.pz s.ws)=AB ->
   A6 ls q w (f4 ws)=AB:=by
 have n:∀ (x:J) (xs:W J),CA (c0 xs) x.s1=c0 (x::xs):=fun x xs=>by
  change c0 xs|||x.s1=x.s1|||c0 xs;exact bl _ _
 have v:∀ (x:J) (xs:W J),CA (a9 xs) x.s0=a9 (x::xs):=fun x xs=>by
  change a9 xs|||x.s0=x.s0|||a9 xs;exact bl _ _
 have j:∀ (d e:W J) (b:J),CA (CA (c0 d) (c0 e)) b.s1=CA (c0 d) (c0 (b::e)):=fun d e b=>by
  change (c0 d|||c0 e)|||b.s1=c0 d|||(b.s1|||c0 e);rw[bk,bl (c0 e) b.s1]
 have r:∀ (d e:W J) (b:J),CA (CA (a9 d) (a9 e)) b.s0=CA (a9 d) (a9 (b::e)):=fun d e b=>by
  change (a9 d|||a9 e)|||b.s0=a9 d|||(b.s0|||a9 e);rw[bk,bl (a9 e) b.s0]
 have i:∀ x y:ℕ,y < x->CD x y=AC:=by
  intro x y h;cases hb:CD x y
  . rfl
  . have:=ble_eq.mp hb;omega
 unfold A6;dsimp only
 have zk:∀ a d g e,
   ws=d.reverse++a::(e.reverse++g) ->
   (k5 z z2 p AB l sz ls pz ws a a.s1 d g e (CA (c0 d) (c0 e))).any (fun s=>u s.ls s.pz s.ws)=AB ->
   H9 q w a d (f4 g) e (CA (c0 d) (c0 e)) (CA (a9 d) (a9 e))=AB:=by
  intro a d g;induction g with
  | nil=>intro _ _ h;cases h
  | cons b f ih =>
   intro e m h;simp only[k5,e7,aq,af] at h;change AA (motive:=fun _=>ac) (AA (motive:=fun _=>ac) _ AB (i0 (CA a.tt b.tt) fun tt=>w a b (CA (c0 d) (c0 e)) (c0 f) (CA (a9 d) (a9 e)) (a9 f) d e (f4 f) tt)) AB (i0 (CB a.tt b.tt) fun tt=>q a b (CA (c0 d) (c0 e)) (c0 f) (CA (a9 d) (a9 e)) (a9 f) d e (f4 f) tt)=AB;rw[e9,e9,f3,f3,af,af];rcases h with (h1 | h2) | h3
   . left;exact (zf a b d e f m h1).2
   . right;left;simpa only[f3] using (zr a b d e f m h2).2
   . right;right;rw[j] at h3;rw[j,r];exact ih (b::e) (by simpa[be,bd] using m) h3
 have x1:∀ a d g e,
   ws=d.reverse++a::(e.reverse++g) ->
   ls≠0->a.tt≠ls->a.tt<=ls ->
   (k5 z z2 p AB l sz ls pz ws a a.s1 d g e (CA (c0 d) (c0 e))).any (fun s=>u s.ls s.pz s.ws)=AB ->
   O3 ls q w a d (f4 g) e (CA (c0 d) (c0 e)) (CA (a9 d) (a9 e))=AB:=by
  intro a d g;induction g with
  | nil=>intro _ _ _ _ _ h;cases h
  | cons b f ih =>
   intro e m k o ze h;simp only[k5,e7,aq,af] at h;change AA (motive:=fun _=>ac) _ AB _=AB;rw[e9,af];rcases h with (h1 | h2) | h3
   . left;simp only[f3,g4,A8];have ⟨z0,za⟩:=zf a b d e f m h1;have hpor':=(o4 _ _ _ _).mp z0;have zm:CB a.tt b.tt<=ls:=le_trans (Ah a.tt b.tt) ze;have zz:b.tt=ls:=by rcases hpor' with h | h | h | h<;>first | exact absurd h k | exact absurd h o | exact h | omega
     simp only[beq_eq.mpr zz,↓reduceIte,af,za,true_or]
   . left;simp only[f3,g4,A8];have ⟨z0,za⟩:=zr a b d e f m h2
     by_cases zi:CC b.tt ls=AB
     . simp only[zi,↓reduceIte,af,za,or_true]
     . have z1:b.tt≠ls:=fun he=>zi (beq_eq.mpr he);have hpor':=(o4 _ _ _ _).mp z0;have zb:ls < CA a.tt b.tt:=by rcases hpor' with h | h | h | h<;>first | exact absurd h k | exact absurd h o | exact absurd h z1 | exact h
       simp only[zi,i _ _ zb,↓reduceIte,ae,za]
   . right;rw[j] at h3;rw[j,r];exact ih (b::e) (by simpa[be,bd] using m) k o ze h3
 have x2:∀ a d g e,
   ws=d.reverse++a::(e.reverse++g) ->
   ls≠0->a.tt≠ls ->
   (k5 z z2 p AB l sz ls pz ws a a.s1 d g e (CA (c0 d) (c0 e))).any (fun s=>u s.ls s.pz s.ws)=AB ->
   O2 ls q w a d (f4 g) e (CA (c0 d) (c0 e)) (CA (a9 d) (a9 e))=AB:=by
  intro a d g;induction g with
  | nil=>intro _ _ _ _ h;cases h
  | cons b f ih =>
   intro e m k o h;simp only[k5,e7,aq,af] at h;change AA (motive:=fun _=>ac) (AA (motive:=fun _=>ac) _ AB _) AB _=AB;rw[e9,e9,af,af];rcases h with (h1 | h2) | h3
   . left;simp only[f3,g4];have ⟨z0,za⟩:=zf a b d e f m h1
     by_cases zi:CC b.tt ls=AB
     . simp only[zi,↓reduceIte,za]
     . have z1:b.tt≠ls:=fun he=>zi (beq_eq.mpr he);have hpor':=(o4 _ _ _ _).mp z0;have zb:ls < CB a.tt b.tt:=by rcases hpor' with h | h | h | h<;>first | exact absurd h k | exact absurd h o | exact absurd h z1 | exact h
       have zn:ls < b.tt:=lt_of_lt_of_le zb (Fw a.tt b.tt);simp only[zi,i _ _ zn,i _ _ zb,↓reduceIte,ae,za]
   . right;left;simpa only[f3] using (zr a b d e f m h2).2
   . right;right;rw[j] at h3;rw[j,r];exact ih (b::e) (by simpa[be,bd] using m) k o h3
 have zv:∀ a d g e,
   ws=d.reverse++a::(e.reverse++g) ->
   ls≠0->a.tt≠ls->a.tt<=ls->(∀ b ∈ g,b.tt≠ls) ->
   (k5 z z2 p AB l sz ls pz ws a a.s1 d g e (CA (c0 d) (c0 e))).any (fun s=>u s.ls s.pz s.ws)=AB ->
   L4 ls w a d (f4 g) e (CA (c0 d) (c0 e)) (CA (a9 d) (a9 e))=AB:=by
  intro a d g;induction g with
  | nil=>intro _ _ _ _ _ _ h;cases h
  | cons b f ih =>
   intro e m k o ze zd h;have z1:b.tt≠ls:=zd b (by simp);simp only[k5,e7,aq,af] at h;change AA (motive:=fun _=>ac) _ AB _=AB;rw[e9,af];rcases h with (h1 | h2) | h3
   . exfalso;have hpor':=(o4 _ _ _ _).mp (zf a b d e f m h1).1;have zm:CB a.tt b.tt<=ls:=le_trans (Ah a.tt b.tt) ze;rcases hpor' with h | h | h | h<;>first | exact k h | exact o h | exact z1 h | omega
   . left;simp only[f3,g4];have ⟨z0,za⟩:=zr a b d e f m h2;have hpor':=(o4 _ _ _ _).mp z0;have zb:ls < CA a.tt b.tt:=by rcases hpor' with h | h | h | h<;>first | exact absurd h k | exact absurd h o | exact absurd h z1 | exact h
     simp only[i _ _ zb,↓reduceIte,ae,za]
   . right;rw[j] at h3;rw[j,r];exact ih (b::e) (by simpa[be,bd] using m) k o ze (fun x hx=>zd x (by simp[hx])) h3
 have zw:∀ a d g e,
   ws=d.reverse++a::(e.reverse++g) ->
   ls≠0->a.tt≠ls->(∀ b ∈ g,b.tt≠ls) ->
   (k5 z z2 p AB l sz ls pz ws a a.s1 d g e (CA (c0 d) (c0 e))).any (fun s=>u s.ls s.pz s.ws)=AB ->
   L2 ls q w a d (f4 g) e (CA (c0 d) (c0 e)) (CA (a9 d) (a9 e))=AB:=by
  intro a d g;induction g with
  | nil=>intro _ _ _ _ _ h;cases h
  | cons b f ih =>
   intro e m k o zd h;have z1:b.tt≠ls:=zd b (by simp);simp only[k5,e7,aq,af] at h;change AA (motive:=fun _=>ac) (AA (motive:=fun _=>ac) _ AB _) AB _=AB;rw[e9,e9,af,af];rcases h with (h1 | h2) | h3
   . left;simp only[f3,g4];have ⟨z0,za⟩:=zf a b d e f m h1;have hpor':=(o4 _ _ _ _).mp z0;have zb:ls < CB a.tt b.tt:=by rcases hpor' with h | h | h | h<;>first | exact absurd h k | exact absurd h o | exact absurd h z1 | exact h
     have zn:ls < b.tt:=lt_of_lt_of_le zb (Fw a.tt b.tt);simp only[i _ _ zn,i _ _ zb,↓reduceIte,ae,za]
   . right;left;simpa only[f3] using (zr a b d e f m h2).2
   . right;right;rw[j] at h3;rw[j,r];exact ih (b::e) (by simpa[be,bd] using m) k o (fun x hx=>zd x (by simp[hx])) h3
 have zl:∀ g d,
   ws=d.reverse++g ->
   (i5 z z2 p AB l sz ls pz ws g d (c0 d)).any (fun s=>u s.ls s.pz s.ws)=AB ->
   T6 q w (f4 g) d (c0 d) (a9 d)=AB:=by
  intro g;induction g with
  | nil=>intro _ _ h;cases h
  | cons a t ih =>
   intro d m h;simp only[i5,e7,aq,af] at h;change AA (motive:=fun _=>ac) _ AB _=AB;rw[e9,af];rcases h with h1 | h2
   . left;have zg:c0 d=CA (c0 d) (c0 []):=by change c0 d=c0 d|||0;simp
     have zs:a9 d=CA (a9 d) (a9 []):=by change a9 d=a9 d|||0;simp
     rw[zg] at h1;rw[zg,zs];exact zk a d t [] (by simpa using m) h1
   . right;rw[n] at h2;rw[n,v];exact ih (a::d) (by simpa[be,bd] using m) h2
 have zq:∀ g d,
   ws=d.reverse++g ->
   ls≠0 ->
   (i5 z z2 p AB l sz ls pz ws g d (c0 d)).any (fun s=>u s.ls s.pz s.ws)=AB ->
   T7 ls q w (f4 g) d (c0 d) (a9 d)=AB:=by
  intro g;induction g with
  | nil=>intro _ _ _ h;cases h
  | cons a t ih =>
   intro d m k h;simp only[i5,e7,aq,af] at h;change AA (motive:=fun _=>ac) _ AB _=AB;rw[e9,af];rcases h with h1 | h2
   . left;have zg:c0 d=CA (c0 d) (c0 []):=by change c0 d=c0 d|||0;simp
     have zs:a9 d=CA (a9 d) (a9 []):=by change a9 d=a9 d|||0;simp
     rw[zg] at h1;rw[zg,zs];rw[g4]
     by_cases zj:CC a.tt ls=AB
     . simp only[zj,↓reduceIte];exact zk a d t [] (by simpa using m) h1
     . simp only[zj,ae,↓reduceIte];have o:a.tt≠ls:=fun he=>zj (beq_eq.mpr he)
       cases zo:CD a.tt ls
       .
        exact x2 a d t [] (by simpa using m) k o h1
       .
        exact x1 a d t [] (by simpa using m) k o (ble_eq.mp zo) h1
   . right;rw[n] at h2;rw[n,v];exact ih (a::d) (by simpa[be,bd] using m) k h2
 have zt:∀ g d,
   ws=d.reverse++g ->
   ls≠0->(∀ x ∈ g,x.tt≠ls) ->
   (i5 z z2 p AB l sz ls pz ws g d (c0 d)).any (fun s=>u s.ls s.pz s.ws)=AB ->
   T8 ls q w (f4 g) d (c0 d) (a9 d)=AB:=by
  intro g;induction g with
  | nil=>intro _ _ _ _ h;cases h
  | cons a2 zh ih =>
   intro d m k zd h;have zp:a2.tt≠ls:=zd a2 (by simp);have zc:∀ x ∈ zh,x.tt≠ls:=fun x hx=>zd x (by simp[hx]);simp only[i5,e7,aq,af] at h;change AA (motive:=fun _=>ac) _ AB _=AB;rw[e9,af];rcases h with h1 | h2
   . left;have zg:c0 d=CA (c0 d) (c0 []):=by change c0 d=c0 d|||0;simp
     have zs:a9 d=CA (a9 d) (a9 []):=by change a9 d=a9 d|||0;simp
     rw[zg] at h1;rw[zg,zs]
     cases zo:CD a2.tt ls
     .
      exact zw a2 d zh [] (by simpa using m) k zp zc h1
     .
      exact zv a2 d zh [] (by simpa using m) k zp (ble_eq.mp zo) zc h1
   . right;rw[n] at h2;rw[n,v];exact ih (a2::d) (by simpa[be,bd] using m) k zc h2
 intro h;rw[g4]
 by_cases h0:CC ls 0=AB
 . simp only[h0,↓reduceIte];exact zl ws [] rfl h
 . simp only[h0,ae,↓reduceIte];have k:ls≠0:=fun he=>h0 (beq_eq.mpr he)
   cases ws with
   | nil=>cases h
   | cons a t =>
    change AA (motive:=fun _=>ac) _ _ (CC a.tt ls)=AB;rw[g4]
    by_cases zj:CC a.tt ls=AB
    . simp only[zj,↓reduceIte];rw[e9,af];simp only[i5,e7,aq,af] at h;rcases h with h1 | h2
      . left;exact zk a [] t [] rfl h1
      . right;have xa:c0 [a]=a.s1:=by change a.s1|||0=a.s1;simp
        have xb:a9 [a]=a.s0:=by change a.s0|||0=a.s0;simp
        have zx:CA 0 a.s1=c0 [a]:=by change 0|||a.s1=a.s1|||0;simp
        have zu:a.tt ∉ t.map J.tt:=(bf.mp zy).1
        have zc:∀ x ∈ t,x.tt≠ls:=fun x hx he =>
         zu (az.mpr ⟨x,hx,he.trans (beq_eq.mp zj).symm⟩)
        rw[zx] at h2;rw[<- xa,<- xb];exact zt t [a] rfl k zc h2
    . simp only[zj,ae,↓reduceIte];exact zq (a::t) [] rfl k h
lemma Q9 (ck:J->ac) (ls:ℕ)
  (n o:J->ac->J->ac->ℕ->ℕ->W J->W J->d7->ℕ->ac)
  (fAnd fOr:J->J->ℕ->ℕ->ℕ->ℕ->W J->W J->e6->ℕ->ac)
  (hA:∀ a b f d e h tt,
   n a (ck a) b (ck b) f (c0 h) d e (f5 ck h) tt =
   fAnd a b f (c0 h) (CA (a9 d) (a9 e)) (a9 h) d e (f4 h) tt)
  (hO:∀ a b f d e h tt,
   o a (ck a) b (ck b) f (c0 h) d e (f5 ck h) tt =
   fOr a b f (c0 h) (CA (a9 d) (a9 e)) (a9 h) d e (f4 h) tt)
  (ws:W J) :
  w5 ls n o (f5 ck ws)=A6 ls fAnd fOr (f4 ws):=by
 have m:∀ (x:J) (xs:W J),CA (a9 xs) x.s0=a9 (x::xs):=fun x xs=>by
  change a9 xs|||x.s0=x.s0|||a9 xs;exact bl _ _
 have k:∀ (d e:W J) (b:J),CA (CA (a9 d) (a9 e)) b.s0=CA (a9 d) (a9 (b::e)):=fun d e b=>by
  change (a9 d|||a9 e)|||b.s0=a9 d|||(b.s0|||a9 e);rw[bk,bl (a9 e) b.s0]
 have w:∀ d:W J,a9 d=CA (a9 d) (a9 []):=fun d=>by change a9 d=a9 d|||0;simp
 have z0:∀ a:J,a.s0=a9 [a]:=fun a=>by change a.s0=a.s0|||0;simp
 let iF (a:J) (ka:ac) (d:W J) (g:d7):=d7.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>AC)
  (fun b kb j h ih e f=>AA (AA (ih (b::e) (CA f b.s1)) AB (o a ka b kb f j d e h (CA a.tt b.tt))) AB (n a ka b kb f j d e h (CB a.tt b.tt))) g
 let iL (a:J) (ka:ac) (d:W J) (g:d7):=d7.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>AC)
  (fun b kb j h ih e f=>AA (ih (b::e) (CA f b.s1)) AB (AA (let tt:=CA a.tt b.tt;AA (o a ka b kb f j d e h tt) AC (CD tt ls)) (AA (o a ka b kb f j d e h (CA a.tt b.tt)) AB (n a ka b kb f j d e h (CB a.tt b.tt))) (CC b.tt ls))) g
 let iG (a:J) (ka:ac) (d:W J) (g:d7):=d7.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>AC)
  (fun b kb j h ih e f=>AA (AA (ih (b::e) (CA f b.s1)) AB (o a ka b kb f j d e h (CA a.tt b.tt))) AB (AA (AA (let tt:=CB a.tt b.tt;AA (n a ka b kb f j d e h tt) AC (CD tt ls)) AC (CD b.tt ls)) (n a ka b kb f j d e h (CB a.tt b.tt)) (CC b.tt ls))) g
 let iLN (a:J) (ka:ac) (d:W J) (g:d7):=d7.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>AC)
  (fun b kb j h ih e f=>AA (ih (b::e) (CA f b.s1)) AB (let tt:=CA a.tt b.tt;AA (o a ka b kb f j d e h tt) AC (CD tt ls))) g
 let iGN (a:J) (ka:ac) (d:W J) (g:d7):=d7.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>AC)
  (fun b kb j h ih e f=>AA (AA (ih (b::e) (CA f b.s1)) AB (o a ka b kb f j d e h (CA a.tt b.tt))) AB (AA (let tt:=CB a.tt b.tt;AA (n a ka b kb f j d e h tt) AC (CD tt ls)) AC (CD b.tt ls))) g
 have q:∀ a d g e f,iF a (ck a) d (f5 ck g) e f=H9 fAnd fOr a d (f4 g) e f (CA (a9 d) (a9 e)):=by
  intro a d g;induction g with | nil=>intro _ _;rfl | cons b h ih=>intro e f;dsimp only[iF,f5,f4,H9] at ih ⊢;rw[hA,hO,k,ih (b::e) (CA f b.s1)];rfl
 have y:∀ a d g e f,iL a (ck a) d (f5 ck g) e f=O3 ls fAnd fOr a d (f4 g) e f (CA (a9 d) (a9 e)):=by
  intro a d g;induction g with | nil=>intro _ _;rfl | cons b h ih=>intro e f;dsimp only[iL,f5,f4,O3] at ih ⊢;rw[hA,hO,k,ih (b::e) (CA f b.s1)];rfl
 have z:∀ a d g e f,iG a (ck a) d (f5 ck g) e f=O2 ls fAnd fOr a d (f4 g) e f (CA (a9 d) (a9 e)):=by
  intro a d g;induction g with | nil=>intro _ _;rfl | cons b h ih=>intro e f;dsimp only[iG,f5,f4,O2] at ih ⊢;rw[hA,hO,k,ih (b::e) (CA f b.s1)];rfl
 have u:∀ a d g e f,iLN a (ck a) d (f5 ck g) e f=L4 ls fOr a d (f4 g) e f (CA (a9 d) (a9 e)):=by
  intro a d g;induction g with | nil=>intro _ _;rfl | cons b h ih=>intro e f;dsimp only[iLN,f5,f4,L4] at ih ⊢;rw[hO,k,ih (b::e) (CA f b.s1)];rfl
 have v:∀ a d g e f,iGN a (ck a) d (f5 ck g) e f=L2 ls fAnd fOr a d (f4 g) e f (CA (a9 d) (a9 e)):=by
  intro a d g;induction g with | nil=>intro _ _;rfl | cons b h ih=>intro e f;dsimp only[iGN,f5,f4,L2] at ih ⊢;rw[hA,hO,k,ih (b::e) (CA f b.s1)];rfl
 have t:∀ g d i,d7.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>AC) (fun a ka _ l ih d i=>AA (ih (a::d) (CA i a.s1)) AB (iF a ka d l [] i)) (f5 ck g) d i=T6 fAnd fOr (f4 g) d i (a9 d):=by
  intro g;induction g with | nil=>intro _ _;rfl | cons a l ih=>intro d i;dsimp only[f5,f4,T6];rw[q,m,<- w d,ih (a::d) (CA i a.s1)]
 have s:∀ g d i,d7.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>AC) (fun a ka _ l ih d i=>AA (ih (a::d) (CA i a.s1)) AB (AA (AA (iG a ka d l [] i) (iL a ka d l [] i) (CD a.tt ls)) (iF a ka d l [] i) (CC a.tt ls))) (f5 ck g) d i=T7 ls fAnd fOr (f4 g) d i (a9 d):=by
  intro g;induction g with | nil=>intro _ _;rfl | cons a l ih=>intro d i;dsimp only[f5,f4,T7];rw[z,y,q,m,<- w d,ih (a::d) (CA i a.s1)]
 have r:∀ g d i,d7.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>AC) (fun a2 ka2 _ p ih d i=>AA (ih (a2::d) (CA i a2.s1)) AB (AA (iGN a2 ka2 d p [] i) (iLN a2 ka2 d p [] i) (CD a2.tt ls))) (f5 ck g) d i=T8 ls fAnd fOr (f4 g) d i (a9 d):=by
  intro g;induction g with | nil=>intro _ _;rfl | cons a2 p ih=>intro d i;dsimp only[f5,f4,T8];rw[v,u,m,<- w d,ih (a2::d) (CA i a2.s1)]
 unfold w5 A6;dsimp only
 cases CC ls 0
 . cases ws with
   | nil=>rfl
   | cons a l=>change AA (motive:=fun _=>ac) _ _ (CC a.tt ls)=_;have hF:=q a [] l [] 0;dsimp only[iF] at hF;rw[s (a::l) [] 0,r l [a] a.s1,hF,<- z0 a];rfl
 . exact t ws [] 0
lemma C1 (j e d pz:ℕ) (h:ℕ->ℕ->W J->ac) (ws:W J)
  (a b:J) (i f:ℕ) (k l:W J) (g:d7) (tt:ℕ) :
  E9 j e d pz h ws a b i f k l g tt =
  o7 j e d pz AC h ws a AC b AC i f k l g tt:=by
 unfold E9 o7;dsimp only
 cases CC (CB (sub pz (CA (CB a.a b.nc) (CB b.a a.nc))) e) e <;>
 cases CC (CA (CA i f) (xor (CB a.lo b.lo) (CB a.hi b.hi))) j<;>simp[g4]
lemma C2 (i k e d pz:ℕ) (h:ℕ->ℕ->W J->ac) (ws:W J)
  (a b:J) (j f:ℕ) (l m:W J) (g:d7) (tt:ℕ) :
  F2 i k e d pz h ws a b j f l m g tt =
  o8 i k e d pz AC h ws a AC b AC j f l m g tt:=by
 unfold F2 o8;dsimp only
 cases CC (CB (sub pz (CA (CB a.b b.nc) (CB b.b a.nc))) e) e <;>
 cases CC (CA (CA j f) (xor (CA a.lo b.lo) (CA a.hi b.hi))) k<;>simp[g4]
lemma F4 (l e d pz:ℕ) (h:ℕ->ℕ->W J->ac) (ws:W J)
  (a:J) (ka:ac) (b:J) (kb:ac) (j f:ℕ) (i k:W J) (g:d7) (tt:ℕ) :
  Bh l e d pz h ws a ka b kb j f i k g tt =
  o7 l e d pz AC h ws a ka b kb j f i k g tt:=by
 unfold Bh
 cases ka<;>cases kb
 . exact C1 ..
 . simp[R0,o7,g4]
 . simp[R0,o7,g4]
 . rfl
lemma F6 (i m e d pz:ℕ) (h:ℕ->ℕ->W J->ac) (ws:W J)
  (a:J) (ka:ac) (b:J) (kb:ac) (k f:ℕ) (j l:W J) (g:d7) (tt:ℕ) :
  Bl i m e d pz h ws a ka b kb k f j l g tt =
  o8 i m e d pz AC h ws a ka b kb k f j l g tt:=by
 unfold Bl
 cases ka<;>cases kb
 . exact C2 ..
 . simp[R1,o8,g4]
 . simp[R1,o8,g4]
 . rfl
lemma Ft (g h e d ls pz:ℕ) (f:ℕ->ℕ->W J->ac) (ws:W J) (l1:d7) :
  Am g h e d ls pz f ws l1 =
  w5 ls (fun a _ b _=>E9 h e d pz f ws a b)
         (fun a _ b _=>F2 g h e d pz f ws a b) l1:=by
 unfold Am w5;rfl
lemma Z6 {m e d pz:ℕ} {w0:ac} {i:ℕ->ℕ->W J->ac} {ws:W J}
  {a:J} {ka:ac} {b:J} {kb:ac} {k f:ℕ} {j l:W J} {g:d7} {tt:ℕ} :
  o7 m e d pz w0 i ws a AC b AC k f j l g tt=AB ->
  o7 m e d pz w0 i ws a ka b kb k f j l g tt=AB:=by
 unfold o7;dsimp only
 cases CC (CB (sub pz (CA (CB a.a b.nc) (CB b.a a.nc))) e) e
 . intro h;cases h
 . cases ka<;>cases kb<;>cases w0<;>simp[g4]<;>tauto
lemma Z7 {j n e d pz:ℕ} {w0:ac} {i:ℕ->ℕ->W J->ac} {ws:W J}
  {a:J} {ka:ac} {b:J} {kb:ac} {l f:ℕ} {k m:W J} {g:d7} {tt:ℕ} :
  o8 j n e d pz w0 i ws a AC b AC l f k m g tt=AB ->
  o8 j n e d pz w0 i ws a ka b kb l f k m g tt=AB:=by
 unfold o8;dsimp only
 cases CC (CB (sub pz (CA (CB a.b b.nc) (CB b.b a.nc))) e) e
 . intro h;cases h
 . cases ka<;>cases kb<;>cases w0<;>simp[g4]<;>tauto
abbrev e0 (DC:ℕ) (DD:ac) (a b:J):J :=
 let tt:=if DD then CA a.tt b.tt else CB a.tt b.tt
 let lo:=if DD then CA a.lo b.lo else CB a.lo b.lo
 let hi:=if DD then CA a.hi b.hi else CB a.hi b.hi
 let s1:=xor lo hi
 let s0:=CB lo s1
 let a0:=xor s1 s0
 let xa:=if DD then CB a.a b.a else CA a.a b.a
 let yb:=if DD then CA a.b b.b else CB a.b b.b
 let zc:=CA xa yb
 ⟨tt,lo,hi,s0,s1,a0,xa,yb,zc,xor (CG DC 4) zc⟩
abbrev A3 (cell DL DC maxNext sz pz:ℕ) (next:ℕ->ℕ->W J->ac) (ws:W J) (DD:ac) (a b:J) (pre mid DN:W J):ac :=
 i0 (sub pz (if DD then CA (CB a.b b.nc) (CB b.b a.nc) else CA (CB a.a b.nc) (CB b.a a.nc))) fun DK =>
  AA AC
   (i0 (if DD then CA a.lo b.lo else CB a.lo b.lo) fun zlo =>
    i0 (if DD then CA a.hi b.hi else CB a.hi b.hi) fun zhi =>
    i0 (xor zlo zhi) fun zs1 =>
    i0 (CA (CA (CA (c0 pre) (c0 mid)) (c0 DN)) zs1) fun baseZ =>
     let tt:=if DD then CA a.tt b.tt else CB a.tt b.tt
     let mkC (k:J->W J->ac):ac :=
      AA AC (i0 (CB zlo zs1) fun zs0=>i0 (xor zs1 zs0) fun za0=>AA (j1 (CG DC 4) tt zlo zhi zs0 zs1 za0 a b fun nw=>i6 mid (l7 (f4 DN)) fun m=>i6 pre m fun r=>k nw r) (j2 (CG DC 4) tt zlo zhi zs0 zs1 za0 a b fun nw=>i6 mid (l7 (f4 DN)) fun m=>i6 pre m fun r=>k nw r) DD) (AA (n1 tt ws) (n2 cell tt ws) DD)
     AA (AA (AA (i0 (sub (sub DK a.c) b.c) fun pzab=>AA AC (mkC fun nw r=>AA (next tt pzab (nw::a::b::r)) (AA AC (next tt pzab (nw::a::b::r)) (l4 DL (nw::a::b::r))) (CC (CF (CF sz)) maxNext)) (CC (CB pzab DC) DC)) AB (AA AC (i0 (sub DK b.c) fun pzb=>AA AC (mkC fun nw r=>next tt pzb (nw::b::r)) (CC (CB pzb DC) DC)) (CC (CA baseZ b.s1) DL))) AB (AA AC (i0 (sub DK a.c) fun pza=>AA AC (mkC fun nw r=>next tt pza (nw::a::r)) (CC (CB pza DC) DC)) (CC (CA baseZ a.s1) DL))) AB (AA AC (mkC fun nw r=>next tt DK (nw::r)) (CC baseZ DL)))
   (CC (CB DK DC) DC)
lemma cH (m j d e sz ls pz:ℕ) (l:ℕ->ℕ->W J->ac) (ws:W J)
  (zk:CF sz=e) :
  G4 m j d (CG d 4) (a9 ws) ls pz l ws (f5 (fun _=>AC) ws)=AB ->
   (i5 m j d AB e sz ls pz ws ws [] 0).any (fun s=>l s.ls s.pz s.ws)=AB:=by
 have zb:CD (sub sz 1) e=AB:=ble_eq.mpr (by change sz - 1<=e;omega);have za:CD sz e=AB:=ble_eq.mpr (by omega);have z2:CD (CF sz) e=AB:=ble_eq.mpr (by omega);have ze:CC sz e=AC:=by cases h:CC sz e with | false=>rfl | true=>have:=beq_eq.mp h;omega
 have zd:CC (CF sz) e=AB:=beq_eq.mpr zk;have zc:CC (CF (CF sz)) e=AC:=by cases h:CC (CF (CF sz)) e with | false=>rfl | true=>have:=beq_eq.mp h;omega
 have v:∀ (ck':J->ac) (q:ac) a b g i f,
   ws=g.reverse++a::(i.reverse++b::f) ->
   i4 ls a.tt b.tt (if q then CA a.tt b.tt else CB a.tt b.tt)=AB ->
   (if q then o8 m j d (CG d 4) pz (CC (a9 ws) j) l ws
    a (CC (CB (sub pz a.c) d) d) b (CC (CB (sub pz b.c) d) d)
    (CA (c0 g) (c0 i)) (c0 f) g i (f5 ck' f) (CA a.tt b.tt)
    else o7 j d (CG d 4) pz (CC (a9 ws) j) l ws
    a (CC (CB (sub pz a.c) d) d) b (CC (CB (sub pz b.c) d) d)
    (CA (c0 g) (c0 i)) (c0 f) g i (f5 ck' f) (CB a.tt b.tt))=AB ->
   (j9 m j d AB e sz ls pz ws a b a.s1 b.s1 (CA (c0 g) (c0 i)) (e5 g i f) f q).any (fun s=>l s.ls s.pz s.ws)=AB:=by
  intro ck' q a b g i f t o h
  cases q<;>(
   simp only[o7,o8,ae,↓reduceIte] at o h;obtain ⟨zl,h⟩:=g0 h;rw[e9,e9,e9,af,af,af] at h;unfold j9
   simp only[ae,↓reduceIte,o,zl,ai,zb,za,z2,ze,zd,zc,
    aj,ak,an,ao,ap,
    j6]
   rcases h with h1 | h2 | h3 | h4
   . obtain ⟨hb,h1⟩:=g0 h1
     first | unfold J8 at h1 | unfold K1 at h1
     obtain ⟨hf,h1⟩:=g0 h1;simp only[j6] at hb
     (first | unfold j1 at h1 | unfold j2 at h1)
     simp only[k6,m5] at h1;simp only[hf,ai,ae,↓reduceIte,aq,m2,m3,af];left;left;left;exact ag.mpr ⟨hb,h1⟩
   . obtain ⟨_,h2⟩:=g0 h2;obtain ⟨hb,h2⟩:=g0 h2;simp only[j6] at hb
     first | unfold C5 at h2 | unfold C6 at h2
     obtain ⟨zh,h2⟩:=g0 h2;obtain ⟨u,h2⟩:=g0 h2;simp only[j6] at u;obtain ⟨r,h2⟩:=g0 h2;obtain ⟨hf,h2⟩:=g0 h2
     (first | unfold j1 at h2 | unfold j2 at h2);simp only[k6,m5] at h2
     simp only[hf,ai,ae,↓reduceIte,aq,m2,m3,af]
     first
     | (have hd:=z5 j (e0 d AC a b) a g i (f5 ck' f);simp only[e0,ae,↓reduceIte,m5] at hd;rw[hd] at r)
     | (have hd:=z5 j (e0 d AB a b) a g i (f5 ck' f);simp only[e0,↓reduceIte,m5] at hd;rw[hd] at r)
     left;left;right;exact ag.mpr ⟨ag.mpr ⟨ag.mpr ⟨zh,hb⟩,u⟩,ag.mpr ⟨r,h2⟩⟩
   . obtain ⟨_,h3⟩:=g0 h3;obtain ⟨hb,h3⟩:=g0 h3;simp only[j6] at hb
     first | unfold C5 at h3 | unfold C6 at h3
     obtain ⟨zg,h3⟩:=g0 h3;obtain ⟨u,h3⟩:=g0 h3;simp only[j6] at u;obtain ⟨r,h3⟩:=g0 h3;obtain ⟨hf,h3⟩:=g0 h3
     (first | unfold j1 at h3 | unfold j2 at h3);simp only[k6,m5] at h3
     simp only[hf,ai,ae,↓reduceIte,aq,m2,m3,af]
     first
     | (have hd:=z5 j (e0 d AC a b) b g i (f5 ck' f);simp only[e0,ae,↓reduceIte,m5] at hd;rw[hd] at r)
     | (have hd:=z5 j (e0 d AB a b) b g i (f5 ck' f);simp only[e0,↓reduceIte,m5] at hd;rw[hd] at r)
     left;right;exact ag.mpr ⟨ag.mpr ⟨ag.mpr ⟨zg,hb⟩,u⟩,ag.mpr ⟨r,h3⟩⟩
   . obtain ⟨zf,h4⟩:=g0 h4;have z1:a9 ws=j:=beq_eq.mp zf
     first | unfold As at h4 | unfold Av at h4
     obtain ⟨z0,h4⟩:=g0 h4;obtain ⟨y,h4⟩:=g0 h4;obtain ⟨hf,h4⟩:=g0 h4
     conv at y=>arg 1;arg 1;rw[<- z1]
     (first | unfold j1 at h4 | unfold j2 at h4);simp only[k6,m5] at h4
     simp only[hf,ai,ae,↓reduceIte,aq,m2,m3,af]
     first
     | (have hc:=(Q2 (e0 d AC a b) a b g i f).symm;simp only[e0,ae,↓reduceIte] at hc;rw[<- t] at hc;rw[hc] at y)
     | (have hc:=(Q2 (e0 d AB a b) a b g i f).symm;simp only[e0,↓reduceIte] at hc;rw[<- t] at hc;rw[hc] at y)
     right;exact ag.mpr ⟨z0,ag.mpr ⟨y,h4⟩⟩)
 let ck (w:J):=CC (CB (sub pz w.c) d) d
 have x:∀ (ck':J->ac) (fA fO:J->ac->J->ac->ℕ->ℕ->W J->W J->d7->ℕ->ac),
   (∀ a b p k g i f tt,fA a (ck' a) b (ck' b) p k g i f tt=AB->o7 j d (CG d 4) pz (CC (a9 ws) j) l ws a (ck a) b (ck b) p k g i f tt=AB) ->
   (∀ a b p k g i f tt,fO a (ck' a) b (ck' b) p k g i f tt=AB->o8 m j d (CG d 4) pz (CC (a9 ws) j) l ws a (ck a) b (ck b) p k g i f tt=AB) ->
   w5 ls fA fO (f5 ck' ws)=AB ->
    (i5 m j d AB e sz ls pz ws ws [] 0).any (fun s=>l s.ls s.pz s.ws)=AB:=by
  intro ck' fA fO zn zm z
  rw[Q9 ck' ls fA fO
   (fun a b p k _ _ g i f tt=>fA a (ck' a) b (ck' b) p k g i (f5 ck' (l7 f)) tt)
   (fun a b p k _ _ g i f tt=>fO a (ck' a) b (ck' b) p k g i (f5 ck' (l7 f)) tt)
   (fun _ _ _ _ _ _ _=>by simp only[j3])
   (fun _ _ _ _ _ _ _=>by simp only[j3]) ws] at z
  exact R5 m j d e sz ls pz l ws _ _
   (fun a b g i f t o h=>v ck' AC a b g i f t o (by simpa only[j3,ae,↓reduceIte] using zn a b _ _ g i _ _ h))
   (fun a b g i f t o h=>v ck' AB a b g i f t o (by simpa only[j3,↓reduceIte] using zm a b _ _ g i _ _ h)) z
 unfold G4
 cases n:CC (a9 ws) j
 . rw[u8];dsimp only;rw[Gn]
   cases ws.filter (fun w=>!m6 (xor j (0|||(0&&&f7 ws)|||e4 ws)) w) with
   | nil =>
    rw[S5];exact x ck _ _ (fun _ _ _ _ _ _ _ _=>by rw[n,F4];exact id) (fun _ _ _ _ _ _ _ _=>by rw[n,F6];exact id)
   | cons u1 zj =>
    cases zj with
    | nil =>
     exact x (fun _=>AC) _ _
      (fun a b _ _ _ _ _ _ h=>by rw[n];cases ha:CC a.tt u1.tt<;>cases hb:CC b.tt u1.tt<;>simp only[ha,hb] at h<;>first | (rw[F4] at h;exact h) | (rw[C1] at h;exact Z6 h))
      (fun a b _ _ _ _ _ _ h=>by rw[n];cases ha:CC a.tt u1.tt<;>cases hb:CC b.tt u1.tt<;>simp only[ha,hb] at h<;>first | (rw[F6] at h;exact h) | (rw[C2] at h;exact Z7 h))
    | cons u2 zi =>
     cases zi with
     | nil =>
      exact x (fun _=>AC) _ _
       (fun a b _ _ _ _ _ _ h=>by rw[n];cases ha:CC a.tt u1.tt<;>cases hb:CC b.tt u2.tt<;>simp only[ha,hb] at h<;>first | (rw[F4] at h;exact h) | (rw[C1] at h;exact Z6 h))
       (fun a b _ _ _ _ _ _ h=>by rw[n];cases ha:CC a.tt u1.tt<;>cases hb:CC b.tt u2.tt<;>simp only[ha,hb] at h<;>first | (rw[F6] at h;exact h) | (rw[C2] at h;exact Z7 h))
     | cons u3 tl3 =>
      rw[Ft];exact x (fun _=>AC) _ _ (fun _ _ _ _ _ _ _ _ h=>by rw[n];rw[C1] at h;exact Z6 h) (fun _ _ _ _ _ _ _ _ h=>by rw[n];rw[C2] at h;exact Z7 h)
 . rw[S5];exact x ck _ _ (fun _ _ _ _ _ _ _ _=>by rw[n];exact id) (fun _ _ _ _ _ _ _ _=>by rw[n];exact id)
lemma cG (l j e d ls pz:ℕ) (k:ℕ->ℕ->W J->ac) (ws:W J) :
  K7 l j e (CG e 4) (a9 ws) ls pz k ws (f5 (fun _=>AC) ws)=AB ->
   (i5 l j e AB d d ls pz ws ws [] 0).any (fun s=>k s.ls s.pz s.ws)=AB:=by
 have u:CD (sub d 1) d=AB:=ble_eq.mpr (by change d - 1<=d;omega);have t:CD d d=AB:=ble_eq.mpr (le_refl _);have r:CD (CF d) d=AC:=by cases h:CD (CF d) d with | false=>rfl | true=>have:=ble_eq.mp h;omega
 have w:CC d d=AB:=beq_eq.mpr rfl;have v:CC (CF d) d=AC:=by cases h:CC (CF d) d with | false=>rfl | true=>have:=beq_eq.mp h;omega
 unfold K7
 cases CC (a9 ws) j
 . intro x
   rw[Q9 (fun _=>AC) ls _ _
    (fun a b y p _ _ g i f tt=>I8 j e (CG e 4) pz k ws a b y p g i (f5 (fun _=>AC) (l7 f)) tt)
    (fun a b y p _ _ g i f tt=>I9 l j e (CG e 4) pz k ws a b y p g i (f5 (fun _=>AC) (l7 f)) tt)
    (fun _ _ _ _ _ _ _=>by simp only[j3])
    (fun _ _ _ _ _ _ _=>by simp only[j3]) ws] at x
   refine R5 l j e d d ls pz k ws _ _ ?_ ?_ x
   all_goals (
    intro a b g i f _ q h;dsimp only[I8,I9] at h;simp only[j3] at h;obtain ⟨hb,h⟩:=g0 h;obtain ⟨z,h⟩:=g0 h;obtain ⟨m,h⟩:=g0 h;obtain ⟨n,h⟩:=g0 h;obtain ⟨hf,h⟩:=g0 h;simp only[j6] at hb m;rw[e9] at m
    (first | unfold j1 at h | unfold j2 at h);simp only[k6,m5] at h
    unfold j9
    simp only[ae,↓reduceIte,q,z,hf,ai,u,t,r,w,v,
     aj,ak,al,an,ao,ap,
     j6,aq,bc,m2,m3,af,bq]
    first
    | (have hd:=P8 j (e0 e AC a b) g i (f5 (fun _=>AC) f);simp only[e0,ae,↓reduceIte,m5] at hd;rw[hd] at n)
    | (have hd:=P8 j (e0 e AB a b) g i (f5 (fun _=>AC) f);simp only[e0,↓reduceIte,m5] at hd;rw[hd] at n)
    left;left;exact ag.mpr ⟨ag.mpr ⟨hb,m⟩,ag.mpr ⟨n,h⟩⟩)
 . rw[T0];unfold Bc;refine R5 l j e d d ls pz k ws _ _ ?_ ?_
   all_goals (
    intro a b g i f _ q h;dsimp only at h;obtain ⟨z,h⟩:=g0 h;rw[e9,af] at h;unfold j9
    simp only[ae,↓reduceIte,q,z,ai,u,t,r,w,v,
     aj,ak,al,an,ao,ap,
     j6]
    rcases h with h1 | z2
    . obtain ⟨hb,h1⟩:=g0 h1;simp only[j6] at hb;obtain ⟨m,h1⟩:=g0 h1;simp only[j6] at m;obtain ⟨n,h1⟩:=g0 h1;obtain ⟨hf,h1⟩:=g0 h1
      (first | unfold j1 at h1 | unfold j2 at h1);simp only[k6,j3] at h1
      simp only[hf,ai,ae,↓reduceIte,aq,bc,m2,m3,af,bq]
      first
      | (have hd:=Q5 j (e0 e AC a b) g i (f4 f);simp only[e0,ae,↓reduceIte,j3] at hd;rw[hd] at n)
      | (have hd:=Q5 j (e0 e AB a b) g i (f4 f);simp only[e0,↓reduceIte,j3] at hd;rw[hd] at n)
      rw[e9] at m;left;left;exact ag.mpr ⟨ag.mpr ⟨hb,m⟩,ag.mpr ⟨n,h1⟩⟩
    . rw[e9,af] at z2;rcases z2 with h2 | h3
      . obtain ⟨o,h2⟩:=g0 h2;obtain ⟨z1,h2⟩:=g0 h2;obtain ⟨hf,h2⟩:=g0 h2
        (first | unfold j1 at h2 | unfold j2 at h2);simp only[k6,j3] at h2
        simp only[hf,ai,ae,↓reduceIte,aq,bc,m2,m3,af,bq]
        first
        | (have hc:=(z6 (e0 e AC a b) a g i f).symm;simp only[e0,ae,↓reduceIte] at hc;rw[hc] at o)
        | (have hc:=(z6 (e0 e AB a b) a g i f).symm;simp only[e0,↓reduceIte] at hc;rw[hc] at o)
        left;right;exact ag.mpr ⟨z1,ag.mpr ⟨o,h2⟩⟩
      . obtain ⟨o,h3⟩:=g0 h3;obtain ⟨z0,h3⟩:=g0 h3;obtain ⟨hf,h3⟩:=g0 h3
        (first | unfold j1 at h3 | unfold j2 at h3);simp only[k6,j3] at h3
        simp only[hf,ai,ae,↓reduceIte,aq,bc,m2,m3,af,bq]
        first
        | (have hc:=(z6 (e0 e AC a b) b g i f).symm;simp only[e0,ae,↓reduceIte] at hc;rw[hc] at o)
        | (have hc:=(z6 (e0 e AB a b) b g i f).symm;simp only[e0,↓reduceIte] at hc;rw[hc] at o)
        right;exact ag.mpr ⟨z0,ag.mpr ⟨o,h3⟩⟩)
lemma cI (m n f d sz ls pz:ℕ) (k:ℕ->ℕ->W J->ac) (ws:W J)
  (hsz:CF sz < d) :
  K8 m n f (CG f 4) ls pz (CC (CF (CF sz)) d) k ws (f4 ws)=AB ->
   (i5 m n f AB d sz ls pz ws ws [] 0).any (fun s=>k s.ls s.pz s.ws)=AB:=by
 have u:CD (sub sz 1) d=AB:=ble_eq.mpr (by change sz - 1<=d;omega);have t:CD sz d=AB:=ble_eq.mpr (by omega);have r:CD (CF sz) d=AB:=ble_eq.mpr (by omega);have w:CC sz d=AC:=by cases h:CC sz d with | false=>rfl | true=>have:=beq_eq.mp h;omega
 have v:CC (CF sz) d=AC:=by cases h:CC (CF sz) d with | false=>rfl | true=>have:=beq_eq.mp h;omega
 have o:∀ (l:ac) a b i j e,
   ws=i.reverse++a::(j.reverse++b::e) ->
   i4 ls a.tt b.tt (if l then CA a.tt b.tt else CB a.tt b.tt)=AB ->
   A3 m n f d sz pz k ws l a b i j e=AB ->
   (j9 m n f AB d sz ls pz ws a b a.s1 b.s1 (CA (c0 i) (c0 j)) (e5 i j e) e l).any (fun s=>k s.ls s.pz s.ws)=AB:=by
  intro l a b i j e _ g h
  cases l<;>(
   simp only[A3,ae,↓reduceIte] at g h;rw[f3] at h;obtain ⟨z,h⟩:=g0 h;rw[f3,f3,f3,f3,e9,e9,e9,af,af,af] at h;unfold j9
   simp only[ae,↓reduceIte,g,z,ai,u,t,r,w,v,
    aj,ak,an,ao,ap,
    j6]
   rcases h with h1 | h2 | h3 | h4
   . obtain ⟨hb,h1⟩:=g0 h1;obtain ⟨hf,h1⟩:=g0 h1;simp only[j6] at hb;rw[f3,f3] at h1;(first | unfold j1 at h1 | unfold j2 at h1);simp only[k6,j3] at h1;simp only[hf,ai,ae,↓reduceIte,aq,m2,m3,af];left;left;left;exact ag.mpr ⟨hb,h1⟩
   . obtain ⟨hb,h2⟩:=g0 h2;simp only[j6] at hb;rw[f3] at h2;obtain ⟨y,h2⟩:=g0 h2;obtain ⟨hf,h2⟩:=g0 h2;rw[f3,f3] at h2;(first | unfold j1 at h2 | unfold j2 at h2);simp only[k6,j3] at h2;simp only[hf,ai,ae,↓reduceIte,aq,m2,m3,af];left;left;right;exact ag.mpr ⟨ag.mpr ⟨y,hb⟩,h2⟩
   . obtain ⟨hb,h3⟩:=g0 h3;simp only[j6] at hb;rw[f3] at h3;obtain ⟨x,h3⟩:=g0 h3;obtain ⟨hf,h3⟩:=g0 h3;rw[f3,f3] at h3;(first | unfold j1 at h3 | unfold j2 at h3);simp only[k6,j3] at h3;simp only[hf,ai,ae,↓reduceIte,aq,m2,m3,af];left;right;exact ag.mpr ⟨ag.mpr ⟨x,hb⟩,h3⟩
   . rw[f3] at h4;obtain ⟨q,h4⟩:=g0 h4;obtain ⟨hf,h4⟩:=g0 h4;rw[f3,f3] at h4;(first | unfold j1 at h4 | unfold j2 at h4);simp only[k6,j3] at h4;simp only[hf,ai,ae,↓reduceIte,aq,m2,m3,af];right;rw[ah];refine ⟨q,?_⟩
     cases hc:CC (CF (CF sz)) d
     . simp only[hc,ae,↓reduceIte] at h4 ⊢;exact h4
     . simp only[hc,↓reduceIte] at h4 ⊢;obtain ⟨z0,h4⟩:=g0 h4;exact ag.mpr ⟨z0,h4⟩)
 unfold K8
 exact R5 m n f d sz ls pz k ws _ _
  (fun a b i j e p g h=>o AC a b i j e p g (by simpa only[A3,f3,ae,↓reduceIte] using h))
  (fun a b i j e p g h=>o AB a b i j e p g (by simpa only[A3,f3,↓reduceIte] using h))
lemma bW (f i m g e k2:ℕ) (p:ac×i1) :
  k4 f i m g e (CF (CF (CF k2))) p.1 p.2.ls p.2.pz p.2.ws=AB ->
   (v3 i p.2.ws||(v4 f g e (CF (CF k2)) p).any
    (fun q=>k4 f i m g e (CF (CF k2)) q.1 q.2.ls q.2.pz q.2.ws))=AB:=by
 cases s:p.1
 . unfold k4 v4;simp only[s,ae,↓reduceIte,aj,an,Q8];unfold S6;simp only[e9,S9,m4,af];intro h;rcases h with hg | d
   . exact inl hg
   . right;obtain ⟨r,d⟩:=g0 d;obtain ⟨o,d⟩:=g0 d;simp only[o,↓reduceIte,AP,bs]
     cases n:CC (g9 p.2.ws) (CF (CF (CF (CF k2))))
     . rw[n] at d
       have w:g9 p.2.ws<=CF (CF (CF k2)):=by
        have h1:=ble_eq.mp r
        have hne:g9 p.2.ws≠CF (CF (CF (CF k2))):=fun he=>by
         rw[beq_eq.mpr he] at n;cases n
        omega
       rw[Gg f g e (CF (CF (CF k2))) (g9 p.2.ws) p.2.ls p.2.pz _ p.2.ws w] at d;exact d
     . rw[n] at d;rw[beq_eq.mp n];rw[R2 f g e (CF (CF (CF k2))) p.2.ls p.2.pz _ p.2.ws] at d;exact d
 . unfold k4 v4;simp only[s,↓reduceIte,ai,ao,Q8];unfold T1;simp only[e9,S9,T0,Gm,m4,af];intro h;rcases h with hg | d
   . exact inl hg
   . right;obtain ⟨r,d⟩:=g0 d;have hle_all:g9 p.2.ws<=CF (CF (CF (CF k2))):=ble_eq.mp r
     cases j:CC (g9 p.2.ws) (CF (CF (CF (CF k2))))
     . rw[j] at d;simp only[↓reduceIte,ae,aq,AP,bs,af]
       have hneT:g9 p.2.ws≠CF (CF (CF (CF k2))):=fun he=>by
        rw[beq_eq.mpr he] at j;cases j
       cases l:CC (g9 p.2.ws) (CF (CF (CF k2)))
       . rw[l] at d
         have hne0:g9 p.2.ws≠CF (CF (CF k2)):=fun he=>by
          rw[beq_eq.mpr he] at l;cases l
         cases k:CC (CF (g9 p.2.ws)) (CF (CF (CF k2)))
         . rw[k] at d;rw[af] at d
           have hne1:CF (g9 p.2.ws)≠CF (CF (CF k2)):=fun he=>by
            rw[beq_eq.mpr he] at k;cases k
           have v:CF (g9 p.2.ws) < CF (CF (CF k2)):=by omega
           rcases d with hb | hu
           . left;exact cI f g e (CF (CF (CF k2))) (g9 p.2.ws) p.2.ls p.2.pz _ p.2.ws v hb
           . right;exact Aq f g e (d4 AC p.2.ws) (CF (CF (CF k2))) (g9 p.2.ws) p.2.ls p.2.pz AB _ p.2.ws (by omega) (ble_eq.mpr (by omega)).symm p.2.ws [] hu
         . rw[k] at d;rw[af] at d;have t:CF (g9 p.2.ws)=CF (CF (CF k2)):=beq_eq.mp k;rcases d with hb | hu
           . left;exact cH f g e (CF (CF (CF k2))) (g9 p.2.ws) p.2.ls p.2.pz _ p.2.ws t (by simpa[m4] using hb)
           . right;exact Aq f g e (d4 AC p.2.ws) (CF (CF (CF k2))) (g9 p.2.ws) p.2.ls p.2.pz AB _ p.2.ws (by omega) (ble_eq.mpr (by omega)).symm p.2.ws [] hu
       . rw[l] at d;rw[af] at d;have u:g9 p.2.ws=CF (CF (CF k2)):=beq_eq.mp l;rcases d with hb | hu
         . left;rw[u];exact cG f g e (CF (CF (CF k2))) p.2.ls p.2.pz _ p.2.ws (by simpa[m4] using hb)
         . right
           have y:AC=CD (CF (g9 p.2.ws)) (CF (CF (CF k2))):=by
            cases x:CD (CF (g9 p.2.ws)) (CF (CF (CF k2))) with
            | false=>rfl
            | true=>have:=ble_eq.mp x;omega
           exact Aq f g e (d4 AC p.2.ws) (CF (CF (CF k2))) (g9 p.2.ws) p.2.ls p.2.pz AC _ p.2.ws (by omega) y p.2.ws [] hu
     . rw[j] at d;obtain ⟨o,d⟩:=g0 d;simp only[o,↓reduceIte,AP,bs];rw[beq_eq.mp j];rw[R2 f g e (CF (CF (CF k2))) p.2.ls p.2.pz _ p.2.ws] at d;exact d
lemma Yx (f d g i e k2:ℕ) (ps:W (ac×i1))
  (k:ps.all (fun p=>!v3 d p.2.ws)=AB)
  (j:(ps.flatMap (v4 f i e (CF (CF k2)))).all
   (fun q=>!k4 f d g i e (CF (CF k2)) q.1 q.2.ls q.2.pz q.2.ws)=AB) :
  ps.all (fun p=>!k4 f d g i e (CF (CF (CF k2))) p.1 p.2.ls p.2.pz p.2.ws)=AB:=by
 rw[bt] at k j ⊢;intro p hp;have hg:v3 d p.2.ws=AC:=by simpa using k p hp
 rw[cj]
 cases h:k4 f d g i e (CF (CF (CF k2))) p.1 p.2.ls p.2.pz p.2.ws
 . rfl
 . exfalso;have l:=bW f d g i e k2 p h;rw[hg,ao,bz] at l;obtain ⟨q,hq,m⟩:=l;have hm:q ∈ ps.flatMap (v4 f i e (CF (CF k2))):=List.mem_flatMap.mpr ⟨p,hp,hq⟩;have:=j q hm;simp[m] at this
lemma Fm (g d f h e k2:ℕ) (rs:W i1)
  (j:rs.all (fun s=>!v3 d s.ws)=AB)
  (i:(rs.flatMap (fun s=>v4 g h e (CF (CF k2)) (AB,s))).all
   (fun q=>!k4 g d f h e (CF (CF k2)) q.1 q.2.ls q.2.pz q.2.ws)=AB) :
  rs.all (fun s=>!k4 g d f h e (CF (CF (CF k2))) AB s.ls s.pz s.ws)=AB:=by
 have h1:=Yx g d f h e k2 (rs.map (fun s=>(AB,s)))
  (by simpa[List.all_map,Function.comp] using j)
  (by simpa[List.flatMap_map,Function.comp] using i)
 simpa[List.all_map,Function.comp] using h1
def f8 (ws:W J):ℕ:=AE (motive:=fun _=>ℕ) 0 (fun x _ ih=>CE x.c ih) ws
def x5 (f d e k:ℕ) (l:W J):ac:=!l.isEmpty&&CD l.length (k+1)&&CC (CB (sub e (f8 l)) d) d&&CC (d4 (!CC l.length (k+1)) l) f&&(if CC l.length k then l4 f l else AB)
end FastEval
section Soundness
def K3 (x L:ℕ) (P:ℕ->Prop):Prop:=x < 32^L/\∀ l < L,c6 x l<=1/\(c6 x l=1->P l)
structure d8 (M:ℕ) (DA:W (ℕ×ℕ)) (DB:W (ℕ×ℕ)) (w:J):Prop where
 sub:w.tt&&&M=w.tt
 hlo:w.lo=r4 DA w.tt
 hhi:w.hi=r3 DA w.tt
 hs1:w.s1=w.lo^^^w.hi
 hs0:w.s0=w.lo&&&w.s1
 ha0:w.a0=w.s1^^^w.s0
 ha:K3 w.a DB.length (fun l=>w.tt&&&(DB.getD l (0,0)).1=0)
 hb:K3 w.b DB.length (fun l=>w.tt&&&(DB.getD l (0,0)).1=(DB.getD l (0,0)).1)
 hc:w.c=w.a|||w.b
 hnc:w.nc=n4 DB.length^^^w.c
lemma n0 {M:ℕ} {e:W (ℕ×ℕ)} {d:W (ℕ×ℕ)} {w:J}
  (hw:d8 M e d w) :
  K3 w.c d.length (fun l=>g2 (d.getD l (0,0)).1 w.tt=AB):=by
 refine ⟨hw.hc ▸ t4 hw.ha.1 hw.hb.1,fun l hl=>?_⟩;rw[hw.hc,p3];have ⟨i,h⟩:=hw.ha.2 l hl;have ⟨g,f⟩:=hw.hb.2 l hl;obtain ⟨h1,h2⟩:=Bd i g;refine ⟨h1,fun he=>(u6 _ _).mpr ?_⟩;rcases h2 he with ha | hb
 . exact inl (h ha)
 . exact inr (f hb)
lemma m9 {M:ℕ} {d:W (ℕ×ℕ)} {e:W (ℕ×ℕ)} {w:J}
  (hw:d8 M d e w) (r:ℕ) :
  w.s0.testBit r=if h:r < d.length then (w.tt.testBit d[r].1&&!w.tt.testBit d[r].2) else AC:=by
 rw[hw.hs0,hw.hs1,hw.hlo,hw.hhi,ar,ay,t6,t5];split_ifs with hr
 . cases w.tt.testBit d[r].1<;>cases w.tt.testBit d[r].2<;>rfl
 . rfl
lemma m7 {M:ℕ} {d:W (ℕ×ℕ)} {e:W (ℕ×ℕ)} {w:J}
  (hw:d8 M d e w) (r:ℕ) :
  w.s1.testBit r=if h:r < d.length then (w.tt.testBit d[r].1 != w.tt.testBit d[r].2) else AC:=by
 rw[hw.hs1,hw.hlo,hw.hhi,ay,t6,t5];split_ifs with hr
 . cases w.tt.testBit d[r].1<;>cases w.tt.testBit d[r].2<;>rfl
 . rfl
lemma v9 {M:ℕ} {d:W (ℕ×ℕ)} {e:W (ℕ×ℕ)} {w:J}
  (hw:d8 M d e w) (r:ℕ) :
  w.a0.testBit r=if h:r < d.length then (!w.tt.testBit d[r].1&&w.tt.testBit d[r].2) else AC:=by
 rw[hw.ha0,hw.hs0,hw.hs1,hw.hlo,hw.hhi,ay,ar,ay,t6,t5];split_ifs with hr
 . cases w.tt.testBit d[r].1<;>cases w.tt.testBit d[r].2<;>rfl
 . rfl
lemma aX {M:ℕ} {d:W (ℕ×ℕ)} {e:W (ℕ×ℕ)} {w:J}
  (hw:d8 M d e w):w.s0|||w.a0=w.s1:=by
 rw[hw.ha0,hw.hs0];apply aw;intro r;simp only[au,ay,ar]
 cases w.lo.testBit r<;>cases w.s1.testBit r<;>rfl
lemma cV {M:ℕ} {e:W (ℕ×ℕ)} {d:W (ℕ×ℕ)} {a b:J}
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
  d8 M e d ⟨tt,lo,hi,s0,s1,a0,xa,xb,xc,n4 d.length^^^xc⟩:=by
 refine ⟨?_,?_,?_,rfl,rfl,rfl,?_,?_,rfl,rfl⟩
 . rw[r7,ha.sub,hb.sub]
 . rw[ha.hlo,hb.hlo,cR]
 . rw[ha.hhi,hb.hhi,cP]
 . refine ⟨t4 ha.ha.1 hb.ha.1,fun l hl=>?_⟩;rw[p3];have ⟨u1,uP⟩:=ha.ha.2 l hl;have ⟨v1,vP⟩:=hb.ha.2 l hl;obtain ⟨h1,h2⟩:=Bd u1 v1;refine ⟨h1,fun he=>?_⟩;dsimp only;rw[r7];rcases h2 he with h | h
   . rw[uP h,Nat.zero_and]
   . rw[vP h,Nat.and_zero]
 . refine ⟨u4 ha.hb.1,fun l hl=>?_⟩;rw[u7];have ⟨u1,uP⟩:=ha.hb.2 l hl;have ⟨v1,vP⟩:=hb.hb.2 l hl;obtain ⟨h1,h2⟩:=S8 u1 v1;refine ⟨h1,fun he=>?_⟩;dsimp only;rw[r7,uP (h2 he).1,vP (h2 he).2,cm]
lemma dH {M:ℕ} {e:W (ℕ×ℕ)} {d:W (ℕ×ℕ)} {a b:J}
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
  d8 M e d ⟨tt,lo,hi,s0,s1,a0,xa,xb,xc,n4 d.length^^^xc⟩:=by
 refine ⟨?_,?_,?_,rfl,rfl,rfl,?_,?_,rfl,rfl⟩
 . rw[t7,ha.sub,hb.sub]
 . rw[ha.hlo,hb.hlo,dF]
 . rw[ha.hhi,hb.hhi,cX]
 . refine ⟨u4 ha.ha.1,fun l hl=>?_⟩;rw[u7];have ⟨u1,uP⟩:=ha.ha.2 l hl;have ⟨v1,vP⟩:=hb.ha.2 l hl;obtain ⟨h1,h2⟩:=S8 u1 v1;refine ⟨h1,fun he=>?_⟩;dsimp only;rw[t7,uP (h2 he).1,vP (h2 he).2];rfl
 . refine ⟨t4 ha.hb.1 hb.hb.1,fun l hl=>?_⟩;rw[p3];have ⟨u1,uP⟩:=ha.hb.2 l hl;have ⟨v1,vP⟩:=hb.hb.2 l hl;obtain ⟨h1,h2⟩:=Bd u1 v1;refine ⟨h1,fun he=>?_⟩;dsimp only;rw[t7];rcases h2 he with h | h
   . rw[uP h,bl,z8 (by rw[bn,cm])]
   . rw[vP h,z8 (by rw[bn,cm])]
lemma cW {M:ℕ} {d:W (ℕ×ℕ)} {e:W (ℕ×ℕ)} {a:J}
  (j:∀ pq ∈ d,M.testBit pq.1=AB/\M.testBit pq.2=AB)
  (f:∀ p ∈ e,p.1&&&M=p.1)
  (ha:d8 M d e a) :
  let k:=2^d.length - 1
  let lo:=k^^^a.lo
  let hi:=k^^^a.hi
  d8 M d e ⟨M^^^a.tt,lo,hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 . apply aw;intro r;have i:=congrArg (fun n=>n.testBit r) ha.sub;simp only[ar,ay] at i ⊢;revert i;cases M.testBit r<;>cases a.tt.testBit r<;>simp
 . rw[ha.hlo,cS (fun pq h=>(j pq h).1)]
 . rw[ha.hhi,cQ (fun pq h=>(j pq h).2)]
 . rw[ha.hs1];apply aw;intro r;simp only[ay]
   cases (2^d.length - 1).testBit r<;>cases a.lo.testBit r<;>cases a.hi.testBit r<;>rfl
 . rw[ha.ha0,ha.hs0,ha.hs1,ha.hlo,ha.hhi];apply aw;intro r;simp only[ar,ay,ax,t6,t5]
   by_cases hr:r < d.length
   . simp only[hr,↓reduceDIte,decide_true]
     cases a.tt.testBit d[r].1<;>cases a.tt.testBit d[r].2<;>rfl
   . simp[hr]
 . rw[ha.ha0];apply aw;intro r;simp only[ay]
   cases a.s1.testBit r<;>cases a.s0.testBit r<;>rfl
 . refine ⟨ha.hb.1,fun l hl=>?_⟩;obtain ⟨h1,hP⟩:=ha.hb.2 l hl;refine ⟨h1,fun he=>?_⟩
   have g:e.getD l (0,0) ∈ e:=by
    rw[cw,cx hl];exact cc hl
   dsimp only;rw[J2 (f _ g),hP he,Nat.xor_self]
 . refine ⟨ha.ha.1,fun l hl=>?_⟩;obtain ⟨h1,hP⟩:=ha.ha.2 l hl;refine ⟨h1,fun he=>?_⟩
   have g:e.getD l (0,0) ∈ e:=by
    rw[cw,cx hl];exact cc hl
   dsimp only;rw[J2 (f _ g),hP he,Nat.xor_zero]
 . rw[ha.hc,bl]
 . exact ha.hnc
lemma bK {M:ℕ} {o:W (ℕ×ℕ)} {e:W (ℕ×ℕ)} {a b:J} {pz:ℕ}
  (z0:∀ p ∈ e,p.1≠0)
  (ha:d8 M o e a) (hb:d8 M o e b)
  (m:pz < 32^e.length)
  (g:∀ l < e.length,16<=c6 pz l)
  (v:∀ l < e.length,c6 pz l<=30)
  (r:ac) :
  (if r then sub pz (CA (CB a.b b.nc) (CB b.b a.nc))
   else sub pz (CA (CB a.a b.nc) (CB b.a a.nc))) =
  (pz+(a.c&&&b.c)) - ((if r then a.a&&&b.a else a.a|||b.a)|||(if r then a.b|||b.b else a.b&&&b.b)):=by
 have n:∀ (w:J),d8 M o e w->∀ l < e.length,¬(c6 w.a l=1/\c6 w.b l=1):=by
  intro w hw l hl ⟨h1,h2⟩
  have z1:e.getD l (0,0) ∈ e:=by
   rw[cw,cx hl];exact cc hl
  have h0:=(hw.ha.2 l hl).2 h1;have hM:=(hw.hb.2 l hl).2 h2;exact z0 _ z1 (hM.symm.trans h0)
 have hnc_lt_a:a.nc < 32^e.length:=ha.hnc ▸ Gl (Ai _) (n0 ha).1;have hnc_lt_b:b.nc < 32^e.length:=hb.hnc ▸ Gl (Ai _) (n0 hb).1;have x:a.c < 32^e.length:=(n0 ha).1;have hbc_lt:b.c < 32^e.length:=(n0 hb).1
 have j:=Z8 e.length pz (a.c&&&b.c) m (u4 x) (fun l hl=>by
  rw[u7];have:=v l hl;have:=((n0 ha).2 l hl).1;have:=((n0 hb).2 l hl).1;have:=(S8 (by omega:c6 a.c l<=1) (by omega:c6 b.c l<=1)).1;omega)
 cases r<;>simp only[↓reduceIte,ae,i3,i8]
 . set d:=(a.a&&&b.nc)|||(b.a&&&a.nc)
   set zc:=(a.a|||b.a)|||(a.b&&&b.b)
   have q:d < 32^e.length:=t4 (u4 ha.ha.1) (u4 hb.ha.1);have k:zc < 32^e.length:=t4 (t4 ha.ha.1 hb.ha.1) (u4 ha.hb.1)
   have f:∀ l < e.length,c6 d l<=1/\c6 d l+c6 (a.c&&&b.c) l=c6 zc l:=by
    intro l hl;have h1:=(ha.ha.2 l hl).1;have h2:=(ha.hb.2 l hl).1;have h3:=(hb.ha.2 l hl).1;have h4:=(hb.hb.2 l hl).1;have h5:=n a ha l hl;have h6:=n b hb l hl;have u:=aZ h1 h2 h3 h4 h5 h6
    have t:c6 a.nc l=1^^^(c6 a.a l|||c6 a.b l):=by
     rw[ha.hnc,ha.hc,J7,I5 _ _ hl,p3]
    have s:c6 b.nc l=1^^^(c6 b.a l|||c6 b.b l):=by
     rw[hb.hnc,hb.hc,J7,I5 _ _ hl,p3]
    have z:c6 a.c l=c6 a.a l|||c6 a.b l:=by rw[ha.hc,p3]
    have y:c6 b.c l=c6 b.a l|||c6 b.b l:=by rw[hb.hc,p3]
    simpa[d,zc,p3,u7,t,s,z,y] using u
   have i:=l9 e.length pz d m q (fun l hl=>by
    have:=g l hl;have:=(f l hl).1;omega)
   have h:=l9 e.length (pz+(a.c&&&b.c)) zc j.1 k (fun l hl=>by
    rw[j.2 l hl];have:=g l hl;have:=(f l hl).1;have:=(f l hl).2;omega)
   exact Fv e.length _ _ i.1 h.1 (fun l hl=>by
    change c6 (pz - d) l=c6 (pz+(a.c&&&b.c) - zc) l;rw[i.2 l hl,h.2 l hl,j.2 l hl];have:=g l hl;have:=(f l hl).1;have:=(f l hl).2;omega)
 . set d:=(a.b&&&b.nc)|||(b.b&&&a.nc)
   set zc:=(a.a&&&b.a)|||(a.b|||b.b)
   have q:d < 32^e.length:=t4 (u4 ha.hb.1) (u4 hb.hb.1);have k:zc < 32^e.length:=t4 (u4 ha.ha.1) (t4 ha.hb.1 hb.hb.1)
   have f:∀ l < e.length,c6 d l<=1/\c6 d l+c6 (a.c&&&b.c) l=c6 zc l:=by
    intro l hl;have h1:=(ha.ha.2 l hl).1;have h2:=(ha.hb.2 l hl).1;have h3:=(hb.ha.2 l hl).1;have h4:=(hb.hb.2 l hl).1;have h5:=n a ha l hl;have h6:=n b hb l hl;have u:=bI h1 h2 h3 h4 h5 h6
    have t:c6 a.nc l=1^^^(c6 a.a l|||c6 a.b l):=by
     rw[ha.hnc,ha.hc,J7,I5 _ _ hl,p3]
    have s:c6 b.nc l=1^^^(c6 b.a l|||c6 b.b l):=by
     rw[hb.hnc,hb.hc,J7,I5 _ _ hl,p3]
    have z:c6 a.c l=c6 a.a l|||c6 a.b l:=by rw[ha.hc,p3]
    have y:c6 b.c l=c6 b.a l|||c6 b.b l:=by rw[hb.hc,p3]
    simpa[d,zc,p3,u7,t,s,z,y] using u
   have i:=l9 e.length pz d m q (fun l hl=>by
    have:=g l hl;have:=(f l hl).1;omega)
   have h:=l9 e.length (pz+(a.c&&&b.c)) zc j.1 k (fun l hl=>by
    rw[j.2 l hl];have:=g l hl;have:=(f l hl).1;have:=(f l hl).2;omega)
   exact Fv e.length _ _ i.1 h.1 (fun l hl=>by
    change c6 (pz - d) l=c6 (pz+(a.c&&&b.c) - zc) l;rw[i.2 l hl,h.2 l hl,j.2 l hl];have:=g l hl;have:=(f l hl).1;have:=(f l hl).2;omega)
lemma Yz {M:ℕ} {e:W (ℕ×ℕ)} {d:W (ℕ×ℕ)} {a b:J}
  (ha:d8 M e d a) (hb:d8 M e d b) (f:ac) :
  ∀ l < d.length,
   let za:=if f then a.a&&&b.a else a.a|||b.a
   let zb:=if f then a.b|||b.b else a.b&&&b.b
   let zc:=za|||zb
   c6 (a.c&&&b.c) l<=c6 zc l:=by
 intro l hl;have h1:=(ha.ha.2 l hl).1;have h2:=(ha.hb.2 l hl).1;have h3:=(hb.ha.2 l hl).1;have h4:=(hb.hb.2 l hl).1;rw[ha.hc,hb.hc]
 cases f<;>simp only[↓reduceIte,ae,u7,p3]
 . exact Zo h1 h2 h3 h4
 . exact aA h1 h2 h3 h4
lemma cM (M p q a b z:ℕ) (hz:z ∈ e8 M a b)
  (hd:z.testBit p≠z.testBit q) :
  a.testBit p≠a.testBit q\/b.testBit p≠b.testBit q:=by
 simp only[e8,bi,bh,bj] at hz
 rcases hz.1 with rfl | rfl<;>revert hd <;>
  simp only[ar,au] <;>
  cases a.testBit p<;>cases a.testBit q<;>cases b.testBit p<;>cases b.testBit q<;>simp
lemma cU (M p q:ℕ) (hp:M.testBit p=AB) (hq:M.testBit q=AB)
  (a z:ℕ) (hz:z ∈ g3 M a) (hd:z.testBit p≠z.testBit q) :
  a.testBit p≠a.testBit q:=by
 simp only[g3,bi,bj] at hz;rcases hz with ⟨rfl,_⟩;revert hd;simp only[ay,hp,hq]
 cases a.testBit p<;>cases a.testBit q<;>simp
lemma F9 (M p q a b z:ℕ) (hz:z ∈ e8 M a b)
  (hd:z.testBit p=AB/\z.testBit q=AC) :
  (a.testBit p=AB/\a.testBit q=AC)\/(b.testBit p=AB/\b.testBit q=AC):=by
 simp only[e8,bi,bh,bj] at hz
 rcases hz.1 with rfl | rfl<;>revert hd <;>
  simp only[ar,au] <;>
  cases a.testBit p<;>cases a.testBit q<;>cases b.testBit p<;>cases b.testBit q<;>simp
lemma cD (M p q a b z:ℕ) (hz:z ∈ e8 M a b)
  (hd:z.testBit p=AC/\z.testBit q=AB) :
  (a.testBit p=AC/\a.testBit q=AB)\/(b.testBit p=AC/\b.testBit q=AB):=by
 simp only[e8,bi,bh,bj] at hz
 rcases hz.1 with rfl | rfl<;>revert hd <;>
  simp only[ar,au] <;>
  cases a.testBit p<;>cases a.testBit q<;>cases b.testBit p<;>cases b.testBit q<;>simp
lemma E8 {M f:ℕ} {e:W (ℕ×ℕ)} {i:W (ℕ×ℕ)}
  (hp:∀ pq ∈ e,M.testBit pq.1=AB/\f.testBit pq.1=AB /\
            M.testBit pq.2=AB/\f.testBit pq.2=AC)
  {nu:ℕ} {zs:W ℕ} {ws:W J} (k:∀ w ∈ ws,d8 M e i w)
  (h:j0 (e8 M) (g3 M) f nu zs (ws.map J.tt).toFinset) :
  d4 AB ws=2^e.length - 1:=by
 apply aw;intro r;rw[m0,ax]
 by_cases hr:r < e.length
 . simp only[hr,decide_true,bz];have g:=hp _ (cc hr);have l:f.testBit e[r].1≠f.testBit e[r].2:=by simp[g.2.1,g.2.2.2]
   obtain ⟨t,ht,hd⟩:=Yq (fun w=>w.testBit e[r].1≠w.testBit e[r].2)
    l (cM M e[r].1 e[r].2) (cU M e[r].1 e[r].2 g.1 g.2.2.1) h
   obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp ht);refine ⟨w,hw,?_⟩;change w.s1.testBit r=AB;rw[m7 (k w hw)];simp[hr,hd]
 . simp only[hr,decide_false]
   cases h1:ws.any (fun w=>(e7 AB w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,hw,j⟩:=bz.mp h1;change w.s1.testBit r=AB at j;rw[m7 (k w hw)] at j;simp[hr] at j
lemma Ac {M e:ℕ} {d:W (ℕ×ℕ)} {f:W (ℕ×ℕ)}
  (hp:∀ pq ∈ d,M.testBit pq.1=AB/\e.testBit pq.1=AB /\
            M.testBit pq.2=AB/\e.testBit pq.2=AC)
  {zs:W ℕ} {ws:W J} (i:∀ w ∈ ws,d8 M d f w)
  (h:j0 (e8 M) (g3 M) e 0 zs (ws.map J.tt).toFinset) :
  d4 AC ws=2^d.length - 1:=by
 apply aw;intro r;rw[m0,ax]
 by_cases hr:r < d.length
 . simp only[hr,decide_true,bz];have j:=hp _ (cc hr);have k:e.testBit d[r].1=AB/\e.testBit d[r].2=AC:=⟨j.2.1,j.2.2.2⟩
   obtain ⟨t,ht,hd⟩:=Yr (fun w=>w.testBit d[r].1=AB/\w.testBit d[r].2=AC)
    k (F9 M d[r].1 d[r].2) h
   obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp ht);refine ⟨w,hw,?_⟩;change w.s0.testBit r=AB;rw[m9 (i w hw)];simp[hr,hd.1,hd.2]
 . simp only[hr,decide_false]
   cases h1:ws.any (fun w=>(e7 AC w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,hw,g⟩:=bz.mp h1;change w.s0.testBit r=AB at g;rw[m9 (i w hw)] at g;simp[hr] at g
lemma C3 {M e:ℕ} {d:W (ℕ×ℕ)} {g:W (ℕ×ℕ)}
  (hp:∀ pq ∈ d,M.testBit pq.1=AB/\e.testBit pq.1=AB /\
            M.testBit pq.2=AB/\e.testBit pq.2=AC)
  {k nu:ℕ} {zs:W ℕ} {ws:W J} (n:(ws.map J.tt).Nodup)
  (l:∀ w ∈ ws,d8 M d g w)
  (h:j0 (e8 M) (g3 M) e nu zs (ws.map J.tt).toFinset)
  (hle:zs.length<=k) (hc:ws.length=k+1) :
  d4 AC ws=2^d.length - 1:=by
 have f:=o2 h;rw[bR n,cb,hc] at f;have j:zs.length=k:=by omega
 apply aw;intro r;rw[m0,ax]
 by_cases hr:r < d.length
 . simp only[hr,decide_true,bz];have m:=hp _ (cc hr);have o:e.testBit d[r].1=AB/\e.testBit d[r].2=AC:=⟨m.2.1,m.2.2.2⟩
   obtain ⟨t,ht,hd⟩:=Ab (fun w=>w.testBit d[r].1=AB/\w.testBit d[r].2=AC)
    o (F9 M d[r].1 d[r].2) h (by rw[bR n,cb,hc,j])
   obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp ht);refine ⟨w,hw,?_⟩;change w.s0.testBit r=AB;rw[m9 (l w hw)];simp[hr,hd.1,hd.2]
 . simp only[hr,decide_false]
   cases h1:ws.any (fun w=>(e7 AC w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,hw,i⟩:=bz.mp h1;change w.s0.testBit r=AB at i;rw[m9 (l w hw)] at i;simp[hr] at i
lemma Z3 {M j:ℕ} {d:W (ℕ×ℕ)}
  (hp:∀ pq ∈ d,M.testBit pq.1=AB/\j.testBit pq.1=AB /\
            M.testBit pq.2=AB/\j.testBit pq.2=AC) :
  ∀ (zs:W ℕ) (nu:ℕ) (s:ad ℕ),j0 (e8 M) (g3 M) j nu zs s->s.card=zs.length ->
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
  . have q:z ∉ e:=fun hm=>y (hs ▸ bw _ hm);have l:=o2 t;rw[bv q] at l;have hs':s=insert a (insert b e):=by rw[hs];ext x;simp
    by_cases m:a ∈ e\/b ∈ e
    . have hrc:e.card >= zs.length:=by
       rw[hs'] at hc;simp only[bg] at hc;rcases m with ha' | hb'
       . rw[BN,AJ ha'] at hc;have:=ct b e;omega
       . rw[AJ hb'] at hc;have:=ct a e;omega
      have k:(insert z e).card=zs.length+1:=by
       rw[bv q];omega
      refine ⟨s,∅,de _,AX _,AK _,fun r hr=>?_⟩;have o:=hp _ (cc hr)
      obtain ⟨w,hw,hd⟩:=Ab (fun w=>w.testBit d[r].1=AB/\w.testBit d[r].2=AC)
       ⟨o.2.1,o.2.2.2⟩ (F9 M d[r].1 d[r].2) t k
      rcases bh.mp hw with rfl | hw'
      . rcases F9 M d[r].1 d[r].2 a b w hz hd with h1 | h2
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
            . subst v;rcases F9 M d[r].1 d[r].2 a b w hz z2 with h1 | h2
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
              . subst v;rcases cD M d[r].1 d[r].2 a b w hz z1 with h1 | h2
                . exact inr ⟨a,by simp,h1⟩
                . exact inr ⟨b,by simp,h2⟩
              . exact inr ⟨w,by simp[v,hw],z1⟩
        . have g:R' ⊆ e:=fun u hu=>(bh.mp (hR' hu)).resolve_left (fun he=>zb (he ▸ hu));have f:S' ⊆ e:=fun u hu=>(bh.mp (hS' hu)).resolve_left (fun he=>za (he ▸ hu));exact ⟨R',S',g.trans (fun u hu=>hs' ▸ by simp[hu]),f.trans (fun u hu=>hs' ▸ by simp[hu]),n,z0⟩
  . have q:z ∉ e:=fun hm=>y (hs ▸ bw _ hm);have l:=o2 t;rw[bv q] at l;have hs':s=insert a e:=by rw[hs];ext x;simp
    have i:a ∉ e:=by
     intro hm;rw[hs',AJ hm] at hc;simp only[bg] at hc;omega
    have zk:s.card=e.card+1:=by rw[hs',bv i]
    have k:(insert z e).card=zs.length+1:=by
     rw[bv q];simp only[bg] at hc;omega
    have zi:z=M^^^a:=bj.mp (bi.mp hz).1
    refine ⟨e,{a},fun u hu=>hs' ▸ by simp[hu],Finset.singleton_subset_iff.mpr (hs' ▸ by simp),
     Finset.disjoint_singleton_right.mpr i,fun r hr=>?_⟩
    have o:=hp _ (cc hr)
    obtain ⟨w,hw,hd⟩:=Ab (fun w=>w.testBit d[r].1=AB/\w.testBit d[r].2=AC)
     ⟨o.2.1,o.2.2.2⟩ (F9 M d[r].1 d[r].2) t k
    rcases bh.mp hw with rfl | hw'
    . right;refine ⟨a,dd _,?_⟩;rw[zi,ay,ay,o.1,o.2.2.1] at hd
      cases ha1:a.testBit d[r].1<;>cases ha2:a.testBit d[r].2<;>simp_all
    . exact inl ⟨w,hw',hd⟩
lemma Fo {M:ℕ} {e:W (ℕ×ℕ)} {z1:W (ℕ×ℕ)}
  (ws:W J) (h:∀ w ∈ ws,d8 M e z1 w)
  (R S:ad ℕ)
  (hR:R ⊆ (ws.map J.tt).toFinset) (hS:S ⊆ (ws.map J.tt).toFinset) (q:Disjoint R S)
  (z:∀ r (hr:r < e.length),
   (∃ u ∈ R,u.testBit e[r].1=AB/\u.testBit e[r].2=AC) \/
   (∃ u ∈ S,u.testBit e[r].1=AC/\u.testBit e[r].2=AB)) :
  l4 (2^e.length - 1) ws=AB:=by
 rw[J5,ah]
 set z0:=2^e.length - 1
 set d:=z0^^^e4 ws
 have y:∀ w ∈ ws,CB d w.s0≠0->w.tt ∈ R:=by
  intro w hw o
  have z2:∃ r,(d&&&w.s0).testBit r=AB:=by
   by_contra v;push Not at v;apply o;apply aw;intro r;have h0:(d&&&w.s0).testBit r=AC:=by cases hb:(d&&&w.s0).testBit r with | false=>rfl | true=>exact absurd hb (v r)
   rw[i3,cp,h0]
  obtain ⟨r,f⟩:=z2;rw[ar,ah] at f;have l:=f.2;rw[m9 (h w hw)] at l;split_ifs at l with hr;rw[ah,cj] at l;have j:w.s1.testBit r=AB:=by rw[m7 (h w hw)];simp[hr,l.1,l.2]
  have k:(e4 ws).testBit r=AC:=by
   have ho:=f.1;simp only[d,z0,ay,ax,hr,decide_true] at ho
   cases hd:(e4 ws).testBit r<;>simp[hd] at ho ⊢
  rcases z r hr with ⟨u,hu,g,i⟩ | ⟨u,hu,g,i⟩
  . obtain ⟨w',hw',rfl⟩:=az.mp (aF.mp (hR hu));have hw'_s1:w'.s1.testBit r=AB:=by rw[m7 (h w' hw')];simp[hr,g,i]
    have p:=I6 ws r k w hw w' hw' j hw'_s1;exact p ▸ hu
  . exfalso;obtain ⟨w',hw',rfl⟩:=az.mp (aF.mp (hS hu));have hw'_s1:w'.s1.testBit r=AB:=by rw[m7 (h w' hw')];simp[hr,g,i]
    have p:=I6 ws r k w hw w' hw' j hw'_s1;rw[<- p,l.1] at g;cases g
 have x:∀ w ∈ ws,CB d w.a0≠0->w.tt ∈ S:=by
  intro w hw o
  have z2:∃ r,(d&&&w.a0).testBit r=AB:=by
   by_contra v;push Not at v;apply o;apply aw;intro r;have h0:(d&&&w.a0).testBit r=AC:=by cases hb:(d&&&w.a0).testBit r with | false=>rfl | true=>exact absurd hb (v r)
   rw[i3,cp,h0]
  obtain ⟨r,f⟩:=z2;rw[ar,ah] at f;have m:=f.2;rw[v9 (h w hw)] at m;split_ifs at m with hr;rw[ah,cj] at m;have j:w.s1.testBit r=AB:=by rw[m7 (h w hw)];simp[hr,m.1,m.2]
  have k:(e4 ws).testBit r=AC:=by
   have ho:=f.1;simp only[d,z0,ay,ax,hr,decide_true] at ho
   cases hd:(e4 ws).testBit r<;>simp[hd] at ho ⊢
  rcases z r hr with ⟨u,hu,g,i⟩ | ⟨u,hu,g,i⟩
  . exfalso;obtain ⟨w',hw',rfl⟩:=az.mp (aF.mp (hR hu));have hw'_s1:w'.s1.testBit r=AB:=by rw[m7 (h w' hw')];simp[hr,g,i]
    have p:=I6 ws r k w hw w' hw' j hw'_s1;rw[<- p,m.1] at g;cases g
  . obtain ⟨w',hw',rfl⟩:=az.mp (aF.mp (hS hu));have hw'_s1:w'.s1.testBit r=AB:=by rw[m7 (h w' hw')];simp[hr,g,i]
    have p:=I6 ws r k w hw w' hw' j hw'_s1;exact p ▸ hu
 constructor
 . rw[bt];intro w hw;unfold m6;rw[af]
   by_cases h1:CB d w.s0=0
   . exact inl (beq_eq.mpr h1)
   . right;apply beq_eq.mpr;by_contra h2;exact cz.mp q (y w hw h1) (x w hw h2)
 . rw[BY];apply aw;intro r;rw[aE,ax]
   by_cases hr:r < e.length
   . simp only[hr,decide_true,bz];rcases z r hr with ⟨u,hu,g,i⟩ | ⟨u,hu,g,i⟩
     . obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp (hR hu));refine ⟨w,hw,?_⟩
       have s:CC (CB d w.a0) 0=AB:=beq_eq.mpr (by
        by_contra o;exact cz.mp q hu (x w hw o))
       unfold x4;simp only[s,↓reduceIte]
       by_cases t:CC (CB d w.s0) 0=AB
       . simp only[t,↓reduceIte];rw[m7 (h w hw)];simp[hr,g,i]
       . simp only[t,ae,↓reduceIte];rw[m9 (h w hw)];simp[hr,g,i]
     . obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp (hS hu));refine ⟨w,hw,?_⟩
       have t:CC (CB d w.s0) 0=AB:=beq_eq.mpr (by
        by_contra o;exact Finset.disjoint_right.mp q hu (y w hw o))
       unfold x4;simp only[t,↓reduceIte]
       by_cases s:CC (CB d w.a0) 0=AB
       . simp only[s,↓reduceIte];rw[m7 (h w hw)];simp[hr,g,i]
       . simp only[s,ae,↓reduceIte];rw[v9 (h w hw)];simp[hr,g,i]
   . simp only[hr,decide_false]
     cases ha:ws.any (fun w=>(x4 d w).testBit r)
     . rfl
     . exfalso;obtain ⟨w,hw,n⟩:=bz.mp ha;unfold x4 at n;split_ifs at n
       . rw[m7 (h w hw)] at n;simp[hr] at n
       . rw[v9 (h w hw)] at n;simp[hr] at n
       . rw[m9 (h w hw)] at n;simp[hr] at n
lemma Z9 {M d:ℕ} {f:W (ℕ×ℕ)} {l:W (ℕ×ℕ)}
  (hp:∀ pq ∈ f,M.testBit pq.1=AB/\d.testBit pq.1=AB /\
            M.testBit pq.2=AB/\d.testBit pq.2=AC)
  {k nu:ℕ} {zs:W ℕ} {ws:W J} (m:(ws.map J.tt).Nodup)
  (j:∀ w ∈ ws,d8 M f l w)
  (h:j0 (e8 M) (g3 M) d nu zs (ws.map J.tt).toFinset)
  (hle:zs.length<=k) (hc:ws.length=k) :
  l4 (2^f.length - 1) ws=AB:=by
 have g:=o2 h;rw[bR m,cb,hc] at g
 by_cases htight:zs.length+1=k
 . have o:=C3 hp m j h (Nat.le_refl _) (by omega);refine Fo ws j (ws.map J.tt).toFinset ∅ (de _) (AX _) (AK _) (fun r hr=>?_);left;have i:=congrArg (fun x=>x.testBit r) o;rw[m0,ax] at i;simp only[hr,decide_true,bz] at i;obtain ⟨w,hw,e⟩:=i;change w.s0.testBit r=AB at e;rw[m9 (j w hw)] at e;simp only[hr,↓reduceDIte,ah,cj] at e;exact ⟨w.tt,aF.mpr (az.mpr ⟨w,hw,rfl⟩),e.1,e.2⟩
 . have p:zs.length=k:=by omega
   obtain ⟨R,S,hR,hS,n,q⟩ :=
    Z3 hp zs nu (ws.map J.tt).toFinset h (by rw[bR m,cb,hc,p])
   exact Fo ws j R S hR hS n q
lemma aG {M j:ℕ} {d:W (ℕ×ℕ)} {p:W (ℕ×ℕ)}
  (hp:∀ pq ∈ d,M.testBit pq.1=AB/\j.testBit pq.1=AB /\
            M.testBit pq.2=AB/\j.testBit pq.2=AC)
  {k nu:ℕ} {zs:W ℕ} {nw:J} {r:W J} (z0:((nw::r).map J.tt).Nodup)
  (s:∀ w ∈ nw::r,d8 M d p w)
  (h:j0 (e8 M) (g3 M) j nu zs ((nw::r).map J.tt).toFinset)
  (hle:zs.length<=k) (hc:(nw::r).length=k) :
  (CC (CA (d4 AB r) nw.s0) (2^d.length - 1) ||
   CC (CA (d4 AB r) nw.a0) (2^d.length - 1))=AB:=by
 have o:=o2 h;rw[bR z0,cb,hc] at o
 have t:∃ R S:ad ℕ,R ⊆ ((nw::r).map J.tt).toFinset/\S ⊆ ((nw::r).map J.tt).toFinset/\Disjoint R S /\
   ∀ i (hi:i < d.length),
    (∃ u ∈ R,u.testBit d[i].1=AB/\u.testBit d[i].2=AC) \/
    (∃ u ∈ S,u.testBit d[i].1=AC/\u.testBit d[i].2=AB):=by
  by_cases htight:zs.length+1=k
  . have z2:=C3 hp z0 s h (Nat.le_refl _) (by omega);refine ⟨((nw::r).map J.tt).toFinset,∅,de _,AX _,AK _,fun i hi=>?_⟩;left;have q:=congrArg (fun x=>x.testBit i) z2;rw[m0,ax] at q;simp only[hi,decide_true,bz] at q;obtain ⟨w,hw,n⟩:=q;change w.s0.testBit i=AB at n;rw[m9 (s w hw)] at n;simp only[hi,↓reduceDIte,ah,cj] at n;exact ⟨w.tt,aF.mpr (az.mpr ⟨w,hw,rfl⟩),n.1,n.2⟩
  . exact Z3 hp zs nu _ h (by rw[bR z0,cb,hc];omega)
 obtain ⟨R,S,hR,hS,z1,z⟩:=t;have e:=s nw (by simp);have g:∀ w ∈ r,d8 M d p w:=fun w hw=>s w (by simp[hw])
 have y:∀ i,d.length<=i->(d4 AB r).testBit i=AC:=fun i hi=>by
  rw[m0];simp only[AQ];intro w hw;change ¬ w.s1.testBit i=AB;rw[m7 (g w hw)];simp[show ¬ i < d.length by omega]
 rw[af,BY,BY]
 by_cases v:nw.tt ∈ R
 . left;apply aw;intro i;rw[i8,au,ax]
   by_cases hi:i < d.length
   . simp only[hi,decide_true,af];rcases z i hi with ⟨u,hu,m,l⟩ | ⟨u,hu,m,l⟩
     . obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp (hR hu));rcases aN.mp hw with rfl | f
       . right;rw[m9 e];simp[hi,m,l]
       . left;rw[m0,bz];refine ⟨w,f,?_⟩;change w.s1.testBit i=AB;rw[m7 (g w f)];simp[hi,m,l]
     . obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp (hS hu));rcases aN.mp hw with rfl | f
       . exact absurd hu (cz.mp z1 v)
       . left;rw[m0,bz];refine ⟨w,f,?_⟩;change w.s1.testBit i=AB;rw[m7 (g w f)];simp[hi,m,l]
   . simp only[hi,decide_false,y i (cy hi),ao];rw[m9 e];simp[hi]
 . right;apply aw;intro i;rw[i8,au,ax]
   by_cases hi:i < d.length
   . simp only[hi,decide_true,af];rcases z i hi with ⟨u,hu,m,l⟩ | ⟨u,hu,m,l⟩
     . obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp (hR hu));rcases aN.mp hw with rfl | f
       . exact absurd hu v
       . left;rw[m0,bz];refine ⟨w,f,?_⟩;change w.s1.testBit i=AB;rw[m7 (g w f)];simp[hi,m,l]
     . obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp (hS hu));rcases aN.mp hw with rfl | f
       . right;rw[v9 e];simp[hi,m,l]
       . left;rw[m0,bz];refine ⟨w,f,?_⟩;change w.s1.testBit i=AB;rw[m7 (g w f)];simp[hi,m,l]
   . simp only[hi,decide_false,y i (cy hi),ao];rw[v9 e];simp[hi]
lemma Gd {M j:ℕ} {d:W (ℕ×ℕ)} {s:W (ℕ×ℕ)}
  (hp:∀ pq ∈ d,M.testBit pq.1=AB/\j.testBit pq.1=AB /\
            M.testBit pq.2=AB/\j.testBit pq.2=AC)
  {k nu:ℕ} {zs:W ℕ} {nw kw:J} {r:W J} (z2:((nw::kw::r).map J.tt).Nodup)
  (v:∀ w ∈ nw::kw::r,d8 M d s w)
  (h:j0 (e8 M) (g3 M) j nu zs ((nw::kw::r).map J.tt).toFinset)
  (hle:zs.length<=k) (hc:(nw::kw::r).length=k) :
  B2 (2^d.length - 1) (d4 AB r) nw.s0 nw.a0 kw.s0 kw.a0=AB:=by
 have q:=o2 h;rw[bR z2,cb,hc] at q
 have z:∃ R S:ad ℕ,R ⊆ ((nw::kw::r).map J.tt).toFinset/\S ⊆ ((nw::kw::r).map J.tt).toFinset/\Disjoint R S /\
   ∀ i (hi:i < d.length),
    (∃ u ∈ R,u.testBit d[i].1=AB/\u.testBit d[i].2=AC) \/
    (∃ u ∈ S,u.testBit d[i].1=AC/\u.testBit d[i].2=AB):=by
  by_cases htight:zs.length+1=k
  . have za:=C3 hp z2 v h (Nat.le_refl _) (by omega);refine ⟨((nw::kw::r).map J.tt).toFinset,∅,de _,AX _,AK _,fun i hi=>?_⟩;left;have y:=congrArg (fun x=>x.testBit i) za;rw[m0,ax] at y;simp only[hi,decide_true,bz] at y;obtain ⟨w,hw,m⟩:=y;change w.s0.testBit i=AB at m;rw[m9 (v w hw)] at m;simp only[hi,↓reduceDIte,ah,cj] at m;exact ⟨w.tt,aF.mpr (az.mpr ⟨w,hw,rfl⟩),m.1,m.2⟩
  . exact Z3 hp zs nu _ h (by rw[bR z2,cb,hc];omega)
 obtain ⟨R,S,hR,hS,l,zc⟩:=z;have e:=v nw (by simp);have f:=v kw (by simp);have n:∀ w ∈ r,d8 M d s w:=fun w hw=>v w (by simp[hw])
 have zb:∀ i,d.length<=i->(d4 AB r).testBit i=AC:=fun i hi=>by
  rw[m0];simp only[AQ];intro w hw;change ¬ w.s1.testBit i=AB;rw[m7 (n w hw)];simp[show ¬ i < d.length by omega]
 have g:∀ (b1 b2:ac),
   (b1=AB->nw.tt ∉ S)->(b1=AC->nw.tt ∉ R) ->
   (b2=AB->kw.tt ∉ S)->(b2=AC->kw.tt ∉ R) ->
   CA (CA (d4 AB r) (if b1 then nw.s0 else nw.a0)) (if b2 then kw.s0 else kw.a0)=2^d.length - 1:=by
  intro b1 b2 zd ze zf zg;apply aw;intro i;rw[i8,i8,au,au,ax]
  by_cases hi:i < d.length
  . simp only[hi,decide_true,af];rcases zc i hi with ⟨u,hu,p,o⟩ | ⟨u,hu,p,o⟩
    . obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp (hR hu));rcases aN.mp hw with rfl | hw'
      . cases b1;· exact absurd hu (ze rfl)
        . left;right;simp only[↓reduceIte];rw[m9 e];simp[hi,p,o]
      . rcases aN.mp hw' with rfl | t
        . cases b2;· exact absurd hu (zg rfl)
          . right;simp only[↓reduceIte];rw[m9 f];simp[hi,p,o]
        . left;left;rw[m0,bz];refine ⟨w,t,?_⟩;change w.s1.testBit i=AB;rw[m7 (n w t)];simp[hi,p,o]
    . obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp (hS hu));rcases aN.mp hw with rfl | hw'
      . cases b1;· left;right;simp only[↓reduceIte,ae];rw[v9 e];simp[hi,p,o]
        . exact absurd hu (zd rfl)
      . rcases aN.mp hw' with rfl | t
        . cases b2;· right;simp only[↓reduceIte,ae];rw[v9 f];simp[hi,p,o]
          . exact absurd hu (zf rfl)
        . left;left;rw[m0,bz];refine ⟨w,t,?_⟩;change w.s1.testBit i=AB;rw[m7 (n w t)];simp[hi,p,o]
  . simp only[hi,decide_false,zb i (cy hi),ao]
    cases b1<;>cases b2<;>simp only[↓reduceIte,ae]
    . rw[v9 e,v9 f];simp[hi]
    . rw[v9 e,m9 f];simp[hi]
    . rw[m9 e,v9 f];simp[hi]
    . rw[m9 e,m9 f];simp[hi]
 unfold B2;simp only[e9,af,BY]
 by_cases z0:nw.tt ∈ R<;>by_cases z1:kw.tt ∈ R
 . left;exact g AB AB (fun _=>cz.mp l z0) (by simp) (fun _=>cz.mp l z1) (by simp)
 . right;left;exact g AB AC (fun _=>cz.mp l z0) (by simp) (by simp) (fun _=>z1)
 . right;right;left;exact g AC AB (by simp) (fun _=>z0) (fun _=>cz.mp l z1) (by simp)
 . right;right;right;exact g AC AC (by simp) (fun _=>z0) (by simp) (fun _=>z1)
lemma Ad {M d:ℕ} {nb:ac} {zs:W ℕ} {ws:W J}
  (j:(ws.map J.tt).Nodup)
  (h:j0 (e8 M) (g3 M) d nb.toNat zs (ws.map J.tt).toFinset) (s:zs.length<=1) :
  v5 nb d (M^^^d) ws=AB:=by
 cases zs with
 | nil =>
  obtain ⟨a,rfl,ha⟩:=Q4 j h;simp[v5,ha]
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
     simp only[e8,bi,bh,bj] at hz;rcases q with ⟨h1,h2⟩ | ⟨h1,h2⟩
     . rcases hz.1 with he | he<;>simp[v5,e9,h1,h2,<- he]
     . rcases hz.1 with he | he
       . simp only[v5,e9,af,BY,i3];left;rw[h1,h2,bo,<- he]
       . simp only[v5,e9,af,BY,i8];right;rw[h1,h2,bl,<- he]
  . cases nb with
    | false=>simp at n
    | true =>
     change insert z e={d} at f;have k:z ∉ e:=fun hm=>i (hs ▸ bw _ hm)
     have m:e=∅:=by
      have hc:=congrArg Finset.card f;rw[bv k,cd] at hc;exact Finset.card_eq_zero.mp (by omega)
     subst m;have l:z=d:=AS (by simpa using f);subst l;have hs':(ws.map J.tt).toFinset={a}:=by simpa using hs
     obtain ⟨x,rfl,hx⟩:=Q4 j hs';simp only[g3,bi,bj] at hz
     have t:a=M^^^z:=by
      have:=congrArg (M^^^·) hz.1;simpa[<- BT] using this.symm
     simp[v5,e9,hx,t]
lemma Fx {M e:ℕ} {nb:ac} {zs:W ℕ} {ws:W J}
  (xd:(ws.map J.tt).Nodup) (zu:∀ w ∈ ws,w.tt&&&M=w.tt) (xb:e≠0) (xa:e≠M)
  (h:j0 (e8 M) (g3 M) e nb.toNat zs (ws.map J.tt).toFinset) (hle:zs.length<=2) :
  y4 nb M e (M^^^e) ws=AB:=by
 have j:∀ a:ℕ,a&&&M=a->(M^^^a)&&&a=0/\(M^^^a)|||a=M:=by
  intro a ha;constructor
  . apply aw;intro r;have hr:=congrArg (fun n=>n.testBit r) ha;simp only[ar,ay,cp] at hr ⊢;revert hr;cases M.testBit r<;>cases a.testBit r<;>simp
  . apply aw;intro r;have hr:=congrArg (fun n=>n.testBit r) ha;simp only[ar,au,ay] at hr ⊢;revert hr;cases M.testBit r<;>cases a.testBit r<;>simp
 by_cases h1:zs.length<=1
 . have zw:=Ad xd h h1
   cases ws with
   | nil=>simp[v5] at zw
   | cons a t =>
    cases t with
    | nil=>simpa[y4,v5] using zw
    | cons b t2 =>
     cases t2 with
     | nil =>
      simp only[v5,e9,af,BY] at zw;simp only[y4,e9,af,BY];rcases zw with h | h
      . right;right;left;exact h
      . right;right;right;left;exact h
     | cons _ _=>simp[v5] at zw
 . have zy:zs.length=2:=by omega
   have ze:=o2 h;rw[bR xd,cb,zy] at ze
   match zs,zy with
   | [z1,z2],_ =>
    have xv:∃ za o s1 g5,
      za.toNat+o.toNat<=nb.toNat /\
      q8 (e8 M) (g3 M) za (ws.map J.tt).toFinset z1 s1 /\
      q8 (e8 M) (g3 M) o s1 z2 g5/\g5={e}:=by
     rcases h with ⟨s1,⟨hs1,⟨g5,⟨zj,zd⟩ | ⟨xu,zj,zd⟩⟩⟩ | ⟨xw,hs1,⟨g5,⟨zj,zd⟩ | ⟨xu,zj,zd⟩⟩⟩⟩
     . exact ⟨AC,AC,s1,g5,by simp,hs1,zj,zd⟩
     . exact ⟨AC,AB,s1,g5,by simp;omega,hs1,zj,zd⟩
     . exact ⟨AB,AC,s1,g5,by simp;omega,hs1,zj,zd⟩
     . exact ⟨AB,AB,s1,g5,by cases nb<;>simp at xw xu,hs1,zj,zd⟩
    obtain ⟨za,o,s1,g5,zh,⟨A1,d,z,xk,hs0,rfl⟩,⟨A2,zr,s,xj,hs1,rfl⟩,zd⟩:=xv;have xr:z2 ∉ zr:=fun hm=>xj (hs1 ▸ bw _ hm)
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
       have zb:=j a (xs ▸ zu x (by simp));simp only[e8,bi,bh,bj] at l;rcases m with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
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
       simp only[e8,bi,bh,bj] at zc;rcases xf with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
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
       obtain ⟨w,hw,zk⟩:=zg;simp only[e8,bi,bh,bj] at l
       have zi:e=z1&&&w\/e=z1|||w:=by
        rcases zk with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        . exact l.1
        . rcases l.1 with h | h
          . left;rw[h,bo]
          . right;rw[h,bl]
       have g:∀ p q:ℕ,(p&&&q)&&&p=p&&&q/\(p&&&q)|||p=p /\
         (p|||q)&&&p=p/\(p|||q)|||p=p|||q:=fun p q=>by
        refine ⟨?_,?_,?_,?_⟩<;>(apply aw;intro r;simp only[ar,au];cases p.testBit r<;>cases q.testBit r<;>rfl)
       simp only[y4,e9,af,BY,i3,i8];rcases zn with rfl | rfl<;>rcases hw with rfl | rfl<;>rcases zi with h | h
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
        simp only[y4,e9,af,BY,i3,i8,r9];rcases zn with he | he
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
        obtain ⟨w,hw,zk⟩:=zg;simp only[e8,bi,bh,bj] at l
        have zi:e=z1&&&w\/e=z1|||w:=by
         rcases zk with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
         . exact l.1
         . rcases l.1 with h | h
           . left;rw[h,bo]
           . right;rw[h,bl]
        simp only[y4,e9,af,BY,i3,i8,r9];rcases xp with rfl | rfl<;>rcases hw with rfl | rfl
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
       simp only[e8,bi,bh,bj] at zc l
       have zi:e=z1&&&c\/e=z1|||c:=by
        rcases m with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        . exact l.1
        . rcases l.1 with h | h
          . left;rw[h,bo]
          . right;rw[h,bl]
       simp only[y4,e9,af,BY,i3,i8]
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
def h9 (ws:W J) (l:ℕ):ℕ:=(ws.map fun w=>c6 w.c l).sum
lemma Zg {M:ℕ} {e:W (ℕ×ℕ)} {d:W (ℕ×ℕ)}
  {ws:W J} (k:(ws.map J.tt).Nodup) (i:∀ w ∈ ws,d8 M e d w)
  {l:ℕ} (hl:l < d.length) :
  h9 ws l<=((ws.map J.tt).toFinset.filter (fun t=>g2 (d.getD l (0,0)).1 t=AB)).card:=by
 induction ws with
 | nil=>simp[h9]
 | cons w f ih =>
  have hnd':=bf.mp k;have g:=i w (by simp);have h:∀ x ∈ f,d8 M e d x:=fun x hx=>i x (ch _ hx);have iht:=ih hnd'.2 h;have ⟨hc1,m⟩:=(n0 g).2 l hl;simp only[h9,bL,da,AG,AR]
  have j:w.tt ∉ (f.map J.tt).toFinset.filter (fun t=>g2 (d.getD l (0,0)).1 t=AB) :=
   fun hm=>hnd'.1 (aF.mp (bi.mp hm).1)
  by_cases hf:g2 (d.getD l (0,0)).1 w.tt=AB
  . simp only[hf,↓reduceIte,bv j];unfold h9 at iht;omega
  . have n:c6 w.c l=0:=by
     by_contra hne;exact hf (m (by omega))
    simp only[hf,n,Nat.zero_add];exact iht
def q9 (f:ℕ->ad ℕ) (d:W (ℕ×ℕ)) (k nu pz:ℕ) (ws:W J):Prop :=
 pz < 32^d.length /\
 ∀ l < d.length,
  let e:=(d.getD l (0,0)).1
  let lb_l:=(d.getD l (0,0)).2
  c6 pz l<=30 /\
  ∃ u un:ℕ,∃ av:ad ℕ,
   un+nu<=1 /\
   m8 (e8 e) (g3 e) u un (f e) av /\
   (∀ w ∈ ws,j8 e av (w.tt&&&e)) /\
   c6 pz l+lb_l+h9 ws l=16+u+k
lemma Zr {d:ℕ->ad ℕ} {e:W (ℕ×ℕ)} {k f nu2 pz:ℕ} {ws:W J}
  (h:q9 d e k nu2 pz ws) (hle:f<=nu2) :
  q9 d e k f pz ws:=by
 refine ⟨h.1,fun l hl=>?_⟩;obtain ⟨j,u,un,av,hun,hr,i,g⟩:=h.2 l hl;exact ⟨j,u,un,av,by omega,hr,i,g⟩
lemma F0 {M e:ℕ} {avM_fn:ℕ->ad ℕ} {n:W (ℕ×ℕ)} {d:W (ℕ×ℕ)}
  (s:∀ p ∈ d,p.1&&&M=p.1/\e&&&p.1≠0/\e&&&p.1≠p.1 /\
   1<=p.2/\¬ k7 (e8 p.1) (g3 p.1) (e&&&p.1) (p.2 - 1) 1 (avM_fn p.1))
  {k nu pz:ℕ} {zs:W ℕ} {ws:W J}
  (z2:(ws.map J.tt).Nodup) (y:∀ w ∈ ws,d8 M n d w)
  (j:q9 avM_fn d k nu pz ws)
  (z0:j0 (e8 M) (g3 M) e nu zs (ws.map J.tt).toFinset) (hle:zs.length<=k) :
  pz&&&f9 d.length=f9 d.length:=by
 rw[u5 d.length pz j.1];intro l hl
 have v:d.getD l (0,0) ∈ d:=by
  rw[cw,cx hl];exact cc hl
 obtain ⟨f,q,o,hlb1,z1⟩:=s _ v;obtain ⟨_,u,un,av,z,r,h,heq⟩:=j.2 l hl
 have i:∀ t ∈ (ws.map J.tt).toFinset,j8 (d.getD l (0,0)).1 av (t&&&(d.getD l (0,0)).1):=by
  intro t ht;obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp ht);exact h w hw
 obtain ⟨m,hm_le,x⟩:=Fd f q o zs nu (ws.map J.tt).toFinset av z0 i;have g:=Gc r x
 have hge_lb:(d.getD l (0,0)).2<=u+m:=by
  by_contra hlt;exact z1 (R9 g (by omega) z)
 have hfc:=Zg z2 y hl;omega
lemma Zc {k m i:ℕ} {d:ac} {g sz ls pz:ℕ} {ws l:W J} {a b:J} :
  ∀ (l1 j:W J) (e:ℕ) (f:W J) (c:i1),
   (c ∈ j9 k m i d g sz ls pz ws a b (e7 d a) (e7 d b)
      (CA e (d4 d l1)) (e5 l (l1.reverse++j) f) f AC \/
    c ∈ j9 k m i d g sz ls pz ws a b (e7 d a) (e7 d b)
      (CA e (d4 d l1)) (e5 l (l1.reverse++j) f) f AB) ->
   c ∈ k5 k m i d g sz ls pz ws a (e7 d a) l (l1++(b::f)) j e:=by
 intro l1;induction l1 with
 | nil =>
  intro j e f c hc;simp only[cq,k5,bp,List.reverse_nil,A5,i8,cs] at hc ⊢;rcases hc with h | h
  . exact inl (inl h)
  . exact inl (inr h)
 | cons y ys ih =>
  intro j e f c hc;simp only[ci,k5,bp];right;apply ih (y::j) (CA e (e7 d y)) f c;simpa[be,bd,n8,i8,bk] using hc
lemma Zd {j k h:ℕ} {d:ac} {g sz ls pz:ℕ} {ws:W J} {a b:J} :
  ∀ (l0 i:W J) (e:ℕ) (l1 f:W J) (c:i1),
   (c ∈ j9 j k h d g sz ls pz ws a b (e7 d a) (e7 d b)
      (CA (CA e (d4 d l0)) (d4 d l1)) (e5 (l0.reverse++i) l1.reverse f) f AC \/
    c ∈ j9 j k h d g sz ls pz ws a b (e7 d a) (e7 d b)
      (CA (CA e (d4 d l0)) (d4 d l1)) (e5 (l0.reverse++i) l1.reverse f) f AB) ->
   c ∈ i5 j k h d g sz ls pz ws (l0++(a::(l1++(b::f)))) i e:=by
 intro l0;induction l0 with
 | nil =>
  intro i e l1 f c hc;simp only[cq,i5,bp,List.reverse_nil,A5,i8,cs] at hc ⊢;left;exact Zc l1 [] e f c (by simpa using hc)
 | cons y ys ih =>
  intro i e l1 f c hc;simp only[ci,i5,bp];right;apply ih (y::i) (CA e (e7 d y)) l1 f c;simpa[be,bd,n8,i8,bk] using hc
lemma aL {i j g:ℕ} {f sz ls pz:ℕ} {ws:W J} {a:J} :
  ∀ (l0 h:W J) (d:ℕ) (e:W J) (c:i1),
   c ∈ F7 i j g f sz ls pz ws a (CA d (d4 AC l0)) ((l0.reverse++h).reverse++e) e ->
   c ∈ v6 i j g f sz ls pz ws (l0++(a::e)) h d:=by
 intro l0;induction l0 with
 | nil =>
  intro h d e c hc;simp only[cq,v6,bp,List.reverse_nil,A5,i8,cs] at hc ⊢;left;exact hc
 | cons y ys ih =>
  intro h d e c hc;simp only[ci,v6,bp];right;apply ih (y::h) (CA d y.s0) e c;simpa[be,bd,n8,e7,i8,bk] using hc
lemma Go {l1 l2:W J} (hp:l1.Perm l2) (l:ℕ):h9 l1 l=h9 l2 l :=
 (hp.map _).sum_eq
lemma Yp {M:ℕ} {y:ℕ->ad ℕ} {zh:W (ℕ×ℕ)} {e:W (ℕ×ℕ)}
  {k nu pz:ℕ} {ws r:W J} {a b nw:J} (m:ac)
  (j:d8 M zh e a) (n:d8 M zh e b)
  (s:nw.tt=if m then a.tt|||b.tt else a.tt&&&b.tt)
  (zd:nw.c=(if m then a.a&&&b.a else a.a|||b.a)|||(if m then a.b|||b.b else a.b&&&b.b))
  (zq:nw.tt ∈ e8 M a.tt b.tt)
  (v:ws.Perm (a::b::r))
  (ze:q9 y e (k+1) nu pz ws)
  (zl:∀ l < e.length,16<=c6 pz l)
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
  q9 y e k nu pz' xb /\
  (z0 < 32^e.length/\∀ l < e.length,c6 z0 l<=30 /\
   c6 z0 l+c6 nw.c l=c6 pz l+c6 (a.c&&&b.c) l):=by
 have g:=n0 j;have h:=n0 n;have zn:a.c&&&b.c < 32^e.length:=u4 g.1
 have zp:nw.c < 32^e.length:=by
  rw[zd];cases m<;>simp only[↓reduceIte,ae]
  . exact t4 (t4 j.ha.1 n.ha.1) (u4 j.hb.1)
  . exact t4 (u4 j.ha.1) (t4 j.hb.1 n.hb.1)
 have z:∀ l < e.length,c6 nw.c l<=1:=by
  intro l hl;rw[zd];have h1:=(j.ha.2 l hl).1;have h2:=(j.hb.2 l hl).1;have h3:=(n.ha.2 l hl).1;have h4:=(n.hb.2 l hl).1
  cases m<;>simp only[↓reduceIte,ae,u7,p3]
  . exact aT h1 h2 h3 h4
  . exact aY h1 h2 h3 h4
 have zg:∀ l < e.length,c6 (a.c&&&b.c) l<=1:=by
  intro l hl;rw[u7];have h1:=(g.2 l hl).1;have h2:=(h.2 l hl).1;exact (S8 h1 h2).1
 have zm:=Z8 e.length pz (a.c&&&b.c) ze.1 zn (fun l hl=>by
  have:=(ze.2 l hl).1;have:=zg l hl;omega)
 have o:=l9 e.length (pz+(a.c&&&b.c)) nw.c zm.1 zp (fun l hl=>by
  rw[zm.2 l hl];have:=zl l hl;have:=z l hl;omega)
 have xa:=Yz j n m
 have d:∀ l < e.length,c6 ((pz+(a.c&&&b.c)) - nw.c) l<=30 /\
   15<=c6 ((pz+(a.c&&&b.c)) - nw.c) l /\
   c6 ((pz+(a.c&&&b.c)) - nw.c) l+c6 nw.c l=c6 pz l+c6 (a.c&&&b.c) l:=by
  intro l hl;rw[o.2 l hl,zm.2 l hl];have zw:=(ze.2 l hl).1;have h32:=zl l hl;have hcz:=z l hl;have hle_cz:c6 (a.c&&&b.c) l<=c6 nw.c l:=by rw[zd];exact xa l hl
  omega
 have i:∀ l (hl:l < e.length),
   let zo:=(e.getD l (0,0)).1;let lb_l:=(e.getD l (0,0)).2
   ∃ u' un':ℕ,∃ av':ad ℕ,
    un'+nu<=1 /\
    m8 (e8 zo) (g3 zo) u' un' (y zo) av' /\
    (∀ w ∈ (nw::a::b::r),j8 zo av' (w.tt&&&zo)) /\
    c6 ((pz+(a.c&&&b.c)) - nw.c) l+lb_l+h9 (nw::r) l=16+u'+k:=by
  intro l hl;obtain ⟨_,u,un,av,zt,zc,f,heq⟩:=ze.2 l hl;have q:a ∈ ws:=v.mem_iff.mpr (by simp);have p:b ∈ ws:=v.mem_iff.mpr (by simp);have zb:∀ x ∈ r,x ∈ ws:=fun x hx=>v.mem_iff.mpr (by simp[hx])
  have hsum_ws:h9 ws l=c6 a.c l+c6 b.c l+h9 r l:=by
   rw[Go v l];simp only[h9,bL,da];omega
  have hsum_nwr:h9 (nw::r) l=c6 nw.c l+h9 r l:=by
   simp only[h9,bL,da]
  have ⟨_,_,zk⟩:=d l hl;have zz:=(g.2 l hl).1;have zy:=(h.2 l hl).1
  by_cases t:c6 a.c l=0/\c6 b.c l=0
  . rcases Fr av (f a q) (f b p) zq with za | ⟨a',ha',b',hb',hab',hz'⟩
    . refine ⟨u+1,un,av,zt,Fn zc,?_,?_⟩
      . intro w hw;simp only[aN] at hw;rcases hw with rfl | hwa | hwb | zj
        . exact za
        . rw[hwa];exact f a q
        . rw[hwb];exact f b p
        . exact f w (zb w zj)
      . have x1:c6 (a.c&&&b.c) l=0:=by rw[u7,t.1,t.2];rfl
        omega
    . refine ⟨u+1,un,insert (nw.tt&&&(e.getD l (0,0)).1) av,zt,Fp zc ha' hb' hab' hz',?_,?_⟩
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
      . have x1:c6 (a.c&&&b.c) l=0:=by rw[u7,t.1,t.2];rfl
        omega
  . have zs:c6 a.c l=1\/c6 b.c l=1:=by omega
    have za:j8 (e.getD l (0,0)).1 av (nw.tt&&&(e.getD l (0,0)).1):=by
     rcases zs with zv | zu
     . rcases (u6 _ _).mp ((g.2 l hl).2 zv) with h0 | h1
       . rw[s];cases m<;>simp only[↓reduceIte,ae]
         . rw[r7,h0];left;simp
         . rw[t7,h0,BR];exact f b p
       . rw[s];cases m<;>simp only[↓reduceIte,ae]
         . rw[r7,h1,bo,bn,cm];exact f b p
         . rw[t7,h1,bl,z8 (by rw[bn,cm])];right;left;rfl
     . rcases (u6 _ _).mp ((h.2 l hl).2 zu) with h0 | h1
       . rw[s];cases m<;>simp only[↓reduceIte,ae]
         . rw[r7,h0];left;simp
         . rw[t7,h0,cs];exact f a q
       . rw[s];cases m<;>simp only[↓reduceIte,ae]
         . rw[r7,h1,bn,cm];exact f a q
         . rw[t7,h1,z8 (by rw[bn,cm])];right;left;rfl
    refine ⟨u,un,av,zt,zc,?_,?_⟩
    . intro w hw;simp only[aN] at hw;rcases hw with rfl | hwa | hwb | zj
      . exact za
      . rw[hwa];exact f a q
      . rw[hwb];exact f b p
      . exact f w (zb w zj)
    . have hrel:=(aS zz zy).2 zs;rw[u7] at zk;omega
 refine ⟨?_,o.1,fun l hl=>⟨(d l hl).1,(d l hl).2.2⟩⟩
 cases z2<;>cases z1
 . refine ⟨o.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=i l hl;exact ⟨(d l hl).1,u',un',av',hun',hr',fun w hw=>hav' w (by simp only[aN] at hw ⊢;tauto),heq'⟩
 . have zx:=l9 e.length ((pz+(a.c&&&b.c)) - nw.c) b.c o.1 h.1
    (fun l hl=>by have:=(d l hl).2.1;have:=(h.2 l hl).1;omega)
   refine ⟨zx.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=i l hl;have zw:=(d l hl).1;have x2:=(d l hl).2.1;have zu:=(h.2 l hl).1;rw[zx.2 l hl];refine ⟨by omega,u',un',av',hun',hr',fun w hw=>hav' w (by simp only[aN] at hw ⊢;tauto),?_⟩
   have zi:h9 (nw::b::r) l=c6 b.c l+h9 (nw::r) l:=by
    simp only[h9,bL,da];omega
   dsimp only at heq' ⊢;rw[zi];omega
 . have zf:=l9 e.length ((pz+(a.c&&&b.c)) - nw.c) a.c o.1 g.1
    (fun l hl=>by have:=(d l hl).2.1;have:=(g.2 l hl).1;omega)
   refine ⟨zf.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=i l hl;have zw:=(d l hl).1;have x2:=(d l hl).2.1;have zv:=(g.2 l hl).1;rw[zf.2 l hl];refine ⟨by omega,u',un',av',hun',hr',fun w hw=>hav' w (by simp only[aN] at hw ⊢;tauto),?_⟩
   have zi:h9 (nw::a::r) l=c6 a.c l+h9 (nw::r) l:=by
    simp only[h9,bL,da];omega
   dsimp only at heq' ⊢;rw[zi];omega
 . have zf:=l9 e.length ((pz+(a.c&&&b.c)) - nw.c) a.c o.1 g.1
    (fun l hl=>by have:=(d l hl).2.1;have:=(g.2 l hl).1;omega)
   have zr:=l9 e.length (((pz+(a.c&&&b.c)) - nw.c) - a.c) b.c zf.1 h.1
    (fun l hl=>by rw[zf.2 l hl];have:=(d l hl).2.1;have:=(g.2 l hl).1;have:=(h.2 l hl).1;omega)
   refine ⟨zr.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=i l hl;have zw:=(d l hl).1;have x2:=(d l hl).2.1;have zv:=(g.2 l hl).1;have zu:=(h.2 l hl).1;rw[zr.2 l hl,zf.2 l hl];refine ⟨by omega,u',un',av',hun',hr',hav',?_⟩
   have zi:h9 (nw::a::b::r) l=c6 a.c l+c6 b.c l+h9 (nw::r) l:=by
    simp only[h9,bL,da];omega
   dsimp only at heq' ⊢;rw[zi];omega
lemma Yu {M:ℕ} {m:ℕ->ad ℕ} {zc:W (ℕ×ℕ)} {d:W (ℕ×ℕ)}
  (y:∀ p ∈ d,p.1&&&M=p.1)
  {k pz:ℕ} {ws r:W J} {a nw:J}
  (zd:d8 M zc d a)
  (za:nw.tt=M^^^a.tt) (ze:nw.c=a.c)
  (z2:nw.tt ∈ g3 M a.tt)
  (v:ws.Perm (a::r))
  (n:q9 m d (k+1) 1 pz ws)
  (i:∀ l < d.length,16<=c6 pz l)
  (o:ac) :
  let z:=pz - a.c
  let pz':=if o then z - a.c else z
  let zh:=if o then nw::a::r else nw::r
  q9 m d k 0 pz' zh /\
  (z < 32^d.length/\∀ l < d.length,c6 z l<=30/\c6 z l=c6 pz l - c6 a.c l):=by
 have g:=n0 zd
 have e:=l9 d.length pz a.c n.1 g.1 (fun l hl=>by
  have:=i l hl;have:=(g.2 l hl).1;omega)
 have h:∀ l (hl:l < d.length),
   let z1:=(d.getD l (0,0)).1;let lb_l:=(d.getD l (0,0)).2
   ∃ u' un':ℕ,∃ av':ad ℕ,
    un'+0<=1 /\
    m8 (e8 z1) (g3 z1) u' un' (m z1) av' /\
    (∀ w ∈ (nw::a::r),j8 z1 av' (w.tt&&&z1)) /\
    c6 (pz - a.c) l+lb_l+h9 (nw::r) l=16+u'+k:=by
  intro l hl
  have zb:d.getD l (0,0) ∈ d:=by
   rw[cw,cx hl];exact cc hl
  obtain ⟨_,u,un,av,hun,t,f,heq⟩:=n.2 l hl;have j:a ∈ ws:=v.mem_iff.mpr (by simp);have s:∀ x ∈ r,x ∈ ws:=fun x hx=>v.mem_iff.mpr (by simp[hx])
  have hsum_ws:h9 ws l=c6 a.c l+h9 r l:=by
   rw[Go v l];simp only[h9,bL,da]
  have hsum_nwr:h9 (nw::r) l=c6 a.c l+h9 r l:=by
   simp only[h9,bL,da,ze]
  have hca1:=(g.2 l hl).1;have zg:=i l hl;rw[e.2 l hl]
  by_cases hca0:c6 a.c l=0
  . rcases Fs (y _ zb) av (f a j) z2 with q | ⟨a',ha',hz'⟩
    . refine ⟨u+1,un,av,by omega,Fn t,?_,by omega⟩;intro w hw;simp only[aN] at hw;rcases hw with rfl | hwa | z0
      . exact q
      . rw[hwa];exact f a j
      . exact f w (s w z0)
    . refine ⟨u+1,un+1,insert (nw.tt&&&(d.getD l (0,0)).1) av,by omega,Fq t ha' hz',?_,by omega⟩;intro w hw;simp only[aN] at hw;rcases hw with rfl | hwa | z0
      . exact inr (inr (cg _ _))
      . rw[hwa];rcases f a j with h0 | h1 | hm
        . exact inl h0
        . exact inr (inl h1)
        . exact inr (inr (cv hm))
      . rcases f w (s w z0) with h0 | h1 | hm
        . exact inl h0
        . exact inr (inl h1)
        . exact inr (inr (cv hm))
  . have hca1':c6 a.c l=1:=by omega
    have q:j8 (d.getD l (0,0)).1 av (nw.tt&&&(d.getD l (0,0)).1):=by
     rw[za,J2 (y _ zb)];rcases (u6 _ _).mp ((g.2 l hl).2 hca1') with h0 | h1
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
 . have zf:=l9 d.length (pz - a.c) a.c e.1 g.1
    (fun l hl=>by rw[e.2 l hl];have:=i l hl;have:=(g.2 l hl).1;omega)
   refine ⟨zf.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=h l hl;have h62:=(n.2 l hl).1;have zg:=i l hl;have hca:=(g.2 l hl).1;rw[zf.2 l hl,e.2 l hl];refine ⟨by omega,u',un',av',hun',hr',hav',?_⟩
   have hsc:h9 (nw::a::r) l=c6 a.c l+h9 (nw::r) l:=by
    simp only[h9,bL,da];omega
   rw[e.2 l hl] at heq';omega
lemma Aa {M:ℕ} {d u:W (ℕ×ℕ)}
  (i g sz ls pz:ℕ) (e:ac) (l:ℕ->ℕ->W J->ac) (ws:W J)
  (z1:∀ w ∈ ws,d8 M d u w)
  (zb:sz<=g) (ze:e=CD (CF sz) g) :
  ∀ n f,
   ws=f.reverse++n ->
   (v6 M (2^d.length - 1) i g sz ls pz ws n f (a9 f)).any (fun s=>l s.ls s.pz s.ws)=AB ->
    C7 M (2^d.length - 1) i (a9 ws) ls pz e l ws n f=AB:=by
 have z:CD sz g=AB:=ble_eq.mpr zb;intro n;induction n with
 | nil=>intro _ _ h;cases h
 | cons a m ih =>
  intro f y h;simp only[v6,aq,af] at h;change AA (motive:=fun _=>ac) (C7 M (2^d.length - 1) i (a9 ws) ls pz e l ws m (a::f)) AB _=AB;rw[e9,af];rcases h with h1 | h2
  . left;unfold F7 at h1
    cases hp':B1 ls a.tt (xor M a.tt)
    . simp only[hp',aj,↓reduceIte,bc,ae] at h1
    cases hg':CC (CB (sub pz a.c) i) i
    . simp only[hp',hg',ai,aj,ae,↓reduceIte,bc] at h1
    cases hf':t9 M (xor M a.tt) ws
    . simp only[hp',hg',hf',ai,aj,ae,↓reduceIte,bc] at h1
    simp only[hp',hg',hf',ai,ae,↓reduceIte,aq,m2,List.any_cons,bc,bq,z,ak,<- ze,m4,af] at h1;simp only[Bf,g4,A8,k6,m4]
    have p:CC (CA (d4 AC ws) a.s1) (2^d.length - 1)=AB:=by
     have z0:a ∈ ws:=y ▸ by simp
     have o:=z1 a z0
     have zc:∀ r,d.length<=r->(d4 AC ws|||a.s1).testBit r=AC:=fun r hr=>by
      rw[au,m0,m7 o]
      have h1:ws.any (fun w=>(e7 AC w).testBit r)=AC:=by
       simp only[AQ];intro w hw;change ¬ w.s0.testBit r=AB;rw[m9 (z1 w hw)];simp[show ¬ r < d.length by omega]
      simp[h1,show ¬ r < d.length by omega]
     have k:∀ (x:ℕ),CA (CA (d4 AC f) (d4 AC m)) a.a0=x ->
       (x=2^d.length - 1\/CA x a.s0=2^d.length - 1) ->
       CA (d4 AC ws) a.s1=2^d.length - 1:=by
      intro x hx v;apply aw;intro r;rw[i8,ax]
      by_cases hr:r < d.length
      . simp only[hr,decide_true]
        have t:(x|||a.s0).testBit r=AB:=by
         rcases v with rfl | v
         . rw[au,ax];simp[hr]
         . rw[<- i8,v,ax];simp[hr]
        rw[<- hx] at t
        have q:d4 AC ws|||a.s1=((d4 AC f|||d4 AC m)|||a.a0)|||a.s0:=by
         rw[y,z9,Ao,n8,<- aX o];apply aw;intro j;simp only[au,e7]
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
    have za:a9 (a::f)=CA (a9 f) a.s0:=by
     change a.s0|||a9 f=a9 f|||a.s0;exact bl _ _
    rw[<- za] at h2;exact ih (a::f) (by simpa[be,bd] using y) h2
lemma P9 {L pz δ c:ℕ}
  (n:pz < 32^L) (j:∀ l < L,16<=c6 pz l)
  (hδ_lt:δ < 32^L) (hδ_le:∀ l < L,c6 δ l<=1)
  (k:c < 32^L) (m:∀ l < L,c6 c l<=1)
  (h1:CC (CB (sub pz δ) (f9 L)) (f9 L)=AB)
  (h2:CC (CB (sub (sub pz δ) c) (f9 L)) (f9 L)=AB) :
  CC (CB (sub pz c) (f9 L)) (f9 L)=AB:=by
 have d:=l9 L pz δ n hδ_lt (fun l hl=>by have:=j l hl;have:=hδ_le l hl;omega)
 have i:∀ l < L,16<=c6 (pz - δ) l :=
  (u5 L (pz - δ) d.1).mp (by simpa[i3,BY] using h1)
 have f:=l9 L (pz - δ) c d.1 k (fun l hl=>by have:=i l hl;have:=m l hl;omega)
 have g:∀ l < L,16<=c6 (pz - δ - c) l :=
  (u5 L (pz - δ - c) f.1).mp (by simpa[i3,BY] using h2)
 have e:=l9 L pz c n k (fun l hl=>by have:=j l hl;have:=m l hl;omega)
 exact beq_eq.mpr ((u5 L (pz - c) e.1).mpr fun l hl=>by
  have hA:=d.2 l hl;have hB:=f.2 l hl;have hC:=e.2 l hl;have hG:=g l hl;omega)
lemma Fu {L x1 y1 x2 y2:ℕ}
  (h:x1 < 32^L/\∀ l < L,c6 x1 l<=1)
  (f:y1 < 32^L/\∀ l < L,c6 y1 l<=1)
  (g:x2 < 32^L/\∀ l < L,c6 x2 l<=1)
  (e:y2 < 32^L/\∀ l < L,c6 y2 l<=1) :
  CA (CB x1 y1) (CB x2 y2) < 32^L /\
  ∀ l < L,c6 (CA (CB x1 y1) (CB x2 y2)) l<=1:=by
 have d:∀ a b:ℕ,a < 32^L->b < 32^L->(a&&&b) < 32^L/\(a|||b) < 32^L:=by
  intro a b ha hb;have i:(32:ℕ)^L=2^(5*L):=by rw[BQ]
  rw[i] at ha hb ⊢;constructor
  . exact Nat.and_lt_two_pow a hb
  . exact Nat.or_lt_two_pow ha hb
 have h1:=(d x1 y1 h.1 f.1).1;have h2:=(d x2 y2 g.1 e.1).1;refine ⟨(d _ _ h1 h2).2,fun l hl=>?_⟩;simp only[i8,i3,p3,u7];have a1:=h.2 l hl;have b1:=f.2 l hl;have a2:=g.2 l hl;have b2:=e.2 l hl
 have:∀ p q r s:ℕ,p<=1->q<=1->r<=1->s<=1->((p&&&q)|||(r&&&s))<=1:=by
  intro p q r s hp hq hr hs
  interval_cases p<;>interval_cases q<;>interval_cases r<;>interval_cases s<;>decide
 exact this _ _ _ _ a1 b1 a2 b2
lemma S7 {M:ℕ} {e d:W (ℕ×ℕ)} {w:J} (hw:d8 M e d w) :
  w.nc < 32^d.length/\∀ l < d.length,c6 w.nc l<=1:=by
 have hc:=n0 hw;have h1:n4 d.length < 32^d.length:=Ai d.length;have f:(32:ℕ)^d.length=2^(5*d.length):=by rw[BQ]
 rw[hw.hnc];refine ⟨by rw[f];exact Nat.xor_lt_two_pow (f ▸ h1) (f ▸ hc.1),fun l hl=>?_⟩;rw[J7,I5 d.length l hl];have hcl:=(hc.2 l hl).1
 interval_cases c6 w.c l<;>decide
lemma Fj {M:ℕ} {e j:W (ℕ×ℕ)} {ws:W J} {a b:J} (f:ac)
  (k:∀ w ∈ ws,d8 M e j w) (ha:a ∈ ws) (hb:b ∈ ws)
  (h:CA (a9 ws) (CB (if f then CA a.lo b.lo else CB a.lo b.lo)
   (xor (if f then CA a.lo b.lo else CB a.lo b.lo)
        (if f then CA a.hi b.hi else CB a.hi b.hi)))=2^e.length - 1) :
  a9 ws=2^e.length - 1:=by
 apply aw;intro r;have ha':=k a ha;have hb':=k b hb;have g:=congrArg (fun x=>x.testBit r) h;rw[i8,i3,r9,au,ar,ay] at g;rw[<- g]
 cases d:(a9 ws).testBit r
 . simp only[ao]
   have m:a.s0.testBit r=AC:=by
    by_contra h1;have ht:a.s0.testBit r=AB:=by cases h2:a.s0.testBit r<;>simp_all
    have i:(a9 ws).testBit r=AB:=by
     rw[m4,m0,bz];exact ⟨a,ha,ht⟩
    rw[i] at d;cases d
   have l:b.s0.testBit r=AC:=by
    by_contra h1;have ht:b.s0.testBit r=AB:=by cases h2:b.s0.testBit r<;>simp_all
    have i:(a9 ws).testBit r=AB:=by
     rw[m4,m0,bz];exact ⟨b,hb,ht⟩
    rw[i] at d;cases d
   rw[ha'.hs0,ha'.hs1,ar,ay] at m;rw[hb'.hs0,hb'.hs1,ar,ay] at l
   cases f<;>simp only[ae,↓reduceIte,i3,i8,ar,au] <;>
   cases hal:a.lo.testBit r<;>cases hah:a.hi.testBit r<;>cases hbl:b.lo.testBit r<;>cases hbh:b.hi.testBit r<;>simp_all
 . simp
lemma aQ {M:ℕ} {d e:W (ℕ×ℕ)} {a b:J}
  (ha:d8 M d e a) (hb:d8 M d e b) (f:ac) (r:ℕ) :
  (let g:=if f then CA a.lo b.lo else CB a.lo b.lo
   let h:=if f then CA a.hi b.hi else CB a.hi b.hi
   CB g (xor g h)).testBit r=AB->a.s0.testBit r=AB\/b.s0.testBit r=AB:=by
 cases f <;>
  simp only[ae,↓reduceIte,ha.hs0,ha.hs1,hb.hs0,hb.hs1,
   i3,i8,r9,ar,au,ay] <;>
  cases a.lo.testBit r<;>cases a.hi.testBit r<;>cases b.lo.testBit r<;>cases b.hi.testBit r<;>simp
lemma aR {M:ℕ} {d e:W (ℕ×ℕ)} {a b:J}
  (ha:d8 M d e a) (hb:d8 M d e b) (f:ac) (r:ℕ) :
  (let g:=if f then CA a.lo b.lo else CB a.lo b.lo
   let h:=if f then CA a.hi b.hi else CB a.hi b.hi
   xor g h).testBit r=AB->a.s1.testBit r=AB\/b.s1.testBit r=AB:=by
 cases f <;>
  simp only[ae,↓reduceIte,ha.hs1,hb.hs1,
   i3,i8,r9,ar,au,ay] <;>
  cases a.lo.testBit r<;>cases a.hi.testBit r<;>cases b.lo.testBit r<;>cases b.hi.testBit r<;>simp
lemma R4 {ws e f d:W J} {a b w:J}
  (g:ws=e.reverse++a::(f.reverse++b::d)) (h:w ∈ e5 e f d):w ∈ ws:=by
 rw[g];unfold e5 at h;simp only[bp,List.mem_reverse] at h ⊢;rcases h with h | h | h<;>simp[h]
lemma Q3 {M:ℕ} {d f:W (ℕ×ℕ)} {DC:ℕ} {ws i j h:W J} {a b k:J} {DD:ac}
  (l:∀ w ∈ ws,d8 M d f w) (g:ws=i.reverse++a::(j.reverse++b::h))
  (hk:k=a\/k=b)
  (o:d4 AC (e0 DC DD a b::k::e5 i j h)=2^d.length - 1) :
  a9 ws=2^d.length - 1:=by
 rw[m4];have ha:d8 M d f a:=l a (g ▸ by simp)
 have hb:d8 M d f b:=l b (g ▸ by simp)
 apply aw;intro r;rw[ax,m0]
 by_cases hr:r < d.length
 . simp only[hr,decide_true,bz]
   have n:(d4 AC (e0 DC DD a b::k::e5 i j h)).testBit r=AB:=by
    rw[o,ax];simp[hr]
   rw[m0,bz] at n;rcases n with ⟨w,m,e⟩;simp only[aN] at m;rcases m with rfl | rfl | p
   . rcases aQ ha hb DD r e with ha' | hb'
     . exact ⟨a,g ▸ by simp,ha'⟩
     . exact ⟨b,g ▸ by simp,hb'⟩
   . rcases hk with rfl | rfl
     . exact ⟨w,g ▸ by simp,e⟩
     . exact ⟨w,g ▸ by simp,e⟩
   . exact ⟨w,R4 g p,e⟩
 . simp only[hr,decide_false,AQ];intro w hw;change ¬ w.s0.testBit r=AB;rw[m9 (l w hw)];simp[hr]
lemma Yj (ws:W J) (r:ℕ) :
  (e4 ws).testBit r=AB <->
   ∃ l1 w1 l2 w2 l3,ws=l1++w1::l2++w2::l3/\w1.s1.testBit r=AB/\w2.s1.testBit r=AB:=by
 induction ws with
 | nil =>
  simp only[e4,cp,ae,false_iff,not_exists];intro l1 w1 l2 w2 l3 ⟨h,_⟩;cases l1<;>cases h
 | cons w tl ih =>
  simp only[e4,au,ar,af,ah,Au,bz,ih];constructor
  . rintro (⟨hw,⟨w2,f,e⟩⟩ | ⟨l1,w1,l2,w2,l3,g,h1,h2⟩)
    . obtain ⟨l2,l3,rfl⟩:=AZ f;exact ⟨[],w,l2,w2,l3,by simp,hw,e⟩
    . exact ⟨w::l1,w1,l2,w2,l3,by simp[g],h1,h2⟩
  . rintro ⟨l1,w1,l2,w2,l3,d,h1,h2⟩
    cases l1 with
    | nil =>
     simp only[cq] at d;rcases d with ⟨rfl,rfl⟩;left;exact ⟨h1,⟨w2,by simp,h2⟩⟩
    | cons x l1' =>
     simp only[ci,List.cons.injEq] at d;rcases d with ⟨rfl,rfl⟩;right;exact ⟨l1',w1,l2,w2,l3,rfl,h1,h2⟩
lemma E6 {M:ℕ} {e q:W (ℕ×ℕ)} {n:ℕ}
  {ws k l d:W J} {a b i w:J} {p:ac}
  (zt:(ws.map J.tt).Nodup) (zh:∀ u ∈ ws,d8 M e q u)
  (z:ws=k.reverse++a::(l.reverse++b::d))
  (zj:i=a\/i=b) (t:w ∈ e5 k l d)
  (v:m6 ((2^e.length - 1)^^^e4 ws) w=AC) :
  l4 (2^e.length - 1) (e0 n p a b::i::e5 k l d)=AC:=by
 set o:=2^e.length - 1
 have ha:d8 M e q a:=zh a (z ▸ by simp)
 have hb:d8 M e q b:=zh b (z ▸ by simp)
 have zc:w ∈ ws:=R4 z t;have s:d8 M e q w:=zh w zc
 have j:(a::b::e5 k l d).map J.tt |>.Nodup:=by
  have hp:List.Perm (a::b::e5 k l d) ws:=by
   rw[z];unfold e5;have h1:List.Perm (k.reverse++a::(l.reverse++b::d)) (a::(k.reverse++(l.reverse++b::d))):=BH
   have h2:List.Perm (k.reverse++(l.reverse++b::d)) (b::(k.reverse++(l.reverse++d))):=by
    rw[<- bd];exact List.perm_middle.trans (by simp)
   exact (h1.trans (List.Perm.cons a h2)).symm
  exact (hp.map J.tt).nodup_iff.mpr zt
 have zo:w.tt≠a.tt:=fun zk=>(bf.mp j).1 (zk ▸ az.mpr ⟨w,ch _ t,rfl⟩);have zn:w.tt≠b.tt:=fun zk=>(bf.mp (bf.mp j).2).1 (zk ▸ az.mpr ⟨w,t,rfl⟩);have z1:(e5 k l d).map J.tt |>.Nodup:=(bf.mp (bf.mp j).2).2
 set g:=e0 n p a b::i::e5 k l d
 have za:∀ r,w.s1.testBit r=AB->(e4 ws).testBit r=AC->(e4 g).testBit r=AC:=by
  intro r z2 zi;by_contra htrue;have ht:(e4 g).testBit r=AB:=by cases h:(e4 g).testBit r<;>simp_all
  rw[Yj] at ht;have x:∀ u ∈ ws,u.s1.testBit r=AB->u=w:=fun u hu zq=>I6 ws r zi u hu w zc zq z2;have ha0:a.s1.testBit r=AC:=by cases h:a.s1.testBit r with | false=>rfl | true=>exact absurd (congrArg J.tt (x a (z ▸ by simp) h)).symm zo
  have hb0:b.s1.testBit r=AC:=by cases h:b.s1.testBit r with | false=>rfl | true=>exact absurd (congrArg J.tt (x b (z ▸ by simp) h)).symm zn
  have zl:(e0 n p a b).s1.testBit r=AC:=by
   cases h:(e0 n p a b).s1.testBit r with
   | false=>rfl
   | true=>rcases aR ha hb p r h with ha' | hb'<;>simp_all
  have zw:i.s1.testBit r=AC:=by rcases zj with rfl | rfl<;>assumption
  rcases ht with ⟨l1,u1,l2,u2,l3,y,zd,zr⟩
  have ze:∃ l1',l1=e0 n p a b::i::l1':=by
   cases l1 with
   | nil=>simp only[g,cq] at y;rw[<- (List.cons.inj y).1,zl] at zd;cases zd
   | cons x1 l1a =>
    cases l1a with
    | nil=>simp only[g,ci,cq] at y;rw[<- (List.cons.inj (List.cons.inj y).2).1,zw] at zd;cases zd
    | cons x2 l1'=>simp only[g,ci] at y;exact ⟨l1',by rw[(List.cons.inj y).1,(List.cons.inj (List.cons.inj y).2).1]⟩
  rcases ze with ⟨l1',rfl⟩;simp only[g,ci,List.cons.injEq] at y;have z0:e5 k l d=l1'++u1::l2++u2::l3:=y.2.2;have zy:u1=w:=x u1 (R4 z (z0 ▸ by simp)) zd
  have zx:u2=w:=x u2 (R4 z (z0 ▸ by simp)) zr
  subst zy;subst zx;rw[z0] at z1;simp only[bd,AY,bL,List.nodup_append,bf,bp,aN] at z1;exact z1.2.1.2.2 _ (inl rfl) _ (inl rfl) rfl
 have zb:m6 (o^^^e4 g) w=AC:=by
  unfold m6 at v ⊢;simp only[Bool.or_eq_false_iff] at v ⊢
  have m:∀ f:ℕ,(∀ r,f.testBit r=AB->w.s1.testBit r=AB) ->
    CC (CB (o^^^e4 ws) f) 0=AC->CC (CB (o^^^e4 g) f) 0=AC:=by
   intro f zu zm;have zs:CB (o^^^e4 ws) f≠0:=fun hz=>by rw[beq_eq.mpr hz] at zm;cases zm
   by_contra htr;have hz':CB (o^^^e4 g) f=0:=beq_eq.mp (by cases h:CC (CB (o^^^e4 g) f) 0<;>simp_all);apply zs;apply aw;intro r;rw[cp,i3,ar]
   cases hm:f.testBit r
   . simp
   . simp only[ap];have z2:=zu r hm;have zv:r < e.length:=by have hs:=m7 s r;rw[z2] at hs;by_contra hge;simp[hge] at hs
     have zg:o.testBit r=AB:=by simp[o,zv]
     have h0':((o^^^e4 g)&&&f).testBit r=AC:=by rw[<- i3,hz',cp]
     rw[ar,hm,ap,ay,zg] at h0'
     cases hd:(e4 ws).testBit r
     . rw[za r z2 hd] at h0';cases h0'
     . rw[ay,zg,hd];rfl
  refine ⟨m w.s0 (fun r hr=>?_) v.1,m w.a0 (fun r hr=>?_) v.2⟩
  . rw[s.hs0,ar,ah] at hr;exact hr.2
  . rw[s.ha0,s.hs0,ay,ar] at hr
    cases zp:w.s1.testBit r<;>simp[zp] at hr;rfl
 rw[J5]
 have zf:g.all (m6 (o^^^e4 g))=AC:=by
  rw[List.all_eq_false];exact ⟨w,ch _ (ch _ t),by simp[zb]⟩
 simp[zf]
lemma F1 {ws e f d:W J} {a b w:J}
  (g:ws=e.reverse++a::(f.reverse++b::d))
  (hw:w ∈ ws) (j:w.tt≠a.tt) (i:w.tt≠b.tt):w ∈ e5 e f d:=by
 rw[g] at hw;unfold e5;simp only[bp,aN] at hw ⊢;rcases hw with h | rfl | h | rfl | h
 . exact inl h
 . exact absurd rfl j
 . exact inr (inl h)
 . exact absurd rfl i
 . exact inr (inr h)
lemma Fe {ws:W J} (d:(ws.map J.tt).Nodup)
  {x y:J} (hx:x ∈ ws) (hy:y ∈ ws) (e:x.tt=y.tt):x=y:=by
 induction ws with
 | nil=>cases hx
 | cons z zs ih =>
  simp only[bL,bf,az] at d;rcases aN.mp hx with rfl | hx'<;>rcases aN.mp hy with rfl | hy'
  . rfl
  . exact absurd ⟨y,hy',e.symm⟩ d.1
  . exact absurd ⟨x,hx',e⟩ d.1
  . exact ih d.2 hx' hy'
lemma Zq {ws l n j:W J} {a b u1 u2:J}
  (g:(ws.map J.tt).Nodup) (h:ws=l.reverse++a::(n.reverse++b::j))
  (P:J->ac) (hf:ws.filter P=[u1,u2]) (o:¬ (a.tt=u1.tt/\b.tt=u2.tt)) :
  ∃ w ∈ e5 l n j,P w=AB:=by
 have e:u1 ∈ ws.filter P:=by rw[hf];simp
 have d:u2 ∈ ws.filter P:=by rw[hf];simp
 by_cases h1:u1.tt≠a.tt/\u1.tt≠b.tt
 . exact ⟨u1,F1 h (ca.mp e).1 h1.1 h1.2,(ca.mp e).2⟩
 by_cases h2:u2.tt≠a.tt/\u2.tt≠b.tt
 . exact ⟨u2,F1 h (ca.mp d).1 h2.1 h2.2,(ca.mp d).2⟩
 exfalso;have f:((ws.filter P).map J.tt).Nodup:=g.sublist (List.filter_sublist.map J.tt);rw[hf] at f;have k:u1.tt≠u2.tt:=by simp only[bL,List.map_nil,bf,BO] at f;exact f.1
 have h1':u1.tt=a.tt\/u1.tt=b.tt:=by by_cases ha:u1.tt=a.tt;exact inl ha;right;by_contra hb;exact h1 ⟨ha,hb⟩
 have h2':u2.tt=a.tt\/u2.tt=b.tt:=by by_cases ha:u2.tt=a.tt;exact inl ha;right;by_contra hb;exact h2 ⟨ha,hb⟩
 rcases h1' with h1a | m<;>rcases h2' with q | h2b
 . exact k (h1a.trans q.symm)
 . exact o ⟨h1a.symm,h2b.symm⟩
 . rw[h] at hf g
   have i:a.tt≠b.tt:=by
    rw[AY,bL,AY,bL] at g;exact fun he=>(bf.mp (List.nodup_append.mp g).2.1).1 (by simp[he])
   have s:P a=AB:=by rw[<- Fe g (h ▸ (ca.mp d).1) (by simp) q];exact (ca.mp d).2
   have r:P b=AB:=by rw[<- Fe g (h ▸ (ca.mp e).1) (by simp) m];exact (ca.mp e).2
   simp only[List.filter_append,BG,s,r,↓reduceIte] at hf
   cases hp:l.reverse.filter P with
   | nil=>rw[hp,cq] at hf;exact i ((List.cons.inj hf).1 ▸ m)
   | cons x xs=>rw[hp,ci] at hf;have p:=congrArg List.length hf;simp at p;omega
 . exact k (m.trans h2b.symm)
lemma Zp {ws k l i:W J} {a b u1 u2 u3:J} {us:W J}
  (m:(ws.map J.tt).Nodup) (j:ws=k.reverse++a::(l.reverse++b::i))
  (P:J->ac) (hf:ws.filter P=u1::u2::u3::us) :
  ∃ w ∈ e5 k l i,P w=AB:=by
 have d:((ws.filter P).map J.tt).Nodup:=m.sublist (List.filter_sublist.map J.tt);rw[hf] at d;simp only[bL,bf,aN,not_or] at d;have g:u1 ∈ ws.filter P:=by rw[hf];simp
 have f:u2 ∈ ws.filter P:=by rw[hf];simp
 have e:u3 ∈ ws.filter P:=by rw[hf];simp
 by_cases c1:u1.tt≠a.tt/\u1.tt≠b.tt
 . exact ⟨u1,F1 j (ca.mp g).1 c1.1 c1.2,(ca.mp g).2⟩
 by_cases c2:u2.tt≠a.tt/\u2.tt≠b.tt
 . exact ⟨u2,F1 j (ca.mp f).1 c2.1 c2.2,(ca.mp f).2⟩
 by_cases c3:u3.tt≠a.tt/\u3.tt≠b.tt
 . exact ⟨u3,F1 j (ca.mp e).1 c3.1 c3.2,(ca.mp e).2⟩
 exfalso;have e1:u1.tt=a.tt\/u1.tt=b.tt:=by by_cases h:u1.tt=a.tt;exact inl h;right;by_contra h';exact c1 ⟨h,h'⟩
 have e2:u2.tt=a.tt\/u2.tt=b.tt:=by by_cases h:u2.tt=a.tt;exact inl h;right;by_contra h';exact c2 ⟨h,h'⟩
 have e3:u3.tt=a.tt\/u3.tt=b.tt:=by by_cases h:u3.tt=a.tt;exact inl h;right;by_contra h';exact c3 ⟨h,h'⟩
 rcases e1 with h1 | h1<;>rcases e2 with h2 | h2<;>rcases e3 with h3 | h3 <;>
  first | exact d.1.1 (h1.trans h2.symm) | exact d.1.2.1 (h1.trans h3.symm) | exact d.2.1.1 (h2.trans h3.symm)
lemma aV {M:ℕ} {zd n:W (ℕ×ℕ)} (j sz ls pz:ℕ)
  (t:ℕ->ℕ->W J->ac) (ws:W J)
  (ze:(ws.map J.tt).Nodup) (za:∀ w ∈ ws,d8 M zd n w)
  (z0:pz < 32^n.length) (zf:∀ l < n.length,16<=c6 pz l)
  (xk:CF sz=j) :
  (i5 M (2^zd.length - 1) (f9 n.length) AB j sz ls pz ws ws [] 0).any (fun s=>t s.ls s.pz s.ws)=AB ->
   G4 M (2^zd.length - 1) (f9 n.length) (CG (f9 n.length) 4) (a9 ws) ls pz t ws (f5 (fun _=>AC) ws)=AB:=by
 let e:=f9 n.length;let k:=2^zd.length - 1;let ck (w:J):=CC (CB (sub pz w.c) e) e;have x2:CD (sub sz 1) j=AB:=ble_eq.mpr (by change sz - 1<=j;omega);have x1:CD sz j=AB:=ble_eq.mpr (by omega);have zz:CD (CF sz) j=AB:=ble_eq.mpr (by omega);have xc:CC sz j=AC:=by cases h:CC sz j with | false=>rfl | true=>have:=beq_eq.mp h;omega
 have xb:CC (CF sz) j=AB:=beq_eq.mpr xk;have xa:CC (CF (CF sz)) j=AC:=by cases h:CC (CF (CF sz)) j with | false=>rfl | true=>have:=beq_eq.mp h;omega
 have zu:∀ (ck':J->ac) (m:ac) (f:J->J->ac) a b g i d,
   ws=g.reverse++a::(i.reverse++b::d) ->
   ((l4 k (e0 e m a b::a::e5 g i d)=AB \/
    l4 k (e0 e m a b::b::e5 g i d)=AB)->f a b=AB) ->
   (j9 M k e AB j sz ls pz ws a b a.s1 b.s1 (CA (c0 g) (c0 i)) (e5 g i d) d m).any (fun s=>t s.ls s.pz s.ws)=AB ->
   i4 ls a.tt b.tt (if m then CA a.tt b.tt else CB a.tt b.tt)=AB /\
   (if m then o8 M k e (CG e 4) pz (CC (a9 ws) k) t ws
    a (f a b&&ck a) b (f a b&&ck b)
    (CA (c0 g) (c0 i)) (c0 d) g i (f5 ck' d) (CA a.tt b.tt)
    else o7 k e (CG e 4) pz (CC (a9 ws) k) t ws
    a (f a b&&ck a) b (f a b&&ck b)
    (CA (c0 g) (c0 i)) (c0 d) g i (f5 ck' d) (CB a.tt b.tt))=AB:=by
  intro ck' m f a b g i d o zk h;have zn:a ∈ ws:=o ▸ by simp
  have zm:b ∈ ws:=o ▸ by simp
  have q:=za a zn;have p:=za b zm;have z2:a.c < 32^n.length/\∀ l < n.length,c6 a.c l<=1:=⟨(n0 q).1,fun l hl=>((n0 q).2 l hl).1⟩;have z1:b.c < 32^n.length/\∀ l < n.length,c6 b.c l<=1:=⟨(n0 p).1,fun l hl=>((n0 p).2 l hl).1⟩;have hδ_and:=Fu ⟨q.ha.1,fun l hl=>(q.ha.2 l hl).1⟩ (S7 p) ⟨p.ha.1,fun l hl=>(p.ha.2 l hl).1⟩ (S7 q);have hδ_or:=Fu ⟨q.hb.1,fun l hl=>(q.hb.2 l hl).1⟩ (S7 p) ⟨p.hb.1,fun l hl=>(p.hb.2 l hl).1⟩ (S7 q)
  cases m<;>(
   unfold j9 at h
   simp only[ae,↓reduceIte,x2,x1,zz,xc,xb,xa,
    aj,ak,an,ao,ap,j6] at h
   first
   | (
    cases u:i4 ls a.tt b.tt (CB a.tt b.tt)
    . rw[u] at h;simp at h
    cases z:CC (CB (sub pz (CA (CB a.a b.nc) (CB b.a a.nc))) e) e
    . rw[u,z] at h;simp at h
    cases hf:n1 (CB a.tt b.tt) ws
    . rw[u,z,hf] at h;simp at h
    simp only[u,z,hf,ai,ae,↓reduceIte,aq,m2,m3,af] at h)
   | (
    cases u:i4 ls a.tt b.tt (CA a.tt b.tt)
    . rw[u] at h;simp at h
    cases z:CC (CB (sub pz (CA (CB a.b b.nc) (CB b.b a.nc))) e) e
    . rw[u,z] at h;simp at h
    cases hf:n2 M (CA a.tt b.tt) ws
    . rw[u,z,hf] at h;simp at h
    simp only[u,z,hf,ai,ae,↓reduceIte,aq,m2,m3,af] at h)
   refine ⟨u,?_⟩;simp only[o7,o8,ae,↓reduceIte];apply g1 z;rw[e9,e9,e9,af,af,af];rcases h with ((h1 | h2) | h3) | h4
   . left;obtain ⟨hb,hn⟩:=ag.mp h1;simp only[<- j6] at hb;apply g1 hb
     first | unfold J8 | unfold K1
     apply g1 hf;(first | unfold j1 | unfold j2);simp only[k6,m5];exact hn
   . right;left;obtain ⟨h1',h2'⟩:=ag.mp h2;obtain ⟨h1'',zq⟩:=ag.mp h1';obtain ⟨zx,hb⟩:=ag.mp h1'';obtain ⟨zg,hn⟩:=ag.mp h2';have xg:f a b=AB:=zk (inl (by simpa[e0] using zg))
     have xm:ck a=AB:=by
      first
      | exact P9 z0 zf hδ_and.1 hδ_and.2 z2.1 z2.2 z zx
      | exact P9 z0 zf hδ_or.1 hδ_or.2 z2.1 z2.2 z zx
     apply g1 (by simp[xg,xm]);simp only[<- j6] at hb;apply g1 hb
     first | unfold C5 | unfold C6
     apply g1 zx;simp only[<- j6] at zq;apply g1 zq
     first
     | (have hd:=z5 k (e0 e AC a b) a g i (f5 ck' d);simp only[e0,ae,↓reduceIte,m5] at hd;rw[<- hd] at zg)
     | (have hd:=z5 k (e0 e AB a b) a g i (f5 ck' d);simp only[e0,↓reduceIte,m5] at hd;rw[<- hd] at zg)
     apply g1 zg;apply g1 hf;(first | unfold j1 | unfold j2);simp only[k6,m5];exact hn
   . right;right;left;obtain ⟨h1',h2'⟩:=ag.mp h3;obtain ⟨h1'',zq⟩:=ag.mp h1';obtain ⟨zv,hb⟩:=ag.mp h1'';obtain ⟨zg,hn⟩:=ag.mp h2';have xg:f a b=AB:=zk (inr (by simpa[e0] using zg))
     have xl:ck b=AB:=by
      first
      | exact P9 z0 zf hδ_and.1 hδ_and.2 z1.1 z1.2 z zv
      | exact P9 z0 zf hδ_or.1 hδ_or.2 z1.1 z1.2 z zv
     apply g1 (by simp[xg,xl]);simp only[<- j6] at hb;apply g1 hb
     first | unfold C5 | unfold C6
     apply g1 zv;simp only[<- j6] at zq;apply g1 zq
     first
     | (have hd:=z5 k (e0 e AC a b) b g i (f5 ck' d);simp only[e0,ae,↓reduceIte,m5] at hd;rw[<- hd] at zg)
     | (have hd:=z5 k (e0 e AB a b) b g i (f5 ck' d);simp only[e0,↓reduceIte,m5] at hd;rw[<- hd] at zg)
     apply g1 zg;apply g1 hf;(first | unfold j1 | unfold j2);simp only[k6,m5];exact hn
   . right;right;right;obtain ⟨zw,h2'⟩:=ag.mp h4;obtain ⟨zl,hn⟩:=ag.mp h2'
     first
     | (have hc:=(Q2 (e0 e AC a b) a b g i d).symm;simp only[e0,ae,↓reduceIte] at hc;rw[<- o] at hc;rw[<- hc] at zl;have y:=Fj AC za zn zm (beq_eq.mp zl);have zo:CC (a9 ws) k=AB:=beq_eq.mpr y;apply g1 zo;unfold As;apply g1 zw;rw[y] at zl;apply g1 zl)
     | (have hc:=(Q2 (e0 e AB a b) a b g i d).symm;simp only[e0,↓reduceIte] at hc;rw[<- o] at hc;rw[<- hc] at zl;have y:=Fj AB za zn zm (beq_eq.mp zl);have zo:CC (a9 ws) k=AB:=beq_eq.mpr y;apply g1 zo;unfold Av;apply g1 zw;rw[y] at zl;apply g1 zl)
     apply g1 hf;(first | unfold j1 | unfold j2);simp only[k6,m5];exact hn)
 have r:∀ (ck':J->ac) (f:J->J->ac)
   (fA fO:J->ac->J->ac->ℕ->ℕ->W J->W J->d7->ℕ->ac),
   (∀ m a b g i d,ws=g.reverse++a::(i.reverse++b::d) ->
    (l4 k (e0 e m a b::a::e5 g i d)=AB \/
     l4 k (e0 e m a b::b::e5 g i d)=AB)->f a b=AB) ->
   (∀ a b zc x g i d tt,o7 k e (CG e 4) pz (CC (a9 ws) k) t ws a (f a b&&ck a) b (f a b&&ck b) zc x g i d tt=AB->fA a (ck' a) b (ck' b) zc x g i d tt=AB) ->
   (∀ a b zc x g i d tt,o8 M k e (CG e 4) pz (CC (a9 ws) k) t ws a (f a b&&ck a) b (f a b&&ck b) zc x g i d tt=AB->fO a (ck' a) b (ck' b) zc x g i d tt=AB) ->
   (i5 M k e AB j sz ls pz ws ws [] 0).any (fun s=>t s.ls s.pz s.ws)=AB ->
   w5 ls fA fO (f5 ck' ws)=AB:=by
  intro ck' f fA fO zk xo xn v
  rw[Q9 ck' ls fA fO
   (fun a b zc x _ _ g i d tt=>fA a (ck' a) b (ck' b) zc x g i (f5 ck' (l7 d)) tt)
   (fun a b zc x _ _ g i d tt=>fO a (ck' a) b (ck' b) zc x g i (f5 ck' (l7 d)) tt)
   (fun _ _ _ _ _ _ _=>by simp only[j3])
   (fun _ _ _ _ _ _ _=>by simp only[j3]) ws]
  exact Q7 M k e j sz ls pz t ws ze _ _
   (fun a b g i d o h=>by have ⟨hp,hd⟩:=zu ck' AC f a b g i d o (zk AC a b g i d o) h;exact ⟨hp,by simpa only[j3,ae,↓reduceIte] using xo a b _ _ g i _ _ (by simpa only[ae,↓reduceIte] using hd)⟩)
   (fun a b g i d o h=>by have ⟨hp,hd⟩:=zu ck' AB f a b g i d o (zk AB a b g i d o) h;exact ⟨hp,by simpa only[j3,↓reduceIte] using xn a b _ _ g i _ _ (by simpa only[↓reduceIte] using hd)⟩) v
 intro v;change G4 M k e (CG e 4) (a9 ws) ls pz t ws (f5 (fun _=>AC) ws)=AB;unfold G4
 cases zb:CC (a9 ws) k
 . rw[u8];simp only[BR,Nat.zero_and,r9];rw[Gn]
   cases hf:ws.filter (fun w=>!m6 (k^^^e4 ws) w) with
   | nil =>
    rw[S5];exact r ck (fun _ _=>AB) _ _ (fun _ _ _ _ _ _ _ _=>rfl) (fun _ _ _ _ _ _ _ _=>by rw[zb];simp only[ak,F4];exact id) (fun _ _ _ _ _ _ _ _=>by rw[zb];simp only[ak,F6];exact id) v
   | cons u1 xj =>
    cases xj with
    | nil =>
     have xf:∀ m a b g i d,ws=g.reverse++a::(i.reverse++b::d) ->
       (l4 k (e0 e m a b::a::e5 g i d)=AB \/
        l4 k (e0 e m a b::b::e5 g i d)=AB)->(CC a.tt u1.tt||CC b.tt u1.tt)=AB:=by
      intro m a b g i d o hd;rw[af,BY,BY];by_contra zy;push Not at zy;have zt:u1 ∈ ws.filter (fun w=>!m6 (k^^^e4 ws) w):=by rw[hf];simp
      have zs:=F1 o (ca.mp zt).1 zy.1.symm zy.2.symm;have zr:m6 (k^^^e4 ws) u1=AC:=by simpa using (ca.mp zt).2
      rcases hd with hda | zj
      . rw[E6 ze za o (inl rfl) zs zr] at hda;cases hda
      . rw[E6 ze za o (inr rfl) zs zr] at zj;cases zj
     exact r (fun _=>AC) (fun a b=>CC a.tt u1.tt||CC b.tt u1.tt) _ _ xf
      (fun a b _ _ _ _ _ _=>by rw[zb];cases CC a.tt u1.tt<;>cases CC b.tt u1.tt<;>simp only[ao,an,al,ak,F4,C1];all_goals exact id)
      (fun a b _ _ _ _ _ _=>by rw[zb];cases CC a.tt u1.tt<;>cases CC b.tt u1.tt<;>simp only[ao,an,al,ak,F6,C2];all_goals exact id) v
    | cons u2 xi =>
     cases xi with
     | nil =>
      have xe:∀ m a b g i d,ws=g.reverse++a::(i.reverse++b::d) ->
        (l4 k (e0 e m a b::a::e5 g i d)=AB \/
         l4 k (e0 e m a b::b::e5 g i d)=AB)->(CC a.tt u1.tt&&CC b.tt u2.tt)=AB:=by
       intro m a b g i d o hd;rw[ah,BY,BY];by_contra xh;obtain ⟨w,zi,zp⟩:=Zq ze o (fun w=>!m6 (k^^^e4 ws) w) hf xh;have zh:m6 (k^^^e4 ws) w=AC:=by simpa using zp
       rcases hd with hda | zj
       . rw[E6 ze za o (inl rfl) zi zh] at hda;cases hda
       . rw[E6 ze za o (inr rfl) zi zh] at zj;cases zj
      exact r (fun _=>AC) (fun a b=>CC a.tt u1.tt&&CC b.tt u2.tt) _ _ xe
       (fun a b _ _ _ _ _ _=>by rw[zb];cases CC a.tt u1.tt<;>cases CC b.tt u2.tt<;>simp only[al,ak,F4,C1];all_goals exact id)
       (fun a b _ _ _ _ _ _=>by rw[zb];cases CC a.tt u1.tt<;>cases CC b.tt u2.tt<;>simp only[al,ak,F6,C2];all_goals exact id) v
     | cons u3 tl3 =>
      have xd:∀ m a b g i d,ws=g.reverse++a::(i.reverse++b::d) ->
        (l4 k (e0 e m a b::a::e5 g i d)=AB \/
         l4 k (e0 e m a b::b::e5 g i d)=AB)->AC=AB:=by
       intro m a b g i d o hd;obtain ⟨w,zi,zp⟩:=Zp ze o (fun w=>!m6 (k^^^e4 ws) w) hf;have zh:m6 (k^^^e4 ws) w=AC:=by simpa using zp
       rcases hd with hda | zj
       . rw[E6 ze za o (inl rfl) zi zh] at hda;cases hda
       . rw[E6 ze za o (inr rfl) zi zh] at zj;cases zj
      rw[Ft];exact r (fun _=>AC) (fun _ _=>AC) _ _ xd (fun _ _ _ _ _ _ _ _=>by rw[zb];simp only[al,C1];exact id) (fun _ _ _ _ _ _ _ _=>by rw[zb];simp only[al,C2];exact id) v
 . rw[S5];exact r ck (fun _ _=>AB) _ _ (fun _ _ _ _ _ _ _ _=>rfl) (fun _ _ _ _ _ _ _ _=>by rw[zb];simp only[ak];exact id) (fun _ _ _ _ _ _ _ _=>by rw[zb];simp only[ak];exact id) v
lemma aU {M:ℕ} {n za:W (ℕ×ℕ)} (DC d ls pz:ℕ)
  (m:ℕ->ℕ->W J->ac) (ws:W J)
  (ze:(ws.map J.tt).Nodup) (z0:∀ w ∈ ws,d8 M n za w) :
  (i5 M (2^n.length - 1) DC AB d d ls pz ws ws [] 0).any (fun s=>m s.ls s.pz s.ws)=AB ->
   K7 M (2^n.length - 1) DC (CG DC 4) (a9 ws) ls pz m ws (f5 (fun _=>AC) ws)=AB:=by
 set l:=2^n.length - 1
 have v:CD (sub d 1) d=AB:=ble_eq.mpr (by change d - 1<=d;omega);have u:CD d d=AB:=ble_eq.mpr (le_refl _);have t:CD (CF d) d=AC:=by cases h:CD (CF d) d with | false=>rfl | true=>have:=ble_eq.mp h;omega
 have y:CC d d=AB:=beq_eq.mpr rfl;have x:CC (CF d) d=AC:=by cases h:CC (CF d) d with | false=>rfl | true=>have:=beq_eq.mp h;omega
 intro r;unfold K7
 cases z1:CC (a9 ws) l
 . rw[Q9 (fun _=>AC) ls _ _
    (fun a b z2 q _ _ i j f tt=>I8 l DC (CG DC 4) pz m ws a b z2 q i j (f5 (fun _=>AC) (l7 f)) tt)
    (fun a b z2 q _ _ i j f tt=>I9 M l DC (CG DC 4) pz m ws a b z2 q i j (f5 (fun _=>AC) (l7 f)) tt)
    (fun _ _ _ _ _ _ _=>by simp only[j3])
    (fun _ _ _ _ _ _ _=>by simp only[j3]) ws]
   refine Q7 M l DC d d ls pz m ws ze _ _ ?_ ?_ r
   all_goals (
    intro a b i j f z h;unfold j9 at h
    simp only[ae,↓reduceIte,v,u,t,y,x,
     aj,ak,al,an,ap,j6] at h
    first
    | (
     cases e:i4 ls a.tt b.tt (CB a.tt b.tt)
     . rw[e] at h;simp at h
     cases g:CC (CB (sub pz (CA (CB a.a b.nc) (CB b.a a.nc))) DC) DC
     . rw[e,g] at h;simp at h
     cases hf:n1 (CB a.tt b.tt) ws
     . rw[e,g,hf] at h;simp at h
     simp only[e,g,hf,ai,ae,↓reduceIte,aq,bc,m2,m3,af,bq] at h)
    | (
     cases e:i4 ls a.tt b.tt (CA a.tt b.tt)
     . rw[e] at h;simp at h
     cases g:CC (CB (sub pz (CA (CB a.b b.nc) (CB b.b a.nc))) DC) DC
     . rw[e,g] at h;simp at h
     cases hf:n2 M (CA a.tt b.tt) ws
     . rw[e,g,hf] at h;simp at h
     simp only[e,g,hf,ai,ae,↓reduceIte,aq,bc,m2,m3,af,bq] at h)
    refine ⟨rfl,?_⟩
    first | unfold I8 | unfold I9
    simp only[j3];rcases h with (h1 | h2) | h3
    . obtain ⟨h1',h2'⟩:=ag.mp h1;obtain ⟨hb,o⟩:=ag.mp h1';obtain ⟨p,hn⟩:=ag.mp h2';simp only[<- j6] at hb;apply g1 hb;apply g1 g;simp only[<- j6] at o;rw[<- e9] at o;apply g1 o
      first
      | (have hd:=P8 l (e0 DC AC a b) i j (f5 (fun _=>AC) f);simp only[e0,ae,↓reduceIte,m5] at hd;rw[<- hd] at p)
      | (have hd:=P8 l (e0 DC AB a b) i j (f5 (fun _=>AC) f);simp only[e0,↓reduceIte,m5] at hd;rw[<- hd] at p)
      apply g1 p;apply g1 hf;(first | unfold j1 | unfold j2);simp only[k6,m5];exact hn
    . exfalso;obtain ⟨_,h2'⟩:=ag.mp h2;obtain ⟨k,_⟩:=ag.mp h2'
      have zb:a9 ws=l:=by
       first
       | exact Q3 z0 z (inl rfl) (DD:=AC) (DC:=DC) (beq_eq.mp (by simpa[e0] using k))
       | exact Q3 z0 z (inl rfl) (DD:=AB) (DC:=DC) (beq_eq.mp (by simpa[e0] using k))
      rw[beq_eq.mpr zb] at z1;cases z1
    . exfalso;obtain ⟨_,h3'⟩:=ag.mp h3;obtain ⟨k,_⟩:=ag.mp h3'
      have zb:a9 ws=l:=by
       first
       | exact Q3 z0 z (inr rfl) (DD:=AC) (DC:=DC) (beq_eq.mp (by simpa[e0] using k))
       | exact Q3 z0 z (inr rfl) (DD:=AB) (DC:=DC) (beq_eq.mp (by simpa[e0] using k))
      rw[beq_eq.mpr zb] at z1;cases z1)
 . rw[T0];unfold Bc;refine Q7 M l DC d d ls pz m ws ze _ _ ?_ ?_ r
   all_goals (
    intro a b i j f _ h;unfold j9 at h
    simp only[ae,↓reduceIte,v,u,t,y,x,
     aj,ak,al,an,ap,j6] at h
    first
    | (
     cases e:i4 ls a.tt b.tt (CB a.tt b.tt)
     . rw[e] at h;simp at h
     cases g:CC (CB (sub pz (CA (CB a.a b.nc) (CB b.a a.nc))) DC) DC
     . rw[e,g] at h;simp at h
     cases hf:n1 (CB a.tt b.tt) ws
     . rw[e,g,hf] at h;simp at h
     simp only[e,g,hf,ai,ae,↓reduceIte,aq,bc,m2,m3,af,bq] at h)
    | (
     cases e:i4 ls a.tt b.tt (CA a.tt b.tt)
     . rw[e] at h;simp at h
     cases g:CC (CB (sub pz (CA (CB a.b b.nc) (CB b.b a.nc))) DC) DC
     . rw[e,g] at h;simp at h
     cases hf:n2 M (CA a.tt b.tt) ws
     . rw[e,g,hf] at h;simp at h
     simp only[e,g,hf,ai,ae,↓reduceIte,aq,bc,m2,m3,af,bq] at h)
    refine ⟨rfl,?_⟩;dsimp only;apply g1 g;rw[e9,af];rcases h with (h1 | h2) | h3
    . left;obtain ⟨h1',h2'⟩:=ag.mp h1;obtain ⟨hb,o⟩:=ag.mp h1';obtain ⟨p,hn⟩:=ag.mp h2';simp only[<- j6] at hb;apply g1 hb;simp only[<- j6] at o;rw[<- e9] at o;apply g1 o
      first
      | (have hd:=Q5 l (e0 DC AC a b) i j (f4 f);simp only[e0,ae,↓reduceIte,j3] at hd;rw[<- hd] at p)
      | (have hd:=Q5 l (e0 DC AB a b) i j (f4 f);simp only[e0,↓reduceIte,j3] at hd;rw[<- hd] at p)
      apply g1 p;apply g1 hf;(first | unfold j1 | unfold j2);simp only[k6,j3];exact hn
    . right;rw[e9,af];left;obtain ⟨zd,h2'⟩:=ag.mp h2;obtain ⟨k,hn⟩:=ag.mp h2'
      first
      | (have hc:=(z6 (e0 DC AC a b) a i j f).symm;simp only[e0,ae,↓reduceIte] at hc;rw[<- hc] at k)
      | (have hc:=(z6 (e0 DC AB a b) a i j f).symm;simp only[e0,↓reduceIte] at hc;rw[<- hc] at k)
      apply g1 k;apply g1 zd;apply g1 hf;(first | unfold j1 | unfold j2);simp only[k6,j3];exact hn
    . right;rw[e9,af];right;obtain ⟨zc,h2'⟩:=ag.mp h3;obtain ⟨k,hn⟩:=ag.mp h2'
      first
      | (have hc:=(z6 (e0 DC AC a b) b i j f).symm;simp only[e0,ae,↓reduceIte] at hc;rw[<- hc] at k)
      | (have hc:=(z6 (e0 DC AB a b) b i j f).symm;simp only[e0,↓reduceIte] at hc;rw[<- hc] at k)
      apply g1 k;apply g1 zc;apply g1 hf;(first | unfold j1 | unfold j2);simp only[k6,j3];exact hn)
lemma aW (i o e d sz ls pz:ℕ) (l:ℕ->ℕ->W J->ac) (ws:W J)
  (z0:(ws.map J.tt).Nodup) (hsz:CF sz < d) :
  (i5 i o e AB d sz ls pz ws ws [] 0).any (fun s=>l s.ls s.pz s.ws)=AB ->
   K8 i o e (CG e 4) ls pz (CC (CF (CF sz)) d) l ws (f4 ws)=AB:=by
 have v:CD (sub sz 1) d=AB:=ble_eq.mpr (by change sz - 1<=d;omega);have u:CD sz d=AB:=ble_eq.mpr (by omega);have t:CD (CF sz) d=AB:=ble_eq.mpr (by omega);have x:CC sz d=AC:=by cases h:CC sz d with | false=>rfl | true=>have:=beq_eq.mp h;omega
 have w:CC (CF sz) d=AC:=by cases h:CC (CF sz) d with | false=>rfl | true=>have:=beq_eq.mp h;omega
 have p:∀ (m:ac) a b j k g,
   ws=j.reverse++a::(k.reverse++b::g) ->
   (j9 i o e AB d sz ls pz ws a b a.s1 b.s1 (CA (c0 j) (c0 k)) (e5 j k g) g m).any (fun s=>l s.ls s.pz s.ws)=AB ->
   i4 ls a.tt b.tt (if m then CA a.tt b.tt else CB a.tt b.tt)=AB /\
   A3 i o e d sz pz l ws m a b j k g=AB:=by
  intro m a b j k g _ h
  cases m<;>(
   unfold j9 at h
   simp only[ae,↓reduceIte,v,u,t,x,w,
    aj,ak,an,ao,ap,j6] at h
   first
   | (
    cases f:i4 ls a.tt b.tt (CB a.tt b.tt)
    . simp only[f,aj,↓reduceIte,bc,ae] at h
    cases n:CC (CB (sub pz (CA (CB a.a b.nc) (CB b.a a.nc))) e) e
    . simp only[f,n,ai,aj,ae,↓reduceIte,bc] at h
    cases hf:n1 (CB a.tt b.tt) ws
    . simp only[f,n,hf,ai,aj,ae,↓reduceIte,bc] at h
    simp only[f,n,hf,ai,ae,↓reduceIte,aq,m2,m3,af] at h)
   | (
    cases f:i4 ls a.tt b.tt (CA a.tt b.tt)
    . simp only[f,aj,↓reduceIte,bc,ae] at h
    cases n:CC (CB (sub pz (CA (CB a.b b.nc) (CB b.b a.nc))) e) e
    . simp only[f,n,ai,aj,ae,↓reduceIte,bc] at h
    cases hf:n2 i (CA a.tt b.tt) ws
    . simp only[f,n,hf,ai,aj,ae,↓reduceIte,bc] at h
    simp only[f,n,hf,ai,ae,↓reduceIte,aq,m2,m3,af] at h)
   refine ⟨f,?_⟩;simp only[A3,ae,↓reduceIte];rw[f3];apply g1 n;rw[f3,f3,f3,f3,e9,e9,e9,af,af,af];rcases h with ((h1 | h2) | h3) | h4
   . left;obtain ⟨hb,hn⟩:=ag.mp h1;simp only[<- j6] at hb;apply g1 hb;apply g1 hf;rw[f3,f3]
     (first | unfold j1 | unfold j2);simp only[k6,j3];exact hn
   . right;left;obtain ⟨h1',hn⟩:=ag.mp h2;obtain ⟨z,hb⟩:=ag.mp h1';simp only[<- j6] at hb;apply g1 hb;rw[f3];apply g1 z;apply g1 hf;rw[f3,f3]
     (first | unfold j1 | unfold j2);simp only[k6,j3];exact hn
   . right;right;left;obtain ⟨h1',hn⟩:=ag.mp h3;obtain ⟨y,hb⟩:=ag.mp h1';simp only[<- j6] at hb;apply g1 hb;rw[f3];apply g1 y;apply g1 hf;rw[f3,f3]
     (first | unfold j1 | unfold j2);simp only[k6,j3];exact hn
   . right;right;right;obtain ⟨r,h2'⟩:=ag.mp h4;rw[f3];apply g1 r;apply g1 hf;rw[f3,f3]
     (first | unfold j1 | unfold j2);simp only[k6,j3]
     cases hc:CC (CF (CF sz)) d
     . simp only[hc,ae,↓reduceIte] at h2' ⊢;exact h2'
     . simp only[hc,↓reduceIte] at h2' ⊢;obtain ⟨z1,hn⟩:=ag.mp h2';exact g1 z1 hn)
 unfold K8
 exact Q7 i o e d sz ls pz l ws z0 _ _
  (fun a b j k g q h=>by
   have ⟨hp,hd⟩:=p AC a b j k g q h;exact ⟨hp,by simpa only[A3,f3,ae,↓reduceIte] using hd⟩)
  (fun a b j k g q h=>by
   have ⟨hp,hd⟩:=p AB a b j k g q h;exact ⟨hp,by simpa only[A3,f3,↓reduceIte] using hd⟩)
lemma aP {M CZ:ℕ} {DA DB:W (ℕ×ℕ)} (f k:ℕ) (nb:ac) (st0:i1)
  (p:(st0.ws.map J.tt).Nodup) (g:∀ w ∈ st0.ws,d8 M DA DB w)
  (n:st0.pz < 32^DB.length) (r:∀ l < DB.length,16<=c6 st0.pz l)
  (t:st0.ws.length<=k+4) :
  (v3 CZ st0.ws||(v4 M (2^DA.length - 1) (f9 DB.length) (k+2) (nb,st0)).any
   (fun q=>k4 M CZ f (2^DA.length - 1) (f9 DB.length) (k+2) q.1 q.2.ls q.2.pz q.2.ws))=AB ->
   k4 M CZ f (2^DA.length - 1) (f9 DB.length) (k+3) nb st0.ls st0.pz st0.ws=AB:=by
 have o:CD (g9 st0.ws) (CF (CF (k+2)))=AB:=by
  rw[w7];exact ble_eq.mpr t
 cases nb
 . unfold k4 v4;simp only[ae,↓reduceIte,aj,an,Q8];unfold S6;simp only[g4,A8,S9,m4,o,af];intro h;rcases h with hg | d
   . exact inl hg
   . right
     cases hc:CC (d4 AC st0.ws) (2^DA.length - 1)
     . simp[hc] at d
     . simp only[hc,↓reduceIte,AP,bs,ae] at d ⊢
       cases m:CC (g9 st0.ws) (CF (CF (k+2)))
       . simp only[↓reduceIte,ae]
         have y:g9 st0.ws<=CF (k+2):=by
          rw[w7] at m ⊢;have hne:st0.ws.length≠k+4:=fun he=>by rw[beq_eq.mpr he] at m;cases m
          omega
         rw[Gg M (2^DA.length - 1) (f9 DB.length) (CF (k+2)) (g9 st0.ws) st0.ls st0.pz _ st0.ws y];exact d
       . simp only[↓reduceIte];rw[beq_eq.mp m] at d;rw[R2 M (2^DA.length - 1) (f9 DB.length) (CF (k+2)) st0.ls st0.pz _ st0.ws];exact d
 . unfold k4 v4;simp only[↓reduceIte,ai,ao,Q8];unfold T1;simp only[g4,A8,S9,T0,Gm,m4,o,af];intro h;rcases h with hg | d
   . exact inl hg
   . right
     cases e:CC (g9 st0.ws) (CF (CF (k+2)))
     . simp only[e,↓reduceIte,ae,aq,AP,bs,af] at d ⊢;have s:g9 st0.ws≠k+4:=fun he=>by rw[beq_eq.mpr he] at e;cases e
       rw[w7] at s
       cases j:CC (g9 st0.ws) (CF (k+2))
       . simp only[↓reduceIte,ae];have hne0:st0.ws.length≠k+3:=fun he=>by rw[w7,beq_eq.mpr he] at j;cases j
         cases i:CC (CF (g9 st0.ws)) (CF (k+2))
         . simp only[↓reduceIte,ae,af];have hne1:CF st0.ws.length≠k+3:=fun he=>by rw[w7,beq_eq.mpr he] at i;cases i
           have x:CF (g9 st0.ws) < CF (k+2):=by rw[w7];omega
           rcases d with hb | hu
           . left;exact aW M (2^DA.length - 1) (f9 DB.length) (CF (k+2)) (g9 st0.ws) st0.ls st0.pz _ st0.ws p x hb
           . right;rw[<- m4];exact Aa (f9 DB.length) (CF (k+2)) (g9 st0.ws) st0.ls st0.pz AB _ st0.ws g (by rw[w7];omega) (ble_eq.mpr (by rw[w7];omega)).symm st0.ws [] rfl hu
         . simp only[↓reduceIte,af];have u:CF (g9 st0.ws)=CF (k+2):=beq_eq.mp i;rcases d with hb | hu
           . left;rw[<- m4];exact aV (CF (k+2)) (g9 st0.ws) st0.ls st0.pz _ st0.ws p g n r u hb
           . right;rw[<- m4];exact Aa (f9 DB.length) (CF (k+2)) (g9 st0.ws) st0.ls st0.pz AB _ st0.ws g (by rw[w7];omega) (ble_eq.mpr (by rw[w7];omega)).symm st0.ws [] rfl hu
       . simp only[↓reduceIte,af];have v:g9 st0.ws=CF (k+2):=beq_eq.mp j;rcases d with hb | hu
         . left;rw[v] at hb;rw[<- m4];exact aU (f9 DB.length) (CF (k+2)) st0.ls st0.pz _ st0.ws p g hb
         . right
           have z0:AC=CD (CF (g9 st0.ws)) (CF (k+2)):=by
            cases z:CD (CF (g9 st0.ws)) (CF (k+2))
            . rfl
            . have:=ble_eq.mp z;omega
           rw[<- m4];exact Aa (f9 DB.length) (CF (k+2)) (g9 st0.ws) st0.ls st0.pz AC _ st0.ws g (by omega) z0 st0.ws [] rfl hu
     . simp only[e,↓reduceIte] at d ⊢
       cases hc:CC (d4 AC st0.ws) (2^DA.length - 1)
       . simp[hc] at d
       . simp only[hc,↓reduceIte,AP,bs,ae] at d ⊢;rw[beq_eq.mp e] at d;rw[R2 M (2^DA.length - 1) (f9 DB.length) (CF (k+2)) st0.ls st0.pz _ st0.ws];exact d
lemma bO {M y:ℕ} {xh:ℕ->ad ℕ} {n:W (ℕ×ℕ)} {f:W (ℕ×ℕ)}
  (hp:∀ pq ∈ n,M.testBit pq.1=AB/\y.testBit pq.1=AB /\
            M.testBit pq.2=AB/\y.testBit pq.2=AC)
  (xn:∀ p ∈ f,p.1&&&M=p.1/\y&&&p.1≠0/\y&&&p.1≠p.1 /\
   1<=p.2/\¬ k7 (e8 p.1) (g3 p.1) (y&&&p.1) (p.2 - 1) 1 (xh p.1))
  {k ls pz:ℕ} {nb:ac} {zs:W ℕ} {ws:W J}
  (yf:(ws.map J.tt).Nodup) (yb:∀ w ∈ ws,d8 M n f w)
  (xx:q9 xh f (k+3) nb.toNat pz ws)
  (ue:n3 (e8 M) (g3 M) y nb.toNat ls zs (ws.map J.tt).toFinset)
  (va:zs.length<=k+3) (vl:ws.map J.tt≠[y]) :
  ∃ (c:i1) (nb':ac),
   (if !nb||CC ws.length (k+4) then
     d4 AC ws=2^n.length - 1/\nb'=AC /\
     c ∈ i5 M (2^n.length - 1) (f9 f.length) AC (k+3) ws.length ls pz ws ws [] 0
    else
     (nb'=AB/\c ∈ i5 M (2^n.length - 1) (f9 f.length) AB (k+3) ws.length ls pz ws ws [] 0) \/
     (nb'=AC/\c ∈ v6 M (2^n.length - 1) (f9 f.length) (k+3) ws.length ls pz ws ws [] 0)) /\
   ∃ zs',zs'.length<=k+2 /\
    (c.ws.map J.tt).Nodup/\(∀ w ∈ c.ws,d8 M n f w) /\
    q9 xh f (k+2) nb'.toNat c.pz c.ws /\
    n3 (e8 M) (g3 M) y nb'.toNat c.ls zs' (c.ws.map J.tt).toFinset:=by
 have uz:=n7 ue
 cases zs with
 | nil =>
  obtain ⟨x,rfl,hx⟩:=Q4 yf ue;exact absurd (by simp[hx]) vl
 | cons z zs' =>
  let z0:=2^n.length - 1;let gd:=f9 f.length
  have xv:∀ l < f.length,16<=c6 pz l :=
   (u5 f.length pz xx.1).mp (F0 xn yf yb xx uz va)
  have hle':zs'.length<=k+2:=by simp only[bg] at va;omega
  have x2:∀ (nu_c:ℕ) (g:ad ℕ) (zx:j0 (e8 M) (g3 M) y nu_c zs' (insert z g))
    (chkT chkS:ac) (cls zi:ℕ) (m:W J),
    (m.map J.tt).Nodup->(∀ w ∈ m,d8 M n f w) ->
    (m.map J.tt).toFinset=insert z g ->
    (chkT=AB->m.length=k+3)->(chkS=AB->m.length=k+2) ->
    ⟨cls,zi,m⟩ ∈ A9 z0 chkT chkS cls zi m:=by
   intro nu_c g zx chkT chkS cls zi m hnc u zh hT hS;unfold A9;cases chkT
   . simp only[ae,↓reduceIte]
     cases chkS
     . simp
     . have hd:=Z9 hp hnc u (zh ▸ zx) hle' (hS rfl);simp[hd,z0]
   . have h0:=C3 hp hnc u (zh ▸ zx) hle' (hT rfl);simp[h0,z0]
  rcases ue with ⟨s',⟨⟨A,g,⟨a_tt,b_tt,ut,rfl,hz⟩,y1,xo,hs,rfl⟩,zl⟩ |
            ⟨vi,⟨A,g,⟨a_tt,rfl,hz⟩,y1,xo,hs,rfl⟩,zl⟩⟩
  . have zx:=n7 zl;have xr:z ∉ g:=fun hm=>xo (hs ▸ bw _ hm);have xj:=o2 zx;rw[bv xr] at xj;have ya:a_tt ∈ ws.map J.tt:=aF.mp (hs ▸ bx _ (by simp));have us:b_tt ∈ ws.map J.tt:=aF.mp (hs ▸ bx _ (by simp));obtain ⟨wa,yo,rfl⟩:=az.mp ya;obtain ⟨wb,yn,rfl⟩:=az.mp us;have uv:wa≠wb:=fun he=>ut (congrArg J.tt he)
    have go:∀ {d:ac} {nu_out:ℕ} {a b:J} {l0 l1 t:W J},
      nu_out<=nb.toNat ->
      ws=l0++(a::(l1++(b::t))) ->
      (ws.map J.tt).toFinset=({a.tt,b.tt}:ad ℕ) ∪ g ->
      z ∈ e8 M a.tt b.tt ->
      (ls=0\/ls=a.tt\/ls=b.tt\/ls < z) ->
      n3 (e8 M) (g3 M) y nu_out z zs' (insert z g) ->
      (∀ m:W J,(m.map J.tt).Nodup->(∀ w ∈ m,d8 M n f w) ->
       (m.map J.tt).toFinset=insert z g->d4 d m=z0) ->
      ∃ c ∈ i5 M z0 gd d (k+3) ws.length ls pz ws ws [] 0,
       ∃ zs',zs'.length<=k+2 /\
        (c.ws.map J.tt).Nodup/\(∀ w ∈ c.ws,d8 M n f w) /\
        q9 xh f (k+2) nu_out c.pz c.ws /\
        n3 (e8 M) (g3 M) y nu_out c.ls zs' (c.ws.map J.tt).toFinset:=by
     intro d nu_out a b l0 l1 t uo xi ua hz' ud xf ur;have q:=n7 xf;let r:=l0++l1++t
     have ze:ws.Perm (a::b::r):=by
      rw[xi];have p1:(l0++(a::(l1++(b::t)))).Perm (a::(l0++(l1++(b::t)))):=BH
      have p2:(l0++(l1++(b::t))).Perm (b::(l0++l1++t)):=by
       simpa[bd] using (BH (l₁:=l0++l1) (a:=b) (l₂:=t))
      exact p1.trans (p2.cons a)
     have xg:((a::b::r).map J.tt).Nodup:=(ze.map J.tt).nodup_iff.mp yf;have xm:a.tt ∉ r.map J.tt:=fun hm=>(bf.mp xg).1 (ch _ hm);have yl:b.tt ∉ r.map J.tt:=(bf.mp (bf.mp xg).2).1;have xd:(r.map J.tt).Nodup:=(bf.mp (bf.mp xg).2).2;have hab':a.tt≠b.tt:=fun he=>(bf.mp xg).1 (by simp[he]);have ul:ws.length=r.length+2:=by simpa using ze.length_eq
     have zg:d8 M n f a:=yb a (ze.mem_iff.mpr (by simp));have xc:d8 M n f b:=yb b (ze.mem_iff.mpr (by simp));have xb:∀ w ∈ r,d8 M n f w:=fun w hw=>yb w (ze.mem_iff.mpr (by simp[hw]));have z2:=bi.mp hz'
     have uq:t9 M z ws=AB :=
      Gk z2.2.1 z2.2.2 (fun hm=>xo (aF.mpr hm))
     have un:i4 ls a.tt b.tt z=AB:=cT ls a.tt b.tt z ud
     have ux:∃ e:ac,z=if e then a.tt|||b.tt else a.tt&&&b.tt:=by
      simp only[bh,bj] at z2;rcases z2.1 with h | h
      . exact ⟨AC,h⟩
      . exact ⟨AB,h⟩
     obtain ⟨e,zw⟩:=ux;let ys:=if e then a.lo|||b.lo else a.lo&&&b.lo;let yx:=if e then a.hi|||b.hi else a.hi&&&b.hi;let ye:=ys^^^yx;let yr:=ys&&&ye;let za:=if e then a.a&&&b.a else a.a|||b.a;let zb:=if e then a.b|||b.b else a.b&&&b.b;let zc:=za|||zb;let vd:=ye^^^yr;let znc:=n4 f.length^^^zc;let nw:J:=⟨z,ys,yx,yr,ye,vd,za,zb,zc,znc⟩
     have zr:d8 M n f nw:=by
      cases e<;>simp only[↓reduceIte,ae] at zw ys yx ye yr za zb zc nw ⊢
      . subst zw;exact cV zg xc
      . subst zw;exact dH zg xc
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
     let o:ac:=decide (a.tt ∈ g);let zu:ac:=decide (b.tt ∈ g);let zd:=(pz+(a.c&&&b.c)) - nw.c;have yg:=Yp (nw:=nw) e zg xc zw rfl hz' ze (Zr xx uo) xv o zu;have zm:=yg.1;have zn:=yg.2.1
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
     obtain ⟨m,zi,zv,zq,hnc,u,zh,s⟩:=ym;have hstep_inv':q9 xh f (k+2) nu_out zi m:=by rw[zv,zq];exact zm
     have zf:zi&&&gd=gd:=F0 xn hnc u hstep_inv' (zh ▸ q) hle'
     have xt:zd&&&gd=gd:=by
      rw[u5 f.length zd zn];intro l hl;have yq:=(u5 f.length zi hstep_inv'.1).mp zf l hl
      have hsub_le:c6 zi l<=c6 zd l:=by
       rw[zq];have zt:=n0 zg;have xq:=n0 xc
       have uu:∀ j < f.length,15<=c6 zd j:=by
        intro j hj;have hq:c6 zd j+c6 nw.c j=c6 pz j+c6 (a.c&&&b.c) j:=(yg.2.2 j hj).2;have:=xv j hj;have:=(n0 zr).2 j hj |>.1;omega
       cases o<;>cases zu
       . exact le_refl _
       . rw[(l9 f.length zd b.c zn xq.1 (fun j hj=>by
          have:=uu j hj;have:=(xq.2 j hj).1;omega)).2 l hl];omega
       . rw[(l9 f.length zd a.c zn zt.1 (fun j hj=>by
          have:=uu j hj;have:=(zt.2 j hj).1;omega)).2 l hl];omega
       . have ub:=l9 f.length zd a.c zn zt.1 (fun j hj=>by
          have:=uu j hj;have:=(zt.2 j hj).1;omega)
         have vg:=l9 f.length (zd - a.c) b.c ub.1 xq.1 (fun j hj=>by
          rw[ub.2 j hj];have:=uu j hj;have:=(zt.2 j hj).1;have:=(xq.2 j hj).1;omega)
         rw[vg.2 l hl,ub.2 l hl];omega
      omega
     have uh:d4 d m=z0:=ur m hnc u zh
     have zz:CA (CA (CA 0 (d4 d l0)) (d4 d l1)) (d4 d t)=d4 d r:=by
      simp[r,z9,bk]
     have uw:⟨z,zi,m⟩ ∈ j9 M z0 gd d (k+3) ws.length ls pz ws a b (e7 d a) (e7 d b)
       (CA (CA 0 (d4 d l0)) (d4 d l1)) r t e:=by
      unfold j9
      have hpor':i4 ls a.tt b.tt (if e then CA a.tt b.tt else CB a.tt b.tt)=AB:=by
       cases e<;>simp only[↓reduceIte,ae] at zw ⊢<;>simpa[i3,i8,<- zw] using un
      have hfr':(if e then n2 M z ws else n1 z ws)=AB:=by
       cases e<;>simp only[↓reduceIte,ae]
       . exact Yt uq
       . exact Zb uq
      have vc:∀ p ∈ f,p.1≠0:=fun p hp h0=>(xn p hp).2.1 (by rw[h0,Nat.and_zero])
      have uc:(if e then sub pz (CA (CB a.b b.nc) (CB b.b a.nc))
        else sub pz (CA (CB a.a b.nc) (CB b.a a.nc)))=zd:=by
       have h1:=bK vc zg xc xx.1 xv (fun l hl=>(xx.2 l hl).1) e;simpa[zd,nw,zc,za,zb] using h1
      have yj:CC (CB zd gd) gd=AB:=beq_eq.mpr xt;simp only[hpor',uc,yj,ai,ae,↓reduceIte]
      have xl:CA (CA (CA (CA 0 (d4 d l0)) (d4 d l1)) (d4 d t)) (if d then ye else yr) =
        e7 d nw|||d4 d r:=by
       rw[zz,i8,bl];cases d<;>rfl
      have y2:(⟨if e then CA a.tt b.tt else CB a.tt b.tt,
        if e then CA a.lo b.lo else CB a.lo b.lo,
        if e then CA a.hi b.hi else CB a.hi b.hi,
        CB (if e then CA a.lo b.lo else CB a.lo b.lo) (xor (if e then CA a.lo b.lo else CB a.lo b.lo) (if e then CA a.hi b.hi else CB a.hi b.hi)),
        xor (if e then CA a.lo b.lo else CB a.lo b.lo) (if e then CA a.hi b.hi else CB a.hi b.hi),
        xor (xor (if e then CA a.lo b.lo else CB a.lo b.lo) (if e then CA a.hi b.hi else CB a.hi b.hi)) (CB (if e then CA a.lo b.lo else CB a.lo b.lo) (xor (if e then CA a.lo b.lo else CB a.lo b.lo) (if e then CA a.hi b.hi else CB a.hi b.hi))),
        if e then CB a.a b.a else CA a.a b.a,
        if e then CA a.b b.b else CB a.b b.b,
        CA (if e then CB a.a b.a else CA a.a b.a) (if e then CA a.b b.b else CB a.b b.b),
        xor (CG gd 4) (CA (if e then CB a.a b.a else CA a.a b.a) (if e then CA a.b b.b else CB a.b b.b))⟩:J)=nw:=by
       have vf:gd>>>4=n4 f.length:=Zs f.length
       cases e<;>simp only[↓reduceIte,ae] at zw ⊢<;>simp[nw,zw,ys,yx,ye,yr,vd,za,zb,zc,znc,vf]
      have uy:(if e then CA a.tt b.tt else CB a.tt b.tt)=z:=by
       cases e<;>simp[zw]
      have yy:CB (if e then CA a.lo b.lo else CB a.lo b.lo)
        (xor (if e then CA a.lo b.lo else CB a.lo b.lo) (if e then CA a.hi b.hi else CB a.hi b.hi))=nw.s0:=by
       cases e<;>rfl
      have yz:xor (xor (if e then CA a.lo b.lo else CB a.lo b.lo) (if e then CA a.hi b.hi else CB a.hi b.hi))
        (CB (if e then CA a.lo b.lo else CB a.lo b.lo) (xor (if e then CA a.lo b.lo else CB a.lo b.lo) (if e then CA a.hi b.hi else CB a.hi b.hi)))=nw.a0:=by
       cases e<;>rfl
      have yw:CA (CA (CA (CA 0 (d4 d l0)) (d4 d l1)) (d4 d t))
        (if d then xor (if e then CA a.lo b.lo else CB a.lo b.lo) (if e then CA a.hi b.hi else CB a.hi b.hi)
         else CB (if e then CA a.lo b.lo else CB a.lo b.lo) (xor (if e then CA a.lo b.lo else CB a.lo b.lo) (if e then CA a.hi b.hi else CB a.hi b.hi))) =
        e7 d nw|||d4 d r:=by
       cases e<;>simpa[ys,yx,ye,yr,i3,i8,r9] using xl
      rw[y2,uy,yw,zz,yz,yy];simp only[hfr',ai,ae,↓reduceIte,bp]
      cases x1:o<;>cases yu:zu<;>simp only[x1,yu] at zv zq
      . subst zv;subst zq;left;left;left;have zo:CD (sub ws.length 1) (k+3)=AB:=ble_eq.mpr (by change ws.length - 1<=k+3;simp at s;omega);have zj:CC (e7 d nw|||d4 d r) z0=AB:=by simpa[BY,n8] using uh
        have ve:(!(d&&CC ws.length (k+3))||(CC (CA (d4 d r) nw.s0) z0||CC (CA (d4 d r) nw.a0) z0))=AB:=by
         cases ui:d&&CC ws.length (k+3)
         . simp
         . simp only[ai,ao];obtain ⟨rfl,v2⟩:=ag.mp ui;have hlen0':=beq_eq.mp v2;exact aG hp hnc u (zh ▸ q) hle' (by simp;omega)
        simp only[zo,zj,ve,BJ,↓reduceIte]
        exact x2 nu_out g q AC (d&&CC ws.length (k+3)) z zd (nw::r) hnc u zh (by simp)
         (fun h=>by have yv:=beq_eq.mp (ag.mp h).2;simp;omega)
      . subst zv;subst zq;left;right;have zo:CD ws.length (k+3)=AB:=ble_eq.mpr (by simp at s;omega);have xe:CC (CB (sub zd b.c) gd) gd=AB:=beq_eq.mpr zf
        have zj:CC (CA (e7 d nw|||d4 d r) (e7 d b)) z0=AB:=by
         rw[BY,i8,<- uh,n8,n8];apply aw;intro i;simp only[au]
         cases (e7 d nw).testBit i<;>cases (d4 d r).testBit i<;>cases (e7 d b).testBit i<;>rfl
        have u2:(!(d&&CC (CF ws.length) (k+3))||B2 z0 (d4 d r) nw.s0 nw.a0 b.s0 b.a0)=AB:=by
         cases ui:d&&CC (CF ws.length) (k+3)
         . simp
         . simp only[ai,ao];obtain ⟨rfl,yh⟩:=ag.mp ui;have hlen1':=beq_eq.mp yh;exact Gd hp hnc u (zh ▸ q) hle' (by simp;omega)
        simp only[zo,xe,zj,u2,BV,BJ,↓reduceIte]
        exact x2 nu_out g q (d&&CC ws.length (k+3)) (d&&CC (CF ws.length) (k+3)) z (zd - b.c) (nw::b::r) hnc u zh
         (fun h=>by have yv:=beq_eq.mp (ag.mp h).2;simp;omega)
         (fun h=>by have yv:=beq_eq.mp (ag.mp h).2;simp;omega)
      . subst zv;subst zq;left;left;right;have zo:CD ws.length (k+3)=AB:=ble_eq.mpr (by simp at s;omega);have xe:CC (CB (sub zd a.c) gd) gd=AB:=beq_eq.mpr zf
        have zj:CC (CA (e7 d nw|||d4 d r) (e7 d a)) z0=AB:=by
         rw[BY,i8,<- uh,n8,n8];apply aw;intro i;simp only[au]
         cases (e7 d nw).testBit i<;>cases (d4 d r).testBit i<;>cases (e7 d a).testBit i<;>rfl
        have u2:(!(d&&CC (CF ws.length) (k+3))||B2 z0 (d4 d r) nw.s0 nw.a0 a.s0 a.a0)=AB:=by
         cases ui:d&&CC (CF ws.length) (k+3)
         . simp
         . simp only[ai,ao];obtain ⟨rfl,yh⟩:=ag.mp ui;have hlen1':=beq_eq.mp yh;exact Gd hp hnc u (zh ▸ q) hle' (by simp;omega)
        simp only[zo,xe,zj,u2,BV,BJ,↓reduceIte]
        exact x2 nu_out g q (d&&CC ws.length (k+3)) (d&&CC (CF ws.length) (k+3)) z (zd - a.c) (nw::a::r) hnc u zh
         (fun h=>by have yv:=beq_eq.mp (ag.mp h).2;simp;omega)
         (fun h=>by have yv:=beq_eq.mp (ag.mp h).2;simp;omega)
      . subst zv;subst zq;right;have zo:CD (CF ws.length) (k+3)=AB:=ble_eq.mpr (by simp at s;omega);have xe:CC (CB (sub (sub zd a.c) b.c) gd) gd=AB:=beq_eq.mpr zf;simp only[zo,xe,BJ,↓reduceIte]
        exact x2 nu_out g q (d&&CC (CF ws.length) (k+3)) (d&&CC (CF (CF ws.length)) (k+3)) z ((zd - a.c) - b.c) (nw::a::b::r) hnc u zh
         (fun h=>by have yv:=beq_eq.mp (ag.mp h).2;simp;omega)
         (fun h=>by have yv:=beq_eq.mp (ag.mp h).2;simp;omega)
     have yt:⟨z,zi,m⟩ ∈ i5 M z0 gd d (k+3) ws.length ls pz ws ws [] 0:=by
      have u3:⟨z,zi,m⟩ ∈ i5 M z0 gd d (k+3) ws.length ls pz ws (l0++(a::(l1++(b::t)))) [] 0:=by
       apply Zd l0 [] 0 l1 t ⟨z,zi,m⟩;have vh:e5 (l0.reverse++[]) l1.reverse t=r:=by simp[e5,r]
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
    by_cases xk:(!nb||CC ws.length (k+4))=AB
    . have yd:d4 AC ws=z0:=by
       rcases Bool.or_eq_true_iff.mp xk with hnb0 | xz
       . cases nb with
         | false=>exact Ac hp yb uz
         | true=>simp at hnb0
       . exact C3 hp yf yb uz va (beq_eq.mp xz)
      have zk:n3 (e8 M) (g3 M) y 0 z zs' (insert z g):=by
       rcases Bool.or_eq_true_iff.mp xk with hnb0 | xz
       . cases nb with
         | false=>simpa using zl
         | true=>simp at hnb0
       . have hlen_t:ws.length=k+4:=beq_eq.mp xz
         have hwr:ws.length<=g.card+2:=by
          rw[<- cb J.tt,<- bR yf,hs];have h1:=cf ({wa.tt,wb.tt}:ad ℕ) g;have h2:=ct wa.tt {wb.tt};simp at h2;omega
         have vb:(insert z g).card=zs'.length+1:=by
          rw[bv xr];omega
         exact Yw zl vb
      have xp:∀ (m:W J),(m.map J.tt).Nodup->(∀ w ∈ m,d8 M n f w) ->
        (m.map J.tt).toFinset=insert z g->d4 AC m=z0:=fun m _ u zh =>
       Ac hp u (zh ▸ n7 zk)
      obtain ⟨l0,l1,t,xi | xi⟩:=Gy yo yn uv
      . obtain ⟨c,hc,rest_ex⟩:=go (d:=AC) (nu_out:=0) (Nat.zero_le _) xi hs hz xu zk xp;exact ⟨c,AC,by simp[xk,yd,hc,z0,gd],rest_ex⟩
      . obtain ⟨c,hc,rest_ex⟩:=go (d:=AC) (nu_out:=0) (Nat.zero_le _) xi (by rw[hs,Finset.pair_comm]) (Gv M wa.tt wb.tt ▸ hz) (by tauto) zk xp;exact ⟨c,AC,by simp[xk,yd,hc,z0,gd],rest_ex⟩
    . have vj:nb=AB:=by
       cases nb with
       | false=>simp at xk
       | true=>rfl
      subst vj
      have yc:CC ws.length (k+4)=AC:=by
       cases hb:CC ws.length (k+4)
       . rfl
       . exfalso;exact xk (by simp[hb])
      obtain ⟨l0,l1,t,xi | xi⟩:=Gy yo yn uv
      . obtain ⟨c,hc,rest_ex⟩:=go (d:=AB) (nu_out:=1) (le_refl _) xi hs hz xu zl (fun _ _ u zh=>E8 hp u (zh ▸ zx));exact ⟨c,AB,by simp[yc,hc,z0,gd],rest_ex⟩
      . obtain ⟨c,hc,rest_ex⟩:=go (d:=AB) (nu_out:=1) (le_refl _) xi (by rw[hs,Finset.pair_comm]) (Gv M wa.tt wb.tt ▸ hz) (by tauto) zl (fun _ _ u zh=>E8 hp u (zh ▸ zx));exact ⟨c,AB,by simp[yc,hc,z0,gd],rest_ex⟩
  . cases nb with
    | false=>simp at vi
    | true =>
     have zk:n3 (e8 M) (g3 M) y 0 z zs' (insert z g):=by simpa using zl
     have xs:=n7 zk;have xr:z ∉ g:=fun hm=>xo (hs ▸ bw _ hm);have xj:=o2 xs;rw[bv xr] at xj;have ya:a_tt ∈ ws.map J.tt:=aF.mp (hs ▸ bx _ (by simp));obtain ⟨a,uj,rfl⟩:=az.mp ya;have z2:=bi.mp hz;have xw:z=M^^^a.tt:=bj.mp z2.1
     have uk:ws.length<=k+3:=by
      rw[<- cb J.tt,<- bR yf,hs];have:=cf ({a.tt}:ad ℕ) g;rw[cd] at this;omega
     have uq:t9 M z ws=AB :=
      Gk z2.2.1 z2.2.2 (fun hm=>xo (aF.mpr hm))
     have um:B1 ls a.tt z=AB:=cF ls a.tt z (by
      rcases y1 with h0 | hm | v1
      . exact inl h0
      . exact inr (inl (bj.mp hm))
      . exact inr (inr v1))
     obtain ⟨l0,t,xi⟩:=AZ uj;let r:=l0++t;have ze:ws.Perm (a::r):=by rw[xi];exact BH
     have yp:((a::r).map J.tt).Nodup:=(ze.map J.tt).nodup_iff.mp yf;have xm:a.tt ∉ r.map J.tt:=(bf.mp yp).1;have xd:(r.map J.tt).Nodup:=(bf.mp yp).2;have ul:ws.length=r.length+1:=by simpa using ze.length_eq
     have zg:d8 M n f a:=yb a uj;have xb:∀ w ∈ r,d8 M n f w:=fun w hw=>yb w (ze.mem_iff.mpr (by simp[hw]));let nw:J:=⟨z,z0^^^a.lo,z0^^^a.hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩
     have zr:d8 M n f nw:=by
      subst xw;exact cW (fun pq h=>⟨(hp pq h).1,(hp pq h).2.2.1⟩) (fun p h=>(xn p h).1) zg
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
     let o:ac:=decide (a.tt ∈ g);have yg:=Yu (nw:=nw) (fun p h=>(xn p h).1) zg xw rfl hz ze xx xv o;have zm:=yg.1;have zn:=yg.2.1;have xa:z ∉ r.map J.tt:=fun hm=>xr (zy z |>.mp hm).1;have xy:z≠a.tt:=fun he=>xo (hs ▸ by simp[he])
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
     have zf:zi&&&gd=gd:=F0 xn z1 u zm (zh ▸ xs) hle'
     have xt:(pz - a.c)&&&gd=gd:=by
      rw[u5 f.length (pz - a.c) zn];intro l hl;have yq:=(u5 f.length zi zm.1).mp zf l hl
      cases x1:o<;>simp only[zi,x1,↓reduceIte,ae] at yq
      . exact yq
      . have zt:=n0 zg
        have ub:=l9 f.length (pz - a.c) a.c zn zt.1
         (fun j hj=>by rw[(yg.2.2 j hj).2];have:=xv j hj;have:=(zt.2 j hj).1;omega)
        rw[ub.2 l hl] at yq;omega
     have yi:d4 AC m=z0:=Ac hp u (zh ▸ xs)
     have zz:CA (CA 0 (d4 AC l0)) (d4 AC t)=d4 AC r:=by
      simp[r,z9]
     have vk:⟨z,zi,m⟩ ∈ F7 M z0 gd (k+3) ws.length ls pz ws a (CA 0 (d4 AC l0)) r t:=by
      unfold F7;have hpor':B1 ls a.tt (xor M a.tt)=AB:=by simpa[r9,<- xw] using um
      have hpz0':CC (CB (sub pz a.c) gd) gd=AB:=beq_eq.mpr xt;have hfr':t9 M (xor M a.tt) ws=AB:=by simpa[r9,<- xw] using uq
      simp only[hpor',ai,ae,↓reduceIte,hpz0',hfr',bp]
      have y2:(⟨xor M a.tt,xor z0 a.lo,xor z0 a.hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩:J)=nw:=by
       simp[nw,xw]
      have xl:CA (CA (CA 0 (d4 AC l0)) (d4 AC t)) a.a0 =
        e7 AC nw|||d4 AC r:=by
       rw[zz,i8,bl];rfl
      rw[y2,xl,show xor M a.tt=z from xw.symm]
      cases x1:o<;>simp only[m,zi,x1,↓reduceIte,ae] at z1 u zh s zf yi ⊢
      . left;have zo:CD ws.length (k+3)=AB:=ble_eq.mpr uk;have zj:CC (e7 AC nw|||d4 AC r) z0=AB:=by simpa[BY,n8] using yi
        simp[zo,zj]
      . right;have zo:CD (CF ws.length) (k+3)=AB:=ble_eq.mpr (by simp at s;omega);have xe:CC (CB (sub (sub pz a.c) a.c) gd) gd=AB:=beq_eq.mpr zf
        have zj:CC (CA (e7 AC nw|||d4 AC r) a.s0) z0=AB:=by
         rw[BY,i8,<- yi,n8,n8];apply aw;intro i;simp only[au]
         change ((e7 AC nw).testBit i||(d4 AC r).testBit i||(e7 AC a).testBit i) =
             ((e7 AC nw).testBit i||((e7 AC a).testBit i||(d4 AC r).testBit i))
         cases (e7 AC nw).testBit i<;>cases (d4 AC r).testBit i<;>cases (e7 AC a).testBit i<;>rfl
        simp only[zo,xe,zj,BJ,↓reduceIte,BO];rfl
     have ug:⟨z,zi,m⟩ ∈ v6 M z0 gd (k+3) ws.length ls pz ws ws [] 0:=by
      have u3:⟨z,zi,m⟩ ∈ v6 M z0 gd (k+3) ws.length ls pz ws (l0++(a::t)) [] 0:=by
       apply aL l0 [] 0 t ⟨z,zi,m⟩;simpa[r] using vk
      rwa [<- xi] at u3
     have uf:CC ws.length (k+4)=AC:=by
      cases hb:CC ws.length (k+4)
      . rfl
      . have:=beq_eq.mp hb;omega
     exact ⟨⟨z,zi,m⟩,AC,by simp[uf,ug,z0,gd],zs',hle',z1,u,zm,zh ▸ zk⟩
lemma Gb {M CZ:ℕ} {avM_fn:ℕ->ad ℕ} {DA:W (ℕ×ℕ)} {DB:W (ℕ×ℕ)}
  (z:CZ≠0) (y:CZ≠M)
  (hp:∀ pq ∈ DA,M.testBit pq.1=AB/\CZ.testBit pq.1=AB /\
            M.testBit pq.2=AB/\CZ.testBit pq.2=AC)
  (t:∀ p ∈ DB,p.1&&&M=p.1/\CZ&&&p.1≠0/\CZ&&&p.1≠p.1 /\
   1<=p.2/\¬ k7 (e8 p.1) (g3 p.1) (CZ&&&p.1) (p.2 - 1) 1 (avM_fn p.1)) :
  ∀ (k:ℕ) (nb:ac) (ls pz:ℕ) (zs:W ℕ) (ws:W J),
   (ws.map J.tt).Nodup->(∀ w ∈ ws,d8 M DA DB w) ->
   q9 avM_fn DB k nb.toNat pz ws ->
   n3 (e8 M) (g3 M) CZ nb.toNat ls zs (ws.map J.tt).toFinset ->
   zs.length<=k ->
   k4 M CZ (M^^^CZ) (2^DA.length - 1) (f9 DB.length) k nb ls pz ws=AB:=by
 intro k;induction k with
 | zero =>
  intro nb ls pz zs ws e _ _ d f;have z0:zs=[]:=AI (by omega);subst z0;obtain ⟨x,rfl,hx⟩:=Q4 e d
  cases nb<;>simp[k4,w4,Gt,hx]
 | succ k ih =>
  cases k with
  | zero =>
   intro nb ls pz zs ws e _ _ d f
   cases nb
   . unfold k4 w4;simp only[ae,↓reduceIte];exact Ad e (n7 d) f
   . unfold k4 w4;simp only[↓reduceIte];exact Ad e (n7 d) f
  | succ k =>
   cases k with
   | zero =>
    intro nb ls pz zs ws e m _ d f
    cases nb
    . unfold k4 w4;simp only[ae,↓reduceIte];exact Fx e (fun w hw=>(m w hw).sub) z y (n7 d) f
    . unfold k4 w4;simp only[↓reduceIte];exact Fx e (fun w hw=>(m w hw).sub) z y (n7 d) f
   | succ k =>
    intro nb ls pz zs ws e m j d f
    have o:ws.length<=k+4:=by
     have hc:=o2 (n7 d);rw[bR e,cb] at hc;omega
    have n:∀ l < DB.length,16<=c6 pz l :=
     (u5 DB.length pz j.1).mp (F0 t e m j (n7 d) f)
    apply aP (M:=M) (CZ:=CZ) (DA:=DA) (DB:=DB) (M^^^CZ) k nb ⟨ls,pz,ws⟩
     e m j.1 n o
    rw[af]
    by_cases hg:ws.map J.tt=[CZ]
    . left;simp[Gt,hg]
    . right;obtain ⟨c,nb',i,zs',hle',hnc,q,h,g⟩:=bO hp t e m j d f hg;unfold v4;simp only[w7]
      by_cases r:(!nb||CC ws.length (k+4))=AB
      . simp only[r,↓reduceIte] at i ⊢;obtain ⟨s,rfl,v⟩:=i;have u:CC (d4 AC ws) (2^DA.length - 1)=AB:=beq_eq.mpr s;simp only[u,↓reduceIte,AP,bs,bz];exact ⟨c,v,ih AC c.ls c.pz zs' c.ws hnc q h g hle'⟩
      . simp only[r,ae,↓reduceIte,aq,AP,bs,af,bz] at i ⊢;rcases i with ⟨rfl,v⟩ | ⟨rfl,z1⟩
        . left;exact ⟨c,v,ih AB c.ls c.pz zs' c.ws hnc q h g hle'⟩
        . right;exact ⟨c,z1,ih AC c.ls c.pz zs' c.ws hnc q h g hle'⟩
def x9 (tt:ℕ):W (ℕ×ℕ)->ℕ
 | []=>0
 | (m,_)::DM=>(if CC (CB tt m) 0 then 1 else 0)+32*x9 tt DM
def y0 (tt:ℕ):W (ℕ×ℕ)->ℕ
 | []=>0
 | (m,_)::DM=>(if CC (CB tt m) m then 1 else 0)+32*y0 tt DM
lemma Zj (tt:ℕ) (d:W (ℕ×ℕ)) :
  K3 (x9 tt d) d.length (fun l=>tt&&&(d.getD l (0,0)).1=0):=by
 induction d with
 | nil=>exact ⟨by simp[x9],fun l hl=>by simp at hl⟩
 | cons p e ih =>
  unfold x9;have f:(if CC (CB tt p.1) 0 then 1 else 0)<=1:=by split_ifs<;>decide
  refine ⟨?_,fun l hl=>?_⟩
  . simp only[bg,cn,co];have:=ih.1;omega
  . cases l with
    | zero =>
     rw[p0];simp only[AV]
     have hm:((if CC (CB tt p.1) 0 then 1 else 0)+32*x9 tt e) % 32 =
       (if CC (CB tt p.1) 0 then 1 else 0):=by omega
     rw[hm];refine ⟨f,fun he=>?_⟩;simpa[BY,i3] using he
    | succ l =>
     rw[o9]
     have hd:((if CC (CB tt p.1) 0 then 1 else 0)+32*x9 tt e)/32 =
       x9 tt e:=by omega
     rw[hd];simpa[AW] using ih.2 l (dc hl)
lemma Zk (tt:ℕ) (d:W (ℕ×ℕ)) :
  K3 (y0 tt d) d.length (fun l=>tt&&&(d.getD l (0,0)).1=(d.getD l (0,0)).1):=by
 induction d with
 | nil=>exact ⟨by simp[y0],fun l hl=>by simp at hl⟩
 | cons p e ih =>
  unfold y0;have f:(if CC (CB tt p.1) p.1 then 1 else 0)<=1:=by split_ifs<;>decide
  refine ⟨?_,fun l hl=>?_⟩
  . simp only[bg,cn,co];have:=ih.1;omega
  . cases l with
    | zero =>
     rw[p0];simp only[AV]
     have hm:((if CC (CB tt p.1) p.1 then 1 else 0)+32*y0 tt e) % 32 =
       (if CC (CB tt p.1) p.1 then 1 else 0):=by omega
     rw[hm];refine ⟨f,fun he=>?_⟩;simpa[BY,i3] using he
    | succ l =>
     rw[o9]
     have hd:((if CC (CB tt p.1) p.1 then 1 else 0)+32*y0 tt e)/32 =
       y0 tt e:=by omega
     rw[hd];simpa[AW] using ih.2 l (dc hl)
lemma K0 {M:ℕ} {h:W (ℕ×ℕ)} {d:W (ℕ×ℕ)}
  {ws:W J} (o:∀ w ∈ ws,d8 M h d w) (i:ws.length<=31) :
  f8 ws < 32^d.length /\
  ∀ l < d.length,c6 (f8 ws) l=h9 ws l/\h9 ws l<=ws.length:=by
 induction ws with
 | nil =>
  exact ⟨Nat.pos_of_ne_zero (by positivity),fun l _=>⟨by simp[f8,h9,S4],by simp[h9]⟩⟩
 | cons w e ih =>
  have k:=o w (by simp);have m:∀ x ∈ e,d8 M h d x:=fun x hx=>o x (ch _ hx);have ⟨n,g⟩:=ih m (by simp only[bg] at i;omega);have f:=n0 k
  have j:=Z8 d.length w.c (f8 e) f.1 n (fun l hl=>by
   have:=(f.2 l hl).1;have:=(g l hl).1;have:=(g l hl).2;simp only[bg] at i;omega)
  refine ⟨j.1,fun l hl=>?_⟩
  change c6 (w.c+f8 e) l=c6 w.c l+h9 e l /\
   c6 w.c l+h9 e l<=e.length+1
  rw[j.2 l hl,(g l hl).1];have:=(f.2 l hl).1;have:=(g l hl).2;exact ⟨rfl,by omega⟩
end Soundness
section CircP
def i9:ℕ:=36
def c8:ℕ:=68719476735
def i2:ℕ:=65557528954
lemma cE:c8=2^i9 - 1:=by decide +kernel
lemma A0 (r:ℕ):c8.testBit r=decide (r < i9):=by
 rw[cE,ax]
def Gz:W (Fin 6×Fin 6):=[(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,0),(1,1),(1,2),(1,3),(1,4),(1,5),(2,0),(2,1),(2,2),(2,3),(2,4),(2,5),(3,0),(3,1),(3,2),(3,3),(3,4),(3,5),(4,0),(4,1),(4,2),(4,3),(4,4),(4,5),(5,0),(5,1),(5,2),(5,3),(5,4),(5,5)]
def dZ (p:Fin 6×Fin 6):W ac:=PEqualNP.Represents.oneEach p.1 p.2
def y5:W (W ac):=Gz.map dZ
def a3:W ℕ:=[63,4032,258048,16515072,1056964608,67645734912,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040]
def H7 (M:ℕ):ad ℕ:=(a3.map (·&&&M)).toFinset.filter (fun w=>w≠0/\w≠M)
def d0 (M k:ℕ):Prop:=¬ k7 (e8 M) (g3 M) (i2&&&M) k 1 (H7 M)
def G2 (M:ℕ) (e:W (ℕ×ℕ)) (d:W (ℕ×ℕ)) (w:J):ac:=CC (CB w.tt M) w.tt&&!CC w.tt 0&&!CC w.tt M&&CC w.lo (r4 e w.tt)&&CC w.hi (r3 e w.tt)&&CC w.s1 (xor w.lo w.hi)&&CC w.s0 (CB w.lo w.s1)&&CC w.a0 (xor w.s1 w.s0)&&CC w.a (x9 w.tt d)&&CC w.b (y0 w.tt d)&&CC w.c (CA w.a w.b)&&CC w.nc (xor (n4 d.length) w.c)
def H8 (e:W (ℕ×ℕ)) (d:W (ℕ×ℕ)) (w:ℕ):J :=
 let lo:=r4 e w
 let hi:=r3 e w
 let s1:=xor lo hi
 let s0:=CB lo s1
 let a0:=xor s1 s0
 let a:=x9 w d
 let b:=y0 w d
 let c:=CA a b
 let nc:=xor (n4 d.length) c
 ⟨w,lo,hi,s0,s1,a0,a,b,c,nc⟩
def u9:W ℕ->W ℕ->W ℕ
 | [],d=>d.reverse
 | x::xs,d=>if d.contains x then u9 xs d else u9 xs (x::d)
lemma S3 {M:ℕ} {e:W (ℕ×ℕ)} {d:W (ℕ×ℕ)} {w:J}
  (h:G2 M e d w=AB):d8 M e d w:=by
 unfold G2 at h;simp only[ah,cj,BY,i3,i8,r9] at h;obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨f,_⟩,_⟩,hlo⟩,hhi⟩,hs1⟩,hs0⟩,ha0⟩,ha⟩,hb⟩,hc⟩,hnc⟩:=h;refine ⟨f,hlo,hhi,hs1,hs0,ha0,?_,?_,hc,hnc⟩
 . rw[ha];exact Zj w.tt d
 . rw[hb];exact Zk w.tt d
def step (w:W ac) (g:Gate):W ac:=w++[g.op.eval (g.inputs.map fun i=>w.getD i AC)]
def g6 (J:W (W ac)) (i:ℕ):ℕ:=w9 (J.map fun w=>w.getD i AC)
lemma bC (J:W (W ac)) (i r:ℕ) :
  (J.map fun w=>w.getD i AC).getD r AC=(J.getD r []).getD i AC:=by
 simp only[cw,BS];cases J[r]?<;>simp
lemma w3 (J:W (W ac)) (i r:ℕ) :
  (g6 J i).testBit r=(J.getD r []).getD i AC:=by
 rw[g6,Aw,bC]
lemma Bb {J:W (W ac)} {r:ℕ} (h:r < J.length):J.getD r [] ∈ J:=by
 simp only[cw,cx h,Option.getD_some];exact cc h
lemma Ba {J:W (W ac)} {r:ℕ} (h:J.length<=r):J.getD r []=[]:=by
 simp[BD h]
lemma bE {w:W ac} {g:Gate} {i:ℕ} (hi:i≠w.length) :
  (step w g).getD i AC=w.getD i AC:=by
 simp only[step,cw];rcases Nat.lt_or_gt_of_ne hi with h | h
 . rw[List.getElem?_append_left h]
 . rw[BD (by simp;omega),BD (by omega)]
lemma bD {w:W ac} {g:Gate} :
  (step w g).getD w.length AC=g.op.eval (g.inputs.map fun i=>w.getD i AC):=by
 simp[step]
lemma Gr (J:W (W ac)) (g:Gate) (r:ℕ) :
  (J.map (fun w=>step w g)).getD r []=if r < J.length then step (J.getD r []) g else []:=by
 simp only[cw,BS]
 by_cases h:r < J.length
 . simp[h]
 . simp[h]
lemma Bg {J:W (W ac)} {L:ℕ} (hl:∀ w ∈ J,w.length=L) (g:Gate) {i:ℕ}
  (hi:i≠L):g6 (J.map (fun w=>step w g)) i=g6 J i:=by
 apply aw;intro r;rw[w3,w3,Gr]
 by_cases h:r < J.length
 . simp only[h,↓reduceIte];rw[bE (by rw[hl _ (Bb h)];exact hi)]
 . simp only[h,↓reduceIte];rw[Ba (cy h)]
lemma bQ {J:W (W ac)} {L:ℕ} (hl:∀ w ∈ J,w.length=L) {i:ℕ}
  (hi:L<=i):g6 J i=0:=by
 apply aw;intro r;rw[w3,cp]
 by_cases h:r < J.length
 . exact List.getD_eq_default _ _ (by rw[hl _ (Bb h)];exact hi)
 . rw[Ba (cy h)];rfl
lemma cL {J:W (W ac)} (hN:J.length=i9) (i r:ℕ) (hr:i9<=r) :
  (g6 J i).testBit r=AC:=by
 rw[w3,Ba (by omega)];rfl
lemma Gx {x:ℕ} (hx:∀ r,i9<=r->x.testBit r=AC):x&&&c8=x:=by
 apply aw;intro r;rw[ar,A0]
 by_cases h:r < i9<;>simp[h];exact hx r (cy h)
lemma Ha {x:ℕ} (hx:∀ r,i9<=r->x.testBit r=AC):x|||c8=c8:=by
 apply aw;intro r;rw[au,A0]
 by_cases h:r < i9<;>simp[h];exact hx r (cy h)
def Bi (g:Gate):Prop:=g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)/\g.inputs.length<=2
lemma y3 {J:W (W ac)} {L:ℕ} (hl:∀ w ∈ J,w.length=L)
  (hN:J.length=i9) (g:Gate) (z:ℕ)
  (hz:∀ r,(r < i9->z.testBit r =
    g.op.eval (g.inputs.map fun i=>(J.getD r []).getD i AC)) /\
   (i9<=r->z.testBit r=AC)) :
  g6 (J.map (fun w=>step w g)) L=z:=by
 apply aw;intro r;rw[w3,Gr]
 by_cases h:r < J.length
 . simp only[h,↓reduceIte];have:=bD (w:=J.getD r []) (g:=g);rw[hl _ (Bb h)] at this;rw[this,(hz r).1 (hN ▸ h)]
 . simp only[h,↓reduceIte];rw[(hz r).2 (by omega)];rfl
def Hc:GateOp->ac
 | GateOp.not=>AB
 | _=>AC
def w6 (gs:W Gate):ℕ:=(gs.filter fun g=>Hc g.op).length
lemma Ym (C:Circuit):w6 C.gates=PEqualNP.NotBracket.notCount C:=by
 unfold w6 PEqualNP.NotBracket.notCount;congr 1;apply List.filter_congr;intro g _
 cases g.op<;>rfl
lemma bT {J:W (W ac)} {L:ℕ} (hl:∀ w ∈ J,w.length=L)
  (hN:J.length=i9) (av:ad ℕ) (d:∀ i,j8 c8 av (g6 J i))
  (g:Gate) (hg:Bi g) :
  ∃ z,(j8 c8 av z\/(∃ a ∈ av,∃ b ∈ av,a≠b/\z ∈ e8 c8 a b) \/
    (g.op=GateOp.not/\∃ a ∈ av,z ∈ g3 c8 a)) /\
   g6 (J.map (fun w=>step w g)) L=z:=by
 obtain ⟨op,inputs⟩:=g;obtain ⟨l,n⟩:=hg;simp only[Set.mem_insert_iff,Set.mem_singleton_iff] at l;simp only at n;have hi:=cL hN;have m:∀ r,i9<=r->c8.testBit r=AC:=fun r hr=>by rw[A0];simp;omega
 have hmk':∀ r,r < i9->c8.testBit r=AB:=fun r hr=>by rw[A0];simp;omega
 match inputs,n with
 | [],_ =>
  rcases l with rfl | rfl | rfl
  . refine ⟨c8,inl (inr (inl rfl)),y3 hl hN _ _ ?_⟩;intro r;exact ⟨fun hr=>by simp[hmk' r hr,GateOp.eval],m r⟩
  . refine ⟨0,inl (inl rfl),y3 hl hN _ _ ?_⟩;intro r;exact ⟨fun _=>by simp[GateOp.eval],fun _=>by simp⟩
  . refine ⟨c8,inl (inr (inl rfl)),y3 hl hN _ _ ?_⟩;intro r;exact ⟨fun hr=>by simp[hmk' r hr,GateOp.eval],m r⟩
 | [i],_ =>
  rcases l with rfl | rfl | rfl
  . refine ⟨g6 J i,inl (d i),y3 hl hN _ _ ?_⟩;intro r;exact ⟨fun _=>by simp[w3,GateOp.eval],hi i r⟩
  . refine ⟨g6 J i,inl (d i),y3 hl hN _ _ ?_⟩;intro r;exact ⟨fun _=>by simp[w3,GateOp.eval],hi i r⟩
  . refine ⟨c8^^^g6 J i,?_,y3 hl hN _ _ ?_⟩
    . rcases d i with h0 | h1 | k
      . left;right;left;simp[h0]
      . left;left;simp[h1]
      . by_cases f:c8^^^g6 J i=0
        . exact inl (inl f)
        . by_cases e:c8^^^g6 J i=c8
          . exact inl (inr (inl e))
          . exact inr (inr ⟨rfl,g6 J i,k,bi.mpr ⟨dd _,f,e⟩⟩)
    . intro r;exact ⟨fun hr=>by simp[hmk' r hr,w3,GateOp.eval],
       fun hr=>by simp[m r hr,hi i r hr]⟩
 | [i,j],_ =>
  rcases l with rfl | rfl | rfl
  . refine ⟨g6 J i&&&g6 J j,?_,y3 hl hN _ _ ?_⟩
    . by_cases f:g6 J i&&&g6 J j=0
      . exact inl (inl f)
      . by_cases e:g6 J i&&&g6 J j=c8
        . exact inl (inr (inl e))
        . rcases d i with hi0 | hi1 | p
          . simp[hi0] at f
          . left;rw[hi1,bo,Gx (hi j)];exact d j
          . rcases d j with hj0 | hj1 | o
            . simp[hj0] at f
            . left;rw[hj1,Gx (hi i)];exact d i
            . by_cases he:g6 J i=g6 J j
              . left;rw[he,cm];exact d j
              . exact inr (inl ⟨_,p,_,o,he,bi.mpr ⟨by simp,f,e⟩⟩)
    . intro r;exact ⟨fun _=>by simp[w3,GateOp.eval],fun hr=>by simp[hi i r hr]⟩
  . refine ⟨g6 J i|||g6 J j,?_,y3 hl hN _ _ ?_⟩
    . by_cases f:g6 J i|||g6 J j=0
      . exact inl (inl f)
      . by_cases e:g6 J i|||g6 J j=c8
        . exact inl (inr (inl e))
        . rcases d i with hi0 | hi1 | p
          . left;rw[hi0,BR];exact d j
          . rw[hi1,bl,Ha (hi j)] at e;exact absurd rfl e
          . rcases d j with hj0 | hj1 | o
            . left;rw[hj0,cs];exact d i
            . rw[hj1,Ha (hi i)] at e;exact absurd rfl e
            . by_cases he:g6 J i=g6 J j
              . left;rw[he,Nat.or_self];exact d j
              . exact inr (inl ⟨_,p,_,o,he,bi.mpr ⟨by simp,f,e⟩⟩)
    . intro r;exact ⟨fun _=>by simp[w3,GateOp.eval],fun hr=>by simp[hi i r hr,hi j r hr]⟩
  . refine ⟨c8^^^g6 J i,?_,y3 hl hN _ _ ?_⟩
    . rcases d i with h0 | h1 | k
      . left;right;left;simp[h0]
      . left;left;simp[h1]
      . by_cases f:c8^^^g6 J i=0
        . exact inl (inl f)
        . by_cases e:c8^^^g6 J i=c8
          . exact inl (inr (inl e))
          . exact inr (inr ⟨rfl,g6 J i,k,bi.mpr ⟨dd _,f,e⟩⟩)
    . intro r;exact ⟨fun hr=>by simp[hmk' r hr,w3,GateOp.eval],
       fun hr=>by simp[m r hr,hi i r hr]⟩
 | _::_::_::_,h=>simp at h
def K4 (gs:W Gate) (J:W (W ac)):W (W ac):=gs.foldl (fun J g=>J.map (fun w=>step w g)) J
lemma bX (gs:W Gate) :
  ∀ J,K4 gs J=J.map (fun w=>gs.foldl step w):=by
 induction gs with
 | nil=>intro J;simp[K4]
 | cons g gs ih=>intro J;show K4 gs (J.map (fun w=>step w g))=_;rw[ih,List.map_map];rfl
lemma bY (tgt:ℕ) (gs:W Gate) (hg:∀ g ∈ gs,Bi g)
  (m:tgt≠0) (l:tgt≠c8) :
  ∀ (L:ℕ) (J:W (W ac)) (av:ad ℕ),(∀ w ∈ J,w.length=L)->J.length=i9 ->
   (∀ i,j8 c8 av (g6 J i))->∀ o,g6 (K4 gs J) o=tgt ->
   k7 (e8 c8) (g3 c8) tgt gs.length (w6 gs) av:=by
 induction gs with
 | nil =>
  intro L J av _ _ d o ho;rcases (ho ▸ d o) with h0 | h1 | hmem
  . exact absurd h0 m
  . exact absurd h1 l
  . exact hmem
 | cons g gs ih =>
  intro L J av hl hN d o ho;obtain ⟨z,hz,f⟩:=bT hl hN av d g (hg g (by simp))
  have hl':∀ w ∈ J.map (fun w=>step w g),w.length=L+1:=by
   intro w hw;obtain ⟨w0,k,rfl⟩:=az.mp hw;simp[step,hl w0 k]
  have hN':(J.map (fun w=>step w g)).length=i9:=by simp[hN]
  have e:w6 gs<=w6 (g::gs):=by
   unfold w6;rw[BG];split_ifs<;>simp
  rw[bg];rcases hz with hin | ⟨a,ha,b,hb,n,hz⟩ | ⟨j,a,ha,hz⟩
  . have hinv':∀ i,j8 c8 av (g6 (J.map (fun w=>step w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw[f];exact hin
     . rw[Bg hl g hi];exact d i
    exact inl (C4 (ih (fun g hg'=>hg g (ch _ hg')) (L+1) _ av hl' hN' hinv' o ho) e)
  . have hinv':∀ i,j8 c8 (insert z av) (g6 (J.map (fun w=>step w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw[f];exact inr (inr (cg _ _))
     . rw[Bg hl g hi];rcases d i with h0 | h1 | hm
       . exact inl h0
       . exact inr (inl h1)
       . exact inr (inr (cv hm))
    exact inr (inl ⟨a,ha,b,hb,n,z,hz,
     C4 (ih (fun g hg'=>hg g (ch _ hg')) (L+1) _ (insert z av) hl' hN' hinv' o ho) e⟩)
  . have hinv':∀ i,j8 c8 (insert z av) (g6 (J.map (fun w=>step w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw[f];exact inr (inr (cg _ _))
     . rw[Bg hl g hi];rcases d i with h0 | h1 | hm
       . exact inl h0
       . exact inr (inl h1)
       . exact inr (inr (cv hm))
    have hnc_succ:w6 (g::gs)=w6 gs+1:=by
     unfold w6;rw[BG,ite_eq_left (by simp[Hc,j])];simp
    have h:w6 (g::gs) - 1=w6 gs:=by omega
    exact inr (inr ⟨by omega,a,ha,z,hz,
     h.symm ▸ ih (fun g hg'=>hg g (ch _ hg')) (L+1) _ (insert z av) hl' hN' hinv' o ho⟩)
lemma dI:y5.length=i9:=by decide +kernel
lemma Hb:∀ w ∈ y5,w.length=12:=by decide +kernel
lemma Ge:i2≠0/\i2≠c8/\i2&&&c8=i2:=by decide +kernel
lemma cO:(AH 12).all (fun i =>
 let x:=g6 y5 i
 CC x 0||CC x c8||(a3.map (fun u=>CB u c8)).contains x)=AB:=by decide +kernel
def R8 (i j w:Nat):Nat:=P6 (BX 2 i) fun pi=>P6 (BX 2 j) fun pj=>AA (motive:=fun _=>Nat) (xor w (CA pi pj)) w (Bool.beq (CC (CB w pi) 0) (CC (CB w pj) 0))
lemma q2i (i j w:Nat):R8 i j w=if w.testBit i=w.testBit j then w else w^^^((2^i)|||(2^j)):=by
 unfold R8;rw[Bn,Bn,T5,T5];cases w.testBit i<;>cases w.testBit j<;>rfl
lemma Zw (i j w k:Nat) :
  (R8 i j w).testBit k=w.testBit (Equiv.swap i j k):=by
 rw[q2i]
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
def m1:W (Nat×Nat)->Nat->Nat
 | [],w=>w
 | (i,j)::xs,w=>R8 i j (m1 xs w)
def Ap:W (Nat×Nat)->Equiv.Perm Nat
 | []=>Equiv.refl _
 | (i,j)::xs=>(Equiv.swap i j).trans (Ap xs)
lemma I7 (xs:W (Nat×Nat)) (w k:Nat) :
  (m1 xs w).testBit k=w.testBit (Ap xs k):=by
 induction xs generalizing k with
 | nil=>rfl
 | cons p tail ih =>
  rcases p with ⟨i,j⟩;exact (Zw i j _ k).trans (ih _)
lemma Zu (xs:W (Nat×Nat)):Function.Injective (m1 xs):=by
 intro x y eq;apply aw;intro k;obtain ⟨j,rfl⟩:=(Ap xs).surjective k;simpa only[I7] using congrArg (fun z:Nat=>z.testBit j) eq
lemma Zt (xs:W (Nat×Nat)) (a b:Nat) :
  m1 xs (a&&&b)=m1 xs a&&&m1 xs b:=by
 apply aw;intro j;simp only[I7,ar]
lemma aC (xs:W (Nat×Nat)) (a b:Nat) :
  m1 xs (a|||b)=m1 xs a|||m1 xs b:=by
 apply aw;intro j;simp only[I7,au]
lemma Zv (xs:W (Nat×Nat)) (a b:Nat) :
  m1 xs (a^^^b)=m1 xs a^^^m1 xs b:=by
 apply aw;intro j;simp only[I7,ay]
lemma Zl (xs:W (Nat×Nat)):m1 xs 0=0:=by
 apply aw;intro j;simp[I7]
lemma Fh (xs:W (Nat×Nat)) (m g:Nat) (k nu:Nat) (s:ad Nat) :
  k7 (e8 m) (g3 m) g k nu s ->
  k7 (e8 (m1 xs m)) (g3 (m1 xs m))
   (m1 xs g) k nu (s.image (m1 xs)):=by
 let f:=m1 xs;have fi:Function.Injective f:=Zu xs;have z0:f 0=0:=Zl xs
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
      . exact bh.mpr (inl (Zt xs a b))
      . rcases bj.mp h with rfl;exact bh.mpr (inr (bj.mpr (aC xs a b)))
    . simpa only[Finset.image_insert] using ih nu _ d
  . obtain ⟨member,pr⟩:=bi.mp hz
    refine inr (inr ⟨j,f a,AO f ha,f z,bi.mpr
     ⟨?_,proper pr⟩,?_⟩)
    . rcases bj.mp member with rfl;exact bj.mpr (Zv xs m a)
    . simpa only[Finset.image_insert] using ih (nu - 1) _ d
def l5 (M:ℕ) (A:W ℕ):ad ℕ:=(A.map (·&&&M)).toFinset.filter (fun w=>w≠0/\w≠M)
def U (M:ℕ) (A:W ℕ) (k:ℕ):Prop:=¬ k7 (e8 M) (g3 M) (i2&&&M) k 1 (l5 M A)
def A7:W ℕ->ℕ->W ℕ
 | [],_=>[]
 | x::xs,am=>if am % 2=1 then x::A7 xs (am/2) else A7 xs (am/2)
def B (am:ℕ):W ℕ:=A7 a3 am
lemma Zn {M k:ℕ} (h:d0 M k):U M a3 k:=h
lemma Fy {M k:ℕ} (h:U M a3 k):d0 M k:=h
lemma cB {M:ℕ} {A A':W ℕ} (h:∀ a ∈ A,a ∈ A'):l5 M A ⊆ l5 M A':=by
 intro x hx;simp only[l5,bi,aF,az] at hx ⊢;obtain ⟨⟨a,ha,rfl⟩,h0,h1⟩:=hx;exact ⟨⟨a,h a ha,rfl⟩,h0,h1⟩
lemma Fi {M k:ℕ} {A A':W ℕ} (h:∀ a ∈ A,a ∈ A')
  (h':U M A' k):U M A k :=
 fun hb=>h' (F3 hb (cB h))
lemma Ze {M k:ℕ} {A A':W ℕ} (h:A.all (fun a=>A'.contains a)=AB)
  (h':U M A' k):U M A k :=
 Fi (fun a ha=>bu.mp (bt.mp h a ha)) h'
lemma R7 (L:W ℕ):∀ (am a:ℕ),a ∈ A7 L am->a ∈ L:=by
 induction L with
 | nil=>intro am a ha;simp[A7] at ha
 | cons x xs ih =>
  intro am a ha;simp only[A7] at ha;split_ifs at ha
  . rcases aN.mp ha with rfl | h'
    . exact aN.mpr (inl rfl)
    . exact aN.mpr (inr (ih _ _ h'))
  . exact aN.mpr (inr (ih _ _ ha))
lemma Yo (am:ℕ) {M k:ℕ} (h:d0 M k):U M (B am) k :=
 Fi (fun a ha=>R7 a3 am a ha) h
def V (M:ℕ) (A:W ℕ) (K:ℕ) (d:W ℕ):Prop:=∀ (zs:W ℕ) (S:ad ℕ),zs.length<=K->S ⊆ l5 M A->(∀ r ∈ d,r&&&M ∈ S)->¬ n3 (e8 M) (g3 M) (i2&&&M) 1 0 zs S
lemma Z2 {M K:ℕ} {A:W ℕ} (h:V M A K []) :
  U M A K:=by
 intro hb;obtain ⟨zs,e,S,hS,d⟩:=aB hb;exact h zs S e hS (fun _ hr=>nomatch hr) d
lemma aO (w:ℕ) {M K:ℕ} {A A' f:W ℕ}
  (hA:A.all (fun a=>a==w||A'.contains a)=AB)
  (h1:V M A' K f) (h2:V M A K (w::f)):V M A K f:=by
 intro zs S h hS d e
 by_cases hw:w&&&M ∈ S
 . refine h2 zs S h hS ?_ e;intro r hr;rcases aN.mp hr with rfl | hr'
   . exact hw
   . exact d r hr'
 . refine h1 zs S h ?_ d e;intro x hx;have g:=hS hx;simp only[l5,bi,aF,az] at g ⊢;obtain ⟨⟨a,ha,rfl⟩,h0,h1'⟩:=g;refine ⟨⟨a,?_,rfl⟩,h0,h1'⟩;have hb:=bt.mp hA a ha;simp only[af,beq_iff_eq,bu] at hb;rcases hb with rfl | hmem
   . exact absurd hx hw
   . exact hmem
def K6 (M:ℕ) (d:W ℕ) (l:W J):ac:=d.all (fun r=>(l.map J.tt).contains (CB r M))
def l8 (M d:ℕ) (f:W (ℕ×ℕ)) (A:W ℕ):W J :=
 let e:=u0 M d (AH i9)
 let raw:=(A.map (fun x=>CB x M)).filter (fun y=>!CC y 0&&!CC y M)
 (u9 raw []).map (H8 e f)
def x8 (M d h k i j K:ℕ) (e:W (ℕ×ℕ)) (f:W J)
  (A:W ℕ):ac :=
 let g:=u0 M d (AH i9)
 CC (CB M c8) M &&
 CC d (CB i2 M)&&!CC d 0&&!CC d M &&
 CC h (xor M d) &&
 CC k (2^g.length - 1) &&
 CC i (f9 e.length) &&
 CC j (k9 K e) &&
 CD K 14 &&
 e.all (fun p=>CC (CB p.1 M) p.1 &&
  !CC (CB i2 p.1) 0&&!CC (CB i2 p.1) p.1 &&
  CD 1 p.2&&CD p.2 (1+K)) &&
 decide (f.map J.tt).Nodup &&
 f.all (G2 M g e) &&
 A.all (fun x=>let y:=CB x M;CC y 0||CC y M||(f.map J.tt).contains y) &&
 f.all (fun w=>(A.map (fun x=>CB x M)).contains w.tt)
def d6 (M d g j h i K:ℕ) (e:W (ℕ×ℕ)):ac :=
 let f:=u0 M d (AH i9)
 CC (CB M c8) M &&
 CC d (CB i2 M)&&!CC d 0&&!CC d M &&
 CC g (xor M d) &&
 CC j (2^f.length - 1) &&
 CC h (f9 e.length) &&
 CC i (k9 K e) &&
 CD K 14 &&
 e.all (fun p=>CC (CB p.1 M) p.1 &&
  !CC (CB i2 p.1) 0&&!CC (CB i2 p.1) p.1 &&
  CD 1 p.2&&CD p.2 (1+K))
def j7 (M d f g:ℕ):ac :=
 let e:=u0 M d (AH i9)
 CC (CB M c8) M &&
 CC d (CB i2 M)&&!CC d 0&&!CC d M &&
 CC f (xor M d) &&
 CC g (2^e.length - 1)
def b3 (M e f K:ℕ) (d:W (ℕ×ℕ)):ac :=
 CC e (f9 d.length) &&
 CC f (k9 K d) &&
 CD K 14 &&
 d.all (fun p=>CC (CB p.1 M) p.1 &&
  !CC (CB i2 p.1) 0&&!CC (CB i2 p.1) p.1 &&
  CD 1 p.2&&CD p.2 (1+K))
lemma b5 {M d e i g h K:ℕ} {f:W (ℕ×ℕ)}
  (hb:j7 M d e i=AB)
  (hl:b3 M g h K f=AB) :
  d6 M d e i g h K f=AB:=by
 unfold d6;unfold j7 at hb;unfold b3 at hl;simp only[ah] at hb hl ⊢;exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨hb.1.1.1.1.1,hb.1.1.1.1.2⟩,hb.1.1.1.2⟩,hb.1.1.2⟩,hb.1.2⟩,hb.2⟩,hl.1.1.1⟩,hl.1.1.2⟩,hl.1.2⟩,hl.2⟩
lemma aI (M d g j h i K:ℕ) (f:W (ℕ×ℕ)) (e:W J)
  (A:W ℕ) :
  x8 M d g j h i K f e A =
   (d6 M d g j h i K f &&
   decide (e.map J.tt).Nodup &&
   e.all (G2 M (u0 M d (AH i9)) f) &&
   A.all (fun x=>let y:=CB x M;CC y 0||CC y M||(e.map J.tt).contains y) &&
   e.all (fun w=>(A.map (fun x=>CB x M)).contains w.tt)):=rfl
lemma Gq:∀ (xs d:W ℕ) (y:ℕ),y ∈ u9 xs d<->y ∈ xs\/y ∈ d:=by
 intro xs
 induction xs with
 | nil=>intro d y;simp[u9]
 | cons x xs ih =>
  intro d y
  by_cases hc:d.contains x=AB
  . have hx:x ∈ d:=bu.mp hc;rw[u9,ite_eq_left hc,ih,aN];constructor
    . rintro (h | h)
      . exact inl (inr h)
      . exact inr h
    . rintro ((rfl | h) | h)
      . exact inr hx
      . exact inl h
      . exact inr h
  . rw[u9,ite_eq_right hc,ih,aN,aN];tauto
lemma aJ:∀ (xs d:W ℕ),d.Nodup->(u9 xs d).Nodup:=by
 intro xs
 induction xs with
 | nil=>intro d h;rw[u9];exact List.nodup_reverse.mpr h
 | cons x xs ih =>
  intro d h
  by_cases hc:d.contains x=AB
  . rw[u9,ite_eq_left hc];exact ih d h
  . rw[u9,ite_eq_right hc];exact ih _ (bf.mpr ⟨fun hx=>hc (bu.mpr hx),h⟩)
lemma dY (d e:W (ℕ×ℕ)) (w:ℕ):(H8 d e w).tt=w:=rfl
lemma bU (d e:W (ℕ×ℕ)) :
  ∀ L:W ℕ,(L.map (H8 d e)).map J.tt=L:=by
 intro L
 induction L with
 | nil=>rfl
 | cons x L ih=>simp only[bL,ih,dY]
lemma Gu (M d:ℕ) (e:W (ℕ×ℕ)) (A:W ℕ) :
  (l8 M d e A).map J.tt =
   u9 ((A.map (fun x=>CB x M)).filter (fun y=>!CC y 0&&!CC y M)) [] :=
 bU _ _ _
lemma bS {M:ℕ} {d e:W (ℕ×ℕ)} {y:ℕ} (hy:CB y M=y)
  (h0:CC y 0=AC) (h1:CC y M=AC) :
  G2 M d e (H8 d e y)=AB:=by
 unfold G2 H8;simp only[hy,h0,h1,aj,Nat.beq_refl,ap]
lemma Gs {M d:ℕ} {e:W (ℕ×ℕ)} {A:W ℕ} {w:J}
  (hw:w ∈ l8 M d e A) :
  ∃ x ∈ A,w=H8 (u0 M d (AH i9)) e (CB x M) /\
   CC (CB x M) 0=AC/\CC (CB x M) M=AC:=by
 simp only[l8,az] at hw;obtain ⟨y,hy,rfl⟩:=hw;have h:=(Gq _ [] y).mp hy
 simp only[List.not_mem_nil,or_false,ca,az,ah,
  cj] at h
 obtain ⟨⟨x,hx,rfl⟩,h0,h1⟩:=h;exact ⟨x,hx,rfl,h0,h1⟩
lemma An {M d f j g i K:ℕ} {e:W (ℕ×ℕ)} {A:W ℕ}
  (h:d6 M d f j g i K e=AB) :
  x8 M d f j g i K e (l8 M d e A) A=AB:=by
 rw[aI,h,ak];simp only[ah,decide_eq_true_eq,bt];refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩
 . rw[Gu];exact aJ _ _ List.nodup_nil
 . intro w hw;obtain ⟨x,_,rfl,h0,h1⟩:=Gs hw;exact bS (by rw[i3,i3,bn,cm]) h0 h1
 . intro x hx
   show (CC (CB x M) 0||CC (CB x M) M ||
    ((l8 M d e A).map J.tt).contains (CB x M))=AB
   rw[Gu]
   cases h0:CC (CB x M) 0
   . cases h1:CC (CB x M) M
     . simp only[ao];apply bu.mpr;apply (Gq _ _ _).mpr;left;simp only[ca,az,ah,cj];exact ⟨⟨x,hx,rfl⟩,h0,h1⟩
     . simp
   . simp
 . intro w hw;obtain ⟨x,hx,rfl,_,_⟩:=Gs hw;exact bu.mpr (az.mpr ⟨x,hx,rfl⟩)
lemma G {α:Type} {P:α->Prop} {a:α} {l:W α} (ha:P a) (hl:∀ x ∈ l,P x) :
 ∀ x ∈ a::l,P x:=cC ha hl
lemma Zm {M K:ℕ} {A d req':W ℕ}
  (e:req'.all (fun r=>d.contains r)=AB) (h:V M A K req'):V M A K d :=
 fun zs S i hS f g =>
  h zs S i hS (fun r hr=>f r (bu.mp (bt.mp e r hr))) g
lemma Yh {M K:ℕ} {A:W ℕ} (e:W ℕ) (h:U M A K) :
  V M A K e:=by
 intro zs S f hS _ d;exact h (F3 (R9 (Ff (n7 d)) f (le_refl 1)) hS)
lemma Gp {M d xe zv m o K:ℕ} {e:W (ℕ×ℕ)} {z:W J}
  {A zu:W ℕ}
  (zr:x8 M d xe zv m o K e z A=AB)
  (hL:∀ p ∈ e,U p.1 A (p.2 - 1))
  (xb:∀ l ∈ z.sublists.filter (fun l=>K6 M zu l&&x5 zv m o K l),
   ∀ zs:W ℕ,zs.length<=K->¬ n3 (e8 M) (g3 M) d 1 0 zs (l.map J.tt).toFinset) :
  V M A K zu:=by
 unfold x8 at zr
 simp only[ah,cj,BY,BZ,i3,r9,
  decide_eq_true_eq,bt,af,bu] at zr
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨zh,k⟩,xi⟩,xh⟩,hngoal⟩,xd⟩,x1⟩,x2⟩,hK15⟩,zi⟩,
  zk⟩,zj⟩,zf⟩,ze⟩:=zr
 have ya:d≠0:=fun he=>by simp[he] at xi
 have y2:d≠M:=fun he=>by simp[he] at xh
 let i:=u0 M d (AH i9)
 have v:∀ pq ∈ i,M.testBit pq.1=AB/\d.testBit pq.1=AB /\
   M.testBit pq.2=AB/\d.testBit pq.2=AC:=Ar M d (AH i9)
 have z1:∀ p ∈ e,p.1&&&M=p.1/\d&&&p.1≠0/\d&&&p.1≠p.1 /\
   1<=p.2/\¬ k7 (e8 p.1) (g3 p.1) (d&&&p.1) (p.2 - 1) 1 (l5 p.1 A):=by
  intro p hp;obtain ⟨⟨⟨⟨zg,xq⟩,xp⟩,xk⟩,_⟩:=zi p hp
  have z2:d&&&p.1=i2&&&p.1:=by
   rw[k,bn,bo M p.1,zg]
  refine ⟨zg,?_,?_,xk,?_⟩
  . rw[z2];intro he;simp[he] at xq
  . rw[z2];intro he;simp[he] at xp
  . rw[z2];exact hL p hp
 have y:∀ p ∈ e,1<=p.2/\p.2<=1+K:=by
  intro p hp;have hc:=zi p hp;exact ⟨hc.1.2,hc.2⟩
 intro zs S t xa xr xc;rw[<- k] at xc;let l:=z.filter (fun w=>decide (w.tt ∈ S));have zy:l ∈ z.sublists:=List.mem_sublists.mpr List.filter_sublist
 have za:(l.map J.tt).Nodup:=by
  have xj:(l.map J.tt).Sublist (z.map J.tt):=List.Sublist.map J.tt List.filter_sublist;exact zk.sublist xj
 have j:∀ w ∈ l,d8 M i e w:=fun w hw =>
  S3 (zj w (ca.mp hw).1)
 have zq:(l.map J.tt).toFinset=S:=by
  ext x;simp only[l,aF,az,ca,decide_eq_true_eq];constructor
  . rintro ⟨w,⟨_,xz⟩,rfl⟩;exact xz
  . intro xo;have zl:=xa xo;simp only[l5,bi,aF,az] at zl;rcases zl with ⟨⟨u,zd,rfl⟩,xx,xw⟩;rcases zf u zd with (h0 | h1) | s
    . exact absurd h0 xx
    . exact absurd h1 xw
    . obtain ⟨w,xf,zm⟩:=az.mp s;exact ⟨w,⟨xf,zm.symm ▸ xo⟩,zm⟩
 have hpor':n3 (e8 M) (g3 M) d 1 0 zs (l.map J.tt).toFinset:=zq ▸ xc;have htr':=n7 hpor'
 have zt:l.length<=K+1:=by
  have:=o2 htr';rw[bR za,cb] at this;omega
 have xn:=Q6 K e (by omega)
  (fun p hp=>⟨(y p hp).1,by have:=(y p hp).2;omega⟩)
 have zo:=K0 j (by omega)
 have zb:=l9 e.length (k9 K e) (f8 l) xn.1 zo.1 (fun g f=>by
  have s:e.getD g (0,0) ∈ e:=by
   rw[cw,cx f];exact cc f
  have:=y _ s;rw[xn.2 g f,(zo.2 g f).1];have:=(zo.2 g f).2;omega)
 have zz:q9 (fun M'=>l5 M' A) e K 1 (o - f8 l) l:=by
  rw[x2];refine ⟨zb.1,fun g f=>?_⟩
  have s:e.getD g (0,0) ∈ e:=by
   rw[cw,cx f];exact cc f
  have yi:=z1 _ s;have hlb:=y _ s;rw[zb.2 g f,xn.2 g f,(zo.2 g f).1];have hsl:=(zo.2 g f).2;refine ⟨by omega,0,0,l5 (e.getD g (0,0)).1 A,by omega,de _,?_,by omega⟩;intro w hw;have zn:w ∈ z:=(ca.mp hw).1;obtain ⟨u,zd,xg⟩:=az.mp (ze w zn)
  have xy:w.tt&&&(e.getD g (0,0)).1=u&&&(e.getD g (0,0)).1:=by
   rw[<- xg,bn,bo M _,yi.1]
  rw[xy]
  by_cases h0:u&&&(e.getD g (0,0)).1=0
  . exact inl h0
  . by_cases h1:u&&&(e.getD g (0,0)).1=(e.getD g (0,0)).1
    . exact inr (inl h1)
    . exact inr (inr (bi.mpr ⟨aF.mpr (az.mpr ⟨u,zd,rfl⟩),h0,h1⟩))
 have xm:(o - f8 l)&&&m=m:=by
  rw[x1];exact F0 (avM_fn:=fun M'=>l5 M' A) z1 za j zz htr' t
 have yh:l.isEmpty=AC:=by
  cases hl:l
  . exfalso;have h1:=E8 v j htr';rw[hl,A5] at h1
    have zx:0 < i.length:=by
     have xt:∃ b < i9,M.testBit b=AB/\d.testBit b=AB:=by
      by_contra zc;push Not at zc;apply ya;apply aw;intro b;rw[cp]
      by_cases hb':b < i9
      . by_cases z0:M.testBit b=AB
        . exact df.mpr (zc b hb' z0)
        . have xl:M.testBit b=AC:=df.mpr z0;rw[k,ar,xl,br]
      . have z0:M.testBit b=AC:=by
         have:=congrArg (fun n=>n.testBit b) zh;rw[ar,A0] at this;simp[hb'] at this;exact this
        rw[k,ar,z0,br]
     have xu:∃ b < i9,M.testBit b=AB/\d.testBit b=AC:=by
      by_contra zc;push Not at zc;apply y2;apply aw;intro b
      by_cases hb':b < i9
      . by_cases z0:M.testBit b=AB
        . have y1:d.testBit b=AB:=by
           cases h:d.testBit b
           . exact absurd h (zc b hb' z0)
           . rfl
          rw[y1,z0]
        . have xl:M.testBit b=AC:=df.mpr z0;rw[k,ar,xl,br]
      . have z0:M.testBit b=AC:=by
         have:=congrArg (fun n=>n.testBit b) zh;rw[ar,A0] at this;simp[hb'] at this;exact this
        rw[k,ar,z0,br]
     obtain ⟨p,xk,yf,ye⟩:=xt;obtain ⟨q,yd,yc,yb⟩:=xu
     have s:(p,q) ∈ i:=by
      simp only[i,Ag,J9,BF,az,ca,List.mem_range,
       ah,cj]
      exact ⟨p,⟨xk,yf,ye⟩,q,⟨yd,yc,yb⟩,rfl⟩
     exact List.length_pos_of_mem s
    have hpow:1 < 2^i.length:=Nat.one_lt_pow (Nat.ne_of_gt zx) (by decide);omega
  . rfl
 have yg:x5 zv m o K l=AB:=by
  unfold x5;simp only[yh,aj,ak,ah,BZ,BY,i3];refine ⟨⟨⟨zt,xm⟩,?_⟩,?_⟩
  . rw[xd]
    cases xv:CC l.length (K+1)
    . simp only[aj];exact E8 v j htr'
    . simp only[ai];exact C3 v za j htr' t (beq_eq.mp xv)
  . split_ifs with h
    . rw[xd];exact Z9 v za j htr' t h
    . rfl
 have zw:K6 M zu l=AB:=by
  simp only[K6,bt,i3,bu];intro r hr;have xs:=xr r hr;rw[<- zq] at xs;exact aF.mp xs
 have zp:l ∈ z.sublists.filter (fun l=>K6 M zu l&&x5 zv m o K l) :=
  ca.mpr ⟨zy,by simp[zw,yg]⟩
 exact xb l zp zs t hpor'
lemma Yy {M d ze zn o j K:ℕ} {e:W (ℕ×ℕ)} {f:W J}
  {A:W ℕ}
  (zt:x8 M d ze zn o j K e f A=AB)
  (hL:∀ p ∈ e,U p.1 A (p.2 - 1))
  (zv:x5 zn o j K f=AB ->
   !k4 M d ze zn o K AB 0 (sub j (f8 f)) f=AB) :
  V M A K A:=by
 unfold x8 at zt
 simp only[ah,cj,BY,BZ,i3,r9,
  decide_eq_true_eq,bt,af,bu] at zt
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨zk,t⟩,xb⟩,xa⟩,zx⟩,zr⟩,zj⟩,zy⟩,hK15⟩,zl⟩,
  g⟩,zm⟩,zg⟩,z2⟩:=zt
 have xm:d≠0:=fun he=>by simp[he] at xb
 have xl:d≠M:=fun he=>by simp[he] at xa
 let s:=u0 M d (AH i9)
 have r:∀ pq ∈ s,M.testBit pq.1=AB/\d.testBit pq.1=AB /\
   M.testBit pq.2=AB/\d.testBit pq.2=AC:=Ar M d (AH i9)
 have v:∀ p ∈ e,p.1&&&M=p.1/\d&&&p.1≠0/\d&&&p.1≠p.1 /\
   1<=p.2/\¬ k7 (e8 p.1) (g3 p.1) (d&&&p.1) (p.2 - 1) 1 (l5 p.1 A):=by
  intro p hp;obtain ⟨⟨⟨⟨zh,xk⟩,xj⟩,xc⟩,_⟩:=zl p hp
  have zb:d&&&p.1=i2&&&p.1:=by
   rw[t,bn,bo M p.1,zh]
  refine ⟨zh,?_,?_,xc,?_⟩
  . rw[zb];intro he;simp[he] at xk
  . rw[zb];intro he;simp[he] at xj
  . rw[zb];exact hL p hp
 have z0:∀ p ∈ e,1<=p.2/\p.2<=1+K:=by
  intro p hp;have hc:=zl p hp;exact ⟨hc.1.2,hc.2⟩
 intro zs S z zz xo x1;rw[<- t] at x1;let l:=f.filter (fun w=>decide (w.tt ∈ S))
 have xf:l=f:=by
  apply List.filter_eq_self.mpr;intro w hw;obtain ⟨u,z1,zf⟩:=az.mp (z2 w hw);have xn:=xo u z1;rw[zf] at xn;exact decide_eq_true xn
 have m:∀ w ∈ f,d8 M s e w:=fun w hw=>S3 (zm w hw)
 have xe:(f.map J.tt).toFinset=S:=by
  rw[<- xf];ext x;simp only[l,aF,az,ca,decide_eq_true_eq];constructor
  . rintro ⟨w,⟨_,xv⟩,rfl⟩;exact xv
  . intro xi;have zo:=zz xi;simp only[l5,bi,aF,az] at zo;rcases zo with ⟨⟨u,z1,rfl⟩,xt,xs⟩;rcases zg u z1 with (h0 | h1) | y
    . exact absurd h0 xt
    . exact absurd h1 xs
    . obtain ⟨w,x2,zp⟩:=az.mp y;exact ⟨w,⟨x2,zp.symm ▸ xi⟩,zp⟩
 have hpor':n3 (e8 M) (g3 M) d 1 0 zs (f.map J.tt).toFinset:=xe ▸ x1;have htr':=n7 hpor'
 have zu:f.length<=K+1:=by
  have:=o2 htr';rw[bR g,cb] at this;omega
 have xh:=Q6 K e (by omega)
  (fun p hp=>⟨(z0 p hp).1,by have:=(z0 p hp).2;omega⟩)
 have zq:=K0 m (by omega)
 have zc:=l9 e.length (k9 K e) (f8 f) xh.1 zq.1 (fun k i=>by
  have y:e.getD k (0,0) ∈ e:=by
   rw[cw,cx i];exact cc i
  have:=z0 _ y;rw[xh.2 k i,(zq.2 k i).1];have:=(zq.2 k i).2;omega)
 have zi:q9 (fun M'=>l5 M' A) e K 1 (j - f8 f) f:=by
  rw[zy];refine ⟨zc.1,fun k i=>?_⟩
  have y:e.getD k (0,0) ∈ e:=by
   rw[cw,cx i];exact cc i
  have yc:=v _ y;have hlb:=z0 _ y;rw[zc.2 k i,xh.2 k i,(zq.2 k i).1];have hsl:=(zq.2 k i).2;refine ⟨by omega,0,0,l5 (e.getD k (0,0)).1 A,by omega,de _,?_,by omega⟩;intro w hw;obtain ⟨u,z1,zf⟩:=az.mp (z2 w hw)
  have xu:w.tt&&&(e.getD k (0,0)).1=u&&&(e.getD k (0,0)).1:=by
   rw[<- zf,bn,bo M _,yc.1]
  rw[xu]
  by_cases h0:u&&&(e.getD k (0,0)).1=0
  . exact inl h0
  . by_cases h1:u&&&(e.getD k (0,0)).1=(e.getD k (0,0)).1
    . exact inr (inl h1)
    . exact inr (inr (bi.mpr ⟨aF.mpr (az.mpr ⟨u,z1,rfl⟩),h0,h1⟩))
 have xg:(j - f8 f)&&&o=o:=by
  rw[zj];exact F0 (avM_fn:=fun M'=>l5 M' A) v g m zi htr' z
 have yb:f.isEmpty=AC:=by
  cases hl:f
  . exfalso;have h1:=E8 r m htr';rw[hl,A5] at h1
    have zw:0 < s.length:=by
     have xp:∃ b < i9,M.testBit b=AB/\d.testBit b=AB:=by
      by_contra zd;push Not at zd;apply xm;apply aw;intro b;rw[cp]
      by_cases hb':b < i9
      . by_cases za:M.testBit b=AB
        . exact df.mpr (zd b hb' za)
        . have xd:M.testBit b=AC:=df.mpr za;rw[t,ar,xd,br]
      . have za:M.testBit b=AC:=by
         have:=congrArg (fun n=>n.testBit b) zk;rw[ar,A0] at this;simp[hb'] at this;exact this
        rw[t,ar,za,br]
     have xq:∃ b < i9,M.testBit b=AB/\d.testBit b=AC:=by
      by_contra zd;push Not at zd;apply xl;apply aw;intro b
      by_cases hb':b < i9
      . by_cases za:M.testBit b=AB
        . have xw:d.testBit b=AB:=by
           cases h:d.testBit b
           . exact absurd h (zd b hb' za)
           . rfl
          rw[xw,za]
        . have xd:M.testBit b=AC:=df.mpr za;rw[t,ar,xd,br]
      . have za:M.testBit b=AC:=by
         have:=congrArg (fun n=>n.testBit b) zk;rw[ar,A0] at this;simp[hb'] at this;exact this
        rw[t,ar,za,br]
     obtain ⟨p,xc,y2,y1⟩:=xp;obtain ⟨q,xz,xy,xx⟩:=xq
     have y:(p,q) ∈ s:=by
      simp only[s,Ag,J9,BF,az,ca,List.mem_range,
       ah,cj]
      exact ⟨p,⟨xc,y2,y1⟩,q,⟨xz,xy,xx⟩,rfl⟩
     exact List.length_pos_of_mem y
    have hpow:1 < 2^s.length:=Nat.one_lt_pow (Nat.ne_of_gt zw) (by decide);omega
  . rfl
 have ya:x5 zn o j K f=AB:=by
  unfold x5;simp only[yb,aj,ak,ah,BZ,BY,i3];refine ⟨⟨⟨zu,xg⟩,?_⟩,?_⟩
  . rw[zr]
    cases xr:CC f.length (K+1)
    . simp only[aj];exact E8 r m htr'
    . simp only[ai];exact C3 r g m htr' z (beq_eq.mp xr)
  . split_ifs with h
    . rw[zr];exact Z9 r g m htr' z h
    . rfl
 have h1:=Gb (avM_fn:=fun M'=>l5 M' A) xm xl r v K AB 0
  (j - f8 f) zs f g m zi hpor' z
 rw[<- zx,<- zr,<- zj] at h1;have h2:=zv ya;change !k4 M d ze zn o K AB 0 (j - f8 f) f=AB at h2;rw[h1] at h2;exact Bool.noConfusion h2
lemma E7 {M d f j g h K:ℕ} {e:W (ℕ×ℕ)} {A:W ℕ}
  (k:d6 M d f j g h K e=AB)
  (hL:∀ p ∈ e,U p.1 A (p.2 - 1))
  (i:([⟨0,sub h (f8 (l8 M d e A)),l8 M d e A⟩]:W i1).all
   (fun s=>!k4 M d f j g K AB s.ls s.pz s.ws)=AB) :
  V M A K A :=
 Yy (An k) hL (fun _=>by simpa using i)
lemma Za {K m:ℕ}
  (d:a3.all (fun x=>(CB x c8==x)&&(x != 0)&&(x != c8))=AB)
  (h:V c8 (B m) K (B m)) (zs:W ℕ) (hk:zs.length<=K) :
  ¬ n3 (e8 c8) (g3 c8) i2 1 0 zs (B m).toFinset:=by
 have valid {x:ℕ} (hx:x ∈ B m):x&&&c8=x/\x≠0/\x≠c8:=by
  have hp:=bt.mp d x (R7 a3 m x hx);simpa[ah,i3,and_assoc] using hp
 have ht:i2&&&c8=i2:=Ge.2.2;rw[<- ht];apply h zs (B m).toFinset hk
 . intro x hx;have hm:=aF.mp hx;have hp:=valid hm;exact bi.mpr ⟨aF.mpr (az.mpr ⟨x,hm,hp.1⟩),hp.2⟩
 . intro x hx;rw[(valid hx).1];exact aF.mpr hx
lemma b9 {M k:ℕ} {A A':W ℕ} (h:A.all (fun a=>A'.contains a)=AB) (h':U M A' k):U M A k:=Ze h h'
lemma a6 (am:ℕ) {M k:ℕ} (h:d0 M k):U M (B am) k:=Yo am h
lemma a7 {M k:ℕ} (h:d0 M k):U M a3 k:=h
lemma d5 {M k:ℕ} (h:U M a3 k):d0 M k:=h
lemma c5 (w:ℕ) {M K:ℕ} {A A' d:W ℕ}
 (hA:A.all (fun a=>a==w||A'.contains a)=AB) (h1:V M A' K d) (h2:V M A K (w::d)):V M A K d:=aO w hA h1 h2
lemma c4 {M K:ℕ} {A d req':W ℕ} (e:req'.all (fun r=>d.contains r)=AB) (h:V M A K req'):V M A K d:=Zm e h
lemma v8 {M K:ℕ} {A:W ℕ} (d:W ℕ) (h:U M A K):V M A K d:=Yh d h
lemma i7 {M K:ℕ} {A:W ℕ} (h:V M A K []):U M A K:=Z2 h
lemma N {a b:ac} (h:(a&&b)=AB):a=AB:=(ah a b ▸ h).1
lemma O {a b:ac} (h:(a&&b)=AB):b=AB:=(ah a b ▸ h).2
lemma I {a b c d:ac} (h:(((a&&b)&&c)&&d)=AB):a=AB:=N (N (N h))
lemma F {a b c d:ac} (h:(((a&&b)&&c)&&d)=AB):b=AB:=O (N (N h))
lemma H {a b c d:ac} (h:(((a&&b)&&c)&&d)=AB):c=AB:=O (N h)
lemma E {a b c d:ac} (h:(((a&&b)&&c)&&d)=AB):d=AB:=O h
def T3 (M:ℕ) (A:W ℕ):W ℕ:=(A.map (fun a=>CB a M)).filter (fun y=>!CC y 0&&!CC y M)
lemma Fc {M:ℕ} {A:W ℕ} {x:ℕ} :
  x ∈ T3 M A<->x ∈ l5 M A:=by
 simp only[T3,l5,ca,az,bi,aF,
  ah,cj,i3]
 constructor
 . rintro ⟨⟨a,ha,rfl⟩,h0,h1⟩;exact ⟨⟨a,ha,rfl⟩,fun h=>by simp[h] at h0,fun h=>by simp[h] at h1⟩
 . rintro ⟨⟨a,ha,rfl⟩,h0,h1⟩;exact ⟨⟨a,ha,rfl⟩,df.mpr (fun h=>h0 (beq_eq.mp h)),df.mpr (fun h=>h1 (beq_eq.mp h))⟩
def Fz:ℕ->ℕ->W (ℕ×ℕ)
 | 0,_=>[]
 | k+1,n=>(n % 64,(n/64) % 64)::Fz k (n/4096)
def Y (n:ℕ):W (ℕ×ℕ):=if n=0 then [] else Fz ((n.log2+12)/12) n
def X (xs:W (ℕ×ℕ)) (M M':ℕ) (A A':W ℕ):ac:=CC (m1 xs M) M'&&CC (m1 xs (CB i2 M)) (CB i2 M')&&(T3 M A).all (fun x=>(T3 M' A').contains (m1 xs x))
lemma Z {xs:W (ℕ×ℕ)} {M M' k:ℕ} {A A':W ℕ}
  (d:X xs M M' A A'=AB)
  (h:U M' A' k):U M A k:=by
 unfold X at d;simp only[ah,BY,i3,bt,bu] at d;obtain ⟨⟨hM,hT⟩,e⟩:=d;intro hb;have hb':=Fh xs M (i2&&&M) k 1 (l5 M A) hb;rw[hM,hT] at hb';apply h;apply F3 hb';intro y hy;obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hy;exact Fc.mp (e x (Fc.mpr hx))
lemma Ak:∀ (xs:W ℕ) (m:ℕ),xs.Nodup->(A7 xs m).Nodup
 | [],_,_=>List.nodup_nil
 | x::xs,m,d=>by
  rw[bf] at d
  unfold A7
  split_ifs
  . rw[bf]
    exact ⟨fun e=>d.1 (R7 xs (m/2) x e),Ak xs (m/2) d.2⟩
  . exact Ak xs (m/2) d.2
def g7 (M_sub K_sub K:ℕ) (A:W ℕ):ac:=CC (CB M_sub c8) M_sub&&!CC (CB i2 M_sub) 0&&!CC (CB i2 M_sub) M_sub&&CD K ((A.filter (fun u=>g2 M_sub u)).length+K_sub)
lemma h7 {M_sub K_sub K m:ℕ}
  (p:a3.all (fun x=>(CB x c8==x)&&(x != 0)&&(x != c8))=AB)
  (z1:a3.Nodup)
  (d:g7 M_sub K_sub K (B m)=AB)
  (hL:U M_sub (B m) K_sub) :
  V c8 (B m) K (B m):=by
 unfold g7 at d;simp only[ah,cj,BY,BZ,i3] at d;obtain ⟨⟨⟨j,o⟩,n⟩,hlen_ge⟩:=d;have z0:i2&&&M_sub≠0:=fun h=>by simp[h] at o
 have z:i2&&&M_sub≠M_sub:=fun h=>by simp[h] at n
 have ht:i2&&&c8=i2:=Ge.2.2
 have valid {x:ℕ} (hx:x ∈ B m):x&&&c8=x/\x≠0/\x≠c8:=by
  have hp:=bt.mp p x (R7 a3 m x hx);simpa[ah,i3,and_assoc] using hp
 intro zs S hzs_le i s k;rw[ht] at k
 have r:S=(B m).toFinset:=by
  ext x;constructor
  . intro hx;have v:=i hx;simp only[l5,bi,aF,az] at v;rcases v with ⟨⟨u,hu,rfl⟩,_,_⟩;rw[(valid hu).1];exact aF.mpr hu
  . intro hx;have hu:=aF.mp hx;have hr:=s x hu
    rwa [(valid hu).1] at hr
 subst r;have y:=n7 k
 have g:∀ t ∈ (B m).toFinset,j8 M_sub (l5 M_sub (B m)) (t&&&M_sub):=by
  intro t l;have hu:=aF.mp l
  by_cases h0:t&&&M_sub=0
  . exact inl h0
  . by_cases h1:t&&&M_sub=M_sub
    . exact inr (inl h1)
    . exact inr (inr (bi.mpr ⟨aF.mpr (az.mpr ⟨t,hu,rfl⟩),h0,h1⟩))
 obtain ⟨mc,hmc_le,z2⟩:=Fd j z0 z zs 1 (B m).toFinset (l5 M_sub (B m)) y g;have q:(B m).Nodup:=Ak a3 m z1
 have f:((B m).toFinset.filter (fun w=>g2 M_sub w=AB)) =
   ((B m).filter (fun w=>g2 M_sub w)).toFinset:=by
  ext x;simp
 have hflt_card:((B m).toFinset.filter (fun w=>g2 M_sub w=AB)).card =
   ((B m).filter (fun w=>g2 M_sub w)).length:=by
  rw[f,bR (q.filter _)]
 have e:mc<=K_sub:=by omega
 exact hL (R9 z2 e (le_refl 1))
def F5 (e d K:ℕ) (g:W ℕ) (M:ℕ) :
  W J->W ℕ->ℕ->ℕ->ℕ->W J->W i1
 | [],_,len,pz,cut1,f =>
   AA (motive:=fun _=>W i1) []
    (let l:=f.reverse
     AA (motive:=fun _=>W i1) [] [⟨0,pz,l⟩]
      (AA
       (AA AB (l4 e l) (CC len K))
       (CC (d4 AC l) e)
       (CC len (K+1))))
    (!f.isEmpty&&CC cut1 e)
 | w::ws,sufs,len,pz,cut1,f =>
   AE (motive:=fun _=>W i1) []
    (fun h sufsTl _ =>
     let om :=
      AA (motive:=fun _=>W i1)
       (AA (motive:=fun _=>W i1) []
        (F5 e d K g M ws sufsTl len pz cut1 f)
        (CC (CA cut1 h) e))
       []
       (g.any (fun r=>CC (CB r M) w.tt))
     let incl :=
      AA (motive:=fun _=>W i1) []
       (P6 (sub pz w.c) fun pz' =>
        AA (motive:=fun _=>W i1) []
         (P6 (CA cut1 w.s1) fun cut1' =>
          AA (motive:=fun _=>W i1) []
           (F5 e d K g M ws sufsTl (CF len) pz' cut1' (w::f))
           (CC (CA cut1' h) e))
         (CC (CB pz' d) d))
       (CD (CF len) (K+1))
     om++incl)
    sufs
def v0 (h e f K:ℕ) (g:W ℕ) (M:ℕ) (d:W J):W i1:=F5 h e K g M d (G3 AB d) 0 f 0 []
lemma bP (l1 l2:W J):f8 (l1++l2)=f8 l1+f8 l2:=by
 induction l1 with
 | nil=>simp[f8]
 | cons w ws ih=>change w.c+f8 (ws++l2)=(w.c+f8 ws)+f8 l2;omega
lemma bZ {M:ℕ} {d:W (ℕ×ℕ)} {e:W (ℕ×ℕ)} {w:J}
  (hw:d8 M d e w) (r:ℕ) (hr:d.length<=r):w.s1.testBit r=AC:=by
 rw[hw.hs1,hw.hlo,hw.hhi,ay,t6,t5];have hn:¬ r < d.length:=by omega
 simp[hn]
lemma Z4 {M:ℕ} {e:W (ℕ×ℕ)} {f:W (ℕ×ℕ)} {d:ac}
  {ws:W J} (g:∀ w ∈ ws,d8 M e f w) (r:ℕ) (hr:e.length<=r) :
  (d4 d ws).testBit r=AC:=by
 rw[m0];simp only[AQ];intro w hw;have h1:=bZ (g w hw) r hr
 cases d
 . change ¬ (w.s0.testBit r=AB);rw[(g w hw).hs0,ar,h1,br];decide
 . change ¬ (w.s1.testBit r=AB);rw[h1];decide
lemma Fg {M:ℕ} {d:W (ℕ×ℕ)} {f:W (ℕ×ℕ)}
  {ws:W J} (g:∀ w ∈ ws,d8 M d f w) (h:d4 AC ws=2^d.length - 1) :
  d4 AB ws=2^d.length - 1:=by
 apply aw;intro r
 by_cases hr:r < d.length
 . have hm:(2^d.length - 1).testBit r=AB:=by rw[ax];simpa using hr
   rw[hm];have hf:=congrArg (fun x=>x.testBit r) h;rw[hm,m0,bz] at hf;obtain ⟨w,hw,e⟩:=hf;rw[m0,bz];refine ⟨w,hw,?_⟩;change w.s0.testBit r=AB at e;rw[(g w hw).hs0,ar,ah] at e;exact e.2
 . have i:d.length<=r:=by omega
   rw[Z4 g r i,ax];simp[hr]
lemma Fa {M:ℕ} {d:W (ℕ×ℕ)} {e:W (ℕ×ℕ)}
  {l1 l2 ws:W J} (i:l2.Sublist ws)
  (h:∀ w ∈ l1,d8 M d e w) (g:∀ w ∈ ws,d8 M d e w)
  (f:d4 AB (l1++l2)=2^d.length - 1) :
  CA (d4 AB l1) (d4 AB ws)=2^d.length - 1:=by
 apply aw;intro r;change ((d4 AB l1)|||(d4 AB ws)).testBit r=_;rw[au]
 by_cases hr:r < d.length
 . have hm:(2^d.length - 1).testBit r=AB:=by rw[ax];simpa using hr
   rw[hm];have hf:=congrArg (fun x=>x.testBit r) f;rw[hm,z9,au,af] at hf;rcases hf with h1 | h2
   . rw[h1,an]
   . rw[m0,bz] at h2;obtain ⟨w,hw,l⟩:=h2
     have k:(d4 AB ws).testBit r=AB:=by
      rw[m0,bz];exact ⟨w,i.subset hw,l⟩
     rw[k,BV]
 . have j:d.length<=r:=by omega
   rw[Z4 h r j,Z4 g r j,ax];simp[hr]
lemma Zi {M K:ℕ} {l:W (ℕ×ℕ)} {d:W (ℕ×ℕ)}
  (hK15:K<=14) (h:∀ p ∈ d,1<=p.2/\p.2<=1+K)
  {p q:W J} (m:∀ w ∈ p,d8 M l d w) (o:∀ w ∈ q,d8 M l d w)
  (t:(p++q).length<=K+1)
  (hg:(k9 K d - f8 (p++q))&&&f9 d.length=f9 d.length) :
  (k9 K d - f8 p)&&&f9 d.length=f9 d.length:=by
 have u:=Q6 K d (by omega)
  (fun r hr=>⟨(h r hr).1,by have:=(h r hr).2;omega⟩)
 have n:∀ w ∈ p++q,d8 M l d w:=fun w hw=>by
  rcases bp.mp hw with hp | hq
  . exact m w hp
  . exact o w hq
 have g:=K0 n (by omega);have j:=K0 m (by simp at t;omega)
 have i:=l9 d.length (k9 K d) (f8 (p++q)) u.1 g.1 (fun f e=>by
  have s:d.getD f (0,0) ∈ d:=by
   rw[cw,cx e];exact cc e
  have:=h _ s;rw[u.2 f e,(g.2 f e).1];have:=(g.2 f e).2;omega)
 have k:=l9 d.length (k9 K d) (f8 p) u.1 j.1 (fun f e=>by
  have s:d.getD f (0,0) ∈ d:=by
   rw[cw,cx e];exact cc e
  have:=h _ s;rw[u.2 f e,(j.2 f e).1];have:=(j.2 f e).2;simp at t;omega)
 rw[u5 d.length _ i.1] at hg;rw[u5 d.length _ k.1];intro f e;have h1:=hg f e;rw[i.2 f e,(g.2 f e).1] at h1;rw[k.2 f e,(j.2 f e).1]
 have hle_sl:h9 p f<=h9 (p++q) f:=by
  clear h1 i k g j u hg n m o t
  induction p with
  | nil=>simp[h9]
  | cons w ws ih=>simp only[ci,h9];exact Nat.add_le_add_left ih _
 omega
lemma Fb {M K:ℕ} {e:W (ℕ×ℕ)} {DB:W (ℕ×ℕ)} {zb:W ℕ}
  (zu:K<=14) (zj:∀ p ∈ DB,1<=p.2/\p.2<=1+K) :
  ∀ (ws d l2:W J),
   l2.Sublist ws ->
   ((d.reverse++ws).map J.tt).Nodup ->
   (∀ w ∈ d.reverse++ws,d8 M e DB w) ->
   K6 M zb (d.reverse++l2)=AB ->
   x5 (2^e.length - 1) (f9 DB.length) (k9 K DB) K (d.reverse++l2)=AB ->
   (⟨0,k9 K DB - f8 (d.reverse++l2),d.reverse++l2⟩:i1) ∈
    F5 (2^e.length - 1) (f9 DB.length) K zb M ws (G3 AB ws)
     d.length (k9 K DB - f8 d.reverse) (d4 AB d.reverse) d:=by
 intro ws;induction ws with
 | nil =>
  intro d l2 t _ o _ q
  cases t
  simp only[List.append_nil] at o q ⊢;unfold x5 at q;simp only[ah,cj,BZ,BY,i3] at q;obtain ⟨⟨⟨⟨zw,hlen⟩,hgd⟩,hnc⟩,zs⟩:=q
  have z2:(!d.isEmpty)=AB:=by
   cases d with
   | nil=>simp at zw
   | cons _ _=>rfl
  have zq:d4 AB d.reverse=2^e.length - 1:=by
   cases f:d.length.beq (K+1)
   . simp[f] at hnc;exact hnc
   . simp[f] at hnc;exact Fg o hnc
  unfold F5
  have zi:(!d.isEmpty&&CC (d4 AB d.reverse) (2^e.length - 1))=AB:=by
   simp[z2,zq]
  have zh:AA
    (AA AB (l4 (2^e.length - 1) d.reverse) (CC d.length K))
    (CC (d4 AC d.reverse) (2^e.length - 1))
    (CC d.length (K+1))=AB:=by
   cases h1:d.length.beq (K+1)
   . simp only[g4]
     cases h2:d.length.beq K
     . rfl
     . simp only[↓reduceIte];have zt:d.length=K:=beq_eq.mp h2;simp[zt] at zs;exact zs
   . simp[h1] at hnc;exact beq_eq.mpr hnc
  rw[zi]
  change (⟨0,k9 K DB - f8 d.reverse,d.reverse⟩:i1) ∈
   AA (motive:=fun _=>W i1) [] [⟨0,k9 K DB - f8 d.reverse,d.reverse⟩]
    (AA
     (AA AB (l4 (2^e.length - 1) d.reverse) (CC d.length K))
     (CC (d4 AC d.reverse) (2^e.length - 1))
     (CC d.length (K+1)))
  rw[zh];exact List.mem_singleton_self _
 | cons w ws ih =>
  intro d l2 t zg o z1 q;have h:∀ x ∈ d.reverse,d8 M e DB x:=fun x hx=>o x (List.mem_append_left _ hx);have zl:d8 M e DB w:=o w (BE _ (List.mem_cons_self));have j:∀ x ∈ ws,d8 M e DB x:=fun x hx=>o x (BE _ (ch _ hx))
  have zm:∀ x ∈ d.reverse++l2,d8 M e DB x:=fun x hx=>by
   rcases bp.mp hx with ha | hl
   . exact h x ha
   . exact o x (BE _ (t.subset hl))
  have i:=q;unfold x5 at i;simp only[ah,cj,BZ,BY,i3] at i
  have l:d4 AB (d.reverse++l2)=2^e.length - 1:=by
   have hnc:=i.1.2
   cases f:(d.length+l2.length).beq (K+1)
   . simp[f] at hnc;exact hnc
   . simp[f] at hnc;exact Fg zm hnc
  rw[bN AB (w::ws)];unfold F5;simp only[bp]
  cases t with
  | cons _ hsub' =>
   left
   have v:zb.any (fun r=>CC (CB r M) w.tt)=AC:=by
    cases ze:zb.any (fun r=>CC (CB r M) w.tt)
    . rfl
    . exfalso;obtain ⟨r,zn,zo⟩:=bz.mp ze;have g:=bt.mp z1 r zn;rw[bu] at g;have zc:CB r M=w.tt:=beq_eq.mp zo;rw[zc] at g;rw[AY,List.nodup_append] at zg;obtain ⟨hnd1,zk,zp⟩:=zg;rw[bL,bf] at zk;rw[AY,bp] at g;rcases g with z0 | za
      . exact zp w.tt z0 w.tt (List.mem_cons_self) rfl
      . exact zk.1 ((List.Sublist.map J.tt hsub').subset za)
   have k:CA (d4 AB d.reverse) (d4 AB ws)=2^e.length - 1 :=
    Fa hsub' h j l
   simp only[v,k,Nat.beq_refl]
   have hnd':((d.reverse++ws).map J.tt).Nodup:=by
    have u:(d.reverse++ws).Sublist (d.reverse++(w::ws)) :=
     List.Sublist.append (List.Sublist.refl _) (List.sublist_cons_self w ws)
    exact zg.sublist (u.map J.tt)
   have hwf':∀ x ∈ d.reverse++ws,d8 M e DB x:=fun x hx=>by
    rcases bp.mp hx with ha | zv
    . exact h x ha
    . exact j x zv
   exact ih d l2 hsub' hnd' hwf' z1 q
  | cons_cons _ hsub' =>
   rename_i l2'
   right
   have s:CD (CF d.length) (K+1)=AB:=by
    apply ble_eq.mpr;have hl:=i.1.1.1.2;simp only[CU,List.length_reverse,bg] at hl;omega
   have n:(w::d).reverse++l2'=d.reverse++(w::l2'):=by simp
   have zd:f8 (w::d).reverse=f8 d.reverse+w.c:=by
    rw[be,bP];change f8 d.reverse+(w.c+0)=_;omega
   have zf:sub (k9 K DB - f8 d.reverse) w.c =
     k9 K DB - f8 (w::d).reverse:=by
    rw[zd];exact Nat.sub_sub _ _ _
   have m:∀ x ∈ (w::d).reverse,d8 M e DB x:=fun x hx=>by
    rw[be,bp,BO] at hx;rcases hx with ha | rfl
    . exact h x ha
    . exact zl
   have hwf_l2':∀ x ∈ l2',d8 M e DB x:=fun x hx=>j x (hsub'.subset hx)
   have y:(k9 K DB - f8 (w::d).reverse)&&&f9 DB.length =
     f9 DB.length:=by
    apply Zi zu zj m hwf_l2'
    . rw[n];exact i.1.1.1.2
    . rw[n];exact i.1.1.2
   have z:CA (d4 AB d.reverse) w.s1=d4 AB (w::d).reverse:=by
    rw[be,z9];change (d4 AB d.reverse)|||w.s1=(d4 AB d.reverse)|||(w.s1|||0);simp
   have k:CA (d4 AB (w::d).reverse) (d4 AB ws)=2^e.length - 1:=by
    apply Fa hsub' m j;rw[n];exact l
   simp only[s,g4,↓reduceIte,Bn,zf,i3,y,Nat.beq_refl,z,k]
   have hnd':(((w::d).reverse++ws).map J.tt).Nodup:=by
    simpa[be,bd] using zg
   have hwf':∀ x ∈ (w::d).reverse++ws,d8 M e DB x:=by
    simpa[be,bd] using o
   have zr:=ih (w::d) l2' hsub' hnd' hwf' (by rw[n];exact z1) (by rw[n];exact q);simpa[n] using zr
lemma aD {M e z1 zf k g K:ℕ} {d:W (ℕ×ℕ)} {m:W J}
  {A zr:W ℕ}
  (zc:x8 M e z1 zf k g K d m A=AB)
  (hL:∀ p ∈ d,U p.1 A (p.2 - 1))
  (zq:(v0 zf k g K zr M m).all
   (fun s=>!k4 M e z1 zf k K AB s.ls s.pz s.ws)=AB) :
  V M A K zr:=by
 have zz:=zc;unfold x8 at zc
 simp only[ah,cj,BY,BZ,i3,r9,
  decide_eq_true_eq,bt,af,bu] at zc
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub,zv⟩,zx⟩,zw⟩,zo⟩,zi⟩,r⟩,t⟩,xb⟩,v⟩,
  n⟩,zd⟩,hcov_inpw⟩,z2⟩:=zc
 have xe:e≠0:=fun he=>by simp[he] at zx
 have xd:e≠M:=fun he=>by simp[he] at zw
 let z0:=u0 M e (AH i9)
 have zn:∀ pq ∈ z0,M.testBit pq.1=AB/\e.testBit pq.1=AB /\
   M.testBit pq.2=AB/\e.testBit pq.2=AC:=Ar M e (AH i9)
 have o:∀ p ∈ d,p.1&&&M=p.1/\e&&&p.1≠0/\e&&&p.1≠p.1 /\
   1<=p.2/\¬ k7 (e8 p.1) (g3 p.1) (e&&&p.1) (p.2 - 1) 1 (l5 p.1 A):=by
  intro p hp;obtain ⟨⟨⟨⟨za,xa⟩,x2⟩,xf⟩,_⟩:=v p hp
  have q:e&&&p.1=i2&&&p.1:=by
   rw[zv,bn,bo M p.1,za]
  refine ⟨za,?_,?_,xf,?_⟩
  . rw[q];intro he;simp[he] at xa
  . rw[q];intro he;simp[he] at x2
  . rw[q];exact hL p hp
 have i:∀ p ∈ d,1<=p.2/\p.2<=1+K:=fun p hp=>⟨(v p hp).1.2,(v p hp).2⟩;have x:∀ w ∈ m,d8 M z0 d w:=fun w hw=>S3 (zd w hw);apply Gp zz hL;intro l hl zs zl hpor';obtain ⟨z,zk⟩:=ca.mp hl;have j:l.Sublist m:=List.mem_sublists.mp z;obtain ⟨zm,zy⟩:=ah _ _ ▸ zk
 have ze:(⟨0,g - f8 l,l⟩:i1) ∈ v0 zf k g K zr M m:=by
  unfold v0;rw[zi,r,t]
  have h1:=Fb xb i m [] l j
   (by simpa using n) (by simpa using x)
   (by simpa using zm) (by simpa[zi,r,t] using zy)
  simpa[f8,d4] using h1
 have zg:∀ w ∈ l,d8 M z0 d w:=fun w hw=>x w (j.subset hw);have zj:(l.map J.tt).Nodup:=n.sublist (j.map J.tt);have htr':=n7 hpor'
 have hcard_l:l.length<=K+1:=by
  have:=o2 htr';rw[bR zj,cb] at this;omega
 have x1:=Q6 K d (by omega)
  (fun p hp=>⟨(i p hp).1,by have:=(i p hp).2;omega⟩)
 have zh:=K0 zg (by omega)
 have y:=l9 d.length (k9 K d) (f8 l) x1.1 zh.1 (fun h f=>by
  have zb:d.getD h (0,0) ∈ d:=by
   rw[cw,cx f];exact cc f
  have:=i _ zb;rw[x1.2 h f,(zh.2 h f).1];have:=(zh.2 h f).2;omega)
 have zp:q9 (fun M'=>l5 M' A) d K 1 (g - f8 l) l:=by
  rw[t];refine ⟨y.1,fun h f=>?_⟩
  have zb:d.getD h (0,0) ∈ d:=by
   rw[cw,cx f];exact cc f
  have xg:=o _ zb;have hlb:=i _ zb;rw[y.2 h f,x1.2 h f,(zh.2 h f).1];have hsl:=(zh.2 h f).2;refine ⟨by omega,0,0,l5 (d.getD h (0,0)).1 A,by omega,de _,?_,by omega⟩;intro w hw;obtain ⟨u,zt,zu⟩:=az.mp (z2 w (j.subset hw))
  have xc:w.tt&&&(d.getD h (0,0)).1=u&&&(d.getD h (0,0)).1:=by
   rw[<- zu,bn,bo M _,xg.1]
  rw[xc]
  by_cases h0:u&&&(d.getD h (0,0)).1=0
  . exact inl h0
  . by_cases h1:u&&&(d.getD h (0,0)).1=(d.getD h (0,0)).1
    . exact inr (inl h1)
    . exact inr (inr (bi.mpr ⟨aF.mpr (az.mpr ⟨u,zt,rfl⟩),h0,h1⟩))
 have h1:=Gb (avM_fn:=fun M'=>l5 M' A) xe xd zn o K AB 0
  (g - f8 l) zs l zj zg zp hpor' zl
 rw[<- zo,<- zi,<- r] at h1;have h2:=bt.mp zq ⟨0,g - f8 l,l⟩ ze;change !k4 M e z1 zf k K AB 0 (g - f8 l) l=AB at h2;rw[h1] at h2;exact Bool.noConfusion h2
lemma b7 {M d g j f h K:ℕ} {e:W (ℕ×ℕ)} {A k:W ℕ}
  (l:d6 M d g j f h K e=AB)
  (hL:∀ p ∈ e,U p.1 A (p.2 - 1))
  (i:(v0 j f h K k M (l8 M d e A)).all
   (fun s=>!k4 M d g j f K AB s.ls s.pz s.ws)=AB) :
  V M A K k :=
 aD (An l) hL i
lemma d9 {M d g j f h K:ℕ} {e:W (ℕ×ℕ)} {A:W ℕ}
  (k:d6 M d g j f h K e=AB)
  (hL:∀ p ∈ e,U p.1 A (p.2 - 1))
  (i:(v0 j f h K [] M (l8 M d e A)).all
   (fun s=>!k4 M d g j f K AB s.ls s.pz s.ws)=AB) :
  U M A K :=
 Z2 (b7 k hL i)
lemma t1 {M d g j f h K:ℕ} {e:W (ℕ×ℕ)}
  (k:d6 M d g j f h K e=AB)
  (hL:∀ p ∈ e,d0 p.1 (p.2 - 1))
  (i:(v0 j f h K [] M (l8 M d e a3)).all
   (fun s=>!k4 M d g j f K AB s.ls s.pz s.ws)=AB) :
  d0 M K :=
 Fy (d9 k (fun p hp=>Zn (hL p hp)) i)
lemma Yn {M d f k h i K:ℕ} {e:W (ℕ×ℕ)} {A:W ℕ} {g:W J}
  (hI:g=l8 M d e A)
  (l:d6 M d f k h i K e=AB)
  (hL:∀ p ∈ e,U p.1 A (p.2 - 1))
  (j:([⟨0,sub i (f8 g),g⟩]:W i1).all
   (fun s=>!k4 M d f k h K AB s.ls s.pz s.ws)=AB) :
  V M A K A:=by
 subst hI;exact E7 l hL j
abbrev B0 (cell CZ ngoal DL DC k:ℕ) (s:i1):ac :=
 !k4 cell CZ ngoal DL DC k AB s.ls s.pz s.ws
abbrev Hd (cell CZ ngoal DL DC k:ℕ) (q:ac×i1):ac :=
 !k4 cell CZ ngoal DL DC k q.1 q.2.ls q.2.pz q.2.ws
abbrev a5 (M T NG M60 GD BI K:ℕ) (req:W ℕ) (L:W (ℕ×ℕ)) (A:W ℕ):ac :=
 (v0 M60 GD BI K req M (l8 M T L A)).all (B0 M T NG M60 GD K)
lemma bJ {K u t:ℕ} {masks:W ℕ}
  (z1:d6 c8 i2 t u 0 0 K []=AB)
  (v:a3.all (fun x=>(CB x c8==x)&&(x != 0)&&(x != c8))=AB)
  (z0:(v0 u 0 0 K [] c8 (l8 c8 i2 [] a3)).all
   (fun s=>masks.any (fun m=>s.ws.map J.tt==B m))=AB)
  (every:∀ m ∈ masks,V c8 (B m) K (B m)) :
  d0 c8 K:=by
 have d:=An (A:=a3) z1;have z:=d;unfold x8 at d
 simp only[ah,cj,BY,BZ,i3,r9,
  decide_eq_true_eq,bt,af,bu] at d
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_,_⟩,_⟩,_⟩,_⟩,q⟩,hguard⟩,hbinit⟩,z2⟩,_⟩,
  i⟩,g⟩,_⟩,_⟩:=d
 let r:=u0 c8 i2 (AH i9)
 have k:∀ w ∈ l8 c8 i2 [] a3,d8 c8 r [] w :=
  fun w hw=>S3 (g w hw)
 apply Fy;apply Z2;apply Gp z a4;intro l hl zs hz hp;obtain ⟨f,n⟩:=ca.mp hl;have p:l.Sublist (l8 c8 i2 [] a3):=List.mem_sublists.mp f;obtain ⟨o,y⟩:=ah _ _ ▸ n
 have j:(⟨0,0 - f8 l,l⟩:i1) ∈
   v0 u 0 0 K [] c8 (l8 c8 i2 [] a3):=by
  unfold v0
  have h1:=Fb (DB:=[]) z2 (fun _ h=>by cases h)
   (l8 c8 i2 [] a3) [] l p
   (by simpa using i) (by simpa using k)
   (by simpa using o) (by simpa[q,f9,k9] using y)
  rw[q];simpa[f8,d4,f9,k9] using h1
 have h:=bt.mp z0 ⟨0,0 - f8 l,l⟩ j;obtain ⟨m,hm,he⟩:=bz.mp h;have e:=beq_iff_eq.mp he;rw[e] at hp;exact Za v (every m hm) zs hz hp
abbrev dg:=[(15036056462,9)]
abbrev dh:=[(766958400,10)]
abbrev di:=[(234939264,8)]
abbrev dj:=[(49404185472,9)]
abbrev dk:=[(47256357632,9)]
abbrev dl:=[(46903590912,9)]
abbrev dm:=[(41449687424,9)]
abbrev dn:=[(15036113792,9)]
abbrev dp:=B 3967
abbrev dq:=B 3583
abbrev dr:=B 2047
abbrev ds:=B 3839
abbrev dt:=B 4087
abbrev du:=B 4079
abbrev dv:=B 4093
abbrev dw:=B 4091
abbrev dx:=B 4094
abbrev dy:=B 3071
abbrev dz:=B 4063
abbrev ea:=B 3582
abbrev eb:=B 4031
abbrev ec:=B 2043
abbrev ed:=B 3575
abbrev ee:=B 3567
abbrev ef:=B 2039
abbrev eg:=B 3063
abbrev eh:=B 2031
abbrev ei:=B 3070
abbrev ej:=B 2015
abbrev ek:=B 3069
abbrev el:=B 2046
abbrev em:=B 3951
abbrev en:=B 3055
abbrev eo:=B 3067
abbrev ep:=B 4027
abbrev er:=B 3966
abbrev es:=B 3823
abbrev et:=B 3963
abbrev eu:=B 3039
abbrev ev:=B 3835
abbrev ew:=B 3551
abbrev ex:=B 3581
abbrev ey:=B 2045
abbrev ez:=B 3831
abbrev fa:=B 3807
abbrev fb:=B 4015
abbrev fc:=B 3965
abbrev fd:=B 3959
abbrev fe:=B 4023
abbrev ff:=B 3935
abbrev fg:=B 3579
abbrev fh:=67645734912
abbrev fj:=8726282760
abbrev fk:=34905131040
abbrev fl:=1056964608
abbrev fm:=4363141380
abbrev fo:=16515072
abbrev fp:=2181570690
abbrev fq:=1090785345
abbrev fr:=0xfffffffffffffffffffffffff
abbrev fs:=0xfffffffffffffffffffffffffffffffffffffff
abbrev ft:=258048
abbrev fu:=0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
abbrev fv:=0x7fffffffffffffff
abbrev fw:=46903767040
abbrev fx:=50175937454
abbrev fy:=49404373888
abbrev fz:=0x7ffffffffffffffffffffffff
abbrev ga:=0x1ffffffffffffffffffffffffffffffffffffffffffffffffffff
abbrev gb:=0xffffffffffffffff
abbrev gc:=51254590447
abbrev gf:=0x21084210
abbrev gg:=51266718656
abbrev gh:=1073741823
abbrev gi:=0xffffffffffffffffffffffffffffffffffffffffffffffffffffffff
abbrev gj:=50176125824
abbrev gk:=0x7ffffffff
abbrev gl:=0x1084210
abbrev gm:=0xffffffffffffffffffffffff
abbrev gn:=49404185518
abbrev gp:=17452565520
abbrev gq:=59992968695
abbrev gr:=46903767083
abbrev gu:=0xffffffffffffffffffffffffffffffffff
abbrev gv:=1039654781
abbrev gw:=51266911215
abbrev gx:=42530245095
abbrev gy:=801045440
abbrev gz:=784001920
abbrev ia:=15267324800
abbrev ib:=0xfffffffffffffff
abbrev ic:=0x7ffffffffffffffffffffff
abbrev ie:=0xfffffffff
abbrev ig:=766774125
abbrev ii:=16357848015
abbrev ij:=251720655
abbrev ik:=37077647394
abbrev il:=0x421084210842108421084210842108421084210842108421084210
abbrev im:=50175937408
abbrev io:=41439723558
abbrev ip:=15267267470
abbrev iq:=637536678
abbrev ir:=46903593664
abbrev it:=23991420310
abbrev iu:=0xffffffffffffff
abbrev iv:=42530242599
abbrev iw:=40802191782
abbrev ix:=11995709451
abbrev iy:=0x84210842108421084210842108421084210
abbrev iz:=0x84210
abbrev ja:=47287107882
abbrev jb:=40812153216
abbrev jc:=20406076627
abbrev jd:=218104653
abbrev je:=46892494891
abbrev jf:=800852975
abbrev jg:=0x42108421084210
abbrev jh:=50175934510
abbrev ji:=2888829572
abbrev jj:=47253586176
abbrev jk:=46903590955
abbrev jl:=41439725990
abbrev jm:=11814088704
abbrev jn:=0x2108421084210
abbrev jo:=732868608
abbrev jp:=732695275
abbrev jq:=49085340480
abbrev jr:=44082692096
abbrev js:=41449687424
abbrev jt:=41439725952
abbrev ju:=2150787712
abbrev jv:=65557528954
abbrev jw:=46903590912
abbrev jx:=45801971712
abbrev jy:=45108338688
abbrev jz:=187478016
abbrev kc:=15036056462
abbrev kd:=2821074944
abbrev ke:=698781696
abbrev kf:=187478720
abbrev kg:=50164064302
abbrev kh:=47256357632
abbrev kk:=47256177452
abbrev kl:=45812812416
abbrev km:=42540468672
abbrev kn:=25087968704
abbrev ko:=15267267456
abbrev kp:=15036056448
abbrev kq:=153391104
abbrev kr:=0x8421084210
abbrev ks:=0x1084210842108421084210
abbrev kt:=48368746858
abbrev ku:=42960322560
abbrev kv:=38168166435
abbrev kx:=11998593035
abbrev ky:=0xffffffffffffffffffffffffffffffffffff
abbrev kz:=0x108421084210
abbrev la:=715825194
abbrev lc:=251720640
abbrev ld:=187478731
abbrev lf:=184594443
abbrev lg:=48377626944
abbrev lh:=45812981760
abbrev li:=45801971754
abbrev lj:=45108341376
abbrev lk:=38177484800
abbrev ll:=16357785615
abbrev lm:=419532825
abbrev ln:=2885843589
abbrev lp:=1014464133
abbrev lq:=766958400
abbrev lr:=715825152
abbrev lu:=620759397
abbrev lv:=167813130
abbrev lw:=55629840435
abbrev lx:=47287140608
abbrev ly:=40812308864
abbrev lz:=40802189350
abbrev ma:=15267323904
abbrev mb:=11998638080
abbrev md:=11998593024
abbrev me:=2889091712
abbrev mf:=834928689
abbrev mg:=732692523
abbrev mh:=647498112
abbrev mi:=630458688
abbrev mj:=234939264
abbrev ml:=56967561586
abbrev mm:=41449684992
abbrev mo:=38177341440
abbrev mq:=20719939603
abbrev mr:=20406076608
abbrev ms:=15267323918
abbrev mt:=11995754507
abbrev mu:=0x421084210
abbrev mv:=9814671369
abbrev mw:=2888985216
abbrev mx:=11537196
abbrev my:=698613801
abbrev mz:=352322901
abbrev nd:=251659215
abbrev nf:=2884299
abbrev ng:=16912
abbrev nh:=59277690
abbrev ni:=51254587439
abbrev nj:=47256357676
abbrev nl:=46903769835
abbrev nm:=3161947781
abbrev nn:=25087968727
abbrev np:=15036113792
abbrev nq:=15036112896
abbrev nr:=11814044352
abbrev nt:=1014455813
abbrev nv:=0xffffffff
abbrev nx:=869007411
abbrev ny:=784001966
abbrev nz:=783813550
abbrev oa:=688033833
abbrev ob:=117440960
abbrev oc:=12848241
abbrev od:=3728256
abbrev oe:=3025407109
abbrev og:=771943342
abbrev oh:=741767808
abbrev oi:=66588503998
abbrev oj:=596523200
abbrev ol:=57996438966
abbrev oo:=49085156205
abbrev oq:=48377659754
abbrev os:=47253553450
abbrev ot:=45812809728
abbrev ou:=44722196480
abbrev ov:=44082692138
abbrev ow:=27924209664
abbrev ox:=234939278
abbrev oy:=184550091
abbrev oz:=16357786560
abbrev o3:=15267266574
abbrev pa:=15036055566
abbrev pb:=11998593739
abbrev pc:=2928640
abbrev pd:=11537152
abbrev pe:=0x71b595289103
abbrev pf:=903089525
abbrev pg:=869010675
abbrev ph:=732695232
abbrev pk:=664537536
abbrev pl:=2889251461
abbrev pm:=2821074945
abbrev pn:=234938368
abbrev po:=218157888
abbrev pp:=2150632068
abbrev pt:=184595136
abbrev pu:=0x7fffffffffffff
abbrev pv:=5768598
abbrev pw:=0xfffff
abbrev px:=63366479611
abbrev py:=59277632
abbrev ra:=57996217782
abbrev rb:=51266908160
abbrev rc:=51266715695
abbrev rd:=50176122880
abbrev re:=42540466176
abbrev rf:=41439879206
abbrev rg:=41439723520
abbrev rh:=39778779490
abbrev ri:=38664145152
abbrev rj:=38177343680
abbrev rk:=37580966115
abbrev rl:=37086560256
abbrev rm:=35995779072
abbrev rn:=27263078425
abbrev ro:=25198968
abbrev rp:=16357786575
abbrev rq:=14176801600
abbrev rr:=0x8d86577d26cb547846
abbrev rt:=0x75a65844e34c50b5495c84874c6
abbrev ru:=0x74b6486878c57c2801
abbrev rv:=0x6136cd54c4497475c6
abbrev rx:=0x4a39c6738bd6f7bce72c6318c6313ad6b5ad6b6b5ad6b5ad6b4a74
abbrev ry:=0x210842108421084210
abbrev rz:=0x40100421000010002108420000000842100001084210840000021
abbrev sc:=0x40008000004200800008020084200842008401084000000008001
abbrev sd:=0x2008420084000000008001080210040000001000200802000000
abbrev se:=0x108421000200800000400084000800008400084000000000001
abbrev sf:=0x108400080210800108421000000800008001000210002100400
abbrev sg:=0x100421000000802000401000000000100000004010040100020
abbrev sh:=0x100021000000000008021004200002100000000000040008000
abbrev si:=0x100000084000040000420084200000000420000200802108000
abbrev sj:=596377600
abbrev sk:=391906775
abbrev sl:=391906752
abbrev sn:=255591375
abbrev so:=184549387
abbrev sp:=0x8401000210800000001004000000008021080010042108400
abbrev sq:=0x8020080210000008001080210000000000000000000000000
abbrev sr:=3271557123
abbrev ss:=2751465605
abbrev su:=10750528
abbrev sv:=0x1084000042000420084200042000420000210842108000
abbrev sw:=49404182574
abbrev sx:=47244823340
abbrev sy:=40802347430
abbrev s2:=40802344998
abbrev s3:=40349206885
abbrev s4:=38168309795
abbrev s5:=38168168675
abbrev s6:=3670912
abbrev s7:=35987128353
abbrev s8:=29451202560
abbrev s9:=20719861760
abbrev ta:=18538823697
abbrev tb:=15032443776
abbrev tc:=14009008458
abbrev td:=12918489344
abbrev te:=11995754496
abbrev tf:=11814043659
abbrev tg:=11811160075
abbrev th:=0x842108421084210
abbrev ti:=0x5c55024c1
abbrev tj:=741607941
abbrev tk:=715655808
abbrev tm:=596379840
abbrev tn:=486659933
abbrev tp:=234881934
abbrev tq:=10649640
abbrev tr:=0x10040000000000000000100020084000800000021
abbrev ts:=2359881
abbrev tu:=2348839557
abbrev tv:=2348835456
abbrev tw:=0x3fffffffffffffffffffffffffffffffffffff
abbrev tx:=59992968640
abbrev ty:=55629840384
abbrev tz:=50164067246
abbrev ua:=49404185472
abbrev ub:=46182173419
abbrev uc:=42530245056
abbrev ud:=23991420288
abbrev ue:=20724842496
abbrev uf:=19629342738
abbrev ug:=16361718720
abbrev uh:=15270937472
abbrev ui:=15032385550
abbrev uj:=13634868
abbrev uk:=12884951808
abbrev ul:=11717376
abbrev um:=0x8de6176d565375244c
abbrev uo:=0x8a1595289103
abbrev uq:=0x8606da5c55424c1480
abbrev ur:=0x7fffffffffffffffffffffffffffffffffff
abbrev ut:=0x68d3c86c7183302601
abbrev uu:=937168320
abbrev uv:=869010624
abbrev uw:=834931825
abbrev ux:=741608069
abbrev uy:=732871360
abbrev uz:=721599211
abbrev va:=654313959
abbrev vb:=587202595
abbrev vc:=3670926
abbrev vd:=201355909
abbrev ve:=184595147
abbrev vf:=117440967
abbrev vg:=0x8ca378c696b5ad6b5ad6bdef7bde739d295
abbrev vh:=0x3ffff
abbrev vi:=0x139ce31
abbrev vj:=0x46d3c5ad4a52f7b5ad6aced6b5ad7b5ad6
abbrev vk:=0x4210842108421084210842108421084210
abbrev vl:=9814708224
abbrev vm:=6543138816
abbrev vn:=6442475526
abbrev vo:=59244906
abbrev vp:=50364746
abbrev vq:=2929355
abbrev vr:=16777544
abbrev vs:=1597824
abbrev vt:=11717420
abbrev vu:=10750569
abbrev vv:=0x8d868b8065c56455021c24c14807c0
abbrev vw:=766958445
abbrev vx:=741501568
abbrev vy:=637536640
abbrev vz:=587348195
abbrev wc:=486658077
abbrev wd:=369100182
abbrev we:=352321557
abbrev wf:=255591360
abbrev wg:=234938382
abbrev wh:=218157056
abbrev wi:=170601
abbrev wj:=116508
abbrev wk:=64440487740
abbrev wl:=57811406197
abbrev wm:=55843488050
abbrev wn:=50176125870
abbrev wo:=50164067200
abbrev wp:=49392315264
abbrev wq:=49073544045
abbrev wr:=48368746538
abbrev wt:=48343580992
abbrev wu:=47287107840
abbrev wv:=47287107626
abbrev ww:=47278227498
abbrev wx:=47253061928
abbrev wy:=47253061888
abbrev wz:=46182170667
abbrev xd:=45812809770
abbrev xe:=44711448617
abbrev xf:=44082692202
abbrev xg:=44082659392
abbrev xh:=44082659370
abbrev xi:=44073779242
abbrev xj:=41449685030
abbrev xk:=39778779170
abbrev xl:=38168166400
abbrev xm:=35483811874
abbrev xn:=35433482337
abbrev xo:=32715696030
abbrev xp:=32212379550
abbrev xq:=29451204288
abbrev xr:=25082032151
abbrev xt:=25081939415
abbrev xu:=23628088704
abbrev xv:=22906406229
abbrev xw:=22599434578
abbrev xx:=20724842515
abbrev xy:=20719940819
abbrev xz:=20719861779
abbrev ya:=20406154451
abbrev yc:=19332071442
abbrev yd:=18303942674
abbrev ye:=15267324814
abbrev yf:=15032443790
abbrev yg:=15032386446
abbrev yh:=11995755200
abbrev yi:=11814088715
abbrev yj:=11814044363
abbrev yk:=10905191040
abbrev yl:=10740039690
abbrev ym:=0x8d86577d269150d6cb3c8547846
abbrev yn:=0x6d5694653
abbrev yo:=0x5c54c1480
abbrev yp:=9963904
abbrev yq:=3728270
abbrev yr:=2663040
abbrev yu:=9714532362
abbrev yv:=50331843
abbrev yw:=42500352
abbrev yx:=2888829568
abbrev yy:=2888826884
abbrev yz:=2885840901
abbrev zd:=2885836804
abbrev ze:=2821077633
abbrev zf:=2820934272
abbrev zg:=2820931585
abbrev zh:=2818715649
abbrev zi:=2751463429
abbrev zj:=25166184
abbrev zk:=2488534149
abbrev zl:=2415996929
abbrev zm:=2284060673
abbrev zn:=2152950916
abbrev zo:=0x8e175b2c9143
abbrev zp:=0x8a171b595289
abbrev zq:=0x6ca7096486878448837c2801
abbrev zr:=0x6576d561334c44c8438c17c0
abbrev zt:=0x5c55024c1480
abbrev zu:=0x52f7be318c6316b4a529ce73
abbrev zv:=0x421084210842108421084210
abbrev zw:=0x23194a50
abbrev zx:=0x16a56b5ad6b5ad6b29ce73
abbrev zy:=0x159ce74a5294a52918c652
abbrev zz:=0x13b5ad6b5ad6b52918ca52
abbrev L0:=937168375
abbrev L3:=903306613
abbrev L5:=889195893
abbrev St:=801045487
abbrev aa0:=800852928
abbrev aa1:=783813504
abbrev aa2:=755161965
abbrev aa3:=749734700
abbrev aa4:=741759488
abbrev aa5:=738355844
abbrev aa6:=704815104
abbrev aa7:=698781737
abbrev aa8:=698616425
abbrev aa9:=673450625
abbrev ab0:=460173339
abbrev ab1:=45771
abbrev ab2:=453097179
abbrev ab3:=369100160
abbrev ab4:=323825683
abbrev ab5:=318768339
abbrev ab6:=255652800
abbrev ab7:=234881920
abbrev ab8:=221512525
abbrev ab9:=218103821
abbrev ac0:=201327372
abbrev ac1:=201327109
abbrev ac2:=187478027
abbrev ac3:=136589953
abbrev ac4:=100688256
abbrev ac5:=0xfffffffffffffffffffff
abbrev ac6:=0x38d5494c85078437c2801
abbrev ac7:=0x14a5232
abbrev ac8:=0x1194a52
abbrev ac9:=0x1184a52
abbrev ad0:=9701696
abbrev ad1:=5244180
abbrev ad2:=3727374
abbrev ad3:=0xb5ef7a56b5ac63294a53
abbrev ad4:=0x84210842108421084210
abbrev ad5:=(gz,10)
abbrev ad6:=(lc,9)
abbrev ad7:=(oa,6)
abbrev ad8:=(iq,6)
abbrev ad9:=(ik,5)
abbrev ae0:=(fw,10)
abbrev ae1:=(mx,6)
abbrev ae2:=(mf,6)
abbrev ae3:=(lv,5)
abbrev ae4:=(kv,6)
abbrev ae5:=(kl,7)
abbrev ae6:=(jo,9)
abbrev ae7:=(58254,6)
abbrev ae8:=(ij,10)
abbrev ae9:=(ig,10)
abbrev af0:=(gr,11)
abbrev af1:=(fx,11)
abbrev af2:=(pd,5)
abbrev af3:=(ko,6)
abbrev af4:=(kc,8)
abbrev af5:=(jx,6)
abbrev af6:=(js,8)
abbrev af7:=(jb,7)
abbrev af8:=(im,9)
lemma g8:a3.all (fun x=>(Nat.land x c8==x)&&(x != 0)&&(x != c8))=AB:=by decide +kernel
lemma h8:a3.Nodup:=by decide +kernel
abbrev Yc:CY (ℕ×ℕ):=[]
abbrev Yd:CY (ℕ×ℕ):=[]
abbrev Ye:CY (ℕ×ℕ):=[]
abbrev Wn:CY (ℕ×ℕ):=[]
abbrev Wo:CY (ℕ×ℕ):=[]
abbrev Wp:=[(jm,7),(3272343552,5),(jz,6)]
abbrev Wq:CY (ℕ×ℕ):=[]
abbrev Wr:=[(ke,8),(lk,9),(lh,9),(jy,6),af5]
abbrev Ws:=[(fw,11)]
abbrev Wt:=[(rb,12)]
abbrev Wu:CY (ℕ×ℕ):=[]
abbrev Wv:=[(mv,5),(so,5)]
abbrev Ww:=[(so,5)]
abbrev Wx:CY (ℕ×ℕ):=[]
abbrev Wy:=[(o3,7),ae3,(vn,5)]
abbrev Wz:=di
abbrev Xa:=[(od,8)]
abbrev Xb:CY (ℕ×ℕ):=[]
abbrev Xc:=[(mh,7),(183040,5),(ab7,5),af2,(s6,5),(yp,5)]
abbrev Xd:=dh
abbrev Xe:=dh
abbrev Xf:=dg
abbrev Xg:=[(yg,7),(ac0,5)]
abbrev Xh:=dg
abbrev Xi:=[(gn,10)]
abbrev Xj:=dg
abbrev Xk:=[(ip,9)]
abbrev Xl:=[(mh,7)]
abbrev Xm:=[(io,6),(iw,6),(jt,6),ad8]
abbrev Hk:=[(tm,6)]
abbrev Hl:=[(oc,6),ae2]
abbrev Hm:=[af6,(ot,6),(kp,6),af3,ae5,(uh,7)]
abbrev Hn:=[(aa3,8),af8,ae5,af4,(ip,8)]
abbrev Ho:=[ae2]
abbrev Hp:=[af4,(ip,8),af8,(kk,7),ae5,(uh,7)]
abbrev Hq:=dm
abbrev Hr:=[(jl,9)]
abbrev Hs:=dm
abbrev Ht:=dm
abbrev Hu:=[(jt,7)]
abbrev Hv:=[(iq,7),(kk,8),af8,ae5]
abbrev Hw:=[(rl,5),(io,6)]
abbrev Hx:=[(pa,6)]
abbrev Hy:=[ad9,(rl,5),(xj,7),(sw,7)]
abbrev Hz:=[af4,ae1,(jb,6),(iw,6),(kk,7),(sw,7)]
abbrev Ia:=[af6,(jl,8),(jh,9),(gn,9),(rl,5)]
abbrev Ib:=[(mx,7),(vc,7),(mh,7),(iq,7),(yp,5)]
abbrev Ic:=[(jx,7),ad9,ae3]
abbrev Id:=[(nz,10),af6,(kk,8),(ip,8),(ui,5),(mm,6)]
abbrev Ie:=[(yl,5),ad9]
abbrev If:=[(o3,7),(io,7),(mm,7),(pa,7),(xd,8)]
abbrev Ig:=[(io,7)]
abbrev Ih:=[(jh,10),(jt,7),af4,(kl,8),(s6,5),ad8]
abbrev Ii:=[(jh,10)]
abbrev Ij:=[(jl,8),(ip,8),(jh,9),(gn,9),ae1,ad8]
abbrev Ik:=dg
abbrev Il:=[(vc,7),af7,(iw,7),(kk,8),af4,(ui,5)]
abbrev Im:=dj
abbrev In:CY (ℕ×ℕ):=[]
abbrev Io:=[(845,5),(ab9,5),(ac0,5)]
abbrev Ip:=[(kp,8)]
abbrev Iq:=dj
abbrev Ir:=[(kp,7),af7,ae1]
abbrev Is:=[(gn,10)]
abbrev It:=[(nz,10)]
abbrev Iu:=[(jl,8),af6,(ip,8),af4,(mm,6),(iw,6),(o3,6),(ot,6),ad8,ae1,(kk,7),ae5]
abbrev Iv:=[(mo,8),(46182346752,9),(jq,11),(vw,11),af1,af7]
abbrev Iw:=[(ku,5)]
abbrev Ix:=[(po,7),(pt,7),(pn,5),(58240,5),(wh,5),(45760,5)]
abbrev Iy:=[(ox,9),(183084,7),(iq,7),(149796,5)]
abbrev Iz:=[ad6,(lf,7),(jd,7),ae3,(845,5),(tp,6),ae7]
abbrev Ja:=[(og,10),ae8]
abbrev Jb:=[(ix,8)]
abbrev Jc:=[(tf,7),(md,7),(sr,5),(tg,5),(yl,5)]
abbrev Jd:=[(iv,9),(ll,9)]
abbrev Je:=[(7633633287,7),(io,7),(sr,5),ad9,(lz,5)]
abbrev Jf:=[(mt,9),(wo,10)]
abbrev Jg:=[(ma,7),(ko,7)]
abbrev Jh:=di
abbrev Ji:=di
abbrev Jj:=[(ma,7),(ko,7),(pn,5),(ac4,5),(yk,5)]
abbrev Jk:=[(ma,7),(ko,7),(pn,5)]
abbrev Jl:=[(jd,7),ae1,(vu,6),(my,6)]
abbrev Jm:=[(io,6)]
abbrev Jn:=[(ma,6),(iv,8)]
abbrev Jo:CY (ℕ×ℕ):=[]
abbrev Jp:CY (ℕ×ℕ):=[]
abbrev Jq:=[ae4]
abbrev Jr:=[ae4,ad7,(lf,6),(li,8),(s4,7)]
abbrev Js:=[af5,ae4,(ix,6),(xe,8)]
abbrev Jt:=[af5,ae4,ad7,(ix,6),(lf,6),(s4,7)]
abbrev Ju:=[(je,9)]
abbrev Jv:=[(iv,9)]
abbrev Jw:=[(s5,9)]
abbrev Jx:=[(s3,8),(va,8),(jl,8),(s7,5),(xn,5),(xl,5),(vb,5),ad9,(jt,6),ad8,(2405,5)]
abbrev Jy:=[ad6,(aa2,9),(uz,9),(ni,10),(wi,6),af5,ad7,(sy,7),(vz,7),(gx,10)]
abbrev Jz:=[ad6]
abbrev Ka:=[(ox,9)]
abbrev Kb:=[(gx,10)]
abbrev Kc:=[(rp,10)]
abbrev Kd:=[(11995710155,9)]
abbrev Ke:=[(iv,9),(vf,7),(jt,7),(yv,5),(rk,6),(iw,6)]
abbrev Kf:=[(gx,10)]
abbrev Kg:=[(kf,9)]
abbrev Kh:=[(pc,5),(jz,6),(lr,6)]
abbrev Ki:=[(lf,7),(kf,8),ae3,(51118272,5),(yv,5)]
abbrev Kj:=[(lf,7),(kf,8),(kq,5),(153354249,5),ae3]
abbrev Kk:CY (ℕ×ℕ):=[]
abbrev Kl:=[(li,8),(vn,5),(io,6),(wg,5)]
abbrev Km:=[(ox,8),ad8]
abbrev Kn:=[(ye,10),(iw,7),(kg,9),(og,9),ad8]
abbrev Ko:=[(tz,11)]
abbrev Kp:=[(jl,8),(va,8),(nd,8),(ve,8),(je,9),af3,(po,6),(lu,6),(ma,6),(wi,6),af5,ae4,ad7,(ab1,6),(ix,6),(sy,7),(tb,5)]
abbrev Kq:=[(ou,9),(kh,9),(js,9),(gc,12)]
abbrev Kr:=[(mi,7),(lu,7),(my,7)]
abbrev Ks:=[(lu,8)]
abbrev Kt:=[(mi,7),(lu,7),(698613760,5),(su,5),(ad0,5),(2405,5),af2,ae1,(aa8,7)]
abbrev Ku:=[(jw,9),(jm,7),(jx,7),(jo,8),(lk,7)]
abbrev Kv:=[(kx,9),ae0]
abbrev Kw:=[(md,6),(mo,6),ae4,(ot,6),(my,7)]
abbrev Kx:=[(md,6),(mo,6),(ix,6),ae4,(ot,6),(44722028585,7),(wz,7),(mg,7)]
abbrev Ky:=[(je,9),(jk,9),ad9,(s7,5),(vb,5),(tq,5),ad7,(wz,7),(la,8)]
abbrev Kz:=[(ke,8)]
abbrev La:=[(ou,9)]
abbrev Lb:=[(xz,8)]
abbrev Lc:=[(lk,9)]
abbrev Ld:=dl
abbrev Le:=[(ke,8)]
abbrev Lf:=[(lh,8),(lr,6),(ku,5),(rm,5),(rl,5),(lk,7)]
abbrev Lg:=[ae0]
abbrev Lh:=[(aa7,9),ae0]
abbrev Li:=[(mt,9),ae6]
abbrev Lj:=[(je,9),(jk,9),ad7,(lf,6),ae4,(la,8),(li,8)]
abbrev Lk:=[(ku,5),(jy,7),(te,7),ae6]
abbrev Ll:=[ae6]
abbrev Lm:=dl
abbrev Ln:=[(ou,9)]
abbrev Lo:=[(te,7),(kq,5),(vl,5),(rm,5),(sj,5),(lr,6)]
abbrev Lp:=[ae6]
abbrev Lq:=[(lh,8),(mb,8),(ot,6),(md,6),(mo,6),(jz,6),(jm,7)]
abbrev Lr:=[(lh,8),(mb,8),(ot,6),af5,(md,6),(jm,6),(mo,6),(jz,6),(lk,7)]
abbrev Ls:=[ae0]
abbrev Lt:=[(s5,9),(jl,9),ae9,af0,(iw,7),(2405,5),(tq,5),(lz,5),(rk,7),(lu,8)]
abbrev Lu:=dk
abbrev Lv:=dh
abbrev Lw:=[ae9,(gx,10),af0,(jq,11),af1,(lu,7),(jk,9),(rm,5),(s7,5),(vb,5),ad9,(la,7),(my,7),ad8]
abbrev Lx:=[(vt,9),(yq,9),ad5,(og,10),(nz,10),(vc,7),(iq,7),(aa3,8),(149796,5),(9439524,5),(1573254,5)]
abbrev Ly:=[(ny,12)]
abbrev Lz:=[(ul,8)]
abbrev Ma:=dk
abbrev Mb:=dk
abbrev Mc:=[(ul,8)]
abbrev Md:=dj
abbrev Me:=dn
abbrev Mf:=[(ku,5),af2,(lj,7),(ly,7)]
abbrev Mg:=[(46182349504,10),(km,10),ae9,(gx,10),af0,(jq,11),af1,(mi,7),(lu,7),(s7,5),(xn,5),(vb,5),(tq,5),(rl,5),ad9,ad7,(wi,6),(lr,6),(ub,9)]
abbrev Mh:=[(10918464,8),(ke,8),(lr,7),(pt,7),(oj,7)]
abbrev Mi:=dn
abbrev Mj:=[af7,(ly,8),(uk,5),(ri,5),(nq,6)]
abbrev Mk:=[(od,8)]
abbrev Ml:=[af7,(ly,8),(uk,5),(183040,5),af2,(s6,5),(ri,5),(yp,5),(nq,6),(kp,6)]
abbrev Mm:=[(ms,9)]
abbrev Mn:=[(ma,7),(o3,7),(rf,8),(li,8),(lz,5),ad9,(rg,5)]
abbrev Mo:=[(ra,10),(uj,7),(pv,7),(23622411670,8),(ly,8)]
abbrev Mp:=[(sx,8),(kk,8),(uk,5),(ri,5)]
abbrev Mq:=[(vt,9)]
abbrev Mr:=[(nj,10)]
abbrev Ms:=[(yq,9),(fy,10),(49392315310,10),(xp,10),(gn,10),(ol,11),(wk,11),(iw,7),(pv,7),(vc,7),(mx,7),(kk,8),(yp,5),(ui,5),(1820,5),(nq,6)]
abbrev Mt:=[(jw,9),(nr,7),(kl,8),(51118272,5)]
abbrev Mu:=[(jm,7)]
abbrev Mv:=[(mj,8),(nd,9),(16357847055,10),(ms,8),(vm,5),(rq,7)]
abbrev Mw:=[ae3,(tq,5)]
abbrev Mx:=[ad6]
abbrev My:=[(vf,7),(ve,8),(tp,6),ae7,(oy,6),(ox,8)]
abbrev Mz:=di
abbrev Na:=[(vf,7),(ve,8),(pn,5),(ob,5),ae3,(tp,6),ae7,(oy,6)]
abbrev Nb:=[(lf,7)]
abbrev Nc:=[(ix,8),(oz,9),ae8,(yh,8),(po,6),(vl,5)]
abbrev Nd:=[(ix,8),(ia,9),ae8,(vf,7),(vm,5)]
abbrev Nf:=[(mj,8),(mt,9),(ip,9),(jd,7),(mv,5)]
abbrev Ng:=[(ia,9),(mt,9),(rp,10),ae8,(yh,8),(ms,8),(yk,5),(ac4,5),(vm,5),(mv,5),(vl,5),ae3,(tp,6),(oy,6)]
abbrev Nh:=[(yg,7),(vn,5),ae7]
abbrev Ni:=[(ix,8),(yj,9),(187433675,9),(mv,5),(ts,5)]
abbrev Nj:=[(ul,8),(od,8),(lr,7),(yr,5),(11182080,5),(3727360,5)]
abbrev Nk:=[(gz,11)]
abbrev Nl:CY (ℕ×ℕ):=[]
abbrev Nm:=[(uv,8),(sl,8)]
abbrev Nn:=[(kf,9),ae6,ad6,(lq,10),ad5,(jz,7),(pt,7),(wh,5),(aa6,5),(aa0,10)]
abbrev No:=[(kf,9),ad6,(lq,10),ad5,(od,8),(wf,8)]
abbrev Np:=[(kf,9),ae6,ad6,(lq,10),ad5,(jz,7),(pt,7),(10915840,5),(pc,5),(688033792,5),(wh,5),(45760,5),(11182080,5),(aa6,5),(pn,5),(58240,5),(pk,8)]
abbrev Nq:=[(kx,9),(re,9),(ll,9),(iv,9),(jh,10),(7635468288,7),(pa,7),(mg,8),(lz,5)]
abbrev Nr:=[(ty,8),(xx,8),(yc,5),(ue,6),ae2]
abbrev Ns:=[(oc,7),(ab5,6),(uv,7),(4981971,7)]
abbrev Nt:=[(mz,7),ae2,(oc,6),(uj,6)]
abbrev Nu:=[(jc,9),(lw,10),(kn,10),(pf,10),(ra,10),(sk,9)]
abbrev Nv:=[(22900901205,9)]
abbrev Nw:=[(kx,9)]
abbrev Nx:=dl
abbrev Ny:=[(23628088726,9),(it,9),(xv,10),(lw,10),(55629843648,10),(ud,6)]
abbrev Nz:=[(ix,8)]
abbrev Oa:=[(mz,8),(jc,9),(25081937943,9),(it,9),(s5,9)]
abbrev Ob:=[(sl,8),(mr,6),(ud,6)]
abbrev Oc:=[ae9]
abbrev Od:=[(jc,9),(it,9),(kn,10),(pg,10),(wl,11)]
abbrev Oe:=[(it,9),(uu,10),(mz,7),(53448278065,8),(ty,8),(nx,8),(ta,5),(wd,6),(uf,5),(s9,5),(we,5)]
abbrev Of:=[(tm,6),(oy,6),(nf,6),(mg,8),(ph,7)]
abbrev Og:=[(my,7)]
abbrev Oh:CY (ℕ×ℕ):=[]
abbrev Oi:=[(tm,6),(my,6),(oy,6),(vu,6),(nf,6),(ph,7),(aa8,7),(tk,4)]
abbrev Oj:=[(ir,10),(km,10)]
abbrev Ok:=[(jw,9),(re,9)]
abbrev Ol:=[(iv,9)]
abbrev Om:=[(iw,7),(iq,7),(iv,8),(ob,5),(lu,6),(io,6)]
abbrev On:=[(jw,8),(nr,6),(ph,7),ae5]
abbrev Oo:=[(km,10),(wf,8),(ir,9),af8,(nr,6),af3,(ph,7)]
abbrev Op:=[(rj,9)]
abbrev Oq:=[(aa0,10)]
abbrev Os:=[(jw,8),(ir,9),(ug,9),af8,(md,6),(nr,6),af3,(ph,7),(mi,6)]
abbrev Ot:=[(km,10)]
abbrev Ou:=[(km,10)]
abbrev Ov:=[af7,(mh,7),af2,(s6,5),(ri,5),(kp,7)]
abbrev Ow:=[af7,(mh,7),af2,(s6,5),(ab7,5),(ri,5),af3,(jt,6),(uh,7),(mm,6)]
abbrev Ox:=[(im,10)]
abbrev Oy:=[(ir,10)]
abbrev Oz:=[(pk,8),af6,(ug,9),(md,6),(mo,6),(nr,6),(mi,6),(kp,6),af3,(mm,6),(jb,6),(mh,6),(jt,6)]
abbrev Pa:=[(jc,9)]
abbrev Pb:=[(xt,10)]
abbrev Pc:=[(jp,10)]
abbrev Pd:=[ae9,(nz,10)]
abbrev Pe:=[(nd,9)]
abbrev Pf:=[(jd,8)]
abbrev Pg:=[(jd,7),(sn,9),(jp,9),(ab9,5),(tp,6),(oy,6),(vu,6),(tk,4)]
abbrev Ph:=[(mz,7),(ty,8),(jc,8),(kn,9),(lw,9),(pg,9),(21474837780,5),(we,5),(ta,5),(s9,5),(yc,5),(uf,5),(uj,6),(pv,6),(wd,6),(ud,6),(oc,6),ae2,(ab5,6),(mr,6),(ue,6),(it,8),(tx,11),(58902187446,11),(18253612113,5),(nn,11),(xt,10),(L0,11)]
abbrev Pi:=[(mq,9)]
abbrev Pj:=[(mq,9)]
abbrev Pk:=[(pf,10)]
abbrev Pl:=[(tb,5)]
abbrev Pm:=[(jz,7),(lm,6),(ab4,7)]
abbrev Pn:=[(s8,9),(ow,6),(kf,9),(29444126400,9)]
abbrev Po:=[(xy,10),(23991510422,10),(xr,10),(494262109,11),(xq,11),(tx,11),(ab4,7),(kn,9),(rn,7),(ya,10),(lm,6)]
abbrev Pp:=[(jc,9),(it,9),(kn,10),(ny,12),(wl,11),(ab2,9)]
abbrev Pq:=[(rq,8),(sx,8),(s3,8),(xe,8)]
abbrev Pr:=[(re,9),(ll,9),(15036113806,10),(11998638784,10),(jh,10),(oo,11)]
abbrev Ps:=[(ke,8),(2929344,8),ad6,(oj,8)]
abbrev Pt:=[(uy,11)]
abbrev Pu:=[(ab6,11)]
abbrev Pv:=[(gz,11)]
abbrev Pw:=[ad6,ae6,(lq,10),ad5,(jz,7),(pt,7),(10652160,5),(kq,5),(167813760,5),(yr,5),(oj,7)]
abbrev Px:=[(gy,12)]
abbrev Py:=[(ny,12)]
abbrev Pz:=[(ra,10)]
abbrev Qa:=[(rj,9),(np,9),af0,(54774414579,11),(jq,11),(vw,11),af1,(xx,8),(sk,9),(ab2,9),(lk,7)]
abbrev Qb:=[(s5,9),(sk,10),(sn,10),af0,af1,(31625172829,11),(28998219483,11),(xo,11)]
abbrev Qc:=[(rd,10),(fy,10)]
abbrev Qd:=[(im,10),(fy,10)]
abbrev Qe:=[(ia,9),(np,9)]
abbrev Qf:=[(wo,10)]
abbrev Qg:=[(fy,10)]
abbrev Qh:=[ad5]
abbrev Qi:=dn
abbrev Qj:=[ad5]
abbrev Qk:=[(lj,8)]
abbrev Ql:=[(nq,7)]
abbrev Qm:=[(jb,6),af2,(ku,5),(lj,7),(ly,7)]
abbrev Qn:CY (ℕ×ℕ):=[]
abbrev Qo:=[(ly,8)]
abbrev Qp:=[(jb,6),(jy,6),(nq,6),(kp,6),(tb,5)]
abbrev Qq:=[(lh,8),af6,(rd,9),(fy,9),af8,(ia,8)]
abbrev Qr:=[(lh,8),af6,(rd,9),(fy,9),af8,(lr,6),af5,(ma,6),(kp,6),af3,(mm,6),(mh,6),(jt,6),(lj,7),ae5,(ly,7),(tb,5)]
abbrev Qs:=[(lm,7)]
abbrev Qt:=[(jd,7)]
abbrev Qu:=[(352408917,8),(ab8,8),(620910949,8)]
abbrev Qv:=[(wj,7),(oc,7)]
abbrev Qw:=[(pf,9),(ig,9)]
abbrev Qx:=[(aa2,9),(tn,9)]
abbrev Qy:=[(ig,9)]
abbrev Qz:=[(jd,7)]
abbrev Ra:=[(my,7),(lm,7)]
abbrev Rb:=[(tn,9)]
abbrev Rc:=[(lm,6),(wj,6),ae1,(L5,7),ae2,(oc,6),ad7,(po,6)]
abbrev Rd:=[ad5,(ny,12)]
abbrev Re:=[ae6,(gy,12)]
abbrev Rf:=[(aa7,9)]
abbrev Rg:=[ad5,(nz,10)]
abbrev Rh:=[ad6,ae8,(kf,9)]
abbrev Ri:=[(L0,11)]
abbrev Rj:=[ae9]
abbrev Rk:=[(sn,10)]
abbrev Rl:=[(ld,10)]
abbrev Rm:=[(pv,6),(pc,5),(nf,6),(nx,7),(s6,5),(la,7),(mg,8),(pk,8),(jo,8),(mh,6),(tk,4),ae8]
abbrev Rn:=dh
abbrev Ro:=[ad8,(pv,6),(ab1,6),(jz,6),(ad2,5),ae2,(oc,6),ae1,ae7,(my,6),(uz,9),(la,7),(lm,6),ad7,(wi,6),(lr,6),(11714604,5),(wg,5),(pk,8),(va,8),(nd,8),(po,6),(mh,6),(tk,4),(jp,9),(wj,6),(gv,11)]
abbrev Rp:=[ae5,(vq,9),(vu,6),(uz,9),(la,7),(vz,7),(lj,7),(wi,6),ae0,(ub,9)]
abbrev Rq:=[ae0,af0]
abbrev Rr:=[ae0,(gj,11),(33806219231,12),(jc,8),(it,8),(385877463,8),af4,(pk,8),(ip,8),(va,8),(lh,8),(mb,8),(ve,8),(kn,9),(lw,9),(29444124699,9),(fy,9),(ub,9),(jp,9),(je,9),(gv,11),(oc,6),(20406075411,6),ae2,(wj,6),(rk,6),(io,6),(wi,6),(gc,12),af1,(tx,11),(28353601562,7),(rq,7),(rn,7),(pg,9),(L5,7),(pa,6),(11714604,5),(wg,5),(lm,6),(s2,5),(gh,13),(nl,12)]
set_option maxRecDepth 100000 in
lemma b8:(((((((((((X (Y 0x38d5494c8507) od od ed ex)&&(X (Y 0x4cf5cf48e44d54d50c7496086c7) ke od ec ed))&&((X (Y 0x75c65889745034c8c44c17814807c0) lk mq ec eo)&&(X (Y 0x6086c2240) jd jd dq dx)))&&((X (Y 0x71b289103) mz jd dy dq)&&(X (Y 0x69270c34a4c86463c45426c0) jz mz dw dy)))&&((X (Y 0x7db81989850d58c48a4c83c8547) xu jz dt dw)&&(X (Y 0x86055440a3c8347) ow xu dt dt)))&&(((((X (Y 0x89e59240c) jm ow dt dt)&&(X (Y 0x8d87d25c56454c1) sj ik dt dp))&&((X (Y 0x7dd797613) 3272343552 sj eb dt)&&(X (Y 0x75c2ca144) wd iq a3 a3)))&&((X (Y 0x716694653) pv wd a3 a3)&&(X (Y 0x4cf58d50c2872472061010c1080) ab1 pv a3 a3)))&&((X (Y 0x4893495473074c63c66436016c0) jz ab1 a3 a3)&&(fe.all (fun a=>dt.contains a)))))&&(((((fe.all (fun a=>eb.contains a))&&(X (Y 0x85e89e55259230a3473c66046416c0) jc mb eg fe))&&((X (Y 0x58a4874c68847817c0) jc jc ek eg)&&(X (Y 0x81e716653692206080) it jc ek ek)))&&((X (Y 0x8e286075c6da44a3c83475c45424c1) lh it ec ek)&&(X (Y 0x86044b3c83475c55424c1) jy iw a3 a3)))&&((X (Y 0x58a5074874c62068847c2781) mr pv a3 a3)&&(X (Y 0x8e285e7566536d244a3473c6) jx mr a3 a3))))&&(((((X (Y um) fw fw ep ec)&&(X (Y 0x8de6176d569465375244c) rb rb ec ep))&&((X (Y 0x8de605641740) sr ik dp dp)&&(X (Y 0x7db8597980c1) mv sr dq dp)))&&((ea.all (fun a=>dq.contains a))&&(X (Y 0x8a171b103) xz ix ei ea)))&&((X (Y 0x8e275c5c44c1480) mo xz ef ei)&&(X (Y 0x7db8597984cf54d48c0c1) tf lf dp dq))))&&((((((((X (Y 0x8e181e755653692143080) io tf dp dp)&&(X (Y 0x8e175b143) o3 io dp dp))&&((X (Y 0x78f7cd6036416c0) lv sr dp dp)&&(X (Y 0x5523093c66036c0) kq ts dw dv)))&&((X (Y 0x5cf30b4896c9606) su kq dr dw)&&(X (Y 0x5d354d50b389487206) vs su dt dr)))&&((X (Y 0x8087c75024c1) vn vs dx dt)&&(er.all (fun a=>dp.contains a))))&&(((((er.all (fun a=>dx.contains a))&&(X (Y 0x7d56d565380f78f68d48d38c8c34425c1) 46182346752 ms ef er))&&((X (Y 0x55275160f6cc) ke ke eh ec)&&(X (Y 0x75a65844e34c5495c8487) mj ke es eh)))&&((X (Y 0x64f4cf68e50e6cd54d247) od mj ev es)&&(X (Y 0x75b2c95c3502480) mi jd dr dq)))&&((X (Y 0x65768b48b7cb6088c8747507806) jt mi dp dr)&&(X (Y 0x8d77d481374b648687) mh jt ds dp))))&&(((((X (Y 0x5d355234b3093c6) pc su dp dr)&&(X (Y 0x38d44c48b5494c8) 183040 pc ds dp))&&((X (Y 0x65374d38b507687) vy vs dp dt)&&(X (Y 0x6cb749648687) ab7 vy ds dp)))&&((X (Y 0x48b50b5492065c6) pd su ds dr)&&(X (Y 0x54e3494c8) s6 vs ds dt)))&&((X (Y 0x8d77d481374b648687) yp rg ds dp)&&(ds.all (fun a=>a==ft||ev.contains a)))))&&((((([ft,fl].all (fun r=>(ft::[fl]).contains r))&&(ds.all (fun a=>a==fl||es.contains a)))&&(([fl].all (fun r=>(fl::[]).contains r))&&(X (Y 0x6576d154d68b389507) gz gz dv ds)))&&((X (Y rt) lq gz dt dv)&&(X (Y 0x54a7096484c86875078448837c2801) kc it ed ek)))&&((X (Y 0x7d578f48d8c35c1440) jy tf dt dp)&&(X (Y 0x86055444b3c8347) jb jy dt dt)))))&&((((((((X (Y 0x8e12c95c35024c1) yg jb dx dt)&&(X (Y 0x58d2874c4502382) ad1 vs dx dt))&&((X (Y 0x6d6694289103) ac0 ad1 dx dx)&&(ea.all (fun a=>dx.contains a))))&&((X (Y yn) kc ip ea ea)&&(X (Y 0x6c95496484c86875078437c2801) kc ip ew ea)))&&((X (Y zq) ip it ee ek)&&(X (Y 0x75550b6894c56431c2) aa3 aa1 dv ds)))&&(((((X (Y ru) io iw a3 a3)&&(X (Y ru) jt iq a3 a3))&&((X (Y ti) js jl a3 a3)&&(X (Y 0x8606da5c55424c1) ot io a3 a3)))&&((X (Y 0x8a181e595512289206) kp mr a3 a3)&&(X (Y 0x6cb7496486878457c2801) ko iq a3 a3)))&&((X (Y zr) lf jy a3 a3)&&(X (Y 0x3093473c66036416c0) oy lf a3 a3))))&&(((((X (Y 0x75b2c95c34c1480) tm oy a3 a3)&&(X (Y rv) ph oj a3 a3))&&((X (Y rr) kl ph a3 a3)&&(X (Y 0x4cf54d48c2470c1) nf ab1 a3 a3)))&&((X (Y 0x5955d3709747606103141) mf nf a3 a3)&&(X (Y 0x74b70a606) oc mf a3 a3)))&&((X (Y 0x71b75a65850b54a5895c84874c68058447c0) uh uw a3 a3)&&(X (Y 0x8e17556946532c9143) kc jl a3 a3))))&&(((((X (Y zo) ip jl a3 a3)&&(ex.all (fun a=>dv.contains a)))&&((X (Y 0x79989348a70a6065c48c17402c0) 52626197617 nx a3 a3)&&(X (Y 0x8e15905cf48c6cb70a606143) rn 52626197617 a3 a3)))&&((X (Y 0x8a18e181e5505cf50c6cb709608103143080) kk rn a3 a3)&&(dq.all (fun a=>a==4032||ex.contains a))))&&(([63,4032,fo,fl,fh].all (fun r=>(4032::[63,fo,fl,fh]).contains r))&&(dq.all (fun a=>a==fl||ee.contains a))))))&&(((((((([63,fo,fl,fh].all (fun r=>(fl::[63,fo,fh]).contains r))&&(dq.all (fun a=>a==fh||ew.contains a)))&&(([63,fo,fh].all (fun r=>(fh::[63,fo]).contains r))&&(dq.all (fun a=>a==63||ea.contains a))))&&(([63,fo].all (fun r=>(63::[fo]).contains r))&&(dq.all (fun a=>a==fo||ed.contains a))))&&(([fo].all (fun r=>(fo::[]).contains r))&&(X (Y 0x8e175b2c95c35024c1) js ip ef ea)))&&(((((X (Y zo) jl ip el ea)&&(X (Y 0x8576cb7496486878c35027c24c1801) js ip ej ea))&&((X (Y 0x8e281e7566922ca2065c46414c1500) js jc eh eg)&&(X (Y 0x6956136d21810c12012400801c0) nf jd dv dx)))&&((X (Y 0x7556536922c9206143080) iq nf dv dv)&&(X (Y 0x8d77977547cb54b247846805605203643682) kk uc dv dp)))&&((ey.all (fun a=>dv.contains a))&&(X (Y 0x7dd8d9141) ik ik dr dp))))&&(((((X (Y 0x7dd8d94c55c1) rl ik dr dp)&&(X (Y 0x54b4c85078458c37c2801) pa iw a3 a3))&&((X (Y 0x5d35122c7206141080) mx nf a3 a3)&&(X (Y ti) jb iw a3 a3)))&&((dr.all (fun a=>a==4032||ey.contains a))&&([63,4032,fo,fl,fh,fj].all (fun r=>(4032::[63,fo,fl,fh,fj]).contains r))))&&((dr.all (fun a=>a==fl||eh.contains a))&&([63,fo,fl,fh,fj].all (fun r=>(fl::[63,fo,fh,fj]).contains r)))))&&(((((dr.all (fun a=>a==fh||ej.contains a))&&([63,fo,fh,fj].all (fun r=>(fh::[63,fo,fj]).contains r)))&&((dr.all (fun a=>a==63||el.contains a))&&([63,fo,fj].all (fun r=>(63::[fo,fj]).contains r))))&&((dr.all (fun a=>a==fo||ef.contains a))&&([fo,fj].all (fun r=>(fo::[fj]).contains r))))&&((X (Y 0x6176956d41852032422c0) mx jd ds dq)&&(X (Y 0x6956135097494872035c32c2181) vc mi ds dr)))))=AB:=by decide +kernel
set_option maxRecDepth 100000 in
lemma a8:(((((((((((X (Y ru) iq jt ds dp)&&(X (Y 0x7d588f78f58d48d40c) jm ow dp dt))&&((X (Y 0x8de6d565375244c) jx jm dp dp)&&(X (Y 0x5515cf50d6cb7496488458c37c2801) kk li ds dp)))&&((X (Y 0x7db8597980c1) tg so dp dq)&&(X (Y 0x8e181e143080) lz tg dp dp)))&&((X (Y 0x8458c37c2801) ui lz ds dp)&&(X (Y ti) mm io a3 a3)))&&(((((X (Y ti) mm io dp dp)&&(X (Y 0x8e1755694653143) pa io dp dp))&&((X (Y 0x8e1755653143) yl ik dp dp)&&(X (Y 0x81364f44b74b3496893875c58c55427c2841) lj rf dq dp)))&&((X (Y 0x8d77d585375164f6cd247) kl lj dp dq)&&(X (Y 0x5d35122c7206) s6 su dp dr)))&&((X (Y 0x8196d48535c37428c1) jh jh dz dp)&&(X (Y 0x8196d48535c37428c1) jh jh dx dr))))&&(((((X (Y 0x8177cb4c8) jb jb ds dt)&&(X (Y ru) iw io ds dp))&&((ez.all (fun a=>ds.contains a))&&(X (Y 0x7d46d465354d3898088483c86878c32c25c1) ua ms ef er)))&&((X (Y 0x6086c76437426802c0) ab9 vy dq dp)&&(X (Y 0x6897c96088486c78064c3542500) kp jd fd ea)))&&((X (Y 0x8a1595289) kp xu dt dt)&&(dt.all (fun a=>a==fp||fd.contains a)))))&&((((([fp,fm,fj,fk].all (fun r=>(fp::[fm,fj,fk]).contains r))&&(dt.all (fun a=>a==fk||ef.contains a)))&&(([fm,fj,fk].all (fun r=>(fk::[fm,fj]).contains r))&&(dt.all (fun a=>a==fm||ez.contains a))))&&(([fm,fj].all (fun r=>(fm::[fj]).contains r))&&(dt.all (fun a=>a==fj||ed.contains a))))&&(([fj].all (fun r=>(fj::[]).contains r))&&(X (Y 0x75550b6894c56431c2) nz nz dv ds))))&&((((((((X (Y 0x6cb6486878458c37c2801) o3 iw a3 a3)&&(a3.all (fun a=>a==4032||dv.contains a)))&&(([63,4032,fo,fh,fp,fm,fj,fk].all (fun r=>(4032::[63,fo,fh,fp,fm,fj,fk]).contains r))&&(a3.all (fun a=>a==fo||dt.contains a))))&&(([63,fo,fh,fp,fm,fj,fk].all (fun r=>(fo::[63,fh,fp,fm,fj,fk]).contains r))&&(a3.all (fun a=>a==63||dx.contains a))))&&(([63,fh,fp,fm,fj,fk].all (fun r=>(63::[fh,fp,fm,fj,fk]).contains r))&&(a3.all (fun a=>a==fh||dz.contains a))))&&((((([fh,fp,fm,fj,fk].all (fun r=>(fh::[fp,fm,fj,fk]).contains r))&&(a3.all (fun a=>a==fp||dp.contains a)))&&((a3.all (fun a=>a==fm||ds.contains a))&&([fm,fj,fk].all (fun r=>(fm::[fj,fk]).contains r))))&&((a3.all (fun a=>a==fk||dr.contains a))&&([fj,fk].all (fun r=>(fk::[fj]).contains r))))&&((a3.all (fun a=>a==fj||dq.contains a))&&(ef.all (fun a=>dt.contains a)))))&&(((((X (Y 0x6577557d18453c18c1) ku ik dr dp)&&(X (Y 0x8e15515cf) ku ku dq dr))&&((ew.all (fun a=>dq.contains a))&&(X (Y 0x8e181e5515cf48e50c6cb749608) ou kh ej ew)))&&((X (Y 0x8e15515cf50e2c9) kh kh ej ew)&&(X (Y 0x3c3382300) po jd dq dq)))&&((X (Y 0x5cf50d48c6cb749648687606) pt mi dq dr)&&(X (Y 0x75b5515cf48c) 562434048 kq dt dw))))&&(((((X (Y 0x71268c5c4442740) we 562434048 dy dt)&&(X (Y 0x71b6583c4382340) pn we dq dy))&&((X (Y 0x6da71564f48a608307) ab3 kq dp dw)&&(X (Y 0x64f68e70d287247) 58240 ab3 dq dp)))&&((X (Y 0x69458e30a6083c46c2) wh ad1 dq dx)&&(X (Y 0x5cf54d48c2472c7) 45760 su dq dr)))&&((X (Y 0x69254e6cc3494c8646) kf lc dw dq)&&(X (Y 0x5523093473c66036416c0) vq kf dv dw)))))&&((((((((X (Y 0x6d565369238c206080) ox vq dv dv)&&(X (Y 0x8cf74e7c94472c7205645803682) 183084 jt dv dp))&&((X (Y 0x55148e2c9206143080) 149796 ts dv dv)&&(X (Y 0x75a6585c84874c6) ob sj dv dt)))&&((X (Y 0x68d3c86c7183601) lv ob dq dv)&&(X (Y 0x75b2c9143) tp iq a3 a3)))&&((X (Y 0x38c206080) 58254 ab1 a3 a3)&&(X (Y ut) ij ij dv dq)))&&(((((X (Y 0x7836438416017c06c0) ix ix em ea)&&(X (Y 0x85e5526036416c0) md tf dp dp))&&((dp.all (fun a=>a==fl||em.contains a))&&(X (Y 0x7998536d25c38c1740) jw kx dz dp)))&&((X (Y uq) iv jw dz dz)&&(X (Y 0x4cf48d54c6437836018416c07c0) mt kx dq dp)))&&((X (Y 0x7db80f68d783302601) ll mt dz dq)&&(X (Y 0x8de605682641740) 7633633287 io dp dp))))&&(((((X (Y 0x8e175b143) ll iv dp dp)&&(X (Y 0x80f68c3420c18417816016416c07c0) mt ll du dp))&&((X (Y 0x38d74b6c96486878c58437c2801) wo og du dv)&&(X (Y 0x81e6d565369238c) ma jm dp dp)))&&((X (Y 0x8e175b2c9) ko jt dp dp)&&(ff.all (fun a=>dp.contains a))))&&((X (Y 0x65769244d38c6c9549608747) mj ke et ec)&&(X (Y 0x38d6c9648687) mj mj fc es))))&&(((((X (Y 0x6d565369238c) pn pc dp dp)&&(X (Y 0x70d38a687) ac4 ab3 du dp))&&((X (Y 0x7da2c98487476c7) yk vy du dp)&&(em.all (fun a=>dp.contains a))))&&((em.all (fun a=>du.contains a))&&([4032,ft,fl,fh].all (fun r=>(fl::[4032,ft,fh]).contains r))))&&((dp.all (fun a=>a==4032||fc.contains a))&&([4032,ft,fh].all (fun r=>(4032::[ft,fh]).contains r))))))&&((((((((dp.all (fun a=>a==ft||et.contains a))&&([ft,fh].all (fun r=>(ft::[fh]).contains r)))&&((dp.all (fun a=>a==fh||ff.contains a))&&([fh].all (fun r=>(fh::[]).contains r))))&&((X (Y 0x81864f84f4cf48e6cd7cd54d68c247206) kf ia dq dp)&&(X (Y rv) jo kf dw dq)))&&((X (Y 0x75a65844e34c5495c84874c6) lc jo dw dw)&&(X (Y 0x5d32c7141) vu nf a3 a3)))&&(((((X (Y 0x5d36c9747606141) my nf a3 a3)&&(X (Y 0x5516081435c33c37425023826c22c0480300240) aa2 ig dw dq))&&((X (Y 0x8a08608de6176957155946d465375230b4093c8347) s8 im a3 a3)&&(X (Y 0x75c65845034c58b5494874c68858437817c0) uz s8 a3 a3)))&&((X (Y 0x8e075a44e) ma jx a3 a3)&&(X (Y 0x75b5905cf48c143) lm mf a3 a3)))&&((X (Y 0x75c450144) oa lm a3 a3)&&(X (Y 0x75a6585495c84874c68058437817c0) mg oz dp eb))))&&(((((X (Y 0x8d77d27525514c58456416013c10c13406c0) li mg dx dp)&&(X (Y 0x8e175b143) ix kv a3 a3))&&((X (Y 0x7998d35511435c33c38417404803006c0) xe mg dz dp)&&([63,fh].all (fun r=>(fh::[63]).contains r))))&&(([63].all (fun r=>(63::[]).contains r))&&([fm].all (fun r=>(fm::[]).contains r))))&&((X (Y 0x44d2c7141) wi ab1 a3 a3)&&(X (Y yo) vz oj a3 a3))))&&(((((X (Y 0x7dd8d981844d38c2c7206141080) sy vz a3 a3)&&(ej.all (fun a=>dz.contains a)))&&((X (Y 0x8d868b8065c56451c24c14807c0) rj iv dt dp)&&(X (Y yo) s5 rj dx dt)))&&((el.all (fun a=>dx.contains a))&&(X (Y 0x8d77527d259170d8454c53c40c16016416c0) nx li du dp)))&&((X (Y 0x8d969681374b70b5c8184144604482781) s3 nx dr du)&&(X (Y 0x8e281e7566536922ca206144080) jc jl a3 a3)))))=AB:=by decide +kernel
set_option maxRecDepth 100000 in
lemma b6:(((((((((((X (Y 0x89e85e59255230a3473c66046416c0) mb jc a3 a3)&&(X (Y um) lh mb a3 a3))&&((X (Y ym) pk lh a3 a3)&&(X (Y zt) va pk a3 a3)))&&((X (Y 0x6457856018c17407c0) s7 ik dr dp)&&(X (Y 0x7cb6457851818c1740) xn ik dr dp)))&&((X (Y 0x8197857427c26018c1) xl lz dr dp)&&(X (Y 0x8e275c) s9 xl dy dr)))&&(((((X (Y 0x75c6588857817c0) vb s9 dr dy)&&(X (Y 0x2c95c3502480) ad0 845 dr dq))&&((X (Y 0x5c5502480) 2405 ad0 dr dr)&&([63,fh].all (fun r=>(63::[fh]).contains r))))&&((ec.all (fun a=>dw.contains a))&&(ec.all (fun a=>dr.contains a))))&&((dw.all (fun a=>a==fk||ec.contains a))&&([4032,fl,fh,fk].all (fun r=>(fk::[4032,fl,fh]).contains r)))))&&(((((X (Y 0x38d6c96486878437c2801) ox ia ds dp)&&(X (Y zo) rp gx dq dr))&&((X (Y 0x85e3093473c66036416c0) 11995710155 mt eb dq)&&(X (Y 0x8087c78c6605682641740) vf io dp dp)))&&((X (Y 0x7c7786) yv sr dp dp)&&(X (Y 0x7dd8d97982c74c55c1480) rk tm a3 a3)))&&((ee.all (fun a=>dq.contains a))&&(X (Y zr) lf jy du dt))))&&(((((X (Y 0x6176d565375244c) lr jz a3 a3)&&(X (Y rv) kf jo du dp))&&((X (Y 0x60f643340) lv so du dq)&&(X (Y 0x4c1480) 51118272 yv dp dp)))&&((X (Y 0x55260f6cc) kq kq du dw)&&(X (Y 0x5526033c36c0300) 153354249 kq du dw)))&&((du.all (fun a=>a==fp||em.contains a))&&([fp,fj].all (fun r=>(fp::[fj]).contains r)))))&&((((((((du.all (fun a=>a==fj||ee.contains a))&&(X (Y 0x54e3494896893c84c86431838036c21c23026018417c0) ye ld dx du))&&((X (Y 0x6877c27422c26412018018c1141) iw io dx dp)&&(X (Y 0x7d580f8c34425023421414c1) ad2 s2 a3 a3)))&&((X (Y yn) wg ad2 a3 a3)&&(X (Y 0x69138c6c97493c86085476435c33424824c1) ox jo dx dp)))&&((X (Y 0x75b2c95c35024c1480) nd pk a3 a3)&&(X (Y ut) ve nd a3 a3)))&&(((((X (Y 0x69060f70e6cc204183240) po lm a3 a3)&&(X (Y 0x75a6582052c21811c0) lu iq a3 a3))&&((X (Y ac6) tb ad2 a3 a3)&&([63,4032,ft,fl,fh,fq,fp,fm,fj,fk].all (fun r=>(63::[4032,ft,fl,fh,fq,fp,fm,fj,fk]).contains r))))&&(([4032,ft,fl,fh,fq,fp,fm,fj,fk].all (fun r=>(fp::[4032,ft,fl,fh,fq,fm,fj,fk]).contains r))&&(a3.all (fun a=>a==fq||eb.contains a))))&&(([4032,ft,fl,fh,fq,fm,fj,fk].all (fun r=>(fq::[4032,ft,fl,fh,fm,fj,fk]).contains r))&&([4032,ft,fl,fh,fm,fj,fk].all (fun r=>(fj::[4032,ft,fl,fh,fm,fk]).contains r)))))&&((((([4032,ft,fl,fh,fm,fk].all (fun r=>(fk::[4032,ft,fl,fh,fm]).contains r))&&([4032,ft,fl,fh,fm].all (fun r=>(fm::[4032,ft,fl,fh]).contains r)))&&((a3.all (fun a=>a==ft||dw.contains a))&&([4032,ft,fl,fh].all (fun r=>(ft::[4032,fl,fh]).contains r))))&&((a3.all (fun a=>a==fl||du.contains a))&&([4032,fl,fh].all (fun r=>(fl::[4032,fh]).contains r))))&&(([4032,fh].all (fun r=>(fh::[4032]).contains r))&&([4032].all (fun r=>(4032::[]).contains r)))))&&(((((X (Y 0x5c5502480) lu mi dr dr)&&(X (Y 0x5d36c9747606141) my nf du dv))&&((eh.all (fun a=>dr.contains a))&&(eh.all (fun a=>du.contains a))))&&((X (Y 0x75b2c9143) lu jd el ea)&&(X (Y 0x5d355260f74d6cc) 698613760 pc dr dp)))&&((X (Y 0x512206) pd su dr dr)&&(X (Y pe) aa8 uw a3 a3)))))&&(((((((([63,fl].all (fun r=>(63::[fl]).contains r))&&(X (Y uq) jw iv dp dp))&&((X (Y yo) lk s4 a3 a3)&&(X (Y 0x71b6585894874c68837817c0) ue oy a3 a3)))&&((X (Y 0x8a171b595) md ue a3 a3)&&(X (Y yo) mo kv a3 a3)))&&((X (Y 0x71b595103) mg nx a3 a3)&&(X (Y 0x7998536d25c38c1740) 44722028585 mg a3 a3)))&&(((((X (Y 0x81e512080) wz sw a3 a3)&&(X (Y 0x8c5843) tq ku dr dr))&&((X (Y 0x75549160f4c5643340) la mg dx dp)&&(el.all (fun a=>dr.contains a))))&&((X (Y 0x8e275c4505c44c1480) lk mq ef ei)&&(X (Y 0x85e55275160f) rm ku dr dr)))&&((dr.all (fun a=>a==ft||ec.contains a))&&([ft,fo,fl,fh].all (fun r=>(ft::[fo,fl,fh]).contains r)))))&&((((([fo,fl,fh].all (fun r=>(fh::[fo,fl]).contains r))&&([fo,fl].all (fun r=>(fo::[fl]).contains r)))&&(([63,fp].all (fun r=>(63::[fp]).contains r))&&(X (Y 0x75549160f4c5643340) aa7 jo eb dw)))&&((X (Y um) fw fw eb dr)&&(X (Y rv) jo kf dq dw)))&&((X (Y 0x8577d14cf) jy jy dq dt)&&(X (Y 0x8de6176d565344c) te jy dq dq))))&&(((((X (Y 0x8de6178576d54cf64f7cc44c) te jy du dq)&&(X (Y 0x7db3c3783601300) vl tg du dp))&&((X (Y 0x75c8988d86577d2) rm s9 du dy)&&(X (Y 0x617653752) sj sj du dt)))&&((du.all (fun a=>a==fk||eh.contains a))&&([fp,fj,fk].all (fun r=>(fk::[fp,fj]).contains r))))&&((X (Y 0x8de6d565375244c) jm jx a3 a3)&&([ft,fo,fl,fh,fq,fp,fj,fk].all (fun r=>(fo::[ft,fl,fh,fq,fp,fj,fk]).contains r))))))&&(((((((([ft,fl,fh,fq,fp,fj,fk].all (fun r=>(ft::[fl,fh,fq,fp,fj,fk]).contains r))&&([fl,fh,fq,fp,fj,fk].all (fun r=>(fl::[fh,fq,fp,fj,fk]).contains r)))&&(([fh,fq,fp,fj,fk].all (fun r=>(fh::[fq,fp,fj,fk]).contains r))&&([fq,fp,fj,fk].all (fun r=>(fp::[fq,fj,fk]).contains r))))&&(([fq,fj,fk].all (fun r=>(fq::[fj,fk]).contains r))&&([63,fq,fp,fj,fk].all (fun r=>(63::[fq,fp,fj,fk]).contains r))))&&(([fq,fp,fj,fk].all (fun r=>(fj::[fq,fp,fk]).contains r))&&([fq,fp,fk].all (fun r=>(fq::[fp,fk]).contains r))))&&((((([fp,fk].all (fun r=>(fk::[fp]).contains r))&&([fp].all (fun r=>(fp::[]).contains r)))&&((X (Y 0x7da8198d81851c2201) lz ob dx dv)&&(X (Y 0x81e2065c54c1500) rk jb dx dt)))&&((X (Y 0x6da55444b3893c8347) gz gz dq ds)&&(X (Y rt) lq gz dq dq)))&&((X (Y 0x75b5515cf50e48c2c9) lq lq dr dq)&&(X (Y 0x71b75559549160f4c5643103340) la nx a3 a3))))&&(((((X (Y 0x5d351244d38c2c7206141080) vt vq dv dv)&&(X (Y 0x51238c206080) yq vq dv dv))&&((X (Y 0x512206080) vc nf dv dv)&&(X (Y 0x8d77547cb648805682) 9439524 rg dv dp)))&&((X (Y 0x7548d36487c7682801) 1573254 rg dv dp)&&(X (Y 0x5d344d2c7) ul od ed ed)))&&((X (Y 0x8e15515cf50e2c9) kh kh ec ed)&&(X (Y 0x5125526ce44b74b3093c8608) ul ke ey ec))))&&(((((X (Y 0x38c34c5494875072064c68438017c0) np vq dt dv)&&([fk].all (fun r=>(fk::[]).contains r)))&&((X (Y 0x86044b3893c83475c55424c1) lj sy a3 a3)&&(X (Y ti) ly sy a3 a3)))&&(([4032,ft,fo,fh].all (fun r=>(fo::[4032,ft,fh]).contains r))&&([ft,fh].all (fun r=>(fh::[ft]).contains r))))&&(([ft].all (fun r=>(ft::[]).contains r))&&(X (Y 0x81e51238c206) 46182349504 fy dr dr)))))=AB:=by decide +kernel
set_option maxRecDepth 100000 in
lemma c7:(((((((((((X (Y zt) km gx dr dr)&&(X (Y 0x8a181e595512289206103080) 54774205683 gn a3 a3))&&((X (Y uo) ub 54774205683 a3 a3)&&([63,4032,ft,fo,fl,fh].all (fun r=>(4032::[63,ft,fo,fl,fh]).contains r))))&&(([63,ft,fo,fl,fh].all (fun r=>(fl::[63,ft,fo,fh]).contains r))&&([63,ft,fo,fh].all (fun r=>(63::[ft,fo,fh]).contains r))))&&(([ft,fo,fh].all (fun r=>(fh::[ft,fo]).contains r))&&([ft,fo].all (fun r=>(fo::[ft]).contains r))))&&(((((g7 gw 13 14 ej)&&(ej.all (fun a=>dr.contains a)))&&((g7 gw 13 14 eh)&&(X (Y 0x74b6c9606) 10918464 ke ec ec)))&&((X (Y 0x6176d565375244c) lr jz dw dw)&&(X (Y 0x65834c5494874c6) pt jz dw dw)))&&((g7 uy 10 14 ec)&&(g7 ny 11 14 ey))))&&(((((g7 gw 13 14 ef)&&(ef.all (fun a=>dr.contains a)))&&((g7 gw 13 14 el)&&(g7 gw 13 14 dr)))&&((X (Y yn) np ia dp dp)&&(X (Y ac6) yq np ds dp)))&&((ez.all (fun a=>dt.contains a))&&(X (Y 0x38d74b6486875c58c55027c24c1801) ly rf ds dp))))&&(((((X (Y 0x8cf7ce749648845801) uk ik ds dp)&&(X (Y 0x7d474b6485c58c5801) ri ik ds dp))&&((X (Y 0x8a085e59455238a3473c6) nq mr a3 a3)&&(fa.all (fun a=>ds.contains a))))&&(([ft,fo,fh].all (fun r=>(ft::[fo,fh]).contains r))&&(ds.all (fun a=>a==fh||fa.contains a))))&&(([fo,fh].all (fun r=>(fh::[fo]).contains r))&&(ds.all (fun a=>a==fo||ez.contains a)))))&&((((((((dp.all (fun a=>a==63||er.contains a))&&(X (Y 0x45038d74a6c96486878858c48437c2801) xp kg ds dp))&&((X (Y 0x8e24502ca144) 49392315310 xp ds ds)&&(X (Y uo) ra gn ds ds)))&&((X (Y 0x6176967141852042822c0) uj mz ds dy)&&(X (Y 0x6967146132042821811c0) pv mz ds dy)))&&((X (Y 0x45038d74a6486878858c47c2801) 23622411670 rf ds dp)&&(X (Y 0x38d74b6c96488c58437c2801) sx li ds dp)))&&(((((X (Y 0x44d38d5494c85c82c75078058437c2) vt np ds dp)&&(X (Y 0x183103203280080240) 1820 845 ds dq))&&((X (Y 0x81e51238c206080) px oi eb ds)&&(g7 px 12 14 (B 3999))))&&(((B 3999).all (fun a=>eb.contains a))&&(X (Y 0x8996966ca4c87c72476044827810c1181) nd jc es eg)))&&((X (Y 0x85e5523093473c6) nr jm dp dp)&&(X (Y rr) ir ir dt dp))))&&(((((X (Y 0x8de81e85e69530b3893473c66035c36c24826414c1740) 16357847055 ir du dt)&&(X (Y 0x81e6d565369238c080) ms yi du dt))&&((X (Y 0x50e58d7ca808644682) vm ad1 du dx)&&(X (Y 0x8a085e69060f70e6cc204183240) rq rn a3 a3)))&&((es.all (fun a=>du.contains a))&&(X (Y 0x85e6036416c0) ix ix fb ea)))&&((X (Y 0x5515cf8458c3) tq ku dq dr)&&(X (Y 0x69581384f64f7cd7495c8447185603781) oz la fb ea))))&&(((((et.all (fun a=>dw.contains a))&&(X (Y 0x8087c78c6605682641) ob lz dp dp))&&(([63,4032,ft].all (fun r=>(4032::[63,ft]).contains r))&&([63,ft].all (fun r=>(63::[ft]).contains r))))&&((X (Y ut) ij ij du dp)&&(X (Y 0x65834c5494874c68437817c0) yh ac2 du du)))&&((fb.all (fun a=>du.contains a))&&(X (Y 0x6da3893c8347) mj mj ee es)))))&&((((((((X (Y 0x7db783601) mv tg du dp)&&(ee.all (fun a=>du.contains a)))&&((X (Y yn) ia np du dt)&&(X (Y 0x8586898066431c27c0) rp rp du dq)))&&(([fq,fp,fm,fj].all (fun r=>(fj::[fq,fp,fm]).contains r))&&([fq,fp,fm].all (fun r=>(fp::[fq,fm]).contains r))))&&((du.all (fun a=>a==fq||fb.contains a))&&([fq,fm].all (fun r=>(fq::[fm]).contains r))))&&(((((du.all (fun a=>a==fm||es.contains a))&&(g7 ii 11 14 fb))&&((g7 fw 10 14 ep)&&(g7 px 12 14 (B 4029))))&&(((B 4029).all (fun a=>eb.contains a))&&(g7 px 12 14 fe)))&&((g7 px 12 14 (B 4030))&&((B 4030).all (fun a=>eb.contains a)))))&&(((((g7 px 12 14 eb)&&(X (Y 0x81e6d5653692206080) yj ip ea ea))&&((X (Y 0x7db8598184cf48e54d2472060c1080) 187433675 yf ea er)&&(X (Y 0x552183240) ts ts dx dv)))&&((X (Y 0x6585494874c68437817c0) pb pb ew ea)&&(g7 pb 10 14 ew)))&&((g7 ii 11 14 ee)&&(X (Y 0x7974914cf84f64f54d7cd6cd74c) lr jm dq dp))))&&(((((X (Y 0x5543893c8347) yr vs dt dt)&&(X (Y 0x49150d54b4c83c65c6) 11182080 ad0 dq dr))&&((X (Y 0x4cf48e54d50c) 3727360 pc dq dp)&&(ed.all (fun a=>dq.contains a))))&&((ed.all (fun a=>dt.contains a))&&(X (Y 0x7db8597984cf54d48c) jz jm dq dp)))&&((X (Y 0x65875255134c6cc) aa6 kq dq dw)&&(X (Y 0x75a65850b58a5c84874c6) uv sl en en)))))&&((((((((X (Y 0x71b595289) aa0 uu ee en)&&(X (Y ym) wf lj dv dq))&&((ex.all (fun a=>dq.contains a))&&(X (Y 0x4cf5cf44d54d48c) 10915840 pc dq dp)))&&((X (Y 0x4cf54d48c) pc pc dq dp)&&(X (Y 0x7525516cc) 688033792 kq dq dw)))&&(([4032,fo,fl].all (fun r=>(4032::[fo,fl]).contains r))&&([fo,fl].all (fun r=>(fl::[fo]).contains r))))&&(((((g7 gy 11 14 fg)&&(fg.all (fun a=>dq.contains a)))&&((g7 ny 11 14 ex)&&(g7 gz 10 14 ed)))&&((g7 pb 10 14 ea)&&(g7 gy 11 14 dq)))&&((X (Y zt) re iv dp dp)&&(X (Y 0x8de7526055026824c1641) 7635468288 io dp dp))))&&(((((g7 rc 11 14 ff)&&(g7 ii 11 14 em))&&((X (Y 0x6576d154d68b389507) gz gz et ed)&&(g7 gz 10 14 et)))&&((g7 ny 11 14 fc)&&(fc.all (fun a=>dv.contains a))))&&((g7 rc 11 14 fd)&&(fd.all (fun a=>dp.contains a)))))&&(((((g7 rc 11 14 er)&&(g7 rc 11 14 dp))&&((g7 oi 12 14 fa)&&(g7 ii 11 14 es)))&&((X (Y rt) ab6 uy ev ec)&&(g7 ab6 10 14 ev)))&&((g7 ny 11 14 (B 3837))&&((B 3837).all (fun a=>dv.contains a))))))=AB:=by decide +kernel
set_option maxRecDepth 100000 in
lemma c9:(((((((((((g7 oi 12 14 ez)&&(g7 oi 12 14 (B 3838)))&&(((B 3838).all (fun a=>ds.contains a))&&(g7 oi 12 14 ds)))&&((X (Y uq) jw iv dq ds)&&(X (Y 0x8a171b595) ty jw dy dq)))&&((X (Y 0x7998136921445828c1881740700) xx iv dt ds)&&(X (Y 0x7dc75c8d9899141101) uf ik dy dp)))&&(((((X (Y 0x716653) yc uf dy dy)&&(eg.all (fun a=>dy.contains a)))&&((eg.all (fun a=>dt.contains a))&&(X (Y 0x5955d32892c7103141) oc nf dv dv)))&&((X (Y 0x75c2ca5c44c1480) ab5 tm a3 a3)&&(X (Y 0x71b595289) uv ph a3 a3)))&&((X (Y 0x595289103) 4981971 nf dv dv)&&(ek.all (fun a=>dv.contains a)))))&&(((((X (Y 0x75a65850b58a5c84874c68058847817c0) kn pg eg ek)&&(X (Y 0x51274b70a608080) uj mf a3 a3))&&((X (Y uo) ra gn dt dt)&&(X (Y 0x5947126923494c88887c76467863c35424028416c0300) sn s8 a3 a3)))&&((X (Y pe) sk sn a3 a3)&&(X (Y 0x8a171b289103) it ip ei ea)))&&((X (Y 0x70a58a6484c86875078847c2801) 23628088726 it eu ei)&&(X (Y zq) it ip eu ea))))&&(((((X (Y 0x71b75a65854a5c84c68053c4883442781340) 22900901205 la eu ea)&&(X (Y 0x7995958538936d27121035c38c1740) lw jk dz dp))&&((X (Y zp) 55629843648 ir dz dz)&&(X (Y 0x81e716653692206) ud mr a3 a3)))&&((eu.all (fun a=>dz.contains a))&&(X (Y 0x71b289103) mz jd ei ea)))&&((X (Y uo) jc yj ei ea)&&(X (Y 0x8a171b103) 25081937943 ll ei ea))))&&((((((((ei.all (fun a=>dx.contains a))&&(X (Y 0x71b595289) sl wf dv dv))&&((X (Y 0x6957495c8185603482) ig ig dv dr)&&(X (Y 0x8a171b595289103) wl oo dv dv)))&&((X (Y 0x70a6486878847c2801) it it en ek)&&(X (Y 0x8d77976176577527d258b707886805204680) 53448278065 uc du dp)))&&((X (Y 0x71b899103603781) ta so du dq)&&(en.all (fun a=>dy.contains a))))&&(((((en.all (fun a=>du.contains a))&&([fl,fp].all (fun r=>(fl::[fp]).contains r)))&&((X (Y 0x75a65850b5495c84874c68058437817c0) ug jp a3 a3)&&(X (Y zp) kn ug a3 a3)))&&((X (Y 0x8a171b595103) lw jk a3 a3)&&(X (Y pe) pg jp a3 a3)))&&((X (Y 0x8a181e6ca608103080) 21474837780 mv dy dq)&&(X (Y 0x8a171b103) ta mv dy dq))))&&(((((X (Y 0x8e275c2ca144) it jl a3 a3)&&(X (Y vv) km gx dt dp))&&((X (Y 0x8606da554) re jw dz dz)&&(fa.all (fun a=>dz.contains a))))&&((X (Y 0x648687606) ob ob ds dp)&&(X (Y vv) km gx dv ds)))&&((X (Y 0x8a1595289) nr mr a3 a3)&&(X (Y rr) ir ir dv dq))))&&(((((X (Y rr) rj jw eb dz)&&(X (Y 0x75a6584875c52055022c2181) mi iq a3 a3))&&(([4032,fo,fl,fh,fq].all (fun r=>(fl::[4032,fo,fh,fq]).contains r))&&(X (Y 0x8d86577d268b507806) km km du dr)))&&((X (Y ti) mh iq a3 a3)&&([4032,fo,fl,fh,fq,fp,fm,fj,fk].all (fun r=>(fp::[4032,fo,fl,fh,fq,fm,fj,fk]).contains r))))&&(([4032,fo,fl,fh,fq,fm,fj,fk].all (fun r=>(fm::[4032,fo,fl,fh,fq,fj,fk]).contains r))&&([4032,fo,fl,fh,fq,fj,fk].all (fun r=>(fk::[4032,fo,fl,fh,fq,fj]).contains r))))))&&(((((((([4032,fo,fl,fh,fq,fj].all (fun r=>(fl::[4032,fo,fh,fq,fj]).contains r))&&([4032,fo,fh,fq,fj].all (fun r=>(fj::[4032,fo,fh,fq]).contains r)))&&(([4032,fo,fh,fq].all (fun r=>(fq::[4032,fo,fh]).contains r))&&([4032,fo,fh].all (fun r=>(4032::[fo,fh]).contains r))))&&((X (Y zp) tx gg a3 a3)&&(X (Y 0x8a171b595289103) 58902187446 fx a3 a3)))&&((X (Y 0x8a16ca606103) 18253612113 mv dy dq)&&(X (Y 0x8e275c2ca144) xt gx dy dr)))&&(((((dy.all (fun a=>a==fo||eg.contains a))&&(X (Y 0x71b75a65850b54a5895c84874c68058837817c0) jp kn ed ek))&&((X (Y 0x68c5493c86c74878464c33426416017817c0) nd mb ee fe)&&([63,4032,fo,fl].all (fun r=>(63::[4032,fo,fl]).contains r))))&&(([4032,fo,fl].all (fun r=>(fl::[4032,fo]).contains r))&&([4032,fo].all (fun r=>(4032::[fo]).contains r))))&&((X (Y pe) L0 jf dy dq)&&(dy.all (fun a=>a==fl||en.contains a)))))&&((((([63,4032,fo,fl,fh].all (fun r=>(fl::[63,4032,fo,fh]).contains r))&&(dy.all (fun a=>a==4032||ek.contains a)))&&(([63,4032,fo,fh].all (fun r=>(4032::[63,fo,fh]).contains r))&&(dy.all (fun a=>a==63||ei.contains a))))&&(([63,fo,fh].all (fun r=>(63::[fo,fh]).contains r))&&(dy.all (fun a=>a==fh||eu.contains a))))&&((g7 gq 12 14 eu)&&(eu.all (fun a=>dy.contains a)))))&&(((((g7 gq 12 14 en)&&(X (Y 0x89871058d74d7cb48b68a30a2067866444c15c11c0500) ya uu eo en))&&((X (Y 0x81e71665369238c206080) 23991510422 ya eo eo)&&(X (Y 0x75b5515905cf50e48c2c9143) 494262109 L3 eo eg)))&&((X (Y 0x85e55240a3473c6) ow mr a3 a3)&&(X (Y 0x8598d349160f34c7cc58b709407204801380) ab4 wp dw dp)))&&((X (Y 0x65834c58a5494874c68848437817c0) 29444126400 ab0 dw dw)&&(eo.all (fun a=>dw.contains a))))))&&((((((((X (Y 0x75c4502ca144) ab2 uz a3 a3)&&(g7 gq 12 14 eg))&&((g7 gq 12 14 ei)&&(ei.all (fun a=>dy.contains a))))&&((g7 gq 12 14 dy)&&(X (Y 0x38d6c95496484c86875078437c2801) 15036113806 ye dz dx)))&&((X (Y 0x4893495473074c63c67836438416017c06c0) 11998638784 ld dz du)&&(X (Y 0x85864f7cc689387806) rq oz dz eb)))&&(((((X (Y 0x6ce44b74b3493c86485c58c54c3803542841) sx la dz dx)&&(X (Y 0x8d969581374b6cb5c8183143603482781) s3 mg dz dp))&&((X (Y 0x8e175b5515cf50e48c2c9143) oo wq dz dz)&&(g7 ii 11 14 du)))&&((X (Y 0x6176d575244c) ke ke ep ec)&&(X (Y 0x61344c34c5496c94877475c6) 2929344 ke ep ec)))&&((X (Y 0x7dd8d98585d355234b3094473c6) oj lj eb dq)&&(ep.all (fun a=>dw.contains a)))))&&(((((ep.all (fun a=>eb.contains a))&&(X (Y 0x75b5515cf50e48c2c9) lq lq dw dt))&&((X (Y 0x6da55444b3893c8347) gz gz dw dv)&&(X (Y 0x61744c48b5496c9) 10652160 kq dw dw)))&&((X (Y 0x65834c549487) 167813760 kq dw dw)&&(X (Y 0x61334c5496c9487) yr kq dw dw)))&&((dw.all (fun a=>a==fp||et.contains a))&&([fq,fp,fm,fj,fk].all (fun r=>(fp::[fq,fm,fj,fk]).contains r)))))&&(((((dw.all (fun a=>a==fm||ev.contains a))&&([fq,fm,fj,fk].all (fun r=>(fm::[fq,fj,fk]).contains r)))&&(([fq,fj,fk].all (fun r=>(fk::[fq,fj]).contains r))&&(dw.all (fun a=>a==fj||fg.contains a))))&&(([fq,fj].all (fun r=>(fj::[fq]).contains r))&&(dw.all (fun a=>a==fq||ep.contains a))))&&(([fq].all (fun r=>(fq::[]).contains r))&&(g7 St 12 14 dw)))))=AB:=by decide +kernel
set_option maxRecDepth 100000 in
lemma f6:((((((((g7 wn 12 14 dv)&&((X (Y 0x81e51238c206080) 54774414579 ol dt dt)&&(X (Y 0x61755270b5897c72874c68462046448c46827428015006c0) sk im dx ds)))&&((((X (Y pe) sn sk dx dx)&&(X (Y 0x8de89e81e85e71469055060f5cf6ce48e74c1831431032032c0280080240) 31625172829 oo dx dv))&&(X (Y 0x8e275c4502ca144) xo tz dx dx))&&(X (Y 0x81e7166d565369238c206080) 28998219483 xo dx dx)))&&((X (Y 0x8606da55444b3893c8347) rd im dq ds)&&((X (Y 0x86055444b3893c8347) fy fy dq ds)&&(X (Y 0x8a08de6176966d571465375240e44c) rd s8 a3 a3))))&&((((X (Y 0x81e51238c) nq jm dp dp)&&([fh,fp,fm,fj,fk].all (fun r=>(fm::[fh,fp,fj,fk]).contains r)))&&([fh,fp,fj,fk].all (fun r=>(fh::[fp,fj,fk]).contains r)))&&(X (Y 0x8587cc6cc4896893494c85473878066463c6) ia kf dz du)))&&((((([4032,ft,fo,fl,fh,fp,fm,fj,fk].all (fun r=>(fh::[4032,ft,fo,fl,fp,fm,fj,fk]).contains r))&&(([4032,ft,fo,fl,fp,fm,fj,fk].all (fun r=>(4032::[ft,fo,fl,fp,fm,fj,fk]).contains r))&&([ft,fo,fl,fp,fm,fj,fk].all (fun r=>(fo::[ft,fl,fp,fm,fj,fk]).contains r))))&&(((([ft,fl,fp,fm,fj,fk].all (fun r=>(ft::[fl,fp,fm,fj,fk]).contains r))&&([fl,fp,fm,fj,fk].all (fun r=>(fk::[fl,fp,fm,fj]).contains r)))&&([fl,fp,fm,fj].all (fun r=>(fl::[fp,fm,fj]).contains r)))&&([fp,fm,fj].all (fun r=>(fp::[fm,fj]).contains r))))&&((X (Y 0x8e275c4502ca144) 33806219231 gc a3 a3)&&((X (Y 0x71b289103) 385877463 nd a3 a3)&&(X (Y 0x8e275c450144) 29444124699 je a3 a3))))&&((((X (Y 0x7db61370d58c3c4884843540) lm ow eb dt)&&(X (Y 0x6906ca3c8604183302) 352408917 wc dx eb))&&(X (Y 0x75c4506906cb3c8144604183302) 620910949 wc dx eb))&&(X (Y 0x6902897096043c4204183380080) wj mz dv dy))))&&(((((X (Y 0x6d44896085c37422c0) ig ig dt dq)&&((X (Y pe) pf ig dt dt)&&(X (Y 0x75b5905cf50e48c2c9143) tn pf dw dt)))&&((((X (Y 0x71455048a6085c41433c37423826c22c0300240) tn ig dy dt)&&(X (Y 0x7145506905cf60f48e6ce74c2031031431832400802802c0) ig tn ds dy))&&(X (Y 0x6902041833c36037022403006c0) lm jd du dx))&&(X (Y 0x5904cf50e2470c1) wj pv a3 a3)))&&((X (Y 0x6962ca74a70a5c8184144604482) L5 uw a3 a3)&&((a3.all (fun a=>a==gp||dy.contains a))&&([63,4032,ft,fo,fl,fm,fj,gp].all (fun r=>(gp::[63,4032,ft,fo,fl,fm,fj]).contains r)))))&&(((([63,4032,ft,fo,fl,fm,fj].all (fun r=>(fl::[63,4032,ft,fo,fm,fj]).contains r))&&([63,4032,ft,fo,fm,fj].all (fun r=>(fj::[63,4032,ft,fo,fm]).contains r)))&&([63,4032,ft,fo,fm].all (fun r=>(fm::[63,4032,ft,fo]).contains r)))&&([63,4032,ft,fo].all (fun r=>(ft::[63,4032,fo]).contains r)))))&&((((([63,4032,fo].all (fun r=>(fo::[63,4032]).contains r))&&(([63,4032].all (fun r=>(4032::[63]).contains r))&&(X (Y 0x8e281e756653692144080) 20406075411 io a3 a3)))&&((((X (Y 0x65834c8848437817c0) 28353601562 rn a3 a3)&&(X (Y 0x7d580f50d8c34425c1) 11714604 s2 a3 a3))&&([63,4032,ft,fo,fl,fq,fp,fm,fj,gp,fk].all (fun r=>(fo::[63,4032,ft,fl,fq,fp,fm,fj,gp,fk]).contains r)))&&([63,4032,ft,fl,fq,fp,fm,fj,gp,fk].all (fun r=>(fp::[63,4032,ft,fl,fq,fm,fj,gp,fk]).contains r))))&&(((([63,4032,ft,fl,fq,fm,fj,gp,fk].all (fun r=>(fl::[63,4032,ft,fq,fm,fj,gp,fk]).contains r))&&([63,4032,ft,fq,fm,fj,gp,fk].all (fun r=>(63::[4032,ft,fq,fm,fj,gp,fk]).contains r)))&&([4032,ft,fq,fm,fj,gp,fk].all (fun r=>(fk::[4032,ft,fq,fm,fj,gp]).contains r)))&&([4032,ft,fq,fm,fj,gp].all (fun r=>(gp::[4032,ft,fq,fm,fj]).contains r))))&&(((([4032,ft,fq,fm,fj].all (fun r=>(fj::[4032,ft,fq,fm]).contains r))&&([4032,ft,fq,fm].all (fun r=>(fm::[4032,ft,fq]).contains r)))&&([4032,ft,fq].all (fun r=>(fq::[4032,ft]).contains r)))&&([4032,ft].all (fun r=>(ft::[4032]).contains r)))))=AB:=by decide +kernel
set_option maxRecDepth 100000 in
lemma j4:((((((((d6 od 557312 3170944 vh 0 0 7 Yc)&&(d6 mq yd zl ie 0 0 8 Yd))&&((d6 jd vr ac1 pw 0 0 6 Ye)&&(d6 ik 34393292834 2684354560 255 0 0 4 Wn)))&&((d6 iq 33554722 603981956 pw 0 0 5 Wo)&&(d6 mb 9714565120 2284072960 ie ng 19057 8 Wp)))&&((d6 iw 38654705954 2147485828 pw 0 0 5 Wq)&&(d6 rb 48377659392 2889248768 fz 16 16 11 Ws)))&&(((((d6 so 50331658 134217729 255 0 0 4 Wu)&&(d6 ix 9714008074 2281701377 vh 528 594 7 Wv))&&((d6 lf 50364426 134230017 pw 16 17 6 Ww)&&(d6 ts 72 2359809 255 0 0 4 Wx)))&&((d6 ms 12918489098 2348834820 ie ng 20081 8 Wy)&&(d6 rg 38688260096 2751463424 511 0 0 4 Xb)))&&((d6 vw 25198952 741759493 ic 16 16 10 Xe)&&(d6 ip 12918456586 2348810884 ie 528 625 8 Xg))))&&(((((d6 aa1 42467584 741345920 nv 16 16 7 Xl)&&(d6 jl 38688260386 2751465604 ie iz 0x8c631 7 Xm))&&((d6 oj 59244608 537278592 gk 16 16 6 Hk)&&(d6 uw 25165936 809765889 gk 528 528 6 Hl)))&&((d6 nx 59244594 809762817 gk 16 16 6 Ho)&&(d6 uc 39778779456 2751465600 gk 16 16 7 Hu)))&&((d6 xj 38697173026 2752512004 gk 528 529 6 Hw)&&(d6 sw 47253553194 2150629380 nv 16 16 6 Hx))))&&(((((d6 jh wv yy fv iz 0x8c673 8 Hy)&&(d6 nz 42467626 741345924 fv gl 0x1494a52 9 Ib))&&((d6 li 42983260202 2818711552 gk ng 19024 7 Ic)&&(d6 xd 42992140330 2820669440 nv 528 594 7 Ie)))&&((d6 jh wv yy fv gl ac8 9 If)&&(d6 rf 38688260130 2751619076 gk 16 16 7 Ig)))&&((d6 845 328 517 511 0 0 4 In)&&(d6 jd vr ac1 pw ng 19026 7 Io))))=AB:=by decide +kernel
set_option maxRecDepth 100000 in
lemma j5:((((((((d6 ua 47253553408 2150632064 ie 16 16 8 Ip)&&(d6 kh wy 3295744 ie 16 19 8 Iw))&&((d6 lc 50364736 201355904 gk gf 0x2739ce31 8 Ix)&&(d6 og 33587498 aa5 ib iz 0xa4a50 9 Iy)))&&((d6 kx yu zm gk 16 16 8 Jb)&&(d6 kx yu zm gk gl vi 8 Jc)))&&((d6 iv xk zi gk gl vi 8 Je)&&(d6 iv xk zi gk 16 17 7 Jm)))&&(((((d6 ni wr yz fr 528 563 9 Jn)&&(d6 kv xm 2684354561 vh 0 0 5 Jo))&&((d6 oz 14008975680 2348810880 gk 0 0 7 Jp)&&(d6 s4 xm 2684497921 ie 16 16 6 Jq)))&&((d6 ni wr yz fr 16 16 9 Ju)&&(d6 jo 59277312 673591296 gk ng 17970 7 Kh)))&&((d6 s2 38654705698 2147639300 pw 0 0 4 Kk)&&(d6 og 33587498 aa5 ib 528 592 8 Km))))&&(((((d6 tz 47278227754 2885839492 fz gl 0x148c670 10 Kn)&&(d6 ou 44048613376 673583104 ie 16 16 8 Kz))&&((d6 mq yd zl ie 16 16 8 Lb)&&(d6 ny 42500394 741501572 gm jg 0x5ad69d2918c652 11 Lx)))&&((d6 kh wy 3295744 ie 16 16 8 Lz)&&(d6 uy 59277376 673593984 ib gl 0x139ce52 10 Mh)))&&((d6 ol wm zn fz gl 0x1294e70 10 Mo)&&(d6 nj wx 3295748 iu iz 0xa5231 9 Mp))))&&(((((d6 nj wx 3295748 iu 16 16 9 Mq)&&(d6 wk 64432931128 7556612 fr 16 16 10 Mr))&&((d6 oi 64433455418 2155048580 fs ad4 ad3 12 Ms)&&(d6 yi 9664233482 2149855233 ie 16 16 7 Mu)))&&((d6 la 42500138 673325056 gk 528 627 8 Mw)&&(d6 ac2 50888714 136589313 ie 16 16 7 Nb)))&&((d6 yf 12884934922 2147508868 ie ng 19057 8 Nh)&&(d6 pb 9714532426 2284061313 iu gl 0x15ac632 10 Ni))))=AB:=by decide +kernel
set_option maxRecDepth 100000 in
lemma l6:(((((((d6 sl 50856256 341050496 gk 0 0 7 Nl)&&((d6 uu 59244864 877923456 0x3fffffffffffff 528 561 9 Nm)&&(d6 rc 48377626666 2889089029 fz kz 0x169d29194a52 11 Nq)))&&(d6 lw 52672593970 2957246465 ib gl 0x139d231 9 Nr))&&((d6 pg 59244658 809766017 gb iz 0x94a72 9 Ns)&&(d6 pf 25166192 877923333 ib iz 0x9ce72 9 Nt)))&&((((d6 xv 22565355856 341050373 iu 16 16 9 Nv)&&((d6 ll 14008975370 2348810245 gk 16 16 8 Nz)&&(d6 kn 22599434560 2488534144 gb ng 20081 9 Ob)))&&((d6 oo 48343548264 tj fr 16 16 10 Oc)&&(d6 tk 42467328 673188480 vh 0 0 3 Oh)))&&((d6 nn xw zk fr 16 17 10 Pa)&&(d6 nn xw zk fr 16 16 10 Pb))))&&((((d6 xy 18303942738 2415998081 iu 16 16 9 Pi)&&((d6 xr 22598909970 2483122181 fv 16 16 9 Pj)&&(d6 L3 25166192 878140421 ac5 16 16 10 Pk)))&&((d6 wp 47244673280 2147641984 gk 16 17 6 Pl)&&(d6 ab0 50888730 409284609 fv ng 18001 8 Pm)))&&((d6 xq 26894434368 2556769920 gm iz 0x8c691 10 Pn)&&(d6 wq 48335192424 738351621 fr iz 0x94a52 10 Pq))))&&((((d6 St 59277674 741767813 tw 16 16 12 Px)&&((d6 wn 47287140650 2888985220 ur 16 16 12 Py)&&(d6 ol wm zn fz 16 16 10 Pz)))&&((d6 wc 16810008 469848069 nv 16 16 7 Qs)&&(d6 ab8 vr 204734981 nv 16 16 7 Qt)))&&((d6 nl xf ze ky jn 0x251ad29495654 11 Rp)&&(d6 nl xf ze ky 528 529 11 Rq))))=AB:=by decide +kernel
set_option maxRecDepth 100000 in
lemma b4:(((((((j7 fw jr kd gb)&&((j7 gw oq pl gi)&&(j7 gz yw vx pu)))&&((j7 jq wt aa4 fz)&&(j7 fx ja ji fr)))&&((j7 gn os pp fv)&&(j7 im wu yx fv)))&&((((j7 ij vp vd fv)&&((j7 gc kt ln fs)&&(j7 ia td tv gk)))&&((j7 ig zj tj ib)&&(j7 je xi zh fv)))&&((j7 gx rh ss fv)&&(j7 ld 50888778 ac3 iu))))&&((((j7 kg ww zd gb)&&((j7 gr ov pm fz)&&(j7 jk xh zg ib)))&&((j7 fy jj ju fv)&&(j7 ir xg zf gb)))&&((j7 ii tc tu fr)&&(j7 gy py oh ic))))&&(((((j7 gq ml oe fs)&&(j7 jp 59244650 aa9 gb))&&((j7 gg lg me fr)&&(j7 jf vo ux fz)))&&((j7 c8 jv nm fu)&&(j7 gj lx mw gm)))&&((j7 gv ro nt gu)&&(j7 gh nh lp ga))))=AB:=by decide +kernel
set_option maxRecDepth 100000 in
lemma f0:((((((((((b3 fw gl 0x14a4632 10 Wr)&&(b3 gw 16 17 13 Wt))&&(b3 gz 16 17 9 Wz))&&(b3 gz 16 17 9 Xa))&&((((b3 gz gf 0x294a5292 9 Xc)&&(b3 jq 16 16 10 Xd))&&(b3 fx 16 17 10 Xf))&&(b3 gn 16 16 9 Xh)))&&((((b3 fx 16 16 10 Xi)&&(b3 fx 16 17 10 Xj))&&(b3 fx 16 17 10 Xk))&&(b3 im gf zw 8 Hm)))&&((((b3 fx gl 0x1294e32 10 Hn)&&(b3 fx gf 0x2739c652 10 Hp))&&(b3 fx 16 17 10 Hq))&&(b3 fx 16 17 10 Hr)))&&(((((((b3 fx 16 17 10 Hs)&&(b3 fx 16 17 10 Ht))&&(b3 fx iz 0x9c653 10 Hv))&&(b3 gn gf zw 8 Hz))&&((((b3 fx gl 0x158c652 10 Ia)&&(b3 fx gf 0x29594a50 10 Id))&&(b3 fx gf 0x29594a70 10 Ih))&&(b3 fx 16 16 10 Ii)))&&((((b3 fx gf 0x2948c652 10 Ij)&&(b3 gn 16 16 9 Ik))&&(b3 gn gf 0x2918ca52 9 Il))&&(b3 gn 16 16 9 Im)))&&((((b3 gn 16 16 9 Iq)&&(b3 gn ng 20050 9 Ir))&&(b3 fx 16 16 10 Is))&&(b3 fx 16 16 10 It))))&&(((((((b3 fx th 0x9ce94a529494a52 10 Iu)&&(b3 gw gf 0x2d294a95 13 Iv))&&(b3 ij mu 0x4e74a4a50 9 Iz))&&(b3 gc 528 561 11 Ja))&&((((b3 gc 528 594 11 Jd)&&(b3 gc 528 562 11 Jf))&&(b3 ia 528 561 8 Jg))&&(b3 ia 16 16 8 Jh)))&&((((b3 ia 16 16 8 Ji)&&(b3 ia gl vi 8 Jj))&&(b3 ia ng 20017 8 Jk))&&(b3 ig iz 0x94a51 8 Jl)))&&((((b3 je gl ac9 8 Jr)&&(b3 je iz 0x84a52 8 Js))&&(b3 je gf 0x23294a52 8 Jt))&&(b3 gx 16 16 9 Jv))))&&(((((((b3 gx 16 16 9 Jw)&&(b3 gx jg 0x5273a5294a4631 9 Jx))&&(b3 gc jn 0x234a56b58ca52 11 Jy))&&(b3 gc 16 18 11 Jz))&&((((b3 gc 16 18 11 Ka)&&(b3 gc 16 17 11 Kb))&&(b3 gc 16 17 11 Kc))&&(b3 gc 16 18 11 Kd)))&&((((b3 gx gf 0x273a4a50 9 Ke)&&(b3 gc 16 17 11 Kf))&&(b3 ld 16 16 9 Kg))&&(b3 ld gl ac7 9 Ki)))&&((((b3 ld gl ac7 9 Kj)&&(b3 kg iz 0x9ca70 8 Kl))&&(b3 gc 16 16 11 Ko))&&(b3 gc ks zx 11 Kp))))=AB:=by decide +kernel
set_option maxRecDepth 100000 in
lemma f1:((((((((((b3 gw iz 0x8d294 13 Kq)&&(b3 ig ng 19026 9 Kr))&&(b3 ig 16 17 9 Ks))&&(b3 ig kz 0x129d294a5252 9 Kt))&&((((b3 fw gl 0x128ca50 9 Ku)&&(b3 gr 528 529 10 Kv))&&(b3 jk gl ac8 8 Kw))&&(b3 jk kr 0x8c63294a52 8 Kx)))&&((((b3 gr kz 0x129d2b5ad631 10 Ky)&&(b3 fw 16 16 9 La))&&(b3 fw 16 16 9 Lc))&&(b3 fw 16 16 9 Ld)))&&((((b3 fw 16 17 9 Le)&&(b3 fw gf 0x254a5271 9 Lf))&&(b3 gr 16 16 10 Lg))&&(b3 gr 528 529 10 Lh)))&&(((((((b3 gr 528 561 10 Li)&&(b3 gr mu 0x4a54a5231 10 Lj))&&(b3 fw iz 0x84a54 9 Lk))&&(b3 fw 16 16 9 Ll))&&((((b3 fw 16 16 9 Lm)&&(b3 fw 16 16 9 Ln))&&(b3 fw gf 0x274a5292 9 Lo))&&(b3 fw 16 16 9 Lp)))&&((((b3 fw mu 0x4a739ce31 9 Lq)&&(b3 fw kz 0x129ce739ce31 9 Lr))&&(b3 gr 16 16 10 Ls))&&(b3 gw jn 0x2b6c631694e94 13 Lt)))&&((((b3 jq 16 17 10 Lu)&&(b3 jq 16 16 10 Lv))&&(b3 gw ry 0x2f6b6318c52d294a73 13 Lw))&&(b3 gw 16 17 13 Ly))))&&(((((((b3 fy 16 16 9 Ma)&&(b3 fy 16 16 9 Mb))&&(b3 fy 16 17 9 Mc))&&(b3 fy 16 16 9 Md))&&((((b3 fy 16 16 9 Me)&&(b3 fy iz 0x94a94 9 Mf))&&(b3 gw zv zu 13 Mg))&&(b3 fy 16 16 9 Mi)))&&((((b3 fy gl 0x13a5232 9 Mj)&&(b3 fy 16 17 9 Mk))&&(b3 fy jn 0x273a5294a5232 9 Ml))&&(b3 kg 16 16 9 Mm)))&&((((b3 kg mu 0x52948c652 9 Mn)&&(b3 ir iz 0xa4650 9 Mt))&&(b3 ii gf 0x2969c653 11 Mv))&&(b3 ij 16 16 9 Mx))))&&(((((((b3 ij gf 0x2339ce32 9 My)&&(b3 ij 16 17 9 Mz))&&(b3 ij kr 0x9ce74a5232 9 Na))&&(b3 ii gf 0x2d59c653 11 Nc))&&((((b3 ii gl 0x16a4653 11 Nd)&&(b3 ii gl 0x16a4a53 11 Nf))&&(b3 ii ry 0x2b5b5ad6b5a738c652 11 Ng))&&(b3 gz gf 0x2b5ace52 10 Nj)))&&((((b3 gy 16 16 11 Nk)&&(b3 gy jn 0x236b52918ca52 11 Nn))&&(b3 gy gf 0x2738c652 11 No))&&(b3 gy ks zz 11 Np)))&&((((b3 gq gf 0x27294a53 12 Nu)&&(b3 jk 16 16 9 Nw))&&(b3 ir 16 16 9 Nx))&&(b3 gq gf 0x2d294a73 12 Ny))))=AB:=by decide +kernel
set_option maxRecDepth 100000 in
lemma f2:((((((((((b3 gq gl 0x139ce74 12 Oa)&&(b3 gq gl 0x1194a73 12 Od))&&(b3 gq jg 0x5ef7b5e94a5653 12 Oe))&&(b3 jp gl ac9 8 Of))&&((((b3 jp 16 17 8 Og)&&(b3 jp kr 0xa463294a52 8 Oi))&&(b3 gg 528 528 10 Oj))&&(b3 gg 528 561 10 Ok)))&&((((b3 gx 16 16 9 Ol)&&(b3 gx gf 0x273a4652 9 Om))&&(b3 ir iz 0x8c650 8 On))&&(b3 gg mu 0x4e948c650 10 Oo)))&&((((b3 gg 16 17 10 Op)&&(b3 gg 16 16 10 Oq))&&(b3 gg kz 0x149d2948c632 10 Os))&&(b3 gg 16 16 10 Ot)))&&(((((((b3 gg 16 16 10 Ou)&&(b3 im gf 0x254a5252 9 Ov))&&(b3 im jn 0x2729ce94a5252 9 Ow))&&(b3 gg 16 16 10 Ox))&&((((b3 gg 16 16 10 Oy)&&(b3 gg 0x10842108421084210 0x14a5294a5294a4652 10 Oz))&&(b3 jf 16 16 10 Pc))&&(b3 jf 528 528 10 Pd)))&&((((b3 jf 16 17 10 Pe)&&(b3 jf 16 18 10 Pf))&&(b3 jf kr 0xb5294ac633 10 Pg))&&(b3 gq iy vg 12 Ph)))&&((((b3 c8 jg 0x6297ade739d294 14 Po)&&(b3 c8 gf 0x2b3952b5 14 Pp))&&(b3 c8 gf 0x274a52b5 14 Pr))&&(b3 gy iz 0x9ca73 11 Ps))))&&(((((((b3 gy 16 16 11 Pt)&&(b3 gy 16 16 11 Pu))&&(b3 gy 16 16 11 Pv))&&(b3 gy jg 0x52d6b5a948c652 11 Pw))&&((((b3 c8 jg 0x5eb5b4e739ceb5 14 Qa)&&(b3 c8 kr 0x9ce739d295 14 Qb))&&(b3 gj 528 528 10 Qc))&&(b3 gj 528 528 10 Qd)))&&((((b3 gj 528 561 10 Qe)&&(b3 gj 16 16 10 Qf))&&(b3 gj 16 16 10 Qg))&&(b3 gj 16 16 10 Qh)))&&((((b3 gj 16 17 10 Qi)&&(b3 gj 16 16 10 Qj))&&(b3 fy 16 16 8 Qk))&&(b3 fy 16 17 8 Ql))))&&(((((((b3 fy gl 0x118ce72 8 Qm)&&(b3 fy 0 0 8 Qn))&&(b3 fy 16 16 8 Qo))&&(b3 fy gl 0x1394a52 8 Qp))&&((((b3 gj gf 0x2518c652 10 Qq)&&(b3 gj ks zy 10 Qr))&&(b3 gv ng 19026 10 Qu))&&(b3 gv 528 627 10 Qv)))&&((((b3 gv 528 561 10 Qw)&&(b3 gv 528 561 10 Qx))&&(b3 gv 16 17 10 Qy))&&(b3 gv 16 19 10 Qz)))&&((((b3 gv 528 627 10 Ra)&&(b3 gv 16 17 10 Rb))&&(b3 gv kr 0xa52949d294 10 Rc))&&(b3 gh 528 530 12 Rd))))=AB:=by decide +kernel
set_option maxRecDepth 100000 in
lemma v7:(((((b3 gh 528 531 12 Re)&&((b3 gh 16 19 12 Rf)&&(b3 gh 528 594 12 Rg)))&&((b3 gh ng 20051 12 Rh)&&((b3 gh 16 17 12 Ri)&&(b3 gh 16 18 12 Rj))))&&((b3 gh 16 18 12 Rk)&&((b3 gh 16 18 12 Rl)&&(b3 gh th 0x962d4a52b7adaf6 12 Rm))))&&((b3 gh 16 18 12 Rn)&&((b3 gh vk vj 12 Ro)&&(b3 c8 il rx 14 Rr))))=AB:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p9:(((((((a5 od 557312 3170944 vh 0 0 7 [] Yc ex)&&(a5 jd vr ac1 pw 0 0 6 [] Ye dx))&&(a5 ik 34393292834 2684354560 255 0 0 4 [] Wn dp))&&(a5 iq 33554722 603981956 pw 0 0 5 [] Wo a3))&&((((a5 mb 9714565120 2284072960 ie ng 19057 8 [] Wp fe)&&(a5 iw 38654705954 2147485828 pw 0 0 5 [] Wq a3))&&(a5 rb 48377659392 2889248768 fz 16 16 11 [] Ws ep))&&(a5 gw oq pl gi 16 17 13 [] Wt ec)))&&((((a5 so 50331658 134217729 255 0 0 4 [] Wu dq)&&(a5 ix 9714008074 2281701377 vh 528 594 7 [] Wv ea))&&(a5 lf 50364426 134230017 pw 16 17 6 [] Ww dq))&&(a5 ts 72 2359809 255 0 0 4 [] Wx dv)))&&((((a5 ms 12918489098 2348834820 ie ng 20081 8 [] Wy er)&&(a5 gz yw vx pu 16 17 9 [] Wz es))&&(a5 gz yw vx pu 16 17 9 [fl] Xa ev))&&(a5 rg 38688260096 2751463424 511 0 0 4 [] Xb dp)))=AB:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q0:(((((((a5 jq wt aa4 fz 16 16 10 [] Xd dt)&&(a5 vw 25198952 741759493 ic 16 16 10 [] Xe dt))&&(a5 fx ja ji fr 16 17 10 [] Xf ed))&&(a5 ip 12918456586 2348810884 ie 528 625 8 [] Xg ea))&&((((a5 gn os pp fv 16 16 9 [] Xh ea)&&(a5 fx ja ji fr 16 16 10 [fo] Xi ea))&&(a5 fx ja ji fr 16 17 10 [63,fo] Xj ew))&&(a5 fx ja ji fr 16 17 10 [63,fo,fh] Xk ee)))&&((((a5 aa1 42467584 741345920 nv 16 16 7 [] Xl ds)&&(a5 jl 38688260386 2751465604 ie iz 0x8c631 7 [] Xm a3))&&(a5 oj 59244608 537278592 gk 16 16 6 [] Hk a3))&&(a5 uw 25165936 809765889 gk 528 528 6 [] Hl a3)))&&((((a5 im wu yx fv gf zw 8 [] Hm a3)&&(a5 fx ja ji fr gl 0x1294e32 10 [63,fo,fl,fh] Hn ex))&&(a5 nx 59244594 809762817 gk 16 16 6 [] Ho a3))&&(a5 fx ja ji fr 16 17 10 [fj] Hq ef)))=AB:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q1:(((((((a5 fx ja ji fr 16 17 10 [fo,fj] Hr el)&&(a5 fx ja ji fr 16 17 10 [63,fo,fj] Hs ej))&&(a5 fx ja ji fr 16 17 10 [63,fo,fh,fj] Ht eh))&&(a5 uc 39778779456 2751465600 gk 16 16 7 [] Hu dp))&&((((a5 fx ja ji fr iz 0x9c653 10 [63,fo,fl,fh,fj] Hv ey)&&(a5 xj 38697173026 2752512004 gk 528 529 6 [] Hw dr))&&(a5 sw 47253553194 2150629380 nv 16 16 6 [] Hx a3))&&(a5 jh wv yy fv iz 0x8c673 8 [] Hy dr)))&&((((a5 gn os pp fv gf zw 8 [] Hz a3)&&(a5 nz 42467626 741345924 fv gl 0x1494a52 9 [] Ib ds))&&(a5 li 42983260202 2818711552 gk ng 19024 7 [] Ic dp))&&(a5 fx ja ji fr gf 0x29594a50 10 [fj,fk] Id ds)))&&((((a5 xd 42992140330 2820669440 nv 528 594 7 [] Ie dp)&&(a5 jh wv yy fv gl ac8 9 [] If dp))&&(a5 rf 38688260130 2751619076 gk 16 16 7 [] Ig dp))&&(a5 fx ja ji fr gf 0x29594a70 10 [fm,fj,fk] Ih dp)))=AB:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q2:(((((((a5 fx ja ji fr 16 16 10 [fp,fm,fj,fk] Ii dz)&&(a5 gn os pp fv 16 16 9 [] Ik ed))&&(a5 gn os pp fv gf 0x2918ca52 9 [] Il ds))&&(a5 gn os pp fv 16 16 9 [fm,fj] Im ef))&&((((a5 845 328 517 511 0 0 4 [] In dq)&&(a5 jd vr ac1 pw ng 19026 7 [] Io ea))&&(a5 ua 47253553408 2150632064 ie 16 16 8 [] Ip fd))&&(a5 gn os pp fv 16 16 9 [fm,fj,fk] Iq fd)))&&((((a5 fx ja ji fr 16 16 10 [63,fh,fp,fm,fj,fk] Is dt)&&(a5 fx ja ji fr 16 16 10 [63,fo,fh,fp,fm,fj,fk] It dv))&&(a5 gw oq pl gi gf 0x2d294a95 13 [ft] Iv ef))&&(a5 kh wy 3295744 ie 16 19 8 [] Iw ew)))&&((((a5 lc 50364736 201355904 gk gf 0x2739ce31 8 [] Ix dq)&&(a5 ij vp vd fv mu 0x4e74a4a50 9 [] Iz dq))&&(a5 gc kt ln fs 528 561 11 [] Ja dv))&&(a5 kx yu zm gk 16 16 8 [] Jb em)))=AB:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma r5:(((((a5 gc kt ln fs 528 594 11 [4032] Jd dz)&&((a5 iv xk zi gk gl vi 8 [] Je dp)&&(a5 gc kt ln fs 528 562 11 [4032,fh] Jf du)))&&((((a5 ia td tv gk 528 561 8 [] Jg ff)&&(a5 ia td tv gk 16 16 8 [fh] Jh et))&&(a5 ia td tv gk 16 16 8 [ft,fh] Ji fc))&&(a5 ia td tv gk gl vi 8 [4032,ft,fh] Jj em)))&&((((a5 ia td tv gk ng 20017 8 [4032,ft,fl,fh] Jk dp)&&(a5 ig zj tj ib iz 0x94a51 8 [] Jl dq))&&(a5 iv xk zi gk 16 17 7 [] Jm ds))&&(a5 ni wr yz fr 528 563 9 [] Jn ds)))&&((((a5 kv xm 2684354561 vh 0 0 5 [] Jo a3)&&(a5 s4 xm 2684497921 ie 16 16 6 [] Jq a3))&&(a5 je xi zh fv gl ac9 8 [] Jr dx))&&(a5 je xi zh fv iz 0x84a52 8 [63] Js dz)))=AB:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q3:(((((((a5 je xi zh fv gf 0x23294a52 8 [63,fh] Jt a3)&&(a5 ni wr yz fr 16 16 9 [fm] Ju a3))&&(a5 gx rh ss fv 16 16 9 [] Jv ej))&&(a5 gx rh ss fv 16 16 9 [fh] Jw el))&&((((a5 gc kt ln fs 16 18 11 [4032,fl,fh,fk] Jz dw)&&(a5 gc kt ln fs 16 18 11 [4032,ft,fl,fh] Ka ds))&&(a5 gc kt ln fs 16 17 11 [4032,ft,fl,fh,fm] Kb dr))&&(a5 gc kt ln fs 16 17 11 [4032,ft,fl,fh,fm,fk] Kc dq)))&&((((a5 gc kt ln fs 16 18 11 [4032,ft,fl,fh,fm,fj,fk] Kd eb)&&(a5 gx rh ss fv gf 0x273a4a50 9 [] Ke dp))&&(a5 gc kt ln fs 16 17 11 [4032,ft,fl,fh,fq,fm,fj,fk] Kf dp))&&(a5 ld 50888778 ac3 iu 16 16 9 [] Kg ee)))&&((((a5 jo 59277312 673591296 gk ng 17970 7 [] Kh dp)&&(a5 ld 50888778 ac3 iu gl ac7 9 [fj] Ki em))&&(a5 s2 38654705698 2147639300 pw 0 0 4 [] Kk a3))&&(a5 kg ww zd gb iz 0x9ca70 8 [] Kl dx)))=AB:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q4:(((((((a5 og 33587498 aa5 ib 528 592 8 [] Km dx)&&(a5 tz 47278227754 2885839492 fz gl 0x148c670 10 [] Kn dx))&&(a5 gc kt ln fs 16 16 11 [4032,ft,fl,fh,fq,fp,fm,fj,fk] Ko dx))&&(a5 gw oq pl gi iz 0x8d294 13 [ft,fo] Kq ej))&&((((a5 ig zj tj ib ng 19026 9 [] Kr eh)&&(a5 ig zj tj ib 16 17 9 [fl] Ks el))&&(a5 fw jr kd gb gl 0x128ca50 9 [] Ku dp))&&(a5 gr ov pm fz 528 529 10 [] Kv dp)))&&((((a5 jk xh zg ib gl ac8 8 [] Kw du)&&(a5 jk xh zg ib kr 0x8c63294a52 8 [fl] Kx a3))&&(a5 ou 44048613376 673583104 ie 16 16 8 [] Kz eh))&&(a5 fw jr kd gb 16 16 9 [] La eh)))&&((((a5 mq yd zl ie 16 16 8 [] Lb ei)&&(a5 fw jr kd gb 16 16 9 [fl] Lc ef))&&(a5 fw jr kd gb 16 16 9 [] Ld dz))&&(a5 fw jr kd gb 16 17 9 [fo,fl,fh] Le ec)))=AB:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q5:(((((((a5 gr ov pm fz 16 16 10 [63,fp] Lg dr)&&(a5 gr ov pm fz 528 529 10 [fp,fk] Lh eb))&&(a5 gr ov pm fz 528 561 10 [fq,fp,fk] Li dq))&&(a5 fw jr kd gb iz 0x84a54 9 [] Lk dq))&&((((a5 fw jr kd gb 16 16 9 [] Ll ee)&&(a5 fw jr kd gb 16 16 9 [fj] Lm em))&&(a5 fw jr kd gb 16 16 9 [fp,fj] Ln eh))&&(a5 fw jr kd gb 16 16 9 [] Lp dw)))&&((((a5 fw jr kd gb mu 0x4a739ce31 9 [ft,fl,fh,fq,fp,fj,fk] Lq dt)&&(a5 gr ov pm fz 16 16 10 [63,fq,fp,fj,fk] Ls a3))&&(a5 jq wt aa4 fz 16 17 10 [] Lu ej))&&(a5 jq wt aa4 fz 16 16 10 [fh] Lv dr)))&&((((a5 gw oq pl gi 16 17 13 [63,ft,fo,fl,fh] Ly ey)&&(a5 kh wy 3295744 ie 16 16 8 [] Lz ed))&&(a5 fy jj ju fv 16 16 9 [] Ma ec))&&(a5 fy jj ju fv 16 16 9 [ft] Mb ej)))=AB:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma t0:(((((a5 fy jj ju fv 16 17 9 [ft,fh] Mc ey)&&((a5 fy jj ju fv 16 16 9 [] Md ef)&&(a5 fy jj ju fv 16 16 9 [fk] Me dt)))&&((((a5 fy jj ju fv 16 16 9 [] Mi ez)&&(a5 fy jj ju fv gl 0x13a5232 9 [fo] Mj fa))&&(a5 fy jj ju fv 16 17 9 [fo,fh] Mk ev))&&(a5 kg ww zd gb 16 16 9 [] Mm er)))&&((a5 kg ww zd gb mu 0x52948c652 9 [63] Mn dp)&&((a5 ol wm zn fz gl 0x1294e70 10 [] Mo ds)&&(a5 nj wx 3295748 iu iz 0xa5231 9 [] Mp fa))))&&((((a5 nj wx 3295748 iu 16 16 9 [fh] Mq ds)&&(a5 wk 64432931128 7556612 fr 16 16 10 [] Mr ds))&&(a5 ir xg zf gb iz 0xa4650 9 [] Mt dp))&&(a5 yi 9664233482 2149855233 ie 16 16 7 [] Mu dt)))=AB:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y7:(((((a5 ii tc tu fr gf 0x2969c653 11 [] Mv es)&&(a5 la 42500138 673325056 gk 528 627 8 [] Mw ea))&&((a5 ij vp vd fv 16 16 9 [] Mx et)&&(a5 ij vp vd fv gf 0x2339ce32 9 [ft] My er)))&&((a5 ij vp vd fv 16 17 9 [63,ft] Mz fc)&&(a5 ij vp vd fv kr 0x9ce74a5232 9 [63,4032,ft] Na dp)))&&((a5 ac2 50888714 136589313 ie 16 16 7 [] Nb du)&&((a5 ii tc tu fr gl 0x16a4653 11 [fq,fm] Nd em)&&(a5 ii tc tu fr gl 0x16a4a53 11 [fq,fp,fm] Nf ee))))=AB:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p4:(((((((a5 yf 12884934922 2147508868 ie ng 19057 8 [] Nh er)&&(a5 pb 9714532426 2284061313 iu gl 0x15ac632 10 [] Ni ea))&&(a5 gy py oh ic 16 16 11 [] Nk ed))&&(a5 sl 50856256 341050496 gk 0 0 7 [] Nl en))&&((((a5 gy py oh ic jn 0x236b52918ca52 11 [fo] Nn ee)&&(a5 gy py oh ic gf 0x2738c652 11 [fo,fl] No ex))&&(a5 gq ml oe fs gf 0x27294a53 12 [] Nu eg))&&(a5 xv 22565355856 341050373 iu 16 16 9 [] Nv eu)))&&((((a5 jk xh zg ib 16 16 9 [] Nw dp)&&(a5 ir xg zf gb 16 16 9 [] Nx dz))&&(a5 gq ml oe fs gf 0x2d294a73 12 [fo] Ny eu))&&(a5 ll 14008975370 2348810245 gk 16 16 8 [] Nz ea)))&&((((a5 gq ml oe fs gl 0x139ce74 12 [fo,fh] Oa ei)&&(a5 oo 48343548264 tj fr 16 16 10 [] Oc dv))&&(a5 gq ml oe fs gl 0x1194a73 12 [63,fo,fh] Od ek))&&(a5 jp 59244650 aa9 gb gl ac9 8 [] Of dp)))=AB:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p5:(((((((a5 jp 59244650 aa9 gb 16 17 8 [fp] Og du)&&(a5 tk 42467328 673188480 vh 0 0 3 [] Oh a3))&&(a5 gg lg me fr 528 528 10 [] Oj dt))&&(a5 gg lg me fr 528 561 10 [fo] Ok dz))&&((((a5 gx rh ss fv 16 16 9 [] Ol fa)&&(a5 ir xg zf gb iz 0x8c650 8 [] On dq))&&(a5 gg lg me fr 16 17 10 [4032,fo,fh] Op eb))&&(a5 gg lg me fr 16 16 10 [4032,fo,fh,fq] Oq ee)))&&((((a5 gg lg me fr 16 16 10 [4032,fo,fh,fq,fj] Ot du)&&(a5 gg lg me fr 16 16 10 [4032,fo,fl,fh,fq,fj] Ou dr))&&(a5 im wu yx fv gf 0x254a5252 9 [] Ov ez))&&(a5 gg lg me fr 16 16 10 [4032,fo,fl,fh,fq,fj,fk] Ox ds)))&&((((a5 gg lg me fr 16 16 10 [4032,fo,fl,fh,fq,fm,fj,fk] Oy dp)&&(a5 nn xw zk fr 16 17 10 [] Pa eg))&&(a5 nn xw zk fr 16 16 10 [fo] Pb dy))&&(a5 jf vo ux fz 16 16 10 [] Pc ed)))=AB:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p6:(((((((a5 jf vo ux fz 528 528 10 [] Pd dv)&&(a5 jf vo ux fz 16 17 10 [4032,fo] Pe ee))&&(a5 jf vo ux fz 16 18 10 [4032,fo,fl] Pf ea))&&(a5 xy 18303942738 2415998081 iu 16 16 9 [] Pi eo))&&((((a5 xr 22598909970 2483122181 fv 16 16 9 [] Pj eo)&&(a5 L3 25166192 878140421 ac5 16 16 10 [] Pk eg))&&(a5 wp 47244673280 2147641984 gk 16 17 6 [] Pl dp))&&(a5 ab0 50888730 409284609 fv ng 18001 8 [] Pm dw)))&&((((a5 wq 48335192424 738351621 fr iz 0x94a52 10 [] Pq dz)&&(a5 gy py oh ic iz 0x9ca73 11 [] Ps ep))&&(a5 gy py oh ic 16 16 11 [fq,fj] Pt ec))&&(a5 gy py oh ic 16 16 11 [fq,fj,fk] Pu ev)))&&((((a5 gy py oh ic 16 16 11 [fq,fm,fj,fk] Pv et)&&(a5 St 59277674 741767813 tw 16 16 12 [] Px dw))&&(a5 wn 47287140650 2888985220 ur 16 16 12 [] Py dv))&&(a5 ol wm zn fz 16 16 10 [] Pz dt)))=AB:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p7:(((((((a5 gj lx mw gm 528 528 10 [] Qc dq)&&(a5 gj lx mw gm 528 528 10 [fj] Qd ds))&&(a5 gj lx mw gm 528 561 10 [fm,fj] Qe dp))&&(a5 gj lx mw gm 16 16 10 [fp,fm,fj] Qf du))&&((((a5 gj lx mw gm 16 16 10 [fl,fp,fm,fj] Qg dr)&&(a5 gj lx mw gm 16 16 10 [fl,fp,fm,fj,fk] Qh dw))&&(a5 gj lx mw gm 16 17 10 [ft,fl,fp,fm,fj,fk] Qi dt))&&(a5 gj lx mw gm 16 16 10 [ft,fo,fl,fp,fm,fj,fk] Qj dv)))&&((((a5 fy jj ju fv 16 16 8 [] Qk dq)&&(a5 fy jj ju fv 16 17 8 [fj] Ql dp))&&(a5 fy jj ju fv gl 0x118ce72 8 [fp,fj] Qm dr))&&(a5 fy jj ju fv 0 0 8 [fp,fj,fk] Qn dz)))&&((((a5 fy jj ju fv 16 16 8 [fh,fp,fj,fk] Qo ds)&&(a5 fy jj ju fv gl 0x1394a52 8 [fh,fp,fm,fj,fk] Qp a3))&&(a5 gj lx mw gm gf 0x2518c652 10 [4032,ft,fo,fl,fp,fm,fj,fk] Qq dz))&&(a5 wc 16810008 469848069 nv 16 16 7 [] Qs eb)))=AB:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma p8:(((((((a5 ab8 vr 204734981 nv 16 16 7 [] Qt dx)&&(a5 gv ro nt gu ng 19026 10 [] Qu dx))&&(a5 gv ro nt gu 528 627 10 [63] Qv dv))&&(a5 gv ro nt gu 528 561 10 [63,4032] Qw dt))&&((((a5 gv ro nt gu 528 561 10 [63,4032,fo] Qx dw)&&(a5 gv ro nt gu 16 17 10 [63,4032,ft,fo] Qy ds))&&(a5 gv ro nt gu 16 19 10 [63,4032,ft,fo,fm] Qz dq))&&(a5 gv ro nt gu 528 627 10 [63,4032,ft,fo,fm,fj] Ra du)))&&((((a5 gv ro nt gu 16 17 10 [63,4032,ft,fo,fl,fm,fj] Rb dy)&&(a5 gv ro nt gu kr 0xa52949d294 10 [63,4032,ft,fo,fl,fm,fj,gp] Rc a3))&&(a5 gh nh lp ga 528 530 12 [] Rd dv))&&(a5 gh nh lp ga 528 531 12 [4032] Re dw)))&&((((a5 gh nh lp ga 16 19 12 [4032,ft] Rf eb)&&(a5 gh nh lp ga 528 594 12 [4032,ft,fq] Rg ds))&&(a5 gh nh lp ga ng 20051 12 [4032,ft,fq,fm] Rh dq))&&(a5 gh nh lp ga 16 17 12 [4032,ft,fq,fm,fj] Ri dy)))=AB:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma L1:((((a5 gh nh lp ga 16 18 12 [4032,ft,fq,fm,fj,gp] Rj dr)&&(a5 gh nh lp ga 16 18 12 [4032,ft,fq,fm,fj,gp,fk] Rk dx))&&(a5 gh nh lp ga 16 18 12 [63,4032,ft,fq,fm,fj,gp,fk] Rl du))&&((a5 gh nh lp ga 16 18 12 [63,4032,ft,fl,fq,fp,fm,fj,gp,fk] Rn dt)&&(a5 nl xf ze ky 528 529 11 [4032] Rq a3)))=AB:=by decide +kernel
lemma s0:U od ex 7:=d9 (N (I (I j4))) a4 (I (I p9))
lemma s1:U od ed 7:=Z (N (I (I (I b8)))) s0
lemma g5:U ke ec 7:=Z (O (I (I (I b8)))) s1
set_option maxHeartbeats 0 in
lemma q2G:a5 mq yd zl ie 0 0 8 [] Yd eo=AB:=by decide +kernel
lemma Ez:U mq eo 8:=d9 (O (I (I j4))) a4 q2G
lemma q2H:U lk ec 8:=Z (N (F (I (I b8)))) Ez
lemma Z1:U jd dx 6:=d9 (N (F (I j4))) a4 (F (I p9))
lemma z4:U jd dq 6:=Z (O (F (I (I b8)))) Z1
lemma E5:U mz dy 6:=Z (N (H (I (I b8)))) z4
lemma P7:U jz dw 6:=Z (O (H (I (I b8)))) E5
lemma Yg:U xu dt 6:=Z (N (E (I (I b8)))) P7
lemma Ek:U ow dt 6:=Z (O (E (I (I b8)))) Yg
lemma El:U jm dt 6:=Z (N (I (F (I b8)))) Ek
lemma r6:U ik dp 4:=d9 (O (F (I j4))) a4 (H (I p9))
lemma Em:U sj dt 4:=Z (O (I (F (I b8)))) r6
lemma q2l:U 3272343552 eb 4:=Z (N (F (F (I b8)))) Em
lemma q6:d0 iq 5:=t1 (N (H (I j4))) a4 (E (I p9))
lemma En:d0 wd 5:=d5 (Z (O (F (F (I b8)))) (a7 q6))
lemma I0:d0 pv 5:=d5 (Z (N (H (F (I b8)))) (a7 En))
lemma I1:d0 ab1 5:=d5 (Z (O (H (F (I b8)))) (a7 I0))
lemma I2:d0 jz 5:=d5 (Z (N (E (F (I b8)))) (a7 I1))
lemma Xn:U mb fe 8:=d9 (O (H (I j4))) (G (b9 (O (E (F (I b8)))) El) (G (b9 (N (I (H (I b8)))) q2l) (G (a6 4023 I2) a4))) (I (F p9))
lemma O4:U jc eg 8:=Z (O (I (H (I b8)))) Xn
lemma Eo:U jc ek 8:=Z (N (F (H (I b8)))) O4
lemma I3:U it ek 8:=Z (O (F (H (I b8)))) Eo
lemma q2m:U lh ec 8:=Z (N (H (H (I b8)))) I3
lemma y8:d0 iw 5:=t1 (N (E (I j4))) a4 (F (F p9))
lemma Ep:d0 jy 5:=d5 (Z (O (H (H (I b8)))) (a7 y8))
lemma B8:d0 mr 5:=d5 (Z (N (E (H (I b8)))) (a7 I0))
lemma y9:d0 jx 5:=d5 (Z (O (E (H (I b8)))) (a7 B8))
set_option maxHeartbeats 0 in
lemma q2j:a5 fw jr kd gb gl 0x14a4632 10 [] Wr ec=AB:=by decide +kernel
lemma q2n:U fw ec 10:=d9 (b5 (I (I b4)) (I (I (I f0)))) (G g5 (G q2H (G q2m (G (a6 2043 Ep) (G (a6 2043 y9) a4))))) q2j
lemma Xo:U fw ep 10:=Z (N (I (E (I b8)))) q2n
lemma q2o:U rb ep 11:=d9 (O (E (I j4))) (G Xo a4) (H (F p9))
lemma q2p:U rb ec 11:=Z (O (I (E (I b8)))) q2o
lemma q2q:V gw ec 13 []:=b7 (b5 (N (F (I b4))) (F (I (I f0)))) (G q2p a4) (E (F p9))
lemma O5:U sr dp 4:=Z (N (F (E (I b8)))) r6
lemma O6:U mv dq 4:=Z (O (F (E (I b8)))) O5
lemma O7:U so dq 4:=d9 (N (I (F j4))) a4 (I (H p9))
lemma O8:U ix ea 7:=d9 (O (I (F j4))) (G (b9 (N (H (E (I b8)))) O6) (G (b9 (N (H (E (I b8)))) O7) a4)) (F (H p9))
lemma Xp:U xz ei 7:=Z (O (H (E (I b8)))) O8
lemma q2r:U mo ef 7:=Z (N (E (E (I b8)))) Xp
lemma Xq:U lf dq 6:=d9 (N (F (F j4))) (G O7 a4) (H (H p9))
lemma Y5:U tf dp 6:=Z (O (E (E (I b8)))) Xq
lemma x0:U io dp 6:=Z (N (I (I (F b8)))) Y5
lemma Eq:U o3 dp 6:=Z (O (I (I (F b8)))) x0
lemma Er:U lv dp 4:=Z (N (F (I (F b8)))) O5
lemma Es:U ts dv 4:=d9 (O (F (F j4))) a4 (E (H p9))
lemma x3:U kq dw 4:=Z (O (F (I (F b8)))) Es
lemma E0:U su dr 4:=Z (N (H (I (F b8)))) x3
lemma O9:U vs dt 4:=Z (O (H (I (F b8)))) E0
lemma Et:U vn dx 4:=Z (N (E (I (F b8)))) O9
lemma Eu:U ms er 8:=d9 (N (H (F j4))) (G (b9 (O (E (I (F b8)))) Eq) (G (b9 (O (E (I (F b8)))) Er) (G (b9 (N (I (F (F b8)))) Et) a4))) (I (E p9))
lemma q2s:U 46182346752 ef 8:=Z (O (I (F (F b8)))) Eu
lemma Xr:U ke eh 7:=Z (N (F (F (F b8)))) g5
lemma P0:U mj es 7:=Z (O (F (F (F b8)))) Xr
lemma q2t:V gz es 9 []:=b7 (b5 (O (F (I b4))) (H (I (I f0)))) (G P0 a4) (F (E p9))
lemma Xs:U od ev 7:=Z (N (H (F (F b8)))) P0
lemma q2u:V gz ev 9 [fl]:=b7 (b5 (O (F (I b4))) (E (I (I f0)))) (G Xs a4) (H (E p9))
lemma E1:U mi dr 6:=Z (O (H (F (F b8)))) z4
lemma E2:U jt dp 6:=Z (N (E (F (F b8)))) E1
lemma P1:U mh ds 6:=Z (O (E (F (F b8)))) E2
lemma B9:U pc dp 4:=Z (N (I (H (F b8)))) E0
lemma Xt:U 183040 ds 4:=Z (O (I (H (F b8)))) B9
lemma Ev:U vy dp 4:=Z (N (F (H (F b8)))) O9
lemma Xu:U ab7 ds 4:=Z (O (F (H (F b8)))) Ev
lemma Y6:U pd ds 4:=Z (N (H (H (F b8)))) E0
lemma Y7:U s6 ds 4:=Z (O (H (H (F b8)))) O9
lemma Y8:U rg dp 4:=d9 (O (H (F j4))) a4 (E (E p9))
lemma Y9:U yp ds 4:=Z (N (E (H (F b8)))) Y8
set_option maxHeartbeats 0 in
lemma q2k:a5 gz yw vx pu gf 0x294a5292 9 [ft,fl] Xc ds=AB:=by decide +kernel
lemma q2v:V gz ds 9 [ft,fl]:=b7 (b5 (O (F (I b4))) (I (F (I f0)))) (G P1 (G Xt (G Xu (G Y6 (G Y7 (G Y9 a4)))))) q2k
lemma q2w:V gz ds 9 [fl]:=c5 ft (O (E (H (F b8)))) q2u (c4 (N (I (E (F b8)))) q2v)
lemma q2x:V gz ds 9 []:=c5 fl (O (I (E (F b8)))) q2t (c4 (N (F (E (F b8)))) q2w)
lemma Ew:U gz ds 9:=i7 q2x
lemma P2:U gz dv 9:=Z (O (F (E (F b8)))) Ew
lemma Z0:U lq dt 9:=Z (N (H (E (F b8)))) P2
lemma Xv:U jq dt 10:=d9 (b5 (N (H (I b4))) (F (F (I f0)))) (G Z0 a4) (I (I q0))
lemma Xw:U vw dt 10:=d9 (N (E (F j4))) (G Z0 a4) (F (I q0))
lemma Xx:U kc ed 8:=Z (O (H (E (F b8)))) I3
lemma q2y:V fx ed 10 []:=b7 (b5 (O (H (I b4))) (H (F (I f0)))) (G Xx a4) (H (I q0))
lemma Ex:U jy dt 6:=Z (N (E (E (F b8)))) Y5
lemma P3:U jb dt 6:=Z (O (E (E (F b8)))) Ex
lemma Xy:U yg dx 6:=Z (N (I (I (H b8)))) P3
lemma Ey:U ad1 dx 4:=Z (O (I (I (H b8)))) O9
lemma Xz:U ac0 dx 4:=Z (N (F (I (H b8)))) Ey
lemma C0:U ip ea 8:=d9 (O (E (F j4))) (G (b9 (O (F (I (H b8)))) Xy) (G (b9 (O (F (I (H b8)))) Xz) a4)) (E (I q0))
lemma q2z:U kc ea 8:=Z (N (H (I (H b8)))) C0
lemma q2A:U gn ea 9:=d9 (b5 (N (E (I b4))) (E (F (I f0)))) (G q2z a4) (I (F q0))
lemma q2B:V fx ea 10 [fo]:=b7 (b5 (O (H (I b4))) (I (H (I f0)))) (G q2A a4) (F (F q0))
lemma q2C:U kc ew 8:=Z (O (H (I (H b8)))) C0
lemma q2D:V fx ew 10 [63,fo]:=b7 (b5 (O (H (I b4))) (F (H (I f0)))) (G q2C a4) (H (F q0))
lemma Ya:U ip ee 8:=Z (N (E (I (H b8)))) I3
lemma q2E:V fx ee 10 [63,fo,fh]:=b7 (b5 (O (H (I b4))) (H (H (I f0)))) (G Ya a4) (E (F q0))
lemma q2F:U aa1 ds 7:=d9 (N (I (H j4))) (G P1 a4) (I (H q0))
lemma Yb:U aa3 dv 7:=Z (O (E (I (H b8)))) q2F
lemma z3:d0 io 5:=d5 (Z (N (I (F (H b8)))) (a7 y8))
lemma P4:d0 jt 5:=d5 (Z (O (I (F (H b8)))) (a7 q6))
lemma x7:d0 jl 7:=t1 (O (I (H j4))) (G z3 (G y8 (G P4 (G q6 a4)))) (F (H q0))
lemma E3:d0 js 7:=d5 (Z (N (F (F (H b8)))) (a7 x7))
lemma I4:d0 ot 5:=d5 (Z (O (F (F (H b8)))) (a7 z3))
lemma P5:d0 kp 5:=d5 (Z (N (H (F (H b8)))) (a7 B8))
lemma E4:d0 ko 5:=d5 (Z (O (H (F (H b8)))) (a7 q6))
lemma T9:d0 lf 5:=d5 (Z (N (E (F (H b8)))) (a7 Ep))
lemma B3:d0 oy 5:=d5 (Z (O (E (F (H b8)))) (a7 T9))
lemma L6:d0 tm 5:=d5 (Z (N (I (H (H b8)))) (a7 B3))
lemma U0:d0 oj 6:=t1 (N (F (H j4))) (G L6 a4) (H (H q0))
lemma C9:d0 ph 6:=d5 (Z (O (I (H (H b8)))) (a7 U0))
lemma B4:d0 kl 6:=d5 (Z (N (F (H (H b8)))) (a7 C9))
lemma D0:d0 nf 5:=d5 (Z (O (F (H (H b8)))) (a7 I1))
lemma w8:d0 mf 5:=d5 (Z (N (H (H (H b8)))) (a7 D0))
lemma G5:d0 oc 5:=d5 (Z (O (H (H (H b8)))) (a7 w8))
lemma Br:d0 uw 6:=t1 (O (F (H j4))) (G G5 (G w8 a4)) (E (H q0))
lemma Bs:d0 uh 6:=d5 (Z (N (E (H (H b8)))) (a7 Br))
lemma B5:d0 im 8:=t1 (b5 (O (E (I b4))) (E (H (I f0)))) (G E3 (G I4 (G P5 (G E4 (G B4 (G Bs a4)))))) (I (E q0))
lemma D1:d0 kc 7:=d5 (Z (O (E (H (H b8)))) (a7 x7))
lemma G6:d0 ip 7:=d5 (Z (N (I (E (H b8)))) (a7 x7))
lemma hH:V fx ex 10 [63,fo,fl,fh]:=b7 (b5 (O (H (I b4))) (I (E (I f0)))) (G (b9 (O (I (E (H b8)))) Yb) (G (a6 3581 B5) (G (a6 3581 B4) (G (a6 3581 D1) (G (a6 3581 G6) a4))))) (F (E q0))
lemma U1:d0 nx 6:=t1 (N (H (H j4))) (G w8 a4) (H (E q0))
lemma hJ:d0 52626197617 6:=d5 (Z (N (F (E (H b8)))) (a7 U1))
lemma L7:d0 rn 6:=d5 (Z (O (F (E (H b8)))) (a7 hJ))
lemma Bt:d0 kk 6:=d5 (Z (N (H (E (H b8)))) (a7 L7))
set_option maxHeartbeats 0 in
lemma eP:a5 fx ja ji fr gf 0x2739c652 10 [63,4032,fo,fl,fh] Hp dq=AB:=by decide +kernel
lemma hQ:V fx dq 10 [63,4032,fo,fl,fh]:=b7 (b5 (O (H (I b4))) (F (E (I f0)))) (G (a6 3583 D1) (G (a6 3583 G6) (G (a6 3583 B5) (G (a6 3583 Bt) (G (a6 3583 B4) (G (a6 3583 Bs) a4)))))) eP
lemma hU:V fx dq 10 [63,fo,fl,fh]:=c5 4032 (O (H (E (H b8)))) hH (c4 (N (E (E (H b8)))) hQ)
lemma hV:V fx dq 10 [63,fo,fh]:=c5 fl (O (E (E (H b8)))) q2E (c4 (N (I (I (E b8)))) hU)
lemma hW:V fx dq 10 [63,fo]:=c5 fh (O (I (I (E b8)))) q2D (c4 (N (F (I (E b8)))) hV)
lemma hX:V fx dq 10 [fo]:=c5 63 (O (F (I (E b8)))) q2B (c4 (N (H (I (E b8)))) hW)
lemma hY:V fx dq 10 []:=c5 fo (O (H (I (E b8)))) q2y (c4 (N (E (I (E b8)))) hX)
lemma hZ:U js ef 8:=Z (O (E (I (E b8)))) C0
lemma iA:V fx ef 10 [fj]:=b7 (b5 (O (H (I b4))) (H (E (I f0)))) (G hZ a4) (E (E q0))
lemma Rs:U jl el 8:=Z (N (I (F (E b8)))) C0
lemma iB:V fx el 10 [fo,fj]:=b7 (b5 (O (H (I b4))) (E (E (I f0)))) (G Rs a4) (I (I q1))
lemma Rt:U js ej 8:=Z (O (I (F (E b8)))) C0
lemma iC:V fx ej 10 [63,fo,fj]:=b7 (b5 (O (H (I b4))) (I (I (F f0)))) (G Rt a4) (F (I q1))
lemma iD:U js eh 8:=Z (N (F (F (E b8)))) O4
lemma iE:V fx eh 10 [63,fo,fh,fj]:=b7 (b5 (O (H (I b4))) (F (I (F f0)))) (G iD a4) (H (I q1))
lemma L8:U nf dv 6:=Z (O (F (F (E b8)))) Z1
lemma Bu:U iq dv 6:=Z (N (H (F (E b8)))) L8
lemma Ru:U uc dp 7:=d9 (O (H (H j4))) (G E2 a4) (E (I q1))
lemma iH:U kk dv 7:=Z (O (H (F (E b8)))) Ru
lemma iI:V fx ey 10 [63,fo,fl,fh,fj]:=b7 (b5 (O (H (I b4))) (H (I (F f0)))) (G (b9 (N (E (F (E b8)))) Bu) (G (b9 (N (E (F (E b8)))) iH) (G (a6 2045 B5) (G (a6 2045 B4) a4)))) (I (F q1))
lemma L9:U ik dr 4:=Z (O (E (F (E b8)))) r6
lemma M0:U rl dr 4:=Z (N (I (H (E b8)))) r6
lemma iJ:U xj dr 6:=d9 (N (E (H j4))) (G M0 (G (a6 2047 z3) a4)) (F (F q1))
lemma Rv:d0 pa 5:=d5 (Z (O (I (H (E b8)))) (a7 y8))
lemma Bv:d0 sw 6:=t1 (O (E (H j4))) (G Rv a4) (H (F q1))
lemma Rw:U jh dr 8:=d9 (N (I (E j4))) (G L9 (G M0 (G iJ (G (a6 2047 Bv) a4)))) (E (F q1))
lemma B6:d0 mx 5:=d5 (Z (N (F (H (E b8)))) (a7 D0))
lemma U2:d0 jb 5:=d5 (Z (O (F (H (E b8)))) (a7 y8))
lemma Bw:d0 gn 8:=t1 (b5 (N (E (I b4))) (E (I (F f0)))) (G D1 (G B6 (G U2 (G y8 (G Bt (G Bv a4)))))) (I (H q1))
set_option maxHeartbeats 0 in
lemma eQ:a5 fx ja ji fr gl 0x158c652 10 [63,4032,fo,fl,fh,fj] Ia dr=AB:=by decide +kernel
lemma iK:V fx dr 10 [63,4032,fo,fl,fh,fj]:=b7 (b5 (O (H (I b4))) (I (F (F f0)))) (G (a6 2047 E3) (G (a6 2047 x7) (G Rw (G (a6 2047 Bw) (G M0 a4))))) eQ
lemma iM:V fx dr 10 [63,fo,fl,fh,fj]:=c5 4032 (N (H (H (E b8)))) iI (c4 (O (H (H (E b8)))) iK)
lemma iN:V fx dr 10 [63,fo,fh,fj]:=c5 fl (N (E (H (E b8)))) iE (c4 (O (E (H (E b8)))) iM)
lemma iO:V fx dr 10 [63,fo,fj]:=c5 fh (N (I (E (E b8)))) iC (c4 (O (I (E (E b8)))) iN)
lemma iP:V fx dr 10 [fo,fj]:=c5 63 (N (F (E (E b8)))) iB (c4 (O (F (E (E b8)))) iO)
lemma iQ:V fx dr 10 [fj]:=c5 fo (N (H (E (E b8)))) iA (c4 (O (H (E (E b8)))) iP)
lemma Rx:U mx ds 6:=Z (N (E (E (E b8)))) z4
lemma Bx:U vc ds 6:=Z (O (E (E (E b8)))) E1
lemma Ry:U iq ds 6:=Z (N (I (I (I a8)))) E2
lemma By:U nz ds 9:=d9 (O (I (E j4))) (G Rx (G Bx (G P1 (G Ry (G Y9 a4))))) (F (H q1))
lemma D2:U jm dp 6:=Z (O (I (I (I a8)))) Ek
lemma Rz:U jx dp 6:=Z (N (F (I (I a8)))) D2
lemma U3:U li dp 7:=d9 (N (F (E j4))) (G Rz (G r6 (G Er a4))) (H (H q1))
lemma U4:U kk ds 7:=Z (O (F (I (I a8)))) U3
lemma U5:U tg dp 4:=Z (N (H (I (I a8)))) O7
lemma G7:U lz dp 4:=Z (O (H (I (I a8)))) U5
lemma Bz:U ui ds 4:=Z (N (E (I (I a8)))) G7
lemma M1:d0 mm 5:=d5 (Z (O (E (I (I a8)))) (a7 z3))
lemma iR:V fx ds 10 [fj,fk]:=b7 (b5 (O (H (I b4))) (F (F (F f0)))) (G By (G (a6 3839 E3) (G U4 (G (a6 3839 G6) (G Bz (G (a6 3839 M1) a4)))))) (E (H q1))
lemma iS:U mm dp 6:=Z (N (I (F (I a8)))) x0
lemma Sa:U pa dp 6:=Z (O (I (F (I a8)))) x0
lemma Sb:U yl dp 4:=Z (N (F (F (I a8)))) r6
lemma iT:U xd dp 7:=d9 (O (F (E j4))) (G Sb (G r6 a4)) (I (E q1))
lemma Ca:U jh dp 9:=d9 (N (H (E j4))) (G Eq (G x0 (G iS (G Sa (G iT a4))))) (F (E q1))
lemma U6:U rf dp 7:=d9 (O (H (E j4))) (G x0 a4) (H (E q1))
lemma U7:U lj dq 7:=Z (O (F (F (I a8)))) U6
lemma Sc:U kl dp 7:=Z (N (H (F (I a8)))) U7
lemma Sd:U s6 dp 4:=Z (O (H (F (I a8)))) E0
lemma iU:V fx dp 10 [fm,fj,fk]:=b7 (b5 (O (H (I b4))) (H (F (F f0)))) (G Ca (G E2 (G (a6 3967 D1) (G Sc (G Sd (G (a6 3967 q6) a4)))))) (E (E q1))
lemma Se:U jh dz 9:=Z (N (E (F (I a8)))) Ca
lemma iV:V fx dz 10 [fp,fm,fj,fk]:=b7 (b5 (O (H (I b4))) (E (F (F f0)))) (G Se a4) (I (I q2))
lemma iW:U jh dx 8:=Z (O (E (F (I a8)))) Rw
lemma eR:a5 fx ja ji fr gf 0x2948c652 10 [fh,fp,fm,fj,fk] Ij dx=AB:=by decide +kernel
lemma iX:V fx dx 10 [fh,fp,fm,fj,fk]:=b7 (b5 (O (H (I b4))) (I (H (F f0)))) (G (a6 4094 x7) (G (a6 4094 G6) (G iW (G (a6 4094 Bw) (G (a6 4094 B6) (G (a6 4094 q6) a4)))))) eR
lemma iY:V gn ed 9 []:=b7 (b5 (N (E (I b4))) (F (H (F f0)))) (G Xx a4) (F (I q2))
lemma M2:U jb ds 6:=Z (N (I (H (I a8)))) P3
lemma Cb:U iw ds 6:=Z (O (I (H (I a8)))) x0
lemma Cc:U gn ds 9:=d9 (b5 (N (E (I b4))) (H (H (F f0)))) (G Bx (G M2 (G Cb (G U4 (G (a6 3839 D1) (G Bz a4)))))) (H (I q2))
lemma iZ:V gn ez 9 [fj]:=v8 [fj] (b9 (N (F (H (I a8)))) Cc)
lemma Sf:U ua ef 8:=Z (O (F (H (I a8)))) Eu
lemma jA:V gn ef 9 [fm,fj]:=b7 (b5 (N (E (I b4))) (E (H (F f0)))) (G Sf a4) (E (I q2))
lemma U8:U 845 dq 4:=d9 (N (E (E j4))) a4 (I (F q2))
lemma Sg:U ab9 dq 4:=Z (N (H (H (I a8)))) Ev
lemma U9:U jd ea 7:=d9 (O (E (E j4))) (G (b9 (N (H (E (I b8)))) U8) (G (b9 (N (H (E (I b8)))) Sg) (G (b9 (O (F (I (H b8)))) Xz) a4))) (F (F q2))
lemma jB:U kp fd 7:=Z (O (H (H (I a8)))) U9
lemma jC:U ua fd 8:=d9 (N (I (I j5))) (G jB a4) (H (F q2))
lemma jD:V gn fd 9 [fm,fj,fk]:=b7 (b5 (N (E (I b4))) (I (E (F f0)))) (G jC a4) (E (F q2))
lemma Sh:U kp dt 6:=Z (N (E (H (I a8)))) Yg
set_option maxHeartbeats 0 in
lemma eS:a5 gn os pp fv ng 20050 9 [fp,fm,fj,fk] Ir dt=AB:=by decide +kernel
lemma jE:V gn dt 9 [fp,fm,fj,fk]:=b7 (b5 (N (E (I b4))) (F (E (F f0)))) (G Sh (G P3 (G (a6 4087 B6) a4))) eS
lemma jF:V gn dt 9 [fm,fj,fk]:=c5 fp (O (E (H (I a8)))) jD (c4 (N (I (E (I a8)))) jE)
lemma jG:V gn dt 9 [fm,fj]:=c5 fk (O (I (E (I a8)))) jA (c4 (N (F (E (I a8)))) jF)
lemma jH:V gn dt 9 [fj]:=c5 fm (O (F (E (I a8)))) iZ (c4 (N (H (E (I a8)))) jG)
lemma jI:V gn dt 9 []:=c5 fj (O (H (E (I a8)))) iY (c4 (N (E (E (I a8)))) jH)
lemma Si:U gn dt 9:=i7 jI
lemma jJ:V fx dt 10 [63,fh,fp,fm,fj,fk]:=b7 (b5 (O (H (I b4))) (H (E (F f0)))) (G Si a4) (I (H q2))
lemma Cd:U nz dv 9:=Z (O (E (E (I a8)))) By
lemma jK:V fx dv 10 [63,fo,fh,fp,fm,fj,fk]:=b7 (b5 (O (H (I b4))) (E (E (F f0)))) (G Cd a4) (F (H q2))
lemma jL:d0 o3 5:=d5 (Z (N (I (I (F a8)))) (a7 y8))
set_option maxHeartbeats 0 in
lemma eT:a5 fx ja ji fr th 0x9ce94a529494a52 10 [63,4032,fo,fh,fp,fm,fj,fk] Iu a3=AB:=by decide +kernel
lemma jM:V fx a3 10 [63,4032,fo,fh,fp,fm,fj,fk]:=b7 (b5 (O (H (I b4))) (I (I (H f0)))) (G (a7 x7) (G (a7 E3) (G (a7 G6) (G (a7 D1) (G (a7 M1) (G (a7 y8) (G (a7 jL) (G (a7 I4) (G (a7 q6) (G (a7 B6) (G (a7 Bt) (G (a7 B4) a4)))))))))))) eT
lemma jN:V fx a3 10 [63,fo,fh,fp,fm,fj,fk]:=c5 4032 (O (I (I (F a8)))) jK (c4 (N (F (I (F a8)))) jM)
lemma jO:V fx a3 10 [63,fh,fp,fm,fj,fk]:=c5 fo (O (F (I (F a8)))) jJ (c4 (N (H (I (F a8)))) jN)
lemma jP:V fx a3 10 [fh,fp,fm,fj,fk]:=c5 63 (O (H (I (F a8)))) iX (c4 (N (E (I (F a8)))) jO)
lemma jQ:V fx a3 10 [fp,fm,fj,fk]:=c5 fh (O (E (I (F a8)))) iV (c4 (N (I (F (F a8)))) jP)
lemma jR:V fx a3 10 [fm,fj,fk]:=c5 fp (O (I (F (F a8)))) iU (c4 (N (I (E (I a8)))) jQ)
lemma jS:V fx a3 10 [fj,fk]:=c5 fm (N (F (F (F a8)))) iR (c4 (O (F (F (F a8)))) jR)
lemma jT:V fx a3 10 [fj]:=c5 fk (N (H (F (F a8)))) iQ (c4 (O (H (F (F a8)))) jS)
lemma jU:V fx a3 10 []:=c5 fj (N (E (F (F a8)))) hY (c4 (N (E (E (I a8)))) jT)
lemma D3:d0 fx 10:=d5 (i7 jU)
lemma jV:V gw ef 13 [ft]:=b7 (b5 (N (F (I b4))) (F (I (H f0)))) (G q2r (G q2s (G (b9 (O (E (F (F a8)))) Xv) (G (b9 (O (E (F (F a8)))) Xw) (G (a6 2039 D3) (G (b9 (O (E (F (F a8)))) P3) a4)))))) (H (H q2))
lemma D4:U ku dr 4:=Z (N (I (H (F a8)))) r6
lemma Sj:U ku dq 4:=Z (O (I (H (F a8)))) D4
lemma Sk:U kh ew 8:=d9 (O (I (I j5))) (G (b9 (N (F (H (F a8)))) Sj) a4) (E (H q2))
lemma jW:U ou ej 8:=Z (O (F (H (F a8)))) Sk
lemma Ce:U kh ej 8:=Z (N (H (H (F a8)))) Sk
lemma jX:U po dq 6:=Z (O (H (H (F a8)))) z4
lemma Cf:U pt dq 6:=Z (N (E (H (F a8)))) E1
lemma jY:U 562434048 dt 4:=Z (O (E (H (F a8)))) x3
lemma Cg:U we dy 4:=Z (N (I (E (F a8)))) jY
lemma Sl:U pn dq 4:=Z (O (I (E (F a8)))) Cg
lemma Sm:U ab3 dp 4:=Z (N (F (E (F a8)))) x3
lemma Sn:U 58240 dq 4:=Z (O (F (E (F a8)))) Sm
lemma Ch:U wh dq 4:=Z (N (H (E (F a8)))) Ey
lemma So:U 45760 dq 4:=Z (O (H (E (F a8)))) E0
lemma G8:U lc dq 8:=d9 (N (F (I j5))) (G jX (G Cf (G Sl (G Sn (G Ch (G So a4)))))) (I (E q2))
lemma Ci:U kf dw 8:=Z (N (E (E (F a8)))) G8
lemma M3:U vq dv 8:=Z (O (E (E (F a8)))) Ci
lemma jZ:U ox dv 8:=Z (N (I (I (H a8)))) M3
lemma kA:U 183084 dv 6:=Z (O (I (I (H a8)))) E2
lemma Sp:U 149796 dv 4:=Z (N (F (I (H a8)))) Es
lemma eU:a5 og 33587498 aa5 ib iz 0xa4a50 9 [] Iy dv=AB:=by decide +kernel
lemma Cj:U og dv 9:=d9 (O (F (I j5))) (G jZ (G kA (G Bu (G Sp a4)))) eU
lemma Sq:U ob dv 4:=Z (O (F (I (H a8)))) Em
lemma Sr:U lv dq 4:=Z (N (H (I (H a8)))) Sq
lemma M4:d0 tp 5:=d5 (Z (O (H (I (H a8)))) (a7 q6))
lemma M5:d0 58254 5:=d5 (Z (N (E (I (H a8)))) (a7 I1))
lemma Ss:U ij dq 9:=d9 (b5 (I (F b4)) (H (I (H f0)))) (G G8 (G Xq (G z4 (G Sr (G U8 (G (a6 3583 M4) (G (a6 3583 M5) a4))))))) (F (E q2))
lemma kB:U ij dv 9:=Z (O (E (I (H a8)))) Ss
lemma kC:V gc dv 11 []:=b7 (b5 (N (F (F b4))) (E (I (H f0)))) (G Cj (G kB a4)) (H (E q2))
lemma Su:U ix em 7:=Z (N (I (F (H a8)))) O8
lemma kD:V kx em 8 []:=b7 (N (H (I j5))) (G Su a4) (E (E q2))
lemma kE:U md dp 6:=Z (O (I (F (H a8)))) Y5
lemma eV:a5 kx yu zm gk gl vi 8 [fl] Jc dp=AB:=by decide +kernel
lemma kF:V kx dp 8 [fl]:=b7 (O (H (I j5))) (G Y5 (G kE (G O5 (G U5 (G Sb a4))))) eV
lemma kG:V kx dp 8 []:=c5 fl (N (F (F (H a8)))) kD (c4 (N (F (E (F b8)))) kF)
lemma M6:U kx dp 8:=i7 kG
lemma G9:U jw dz 8:=Z (O (F (F (H a8)))) M6
lemma Ck:U iv dz 8:=Z (N (H (F (H a8)))) G9
lemma V0:U mt dq 8:=Z (O (H (F (H a8)))) M6
lemma Sv:U ll dz 8:=Z (N (E (F (H a8)))) V0
lemma kH:V gc dz 11 [4032]:=b7 (b5 (N (F (F b4))) (I (F (H f0)))) (G Ck (G Sv a4)) (N (I r5))
lemma kI:U 7633633287 dp 6:=Z (O (E (F (H a8)))) x0
lemma H0:U iv dp 8:=d9 (N (E (I j5))) (G kI (G x0 (G O5 (G r6 (G G7 a4))))) (N (O (I r5)))
lemma Sw:U ll dp 8:=Z (N (I (H (H a8)))) H0
lemma Sx:U mt du 8:=Z (O (I (H (H a8)))) Sw
lemma Sy:U wo du 9:=Z (N (F (H (H a8)))) Cj
lemma kJ:V gc du 11 [4032,fh]:=b7 (b5 (N (F (F b4))) (F (F (H f0)))) (G Sx (G Sy a4)) (O (O (I r5)))
lemma V1:U ma dp 6:=Z (O (F (H (H a8)))) D2
lemma Cl:U ko dp 6:=Z (N (H (H (H a8)))) E2
lemma kK:V ia ff 8 []:=b7 (b5 (O (F (F b4))) (H (F (H f0)))) (G (b9 (O (H (H (H a8)))) V1) (G (b9 (O (H (H (H a8)))) Cl) a4)) (I (F r5))
lemma kL:U mj et 7:=Z (N (E (H (H a8)))) g5
lemma kM:V ia et 8 [fh]:=b7 (b5 (O (F (F b4))) (E (F (H f0)))) (G kL a4) (F (F r5))
lemma Sz:U mj fc 7:=Z (O (E (H (H a8)))) P0
lemma kN:V ia fc 8 [ft,fh]:=b7 (b5 (O (F (F b4))) (I (H (H f0)))) (G Sz a4) (H (F r5))
lemma Cm:U pn dp 4:=Z (N (I (E (H a8)))) B9
lemma Ta:U ac4 du 4:=Z (O (I (E (H a8)))) Sm
lemma Tb:U yk du 4:=Z (N (F (E (H a8)))) Ev
lemma kO:V ia em 8 [4032,ft,fh]:=b7 (b5 (O (F (F b4))) (F (H (H f0)))) (G (b9 (O (F (E (H a8)))) V1) (G (b9 (O (F (E (H a8)))) Cl) (G (b9 (O (F (E (H a8)))) Cm) (G (b9 (N (H (E (H a8)))) Ta) (G (b9 (N (H (E (H a8)))) Tb) a4))))) (E (F r5))
lemma kP:V ia dp 8 [4032,ft,fl,fh]:=b7 (b5 (O (F (F b4))) (H (H (H f0)))) (G V1 (G Cl (G Cm a4))) (I (H r5))
lemma kQ:V ia dp 8 [4032,ft,fh]:=c5 fl (N (F (F (H a8)))) kO (c4 (O (H (E (H a8)))) kP)
lemma kR:V ia dp 8 [ft,fh]:=c5 4032 (N (E (E (H a8)))) kN (c4 (O (E (E (H a8)))) kQ)
lemma kS:V ia dp 8 [fh]:=c5 ft (N (I (I (E a8)))) kM (c4 (O (I (I (E a8)))) kR)
lemma kT:V ia dp 8 []:=c5 fh (N (F (I (E a8)))) kK (c4 (O (F (I (E a8)))) kS)
lemma M7:U ia dp 8:=i7 kT
lemma H1:U kf dq 8:=Z (N (H (I (E a8)))) M7
lemma M8:U jo dw 8:=Z (O (H (I (E a8)))) H1
lemma M9:U lc dw 8:=Z (N (E (I (E a8)))) M8
lemma V2:d0 vu 5:=d5 (Z (O (E (I (E a8)))) (a7 D0))
lemma Cn:d0 my 5:=d5 (Z (N (I (F (E a8)))) (a7 D0))
lemma Tc:U ig dq 8:=d9 (b5 (N (H (F b4))) (E (H (H f0)))) (G z4 (G (a6 3583 B6) (G (a6 3583 V2) (G (a6 3583 Cn) a4)))) (F (H r5))
lemma Td:U aa2 dw 8:=Z (O (I (F (E a8)))) Tc
lemma V3:d0 s8 8:=d5 (Z (N (F (F (E a8)))) (a7 B5))
lemma V4:d0 uz 8:=d5 (Z (O (F (F (E a8)))) (a7 V3))
lemma Co:d0 ma 5:=d5 (Z (N (H (F (E a8)))) (a7 y9))
lemma V5:U iv ds 7:=d9 (O (E (I j5))) (G (a6 3839 z3) a4) (H (H r5))
lemma kU:V ni ds 9 []:=b7 (N (I (F j5))) (G (a6 3839 Co) (G V5 a4)) (E (H r5))
lemma x6:d0 kv 5:=t1 (O (I (F j5))) a4 (I (E r5))
lemma D5:d0 lm 5:=d5 (Z (O (H (F (E a8)))) (a7 w8))
lemma y6:d0 oa 5:=d5 (Z (N (E (F (E a8)))) (a7 D5))
set_option maxHeartbeats 0 in
lemma eW:a5 oz 14008975680 2348810880 gk 0 0 7 [] Jp eb=AB:=by decide +kernel
lemma Te:U oz eb 7:=d9 (N (F (F j5))) a4 eW
lemma D6:U mg dp 7:=Z (O (E (F (E a8)))) Te
lemma Cp:U li dx 7:=Z (N (I (H (E a8)))) D6
lemma Cq:d0 s4 6:=t1 (O (F (F j5))) (G x6 a4) (F (E r5))
lemma kV:V je dx 8 []:=b7 (b5 (O (H (F b4))) (I (E (H f0)))) (G (a6 4094 x6) (G (a6 4094 y6) (G (a6 4094 T9) (G Cp (G (a6 4094 Cq) a4))))) (H (E r5))
lemma V6:d0 ix 5:=d5 (Z (O (I (H (E a8)))) (a7 x6))
lemma Tf:U xe dz 7:=Z (N (F (H (E a8)))) D6
lemma kW:V je dz 8 [63]:=b7 (b5 (O (H (F b4))) (F (E (H f0)))) (G (a6 4063 y9) (G (a6 4063 x6) (G (a6 4063 V6) (G Tf a4)))) (E (E r5))
lemma kX:V je a3 8 [63,fh]:=b7 (b5 (O (H (F b4))) (H (E (H f0)))) (G (a7 y9) (G (a7 x6) (G (a7 y6) (G (a7 V6) (G (a7 T9) (G (a7 Cq) a4)))))) (I (I q3))
lemma kY:V je a3 8 [63]:=c5 fh (O (E (I (F a8)))) kW (c4 (O (F (H (E a8)))) kX)
lemma kZ:V je a3 8 []:=c5 63 (O (H (I (F a8)))) kV (c4 (N (H (H (E a8)))) kY)
lemma H2:d0 je 8:=d5 (i7 kZ)
lemma lA:V ni a3 9 [fm]:=b7 (N (H (F j5))) (G (a7 H2) a4) (F (I q3))
lemma lB:V ni a3 9 []:=c5 fm (N (F (F (F a8)))) kU (c4 (O (H (H (E a8)))) lA)
lemma lC:d0 ni 9:=d5 (i7 lB)
lemma H3:d0 wi 5:=d5 (Z (N (E (H (E a8)))) (a7 I1))
lemma Cr:d0 vz 6:=d5 (Z (O (E (H (E a8)))) (a7 U0))
lemma V7:d0 sy 6:=d5 (Z (N (I (E (E a8)))) (a7 Cr))
lemma lD:V gx ej 9 []:=b7 (b5 (N (E (F b4))) (E (E (H f0)))) (G (b9 (O (I (E (E a8)))) Ck) a4) (H (I q3))
lemma Tg:U rj dt 8:=Z (N (F (E (E a8)))) H0
lemma V8:U s5 dx 8:=Z (O (F (E (E a8)))) Tg
lemma lE:V gx el 9 [fh]:=b7 (b5 (N (E (F b4))) (I (I (E f0)))) (G (b9 (N (H (E (E a8)))) V8) a4) (E (I q3))
lemma Th:U nx du 7:=Z (O (H (E (E a8)))) U3
lemma lF:U s3 dr 7:=Z (N (E (E (E a8)))) Th
lemma Cs:d0 jc 7:=d5 (Z (O (E (E (E a8)))) (a7 x7))
lemma V9:d0 mb 7:=d5 (Z (N (I (I (I b6)))) (a7 Cs))
lemma D7:d0 lh 7:=d5 (Z (O (I (I (I b6)))) (a7 V9))
lemma D8:d0 pk 7:=d5 (Z (N (F (I (I b6)))) (a7 D7))
lemma W0:d0 va 7:=d5 (Z (O (F (I (I b6)))) (a7 D8))
lemma W1:U s7 dr 4:=Z (N (H (I (I b6)))) r6
lemma Ti:U xn dr 4:=Z (O (H (I (I b6)))) r6
lemma Tj:U xl dr 4:=Z (N (E (I (I b6)))) G7
lemma W2:U s9 dy 4:=Z (O (E (I (I b6)))) Tj
lemma W3:U vb dr 4:=Z (N (I (F (I b6)))) W2
lemma Ct:U ad0 dr 4:=Z (O (I (F (I b6)))) U8
lemma Cu:U 2405 dr 4:=Z (N (F (F (I b6)))) Ct
set_option maxHeartbeats 0 in
lemma eX:a5 gx rh ss fv jg 0x5273a5294a4631 9 [63,fh] Jx dr=AB:=by decide +kernel
lemma lG:V gx dr 9 [63,fh]:=b7 (b5 (N (E (F b4))) (F (I (E f0)))) (G lF (G (a6 2047 W0) (G (a6 2047 x7) (G W1 (G Ti (G Tj (G W3 (G L9 (G (a6 2047 P4) (G (a6 2047 q6) (G Cu a4))))))))))) eX
lemma lH:V gx dr 9 [fh]:=c5 63 (N (F (E (E b8)))) lE (c4 (O (F (F (I b6)))) lG)
lemma lI:V gx dr 9 []:=c5 fh (N (I (E (E b8)))) lD (c4 (O (F (I (E a8)))) lH)
lemma D9:U gx dr 9:=i7 lI
set_option maxHeartbeats 0 in
lemma eY:a5 gc kt ln fs jn 0x234a56b58ca52 11 [4032,fl,fh] Jy ec=AB:=by decide +kernel
lemma lJ:V gc ec 11 [4032,fl,fh]:=b7 (b5 (N (F (F b4))) (H (I (E f0)))) (G (b9 (N (H (F (I b6)))) M9) (G (b9 (N (H (F (I b6)))) Td) (G (a6 2043 V4) (G (a6 2043 lC) (G (a6 2043 H3) (G (a6 2043 y9) (G (a6 2043 y6) (G (a6 2043 V7) (G (a6 2043 Cr) (G (b9 (O (H (F (I b6)))) D9) a4)))))))))) eY
lemma lK:V gc dw 11 [4032,fl,fh,fk]:=b7 (b5 (N (F (F b4))) (E (I (E f0)))) (G M9 a4) (I (F q3))
lemma lL:V gc dw 11 [4032,fl,fh]:=c5 fk (N (E (F (I b6)))) lJ (c4 (O (E (F (I b6)))) lK)
lemma lM:U ox ds 8:=Z (N (I (H (I b6)))) M7
lemma lN:V gc ds 11 [4032,ft,fl,fh]:=b7 (b5 (N (F (F b4))) (I (F (E f0)))) (G lM a4) (F (F q3))
lemma lO:V gc dr 11 [4032,ft,fl,fh,fm]:=b7 (b5 (N (F (F b4))) (F (F (E f0)))) (G D9 a4) (H (F q3))
lemma Tk:U rp dq 9:=Z (O (I (H (I b6)))) D9
lemma lP:V gc dq 11 [4032,ft,fl,fh,fm,fk]:=b7 (b5 (N (F (F b4))) (H (F (E f0)))) (G Tk a4) (E (F q3))
lemma lQ:U 11995710155 eb 8:=Z (N (F (H (I b6)))) V0
lemma lR:V gc eb 11 [4032,ft,fl,fh,fm,fj,fk]:=b7 (b5 (N (F (F b4))) (E (F (E f0)))) (G lQ a4) (I (H q3))
lemma W4:U vf dp 6:=Z (O (F (H (I b6)))) x0
lemma Cv:U yv dp 4:=Z (N (H (H (I b6)))) O5
lemma Tl:d0 rk 5:=d5 (Z (O (H (H (I b6)))) (a7 L6))
lemma Tm:U gx dp 9:=d9 (b5 (N (E (F b4))) (I (H (E f0)))) (G H0 (G W4 (G E2 (G Cv (G (a6 3967 Tl) (G (a6 3967 y8) a4)))))) (F (H q3))
lemma lS:V gc dp 11 [4032,ft,fl,fh,fq,fm,fj,fk]:=b7 (b5 (N (F (F b4))) (F (H (E f0)))) (G Tm a4) (H (H q3))
lemma lT:V ld ee 9 []:=b7 (b5 (O (E (F b4))) (H (H (E f0)))) (G (b9 (N (E (H (I b6)))) H1) a4) (E (H q3))
lemma Cw:U lf du 6:=Z (O (E (H (I b6)))) Ex
lemma H4:d0 lr 5:=d5 (Z (N (I (E (I b6)))) (a7 I2))
lemma W5:U jo dp 7:=d9 (O (H (F j5))) (G B9 (G (a6 3967 I2) (G (a6 3967 H4) a4))) (I (E q3))
lemma Cx:U kf du 7:=Z (O (I (E (I b6)))) W5
lemma Cy:U lv du 4:=Z (N (F (E (I b6)))) O7
lemma Tn:U 51118272 dp 4:=Z (O (F (E (I b6)))) Cv
lemma lU:V ld em 9 [fj]:=b7 (b5 (O (E (F b4))) (E (H (E f0)))) (G (b9 (N (H (E (H a8)))) Cw) (G (b9 (N (H (E (H a8)))) Cx) (G (b9 (N (H (E (H a8)))) Cy) (G (b9 (O (F (E (H a8)))) Tn) (G (b9 (O (F (E (H a8)))) Cv) a4))))) (F (E q3))
lemma To:U kq du 4:=Z (N (H (E (I b6)))) x3
lemma lV:U 153354249 du 4:=Z (O (H (E (I b6)))) x3
set_option maxHeartbeats 0 in
lemma eZ:a5 ld 50888778 ac3 iu gl ac7 9 [fp,fj] Kj du=AB:=by decide +kernel
lemma lW:V ld du 9 [fp,fj]:=b7 (b5 (O (E (F b4))) (I (E (E f0)))) (G Cw (G Cx (G To (G lV (G Cy a4))))) eZ
lemma lX:V ld du 9 [fj]:=c5 fp (N (E (E (I b6)))) lU (c4 (O (E (E (I b6)))) lW)
lemma lY:V ld du 9 []:=c5 fj (N (I (I (F b6)))) lT (c4 (N (E (E (I a8)))) lX)
lemma Cz:U ld du 9:=i7 lY
lemma Tp:U ye dx 9:=Z (O (I (I (F b6)))) Cz
lemma Tq:U iw dx 6:=Z (N (F (I (F b6)))) x0
lemma Da:d0 s2 4:=t1 (N (E (F j5))) a4 (H (E q3))
lemma Db:d0 ad2 4:=d5 (Z (O (F (I (F b6)))) (a7 Da))
lemma Dc:d0 wg 4:=d5 (Z (N (H (I (F b6)))) (a7 Db))
lemma lZ:U kg dx 8:=d9 (b5 (I (H b4)) (F (E (E f0)))) (G Cp (G Et (G (a6 4094 z3) (G (a6 4094 Dc) a4)))) (E (E q3))
lemma Tr:U ox dx 7:=Z (O (H (I (F b6)))) W5
lemma mA:U og dx 8:=d9 (O (E (F j5))) (G Tr (G (a6 4094 q6) a4)) (I (I q4))
lemma Ts:U tz dx 10:=d9 (N (I (H j5))) (G Tp (G Tq (G lZ (G mA (G (a6 4094 q6) a4))))) (F (I q4))
lemma mB:V gc dx 11 [4032,ft,fl,fh,fq,fp,fm,fj,fk]:=b7 (b5 (N (F (F b4))) (H (E (E f0)))) (G Ts a4) (H (I q4))
lemma W6:d0 nd 7:=d5 (Z (N (E (I (F b6)))) (a7 D8))
lemma W7:d0 ve 7:=d5 (Z (O (E (I (F b6)))) (a7 W6))
lemma W8:d0 po 5:=d5 (Z (N (I (F (F b6)))) (a7 D5))
lemma Tt:d0 lu 5:=d5 (Z (O (I (F (F b6)))) (a7 q6))
lemma W9:d0 tb 4:=d5 (Z (N (F (F (F b6)))) (a7 Db))
set_option maxHeartbeats 0 in
lemma fB:a5 gc kt ln fs ks zx 11 [63,4032,ft,fl,fh,fq,fp,fm,fj,fk] Kp a3=AB:=by decide +kernel
lemma mC:V gc a3 11 [63,4032,ft,fl,fh,fq,fp,fm,fj,fk]:=b7 (b5 (N (F (F b4))) (E (E (E f0)))) (G (a7 x7) (G (a7 W0) (G (a7 W6) (G (a7 W7) (G (a7 H2) (G (a7 E4) (G (a7 W8) (G (a7 Tt) (G (a7 Co) (G (a7 H3) (G (a7 y9) (G (a7 x6) (G (a7 y6) (G (a7 I1) (G (a7 V6) (G (a7 V7) (G (a7 W9) a4))))))))))))))))) fB
lemma mD:V gc a3 11 [4032,ft,fl,fh,fq,fp,fm,fj,fk]:=c5 63 (O (H (I (F a8)))) mB (c4 (O (F (F (F b6)))) mC)
lemma mE:V gc a3 11 [4032,ft,fl,fh,fq,fm,fj,fk]:=c5 fp (O (I (F (F a8)))) lS (c4 (N (H (F (F b6)))) mD)
lemma mF:V gc a3 11 [4032,ft,fl,fh,fm,fj,fk]:=c5 fq (O (H (F (F b6)))) lR (c4 (N (E (F (F b6)))) mE)
lemma mG:V gc a3 11 [4032,ft,fl,fh,fm,fk]:=c5 fj (N (E (F (F a8)))) lP (c4 (O (E (F (F b6)))) mF)
lemma mH:V gc a3 11 [4032,ft,fl,fh,fm]:=c5 fk (N (H (F (F a8)))) lO (c4 (N (I (H (F b6)))) mG)
lemma mI:V gc a3 11 [4032,ft,fl,fh]:=c5 fm (N (F (F (F a8)))) lN (c4 (O (I (H (F b6)))) mH)
lemma mJ:V gc a3 11 [4032,fl,fh]:=c5 ft (N (F (H (F b6)))) lL (c4 (O (F (H (F b6)))) mI)
lemma mK:V gc a3 11 [4032,fh]:=c5 fl (N (H (H (F b6)))) kJ (c4 (O (H (H (F b6)))) mJ)
lemma mL:V gc a3 11 [4032]:=c5 fh (O (E (I (F a8)))) kH (c4 (N (E (H (F b6)))) mK)
lemma mM:V gc a3 11 []:=c5 4032 (O (I (I (F a8)))) kC (c4 (O (E (H (F b6)))) mL)
lemma Dd:d0 gc 11:=d5 (i7 mM)
lemma mN:V gw ej 13 [ft,fo]:=b7 (b5 (N (F (I b4))) (I (I (I f1)))) (G jW (G Ce (G Rt (G (a6 2015 Dd) a4)))) (E (I q4))
lemma X0:U lu dr 6:=Z (N (I (E (F b6)))) E1
lemma N0:U my du 6:=Z (O (I (E (F b6)))) L8
lemma mO:V ig eh 9 []:=b7 (b5 (N (H (F b4))) (F (I (I f1)))) (G (b9 (N (F (E (F b6)))) E1) (G (b9 (N (F (E (F b6)))) X0) (G (b9 (O (F (E (F b6)))) N0) a4))) (I (F q4))
lemma Tu:U lu el 7:=Z (N (H (E (F b6)))) U9
lemma mP:V ig el 9 [fl]:=b7 (b5 (N (H (F b4))) (H (I (I f1)))) (G Tu a4) (F (F q4))
lemma mQ:U 698613760 dr 4:=Z (O (H (E (F b6)))) B9
lemma De:U pd dr 4:=Z (N (E (E (F b6)))) E0
lemma Tv:d0 aa8 6:=d5 (Z (O (E (E (F b6)))) (a7 Br))
set_option maxHeartbeats 0 in
lemma fC:a5 ig zj tj ib kz 0x129d294a5252 9 [63,fl] Kt dr=AB:=by decide +kernel
lemma mR:V ig dr 9 [63,fl]:=b7 (b5 (N (H (F b4))) (E (I (I f1)))) (G E1 (G X0 (G mQ (G E0 (G Ct (G Cu (G De (G (a6 2047 B6) (G (a6 2047 Tv) a4))))))))) fC
lemma mS:V ig dr 9 [fl]:=c5 63 (N (F (E (E b8)))) mP (c4 (N (I (I (H b6)))) mR)
lemma mT:V ig dr 9 []:=c5 fl (N (E (H (E b8)))) mO (c4 (N (F (E (F b8)))) mS)
lemma N1:U ig dr 9:=i7 mT
lemma Df:U jw dp 8:=Z (O (I (I (H b6)))) H0
lemma X1:d0 lk 6:=d5 (Z (N (F (I (H b6)))) (a7 Cq))
lemma Tw:U fw dp 9:=d9 (b5 (I (I b4)) (I (F (I f1)))) (G Df (G D2 (G Rz (G W5 (G (a6 3967 X1) a4))))) (H (F q4))
lemma mU:V gr dp 10 []:=b7 (b5 (N (F (H b4))) (F (F (I f1)))) (G M6 (G Tw a4)) (E (F q4))
lemma Dg:d0 ue 5:=d5 (Z (O (F (I (H b6)))) (a7 B3))
lemma H5:d0 md 5:=d5 (Z (N (H (I (H b6)))) (a7 Dg))
lemma N2:d0 mo 5:=d5 (Z (O (H (I (H b6)))) (a7 x6))
lemma mV:V jk du 8 []:=b7 (b5 (O (F (H b4))) (H (F (I f1)))) (G (a6 4079 H5) (G (a6 4079 N2) (G (a6 4079 x6) (G (a6 4079 I4) (G N0 a4))))) (I (H q4))
lemma Tx:d0 mg 6:=d5 (Z (N (E (I (H b6)))) (a7 U1))
lemma mW:d0 44722028585 6:=d5 (Z (O (E (I (H b6)))) (a7 Tx))
lemma Ty:d0 wz 6:=d5 (Z (N (I (F (H b6)))) (a7 Bv))
lemma mX:V jk a3 8 [fl]:=b7 (b5 (O (F (H b4))) (E (F (I f1)))) (G (a7 H5) (G (a7 N2) (G (a7 V6) (G (a7 x6) (G (a7 I4) (G (a7 mW) (G (a7 Ty) (G (a7 Tx) a4)))))))) (F (H q4))
lemma mY:V jk a3 8 []:=c5 fl (N (H (H (F b6)))) mV (c4 (N (F (E (F b8)))) mX)
lemma X2:d0 jk 8:=d5 (i7 mY)
lemma Dh:U tq dr 4:=Z (O (I (F (H b6)))) D4
lemma Di:U la dx 7:=Z (N (F (F (H b6)))) D6
set_option maxHeartbeats 0 in
lemma fD:a5 gr ov pm fz kz 0x129d2b5ad631 10 [fp] Ky el=AB:=by decide +kernel
lemma mZ:V gr el 10 [fp]:=b7 (b5 (N (F (H b4))) (I (H (I f1)))) (G (a6 2046 H2) (G (a6 2046 X2) (G (b9 (O (F (F (H b6)))) L9) (G (b9 (O (F (F (H b6)))) W1) (G (b9 (O (F (F (H b6)))) W3) (G (b9 (O (F (F (H b6)))) Dh) (G (a6 2046 y6) (G (a6 2046 Ty) (G (b9 (N (H (E (E a8)))) Di) a4))))))))) fD
lemma Tz:U ou eh 8:=d9 (O (I (H j5))) (G Xr a4) (H (H q4))
lemma nA:V fw eh 9 []:=b7 (b5 (I (I b4)) (F (H (I f1)))) (G Tz a4) (E (H q4))
lemma nB:U mq ei 8:=d9 (N (F (H j5))) (G Xp a4) (I (E q4))
lemma nC:U lk ef 8:=Z (N (H (F (H b6)))) nB
lemma nD:V fw ef 9 [fl]:=b7 (b5 (I (I b4)) (H (H (I f1)))) (G nC a4) (F (E q4))
lemma Ua:U fw dz 9:=d9 (b5 (I (I b4)) (E (H (I f1)))) (G G9 a4) (H (E q4))
lemma nE:V fw ej 9 [fo,fl]:=v8 [fo,fl] (b9 (O (I (E (E a8)))) Ua)
lemma nF:V fw ec 9 [fo,fl,fh]:=b7 (b5 (I (I b4)) (I (E (I f1)))) (G g5 a4) (E (E q4))
lemma Ub:U rm dr 4:=Z (O (H (F (H b6)))) D4
set_option maxHeartbeats 0 in
lemma fE:a5 fw jr kd gb gf 0x254a5271 9 [ft,fo,fl,fh] Lf dr=AB:=by decide +kernel
lemma nG:V fw dr 9 [ft,fo,fl,fh]:=b7 (b5 (I (I b4)) (F (E (I f1)))) (G (a6 2047 D7) (G (a6 2047 H4) (G D4 (G Ub (G M0 (G (a6 2047 X1) a4)))))) fE
lemma nH:V fw dr 9 [fo,fl,fh]:=c5 ft (N (E (F (H b6)))) nF (c4 (O (E (F (H b6)))) nG)
lemma nI:V fw dr 9 [fo,fl]:=c5 fh (N (I (E (E b8)))) nE (c4 (N (I (H (H b6)))) nH)
lemma nJ:V fw dr 9 [fl]:=c5 fo (N (H (E (E b8)))) nD (c4 (O (I (H (H b6)))) nI)
lemma nK:V fw dr 9 []:=c5 fl (N (E (H (E b8)))) nA (c4 (N (F (E (F b8)))) nJ)
lemma Dj:U fw dr 9:=i7 nK
lemma nL:V gr dr 10 [63,fp]:=b7 (b5 (N (F (H b4))) (H (E (I f1)))) (G Dj a4) (I (I q5))
lemma nM:V gr dr 10 [fp]:=c5 63 (N (F (E (E b8)))) mZ (c4 (N (F (H (H b6)))) nL)
lemma Uc:U aa7 eb 8:=Z (O (F (H (H b6)))) M8
lemma Ud:U fw eb 9:=Z (N (H (H (H b6)))) Dj
lemma nN:V gr eb 10 [fp,fk]:=b7 (b5 (N (F (H b4))) (E (E (I f1)))) (G Uc (G Ud a4)) (F (I q5))
lemma N3:U jo dq 8:=Z (O (H (H (H b6)))) Ci
lemma nO:V gr dq 10 [fq,fp,fk]:=b7 (b5 (N (F (H b4))) (I (I (F f1)))) (G V0 (G N3 a4)) (H (I q5))
set_option maxHeartbeats 0 in
lemma fF:a5 gr ov pm fz mu 0x4a54a5231 10 [fq,fp,fj,fk] Lj dx=AB:=by decide +kernel
lemma nP:V gr dx 10 [fq,fp,fj,fk]:=b7 (b5 (N (F (H b4))) (F (I (F f1)))) (G (a6 4094 H2) (G (a6 4094 X2) (G (a6 4094 y6) (G (a6 4094 T9) (G (a6 4094 x6) (G Di (G Cp a4))))))) fF
lemma Dk:U jy dq 6:=Z (N (E (H (H b6)))) Ex
lemma nQ:U te dq 6:=Z (O (E (H (H b6)))) Dk
lemma nR:U fw dq 9:=d9 (b5 (I (I b4)) (H (I (F f1)))) (G Sj (G Dk (G nQ (G N3 a4)))) (E (I q5))
lemma nS:V fw dq 9 []:=v8 [] nR
lemma nT:V fw dr 9 [fj]:=v8 [fj] Dj
lemma nU:V fw eb 9 [fj,fk]:=v8 [fj,fk] Ud
lemma nV:V fw dp 9 [fq,fj,fk]:=v8 [fq,fj,fk] Tw
lemma nW:V fw dz 9 [fq,fp,fj,fk]:=v8 [fq,fp,fj,fk] Ua
lemma nX:V fw ee 9 []:=b7 (b5 (I (I b4)) (E (I (F f1)))) (G (b9 (N (E (H (I b6)))) N3) a4) (I (F q5))
lemma nY:V fw em 9 [fj]:=b7 (b5 (I (I b4)) (I (F (F f1)))) (G (b9 (O (F (E (H a8)))) Df) a4) (F (F q5))
lemma nZ:V fw eh 9 [fp,fj]:=b7 (b5 (I (I b4)) (F (F (F f1)))) (G Tz a4) (H (F q5))
lemma oA:U te du 6:=Z (N (I (E (H b6)))) Dk
lemma Dl:U vl du 4:=Z (O (I (E (H b6)))) U5
lemma oB:U rm du 4:=Z (N (F (E (H b6)))) W2
lemma oC:U sj du 4:=Z (O (F (E (H b6)))) Em
set_option maxHeartbeats 0 in
lemma fG:a5 fw jr kd gb gf 0x274a5292 9 [fp,fj,fk] Lo du=AB:=by decide +kernel
lemma oD:V fw du 9 [fp,fj,fk]:=b7 (b5 (I (I b4)) (H (F (F f1)))) (G oA (G To (G Dl (G oB (G oC (G (a6 4079 H4) a4)))))) fG
lemma oE:V fw du 9 [fp,fj]:=c5 fk (N (H (E (H b6)))) nZ (c4 (O (H (E (H b6)))) oD)
lemma oF:V fw du 9 [fj]:=c5 fp (N (E (E (I b6)))) nY (c4 (O (E (E (I b6)))) oE)
lemma oG:V fw du 9 []:=c5 fj (N (I (I (F b6)))) nX (c4 (N (E (E (I a8)))) oF)
lemma oH:U fw du 9:=i7 oG
lemma oI:V fw du 9 [fh,fq,fp,fj,fk]:=v8 [fh,fq,fp,fj,fk] oH
lemma oJ:U fw dw 9:=d9 (b5 (I (I b4)) (E (F (F f1)))) (G M8 a4) (E (F q5))
lemma oK:V fw dw 9 [fl,fh,fq,fp,fj,fk]:=v8 [fl,fh,fq,fp,fj,fk] oJ
lemma oL:V fw dt 9 [ft,fl,fh,fq,fp,fj,fk]:=b7 (b5 (I (I b4)) (I (H (F f1)))) (G (a6 4087 D7) (G (a6 4087 V9) (G (a6 4087 I4) (G (a6 4087 H5) (G (a6 4087 N2) (G (a6 4087 I2) (G El a4))))))) (I (H q5))
lemma oM:d0 jm 5:=d5 (Z (N (E (E (H b6)))) (a7 y9))
set_option maxHeartbeats 0 in
lemma fH:a5 fw jr kd gb kz 0x129ce739ce31 9 [ft,fo,fl,fh,fq,fp,fj,fk] Lr a3=AB:=by decide +kernel
lemma oN:V fw a3 9 [ft,fo,fl,fh,fq,fp,fj,fk]:=b7 (b5 (I (I b4)) (F (H (F f1)))) (G (a7 D7) (G (a7 V9) (G (a7 I4) (G (a7 y9) (G (a7 H5) (G (a7 oM) (G (a7 N2) (G (a7 I2) (G (a7 X1) a4))))))))) fH
lemma oO:V fw a3 9 [ft,fl,fh,fq,fp,fj,fk]:=c5 fo (O (F (I (F a8)))) oL (c4 (O (E (E (H b6)))) oN)
lemma oP:V fw a3 9 [fl,fh,fq,fp,fj,fk]:=c5 ft (N (F (H (F b6)))) oK (c4 (N (I (I (E b6)))) oO)
lemma oQ:V fw a3 9 [fh,fq,fp,fj,fk]:=c5 fl (N (H (H (F b6)))) oI (c4 (O (I (I (E b6)))) oP)
lemma oR:V fw a3 9 [fq,fp,fj,fk]:=c5 fh (O (E (I (F a8)))) nW (c4 (N (F (I (E b6)))) oQ)
lemma oS:V fw a3 9 [fq,fj,fk]:=c5 fp (O (I (F (F a8)))) nV (c4 (O (F (I (E b6)))) oR)
lemma oT:V fw a3 9 [fj,fk]:=c5 fq (O (H (F (F b6)))) nU (c4 (N (H (I (E b6)))) oS)
lemma oU:V fw a3 9 [fj]:=c5 fk (N (H (F (F a8)))) nT (c4 (O (H (F (F a8)))) oT)
lemma oV:V fw a3 9 []:=c5 fj (N (E (F (F a8)))) nS (c4 (N (E (E (I a8)))) oU)
lemma X3:d0 fw 9:=d5 (i7 oV)
lemma oW:V gr a3 10 [63,fq,fp,fj,fk]:=b7 (b5 (N (F (H b4))) (H (H (F f1)))) (G (a7 X3) a4) (F (H q5))
lemma oX:V gr a3 10 [fq,fp,fj,fk]:=c5 63 (O (H (I (F a8)))) nP (c4 (O (H (I (E b6)))) oW)
lemma oY:V gr a3 10 [fq,fp,fk]:=c5 fj (N (E (F (F a8)))) nO (c4 (N (E (I (E b6)))) oX)
lemma oZ:V gr a3 10 [fp,fk]:=c5 fq (O (H (F (F b6)))) nN (c4 (O (E (I (E b6)))) oY)
lemma pA:V gr a3 10 [fp]:=c5 fk (N (H (F (F a8)))) nM (c4 (N (I (F (E b6)))) oZ)
lemma pB:V gr a3 10 []:=c5 fp (O (I (F (F a8)))) mU (c4 (O (I (F (E b6)))) pA)
lemma H6:d0 gr 10:=d5 (i7 pB)
lemma pC:U lz dx 4:=Z (N (F (F (E b6)))) Sq
lemma pD:U rk dx 6:=Z (O (F (F (E b6)))) P3
set_option maxHeartbeats 0 in
lemma fI:a5 gw oq pl gi jn 0x2b6c631694e94 13 [ft,fo,fh] Lt el=AB:=by decide +kernel
lemma pE:V gw el 13 [ft,fo,fh]:=b7 (b5 (N (F (I b4))) (E (H (F f1)))) (G (b9 (N (H (E (E a8)))) V8) (G Rs (G (b9 (O (F (F (H b6)))) N1) (G (a6 2046 H6) (G (b9 (N (H (E (E a8)))) Tq) (G (b9 (O (F (F (H b6)))) Cu) (G (b9 (O (F (F (H b6)))) Dh) (G (b9 (N (H (E (E a8)))) pC) (G (b9 (N (H (E (E a8)))) pD) (G Tu a4)))))))))) fI
lemma pF:V jq ej 10 []:=b7 (b5 (N (H (I b4))) (I (E (F f1)))) (G Ce a4) (H (H q5))
lemma X4:U gz dq 9:=Z (N (H (F (E b6)))) Ew
lemma X5:U lq dq 9:=Z (O (H (F (E b6)))) X4
lemma pG:U lq dr 9:=Z (N (E (F (E b6)))) X5
lemma pH:V jq dr 10 [fh]:=b7 (b5 (N (H (I b4))) (F (E (F f1)))) (G pG a4) (E (H q5))
lemma pI:V jq dr 10 []:=c5 fh (N (I (E (E b8)))) pF (c4 (O (F (I (E a8)))) pH)
lemma Ue:U jq dr 10:=i7 pI
lemma X6:d0 la 6:=d5 (Z (O (E (F (E b6)))) (a7 U1))
set_option maxHeartbeats 0 in
lemma fJ:a5 gw oq pl gi ry 0x2f6b6318c52d294a73 13 [63,ft,fo,fh] Lw eh=AB:=by decide +kernel
lemma pJ:V gw eh 13 [63,ft,fo,fh]:=b7 (b5 (N (F (I b4))) (H (E (F f1)))) (G (b9 (N (F (E (F b6)))) N1) (G (b9 (N (F (E (F b6)))) D9) (G (a6 2031 H6) (G (b9 (N (F (E (F b6)))) Ue) (G (a6 2031 D3) (G (b9 (N (F (E (F b6)))) X0) (G (a6 2031 X2) (G (b9 (N (F (E (F b6)))) Ub) (G (b9 (N (F (E (F b6)))) W1) (G (b9 (N (F (E (F b6)))) W3) (G (b9 (N (F (E (F b6)))) L9) (G (a6 2031 X6) (G (b9 (O (F (E (F b6)))) N0) (G (a6 2031 q6) a4)))))))))))))) fJ
lemma pK:U vt dv 8:=Z (N (I (H (E b6)))) M3
lemma pL:U yq dv 8:=Z (O (I (H (E b6)))) M3
lemma pM:U vc dv 6:=Z (N (F (H (E b6)))) L8
lemma pN:U 9439524 dv 4:=Z (O (F (H (E b6)))) Y8
lemma pO:U 1573254 dv 4:=Z (N (H (H (E b6)))) Y8
set_option maxHeartbeats 0 in
lemma fK:a5 ny 42500394 741501572 gm jg 0x5ad69d2918c652 11 [] Lx dv=AB:=by decide +kernel
lemma B7:U ny dv 11:=d9 (O (F (H j5))) (G pK (G pL (G P2 (G Cj (G Cd (G pM (G Bu (G Yb (G Sp (G pN (G pO a4))))))))))) fK
lemma pP:V gw ey 13 [63,ft,fo,fl,fh]:=b7 (b5 (N (F (I b4))) (E (E (F f1)))) (G (b9 (N (E (F (E b8)))) B7) a4) (I (E q5))
lemma Uf:U ul ed 7:=Z (O (H (H (E b6)))) s1
lemma pQ:U kh ed 8:=d9 (N (H (H j5))) (G Uf a4) (F (E q5))
lemma pR:U kh ec 8:=Z (N (E (H (E b6)))) pQ
lemma pS:V fy ec 9 []:=b7 (b5 (N (H (H b4))) (I (I (H f1)))) (G pR a4) (H (E q5))
lemma pT:V fy ej 9 [ft]:=b7 (b5 (N (H (H b4))) (F (I (H f1)))) (G Ce a4) (E (E q5))
lemma pU:U ul ey 7:=Z (O (E (H (E b6)))) g5
lemma pV:V fy ey 9 [ft,fh]:=b7 (b5 (N (H (H b4))) (H (I (H f1)))) (G pU a4) (N (I t0))
lemma pW:V fy ef 9 []:=b7 (b5 (N (H (H b4))) (E (I (H f1)))) (G Sf a4) (N (O (I t0)))
lemma N4:U np dt 8:=Z (N (I (E (E b6)))) M3
lemma pX:V fy dt 9 [fk]:=b7 (b5 (N (H (H b4))) (I (F (H f1)))) (G N4 a4) (O (O (I t0)))
lemma pY:V fy dt 9 []:=c5 fk (O (I (E (I a8)))) pW (c4 (O (I (E (E b6)))) pX)
lemma pZ:U fy dt 9:=i7 pY
lemma qA:V fy ef 9 [4032,ft,fh]:=v8 [4032,ft,fh] (b9 (O (E (F (F a8)))) pZ)
lemma X7:d0 lj 6:=d5 (Z (N (F (E (E b6)))) (a7 V7))
lemma Dm:d0 ly 6:=d5 (Z (O (F (E (E b6)))) (a7 V7))
set_option maxHeartbeats 0 in
lemma fL:a5 fy jj ju fv iz 0x94a94 9 [4032,ft,fo,fh] Mf dr=AB:=by decide +kernel
lemma qB:V fy dr 9 [4032,ft,fo,fh]:=b7 (b5 (N (H (H b4))) (F (F (H f1)))) (G D4 (G De (G (a6 2047 X7) (G (a6 2047 Dm) a4)))) fL
lemma qC:V fy dr 9 [4032,ft,fh]:=c5 fo (N (H (E (E b8)))) qA (c4 (N (H (E (E b6)))) qB)
lemma qD:V fy dr 9 [ft,fh]:=c5 4032 (N (H (H (E b8)))) pV (c4 (O (E (E (H a8)))) qC)
lemma qE:V fy dr 9 [ft]:=c5 fh (N (I (E (E b8)))) pT (c4 (O (H (E (E b6)))) qD)
lemma qF:V fy dr 9 []:=c5 ft (N (E (F (H b6)))) pS (c4 (N (E (E (E b6)))) qE)
lemma Ug:U fy dr 9:=i7 qF
lemma qG:U 46182349504 dr 9:=Z (O (E (E (E b6)))) Ug
lemma Dn:U km dr 9:=Z (N (I (I (I c7)))) D9
lemma qH:d0 54774205683 8:=d5 (Z (O (I (I (I c7)))) (a7 Bw))
lemma Do:d0 ub 8:=d5 (Z (N (F (I (I c7)))) (a7 qH))
set_option maxHeartbeats 0 in
lemma fM:a5 gw oq pl gi zv zu 13 [63,4032,ft,fo,fl,fh] Mg dr=AB:=by decide +kernel
lemma qI:V gw dr 13 [63,4032,ft,fo,fl,fh]:=b7 (b5 (N (F (I b4))) (H (F (H f1)))) (G qG (G Dn (G N1 (G D9 (G (a6 2047 H6) (G Ue (G (a6 2047 D3) (G E1 (G X0 (G W1 (G Ti (G W3 (G Dh (G M0 (G L9 (G (a6 2047 y6) (G (a6 2047 H3) (G (a6 2047 H4) (G (a6 2047 Do) a4))))))))))))))))))) fM
lemma qJ:V gw dr 13 [63,ft,fo,fl,fh]:=c5 4032 (N (H (H (E b8)))) pP (c4 (O (F (I (I c7)))) qI)
lemma qK:V gw dr 13 [63,ft,fo,fh]:=c5 fl (N (E (H (E b8)))) pJ (c4 (N (H (I (I c7)))) qJ)
lemma qL:V gw dr 13 [ft,fo,fh]:=c5 63 (N (F (E (E b8)))) pE (c4 (O (H (I (I c7)))) qK)
lemma qM:V gw dr 13 [ft,fo]:=c5 fh (N (I (E (E b8)))) mN (c4 (N (E (I (I c7)))) qL)
lemma qN:V gw dr 13 [ft]:=c5 fo (N (H (E (E b8)))) jV (c4 (O (E (I (I c7)))) qM)
lemma qO:V gw dr 13 []:=c5 ft (N (E (F (H b6)))) q2q (c4 (N (E (E (E b6)))) qN)
lemma N5:U gw dr 13:=i7 qO
lemma qP:V c8 ej 14 ej:=h7 g8 h8 (N (I (F (I c7)))) (b9 (O (I (F (I c7)))) N5)
lemma qQ:V c8 eh 14 eh:=h7 g8 h8 (N (F (F (I c7)))) (b9 (N (F (E (F b6)))) N5)
lemma qR:U 10918464 ec 7:=Z (O (F (F (I c7)))) g5
lemma qS:U lr dw 6:=Z (N (H (F (I c7)))) P7
lemma Uh:U pt dw 6:=Z (O (H (F (I c7)))) P7
set_option maxHeartbeats 0 in
lemma fN:a5 uy 59277376 673593984 ib gl 0x139ce52 10 [] Mh ec=AB:=by decide +kernel
lemma Dp:U uy ec 10:=d9 (O (H (H j5))) (G qR (G g5 (G (b9 (N (H (F (I b6)))) qS) (G (b9 (N (H (F (I b6)))) Uh) (G (a6 2043 U0) a4))))) fN
lemma qT:V c8 ec 14 ec:=h7 g8 h8 (N (E (F (I c7)))) Dp
lemma qU:V c8 ey 14 ey:=h7 g8 h8 (O (E (F (I c7)))) (b9 (N (E (F (E b8)))) B7)
lemma qV:V c8 ef 14 ef:=h7 g8 h8 (N (I (H (I c7)))) (b9 (O (I (H (I c7)))) N5)
lemma qW:V c8 el 14 el:=h7 g8 h8 (N (F (H (I c7)))) (b9 (O (F (F (H b6)))) N5)
lemma qX:V c8 dr 14 dr:=h7 g8 h8 (O (F (H (I c7)))) N5
lemma Dq:U np dp 8:=Z (N (H (H (I c7)))) M7
lemma qY:U yq ds 8:=Z (O (H (H (I c7)))) Dq
lemma qZ:V fy ez 9 []:=b7 (b5 (N (H (H b4))) (E (F (H f1)))) (G (b9 (N (E (H (I c7)))) N4) a4) (I (F t0))
lemma X8:U ly ds 7:=Z (O (E (H (I c7)))) U6
lemma Dr:U uk ds 4:=Z (N (I (E (I c7)))) r6
lemma N6:U ri ds 4:=Z (O (I (E (I c7)))) r6
lemma X9:d0 nq 5:=d5 (Z (N (F (E (I c7)))) (a7 B8))
lemma rA:V fy fa 9 [fo]:=b7 (b5 (N (H (H b4))) (I (H (H f1)))) (G (b9 (O (F (E (I c7)))) M2) (G (b9 (O (F (E (I c7)))) X8) (G (b9 (O (F (E (I c7)))) Dr) (G (b9 (O (F (E (I c7)))) N6) (G (a6 3807 X9) a4))))) (F (F t0))
lemma rB:V fy ev 9 [fo,fh]:=b7 (b5 (N (H (H b4))) (F (H (H f1)))) (G Xs a4) (H (F t0))
set_option maxHeartbeats 0 in
lemma fP:a5 fy jj ju fv jn 0x273a5294a5232 9 [ft,fo,fh] Ml ds=AB:=by decide +kernel
lemma rC:V fy ds 9 [ft,fo,fh]:=b7 (b5 (N (H (H b4))) (H (H (H f1)))) (G M2 (G X8 (G Dr (G Xt (G Y6 (G Y7 (G N6 (G Y9 (G (a6 3839 X9) (G (a6 3839 P5) a4)))))))))) fP
lemma rD:V fy ds 9 [fo,fh]:=c5 ft (O (E (H (F b8)))) rB (c4 (N (H (E (I c7)))) rC)
lemma rE:V fy ds 9 [fo]:=c5 fh (O (H (E (I c7)))) rA (c4 (N (E (E (I c7)))) rD)
lemma rF:V fy ds 9 []:=c5 fo (O (E (E (I c7)))) qZ (c4 (N (E (I (E b8)))) rE)
lemma Ds:U fy ds 9:=i7 rF
lemma rG:V kg er 9 []:=b7 (b5 (I (H b4)) (E (H (H f1)))) (G Eu a4) (E (F t0))
lemma rH:V kg dp 9 [63]:=b7 (b5 (I (H b4)) (I (E (H f1)))) (G V1 (G Eq (G U6 (G U3 (G G7 (G r6 (G Y8 a4))))))) (N (H t0))
lemma rI:V kg dp 9 []:=c5 63 (N (I (I (F c7)))) rG (c4 (N (H (H (E a8)))) rH)
lemma rJ:U kg dp 9:=i7 rI
lemma Ui:U xp ds 9:=Z (O (I (I (F c7)))) rJ
lemma rK:U 49392315310 ds 9:=Z (N (F (I (F c7)))) Ui
lemma rL:U ra ds 9:=Z (O (F (I (F c7)))) Cc
lemma rM:U uj ds 6:=Z (N (H (I (F c7)))) E5
lemma Uj:U pv ds 6:=Z (O (H (I (F c7)))) E5
lemma rN:U 23622411670 ds 7:=Z (N (E (I (F c7)))) U6
lemma rO:U ol ds 10:=d9 (N (E (H j5))) (G rL (G rM (G Uj (G rN (G X8 a4))))) (N (O (H t0)))
lemma rP:U sx ds 7:=Z (O (E (I (F c7)))) U3
lemma rQ:V nj fa 9 []:=b7 (O (E (H j5))) (G (b9 (O (F (E (I c7)))) rP) (G (b9 (O (F (E (I c7)))) U4) (G (b9 (O (F (E (I c7)))) Dr) (G (b9 (O (F (E (I c7)))) N6) a4)))) (O (O (H t0)))
lemma rR:U vt ds 8:=Z (N (I (F (F c7)))) Dq
lemma rS:V nj ds 9 [fh]:=b7 (N (I (E j5))) (G rR a4) (I (E t0))
lemma rT:V nj ds 9 []:=c5 fh (O (H (E (I c7)))) rQ (c4 (O (F (I (E a8)))) rS)
lemma rU:U nj ds 9:=i7 rT
lemma rV:U wk ds 10:=d9 (O (I (E j5))) (G rU a4) (F (E t0))
lemma rW:U 1820 ds 4:=Z (O (I (F (F c7)))) U8
set_option maxHeartbeats 0 in
lemma fQ:a5 oi 64433455418 2155048580 fs ad4 ad3 12 [] Ms ds=AB:=by decide +kernel
lemma N7:U oi ds 12:=d9 (N (F (E j5))) (G qY (G Ds (G rK (G Ui (G Cc (G rO (G rV (G Cb (G Uj (G Bx (G Rx (G U4 (G Y9 (G Bz (G rW (G (a6 3839 X9) a4)))))))))))))))) fQ
lemma N8:U px eb 12:=Z (N (F (F (F c7)))) N7
lemma rX:V c8 (B 3999) 14 (B 3999):=h7 g8 h8 (O (F (F (F c7)))) (b9 (N (H (F (F c7)))) N8)
lemma rY:U nd es 8:=Z (O (H (F (F c7)))) O4
lemma rZ:U nr dp 6:=Z (N (E (F (F c7)))) D2
lemma Uk:U ir dp 9:=d9 (b5 (O (H (H b4))) (F (E (H f1)))) (G Df (G rZ (G Sc (G Tn a4)))) (H (E t0))
lemma Ul:U ir dt 9:=Z (O (E (F (F c7)))) Uk
lemma sA:U 16357847055 du 9:=Z (N (I (H (F c7)))) Ul
lemma sB:U yi dt 7:=d9 (O (F (E j5))) (G El a4) (E (E t0))
lemma Um:U ms du 7:=Z (O (I (H (F c7)))) sB
lemma Dt:U vm du 4:=Z (N (F (H (F c7)))) Ey
lemma Un:d0 rq 6:=d5 (Z (O (F (H (F c7)))) (a7 L7))
lemma sC:V ii es 11 []:=b7 (b5 (N (E (H b4))) (H (E (H f1)))) (G P0 (G rY (G (b9 (N (H (H (F c7)))) sA) (G (b9 (N (H (H (F c7)))) Um) (G (b9 (N (H (H (F c7)))) Dt) (G (a6 3823 Un) a4)))))) (N (I y7))
lemma sD:U ix fb 7:=Z (O (H (H (F c7)))) O8
lemma sE:U tq dq 4:=Z (N (E (H (F c7)))) D4
lemma Uo:U la ea 8:=d9 (N (H (E j5))) (G (b9 (N (H (E (I b8)))) Sr) (G (b9 (N (H (E (I b8)))) sE) a4)) (O (I y7))
lemma sF:U oz fb 8:=Z (O (E (H (F c7)))) Uo
lemma sG:V ij et 9 []:=b7 (b5 (I (F b4)) (E (E (H f1)))) (G (b9 (N (I (E (F c7)))) M9) a4) (N (F y7))
lemma sH:V ij er 9 [ft]:=b7 (b5 (I (F b4)) (I (I (E f1)))) (G (b9 (O (E (I (F b8)))) W4) (G (a6 3966 W7) (G (a6 3966 M4) (G (a6 3966 M5) (G (a6 3966 B3) (G (b9 (N (I (F (F b8)))) Tr) a4)))))) (O (F y7))
lemma sI:V ij fc 9 [63,ft]:=b7 (b5 (I (F b4)) (F (I (E f1)))) (G Sz a4) (N (H y7))
lemma Up:U ob dp 4:=Z (O (I (E (F c7)))) G7
lemma sJ:V ij dp 9 [63,4032,ft]:=b7 (b5 (I (F b4)) (H (I (E f1)))) (G W4 (G (a6 3967 W7) (G Cm (G Up (G Er (G (a6 3967 M4) (G (a6 3967 M5) (G (a6 3967 B3) a4)))))))) (O (H y7))
lemma sK:V ij dp 9 [63,ft]:=c5 4032 (N (E (E (H a8)))) sI (c4 (N (F (E (F c7)))) sJ)
lemma sL:V ij dp 9 [ft]:=c5 63 (N (I (I (F c7)))) sH (c4 (O (F (E (F c7)))) sK)
lemma sM:V ij dp 9 []:=c5 ft (N (I (I (E a8)))) sG (c4 (N (E (E (E b6)))) sL)
lemma Du:U ij dp 9:=i7 sM
lemma Uq:U ij du 9:=Z (N (H (E (F c7)))) Du
lemma sN:U ac2 du 7:=d9 (O (H (E j5))) (G Cw a4) (N (E y7))
lemma Ur:U yh du 7:=Z (O (H (E (F c7)))) sN
lemma fR:a5 ii tc tu fr gf 0x2d59c653 11 [fm] Nc fb=AB:=by decide +kernel
lemma sO:V ii fb 11 [fm]:=b7 (b5 (N (E (H b4))) (E (I (E f1)))) (G sD (G sF (G (b9 (N (E (E (F c7)))) Uq) (G (b9 (N (E (E (F c7)))) Ur) (G (a6 4015 W8) (G (b9 (N (E (E (F c7)))) Dl) a4)))))) fR
lemma sP:V ii em 11 [fq,fm]:=b7 (b5 (N (E (H b4))) (I (F (E f1)))) (G Su (G (b9 (O (F (E (H a8)))) M7) (G (b9 (O (F (E (H a8)))) Du) (G (b9 (O (F (E (H a8)))) W4) (G (b9 (N (H (E (H a8)))) Dt) a4))))) (N (O (E y7)))
lemma sQ:U mj ee 7:=Z (O (E (E (F c7)))) P0
lemma Us:U mv du 4:=Z (N (I (I (H c7)))) U5
lemma sR:V ii ee 11 [fq,fp,fm]:=b7 (b5 (N (E (H b4))) (F (F (E f1)))) (G sQ (G (b9 (N (E (H (I b6)))) V0) (G Ya (G (b9 (N (E (H (I b6)))) z4) (G (b9 (O (I (I (H c7)))) Us) a4))))) (O (O (E y7)))
lemma sS:U ia du 8:=Z (N (F (I (H c7)))) N4
lemma sT:U rp du 9:=Z (O (F (I (H c7)))) Tk
set_option maxHeartbeats 0 in
lemma fS:a5 ii tc tu fr ry 0x2b5b5ad6b5a738c652 11 [fq,fp,fm,fj] Ng du=AB:=by decide +kernel
lemma sU:V ii du 11 [fq,fp,fm,fj]:=b7 (b5 (N (E (H b4))) (H (F (E f1)))) (G sS (G Sx (G sT (G Uq (G Ur (G Um (G Tb (G Ta (G Dt (G Us (G Dl (G Cy (G (a6 4079 M4) (G (a6 4079 B3) a4)))))))))))))) fS
lemma sV:V ii du 11 [fq,fp,fm]:=c5 fj (N (I (I (F b6)))) sR (c4 (N (H (I (H c7)))) sU)
lemma sW:V ii du 11 [fq,fm]:=c5 fp (N (E (E (I b6)))) sP (c4 (O (H (I (H c7)))) sV)
lemma sX:V ii du 11 [fm]:=c5 fq (N (E (I (H c7)))) sO (c4 (O (E (I (H c7)))) sW)
lemma sY:V ii du 11 []:=c5 fm (N (I (F (H c7)))) sC (c4 (O (H (H (E a8)))) sX)
lemma N9:U ii du 11:=i7 sY
lemma sZ:V c8 fb 14 fb:=h7 g8 h8 (O (I (F (H c7)))) (b9 (N (E (E (F c7)))) N9)
lemma tA:V c8 ep 14 ep:=h7 g8 h8 (N (F (F (H c7)))) Xo
lemma tB:V c8 (B 4029) 14 (B 4029):=h7 g8 h8 (O (F (F (H c7)))) (b9 (N (H (F (H c7)))) N8)
lemma tC:V c8 fe 14 fe:=h7 g8 h8 (O (H (F (H c7)))) (b9 (N (I (H (I b8)))) N8)
lemma tD:V c8 (B 4030) 14 (B 4030):=h7 g8 h8 (N (E (F (H c7)))) (b9 (O (E (F (H c7)))) N8)
lemma tE:V c8 eb 14 eb:=h7 g8 h8 (N (I (H (H c7)))) N8
lemma Ut:U yj ea 8:=Z (O (I (H (H c7)))) C0
lemma tF:U yf er 8:=d9 (N (E (E j5))) (G (b9 (N (I (F (F b8)))) Xy) (G (b9 (N (I (F (F b8)))) Et) (G (a6 3966 M5) a4))) (I (I p4))
lemma tG:U 187433675 ea 8:=Z (N (F (H (H c7)))) tF
lemma tH:U ts dx 4:=Z (O (F (H (H c7)))) Es
lemma Uu:U pb ea 10:=d9 (O (E (E j5))) (G O8 (G Ut (G tG (G (b9 (N (H (E (I b8)))) O6) (G (b9 (O (F (I (H b8)))) tH) a4))))) (F (I p4))
lemma tI:U pb ew 10:=Z (N (H (H (H c7)))) Uu
lemma tJ:V c8 ew 14 ew:=h7 g8 h8 (O (H (H (H c7)))) tI
lemma tK:V c8 ee 14 ee:=h7 g8 h8 (N (E (H (H c7)))) (b9 (O (I (I (H c7)))) N9)
lemma tL:U lr dq 6:=Z (O (E (H (H c7)))) D2
lemma tM:U yr dt 4:=Z (N (I (E (H c7)))) O9
lemma Uv:U 11182080 dq 4:=Z (O (I (E (H c7)))) Ct
lemma tN:U 3727360 dq 4:=Z (N (F (E (H c7)))) B9
set_option maxHeartbeats 0 in
lemma fT:a5 gz yw vx pu gf 0x2b5ace52 10 [] Nj ed=AB:=by decide +kernel
lemma Dv:U gz ed 10:=d9 (b5 (O (F (I b4))) (E (F (E f1)))) (G Uf (G s1 (G (b9 (O (F (E (H c7)))) tL) (G (b9 (N (H (E (H c7)))) tM) (G (b9 (O (F (E (H c7)))) Uv) (G (b9 (O (F (E (H c7)))) tN) a4)))))) fT
lemma tO:V gy ed 11 []:=b7 (b5 (O (E (H b4))) (I (H (E f1)))) (G Dv a4) (H (I p4))
lemma Uw:U jz dq 6:=Z (O (H (E (H c7)))) D2
lemma Ux:U aa6 dq 4:=Z (N (E (E (H c7)))) x3
lemma Uy:U sl en 7:=d9 (I (I l6)) a4 (E (I p4))
lemma tP:U uv en 7:=Z (O (E (E (H c7)))) Uy
set_option maxHeartbeats 0 in
lemma fU:a5 uu 59244864 877923456 0x3fffffffffffff 528 561 9 [] Nm en=AB:=by decide +kernel
lemma Dw:U uu en 9:=d9 (N (F (I l6))) (G tP (G Uy a4)) fU
lemma Uz:U aa0 ee 9:=Z (N (I (I (E c7)))) Dw
lemma tQ:V gy ee 11 [fo]:=b7 (b5 (O (E (H b4))) (F (H (E f1)))) (G (b9 (N (E (H (I b6)))) H1) (G (b9 (N (E (H (I b6)))) N3) (G (b9 (N (E (H (I b6)))) G8) (G (b9 (N (E (H (I b6)))) X5) (G (b9 (N (E (H (I b6)))) X4) (G (b9 (N (E (H (I b6)))) Uw) (G (b9 (N (E (H (I b6)))) Cf) (G (b9 (N (E (H (I b6)))) Ch) (G (b9 (N (E (H (I b6)))) Ux) (G Uz a4)))))))))) (I (F p4))
lemma Dx:U wf dv 7:=Z (O (I (I (E c7)))) U7
lemma tR:V gy ex 11 [fo,fl]:=b7 (b5 (O (E (H b4))) (H (H (E f1)))) (G (b9 (N (F (I (E c7)))) H1) (G (b9 (N (F (I (E c7)))) G8) (G (b9 (N (F (I (E c7)))) X5) (G (b9 (N (F (I (E c7)))) X4) (G s0 (G (b9 (O (I (E (H b8)))) Dx) a4)))))) (F (F p4))
lemma tS:U 10915840 dq 4:=Z (O (F (I (E c7)))) B9
lemma tT:U pc dq 4:=Z (N (H (I (E c7)))) B9
lemma tU:U 688033792 dq 4:=Z (O (H (I (E c7)))) x3
set_option maxHeartbeats 0 in
lemma fV:a5 gy py oh ic ks zz 11 [4032,fo,fl] Np dq=AB:=by decide +kernel
lemma tV:V gy dq 11 [4032,fo,fl]:=b7 (b5 (O (E (H b4))) (E (H (E f1)))) (G H1 (G N3 (G G8 (G X5 (G X4 (G Uw (G Cf (G tS (G tT (G tU (G Ch (G So (G Uv (G Ux (G Sl (G Sn (G (a6 3583 D8) a4))))))))))))))))) fV
lemma tW:V gy dq 11 [fo,fl]:=c5 4032 (O (H (E (H b8)))) tR (c4 (N (E (I (E c7)))) tV)
lemma tX:V gy dq 11 [fo]:=c5 fl (O (E (E (H b8)))) tQ (c4 (O (E (I (E c7)))) tW)
lemma tY:V gy dq 11 []:=c5 fo (O (H (I (E b8)))) tO (c4 (N (E (I (E b8)))) tX)
lemma Dy:U gy dq 11:=i7 tY
lemma tZ:V c8 fg 14 fg:=h7 g8 h8 (N (I (F (E c7)))) (b9 (O (I (F (E c7)))) Dy)
lemma uA:V c8 ex 14 ex:=h7 g8 h8 (N (F (F (E c7)))) (b9 (O (I (E (H b8)))) B7)
lemma uB:V c8 ed 14 ed:=h7 g8 h8 (O (F (F (E c7)))) Dv
lemma uC:V c8 ea 14 ea:=h7 g8 h8 (N (H (F (E c7)))) Uu
lemma uD:V c8 dq 14 dq:=h7 g8 h8 (O (H (F (E c7)))) Dy
lemma uE:U re dp 8:=Z (N (E (F (E c7)))) H0
lemma uF:U 7635468288 dp 6:=Z (O (E (F (E c7)))) x0
set_option maxHeartbeats 0 in
lemma fW:a5 rc 48377626666 2889089029 fz kz 0x169d29194a52 11 [] Nq dp=AB:=by decide +kernel
lemma Y0:U rc dp 11:=d9 (O (F (I l6))) (G M6 (G uE (G Sw (G H0 (G Ca (G uF (G Sa (G D6 (G G7 a4))))))))) fW
lemma uG:V c8 ff 14 ff:=h7 g8 h8 (N (I (H (E c7)))) (b9 (O (H (H (H a8)))) Y0)
lemma uH:V c8 em 14 em:=h7 g8 h8 (O (I (H (E c7)))) (b9 (N (H (E (H a8)))) N9)
lemma Va:U gz et 10:=Z (N (F (H (E c7)))) Dv
lemma uI:V c8 et 14 et:=h7 g8 h8 (O (F (H (E c7)))) Va
lemma uJ:V c8 fc 14 fc:=h7 g8 h8 (N (H (H (E c7)))) (b9 (O (H (H (E c7)))) B7)
lemma uK:V c8 fd 14 fd:=h7 g8 h8 (N (E (H (E c7)))) (b9 (O (E (H (E c7)))) Y0)
lemma uL:V c8 er 14 er:=h7 g8 h8 (N (I (E (E c7)))) (b9 (O (E (I (F b8)))) Y0)
lemma uM:V c8 dp 14 dp:=h7 g8 h8 (O (I (E (E c7)))) Y0
lemma uN:V c8 fa 14 fa:=h7 g8 h8 (N (F (E (E c7)))) (b9 (O (F (E (I c7)))) N7)
lemma uO:V c8 es 14 es:=h7 g8 h8 (O (F (E (E c7)))) (b9 (N (H (H (F c7)))) N9)
lemma Vb:U ab6 ev 10:=Z (N (H (E (E c7)))) Dp
lemma uQ:V c8 ev 14 ev:=h7 g8 h8 (O (H (E (E c7)))) Vb
lemma uR:V c8 (B 3837) 14 (B 3837):=h7 g8 h8 (N (E (E (E c7)))) (b9 (O (E (E (E c7)))) B7)
lemma uS:V c8 ez 14 ez:=h7 g8 h8 (N (I (I (I c9)))) (b9 (N (F (H (I a8)))) N7)
lemma uT:V c8 (B 3838) 14 (B 3838):=h7 g8 h8 (O (I (I (I c9)))) (b9 (N (F (I (I c9)))) N7)
lemma uU:V c8 ds 14 ds:=h7 g8 h8 (O (F (I (I c9)))) N7
lemma Dz:U jw dq 7:=Z (N (H (I (I c9)))) V5
lemma Ea:U ty dy 7:=Z (O (H (I (I c9)))) Dz
lemma Vc:U xx dt 7:=Z (N (E (I (I c9)))) V5
lemma Eb:U uf dy 4:=Z (O (E (I (I c9)))) r6
lemma Vd:U yc dy 4:=Z (N (I (F (I c9)))) Eb
set_option maxHeartbeats 0 in
lemma fX:a5 lw 52672593970 2957246465 ib gl 0x139d231 9 [] Nr eg=AB:=by decide +kernel
lemma uV:U lw eg 9:=d9 (H (I l6)) (G (b9 (O (I (F (I c9)))) Ea) (G (b9 (N (F (F (I c9)))) Vc) (G (b9 (O (I (F (I c9)))) Vd) (G (a6 3063 Dg) (G (a6 3063 w8) a4))))) fX
lemma Ve:U oc dv 6:=Z (O (F (F (I c9)))) L8
lemma Vf:d0 ab5 5:=d5 (Z (N (H (F (I c9)))) (a7 L6))
lemma uW:d0 uv 6:=d5 (Z (O (H (F (I c9)))) (a7 C9))
lemma uX:U 4981971 dv 6:=Z (N (E (F (I c9)))) L8
set_option maxHeartbeats 0 in
lemma fY:a5 pg 59244658 809766017 gb iz 0x94a72 9 [] Ns ek=AB:=by decide +kernel
lemma Vg:U pg ek 9:=d9 (N (E (I l6))) (G (b9 (O (E (F (I c9)))) Ve) (G (a6 3069 Vf) (G (a6 3069 uW) (G (b9 (O (E (F (I c9)))) uX) a4)))) fY
lemma uY:U kn eg 9:=Z (N (I (H (I c9)))) Vg
lemma Vh:d0 uj 5:=d5 (Z (O (I (H (I c9)))) (a7 w8))
set_option maxHeartbeats 0 in
lemma fZ:a5 pf 25166192 877923333 ib iz 0x9ce72 9 [] Nt eg=AB:=by decide +kernel
lemma Vi:U pf eg 9:=d9 (O (E (I l6))) (G (b9 (O (I (F (I c9)))) E5) (G (a6 3063 w8) (G (a6 3063 G5) (G (a6 3063 Vh) a4)))) fZ
lemma Vj:U ra dt 9:=Z (N (F (H (I c9)))) Si
lemma Vk:d0 sn 8:=d5 (Z (O (F (H (I c9)))) (a7 V3))
lemma Vl:d0 sk 8:=d5 (Z (N (H (H (I c9)))) (a7 Vk))
lemma uZ:V gq eg 12 []:=b7 (b5 (N (I (E b4))) (I (E (E f1)))) (G O4 (G uV (G uY (G Vi (G (b9 (N (F (F (I c9)))) Vj) (G (a6 3063 Vl) a4)))))) (H (F p4))
lemma Vm:U it ei 8:=Z (O (H (H (I c9)))) C0
lemma vA:U 23628088726 eu 8:=Z (N (E (H (I c9)))) Vm
lemma vB:U it eu 8:=Z (O (E (H (I c9)))) C0
lemma vC:U 22900901205 eu 8:=Z (N (I (E (I c9)))) Uo
lemma vD:U xv eu 9:=d9 (I (F l6)) (G vC a4) (E (F p4))
lemma vE:U jk dp 9:=d9 (b5 (O (F (H b4))) (F (E (E f1)))) (G M6 a4) (I (H p4))
lemma vF:U lw dz 9:=Z (O (I (E (I c9)))) vE
lemma vG:U ir dz 9:=d9 (b5 (O (H (H b4))) (H (E (E f1)))) (G G9 a4) (F (H p4))
lemma vH:U 55629843648 dz 9:=Z (N (F (E (I c9)))) vG
lemma Ec:d0 ud 5:=d5 (Z (O (F (E (I c9)))) (a7 B8))
lemma vI:V gq eu 12 [fo]:=b7 (b5 (N (I (E b4))) (E (E (E f1)))) (G vA (G vB (G vD (G (b9 (N (H (E (I c9)))) vF) (G (b9 (N (H (E (I c9)))) vH) (G (a6 3039 Ec) a4)))))) (H (H p4))
lemma vJ:U mz ei 7:=Z (O (H (E (I c9)))) U9
lemma vK:U jc ei 8:=Z (N (E (E (I c9)))) Ut
lemma vL:U ll ea 8:=d9 (N (F (F l6))) (G O8 a4) (E (H p4))
lemma vM:U 25081937943 ei 8:=Z (O (E (E (I c9)))) vL
lemma vN:V gq ei 12 [fo,fh]:=b7 (b5 (N (I (E b4))) (I (I (I f2)))) (G vJ (G vK (G vM (G Vm (G (b9 (N (I (I (F c9)))) V8) a4))))) (I (E p4))
lemma vO:U sl dv 7:=Z (O (I (I (F c9)))) Dx
set_option maxHeartbeats 0 in
lemma gA:a5 kn 22599434560 2488534144 gb ng 20081 9 [] Ob ek=AB:=by decide +kernel
lemma Ed:U kn ek 9:=d9 (O (F (F l6))) (G (b9 (O (E (F (I c9)))) vO) (G (a6 3069 B8) (G (a6 3069 Ec) a4))) gA
lemma Vn:U ig dv 9:=Z (N (F (I (F c9)))) N1
lemma Vo:U oo dv 10:=d9 (N (H (F l6))) (G Vn a4) (F (E p4))
lemma Vp:U wl dv 10:=Z (O (F (I (F c9)))) Vo
lemma vQ:V gq ek 12 [63,fo,fh]:=b7 (b5 (N (I (E b4))) (F (I (I f2)))) (G Eo (G I3 (G Ed (G Vg (G (b9 (O (E (F (I c9)))) Vp) a4))))) (H (E p4))
lemma vR:U it en 8:=Z (N (H (I (F c9)))) I3
lemma vS:U 53448278065 du 7:=Z (O (H (I (F c9)))) Ru
lemma vT:U ta du 4:=Z (N (E (I (F c9)))) O7
set_option maxHeartbeats 0 in
lemma gB:a5 gq ml oe fs jg 0x5ef7b5e94a5653 12 [63,4032,fo,fh] Oe en=AB:=by decide +kernel
lemma vU:V gq en 12 [63,4032,fo,fh]:=b7 (b5 (N (I (E b4))) (H (I (I f2)))) (G vR (G Dw (G (b9 (O (E (I (F c9)))) E5) (G (b9 (N (I (F (F c9)))) vS) (G (b9 (O (E (I (F c9)))) Ea) (G (b9 (N (I (F (F c9)))) Th) (G (b9 (N (I (F (F c9)))) vT) (G (a6 3055 En) (G (b9 (O (E (I (F c9)))) Eb) (G (b9 (O (E (I (F c9)))) W2) (G (b9 (O (E (I (F c9)))) Cg) a4))))))))))) gB
lemma vV:V jp dp 8 []:=b7 (b5 (O (I (E b4))) (E (I (I f2)))) (G (a6 3967 L6) (G (a6 3967 B3) (G (a6 3967 D0) (G D6 (G (a6 3967 C9) a4))))) (E (E p4))
lemma vW:V jp du 8 [fp]:=b7 (b5 (O (I (E b4))) (I (F (I f2)))) (G N0 a4) (I (I p5))
lemma Y1:d0 tk 3:=t1 (O (H (F l6))) a4 (F (I p5))
lemma gC:a5 jp 59244650 aa9 gb kr 0xa463294a52 8 [fl,fp] Oi a3=AB:=by decide +kernel
lemma vX:V jp a3 8 [fl,fp]:=b7 (b5 (O (I (E b4))) (F (F (I f2)))) (G (a7 L6) (G (a7 Cn) (G (a7 B3) (G (a7 V2) (G (a7 D0) (G (a7 C9) (G (a7 Tv) (G (a7 Y1) a4)))))))) gC
lemma vY:V jp a3 8 [fp]:=c5 fl (N (H (H (F b6)))) vW (c4 (O (I (F (F c9)))) vX)
lemma vZ:V jp a3 8 []:=c5 fp (O (I (F (F a8)))) vV (c4 (O (I (F (E b6)))) vY)
lemma O0:d0 jp 8:=d5 (i7 vZ)
lemma Ee:d0 ug 8:=d5 (Z (N (F (F (F c9)))) (a7 O0))
lemma Ef:d0 kn 8:=d5 (Z (O (F (F (F c9)))) (a7 Ee))
lemma Vq:d0 lw 8:=d5 (Z (N (H (F (F c9)))) (a7 X2))
lemma Vr:d0 pg 8:=d5 (Z (O (H (F (F c9)))) (a7 O0))
lemma wA:U 21474837780 dy 4:=Z (N (E (F (F c9)))) O6
lemma wB:U ta dy 4:=Z (O (E (F (F c9)))) O6
lemma Vs:d0 it 7:=d5 (Z (N (I (H (F c9)))) (a7 x7))
lemma wC:U km dt 9:=Z (O (I (H (F c9)))) Tm
lemma wD:V gg dt 10 []:=b7 (b5 (N (F (E b4))) (H (F (I f2)))) (G Ul (G wC a4)) (H (I p5))
lemma Vt:U re dz 8:=Z (N (F (H (F c9)))) G9
lemma wE:V gg dz 10 [fo]:=b7 (b5 (N (F (E b4))) (E (F (I f2)))) (G G9 (G Vt a4)) (E (I p5))
lemma wF:V gx fa 9 []:=b7 (b5 (N (E (F b4))) (I (H (I f2)))) (G (b9 (O (F (H (F c9)))) Ck) a4) (I (F p5))
lemma wG:U ob ds 4:=Z (N (H (H (F c9)))) Up
set_option maxHeartbeats 0 in
lemma gD:a5 gx rh ss fv gf 0x273a4652 9 [fh] Om ds=AB:=by decide +kernel
lemma wH:V gx ds 9 [fh]:=b7 (b5 (N (E (F b4))) (F (H (I f2)))) (G Cb (G Ry (G V5 (G wG (G (a6 3839 Tt) (G (a6 3839 z3) a4)))))) gD
lemma wI:V gx ds 9 []:=c5 fh (O (H (E (I c7)))) wF (c4 (O (F (I (E a8)))) wH)
lemma wJ:U gx ds 9:=i7 wI
lemma wK:U km dv 9:=Z (O (H (H (F c9)))) wJ
lemma Y2:d0 nr 5:=d5 (Z (N (E (H (F c9)))) (a7 B8))
lemma Vu:U ir dq 8:=d9 (b5 (O (H (H b4))) (H (H (I f2)))) (G Dz (G (a6 3583 Y2) (G (a6 3583 C9) (G (a6 3583 B4) a4)))) (F (F p5))
lemma wL:U ir dv 8:=Z (O (E (H (F c9)))) Vu
set_option maxHeartbeats 0 in
lemma gE:a5 gg lg me fr mu 0x4e948c650 10 [fo,fh] Oo dv=AB:=by decide +kernel
lemma wM:V gg dv 10 [fo,fh]:=b7 (b5 (N (F (E b4))) (E (H (I f2)))) (G wK (G Dx (G wL (G (a6 4093 B5) (G (a6 4093 Y2) (G (a6 4093 E4) (G (a6 4093 C9) a4))))))) gE
lemma wN:U rj eb 8:=Z (N (I (E (F c9)))) G9
lemma wO:V gg eb 10 [4032,fo,fh]:=b7 (b5 (N (F (E b4))) (I (E (I f2)))) (G wN a4) (H (F p5))
lemma wP:V gg ee 10 [4032,fo,fh,fq]:=b7 (b5 (N (F (E b4))) (F (E (I f2)))) (G Uz a4) (E (F p5))
lemma Vv:d0 mi 5:=d5 (Z (O (I (E (F c9)))) (a7 q6))
set_option maxHeartbeats 0 in
lemma gF:a5 gg lg me fr kz 0x149d2948c632 10 [4032,fo,fl,fh,fq] Os dq=AB:=by decide +kernel
lemma wQ:V gg dq 10 [4032,fo,fl,fh,fq]:=b7 (b5 (N (F (E b4))) (H (E (I f2)))) (G Dz (G Vu (G (a6 3583 Ee) (G (a6 3583 B5) (G (a6 3583 H5) (G (a6 3583 Y2) (G (a6 3583 E4) (G (a6 3583 C9) (G (a6 3583 Vv) a4))))))))) gF
lemma wR:V gg dq 10 [4032,fo,fh,fq]:=c5 fl (O (E (E (H b8)))) wP (c4 (N (F (E (F c9)))) wQ)
lemma wS:U km du 9:=Z (O (F (E (F c9)))) Dn
lemma wT:V gg du 10 [4032,fo,fh,fq,fj]:=b7 (b5 (N (F (E b4))) (E (E (I f2)))) (G wS a4) (I (H p5))
lemma wU:V gg dr 10 [4032,fo,fl,fh,fq,fj]:=b7 (b5 (N (F (E b4))) (I (I (F f2)))) (G Dn a4) (F (H p5))
lemma wV:V im ez 9 []:=b7 (b5 (O (E (I b4))) (F (I (F f2)))) (G (b9 (N (F (H (I a8)))) M2) (G (b9 (N (F (H (I a8)))) P1) (G (b9 (N (F (H (I a8)))) Y6) (G (b9 (N (F (H (I a8)))) Y7) (G (b9 (N (F (H (I a8)))) N6) (G (b9 (N (E (H (I c7)))) Sh) a4)))))) (H (H p5))
set_option maxHeartbeats 0 in
lemma gG:a5 im wu yx fv jn 0x2729ce94a5252 9 [fo] Ow ds=AB:=by decide +kernel
lemma wW:V im ds 9 [fo]:=b7 (b5 (O (E (I b4))) (H (I (F f2)))) (G M2 (G P1 (G Y6 (G Y7 (G Xu (G N6 (G (a6 3839 E4) (G (a6 3839 P4) (G (a6 3839 Bs) (G (a6 3839 M1) a4)))))))))) gG
lemma wX:V im ds 9 []:=c5 fo (O (E (E (I c7)))) wV (c4 (N (E (I (E b8)))) wW)
lemma Y3:U im ds 9:=i7 wX
lemma wY:V gg ds 10 [4032,fo,fl,fh,fq,fj,fk]:=b7 (b5 (N (F (E b4))) (E (I (F f2)))) (G Y3 a4) (E (H p5))
lemma wZ:V gg dp 10 [4032,fo,fl,fh,fq,fm,fj,fk]:=b7 (b5 (N (F (E b4))) (I (F (F f2)))) (G Uk a4) (I (E p5))
lemma Y4:d0 mh 5:=d5 (Z (N (H (E (F c9)))) (a7 q6))
set_option maxHeartbeats 0 in
lemma gH:a5 gg lg me fr 0x10842108421084210 0x14a5294a5294a4652 10 [4032,fo,fl,fh,fq,fp,fm,fj,fk] Oz a3=AB:=by decide +kernel
lemma xA:V gg a3 10 [4032,fo,fl,fh,fq,fp,fm,fj,fk]:=b7 (b5 (N (F (E b4))) (F (F (F f2)))) (G (a7 D8) (G (a7 E3) (G (a7 Ee) (G (a7 H5) (G (a7 N2) (G (a7 Y2) (G (a7 Vv) (G (a7 P5) (G (a7 E4) (G (a7 M1) (G (a7 U2) (G (a7 Y4) (G (a7 P4) a4))))))))))))) gH
lemma xB:V gg a3 10 [4032,fo,fl,fh,fq,fm,fj,fk]:=c5 fp (O (I (F (F a8)))) wZ (c4 (O (H (E (F c9)))) xA)
lemma xC:V gg a3 10 [4032,fo,fl,fh,fq,fj,fk]:=c5 fm (N (F (F (F a8)))) wY (c4 (N (E (E (F c9)))) xB)
lemma xD:V gg a3 10 [4032,fo,fl,fh,fq,fj]:=c5 fk (N (H (F (F a8)))) wU (c4 (O (E (E (F c9)))) xC)
lemma xE:V gg a3 10 [4032,fo,fh,fq,fj]:=c5 fl (N (H (H (F b6)))) wT (c4 (N (I (I (H c9)))) xD)
lemma xF:V gg a3 10 [4032,fo,fh,fq]:=c5 fj (N (E (F (F a8)))) wR (c4 (O (I (I (H c9)))) xE)
lemma xG:V gg a3 10 [4032,fo,fh]:=c5 fq (O (H (F (F b6)))) wO (c4 (N (F (I (H c9)))) xF)
lemma xH:V gg a3 10 [fo,fh]:=c5 4032 (O (I (I (F a8)))) wM (c4 (O (F (I (H c9)))) xG)
lemma xI:V gg a3 10 [fo]:=c5 fh (O (E (I (F a8)))) wE (c4 (N (E (E (I c7)))) xH)
lemma xJ:V gg a3 10 []:=c5 fo (O (F (I (F a8)))) wD (c4 (N (E (I (E b8)))) xI)
lemma xK:d0 gg 10:=d5 (i7 xJ)
lemma Eg:d0 tx 10:=d5 (Z (N (H (I (H c9)))) (a7 xK))
lemma xL:d0 58902187446 10:=d5 (Z (O (H (I (H c9)))) (a7 D3))
lemma xM:U 18253612113 dy 4:=Z (N (E (I (H c9)))) O6
lemma xN:V nn eg 10 []:=b7 (N (E (F l6))) (G O4 a4) (F (E p5))
lemma Vw:U xt dy 9:=Z (O (E (I (H c9)))) D9
lemma xO:V nn dy 10 [fo]:=b7 (O (E (F l6))) (G Vw a4) (H (E p5))
lemma xP:V nn dy 10 []:=c5 fo (N (I (F (H c9)))) xN (c4 (N (E (I (E b8)))) xO)
lemma xQ:U nn dy 10:=i7 xP
lemma xR:U jp ed 9:=Z (O (I (F (H c9)))) Ed
lemma xS:V jf ed 10 []:=b7 (b5 (O (F (E b4))) (H (F (F f2)))) (G xR a4) (E (E p5))
lemma xT:U jf dv 10:=d9 (b5 (O (F (E b4))) (E (F (F f2)))) (G Vn (G Cd a4)) (I (I p6))
lemma xU:V jf ex 10 [fo]:=v8 [fo] (b9 (O (I (E (H b8)))) xT)
lemma xV:U nd ee 8:=Z (N (F (F (H c9)))) Xn
lemma xW:V jf ee 10 [4032,fo]:=b7 (b5 (O (F (E b4))) (I (H (F f2)))) (G xV a4) (F (I p6))
lemma xX:V jf ea 10 [4032,fo,fl]:=b7 (b5 (O (F (E b4))) (F (H (F f2)))) (G U9 a4) (H (I p6))
set_option maxHeartbeats 0 in
lemma gI:a5 jf vo ux fz kr 0xb5294ac633 10 [63,4032,fo,fl] Pg dq=AB:=by decide +kernel
lemma xY:V jf dq 10 [63,4032,fo,fl]:=b7 (b5 (O (F (E b4))) (H (H (F f2)))) (G z4 (G (a6 3583 Vk) (G (a6 3583 O0) (G Sg (G (a6 3583 M4) (G (a6 3583 B3) (G (a6 3583 V2) (G (a6 3583 Y1) a4)))))))) gI
lemma xZ:V jf dq 10 [4032,fo,fl]:=c5 63 (O (F (I (E b8)))) xX (c4 (O (F (F (H c9)))) xY)
lemma yA:V jf dq 10 [4032,fo]:=c5 fl (O (E (E (H b8)))) xW (c4 (N (H (F (H c9)))) xZ)
lemma yB:V jf dq 10 [fo]:=c5 4032 (O (H (E (H b8)))) xU (c4 (O (H (F (H c9)))) yA)
lemma yC:V jf dq 10 []:=c5 fo (O (H (I (E b8)))) xS (c4 (N (E (I (E b8)))) yB)
lemma yD:U jf dq 10:=i7 yC
lemma Vx:U L0 dy 10:=Z (N (E (F (H c9)))) yD
abbrev eF:=l8 gq ml Ph dy
abbrev eG:=B0 gq ml oe fs iy
abbrev Bp:=v0 fs iy vg 12 [63,4032,fo,fl,fh] gq eF
abbrev K9:=Bp.flatMap (fun s=>v4 gq fs iy 11 (AB,s))
abbrev K5:=Hd gq ml oe fs iy 11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma dJ:(K9.take 4).all (K5)=AB:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma dK:((K9.drop 4).take 14).all (K5)=AB:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma dL:((K9.drop 18).take 6).all (K5)=AB:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma dM:(K9.drop 24).all (K5)=AB:=by decide +kernel
lemma eD:K9.all (K5)=AB:=Yf dJ (q7 dK (q7 dL dM))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gJ:Bp.all (eG 12)=AB:=Fm gq ml oe fs iy 9 Bp (by decide +kernel) eD
lemma yE:V gq dy 12 [63,4032,fo,fl,fh]:=b7 (b5 (N (I (E b4))) (E (H (F f2)))) (G E5 (G Ea (G (a6 3071 Cs) (G (a6 3071 Ef) (G (a6 3071 Vq) (G (a6 3071 Vr) (G wA (G Cg (G wB (G W2 (G Vd (G Eb (G (a6 3071 Vh) (G (a6 3071 I0) (G (a6 3071 En) (G (a6 3071 Ec) (G (a6 3071 G5) (G (a6 3071 w8) (G (a6 3071 Vf) (G (a6 3071 B8) (G (a6 3071 Dg) (G (a6 3071 Vs) (G (a6 3071 Eg) (G (a6 3071 xL) (G xM (G xQ (G Vw (G Vx a4)))))))))))))))))))))))))))) gJ
lemma yF:V gq dy 12 [63,4032,fo,fh]:=c5 fl (O (E (F (H c9)))) vU (c4 (N (I (H (H c9)))) yE)
lemma yG:V gq dy 12 [63,fo,fh]:=c5 4032 (O (I (H (H c9)))) vQ (c4 (N (F (H (H c9)))) yF)
lemma yH:V gq dy 12 [fo,fh]:=c5 63 (O (F (H (H c9)))) vN (c4 (N (H (H (H c9)))) yG)
lemma yI:V gq dy 12 [fo]:=c5 fh (O (H (H (H c9)))) vI (c4 (N (E (E (I c7)))) yH)
lemma yJ:V gq dy 12 []:=c5 fo (N (I (F (H c9)))) uZ (c4 (N (E (I (E b8)))) yI)
lemma O1:U gq dy 12:=i7 yJ
lemma yK:V c8 eu 14 eu:=h7 g8 h8 (N (E (H (H c9)))) (b9 (O (E (H (H c9)))) O1)
lemma yL:V c8 en 14 en:=h7 g8 h8 (N (I (E (H c9)))) (b9 (O (E (I (F c9)))) O1)
lemma yM:U xy eo 9:=d9 (I (H l6)) (G Ez a4) (E (I p6))
lemma Vy:U ya eo 9:=Z (O (I (E (H c9)))) Dw
lemma yN:U 23991510422 eo 9:=Z (N (F (E (H c9)))) Vy
lemma yO:U xr eo 9:=d9 (N (F (H l6))) (G Ez a4) (I (F p6))
lemma yP:U L3 eg 10:=d9 (O (F (H l6))) (G Vi a4) (F (F p6))
lemma yQ:U 494262109 eo 10:=Z (O (F (E (H c9)))) yP
lemma yR:d0 ow 5:=d5 (Z (N (H (E (H c9)))) (a7 B8))
lemma yS:U wp dp 6:=d9 (N (H (H l6))) (G (a6 3967 W9) a4) (H (F p6))
lemma Vz:U ab4 dw 6:=Z (O (H (E (H c9)))) yS
lemma yT:U ab0 dw 8:=d9 (O (H (H l6))) (G P7 (G (a6 4091 D5) (G Vz a4))) (E (F p6))
lemma yU:U 29444126400 dw 8:=Z (N (E (E (H c9)))) yT
set_option maxHeartbeats 0 in
lemma gK:a5 xq 26894434368 2556769920 gm iz 0x8c691 10 [] Pn dw=AB:=by decide +kernel
lemma yV:U xq dw 10:=d9 (N (E (H l6))) (G (a6 4091 V3) (G (a6 4091 yR) (G Ci (G yU a4)))) gK
abbrev Hf:=l8 c8 jv Po eo
abbrev eH:=B0 c8 jv nm fu jg
abbrev gW:CY i1:=[⟨0,Nat.sub 0x6297ade739d294 (f8 Hf),Hf⟩]
set_option maxHeartbeats 0 in
lemma gL:gW.all (eH 14)=AB:=by decide +kernel
lemma yW:V c8 eo 14 eo:=E7 (b5 (N (H (E b4))) (I (E (F f2)))) (G yM (G yN (G yO (G yQ (G (b9 (O (E (E (H c9)))) yV) (G (a6 3067 Eg) (G (b9 (O (E (E (H c9)))) Vz) (G (a6 3067 Ef) (G (a6 3067 L7) (G Vy (G (a6 3067 D5) a4))))))))))) gL
lemma Wa:d0 ab2 8:=d5 (Z (N (I (I (E c9)))) (a7 V4))
abbrev Hg:=l8 c8 jv Pp ek
abbrev eI:=B0 c8 jv nm fu gf
abbrev gX:CY i1:=[⟨0,Nat.sub 0x2b3952b5 (f8 Hg),Hg⟩]
lemma gM:gX.all (eI 14)=AB:=by decide +kernel
lemma yX:V c8 ek 14 ek:=E7 (b5 (N (H (E b4))) (F (E (F f2)))) (G Eo (G I3 (G Ed (G (b9 (O (E (F (I c9)))) B7) (G (b9 (O (E (F (I c9)))) Vp) (G (a6 3069 Wa) a4)))))) gM
lemma yY:V c8 eg 14 eg:=h7 g8 h8 (O (I (I (E c9)))) (b9 (O (I (F (I c9)))) O1)
lemma yZ:V c8 ei 14 ei:=h7 g8 h8 (N (F (I (E c9)))) (b9 (O (F (I (E c9)))) O1)
lemma zA:V c8 dy 14 dy:=h7 g8 h8 (N (H (I (E c9)))) O1
lemma zB:U 15036113806 dz 9:=Z (O (H (I (E c9)))) Tp
lemma zC:U 11998638784 dz 9:=Z (N (E (I (E c9)))) Cz
lemma zD:U rq dz 7:=Z (O (E (I (E c9)))) Te
lemma zE:U sx dz 7:=Z (N (I (F (E c9)))) Di
lemma zF:U s3 dz 7:=Z (O (I (F (E c9)))) D6
lemma zG:U wq dz 10:=d9 (O (E (H l6))) (G zD (G zE (G zF (G Tf a4)))) (I (H p6))
lemma zH:U oo dz 10:=Z (N (F (F (E c9)))) zG
abbrev Hh:=l8 c8 jv Pr dz
abbrev eJ:=B0 c8 jv nm fu gf
abbrev gY:CY i1:=[⟨0,Nat.sub 0x274a52b5 (f8 Hh),Hh⟩]
lemma gN:gY.all (eJ 14)=AB:=by decide +kernel
lemma zI:V c8 dz 14 dz:=E7 (b5 (N (H (E b4))) (H (E (F f2)))) (G Vt (G Sv (G zB (G zC (G Se (G zH a4)))))) gN
lemma zJ:V c8 du 14 du:=h7 g8 h8 (O (F (F (E c9)))) N9
lemma zK:U ke ep 7:=Z (N (H (F (E c9)))) g5
lemma zL:U 2929344 ep 7:=Z (O (H (F (E c9)))) g5
lemma zM:U oj eb 7:=Z (N (E (F (E c9)))) U7
lemma zN:V gy ep 11 []:=b7 (b5 (O (E (H b4))) (E (E (F f2)))) (G zK (G zL (G (b9 (O (E (F (E c9)))) M9) (G (b9 (N (I (H (E c9)))) zM) a4)))) (F (H p6))
lemma zO:V gy fg 11 [fq]:=v8 [fq] (b9 (O (I (F (E c7)))) Dy)
lemma zP:V gy ec 11 [fq,fj]:=b7 (b5 (O (E (H b4))) (I (I (H f2)))) (G Dp a4) (H (H p6))
lemma zQ:V gy ev 11 [fq,fj,fk]:=b7 (b5 (O (E (H b4))) (F (I (H f2)))) (G Vb a4) (E (H p6))
lemma zR:V gy et 11 [fq,fm,fj,fk]:=b7 (b5 (O (E (H b4))) (H (I (H f2)))) (G Va a4) (I (E p6))
lemma zS:U lq dw 9:=Z (O (I (H (E c9)))) Z0
lemma Wb:U gz dw 9:=Z (N (F (H (E c9)))) P2
lemma zT:U 10652160 dw 4:=Z (O (F (H (E c9)))) x3
lemma zU:U 167813760 dw 4:=Z (N (H (H (E c9)))) x3
lemma zV:U yr dw 4:=Z (O (H (H (E c9)))) x3
set_option maxHeartbeats 0 in
lemma gO:a5 gy py oh ic jg 0x52d6b5a948c652 11 [fq,fp,fm,fj,fk] Pw dw=AB:=by decide +kernel
lemma zW:V gy dw 11 [fq,fp,fm,fj,fk]:=b7 (b5 (O (E (H b4))) (E (I (H f2)))) (G M9 (G M8 (G zS (G Wb (G P7 (G Uh (G zT (G x3 (G zU (G zV (G (a6 4091 U0) a4))))))))))) gO
lemma zX:V gy dw 11 [fq,fm,fj,fk]:=c5 fp (N (E (H (E c9)))) zR (c4 (O (E (H (E c9)))) zW)
lemma zY:V gy dw 11 [fq,fj,fk]:=c5 fm (N (I (E (E c9)))) zQ (c4 (O (I (E (E c9)))) zX)
lemma zZ:V gy dw 11 [fq,fj]:=c5 fk (N (E (F (I b6)))) zP (c4 (N (F (E (E c9)))) zY)
lemma qa:V gy dw 11 [fq]:=c5 fj (O (F (E (E c9)))) zO (c4 (N (H (E (E c9)))) zZ)
lemma qb:V gy dw 11 []:=c5 fq (O (H (E (E c9)))) zN (c4 (N (E (E (E c9)))) qa)
lemma Wc:U gy dw 11:=i7 qb
lemma qc:U St dw 12:=d9 (I (E l6)) (G Wc a4) (F (E p6))
lemma qd:V c8 dw 14 dw:=h7 g8 h8 (O (E (E (E c9)))) qc
lemma qe:U wn dv 12:=d9 (N (F (E l6))) (G B7 a4) (H (E p6))
lemma qf:V c8 dv 14 dv:=h7 g8 h8 (N (I (I f6))) qe
lemma qg:U ol dt 10:=d9 (O (F (E l6))) (G Vj a4) (E (E p6))
lemma qh:U 54774414579 dt 10:=Z (N (O (I (I f6)))) qg
abbrev Hi:=l8 c8 jv Qa dt
abbrev eK:=B0 c8 jv nm fu jg
abbrev gZ:CY i1:=[⟨0,Nat.sub 0x5eb5b4e739ceb5 (f8 Hi),Hi⟩]
set_option maxHeartbeats 0 in
lemma gP:gZ.all (eK 14)=AB:=by decide +kernel
lemma qi:V c8 dt 14 dt:=E7 (b5 (N (H (E b4))) (I (F (H f2)))) (G Tg (G N4 (G (a6 4087 H6) (G qh (G Xv (G Xw (G (a6 4087 D3) (G Vc (G (a6 4087 Vl) (G (a6 4087 Wa) (G (a6 4087 X1) a4))))))))))) gP
lemma Wd:U sk dx 9:=Z (O (O (I (I f6)))) Y3
lemma We:U sn dx 9:=Z (I (F (I f6))) Wd
lemma qj:U 31625172829 dx 10:=Z (F (F (I f6))) Vo
lemma Wf:U xo dx 10:=Z (H (F (I f6))) Ts
lemma qk:U 28998219483 dx 10:=Z (E (F (I f6))) Wf
abbrev Hj:=l8 c8 jv Qb dx
abbrev eL:=B0 c8 jv nm fu kr
abbrev hE:CY i1:=[⟨0,Nat.sub 0x9ce739d295 (f8 Hj),Hj⟩]
lemma gQ:hE.all (eL 14)=AB:=by decide +kernel
lemma ql:V c8 dx 14 dx:=E7 (b5 (N (H (E b4))) (F (F (H f2)))) (G V8 (G Wd (G We (G (a6 4094 H6) (G (a6 4094 D3) (G qj (G qk (G Wf a4)))))))) gQ
lemma qm:U rd dq 9:=Z (N (H (I f6))) Y3
lemma qn:U fy dq 9:=Z (N (O (H (I f6)))) Ds
lemma qo:V gj dq 10 []:=b7 (b5 (O (H (E b4))) (H (F (H f2)))) (G qm (G qn a4)) (I (I p7))
lemma qp:V gj ds 10 [fj]:=b7 (b5 (O (H (E b4))) (E (F (H f2)))) (G Y3 (G Ds a4)) (F (I p7))
lemma qq:V gj dp 10 [fm,fj]:=b7 (b5 (O (H (E b4))) (I (H (H f2)))) (G M7 (G Dq a4)) (H (I p7))
lemma qr:V gj du 10 [fp,fm,fj]:=b7 (b5 (O (H (E b4))) (F (H (H f2)))) (G Sy a4) (E (I p7))
lemma qs:V gj dr 10 [fl,fp,fm,fj]:=b7 (b5 (O (H (E b4))) (H (H (H f2)))) (G Ug a4) (I (F p7))
lemma qt:V gj dw 10 [fl,fp,fm,fj,fk]:=b7 (b5 (O (H (E b4))) (E (H (H f2)))) (G Wb a4) (F (F p7))
lemma qu:V gj dt 10 [ft,fl,fp,fm,fj,fk]:=b7 (b5 (O (H (E b4))) (I (E (H f2)))) (G N4 a4) (H (F p7))
lemma qv:V gj dv 10 [ft,fo,fl,fp,fm,fj,fk]:=b7 (b5 (O (H (E b4))) (F (E (H f2)))) (G P2 a4) (E (F p7))
lemma Wg:d0 rd 8:=d5 (Z (O (O (H (I f6)))) (a7 V3))
lemma qw:V fy dq 8 []:=b7 (b5 (N (H (H b4))) (H (E (H f2)))) (G U7 a4) (I (H p7))
lemma qx:U nq dp 6:=Z (I (E (I f6))) D2
lemma qy:V fy dp 8 [fj]:=b7 (b5 (N (H (H b4))) (E (E (H f2)))) (G qx a4) (F (H p7))
lemma qz:V fy dr 8 [fp,fj]:=b7 (b5 (N (H (H b4))) (I (I (E f2)))) (G (a6 2047 U2) (G De (G D4 (G (a6 2047 X7) (G (a6 2047 Dm) a4))))) (H (H p7))
lemma q10:V fy dz 8 [fp,fj,fk]:=b7 (b5 (N (H (H b4))) (F (I (E f2)))) a4 (E (H p7))
lemma q11:V fy ds 8 [fh,fp,fj,fk]:=b7 (b5 (N (H (H b4))) (H (I (E f2)))) (G X8 a4) (I (E p7))
lemma q12:V fy a3 8 [fh,fp,fm,fj,fk]:=b7 (b5 (N (H (H b4))) (E (I (E f2)))) (G (a7 U2) (G (a7 Ep) (G (a7 X9) (G (a7 P5) (G (a7 W9) a4))))) (F (E p7))
lemma q13:V fy a3 8 [fh,fp,fj,fk]:=c5 fm (N (F (F (F a8)))) q11 (c4 (F (E (I f6))) q12)
lemma q14:V fy a3 8 [fp,fj,fk]:=c5 fh (O (E (I (F a8)))) q10 (c4 (H (E (I f6))) q13)
lemma q15:V fy a3 8 [fp,fj]:=c5 fk (N (H (F (F a8)))) qz (c4 (O (H (E (H b6)))) q14)
lemma q16:V fy a3 8 [fj]:=c5 fp (O (I (F (F a8)))) qy (c4 (O (E (E (I b6)))) q15)
lemma q17:V fy a3 8 []:=c5 fj (N (E (F (F a8)))) qw (c4 (N (E (E (I a8)))) q16)
lemma Eh:d0 fy 8:=d5 (i7 q17)
lemma q18:U ia dz 7:=Z (E (E (I f6))) Cx
lemma q19:V gj dz 10 [4032,ft,fo,fl,fp,fm,fj,fk]:=b7 (b5 (O (H (E b4))) (I (F (E f2)))) (G (a6 4063 D7) (G (a6 4063 E3) (G (a6 4063 Wg) (G (a6 4063 Eh) (G (a6 4063 B5) (G q18 a4)))))) (H (E p7))
set_option maxHeartbeats 0 in
lemma gR:a5 gj lx mw gm ks zy 10 [4032,ft,fo,fl,fh,fp,fm,fj,fk] Qr a3=AB:=by decide +kernel
lemma q1a:V gj a3 10 [4032,ft,fo,fl,fh,fp,fm,fj,fk]:=b7 (b5 (O (H (E b4))) (F (F (E f2)))) (G (a7 D7) (G (a7 E3) (G (a7 Wg) (G (a7 Eh) (G (a7 B5) (G (a7 H4) (G (a7 y9) (G (a7 Co) (G (a7 P5) (G (a7 E4) (G (a7 M1) (G (a7 Y4) (G (a7 P4) (G (a7 X7) (G (a7 B4) (G (a7 Dm) (G (a7 W9) a4))))))))))))))))) gR
lemma q1b:V gj a3 10 [4032,ft,fo,fl,fp,fm,fj,fk]:=c5 fh (O (E (I (F a8)))) q19 (c4 (N (I (F f6))) q1a)
lemma q1c:V gj a3 10 [ft,fo,fl,fp,fm,fj,fk]:=c5 4032 (O (I (I (F a8)))) qv (c4 (N (O (I (F f6)))) q1b)
lemma q1d:V gj a3 10 [ft,fl,fp,fm,fj,fk]:=c5 fo (O (F (I (F a8)))) qu (c4 (O (O (I (F f6)))) q1c)
lemma q1e:V gj a3 10 [fl,fp,fm,fj,fk]:=c5 ft (N (F (H (F b6)))) qt (c4 (I (F (F f6))) q1d)
lemma q1f:V gj a3 10 [fl,fp,fm,fj]:=c5 fk (N (H (F (F a8)))) qs (c4 (F (F (F f6))) q1e)
lemma q1g:V gj a3 10 [fp,fm,fj]:=c5 fl (N (H (H (F b6)))) qr (c4 (H (F (F f6))) q1f)
lemma q1h:V gj a3 10 [fm,fj]:=c5 fp (O (I (F (F a8)))) qq (c4 (E (F (F f6))) q1g)
lemma q1i:V gj a3 10 [fj]:=c5 fm (N (F (F (F a8)))) qp (c4 (N (H (E (I a8)))) q1h)
lemma q1j:V gj a3 10 []:=c5 fj (N (E (F (F a8)))) qo (c4 (N (E (E (I a8)))) q1i)
lemma q1k:d0 gj 10:=d5 (i7 q1j)
lemma q1l:d0 33806219231 11:=d5 (Z (N (H (F f6))) (a7 Dd))
lemma q1m:d0 385877463 7:=d5 (Z (N (O (H (F f6)))) (a7 W6))
lemma q1n:d0 29444124699 8:=d5 (Z (O (O (H (F f6)))) (a7 H2))
lemma q1o:U lm eb 6:=Z (I (E (F f6))) Ek
lemma Wh:U wc eb 7:=d9 (N (H (E l6))) (G q1o a4) (E (E p7))
lemma q1p:U 352408917 dx 7:=Z (F (E (F f6))) Wh
lemma q1q:U ab8 dx 7:=d9 (O (H (E l6))) (G Z1 a4) (I (I p8))
lemma q1r:U 620910949 dx 7:=Z (H (E (F f6))) Wh
lemma q1s:V gv dx 10 []:=b7 (b5 (N (E (E b4))) (H (F (E f2)))) (G q1p (G q1q (G q1r a4))) (F (I p8))
lemma q1t:U wj dv 6:=Z (E (E (F f6))) E5
lemma q1u:V gv dv 10 [63]:=b7 (b5 (N (E (E b4))) (E (F (E f2)))) (G q1t (G Ve a4)) (H (I p8))
lemma Ei:U ig dt 8:=Z (N (I (H f6))) Tc
lemma Wi:U pf dt 8:=Z (N (O (I (H f6)))) Ei
lemma q1v:V gv dt 10 [63,4032]:=b7 (b5 (N (E (E b4))) (I (H (E f2)))) (G Wi (G Ei a4)) (E (I p8))
lemma q1w:U tn dw 8:=Z (O (O (I (H f6)))) Wi
lemma q1x:V gv dw 10 [63,4032,fo]:=b7 (b5 (N (E (E b4))) (F (H (E f2)))) (G Td (G q1w a4)) (I (F p8))
lemma Wj:U tn dy 8:=Z (I (F (H f6))) Ei
lemma q1y:U ig ds 8:=Z (F (F (H f6))) Wj
lemma q1z:V gv ds 10 [63,4032,ft,fo]:=b7 (b5 (N (E (E b4))) (H (H (E f2)))) (G q1y a4) (F (F p8))
lemma q1A:V gv dq 10 [63,4032,ft,fo,fm]:=b7 (b5 (N (E (E b4))) (E (H (E f2)))) (G z4 a4) (H (F p8))
lemma q1B:U lm du 6:=Z (H (F (H f6))) Z1
lemma q1C:V gv du 10 [63,4032,ft,fo,fm,fj]:=b7 (b5 (N (E (E b4))) (I (E (E f2)))) (G N0 (G q1B a4)) (E (F p8))
lemma q1D:V gv dy 10 [63,4032,ft,fo,fl,fm,fj]:=b7 (b5 (N (E (E b4))) (F (E (E f2)))) (G Wj a4) (I (H p8))
lemma Ej:d0 wj 5:=d5 (Z (E (F (H f6))) (a7 I0))
lemma Wk:d0 L5 6:=d5 (Z (N (H (H f6))) (a7 Br))
lemma q1E:V gv a3 10 [63,4032,ft,fo,fl,fm,fj,gp]:=b7 (b5 (N (E (E b4))) (H (E (E f2)))) (G (a7 D5) (G (a7 Ej) (G (a7 B6) (G (a7 Wk) (G (a7 w8) (G (a7 G5) (G (a7 y6) (G (a7 W8) a4)))))))) (F (H p8))
lemma q1F:V gv a3 10 [63,4032,ft,fo,fl,fm,fj]:=c5 gp (N (O (H (H f6)))) q1D (c4 (O (O (H (H f6)))) q1E)
lemma q1G:V gv a3 10 [63,4032,ft,fo,fm,fj]:=c5 fl (N (H (H (F b6)))) q1C (c4 (I (E (H f6))) q1F)
lemma q1H:V gv a3 10 [63,4032,ft,fo,fm]:=c5 fj (N (E (F (F a8)))) q1A (c4 (F (E (H f6))) q1G)
lemma q1I:V gv a3 10 [63,4032,ft,fo]:=c5 fm (N (F (F (F a8)))) q1z (c4 (H (E (H f6))) q1H)
lemma q1J:V gv a3 10 [63,4032,fo]:=c5 ft (N (F (H (F b6)))) q1x (c4 (E (E (H f6))) q1I)
lemma q1K:V gv a3 10 [63,4032]:=c5 fo (O (F (I (F a8)))) q1v (c4 (N (I (E f6))) q1J)
lemma q1L:V gv a3 10 [63]:=c5 4032 (O (I (I (F a8)))) q1u (c4 (N (O (I (E f6)))) q1K)
lemma q1M:V gv a3 10 []:=c5 63 (O (H (I (F a8)))) q1s (c4 (N (H (H (E a8)))) q1L)
lemma Wl:d0 gv 10:=d5 (i7 q1M)
lemma q1N:d0 20406075411 5:=d5 (Z (O (O (I (E f6)))) (a7 z3))
lemma q1O:d0 28353601562 6:=d5 (Z (I (F (E f6))) (a7 L7))
lemma Wm:d0 11714604 4:=d5 (Z (F (F (E f6))) (a7 Da))
lemma q1P:V gh dv 12 []:=b7 (b5 (O (E (E b4))) (E (E (E f2)))) (G P2 (G B7 a4)) (H (H p8))
lemma q1Q:V gh dw 12 [4032]:=b7 (b5 (O (E (E b4))) (N (I v7))) (G M8 (G Wc a4)) (E (H p8))
lemma q1R:V gh eb 12 [4032,ft]:=b7 (b5 (O (E (E b4))) (N (O (I v7)))) (G Uc a4) (I (E p8))
lemma q1S:V gh ds 12 [4032,ft,fq]:=b7 (b5 (O (E (E b4))) (O (O (I v7)))) (G Ew (G By a4)) (F (E p8))
lemma q1T:V gh dq 12 [4032,ft,fq,fm]:=b7 (b5 (O (E (E b4))) (N (F v7))) (G G8 (G Ss (G H1 a4))) (H (E p8))
lemma q1U:V gh dy 12 [4032,ft,fq,fm,fj]:=b7 (b5 (O (E (E b4))) (N (O (F v7)))) (G Vx a4) (E (E p8))
lemma q1V:V gh dr 12 [4032,ft,fq,fm,fj,gp]:=b7 (b5 (O (E (E b4))) (O (O (F v7)))) (G N1 a4) (I L1)
lemma q1W:V gh dx 12 [4032,ft,fq,fm,fj,gp,fk]:=b7 (b5 (O (E (E b4))) (N (H v7))) (G We a4) (F L1)
lemma q1X:V gh du 12 [63,4032,ft,fq,fm,fj,gp,fk]:=b7 (b5 (O (E (E b4))) (N (O (H v7)))) (G Cz a4) (H L1)
set_option maxHeartbeats 0 in
lemma gS:a5 gh nh lp ga th 0x962d4a52b7adaf6 12 [63,4032,ft,fl,fq,fm,fj,gp,fk] Rm dp=AB:=by decide +kernel
lemma q1Y:V gh dp 12 [63,4032,ft,fl,fq,fm,fj,gp,fk]:=b7 (b5 (O (E (E b4))) (O (O (H v7)))) (G (a6 3967 I0) (G B9 (G (a6 3967 D0) (G (a6 3967 U1) (G Sd (G (a6 3967 X6) (G D6 (G (a6 3967 D8) (G W5 (G (a6 3967 Y4) (G (a6 3967 Y1) (G Du a4)))))))))))) gS
lemma q1Z:V gh dt 12 [63,4032,ft,fl,fq,fp,fm,fj,gp,fk]:=b7 (b5 (O (E (E b4))) (N (E v7))) (G Z0 a4) (N (E L1))
set_option maxHeartbeats 0 in
lemma gT:a5 gh nh lp ga vk vj 12 [63,4032,ft,fo,fl,fq,fp,fm,fj,gp,fk] Ro a3=AB:=by decide +kernel
lemma q20:V gh a3 12 [63,4032,ft,fo,fl,fq,fp,fm,fj,gp,fk]:=b7 (b5 (O (E (E b4))) (N (O (E v7)))) (G (a7 q6) (G (a7 I0) (G (a7 I1) (G (a7 I2) (G (a7 Db) (G (a7 w8) (G (a7 G5) (G (a7 B6) (G (a7 M5) (G (a7 Cn) (G (a7 V4) (G (a7 X6) (G (a7 D5) (G (a7 y6) (G (a7 H3) (G (a7 H4) (G (a7 Wm) (G (a7 Dc) (G (a7 D8) (G (a7 W0) (G (a7 W6) (G (a7 W8) (G (a7 Y4) (G (a7 Y1) (G (a7 O0) (G (a7 Ej) (G (a7 Wl) a4))))))))))))))))))))))))))) gT
lemma q21:V gh a3 12 [63,4032,ft,fl,fq,fp,fm,fj,gp,fk]:=c5 fo (O (F (I (F a8)))) q1Z (c4 (H (F (E f6))) q20)
lemma q22:V gh a3 12 [63,4032,ft,fl,fq,fm,fj,gp,fk]:=c5 fp (O (I (F (F a8)))) q1Y (c4 (E (F (E f6))) q21)
lemma q23:V gh a3 12 [63,4032,ft,fq,fm,fj,gp,fk]:=c5 fl (N (H (H (F b6)))) q1X (c4 (I (H (E f6))) q22)
lemma q24:V gh a3 12 [4032,ft,fq,fm,fj,gp,fk]:=c5 63 (O (H (I (F a8)))) q1W (c4 (F (H (E f6))) q23)
lemma q25:V gh a3 12 [4032,ft,fq,fm,fj,gp]:=c5 fk (N (H (F (F a8)))) q1V (c4 (H (H (E f6))) q24)
lemma q26:V gh a3 12 [4032,ft,fq,fm,fj]:=c5 gp (N (O (H (H f6)))) q1U (c4 (E (H (E f6))) q25)
lemma q27:V gh a3 12 [4032,ft,fq,fm]:=c5 fj (N (E (F (F a8)))) q1T (c4 (I (E (E f6))) q26)
lemma q28:V gh a3 12 [4032,ft,fq]:=c5 fm (N (F (F (F a8)))) q1S (c4 (F (E (E f6))) q27)
lemma q29:V gh a3 12 [4032,ft]:=c5 fq (O (H (F (F b6)))) q1R (c4 (H (E (E f6))) q28)
lemma q2a:V gh a3 12 [4032]:=c5 ft (N (F (H (F b6)))) q1Q (c4 (E (E (E f6))) q29)
lemma q2b:V gh a3 12 []:=c5 4032 (O (I (I (F a8)))) q1P (c4 (O (E (H (F b6)))) q2a)
lemma q2c:d0 gh 12:=d5 (i7 q2b)
set_option maxHeartbeats 0 in
lemma gU:a5 nl xf ze ky jn 0x251ad29495654 11 [] Rp dv=AB:=by decide +kernel
lemma q2d:V nl dv 11 []:=b7 (N (E (E l6))) (G (a6 4093 B4) (G M3 (G (a6 4093 V2) (G (a6 4093 V4) (G (a6 4093 X6) (G (a6 4093 Cr) (G (a6 4093 X7) (G (a6 4093 H3) (G (a6 4093 X3) (G (a6 4093 Do) a4)))))))))) gU
lemma q2e:V nl a3 11 [4032]:=b7 (O (E (E l6))) (G (a7 X3) (G (a7 H6) a4)) (O (E L1))
lemma q2f:V nl a3 11 []:=c5 4032 (O (I (I (F a8)))) q2d (c4 (O (E (H (F b6)))) q2e)
lemma q2g:d0 nl 11:=d5 (i7 q2f)
def Bo:CY J:=[⟨63,0x1ffffffffffffffc000000000000000001fffff,0x30006000600040004006001001800c00c00400200000000000000000011000400000010230c63,0x1ffffffffffffffc000000000000000001cf39c,0x30006000600040004006001001800c00c004003ffffffffffffffc000110004000000103cf39c,0x30006000600040004006001001800c00c00400200000000000000000011000400000010200000,tr,0,tr,0x42108421084200802108421084210842008401000210042108400⟩,⟨4032,0x3fffffe00000000000000000000000000000fffe00000,0x1c003800380078007803801e00e0070070000000001c007000e001c422000200081011e3c41084,0x3fffffe00000000000000000000000000000e1c200000,0x1c003800380078007803801e00e0070073fffffe001c007000e001c42200020008101e1c241084,0x1c003800380078007803801e00e0070070000000001c007000e001c42200020008101000041084,se,0,se,0x42000000084010042108021000210042100021000210842108420⟩,⟨0x3f000,0x3ffc000000000000000000000000000000000ff000000000,0x1e003c007c0078007803c01e00f0078000007803c01e007801f001e08402204081023e204082008,0x3ffc000000000000000000000000000000000c1000000000,0x1e003c007c0078007803c01e00f00783ffc07803c01e007801f001e0840220408102c1204082008,0x1e003c007c0078007803c01e00f0078000007803c01e007801f001e084022040810200204082008,sv,0,sv,0x42108420000210800108001000010800108001084000000000421⟩,⟨0xfc0000,0xffffffc000000000000000000000000000000003fff00000000000,0x1e001c00380038003803c00e0000000003803801c01e003800e001e00084440011e3c40408004100,0xffffffc0000000000000000000000000000000021c300000000000,0x1e001c00380038003803c00e00ffffffc3803801c01e003800e001e000844400121c340408004100,0x1e001c00380038003803c00e0000000003803801c01e003800e001e0008444001000040408004100,sf,0,sf,0x42000021004000042000000084210042100420084000840008021⟩,⟨0x3f000000,0x3ffffff000000000000000000000000000000000000fffc00000000000000,0xe000e001c001c003c0000000007007801c01c01e00e001c007001e0011088079e200080800108200,0x3ffffff000000000000000000000000000000000000861c00000000000000,0xe000e001c001c003c003ffffff7007801c01c01e00e001c007001e00110880861e00080800108200,0xe000e001c001c003c0000000007007801c01c01e00e001c007001e00110880000200080800108200,sh,0,sh,0x42008400084210842100400080010840008421084210802100421⟩,⟨0xfc0000000,0xfffffffffffffffffffc0000000000000000000000000000000000003fffff000000000000000000,0x1000800000200200200100020008000000221108800004000000000010,0xfffffffffffffffffffc0000000000000000000000000000000000001deef7000000000000000000,0xfffffffffffffffffffc0010008000002002002001000200080000001deef7800004000000000010,0x1000800000200200200100020008000000000000800004000000000010,sd,0,sd,0x40100001000210842100420004000802108420084010040108421⟩,⟨0x41041041,0x3fffc001fff0000000000003ffe0000000000000000000f01fc0000000fe00000,0x2210442084208840000442000010808408408c00002200880210022000007001c2040200c210421,0x3fffc001fff0000000000003ffe0000000000000000000801e000000003c00000,0x221044208420887fffc443fff010808408408fffe0220088021002200000801e020402003c10421,0x2210442084208840000442000010808408408c00002200880210022000000000020402000010421,sg,0,sg,0x42008000084210040108020084210842008421080200802008401⟩,⟨0x82082082,0x3ffe0000007ffc00000000000000000001fffc00000fe0007f0000000001f,0x44008800880108008800102282200020120120050046011802200022110886000430402040001c,0x3ffe0000007ffc00000000000000000001fffc00000780003c00000000003,0x44008800880108008bfff0228227ffe01201200500460118023fffe21108780003c04020400003,0x440088008801080088001022822000201201200500460118022000221108000000004020400000,sq,0,sq,0x42100401004000842100420004000842108421084210842108421⟩,⟨0x104104104,0x1fffc00000000000000000003ffc000000000000000000001f0000000000ff0000000,0x24822904510400004904884241141090850800024a248052014402440000f0082040808e10020842,0x1fffc00000000000000000003ffc000000000000000000001000000000001e0000000,0x248229045105fffc4904884241141090850bffc24a248052014402440001000820408081e0020842,0x24822904510400004904884241141090850800024a24805201440244000000082040808000020842,sc,0,sc,0x2100421080010042100401000010000100020000210842100420⟩,⟨0x208208208,0x1fffe000000000000000000003ffc0000000000000fffe000001e000000000ff0000003e0,0x4808501000005010901100840420410100005004804808a020000480400e001040810c1040800380,0x1fffe000000000000000000003ffc0000000000000fffe00000100000000003e000000060,0x48085011fffe501090110084042041013ffc5004804808a02fffe48040100010408103e040800060,0x4808501000005010901100840420410100005004804808a020000480400000104081000040800000,si,0,si,0x42008421000210802108001000010842108001084010040000421⟩,⟨0x410410410,0xfffe00000000000000000000000000000000000003fff000000003e00000000000000000fc00,0x91100000a210a22122221108884882220a20a209109110000288490881e00020810201008100f000,0xfffe00000000000000000000000000000000000003fff0000000020000000000000000000c00,0x9110fffea210a22122221108884882220a20a209109113fff2884908820000208102010081000c00,0x91100000a210a22122221108884882220a20a2091091100002884908800000208102010081000000,rz,0,rz,0x2008000084200840000001084210000008420000000002108400⟩,⟨0x820820820,0xffff0000000000000000000000fff8000000000001fffc00000000003c00000003f80000001f0000,0x82210421044204402201100004441041041020000104441090111c00004102180201021c0000,0xffff0000000000000000000000fff8000000000001fffc00000000002000000001e0000000030000,0xffff8221042104420440220110fffc441041041021fffd04441090112000004101e0020102030000,0x8221042104420440220110000444104104102000010444109011000000410000020102000000,sp,0,sp,0x42100020084000042108420080210842100400004200800000021⟩]
set_option maxHeartbeats 0 in
lemma eB:Bo=l8 c8 jv Rr (B 4095):=by decide +kernel
abbrev eM:=B0 c8 jv nm fu il
abbrev Bq:CY i1:=[⟨0,Nat.sub rx (f8 Bo),Bo⟩]
abbrev o6:=Bq.flatMap (fun s=>v4 c8 fu il 13 (AB,s))
abbrev o5:=Hd c8 jv nm fu il 13
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma dN:(o6.take 1).all (o5)=AB:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma dP:((o6.drop 1).take 1).all (o5)=AB:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma dQ:((o6.drop 2).take 5).all (o5)=AB:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma dR:((o6.drop 7).take 2).all (o5)=AB:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma dS:((o6.drop 9).take 1).all (o5)=AB:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma dT:((o6.drop 10).take 2).all (o5)=AB:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma dU:((o6.drop 12).take 5).all (o5)=AB:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma dV:((o6.drop 17).take 2).all (o5)=AB:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma dW:((o6.drop 19).take 2).all (o5)=AB:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma dX:((o6.drop 21).take 4).all (o5)=AB:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cY:((o6.drop 25).take 1).all (o5)=AB:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cZ:((o6.drop 26).take 2).all (o5)=AB:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma dB:((o6.drop 28).take 5).all (o5)=AB:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma dC:((o6.drop 33).take 4).all (o5)=AB:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma dD:((o6.drop 37).take 7).all (o5)=AB:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma dE:(o6.drop 44).all (o5)=AB:=by decide +kernel
lemma eE:o6.all (o5)=AB:=Yf dN (q7 dP (q7 dQ (q7 dR (q7 dS (q7 dT (q7 dU (q7 dV (q7 dW (q7 dX (q7 cY (q7 cZ (q7 dB (q7 dC (q7 dD dE))))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gV:Bq.all (eM 14)=AB:=Fm c8 jv nm fu il 11 Bq (by decide +kernel) eE
lemma q2h:V c8 (B 4095) 14 (B 4095):=Yn eB (b5 (N (H (E b4))) (O (O (E v7)))) (G (a6 4095 X3) (G (a6 4095 q1k) (G (a6 4095 q1l) (G (a6 4095 Cs) (G (a6 4095 Vs) (G (a6 4095 q1m) (G (a6 4095 D1) (G (a6 4095 D8) (G (a6 4095 G6) (G (a6 4095 W0) (G (a6 4095 D7) (G (a6 4095 V9) (G (a6 4095 W7) (G (a6 4095 Ef) (G (a6 4095 Vq) (G (a6 4095 q1n) (G (a6 4095 Eh) (G (a6 4095 Do) (G (a6 4095 O0) (G (a6 4095 H2) (G (a6 4095 Wl) (G (a6 4095 G5) (G (a6 4095 q1N) (G (a6 4095 w8) (G (a6 4095 Ej) (G (a6 4095 Tl) (G (a6 4095 z3) (G (a6 4095 H3) (G (a6 4095 Dd) (G (a6 4095 D3) (G (a6 4095 Eg) (G (a6 4095 q1O) (G (a6 4095 Un) (G (a6 4095 L7) (G (a6 4095 Vr) (G (a6 4095 Wk) (G (a6 4095 Rv) (G (a6 4095 Wm) (G (a6 4095 Dc) (G (a6 4095 D5) (G (a6 4095 Da) (G (a6 4095 q2c) (G (a6 4095 q2g) a4))))))))))))))))))))))))))))))))))))))))))) gV
abbrev cJ:CY ℕ:=[2015,2031,2043,2045,2039,2046,2047,3999,4015,4027,4029,4023,4030,4031,3551,3567,3579,3581,3575,3582,3583,3935,3951,3963,3965,3959,3966,3967,3807,3823,3835,3837,3831,3838,3839,3039,3055,3067,3069,3063,3070,3071,4063,4079,4091,4093,4087,4094,4095]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cN:d6 c8 i2 nm fu 0 0 14 []=AB:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bH:(v0 fu 0 0 14 [] c8 (l8 c8 i2 [] a3)).all (fun s=>cJ.any (fun m=>s.ws.map J.tt==B m))=AB:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bM:d0 c8 14:=bJ cN g8 bH (G qP (G qQ (G qT (G qU (G qV (G qW (G qX (G rX (G sZ (G tA (G tB (G tC (G tD (G tE (G tJ (G tK (G tZ (G uA (G uB (G uC (G uD (G uG (G uH (G uI (G uJ (G uK (G uL (G uM (G uN (G uO (G uQ (G uR (G uS (G uT (G uU (G yK (G yL (G yW (G yX (G yY (G yZ (G zA (G zI (G zJ (G qd (G qf (G qi (G ql (G q2h a4)))))))))))))))))))))))))))))))))))))))))))))))))
abbrev T2:CY (Nat×Nat):=[(11,8),(7,10),(8,6),(10,9),(8,31),(9,35),(7,32),(6,34),(10,30),(11,33),(10,25),(8,29),(6,26),(9,28),(11,24),(7,27),(13,17),(13,14),(14,16),(13,12),(12,15),(11,19),(10,23),(9,20),(8,22),(7,18),(6,21),(1,5),(1,2),(2,4),(1,0),(0,3)]
abbrev z7:Nat:=11266432053
lemma Gf:z7≠0/\z7≠c8:=by decide +kernel
lemma aM:w9 (Gz.map (fun p=>(z7:ℕ).testBit (6*p.1.val+p.2.val)))=z7:=by decide +kernel
lemma bV:m1 T2 c8=c8:=by decide +kernel
lemma bG:m1 T2 z7=i2&&&c8:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bF:(H7 c8).image (m1 T2)=H7 c8:=by decide +kernel
theorem refute_core (C:Circuit) (hF:∀ g ∈ C.gates,Bi g)
  (hN:PEqualNP.NotBracket.notCount C ≤ 1) (hs:C.size ≤ 14)
  (hrep:PEqualNP.Represents.Represents (fun (u:Fin 6) (v:Fin 6)=>(11266432053:ℕ).testBit (6*u.val+v.val)) C):False:=by
 have hinv:∀ i,j8 c8 (H7 c8) (g6 y5 i):=by
  intro i;by_cases h:i < 12
  . have hm:=List.all_eq_true.mp cO i (List.mem_range.mpr h)
    simp only [Bool.or_eq_true,Nat.beq_eq,List.contains_iff_mem] at hm
    rcases hm with (h0 | h1) | hmem
    . exact Or.inl h0
    . exact Or.inr (Or.inl h1)
    . by_cases hx0:g6 y5 i=0
      . exact Or.inl hx0
      . by_cases hx1:g6 y5 i=c8
        . exact Or.inr (Or.inl hx1)
        . obtain ⟨u,hu,heq⟩:=List.mem_map.mp hmem
          exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u,hu,heq⟩),hx0,hx1⟩))
  . exact Or.inl (bQ Hb (Nat.le_of_not_lt h))
 have hfin:g6 (K4 C.gates y5) C.output=z7:=by
  rw [← aM,g6,bX,List.map_map]
  congr 1;unfold y5;rw [List.map_map]
  apply List.map_congr_left;intro p _;exact hrep p.1 p.2
 have hb:=R9 (nu2:=1) (bY z7 C.gates hF Gf.1 Gf.2 12 y5 (H7 c8) Hb dI hinv C.output hfin) hs (by rw [Ym];exact hN)
 have moved:=Fh T2 c8 z7 14 1 (H7 c8) hb
 rw [bV,bG,bF] at moved
 exact bM moved
end CircP
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity in
theorem eC (C:Circuit) (hf:FanInTwo C)
  (_:NestedCover.ReadsBack 12 C)
  (hn:PEqualNP.NotBracket.notCount C ≤ 1)
  (hr:PEqualNP.Represents.Represents (fun (u v:Fin 6) =>
   (11266432053:ℕ).testBit (6*u.val+v.val)) C):15 ≤ C.size:=by
 by_contra h
 exact PEqualNP.Outside.V_meta_124893__k15_aux.refute_core C
  (fun g hg=>⟨(hf g hg).1,(hf g hg).2⟩) hn (by omega) hr
def Bk:PEqualNP.CircuitLowerBounds.Circuit:=⟨[⟨.or,[3,6]⟩,⟨.or,[0,7]⟩,⟨.or,[4,11]⟩,⟨.or,[10,14]⟩,⟨.or,[9,13]⟩,⟨.and,[2,6]⟩,⟨.or,[13,14]⟩,⟨.or,[10,12]⟩,⟨.or,[8,19]⟩,⟨.and,[18,20]⟩,⟨.or,[5,15]⟩,⟨.or,[1,16]⟩,⟨.and,[22,23]⟩,⟨.or,[21,24]⟩,⟨.or,[17,25]⟩],26⟩
theorem eA:PEqualNP.MetaComplexity.FanInTwo Bk:=by
 intro g hg
 simp only [Bk,List.mem_cons,List.not_mem_nil,or_false] at hg
 rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
end
end PEqualNP.Outside.V_meta_124893__k15_aux
open PEqualNP.Outside.V_meta_124893__k15_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_124893__k15 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 11266432053 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.NotBracket.notCount C ≤ 1 →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 11266432053 (6 * i.val + j.val)) C →
  15 ≤ C.size) := by
  refine ⟨⟨Bk, eA, ?_, ?_, ?_, ?_⟩, fun C hb hrb hn hr => eC C hb hrb hn hr⟩
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · unfold PEqualNP.NotBracket.notCount
    decide +kernel
  · decide +kernel
  · unfold PEqualNP.Represents.Represents
    decide +kernel
