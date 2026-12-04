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
namespace PEqualNP.Outside.V_meta_124902__k15_aux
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
def n3:ℕ->ℕ->ad α->ad α->Prop
 | 0,_,d,av=>av ⊆ d
 | u+1,un,d,av=>n3 u un d av \/
   (∃ a ∈ d,∃ b ∈ d,a≠b/\∃ z ∈ bop a b,n3 u un (insert z d) av) \/
   (0 < un/\∃ a ∈ d,∃ z ∈ uop a,n3 u (un - 1) (insert z d) av)
def Ir (isU:ac) (A:ad α) (z:α):Prop :=
 match isU with
 | false=>∃ a b,a≠b/\A={a,b}/\z ∈ bop a b
 | true=>∃ a,A={a}/\z ∈ uop a
def r6 (isU:ac) (s:ad α) (z:α) (s':ad α):Prop:=∃ A d:ad α,Ir bop uop isU A z/\z ∉ s/\s=A ∪ d/\s'=insert z d
def j5:ℕ->W α->ad α->Prop
 | _,[],s=>s={goal}
 | nu,z::zs,s=>∃ s',
   (r6 bop uop AC s z s'/\j5 nu zs s') \/
   (0 < nu/\r6 bop uop AB s z s'/\j5 (nu - 1) zs s')
variable {bop uop goal}
lemma C4 {k d nu2:ℕ} {av:ad α} (h:l5 bop uop goal k d av) (f:d<=nu2) :
  l5 bop uop goal k nu2 av:=by
 induction k generalizing d nu2 av with
 | zero=>exact h
 | succ k ih =>
  rcases h with e | ⟨a,ha,b,hb,g,z,hz,tail⟩ | ⟨hpos,a,ha,z,hz,tail⟩
  . exact inl (ih e f)
  . exact inr (inl ⟨a,ha,b,hb,g,z,hz,ih tail f⟩)
  . exact inr (inr ⟨by omega,a,ha,z,hz,ih tail (by omega)⟩)
lemma J0 {k n d nu2:ℕ} {av:ad α} (h:l5 bop uop goal k d av)
  (f:k<=n) (e:d<=nu2):l5 bop uop goal n nu2 av:=by
 have h1:l5 bop uop goal k nu2 av:=C4 h e
 induction f with
 | refl=>exact h1
 | step _ ih=>exact inl ih
lemma E5 {k nu:ℕ} {av1 av2:ad α} (h:l5 bop uop goal k nu av1) (d:av1 ⊆ av2) :
  l5 bop uop goal k nu av2:=by
 induction k generalizing nu av1 av2 with
 | zero=>exact d h
 | succ k ih =>
  rcases h with e | ⟨a,ha,b,hb,g,z,hz,tail⟩ | ⟨f,a,ha,z,hz,tail⟩
  . exact inl (ih e d)
  . exact inr (inl ⟨a,d ha,b,d hb,g,z,hz,ih tail (ce z d)⟩)
  . exact inr (inr ⟨f,a,d ha,z,hz,ih tail (ce z d)⟩)
lemma Z7 {u un:ℕ} {d av1 av2:ad α}
  (h:n3 bop uop u un d av1) (f:av2 ⊆ av1):n3 bop uop u un d av2:=by
 induction u generalizing un d with
 | zero=>exact f.trans h
 | succ u ih =>
  rcases h with e | ⟨a,ha,b,hb,i,z,hz,tail⟩ | ⟨g,a,ha,z,hz,tail⟩
  . exact inl (ih e)
  . exact inr (inl ⟨a,ha,b,hb,i,z,hz,ih tail⟩)
  . exact inr (inr ⟨g,a,ha,z,hz,ih tail⟩)
lemma Hr {u un m mn:ℕ} {d av:ad α}
  (hr:n3 bop uop u un d av) (hb:l5 bop uop goal m mn av) :
  l5 bop uop goal (u+m) (un+mn) d:=by
 induction u generalizing un d with
 | zero=>simpa using C4 (E5 hb hr) (Nat.le_add_left mn un)
 | succ u ih =>
  rw[Nat.succ_add];rcases hr with e | ⟨a,ha,b,hb',g,z,hz,tail⟩ | ⟨hpos,a,ha,z,hz,tail⟩
  . exact inl (ih e)
  . exact inr (inl ⟨a,ha,b,hb',g,z,hz,ih tail⟩)
  . have f:un - 1+mn=un+mn - 1:=by omega
    exact inr (inr ⟨by omega,a,ha,z,hz,f ▸ ih tail⟩)
lemma Hc {u un:ℕ} {d av:ad α} (h:n3 bop uop u un d av) :
 n3 bop uop (u+1) un d av:=inl h
lemma He {u un:ℕ} {d av:ad α} (h:n3 bop uop u un d av)
  {a b z:α} (ha:a ∈ av) (hb:b ∈ av) (i:a≠b) (hz:z ∈ bop a b) :
  n3 bop uop (u+1) un d (insert z av):=by
 induction u generalizing un d with
 | zero =>
  exact inr (inl ⟨a,h ha,b,h hb,i,z,hz,ce z h⟩)
 | succ u ih =>
  rcases h with e | ⟨x,hx,y,hy,g,w,hw,tail⟩ | ⟨f,x,hx,w,hw,tail⟩
  . exact inl (ih e)
  . exact inr (inl ⟨x,hx,y,hy,g,w,hw,ih tail⟩)
  . exact inr (inr ⟨f,x,hx,w,hw,ih tail⟩)
lemma Hf {u un:ℕ} {d av:ad α} (h:n3 bop uop u un d av)
  {a z:α} (ha:a ∈ av) (hz:z ∈ uop a) :
  n3 bop uop (u+1) (un+1) d (insert z av):=by
 induction u generalizing un d with
 | zero =>
  exact inr (inr ⟨AF un,a,h ha,z,hz,ce z h⟩)
 | succ u ih =>
  rcases h with e | ⟨x,hx,y,hy,f,w,hw,tail⟩ | ⟨hpos,x,hx,w,hw,tail⟩
  . exact inl (ih e)
  . exact inr (inl ⟨x,hx,y,hy,f,w,hw,ih tail⟩)
  . have g:(un - 1)+1=un:=by omega
    exact inr (inr ⟨AF un,x,hx,w,hw,by simpa[g] using ih tail⟩)
lemma Gz {u un:ℕ} {h s s':ad α} {z:α} {isU:ac}
  (hr:n3 bop uop u un h s) (hs:r6 bop uop isU s z s') :
  n3 bop uop (u+1) (un+isU.toNat) h s':=by
 rcases hs with ⟨A,f,g,_,d,rfl⟩;have e:f ⊆ s:=d ▸ cr
 cases isU with
 | false =>
  rcases g with ⟨a,b,i,rfl,hz⟩;have ha:a ∈ s:=d ▸ bx _ (by simp);have hb:b ∈ s:=d ▸ bx _ (by simp);simpa using Z7 (He hr ha hb i hz) (ce z e)
 | true =>
  rcases g with ⟨a,rfl,hz⟩;have ha:a ∈ s:=d ▸ bx _ (by simp);simpa using Z7 (Hf hr ha hz) (ce z e)
lemma Ha {d nu2:ℕ} {zs:W α} {s:ad α}
  (h:j5 bop uop goal d zs s) (g:d<=nu2) :
  j5 bop uop goal nu2 zs s:=by
 induction zs generalizing d nu2 s with
 | nil=>exact h
 | cons z zs ih =>
  rcases h with ⟨s',⟨f,e⟩ | ⟨hpos,f,e⟩⟩
  . exact ⟨s',inl ⟨f,ih e g⟩⟩
  . exact ⟨s',inr ⟨by omega,f,ih e (by omega)⟩⟩
lemma Hp {k nu:ℕ} {av:ad α} (h:l5 bop uop goal k nu av) :
  ∃ zs:W α,zs.length<=k/\∃ s ⊆ av,j5 bop uop goal nu zs s:=by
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
    . exact ⟨zs,BP e,t,sub,Ha i (by omega)⟩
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
lemma Gv {nu:ℕ} {zs:W α} {s:ad α} (h:j5 bop uop goal nu zs s) :
  l5 bop uop goal zs.length nu s:=by
 induction zs generalizing nu s with
 | nil=>change s={goal} at h;rw[h];exact dd goal
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,e,i,_,d,rfl⟩,g⟩ | ⟨j,⟨A,e,i,_,d,rfl⟩,g⟩⟩
  . have hb:=ih g;have f:insert z e ⊆ insert z s:=ce z (d ▸ cr);rcases i with ⟨a,b,k,rfl,hz⟩
    exact inr (inl ⟨a,d ▸ bx _ (by simp),
     b,d ▸ bx _ (by simp),k,z,hz,E5 hb f⟩)
  . have hb:=ih g;have f:insert z e ⊆ insert z s:=ce z (d ▸ cr);rcases i with ⟨a,rfl,hz⟩;exact inr (inr ⟨j,a,d ▸ bx _ (by simp),z,hz,E5 hb f⟩)
lemma o7 {nu:ℕ} {zs:W α} {s:ad α} (h:j5 bop uop goal nu zs s) :
  s.card<=zs.length+1:=by
 induction zs generalizing nu s with
 | nil=>change s={goal} at h;simp[h]
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,d,⟨a,b,_,rfl,_⟩,e,rfl,rfl⟩,g⟩ |
            ⟨_,⟨A,d,⟨a,rfl,_⟩,e,rfl,rfl⟩,g⟩⟩
  . have f:z ∉ d:=fun hm=>e (bw _ hm);have ht:=ih g;rw[bv f] at ht;have hu:=cf ({a,b}:ad α) d;have h1:=ct a {b};simp only[cd] at h1;simp only[bg];omega
  . have f:z ∉ d:=fun hm=>e (bw _ hm);have ht:=ih g;rw[bv f] at ht;have hu:=cf ({a}:ad α) d;simp only[cd,bg] at hu ⊢;omega
lemma hW (D:α->Prop) (hd:D goal)
  (g:∀ a b,∀ z ∈ bop a b,D z->D a\/D b)
  (f:∀ a,∀ z ∈ uop a,D z->D a)
  {nu:ℕ} {zs:W α} {s:ad α} (h:j5 bop uop goal nu zs s):∃ w ∈ s,D w:=by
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
lemma hX (D:α->Prop) (hd:D goal)
  (e:∀ a b,∀ z ∈ bop a b,D z->D a\/D b)
  {zs:W α} {s:ad α} (h:j5 bop uop goal 0 zs s):∃ w ∈ s,D w:=by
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
lemma Ae (D:α->Prop) (hd:D goal)
  (i:∀ a b,∀ z ∈ bop a b,D z->D a\/D b)
  {nu:ℕ} {zs:W α} {s:ad α} (h:j5 bop uop goal nu zs s) (hc:s.card=zs.length+1) :
  ∃ w ∈ s,D w:=by
 induction zs generalizing nu s with
 | nil=>change s={goal} at h;exact ⟨goal,by simp[h],hd⟩
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,d,⟨a,b,_,rfl,hz⟩,e,rfl,rfl⟩,g⟩ |
            ⟨_,⟨A,d,⟨a,rfl,_⟩,e,rfl,rfl⟩,g⟩⟩
  . have f:z ∉ d:=fun hm=>e (bw _ hm);have ht:=o7 g;rw[bv f] at ht;have hu:=cf ({a,b}:ad α) d;have h1:=ct a {b};simp only[cd] at h1
    have hcard':(insert z d).card=zs.length+1:=by
     rw[bv f];simp only[bg] at hc;omega
    obtain ⟨w,hw,hD⟩:=ih g hcard';rcases bh.mp hw with rfl | hw
    . rcases i a b w hz hD with ha | hb
      . exact ⟨a,bx _ (by simp),ha⟩
      . exact ⟨b,bx _ (by simp),hb⟩
    . exact ⟨w,bw _ hw,hD⟩
  . have f:z ∉ d:=fun hm=>e (bw _ hm);have ht:=o7 g;rw[bv f] at ht;have hu:=cf ({a}:ad α) d;simp only[cd,bg] at hu hc;omega
end Live
section Por
variable (bop:ℕ->ℕ->ad ℕ) (uop:ℕ->ad ℕ) (goal:ℕ)
def I6 (isU:ac) (ls:ℕ) (s:ad ℕ) (z:ℕ) (s':ad ℕ):Prop:=∃ A d:ad ℕ,Ir bop uop isU A z/\(ls=0\/ls ∈ A\/ls < z)/\z ∉ s/\s=A ∪ d/\s'=insert z d
def n8:ℕ->ℕ->W ℕ->ad ℕ->Prop
 | _,_,[],s=>s={goal}
 | nu,ls,z::zs,s=>∃ s',
   (I6 bop uop AC ls s z s'/\n8 nu z zs s') \/
   (0 < nu/\I6 bop uop AB ls s z s'/\n8 (nu - 1) z zs s')
variable {bop uop goal}
lemma o4 {nu ls:ℕ} {zs:W ℕ} {s:ad ℕ} (h:n8 bop uop goal nu ls zs s) :
  j5 bop uop goal nu zs s:=by
 induction zs generalizing nu ls s with
 | nil=>exact h
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,d,f,_,hz,hs,hs'⟩,e⟩ | ⟨g,⟨A,d,f,_,hz,hs,hs'⟩,e⟩⟩
  . exact ⟨s',inl ⟨⟨A,d,f,hz,hs,hs'⟩,ih e⟩⟩
  . exact ⟨s',inr ⟨g,⟨A,d,f,hz,hs,hs'⟩,ih e⟩⟩
lemma iD {nu ls:ℕ} {zs:W ℕ} {s:ad ℕ}
  (h:n8 bop uop goal nu ls zs s) (hc:s.card=zs.length+1) :
  n8 bop uop goal 0 ls zs s:=by
 induction zs generalizing nu ls s with
 | nil=>exact h
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,d,i,j,e,hs,rfl⟩,g⟩ | ⟨_,⟨A,d,i,_,e,hs,rfl⟩,g⟩⟩
  . have f:z ∉ d:=fun hm=>e (hs ▸ bw _ hm);have ht:=o7 (o4 g);rw[bv f] at ht;rcases i with ⟨a,b,k,rfl,hz⟩;have hu:=cf ({a,b}:ad ℕ) d;have h1:=ct a {b};simp only[cd] at h1
    have hcard':(insert z d).card=zs.length+1:=by
     rw[bv f];rw[hs] at hc;simp only[bg] at hc;omega
    exact ⟨insert z d,inl ⟨⟨{a,b},d,⟨a,b,k,rfl,hz⟩,j,e,hs,rfl⟩,ih g hcard'⟩⟩
  . have f:z ∉ d:=fun hm=>e (hs ▸ bw _ hm);have ht:=o7 (o4 g);rw[bv f] at ht;rcases i with ⟨a,rfl,_⟩;have hu:=cf ({a}:ad ℕ) d;rw[hs] at hc;simp only[cd,bg] at hu hc;omega
lemma jI {k j:ac} {s0 s1 i7:ad ℕ} {z1 z2:ℕ}
  (h1:r6 bop uop k s0 z1 s1) (h2:r6 bop uop j s1 z2 i7)
  (v:¬ I6 bop uop j z1 s1 z2 i7) :
  (∃ s' ⊆ s0,r6 bop uop k s' z1 i7) \/
  (z2 < z1/\∃ sm,r6 bop uop j s0 z2 sm/\r6 bop uop k sm z1 i7):=by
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
def F3:W ℕ->W ℕ->Prop
 | [],[]=>False
 | a::xs,b::ys=>a < b\/(a=b/\F3 xs ys)
 | _,_=>False
lemma iC (d:W ℕ) {xs ys:W ℕ} (h:F3 xs ys) :
  F3 (d++xs) (d++ys):=by
 induction d with
 | nil=>exact h
 | cons a d ih=>exact inr ⟨rfl,ih⟩
lemma jU:∀ (t:ℕ) (P:W ℕ->Prop),
  (∃ xs,xs.length=t/\P xs) ->
  ∃ xs,xs.length=t/\P xs/\∀ ys,ys.length=t->P ys->¬ F3 ys xs:=by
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
def t7 (bop:ℕ->ℕ->ad ℕ) (uop:ℕ->ad ℕ):ℕ->W ℕ->ad ℕ->ad ℕ->Prop
 | un,[],s0,s=>un=0/\s=s0
 | un,z::zs,s0,s=>∃ sm,
   (r6 bop uop AC s0 z sm/\t7 bop uop un zs sm s) \/
   (0 < un/\r6 bop uop AB s0 z sm/\t7 bop uop (un - 1) zs sm s)
lemma iS {u1 u2:ℕ} {p q:W ℕ} {s0 s1 i7:ad ℕ}
  (h1:t7 bop uop u1 p s0 s1) (h2:t7 bop uop u2 q s1 i7) :
  t7 bop uop (u1+u2) (p++q) s0 i7:=by
 induction p generalizing u1 s0 with
 | nil=>rcases h1 with ⟨rfl,rfl⟩;simpa using h2
 | cons z p ih =>
  rcases h1 with ⟨sm,⟨hs,d⟩ | ⟨hpos,hs,d⟩⟩
  . exact ⟨sm,inl ⟨hs,ih d⟩⟩
  . have e:(u1 - 1)+u2=(u1+u2) - 1:=by omega
    exact ⟨sm,inr ⟨by omega,hs,e ▸ ih d⟩⟩
lemma jJ {un:ℕ} {isU:ac} {p:W ℕ} {s0 s1 i7:ad ℕ} {z:ℕ}
  (h1:t7 bop uop un p s0 s1) (h2:r6 bop uop isU s1 z i7) :
  t7 bop uop (un+isU.toNat) (p++[z]) s0 i7:=by
 apply iS h1
 cases isU with
 | false=>exact ⟨i7,inl ⟨h2,rfl,rfl⟩⟩
 | true=>exact ⟨i7,inr ⟨Nat.zero_lt_one,h2,rfl,rfl⟩⟩
lemma hE {u1 u2:ℕ} {p q:W ℕ} {s0 s1:ad ℕ}
  (h1:t7 bop uop u1 p s0 s1) (h2:j5 bop uop goal u2 q s1) :
  j5 bop uop goal (u1+u2) (p++q) s0:=by
 induction p generalizing u1 s0 with
 | nil=>rcases h1 with ⟨rfl,rfl⟩;simpa using h2
 | cons z p ih =>
  rcases h1 with ⟨sm,⟨hs,d⟩ | ⟨hpos,hs,d⟩⟩
  . exact ⟨sm,inl ⟨hs,ih d⟩⟩
  . have e:(u1 - 1)+u2=(u1+u2) - 1:=by omega
    exact ⟨sm,inr ⟨by omega,hs,e ▸ ih d⟩⟩
lemma hZ {un:ℕ} {p:W ℕ} {e s0 s:ad ℕ}
  (j:s0 ⊆ e) (h:t7 bop uop un p s0 s) :
  n3 bop uop p.length un e s:=by
 have go:∀ (p:W ℕ) (u un0 un1:ℕ) (s1 i7:ad ℕ),
   n3 bop uop u un0 e s1->t7 bop uop un1 p s1 i7 ->
   n3 bop uop (u+p.length) (un0+un1) e i7:=by
  intro p;induction p with
  | nil =>
   intro u un0 un1 s1 i7 hr f;rcases f with ⟨rfl,rfl⟩;simpa using hr
  | cons z p ih =>
   intro u un0 un1 s1 i7 hr f;rcases f with ⟨sm,⟨i,g⟩ | ⟨hpos,i,g⟩⟩
   . have hr':=Gz hr i;have d:=ih (u+1) un0 un1 sm i7 (by simpa using hr') g;simpa[bg,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using d
   . have hr':=Gz hr i;have d:=ih (u+1) (un0+1) (un1 - 1) sm i7 (by simpa using hr') g;have k:(un0+1)+(un1 - 1)=un0+un1:=by omega
     rw[k] at d;simpa[bg,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using d
 simpa using go p 0 0 un s0 s j h
lemma hJ:∀ (L:W ℕ) (un:ℕ) (z1:ℕ) (f s:ad ℕ),
  t7 bop uop un (L++[z1]) f s ->
  ∃ (g:ac) (d:ℕ) (e:ad ℕ),
   d+g.toNat=un/\t7 bop uop d L f e/\r6 bop uop g e z1 s:=by
 intro L;induction L with
 | nil =>
  intro un z1 f s hr;simp only[cq] at hr;rcases hr with ⟨sm,⟨hs1,rfl,rfl⟩ | ⟨m,hs1,h0,rfl⟩⟩
  . exact ⟨AC,0,f,rfl,⟨rfl,rfl⟩,hs1⟩
  . exact ⟨AB,0,f,by simp only[BK];omega,⟨rfl,rfl⟩,hs1⟩
 | cons u us ihp =>
  intro un z1 f s hr;rcases hr with ⟨sm,⟨l,h⟩ | ⟨m,l,h⟩⟩
  . obtain ⟨g,d,e,j,i,k⟩:=ihp un z1 sm s h;exact ⟨g,d,e,j,⟨sm,inl ⟨l,i⟩⟩,k⟩
  . obtain ⟨g,d,e,j,i,k⟩:=ihp (un - 1) z1 sm s h;exact ⟨g,d+1,e,by omega,⟨sm,inr ⟨AF _,l,by simpa using i⟩⟩,k⟩
lemma iQ {m t:ℕ} {ze s0:ad ℕ} {g:W ℕ} (hs0:s0 ⊆ ze)
  (z0:∀ zs,zs.length < t->∀ s ⊆ ze,¬ j5 bop uop goal m zs s)
  (z:∀ ys,ys.length=t->(∃ s' ⊆ ze,j5 bop uop goal m ys s')->¬ F3 ys g) :
  ∀ (k:W ℕ) (l:W ℕ) (h f:ℕ) (s:ad ℕ),
   h+f<=m ->
   l++k=g ->
   g.length=t ->
   t7 bop uop h l s0 s ->
   j5 bop uop goal f k s ->
   n8 bop uop goal f (l.getLastD 0) k s:=by
 intro k;induction k with
 | nil=>intro l h f s _ _ _ _ zl;exact zl
 | cons z2 k ih =>
  intro l h f s hsum j v x zl
  have mk_step:∀ (n:ac) (i:ℕ) (d:ad ℕ),
    n.toNat+i<=f ->
    r6 bop uop n s z2 d ->
    j5 bop uop goal i k d ->
    I6 bop uop n (l.getLastD 0) s z2 d /\
    n8 bop uop goal i z2 k d:=by
   intro n i d hnu2 p e
   have zn:I6 bop uop n (l.getLastD 0) s z2 d:=by
    cases zj:l.reverse with
    | nil =>
     have hp:l=[]:=List.reverse_eq_nil_iff.mp zj;subst hp;rcases p with ⟨A,zt,zz,hz,hs,hs'⟩;exact ⟨A,zt,zz,inl rfl,hz,hs,hs'⟩
    | cons z1 prev_rev =>
     have hp:l=prev_rev.reverse++[z1]:=by
      have:=congrArg List.reverse zj;simpa using this
     have zq:l.getLastD 0=z1:=by rw[hp];simp
     rw[zq];by_contra zx
     obtain ⟨q,zf,zg,hu_eq,u,zu⟩ :=
      hJ prev_rev.reverse h z1 s0 s (hp ▸ x)
     rcases jI zu p zx with ⟨s',hs'sub,o⟩ | ⟨x1,sm,zc,zb⟩
     . have zm:n3 bop uop prev_rev.reverse.length zf ze s' :=
        Z7 (hZ hs0 u) hs'sub
       have w:j5 bop uop goal (q.toNat+i) (z1::k) s':=by
        cases q with
        | false=>exact ⟨d,inl ⟨o,by simpa using e⟩⟩
        | true=>exact ⟨d,inr ⟨by simp only[BK];omega,o,by simpa using e⟩⟩
       have zr:l5 bop uop goal (1+k.length) (q.toNat+i) s':=by
        simpa[Nat.add_comm] using Gv w
       have zi:l5 bop uop goal (prev_rev.reverse.length+(1+k.length)) m ze :=
        C4 (Hr zm zr) (by omega)
       obtain ⟨zs',hzs'_le,s_w,zv,zk⟩:=Hp zi
       have zp:zs'.length < t:=by
        rw[<- j,hp] at v;simp only[length_append,bg,length_nil] at v;omega
       exact z0 zs' zp s_w zv zk
     . let ys:=prev_rev.reverse++(z2::z1::k)
       have y:j5 bop uop goal (n.toNat+(q.toNat+i)) (z2::z1::k) zg:=by
        have h1:j5 bop uop goal (q.toNat+i) (z1::k) sm:=by
         cases q with
         | false=>exact ⟨d,inl ⟨zb,by simpa using e⟩⟩
         | true=>exact ⟨d,inr ⟨by simp only[BK];omega,zb,by simpa using e⟩⟩
        cases n with
        | false=>exact ⟨sm,inl ⟨zc,by simpa using h1⟩⟩
        | true=>exact ⟨sm,inr ⟨by simp only[BK];omega,zc,by simpa using h1⟩⟩
       have zh:j5 bop uop goal m ys s0 :=
        Ha (hE u y) (by omega)
       have zd:ys.length=t:=by
        rw[<- j,hp] at v;simp only[ys,length_append,bg,length_nil] at v ⊢;omega
       have zy:F3 ys g:=by
        have x2:g=prev_rev.reverse++(z1::z2::k):=by rw[<- j,hp];simp
        rw[x2];exact iC prev_rev.reverse (inl x1)
       exact z ys zd ⟨s0,hs0,zh⟩ zy
   have hreach':t7 bop uop (h+n.toNat) (l++[z2]) s0 d:=jJ x p;have heq':(l++[z2])++k=g:=by simpa[bd] using j
   have hlast':(l++[z2]).getLastD 0=z2:=by simp
   have r:=ih (l++[z2]) (h+n.toNat) i d (by omega) heq' v hreach' e;rw[hlast'] at r;exact ⟨zn,r⟩
  rcases zl with ⟨d,⟨p,e⟩ | ⟨zw,p,e⟩⟩
  . obtain ⟨zo,za⟩:=mk_step AC f d (by simp) p e;exact ⟨d,inl ⟨zo,za⟩⟩
  . obtain ⟨zo,za⟩:=mk_step AB (f - 1) d (by simp;omega) p e;exact ⟨d,inr ⟨zw,zo,za⟩⟩
lemma jM {k nu:ℕ} {g:ad ℕ} (h:l5 bop uop goal k nu g) :
  ∃ zs:W ℕ,zs.length<=k/\∃ s ⊆ g,n8 bop uop goal nu 0 zs s:=by
 classical
 obtain ⟨m,q,s0,hs0,l⟩:=Hp h
 have j:∃ t:ℕ,∃ zs:W ℕ,zs.length=t/\∃ s ⊆ g,j5 bop uop goal nu zs s :=
  ⟨m.length,m,rfl,s0,hs0,l⟩
 let t:=Nat.find j;have o:t<=k:=le_trans (Nat.find_min' j ⟨m,rfl,s0,hs0,l⟩) q;have i:∃ zs:W ℕ,zs.length=t/\∃ s ⊆ g,j5 bop uop goal nu zs s:=Nat.find_spec j
 have e:∀ zs,zs.length < t->∀ s ⊆ g,¬ j5 bop uop goal nu zs s:=by
  intro zs r s hs n;exact Nat.find_min j r ⟨zs,rfl,s,hs,n⟩
 obtain ⟨zs,d,⟨s,hs,n⟩,f⟩ :=
  jU t (fun xs=>∃ s ⊆ g,j5 bop uop goal nu xs s) i
 refine ⟨zs,d ▸ o,s,hs,?_⟩;have p:=iQ hs e f zs [] 0 nu s (by omega) rfl d ⟨rfl,rfl⟩ n;simpa using p
end Por
section Lists
lemma lD {β:Type} (L:W β) (f:β->ac) (c:ℕ)
  (h1:(L.take c).all f=AB) (h2:(L.drop c).all f=AB):L.all f=AB:=by
 rw[<- List.take_append_drop c L,all_append,h1,h2];rfl
lemma lN {β:Type} (L:W β) (f:β->ac) (s c:ℕ)
  (h1:((L.drop s).take c).all f=AB) (h2:(L.drop (s+c)).all f=AB) :
  (L.drop s).all f=AB:=by
 have h2':((L.drop s).drop c).all f=AB:=by rwa [List.drop_drop]
 rw[<- List.take_append_drop c (L.drop s),all_append,h1,h2'];rfl
lemma Go {β:Type} {L:W β} {f:β->ac} {c:ℕ}
  (h1:(L.take c).all f=AB) (h2:(L.drop c).all f=AB):L.all f=AB :=
 lD L f c h1 h2
lemma qax {β:Type} {L:W β} {f:β->ac} {s c:ℕ}
  (h1:((L.drop s).take c).all f=AB) (h2:(L.drop (s+c)).all f=AB) :
  (L.drop s).all f=AB :=
 lN L f s c h1 h2
lemma a3 {α:Type} {P:α->Prop}:∀ x ∈ ([]:W α),P x:=fun _ h=>nomatch h
lemma lF {α:Type} {P:α->Prop} {a:α} {l:W α} (ha:P a) (hl:∀ x ∈ l,P x) :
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
lemma Il {α:Type} {a b:α} {ws:W α} (ha:a ∈ ws) (hb:b ∈ ws) (e:a≠b) :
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
lemma i8 (a b:ℕ):land a b=a&&&b:=rfl
lemma j2 (a b:ℕ):lor a b=a|||b:=rfl
lemma t9 (a b:ℕ):xor a b=a^^^b:=rfl
lemma h8 {α:Type} (f t:α) (c:ac) :
  (AA (motive:=fun _=>α) f t c)=if c=AB then t else f:=by
 cases c<;>rfl
def c9 (x l:ℕ):ℕ:=(x>>>(6*l))&&&63
lemma R0 (x l:ℕ):c9 x l=(x/64^l) % 64:=by
 unfold c9;have e:(63:ℕ)=2^6 - 1:=by decide
 have d:(64:ℕ)^l=2^(6*l):=by
  have:(64:ℕ)=2^6:=by decide
  rw[this,<- BQ]
 rw[Nat.shiftRight_eq_div_pow,e,Nat.and_two_pow_sub_one_eq_mod,d]
lemma p4 (x:ℕ):c9 x 0=x % 64:=by rw[R0];simp
lemma p3 (x l:ℕ):c9 x (l+1)=c9 (x/64) l:=by
 rw[R0,R0,Nat.div_div_eq_div_mul,cn,co]
lemma v6 (x y l:ℕ):c9 (x&&&y) l=c9 x l&&&c9 y l:=by
 unfold c9;apply aw;intro r;simp only[ar,BB]
 cases x.testBit (6*l+r)<;>cases y.testBit (6*l+r)<;>cases (63:ℕ).testBit r<;>rfl
lemma p5 (x y l:ℕ):c9 (x|||y) l=c9 x l|||c9 y l:=by
 unfold c9;apply aw;intro r;simp only[ar,au,BB]
 cases x.testBit (6*l+r)<;>cases y.testBit (6*l+r)<;>cases (63:ℕ).testBit r<;>rfl
lemma Ab:∀ (L x y:ℕ),x < 64^L->y < 64^L ->
  (∀ l < L,c9 x l+c9 y l < 64) ->
  x+y < 64^L/\∀ l < L,c9 (x+y) l=c9 x l+c9 y l:=by
 intro L;induction L with
 | zero =>
  intro x y hx hy _;have j:x=0:=by simp at hx;omega
  have i:y=0:=by simp at hy;omega
  subst j i;exact ⟨by decide,fun l hl=>by omega⟩
 | succ L ih =>
  intro x y hx hy d;have hx':x/64 < 64^L:=cl (by simpa[cn,co] using hx);have hy':y/64 < 64^L:=cl (by simpa[cn,co] using hy);have h0:x % 64+y % 64 < 64:=by simpa[p4] using d 0 (AF L)
  have e:∀ l < L,c9 (x/64) l+c9 (y/64) l < 64:=fun l hl=>by
   simpa[p3] using d (l+1) (AU hl)
  obtain ⟨hlt',f⟩:=ih (x/64) (y/64) hx' hy' e;have h:(x+y)/64=x/64+y/64:=by omega
  have g:(x+y) % 64=x % 64+y % 64:=by omega
  refine ⟨?_,fun l hl=>?_⟩
  . have:64^(L+1)=64*64^L:=by rw[cn,co]
    omega
  . cases l with
    | zero=>rw[p4,p4,p4,g]
    | succ l=>rw[p3,p3,p3,h];exact f l (dc hl)
lemma m3:∀ (L x y:ℕ),x < 64^L->y < 64^L ->
  (∀ l < L,c9 y l<=c9 x l) ->
  x - y < 64^L/\∀ l < L,c9 (x - y) l=c9 x l - c9 y l:=by
 intro L;induction L with
 | zero =>
  intro x y hx hy _;have m:x=0:=by simp at hx;omega
  have j:y=0:=by simp at hy;omega
  subst m j;exact ⟨by decide,fun l hl=>by omega⟩
 | succ L ih =>
  intro x y hx hy g;have hx':x/64 < 64^L:=cl (by simpa[cn,co] using hx);have hy':y/64 < 64^L:=cl (by simpa[cn,co] using hy);have h0:y % 64<=x % 64:=by simpa[p4] using g 0 (AF L)
  have d:∀ l < L,c9 (y/64) l<=c9 (x/64) l:=fun l hl=>by
   simpa[p3] using g (l+1) (AU hl)
  obtain ⟨hlt',e⟩:=ih (x/64) (y/64) hx' hy' d
  have hge_div:y/64<=x/64:=by
   by_contra n;have o:x/64 < y/64:=Nat.lt_of_not_le n
   have:∀ (k a b:ℕ),a < 64^k->b < 64^k->(∀ l < k,c9 b l<=c9 a l)->b<=a:=by
    intro k;induction k with
    | zero=>intro a b ha hb _;simp at ha hb;omega
    | succ k ihk =>
     intro a b ha hb h;have ha':a/64 < 64^k:=cl (by simpa[cn,co] using ha);have hb':b/64 < 64^k:=cl (by simpa[cn,co] using hb);have hhd:b % 64<=a % 64:=by simpa[p4] using h 0 (AF k)
     have htl:=ihk (a/64) (b/64) ha' hb' (fun l hl=>by simpa[p3] using h (l+1) (AU hl))
     omega
   exact absurd (this L (x/64) (y/64) hx' hy' d) (Nat.not_le_of_gt o)
  have i:(x - y)/64=x/64 - y/64:=by omega
  have f:(x - y) % 64=x % 64 - y % 64:=by omega
  refine ⟨lt_of_le_of_lt (Nat.sub_le x y) hx,fun l hl=>?_⟩
  cases l with
  | zero=>rw[p4,p4,p4,f]
  | succ l=>rw[p3,p3,p3,i];exact e l (dc hl)
def g3:ℕ->ℕ
 | 0=>0
 | L+1=>32+64*g3 L
def l8 (K:ℕ):W (ℕ×ℕ)->ℕ
 | []=>0
 | (_,lb)::rest=>(32+K - lb)+64*l8 K rest
lemma v4:∀ (L x:ℕ),x < 64^L ->
  (x&&&g3 L=g3 L<->∀ l < L,32<=c9 x l):=by
 intro L;induction L with
 | zero =>
  intro x hx;have g:x=0:=by simp at hx;omega
  subst g;simp[g3]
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
  rw[e];unfold g3;have hm:(32+64*g3 L) % 64=32:=by omega
  have hd:(32+64*g3 L)/64=g3 L:=by omega
  rw[hm,hd,ih (x/64) hx'];have f:∀ v < 64,(v&&&32=32<->32<=v):=by decide
  rw[f (x % 64) (Nat.mod_lt x (by decide))];constructor
  . rintro ⟨h0,i⟩ l hl
    cases l with
    | zero=>rw[p4];exact h0
    | succ l=>rw[p3];exact i l (dc hl)
  . intro h;exact ⟨by simpa[p4] using h 0 (AF L),
     fun l hl=>by simpa[p3] using h (l+1) (AU hl)⟩
lemma P3 (K:ℕ) (d:W (ℕ×ℕ))
  (hK:K<=30) (h:∀ p ∈ d,1<=p.2/\p.2<=19+K) :
  l8 K d < 64^d.length /\
  ∀ l < d.length,c9 (l8 K d) l=32+K - (d.getD l (0,0)).2:=by
 induction d with
 | nil=>exact ⟨by simp[l8],fun l hl=>by simp at hl⟩
 | cons p e ih =>
  have hp:=h p (by simp);obtain ⟨hlt,f⟩:=ih (fun q hq=>h q (ch _ hq));have hval:32+K - p.2 < 64:=by omega
  unfold l8;refine ⟨?_,fun l hl=>?_⟩
  . simp only[bg,cn,co];omega
  . cases l with
    | zero=>rw[p4];simp only[AV];omega
    | succ l =>
     rw[p3];have g:((32+K - p.2)+64*l8 K e)/64=l8 K e:=by omega
     rw[g];simpa[AW] using f l (dc hl)
lemma v3 {x y L:ℕ} (hx:x < 64^L):x&&&y < 64^L :=
 lt_of_le_of_lt Nat.and_le_left hx
lemma Bg {u v:ℕ} (hu:u<=1) (hv:v<=1):(u|||v)<=1/\((u|||v)=1->u=1\/v=1):=by
 rcases (by omega:u=0\/u=1) with rfl | rfl<;>rcases (by omega:v=0\/v=1) with rfl | rfl<;>decide
lemma R4 {u v:ℕ} (hu:u<=1) (hv:v<=1):(u&&&v)<=1/\((u&&&v)=1->u=1/\v=1):=by
 rcases (by omega:u=0\/u=1) with rfl | rfl<;>rcases (by omega:v=0\/v=1) with rfl | rfl<;>decide
lemma kA {x y:ℕ} (hx:x<=1) (hy:y<=1) :
  (x=0/\y=0->(x&&&y)=0/\x+y=0) /\
  (x=1\/y=1->x+y=(x&&&y)+1):=by
 rcases (by omega:x=0\/x=1) with rfl | rfl<;>rcases (by omega:y=0\/y=1) with rfl | rfl<;>decide
lemma iZ {aa ab ba bb:ℕ} (h1:aa<=1) (h2:ab<=1) (h3:ba<=1) (h4:bb<=1) :
  ((aa|||ab)&&&(ba|||bb))<=((aa|||ba)|||(ab&&&bb)):=by
 rcases (by omega:aa=0\/aa=1) with rfl | rfl<;>rcases (by omega:ab=0\/ab=1) with rfl | rfl <;>
 rcases (by omega:ba=0\/ba=1) with rfl | rfl<;>rcases (by omega:bb=0\/bb=1) with rfl | rfl<;>decide
lemma jL {aa ab ba bb:ℕ} (h1:aa<=1) (h2:ab<=1) (h3:ba<=1) (h4:bb<=1) :
  ((aa|||ab)&&&(ba|||bb))<=((aa&&&ba)|||(ab|||bb)):=by
 rcases (by omega:aa=0\/aa=1) with rfl | rfl<;>rcases (by omega:ab=0\/ab=1) with rfl | rfl <;>
 rcases (by omega:ba=0\/ba=1) with rfl | rfl<;>rcases (by omega:bb=0\/bb=1) with rfl | rfl<;>decide
lemma kB {u v x y:ℕ} (h1:u<=1) (h2:v<=1) (h3:x<=1) (h4:y<=1) :
  ((u|||x)|||(v&&&y))<=1:=by
 rcases (by omega:u=0\/u=1) with rfl | rfl<;>rcases (by omega:v=0\/v=1) with rfl | rfl <;>
 rcases (by omega:x=0\/x=1) with rfl | rfl<;>rcases (by omega:y=0\/y=1) with rfl | rfl<;>decide
lemma kG {u v x y:ℕ} (h1:u<=1) (h2:v<=1) (h3:x<=1) (h4:y<=1) :
  ((u&&&x)|||(v|||y))<=1:=by
 rcases (by omega:u=0\/u=1) with rfl | rfl<;>rcases (by omega:v=0\/v=1) with rfl | rfl <;>
 rcases (by omega:x=0\/x=1) with rfl | rfl<;>rcases (by omega:y=0\/y=1) with rfl | rfl<;>decide
lemma u0 {x y L:ℕ} (hx:x < 64^L) (hy:y < 64^L):x|||y < 64^L:=by
 have d:(64:ℕ)^L=2^(6*L):=by
  have:(64:ℕ)=2^6:=by decide
  rw[this,<- BQ]
 rw[d] at hx hy ⊢;exact Nat.or_lt_two_pow hx hy
def n9:ℕ->ℕ
 | 0=>0
 | n+1=>1+64*n9 n
lemma Al (L:ℕ):n9 L < 64^L:=by
 induction L with
 | zero=>decide
 | succ L ih =>
  unfold n9;rw[cn,co];omega
lemma H9 (L l:ℕ) (hl:l < L):c9 (n9 L) l=1:=by
 induction L generalizing l with
 | zero=>omega
 | succ L ih =>
  unfold n9
  cases l with
  | zero=>rw[p4];omega
  | succ l =>
   rw[p3];have d:(1+64*n9 L)/64=n9 L:=by omega
   rw[d];exact ih l (dc hl)
lemma hI (L:ℕ):g3 L=32*n9 L:=by
 induction L with
 | zero=>rfl
 | succ L ih =>
  unfold g3 n9;rw[ih];omega
lemma jD (L:ℕ):shiftRight (g3 L) 5=n9 L:=by
 change (g3 L)>>>5=n9 L;rw[Nat.shiftRight_eq_div_pow,hI];have d:(2:ℕ)^5=32:=by decide
 rw[d,Nat.mul_div_cancel_left _ (by decide)]
lemma J3 (x y l:ℕ):c9 (x^^^y) l=c9 x l^^^c9 y l:=by
 unfold c9;apply aw;intro r;simp only[ar,ay,BB]
 cases x.testBit (6*l+r)<;>cases y.testBit (6*l+r)<;>cases (63:ℕ).testBit r<;>rfl
lemma Hy {x y L:ℕ} (hx:x < 64^L) (hy:y < 64^L):x^^^y < 64^L:=by
 have d:64^L=2^(6*L):=by
  have:(64:ℕ)=2^6:=by decide
  rw[this,<- BQ]
 rw[d] at hx hy ⊢;exact Nat.xor_lt_two_pow hx hy
lemma Hk:∀ (L x y:ℕ),x < 64^L->y < 64^L ->
  (∀ l < L,c9 x l=c9 y l)->x=y:=by
 intro L;induction L with
 | zero =>
  intro x y hx hy _;simp at hx hy;omega
 | succ L ih =>
  intro x y hx hy d;have hx':x/64 < 64^L:=cl (by simpa[cn,co] using hx);have hy':y/64 < 64^L:=cl (by simpa[cn,co] using hy);have h0:x % 64=y % 64:=by simpa[p4] using d 0 (AF L)
  have hdiv:x/64=y/64:=ih (x/64) (y/64) hx' hy' (fun l hl=>by
   simpa[p3] using d (l+1) (AU hl))
  omega
lemma kH {aa ab ba bb:ℕ} (h1:aa<=1) (h2:ab<=1) (h3:ba<=1) (h4:bb<=1)
  (ha:¬(aa=1/\ab=1)) (hb:¬(ba=1/\bb=1)) :
  let d:=(aa&&&(1^^^(ba|||bb)))|||(ba&&&(1^^^(aa|||ab)))
  d<=1/\d+((aa|||ab)&&&(ba|||bb))=(aa|||ba)|||(ab&&&bb):=by
 rcases db.mp h1 with rfl | rfl <;>
 rcases db.mp h2 with rfl | rfl <;>
 rcases db.mp h3 with rfl | rfl <;>
 rcases db.mp h4 with rfl | rfl <;>
 first | exact False.elim (ha ⟨rfl,rfl⟩) | exact False.elim (hb ⟨rfl,rfl⟩) | decide
lemma kO {aa ab ba bb:ℕ} (h1:aa<=1) (h2:ab<=1) (h3:ba<=1) (h4:bb<=1)
  (ha:¬(aa=1/\ab=1)) (hb:¬(ba=1/\bb=1)) :
  let d:=(ab&&&(1^^^(ba|||bb)))|||(bb&&&(1^^^(aa|||ab)))
  d<=1/\d+((aa|||ab)&&&(ba|||bb))=(aa&&&ba)|||(ab|||bb):=by
 rcases db.mp h1 with rfl | rfl <;>
 rcases db.mp h2 with rfl | rfl <;>
 rcases db.mp h3 with rfl | rfl <;>
 rcases db.mp h4 with rfl | rfl <;>
 first | exact False.elim (ha ⟨rfl,rfl⟩) | exact False.elim (hb ⟨rfl,rfl⟩) | decide
lemma Ao (a b:ℕ):a<=a|||b:=by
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
lemma Ak (a b:ℕ):a&&&b<=a:=by
 have h:a=(a&&&b)|||a:=by
  apply aw;intro r;simp only[au,ar]
  cases a.testBit r<;>cases b.testBit r<;>rfl
 conv_rhs=>rw[h]
 exact Ao (a&&&b) a
lemma Hl (a b:ℕ):a&&&b<=b:=by
 rw[bo];exact Ak b a
end BitPacked
section MaskOps
def f1 (M a b:ℕ):ad ℕ:=({a&&&b,a|||b}:ad ℕ).filter (fun z=>z≠0/\z≠M)
def g8 (M a:ℕ):ad ℕ:=({M^^^a}:ad ℕ).filter (fun z=>z≠0/\z≠M)
def k7 (M:ℕ) (av:ad ℕ) (x:ℕ):Prop:=x=0\/x=M\/x ∈ av
lemma Ii (M a b:ℕ):f1 M a b=f1 M b a:=by
 simp[f1,bo,bl,Finset.pair_comm]
lemma t6 (M a b:ℕ):(a&&&b)&&&M=(a&&&M)&&&(b&&&M):=by
 apply aw;intro r;simp only[ar]
 cases a.testBit r<;>cases b.testBit r<;>cases M.testBit r<;>rfl
lemma u6 (M a b:ℕ):(a|||b)&&&M=(a&&&M)|||(b&&&M):=by
 apply aw;intro r;simp only[ar,au]
 cases a.testBit r<;>cases b.testBit r<;>cases M.testBit r<;>rfl
lemma I7 {M M':ℕ} (d:M'&&&M=M') (a:ℕ):(M^^^a)&&&M'=M'^^^(a&&&M'):=by
 apply aw;intro r;have hm:=congrArg (fun n=>n.testBit r) d;simp only[ar,ay] at hm ⊢;revert hm;cases M'.testBit r<;>cases M.testBit r<;>cases a.testBit r<;>simp
lemma z8 {M x:ℕ} (h:x&&&M=x):x|||M=M:=by
 apply aw;intro r;have hm:=congrArg (fun n=>n.testBit r) h;simp only[ar,au] at hm ⊢;revert hm;cases x.testBit r<;>cases M.testBit r<;>simp
lemma Hg {M M':ℕ} (av:ad ℕ) {a b z:ℕ}
  (ha:k7 M' av (a&&&M')) (hb:k7 M' av (b&&&M'))
  (hz:z ∈ f1 M a b) :
  k7 M' av (z&&&M') \/
  (∃ a' ∈ av,∃ b' ∈ av,a'≠b'/\(z&&&M') ∈ f1 M' a' b'):=by
 simp only[f1,bi,bh,bj] at hz
 by_cases h0:z&&&M'=0
 . exact inl (inl h0)
 . by_cases h1:z&&&M'=M'
   . exact inl (inr (inl h1))
   . rcases hz.1 with rfl | rfl
     . rw[t6] at h0 h1 ⊢;rcases ha with ha0 | ha1 | e
       . simp[ha0] at h0
       . left;rw[ha1,bo,t6];simpa[cm] using hb
       . rcases hb with hb0 | hb1 | d
         . simp[hb0] at h0
         . left;rw[hb1,bn,cm];exact inr (inr e)
         . by_cases he:a&&&M'=b&&&M'
           . left;rw[he,cm];exact inr (inr d)
           . exact inr ⟨a&&&M',e,b&&&M',d,he,
              bi.mpr ⟨by simp,h0,h1⟩⟩
     . rw[u6] at h0 h1 ⊢;rcases ha with ha0 | ha1 | e
       . left;rw[ha0,BR];exact hb
       . rw[ha1,bl,z8 (by rw[bn,cm])] at h1;exact absurd rfl h1
       . rcases hb with hb0 | hb1 | d
         . left;rw[hb0,cs];exact inr (inr e)
         . rw[hb1,z8 (by rw[bn,cm])] at h1;exact absurd rfl h1
         . by_cases he:a&&&M'=b&&&M'
           . left;rw[he,Nat.or_self];exact inr (inr d)
           . exact inr ⟨a&&&M',e,b&&&M',d,he,
              bi.mpr ⟨by simp,h0,h1⟩⟩
lemma Hh {M M':ℕ} (d:M'&&&M=M') (av:ad ℕ) {a z:ℕ}
  (ha:k7 M' av (a&&&M')) (hz:z ∈ g8 M a) :
  k7 M' av (z&&&M')\/(∃ a' ∈ av,(z&&&M') ∈ g8 M' a'):=by
 simp only[g8,bi,bj] at hz;rcases hz with ⟨rfl,_⟩;rw[I7 d];rcases ha with ha0 | ha1 | e
 . left;right;left;simp[ha0]
 . left;left;simp[ha1]
 . by_cases h0:M'^^^(a&&&M')=0
   . exact inl (inl h0)
   . by_cases h1:M'^^^(a&&&M')=M'
     . exact inl (inr (inl h1))
     . exact inr ⟨a&&&M',e,bi.mpr ⟨dd _,h0,h1⟩⟩
def g7 (M' w:ℕ):ac:=decide (w&&&M'=0\/w&&&M'=M')
lemma v5 (M' w:ℕ):g7 M' w=AB<->(w&&&M'=0\/w&&&M'=M'):=by
 unfold g7;simp
lemma Gt {M M' f:ℕ} (z2:M'&&&M=M')
  (zd:f&&&M'≠0) (zc:f&&&M'≠M') :
  ∀ (zs:W ℕ) (nu:ℕ) (s:ad ℕ) (av:ad ℕ),
   j5 (f1 M) (g8 M) f nu zs s ->
   (∀ w ∈ s,k7 M' av (w&&&M')) ->
   ∃ m,m+(s.filter (fun w=>g7 M' w=AB)).card<=zs.length /\
    l5 (f1 M') (g8 M') (f&&&M') m nu av:=by
 intro zs;induction zs with
 | nil =>
  intro nu s av z0 n;change s={f} at z0;subst z0
  have zf:g7 M' f=AC:=by
   cases h:g7 M' f
   . rfl
   . rcases (v5 M' f).mp h with h0 | h1
     . exact absurd h0 zd
     . exact absurd h1 zc
  have zg:({f}:ad ℕ).filter (fun w=>g7 M' w=AB)=∅:=by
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
    have e:∀ w ∈ d,k7 M' av (w&&&M'):=fun w hw =>
     n w (hs ▸ bw _ hw)
    have q:a ∈ s:=hs ▸ bx _ (by simp);have z1:b ∈ s:=hs ▸ bx _ (by simp);have k:=n a q;have p:=n b z1
    have g:(s.filter (fun w=>g7 M' w=AB)).card <=
      (d.filter (fun w=>g7 M' w=AB)).card +
      (if g7 M' a=AB then 1 else 0)+(if g7 M' b=AB then 1 else 0):=by
     rw[hs,Finset.filter_union]
     have hu:=cf (({a,b}:ad ℕ).filter (fun w=>g7 M' w=AB))
      (d.filter (fun w=>g7 M' w=AB))
     have hpair:(({a,b}:ad ℕ).filter (fun w=>g7 M' w=AB)).card <=
       (if g7 M' a=AB then 1 else 0)+(if g7 M' b=AB then 1 else 0):=by
      rw[AR,Finset.filter_singleton];split_ifs
      . exact le_trans (ct _ _) (by simp)
      . simp
      . simp
      . simp
     omega
    have hcard_s':((insert z d).filter (fun w=>g7 M' w=AB)).card =
      (d.filter (fun w=>g7 M' w=AB)).card+(if g7 M' z=AB then 1 else 0):=by
     rw[AR];split_ifs with hf
     . rw[bv (fun hm=>za (bi.mp hm).1)]
     . simp
    have r:g7 M' a=AB->g7 M' b=AB->g7 M' z=AB:=by
     intro j l;rw[v5] at j l ⊢;simp only[f1,bi,bh,bj] at hz;rcases hz.1 with rfl | rfl
     . rw[t6];rcases j with h1 | h1<;>rcases l with h2 | h2<;>simp[h1,h2]
     . rw[u6];rcases j with h1 | h1<;>rcases l with h2 | h2<;>simp[h1,h2]
    by_cases t:g7 M' a=AB\/g7 M' b=AB\/g7 M' z=AB
    . have i:k7 M' av (z&&&M'):=by
       rcases t with j | l | y
       . rcases (v5 M' a).mp j with h0 | h1
         . simp only[f1,bi,bh,bj] at hz;rcases hz.1 with rfl | rfl
           . rw[t6,h0];left;simp
           . rw[u6,h0,BR];exact p
         . simp only[f1,bi,bh,bj] at hz;rcases hz.1 with rfl | rfl
           . rw[t6,h1,bo,bn,cm];exact p
           . rw[u6,h1,bl,z8 (by rw[bn,cm])];right;left;rfl
       . rcases (v5 M' b).mp l with h0 | h1
         . simp only[f1,bi,bh,bj] at hz;rcases hz.1 with rfl | rfl
           . rw[t6,h0];left;simp
           . rw[u6,h0,cs];exact k
         . simp only[f1,bi,bh,bj] at hz;rcases hz.1 with rfl | rfl
           . rw[t6,h1,bn,cm];exact k
           . rw[u6,h1,z8 (by rw[bn,cm])];right;left;rfl
       . rcases (v5 M' z).mp y with h0 | h1
         . exact inl h0
         . exact inr (inl h1)
      have hinv':∀ w ∈ insert z d,k7 M' av (w&&&M'):=fun w hw =>
       (bh.mp hw).elim (fun he=>he ▸ i) (e w)
      obtain ⟨m',hm',hb'⟩:=ih nu (insert z d) av u hinv';refine ⟨m',?_,hb'⟩;simp only[bg]
      cases j:g7 M' a<;>cases l:g7 M' b
      . simp only[j,l,ae,↓reduceIte] at g hcard_s';omega
      . simp only[j,l,ae,↓reduceIte] at g hcard_s';omega
      . simp only[j,l,ae,↓reduceIte] at g hcard_s';omega
      . have y:=r j l;simp only[j,l,y,↓reduceIte] at g hcard_s';omega
    . push Not at t
      obtain ⟨j,l,y⟩:=t;have hfa':g7 M' a=AC:=df.mpr j;have hfb':g7 M' b=AC:=df.mpr l;have hfz':g7 M' z=AC:=df.mpr y;simp only[hfa',hfb',hfz',ae,↓reduceIte,Nat.add_zero] at g hcard_s';rcases Hg av k p hz with i | ⟨a',ha',b',hb',hab',hz'⟩
      . have hinv':∀ w ∈ insert z d,k7 M' av (w&&&M'):=fun w hw =>
         (bh.mp hw).elim (fun he=>he ▸ i) (e w)
        obtain ⟨m',hm',hbm'⟩:=ih nu (insert z d) av u hinv';exact ⟨m',by simp only[bg];omega,hbm'⟩
      . have hinv':∀ w ∈ insert z d,k7 M' (insert (z&&&M') av) (w&&&M'):=by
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
    have e:∀ w ∈ d,k7 M' av (w&&&M'):=fun w hw =>
     n w (hs ▸ bw _ hw)
    have q:a ∈ s:=hs ▸ bx _ (by simp);have k:=n a q;have zb:z=M^^^a:=(bj.mp (bi.mp hz).1)
    have o:g7 M' z=g7 M' a:=by
     rw[zb,Bool.eq_iff_iff,v5,v5,I7 z2];constructor
     . rintro (h0 | h1)
       . right;have:=congrArg (M'^^^·) h0;simpa[<- BT] using this
       . left;have:=congrArg (M'^^^·) h1;simpa[<- BT] using this
     . rintro (h0 | h1)
       . right;simp[h0]
       . left;simp[h1]
    have g:(s.filter (fun w=>g7 M' w=AB)).card <=
      (d.filter (fun w=>g7 M' w=AB)).card+(if g7 M' a=AB then 1 else 0):=by
     rw[hs,Finset.filter_union,Finset.filter_singleton]
     have hu:=cf (if g7 M' a=AB then {a} else ∅)
      (d.filter (fun w=>g7 M' w=AB))
     split_ifs at hu ⊢<;>simp only[cd,Finset.card_empty] at hu<;>omega
    have hcard_s':((insert z d).filter (fun w=>g7 M' w=AB)).card =
      (d.filter (fun w=>g7 M' w=AB)).card+(if g7 M' a=AB then 1 else 0):=by
     rw[AR,o];split_ifs with hf
     . rw[bv (fun hm=>za (bi.mp hm).1)]
     . simp
    by_cases j:g7 M' a=AB
    . have i:k7 M' av (z&&&M'):=by
       rcases (v5 M' z).mp (o ▸ j) with h0 | h1
       . exact inl h0
       . exact inr (inl h1)
      have hinv':∀ w ∈ insert z d,k7 M' av (w&&&M'):=fun w hw =>
       (bh.mp hw).elim (fun he=>he ▸ i) (e w)
      obtain ⟨m',hm',hb'⟩:=ih (nu - 1) (insert z d) av u hinv';exact ⟨m',by simp only[bg];omega,C4 hb' (by omega)⟩
    . rcases Hh z2 av k hz with i | ⟨a',ha',hz'⟩
      . have hinv':∀ w ∈ insert z d,k7 M' av (w&&&M'):=fun w hw =>
         (bh.mp hw).elim (fun he=>he ▸ i) (e w)
        obtain ⟨m',hm',hb'⟩:=ih (nu - 1) (insert z d) av u hinv';exact ⟨m',by simp only[bg];omega,C4 hb' (by omega)⟩
      . have hinv':∀ w ∈ insert z d,k7 M' (insert (z&&&M') av) (w&&&M'):=by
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
def x8:W ac->ℕ
 | []=>0
 | b::l=>b.toNat+2*x8 l
lemma Az (l:W ac) (i:ℕ):(x8 l).testBit i=l.getD i AC:=by
 induction l generalizing i with
 | nil=>simp[x8]
 | cons b l ih =>
  cases i with
  | zero=>simp only[x8,Nat.testBit_zero,AV];cases b<;>simp
  | succ i =>
   rw[Nat.testBit_add_one,AW,<- ih i];congr 1;simp only[x8];cases b
   . simp
   . simp;omega
lemma S5 (w p:ℕ):beq (land w (BX 2 p)) 0=!w.testBit p:=by
 change (w&&&2^p==0)=!w.testBit p;cases hb:w.testBit p
 . simp only[aj,beq_iff_eq];apply aw;intro k;rw[Nat.testBit_and,Nat.testBit_two_pow];by_cases hk:p=k
   . subst hk;simp[hb]
   . simp[hk]
 . simp only[ai,beq_eq_false_iff_ne];intro h0;have:=congrArg (·.testBit p) h0;rw[Nat.testBit_and,Nat.testBit_two_pow] at this;simp[hb] at this
def t0 (d:W (ℕ×ℕ)) (w:ℕ):ℕ:=AE (motive:=fun _=>ℕ) 0 (fun pq _ ih=>AA (motive:=fun _=>ℕ) (add 1 (BU 2 ih)) (BU 2 ih) (beq (land w (BX 2 pq.1)) 0)) d
def r9 (d:W (ℕ×ℕ)) (w:ℕ):ℕ:=AE (motive:=fun _=>ℕ) 0 (fun pq _ ih=>AA (motive:=fun _=>ℕ) (add 1 (BU 2 ih)) (BU 2 ih) (beq (land w (BX 2 pq.2)) 0)) d
lemma zK (d:W (ℕ×ℕ)) (w:ℕ):t0 d w=x8 (d.map fun pq=>w.testBit pq.1):=by
 induction d with
 | nil=>rfl
 | cons pq tl ih =>
  change AA (motive:=fun _=>ℕ) (add 1 (BU 2 (t0 tl w))) (BU 2 (t0 tl w)) (beq (land w (BX 2 pq.1)) 0)=_;rw[S5,ih,bL,x8];cases w.testBit pq.1<;>simp
lemma zJ (d:W (ℕ×ℕ)) (w:ℕ):r9 d w=x8 (d.map fun pq=>w.testBit pq.2):=by
 induction d with
 | nil=>rfl
 | cons pq tl ih =>
  change AA (motive:=fun _=>ℕ) (add 1 (BU 2 (r9 tl w))) (BU 2 (r9 tl w)) (beq (land w (BX 2 pq.2)) 0)=_;rw[S5,ih,bL,x8];cases w.testBit pq.2<;>simp
lemma Hw {α:Type} (l:W α) (f:α->ac) (r:ℕ) :
  (l.map f).getD r AC=if h:r < l.length then f l[r] else AC:=by
 simp only[cw,BS];by_cases h:r < l.length<;>simp[h]
lemma u5 (d:W (ℕ×ℕ)) (w r:ℕ) :
  (t0 d w).testBit r=if h:r < d.length then w.testBit d[r].1 else AC:=by
 rw[zK,Az,Hw]
lemma u4 (d:W (ℕ×ℕ)) (w r:ℕ) :
  (r9 d w).testBit r=if h:r < d.length then w.testBit d[r].2 else AC:=by
 rw[zJ,Az,Hw]
lemma lV (d:W (ℕ×ℕ)) (a b:ℕ):t0 d (a&&&b)=t0 d a&&&t0 d b:=by
 apply aw;intro r;rw[ar,u5,u5,u5];split_ifs<;>simp
lemma mJ (d:W (ℕ×ℕ)) (a b:ℕ):t0 d (a|||b)=t0 d a|||t0 d b:=by
 apply aw;intro r;rw[au,u5,u5,u5];split_ifs<;>simp
lemma lT (d:W (ℕ×ℕ)) (a b:ℕ):r9 d (a&&&b)=r9 d a&&&r9 d b:=by
 apply aw;intro r;rw[ar,u4,u4,u4];split_ifs<;>simp
lemma mB (d:W (ℕ×ℕ)) (a b:ℕ):r9 d (a|||b)=r9 d a|||r9 d b:=by
 apply aw;intro r;rw[au,u4,u4,u4];split_ifs<;>simp
lemma lW {M:ℕ} {d:W (ℕ×ℕ)} (hM:∀ pq ∈ d,M.testBit pq.1=AB) (a:ℕ) :
  t0 d (M^^^a)=(2^d.length - 1)^^^t0 d a:=by
 apply aw;intro r;rw[ay,ax,u5,u5]
 by_cases hr:r < d.length
 . simp[hr,hM _ (cc hr)]
 . simp[hr]
lemma lU {M:ℕ} {d:W (ℕ×ℕ)} (hM:∀ pq ∈ d,M.testBit pq.2=AB) (a:ℕ) :
  r9 d (M^^^a)=(2^d.length - 1)^^^r9 d a:=by
 apply aw;intro r;rw[ay,ax,u4,u4]
 by_cases hr:r < d.length
 . simp[hr,hM _ (cc hr)]
 . simp[hr]
def J5 (M d:ℕ) (cells:W ℕ):W (ℕ×ℕ):=(cells.filter fun b=>M.testBit b&&d.testBit b).flatMap fun p=>(cells.filter fun b=>M.testBit b&&!d.testBit b).map fun q=>(p,q)
def Bc (pq:ℕ×ℕ):ac:=beq (pq.1/6) (pq.2/6)||beq (pq.1 % 6) (pq.2 % 6)
def u9 (M d:ℕ) (cells:W ℕ):W (ℕ×ℕ) :=
 let pos:=cells.filter fun b=>M.testBit b&&d.testBit b
 let neg:=cells.filter fun b=>M.testBit b&&!d.testBit b
 (pos.flatMap fun p=>(neg.filter fun q=>Bc (p,q)).map fun q=>(p,q)) ++
 (pos.flatMap fun p=>(neg.filter fun q=>!Bc (p,q)).map fun q=>(p,q))
lemma Aj (M d:ℕ) (cells:W ℕ) (pq:ℕ×ℕ) :
  pq ∈ u9 M d cells<->pq ∈ J5 M d cells:=by
 simp only[u9,J5,bp,BF,az,ca];constructor
 . rintro (⟨p,hp,q,⟨hq,_⟩,rfl⟩ | ⟨p,hp,q,⟨hq,_⟩,rfl⟩)
   . exact ⟨p,hp,q,hq,rfl⟩
   . exact ⟨p,hp,q,hq,rfl⟩
 . rintro ⟨p,hp,q,hq,rfl⟩
   cases ha:Bc (p,q)
   . right;exact ⟨p,hp,q,⟨hq,by simp[ha]⟩,rfl⟩
   . left;exact ⟨p,hp,q,⟨hq,ha⟩,rfl⟩
lemma Au (M d:ℕ) (cells:W ℕ) :
  ∀ pq ∈ u9 M d cells,
   M.testBit pq.1=AB/\d.testBit pq.1=AB /\
   M.testBit pq.2=AB/\d.testBit pq.2=AC:=by
 intro pq e;rw[Aj] at e;simp only[J5,BF,az,ca,ah,cj] at e;rcases e with ⟨p,⟨_,i,g⟩,q,⟨_,h,f⟩,rfl⟩;exact ⟨i,g,h,f⟩
end Encoding
structure N where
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
structure j4 where
 ls:ℕ
 pz:ℕ
 ws:W N
 deriving DecidableEq
inductive o3 where
 | nil:o3
 | cons:N->ℕ->o3->o3
inductive e9 where
 | nil:e9
 | cons:N->ℕ->ℕ->e9->e9
inductive e0 where
 | nil:e0
 | cons:N->ac->ℕ->e0->e0
section FastEval
def i5 (n:ℕ) (f:ℕ->ac):ac:=f n
def O4 {α:Type} (n:ℕ) (f:ℕ->α):α:=f n
lemma f8 (n:ℕ) (f:ℕ->ac):i5 n f=f n:=rfl
lemma Br {α:Type} (n:ℕ) (f:ℕ->α):O4 n f=f n:=rfl
lemma f2 (x y:ac):AA y AB x=(x||y):=by cases x<;>rfl
lemma A8 (x y:ac):(if x=AB then AB else y)=(x||y):=by cases x<;>rfl
lemma g4 {c t:ac} (h:AA AC t c=AB) :
 c=AB/\t=AB:=by cases c<;>simp_all
lemma g5 {c t:ac} (hc:c=AB) (ht:t=AB) :
 AA AC t c=AB:=by rw[hc];exact ht
def i9 (ls a b s:ℕ):ac:=AA (AA (AA (AA AB AC (ble s ls)) AB (beq b ls)) AB (beq a ls)) AB (beq ls 0)
def B0 (ls a s:ℕ):ac:=AA (AA (AA AB AC (ble s ls)) AB (beq a ls)) AB (beq ls 0)
lemma lX (ls a b s:ℕ) (h:ls=0\/ls=a\/ls=b\/ls < s):i9 ls a b s=AB:=by
 unfold i9;simp only[h8];rcases h with rfl | h | h | hlt
 . simp
 . subst h;simp[beq_eq]
 . subst h;simp[beq_eq]
 . have hble:ble s ls=AC:=by
    cases hb:ble s ls
    . rfl
    . have:=ble_eq.mp hb;omega
   split_ifs<;>simp_all
lemma lI (ls a s:ℕ) (h:ls=0\/ls=a\/ls < s):B0 ls a s=AB:=by
 unfold B0;simp only[h8];rcases h with rfl | h | hlt
 . simp
 . subst h;simp[beq_eq]
 . have hble:ble s ls=AC:=by
    cases hb:ble s ls
    . rfl
    . have:=ble_eq.mp hb;omega
   split_ifs<;>simp_all
lemma o8 (ls a b s:ℕ):i9 ls a b s=AB<->ls=0\/a=ls\/b=ls\/ls < s:=by
 unfold i9;simp only[h8]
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
def f0 (d:ac) (w:N):ℕ:=AA (motive:=fun _=>ℕ) w.s0 w.s1 d
def d0 (d:ac) (ws:W N):ℕ:=AE (motive:=fun _=>ℕ) 0 (fun w _ ih=>lor (f0 d w) ih) ws
lemma A5 (d:ac):d0 d []=0:=rfl
lemma o5 (d:ac) (w:N) (ws:W N):d0 d (w::ws)=(f0 d w)|||d0 d ws:=rfl
lemma z9 (d:ac) (l1 l2:W N):d0 d (l1++l2)=d0 d l1|||d0 d l2:=by
 induction l1 with
 | nil=>simp[A5]
 | cons x xs ih=>simp[o5,ih,bk]
lemma Ar (d:ac) (l:W N):d0 d l.reverse=d0 d l:=by
 induction l with
 | nil=>rfl
 | cons x xs ih=>rw[be,z9,ih,o5,o5,A5,cs,bl]
lemma m4 (d:ac) (ws:W N) (r:ℕ) :
  (d0 d ws).testBit r=ws.any (fun w=>(f0 d w).testBit r):=by
 induction ws with
 | nil=>simp[A5]
 | cons w ws ih=>simp[o5,ih]
def b8 (ws:W N):ℕ:=AE (motive:=fun _=>ℕ) 0 (fun w _ ih=>lor w.s0 ih) ws
def c7 (ws:W N):ℕ:=AE (motive:=fun _=>ℕ) 0 (fun w _ ih=>lor w.s1 ih) ws
def F5 (d:ac):W N->W ℕ
 | []=>[]
 | _::tl =>
  let e:=F5 d tl
  match tl,e with
  | [],_=>[0]
  | w2::_,i7::_=>lor (f0 d w2) i7::e
  | _,[]=>[0]
lemma kS (d:ac):∀ ws:W N,
  F5 d ws=match ws with | []=>[] | _::tl=>d0 d tl::F5 d tl:=by
 intro ws;induction ws with
 | nil=>rfl
 | cons _ tl ih =>
  cases tl with
  | nil=>rfl
  | cons w2 tl2 =>
   conv_lhs=>unfold F5
   simp only[ih];rfl
lemma m7 (ws:W N):b8 ws=d0 AC ws:=by
 induction ws with
 | nil=>rfl
 | cons w ws ih=>change lor w.s0 (b8 ws)=lor w.s0 (d0 AC ws);rw[ih]
lemma k6 (ws:W N):c7 ws=d0 AB ws:=by
 induction ws with
 | nil=>rfl
 | cons w ws ih=>change lor w.s1 (c7 ws)=lor w.s1 (d0 AB ws);rw[ih]
def r8:W N->o3
 | []=>.nil
 | w::tl=>.cons w (b8 tl) (r8 tl)
def f9:W N->e9
 | []=>.nil
 | w::tl=>.cons w (c7 tl) (b8 tl) (f9 tl)
def F2 (l:o3):W N:=o3.rec (motive:=fun _=>W N) [] (fun w _ _ ih=>w::ih) l
def m2 (l:e9):W N:=e9.rec (motive:=fun _=>W N) [] (fun w _ _ _ ih=>w::ih) l
lemma Ai (ws:W N):F2 (r8 ws)=ws:=by
 induction ws with
 | nil=>rfl
 | cons w tl ih=>change w::F2 (r8 tl)=w::tl;rw[ih]
lemma j8 (ws:W N):m2 (f9 ws)=ws:=by
 induction ws with
 | nil=>rfl
 | cons w tl ih=>change w::m2 (f9 tl)=w::tl;rw[ih]
def Bq (ws:W N) (k:ℕ->e9->ac):ac:=AE (motive:=fun _=>(ℕ->ℕ->e9->ac)->ac) (fun k=>k 0 0 .nil) (fun w _ ih k=>ih fun d e tl=>let g:=lor w.s0 d;let f:=lor w.s1 e;k g f (.cons w e d tl)) ws (fun d _ l2=>k d l2)
lemma R6 (ws:W N) (k:ℕ->e9->ac) :
  Bq ws k=k (b8 ws) (f9 ws):=by
 have go:∀ (l:W N) (k2:ℕ->ℕ->e9->ac),
   AE (motive:=fun _=>(ℕ->ℕ->e9->ac)->ac)
    (fun k=>k 0 0 .nil)
    (fun w _ ih k =>
     ih fun d e tl =>
      let g:=lor w.s0 d;
      let f:=lor w.s1 e;
       k g f (.cons w e d tl))
    l k2=k2 (b8 l) (c7 l) (f9 l):=by
  intro l;induction l with
  | nil=>intro _;rfl
  | cons w tl ih =>
   intro k2;rw[ih];rfl
 exact go ws (fun d _ l2=>k d l2)
def g0 (ck:N->ac):W N->e0
 | []=>.nil
 | w::tl=>.cons w (ck w) (c7 tl) (g0 ck tl)
def l7 (l:e0):W N:=e0.rec (motive:=fun _=>W N) [] (fun w _ _ _ ih=>w::ih) l
lemma m9 (ck:N->ac) (ws:W N):l7 (g0 ck ws)=ws:=by
 induction ws with
 | nil=>rfl
 | cons w tl ih=>change w::l7 (g0 ck tl)=w::tl;rw[ih]
def Bm (pz h:ℕ) (ws:W N) (k:ℕ->e0->ac):ac:=AE (motive:=fun _=>(ℕ->ℕ->e0->ac)->ac) (fun k=>k 0 0 .nil) (fun w _ ih k=>ih fun e d tl=>let g:=lor w.s0 e;let f:=lor w.s1 d;AA (k g f (.cons w AC d tl)) (k g f (.cons w AB d tl)) (beq (land (sub pz w.c) h) h)) ws (fun e _ i=>k e i)
lemma R1 (pz d:ℕ) (ws:W N) (k:ℕ->e0->ac) :
  Bm pz d ws k=k (b8 ws) (g0 (fun w=>beq (land (sub pz w.c) d) d) ws):=by
 have go:∀ (l:W N) (k2:ℕ->ℕ->e0->ac),
   AE (motive:=fun _=>(ℕ->ℕ->e0->ac)->ac)
    (fun k=>k 0 0 .nil)
    (fun w _ ih k =>
     ih fun f e tl =>
      let h:=lor w.s0 f;
      let g:=lor w.s1 e;
       AA
        (k h g (.cons w AC e tl))
        (k h g (.cons w AB e tl))
        (beq (land (sub pz w.c) d) d))
    l k2=k2 (b8 l) (c7 l) (g0 (fun w=>beq (land (sub pz w.c) d) d) l):=by
  intro l;induction l with
  | nil=>intro _;rfl
  | cons w tl ih =>
   intro k2;rw[ih];simp only[g0]
   cases beq (land (sub pz w.c) d) d<;>rfl
 exact go ws (fun f _ i=>k f i)
def Bb (ws:W N) (k:ℕ->e0->ac):ac:=AE (motive:=fun _=>(ℕ->ℕ->e0->ac)->ac) (fun k=>k 0 0 .nil) (fun w _ ih k=>ih fun d e tl=>k (lor w.s0 d) (lor w.s1 e) (.cons w AC e tl)) ws (fun d _ f=>k d f)
lemma Hz (ws:W N) (k:ℕ->e0->ac) :
  Bb ws k=k (b8 ws) (g0 (fun _=>AC) ws):=by
 have go:∀ (l:W N) (k2:ℕ->ℕ->e0->ac),
   AE (motive:=fun _=>(ℕ->ℕ->e0->ac)->ac)
    (fun k=>k 0 0 .nil)
    (fun w _ ih k=>ih fun d e tl=>k (lor w.s0 d) (lor w.s1 e) (.cons w AC e tl))
    l k2=k2 (b8 l) (c7 l) (g0 (fun _=>AC) l):=by
  intro l;induction l with
  | nil=>intro _;rfl
  | cons w tl ih=>intro k2;rw[ih];rfl
 exact go ws (fun d _ f=>k d f)
def S0 (ws:W N) (k:ℕ->o3->ac):ac :=
 AE (motive:=fun _=>(ℕ->o3->ac)->ac)
  (fun k=>k 0 .nil)
  (fun w _ ih k=>ih fun d tl=>let ns:=lor w.s0 d;k ns (.cons w d tl))
  ws k
lemma R5 (ws:W N):∀ k,S0 ws k=k (b8 ws) (r8 ws):=by
 induction ws with
 | nil=>intro _;rfl
 | cons w tl ih=>intro k;change S0 tl _=_;rw[ih];rfl
def g1:W N->ℕ
 | []=>0
 | w::tl=>w.s1|||g1 tl
def e6:W N->ℕ
 | []=>0
 | w::tl=>(w.s1&&&g1 tl)|||e6 tl
lemma J2 (l1 l2:W N):g1 (l1++l2)=g1 l1|||g1 l2:=by
 induction l1 with
 | nil=>simp[g1]
 | cons w tl ih=>simp[g1,ih,bk]
lemma Q7 (l1 l2:W N):e6 (l1++l2)=(g1 l1&&&g1 l2)|||e6 l1|||e6 l2:=by
 induction l1 with
 | nil=>simp[g1,e6]
 | cons w tl ih =>
  simp only[ci,e6,g1,J2,ih];apply aw;intro r;simp only[au,ar]
  cases w.s1.testBit r<;>cases (g1 tl).testBit r<;>cases (g1 l2).testBit r<;>cases (e6 tl).testBit r<;>cases (e6 l2).testBit r<;>rfl
lemma Q3 (l:W N):g1 l.reverse=g1 l:=by
 induction l with
 | nil=>rfl
 | cons w tl ih=>rw[be,J2,ih];simp[g1,bl]
lemma Aw (l:W N):e6 l.reverse=e6 l:=by
 induction l with
 | nil=>rfl
 | cons w tl ih =>
  rw[be,Q7,Q3,ih];simp only[g1,e6,cs,Nat.and_zero];rw[bo,bl]
lemma Ax (ws:W N) (r:ℕ) :
  (g1 ws).testBit r=ws.any (fun w=>w.s1.testBit r):=by
 induction ws with
 | nil=>simp[g1]
 | cons w tl ih=>simp[g1,ih]
lemma I0 (ws:W N) (r:ℕ) :
  (e6 ws).testBit r=AC ->
   ∀ w1 ∈ ws,∀ w2 ∈ ws,w1.s1.testBit r=AB->w2.s1.testBit r=AB->w1=w2:=by
 induction ws with
 | nil=>intro _ _ h;cases h
 | cons w tl ih =>
  intro h w1 e w2 d h1 h2;simp only[e6,au,ar,Bool.or_eq_false_iff,Bool.and_eq_false_iff] at h;rcases aN.mp e with rfl | hw1'<;>rcases aN.mp d with rfl | hw2'
  . rfl
  . exfalso
    have hs:(g1 tl).testBit r=AB:=by
     rw[Ax,bz];exact ⟨w2,hw2',h2⟩
    rcases h.1 with ha | hb
    . rw[h1] at ha;cases ha
    . rw[hs] at hb;cases hb
  . exfalso
    have hs:(g1 tl).testBit r=AB:=by
     rw[Ax,bz];exact ⟨w1,hw1',h1⟩
    rcases h.1 with ha | hb
    . rw[h2] at ha;cases ha
    . rw[hs] at hb;cases hb
  . exact ih h.2 w1 hw1' w2 hw2' h1 h2
def u7 (ws:W N) (s d:ℕ) (k:ℕ->ℕ->ac):ac:=AE (motive:=fun _=>ℕ->ℕ->ac) (fun s d=>k s d) (fun w _ ih s d=>ih (lor s w.s1) (lor d (land s w.s1))) ws s d
lemma v7 (ws:W N):∀ s d k,
  u7 ws s d k=k (s|||g1 ws) (d|||(s&&&g1 ws)|||e6 ws):=by
 induction ws with
 | nil=>intro s d k;simp[u7,g1,e6]
 | cons w tl ih =>
  intro s d k;change u7 tl (lor s w.s1) (lor d (land s w.s1)) k=_;rw[ih];congr 1
  . simp only[g1,j2,bk]
  . simp only[g1,e6,j2,i8];apply aw;intro r;simp only[au,ar]
    cases s.testBit r<;>cases w.s1.testBit r<;>cases d.testBit r<;>cases (g1 tl).testBit r<;>cases (e6 tl).testBit r<;>rfl
def Ij (ws:e9) (s d:ℕ) (k:ℕ->ℕ->ac):ac:=e9.rec (motive:=fun _=>ℕ->ℕ->ac) (fun s d=>k s d) (fun w _ _ _ ih s d=>ih (lor s w.s1) (lor d (land s w.s1))) ws s d
lemma kJ (ws:e9):∀ s d k,Ij ws s d k=u7 (m2 ws) s d k:=by
 induction ws with
 | nil=>intro _ _ _;rfl
 | cons w _ _ tl ih=>intro s d k;exact ih _ _ k
def n0 (d:ℕ) (w:N):ac:=beq (land d w.s0) 0||beq (land d w.a0) 0
def y0 (d:ℕ) (w:N):ℕ:=if beq (land d w.s0) 0 then (if beq (land d w.a0) 0 then w.s1 else w.a0) else w.s0
def o2 (d:ℕ):W N->ℕ
 | []=>0
 | w::tl=>y0 d w|||o2 d tl
lemma Q0 (d:ℕ) (l1 l2:W N) :
  o2 d (l1++l2)=o2 d l1|||o2 d l2:=by
 induction l1 with
 | nil=>simp[o2]
 | cons w tl ih=>simp[o2,ih,bk]
lemma Ah (d:ℕ) (l:W N):o2 d l.reverse=o2 d l:=by
 induction l with
 | nil=>rfl
 | cons w tl ih=>rw[be,Q0,ih];simp[o2,bl]
lemma jP (d:ℕ) (ws:W N) (r:ℕ) :
  (o2 d ws).testBit r=ws.any (fun w=>(y0 d w).testBit r):=by
 induction ws with
 | nil=>simp[o2]
 | cons w tl ih=>simp[o2,ih]
def o6 (d:ℕ) (ws:W N) (e:ℕ) (k:ℕ->ac):ac:=AE (motive:=fun _=>ℕ->ac) k (fun w _ ih e=>AA (AA AC (ih (lor e w.s0)) (beq (land d w.a0) 0)) (AA (ih (lor e w.a0)) (ih (lor e w.s1)) (beq (land d w.a0) 0)) (beq (land d w.s0) 0)) ws e
lemma Q6 (d:ℕ) (ws:W N):∀ e k,
  o6 d ws e k=(ws.all (n0 d)&&k (e|||o2 d ws)):=by
 induction ws with
 | nil=>intro e k;simp[o6,o2]
 | cons w tl ih =>
  intro e k
  change AA (motive:=fun _=>ac)
   (AA AC (o6 d tl (lor e w.s0) k) (beq (land d w.a0) 0))
   (AA (o6 d tl (lor e w.a0) k) (o6 d tl (lor e w.s1) k) (beq (land d w.a0) 0))
   (beq (land d w.s0) 0)=_
  simp only[h8,ih,all_cons,n0,y0,o2,j2,bk]
  cases beq (land d w.s0) 0<;>cases beq (land d w.a0) 0<;>simp
def J8 (d:ℕ) (ws:e9) (e:ℕ) (k:ℕ->ac):ac:=e9.rec (motive:=fun _=>ℕ->ac) k (fun w _ _ _ ih e=>AA (AA AC (ih (lor e w.s0)) (beq (land d w.a0) 0)) (AA (ih (lor e w.a0)) (ih (lor e w.s1)) (beq (land d w.a0) 0)) (beq (land d w.s0) 0)) ws e
lemma kI (d:ℕ) (ws:e9):∀ e k,J8 d ws e k=o6 d (m2 ws) e k:=by
 induction ws with
 | nil=>intro _ _;rfl
 | cons w _ _ tl ih =>
  intro e k
  change AA (motive:=fun _=>ac)
   (AA AC (J8 d tl (lor e w.s0) k) (beq (land d w.a0) 0))
   (AA (J8 d tl (lor e w.a0) k) (J8 d tl (lor e w.s1) k) (beq (land d w.a0) 0))
   (beq (land d w.s0) 0)=_
  simp only[ih];rfl
def l9 (f:ℕ) (ws:W N):ac:=u7 ws 0 0 fun _ d=>let e:=xor f d;o6 e ws 0 fun g=>beq g f
lemma J1 (d:ℕ) (ws:W N) :
  l9 d ws=(ws.all (n0 (d^^^e6 ws))&&beq (o2 (d^^^e6 ws) ws) d):=by
 unfold l9;rw[v7,Q6];simp
def Am (k h g f:ℕ) (i j:W N) (e:e9):ac :=
 u7 i g 0 fun s1 d1 =>
 u7 j s1 d1 fun i7 d2 =>
 Ij e i7 d2 fun _ d3 =>
  let d:=xor k d3;
   let go (l:ℕ):ac :=
    o6 d i l fun c1 =>
    o6 d j c1 fun c2 =>
    J8 d e c2 fun c3=>beq c3 k
   AA
    (AA AC (go h) (beq (land d f) 0))
    (AA (go f) (go g) (beq (land d f) 0))
    (beq (land d h) 0)
def B1 (e d f g ks0 ka0:ℕ):ac:=let o0:=lor d f;AA (AA (let o1:=lor d g;AA (beq (lor o1 ka0) e) AB (beq (lor o1 ks0) e)) AB (beq (lor o0 ka0) e)) AB (beq (lor o0 ks0) e)
def e8 (e f d:W N):W N:=e.reverse++(f.reverse++d)
lemma P2 (g:ℕ) (nw:N) (e f:W N) (d:e9) :
  Am g nw.s0 nw.s1 nw.a0 e f d =
   l9 g (nw::e8 e f (m2 d)):=by
 unfold Am;rw[v7,v7,kJ,v7,J1]
 have i :
   ((((0|||(nw.s1&&&g1 e)|||e6 e) |||
    ((nw.s1|||g1 e)&&&g1 f)|||e6 f) |||
    (((nw.s1|||g1 e)|||g1 f)&&&g1 (m2 d))|||e6 (m2 d))) =
   e6 (nw::e8 e f (m2 d)):=by
  simp only[e8,e6,Q7,J2,Aw,Q3];apply aw;intro r;simp only[au,ar,cp]
  cases nw.s1.testBit r<;>cases (g1 e).testBit r<;>cases (e6 e).testBit r <;>
  cases (g1 f).testBit r<;>cases (e6 f).testBit r <;>
  cases (g1 (m2 d)).testBit r<;>cases (e6 (m2 d)).testBit r<;>rfl
 rw[show xor g _=g^^^e6 (nw::e8 e f (m2 d)) from congrArg (g^^^·) i]
 set h:=g^^^e6 (nw::e8 e f (m2 d))
 simp only[h8,kI,Q6,e8,all_cons,all_append,all_reverse,
  n0,y0,o2,Q0,Ah,bk,BC]
 cases beq (land h nw.s0) 0<;>cases beq (land h nw.a0) 0 <;>
 simp
def Ba (ws:e0) (s d:ℕ) (k:ℕ->ℕ->ac):ac:=e0.rec (motive:=fun _=>ℕ->ℕ->ac) (fun s d=>k s d) (fun w _ _ _ ih s d=>ih (lor s w.s1) (lor d (land s w.s1))) ws s d
lemma Hv (ws:e0):∀ s d k,Ba ws s d k=u7 (l7 ws) s d k:=by
 induction ws with
 | nil=>intro _ _ _;rfl
 | cons w _ _ tl ih=>intro s d k;exact ih _ _ k
def A4 (d:ℕ) (ws:e0) (e:ℕ) (k:ℕ->ac):ac:=e0.rec (motive:=fun _=>ℕ->ac) k (fun w _ _ _ ih e=>AA (AA AC (ih (lor e w.s0)) (beq (land d w.a0) 0)) (AA (ih (lor e w.a0)) (ih (lor e w.s1)) (beq (land d w.a0) 0)) (beq (land d w.s0) 0)) ws e
lemma Hu (d:ℕ) (ws:e0):∀ e k,A4 d ws e k=o6 d (l7 ws) e k:=by
 induction ws with
 | nil=>intro _ _;rfl
 | cons w _ _ tl ih =>
  intro e k
  change AA (motive:=fun _=>ac)
   (AA AC (A4 d tl (lor e w.s0) k) (beq (land d w.a0) 0))
   (AA (A4 d tl (lor e w.a0) k) (A4 d tl (lor e w.s1) k) (beq (land d w.a0) 0))
   (beq (land d w.s0) 0)=_
  simp only[ih];rfl
def O8 (j m k l:ℕ) (e:N) (h i:W N) (f:e0):ac :=
 u7 h (lor k e.s1) (land k e.s1) fun s1 d1 =>
 u7 i s1 d1 fun i7 d2 =>
 Ba f i7 d2 fun _ d3 =>
 let d:=xor j d3;
  let go (g:ℕ):ac :=
   AA
    (AA AC
     (o6 d h (lor g e.s0) fun c1 =>
      o6 d i c1 fun c2 =>
      A4 d f c2 fun c3=>beq c3 j)
     (beq (land d e.a0) 0))
    (AA
     (o6 d h (lor g e.a0) fun c1 =>
      o6 d i c1 fun c2 =>
      A4 d f c2 fun c3=>beq c3 j)
     (o6 d h (lor g e.s1) fun c1 =>
      o6 d i c1 fun c2 =>
      A4 d f c2 fun c3=>beq c3 j)
     (beq (land d e.a0) 0))
    (beq (land d e.s0) 0)
  AA
   (AA AC (go m) (beq (land d l) 0))
   (AA (go l) (go k) (beq (land d l) 0))
   (beq (land d m) 0)
lemma z6 (i:ℕ) (nw d:N) (f g:W N) (e:e0) :
  O8 i nw.s0 nw.s1 nw.a0 d f g e =
   l9 i (nw::d::e8 f g (l7 e)):=by
 unfold O8;rw[v7,v7,Hv,v7,J1]
 have j :
   ((((land nw.s1 d.s1|||(lor nw.s1 d.s1&&&g1 f)|||e6 f) |||
    ((lor nw.s1 d.s1|||g1 f)&&&g1 g)|||e6 g) |||
    (((lor nw.s1 d.s1|||g1 f)|||g1 g)&&&g1 (l7 e))|||e6 (l7 e))) =
   e6 (nw::d::e8 f g (l7 e)):=by
  simp only[e8,e6,g1,Q7,J2,Aw,Q3,i8,j2];apply aw;intro r;simp only[au,ar]
  cases nw.s1.testBit r<;>cases d.s1.testBit r<;>cases (g1 f).testBit r <;>
  cases (e6 f).testBit r<;>cases (g1 g).testBit r<;>cases (e6 g).testBit r <;>
  cases (g1 (l7 e)).testBit r<;>cases (e6 (l7 e)).testBit r<;>rfl
 rw[show xor i _=i^^^e6 (nw::d::e8 f g (l7 e)) from congrArg (i^^^·) j]
 set h:=i^^^e6 (nw::d::e8 f g (l7 e))
 simp only[h8,Hu,Q6,e8,all_cons,all_append,all_reverse,
  n0,y0,o2,Q0,Ah,j2,bk,BC]
 cases beq (land h nw.s0) 0<;>cases beq (land h nw.a0) 0 <;>
 cases beq (land h d.s0) 0<;>cases beq (land h d.a0) 0 <;>
 simp
def O7 (k h g f:ℕ) (i j:W N) (e:e0):ac :=
 u7 i g 0 fun s1 d1 =>
 u7 j s1 d1 fun i7 d2 =>
 Ba e i7 d2 fun _ d3 =>
 let d:=xor k d3;
  let go (l:ℕ):ac :=
   o6 d i l fun c1 =>
   o6 d j c1 fun c2 =>
   A4 d e c2 fun c3=>beq c3 k
  AA
   (AA AC (go h) (beq (land d f) 0))
   (AA (go f) (go g) (beq (land d f) 0))
   (beq (land d h) 0)
lemma O5 (g:ℕ) (nw:N) (e f:W N) (d:e0) :
  O7 g nw.s0 nw.s1 nw.a0 e f d =
   l9 g (nw::e8 e f (l7 d)):=by
 unfold O7;rw[v7,v7,Hv,v7,J1]
 have i :
   ((((0|||(nw.s1&&&g1 e)|||e6 e) |||
    ((nw.s1|||g1 e)&&&g1 f)|||e6 f) |||
    (((nw.s1|||g1 e)|||g1 f)&&&g1 (l7 d))|||e6 (l7 d))) =
   e6 (nw::e8 e f (l7 d)):=by
  simp only[e8,e6,Q7,J2,Aw,Q3];apply aw;intro r;simp only[au,ar,cp]
  cases nw.s1.testBit r<;>cases (g1 e).testBit r<;>cases (e6 e).testBit r <;>
  cases (g1 f).testBit r<;>cases (e6 f).testBit r <;>
  cases (g1 (l7 d)).testBit r<;>cases (e6 (l7 d)).testBit r<;>rfl
 rw[show xor g _=g^^^e6 (nw::e8 e f (l7 d)) from congrArg (g^^^·) i]
 set h:=g^^^e6 (nw::e8 e f (l7 d))
 simp only[h8,Hu,Q6,e8,all_cons,all_append,all_reverse,
  n0,y0,o2,Q0,Ah,bk,BC]
 cases beq (land h nw.s0) 0<;>cases beq (land h nw.a0) 0<;>simp
def Bh (d:ℕ) (ws:W N)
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
lemma Ia (d:ℕ) (ws:W N) (k0:ac) (k1:ℕ->ac) (k2:ℕ->ℕ->ac) (k3:ac) :
  Bh d ws k0 k1 k2 k3 =
   match ws.filter (fun w=>!n0 d w) with
   | []=>k0
   | [u1]=>k1 u1.tt
   | [u1,u2]=>k2 u1.tt u2.tt
   | _::_::_::_=>k3:=by
 have go:∀ (l:W N) (f:W N) (v1 v2:ℕ),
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
       . have:=ih [u1,w] (succ u1.tt) (succ w.tt) (inr (inr ⟨u1,w,rfl,rfl,rfl⟩));simpa only[ci,cq,Nat.beq,h8,↓reduceIte] using this
       . simp only[ci,Nat.beq,h8];rfl
     . simp only[ao,ai,ae,↓reduceIte];exact ih f v1 v2 e
   . simp only[an,ai,ae,↓reduceIte];exact ih f v1 v2 e
 unfold Bh;exact go ws [] 0 0 (inl ⟨rfl,rfl,rfl⟩)
def C9 (z:ℕ) (ws:W N):ac:=AE (motive:=fun _=>ac) AC (fun x _ ih=>AA ih AB (beq z x.tt)) ws
lemma mK (z:ℕ) (ws:W N):C9 z ws=(ws.map N.tt).contains z:=by
 induction ws with
 | nil=>rfl
 | cons x xs ih =>
  change AA (motive:=fun _=>ac) (C9 z xs) AB (beq z x.tt)=_;rw[h8,ih,bL,List.contains_cons];have hq:beq z x.tt=(z==x.tt):=rfl;rw[hq];cases z==x.tt<;>simp
def u8 (d z:ℕ) (ws:W N):ac:=AA (AA (AA AB AC (C9 z ws)) AC (beq z d)) AC (beq z 0)
def n6 (z:ℕ) (ws:W N):ac:=AA (AA AB AC (C9 z ws)) AC (beq z 0)
def n7 (d z:ℕ) (ws:W N):ac:=AA (AA AB AC (C9 z ws)) AC (beq z d)
lemma Hx {d z:ℕ} {ws:W N} (h0:z≠0) (h1:z≠d) (hm:z ∉ ws.map N.tt) :
  u8 d z ws=AB:=by
 unfold u8;simp only[h8,mK]
 have b0:beq z 0=AC:=by
  cases h:beq z 0
  . rfl
  . exact absurd (beq_eq.mp h) h0
 have b1:beq z d=AC:=by
  cases h:beq z d
  . rfl
  . exact absurd (beq_eq.mp h) h1
 have bm:(ws.map N.tt).contains z=AC:=by
  cases h:(ws.map N.tt).contains z
  . rfl
  . exact absurd (bu.mp h) hm
 simp only[b0,b1,bm,ae,↓reduceIte]
lemma iA {d z:ℕ} {ws:W N} (h:u8 d z ws=AB) :
  n6 z ws=AB:=by
 unfold u8 at h;unfold n6;simp only[h8] at h ⊢
 cases h0:beq z 0<;>cases h1:beq z d<;>cases hm:C9 z ws<;>simp_all
lemma iM {d z:ℕ} {ws:W N} (h:u8 d z ws=AB) :
  n7 d z ws=AB:=by
 unfold u8 at h;unfold n7;simp only[h8] at h ⊢
 cases h0:beq z 0<;>cases h1:beq z d<;>cases hm:C9 z ws<;>simp_all
def j1 (xs d:W N) (k:W N->ac):ac:=AE (motive:=fun _=>W N->ac) (fun d=>k d) (fun x _ ih d=>ih (x::d)) xs d
lemma l4 (xs:W N):∀ d k,j1 xs d k=k (xs.reverse++d):=by
 induction xs with
 | nil=>intro _ _;rfl
 | cons x xs ih=>intro d k;change j1 xs (x::d) k=_;rw[ih];simp
def v9 (d:ℕ) (ws:W N):ac:=AE (motive:=fun _=>ac) AC (fun a t _=>AE (motive:=fun _=>ac) (beq a.tt d) (fun _ _ _=>AC) t) ws
lemma Ig (d:ℕ) (ws:W N):v9 d ws=(ws.map N.tt==[d]):=by
 cases ws with
 | nil=>rfl
 | cons a t =>
  cases t with
  | nil=>simp[v9];rfl
  | cons _ _=>simp[v9]
def w4 (nb:ac) (d e:ℕ) (ws:W N):ac:=AE (motive:=fun _=>ac) AC (fun a t _=>AE (motive:=fun _=>ac) (AA (AA AC (beq a.tt e) nb) AB (beq a.tt d)) (fun b t2 _=>AE (motive:=fun _=>ac) (AA (beq (lor a.tt b.tt) d) AB (beq (land a.tt b.tt) d)) (fun _ _ _=>AC) t2) t) ws
def z3 (nb:ac) (f d e:ℕ) (ws:W N):ac:=AE (motive:=fun _=>ac) AC (fun a t _=>AE (motive:=fun _=>ac) (AA (AA AC (beq a.tt e) nb) AB (beq a.tt d)) (fun b t2 _=>AE (motive:=fun _=>ac) (let ab:=land a.tt b.tt;let aob:=lor a.tt b.tt;AA (AA (AA (AA (AA AC (AA (AA (let na:=xor f a.tt;let nbw:=xor f b.tt;AA (AA (AA (beq (lor a.tt nbw) d) AB (beq (land a.tt nbw) d)) AB (beq (lor na b.tt) d)) AB (beq (land na b.tt) d)) AB (beq aob e)) AB (beq ab e)) nb) AB (beq aob d)) AB (beq ab d)) AB (beq b.tt d)) AB (beq a.tt d)) (fun c t3 _=>AE (motive:=fun _=>ac) (let ab:=land a.tt b.tt;let aob:=lor a.tt b.tt;AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (beq (land (lor b.tt c.tt) a.tt) d) AB (beq (lor (land b.tt c.tt) a.tt) d)) AB (beq (land (lor a.tt c.tt) b.tt) d)) AB (beq (lor (land a.tt c.tt) b.tt) d)) AB (beq (land aob c.tt) d)) AB (beq (lor ab c.tt) d)) AB (beq (lor aob c.tt) d)) AB (beq (land ab c.tt) d)) AB (beq c.tt d)) AB (beq b.tt d)) AB (beq a.tt d)) (fun _ _ _=>AC) t3) t2) t) ws
def i3 (ws:W N):ℕ:=AE (motive:=fun _=>ℕ) 0 (fun _ _ ih=>succ ih) ws
lemma x6 (ws:W N):i3 ws=ws.length:=by
 induction ws with
 | nil=>rfl
 | cons _ _ ih=>change i3 _+1=_+1;rw[ih]
def j6 (d tt g h f e i:ℕ) (a b:N) (k:N->ac):ac:=AD (motive:=fun _=>ac) AC (fun tt _=>AD (motive:=fun _=>ac) AC (fun g _=>AD (motive:=fun _=>ac) AC (fun h _=>AD (motive:=fun _=>ac) AC (fun f _=>AD (motive:=fun _=>ac) AC (fun e _=>AD (motive:=fun _=>ac) AC (fun i _=>AD (motive:=fun _=>ac) AC (fun x _=>AD (motive:=fun _=>ac) AC (fun y _=>AD (motive:=fun _=>ac) AC (fun zc _=>AD (motive:=fun _=>ac) AC (fun znc _=>k ⟨tt,g,h,f,e,i,x,y,zc,znc⟩) (add (xor d zc) 1)) (add (lor x y) 1)) (add (land a.b b.b) 1)) (add (lor a.a b.a) 1)) (add i 1)) (add e 1)) (add f 1)) (add h 1)) (add g 1)) (add tt 1)
def j7 (d tt g h f e i:ℕ) (a b:N) (k:N->ac):ac:=AD (motive:=fun _=>ac) AC (fun tt _=>AD (motive:=fun _=>ac) AC (fun g _=>AD (motive:=fun _=>ac) AC (fun h _=>AD (motive:=fun _=>ac) AC (fun f _=>AD (motive:=fun _=>ac) AC (fun e _=>AD (motive:=fun _=>ac) AC (fun i _=>AD (motive:=fun _=>ac) AC (fun x _=>AD (motive:=fun _=>ac) AC (fun y _=>AD (motive:=fun _=>ac) AC (fun zc _=>AD (motive:=fun _=>ac) AC (fun znc _=>k ⟨tt,g,h,f,e,i,x,y,zc,znc⟩) (add (xor d zc) 1)) (add (lor x y) 1)) (add (lor a.b b.b) 1)) (add (land a.a b.a) 1)) (add i 1)) (add e 1)) (add f 1)) (add h 1)) (add g 1)) (add tt 1)
def Bi (k i d ls pz:ℕ) (e:ac) (g:ℕ->ℕ->W N->ac) (ws:W N)
  (a:N) (l j:W N):ac :=
 let tt:=xor k a.tt;
 AA AC
  (let f:=sub pz a.c;
   AA AC
    (AA AC
     (let baseZ0:=lor (lor (b8 l) (b8 j)) a.a0;
      AD (motive:=fun _=>ac) AC (fun tt _ =>
      AD (motive:=fun _=>ac) AC (fun m _ =>
      AD (motive:=fun _=>ac) AC (fun n _ =>
       j1 l j fun r =>
        let nw:N:=⟨tt,m,n,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩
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
  (B0 ls a.tt tt)
def C7 (k j h e ls pz:ℕ) (d:ac) (g:ℕ->ℕ->W N->ac) (ws:W N):W N->W N->ac:=fun l f=>AE (motive:=fun _=>W N->ac) (fun _=>AC) (fun a i ih f=>AA (ih (a::f)) AB (AA AC (Bi k j h ls pz d g ws a f i) (beq (lor e a.s1) j))) l f
def I5 (t e d pz:ℕ) (n:ℕ->ℕ->W N->ac) (ws:W N) (a b:N) (q k:ℕ) (p s:W N) (l:o3) (tt:ℕ):ac:=let i:=land a.lo b.lo;let j:=land a.hi b.hi;let g:=xor i j;let h:=land i g;AA AC (let f:=sub pz (lor (land a.a b.nc) (land b.a a.nc));AA AC (AA AC (let o:=xor g h;j6 d tt i j h g o a b fun nw=>j1 s (F2 l) fun m=>j1 p m fun r=>AD (motive:=fun _=>ac) AC (fun f _=>n nw.tt f (nw::r)) (add f 1)) (n6 tt ws)) (beq (land f e) e)) (beq (lor (lor q k) h) t)
def I8 (o u e d pz:ℕ) (n:ℕ->ℕ->W N->ac) (ws:W N) (a b:N) (s k:ℕ) (q t:W N) (l:o3) (tt:ℕ):ac:=let i:=lor a.lo b.lo;let j:=lor a.hi b.hi;let g:=xor i j;let h:=land i g;AA AC (let f:=sub pz (lor (land a.b b.nc) (land b.b a.nc));AA AC (AA AC (let p:=xor g h;j7 d tt i j h g p a b fun nw=>j1 t (F2 l) fun m=>j1 q m fun r=>AD (motive:=fun _=>ac) AC (fun f _=>n nw.tt f (nw::r)) (add f 1)) (n7 o tt ws)) (beq (land f e) e)) (beq (lor (lor s k) h) u)
def I9 (o n g d ls pz:ℕ) (j:ℕ->ℕ->W N->ac) (ws:W N)
  (p:o3) (f:W N) (e:ℕ):ac :=
 o3.rec (motive:=fun _=>W N->ℕ->ac) (fun _ _=>AC)
  (fun a _ m ih f e =>
   AA (ih (a::f) (lor e a.s0)) AB (o3.rec (motive:=fun _=>W N->ℕ->ac) (fun _ _=>AC)
     (fun b h i ih2 l k =>
      AA (AA (ih2 (b::l) (lor k b.s0)) AB (let tt:=lor a.tt b.tt;AA AC (I8 o n g d pz j ws a b k h f l i tt) (i9 ls a.tt b.tt tt))) AB (let tt:=land a.tt b.tt;AA AC (I5 n g d pz j ws a b k h f l i tt) (i9 ls a.tt b.tt tt)))
     m [] e))
  p f e
def F0 (z1 w d e j sz _pz:ℕ) (h:ℕ->ℕ->W N->ac) (ws:W N)
  (u:ac) (a b:N) (z2 y:ℕ) (z z0:W N) (t:o3) (tt i o v:ℕ):ac :=
 let l:=xor o v;
 let n:=land o l;
 let f:=lor (lor z2 y) n;
  let s (k:N->W N->ac):ac :=
   AA AC
    (let x:=xor l n;
     AA
      (j6 e tt o v n l x a b fun nw =>
       j1 z0 (F2 t) fun m=>j1 z m fun r=>k nw r)
      (j7 e tt o v n l x a b fun nw =>
       j1 z0 (F2 t) fun m=>j1 z m fun r=>k nw r)
      u)
    (AA (n6 tt ws) (n7 z1 tt ws) u)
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
def Q8 (m s d e f sz ls pz:ℕ) (l:ℕ->ℕ->W N->ac) (ws:W N) (t:o3) (i:W N) (g:ℕ):ac:=o3.rec (motive:=fun _=>W N->ℕ->ac) (fun _ _=>AC) (fun a _ r ih i g=>AA (ih (a::i) (lor g a.s0)) AB (o3.rec (motive:=fun _=>W N->ℕ->ac) (fun _ _=>AC) (fun b j k ih2 q p=>AA (AA (ih2 (b::q) (lor p b.s0)) AB (let tt:=lor a.tt b.tt;AA AC (let h:=sub pz (lor (land a.b b.nc) (land b.b a.nc));AA AC (let n:=lor a.lo b.lo;let o:=lor a.hi b.hi;F0 m s d e f sz pz l ws AB a b p j i q k tt h n o) (beq (land h d) d)) (i9 ls a.tt b.tt tt))) AB (let tt:=land a.tt b.tt;AA AC (let h:=sub pz (lor (land a.a b.nc) (land b.a a.nc));AA AC (let n:=land a.lo b.lo;let o:=land a.hi b.hi;F0 m s d e f sz pz l ws AC a b p j i q k tt h n o) (beq (land h d) d)) (i9 ls a.tt b.tt tt))) r [] g)) t i g
def A6 (ls:ℕ)
  (n o:N->N->ℕ->ℕ->ℕ->ℕ->W N->W N->e9->ℕ->ac)
  (l2:e9):ac :=
 let q (a:N) (f:W N) (p:e9) (d e:ℕ):ac :=
  e9.rec (motive:=fun _=>W N->ℕ->ℕ->ac) (fun _ _ _=>AC)
   (fun b g h i ih l j k =>
    AA (AA (ih (b::l) (lor j b.s1) (lor k b.s0)) AB (o a b j g k h f l i (lor a.tt b.tt))) AB (n a b j g k h f l i (land a.tt b.tt)))
   p [] d e
 let u (a:N) (f:W N) (p:e9) (d e:ℕ):ac :=
  e9.rec (motive:=fun _=>W N->ℕ->ℕ->ac) (fun _ _ _=>AC)
   (fun b g h i ih l j k =>
    AA (ih (b::l) (lor j b.s1) (lor k b.s0)) AB (AA
      (let tt:=lor a.tt b.tt;
       AA (o a b j g k h f l i tt) AC (ble tt ls))
      (AA (o a b j g k h f l i (lor a.tt b.tt)) AB (n a b j g k h f l i (land a.tt b.tt)))
      (beq b.tt ls)))
   p [] d e
 let v (a:N) (f:W N) (p:e9) (d e:ℕ):ac :=
  e9.rec (motive:=fun _=>W N->ℕ->ℕ->ac) (fun _ _ _=>AC)
   (fun b g h i ih l j k =>
    AA (AA (ih (b::l) (lor j b.s1) (lor k b.s0)) AB (o a b j g k h f l i (lor a.tt b.tt))) AB (AA
      (AA
       (let tt:=land a.tt b.tt;
        AA (n a b j g k h f l i tt) AC (ble tt ls))
       AC (ble b.tt ls))
      (n a b j g k h f l i (land a.tt b.tt))
      (beq b.tt ls)))
   p [] d e
 let s (a:N) (f:W N) (p:e9) (d e:ℕ):ac :=
  e9.rec (motive:=fun _=>W N->ℕ->ℕ->ac) (fun _ _ _=>AC)
   (fun b g h i ih l j k =>
    AA (ih (b::l) (lor j b.s1) (lor k b.s0)) AB (let tt:=lor a.tt b.tt;
      AA (o a b j g k h f l i tt) AC (ble tt ls)))
   p [] d e
 let t (a:N) (f:W N) (p:e9) (d e:ℕ):ac :=
  e9.rec (motive:=fun _=>W N->ℕ->ℕ->ac) (fun _ _ _=>AC)
   (fun b g h i ih l j k =>
    AA (AA (ih (b::l) (lor j b.s1) (lor k b.s0)) AB (o a b j g k h f l i (lor a.tt b.tt))) AB (AA
      (let tt:=land a.tt b.tt;
       AA (n a b j g k h f l i tt) AC (ble tt ls))
      AC (ble b.tt ls)))
   p [] d e
 AA
  (e9.rec (motive:=fun _=>ac) AC
   (fun a _ _ m _ =>
    AA
     (e9.rec (motive:=fun _=>W N->ℕ->ℕ->ac) (fun _ _ _=>AC)
      (fun a _ _ m ih f d e =>
       AA (ih (a::f) (lor d a.s1) (lor e a.s0)) AB (AA
         (AA
          (v a f m d e) (u a f m d e) (ble a.tt ls))
         (q a f m d e)
         (beq a.tt ls)))
      l2 [] 0 0)
     (AA (e9.rec (motive:=fun _=>W N->ℕ->ℕ->ac) (fun _ _ _=>AC)
       (fun a2 _ _ r ih f d e =>
        AA (ih (a2::f) (lor d a2.s1) (lor e a2.s0)) AB (AA
          (t a2 f r d e) (s a2 f r d e) (ble a2.tt ls)))
       m [a] a.s1 a.s0) AB (q a [] m 0 0))
     (beq a.tt ls))
   l2)
  (e9.rec (motive:=fun _=>W N->ℕ->ℕ->ac) (fun _ _ _=>AC)
   (fun a _ _ m ih f d e =>
    AA (ih (a::f) (lor d a.s1) (lor e a.s0)) AB (q a f m d e))
   l2 [] 0 0)
  (beq ls 0)
def x4 (ls:ℕ)
  (k l:N->ac->N->ac->ℕ->ℕ->W N->W N->e0->ℕ->ac)
  (l1:e0):ac :=
 let n (a:N) (ka:ac) (e:W N) (m:e0) (d:ℕ):ac :=
  e0.rec (motive:=fun _=>W N->ℕ->ac) (fun _ _=>AC)
   (fun b kb f g ih i h =>
    AA (AA (ih (b::i) (lor h b.s1)) AB (l a ka b kb h f e i g (lor a.tt b.tt))) AB (k a ka b kb h f e i g (land a.tt b.tt)))
   m [] d
 let r (a:N) (ka:ac) (e:W N) (m:e0) (d:ℕ):ac :=
  e0.rec (motive:=fun _=>W N->ℕ->ac) (fun _ _=>AC)
   (fun b kb f g ih i h =>
    AA (ih (b::i) (lor h b.s1)) AB (AA
      (let tt:=lor a.tt b.tt;
       AA (l a ka b kb h f e i g tt) AC (ble tt ls))
      (AA (l a ka b kb h f e i g (lor a.tt b.tt)) AB (k a ka b kb h f e i g (land a.tt b.tt)))
      (beq b.tt ls)))
   m [] d
 let s (a:N) (ka:ac) (e:W N) (m:e0) (d:ℕ):ac :=
  e0.rec (motive:=fun _=>W N->ℕ->ac) (fun _ _=>AC)
   (fun b kb f g ih i h =>
    AA (AA (ih (b::i) (lor h b.s1)) AB (l a ka b kb h f e i g (lor a.tt b.tt))) AB (AA
      (AA
       (let tt:=land a.tt b.tt;
        AA (k a ka b kb h f e i g tt) AC (ble tt ls))
       AC (ble b.tt ls))
      (k a ka b kb h f e i g (land a.tt b.tt))
      (beq b.tt ls)))
   m [] d
 let p (a:N) (ka:ac) (e:W N) (m:e0) (d:ℕ):ac :=
  e0.rec (motive:=fun _=>W N->ℕ->ac) (fun _ _=>AC)
   (fun b kb f g ih i h =>
    AA (ih (b::i) (lor h b.s1)) AB (let tt:=lor a.tt b.tt;
      AA (l a ka b kb h f e i g tt) AC (ble tt ls)))
   m [] d
 let q (a:N) (ka:ac) (e:W N) (m:e0) (d:ℕ):ac :=
  e0.rec (motive:=fun _=>W N->ℕ->ac) (fun _ _=>AC)
   (fun b kb f g ih i h =>
    AA (AA (ih (b::i) (lor h b.s1)) AB (l a ka b kb h f e i g (lor a.tt b.tt))) AB (AA
      (let tt:=land a.tt b.tt;
       AA (k a ka b kb h f e i g tt) AC (ble tt ls))
      AC (ble b.tt ls)))
   m [] d
 AA
  (e0.rec (motive:=fun _=>ac) AC
   (fun a ka _ j _ =>
    AA
     (e0.rec (motive:=fun _=>W N->ℕ->ac) (fun _ _=>AC)
      (fun a ka _ j ih e d =>
       AA (ih (a::e) (lor d a.s1)) AB (AA
         (AA
          (s a ka e j d) (r a ka e j d) (ble a.tt ls))
         (n a ka e j d)
         (beq a.tt ls)))
      l1 [] 0)
     (AA (e0.rec (motive:=fun _=>W N->ℕ->ac) (fun _ _=>AC)
       (fun a2 ka2 _ o ih e d =>
        AA (ih (a2::e) (lor d a2.s1)) AB (AA
          (q a2 ka2 e o d) (p a2 ka2 e o d) (ble a2.tt ls)))
       j [a] a.s1) AB (n a ka [] j 0))
     (beq a.tt ls))
   l1)
  (e0.rec (motive:=fun _=>W N->ℕ->ac) (fun _ _=>AC)
   (fun a ka _ j ih e d =>
    AA (ih (a::e) (lor d a.s1)) AB (n a ka e j d))
   l1 [] 0)
  (beq ls 0)
def J4 (d:ℕ) (k:ℕ->ℕ->W N->ac) (ws:W N) (a b:N) (n o:W N) (j:e0) (tt g:ℕ):ac:=AA AC (let f:=land a.lo b.lo;let i:=land a.hi b.hi;let e:=xor f i;let h:=land f e;let l:=xor e h;j6 d tt f i h e l a b fun nw=>j1 o (l7 j) fun m=>j1 n m fun r=>AD (motive:=fun _=>ac) AC (fun g _=>k nw.tt g (nw::r)) (add g 1)) (n6 tt ws)
def J7 (l d:ℕ) (k:ℕ->ℕ->W N->ac) (ws:W N) (a b:N) (o p:W N) (j:e0) (tt g:ℕ):ac:=AA AC (let f:=lor a.lo b.lo;let i:=lor a.hi b.hi;let e:=xor f i;let h:=land f e;let n:=xor e h;j7 d tt f i h e n a b fun nw=>j1 p (l7 j) fun m=>j1 o m fun r=>AD (motive:=fun _=>ac) AC (fun g _=>k nw.tt g (nw::r)) (add g 1)) (n7 l tt ws)
def C5 (s f e:ℕ) (p:ℕ->ℕ->W N->ac) (ws:W N) (a b d:N) (j:ℕ) (o q:W N) (k:e0) (tt u n t g:ℕ):ac:=let i:=sub u d.c;AA AC (let h:=land n g;let l:=xor g h;AA AC (AA AC (AA AC (j6 e tt n t h g l a b fun nw=>j1 q (l7 k) fun m=>j1 o m fun r=>AD (motive:=fun _=>ac) AC (fun i _=>p nw.tt i (nw::d::r)) (add i 1)) (n6 tt ws)) (O8 s h g l d o q k)) (B1 s j h l d.s0 d.a0)) (beq (land i f) f)
def C6 (t s f e:ℕ) (p:ℕ->ℕ->W N->ac) (ws:W N) (a b d:N) (j:ℕ) (o q:W N) (k:e0) (tt v n u g:ℕ):ac:=let i:=sub v d.c;AA AC (let h:=land n g;let l:=xor g h;AA AC (AA AC (AA AC (j7 e tt n u h g l a b fun nw=>j1 q (l7 k) fun m=>j1 o m fun r=>AD (motive:=fun _=>ac) AC (fun i _=>p nw.tt i (nw::d::r)) (add i 1)) (n7 t tt ws)) (O8 s h g l d o q k)) (B1 s j h l d.s0 d.a0)) (beq (land i f) f)
def Av (l f e:ℕ) (k:ℕ->ℕ->W N->ac) (ws:W N) (a b:N) (q s:W N) (j:e0) (tt p i n g:ℕ):ac:=let d:=sub (sub p a.c) b.c;AA AC (let h:=land i g;AA AC (AA AC (let o:=xor g h;j6 e tt i n h g o a b fun nw=>j1 s (l7 j) fun m=>j1 q m fun r=>AD (motive:=fun _=>ac) AC (fun d _=>k nw.tt d (nw::a::b::r)) (add d 1)) (n6 tt ws)) (beq (lor l h) l)) (beq (land d f) f)
def Ay (n l f e:ℕ) (k:ℕ->ℕ->W N->ac) (ws:W N) (a b:N) (s t:W N) (j:e0) (tt q i o g:ℕ):ac:=let d:=sub (sub q a.c) b.c;AA AC (let h:=land i g;AA AC (AA AC (let p:=xor g h;j7 e tt i o h g p a b fun nw=>j1 t (l7 j) fun m=>j1 s m fun r=>AD (motive:=fun _=>ac) AC (fun d _=>k nw.tt d (nw::a::b::r)) (add d 1)) (n7 n tt ws)) (beq (lor l h) l)) (beq (land d f) f)
def E1 (m e d pz:ℕ) (i:ℕ->ℕ->W N->ac) (ws:W N) (a b:N) (k f:ℕ) (j l:W N) (h:e0) (tt:ℕ):ac:=AA AC (let g:=sub pz (lor (land a.a b.nc) (land b.a a.nc));AA AC (J4 d i ws a b j l h tt g) (beq (land g e) e)) (beq (lor (lor k f) (xor (land a.lo b.lo) (land a.hi b.hi))) m)
def E4 (j n e d pz:ℕ) (i:ℕ->ℕ->W N->ac) (ws:W N) (a b:N) (l f:ℕ) (k m:W N) (h:e0) (tt:ℕ):ac:=AA AC (let g:=sub pz (lor (land a.b b.nc) (land b.b a.nc));AA AC (J7 j d i ws a b k m h tt g) (beq (land g e) e)) (beq (lor (lor l f) (xor (lor a.lo b.lo) (lor a.hi b.hi))) n)
def P7 (l e d pz:ℕ) (j:ℕ->ℕ->W N->ac) (ws:W N) (a b g:N) (s p:ℕ) (q r:W N) (i:e0) (tt:ℕ):ac:=let k:=sub pz (lor (land a.a b.nc) (land b.a a.nc));AA AC (let n:=land a.lo b.lo;let o:=land a.hi b.hi;let m:=xor n o;let f:=lor s p;let h:=lor f m;AA (AA AC (C5 l e d j ws a b g f q r i tt k n o m) (beq (lor h g.s1) l)) AB (AA AC (J4 d j ws a b q r i tt k) (beq h l))) (beq (land k e) e)
def P8 (k m e d pz:ℕ) (j:ℕ->ℕ->W N->ac) (ws:W N) (a b g:N) (t q:ℕ) (r s:W N) (i:e0) (tt:ℕ):ac:=let l:=sub pz (lor (land a.b b.nc) (land b.b a.nc));AA AC (let o:=lor a.lo b.lo;let p:=lor a.hi b.hi;let n:=xor o p;let f:=lor t q;let h:=lor f n;AA (AA AC (C6 k m e d j ws a b g f r s i tt l o p n) (beq (lor h g.s1) m)) AB (AA AC (J7 k d j ws a b r s i tt l) (beq h m))) (beq (land l e) e)
def o9 (j e d pz:ℕ) (k:ac) (i:ℕ->ℕ->W N->ac) (ws:W N) (a:N) (ka:ac) (b:N) (kb:ac) (s r:ℕ) (p q:W N) (h:e0) (tt:ℕ):ac:=let l:=sub pz (lor (land a.a b.nc) (land b.a a.nc));AA AC (let n:=land a.lo b.lo;let o:=land a.hi b.hi;let m:=xor n o;let f:=lor s r;let g:=lor f m;AA (AA (AA (AA AC (Av j e d i ws a b p q h tt l n o m) k) AB (AA AC (AA AC (C5 j e d i ws a b b f p q h tt l n o m) (beq (lor g b.s1) j)) kb)) AB (AA AC (AA AC (C5 j e d i ws a b a f p q h tt l n o m) (beq (lor g a.s1) j)) ka)) AB (AA AC (J4 d i ws a b p q h tt l) (beq g j))) (beq (land l e) e)
def p0 (j k e d pz:ℕ) (l:ac) (i:ℕ->ℕ->W N->ac) (ws:W N) (a:N) (ka:ac) (b:N) (kb:ac) (t s:ℕ) (q r:W N) (h:e0) (tt:ℕ):ac:=let m:=sub pz (lor (land a.b b.nc) (land b.b a.nc));AA AC (let o:=lor a.lo b.lo;let p:=lor a.hi b.hi;let n:=xor o p;let f:=lor t s;let g:=lor f n;AA (AA (AA (AA AC (Ay j k e d i ws a b q r h tt m o p n) l) AB (AA AC (AA AC (C6 j k e d i ws a b b f q r h tt m o p n) (beq (lor g b.s1) k)) kb)) AB (AA AC (AA AC (C6 j k e d i ws a b a f q r h tt m o p n) (beq (lor g a.s1) k)) ka)) AB (AA AC (J7 j d i ws a b q r h tt m) (beq g k))) (beq (land m e) e)
def Bk (l e d pz:ℕ) (h:ℕ->ℕ->W N->ac) (ws:W N)
  (a:N) (ka:ac) (b:N) (kb:ac) (j f:ℕ) (i k:W N) (g:e0) (tt:ℕ):ac :=
 AA
  (AA (E1 l e d pz h ws a b j f i k g tt)
       (P7 l e d pz h ws a b b j f i k g tt) kb)
  (AA (P7 l e d pz h ws a b a j f i k g tt)
       (o9 l e d pz AC h ws a AB b AB j f i k g tt) kb) ka
def Bo (i m e d pz:ℕ) (h:ℕ->ℕ->W N->ac) (ws:W N)
  (a:N) (ka:ac) (b:N) (kb:ac) (k f:ℕ) (j l:W N) (g:e0) (tt:ℕ):ac :=
 AA
  (AA (E4 i m e d pz h ws a b k f j l g tt)
       (P8 i m e d pz h ws a b b k f j l g tt) kb)
  (AA (P8 i m e d pz h ws a b a k f j l g tt)
       (p0 i m e d pz AC h ws a AB b AB k f j l g tt) kb) ka
def Ap (v s o k ls pz:ℕ) (r:ℕ->ℕ->W N->ac) (ws:W N) (l1:e0):ac :=
 let dA:=E1 s o k pz r ws
 let dO:=E4 v s o k pz r ws
 let m (a:N) (e:W N) (l:e0) (d:ℕ):ac :=
  e0.rec (motive:=fun _=>W N->ℕ->ac) (fun _ _=>AC)
   (fun b _ f g ih i h =>
    AA (AA (ih (b::i) (lor h b.s1)) AB (dO a b h f e i g (lor a.tt b.tt))) AB (dA a b h f e i g (land a.tt b.tt)))
   l [] d
 let t (a:N) (e:W N) (l:e0) (d:ℕ):ac :=
  e0.rec (motive:=fun _=>W N->ℕ->ac) (fun _ _=>AC)
   (fun b _ f g ih i h =>
    AA (ih (b::i) (lor h b.s1)) AB (AA
      (let tt:=lor a.tt b.tt;
       AA (dO a b h f e i g tt) AC (ble tt ls))
      (AA (dO a b h f e i g (lor a.tt b.tt)) AB (dA a b h f e i g (land a.tt b.tt)))
      (beq b.tt ls)))
   l [] d
 let u (a:N) (e:W N) (l:e0) (d:ℕ):ac :=
  e0.rec (motive:=fun _=>W N->ℕ->ac) (fun _ _=>AC)
   (fun b _ f g ih i h =>
    AA (AA (ih (b::i) (lor h b.s1)) AB (dO a b h f e i g (lor a.tt b.tt))) AB (AA
      (AA
       (let tt:=land a.tt b.tt;
        AA (dA a b h f e i g tt) AC (ble tt ls))
       AC (ble b.tt ls))
      (dA a b h f e i g (land a.tt b.tt))
      (beq b.tt ls)))
   l [] d
 let p (a:N) (e:W N) (l:e0) (d:ℕ):ac :=
  e0.rec (motive:=fun _=>W N->ℕ->ac) (fun _ _=>AC)
   (fun b _ f g ih i h =>
    AA (ih (b::i) (lor h b.s1)) AB (let tt:=lor a.tt b.tt;
      AA (dO a b h f e i g tt) AC (ble tt ls)))
   l [] d
 let q (a:N) (e:W N) (l:e0) (d:ℕ):ac :=
  e0.rec (motive:=fun _=>W N->ℕ->ac) (fun _ _=>AC)
   (fun b _ f g ih i h =>
    AA (AA (ih (b::i) (lor h b.s1)) AB (dO a b h f e i g (lor a.tt b.tt))) AB (AA
      (let tt:=land a.tt b.tt;
       AA (dA a b h f e i g tt) AC (ble tt ls))
      AC (ble b.tt ls)))
   l [] d
 AA
  (e0.rec (motive:=fun _=>ac) AC
   (fun a _ _ j _ =>
    AA
     (e0.rec (motive:=fun _=>W N->ℕ->ac) (fun _ _=>AC)
      (fun a _ _ j ih e d =>
       AA (ih (a::e) (lor d a.s1)) AB (AA
         (AA
          (u a e j d) (t a e j d) (ble a.tt ls))
         (m a e j d)
         (beq a.tt ls)))
      l1 [] 0)
     (AA (e0.rec (motive:=fun _=>W N->ℕ->ac) (fun _ _=>AC)
       (fun a2 _ _ n ih e d =>
        AA (ih (a2::e) (lor d a2.s1)) AB (AA
          (q a2 e n d) (p a2 e n d) (ble a2.tt ls)))
       j [a] a.s1) AB (m a [] j 0))
     (beq a.tt ls))
   l1)
  (e0.rec (motive:=fun _=>W N->ℕ->ac) (fun _ _=>AC)
   (fun a _ _ j ih e d =>
    AA (ih (a::e) (lor d a.s1)) AB (m a e j d))
   l1 [] 0)
  (beq ls 0)
def F6 (n m h e o ls pz:ℕ) (l:ℕ->ℕ->W N->ac) (ws:W N) (l1d:e0):ac :=
 AA
  (let ck (w:N):=beq (land (sub pz w.c) h) h
   let drA:=E1 m h e pz l ws
   let drO:=E4 n m h e pz l ws
   let doA:=Bk m h e pz l ws
   let doO:=Bo n m h e pz l ws
   u7 ws 0 0 fun _ d =>
   Bh (xor m d) ws
    (Bm pz h ws fun _ p=>x4 ls doA doO p)
    (fun v1 =>
     x4 ls
      (fun a _ b _ j f i k g tt =>
       AA (AA (drA a b j f i k g tt) (doA a (ck a) b (ck b) j f i k g tt) (beq b.tt v1))
        (doA a (ck a) b (ck b) j f i k g tt) (beq a.tt v1))
      (fun a _ b _ j f i k g tt =>
       AA (AA (drO a b j f i k g tt) (doO a (ck a) b (ck b) j f i k g tt) (beq b.tt v1))
        (doO a (ck a) b (ck b) j f i k g tt) (beq a.tt v1))
      l1d)
    (fun v1 v2 =>
     x4 ls
      (fun a _ b _ j f i k g tt =>
       AA (drA a b j f i k g tt)
        (AA (drA a b j f i k g tt) (doA a (ck a) b (ck b) j f i k g tt) (beq b.tt v2))
        (beq a.tt v1))
      (fun a _ b _ j f i k g tt =>
       AA (drO a b j f i k g tt)
        (AA (drO a b j f i k g tt) (doO a (ck a) b (ck b) j f i k g tt) (beq b.tt v2))
        (beq a.tt v1))
      l1d)
    (Ap n m h e ls pz l ws l1d))
  (Bm pz h ws fun _ p =>
   x4 ls (o9 m h e pz AB l ws) (p0 n m h e pz AB l ws) p)
  (beq o m)
def I2 (j g e pz:ℕ) (s:ℕ->ℕ->W N->ac) (ws:W N)
  (a b:N) (u p:ℕ) (q t:W N) (k:e0) (tt:ℕ):ac :=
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
       (j6 e tt l o h f n a b fun nw =>
        j1 t (l7 k) fun m=>j1 q m fun r =>
         AD (motive:=fun _=>ac) AC (fun i _=>s nw.tt i (nw::r)) (add i 1))
       (n6 tt ws))
      (O7 j h f n q t k))
     (AA (beq (lor d n) j) AB (beq (lor d h) j)))
    (beq (land i g) g))
  (beq (lor d f) j)
def I4 (u j g e pz:ℕ) (s:ℕ->ℕ->W N->ac) (ws:W N)
  (a b:N) (v p:ℕ) (q t:W N) (k:e0) (tt:ℕ):ac :=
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
       (j7 e tt l o h f n a b fun nw =>
        j1 t (l7 k) fun m=>j1 q m fun r =>
         AD (motive:=fun _=>ac) AC (fun i _=>s nw.tt i (nw::r)) (add i 1))
       (n7 u tt ws))
      (O7 j h f n q t k))
     (AA (beq (lor d n) j) AB (beq (lor d h) j)))
    (beq (land i g) g))
  (beq (lor d f) j)
def Bf (zc s d g ls pz:ℕ) (v:ℕ->ℕ->W N->ac) (ws:W N) (l2:e9):ac :=
 let bOneG (z0:ac) (a b:N) (t l u n:ℕ) (o p:W N) (f:e9) (tt e x z1:ℕ):ac :=
  let i:=xor x z1
  let j:=land x i
  let w:=lor (lor u n) j
  let z2 (q:ℕ) (k:N->W N->ac):ac :=
   AA AC
    (AA
     (j6 g tt x z1 j i q a b fun nw=>j1 p (m2 f) fun m=>j1 o m fun r=>k nw r)
     (j7 g tt x z1 j i q a b fun nw=>j1 p (m2 f) fun m=>j1 o m fun r=>k nw r)
     z0)
    (AA (n6 tt ws) (n7 zc tt ws) z0)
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
       (Am s j i q o p f))
      (AA (beq (lor h q) s) AB (beq (lor h j) s)))
     (beq (lor h i) s))
 let za (a b:N) (t l u n:ℕ) (o p:W N) (f:e9) (tt:ℕ):ac :=
  let e:=sub pz (lor (land a.a b.nc) (land b.a a.nc))
  AA AC (bOneG AC a b t l u n o p f tt e (land a.lo b.lo) (land a.hi b.hi)) (beq (land e d) d)
 let zb (a b:N) (t l u n:ℕ) (o p:W N) (f:e9) (tt:ℕ):ac :=
  let e:=sub pz (lor (land a.b b.nc) (land b.b a.nc))
  AA AC (bOneG AB a b t l u n o p f tt e (lor a.lo b.lo) (lor a.hi b.hi)) (beq (land e d) d)
 A6 ls za zb l2
def K2 (i h e d g ls pz:ℕ) (f:ℕ->ℕ->W N->ac) (ws:W N) (j:e0):ac :=
 AA
  (x4 ls (fun a _ b _=>I2 h e d pz f ws a b)
          (fun a _ b _=>I4 i h e d pz f ws a b) j)
  (Bq ws fun _ l2=>Bf i h e d ls pz f ws l2)
  (beq g h)
def K3 (zb v d g ls pz:ℕ) (z:ac) (j:ℕ->ℕ->W N->ac) (ws:W N) (l2:e9):ac :=
 let bOneG (w:ac) (a b:N) (t i:ℕ) (o p:W N) (f:e9) (tt e h l:ℕ):ac :=
  let q:=xor h l;
  let n:=lor (lor t i) q;
   let u (k:N->W N->ac):ac :=
    AA AC
     (let x:=land h q;
      let z0:=xor q x;
       AA
        (j6 g tt h l x q z0 a b fun nw =>
         j1 p (m2 f) fun m=>j1 o m fun r=>k nw r)
        (j7 g tt h l x q z0 a b fun nw =>
         j1 p (m2 f) fun m=>j1 o m fun r=>k nw r)
        w)
     (AA (n6 tt ws) (n7 zb tt ws) w)
   AA (AA (AA (let s:=sub (sub e a.c) b.c;
     AA AC
      (u fun nw r =>
       AA
        (j tt s (nw::a::b::r))
        (AA AC (j tt s (nw::a::b::r)) (l9 v (nw::a::b::r)))
        z)
      (beq (land s d) d)) AB (AA AC
     (let z1:=sub e b.c;
      AA AC (u fun nw r=>j tt z1 (nw::b::r)) (beq (land z1 d) d))
     (beq (lor n b.s1) v))) AB (AA AC
     (let z2:=sub e a.c;
      AA AC (u fun nw r=>j tt z2 (nw::a::r)) (beq (land z2 d) d))
     (beq (lor n a.s1) v))) AB (AA AC (u fun nw r=>j tt e (nw::r)) (beq n v))
 let y (a b:N) (t i _ _:ℕ) (o p:W N) (f:e9) (tt:ℕ):ac :=
  let e:=sub pz (lor (land a.a b.nc) (land b.a a.nc));
   AA AC
    (let h:=land a.lo b.lo;let l:=land a.hi b.hi;
     bOneG AC a b t i o p f tt e h l)
    (beq (land e d) d)
 let za (a b:N) (t i _ _:ℕ) (o p:W N) (f:e9) (tt:ℕ):ac :=
  let e:=sub pz (lor (land a.b b.nc) (land b.b a.nc));
   AA AC
    (let h:=lor a.lo b.lo;let l:=lor a.hi b.hi;
     bOneG AB a b t i o p f tt e h l)
    (beq (land e d) d)
 A6 ls y za l2
def R2 (j i k g e nk:ℕ) (f:ℕ->ℕ->W N->ac) (ls pz:ℕ) (ws:W N):ac:=let sz:=i3 ws;let d:=succ nk;AA (AA AC (S0 ws fun h l0=>AA AC (AA (Q8 j k g e d sz ls pz f ws l0 [] 0) (I9 j k g e ls pz f ws l0 [] 0) (beq sz (succ d))) (beq h k)) (ble sz (succ d))) AB (v9 i ws)
def R7 (h l j g f nk:ℕ) (i k:ℕ->ℕ->W N->ac) (ls pz:ℕ) (ws:W N):ac:=let sz:=i3 ws;let e:=succ nk;AA (AA AC (AA (AA (AA (Bq ws fun d l2=>AA (C7 h j g d ls pz AB i ws ws []) AB (K3 h j g f ls pz (beq (succ (succ sz)) e) k ws l2)) (Bb ws fun d l1d=>AA (C7 h j g d ls pz AB i ws ws []) AB (F6 h j g f d ls pz k ws l1d)) (beq (succ sz) e)) (Bb ws fun d m=>AA (C7 h j g d ls pz AC i ws ws []) AB (K2 h j g f d ls pz k ws m)) (beq sz e)) (S0 ws fun d l0=>AA AC (I9 h j g f ls pz i ws l0 [] 0) (beq d j)) (beq sz (succ e))) (ble sz (succ e))) AB (v9 l ws)
def x3 (h d f i g:ℕ):ℕ->(ℕ->ℕ->W N->ac)×(ℕ->ℕ->W N->ac):=let e:=shiftRight g 5;AD (motive:=fun _=>(ℕ->ℕ->W N->ac)×(ℕ->ℕ->W N->ac)) (fun _ _ ws=>v9 d ws,fun _ _ ws=>v9 d ws) (fun k ih=>AD (motive:=fun _=>(ℕ->ℕ->W N->ac)×(ℕ->ℕ->W N->ac)) (fun _ _ ws=>w4 AC d f ws,fun _ _ ws=>w4 AB d f ws) (fun k1 _=>AD (motive:=fun _=>(ℕ->ℕ->W N->ac)×(ℕ->ℕ->W N->ac)) (fun _ _ ws=>z3 AC h d f ws,fun _ _ ws=>z3 AB h d f ws) (fun k2 _=>Prod.rec (motive:=fun _=>(ℕ->ℕ->W N->ac)×(ℕ->ℕ->W N->ac)) (fun ih0 ih1=>(R2 h d i g e (succ (succ k2)) ih0,R7 h d i g e (succ (succ k2)) ih0 ih1)) ih) k1) k)
def l6 (g d e h f:ℕ) (k:ℕ) (nb:ac) (ls pz:ℕ) (ws:W N):ac:=if nb then (x3 g d e h f k).2 ls pz ws else (x3 g d e h f k).1 ls pz ws
lemma P5 (f e g h d k:ℕ) :
  x3 f e g h d (k+3) =
   (R2 f e h d (shiftRight d 5) (k+2)
    (x3 f e g h d (k+2)).1,
    R7 f e h d (shiftRight d 5) (k+2)
    (x3 f e g h d (k+2)).1
    (x3 f e g h d (k+2)).2):=by
 rfl
def A9 (d:ℕ) (chkT chkS:ac) (ls pz:ℕ) (c:W N):W j4:=if chkT then (if beq (d0 AC c) d then [⟨ls,pz,c⟩] else []) else if chkS then (if l9 d c then [⟨ls,pz,c⟩] else []) else [⟨ls,pz,c⟩]
def k8 (v g f:ℕ) (d:ac) (e sz ls pz:ℕ) (ws:W N)
  (a b:N) (sa sb pmCut:ℕ) (r u:W N) (h:ac):W j4 :=
 let tt:=if h then lor a.tt b.tt else land a.tt b.tt
 if !i9 ls a.tt b.tt tt then [] else
 let l:=if h then sub pz (lor (land a.b b.nc) (land b.b a.nc))
       else sub pz (lor (land a.a b.nc) (land b.a a.nc))
 if !beq (land l f) f then [] else
 if !(if h then n7 v tt ws else n6 tt ws) then [] else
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
 let nw:N:=⟨tt,p,q,j,m,n,x,y,zc,znc⟩
 let other:=lor pmCut (d0 d u)
 let i:=lor other (if d then m else j)
 (if ble (sub sz 1) e&&beq i g &&
   (!(d&&beq sz e)||(beq (lor other j) g||beq (lor other n) g))
  then A9 g AC (d&&beq sz e) tt l (nw::r) else []) ++
 (let t:=sub l a.c
  if ble sz e&&beq (land t f) f &&
   ((d&&beq sz e)||beq (lor i sa) g) &&
   (!(d&&beq (succ sz) e)||B1 g other j n a.s0 a.a0)
  then A9 g (d&&beq sz e) (d&&beq (succ sz) e) tt t (nw::a::r) else []) ++
 (let s:=sub l b.c
  if ble sz e&&beq (land s f) f &&
   ((d&&beq sz e)||beq (lor i sb) g) &&
   (!(d&&beq (succ sz) e)||B1 g other j n b.s0 b.a0)
  then A9 g (d&&beq sz e) (d&&beq (succ sz) e) tt s (nw::b::r) else []) ++
 (let o:=sub (sub l a.c) b.c
  if ble (succ sz) e&&beq (land o f) f
  then A9 g (d&&beq (succ sz) e) (d&&beq (succ (succ sz)) e) tt o (nw::a::b::r) else [])
def k9 (h i f:ℕ) (d:ac) (e sz ls pz:ℕ) (ws:W N) (a:N) (sa:ℕ) (j:W N) :
  W N->W N->ℕ->W j4
 | [],_,_=>[]
 | b::g,k,pmCut =>
  let sb:=f0 d b
  let r:=e8 j k g
  k8 h i f d e sz ls pz ws a b sa sb pmCut r g AC ++
  k8 h i f d e sz ls pz ws a b sa sb pmCut r g AB ++
  k9 h i f d e sz ls pz ws a sa j g (b::k) (lor pmCut sb)
def j0 (g i f:ℕ) (d:ac) (e sz ls pz:ℕ) (ws:W N):W N->W N->ℕ->W j4
 | [],_,_=>[]
 | a::rest,h,preCut =>
  let sa:=f0 d a
  k9 g i f d e sz ls pz ws a sa h rest [] preCut ++
  j0 g i f d e sz ls pz ws rest (a::h) (lor preCut sa)
def E9 (h g d:ℕ) (e sz ls pz:ℕ) (ws:W N) (a:N) (f:ℕ) (r k:W N):W j4 :=
 let tt:=xor h a.tt
 if !B0 ls a.tt tt then [] else
 let i:=sub pz a.c
 if !beq (land i d) d then [] else
 if !u8 h tt ws then [] else
 let l:=xor g a.lo
 let m:=xor g a.hi
 let nw:N:=⟨tt,l,m,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩
 let baseZ0:=lor (lor f (d0 AC k)) a.a0
 (if ble sz e&&beq baseZ0 g then [⟨tt,i,nw::r⟩] else []) ++
 (let j:=sub i a.c
  if ble (succ sz) e&&beq (land j d) d&&beq (lor baseZ0 a.s0) g
  then [⟨tt,j,nw::a::r⟩] else [])
def w5 (g i f:ℕ) (e sz ls pz:ℕ) (ws:W N):W N->W N->ℕ->W j4
 | [],_,_=>[]
 | a::post,h,d =>
  E9 g i f e sz ls pz ws a d (h.reverse++post) post ++
  w5 g i f e sz ls pz ws post (a::h) (lor d a.s0)
def w3 (f g e nk:ℕ) (p:ac×j4):W (ac×j4) :=
 let sz:=i3 p.2.ws
 let d:=succ nk
 if !p.1||beq sz (succ d) then
  if beq (d0 AC p.2.ws) g then
   (j0 f g e AC d sz p.2.ls p.2.pz p.2.ws p.2.ws [] 0).map (fun s=>(AC,s))
  else []
 else
  (j0 f g e AB d sz p.2.ls p.2.pz p.2.ws p.2.ws [] 0).map (fun s=>(AB,s)) ++
  (w5 f g e d sz p.2.ls p.2.pz p.2.ws p.2.ws [] 0).map (fun s=>(AC,s))
lemma m5 {α:Type} (c:ac) (l:W α) (f:α->ac) :
  (if c=AB then l else []).any f=(c&&l.any f):=by
 cases c<;>simp
lemma m6 (d:ℕ) (chkT chkS:ac) (ls pz:ℕ) (c:W N) (f:j4->ac) :
  (A9 d chkT chkS ls pz c).any f =
   if chkT then (beq (d0 AC c) d&&f ⟨ls,pz,c⟩)
   else if chkS then (l9 d c&&f ⟨ls,pz,c⟩)
   else f ⟨ls,pz,c⟩:=by
 unfold A9;cases chkT<;>cases chkS<;>cases beq (d0 AC c) d<;>cases l9 d c<;>simp
lemma O9 (nw a b:N) (e f d:W N) :
  d0 AC (nw::a::b::e8 e f d) =
   lor (b8 (e.reverse++a::(f.reverse++b::d))) nw.s0:=by
 simp only[e8,m7,o5,z9,Ar,f0,j2];apply aw;intro r;simp only[au]
 cases nw.s0.testBit r<;>cases a.s0.testBit r<;>cases b.s0.testBit r <;>
 cases (d0 AC e).testBit r<;>cases (d0 AC f).testBit r<;>cases (d0 AC d).testBit r<;>rfl
lemma z7 (nw a:N) (e f d:W N) :
  d0 AC (nw::a::e8 e f d) =
   lor (lor (lor (lor (b8 e) (b8 f)) (b8 d)) nw.s0) a.s0:=by
 simp only[e8,m7,o5,z9,Ar,f0,j2];apply aw;intro r;simp only[au]
 cases nw.s0.testBit r<;>cases a.s0.testBit r <;>
 cases (d0 AC e).testBit r<;>cases (d0 AC f).testBit r<;>cases (d0 AC d).testBit r<;>rfl
lemma jK (o l e d ls pz:ℕ) (j:ℕ->ℕ->W N->ac)
  (ws:W N) (a b:N) (k:ℕ) (m n f:W N) :
  (AA AC
   (I5 l e (shiftRight e 5) pz j ws a b k (b8 f) m n (r8 f) (land a.tt b.tt))
   (i9 ls a.tt b.tt (land a.tt b.tt))) =
  (k8 o l e AC d (succ d) ls pz ws a b a.s0 b.s0 k (e8 m n f) f AC).any
   (fun s=>j s.ls s.pz s.ws):=by
 unfold I5 j6 k8 e8;simp only[h8,l4,Ai,m7,al,ae,↓reduceIte];have hble0:ble (sub (succ d) 1) d=AB:=ble_eq.mpr (by change d.succ - 1<=d;omega)
 have i:ble (succ d) d=AC:=by
  cases h:ble (succ d) d
  . rfl
  . have:=ble_eq.mp h;omega
 have g:ble (succ (succ d)) d=AC:=by
  cases h:ble (succ (succ d)) d
  . rfl
  . have:=ble_eq.mp h;omega
 cases i9 ls a.tt b.tt (land a.tt b.tt)
 . simp
 . simp only[↓reduceIte,ai,ae]
   cases beq (lor (lor k (d0 AC f)) (land (land a.lo b.lo) (xor (land a.lo b.lo) (land a.hi b.hi)))) l
   . cases beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) e) e <;>
     cases n6 (land a.tt b.tt) ws<;>simp[i,g]
   . simp only[↓reduceIte]
     cases beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) e) e
     . simp
     . simp only[↓reduceIte,ai,ae]
       cases n6 (land a.tt b.tt) ws<;>simp[i,g,m6]
lemma jR (g m e d ls pz:ℕ) (k:ℕ->ℕ->W N->ac)
  (ws:W N) (a b:N) (l:ℕ) (n o f:W N) :
  (AA AC
   (I8 g m e (shiftRight e 5) pz k ws a b l (b8 f) n o (r8 f) (lor a.tt b.tt))
   (i9 ls a.tt b.tt (lor a.tt b.tt))) =
  (k8 g m e AC d (succ d) ls pz ws a b a.s0 b.s0 l (e8 n o f) f AB).any
   (fun s=>k s.ls s.pz s.ws):=by
 unfold I8 j7 k8 e8;simp only[h8,l4,Ai,m7,al,ae,↓reduceIte];have hble0:ble (sub (succ d) 1) d=AB:=ble_eq.mpr (by change d.succ - 1<=d;omega)
 have j:ble (succ d) d=AC:=by
  cases h:ble (succ d) d
  . rfl
  . have:=ble_eq.mp h;omega
 have i:ble (succ (succ d)) d=AC:=by
  cases h:ble (succ (succ d)) d
  . rfl
  . have:=ble_eq.mp h;omega
 cases i9 ls a.tt b.tt (lor a.tt b.tt)
 . simp
 . simp only[↓reduceIte,ai,ae]
   cases beq (lor (lor l (d0 AC f)) (land (lor a.lo b.lo) (xor (lor a.lo b.lo) (lor a.hi b.hi)))) m
   . cases beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) e) e <;>
     cases n7 g (lor a.tt b.tt) ws<;>simp[j,i]
   . simp only[↓reduceIte]
     cases beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) e) e
     . simp
     . simp only[↓reduceIte,ai,ae]
       cases n7 g (lor a.tt b.tt) ws<;>simp[j,i,m6]
lemma P9 (i l d e ls pz:ℕ) (f:ℕ->ℕ->W N->ac) (ws:W N) :
  ∀ m g n,
   I9 i l d (shiftRight d 5) ls pz f ws (r8 m) g n =
    (j0 i l d AC e (succ e) ls pz ws m g n).any (fun s=>f s.ls s.pz s.ws):=by
 have o:∀ a g m k j,
   o3.rec (motive:=fun _=>W N->ℕ->ac) (fun _ _=>AC)
    (fun b p h ih2 k j =>
     AA (AA (ih2 (b::k) (lor j b.s0)) AB (i5 (lor a.tt b.tt) fun tt=>AA AC (I8 i l d (shiftRight d 5) pz f ws a b j p g k h tt) (i9 ls a.tt b.tt tt))) AB (i5 (land a.tt b.tt) fun tt=>AA AC (I5 l d (shiftRight d 5) pz f ws a b j p g k h tt) (i9 ls a.tt b.tt tt)))
    (r8 m) k j =
   (k9 i l d AC e (succ e) ls pz ws a a.s0 g m k j).any (fun s=>f s.ls s.pz s.ws):=by
  intro a g m;induction m with
  | nil=>intro _ _;rfl
  | cons b h ih =>
   intro k j;change AA (motive:=fun _=>ac) (AA (motive:=fun _=>ac) _ AB (i5 (lor a.tt b.tt) fun tt=>AA AC (I8 i l d (shiftRight d 5) pz f ws a b j (b8 h) g k (r8 h) tt) (i9 ls a.tt b.tt tt))) AB (i5 (land a.tt b.tt) fun tt=>AA AC (I5 l d (shiftRight d 5) pz f ws a b j (b8 h) g k (r8 h) tt) (i9 ls a.tt b.tt tt))=_;rw[f2,f2,ih];simp only[k9,f0,aq];rw[Bool.or_assoc];congr 1
   . rw[f8];simpa only[e8,bd] using jK i l d e ls pz f ws a b j g k h
   . congr 1;rw[f8];simpa only[e8,bd] using jR i l d e ls pz f ws a b j g k h
 intro m;induction m with
 | nil=>intro _ _;rfl
 | cons a q ih =>
  intro g n
  conv_lhs=>unfold I9
  change AA (motive:=fun _=>ac) (I9 i l d (shiftRight d 5) ls pz f ws (r8 q) (a::g) (lor n a.s0)) AB _=_;rw[f2,ih];simp only[j0,f0,aq];congr 1;exact o a g q [] n
lemma Ht (h o d e sz ls pz:ℕ) (l:ℕ->ℕ->W N->ac) (ws:W N)
  (y:sz<=e) :
  ∀ r i n,
   Q8 h o d (shiftRight d 5) e sz ls pz l ws (r8 r) i n =
    (j0 h o d AC e sz ls pz ws r i n).any (fun s=>l s.ls s.pz s.ws):=by
 have x:ble (sub sz 1) e=AB:=ble_eq.mpr (by change sz - 1<=e;omega);have w:ble sz e=AB:=ble_eq.mpr y
 have v:∀ (g:ac) (a b:N) (j:ℕ) (i k f:W N),
   (AA AC
    (i5 (sub pz (if g then lor (land a.b b.nc) (land b.b a.nc) else lor (land a.a b.nc) (land b.a a.nc))) fun m =>
     AA AC
      (i5 (if g then lor a.lo b.lo else land a.lo b.lo) fun p =>
       i5 (if g then lor a.hi b.hi else land a.hi b.hi) fun q =>
        F0 h o d (shiftRight d 5) e sz pz l ws g a b j (b8 f) i k (r8 f)
         (if g then lor a.tt b.tt else land a.tt b.tt) m p q)
      (beq (land m d) d))
    (i9 ls a.tt b.tt (if g then lor a.tt b.tt else land a.tt b.tt))) =
   (k8 h o d AC e sz ls pz ws a b a.s0 b.s0 j (e8 i k f) f g).any (fun s=>l s.ls s.pz s.ws):=by
  intro g a b j i k f;unfold F0 j6 j7 k8 e8
  simp only[f8,h8,A8,l4,Ai,m7,x,w,
   al,ak,aj,an,ao,ap]
  cases g<;>simp only[↓reduceIte,ae]
  . cases i9 ls a.tt b.tt (land a.tt b.tt)
    . simp
    . simp only[↓reduceIte,ai,ae]
      cases beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) d) d
      . simp
      . simp only[↓reduceIte,ai,ae]
        cases n6 (land a.tt b.tt) ws
        . simp
        . simp only[↓reduceIte,ai,ae,aq,m5,m6,Bool.or_assoc];have hd:∀ (b1 c:ac),(if b1=AB then c else AC)=(b1&&c):=by intro b1 c;cases b1<;>simp
          simp only[hd,BC];congr 1;congr 1
          . rw[BA]
          . congr 1
            . rw[BA]
  . cases i9 ls a.tt b.tt (lor a.tt b.tt)
    . simp
    . simp only[↓reduceIte,ai,ae]
      cases beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) d) d
      . simp
      . simp only[↓reduceIte,ai,ae]
        cases n7 h (lor a.tt b.tt) ws
        . simp
        . simp only[↓reduceIte,ai,ae,aq,m5,m6,Bool.or_assoc];have hd:∀ (b1 c:ac),(if b1=AB then c else AC)=(b1&&c):=by intro b1 c;cases b1<;>simp
          simp only[hd,BC];congr 1;congr 1
          . rw[BA]
          . congr 1
            . rw[BA]
 intro r;induction r with
 | nil=>intro _ _;rfl
 | cons a u ih =>
  intro i n
  conv_lhs=>unfold Q8
  change AA (motive:=fun _=>ac) (Q8 h o d (shiftRight d 5) e sz ls pz l ws (r8 u) (a::i) (lor n a.s0)) AB _=_;rw[f2,ih];simp only[j0,f0,aq];congr 1;clear ih
  have z:∀ rem2 k j,
    o3.rec (motive:=fun _=>W N->ℕ->ac) (fun _ _=>AC)
     (fun b t f ih2 k j =>
      AA (AA (ih2 (b::k) (lor j b.s0)) AB (i5 (lor a.tt b.tt) fun tt =>
        AA AC
         (i5 (sub pz (lor (land a.b b.nc) (land b.b a.nc))) fun m =>
          AA AC
           (i5 (lor a.lo b.lo) fun p=>i5 (lor a.hi b.hi) fun q =>
            F0 h o d (shiftRight d 5) e sz pz l ws AB a b j t i k f tt m p q)
           (beq (land m d) d))
         (i9 ls a.tt b.tt tt))) AB (i5 (land a.tt b.tt) fun tt =>
        AA AC
         (i5 (sub pz (lor (land a.a b.nc) (land b.a a.nc))) fun m =>
          AA AC
           (i5 (land a.lo b.lo) fun p=>i5 (land a.hi b.hi) fun q =>
            F0 h o d (shiftRight d 5) e sz pz l ws AC a b j t i k f tt m p q)
           (beq (land m d) d))
         (i9 ls a.tt b.tt tt)))
     (r8 rem2) k j =
    (k9 h o d AC e sz ls pz ws a a.s0 i rem2 k j).any (fun s=>l s.ls s.pz s.ws):=by
   intro rem2;induction rem2 with
   | nil=>intro _ _;rfl
   | cons b f ih2 =>
    intro k j;change AA (motive:=fun _=>ac) (AA (motive:=fun _=>ac) _ AB (i5 (lor a.tt b.tt) _)) AB (i5 (land a.tt b.tt) _)=_;rw[f2,f2,ih2];simp only[k9,f0,aq,bd];congr 1
    . rw[f8];have hF:=v AC a b j i k f;simp only[ae,↓reduceIte,e8] at hF;exact hF
    . congr 1;rw[f8];have hT:=v AB a b j i k f;simp only[↓reduceIte,e8] at hT;exact hT
  exact z u [] n
lemma At (i l e j f sz ls pz:ℕ) (d:ac)
  (k:ℕ->ℕ->W N->ac) (ws:W N)
  (t:sz<=f) (u:d=ble (succ sz) f) :
  ∀ o g,
   C7 i l e j ls pz d k ws o g=AB ->
    (w5 i l e f sz ls pz ws o g (b8 g)).any (fun s=>k s.ls s.pz s.ws)=AB:=by
 have p:ble sz f=AB:=ble_eq.mpr t;intro o;induction o with
 | nil=>intro _ h;cases h
 | cons a m ih =>
  intro g h;change AA (motive:=fun _=>ac) (C7 i l e j ls pz d k ws m (a::g)) AB _=AB at h;rw[f2,af] at h;simp only[w5,aq,af];rcases h with h1 | h2
  . left;unfold E9;simp only[Bi,h8,l4,m7] at h1
    by_cases hw:beq (lor j a.s1) l=AB
    . simp only[hw,↓reduceIte] at h1
      by_cases hp:B0 ls a.tt (xor i a.tt)=AB
      . simp only[hp,↓reduceIte] at h1
        by_cases hg:beq (land (sub pz a.c) e) e=AB
        . simp only[hg,↓reduceIte] at h1
          by_cases hf:u8 i (xor i a.tt) ws=AB
          . simp only[hf,↓reduceIte,A8,af] at h1
            simp only[hp,hg,hf,ai,ae,↓reduceIte,aq,
             m5,List.any_cons,bc,bq,p,ak,
             <- u,m7,af]
            rcases h1 with hd | hk
            . left
              by_cases hb:beq (lor (lor (d0 AC g) (d0 AC m)) a.a0) l=AB
              . simp only[hb,↓reduceIte] at hd;exact ag.mpr ⟨hb,hd⟩
              . simp only[hb] at hd;cases hd
            . right
              by_cases ha:d=AB
              . simp only[ha,↓reduceIte] at hk
                by_cases n:beq (land (sub (sub pz a.c) a.c) e) e=AB
                . simp only[n,↓reduceIte] at hk
                  by_cases q:beq (lor (lor (lor (d0 AC g) (d0 AC m)) a.a0) a.s0) l=AB
                  . simp only[q,↓reduceIte] at hk;exact ag.mpr ⟨ag.mpr ⟨ag.mpr ⟨ha,n⟩,q⟩,hk⟩
                  . simp only[q] at hk;cases hk
                . simp only[n] at hk;cases hk
              . simp only[ha] at hk;cases hk
          . simp only[hf] at h1;cases h1
        . simp only[hg] at h1;cases h1
      . simp only[hp] at h1;cases h1
    . simp only[hw] at h1;cases h1
  . right
    have r:b8 (a::g)=lor (b8 g) a.s0:=by
     change a.s0|||b8 g=b8 g|||a.s0;exact bl _ _
    rw[<- r];exact ih (a::g) h2
abbrev G7 (doAnd doOr:N->N->ℕ->ℕ->ℕ->ℕ->W N->W N->e9->ℕ->ac) (a:N) (pre:W N) (l:e9) (mid:W N) (pm1 pm0:ℕ):ac :=
 e9.rec (motive:=fun _=>W N->ℕ->ℕ->ac) (fun _ _ _=>AC)
  (fun b suf1 suf0 post ih mid pm1 pm0 =>
   AA (AA (ih (b::mid) (lor pm1 b.s1) (lor pm0 b.s0)) AB (i5 (lor a.tt b.tt) fun tt=>doOr a b pm1 suf1 pm0 suf0 pre mid post tt)) AB (i5 (land a.tt b.tt) fun tt=>doAnd a b pm1 suf1 pm0 suf0 pre mid post tt)) l mid pm1 pm0
abbrev N3 (ls:ℕ) (doAnd doOr:N->N->ℕ->ℕ->ℕ->ℕ->W N->W N->e9->ℕ->ac) (a:N) (pre:W N) (l:e9) (mid:W N) (pm1 pm0:ℕ):ac :=
 e9.rec (motive:=fun _=>W N->ℕ->ℕ->ac) (fun _ _ _=>AC)
  (fun b suf1 suf0 post ih mid pm1 pm0 =>
   AA (ih (b::mid) (lor pm1 b.s1) (lor pm0 b.s0)) AB (AA
    (i5 (lor a.tt b.tt) fun tt=>AA (doOr a b pm1 suf1 pm0 suf0 pre mid post tt) AC (ble tt ls))
    (AA (i5 (lor a.tt b.tt) fun tt=>doOr a b pm1 suf1 pm0 suf0 pre mid post tt) AB (i5 (land a.tt b.tt) fun tt=>doAnd a b pm1 suf1 pm0 suf0 pre mid post tt))
    (beq b.tt ls))) l mid pm1 pm0
abbrev N2 (ls:ℕ) (doAnd doOr:N->N->ℕ->ℕ->ℕ->ℕ->W N->W N->e9->ℕ->ac) (a:N) (pre:W N) (l:e9) (mid:W N) (pm1 pm0:ℕ):ac :=
 e9.rec (motive:=fun _=>W N->ℕ->ℕ->ac) (fun _ _ _=>AC)
  (fun b suf1 suf0 post ih mid pm1 pm0 =>
   AA (AA (ih (b::mid) (lor pm1 b.s1) (lor pm0 b.s0)) AB (i5 (lor a.tt b.tt) fun tt=>doOr a b pm1 suf1 pm0 suf0 pre mid post tt)) AB (AA
    (AA (i5 (land a.tt b.tt) fun tt=>AA (doAnd a b pm1 suf1 pm0 suf0 pre mid post tt) AC (ble tt ls)) AC (ble b.tt ls))
    (i5 (land a.tt b.tt) fun tt=>doAnd a b pm1 suf1 pm0 suf0 pre mid post tt) (beq b.tt ls))) l mid pm1 pm0
abbrev K7 (ls:ℕ) (doOr:N->N->ℕ->ℕ->ℕ->ℕ->W N->W N->e9->ℕ->ac) (a:N) (pre:W N) (l:e9) (mid:W N) (pm1 pm0:ℕ):ac :=
 e9.rec (motive:=fun _=>W N->ℕ->ℕ->ac) (fun _ _ _=>AC)
  (fun b suf1 suf0 post ih mid pm1 pm0 =>
   AA (ih (b::mid) (lor pm1 b.s1) (lor pm0 b.s0)) AB (i5 (lor a.tt b.tt) fun tt=>AA (doOr a b pm1 suf1 pm0 suf0 pre mid post tt) AC (ble tt ls))) l mid pm1 pm0
abbrev K6 (ls:ℕ) (doAnd doOr:N->N->ℕ->ℕ->ℕ->ℕ->W N->W N->e9->ℕ->ac) (a:N) (pre:W N) (l:e9) (mid:W N) (pm1 pm0:ℕ):ac :=
 e9.rec (motive:=fun _=>W N->ℕ->ℕ->ac) (fun _ _ _=>AC)
  (fun b suf1 suf0 post ih mid pm1 pm0 =>
   AA (AA (ih (b::mid) (lor pm1 b.s1) (lor pm0 b.s0)) AB (i5 (lor a.tt b.tt) fun tt=>doOr a b pm1 suf1 pm0 suf0 pre mid post tt)) AB (AA (i5 (land a.tt b.tt) fun tt=>AA (doAnd a b pm1 suf1 pm0 suf0 pre mid post tt) AC (ble tt ls)) AC (ble b.tt ls))) l mid pm1 pm0
abbrev S6 (doAnd doOr:N->N->ℕ->ℕ->ℕ->ℕ->W N->W N->e9->ℕ->ac) (l:e9) (pre:W N) (pre1 pre0:ℕ):ac :=
 e9.rec (motive:=fun _=>W N->ℕ->ℕ->ac) (fun _ _ _=>AC)
  (fun a _ _ rest ih pre pre1 pre0=>AA (ih (a::pre) (lor pre1 a.s1) (lor pre0 a.s0)) AB (G7 doAnd doOr a pre rest [] pre1 pre0)) l pre pre1 pre0
abbrev S7 (ls:ℕ) (doAnd doOr:N->N->ℕ->ℕ->ℕ->ℕ->W N->W N->e9->ℕ->ac) (l:e9) (pre:W N) (pre1 pre0:ℕ):ac :=
 e9.rec (motive:=fun _=>W N->ℕ->ℕ->ac) (fun _ _ _=>AC)
  (fun a _ _ rest ih pre pre1 pre0 =>
   AA (ih (a::pre) (lor pre1 a.s1) (lor pre0 a.s0)) AB (AA
    (AA (N2 ls doAnd doOr a pre rest [] pre1 pre0) (N3 ls doAnd doOr a pre rest [] pre1 pre0) (ble a.tt ls))
    (G7 doAnd doOr a pre rest [] pre1 pre0) (beq a.tt ls))) l pre pre1 pre0
abbrev S8 (ls:ℕ) (doAnd doOr:N->N->ℕ->ℕ->ℕ->ℕ->W N->W N->e9->ℕ->ac) (l:e9) (pre:W N) (pre1 pre0:ℕ):ac :=
 e9.rec (motive:=fun _=>W N->ℕ->ℕ->ac) (fun _ _ _=>AC)
  (fun a2 _ _ rest2 ih pre pre1 pre0 =>
   AA (ih (a2::pre) (lor pre1 a2.s1) (lor pre0 a2.s0)) AB (AA (K6 ls doAnd doOr a2 pre rest2 [] pre1 pre0) (K7 ls doOr a2 pre rest2 [] pre1 pre0) (ble a2.tt ls))) l pre pre1 pre0
lemma Q2 (v z o k sz ls pz:ℕ) (r:ℕ->ℕ->W N->ac) (ws:W N)
  (p u:N->N->ℕ->ℕ->ℕ->ℕ->W N->W N->e9->ℕ->ac)
  (z1:∀ a b d e f,
   ws=d.reverse++a::(e.reverse++b::f) ->
   i9 ls a.tt b.tt (land a.tt b.tt)=AB ->
   p a b (lor (c7 d) (c7 e)) (c7 f) (lor (b8 d) (b8 e)) (b8 f) d e (f9 f) (land a.tt b.tt)=AB ->
   (k8 v z o AB k sz ls pz ws a b a.s1 b.s1 (lor (c7 d) (c7 e)) (e8 d e f) f AC).any (fun s=>r s.ls s.pz s.ws)=AB)
  (zf:∀ a b d e f,
   ws=d.reverse++a::(e.reverse++b::f) ->
   i9 ls a.tt b.tt (lor a.tt b.tt)=AB ->
   u a b (lor (c7 d) (c7 e)) (c7 f) (lor (b8 d) (b8 e)) (b8 f) d e (f9 f) (lor a.tt b.tt)=AB ->
   (k8 v z o AB k sz ls pz ws a b a.s1 b.s1 (lor (c7 d) (c7 e)) (e8 d e f) f AB).any (fun s=>r s.ls s.pz s.ws)=AB) :
  A6 ls p u (f9 ws)=AB ->
   (j0 v z o AB k sz ls pz ws ws [] 0).any (fun s=>r s.ls s.pz s.ws)=AB:=by
 have m:∀ (x:N) (xs:W N),lor (c7 xs) x.s1=c7 (x::xs):=fun x xs=>by
  change c7 xs|||x.s1=x.s1|||c7 xs;exact bl _ _
 have t:∀ (x:N) (xs:W N),lor (b8 xs) x.s0=b8 (x::xs):=fun x xs=>by
  change b8 xs|||x.s0=x.s0|||b8 xs;exact bl _ _
 have j:∀ (d e:W N) (b:N),lor (lor (c7 d) (c7 e)) b.s1=lor (c7 d) (c7 (b::e)):=fun d e b=>by
  change (c7 d|||c7 e)|||b.s1=c7 d|||(b.s1|||c7 e);rw[bk,bl (c7 e) b.s1]
 have q:∀ (d e:W N) (b:N),lor (lor (b8 d) (b8 e)) b.s0=lor (b8 d) (b8 (b::e)):=fun d e b=>by
  change (b8 d|||b8 e)|||b.s0=b8 d|||(b.s0|||b8 e);rw[bk,bl (b8 e) b.s0]
 have i:∀ x y:ℕ,ble x y=AC->y < x:=by
  intro x y h;by_contra zr;have:=ble_eq.mpr (cy zr);rw[this] at h;cases h
 unfold A6;dsimp only
 have zd:∀ a d g e,
   ws=d.reverse++a::(e.reverse++g) ->
   (ls=0\/a.tt=ls) ->
   G7 p u a d (f9 g) e (lor (c7 d) (c7 e)) (lor (b8 d) (b8 e))=AB ->
   (k9 v z o AB k sz ls pz ws a a.s1 d g e (lor (c7 d) (c7 e))).any (fun s=>r s.ls s.pz s.ws)=AB:=by
  intro a d g;induction g with
  | nil=>intro _ _ _ h;cases h
  | cons b f ih =>
   intro e l zl h;change AA (motive:=fun _=>ac) (AA (motive:=fun _=>ac) _ AB (i5 (lor a.tt b.tt) fun tt=>u a b (lor (c7 d) (c7 e)) (c7 f) (lor (b8 d) (b8 e)) (b8 f) d e (f9 f) tt)) AB (i5 (land a.tt b.tt) fun tt=>p a b (lor (c7 d) (c7 e)) (c7 f) (lor (b8 d) (b8 e)) (b8 f) d e (f9 f) tt)=AB at h;rw[f2,f2,f8,f8,af,af] at h;simp only[k9,f0,aq,af];rcases h with h1 | h2 | h3
   . left;left;exact z1 a b d e f l (o8 _ _ _ _ |>.mpr (by tauto)) h1
   . left;right;exact zf a b d e f l (o8 _ _ _ _ |>.mpr (by tauto)) h2
   . right;rw[j,q] at h3;rw[j];exact ih (b::e) (by simpa[be,bd] using l) zl h3
 have zs:∀ a d g e,
   ws=d.reverse++a::(e.reverse++g) ->
   N3 ls p u a d (f9 g) e (lor (c7 d) (c7 e)) (lor (b8 d) (b8 e))=AB ->
   (k9 v z o AB k sz ls pz ws a a.s1 d g e (lor (c7 d) (c7 e))).any (fun s=>r s.ls s.pz s.ws)=AB:=by
  intro a d g;induction g with
  | nil=>intro _ _ h;cases h
  | cons b f ih =>
   intro e l h;change AA (motive:=fun _=>ac) _ AB _=AB at h;rw[f2,af] at h;simp only[k9,f0,aq,af];rcases h with h1 | h2
   . simp only[f8,h8,A8] at h1
     by_cases za:beq b.tt ls=AB
     . simp only[za,↓reduceIte,af] at h1;have zp:b.tt=ls:=beq_eq.mp za;rcases h1 with ha1 | ho1
       . left;left;exact z1 a b d e f l (o8 _ _ _ _ |>.mpr (inr (inr (inl zp)))) ha1
       . left;right;exact zf a b d e f l (o8 _ _ _ _ |>.mpr (inr (inr (inl zp)))) ho1
     . simp only[za,ae,↓reduceIte] at h1
       cases n:ble (lor a.tt b.tt) ls
       . simp only[n,ae,↓reduceIte] at h1;left;right;exact zf a b d e f l (o8 _ _ _ _ |>.mpr (inr (inr (inr (i _ _ n))))) h1
       . simp only[n,↓reduceIte] at h1;cases h1
   . right;rw[j,q] at h2;rw[j];exact ih (b::e) (by simpa[be,bd] using l) h2
 have zt:∀ a d g e,
   ws=d.reverse++a::(e.reverse++g) ->
   ls < a.tt ->
   N2 ls p u a d (f9 g) e (lor (c7 d) (c7 e)) (lor (b8 d) (b8 e))=AB ->
   (k9 v z o AB k sz ls pz ws a a.s1 d g e (lor (c7 d) (c7 e))).any (fun s=>r s.ls s.pz s.ws)=AB:=by
  intro a d g;induction g with
  | nil=>intro _ _ _ h;cases h
  | cons b f ih =>
   intro e l zh h;change AA (motive:=fun _=>ac) (AA (motive:=fun _=>ac) _ AB _) AB _=AB at h;rw[f2,f2,af,af] at h;simp only[k9,f0,aq,af];rcases h with h1 | h2 | h3
   . left;left;simp only[f8,h8] at h1
     by_cases za:beq b.tt ls=AB
     . simp only[za,↓reduceIte] at h1;exact z1 a b d e f l (o8 _ _ _ _ |>.mpr (inr (inr (inl (beq_eq.mp za))))) h1
     . simp only[za,ae,↓reduceIte] at h1
       cases zi:ble b.tt ls
       . simp only[zi,ae,↓reduceIte] at h1
         cases zb:ble (land a.tt b.tt) ls
         . simp only[zb,ae,↓reduceIte] at h1;exact z1 a b d e f l (o8 _ _ _ _ |>.mpr (inr (inr (inr (i _ _ zb))))) h1
         . simp only[zb,↓reduceIte] at h1;cases h1
       . simp only[zi,↓reduceIte] at h1;cases h1
   . left;right;rw[f8] at h2;have z0:ls < lor a.tt b.tt:=lt_of_lt_of_le zh (Ao a.tt b.tt);exact zf a b d e f l (o8 _ _ _ _ |>.mpr (inr (inr (inr z0)))) h2
   . right;rw[j,q] at h3;rw[j];exact ih (b::e) (by simpa[be,bd] using l) zh h3
 have zn:∀ a d g e,
   ws=d.reverse++a::(e.reverse++g) ->
   K7 ls u a d (f9 g) e (lor (c7 d) (c7 e)) (lor (b8 d) (b8 e))=AB ->
   (k9 v z o AB k sz ls pz ws a a.s1 d g e (lor (c7 d) (c7 e))).any (fun s=>r s.ls s.pz s.ws)=AB:=by
  intro a d g;induction g with
  | nil=>intro _ _ h;cases h
  | cons b f ih =>
   intro e l h;change AA (motive:=fun _=>ac) _ AB _=AB at h;rw[f2,af] at h;simp only[k9,f0,aq,af];rcases h with h1 | h2
   . simp only[f8,h8] at h1
     cases n:ble (lor a.tt b.tt) ls
     . simp only[n,ae,↓reduceIte] at h1;left;right;exact zf a b d e f l (o8 _ _ _ _ |>.mpr (inr (inr (inr (i _ _ n))))) h1
     . simp only[n,↓reduceIte] at h1;cases h1
   . right;rw[j,q] at h2;rw[j];exact ih (b::e) (by simpa[be,bd] using l) h2
 have zo:∀ a d g e,
   ws=d.reverse++a::(e.reverse++g) ->
   ls < a.tt ->
   K6 ls p u a d (f9 g) e (lor (c7 d) (c7 e)) (lor (b8 d) (b8 e))=AB ->
   (k9 v z o AB k sz ls pz ws a a.s1 d g e (lor (c7 d) (c7 e))).any (fun s=>r s.ls s.pz s.ws)=AB:=by
  intro a d g;induction g with
  | nil=>intro _ _ _ h;cases h
  | cons b f ih =>
   intro e l zh h;change AA (motive:=fun _=>ac) (AA (motive:=fun _=>ac) _ AB _) AB _=AB at h;rw[f2,f2,af,af] at h;simp only[k9,f0,aq,af];rcases h with h1 | h2 | h3
   . left;left;simp only[f8,h8] at h1
     cases zi:ble b.tt ls
     . simp only[zi,ae,↓reduceIte] at h1
       cases zb:ble (land a.tt b.tt) ls
       . simp only[zb,ae,↓reduceIte] at h1;exact z1 a b d e f l (o8 _ _ _ _ |>.mpr (inr (inr (inr (i _ _ zb))))) h1
       . simp only[zb,↓reduceIte] at h1;cases h1
     . simp only[zi,↓reduceIte] at h1;cases h1
   . left;right;rw[f8] at h2;have z0:ls < lor a.tt b.tt:=lt_of_lt_of_le zh (Ao a.tt b.tt);exact zf a b d e f l (o8 _ _ _ _ |>.mpr (inr (inr (inr z0)))) h2
   . right;rw[j,q] at h3;rw[j];exact ih (b::e) (by simpa[be,bd] using l) zh h3
 have ze:∀ g d,
   ws=d.reverse++g ->
   ls=0 ->
   S6 p u (f9 g) d (c7 d) (b8 d)=AB ->
   (j0 v z o AB k sz ls pz ws g d (c7 d)).any (fun s=>r s.ls s.pz s.ws)=AB:=by
  intro g;induction g with
  | nil=>intro _ _ _ h;cases h
  | cons a w ih =>
   intro d l zl h;change AA (motive:=fun _=>ac) _ AB _=AB at h;rw[f2,af] at h;simp only[j0,f0,aq,af];rcases h with h1 | h2
   . left;have z2:c7 d=lor (c7 d) (c7 []):=by change c7 d=c7 d|||0;simp
     have zk:b8 d=lor (b8 d) (b8 []):=by change b8 d=b8 d|||0;simp
     rw[z2,zk] at h1;rw[z2];exact zd a d w [] (by simpa using l) (inl zl) h1
   . right;rw[m,t] at h2;rw[m];exact ih (a::d) (by simpa[be,bd] using l) zl h2
 have zj:∀ g d,
   ws=d.reverse++g ->
   S7 ls p u (f9 g) d (c7 d) (b8 d)=AB ->
   (j0 v z o AB k sz ls pz ws g d (c7 d)).any (fun s=>r s.ls s.pz s.ws)=AB:=by
  intro g;induction g with
  | nil=>intro _ _ h;cases h
  | cons a w ih =>
   intro d l h;change AA (motive:=fun _=>ac) _ AB _=AB at h;rw[f2,af] at h;simp only[j0,f0,aq,af];rcases h with h1 | h2
   . left;have z2:c7 d=lor (c7 d) (c7 []):=by change c7 d=c7 d|||0;simp
     have zk:b8 d=lor (b8 d) (b8 []):=by change b8 d=b8 d|||0;simp
     rw[z2,zk] at h1;rw[z2];rw[h8] at h1
     by_cases zc:beq a.tt ls=AB
     . simp only[zc,↓reduceIte] at h1;exact zd a d w [] (by simpa using l) (inr (beq_eq.mp zc)) h1
     . simp only[zc,ae,↓reduceIte] at h1;rw[h8] at h1
       cases n:ble a.tt ls
       . simp only[n,ae,↓reduceIte] at h1;exact zt a d w [] (by simpa using l) (i _ _ n) h1
       . simp only[n,↓reduceIte] at h1;exact zs a d w [] (by simpa using l) h1
   . right;rw[m,t] at h2;rw[m];exact ih (a::d) (by simpa[be,bd] using l) h2
 have zm:∀ g d,
   ws=d.reverse++g ->
   S8 ls p u (f9 g) d (c7 d) (b8 d)=AB ->
   (j0 v z o AB k sz ls pz ws g d (c7 d)).any (fun s=>r s.ls s.pz s.ws)=AB:=by
  intro g;induction g with
  | nil=>intro _ _ h;cases h
  | cons a2 zg ih =>
   intro d l h;change AA (motive:=fun _=>ac) _ AB _=AB at h;rw[f2,af] at h;simp only[j0,f0,aq,af];rcases h with h1 | h2
   . left;have z2:c7 d=lor (c7 d) (c7 []):=by change c7 d=c7 d|||0;simp
     have zk:b8 d=lor (b8 d) (b8 []):=by change b8 d=b8 d|||0;simp
     rw[z2,zk] at h1;rw[z2];rw[h8] at h1
     cases n:ble a2.tt ls
     . simp only[n,ae,↓reduceIte] at h1;exact zo a2 d zg [] (by simpa using l) (i _ _ n) h1
     . simp only[n,↓reduceIte] at h1;exact zn a2 d zg [] (by simpa using l) h1
   . right;rw[m,t] at h2;rw[m];exact ih (a2::d) (by simpa[be,bd] using l) h2
 intro h;rw[h8] at h
 by_cases h0:beq ls 0=AB
 . simp only[h0,↓reduceIte] at h;exact ze ws [] rfl (beq_eq.mp h0) h
 . simp only[h0,ae,↓reduceIte] at h
   cases ws with
   | nil=>cases h
   | cons a w =>
    change AA (motive:=fun _=>ac) _ _ (beq a.tt ls)=AB at h;rw[h8] at h
    by_cases zc:beq a.tt ls=AB
    . simp only[zc,↓reduceIte] at h;rw[f2,af] at h;simp only[j0,f0,aq,af];rcases h with h1 | h2
      . left;exact zd a [] w [] rfl (inr (beq_eq.mp zc)) h1
      . right;have zu:c7 [a]=a.s1:=by change a.s1|||0=a.s1;simp
        have zv:b8 [a]=a.s0:=by change a.s0|||0=a.s0;simp
        have zq:lor 0 a.s1=c7 [a]:=by change 0|||a.s1=a.s1|||0;simp
        rw[<- zu,<- zv] at h2;rw[zq];exact zm w [a] rfl h2
    . simp only[zc,ae,↓reduceIte] at h;exact zj (a::w) [] rfl h
lemma P4 (z z2 p l sz ls pz:ℕ) (u:ℕ->ℕ->W N->ac) (ws:W N)
  (zy:(ws.map N.tt).Nodup)
  (q w:N->N->ℕ->ℕ->ℕ->ℕ->W N->W N->e9->ℕ->ac)
  (zf:∀ a b d e f,
   ws=d.reverse++a::(e.reverse++b::f) ->
   (k8 z z2 p AB l sz ls pz ws a b a.s1 b.s1 (lor (c7 d) (c7 e)) (e8 d e f) f AC).any (fun s=>u s.ls s.pz s.ws)=AB ->
   i9 ls a.tt b.tt (land a.tt b.tt)=AB /\
   q a b (lor (c7 d) (c7 e)) (c7 f) (lor (b8 d) (b8 e)) (b8 f) d e (f9 f) (land a.tt b.tt)=AB)
  (zr:∀ a b d e f,
   ws=d.reverse++a::(e.reverse++b::f) ->
   (k8 z z2 p AB l sz ls pz ws a b a.s1 b.s1 (lor (c7 d) (c7 e)) (e8 d e f) f AB).any (fun s=>u s.ls s.pz s.ws)=AB ->
   i9 ls a.tt b.tt (lor a.tt b.tt)=AB /\
   w a b (lor (c7 d) (c7 e)) (c7 f) (lor (b8 d) (b8 e)) (b8 f) d e (f9 f) (lor a.tt b.tt)=AB) :
  (j0 z z2 p AB l sz ls pz ws ws [] 0).any (fun s=>u s.ls s.pz s.ws)=AB ->
   A6 ls q w (f9 ws)=AB:=by
 have n:∀ (x:N) (xs:W N),lor (c7 xs) x.s1=c7 (x::xs):=fun x xs=>by
  change c7 xs|||x.s1=x.s1|||c7 xs;exact bl _ _
 have v:∀ (x:N) (xs:W N),lor (b8 xs) x.s0=b8 (x::xs):=fun x xs=>by
  change b8 xs|||x.s0=x.s0|||b8 xs;exact bl _ _
 have j:∀ (d e:W N) (b:N),lor (lor (c7 d) (c7 e)) b.s1=lor (c7 d) (c7 (b::e)):=fun d e b=>by
  change (c7 d|||c7 e)|||b.s1=c7 d|||(b.s1|||c7 e);rw[bk,bl (c7 e) b.s1]
 have r:∀ (d e:W N) (b:N),lor (lor (b8 d) (b8 e)) b.s0=lor (b8 d) (b8 (b::e)):=fun d e b=>by
  change (b8 d|||b8 e)|||b.s0=b8 d|||(b.s0|||b8 e);rw[bk,bl (b8 e) b.s0]
 have i:∀ x y:ℕ,y < x->ble x y=AC:=by
  intro x y h;cases hb:ble x y
  . rfl
  . have:=ble_eq.mp hb;omega
 unfold A6;dsimp only
 have zk:∀ a d g e,
   ws=d.reverse++a::(e.reverse++g) ->
   (k9 z z2 p AB l sz ls pz ws a a.s1 d g e (lor (c7 d) (c7 e))).any (fun s=>u s.ls s.pz s.ws)=AB ->
   G7 q w a d (f9 g) e (lor (c7 d) (c7 e)) (lor (b8 d) (b8 e))=AB:=by
  intro a d g;induction g with
  | nil=>intro _ _ h;cases h
  | cons b f ih =>
   intro e m h;simp only[k9,f0,aq,af] at h;change AA (motive:=fun _=>ac) (AA (motive:=fun _=>ac) _ AB (i5 (lor a.tt b.tt) fun tt=>w a b (lor (c7 d) (c7 e)) (c7 f) (lor (b8 d) (b8 e)) (b8 f) d e (f9 f) tt)) AB (i5 (land a.tt b.tt) fun tt=>q a b (lor (c7 d) (c7 e)) (c7 f) (lor (b8 d) (b8 e)) (b8 f) d e (f9 f) tt)=AB;rw[f2,f2,f8,f8,af,af];rcases h with (h1 | h2) | h3
   . left;exact (zf a b d e f m h1).2
   . right;left;simpa only[f8] using (zr a b d e f m h2).2
   . right;right;rw[j] at h3;rw[j,r];exact ih (b::e) (by simpa[be,bd] using m) h3
 have x1:∀ a d g e,
   ws=d.reverse++a::(e.reverse++g) ->
   ls≠0->a.tt≠ls->a.tt<=ls ->
   (k9 z z2 p AB l sz ls pz ws a a.s1 d g e (lor (c7 d) (c7 e))).any (fun s=>u s.ls s.pz s.ws)=AB ->
   N3 ls q w a d (f9 g) e (lor (c7 d) (c7 e)) (lor (b8 d) (b8 e))=AB:=by
  intro a d g;induction g with
  | nil=>intro _ _ _ _ _ h;cases h
  | cons b f ih =>
   intro e m k o ze h;simp only[k9,f0,aq,af] at h;change AA (motive:=fun _=>ac) _ AB _=AB;rw[f2,af];rcases h with (h1 | h2) | h3
   . left;simp only[f8,h8,A8];have ⟨z0,za⟩:=zf a b d e f m h1;have hpor':=(o8 _ _ _ _).mp z0;have zm:land a.tt b.tt<=ls:=le_trans (Ak a.tt b.tt) ze;have zz:b.tt=ls:=by rcases hpor' with h | h | h | h<;>first | exact absurd h k | exact absurd h o | exact h | omega
     simp only[beq_eq.mpr zz,↓reduceIte,af,za,true_or]
   . left;simp only[f8,h8,A8];have ⟨z0,za⟩:=zr a b d e f m h2
     by_cases zi:beq b.tt ls=AB
     . simp only[zi,↓reduceIte,af,za,or_true]
     . have z1:b.tt≠ls:=fun he=>zi (beq_eq.mpr he);have hpor':=(o8 _ _ _ _).mp z0;have zb:ls < lor a.tt b.tt:=by rcases hpor' with h | h | h | h<;>first | exact absurd h k | exact absurd h o | exact absurd h z1 | exact h
       simp only[zi,i _ _ zb,↓reduceIte,ae,za]
   . right;rw[j] at h3;rw[j,r];exact ih (b::e) (by simpa[be,bd] using m) k o ze h3
 have x2:∀ a d g e,
   ws=d.reverse++a::(e.reverse++g) ->
   ls≠0->a.tt≠ls ->
   (k9 z z2 p AB l sz ls pz ws a a.s1 d g e (lor (c7 d) (c7 e))).any (fun s=>u s.ls s.pz s.ws)=AB ->
   N2 ls q w a d (f9 g) e (lor (c7 d) (c7 e)) (lor (b8 d) (b8 e))=AB:=by
  intro a d g;induction g with
  | nil=>intro _ _ _ _ h;cases h
  | cons b f ih =>
   intro e m k o h;simp only[k9,f0,aq,af] at h;change AA (motive:=fun _=>ac) (AA (motive:=fun _=>ac) _ AB _) AB _=AB;rw[f2,f2,af,af];rcases h with (h1 | h2) | h3
   . left;simp only[f8,h8];have ⟨z0,za⟩:=zf a b d e f m h1
     by_cases zi:beq b.tt ls=AB
     . simp only[zi,↓reduceIte,za]
     . have z1:b.tt≠ls:=fun he=>zi (beq_eq.mpr he);have hpor':=(o8 _ _ _ _).mp z0;have zb:ls < land a.tt b.tt:=by rcases hpor' with h | h | h | h<;>first | exact absurd h k | exact absurd h o | exact absurd h z1 | exact h
       have zn:ls < b.tt:=lt_of_lt_of_le zb (Hl a.tt b.tt);simp only[zi,i _ _ zn,i _ _ zb,↓reduceIte,ae,za]
   . right;left;simpa only[f8] using (zr a b d e f m h2).2
   . right;right;rw[j] at h3;rw[j,r];exact ih (b::e) (by simpa[be,bd] using m) k o h3
 have zv:∀ a d g e,
   ws=d.reverse++a::(e.reverse++g) ->
   ls≠0->a.tt≠ls->a.tt<=ls->(∀ b ∈ g,b.tt≠ls) ->
   (k9 z z2 p AB l sz ls pz ws a a.s1 d g e (lor (c7 d) (c7 e))).any (fun s=>u s.ls s.pz s.ws)=AB ->
   K7 ls w a d (f9 g) e (lor (c7 d) (c7 e)) (lor (b8 d) (b8 e))=AB:=by
  intro a d g;induction g with
  | nil=>intro _ _ _ _ _ _ h;cases h
  | cons b f ih =>
   intro e m k o ze zd h;have z1:b.tt≠ls:=zd b (by simp);simp only[k9,f0,aq,af] at h;change AA (motive:=fun _=>ac) _ AB _=AB;rw[f2,af];rcases h with (h1 | h2) | h3
   . exfalso;have hpor':=(o8 _ _ _ _).mp (zf a b d e f m h1).1;have zm:land a.tt b.tt<=ls:=le_trans (Ak a.tt b.tt) ze;rcases hpor' with h | h | h | h<;>first | exact k h | exact o h | exact z1 h | omega
   . left;simp only[f8,h8];have ⟨z0,za⟩:=zr a b d e f m h2;have hpor':=(o8 _ _ _ _).mp z0;have zb:ls < lor a.tt b.tt:=by rcases hpor' with h | h | h | h<;>first | exact absurd h k | exact absurd h o | exact absurd h z1 | exact h
     simp only[i _ _ zb,↓reduceIte,ae,za]
   . right;rw[j] at h3;rw[j,r];exact ih (b::e) (by simpa[be,bd] using m) k o ze (fun x hx=>zd x (by simp[hx])) h3
 have zw:∀ a d g e,
   ws=d.reverse++a::(e.reverse++g) ->
   ls≠0->a.tt≠ls->(∀ b ∈ g,b.tt≠ls) ->
   (k9 z z2 p AB l sz ls pz ws a a.s1 d g e (lor (c7 d) (c7 e))).any (fun s=>u s.ls s.pz s.ws)=AB ->
   K6 ls q w a d (f9 g) e (lor (c7 d) (c7 e)) (lor (b8 d) (b8 e))=AB:=by
  intro a d g;induction g with
  | nil=>intro _ _ _ _ _ h;cases h
  | cons b f ih =>
   intro e m k o zd h;have z1:b.tt≠ls:=zd b (by simp);simp only[k9,f0,aq,af] at h;change AA (motive:=fun _=>ac) (AA (motive:=fun _=>ac) _ AB _) AB _=AB;rw[f2,f2,af,af];rcases h with (h1 | h2) | h3
   . left;simp only[f8,h8];have ⟨z0,za⟩:=zf a b d e f m h1;have hpor':=(o8 _ _ _ _).mp z0;have zb:ls < land a.tt b.tt:=by rcases hpor' with h | h | h | h<;>first | exact absurd h k | exact absurd h o | exact absurd h z1 | exact h
     have zn:ls < b.tt:=lt_of_lt_of_le zb (Hl a.tt b.tt);simp only[i _ _ zn,i _ _ zb,↓reduceIte,ae,za]
   . right;left;simpa only[f8] using (zr a b d e f m h2).2
   . right;right;rw[j] at h3;rw[j,r];exact ih (b::e) (by simpa[be,bd] using m) k o (fun x hx=>zd x (by simp[hx])) h3
 have zl:∀ g d,
   ws=d.reverse++g ->
   (j0 z z2 p AB l sz ls pz ws g d (c7 d)).any (fun s=>u s.ls s.pz s.ws)=AB ->
   S6 q w (f9 g) d (c7 d) (b8 d)=AB:=by
  intro g;induction g with
  | nil=>intro _ _ h;cases h
  | cons a t ih =>
   intro d m h;simp only[j0,f0,aq,af] at h;change AA (motive:=fun _=>ac) _ AB _=AB;rw[f2,af];rcases h with h1 | h2
   . left;have zg:c7 d=lor (c7 d) (c7 []):=by change c7 d=c7 d|||0;simp
     have zs:b8 d=lor (b8 d) (b8 []):=by change b8 d=b8 d|||0;simp
     rw[zg] at h1;rw[zg,zs];exact zk a d t [] (by simpa using m) h1
   . right;rw[n] at h2;rw[n,v];exact ih (a::d) (by simpa[be,bd] using m) h2
 have zq:∀ g d,
   ws=d.reverse++g ->
   ls≠0 ->
   (j0 z z2 p AB l sz ls pz ws g d (c7 d)).any (fun s=>u s.ls s.pz s.ws)=AB ->
   S7 ls q w (f9 g) d (c7 d) (b8 d)=AB:=by
  intro g;induction g with
  | nil=>intro _ _ _ h;cases h
  | cons a t ih =>
   intro d m k h;simp only[j0,f0,aq,af] at h;change AA (motive:=fun _=>ac) _ AB _=AB;rw[f2,af];rcases h with h1 | h2
   . left;have zg:c7 d=lor (c7 d) (c7 []):=by change c7 d=c7 d|||0;simp
     have zs:b8 d=lor (b8 d) (b8 []):=by change b8 d=b8 d|||0;simp
     rw[zg] at h1;rw[zg,zs];rw[h8]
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
   (j0 z z2 p AB l sz ls pz ws g d (c7 d)).any (fun s=>u s.ls s.pz s.ws)=AB ->
   S8 ls q w (f9 g) d (c7 d) (b8 d)=AB:=by
  intro g;induction g with
  | nil=>intro _ _ _ _ h;cases h
  | cons a2 zh ih =>
   intro d m k zd h;have zp:a2.tt≠ls:=zd a2 (by simp);have zc:∀ x ∈ zh,x.tt≠ls:=fun x hx=>zd x (by simp[hx]);simp only[j0,f0,aq,af] at h;change AA (motive:=fun _=>ac) _ AB _=AB;rw[f2,af];rcases h with h1 | h2
   . left;have zg:c7 d=lor (c7 d) (c7 []):=by change c7 d=c7 d|||0;simp
     have zs:b8 d=lor (b8 d) (b8 []):=by change b8 d=b8 d|||0;simp
     rw[zg] at h1;rw[zg,zs]
     cases zo:ble a2.tt ls
     .
      exact zw a2 d zh [] (by simpa using m) k zp zc h1
     .
      exact zv a2 d zh [] (by simpa using m) k zp (ble_eq.mp zo) zc h1
   . right;rw[n] at h2;rw[n,v];exact ih (a2::d) (by simpa[be,bd] using m) k zc h2
 intro h;rw[h8]
 by_cases h0:beq ls 0=AB
 . simp only[h0,↓reduceIte];exact zl ws [] rfl h
 . simp only[h0,ae,↓reduceIte];have k:ls≠0:=fun he=>h0 (beq_eq.mpr he)
   cases ws with
   | nil=>cases h
   | cons a t =>
    change AA (motive:=fun _=>ac) _ _ (beq a.tt ls)=AB;rw[h8]
    by_cases zj:beq a.tt ls=AB
    . simp only[zj,↓reduceIte];rw[f2,af];simp only[j0,f0,aq,af] at h;rcases h with h1 | h2
      . left;exact zk a [] t [] rfl h1
      . right;have xa:c7 [a]=a.s1:=by change a.s1|||0=a.s1;simp
        have xb:b8 [a]=a.s0:=by change a.s0|||0=a.s0;simp
        have zx:lor 0 a.s1=c7 [a]:=by change 0|||a.s1=a.s1|||0;simp
        have zu:a.tt ∉ t.map N.tt:=(bf.mp zy).1
        have zc:∀ x ∈ t,x.tt≠ls:=fun x hx he =>
         zu (az.mpr ⟨x,hx,he.trans (beq_eq.mp zj).symm⟩)
        rw[zx] at h2;rw[<- xa,<- xb];exact zt t [a] rfl k zc h2
    . simp only[zj,ae,↓reduceIte];exact zq (a::t) [] rfl k h
lemma P6 (ck:N->ac) (ls:ℕ)
  (n o:N->ac->N->ac->ℕ->ℕ->W N->W N->e0->ℕ->ac)
  (fAnd fOr:N->N->ℕ->ℕ->ℕ->ℕ->W N->W N->e9->ℕ->ac)
  (hA:∀ a b f d e h tt,
   n a (ck a) b (ck b) f (c7 h) d e (g0 ck h) tt =
   fAnd a b f (c7 h) (lor (b8 d) (b8 e)) (b8 h) d e (f9 h) tt)
  (hO:∀ a b f d e h tt,
   o a (ck a) b (ck b) f (c7 h) d e (g0 ck h) tt =
   fOr a b f (c7 h) (lor (b8 d) (b8 e)) (b8 h) d e (f9 h) tt)
  (ws:W N) :
  x4 ls n o (g0 ck ws)=A6 ls fAnd fOr (f9 ws):=by
 have m:∀ (x:N) (xs:W N),lor (b8 xs) x.s0=b8 (x::xs):=fun x xs=>by
  change b8 xs|||x.s0=x.s0|||b8 xs;exact bl _ _
 have k:∀ (d e:W N) (b:N),lor (lor (b8 d) (b8 e)) b.s0=lor (b8 d) (b8 (b::e)):=fun d e b=>by
  change (b8 d|||b8 e)|||b.s0=b8 d|||(b.s0|||b8 e);rw[bk,bl (b8 e) b.s0]
 have w:∀ d:W N,b8 d=lor (b8 d) (b8 []):=fun d=>by change b8 d=b8 d|||0;simp
 have z0:∀ a:N,a.s0=b8 [a]:=fun a=>by change a.s0=a.s0|||0;simp
 let iF (a:N) (ka:ac) (d:W N) (g:e0):=e0.rec (motive:=fun _=>W N->ℕ->ac) (fun _ _=>AC)
  (fun b kb j h ih e f=>AA (AA (ih (b::e) (lor f b.s1)) AB (o a ka b kb f j d e h (lor a.tt b.tt))) AB (n a ka b kb f j d e h (land a.tt b.tt))) g
 let iL (a:N) (ka:ac) (d:W N) (g:e0):=e0.rec (motive:=fun _=>W N->ℕ->ac) (fun _ _=>AC)
  (fun b kb j h ih e f=>AA (ih (b::e) (lor f b.s1)) AB (AA (let tt:=lor a.tt b.tt;AA (o a ka b kb f j d e h tt) AC (ble tt ls)) (AA (o a ka b kb f j d e h (lor a.tt b.tt)) AB (n a ka b kb f j d e h (land a.tt b.tt))) (beq b.tt ls))) g
 let iG (a:N) (ka:ac) (d:W N) (g:e0):=e0.rec (motive:=fun _=>W N->ℕ->ac) (fun _ _=>AC)
  (fun b kb j h ih e f=>AA (AA (ih (b::e) (lor f b.s1)) AB (o a ka b kb f j d e h (lor a.tt b.tt))) AB (AA (AA (let tt:=land a.tt b.tt;AA (n a ka b kb f j d e h tt) AC (ble tt ls)) AC (ble b.tt ls)) (n a ka b kb f j d e h (land a.tt b.tt)) (beq b.tt ls))) g
 let iLN (a:N) (ka:ac) (d:W N) (g:e0):=e0.rec (motive:=fun _=>W N->ℕ->ac) (fun _ _=>AC)
  (fun b kb j h ih e f=>AA (ih (b::e) (lor f b.s1)) AB (let tt:=lor a.tt b.tt;AA (o a ka b kb f j d e h tt) AC (ble tt ls))) g
 let iGN (a:N) (ka:ac) (d:W N) (g:e0):=e0.rec (motive:=fun _=>W N->ℕ->ac) (fun _ _=>AC)
  (fun b kb j h ih e f=>AA (AA (ih (b::e) (lor f b.s1)) AB (o a ka b kb f j d e h (lor a.tt b.tt))) AB (AA (let tt:=land a.tt b.tt;AA (n a ka b kb f j d e h tt) AC (ble tt ls)) AC (ble b.tt ls))) g
 have q:∀ a d g e f,iF a (ck a) d (g0 ck g) e f=G7 fAnd fOr a d (f9 g) e f (lor (b8 d) (b8 e)):=by
  intro a d g;induction g with | nil=>intro _ _;rfl | cons b h ih=>intro e f;dsimp only[iF,g0,f9,G7] at ih ⊢;rw[hA,hO,k,ih (b::e) (lor f b.s1)];rfl
 have y:∀ a d g e f,iL a (ck a) d (g0 ck g) e f=N3 ls fAnd fOr a d (f9 g) e f (lor (b8 d) (b8 e)):=by
  intro a d g;induction g with | nil=>intro _ _;rfl | cons b h ih=>intro e f;dsimp only[iL,g0,f9,N3] at ih ⊢;rw[hA,hO,k,ih (b::e) (lor f b.s1)];rfl
 have z:∀ a d g e f,iG a (ck a) d (g0 ck g) e f=N2 ls fAnd fOr a d (f9 g) e f (lor (b8 d) (b8 e)):=by
  intro a d g;induction g with | nil=>intro _ _;rfl | cons b h ih=>intro e f;dsimp only[iG,g0,f9,N2] at ih ⊢;rw[hA,hO,k,ih (b::e) (lor f b.s1)];rfl
 have u:∀ a d g e f,iLN a (ck a) d (g0 ck g) e f=K7 ls fOr a d (f9 g) e f (lor (b8 d) (b8 e)):=by
  intro a d g;induction g with | nil=>intro _ _;rfl | cons b h ih=>intro e f;dsimp only[iLN,g0,f9,K7] at ih ⊢;rw[hO,k,ih (b::e) (lor f b.s1)];rfl
 have v:∀ a d g e f,iGN a (ck a) d (g0 ck g) e f=K6 ls fAnd fOr a d (f9 g) e f (lor (b8 d) (b8 e)):=by
  intro a d g;induction g with | nil=>intro _ _;rfl | cons b h ih=>intro e f;dsimp only[iGN,g0,f9,K6] at ih ⊢;rw[hA,hO,k,ih (b::e) (lor f b.s1)];rfl
 have t:∀ g d i,e0.rec (motive:=fun _=>W N->ℕ->ac) (fun _ _=>AC) (fun a ka _ l ih d i=>AA (ih (a::d) (lor i a.s1)) AB (iF a ka d l [] i)) (g0 ck g) d i=S6 fAnd fOr (f9 g) d i (b8 d):=by
  intro g;induction g with | nil=>intro _ _;rfl | cons a l ih=>intro d i;dsimp only[g0,f9,S6];rw[q,m,<- w d,ih (a::d) (lor i a.s1)]
 have s:∀ g d i,e0.rec (motive:=fun _=>W N->ℕ->ac) (fun _ _=>AC) (fun a ka _ l ih d i=>AA (ih (a::d) (lor i a.s1)) AB (AA (AA (iG a ka d l [] i) (iL a ka d l [] i) (ble a.tt ls)) (iF a ka d l [] i) (beq a.tt ls))) (g0 ck g) d i=S7 ls fAnd fOr (f9 g) d i (b8 d):=by
  intro g;induction g with | nil=>intro _ _;rfl | cons a l ih=>intro d i;dsimp only[g0,f9,S7];rw[z,y,q,m,<- w d,ih (a::d) (lor i a.s1)]
 have r:∀ g d i,e0.rec (motive:=fun _=>W N->ℕ->ac) (fun _ _=>AC) (fun a2 ka2 _ p ih d i=>AA (ih (a2::d) (lor i a2.s1)) AB (AA (iGN a2 ka2 d p [] i) (iLN a2 ka2 d p [] i) (ble a2.tt ls))) (g0 ck g) d i=S8 ls fAnd fOr (f9 g) d i (b8 d):=by
  intro g;induction g with | nil=>intro _ _;rfl | cons a2 p ih=>intro d i;dsimp only[g0,f9,S8];rw[v,u,m,<- w d,ih (a2::d) (lor i a2.s1)]
 unfold x4 A6;dsimp only
 cases beq ls 0
 . cases ws with
   | nil=>rfl
   | cons a l=>change AA (motive:=fun _=>ac) _ _ (beq a.tt ls)=_;have hF:=q a [] l [] 0;dsimp only[iF] at hF;rw[s (a::l) [] 0,r l [a] a.s1,hF,<- z0 a];rfl
 . exact t ws [] 0
lemma C1 (j e d pz:ℕ) (h:ℕ->ℕ->W N->ac) (ws:W N)
  (a b:N) (i f:ℕ) (k l:W N) (g:e0) (tt:ℕ) :
  E1 j e d pz h ws a b i f k l g tt =
  o9 j e d pz AC h ws a AC b AC i f k l g tt:=by
 unfold E1 o9;dsimp only
 cases beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) e) e <;>
 cases beq (lor (lor i f) (xor (land a.lo b.lo) (land a.hi b.hi))) j<;>simp[h8]
lemma C2 (i k e d pz:ℕ) (h:ℕ->ℕ->W N->ac) (ws:W N)
  (a b:N) (j f:ℕ) (l m:W N) (g:e0) (tt:ℕ) :
  E4 i k e d pz h ws a b j f l m g tt =
  p0 i k e d pz AC h ws a AC b AC j f l m g tt:=by
 unfold E4 p0;dsimp only
 cases beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) e) e <;>
 cases beq (lor (lor j f) (xor (lor a.lo b.lo) (lor a.hi b.hi))) k<;>simp[h8]
lemma E6 (l e d pz:ℕ) (h:ℕ->ℕ->W N->ac) (ws:W N)
  (a:N) (ka:ac) (b:N) (kb:ac) (j f:ℕ) (i k:W N) (g:e0) (tt:ℕ) :
  Bk l e d pz h ws a ka b kb j f i k g tt =
  o9 l e d pz AC h ws a ka b kb j f i k g tt:=by
 unfold Bk
 cases ka<;>cases kb
 . exact C1 ..
 . simp[P7,o9,h8]
 . simp[P7,o9,h8]
 . rfl
lemma E8 (i m e d pz:ℕ) (h:ℕ->ℕ->W N->ac) (ws:W N)
  (a:N) (ka:ac) (b:N) (kb:ac) (k f:ℕ) (j l:W N) (g:e0) (tt:ℕ) :
  Bo i m e d pz h ws a ka b kb k f j l g tt =
  p0 i m e d pz AC h ws a ka b kb k f j l g tt:=by
 unfold Bo
 cases ka<;>cases kb
 . exact C2 ..
 . simp[P8,p0,h8]
 . simp[P8,p0,h8]
 . rfl
lemma Hi (g h e d ls pz:ℕ) (f:ℕ->ℕ->W N->ac) (ws:W N) (l1:e0) :
  Ap g h e d ls pz f ws l1 =
  x4 ls (fun a _ b _=>E1 h e d pz f ws a b)
         (fun a _ b _=>E4 g h e d pz f ws a b) l1:=by
 unfold Ap x4;rfl
lemma Z8 {m e d pz:ℕ} {w0:ac} {i:ℕ->ℕ->W N->ac} {ws:W N}
  {a:N} {ka:ac} {b:N} {kb:ac} {k f:ℕ} {j l:W N} {g:e0} {tt:ℕ} :
  o9 m e d pz w0 i ws a AC b AC k f j l g tt=AB ->
  o9 m e d pz w0 i ws a ka b kb k f j l g tt=AB:=by
 unfold o9;dsimp only
 cases beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) e) e
 . intro h;cases h
 . cases ka<;>cases kb<;>cases w0<;>simp[h8]<;>tauto
lemma Aa {j n e d pz:ℕ} {w0:ac} {i:ℕ->ℕ->W N->ac} {ws:W N}
  {a:N} {ka:ac} {b:N} {kb:ac} {l f:ℕ} {k m:W N} {g:e0} {tt:ℕ} :
  p0 j n e d pz w0 i ws a AC b AC l f k m g tt=AB ->
  p0 j n e d pz w0 i ws a ka b kb l f k m g tt=AB:=by
 unfold p0;dsimp only
 cases beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) e) e
 . intro h;cases h
 . cases ka<;>cases kb<;>cases w0<;>simp[h8]<;>tauto
abbrev e5 (guard:ℕ) (isOr:ac) (a b:N):N :=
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
abbrev A3 (cell m60 guard maxNext sz pz:ℕ) (next:ℕ->ℕ->W N->ac) (ws:W N) (isOr:ac) (a b:N) (pre mid post:W N):ac :=
 i5 (sub pz (if isOr then lor (land a.b b.nc) (land b.b a.nc) else lor (land a.a b.nc) (land b.a a.nc))) fun pz0 =>
  AA AC
   (i5 (if isOr then lor a.lo b.lo else land a.lo b.lo) fun zlo =>
    i5 (if isOr then lor a.hi b.hi else land a.hi b.hi) fun zhi =>
    i5 (xor zlo zhi) fun zs1 =>
    i5 (lor (lor (lor (c7 pre) (c7 mid)) (c7 post)) zs1) fun baseZ =>
     let tt:=if isOr then lor a.tt b.tt else land a.tt b.tt
     let mkC (k:N->W N->ac):ac :=
      AA AC (i5 (land zlo zs1) fun zs0=>i5 (xor zs1 zs0) fun za0=>AA (j6 (shiftRight guard 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>j1 mid (m2 (f9 post)) fun m=>j1 pre m fun r=>k nw r) (j7 (shiftRight guard 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>j1 mid (m2 (f9 post)) fun m=>j1 pre m fun r=>k nw r) isOr) (AA (n6 tt ws) (n7 cell tt ws) isOr)
     AA (AA (AA (i5 (sub (sub pz0 a.c) b.c) fun pzab=>AA AC (mkC fun nw r=>AA (next tt pzab (nw::a::b::r)) (AA AC (next tt pzab (nw::a::b::r)) (l9 m60 (nw::a::b::r))) (beq (succ (succ sz)) maxNext)) (beq (land pzab guard) guard)) AB (AA AC (i5 (sub pz0 b.c) fun pzb=>AA AC (mkC fun nw r=>next tt pzb (nw::b::r)) (beq (land pzb guard) guard)) (beq (lor baseZ b.s1) m60))) AB (AA AC (i5 (sub pz0 a.c) fun pza=>AA AC (mkC fun nw r=>next tt pza (nw::a::r)) (beq (land pza guard) guard)) (beq (lor baseZ a.s1) m60))) AB (AA AC (mkC fun nw r=>next tt pz0 (nw::r)) (beq baseZ m60)))
   (beq (land pz0 guard) guard)
lemma lK (m j d e sz ls pz:ℕ) (l:ℕ->ℕ->W N->ac) (ws:W N)
  (zk:succ sz=e) :
  F6 m j d (shiftRight d 5) (b8 ws) ls pz l ws (g0 (fun _=>AC) ws)=AB ->
   (j0 m j d AB e sz ls pz ws ws [] 0).any (fun s=>l s.ls s.pz s.ws)=AB:=by
 have zb:ble (sub sz 1) e=AB:=ble_eq.mpr (by change sz - 1<=e;omega);have za:ble sz e=AB:=ble_eq.mpr (by omega);have z2:ble (succ sz) e=AB:=ble_eq.mpr (by omega);have ze:beq sz e=AC:=by cases h:beq sz e with | false=>rfl | true=>have:=beq_eq.mp h;omega
 have zd:beq (succ sz) e=AB:=beq_eq.mpr zk;have zc:beq (succ (succ sz)) e=AC:=by cases h:beq (succ (succ sz)) e with | false=>rfl | true=>have:=beq_eq.mp h;omega
 have v:∀ (ck':N->ac) (q:ac) a b g i f,
   ws=g.reverse++a::(i.reverse++b::f) ->
   i9 ls a.tt b.tt (if q then lor a.tt b.tt else land a.tt b.tt)=AB ->
   (if q then p0 m j d (shiftRight d 5) pz (beq (b8 ws) j) l ws
    a (beq (land (sub pz a.c) d) d) b (beq (land (sub pz b.c) d) d)
    (lor (c7 g) (c7 i)) (c7 f) g i (g0 ck' f) (lor a.tt b.tt)
    else o9 j d (shiftRight d 5) pz (beq (b8 ws) j) l ws
    a (beq (land (sub pz a.c) d) d) b (beq (land (sub pz b.c) d) d)
    (lor (c7 g) (c7 i)) (c7 f) g i (g0 ck' f) (land a.tt b.tt))=AB ->
   (k8 m j d AB e sz ls pz ws a b a.s1 b.s1 (lor (c7 g) (c7 i)) (e8 g i f) f q).any (fun s=>l s.ls s.pz s.ws)=AB:=by
  intro ck' q a b g i f t o h
  cases q<;>(
   simp only[o9,p0,ae,↓reduceIte] at o h;obtain ⟨zl,h⟩:=g4 h;rw[f2,f2,f2,af,af,af] at h;unfold k8
   simp only[ae,↓reduceIte,o,zl,ai,zb,za,z2,ze,zd,zc,
    aj,ak,an,ao,ap,
    k6]
   rcases h with h1 | h2 | h3 | h4
   . obtain ⟨hb,h1⟩:=g4 h1
     first | unfold J4 at h1 | unfold J7 at h1
     obtain ⟨hf,h1⟩:=g4 h1;simp only[k6] at hb
     (first | unfold j6 at h1 | unfold j7 at h1)
     simp only[l4,m9] at h1;simp only[hf,ai,ae,↓reduceIte,aq,m5,m6,af];left;left;left;exact ag.mpr ⟨hb,h1⟩
   . obtain ⟨_,h2⟩:=g4 h2;obtain ⟨hb,h2⟩:=g4 h2;simp only[k6] at hb
     first | unfold C5 at h2 | unfold C6 at h2
     obtain ⟨zh,h2⟩:=g4 h2;obtain ⟨u,h2⟩:=g4 h2;simp only[k6] at u;obtain ⟨r,h2⟩:=g4 h2;obtain ⟨hf,h2⟩:=g4 h2
     (first | unfold j6 at h2 | unfold j7 at h2);simp only[l4,m9] at h2
     simp only[hf,ai,ae,↓reduceIte,aq,m5,m6,af]
     first
     | (have hd:=z6 j (e5 d AC a b) a g i (g0 ck' f);simp only[e5,ae,↓reduceIte,m9] at hd;rw[hd] at r)
     | (have hd:=z6 j (e5 d AB a b) a g i (g0 ck' f);simp only[e5,↓reduceIte,m9] at hd;rw[hd] at r)
     left;left;right;exact ag.mpr ⟨ag.mpr ⟨ag.mpr ⟨zh,hb⟩,u⟩,ag.mpr ⟨r,h2⟩⟩
   . obtain ⟨_,h3⟩:=g4 h3;obtain ⟨hb,h3⟩:=g4 h3;simp only[k6] at hb
     first | unfold C5 at h3 | unfold C6 at h3
     obtain ⟨zg,h3⟩:=g4 h3;obtain ⟨u,h3⟩:=g4 h3;simp only[k6] at u;obtain ⟨r,h3⟩:=g4 h3;obtain ⟨hf,h3⟩:=g4 h3
     (first | unfold j6 at h3 | unfold j7 at h3);simp only[l4,m9] at h3
     simp only[hf,ai,ae,↓reduceIte,aq,m5,m6,af]
     first
     | (have hd:=z6 j (e5 d AC a b) b g i (g0 ck' f);simp only[e5,ae,↓reduceIte,m9] at hd;rw[hd] at r)
     | (have hd:=z6 j (e5 d AB a b) b g i (g0 ck' f);simp only[e5,↓reduceIte,m9] at hd;rw[hd] at r)
     left;right;exact ag.mpr ⟨ag.mpr ⟨ag.mpr ⟨zg,hb⟩,u⟩,ag.mpr ⟨r,h3⟩⟩
   . obtain ⟨zf,h4⟩:=g4 h4;have z1:b8 ws=j:=beq_eq.mp zf
     first | unfold Av at h4 | unfold Ay at h4
     obtain ⟨z0,h4⟩:=g4 h4;obtain ⟨y,h4⟩:=g4 h4;obtain ⟨hf,h4⟩:=g4 h4
     conv at y=>arg 1;arg 1;rw[<- z1]
     (first | unfold j6 at h4 | unfold j7 at h4);simp only[l4,m9] at h4
     simp only[hf,ai,ae,↓reduceIte,aq,m5,m6,af]
     first
     | (have hc:=(O9 (e5 d AC a b) a b g i f).symm;simp only[e5,ae,↓reduceIte] at hc;rw[<- t] at hc;rw[hc] at y)
     | (have hc:=(O9 (e5 d AB a b) a b g i f).symm;simp only[e5,↓reduceIte] at hc;rw[<- t] at hc;rw[hc] at y)
     right;exact ag.mpr ⟨z0,ag.mpr ⟨y,h4⟩⟩)
 let ck (w:N):=beq (land (sub pz w.c) d) d
 have x:∀ (ck':N->ac) (fA fO:N->ac->N->ac->ℕ->ℕ->W N->W N->e0->ℕ->ac),
   (∀ a b p k g i f tt,fA a (ck' a) b (ck' b) p k g i f tt=AB->o9 j d (shiftRight d 5) pz (beq (b8 ws) j) l ws a (ck a) b (ck b) p k g i f tt=AB) ->
   (∀ a b p k g i f tt,fO a (ck' a) b (ck' b) p k g i f tt=AB->p0 m j d (shiftRight d 5) pz (beq (b8 ws) j) l ws a (ck a) b (ck b) p k g i f tt=AB) ->
   x4 ls fA fO (g0 ck' ws)=AB ->
    (j0 m j d AB e sz ls pz ws ws [] 0).any (fun s=>l s.ls s.pz s.ws)=AB:=by
  intro ck' fA fO zn zm z
  rw[P6 ck' ls fA fO
   (fun a b p k _ _ g i f tt=>fA a (ck' a) b (ck' b) p k g i (g0 ck' (m2 f)) tt)
   (fun a b p k _ _ g i f tt=>fO a (ck' a) b (ck' b) p k g i (g0 ck' (m2 f)) tt)
   (fun _ _ _ _ _ _ _=>by simp only[j8])
   (fun _ _ _ _ _ _ _=>by simp only[j8]) ws] at z
  exact Q2 m j d e sz ls pz l ws _ _
   (fun a b g i f t o h=>v ck' AC a b g i f t o (by simpa only[j8,ae,↓reduceIte] using zn a b _ _ g i _ _ h))
   (fun a b g i f t o h=>v ck' AB a b g i f t o (by simpa only[j8,↓reduceIte] using zm a b _ _ g i _ _ h)) z
 unfold F6
 cases n:beq (b8 ws) j
 . rw[v7];dsimp only;rw[Ia]
   cases ws.filter (fun w=>!n0 (xor j (0|||(0&&&g1 ws)|||e6 ws)) w) with
   | nil =>
    rw[R1];exact x ck _ _ (fun _ _ _ _ _ _ _ _=>by rw[n,E6];exact id) (fun _ _ _ _ _ _ _ _=>by rw[n,E8];exact id)
   | cons u1 zj =>
    cases zj with
    | nil =>
     exact x (fun _=>AC) _ _
      (fun a b _ _ _ _ _ _ h=>by rw[n];cases ha:beq a.tt u1.tt<;>cases hb:beq b.tt u1.tt<;>simp only[ha,hb] at h<;>first | (rw[E6] at h;exact h) | (rw[C1] at h;exact Z8 h))
      (fun a b _ _ _ _ _ _ h=>by rw[n];cases ha:beq a.tt u1.tt<;>cases hb:beq b.tt u1.tt<;>simp only[ha,hb] at h<;>first | (rw[E8] at h;exact h) | (rw[C2] at h;exact Aa h))
    | cons u2 zi =>
     cases zi with
     | nil =>
      exact x (fun _=>AC) _ _
       (fun a b _ _ _ _ _ _ h=>by rw[n];cases ha:beq a.tt u1.tt<;>cases hb:beq b.tt u2.tt<;>simp only[ha,hb] at h<;>first | (rw[E6] at h;exact h) | (rw[C1] at h;exact Z8 h))
       (fun a b _ _ _ _ _ _ h=>by rw[n];cases ha:beq a.tt u1.tt<;>cases hb:beq b.tt u2.tt<;>simp only[ha,hb] at h<;>first | (rw[E8] at h;exact h) | (rw[C2] at h;exact Aa h))
     | cons u3 tl3 =>
      rw[Hi];exact x (fun _=>AC) _ _ (fun _ _ _ _ _ _ _ _ h=>by rw[n];rw[C1] at h;exact Z8 h) (fun _ _ _ _ _ _ _ _ h=>by rw[n];rw[C2] at h;exact Aa h)
 . rw[R1];exact x ck _ _ (fun _ _ _ _ _ _ _ _=>by rw[n];exact id) (fun _ _ _ _ _ _ _ _=>by rw[n];exact id)
lemma lJ (l j e d ls pz:ℕ) (k:ℕ->ℕ->W N->ac) (ws:W N) :
  K2 l j e (shiftRight e 5) (b8 ws) ls pz k ws (g0 (fun _=>AC) ws)=AB ->
   (j0 l j e AB d d ls pz ws ws [] 0).any (fun s=>k s.ls s.pz s.ws)=AB:=by
 have u:ble (sub d 1) d=AB:=ble_eq.mpr (by change d - 1<=d;omega);have t:ble d d=AB:=ble_eq.mpr (le_refl _);have r:ble (succ d) d=AC:=by cases h:ble (succ d) d with | false=>rfl | true=>have:=ble_eq.mp h;omega
 have w:beq d d=AB:=beq_eq.mpr rfl;have v:beq (succ d) d=AC:=by cases h:beq (succ d) d with | false=>rfl | true=>have:=beq_eq.mp h;omega
 unfold K2
 cases beq (b8 ws) j
 . intro x
   rw[P6 (fun _=>AC) ls _ _
    (fun a b y p _ _ g i f tt=>I2 j e (shiftRight e 5) pz k ws a b y p g i (g0 (fun _=>AC) (m2 f)) tt)
    (fun a b y p _ _ g i f tt=>I4 l j e (shiftRight e 5) pz k ws a b y p g i (g0 (fun _=>AC) (m2 f)) tt)
    (fun _ _ _ _ _ _ _=>by simp only[j8])
    (fun _ _ _ _ _ _ _=>by simp only[j8]) ws] at x
   refine Q2 l j e d d ls pz k ws _ _ ?_ ?_ x
   all_goals (
    intro a b g i f _ q h;dsimp only[I2,I4] at h;simp only[j8] at h;obtain ⟨hb,h⟩:=g4 h;obtain ⟨z,h⟩:=g4 h;obtain ⟨m,h⟩:=g4 h;obtain ⟨n,h⟩:=g4 h;obtain ⟨hf,h⟩:=g4 h;simp only[k6] at hb m;rw[f2] at m
    (first | unfold j6 at h | unfold j7 at h);simp only[l4,m9] at h
    unfold k8
    simp only[ae,↓reduceIte,q,z,hf,ai,u,t,r,w,v,
     aj,ak,al,an,ao,ap,
     k6,aq,bc,m5,m6,af,bq]
    first
    | (have hd:=O5 j (e5 e AC a b) g i (g0 (fun _=>AC) f);simp only[e5,ae,↓reduceIte,m9] at hd;rw[hd] at n)
    | (have hd:=O5 j (e5 e AB a b) g i (g0 (fun _=>AC) f);simp only[e5,↓reduceIte,m9] at hd;rw[hd] at n)
    left;left;exact ag.mpr ⟨ag.mpr ⟨hb,m⟩,ag.mpr ⟨n,h⟩⟩)
 . rw[R6];unfold Bf;refine Q2 l j e d d ls pz k ws _ _ ?_ ?_
   all_goals (
    intro a b g i f _ q h;dsimp only at h;obtain ⟨z,h⟩:=g4 h;rw[f2,af] at h;unfold k8
    simp only[ae,↓reduceIte,q,z,ai,u,t,r,w,v,
     aj,ak,al,an,ao,ap,
     k6]
    rcases h with h1 | z2
    . obtain ⟨hb,h1⟩:=g4 h1;simp only[k6] at hb;obtain ⟨m,h1⟩:=g4 h1;simp only[k6] at m;obtain ⟨n,h1⟩:=g4 h1;obtain ⟨hf,h1⟩:=g4 h1
      (first | unfold j6 at h1 | unfold j7 at h1);simp only[l4,j8] at h1
      simp only[hf,ai,ae,↓reduceIte,aq,bc,m5,m6,af,bq]
      first
      | (have hd:=P2 j (e5 e AC a b) g i (f9 f);simp only[e5,ae,↓reduceIte,j8] at hd;rw[hd] at n)
      | (have hd:=P2 j (e5 e AB a b) g i (f9 f);simp only[e5,↓reduceIte,j8] at hd;rw[hd] at n)
      rw[f2] at m;left;left;exact ag.mpr ⟨ag.mpr ⟨hb,m⟩,ag.mpr ⟨n,h1⟩⟩
    . rw[f2,af] at z2;rcases z2 with h2 | h3
      . obtain ⟨o,h2⟩:=g4 h2;obtain ⟨z1,h2⟩:=g4 h2;obtain ⟨hf,h2⟩:=g4 h2
        (first | unfold j6 at h2 | unfold j7 at h2);simp only[l4,j8] at h2
        simp only[hf,ai,ae,↓reduceIte,aq,bc,m5,m6,af,bq]
        first
        | (have hc:=(z7 (e5 e AC a b) a g i f).symm;simp only[e5,ae,↓reduceIte] at hc;rw[hc] at o)
        | (have hc:=(z7 (e5 e AB a b) a g i f).symm;simp only[e5,↓reduceIte] at hc;rw[hc] at o)
        left;right;exact ag.mpr ⟨z1,ag.mpr ⟨o,h2⟩⟩
      . obtain ⟨o,h3⟩:=g4 h3;obtain ⟨z0,h3⟩:=g4 h3;obtain ⟨hf,h3⟩:=g4 h3
        (first | unfold j6 at h3 | unfold j7 at h3);simp only[l4,j8] at h3
        simp only[hf,ai,ae,↓reduceIte,aq,bc,m5,m6,af,bq]
        first
        | (have hc:=(z7 (e5 e AC a b) b g i f).symm;simp only[e5,ae,↓reduceIte] at hc;rw[hc] at o)
        | (have hc:=(z7 (e5 e AB a b) b g i f).symm;simp only[e5,↓reduceIte] at hc;rw[hc] at o)
        right;exact ag.mpr ⟨z0,ag.mpr ⟨o,h3⟩⟩)
lemma lL (m n f d sz ls pz:ℕ) (k:ℕ->ℕ->W N->ac) (ws:W N)
  (hsz:succ sz < d) :
  K3 m n f (shiftRight f 5) ls pz (beq (succ (succ sz)) d) k ws (f9 ws)=AB ->
   (j0 m n f AB d sz ls pz ws ws [] 0).any (fun s=>k s.ls s.pz s.ws)=AB:=by
 have u:ble (sub sz 1) d=AB:=ble_eq.mpr (by change sz - 1<=d;omega);have t:ble sz d=AB:=ble_eq.mpr (by omega);have r:ble (succ sz) d=AB:=ble_eq.mpr (by omega);have w:beq sz d=AC:=by cases h:beq sz d with | false=>rfl | true=>have:=beq_eq.mp h;omega
 have v:beq (succ sz) d=AC:=by cases h:beq (succ sz) d with | false=>rfl | true=>have:=beq_eq.mp h;omega
 have o:∀ (l:ac) a b i j e,
   ws=i.reverse++a::(j.reverse++b::e) ->
   i9 ls a.tt b.tt (if l then lor a.tt b.tt else land a.tt b.tt)=AB ->
   A3 m n f d sz pz k ws l a b i j e=AB ->
   (k8 m n f AB d sz ls pz ws a b a.s1 b.s1 (lor (c7 i) (c7 j)) (e8 i j e) e l).any (fun s=>k s.ls s.pz s.ws)=AB:=by
  intro l a b i j e _ g h
  cases l<;>(
   simp only[A3,ae,↓reduceIte] at g h;rw[f8] at h;obtain ⟨z,h⟩:=g4 h;rw[f8,f8,f8,f8,f2,f2,f2,af,af,af] at h;unfold k8
   simp only[ae,↓reduceIte,g,z,ai,u,t,r,w,v,
    aj,ak,an,ao,ap,
    k6]
   rcases h with h1 | h2 | h3 | h4
   . obtain ⟨hb,h1⟩:=g4 h1;obtain ⟨hf,h1⟩:=g4 h1;simp only[k6] at hb;rw[f8,f8] at h1;(first | unfold j6 at h1 | unfold j7 at h1);simp only[l4,j8] at h1;simp only[hf,ai,ae,↓reduceIte,aq,m5,m6,af];left;left;left;exact ag.mpr ⟨hb,h1⟩
   . obtain ⟨hb,h2⟩:=g4 h2;simp only[k6] at hb;rw[f8] at h2;obtain ⟨y,h2⟩:=g4 h2;obtain ⟨hf,h2⟩:=g4 h2;rw[f8,f8] at h2;(first | unfold j6 at h2 | unfold j7 at h2);simp only[l4,j8] at h2;simp only[hf,ai,ae,↓reduceIte,aq,m5,m6,af];left;left;right;exact ag.mpr ⟨ag.mpr ⟨y,hb⟩,h2⟩
   . obtain ⟨hb,h3⟩:=g4 h3;simp only[k6] at hb;rw[f8] at h3;obtain ⟨x,h3⟩:=g4 h3;obtain ⟨hf,h3⟩:=g4 h3;rw[f8,f8] at h3;(first | unfold j6 at h3 | unfold j7 at h3);simp only[l4,j8] at h3;simp only[hf,ai,ae,↓reduceIte,aq,m5,m6,af];left;right;exact ag.mpr ⟨ag.mpr ⟨x,hb⟩,h3⟩
   . rw[f8] at h4;obtain ⟨q,h4⟩:=g4 h4;obtain ⟨hf,h4⟩:=g4 h4;rw[f8,f8] at h4;(first | unfold j6 at h4 | unfold j7 at h4);simp only[l4,j8] at h4;simp only[hf,ai,ae,↓reduceIte,aq,m5,m6,af];right;rw[ah];refine ⟨q,?_⟩
     cases hc:beq (succ (succ sz)) d
     . simp only[hc,ae,↓reduceIte] at h4 ⊢;exact h4
     . simp only[hc,↓reduceIte] at h4 ⊢;obtain ⟨z0,h4⟩:=g4 h4;exact ag.mpr ⟨z0,h4⟩)
 unfold K3
 exact Q2 m n f d sz ls pz k ws _ _
  (fun a b i j e p g h=>o AC a b i j e p g (by simpa only[A3,f8,ae,↓reduceIte] using h))
  (fun a b i j e p g h=>o AB a b i j e p g (by simpa only[A3,f8,↓reduceIte] using h))
lemma kZ (f i m g e k2:ℕ) (p:ac×j4) :
  l6 f i m g e (succ (succ (succ k2))) p.1 p.2.ls p.2.pz p.2.ws=AB ->
   (v9 i p.2.ws||(w3 f g e (succ (succ k2)) p).any
    (fun q=>l6 f i m g e (succ (succ k2)) q.1 q.2.ls q.2.pz q.2.ws))=AB:=by
 cases s:p.1
 . unfold l6 w3;simp only[s,ae,↓reduceIte,aj,an,P5];unfold R2;simp only[f2,R5,m7,af];intro h;rcases h with hg | d
   . exact inl hg
   . right;obtain ⟨r,d⟩:=g4 d;obtain ⟨o,d⟩:=g4 d;simp only[o,↓reduceIte,AP,bs]
     cases n:beq (i3 p.2.ws) (succ (succ (succ (succ k2))))
     . rw[n] at d
       have w:i3 p.2.ws<=succ (succ (succ k2)):=by
        have h1:=ble_eq.mp r
        have hne:i3 p.2.ws≠succ (succ (succ (succ k2))):=fun he=>by
         rw[beq_eq.mpr he] at n;cases n
        omega
       rw[Ht f g e (succ (succ (succ k2))) (i3 p.2.ws) p.2.ls p.2.pz _ p.2.ws w] at d;exact d
     . rw[n] at d;rw[beq_eq.mp n];rw[P9 f g e (succ (succ (succ k2))) p.2.ls p.2.pz _ p.2.ws] at d;exact d
 . unfold l6 w3;simp only[s,↓reduceIte,ai,ao,P5];unfold R7;simp only[f2,R5,R6,Hz,m7,af];intro h;rcases h with hg | d
   . exact inl hg
   . right;obtain ⟨r,d⟩:=g4 d;have hle_all:i3 p.2.ws<=succ (succ (succ (succ k2))):=ble_eq.mp r
     cases j:beq (i3 p.2.ws) (succ (succ (succ (succ k2))))
     . rw[j] at d;simp only[↓reduceIte,ae,aq,AP,bs,af]
       have hneT:i3 p.2.ws≠succ (succ (succ (succ k2))):=fun he=>by
        rw[beq_eq.mpr he] at j;cases j
       cases l:beq (i3 p.2.ws) (succ (succ (succ k2)))
       . rw[l] at d
         have hne0:i3 p.2.ws≠succ (succ (succ k2)):=fun he=>by
          rw[beq_eq.mpr he] at l;cases l
         cases k:beq (succ (i3 p.2.ws)) (succ (succ (succ k2)))
         . rw[k] at d;rw[af] at d
           have hne1:succ (i3 p.2.ws)≠succ (succ (succ k2)):=fun he=>by
            rw[beq_eq.mpr he] at k;cases k
           have v:succ (i3 p.2.ws) < succ (succ (succ k2)):=by omega
           rcases d with hb | hu
           . left;exact lL f g e (succ (succ (succ k2))) (i3 p.2.ws) p.2.ls p.2.pz _ p.2.ws v hb
           . right;exact At f g e (d0 AC p.2.ws) (succ (succ (succ k2))) (i3 p.2.ws) p.2.ls p.2.pz AB _ p.2.ws (by omega) (ble_eq.mpr (by omega)).symm p.2.ws [] hu
         . rw[k] at d;rw[af] at d;have t:succ (i3 p.2.ws)=succ (succ (succ k2)):=beq_eq.mp k;rcases d with hb | hu
           . left;exact lK f g e (succ (succ (succ k2))) (i3 p.2.ws) p.2.ls p.2.pz _ p.2.ws t (by simpa[m7] using hb)
           . right;exact At f g e (d0 AC p.2.ws) (succ (succ (succ k2))) (i3 p.2.ws) p.2.ls p.2.pz AB _ p.2.ws (by omega) (ble_eq.mpr (by omega)).symm p.2.ws [] hu
       . rw[l] at d;rw[af] at d;have u:i3 p.2.ws=succ (succ (succ k2)):=beq_eq.mp l;rcases d with hb | hu
         . left;rw[u];exact lJ f g e (succ (succ (succ k2))) p.2.ls p.2.pz _ p.2.ws (by simpa[m7] using hb)
         . right
           have y:AC=ble (succ (i3 p.2.ws)) (succ (succ (succ k2))):=by
            cases x:ble (succ (i3 p.2.ws)) (succ (succ (succ k2))) with
            | false=>rfl
            | true=>have:=ble_eq.mp x;omega
           exact At f g e (d0 AC p.2.ws) (succ (succ (succ k2))) (i3 p.2.ws) p.2.ls p.2.pz AC _ p.2.ws (by omega) y p.2.ws [] hu
     . rw[j] at d;obtain ⟨o,d⟩:=g4 d;simp only[o,↓reduceIte,AP,bs];rw[beq_eq.mp j];rw[P9 f g e (succ (succ (succ k2))) p.2.ls p.2.pz _ p.2.ws] at d;exact d
lemma iE (f d g i e k2:ℕ) (ps:W (ac×j4))
  (k:ps.all (fun p=>!v9 d p.2.ws)=AB)
  (j:(ps.flatMap (w3 f i e (succ (succ k2)))).all
   (fun q=>!l6 f d g i e (succ (succ k2)) q.1 q.2.ls q.2.pz q.2.ws)=AB) :
  ps.all (fun p=>!l6 f d g i e (succ (succ (succ k2))) p.1 p.2.ls p.2.pz p.2.ws)=AB:=by
 rw[bt] at k j ⊢;intro p hp;have hg:v9 d p.2.ws=AC:=by simpa using k p hp
 rw[cj]
 cases h:l6 f d g i e (succ (succ (succ k2))) p.1 p.2.ls p.2.pz p.2.ws
 . rfl
 . exfalso;have l:=kZ f d g i e k2 p h;rw[hg,ao,bz] at l;obtain ⟨q,hq,m⟩:=l;have hm:q ∈ ps.flatMap (w3 f i e (succ (succ k2))):=List.mem_flatMap.mpr ⟨p,hp,hq⟩;have:=j q hm;simp[m] at this
lemma Hb (g d f h e k2:ℕ) (rs:W j4)
  (j:rs.all (fun s=>!v9 d s.ws)=AB)
  (i:(rs.flatMap (fun s=>w3 g h e (succ (succ k2)) (AB,s))).all
   (fun q=>!l6 g d f h e (succ (succ k2)) q.1 q.2.ls q.2.pz q.2.ws)=AB) :
  rs.all (fun s=>!l6 g d f h e (succ (succ (succ k2))) AB s.ls s.pz s.ws)=AB:=by
 have h1:=iE g d f h e k2 (rs.map (fun s=>(AB,s)))
  (by simpa[List.all_map,Function.comp] using j)
  (by simpa[List.flatMap_map,Function.comp] using i)
 simpa[List.all_map,Function.comp] using h1
def g6 (ws:W N):ℕ:=AE (motive:=fun _=>ℕ) 0 (fun x _ ih=>add x.c ih) ws
def y3 (f d e k:ℕ) (l:W N):ac:=!l.isEmpty&&ble l.length (k+1)&&beq (land (sub e (g6 l)) d) d&&beq (d0 (!beq l.length (k+1)) l) f&&(if beq l.length k then l9 f l else AB)
end FastEval
section Soundness
def J9 (x L:ℕ) (P:ℕ->Prop):Prop:=x < 64^L/\∀ l < L,c9 x l<=1/\(c9 x l=1->P l)
structure e4 (M:ℕ) (pairs:W (ℕ×ℕ)) (lanes:W (ℕ×ℕ)) (w:N):Prop where
 sub:w.tt&&&M=w.tt
 hlo:w.lo=t0 pairs w.tt
 hhi:w.hi=r9 pairs w.tt
 hs1:w.s1=w.lo^^^w.hi
 hs0:w.s0=w.lo&&&w.s1
 ha0:w.a0=w.s1^^^w.s0
 ha:J9 w.a lanes.length (fun l=>w.tt&&&(lanes.getD l (0,0)).1=0)
 hb:J9 w.b lanes.length (fun l=>w.tt&&&(lanes.getD l (0,0)).1=(lanes.getD l (0,0)).1)
 hc:w.c=w.a|||w.b
 hnc:w.nc=n9 lanes.length^^^w.c
lemma n5 {M:ℕ} {e:W (ℕ×ℕ)} {d:W (ℕ×ℕ)} {w:N}
  (hw:e4 M e d w) :
  J9 w.c d.length (fun l=>g7 (d.getD l (0,0)).1 w.tt=AB):=by
 refine ⟨hw.hc ▸ u0 hw.ha.1 hw.hb.1,fun l hl=>?_⟩;rw[hw.hc,p5];have ⟨i,h⟩:=hw.ha.2 l hl;have ⟨g,f⟩:=hw.hb.2 l hl;obtain ⟨h1,h2⟩:=Bg i g;refine ⟨h1,fun he=>(v5 _ _).mpr ?_⟩;rcases h2 he with ha | hb
 . exact inl (h ha)
 . exact inr (f hb)
lemma n4 {M:ℕ} {d:W (ℕ×ℕ)} {e:W (ℕ×ℕ)} {w:N}
  (hw:e4 M d e w) (r:ℕ) :
  w.s0.testBit r=if h:r < d.length then (w.tt.testBit d[r].1&&!w.tt.testBit d[r].2) else AC:=by
 rw[hw.hs0,hw.hs1,hw.hlo,hw.hhi,ar,ay,u5,u4];split_ifs with hr
 . cases w.tt.testBit d[r].1<;>cases w.tt.testBit d[r].2<;>rfl
 . rfl
lemma n1 {M:ℕ} {d:W (ℕ×ℕ)} {e:W (ℕ×ℕ)} {w:N}
  (hw:e4 M d e w) (r:ℕ) :
  w.s1.testBit r=if h:r < d.length then (w.tt.testBit d[r].1 != w.tt.testBit d[r].2) else AC:=by
 rw[hw.hs1,hw.hlo,hw.hhi,ay,u5,u4];split_ifs with hr
 . cases w.tt.testBit d[r].1<;>cases w.tt.testBit d[r].2<;>rfl
 . rfl
lemma w8 {M:ℕ} {d:W (ℕ×ℕ)} {e:W (ℕ×ℕ)} {w:N}
  (hw:e4 M d e w) (r:ℕ) :
  w.a0.testBit r=if h:r < d.length then (!w.tt.testBit d[r].1&&w.tt.testBit d[r].2) else AC:=by
 rw[hw.ha0,hw.hs0,hw.hs1,hw.hlo,hw.hhi,ay,ar,ay,u5,u4];split_ifs with hr
 . cases w.tt.testBit d[r].1<;>cases w.tt.testBit d[r].2<;>rfl
 . rfl
lemma kF {M:ℕ} {d:W (ℕ×ℕ)} {e:W (ℕ×ℕ)} {w:N}
  (hw:e4 M d e w):w.s0|||w.a0=w.s1:=by
 rw[hw.ha0,hw.hs0];apply aw;intro r;simp only[au,ay,ar]
 cases w.lo.testBit r<;>cases w.s1.testBit r<;>rfl
lemma lZ {M:ℕ} {e:W (ℕ×ℕ)} {d:W (ℕ×ℕ)} {a b:N}
  (ha:e4 M e d a) (hb:e4 M e d b) :
  let tt:=a.tt&&&b.tt
  let lo:=a.lo&&&b.lo
  let hi:=a.hi&&&b.hi
  let s1:=lo^^^hi
  let s0:=lo&&&s1
  let a0:=s1^^^s0
  let xa:=a.a|||b.a
  let xb:=a.b&&&b.b
  let xc:=xa|||xb
  e4 M e d ⟨tt,lo,hi,s0,s1,a0,xa,xb,xc,n9 d.length^^^xc⟩:=by
 refine ⟨?_,?_,?_,rfl,rfl,rfl,?_,?_,rfl,rfl⟩
 . rw[t6,ha.sub,hb.sub]
 . rw[ha.hlo,hb.hlo,lV]
 . rw[ha.hhi,hb.hhi,lT]
 . refine ⟨u0 ha.ha.1 hb.ha.1,fun l hl=>?_⟩;rw[p5];have ⟨u1,uP⟩:=ha.ha.2 l hl;have ⟨v1,vP⟩:=hb.ha.2 l hl;obtain ⟨h1,h2⟩:=Bg u1 v1;refine ⟨h1,fun he=>?_⟩;dsimp only;rw[t6];rcases h2 he with h | h
   . rw[uP h,Nat.zero_and]
   . rw[vP h,Nat.and_zero]
 . refine ⟨v3 ha.hb.1,fun l hl=>?_⟩;rw[v6];have ⟨u1,uP⟩:=ha.hb.2 l hl;have ⟨v1,vP⟩:=hb.hb.2 l hl;obtain ⟨h1,h2⟩:=R4 u1 v1;refine ⟨h1,fun he=>?_⟩;dsimp only;rw[t6,uP (h2 he).1,vP (h2 he).2,cm]
lemma mL {M:ℕ} {e:W (ℕ×ℕ)} {d:W (ℕ×ℕ)} {a b:N}
  (ha:e4 M e d a) (hb:e4 M e d b) :
  let tt:=a.tt|||b.tt
  let lo:=a.lo|||b.lo
  let hi:=a.hi|||b.hi
  let s1:=lo^^^hi
  let s0:=lo&&&s1
  let a0:=s1^^^s0
  let xa:=a.a&&&b.a
  let xb:=a.b|||b.b
  let xc:=xa|||xb
  e4 M e d ⟨tt,lo,hi,s0,s1,a0,xa,xb,xc,n9 d.length^^^xc⟩:=by
 refine ⟨?_,?_,?_,rfl,rfl,rfl,?_,?_,rfl,rfl⟩
 . rw[u6,ha.sub,hb.sub]
 . rw[ha.hlo,hb.hlo,mJ]
 . rw[ha.hhi,hb.hhi,mB]
 . refine ⟨v3 ha.ha.1,fun l hl=>?_⟩;rw[v6];have ⟨u1,uP⟩:=ha.ha.2 l hl;have ⟨v1,vP⟩:=hb.ha.2 l hl;obtain ⟨h1,h2⟩:=R4 u1 v1;refine ⟨h1,fun he=>?_⟩;dsimp only;rw[u6,uP (h2 he).1,vP (h2 he).2];rfl
 . refine ⟨u0 ha.hb.1 hb.hb.1,fun l hl=>?_⟩;rw[p5];have ⟨u1,uP⟩:=ha.hb.2 l hl;have ⟨v1,vP⟩:=hb.hb.2 l hl;obtain ⟨h1,h2⟩:=Bg u1 v1;refine ⟨h1,fun he=>?_⟩;dsimp only;rw[u6];rcases h2 he with h | h
   . rw[uP h,bl,z8 (by rw[bn,cm])]
   . rw[vP h,z8 (by rw[bn,cm])]
lemma mA {M:ℕ} {d:W (ℕ×ℕ)} {e:W (ℕ×ℕ)} {a:N}
  (j:∀ pq ∈ d,M.testBit pq.1=AB/\M.testBit pq.2=AB)
  (f:∀ p ∈ e,p.1&&&M=p.1)
  (ha:e4 M d e a) :
  let k:=2^d.length - 1
  let lo:=k^^^a.lo
  let hi:=k^^^a.hi
  e4 M d e ⟨M^^^a.tt,lo,hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 . apply aw;intro r;have i:=congrArg (fun n=>n.testBit r) ha.sub;simp only[ar,ay] at i ⊢;revert i;cases M.testBit r<;>cases a.tt.testBit r<;>simp
 . rw[ha.hlo,lW (fun pq h=>(j pq h).1)]
 . rw[ha.hhi,lU (fun pq h=>(j pq h).2)]
 . rw[ha.hs1];apply aw;intro r;simp only[ay]
   cases (2^d.length - 1).testBit r<;>cases a.lo.testBit r<;>cases a.hi.testBit r<;>rfl
 . rw[ha.ha0,ha.hs0,ha.hs1,ha.hlo,ha.hhi];apply aw;intro r;simp only[ar,ay,ax,u5,u4]
   by_cases hr:r < d.length
   . simp only[hr,↓reduceDIte,decide_true]
     cases a.tt.testBit d[r].1<;>cases a.tt.testBit d[r].2<;>rfl
   . simp[hr]
 . rw[ha.ha0];apply aw;intro r;simp only[ay]
   cases a.s1.testBit r<;>cases a.s0.testBit r<;>rfl
 . refine ⟨ha.hb.1,fun l hl=>?_⟩;obtain ⟨h1,hP⟩:=ha.hb.2 l hl;refine ⟨h1,fun he=>?_⟩
   have g:e.getD l (0,0) ∈ e:=by
    rw[cw,cx hl];exact cc hl
   dsimp only;rw[I7 (f _ g),hP he,Nat.xor_self]
 . refine ⟨ha.ha.1,fun l hl=>?_⟩;obtain ⟨h1,hP⟩:=ha.ha.2 l hl;refine ⟨h1,fun he=>?_⟩
   have g:e.getD l (0,0) ∈ e:=by
    rw[cw,cx hl];exact cc hl
   dsimp only;rw[I7 (f _ g),hP he,Nat.xor_zero]
 . rw[ha.hc,bl]
 . exact ha.hnc
lemma kQ {M:ℕ} {o:W (ℕ×ℕ)} {e:W (ℕ×ℕ)} {a b:N} {pz:ℕ}
  (z0:∀ p ∈ e,p.1≠0)
  (ha:e4 M o e a) (hb:e4 M o e b)
  (m:pz < 64^e.length)
  (g:∀ l < e.length,32<=c9 pz l)
  (v:∀ l < e.length,c9 pz l<=62)
  (r:ac) :
  (if r then sub pz (lor (land a.b b.nc) (land b.b a.nc))
   else sub pz (lor (land a.a b.nc) (land b.a a.nc))) =
  (pz+(a.c&&&b.c)) - ((if r then a.a&&&b.a else a.a|||b.a)|||(if r then a.b|||b.b else a.b&&&b.b)):=by
 have n:∀ (w:N),e4 M o e w->∀ l < e.length,¬(c9 w.a l=1/\c9 w.b l=1):=by
  intro w hw l hl ⟨h1,h2⟩
  have z1:e.getD l (0,0) ∈ e:=by
   rw[cw,cx hl];exact cc hl
  have h0:=(hw.ha.2 l hl).2 h1;have hM:=(hw.hb.2 l hl).2 h2;exact z0 _ z1 (hM.symm.trans h0)
 have hnc_lt_a:a.nc < 64^e.length:=ha.hnc ▸ Hy (Al _) (n5 ha).1;have hnc_lt_b:b.nc < 64^e.length:=hb.hnc ▸ Hy (Al _) (n5 hb).1;have x:a.c < 64^e.length:=(n5 ha).1;have hbc_lt:b.c < 64^e.length:=(n5 hb).1
 have j:=Ab e.length pz (a.c&&&b.c) m (v3 x) (fun l hl=>by
  rw[v6];have:=v l hl;have:=((n5 ha).2 l hl).1;have:=((n5 hb).2 l hl).1;have:=(R4 (by omega:c9 a.c l<=1) (by omega:c9 b.c l<=1)).1;omega)
 cases r<;>simp only[↓reduceIte,ae,i8,j2]
 . set d:=(a.a&&&b.nc)|||(b.a&&&a.nc)
   set zc:=(a.a|||b.a)|||(a.b&&&b.b)
   have q:d < 64^e.length:=u0 (v3 ha.ha.1) (v3 hb.ha.1);have k:zc < 64^e.length:=u0 (u0 ha.ha.1 hb.ha.1) (v3 ha.hb.1)
   have f:∀ l < e.length,c9 d l<=1/\c9 d l+c9 (a.c&&&b.c) l=c9 zc l:=by
    intro l hl;have h1:=(ha.ha.2 l hl).1;have h2:=(ha.hb.2 l hl).1;have h3:=(hb.ha.2 l hl).1;have h4:=(hb.hb.2 l hl).1;have h5:=n a ha l hl;have h6:=n b hb l hl;have u:=kH h1 h2 h3 h4 h5 h6
    have t:c9 a.nc l=1^^^(c9 a.a l|||c9 a.b l):=by
     rw[ha.hnc,ha.hc,J3,H9 _ _ hl,p5]
    have s:c9 b.nc l=1^^^(c9 b.a l|||c9 b.b l):=by
     rw[hb.hnc,hb.hc,J3,H9 _ _ hl,p5]
    have z:c9 a.c l=c9 a.a l|||c9 a.b l:=by rw[ha.hc,p5]
    have y:c9 b.c l=c9 b.a l|||c9 b.b l:=by rw[hb.hc,p5]
    simpa[d,zc,p5,v6,t,s,z,y] using u
   have i:=m3 e.length pz d m q (fun l hl=>by
    have:=g l hl;have:=(f l hl).1;omega)
   have h:=m3 e.length (pz+(a.c&&&b.c)) zc j.1 k (fun l hl=>by
    rw[j.2 l hl];have:=g l hl;have:=(f l hl).1;have:=(f l hl).2;omega)
   exact Hk e.length _ _ i.1 h.1 (fun l hl=>by
    change c9 (pz - d) l=c9 (pz+(a.c&&&b.c) - zc) l;rw[i.2 l hl,h.2 l hl,j.2 l hl];have:=g l hl;have:=(f l hl).1;have:=(f l hl).2;omega)
 . set d:=(a.b&&&b.nc)|||(b.b&&&a.nc)
   set zc:=(a.a&&&b.a)|||(a.b|||b.b)
   have q:d < 64^e.length:=u0 (v3 ha.hb.1) (v3 hb.hb.1);have k:zc < 64^e.length:=u0 (v3 ha.ha.1) (u0 ha.hb.1 hb.hb.1)
   have f:∀ l < e.length,c9 d l<=1/\c9 d l+c9 (a.c&&&b.c) l=c9 zc l:=by
    intro l hl;have h1:=(ha.ha.2 l hl).1;have h2:=(ha.hb.2 l hl).1;have h3:=(hb.ha.2 l hl).1;have h4:=(hb.hb.2 l hl).1;have h5:=n a ha l hl;have h6:=n b hb l hl;have u:=kO h1 h2 h3 h4 h5 h6
    have t:c9 a.nc l=1^^^(c9 a.a l|||c9 a.b l):=by
     rw[ha.hnc,ha.hc,J3,H9 _ _ hl,p5]
    have s:c9 b.nc l=1^^^(c9 b.a l|||c9 b.b l):=by
     rw[hb.hnc,hb.hc,J3,H9 _ _ hl,p5]
    have z:c9 a.c l=c9 a.a l|||c9 a.b l:=by rw[ha.hc,p5]
    have y:c9 b.c l=c9 b.a l|||c9 b.b l:=by rw[hb.hc,p5]
    simpa[d,zc,p5,v6,t,s,z,y] using u
   have i:=m3 e.length pz d m q (fun l hl=>by
    have:=g l hl;have:=(f l hl).1;omega)
   have h:=m3 e.length (pz+(a.c&&&b.c)) zc j.1 k (fun l hl=>by
    rw[j.2 l hl];have:=g l hl;have:=(f l hl).1;have:=(f l hl).2;omega)
   exact Hk e.length _ _ i.1 h.1 (fun l hl=>by
    change c9 (pz - d) l=c9 (pz+(a.c&&&b.c) - zc) l;rw[i.2 l hl,h.2 l hl,j.2 l hl];have:=g l hl;have:=(f l hl).1;have:=(f l hl).2;omega)
lemma iJ {M:ℕ} {e:W (ℕ×ℕ)} {d:W (ℕ×ℕ)} {a b:N}
  (ha:e4 M e d a) (hb:e4 M e d b) (f:ac) :
  ∀ l < d.length,
   let za:=if f then a.a&&&b.a else a.a|||b.a
   let zb:=if f then a.b|||b.b else a.b&&&b.b
   let zc:=za|||zb
   c9 (a.c&&&b.c) l<=c9 zc l:=by
 intro l hl;have h1:=(ha.ha.2 l hl).1;have h2:=(ha.hb.2 l hl).1;have h3:=(hb.ha.2 l hl).1;have h4:=(hb.hb.2 l hl).1;rw[ha.hc,hb.hc]
 cases f<;>simp only[↓reduceIte,ae,v6,p5]
 . exact iZ h1 h2 h3 h4
 . exact jL h1 h2 h3 h4
lemma lP (M p q a b z:ℕ) (hz:z ∈ f1 M a b)
  (hd:z.testBit p≠z.testBit q) :
  a.testBit p≠a.testBit q\/b.testBit p≠b.testBit q:=by
 simp only[f1,bi,bh,bj] at hz
 rcases hz.1 with rfl | rfl<;>revert hd <;>
  simp only[ar,au] <;>
  cases a.testBit p<;>cases a.testBit q<;>cases b.testBit p<;>cases b.testBit q<;>simp
lemma lY (M p q:ℕ) (hp:M.testBit p=AB) (hq:M.testBit q=AB)
  (a z:ℕ) (hz:z ∈ g8 M a) (hd:z.testBit p≠z.testBit q) :
  a.testBit p≠a.testBit q:=by
 simp only[g8,bi,bj] at hz;rcases hz with ⟨rfl,_⟩;revert hd;simp only[ay,hp,hq]
 cases a.testBit p<;>cases a.testBit q<;>simp
lemma F1 (M p q a b z:ℕ) (hz:z ∈ f1 M a b)
  (hd:z.testBit p=AB/\z.testBit q=AC) :
  (a.testBit p=AB/\a.testBit q=AC)\/(b.testBit p=AB/\b.testBit q=AC):=by
 simp only[f1,bi,bh,bj] at hz
 rcases hz.1 with rfl | rfl<;>revert hd <;>
  simp only[ar,au] <;>
  cases a.testBit p<;>cases a.testBit q<;>cases b.testBit p<;>cases b.testBit q<;>simp
lemma lG (M p q a b z:ℕ) (hz:z ∈ f1 M a b)
  (hd:z.testBit p=AC/\z.testBit q=AB) :
  (a.testBit p=AC/\a.testBit q=AB)\/(b.testBit p=AC/\b.testBit q=AB):=by
 simp only[f1,bi,bh,bj] at hz
 rcases hz.1 with rfl | rfl<;>revert hd <;>
  simp only[ar,au] <;>
  cases a.testBit p<;>cases a.testBit q<;>cases b.testBit p<;>cases b.testBit q<;>simp
lemma E0 {M f:ℕ} {e:W (ℕ×ℕ)} {i:W (ℕ×ℕ)}
  (hp:∀ pq ∈ e,M.testBit pq.1=AB/\f.testBit pq.1=AB /\
            M.testBit pq.2=AB/\f.testBit pq.2=AC)
  {nu:ℕ} {zs:W ℕ} {ws:W N} (k:∀ w ∈ ws,e4 M e i w)
  (h:j5 (f1 M) (g8 M) f nu zs (ws.map N.tt).toFinset) :
  d0 AB ws=2^e.length - 1:=by
 apply aw;intro r;rw[m4,ax]
 by_cases hr:r < e.length
 . simp only[hr,decide_true,bz];have g:=hp _ (cc hr);have l:f.testBit e[r].1≠f.testBit e[r].2:=by simp[g.2.1,g.2.2.2]
   obtain ⟨t,ht,hd⟩:=hW (fun w=>w.testBit e[r].1≠w.testBit e[r].2)
    l (lP M e[r].1 e[r].2) (lY M e[r].1 e[r].2 g.1 g.2.2.1) h
   obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp ht);refine ⟨w,hw,?_⟩;change w.s1.testBit r=AB;rw[n1 (k w hw)];simp[hr,hd]
 . simp only[hr,decide_false]
   cases h1:ws.any (fun w=>(f0 AB w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,hw,j⟩:=bz.mp h1;change w.s1.testBit r=AB at j;rw[n1 (k w hw)] at j;simp[hr] at j
lemma Af {M e:ℕ} {d:W (ℕ×ℕ)} {f:W (ℕ×ℕ)}
  (hp:∀ pq ∈ d,M.testBit pq.1=AB/\e.testBit pq.1=AB /\
            M.testBit pq.2=AB/\e.testBit pq.2=AC)
  {zs:W ℕ} {ws:W N} (i:∀ w ∈ ws,e4 M d f w)
  (h:j5 (f1 M) (g8 M) e 0 zs (ws.map N.tt).toFinset) :
  d0 AC ws=2^d.length - 1:=by
 apply aw;intro r;rw[m4,ax]
 by_cases hr:r < d.length
 . simp only[hr,decide_true,bz];have j:=hp _ (cc hr);have k:e.testBit d[r].1=AB/\e.testBit d[r].2=AC:=⟨j.2.1,j.2.2.2⟩
   obtain ⟨t,ht,hd⟩:=hX (fun w=>w.testBit d[r].1=AB/\w.testBit d[r].2=AC)
    k (F1 M d[r].1 d[r].2) h
   obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp ht);refine ⟨w,hw,?_⟩;change w.s0.testBit r=AB;rw[n4 (i w hw)];simp[hr,hd.1,hd.2]
 . simp only[hr,decide_false]
   cases h1:ws.any (fun w=>(f0 AC w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,hw,g⟩:=bz.mp h1;change w.s0.testBit r=AB at g;rw[n4 (i w hw)] at g;simp[hr] at g
lemma C3 {M e:ℕ} {d:W (ℕ×ℕ)} {g:W (ℕ×ℕ)}
  (hp:∀ pq ∈ d,M.testBit pq.1=AB/\e.testBit pq.1=AB /\
            M.testBit pq.2=AB/\e.testBit pq.2=AC)
  {k nu:ℕ} {zs:W ℕ} {ws:W N} (n:(ws.map N.tt).Nodup)
  (l:∀ w ∈ ws,e4 M d g w)
  (h:j5 (f1 M) (g8 M) e nu zs (ws.map N.tt).toFinset)
  (hle:zs.length<=k) (hc:ws.length=k+1) :
  d0 AC ws=2^d.length - 1:=by
 have f:=o7 h;rw[bR n,cb,hc] at f;have j:zs.length=k:=by omega
 apply aw;intro r;rw[m4,ax]
 by_cases hr:r < d.length
 . simp only[hr,decide_true,bz];have m:=hp _ (cc hr);have o:e.testBit d[r].1=AB/\e.testBit d[r].2=AC:=⟨m.2.1,m.2.2.2⟩
   obtain ⟨t,ht,hd⟩:=Ae (fun w=>w.testBit d[r].1=AB/\w.testBit d[r].2=AC)
    o (F1 M d[r].1 d[r].2) h (by rw[bR n,cb,hc,j])
   obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp ht);refine ⟨w,hw,?_⟩;change w.s0.testBit r=AB;rw[n4 (l w hw)];simp[hr,hd.1,hd.2]
 . simp only[hr,decide_false]
   cases h1:ws.any (fun w=>(f0 AC w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,hw,i⟩:=bz.mp h1;change w.s0.testBit r=AB at i;rw[n4 (l w hw)] at i;simp[hr] at i
lemma Z5 {M j:ℕ} {d:W (ℕ×ℕ)}
  (hp:∀ pq ∈ d,M.testBit pq.1=AB/\j.testBit pq.1=AB /\
            M.testBit pq.2=AB/\j.testBit pq.2=AC) :
  ∀ (zs:W ℕ) (nu:ℕ) (s:ad ℕ),j5 (f1 M) (g8 M) j nu zs s->s.card=zs.length ->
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
  . have q:z ∉ e:=fun hm=>y (hs ▸ bw _ hm);have l:=o7 t;rw[bv q] at l;have hs':s=insert a (insert b e):=by rw[hs];ext x;simp
    by_cases m:a ∈ e\/b ∈ e
    . have hrc:e.card >= zs.length:=by
       rw[hs'] at hc;simp only[bg] at hc;rcases m with ha' | hb'
       . rw[BN,AJ ha'] at hc;have:=ct b e;omega
       . rw[AJ hb'] at hc;have:=ct a e;omega
      have k:(insert z e).card=zs.length+1:=by
       rw[bv q];omega
      refine ⟨s,∅,de _,AX _,AK _,fun r hr=>?_⟩;have o:=hp _ (cc hr)
      obtain ⟨w,hw,hd⟩:=Ae (fun w=>w.testBit d[r].1=AB/\w.testBit d[r].2=AC)
       ⟨o.2.1,o.2.2.2⟩ (F1 M d[r].1 d[r].2) t k
      rcases bh.mp hw with rfl | hw'
      . rcases F1 M d[r].1 d[r].2 a b w hz hd with h1 | h2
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
            . subst v;rcases F1 M d[r].1 d[r].2 a b w hz z2 with h1 | h2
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
              . subst v;rcases lG M d[r].1 d[r].2 a b w hz z1 with h1 | h2
                . exact inr ⟨a,by simp,h1⟩
                . exact inr ⟨b,by simp,h2⟩
              . exact inr ⟨w,by simp[v,hw],z1⟩
        . have g:R' ⊆ e:=fun u hu=>(bh.mp (hR' hu)).resolve_left (fun he=>zb (he ▸ hu));have f:S' ⊆ e:=fun u hu=>(bh.mp (hS' hu)).resolve_left (fun he=>za (he ▸ hu));exact ⟨R',S',g.trans (fun u hu=>hs' ▸ by simp[hu]),f.trans (fun u hu=>hs' ▸ by simp[hu]),n,z0⟩
  . have q:z ∉ e:=fun hm=>y (hs ▸ bw _ hm);have l:=o7 t;rw[bv q] at l;have hs':s=insert a e:=by rw[hs];ext x;simp
    have i:a ∉ e:=by
     intro hm;rw[hs',AJ hm] at hc;simp only[bg] at hc;omega
    have zk:s.card=e.card+1:=by rw[hs',bv i]
    have k:(insert z e).card=zs.length+1:=by
     rw[bv q];simp only[bg] at hc;omega
    have zi:z=M^^^a:=bj.mp (bi.mp hz).1
    refine ⟨e,{a},fun u hu=>hs' ▸ by simp[hu],Finset.singleton_subset_iff.mpr (hs' ▸ by simp),
     Finset.disjoint_singleton_right.mpr i,fun r hr=>?_⟩
    have o:=hp _ (cc hr)
    obtain ⟨w,hw,hd⟩:=Ae (fun w=>w.testBit d[r].1=AB/\w.testBit d[r].2=AC)
     ⟨o.2.1,o.2.2.2⟩ (F1 M d[r].1 d[r].2) t k
    rcases bh.mp hw with rfl | hw'
    . right;refine ⟨a,dd _,?_⟩;rw[zi,ay,ay,o.1,o.2.2.1] at hd
      cases ha1:a.testBit d[r].1<;>cases ha2:a.testBit d[r].2<;>simp_all
    . exact inl ⟨w,hw',hd⟩
lemma Hd {M:ℕ} {e:W (ℕ×ℕ)} {z1:W (ℕ×ℕ)}
  (ws:W N) (h:∀ w ∈ ws,e4 M e z1 w)
  (R S:ad ℕ)
  (hR:R ⊆ (ws.map N.tt).toFinset) (hS:S ⊆ (ws.map N.tt).toFinset) (q:Disjoint R S)
  (z:∀ r (hr:r < e.length),
   (∃ u ∈ R,u.testBit e[r].1=AB/\u.testBit e[r].2=AC) \/
   (∃ u ∈ S,u.testBit e[r].1=AC/\u.testBit e[r].2=AB)) :
  l9 (2^e.length - 1) ws=AB:=by
 rw[J1,ah]
 set z0:=2^e.length - 1
 set d:=z0^^^e6 ws
 have y:∀ w ∈ ws,land d w.s0≠0->w.tt ∈ R:=by
  intro w hw o
  have z2:∃ r,(d&&&w.s0).testBit r=AB:=by
   by_contra v;push Not at v;apply o;apply aw;intro r;have h0:(d&&&w.s0).testBit r=AC:=by cases hb:(d&&&w.s0).testBit r with | false=>rfl | true=>exact absurd hb (v r)
   rw[i8,cp,h0]
  obtain ⟨r,f⟩:=z2;rw[ar,ah] at f;have l:=f.2;rw[n4 (h w hw)] at l;split_ifs at l with hr;rw[ah,cj] at l;have j:w.s1.testBit r=AB:=by rw[n1 (h w hw)];simp[hr,l.1,l.2]
  have k:(e6 ws).testBit r=AC:=by
   have ho:=f.1;simp only[d,z0,ay,ax,hr,decide_true] at ho
   cases hd:(e6 ws).testBit r<;>simp[hd] at ho ⊢
  rcases z r hr with ⟨u,hu,g,i⟩ | ⟨u,hu,g,i⟩
  . obtain ⟨w',hw',rfl⟩:=az.mp (aF.mp (hR hu));have hw'_s1:w'.s1.testBit r=AB:=by rw[n1 (h w' hw')];simp[hr,g,i]
    have p:=I0 ws r k w hw w' hw' j hw'_s1;exact p ▸ hu
  . exfalso;obtain ⟨w',hw',rfl⟩:=az.mp (aF.mp (hS hu));have hw'_s1:w'.s1.testBit r=AB:=by rw[n1 (h w' hw')];simp[hr,g,i]
    have p:=I0 ws r k w hw w' hw' j hw'_s1;rw[<- p,l.1] at g;cases g
 have x:∀ w ∈ ws,land d w.a0≠0->w.tt ∈ S:=by
  intro w hw o
  have z2:∃ r,(d&&&w.a0).testBit r=AB:=by
   by_contra v;push Not at v;apply o;apply aw;intro r;have h0:(d&&&w.a0).testBit r=AC:=by cases hb:(d&&&w.a0).testBit r with | false=>rfl | true=>exact absurd hb (v r)
   rw[i8,cp,h0]
  obtain ⟨r,f⟩:=z2;rw[ar,ah] at f;have m:=f.2;rw[w8 (h w hw)] at m;split_ifs at m with hr;rw[ah,cj] at m;have j:w.s1.testBit r=AB:=by rw[n1 (h w hw)];simp[hr,m.1,m.2]
  have k:(e6 ws).testBit r=AC:=by
   have ho:=f.1;simp only[d,z0,ay,ax,hr,decide_true] at ho
   cases hd:(e6 ws).testBit r<;>simp[hd] at ho ⊢
  rcases z r hr with ⟨u,hu,g,i⟩ | ⟨u,hu,g,i⟩
  . exfalso;obtain ⟨w',hw',rfl⟩:=az.mp (aF.mp (hR hu));have hw'_s1:w'.s1.testBit r=AB:=by rw[n1 (h w' hw')];simp[hr,g,i]
    have p:=I0 ws r k w hw w' hw' j hw'_s1;rw[<- p,m.1] at g;cases g
  . obtain ⟨w',hw',rfl⟩:=az.mp (aF.mp (hS hu));have hw'_s1:w'.s1.testBit r=AB:=by rw[n1 (h w' hw')];simp[hr,g,i]
    have p:=I0 ws r k w hw w' hw' j hw'_s1;exact p ▸ hu
 constructor
 . rw[bt];intro w hw;unfold n0;rw[af]
   by_cases h1:land d w.s0=0
   . exact inl (beq_eq.mpr h1)
   . right;apply beq_eq.mpr;by_contra h2;exact cz.mp q (y w hw h1) (x w hw h2)
 . rw[beq_eq];apply aw;intro r;rw[jP,ax]
   by_cases hr:r < e.length
   . simp only[hr,decide_true,bz];rcases z r hr with ⟨u,hu,g,i⟩ | ⟨u,hu,g,i⟩
     . obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp (hR hu));refine ⟨w,hw,?_⟩
       have s:beq (land d w.a0) 0=AB:=beq_eq.mpr (by
        by_contra o;exact cz.mp q hu (x w hw o))
       unfold y0;simp only[s,↓reduceIte]
       by_cases t:beq (land d w.s0) 0=AB
       . simp only[t,↓reduceIte];rw[n1 (h w hw)];simp[hr,g,i]
       . simp only[t,ae,↓reduceIte];rw[n4 (h w hw)];simp[hr,g,i]
     . obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp (hS hu));refine ⟨w,hw,?_⟩
       have t:beq (land d w.s0) 0=AB:=beq_eq.mpr (by
        by_contra o;exact Finset.disjoint_right.mp q hu (y w hw o))
       unfold y0;simp only[t,↓reduceIte]
       by_cases s:beq (land d w.a0) 0=AB
       . simp only[s,↓reduceIte];rw[n1 (h w hw)];simp[hr,g,i]
       . simp only[s,ae,↓reduceIte];rw[w8 (h w hw)];simp[hr,g,i]
   . simp only[hr,decide_false]
     cases ha:ws.any (fun w=>(y0 d w).testBit r)
     . rfl
     . exfalso;obtain ⟨w,hw,n⟩:=bz.mp ha;unfold y0 at n;split_ifs at n
       . rw[n1 (h w hw)] at n;simp[hr] at n
       . rw[w8 (h w hw)] at n;simp[hr] at n
       . rw[n4 (h w hw)] at n;simp[hr] at n
lemma Ac {M d:ℕ} {f:W (ℕ×ℕ)} {l:W (ℕ×ℕ)}
  (hp:∀ pq ∈ f,M.testBit pq.1=AB/\d.testBit pq.1=AB /\
            M.testBit pq.2=AB/\d.testBit pq.2=AC)
  {k nu:ℕ} {zs:W ℕ} {ws:W N} (m:(ws.map N.tt).Nodup)
  (j:∀ w ∈ ws,e4 M f l w)
  (h:j5 (f1 M) (g8 M) d nu zs (ws.map N.tt).toFinset)
  (hle:zs.length<=k) (hc:ws.length=k) :
  l9 (2^f.length - 1) ws=AB:=by
 have g:=o7 h;rw[bR m,cb,hc] at g
 by_cases htight:zs.length+1=k
 . have o:=C3 hp m j h (Nat.le_refl _) (by omega);refine Hd ws j (ws.map N.tt).toFinset ∅ (de _) (AX _) (AK _) (fun r hr=>?_);left;have i:=congrArg (fun x=>x.testBit r) o;rw[m4,ax] at i;simp only[hr,decide_true,bz] at i;obtain ⟨w,hw,e⟩:=i;change w.s0.testBit r=AB at e;rw[n4 (j w hw)] at e;simp only[hr,↓reduceDIte,ah,cj] at e;exact ⟨w.tt,aF.mpr (az.mpr ⟨w,hw,rfl⟩),e.1,e.2⟩
 . have p:zs.length=k:=by omega
   obtain ⟨R,S,hR,hS,n,q⟩ :=
    Z5 hp zs nu (ws.map N.tt).toFinset h (by rw[bR m,cb,hc,p])
   exact Hd ws j R S hR hS n q
lemma jQ {M j:ℕ} {d:W (ℕ×ℕ)} {p:W (ℕ×ℕ)}
  (hp:∀ pq ∈ d,M.testBit pq.1=AB/\j.testBit pq.1=AB /\
            M.testBit pq.2=AB/\j.testBit pq.2=AC)
  {k nu:ℕ} {zs:W ℕ} {nw:N} {r:W N} (z0:((nw::r).map N.tt).Nodup)
  (s:∀ w ∈ nw::r,e4 M d p w)
  (h:j5 (f1 M) (g8 M) j nu zs ((nw::r).map N.tt).toFinset)
  (hle:zs.length<=k) (hc:(nw::r).length=k) :
  (beq (lor (d0 AB r) nw.s0) (2^d.length - 1) ||
   beq (lor (d0 AB r) nw.a0) (2^d.length - 1))=AB:=by
 have o:=o7 h;rw[bR z0,cb,hc] at o
 have t:∃ R S:ad ℕ,R ⊆ ((nw::r).map N.tt).toFinset/\S ⊆ ((nw::r).map N.tt).toFinset/\Disjoint R S /\
   ∀ i (hi:i < d.length),
    (∃ u ∈ R,u.testBit d[i].1=AB/\u.testBit d[i].2=AC) \/
    (∃ u ∈ S,u.testBit d[i].1=AC/\u.testBit d[i].2=AB):=by
  by_cases htight:zs.length+1=k
  . have z2:=C3 hp z0 s h (Nat.le_refl _) (by omega);refine ⟨((nw::r).map N.tt).toFinset,∅,de _,AX _,AK _,fun i hi=>?_⟩;left;have q:=congrArg (fun x=>x.testBit i) z2;rw[m4,ax] at q;simp only[hi,decide_true,bz] at q;obtain ⟨w,hw,n⟩:=q;change w.s0.testBit i=AB at n;rw[n4 (s w hw)] at n;simp only[hi,↓reduceDIte,ah,cj] at n;exact ⟨w.tt,aF.mpr (az.mpr ⟨w,hw,rfl⟩),n.1,n.2⟩
  . exact Z5 hp zs nu _ h (by rw[bR z0,cb,hc];omega)
 obtain ⟨R,S,hR,hS,z1,z⟩:=t;have e:=s nw (by simp);have g:∀ w ∈ r,e4 M d p w:=fun w hw=>s w (by simp[hw])
 have y:∀ i,d.length<=i->(d0 AB r).testBit i=AC:=fun i hi=>by
  rw[m4];simp only[AQ];intro w hw;change ¬ w.s1.testBit i=AB;rw[n1 (g w hw)];simp[show ¬ i < d.length by omega]
 rw[af,beq_eq,beq_eq]
 by_cases v:nw.tt ∈ R
 . left;apply aw;intro i;rw[j2,au,ax]
   by_cases hi:i < d.length
   . simp only[hi,decide_true,af];rcases z i hi with ⟨u,hu,m,l⟩ | ⟨u,hu,m,l⟩
     . obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp (hR hu));rcases aN.mp hw with rfl | f
       . right;rw[n4 e];simp[hi,m,l]
       . left;rw[m4,bz];refine ⟨w,f,?_⟩;change w.s1.testBit i=AB;rw[n1 (g w f)];simp[hi,m,l]
     . obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp (hS hu));rcases aN.mp hw with rfl | f
       . exact absurd hu (cz.mp z1 v)
       . left;rw[m4,bz];refine ⟨w,f,?_⟩;change w.s1.testBit i=AB;rw[n1 (g w f)];simp[hi,m,l]
   . simp only[hi,decide_false,y i (cy hi),ao];rw[n4 e];simp[hi]
 . right;apply aw;intro i;rw[j2,au,ax]
   by_cases hi:i < d.length
   . simp only[hi,decide_true,af];rcases z i hi with ⟨u,hu,m,l⟩ | ⟨u,hu,m,l⟩
     . obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp (hR hu));rcases aN.mp hw with rfl | f
       . exact absurd hu v
       . left;rw[m4,bz];refine ⟨w,f,?_⟩;change w.s1.testBit i=AB;rw[n1 (g w f)];simp[hi,m,l]
     . obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp (hS hu));rcases aN.mp hw with rfl | f
       . right;rw[w8 e];simp[hi,m,l]
       . left;rw[m4,bz];refine ⟨w,f,?_⟩;change w.s1.testBit i=AB;rw[n1 (g w f)];simp[hi,m,l]
   . simp only[hi,decide_false,y i (cy hi),ao];rw[w8 e];simp[hi]
lemma Hs {M j:ℕ} {d:W (ℕ×ℕ)} {s:W (ℕ×ℕ)}
  (hp:∀ pq ∈ d,M.testBit pq.1=AB/\j.testBit pq.1=AB /\
            M.testBit pq.2=AB/\j.testBit pq.2=AC)
  {k nu:ℕ} {zs:W ℕ} {nw kw:N} {r:W N} (z2:((nw::kw::r).map N.tt).Nodup)
  (v:∀ w ∈ nw::kw::r,e4 M d s w)
  (h:j5 (f1 M) (g8 M) j nu zs ((nw::kw::r).map N.tt).toFinset)
  (hle:zs.length<=k) (hc:(nw::kw::r).length=k) :
  B1 (2^d.length - 1) (d0 AB r) nw.s0 nw.a0 kw.s0 kw.a0=AB:=by
 have q:=o7 h;rw[bR z2,cb,hc] at q
 have z:∃ R S:ad ℕ,R ⊆ ((nw::kw::r).map N.tt).toFinset/\S ⊆ ((nw::kw::r).map N.tt).toFinset/\Disjoint R S /\
   ∀ i (hi:i < d.length),
    (∃ u ∈ R,u.testBit d[i].1=AB/\u.testBit d[i].2=AC) \/
    (∃ u ∈ S,u.testBit d[i].1=AC/\u.testBit d[i].2=AB):=by
  by_cases htight:zs.length+1=k
  . have za:=C3 hp z2 v h (Nat.le_refl _) (by omega);refine ⟨((nw::kw::r).map N.tt).toFinset,∅,de _,AX _,AK _,fun i hi=>?_⟩;left;have y:=congrArg (fun x=>x.testBit i) za;rw[m4,ax] at y;simp only[hi,decide_true,bz] at y;obtain ⟨w,hw,m⟩:=y;change w.s0.testBit i=AB at m;rw[n4 (v w hw)] at m;simp only[hi,↓reduceDIte,ah,cj] at m;exact ⟨w.tt,aF.mpr (az.mpr ⟨w,hw,rfl⟩),m.1,m.2⟩
  . exact Z5 hp zs nu _ h (by rw[bR z2,cb,hc];omega)
 obtain ⟨R,S,hR,hS,l,zc⟩:=z;have e:=v nw (by simp);have f:=v kw (by simp);have n:∀ w ∈ r,e4 M d s w:=fun w hw=>v w (by simp[hw])
 have zb:∀ i,d.length<=i->(d0 AB r).testBit i=AC:=fun i hi=>by
  rw[m4];simp only[AQ];intro w hw;change ¬ w.s1.testBit i=AB;rw[n1 (n w hw)];simp[show ¬ i < d.length by omega]
 have g:∀ (b1 b2:ac),
   (b1=AB->nw.tt ∉ S)->(b1=AC->nw.tt ∉ R) ->
   (b2=AB->kw.tt ∉ S)->(b2=AC->kw.tt ∉ R) ->
   lor (lor (d0 AB r) (if b1 then nw.s0 else nw.a0)) (if b2 then kw.s0 else kw.a0)=2^d.length - 1:=by
  intro b1 b2 zd ze zf zg;apply aw;intro i;rw[j2,j2,au,au,ax]
  by_cases hi:i < d.length
  . simp only[hi,decide_true,af];rcases zc i hi with ⟨u,hu,p,o⟩ | ⟨u,hu,p,o⟩
    . obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp (hR hu));rcases aN.mp hw with rfl | hw'
      . cases b1;· exact absurd hu (ze rfl)
        . left;right;simp only[↓reduceIte];rw[n4 e];simp[hi,p,o]
      . rcases aN.mp hw' with rfl | t
        . cases b2;· exact absurd hu (zg rfl)
          . right;simp only[↓reduceIte];rw[n4 f];simp[hi,p,o]
        . left;left;rw[m4,bz];refine ⟨w,t,?_⟩;change w.s1.testBit i=AB;rw[n1 (n w t)];simp[hi,p,o]
    . obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp (hS hu));rcases aN.mp hw with rfl | hw'
      . cases b1;· left;right;simp only[↓reduceIte,ae];rw[w8 e];simp[hi,p,o]
        . exact absurd hu (zd rfl)
      . rcases aN.mp hw' with rfl | t
        . cases b2;· right;simp only[↓reduceIte,ae];rw[w8 f];simp[hi,p,o]
          . exact absurd hu (zf rfl)
        . left;left;rw[m4,bz];refine ⟨w,t,?_⟩;change w.s1.testBit i=AB;rw[n1 (n w t)];simp[hi,p,o]
  . simp only[hi,decide_false,zb i (cy hi),ao]
    cases b1<;>cases b2<;>simp only[↓reduceIte,ae]
    . rw[w8 e,w8 f];simp[hi]
    . rw[w8 e,n4 f];simp[hi]
    . rw[n4 e,w8 f];simp[hi]
    . rw[n4 e,n4 f];simp[hi]
 unfold B1;simp only[f2,af,beq_eq]
 by_cases z0:nw.tt ∈ R<;>by_cases z1:kw.tt ∈ R
 . left;exact g AB AB (fun _=>cz.mp l z0) (by simp) (fun _=>cz.mp l z1) (by simp)
 . right;left;exact g AB AC (fun _=>cz.mp l z0) (by simp) (by simp) (fun _=>z1)
 . right;right;left;exact g AC AB (by simp) (fun _=>z0) (fun _=>cz.mp l z1) (by simp)
 . right;right;right;exact g AC AC (by simp) (fun _=>z0) (by simp) (fun _=>z1)
lemma Ag {M d:ℕ} {nb:ac} {zs:W ℕ} {ws:W N}
  (j:(ws.map N.tt).Nodup)
  (h:j5 (f1 M) (g8 M) d nb.toNat zs (ws.map N.tt).toFinset) (s:zs.length<=1) :
  w4 nb d (M^^^d) ws=AB:=by
 cases zs with
 | nil =>
  obtain ⟨a,rfl,ha⟩:=P1 j h;simp[w4,ha]
 | cons z zs =>
  have p:zs=[]:=AI (by simp only[bg] at s;omega);subst p
  rcases h with ⟨s',⟨⟨A,e,⟨a,b,u,rfl,hz⟩,i,hs,rfl⟩,f⟩ |
            ⟨n,⟨A,e,⟨a,rfl,hz⟩,i,hs,rfl⟩,f⟩⟩
  . change insert z e={d} at f;have k:z ∉ e:=fun hm=>i (hs ▸ bw _ hm)
    have m:e=∅:=by
     have hc:=congrArg Finset.card f;rw[bv k,cd] at hc;exact Finset.card_eq_zero.mp (by omega)
    subst m;have l:z=d:=AS (by simpa using f);subst l;have hs':(ws.map N.tt).toFinset={a,b}:=by simpa using hs
    have o:ws.length=2:=by
     rw[<- cb N.tt,<- bR j,hs',Finset.card_pair u]
    match ws,o,hs' with
    | [x,y],_,hs' =>
     have g:({x.tt,y.tt}:ad ℕ)={a,b}:=by simpa using hs'
     have q:(x.tt=a/\y.tt=b)\/(x.tt=b/\y.tt=a):=by
      have hx:x.tt ∈ ({a,b}:ad ℕ):=g ▸ by simp
      have hy:y.tt ∈ ({a,b}:ad ℕ):=g ▸ by simp
      simp only[bh,bj] at hx hy;have r:x.tt≠y.tt:=by simpa using (bf.mp j).1
      rcases hx with h1 | h1<;>rcases hy with h2 | h2 <;>
       first | exact absurd (h1.trans h2.symm) r | exact inl ⟨h1,h2⟩ | exact inr ⟨h1,h2⟩
     simp only[f1,bi,bh,bj] at hz;rcases q with ⟨h1,h2⟩ | ⟨h1,h2⟩
     . rcases hz.1 with he | he<;>simp[w4,f2,h1,h2,<- he]
     . rcases hz.1 with he | he
       . simp only[w4,f2,af,beq_eq,i8];left;rw[h1,h2,bo,<- he]
       . simp only[w4,f2,af,beq_eq,j2];right;rw[h1,h2,bl,<- he]
  . cases nb with
    | false=>simp at n
    | true =>
     change insert z e={d} at f;have k:z ∉ e:=fun hm=>i (hs ▸ bw _ hm)
     have m:e=∅:=by
      have hc:=congrArg Finset.card f;rw[bv k,cd] at hc;exact Finset.card_eq_zero.mp (by omega)
     subst m;have l:z=d:=AS (by simpa using f);subst l;have hs':(ws.map N.tt).toFinset={a}:=by simpa using hs
     obtain ⟨x,rfl,hx⟩:=P1 j hs';simp only[g8,bi,bj] at hz
     have t:a=M^^^z:=by
      have:=congrArg (M^^^·) hz.1;simpa[<- BT] using this.symm
     simp[w4,f2,hx,t]
lemma Hm {M e:ℕ} {nb:ac} {zs:W ℕ} {ws:W N}
  (xd:(ws.map N.tt).Nodup) (zu:∀ w ∈ ws,w.tt&&&M=w.tt) (xb:e≠0) (xa:e≠M)
  (h:j5 (f1 M) (g8 M) e nb.toNat zs (ws.map N.tt).toFinset) (hle:zs.length<=2) :
  z3 nb M e (M^^^e) ws=AB:=by
 have j:∀ a:ℕ,a&&&M=a->(M^^^a)&&&a=0/\(M^^^a)|||a=M:=by
  intro a ha;constructor
  . apply aw;intro r;have hr:=congrArg (fun n=>n.testBit r) ha;simp only[ar,ay,cp] at hr ⊢;revert hr;cases M.testBit r<;>cases a.testBit r<;>simp
  . apply aw;intro r;have hr:=congrArg (fun n=>n.testBit r) ha;simp only[ar,au,ay] at hr ⊢;revert hr;cases M.testBit r<;>cases a.testBit r<;>simp
 by_cases h1:zs.length<=1
 . have zw:=Ag xd h h1
   cases ws with
   | nil=>simp[w4] at zw
   | cons a t =>
    cases t with
    | nil=>simpa[z3,w4] using zw
    | cons b t2 =>
     cases t2 with
     | nil =>
      simp only[w4,f2,af,beq_eq] at zw;simp only[z3,f2,af,beq_eq];rcases zw with h | h
      . right;right;left;exact h
      . right;right;right;left;exact h
     | cons _ _=>simp[w4] at zw
 . have zy:zs.length=2:=by omega
   have ze:=o7 h;rw[bR xd,cb,zy] at ze
   match zs,zy with
   | [z1,z2],_ =>
    have xv:∃ za o s1 i7,
      za.toNat+o.toNat<=nb.toNat /\
      r6 (f1 M) (g8 M) za (ws.map N.tt).toFinset z1 s1 /\
      r6 (f1 M) (g8 M) o s1 z2 i7/\i7={e}:=by
     rcases h with ⟨s1,⟨hs1,⟨i7,⟨zj,zd⟩ | ⟨xu,zj,zd⟩⟩⟩ | ⟨xw,hs1,⟨i7,⟨zj,zd⟩ | ⟨xu,zj,zd⟩⟩⟩⟩
     . exact ⟨AC,AC,s1,i7,by simp,hs1,zj,zd⟩
     . exact ⟨AC,AB,s1,i7,by simp;omega,hs1,zj,zd⟩
     . exact ⟨AB,AC,s1,i7,by simp;omega,hs1,zj,zd⟩
     . exact ⟨AB,AB,s1,i7,by cases nb<;>simp at xw xu,hs1,zj,zd⟩
    obtain ⟨za,o,s1,i7,zh,⟨A1,d,z,xk,hs0,rfl⟩,⟨A2,zr,s,xj,hs1,rfl⟩,zd⟩:=xv;have xr:z2 ∉ zr:=fun hm=>xj (hs1 ▸ bw _ hm)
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
       have zb:=j a (xs ▸ zu x (by simp));simp only[f1,bi,bh,bj] at l;rcases m with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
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
       simp only[f1,bi,bh,bj] at zc;rcases xf with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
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
       obtain ⟨w,hw,zk⟩:=zg;simp only[f1,bi,bh,bj] at l
       have zi:e=z1&&&w\/e=z1|||w:=by
        rcases zk with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        . exact l.1
        . rcases l.1 with h | h
          . left;rw[h,bo]
          . right;rw[h,bl]
       have g:∀ p q:ℕ,(p&&&q)&&&p=p&&&q/\(p&&&q)|||p=p /\
         (p|||q)&&&p=p/\(p|||q)|||p=p|||q:=fun p q=>by
        refine ⟨?_,?_,?_,?_⟩<;>(apply aw;intro r;simp only[ar,au];cases p.testBit r<;>cases q.testBit r<;>rfl)
       simp only[z3,f2,af,beq_eq,i8,j2];rcases zn with rfl | rfl<;>rcases hw with rfl | rfl<;>rcases zi with h | h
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
        simp only[z3,f2,af,beq_eq,i8,j2,t9];rcases zn with he | he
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
        obtain ⟨w,hw,zk⟩:=zg;simp only[f1,bi,bh,bj] at l
        have zi:e=z1&&&w\/e=z1|||w:=by
         rcases zk with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
         . exact l.1
         . rcases l.1 with h | h
           . left;rw[h,bo]
           . right;rw[h,bl]
        simp only[z3,f2,af,beq_eq,i8,j2,t9];rcases xp with rfl | rfl<;>rcases hw with rfl | rfl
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
       simp only[f1,bi,bh,bj] at zc l
       have zi:e=z1&&&c\/e=z1|||c:=by
        rcases m with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        . exact l.1
        . rcases l.1 with h | h
          . left;rw[h,bo]
          . right;rw[h,bl]
       simp only[z3,f2,af,beq_eq,i8,j2]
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
def i4 (ws:W N) (l:ℕ):ℕ:=(ws.map fun w=>c9 w.c l).sum
lemma iR {M:ℕ} {e:W (ℕ×ℕ)} {d:W (ℕ×ℕ)}
  {ws:W N} (k:(ws.map N.tt).Nodup) (i:∀ w ∈ ws,e4 M e d w)
  {l:ℕ} (hl:l < d.length) :
  i4 ws l<=((ws.map N.tt).toFinset.filter (fun t=>g7 (d.getD l (0,0)).1 t=AB)).card:=by
 induction ws with
 | nil=>simp[i4]
 | cons w f ih =>
  have hnd':=bf.mp k;have g:=i w (by simp);have h:∀ x ∈ f,e4 M e d x:=fun x hx=>i x (ch _ hx);have iht:=ih hnd'.2 h;have ⟨hc1,m⟩:=(n5 g).2 l hl;simp only[i4,bL,da,AG,AR]
  have j:w.tt ∉ (f.map N.tt).toFinset.filter (fun t=>g7 (d.getD l (0,0)).1 t=AB) :=
   fun hm=>hnd'.1 (aF.mp (bi.mp hm).1)
  by_cases hf:g7 (d.getD l (0,0)).1 w.tt=AB
  . simp only[hf,↓reduceIte,bv j];unfold i4 at iht;omega
  . have n:c9 w.c l=0:=by
     by_contra hne;exact hf (m (by omega))
    simp only[hf,n,Nat.zero_add];exact iht
def r7 (f:ℕ->ad ℕ) (d:W (ℕ×ℕ)) (k nu pz:ℕ) (ws:W N):Prop :=
 pz < 64^d.length /\
 ∀ l < d.length,
  let e:=(d.getD l (0,0)).1
  let lb_l:=(d.getD l (0,0)).2
  c9 pz l<=62 /\
  ∃ u un:ℕ,∃ av:ad ℕ,
   un+nu<=1 /\
   n3 (f1 e) (g8 e) u un (f e) av /\
   (∀ w ∈ ws,k7 e av (w.tt&&&e)) /\
   c9 pz l+lb_l+i4 ws l=32+u+k
lemma jC {d:ℕ->ad ℕ} {e:W (ℕ×ℕ)} {k f nu2 pz:ℕ} {ws:W N}
  (h:r7 d e k nu2 pz ws) (hle:f<=nu2) :
  r7 d e k f pz ws:=by
 refine ⟨h.1,fun l hl=>?_⟩;obtain ⟨j,u,un,av,hun,hr,i,g⟩:=h.2 l hl;exact ⟨j,u,un,av,by omega,hr,i,g⟩
lemma E2 {M e:ℕ} {avM_fn:ℕ->ad ℕ} {n:W (ℕ×ℕ)} {d:W (ℕ×ℕ)}
  (s:∀ p ∈ d,p.1&&&M=p.1/\e&&&p.1≠0/\e&&&p.1≠p.1 /\
   1<=p.2/\¬ l5 (f1 p.1) (g8 p.1) (e&&&p.1) (p.2 - 1) 1 (avM_fn p.1))
  {k nu pz:ℕ} {zs:W ℕ} {ws:W N}
  (z2:(ws.map N.tt).Nodup) (y:∀ w ∈ ws,e4 M n d w)
  (j:r7 avM_fn d k nu pz ws)
  (z0:j5 (f1 M) (g8 M) e nu zs (ws.map N.tt).toFinset) (hle:zs.length<=k) :
  pz&&&g3 d.length=g3 d.length:=by
 rw[v4 d.length pz j.1];intro l hl
 have v:d.getD l (0,0) ∈ d:=by
  rw[cw,cx hl];exact cc hl
 obtain ⟨f,q,o,hlb1,z1⟩:=s _ v;obtain ⟨_,u,un,av,z,r,h,heq⟩:=j.2 l hl
 have i:∀ t ∈ (ws.map N.tt).toFinset,k7 (d.getD l (0,0)).1 av (t&&&(d.getD l (0,0)).1):=by
  intro t ht;obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp ht);exact h w hw
 obtain ⟨m,hm_le,x⟩:=Gt f q o zs nu (ws.map N.tt).toFinset av z0 i;have g:=Hr r x
 have hge_lb:(d.getD l (0,0)).2<=u+m:=by
  by_contra hlt;exact z1 (J0 g (by omega) z)
 have hfc:=iR z2 y hl;omega
lemma iN {k m i:ℕ} {d:ac} {g sz ls pz:ℕ} {ws l:W N} {a b:N} :
  ∀ (l1 j:W N) (e:ℕ) (f:W N) (c:j4),
   (c ∈ k8 k m i d g sz ls pz ws a b (f0 d a) (f0 d b)
      (lor e (d0 d l1)) (e8 l (l1.reverse++j) f) f AC \/
    c ∈ k8 k m i d g sz ls pz ws a b (f0 d a) (f0 d b)
      (lor e (d0 d l1)) (e8 l (l1.reverse++j) f) f AB) ->
   c ∈ k9 k m i d g sz ls pz ws a (f0 d a) l (l1++(b::f)) j e:=by
 intro l1;induction l1 with
 | nil =>
  intro j e f c hc;simp only[cq,k9,bp,List.reverse_nil,A5,j2,cs] at hc ⊢;rcases hc with h | h
  . exact inl (inl h)
  . exact inl (inr h)
 | cons y ys ih =>
  intro j e f c hc;simp only[ci,k9,bp];right;apply ih (y::j) (lor e (f0 d y)) f c;simpa[be,bd,o5,j2,bk] using hc
lemma iO {j k h:ℕ} {d:ac} {g sz ls pz:ℕ} {ws:W N} {a b:N} :
  ∀ (l0 i:W N) (e:ℕ) (l1 f:W N) (c:j4),
   (c ∈ k8 j k h d g sz ls pz ws a b (f0 d a) (f0 d b)
      (lor (lor e (d0 d l0)) (d0 d l1)) (e8 (l0.reverse++i) l1.reverse f) f AC \/
    c ∈ k8 j k h d g sz ls pz ws a b (f0 d a) (f0 d b)
      (lor (lor e (d0 d l0)) (d0 d l1)) (e8 (l0.reverse++i) l1.reverse f) f AB) ->
   c ∈ j0 j k h d g sz ls pz ws (l0++(a::(l1++(b::f)))) i e:=by
 intro l0;induction l0 with
 | nil =>
  intro i e l1 f c hc;simp only[cq,j0,bp,List.reverse_nil,A5,j2,cs] at hc ⊢;left;exact iN l1 [] e f c (by simpa using hc)
 | cons y ys ih =>
  intro i e l1 f c hc;simp only[ci,j0,bp];right;apply ih (y::i) (lor e (f0 d y)) l1 f c;simpa[be,bd,o5,j2,bk] using hc
lemma jV {i j g:ℕ} {f sz ls pz:ℕ} {ws:W N} {a:N} :
  ∀ (l0 h:W N) (d:ℕ) (e:W N) (c:j4),
   c ∈ E9 i j g f sz ls pz ws a (lor d (d0 AC l0)) ((l0.reverse++h).reverse++e) e ->
   c ∈ w5 i j g f sz ls pz ws (l0++(a::e)) h d:=by
 intro l0;induction l0 with
 | nil =>
  intro h d e c hc;simp only[cq,w5,bp,List.reverse_nil,A5,j2,cs] at hc ⊢;left;exact hc
 | cons y ys ih =>
  intro h d e c hc;simp only[ci,w5,bp];right;apply ih (y::h) (lor d y.s0) e c;simpa[be,bd,o5,f0,j2,bk] using hc
lemma Ib {l1 l2:W N} (hp:l1.Perm l2) (l:ℕ):i4 l1 l=i4 l2 l :=
 (hp.map _).sum_eq
lemma hV {M:ℕ} {y:ℕ->ad ℕ} {zh:W (ℕ×ℕ)} {e:W (ℕ×ℕ)}
  {k nu pz:ℕ} {ws r:W N} {a b nw:N} (m:ac)
  (j:e4 M zh e a) (n:e4 M zh e b)
  (s:nw.tt=if m then a.tt|||b.tt else a.tt&&&b.tt)
  (zd:nw.c=(if m then a.a&&&b.a else a.a|||b.a)|||(if m then a.b|||b.b else a.b&&&b.b))
  (zq:nw.tt ∈ f1 M a.tt b.tt)
  (v:ws.Perm (a::b::r))
  (ze:r7 y e (k+1) nu pz ws)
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
  r7 y e k nu pz' xb /\
  (z0 < 64^e.length/\∀ l < e.length,c9 z0 l<=62 /\
   c9 z0 l+c9 nw.c l=c9 pz l+c9 (a.c&&&b.c) l):=by
 have g:=n5 j;have h:=n5 n;have zn:a.c&&&b.c < 64^e.length:=v3 g.1
 have zp:nw.c < 64^e.length:=by
  rw[zd];cases m<;>simp only[↓reduceIte,ae]
  . exact u0 (u0 j.ha.1 n.ha.1) (v3 j.hb.1)
  . exact u0 (v3 j.ha.1) (u0 j.hb.1 n.hb.1)
 have z:∀ l < e.length,c9 nw.c l<=1:=by
  intro l hl;rw[zd];have h1:=(j.ha.2 l hl).1;have h2:=(j.hb.2 l hl).1;have h3:=(n.ha.2 l hl).1;have h4:=(n.hb.2 l hl).1
  cases m<;>simp only[↓reduceIte,ae,v6,p5]
  . exact kB h1 h2 h3 h4
  . exact kG h1 h2 h3 h4
 have zg:∀ l < e.length,c9 (a.c&&&b.c) l<=1:=by
  intro l hl;rw[v6];have h1:=(g.2 l hl).1;have h2:=(h.2 l hl).1;exact (R4 h1 h2).1
 have zm:=Ab e.length pz (a.c&&&b.c) ze.1 zn (fun l hl=>by
  have:=(ze.2 l hl).1;have:=zg l hl;omega)
 have o:=m3 e.length (pz+(a.c&&&b.c)) nw.c zm.1 zp (fun l hl=>by
  rw[zm.2 l hl];have:=zl l hl;have:=z l hl;omega)
 have xa:=iJ j n m
 have d:∀ l < e.length,c9 ((pz+(a.c&&&b.c)) - nw.c) l<=62 /\
   31<=c9 ((pz+(a.c&&&b.c)) - nw.c) l /\
   c9 ((pz+(a.c&&&b.c)) - nw.c) l+c9 nw.c l=c9 pz l+c9 (a.c&&&b.c) l:=by
  intro l hl;rw[o.2 l hl,zm.2 l hl];have zw:=(ze.2 l hl).1;have h32:=zl l hl;have hcz:=z l hl;have hle_cz:c9 (a.c&&&b.c) l<=c9 nw.c l:=by rw[zd];exact xa l hl
  omega
 have i:∀ l (hl:l < e.length),
   let zo:=(e.getD l (0,0)).1;let lb_l:=(e.getD l (0,0)).2
   ∃ u' un':ℕ,∃ av':ad ℕ,
    un'+nu<=1 /\
    n3 (f1 zo) (g8 zo) u' un' (y zo) av' /\
    (∀ w ∈ (nw::a::b::r),k7 zo av' (w.tt&&&zo)) /\
    c9 ((pz+(a.c&&&b.c)) - nw.c) l+lb_l+i4 (nw::r) l=32+u'+k:=by
  intro l hl;obtain ⟨_,u,un,av,zt,zc,f,heq⟩:=ze.2 l hl;have q:a ∈ ws:=v.mem_iff.mpr (by simp);have p:b ∈ ws:=v.mem_iff.mpr (by simp);have zb:∀ x ∈ r,x ∈ ws:=fun x hx=>v.mem_iff.mpr (by simp[hx])
  have hsum_ws:i4 ws l=c9 a.c l+c9 b.c l+i4 r l:=by
   rw[Ib v l];simp only[i4,bL,da];omega
  have hsum_nwr:i4 (nw::r) l=c9 nw.c l+i4 r l:=by
   simp only[i4,bL,da]
  have ⟨_,_,zk⟩:=d l hl;have zz:=(g.2 l hl).1;have zy:=(h.2 l hl).1
  by_cases t:c9 a.c l=0/\c9 b.c l=0
  . rcases Hg av (f a q) (f b p) zq with za | ⟨a',ha',b',hb',hab',hz'⟩
    . refine ⟨u+1,un,av,zt,Hc zc,?_,?_⟩
      . intro w hw;simp only[aN] at hw;rcases hw with rfl | hwa | hwb | zj
        . exact za
        . rw[hwa];exact f a q
        . rw[hwb];exact f b p
        . exact f w (zb w zj)
      . have x1:c9 (a.c&&&b.c) l=0:=by rw[v6,t.1,t.2];rfl
        omega
    . refine ⟨u+1,un,insert (nw.tt&&&(e.getD l (0,0)).1) av,zt,He zc ha' hb' hab' hz',?_,?_⟩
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
      . have x1:c9 (a.c&&&b.c) l=0:=by rw[v6,t.1,t.2];rfl
        omega
  . have zs:c9 a.c l=1\/c9 b.c l=1:=by omega
    have za:k7 (e.getD l (0,0)).1 av (nw.tt&&&(e.getD l (0,0)).1):=by
     rcases zs with zv | zu
     . rcases (v5 _ _).mp ((g.2 l hl).2 zv) with h0 | h1
       . rw[s];cases m<;>simp only[↓reduceIte,ae]
         . rw[t6,h0];left;simp
         . rw[u6,h0,BR];exact f b p
       . rw[s];cases m<;>simp only[↓reduceIte,ae]
         . rw[t6,h1,bo,bn,cm];exact f b p
         . rw[u6,h1,bl,z8 (by rw[bn,cm])];right;left;rfl
     . rcases (v5 _ _).mp ((h.2 l hl).2 zu) with h0 | h1
       . rw[s];cases m<;>simp only[↓reduceIte,ae]
         . rw[t6,h0];left;simp
         . rw[u6,h0,cs];exact f a q
       . rw[s];cases m<;>simp only[↓reduceIte,ae]
         . rw[t6,h1,bn,cm];exact f a q
         . rw[u6,h1,z8 (by rw[bn,cm])];right;left;rfl
    refine ⟨u,un,av,zt,zc,?_,?_⟩
    . intro w hw;simp only[aN] at hw;rcases hw with rfl | hwa | hwb | zj
      . exact za
      . rw[hwa];exact f a q
      . rw[hwb];exact f b p
      . exact f w (zb w zj)
    . have hrel:=(kA zz zy).2 zs;rw[v6] at zk;omega
 refine ⟨?_,o.1,fun l hl=>⟨(d l hl).1,(d l hl).2.2⟩⟩
 cases z2<;>cases z1
 . refine ⟨o.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=i l hl;exact ⟨(d l hl).1,u',un',av',hun',hr',fun w hw=>hav' w (by simp only[aN] at hw ⊢;tauto),heq'⟩
 . have zx:=m3 e.length ((pz+(a.c&&&b.c)) - nw.c) b.c o.1 h.1
    (fun l hl=>by have:=(d l hl).2.1;have:=(h.2 l hl).1;omega)
   refine ⟨zx.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=i l hl;have zw:=(d l hl).1;have x2:=(d l hl).2.1;have zu:=(h.2 l hl).1;rw[zx.2 l hl];refine ⟨by omega,u',un',av',hun',hr',fun w hw=>hav' w (by simp only[aN] at hw ⊢;tauto),?_⟩
   have zi:i4 (nw::b::r) l=c9 b.c l+i4 (nw::r) l:=by
    simp only[i4,bL,da];omega
   dsimp only at heq' ⊢;rw[zi];omega
 . have zf:=m3 e.length ((pz+(a.c&&&b.c)) - nw.c) a.c o.1 g.1
    (fun l hl=>by have:=(d l hl).2.1;have:=(g.2 l hl).1;omega)
   refine ⟨zf.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=i l hl;have zw:=(d l hl).1;have x2:=(d l hl).2.1;have zv:=(g.2 l hl).1;rw[zf.2 l hl];refine ⟨by omega,u',un',av',hun',hr',fun w hw=>hav' w (by simp only[aN] at hw ⊢;tauto),?_⟩
   have zi:i4 (nw::a::r) l=c9 a.c l+i4 (nw::r) l:=by
    simp only[i4,bL,da];omega
   dsimp only at heq' ⊢;rw[zi];omega
 . have zf:=m3 e.length ((pz+(a.c&&&b.c)) - nw.c) a.c o.1 g.1
    (fun l hl=>by have:=(d l hl).2.1;have:=(g.2 l hl).1;omega)
   have zr:=m3 e.length (((pz+(a.c&&&b.c)) - nw.c) - a.c) b.c zf.1 h.1
    (fun l hl=>by rw[zf.2 l hl];have:=(d l hl).2.1;have:=(g.2 l hl).1;have:=(h.2 l hl).1;omega)
   refine ⟨zr.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=i l hl;have zw:=(d l hl).1;have x2:=(d l hl).2.1;have zv:=(g.2 l hl).1;have zu:=(h.2 l hl).1;rw[zr.2 l hl,zf.2 l hl];refine ⟨by omega,u',un',av',hun',hr',hav',?_⟩
   have zi:i4 (nw::a::b::r) l=c9 a.c l+c9 b.c l+i4 (nw::r) l:=by
    simp only[i4,bL,da];omega
   dsimp only at heq' ⊢;rw[zi];omega
lemma iB {M:ℕ} {m:ℕ->ad ℕ} {zc:W (ℕ×ℕ)} {d:W (ℕ×ℕ)}
  (y:∀ p ∈ d,p.1&&&M=p.1)
  {k pz:ℕ} {ws r:W N} {a nw:N}
  (zd:e4 M zc d a)
  (za:nw.tt=M^^^a.tt) (ze:nw.c=a.c)
  (z2:nw.tt ∈ g8 M a.tt)
  (v:ws.Perm (a::r))
  (n:r7 m d (k+1) 1 pz ws)
  (i:∀ l < d.length,32<=c9 pz l)
  (o:ac) :
  let z:=pz - a.c
  let pz':=if o then z - a.c else z
  let zh:=if o then nw::a::r else nw::r
  r7 m d k 0 pz' zh /\
  (z < 64^d.length/\∀ l < d.length,c9 z l<=62/\c9 z l=c9 pz l - c9 a.c l):=by
 have g:=n5 zd
 have e:=m3 d.length pz a.c n.1 g.1 (fun l hl=>by
  have:=i l hl;have:=(g.2 l hl).1;omega)
 have h:∀ l (hl:l < d.length),
   let z1:=(d.getD l (0,0)).1;let lb_l:=(d.getD l (0,0)).2
   ∃ u' un':ℕ,∃ av':ad ℕ,
    un'+0<=1 /\
    n3 (f1 z1) (g8 z1) u' un' (m z1) av' /\
    (∀ w ∈ (nw::a::r),k7 z1 av' (w.tt&&&z1)) /\
    c9 (pz - a.c) l+lb_l+i4 (nw::r) l=32+u'+k:=by
  intro l hl
  have zb:d.getD l (0,0) ∈ d:=by
   rw[cw,cx hl];exact cc hl
  obtain ⟨_,u,un,av,hun,t,f,heq⟩:=n.2 l hl;have j:a ∈ ws:=v.mem_iff.mpr (by simp);have s:∀ x ∈ r,x ∈ ws:=fun x hx=>v.mem_iff.mpr (by simp[hx])
  have hsum_ws:i4 ws l=c9 a.c l+i4 r l:=by
   rw[Ib v l];simp only[i4,bL,da]
  have hsum_nwr:i4 (nw::r) l=c9 a.c l+i4 r l:=by
   simp only[i4,bL,da,ze]
  have hca1:=(g.2 l hl).1;have zg:=i l hl;rw[e.2 l hl]
  by_cases hca0:c9 a.c l=0
  . rcases Hh (y _ zb) av (f a j) z2 with q | ⟨a',ha',hz'⟩
    . refine ⟨u+1,un,av,by omega,Hc t,?_,by omega⟩;intro w hw;simp only[aN] at hw;rcases hw with rfl | hwa | z0
      . exact q
      . rw[hwa];exact f a j
      . exact f w (s w z0)
    . refine ⟨u+1,un+1,insert (nw.tt&&&(d.getD l (0,0)).1) av,by omega,Hf t ha' hz',?_,by omega⟩;intro w hw;simp only[aN] at hw;rcases hw with rfl | hwa | z0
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
    have q:k7 (d.getD l (0,0)).1 av (nw.tt&&&(d.getD l (0,0)).1):=by
     rw[za,I7 (y _ zb)];rcases (v5 _ _).mp ((g.2 l hl).2 hca1') with h0 | h1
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
 . have zf:=m3 d.length (pz - a.c) a.c e.1 g.1
    (fun l hl=>by rw[e.2 l hl];have:=i l hl;have:=(g.2 l hl).1;omega)
   refine ⟨zf.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=h l hl;have h62:=(n.2 l hl).1;have zg:=i l hl;have hca:=(g.2 l hl).1;rw[zf.2 l hl,e.2 l hl];refine ⟨by omega,u',un',av',hun',hr',hav',?_⟩
   have hsc:i4 (nw::a::r) l=c9 a.c l+i4 (nw::r) l:=by
    simp only[i4,bL,da];omega
   rw[e.2 l hl] at heq';omega
lemma Ad {M:ℕ} {d u:W (ℕ×ℕ)}
  (i g sz ls pz:ℕ) (e:ac) (l:ℕ->ℕ->W N->ac) (ws:W N)
  (z1:∀ w ∈ ws,e4 M d u w)
  (zb:sz<=g) (ze:e=ble (succ sz) g) :
  ∀ n f,
   ws=f.reverse++n ->
   (w5 M (2^d.length - 1) i g sz ls pz ws n f (b8 f)).any (fun s=>l s.ls s.pz s.ws)=AB ->
    C7 M (2^d.length - 1) i (b8 ws) ls pz e l ws n f=AB:=by
 have z:ble sz g=AB:=ble_eq.mpr zb;intro n;induction n with
 | nil=>intro _ _ h;cases h
 | cons a m ih =>
  intro f y h;simp only[w5,aq,af] at h;change AA (motive:=fun _=>ac) (C7 M (2^d.length - 1) i (b8 ws) ls pz e l ws m (a::f)) AB _=AB;rw[f2,af];rcases h with h1 | h2
  . left;unfold E9 at h1
    cases hp':B0 ls a.tt (xor M a.tt)
    . simp only[hp',aj,↓reduceIte,bc,ae] at h1
    cases hg':beq (land (sub pz a.c) i) i
    . simp only[hp',hg',ai,aj,ae,↓reduceIte,bc] at h1
    cases hf':u8 M (xor M a.tt) ws
    . simp only[hp',hg',hf',ai,aj,ae,↓reduceIte,bc] at h1
    simp only[hp',hg',hf',ai,ae,↓reduceIte,aq,m5,List.any_cons,bc,bq,z,ak,<- ze,m7,af] at h1;simp only[Bi,h8,A8,l4,m7]
    have p:beq (lor (d0 AC ws) a.s1) (2^d.length - 1)=AB:=by
     have z0:a ∈ ws:=y ▸ by simp
     have o:=z1 a z0
     have zc:∀ r,d.length<=r->(d0 AC ws|||a.s1).testBit r=AC:=fun r hr=>by
      rw[au,m4,n1 o]
      have h1:ws.any (fun w=>(f0 AC w).testBit r)=AC:=by
       simp only[AQ];intro w hw;change ¬ w.s0.testBit r=AB;rw[n4 (z1 w hw)];simp[show ¬ r < d.length by omega]
      simp[h1,show ¬ r < d.length by omega]
     have k:∀ (x:ℕ),lor (lor (d0 AC f) (d0 AC m)) a.a0=x ->
       (x=2^d.length - 1\/lor x a.s0=2^d.length - 1) ->
       lor (d0 AC ws) a.s1=2^d.length - 1:=by
      intro x hx v;apply aw;intro r;rw[j2,ax]
      by_cases hr:r < d.length
      . simp only[hr,decide_true]
        have t:(x|||a.s0).testBit r=AB:=by
         rcases v with rfl | v
         . rw[au,ax];simp[hr]
         . rw[<- j2,v,ax];simp[hr]
        rw[<- hx] at t
        have q:d0 AC ws|||a.s1=((d0 AC f|||d0 AC m)|||a.a0)|||a.s0:=by
         rw[y,z9,Ar,o5,<- kF o];apply aw;intro j;simp only[au,f0]
         cases (d0 AC f).testBit j<;>cases (d0 AC m).testBit j<;>cases a.s0.testBit j<;>cases a.a0.testBit j<;>rfl
        rw[q];exact t
      . simp only[hr,decide_false];exact zc r (cy hr)
     apply beq_eq.mpr;rcases h1 with hd | hk
     . have hb:=(ag.mp hd).1;exact k _ rfl (inl (beq_eq.mp hb))
     . have hb:=(ag.mp (ag.mp hk).1).2;exact k _ rfl (inr (beq_eq.mp hb))
    simp only[p,hp',hg',hf',↓reduceIte];rw[af];rcases h1 with hd | hk
    . left;obtain ⟨hb,hn⟩:=ag.mp hd;simp only[hb,hn,↓reduceIte]
    . right;obtain ⟨h1',hn⟩:=ag.mp hk;obtain ⟨h2',zd⟩:=ag.mp h1';obtain ⟨ha,z2⟩:=ag.mp h2';simp only[ha,z2,zd,hn,↓reduceIte]
  . right
    have za:b8 (a::f)=lor (b8 f) a.s0:=by
     change a.s0|||b8 f=b8 f|||a.s0;exact bl _ _
    rw[<- za] at h2;exact ih (a::f) (by simpa[be,bd] using y) h2
lemma O6 {L pz δ c:ℕ}
  (n:pz < 64^L) (j:∀ l < L,32<=c9 pz l)
  (hδ_lt:δ < 64^L) (hδ_le:∀ l < L,c9 δ l<=1)
  (k:c < 64^L) (m:∀ l < L,c9 c l<=1)
  (h1:beq (land (sub pz δ) (g3 L)) (g3 L)=AB)
  (h2:beq (land (sub (sub pz δ) c) (g3 L)) (g3 L)=AB) :
  beq (land (sub pz c) (g3 L)) (g3 L)=AB:=by
 have d:=m3 L pz δ n hδ_lt (fun l hl=>by have:=j l hl;have:=hδ_le l hl;omega)
 have i:∀ l < L,32<=c9 (pz - δ) l :=
  (v4 L (pz - δ) d.1).mp (by simpa[i8,beq_eq] using h1)
 have f:=m3 L (pz - δ) c d.1 k (fun l hl=>by have:=i l hl;have:=m l hl;omega)
 have g:∀ l < L,32<=c9 (pz - δ - c) l :=
  (v4 L (pz - δ - c) f.1).mp (by simpa[i8,beq_eq] using h2)
 have e:=m3 L pz c n k (fun l hl=>by have:=j l hl;have:=m l hl;omega)
 exact beq_eq.mpr ((v4 L (pz - c) e.1).mpr fun l hl=>by
  have hA:=d.2 l hl;have hB:=f.2 l hl;have hC:=e.2 l hl;have hG:=g l hl;omega)
lemma Hj {L x1 y1 x2 y2:ℕ}
  (h:x1 < 64^L/\∀ l < L,c9 x1 l<=1)
  (f:y1 < 64^L/\∀ l < L,c9 y1 l<=1)
  (g:x2 < 64^L/\∀ l < L,c9 x2 l<=1)
  (e:y2 < 64^L/\∀ l < L,c9 y2 l<=1) :
  lor (land x1 y1) (land x2 y2) < 64^L /\
  ∀ l < L,c9 (lor (land x1 y1) (land x2 y2)) l<=1:=by
 have d:∀ a b:ℕ,a < 64^L->b < 64^L->(a&&&b) < 64^L/\(a|||b) < 64^L:=by
  intro a b ha hb;have i:(64:ℕ)^L=2^(6*L):=by rw[BQ]
  rw[i] at ha hb ⊢;constructor
  . exact Nat.and_lt_two_pow a hb
  . exact Nat.or_lt_two_pow ha hb
 have h1:=(d x1 y1 h.1 f.1).1;have h2:=(d x2 y2 g.1 e.1).1;refine ⟨(d _ _ h1 h2).2,fun l hl=>?_⟩;simp only[j2,i8,p5,v6];have a1:=h.2 l hl;have b1:=f.2 l hl;have a2:=g.2 l hl;have b2:=e.2 l hl
 have:∀ p q r s:ℕ,p<=1->q<=1->r<=1->s<=1->((p&&&q)|||(r&&&s))<=1:=by
  intro p q r s hp hq hr hs
  interval_cases p<;>interval_cases q<;>interval_cases r<;>interval_cases s<;>decide
 exact this _ _ _ _ a1 b1 a2 b2
lemma R3 {M:ℕ} {e d:W (ℕ×ℕ)} {w:N} (hw:e4 M e d w) :
  w.nc < 64^d.length/\∀ l < d.length,c9 w.nc l<=1:=by
 have hc:=n5 hw;have h1:n9 d.length < 64^d.length:=Al d.length;have f:(64:ℕ)^d.length=2^(6*d.length):=by rw[BQ]
 rw[hw.hnc];refine ⟨by rw[f];exact Nat.xor_lt_two_pow (f ▸ h1) (f ▸ hc.1),fun l hl=>?_⟩;rw[J3,H9 d.length l hl];have hcl:=(hc.2 l hl).1
 interval_cases c9 w.c l<;>decide
lemma Gy {M:ℕ} {e j:W (ℕ×ℕ)} {ws:W N} {a b:N} (f:ac)
  (k:∀ w ∈ ws,e4 M e j w) (ha:a ∈ ws) (hb:b ∈ ws)
  (h:lor (b8 ws) (land (if f then lor a.lo b.lo else land a.lo b.lo)
   (xor (if f then lor a.lo b.lo else land a.lo b.lo)
        (if f then lor a.hi b.hi else land a.hi b.hi)))=2^e.length - 1) :
  b8 ws=2^e.length - 1:=by
 apply aw;intro r;have ha':=k a ha;have hb':=k b hb;have g:=congrArg (fun x=>x.testBit r) h;rw[j2,i8,t9,au,ar,ay] at g;rw[<- g]
 cases d:(b8 ws).testBit r
 . simp only[ao]
   have m:a.s0.testBit r=AC:=by
    by_contra h1;have ht:a.s0.testBit r=AB:=by cases h2:a.s0.testBit r<;>simp_all
    have i:(b8 ws).testBit r=AB:=by
     rw[m7,m4,bz];exact ⟨a,ha,ht⟩
    rw[i] at d;cases d
   have l:b.s0.testBit r=AC:=by
    by_contra h1;have ht:b.s0.testBit r=AB:=by cases h2:b.s0.testBit r<;>simp_all
    have i:(b8 ws).testBit r=AB:=by
     rw[m7,m4,bz];exact ⟨b,hb,ht⟩
    rw[i] at d;cases d
   rw[ha'.hs0,ha'.hs1,ar,ay] at m;rw[hb'.hs0,hb'.hs1,ar,ay] at l
   cases f<;>simp only[ae,↓reduceIte,i8,j2,ar,au] <;>
   cases hal:a.lo.testBit r<;>cases hah:a.hi.testBit r<;>cases hbl:b.lo.testBit r<;>cases hbh:b.hi.testBit r<;>simp_all
 . simp
lemma jY {M:ℕ} {d e:W (ℕ×ℕ)} {a b:N}
  (ha:e4 M d e a) (hb:e4 M d e b) (f:ac) (r:ℕ) :
  (let g:=if f then lor a.lo b.lo else land a.lo b.lo
   let h:=if f then lor a.hi b.hi else land a.hi b.hi
   land g (xor g h)).testBit r=AB->a.s0.testBit r=AB\/b.s0.testBit r=AB:=by
 cases f <;>
  simp only[ae,↓reduceIte,ha.hs0,ha.hs1,hb.hs0,hb.hs1,
   i8,j2,t9,ar,au,ay] <;>
  cases a.lo.testBit r<;>cases a.hi.testBit r<;>cases b.lo.testBit r<;>cases b.hi.testBit r<;>simp
lemma jZ {M:ℕ} {d e:W (ℕ×ℕ)} {a b:N}
  (ha:e4 M d e a) (hb:e4 M d e b) (f:ac) (r:ℕ) :
  (let g:=if f then lor a.lo b.lo else land a.lo b.lo
   let h:=if f then lor a.hi b.hi else land a.hi b.hi
   xor g h).testBit r=AB->a.s1.testBit r=AB\/b.s1.testBit r=AB:=by
 cases f <;>
  simp only[ae,↓reduceIte,ha.hs1,hb.hs1,
   i8,j2,t9,ar,au,ay] <;>
  cases a.lo.testBit r<;>cases a.hi.testBit r<;>cases b.lo.testBit r<;>cases b.hi.testBit r<;>simp
lemma Q1 {ws e f d:W N} {a b w:N}
  (g:ws=e.reverse++a::(f.reverse++b::d)) (h:w ∈ e8 e f d):w ∈ ws:=by
 rw[g];unfold e8 at h;simp only[bp,List.mem_reverse] at h ⊢;rcases h with h | h | h<;>simp[h]
lemma P0 {M:ℕ} {d f:W (ℕ×ℕ)} {guard:ℕ} {ws i j h:W N} {a b k:N} {isOr:ac}
  (l:∀ w ∈ ws,e4 M d f w) (g:ws=i.reverse++a::(j.reverse++b::h))
  (hk:k=a\/k=b)
  (o:d0 AC (e5 guard isOr a b::k::e8 i j h)=2^d.length - 1) :
  b8 ws=2^d.length - 1:=by
 rw[m7];have ha:e4 M d f a:=l a (g ▸ by simp)
 have hb:e4 M d f b:=l b (g ▸ by simp)
 apply aw;intro r;rw[ax,m4]
 by_cases hr:r < d.length
 . simp only[hr,decide_true,bz]
   have n:(d0 AC (e5 guard isOr a b::k::e8 i j h)).testBit r=AB:=by
    rw[o,ax];simp[hr]
   rw[m4,bz] at n;rcases n with ⟨w,m,e⟩;simp only[aN] at m;rcases m with rfl | rfl | p
   . rcases jY ha hb isOr r e with ha' | hb'
     . exact ⟨a,g ▸ by simp,ha'⟩
     . exact ⟨b,g ▸ by simp,hb'⟩
   . rcases hk with rfl | rfl
     . exact ⟨w,g ▸ by simp,e⟩
     . exact ⟨w,g ▸ by simp,e⟩
   . exact ⟨w,Q1 g p,e⟩
 . simp only[hr,decide_false,AQ];intro w hw;change ¬ w.s0.testBit r=AB;rw[n4 (l w hw)];simp[hr]
lemma hH (ws:W N) (r:ℕ) :
  (e6 ws).testBit r=AB <->
   ∃ l1 w1 l2 w2 l3,ws=l1++w1::l2++w2::l3/\w1.s1.testBit r=AB/\w2.s1.testBit r=AB:=by
 induction ws with
 | nil =>
  simp only[e6,cp,ae,false_iff,not_exists];intro l1 w1 l2 w2 l3 ⟨h,_⟩;cases l1<;>cases h
 | cons w tl ih =>
  simp only[e6,au,ar,af,ah,Ax,bz,ih];constructor
  . rintro (⟨hw,⟨w2,f,e⟩⟩ | ⟨l1,w1,l2,w2,l3,g,h1,h2⟩)
    . obtain ⟨l2,l3,rfl⟩:=AZ f;exact ⟨[],w,l2,w2,l3,by simp,hw,e⟩
    . exact ⟨w::l1,w1,l2,w2,l3,by simp[g],h1,h2⟩
  . rintro ⟨l1,w1,l2,w2,l3,d,h1,h2⟩
    cases l1 with
    | nil =>
     simp only[cq] at d;rcases d with ⟨rfl,rfl⟩;left;exact ⟨h1,⟨w2,by simp,h2⟩⟩
    | cons x l1' =>
     simp only[ci,List.cons.injEq] at d;rcases d with ⟨rfl,rfl⟩;right;exact ⟨l1',w1,l2,w2,l3,rfl,h1,h2⟩
lemma D9 {M:ℕ} {e q:W (ℕ×ℕ)} {n:ℕ}
  {ws k l d:W N} {a b i w:N} {p:ac}
  (zt:(ws.map N.tt).Nodup) (zh:∀ u ∈ ws,e4 M e q u)
  (z:ws=k.reverse++a::(l.reverse++b::d))
  (zj:i=a\/i=b) (t:w ∈ e8 k l d)
  (v:n0 ((2^e.length - 1)^^^e6 ws) w=AC) :
  l9 (2^e.length - 1) (e5 n p a b::i::e8 k l d)=AC:=by
 set o:=2^e.length - 1
 have ha:e4 M e q a:=zh a (z ▸ by simp)
 have hb:e4 M e q b:=zh b (z ▸ by simp)
 have zc:w ∈ ws:=Q1 z t;have s:e4 M e q w:=zh w zc
 have j:(a::b::e8 k l d).map N.tt |>.Nodup:=by
  have hp:List.Perm (a::b::e8 k l d) ws:=by
   rw[z];unfold e8;have h1:List.Perm (k.reverse++a::(l.reverse++b::d)) (a::(k.reverse++(l.reverse++b::d))):=BH
   have h2:List.Perm (k.reverse++(l.reverse++b::d)) (b::(k.reverse++(l.reverse++d))):=by
    rw[<- bd];exact List.perm_middle.trans (by simp)
   exact (h1.trans (List.Perm.cons a h2)).symm
  exact (hp.map N.tt).nodup_iff.mpr zt
 have zo:w.tt≠a.tt:=fun zk=>(bf.mp j).1 (zk ▸ az.mpr ⟨w,ch _ t,rfl⟩);have zn:w.tt≠b.tt:=fun zk=>(bf.mp (bf.mp j).2).1 (zk ▸ az.mpr ⟨w,t,rfl⟩);have z1:(e8 k l d).map N.tt |>.Nodup:=(bf.mp (bf.mp j).2).2
 set g:=e5 n p a b::i::e8 k l d
 have za:∀ r,w.s1.testBit r=AB->(e6 ws).testBit r=AC->(e6 g).testBit r=AC:=by
  intro r z2 zi;by_contra htrue;have ht:(e6 g).testBit r=AB:=by cases h:(e6 g).testBit r<;>simp_all
  rw[hH] at ht;have x:∀ u ∈ ws,u.s1.testBit r=AB->u=w:=fun u hu zq=>I0 ws r zi u hu w zc zq z2;have ha0:a.s1.testBit r=AC:=by cases h:a.s1.testBit r with | false=>rfl | true=>exact absurd (congrArg N.tt (x a (z ▸ by simp) h)).symm zo
  have hb0:b.s1.testBit r=AC:=by cases h:b.s1.testBit r with | false=>rfl | true=>exact absurd (congrArg N.tt (x b (z ▸ by simp) h)).symm zn
  have zl:(e5 n p a b).s1.testBit r=AC:=by
   cases h:(e5 n p a b).s1.testBit r with
   | false=>rfl
   | true=>rcases jZ ha hb p r h with ha' | hb'<;>simp_all
  have zw:i.s1.testBit r=AC:=by rcases zj with rfl | rfl<;>assumption
  rcases ht with ⟨l1,u1,l2,u2,l3,y,zd,zr⟩
  have ze:∃ l1',l1=e5 n p a b::i::l1':=by
   cases l1 with
   | nil=>simp only[g,cq] at y;rw[<- (List.cons.inj y).1,zl] at zd;cases zd
   | cons x1 l1a =>
    cases l1a with
    | nil=>simp only[g,ci,cq] at y;rw[<- (List.cons.inj (List.cons.inj y).2).1,zw] at zd;cases zd
    | cons x2 l1'=>simp only[g,ci] at y;exact ⟨l1',by rw[(List.cons.inj y).1,(List.cons.inj (List.cons.inj y).2).1]⟩
  rcases ze with ⟨l1',rfl⟩;simp only[g,ci,List.cons.injEq] at y;have z0:e8 k l d=l1'++u1::l2++u2::l3:=y.2.2;have zy:u1=w:=x u1 (Q1 z (z0 ▸ by simp)) zd
  have zx:u2=w:=x u2 (Q1 z (z0 ▸ by simp)) zr
  subst zy;subst zx;rw[z0] at z1;simp only[bd,AY,bL,List.nodup_append,bf,bp,aN] at z1;exact z1.2.1.2.2 _ (inl rfl) _ (inl rfl) rfl
 have zb:n0 (o^^^e6 g) w=AC:=by
  unfold n0 at v ⊢;simp only[Bool.or_eq_false_iff] at v ⊢
  have m:∀ f:ℕ,(∀ r,f.testBit r=AB->w.s1.testBit r=AB) ->
    beq (land (o^^^e6 ws) f) 0=AC->beq (land (o^^^e6 g) f) 0=AC:=by
   intro f zu zm;have zs:land (o^^^e6 ws) f≠0:=fun hz=>by rw[beq_eq.mpr hz] at zm;cases zm
   by_contra htr;have hz':land (o^^^e6 g) f=0:=beq_eq.mp (by cases h:beq (land (o^^^e6 g) f) 0<;>simp_all);apply zs;apply aw;intro r;rw[cp,i8,ar]
   cases hm:f.testBit r
   . simp
   . simp only[ap];have z2:=zu r hm;have zv:r < e.length:=by have hs:=n1 s r;rw[z2] at hs;by_contra hge;simp[hge] at hs
     have zg:o.testBit r=AB:=by simp[o,zv]
     have h0':((o^^^e6 g)&&&f).testBit r=AC:=by rw[<- i8,hz',cp]
     rw[ar,hm,ap,ay,zg] at h0'
     cases hd:(e6 ws).testBit r
     . rw[za r z2 hd] at h0';cases h0'
     . rw[ay,zg,hd];rfl
  refine ⟨m w.s0 (fun r hr=>?_) v.1,m w.a0 (fun r hr=>?_) v.2⟩
  . rw[s.hs0,ar,ah] at hr;exact hr.2
  . rw[s.ha0,s.hs0,ay,ar] at hr
    cases zp:w.s1.testBit r<;>simp[zp] at hr;rfl
 rw[J1]
 have zf:g.all (n0 (o^^^e6 g))=AC:=by
  rw[List.all_eq_false];exact ⟨w,ch _ (ch _ t),by simp[zb]⟩
 simp[zf]
lemma E3 {ws e f d:W N} {a b w:N}
  (g:ws=e.reverse++a::(f.reverse++b::d))
  (hw:w ∈ ws) (j:w.tt≠a.tt) (i:w.tt≠b.tt):w ∈ e8 e f d:=by
 rw[g] at hw;unfold e8;simp only[bp,aN] at hw ⊢;rcases hw with h | rfl | h | rfl | h
 . exact inl h
 . exact absurd rfl j
 . exact inr (inl h)
 . exact absurd rfl i
 . exact inr (inr h)
lemma Gu {ws:W N} (d:(ws.map N.tt).Nodup)
  {x y:N} (hx:x ∈ ws) (hy:y ∈ ws) (e:x.tt=y.tt):x=y:=by
 induction ws with
 | nil=>cases hx
 | cons z zs ih =>
  simp only[bL,bf,az] at d;rcases aN.mp hx with rfl | hx'<;>rcases aN.mp hy with rfl | hy'
  . rfl
  . exact absurd ⟨y,hy',e.symm⟩ d.1
  . exact absurd ⟨x,hx',e⟩ d.1
  . exact ih d.2 hx' hy'
lemma jB {ws l n j:W N} {a b u1 u2:N}
  (g:(ws.map N.tt).Nodup) (h:ws=l.reverse++a::(n.reverse++b::j))
  (P:N->ac) (hf:ws.filter P=[u1,u2]) (o:¬ (a.tt=u1.tt/\b.tt=u2.tt)) :
  ∃ w ∈ e8 l n j,P w=AB:=by
 have e:u1 ∈ ws.filter P:=by rw[hf];simp
 have d:u2 ∈ ws.filter P:=by rw[hf];simp
 by_cases h1:u1.tt≠a.tt/\u1.tt≠b.tt
 . exact ⟨u1,E3 h (ca.mp e).1 h1.1 h1.2,(ca.mp e).2⟩
 by_cases h2:u2.tt≠a.tt/\u2.tt≠b.tt
 . exact ⟨u2,E3 h (ca.mp d).1 h2.1 h2.2,(ca.mp d).2⟩
 exfalso;have f:((ws.filter P).map N.tt).Nodup:=g.sublist (List.filter_sublist.map N.tt);rw[hf] at f;have k:u1.tt≠u2.tt:=by simp only[bL,List.map_nil,bf,BO] at f;exact f.1
 have h1':u1.tt=a.tt\/u1.tt=b.tt:=by by_cases ha:u1.tt=a.tt;exact inl ha;right;by_contra hb;exact h1 ⟨ha,hb⟩
 have h2':u2.tt=a.tt\/u2.tt=b.tt:=by by_cases ha:u2.tt=a.tt;exact inl ha;right;by_contra hb;exact h2 ⟨ha,hb⟩
 rcases h1' with h1a | m<;>rcases h2' with q | h2b
 . exact k (h1a.trans q.symm)
 . exact o ⟨h1a.symm,h2b.symm⟩
 . rw[h] at hf g
   have i:a.tt≠b.tt:=by
    rw[AY,bL,AY,bL] at g;exact fun he=>(bf.mp (List.nodup_append.mp g).2.1).1 (by simp[he])
   have s:P a=AB:=by rw[<- Gu g (h ▸ (ca.mp d).1) (by simp) q];exact (ca.mp d).2
   have r:P b=AB:=by rw[<- Gu g (h ▸ (ca.mp e).1) (by simp) m];exact (ca.mp e).2
   simp only[List.filter_append,BG,s,r,↓reduceIte] at hf
   cases hp:l.reverse.filter P with
   | nil=>rw[hp,cq] at hf;exact i ((List.cons.inj hf).1 ▸ m)
   | cons x xs=>rw[hp,ci] at hf;have p:=congrArg List.length hf;simp at p;omega
 . exact k (m.trans h2b.symm)
lemma jA {ws k l i:W N} {a b u1 u2 u3:N} {us:W N}
  (m:(ws.map N.tt).Nodup) (j:ws=k.reverse++a::(l.reverse++b::i))
  (P:N->ac) (hf:ws.filter P=u1::u2::u3::us) :
  ∃ w ∈ e8 k l i,P w=AB:=by
 have d:((ws.filter P).map N.tt).Nodup:=m.sublist (List.filter_sublist.map N.tt);rw[hf] at d;simp only[bL,bf,aN,not_or] at d;have g:u1 ∈ ws.filter P:=by rw[hf];simp
 have f:u2 ∈ ws.filter P:=by rw[hf];simp
 have e:u3 ∈ ws.filter P:=by rw[hf];simp
 by_cases c1:u1.tt≠a.tt/\u1.tt≠b.tt
 . exact ⟨u1,E3 j (ca.mp g).1 c1.1 c1.2,(ca.mp g).2⟩
 by_cases c2:u2.tt≠a.tt/\u2.tt≠b.tt
 . exact ⟨u2,E3 j (ca.mp f).1 c2.1 c2.2,(ca.mp f).2⟩
 by_cases c3:u3.tt≠a.tt/\u3.tt≠b.tt
 . exact ⟨u3,E3 j (ca.mp e).1 c3.1 c3.2,(ca.mp e).2⟩
 exfalso;have e1:u1.tt=a.tt\/u1.tt=b.tt:=by by_cases h:u1.tt=a.tt;exact inl h;right;by_contra h';exact c1 ⟨h,h'⟩
 have e2:u2.tt=a.tt\/u2.tt=b.tt:=by by_cases h:u2.tt=a.tt;exact inl h;right;by_contra h';exact c2 ⟨h,h'⟩
 have e3:u3.tt=a.tt\/u3.tt=b.tt:=by by_cases h:u3.tt=a.tt;exact inl h;right;by_contra h';exact c3 ⟨h,h'⟩
 rcases e1 with h1 | h1<;>rcases e2 with h2 | h2<;>rcases e3 with h3 | h3 <;>
  first | exact d.1.1 (h1.trans h2.symm) | exact d.1.2.1 (h1.trans h3.symm) | exact d.2.1.1 (h2.trans h3.symm)
lemma kD {M:ℕ} {zd n:W (ℕ×ℕ)} (j sz ls pz:ℕ)
  (t:ℕ->ℕ->W N->ac) (ws:W N)
  (ze:(ws.map N.tt).Nodup) (za:∀ w ∈ ws,e4 M zd n w)
  (z0:pz < 64^n.length) (zf:∀ l < n.length,32<=c9 pz l)
  (xk:succ sz=j) :
  (j0 M (2^zd.length - 1) (g3 n.length) AB j sz ls pz ws ws [] 0).any (fun s=>t s.ls s.pz s.ws)=AB ->
   F6 M (2^zd.length - 1) (g3 n.length) (shiftRight (g3 n.length) 5) (b8 ws) ls pz t ws (g0 (fun _=>AC) ws)=AB:=by
 let e:=g3 n.length;let k:=2^zd.length - 1;let ck (w:N):=beq (land (sub pz w.c) e) e;have x2:ble (sub sz 1) j=AB:=ble_eq.mpr (by change sz - 1<=j;omega);have x1:ble sz j=AB:=ble_eq.mpr (by omega);have zz:ble (succ sz) j=AB:=ble_eq.mpr (by omega);have xc:beq sz j=AC:=by cases h:beq sz j with | false=>rfl | true=>have:=beq_eq.mp h;omega
 have xb:beq (succ sz) j=AB:=beq_eq.mpr xk;have xa:beq (succ (succ sz)) j=AC:=by cases h:beq (succ (succ sz)) j with | false=>rfl | true=>have:=beq_eq.mp h;omega
 have zu:∀ (ck':N->ac) (m:ac) (f:N->N->ac) a b g i d,
   ws=g.reverse++a::(i.reverse++b::d) ->
   ((l9 k (e5 e m a b::a::e8 g i d)=AB \/
    l9 k (e5 e m a b::b::e8 g i d)=AB)->f a b=AB) ->
   (k8 M k e AB j sz ls pz ws a b a.s1 b.s1 (lor (c7 g) (c7 i)) (e8 g i d) d m).any (fun s=>t s.ls s.pz s.ws)=AB ->
   i9 ls a.tt b.tt (if m then lor a.tt b.tt else land a.tt b.tt)=AB /\
   (if m then p0 M k e (shiftRight e 5) pz (beq (b8 ws) k) t ws
    a (f a b&&ck a) b (f a b&&ck b)
    (lor (c7 g) (c7 i)) (c7 d) g i (g0 ck' d) (lor a.tt b.tt)
    else o9 k e (shiftRight e 5) pz (beq (b8 ws) k) t ws
    a (f a b&&ck a) b (f a b&&ck b)
    (lor (c7 g) (c7 i)) (c7 d) g i (g0 ck' d) (land a.tt b.tt))=AB:=by
  intro ck' m f a b g i d o zk h;have zn:a ∈ ws:=o ▸ by simp
  have zm:b ∈ ws:=o ▸ by simp
  have q:=za a zn;have p:=za b zm;have z2:a.c < 64^n.length/\∀ l < n.length,c9 a.c l<=1:=⟨(n5 q).1,fun l hl=>((n5 q).2 l hl).1⟩;have z1:b.c < 64^n.length/\∀ l < n.length,c9 b.c l<=1:=⟨(n5 p).1,fun l hl=>((n5 p).2 l hl).1⟩;have hδ_and:=Hj ⟨q.ha.1,fun l hl=>(q.ha.2 l hl).1⟩ (R3 p) ⟨p.ha.1,fun l hl=>(p.ha.2 l hl).1⟩ (R3 q);have hδ_or:=Hj ⟨q.hb.1,fun l hl=>(q.hb.2 l hl).1⟩ (R3 p) ⟨p.hb.1,fun l hl=>(p.hb.2 l hl).1⟩ (R3 q)
  cases m<;>(
   unfold k8 at h
   simp only[ae,↓reduceIte,x2,x1,zz,xc,xb,xa,
    aj,ak,an,ao,ap,k6] at h
   first
   | (
    cases u:i9 ls a.tt b.tt (land a.tt b.tt)
    . rw[u] at h;simp at h
    cases z:beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) e) e
    . rw[u,z] at h;simp at h
    cases hf:n6 (land a.tt b.tt) ws
    . rw[u,z,hf] at h;simp at h
    simp only[u,z,hf,ai,ae,↓reduceIte,aq,m5,m6,af] at h)
   | (
    cases u:i9 ls a.tt b.tt (lor a.tt b.tt)
    . rw[u] at h;simp at h
    cases z:beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) e) e
    . rw[u,z] at h;simp at h
    cases hf:n7 M (lor a.tt b.tt) ws
    . rw[u,z,hf] at h;simp at h
    simp only[u,z,hf,ai,ae,↓reduceIte,aq,m5,m6,af] at h)
   refine ⟨u,?_⟩;simp only[o9,p0,ae,↓reduceIte];apply g5 z;rw[f2,f2,f2,af,af,af];rcases h with ((h1 | h2) | h3) | h4
   . left;obtain ⟨hb,hn⟩:=ag.mp h1;simp only[<- k6] at hb;apply g5 hb
     first | unfold J4 | unfold J7
     apply g5 hf;(first | unfold j6 | unfold j7);simp only[l4,m9];exact hn
   . right;left;obtain ⟨h1',h2'⟩:=ag.mp h2;obtain ⟨h1'',zq⟩:=ag.mp h1';obtain ⟨zx,hb⟩:=ag.mp h1'';obtain ⟨zg,hn⟩:=ag.mp h2';have xg:f a b=AB:=zk (inl (by simpa[e5] using zg))
     have xm:ck a=AB:=by
      first
      | exact O6 z0 zf hδ_and.1 hδ_and.2 z2.1 z2.2 z zx
      | exact O6 z0 zf hδ_or.1 hδ_or.2 z2.1 z2.2 z zx
     apply g5 (by simp[xg,xm]);simp only[<- k6] at hb;apply g5 hb
     first | unfold C5 | unfold C6
     apply g5 zx;simp only[<- k6] at zq;apply g5 zq
     first
     | (have hd:=z6 k (e5 e AC a b) a g i (g0 ck' d);simp only[e5,ae,↓reduceIte,m9] at hd;rw[<- hd] at zg)
     | (have hd:=z6 k (e5 e AB a b) a g i (g0 ck' d);simp only[e5,↓reduceIte,m9] at hd;rw[<- hd] at zg)
     apply g5 zg;apply g5 hf;(first | unfold j6 | unfold j7);simp only[l4,m9];exact hn
   . right;right;left;obtain ⟨h1',h2'⟩:=ag.mp h3;obtain ⟨h1'',zq⟩:=ag.mp h1';obtain ⟨zv,hb⟩:=ag.mp h1'';obtain ⟨zg,hn⟩:=ag.mp h2';have xg:f a b=AB:=zk (inr (by simpa[e5] using zg))
     have xl:ck b=AB:=by
      first
      | exact O6 z0 zf hδ_and.1 hδ_and.2 z1.1 z1.2 z zv
      | exact O6 z0 zf hδ_or.1 hδ_or.2 z1.1 z1.2 z zv
     apply g5 (by simp[xg,xl]);simp only[<- k6] at hb;apply g5 hb
     first | unfold C5 | unfold C6
     apply g5 zv;simp only[<- k6] at zq;apply g5 zq
     first
     | (have hd:=z6 k (e5 e AC a b) b g i (g0 ck' d);simp only[e5,ae,↓reduceIte,m9] at hd;rw[<- hd] at zg)
     | (have hd:=z6 k (e5 e AB a b) b g i (g0 ck' d);simp only[e5,↓reduceIte,m9] at hd;rw[<- hd] at zg)
     apply g5 zg;apply g5 hf;(first | unfold j6 | unfold j7);simp only[l4,m9];exact hn
   . right;right;right;obtain ⟨zw,h2'⟩:=ag.mp h4;obtain ⟨zl,hn⟩:=ag.mp h2'
     first
     | (have hc:=(O9 (e5 e AC a b) a b g i d).symm;simp only[e5,ae,↓reduceIte] at hc;rw[<- o] at hc;rw[<- hc] at zl;have y:=Gy AC za zn zm (beq_eq.mp zl);have zo:beq (b8 ws) k=AB:=beq_eq.mpr y;apply g5 zo;unfold Av;apply g5 zw;rw[y] at zl;apply g5 zl)
     | (have hc:=(O9 (e5 e AB a b) a b g i d).symm;simp only[e5,↓reduceIte] at hc;rw[<- o] at hc;rw[<- hc] at zl;have y:=Gy AB za zn zm (beq_eq.mp zl);have zo:beq (b8 ws) k=AB:=beq_eq.mpr y;apply g5 zo;unfold Ay;apply g5 zw;rw[y] at zl;apply g5 zl)
     apply g5 hf;(first | unfold j6 | unfold j7);simp only[l4,m9];exact hn)
 have r:∀ (ck':N->ac) (f:N->N->ac)
   (fA fO:N->ac->N->ac->ℕ->ℕ->W N->W N->e0->ℕ->ac),
   (∀ m a b g i d,ws=g.reverse++a::(i.reverse++b::d) ->
    (l9 k (e5 e m a b::a::e8 g i d)=AB \/
     l9 k (e5 e m a b::b::e8 g i d)=AB)->f a b=AB) ->
   (∀ a b zc x g i d tt,o9 k e (shiftRight e 5) pz (beq (b8 ws) k) t ws a (f a b&&ck a) b (f a b&&ck b) zc x g i d tt=AB->fA a (ck' a) b (ck' b) zc x g i d tt=AB) ->
   (∀ a b zc x g i d tt,p0 M k e (shiftRight e 5) pz (beq (b8 ws) k) t ws a (f a b&&ck a) b (f a b&&ck b) zc x g i d tt=AB->fO a (ck' a) b (ck' b) zc x g i d tt=AB) ->
   (j0 M k e AB j sz ls pz ws ws [] 0).any (fun s=>t s.ls s.pz s.ws)=AB ->
   x4 ls fA fO (g0 ck' ws)=AB:=by
  intro ck' f fA fO zk xo xn v
  rw[P6 ck' ls fA fO
   (fun a b zc x _ _ g i d tt=>fA a (ck' a) b (ck' b) zc x g i (g0 ck' (m2 d)) tt)
   (fun a b zc x _ _ g i d tt=>fO a (ck' a) b (ck' b) zc x g i (g0 ck' (m2 d)) tt)
   (fun _ _ _ _ _ _ _=>by simp only[j8])
   (fun _ _ _ _ _ _ _=>by simp only[j8]) ws]
  exact P4 M k e j sz ls pz t ws ze _ _
   (fun a b g i d o h=>by have ⟨hp,hd⟩:=zu ck' AC f a b g i d o (zk AC a b g i d o) h;exact ⟨hp,by simpa only[j8,ae,↓reduceIte] using xo a b _ _ g i _ _ (by simpa only[ae,↓reduceIte] using hd)⟩)
   (fun a b g i d o h=>by have ⟨hp,hd⟩:=zu ck' AB f a b g i d o (zk AB a b g i d o) h;exact ⟨hp,by simpa only[j8,↓reduceIte] using xn a b _ _ g i _ _ (by simpa only[↓reduceIte] using hd)⟩) v
 intro v;change F6 M k e (shiftRight e 5) (b8 ws) ls pz t ws (g0 (fun _=>AC) ws)=AB;unfold F6
 cases zb:beq (b8 ws) k
 . rw[v7];simp only[BR,Nat.zero_and,t9];rw[Ia]
   cases hf:ws.filter (fun w=>!n0 (k^^^e6 ws) w) with
   | nil =>
    rw[R1];exact r ck (fun _ _=>AB) _ _ (fun _ _ _ _ _ _ _ _=>rfl) (fun _ _ _ _ _ _ _ _=>by rw[zb];simp only[ak,E6];exact id) (fun _ _ _ _ _ _ _ _=>by rw[zb];simp only[ak,E8];exact id) v
   | cons u1 xj =>
    cases xj with
    | nil =>
     have xf:∀ m a b g i d,ws=g.reverse++a::(i.reverse++b::d) ->
       (l9 k (e5 e m a b::a::e8 g i d)=AB \/
        l9 k (e5 e m a b::b::e8 g i d)=AB)->(beq a.tt u1.tt||beq b.tt u1.tt)=AB:=by
      intro m a b g i d o hd;rw[af,beq_eq,beq_eq];by_contra zy;push Not at zy;have zt:u1 ∈ ws.filter (fun w=>!n0 (k^^^e6 ws) w):=by rw[hf];simp
      have zs:=E3 o (ca.mp zt).1 zy.1.symm zy.2.symm;have zr:n0 (k^^^e6 ws) u1=AC:=by simpa using (ca.mp zt).2
      rcases hd with hda | zj
      . rw[D9 ze za o (inl rfl) zs zr] at hda;cases hda
      . rw[D9 ze za o (inr rfl) zs zr] at zj;cases zj
     exact r (fun _=>AC) (fun a b=>beq a.tt u1.tt||beq b.tt u1.tt) _ _ xf
      (fun a b _ _ _ _ _ _=>by rw[zb];cases beq a.tt u1.tt<;>cases beq b.tt u1.tt<;>simp only[ao,an,al,ak,E6,C1];all_goals exact id)
      (fun a b _ _ _ _ _ _=>by rw[zb];cases beq a.tt u1.tt<;>cases beq b.tt u1.tt<;>simp only[ao,an,al,ak,E8,C2];all_goals exact id) v
    | cons u2 xi =>
     cases xi with
     | nil =>
      have xe:∀ m a b g i d,ws=g.reverse++a::(i.reverse++b::d) ->
        (l9 k (e5 e m a b::a::e8 g i d)=AB \/
         l9 k (e5 e m a b::b::e8 g i d)=AB)->(beq a.tt u1.tt&&beq b.tt u2.tt)=AB:=by
       intro m a b g i d o hd;rw[ah,beq_eq,beq_eq];by_contra xh;obtain ⟨w,zi,zp⟩:=jB ze o (fun w=>!n0 (k^^^e6 ws) w) hf xh;have zh:n0 (k^^^e6 ws) w=AC:=by simpa using zp
       rcases hd with hda | zj
       . rw[D9 ze za o (inl rfl) zi zh] at hda;cases hda
       . rw[D9 ze za o (inr rfl) zi zh] at zj;cases zj
      exact r (fun _=>AC) (fun a b=>beq a.tt u1.tt&&beq b.tt u2.tt) _ _ xe
       (fun a b _ _ _ _ _ _=>by rw[zb];cases beq a.tt u1.tt<;>cases beq b.tt u2.tt<;>simp only[al,ak,E6,C1];all_goals exact id)
       (fun a b _ _ _ _ _ _=>by rw[zb];cases beq a.tt u1.tt<;>cases beq b.tt u2.tt<;>simp only[al,ak,E8,C2];all_goals exact id) v
     | cons u3 tl3 =>
      have xd:∀ m a b g i d,ws=g.reverse++a::(i.reverse++b::d) ->
        (l9 k (e5 e m a b::a::e8 g i d)=AB \/
         l9 k (e5 e m a b::b::e8 g i d)=AB)->AC=AB:=by
       intro m a b g i d o hd;obtain ⟨w,zi,zp⟩:=jA ze o (fun w=>!n0 (k^^^e6 ws) w) hf;have zh:n0 (k^^^e6 ws) w=AC:=by simpa using zp
       rcases hd with hda | zj
       . rw[D9 ze za o (inl rfl) zi zh] at hda;cases hda
       . rw[D9 ze za o (inr rfl) zi zh] at zj;cases zj
      rw[Hi];exact r (fun _=>AC) (fun _ _=>AC) _ _ xd (fun _ _ _ _ _ _ _ _=>by rw[zb];simp only[al,C1];exact id) (fun _ _ _ _ _ _ _ _=>by rw[zb];simp only[al,C2];exact id) v
 . rw[R1];exact r ck (fun _ _=>AB) _ _ (fun _ _ _ _ _ _ _ _=>rfl) (fun _ _ _ _ _ _ _ _=>by rw[zb];simp only[ak];exact id) (fun _ _ _ _ _ _ _ _=>by rw[zb];simp only[ak];exact id) v
lemma kC {M:ℕ} {n za:W (ℕ×ℕ)} (guard d ls pz:ℕ)
  (m:ℕ->ℕ->W N->ac) (ws:W N)
  (ze:(ws.map N.tt).Nodup) (z0:∀ w ∈ ws,e4 M n za w) :
  (j0 M (2^n.length - 1) guard AB d d ls pz ws ws [] 0).any (fun s=>m s.ls s.pz s.ws)=AB ->
   K2 M (2^n.length - 1) guard (shiftRight guard 5) (b8 ws) ls pz m ws (g0 (fun _=>AC) ws)=AB:=by
 set l:=2^n.length - 1
 have v:ble (sub d 1) d=AB:=ble_eq.mpr (by change d - 1<=d;omega);have u:ble d d=AB:=ble_eq.mpr (le_refl _);have t:ble (succ d) d=AC:=by cases h:ble (succ d) d with | false=>rfl | true=>have:=ble_eq.mp h;omega
 have y:beq d d=AB:=beq_eq.mpr rfl;have x:beq (succ d) d=AC:=by cases h:beq (succ d) d with | false=>rfl | true=>have:=beq_eq.mp h;omega
 intro r;unfold K2
 cases z1:beq (b8 ws) l
 . rw[P6 (fun _=>AC) ls _ _
    (fun a b z2 q _ _ i j f tt=>I2 l guard (shiftRight guard 5) pz m ws a b z2 q i j (g0 (fun _=>AC) (m2 f)) tt)
    (fun a b z2 q _ _ i j f tt=>I4 M l guard (shiftRight guard 5) pz m ws a b z2 q i j (g0 (fun _=>AC) (m2 f)) tt)
    (fun _ _ _ _ _ _ _=>by simp only[j8])
    (fun _ _ _ _ _ _ _=>by simp only[j8]) ws]
   refine P4 M l guard d d ls pz m ws ze _ _ ?_ ?_ r
   all_goals (
    intro a b i j f z h;unfold k8 at h
    simp only[ae,↓reduceIte,v,u,t,y,x,
     aj,ak,al,an,ap,k6] at h
    first
    | (
     cases e:i9 ls a.tt b.tt (land a.tt b.tt)
     . rw[e] at h;simp at h
     cases g:beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) guard) guard
     . rw[e,g] at h;simp at h
     cases hf:n6 (land a.tt b.tt) ws
     . rw[e,g,hf] at h;simp at h
     simp only[e,g,hf,ai,ae,↓reduceIte,aq,bc,m5,m6,af,bq] at h)
    | (
     cases e:i9 ls a.tt b.tt (lor a.tt b.tt)
     . rw[e] at h;simp at h
     cases g:beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) guard) guard
     . rw[e,g] at h;simp at h
     cases hf:n7 M (lor a.tt b.tt) ws
     . rw[e,g,hf] at h;simp at h
     simp only[e,g,hf,ai,ae,↓reduceIte,aq,bc,m5,m6,af,bq] at h)
    refine ⟨rfl,?_⟩
    first | unfold I2 | unfold I4
    simp only[j8];rcases h with (h1 | h2) | h3
    . obtain ⟨h1',h2'⟩:=ag.mp h1;obtain ⟨hb,o⟩:=ag.mp h1';obtain ⟨p,hn⟩:=ag.mp h2';simp only[<- k6] at hb;apply g5 hb;apply g5 g;simp only[<- k6] at o;rw[<- f2] at o;apply g5 o
      first
      | (have hd:=O5 l (e5 guard AC a b) i j (g0 (fun _=>AC) f);simp only[e5,ae,↓reduceIte,m9] at hd;rw[<- hd] at p)
      | (have hd:=O5 l (e5 guard AB a b) i j (g0 (fun _=>AC) f);simp only[e5,↓reduceIte,m9] at hd;rw[<- hd] at p)
      apply g5 p;apply g5 hf;(first | unfold j6 | unfold j7);simp only[l4,m9];exact hn
    . exfalso;obtain ⟨_,h2'⟩:=ag.mp h2;obtain ⟨k,_⟩:=ag.mp h2'
      have zb:b8 ws=l:=by
       first
       | exact P0 z0 z (inl rfl) (isOr:=AC) (guard:=guard) (beq_eq.mp (by simpa[e5] using k))
       | exact P0 z0 z (inl rfl) (isOr:=AB) (guard:=guard) (beq_eq.mp (by simpa[e5] using k))
      rw[beq_eq.mpr zb] at z1;cases z1
    . exfalso;obtain ⟨_,h3'⟩:=ag.mp h3;obtain ⟨k,_⟩:=ag.mp h3'
      have zb:b8 ws=l:=by
       first
       | exact P0 z0 z (inr rfl) (isOr:=AC) (guard:=guard) (beq_eq.mp (by simpa[e5] using k))
       | exact P0 z0 z (inr rfl) (isOr:=AB) (guard:=guard) (beq_eq.mp (by simpa[e5] using k))
      rw[beq_eq.mpr zb] at z1;cases z1)
 . rw[R6];unfold Bf;refine P4 M l guard d d ls pz m ws ze _ _ ?_ ?_ r
   all_goals (
    intro a b i j f _ h;unfold k8 at h
    simp only[ae,↓reduceIte,v,u,t,y,x,
     aj,ak,al,an,ap,k6] at h
    first
    | (
     cases e:i9 ls a.tt b.tt (land a.tt b.tt)
     . rw[e] at h;simp at h
     cases g:beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) guard) guard
     . rw[e,g] at h;simp at h
     cases hf:n6 (land a.tt b.tt) ws
     . rw[e,g,hf] at h;simp at h
     simp only[e,g,hf,ai,ae,↓reduceIte,aq,bc,m5,m6,af,bq] at h)
    | (
     cases e:i9 ls a.tt b.tt (lor a.tt b.tt)
     . rw[e] at h;simp at h
     cases g:beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) guard) guard
     . rw[e,g] at h;simp at h
     cases hf:n7 M (lor a.tt b.tt) ws
     . rw[e,g,hf] at h;simp at h
     simp only[e,g,hf,ai,ae,↓reduceIte,aq,bc,m5,m6,af,bq] at h)
    refine ⟨rfl,?_⟩;dsimp only;apply g5 g;rw[f2,af];rcases h with (h1 | h2) | h3
    . left;obtain ⟨h1',h2'⟩:=ag.mp h1;obtain ⟨hb,o⟩:=ag.mp h1';obtain ⟨p,hn⟩:=ag.mp h2';simp only[<- k6] at hb;apply g5 hb;simp only[<- k6] at o;rw[<- f2] at o;apply g5 o
      first
      | (have hd:=P2 l (e5 guard AC a b) i j (f9 f);simp only[e5,ae,↓reduceIte,j8] at hd;rw[<- hd] at p)
      | (have hd:=P2 l (e5 guard AB a b) i j (f9 f);simp only[e5,↓reduceIte,j8] at hd;rw[<- hd] at p)
      apply g5 p;apply g5 hf;(first | unfold j6 | unfold j7);simp only[l4,j8];exact hn
    . right;rw[f2,af];left;obtain ⟨zd,h2'⟩:=ag.mp h2;obtain ⟨k,hn⟩:=ag.mp h2'
      first
      | (have hc:=(z7 (e5 guard AC a b) a i j f).symm;simp only[e5,ae,↓reduceIte] at hc;rw[<- hc] at k)
      | (have hc:=(z7 (e5 guard AB a b) a i j f).symm;simp only[e5,↓reduceIte] at hc;rw[<- hc] at k)
      apply g5 k;apply g5 zd;apply g5 hf;(first | unfold j6 | unfold j7);simp only[l4,j8];exact hn
    . right;rw[f2,af];right;obtain ⟨zc,h2'⟩:=ag.mp h3;obtain ⟨k,hn⟩:=ag.mp h2'
      first
      | (have hc:=(z7 (e5 guard AC a b) b i j f).symm;simp only[e5,ae,↓reduceIte] at hc;rw[<- hc] at k)
      | (have hc:=(z7 (e5 guard AB a b) b i j f).symm;simp only[e5,↓reduceIte] at hc;rw[<- hc] at k)
      apply g5 k;apply g5 zc;apply g5 hf;(first | unfold j6 | unfold j7);simp only[l4,j8];exact hn)
lemma kE (i o e d sz ls pz:ℕ) (l:ℕ->ℕ->W N->ac) (ws:W N)
  (z0:(ws.map N.tt).Nodup) (hsz:succ sz < d) :
  (j0 i o e AB d sz ls pz ws ws [] 0).any (fun s=>l s.ls s.pz s.ws)=AB ->
   K3 i o e (shiftRight e 5) ls pz (beq (succ (succ sz)) d) l ws (f9 ws)=AB:=by
 have v:ble (sub sz 1) d=AB:=ble_eq.mpr (by change sz - 1<=d;omega);have u:ble sz d=AB:=ble_eq.mpr (by omega);have t:ble (succ sz) d=AB:=ble_eq.mpr (by omega);have x:beq sz d=AC:=by cases h:beq sz d with | false=>rfl | true=>have:=beq_eq.mp h;omega
 have w:beq (succ sz) d=AC:=by cases h:beq (succ sz) d with | false=>rfl | true=>have:=beq_eq.mp h;omega
 have p:∀ (m:ac) a b j k g,
   ws=j.reverse++a::(k.reverse++b::g) ->
   (k8 i o e AB d sz ls pz ws a b a.s1 b.s1 (lor (c7 j) (c7 k)) (e8 j k g) g m).any (fun s=>l s.ls s.pz s.ws)=AB ->
   i9 ls a.tt b.tt (if m then lor a.tt b.tt else land a.tt b.tt)=AB /\
   A3 i o e d sz pz l ws m a b j k g=AB:=by
  intro m a b j k g _ h
  cases m<;>(
   unfold k8 at h
   simp only[ae,↓reduceIte,v,u,t,x,w,
    aj,ak,an,ao,ap,k6] at h
   first
   | (
    cases f:i9 ls a.tt b.tt (land a.tt b.tt)
    . simp only[f,aj,↓reduceIte,bc,ae] at h
    cases n:beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) e) e
    . simp only[f,n,ai,aj,ae,↓reduceIte,bc] at h
    cases hf:n6 (land a.tt b.tt) ws
    . simp only[f,n,hf,ai,aj,ae,↓reduceIte,bc] at h
    simp only[f,n,hf,ai,ae,↓reduceIte,aq,m5,m6,af] at h)
   | (
    cases f:i9 ls a.tt b.tt (lor a.tt b.tt)
    . simp only[f,aj,↓reduceIte,bc,ae] at h
    cases n:beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) e) e
    . simp only[f,n,ai,aj,ae,↓reduceIte,bc] at h
    cases hf:n7 i (lor a.tt b.tt) ws
    . simp only[f,n,hf,ai,aj,ae,↓reduceIte,bc] at h
    simp only[f,n,hf,ai,ae,↓reduceIte,aq,m5,m6,af] at h)
   refine ⟨f,?_⟩;simp only[A3,ae,↓reduceIte];rw[f8];apply g5 n;rw[f8,f8,f8,f8,f2,f2,f2,af,af,af];rcases h with ((h1 | h2) | h3) | h4
   . left;obtain ⟨hb,hn⟩:=ag.mp h1;simp only[<- k6] at hb;apply g5 hb;apply g5 hf;rw[f8,f8]
     (first | unfold j6 | unfold j7);simp only[l4,j8];exact hn
   . right;left;obtain ⟨h1',hn⟩:=ag.mp h2;obtain ⟨z,hb⟩:=ag.mp h1';simp only[<- k6] at hb;apply g5 hb;rw[f8];apply g5 z;apply g5 hf;rw[f8,f8]
     (first | unfold j6 | unfold j7);simp only[l4,j8];exact hn
   . right;right;left;obtain ⟨h1',hn⟩:=ag.mp h3;obtain ⟨y,hb⟩:=ag.mp h1';simp only[<- k6] at hb;apply g5 hb;rw[f8];apply g5 y;apply g5 hf;rw[f8,f8]
     (first | unfold j6 | unfold j7);simp only[l4,j8];exact hn
   . right;right;right;obtain ⟨r,h2'⟩:=ag.mp h4;rw[f8];apply g5 r;apply g5 hf;rw[f8,f8]
     (first | unfold j6 | unfold j7);simp only[l4,j8]
     cases hc:beq (succ (succ sz)) d
     . simp only[hc,ae,↓reduceIte] at h2' ⊢;exact h2'
     . simp only[hc,↓reduceIte] at h2' ⊢;obtain ⟨z1,hn⟩:=ag.mp h2';exact g5 z1 hn)
 unfold K3
 exact P4 i o e d sz ls pz l ws z0 _ _
  (fun a b j k g q h=>by
   have ⟨hp,hd⟩:=p AC a b j k g q h;exact ⟨hp,by simpa only[A3,f8,ae,↓reduceIte] using hd⟩)
  (fun a b j k g q h=>by
   have ⟨hp,hd⟩:=p AB a b j k g q h;exact ⟨hp,by simpa only[A3,f8,↓reduceIte] using hd⟩)
lemma jX {M target:ℕ} {pairs lanes:W (ℕ×ℕ)} (f k:ℕ) (nb:ac) (st0:j4)
  (p:(st0.ws.map N.tt).Nodup) (g:∀ w ∈ st0.ws,e4 M pairs lanes w)
  (n:st0.pz < 64^lanes.length) (r:∀ l < lanes.length,32<=c9 st0.pz l)
  (t:st0.ws.length<=k+4) :
  (v9 target st0.ws||(w3 M (2^pairs.length - 1) (g3 lanes.length) (k+2) (nb,st0)).any
   (fun q=>l6 M target f (2^pairs.length - 1) (g3 lanes.length) (k+2) q.1 q.2.ls q.2.pz q.2.ws))=AB ->
   l6 M target f (2^pairs.length - 1) (g3 lanes.length) (k+3) nb st0.ls st0.pz st0.ws=AB:=by
 have o:ble (i3 st0.ws) (succ (succ (k+2)))=AB:=by
  rw[x6];exact ble_eq.mpr t
 cases nb
 . unfold l6 w3;simp only[ae,↓reduceIte,aj,an,P5];unfold R2;simp only[h8,A8,R5,m7,o,af];intro h;rcases h with hg | d
   . exact inl hg
   . right
     cases hc:beq (d0 AC st0.ws) (2^pairs.length - 1)
     . simp[hc] at d
     . simp only[hc,↓reduceIte,AP,bs,ae] at d ⊢
       cases m:beq (i3 st0.ws) (succ (succ (k+2)))
       . simp only[↓reduceIte,ae]
         have y:i3 st0.ws<=succ (k+2):=by
          rw[x6] at m ⊢;have hne:st0.ws.length≠k+4:=fun he=>by rw[beq_eq.mpr he] at m;cases m
          omega
         rw[Ht M (2^pairs.length - 1) (g3 lanes.length) (succ (k+2)) (i3 st0.ws) st0.ls st0.pz _ st0.ws y];exact d
       . simp only[↓reduceIte];rw[beq_eq.mp m] at d;rw[P9 M (2^pairs.length - 1) (g3 lanes.length) (succ (k+2)) st0.ls st0.pz _ st0.ws];exact d
 . unfold l6 w3;simp only[↓reduceIte,ai,ao,P5];unfold R7;simp only[h8,A8,R5,R6,Hz,m7,o,af];intro h;rcases h with hg | d
   . exact inl hg
   . right
     cases e:beq (i3 st0.ws) (succ (succ (k+2)))
     . simp only[e,↓reduceIte,ae,aq,AP,bs,af] at d ⊢;have s:i3 st0.ws≠k+4:=fun he=>by rw[beq_eq.mpr he] at e;cases e
       rw[x6] at s
       cases j:beq (i3 st0.ws) (succ (k+2))
       . simp only[↓reduceIte,ae];have hne0:st0.ws.length≠k+3:=fun he=>by rw[x6,beq_eq.mpr he] at j;cases j
         cases i:beq (succ (i3 st0.ws)) (succ (k+2))
         . simp only[↓reduceIte,ae,af];have hne1:succ st0.ws.length≠k+3:=fun he=>by rw[x6,beq_eq.mpr he] at i;cases i
           have x:succ (i3 st0.ws) < succ (k+2):=by rw[x6];omega
           rcases d with hb | hu
           . left;exact kE M (2^pairs.length - 1) (g3 lanes.length) (succ (k+2)) (i3 st0.ws) st0.ls st0.pz _ st0.ws p x hb
           . right;rw[<- m7];exact Ad (g3 lanes.length) (succ (k+2)) (i3 st0.ws) st0.ls st0.pz AB _ st0.ws g (by rw[x6];omega) (ble_eq.mpr (by rw[x6];omega)).symm st0.ws [] rfl hu
         . simp only[↓reduceIte,af];have u:succ (i3 st0.ws)=succ (k+2):=beq_eq.mp i;rcases d with hb | hu
           . left;rw[<- m7];exact kD (succ (k+2)) (i3 st0.ws) st0.ls st0.pz _ st0.ws p g n r u hb
           . right;rw[<- m7];exact Ad (g3 lanes.length) (succ (k+2)) (i3 st0.ws) st0.ls st0.pz AB _ st0.ws g (by rw[x6];omega) (ble_eq.mpr (by rw[x6];omega)).symm st0.ws [] rfl hu
       . simp only[↓reduceIte,af];have v:i3 st0.ws=succ (k+2):=beq_eq.mp j;rcases d with hb | hu
         . left;rw[v] at hb;rw[<- m7];exact kC (g3 lanes.length) (succ (k+2)) st0.ls st0.pz _ st0.ws p g hb
         . right
           have z0:AC=ble (succ (i3 st0.ws)) (succ (k+2)):=by
            cases z:ble (succ (i3 st0.ws)) (succ (k+2))
            . rfl
            . have:=ble_eq.mp z;omega
           rw[<- m7];exact Ad (g3 lanes.length) (succ (k+2)) (i3 st0.ws) st0.ls st0.pz AC _ st0.ws g (by omega) z0 st0.ws [] rfl hu
     . simp only[e,↓reduceIte] at d ⊢
       cases hc:beq (d0 AC st0.ws) (2^pairs.length - 1)
       . simp[hc] at d
       . simp only[hc,↓reduceIte,AP,bs,ae] at d ⊢;rw[beq_eq.mp e] at d;rw[P9 M (2^pairs.length - 1) (g3 lanes.length) (succ (k+2)) st0.ls st0.pz _ st0.ws];exact d
lemma kT {M y:ℕ} {xh:ℕ->ad ℕ} {n:W (ℕ×ℕ)} {f:W (ℕ×ℕ)}
  (hp:∀ pq ∈ n,M.testBit pq.1=AB/\y.testBit pq.1=AB /\
            M.testBit pq.2=AB/\y.testBit pq.2=AC)
  (xn:∀ p ∈ f,p.1&&&M=p.1/\y&&&p.1≠0/\y&&&p.1≠p.1 /\
   1<=p.2/\¬ l5 (f1 p.1) (g8 p.1) (y&&&p.1) (p.2 - 1) 1 (xh p.1))
  {k ls pz:ℕ} {nb:ac} {zs:W ℕ} {ws:W N}
  (yf:(ws.map N.tt).Nodup) (yb:∀ w ∈ ws,e4 M n f w)
  (xx:r7 xh f (k+3) nb.toNat pz ws)
  (ue:n8 (f1 M) (g8 M) y nb.toNat ls zs (ws.map N.tt).toFinset)
  (va:zs.length<=k+3) (vl:ws.map N.tt≠[y]) :
  ∃ (c:j4) (nb':ac),
   (if !nb||beq ws.length (k+4) then
     d0 AC ws=2^n.length - 1/\nb'=AC /\
     c ∈ j0 M (2^n.length - 1) (g3 f.length) AC (k+3) ws.length ls pz ws ws [] 0
    else
     (nb'=AB/\c ∈ j0 M (2^n.length - 1) (g3 f.length) AB (k+3) ws.length ls pz ws ws [] 0) \/
     (nb'=AC/\c ∈ w5 M (2^n.length - 1) (g3 f.length) (k+3) ws.length ls pz ws ws [] 0)) /\
   ∃ zs',zs'.length<=k+2 /\
    (c.ws.map N.tt).Nodup/\(∀ w ∈ c.ws,e4 M n f w) /\
    r7 xh f (k+2) nb'.toNat c.pz c.ws /\
    n8 (f1 M) (g8 M) y nb'.toNat c.ls zs' (c.ws.map N.tt).toFinset:=by
 have uz:=o4 ue
 cases zs with
 | nil =>
  obtain ⟨x,rfl,hx⟩:=P1 yf ue;exact absurd (by simp[hx]) vl
 | cons z zs' =>
  let z0:=2^n.length - 1;let gd:=g3 f.length
  have xv:∀ l < f.length,32<=c9 pz l :=
   (v4 f.length pz xx.1).mp (E2 xn yf yb xx uz va)
  have hle':zs'.length<=k+2:=by simp only[bg] at va;omega
  have x2:∀ (nu_c:ℕ) (g:ad ℕ) (zx:j5 (f1 M) (g8 M) y nu_c zs' (insert z g))
    (chkT chkS:ac) (cls zi:ℕ) (m:W N),
    (m.map N.tt).Nodup->(∀ w ∈ m,e4 M n f w) ->
    (m.map N.tt).toFinset=insert z g ->
    (chkT=AB->m.length=k+3)->(chkS=AB->m.length=k+2) ->
    ⟨cls,zi,m⟩ ∈ A9 z0 chkT chkS cls zi m:=by
   intro nu_c g zx chkT chkS cls zi m hnc u zh hT hS;unfold A9;cases chkT
   . simp only[ae,↓reduceIte]
     cases chkS
     . simp
     . have hd:=Ac hp hnc u (zh ▸ zx) hle' (hS rfl);simp[hd,z0]
   . have h0:=C3 hp hnc u (zh ▸ zx) hle' (hT rfl);simp[h0,z0]
  rcases ue with ⟨s',⟨⟨A,g,⟨a_tt,b_tt,ut,rfl,hz⟩,y1,xo,hs,rfl⟩,zl⟩ |
            ⟨vi,⟨A,g,⟨a_tt,rfl,hz⟩,y1,xo,hs,rfl⟩,zl⟩⟩
  . have zx:=o4 zl;have xr:z ∉ g:=fun hm=>xo (hs ▸ bw _ hm);have xj:=o7 zx;rw[bv xr] at xj;have ya:a_tt ∈ ws.map N.tt:=aF.mp (hs ▸ bx _ (by simp));have us:b_tt ∈ ws.map N.tt:=aF.mp (hs ▸ bx _ (by simp));obtain ⟨wa,yo,rfl⟩:=az.mp ya;obtain ⟨wb,yn,rfl⟩:=az.mp us;have uv:wa≠wb:=fun he=>ut (congrArg N.tt he)
    have go:∀ {d:ac} {nu_out:ℕ} {a b:N} {l0 l1 t:W N},
      nu_out<=nb.toNat ->
      ws=l0++(a::(l1++(b::t))) ->
      (ws.map N.tt).toFinset=({a.tt,b.tt}:ad ℕ) ∪ g ->
      z ∈ f1 M a.tt b.tt ->
      (ls=0\/ls=a.tt\/ls=b.tt\/ls < z) ->
      n8 (f1 M) (g8 M) y nu_out z zs' (insert z g) ->
      (∀ m:W N,(m.map N.tt).Nodup->(∀ w ∈ m,e4 M n f w) ->
       (m.map N.tt).toFinset=insert z g->d0 d m=z0) ->
      ∃ c ∈ j0 M z0 gd d (k+3) ws.length ls pz ws ws [] 0,
       ∃ zs',zs'.length<=k+2 /\
        (c.ws.map N.tt).Nodup/\(∀ w ∈ c.ws,e4 M n f w) /\
        r7 xh f (k+2) nu_out c.pz c.ws /\
        n8 (f1 M) (g8 M) y nu_out c.ls zs' (c.ws.map N.tt).toFinset:=by
     intro d nu_out a b l0 l1 t uo xi ua hz' ud xf ur;have q:=o4 xf;let r:=l0++l1++t
     have ze:ws.Perm (a::b::r):=by
      rw[xi];have p1:(l0++(a::(l1++(b::t)))).Perm (a::(l0++(l1++(b::t)))):=BH
      have p2:(l0++(l1++(b::t))).Perm (b::(l0++l1++t)):=by
       simpa[bd] using (BH (l₁:=l0++l1) (a:=b) (l₂:=t))
      exact p1.trans (p2.cons a)
     have xg:((a::b::r).map N.tt).Nodup:=(ze.map N.tt).nodup_iff.mp yf;have xm:a.tt ∉ r.map N.tt:=fun hm=>(bf.mp xg).1 (ch _ hm);have yl:b.tt ∉ r.map N.tt:=(bf.mp (bf.mp xg).2).1;have xd:(r.map N.tt).Nodup:=(bf.mp (bf.mp xg).2).2;have hab':a.tt≠b.tt:=fun he=>(bf.mp xg).1 (by simp[he]);have ul:ws.length=r.length+2:=by simpa using ze.length_eq
     have zg:e4 M n f a:=yb a (ze.mem_iff.mpr (by simp));have xc:e4 M n f b:=yb b (ze.mem_iff.mpr (by simp));have xb:∀ w ∈ r,e4 M n f w:=fun w hw=>yb w (ze.mem_iff.mpr (by simp[hw]));have z2:=bi.mp hz'
     have uq:u8 M z ws=AB :=
      Hx z2.2.1 z2.2.2 (fun hm=>xo (aF.mpr hm))
     have un:i9 ls a.tt b.tt z=AB:=lX ls a.tt b.tt z ud
     have ux:∃ e:ac,z=if e then a.tt|||b.tt else a.tt&&&b.tt:=by
      simp only[bh,bj] at z2;rcases z2.1 with h | h
      . exact ⟨AC,h⟩
      . exact ⟨AB,h⟩
     obtain ⟨e,zw⟩:=ux;let ys:=if e then a.lo|||b.lo else a.lo&&&b.lo;let yx:=if e then a.hi|||b.hi else a.hi&&&b.hi;let ye:=ys^^^yx;let yr:=ys&&&ye;let za:=if e then a.a&&&b.a else a.a|||b.a;let zb:=if e then a.b|||b.b else a.b&&&b.b;let zc:=za|||zb;let vd:=ye^^^yr;let znc:=n9 f.length^^^zc;let nw:N:=⟨z,ys,yx,yr,ye,vd,za,zb,zc,znc⟩
     have zr:e4 M n f nw:=by
      cases e<;>simp only[↓reduceIte,ae] at zw ys yx ye yr za zb zc nw ⊢
      . subst zw;exact lZ zg xc
      . subst zw;exact mL zg xc
     have zy:∀ v,v ∈ r.map N.tt<->v ∈ g/\v≠a.tt/\v≠b.tt:=by
      intro v
      have yk:(ws.map N.tt).toFinset=insert a.tt (insert b.tt (r.map N.tt).toFinset):=by
       ext x;simp[(ze.map N.tt).mem_iff]
      have he:v ∈ insert a.tt (insert b.tt (r.map N.tt).toFinset)<->v ∈ ({a.tt,b.tt}:ad ℕ) ∪ g:=by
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
     let o:ac:=decide (a.tt ∈ g);let zu:ac:=decide (b.tt ∈ g);let zd:=(pz+(a.c&&&b.c)) - nw.c;have yg:=hV (nw:=nw) e zg xc zw rfl hz' ze (jC xx uo) xv o zu;have zm:=yg.1;have zn:=yg.2.1
     have ym:∃ m zi,
       m=(match o,zu with | false,AC=>nw::r | true,AC=>nw::a::r | false,AB=>nw::b::r | true,AB=>nw::a::b::r) /\
       zi=(match o,zu with | false,AC=>zd | true,AC=>zd - a.c | false,AB=>zd - b.c | true,AB=>(zd - a.c) - b.c) /\
       (m.map N.tt).Nodup/\(∀ w ∈ m,e4 M n f w) /\
       (m.map N.tt).toFinset=insert z g/\m.length<=k+3:=by
      have xa:z ∉ r.map N.tt:=fun hm=>xr (zy z |>.mp hm).1;have xy:z≠a.tt:=fun he=>xo (ua ▸ by simp[he])
      have u1:z≠b.tt:=fun he=>xo (ua ▸ by simp[he])
      cases x1:o<;>cases yu:zu
      . have ha':a.tt ∉ g:=by simpa[o] using x1
        have hb':b.tt ∉ g:=by simpa[zu] using yu
        have z1:((nw::r).map N.tt).Nodup:=bf.mpr ⟨xa,xd⟩
        have zp:((nw::r).map N.tt).toFinset=insert z g:=by
         ext v;simp only[bL,AG,bh,aF,zy,nw];constructor
         . rintro (rfl | ⟨hv,_,_⟩);exact inl rfl;exact inr hv
         . rintro (rfl | hv);exact inl rfl;exact inr ⟨hv,fun h=>ha' (h ▸ hv),fun h=>hb' (h ▸ hv)⟩
        have s:(nw::r).length<=k+3:=by
         rw[<- cb N.tt,<- bR z1,zp,bv xr];omega
        exact ⟨nw::r,zd,rfl,rfl,z1,fun w hw=>by rcases aN.mp hw with rfl | hw;exact zr;exact xb w hw,zp,s⟩
      . have ha':a.tt ∉ g:=by simpa[o] using x1
        have hb':b.tt ∈ g:=by simpa[zu] using yu
        have z1:((nw::b::r).map N.tt).Nodup :=
         bf.mpr ⟨by simp[nw,u1,xa],bf.mpr ⟨yl,xd⟩⟩
        have zp:((nw::b::r).map N.tt).toFinset=insert z g:=by
         ext v;simp only[bL,AG,bh,aF,zy,nw];constructor
         . rintro (rfl | rfl | ⟨hv,_,_⟩);exact inl rfl;exact inr hb';exact inr hv
         . rintro (rfl | hv);exact inl rfl
           by_cases h2:v=b.tt
           . exact inr (inl h2)
           . exact inr (inr ⟨hv,fun h=>ha' (h ▸ hv),h2⟩)
        have s:(nw::b::r).length<=k+3:=by
         rw[<- cb N.tt,<- bR z1,zp,bv xr];omega
        exact ⟨nw::b::r,zd - b.c,rfl,rfl,z1,fun w hw=>by rcases aN.mp hw with rfl | hw;exact zr;rcases aN.mp hw with rfl | hw;exact xc;exact xb w hw,zp,s⟩
      . have ha':a.tt ∈ g:=by simpa[o] using x1
        have hb':b.tt ∉ g:=by simpa[zu] using yu
        have z1:((nw::a::r).map N.tt).Nodup :=
         bf.mpr ⟨by simp[nw,xy,xa],bf.mpr ⟨xm,xd⟩⟩
        have zp:((nw::a::r).map N.tt).toFinset=insert z g:=by
         ext v;simp only[bL,AG,bh,aF,zy,nw];constructor
         . rintro (rfl | rfl | ⟨hv,_,_⟩);exact inl rfl;exact inr ha';exact inr hv
         . rintro (rfl | hv);exact inl rfl
           by_cases h1:v=a.tt
           . exact inr (inl h1)
           . exact inr (inr ⟨hv,h1,fun h=>hb' (h ▸ hv)⟩)
        have s:(nw::a::r).length<=k+3:=by
         rw[<- cb N.tt,<- bR z1,zp,bv xr];omega
        exact ⟨nw::a::r,zd - a.c,rfl,rfl,z1,fun w hw=>by rcases aN.mp hw with rfl | hw;exact zr;rcases aN.mp hw with rfl | hw;exact zg;exact xb w hw,zp,s⟩
      . have ha':a.tt ∈ g:=by simpa[o] using x1
        have hb':b.tt ∈ g:=by simpa[zu] using yu
        have z1:((nw::a::b::r).map N.tt).Nodup :=
         bf.mpr ⟨by simp[nw,xy,u1,xa],bf.mpr ⟨by simp[hab',xm],bf.mpr ⟨yl,xd⟩⟩⟩
        have zp:((nw::a::b::r).map N.tt).toFinset=insert z g:=by
         ext v;simp only[bL,AG,bh,aF,zy,nw];constructor
         . rintro (rfl | rfl | rfl | ⟨hv,_,_⟩);exact inl rfl;exact inr ha';exact inr hb';exact inr hv
         . rintro (rfl | hv);exact inl rfl
           by_cases h1:v=a.tt
           . exact inr (inl h1)
           . by_cases h2:v=b.tt
             . exact inr (inr (inl h2))
             . exact inr (inr (inr ⟨hv,h1,h2⟩))
        have s:(nw::a::b::r).length<=k+3:=by
         rw[<- cb N.tt,<- bR z1,zp,bv xr];omega
        exact ⟨nw::a::b::r,(zd - a.c) - b.c,rfl,rfl,z1,fun w hw=>by rcases aN.mp hw with rfl | hw;exact zr;rcases aN.mp hw with rfl | hw;exact zg;rcases aN.mp hw with rfl | hw;exact xc;exact xb w hw,zp,s⟩
     obtain ⟨m,zi,zv,zq,hnc,u,zh,s⟩:=ym;have hstep_inv':r7 xh f (k+2) nu_out zi m:=by rw[zv,zq];exact zm
     have zf:zi&&&gd=gd:=E2 xn hnc u hstep_inv' (zh ▸ q) hle'
     have xt:zd&&&gd=gd:=by
      rw[v4 f.length zd zn];intro l hl;have yq:=(v4 f.length zi hstep_inv'.1).mp zf l hl
      have hsub_le:c9 zi l<=c9 zd l:=by
       rw[zq];have zt:=n5 zg;have xq:=n5 xc
       have uu:∀ j < f.length,31<=c9 zd j:=by
        intro j hj;have hq:c9 zd j+c9 nw.c j=c9 pz j+c9 (a.c&&&b.c) j:=(yg.2.2 j hj).2;have:=xv j hj;have:=(n5 zr).2 j hj |>.1;omega
       cases o<;>cases zu
       . exact le_refl _
       . rw[(m3 f.length zd b.c zn xq.1 (fun j hj=>by
          have:=uu j hj;have:=(xq.2 j hj).1;omega)).2 l hl];omega
       . rw[(m3 f.length zd a.c zn zt.1 (fun j hj=>by
          have:=uu j hj;have:=(zt.2 j hj).1;omega)).2 l hl];omega
       . have ub:=m3 f.length zd a.c zn zt.1 (fun j hj=>by
          have:=uu j hj;have:=(zt.2 j hj).1;omega)
         have vg:=m3 f.length (zd - a.c) b.c ub.1 xq.1 (fun j hj=>by
          rw[ub.2 j hj];have:=uu j hj;have:=(zt.2 j hj).1;have:=(xq.2 j hj).1;omega)
         rw[vg.2 l hl,ub.2 l hl];omega
      omega
     have uh:d0 d m=z0:=ur m hnc u zh
     have zz:lor (lor (lor 0 (d0 d l0)) (d0 d l1)) (d0 d t)=d0 d r:=by
      simp[r,z9,bk]
     have uw:⟨z,zi,m⟩ ∈ k8 M z0 gd d (k+3) ws.length ls pz ws a b (f0 d a) (f0 d b)
       (lor (lor 0 (d0 d l0)) (d0 d l1)) r t e:=by
      unfold k8
      have hpor':i9 ls a.tt b.tt (if e then lor a.tt b.tt else land a.tt b.tt)=AB:=by
       cases e<;>simp only[↓reduceIte,ae] at zw ⊢<;>simpa[i8,j2,<- zw] using un
      have hfr':(if e then n7 M z ws else n6 z ws)=AB:=by
       cases e<;>simp only[↓reduceIte,ae]
       . exact iA uq
       . exact iM uq
      have vc:∀ p ∈ f,p.1≠0:=fun p hp h0=>(xn p hp).2.1 (by rw[h0,Nat.and_zero])
      have uc:(if e then sub pz (lor (land a.b b.nc) (land b.b a.nc))
        else sub pz (lor (land a.a b.nc) (land b.a a.nc)))=zd:=by
       have h1:=kQ vc zg xc xx.1 xv (fun l hl=>(xx.2 l hl).1) e;simpa[zd,nw,zc,za,zb] using h1
      have yj:beq (land zd gd) gd=AB:=beq_eq.mpr xt;simp only[hpor',uc,yj,ai,ae,↓reduceIte]
      have xl:lor (lor (lor (lor 0 (d0 d l0)) (d0 d l1)) (d0 d t)) (if d then ye else yr) =
        f0 d nw|||d0 d r:=by
       rw[zz,j2,bl];cases d<;>rfl
      have y2:(⟨if e then lor a.tt b.tt else land a.tt b.tt,
        if e then lor a.lo b.lo else land a.lo b.lo,
        if e then lor a.hi b.hi else land a.hi b.hi,
        land (if e then lor a.lo b.lo else land a.lo b.lo) (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi)),
        xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi),
        xor (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi)) (land (if e then lor a.lo b.lo else land a.lo b.lo) (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi))),
        if e then land a.a b.a else lor a.a b.a,
        if e then lor a.b b.b else land a.b b.b,
        lor (if e then land a.a b.a else lor a.a b.a) (if e then lor a.b b.b else land a.b b.b),
        xor (shiftRight gd 5) (lor (if e then land a.a b.a else lor a.a b.a) (if e then lor a.b b.b else land a.b b.b))⟩:N)=nw:=by
       have vf:gd>>>5=n9 f.length:=jD f.length
       cases e<;>simp only[↓reduceIte,ae] at zw ⊢<;>simp[nw,zw,ys,yx,ye,yr,vd,za,zb,zc,znc,vf]
      have uy:(if e then lor a.tt b.tt else land a.tt b.tt)=z:=by
       cases e<;>simp[zw]
      have yy:land (if e then lor a.lo b.lo else land a.lo b.lo)
        (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi))=nw.s0:=by
       cases e<;>rfl
      have yz:xor (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi))
        (land (if e then lor a.lo b.lo else land a.lo b.lo) (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi)))=nw.a0:=by
       cases e<;>rfl
      have yw:lor (lor (lor (lor 0 (d0 d l0)) (d0 d l1)) (d0 d t))
        (if d then xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi)
         else land (if e then lor a.lo b.lo else land a.lo b.lo) (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi))) =
        f0 d nw|||d0 d r:=by
       cases e<;>simpa[ys,yx,ye,yr,i8,j2,t9] using xl
      rw[y2,uy,yw,zz,yz,yy];simp only[hfr',ai,ae,↓reduceIte,bp]
      cases x1:o<;>cases yu:zu<;>simp only[x1,yu] at zv zq
      . subst zv;subst zq;left;left;left;have zo:ble (sub ws.length 1) (k+3)=AB:=ble_eq.mpr (by change ws.length - 1<=k+3;simp at s;omega);have zj:beq (f0 d nw|||d0 d r) z0=AB:=by simpa[beq_eq,o5] using uh
        have ve:(!(d&&beq ws.length (k+3))||(beq (lor (d0 d r) nw.s0) z0||beq (lor (d0 d r) nw.a0) z0))=AB:=by
         cases ui:d&&beq ws.length (k+3)
         . simp
         . simp only[ai,ao];obtain ⟨rfl,v2⟩:=ag.mp ui;have hlen0':=beq_eq.mp v2;exact jQ hp hnc u (zh ▸ q) hle' (by simp;omega)
        simp only[zo,zj,ve,BJ,↓reduceIte]
        exact x2 nu_out g q AC (d&&beq ws.length (k+3)) z zd (nw::r) hnc u zh (by simp)
         (fun h=>by have yv:=beq_eq.mp (ag.mp h).2;simp;omega)
      . subst zv;subst zq;left;right;have zo:ble ws.length (k+3)=AB:=ble_eq.mpr (by simp at s;omega);have xe:beq (land (sub zd b.c) gd) gd=AB:=beq_eq.mpr zf
        have zj:beq (lor (f0 d nw|||d0 d r) (f0 d b)) z0=AB:=by
         rw[beq_eq,j2,<- uh,o5,o5];apply aw;intro i;simp only[au]
         cases (f0 d nw).testBit i<;>cases (d0 d r).testBit i<;>cases (f0 d b).testBit i<;>rfl
        have u2:(!(d&&beq (succ ws.length) (k+3))||B1 z0 (d0 d r) nw.s0 nw.a0 b.s0 b.a0)=AB:=by
         cases ui:d&&beq (succ ws.length) (k+3)
         . simp
         . simp only[ai,ao];obtain ⟨rfl,yh⟩:=ag.mp ui;have hlen1':=beq_eq.mp yh;exact Hs hp hnc u (zh ▸ q) hle' (by simp;omega)
        simp only[zo,xe,zj,u2,BV,BJ,↓reduceIte]
        exact x2 nu_out g q (d&&beq ws.length (k+3)) (d&&beq (succ ws.length) (k+3)) z (zd - b.c) (nw::b::r) hnc u zh
         (fun h=>by have yv:=beq_eq.mp (ag.mp h).2;simp;omega)
         (fun h=>by have yv:=beq_eq.mp (ag.mp h).2;simp;omega)
      . subst zv;subst zq;left;left;right;have zo:ble ws.length (k+3)=AB:=ble_eq.mpr (by simp at s;omega);have xe:beq (land (sub zd a.c) gd) gd=AB:=beq_eq.mpr zf
        have zj:beq (lor (f0 d nw|||d0 d r) (f0 d a)) z0=AB:=by
         rw[beq_eq,j2,<- uh,o5,o5];apply aw;intro i;simp only[au]
         cases (f0 d nw).testBit i<;>cases (d0 d r).testBit i<;>cases (f0 d a).testBit i<;>rfl
        have u2:(!(d&&beq (succ ws.length) (k+3))||B1 z0 (d0 d r) nw.s0 nw.a0 a.s0 a.a0)=AB:=by
         cases ui:d&&beq (succ ws.length) (k+3)
         . simp
         . simp only[ai,ao];obtain ⟨rfl,yh⟩:=ag.mp ui;have hlen1':=beq_eq.mp yh;exact Hs hp hnc u (zh ▸ q) hle' (by simp;omega)
        simp only[zo,xe,zj,u2,BV,BJ,↓reduceIte]
        exact x2 nu_out g q (d&&beq ws.length (k+3)) (d&&beq (succ ws.length) (k+3)) z (zd - a.c) (nw::a::r) hnc u zh
         (fun h=>by have yv:=beq_eq.mp (ag.mp h).2;simp;omega)
         (fun h=>by have yv:=beq_eq.mp (ag.mp h).2;simp;omega)
      . subst zv;subst zq;right;have zo:ble (succ ws.length) (k+3)=AB:=ble_eq.mpr (by simp at s;omega);have xe:beq (land (sub (sub zd a.c) b.c) gd) gd=AB:=beq_eq.mpr zf;simp only[zo,xe,BJ,↓reduceIte]
        exact x2 nu_out g q (d&&beq (succ ws.length) (k+3)) (d&&beq (succ (succ ws.length)) (k+3)) z ((zd - a.c) - b.c) (nw::a::b::r) hnc u zh
         (fun h=>by have yv:=beq_eq.mp (ag.mp h).2;simp;omega)
         (fun h=>by have yv:=beq_eq.mp (ag.mp h).2;simp;omega)
     have yt:⟨z,zi,m⟩ ∈ j0 M z0 gd d (k+3) ws.length ls pz ws ws [] 0:=by
      have u3:⟨z,zi,m⟩ ∈ j0 M z0 gd d (k+3) ws.length ls pz ws (l0++(a::(l1++(b::t)))) [] 0:=by
       apply iO l0 [] 0 l1 t ⟨z,zi,m⟩;have vh:e8 (l0.reverse++[]) l1.reverse t=r:=by simp[e8,r]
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
    . have yd:d0 AC ws=z0:=by
       rcases Bool.or_eq_true_iff.mp xk with hnb0 | xz
       . cases nb with
         | false=>exact Af hp yb uz
         | true=>simp at hnb0
       . exact C3 hp yf yb uz va (beq_eq.mp xz)
      have zk:n8 (f1 M) (g8 M) y 0 z zs' (insert z g):=by
       rcases Bool.or_eq_true_iff.mp xk with hnb0 | xz
       . cases nb with
         | false=>simpa using zl
         | true=>simp at hnb0
       . have hlen_t:ws.length=k+4:=beq_eq.mp xz
         have hwr:ws.length<=g.card+2:=by
          rw[<- cb N.tt,<- bR yf,hs];have h1:=cf ({wa.tt,wb.tt}:ad ℕ) g;have h2:=ct wa.tt {wb.tt};simp at h2;omega
         have vb:(insert z g).card=zs'.length+1:=by
          rw[bv xr];omega
         exact iD zl vb
      have xp:∀ (m:W N),(m.map N.tt).Nodup->(∀ w ∈ m,e4 M n f w) ->
        (m.map N.tt).toFinset=insert z g->d0 AC m=z0:=fun m _ u zh =>
       Af hp u (zh ▸ o4 zk)
      obtain ⟨l0,l1,t,xi | xi⟩:=Il yo yn uv
      . obtain ⟨c,hc,rest_ex⟩:=go (d:=AC) (nu_out:=0) (Nat.zero_le _) xi hs hz xu zk xp;exact ⟨c,AC,by simp[xk,yd,hc,z0,gd],rest_ex⟩
      . obtain ⟨c,hc,rest_ex⟩:=go (d:=AC) (nu_out:=0) (Nat.zero_le _) xi (by rw[hs,Finset.pair_comm]) (Ii M wa.tt wb.tt ▸ hz) (by tauto) zk xp;exact ⟨c,AC,by simp[xk,yd,hc,z0,gd],rest_ex⟩
    . have vj:nb=AB:=by
       cases nb with
       | false=>simp at xk
       | true=>rfl
      subst vj
      have yc:beq ws.length (k+4)=AC:=by
       cases hb:beq ws.length (k+4)
       . rfl
       . exfalso;exact xk (by simp[hb])
      obtain ⟨l0,l1,t,xi | xi⟩:=Il yo yn uv
      . obtain ⟨c,hc,rest_ex⟩:=go (d:=AB) (nu_out:=1) (le_refl _) xi hs hz xu zl (fun _ _ u zh=>E0 hp u (zh ▸ zx));exact ⟨c,AB,by simp[yc,hc,z0,gd],rest_ex⟩
      . obtain ⟨c,hc,rest_ex⟩:=go (d:=AB) (nu_out:=1) (le_refl _) xi (by rw[hs,Finset.pair_comm]) (Ii M wa.tt wb.tt ▸ hz) (by tauto) zl (fun _ _ u zh=>E0 hp u (zh ▸ zx));exact ⟨c,AB,by simp[yc,hc,z0,gd],rest_ex⟩
  . cases nb with
    | false=>simp at vi
    | true =>
     have zk:n8 (f1 M) (g8 M) y 0 z zs' (insert z g):=by simpa using zl
     have xs:=o4 zk;have xr:z ∉ g:=fun hm=>xo (hs ▸ bw _ hm);have xj:=o7 xs;rw[bv xr] at xj;have ya:a_tt ∈ ws.map N.tt:=aF.mp (hs ▸ bx _ (by simp));obtain ⟨a,uj,rfl⟩:=az.mp ya;have z2:=bi.mp hz;have xw:z=M^^^a.tt:=bj.mp z2.1
     have uk:ws.length<=k+3:=by
      rw[<- cb N.tt,<- bR yf,hs];have:=cf ({a.tt}:ad ℕ) g;rw[cd] at this;omega
     have uq:u8 M z ws=AB :=
      Hx z2.2.1 z2.2.2 (fun hm=>xo (aF.mpr hm))
     have um:B0 ls a.tt z=AB:=lI ls a.tt z (by
      rcases y1 with h0 | hm | v1
      . exact inl h0
      . exact inr (inl (bj.mp hm))
      . exact inr (inr v1))
     obtain ⟨l0,t,xi⟩:=AZ uj;let r:=l0++t;have ze:ws.Perm (a::r):=by rw[xi];exact BH
     have yp:((a::r).map N.tt).Nodup:=(ze.map N.tt).nodup_iff.mp yf;have xm:a.tt ∉ r.map N.tt:=(bf.mp yp).1;have xd:(r.map N.tt).Nodup:=(bf.mp yp).2;have ul:ws.length=r.length+1:=by simpa using ze.length_eq
     have zg:e4 M n f a:=yb a uj;have xb:∀ w ∈ r,e4 M n f w:=fun w hw=>yb w (ze.mem_iff.mpr (by simp[hw]));let nw:N:=⟨z,z0^^^a.lo,z0^^^a.hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩
     have zr:e4 M n f nw:=by
      subst xw;exact mA (fun pq h=>⟨(hp pq h).1,(hp pq h).2.2.1⟩) (fun p h=>(xn p h).1) zg
     have zy:∀ v,v ∈ r.map N.tt<->v ∈ g/\v≠a.tt:=by
      intro v
      have yk:(ws.map N.tt).toFinset=insert a.tt (r.map N.tt).toFinset:=by
       ext x;simp[(ze.map N.tt).mem_iff]
      have he:v ∈ insert a.tt (r.map N.tt).toFinset<->v ∈ ({a.tt}:ad ℕ) ∪ g:=by rw[<- yk,<- hs]
      simp only[bh,AT,bj,aF] at he;constructor
      . intro hv;have up:v≠a.tt:=fun h=>xm (h ▸ hv);rcases he.mp (inr hv) with h1 | hr
        . exact absurd h1 up
        . exact ⟨hr,up⟩
      . rintro ⟨hv,up⟩;rcases he.mpr (inr hv) with h1 | hr
        . exact absurd h1 up
        . exact hr
     let o:ac:=decide (a.tt ∈ g);have yg:=iB (nw:=nw) (fun p h=>(xn p h).1) zg xw rfl hz ze xx xv o;have zm:=yg.1;have zn:=yg.2.1;have xa:z ∉ r.map N.tt:=fun hm=>xr (zy z |>.mp hm).1;have xy:z≠a.tt:=fun he=>xo (hs ▸ by simp[he])
     let m:=if o then nw::a::r else nw::r;let zi:=if o then (pz - a.c) - a.c else pz - a.c
     have z1:(m.map N.tt).Nodup:=by
      cases x1:o<;>simp only[m,x1,↓reduceIte,ae]
      . exact bf.mpr ⟨xa,xd⟩
      . exact bf.mpr ⟨by simp[nw,xy,xa],bf.mpr ⟨xm,xd⟩⟩
     have u:∀ w ∈ m,e4 M n f w:=by
      cases x1:o<;>simp only[m,x1,↓reduceIte,ae]
      . intro w hw;rcases aN.mp hw with rfl | hw;exact zr;exact xb w hw
      . intro w hw;rcases aN.mp hw with rfl | hw;exact zr;rcases aN.mp hw with rfl | hw;exact zg;exact xb w hw
     have zh:(m.map N.tt).toFinset=insert z g:=by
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
      rw[<- cb N.tt,<- bR z1,zh,bv xr];omega
     have zf:zi&&&gd=gd:=E2 xn z1 u zm (zh ▸ xs) hle'
     have xt:(pz - a.c)&&&gd=gd:=by
      rw[v4 f.length (pz - a.c) zn];intro l hl;have yq:=(v4 f.length zi zm.1).mp zf l hl
      cases x1:o<;>simp only[zi,x1,↓reduceIte,ae] at yq
      . exact yq
      . have zt:=n5 zg
        have ub:=m3 f.length (pz - a.c) a.c zn zt.1
         (fun j hj=>by rw[(yg.2.2 j hj).2];have:=xv j hj;have:=(zt.2 j hj).1;omega)
        rw[ub.2 l hl] at yq;omega
     have yi:d0 AC m=z0:=Af hp u (zh ▸ xs)
     have zz:lor (lor 0 (d0 AC l0)) (d0 AC t)=d0 AC r:=by
      simp[r,z9]
     have vk:⟨z,zi,m⟩ ∈ E9 M z0 gd (k+3) ws.length ls pz ws a (lor 0 (d0 AC l0)) r t:=by
      unfold E9;have hpor':B0 ls a.tt (xor M a.tt)=AB:=by simpa[t9,<- xw] using um
      have hpz0':beq (land (sub pz a.c) gd) gd=AB:=beq_eq.mpr xt;have hfr':u8 M (xor M a.tt) ws=AB:=by simpa[t9,<- xw] using uq
      simp only[hpor',ai,ae,↓reduceIte,hpz0',hfr',bp]
      have y2:(⟨xor M a.tt,xor z0 a.lo,xor z0 a.hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩:N)=nw:=by
       simp[nw,xw]
      have xl:lor (lor (lor 0 (d0 AC l0)) (d0 AC t)) a.a0 =
        f0 AC nw|||d0 AC r:=by
       rw[zz,j2,bl];rfl
      rw[y2,xl,show xor M a.tt=z from xw.symm]
      cases x1:o<;>simp only[m,zi,x1,↓reduceIte,ae] at z1 u zh s zf yi ⊢
      . left;have zo:ble ws.length (k+3)=AB:=ble_eq.mpr uk;have zj:beq (f0 AC nw|||d0 AC r) z0=AB:=by simpa[beq_eq,o5] using yi
        simp[zo,zj]
      . right;have zo:ble (succ ws.length) (k+3)=AB:=ble_eq.mpr (by simp at s;omega);have xe:beq (land (sub (sub pz a.c) a.c) gd) gd=AB:=beq_eq.mpr zf
        have zj:beq (lor (f0 AC nw|||d0 AC r) a.s0) z0=AB:=by
         rw[beq_eq,j2,<- yi,o5,o5];apply aw;intro i;simp only[au]
         change ((f0 AC nw).testBit i||(d0 AC r).testBit i||(f0 AC a).testBit i) =
             ((f0 AC nw).testBit i||((f0 AC a).testBit i||(d0 AC r).testBit i))
         cases (f0 AC nw).testBit i<;>cases (d0 AC r).testBit i<;>cases (f0 AC a).testBit i<;>rfl
        simp only[zo,xe,zj,BJ,↓reduceIte,BO];rfl
     have ug:⟨z,zi,m⟩ ∈ w5 M z0 gd (k+3) ws.length ls pz ws ws [] 0:=by
      have u3:⟨z,zi,m⟩ ∈ w5 M z0 gd (k+3) ws.length ls pz ws (l0++(a::t)) [] 0:=by
       apply jV l0 [] 0 t ⟨z,zi,m⟩;simpa[r] using vk
      rwa [<- xi] at u3
     have uf:beq ws.length (k+4)=AC:=by
      cases hb:beq ws.length (k+4)
      . rfl
      . have:=beq_eq.mp hb;omega
     exact ⟨⟨z,zi,m⟩,AC,by simp[uf,ug,z0,gd],zs',hle',z1,u,zm,zh ▸ zk⟩
lemma Hq {M target:ℕ} {avM_fn:ℕ->ad ℕ} {pairs:W (ℕ×ℕ)} {lanes:W (ℕ×ℕ)}
  (z:target≠0) (y:target≠M)
  (hp:∀ pq ∈ pairs,M.testBit pq.1=AB/\target.testBit pq.1=AB /\
            M.testBit pq.2=AB/\target.testBit pq.2=AC)
  (t:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1<=p.2/\¬ l5 (f1 p.1) (g8 p.1) (target&&&p.1) (p.2 - 1) 1 (avM_fn p.1)) :
  ∀ (k:ℕ) (nb:ac) (ls pz:ℕ) (zs:W ℕ) (ws:W N),
   (ws.map N.tt).Nodup->(∀ w ∈ ws,e4 M pairs lanes w) ->
   r7 avM_fn lanes k nb.toNat pz ws ->
   n8 (f1 M) (g8 M) target nb.toNat ls zs (ws.map N.tt).toFinset ->
   zs.length<=k ->
   l6 M target (M^^^target) (2^pairs.length - 1) (g3 lanes.length) k nb ls pz ws=AB:=by
 intro k;induction k with
 | zero =>
  intro nb ls pz zs ws e _ _ d f;have z0:zs=[]:=AI (by omega);subst z0;obtain ⟨x,rfl,hx⟩:=P1 e d
  cases nb<;>simp[l6,x3,Ig,hx]
 | succ k ih =>
  cases k with
  | zero =>
   intro nb ls pz zs ws e _ _ d f
   cases nb
   . unfold l6 x3;simp only[ae,↓reduceIte];exact Ag e (o4 d) f
   . unfold l6 x3;simp only[↓reduceIte];exact Ag e (o4 d) f
  | succ k =>
   cases k with
   | zero =>
    intro nb ls pz zs ws e m _ d f
    cases nb
    . unfold l6 x3;simp only[ae,↓reduceIte];exact Hm e (fun w hw=>(m w hw).sub) z y (o4 d) f
    . unfold l6 x3;simp only[↓reduceIte];exact Hm e (fun w hw=>(m w hw).sub) z y (o4 d) f
   | succ k =>
    intro nb ls pz zs ws e m j d f
    have o:ws.length<=k+4:=by
     have hc:=o7 (o4 d);rw[bR e,cb] at hc;omega
    have n:∀ l < lanes.length,32<=c9 pz l :=
     (v4 lanes.length pz j.1).mp (E2 t e m j (o4 d) f)
    apply jX (M:=M) (target:=target) (pairs:=pairs) (lanes:=lanes) (M^^^target) k nb ⟨ls,pz,ws⟩
     e m j.1 n o
    rw[af]
    by_cases hg:ws.map N.tt=[target]
    . left;simp[Ig,hg]
    . right;obtain ⟨c,nb',i,zs',hle',hnc,q,h,g⟩:=kT hp t e m j d f hg;unfold w3;simp only[x6]
      by_cases r:(!nb||beq ws.length (k+4))=AB
      . simp only[r,↓reduceIte] at i ⊢;obtain ⟨s,rfl,v⟩:=i;have u:beq (d0 AC ws) (2^pairs.length - 1)=AB:=beq_eq.mpr s;simp only[u,↓reduceIte,AP,bs,bz];exact ⟨c,v,ih AC c.ls c.pz zs' c.ws hnc q h g hle'⟩
      . simp only[r,ae,↓reduceIte,aq,AP,bs,af,bz] at i ⊢;rcases i with ⟨rfl,v⟩ | ⟨rfl,z1⟩
        . left;exact ⟨c,v,ih AB c.ls c.pz zs' c.ws hnc q h g hle'⟩
        . right;exact ⟨c,z1,ih AC c.ls c.pz zs' c.ws hnc q h g hle'⟩
def y7 (tt:ℕ):W (ℕ×ℕ)->ℕ
 | []=>0
 | (m,_)::rest=>(if beq (land tt m) 0 then 1 else 0)+64*y7 tt rest
def y8 (tt:ℕ):W (ℕ×ℕ)->ℕ
 | []=>0
 | (m,_)::rest=>(if beq (land tt m) m then 1 else 0)+64*y8 tt rest
lemma iU (tt:ℕ) (d:W (ℕ×ℕ)) :
  J9 (y7 tt d) d.length (fun l=>tt&&&(d.getD l (0,0)).1=0):=by
 induction d with
 | nil=>exact ⟨by simp[y7],fun l hl=>by simp at hl⟩
 | cons p e ih =>
  unfold y7;have f:(if beq (land tt p.1) 0 then 1 else 0)<=1:=by split_ifs<;>decide
  refine ⟨?_,fun l hl=>?_⟩
  . simp only[bg,cn,co];have:=ih.1;omega
  . cases l with
    | zero =>
     rw[p4];simp only[AV]
     have hm:((if beq (land tt p.1) 0 then 1 else 0)+64*y7 tt e) % 64 =
       (if beq (land tt p.1) 0 then 1 else 0):=by omega
     rw[hm];refine ⟨f,fun he=>?_⟩;simpa[beq_eq,i8] using he
    | succ l =>
     rw[p3]
     have hd:((if beq (land tt p.1) 0 then 1 else 0)+64*y7 tt e)/64 =
       y7 tt e:=by omega
     rw[hd];simpa[AW] using ih.2 l (dc hl)
lemma iV (tt:ℕ) (d:W (ℕ×ℕ)) :
  J9 (y8 tt d) d.length (fun l=>tt&&&(d.getD l (0,0)).1=(d.getD l (0,0)).1):=by
 induction d with
 | nil=>exact ⟨by simp[y8],fun l hl=>by simp at hl⟩
 | cons p e ih =>
  unfold y8;have f:(if beq (land tt p.1) p.1 then 1 else 0)<=1:=by split_ifs<;>decide
  refine ⟨?_,fun l hl=>?_⟩
  . simp only[bg,cn,co];have:=ih.1;omega
  . cases l with
    | zero =>
     rw[p4];simp only[AV]
     have hm:((if beq (land tt p.1) p.1 then 1 else 0)+64*y8 tt e) % 64 =
       (if beq (land tt p.1) p.1 then 1 else 0):=by omega
     rw[hm];refine ⟨f,fun he=>?_⟩;simpa[beq_eq,i8] using he
    | succ l =>
     rw[p3]
     have hd:((if beq (land tt p.1) p.1 then 1 else 0)+64*y8 tt e)/64 =
       y8 tt e:=by omega
     rw[hd];simpa[AW] using ih.2 l (dc hl)
lemma J6 {M:ℕ} {h:W (ℕ×ℕ)} {d:W (ℕ×ℕ)}
  {ws:W N} (o:∀ w ∈ ws,e4 M h d w) (i:ws.length<=63) :
  g6 ws < 64^d.length /\
  ∀ l < d.length,c9 (g6 ws) l=i4 ws l/\i4 ws l<=ws.length:=by
 induction ws with
 | nil =>
  exact ⟨Nat.pos_of_ne_zero (by positivity),fun l _=>⟨by simp[g6,i4,R0],by simp[i4]⟩⟩
 | cons w e ih =>
  have k:=o w (by simp);have m:∀ x ∈ e,e4 M h d x:=fun x hx=>o x (ch _ hx);have ⟨n,g⟩:=ih m (by simp only[bg] at i;omega);have f:=n5 k
  have j:=Ab d.length w.c (g6 e) f.1 n (fun l hl=>by
   have:=(f.2 l hl).1;have:=(g l hl).1;have:=(g l hl).2;simp only[bg] at i;omega)
  refine ⟨j.1,fun l hl=>?_⟩
  change c9 (w.c+g6 e) l=c9 w.c l+i4 e l /\
   c9 w.c l+i4 e l<=e.length+1
  rw[j.2 l hl,(g l hl).1];have:=(f.2 l hl).1;have:=(g l hl).2;exact ⟨rfl,by omega⟩
end Soundness
section CircP
def j3:ℕ:=36
def d4:ℕ:=68719476735
def i1:ℕ:=12529996754
lemma lH:d4=2^j3 - 1:=by decide +kernel
lemma A0 (r:ℕ):d4.testBit r=decide (r < j3):=by
 rw[lH,ax]
def Im:W (Fin 6×Fin 6):=[(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,0),(1,1),(1,2),(1,3),(1,4),(1,5),(2,0),(2,1),(2,2),(2,3),(2,4),(2,5),(3,0),(3,1),(3,2),(3,3),(3,4),(3,5),(4,0),(4,1),(4,2),(4,3),(4,4),(4,5),(5,0),(5,1),(5,2),(5,3),(5,4),(5,5)]
def mQ (p:Fin 6×Fin 6):W ac:=PEqualNP.Represents.oneEach p.1 p.2
def z4:W (W ac):=Im.map mQ
def a5:W ℕ:=[63,4032,258048,16515072,1056964608,67645734912,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040]
def Fy (M:ℕ):ad ℕ:=(a5.map (·&&&M)).toFinset.filter (fun w=>w≠0/\w≠M)
def d5 (M k:ℕ):Prop:=¬ l5 (f1 M) (g8 M) (i1&&&M) k 1 (Fy M)
def F4 (M:ℕ) (e:W (ℕ×ℕ)) (d:W (ℕ×ℕ)) (w:N):ac:=beq (land w.tt M) w.tt&&!beq w.tt 0&&!beq w.tt M&&beq w.lo (t0 e w.tt)&&beq w.hi (r9 e w.tt)&&beq w.s1 (xor w.lo w.hi)&&beq w.s0 (land w.lo w.s1)&&beq w.a0 (xor w.s1 w.s0)&&beq w.a (y7 w.tt d)&&beq w.b (y8 w.tt d)&&beq w.c (lor w.a w.b)&&beq w.nc (xor (n9 d.length) w.c)
def G6 (e:W (ℕ×ℕ)) (d:W (ℕ×ℕ)) (w:ℕ):N :=
 let lo:=t0 e w
 let hi:=r9 e w
 let s1:=xor lo hi
 let s0:=land lo s1
 let a0:=xor s1 s0
 let a:=y7 w d
 let b:=y8 w d
 let c:=lor a b
 let nc:=xor (n9 d.length) c
 ⟨w,lo,hi,s0,s1,a0,a,b,c,nc⟩
def v8:W ℕ->W ℕ->W ℕ
 | [],d=>d.reverse
 | x::xs,d=>if d.contains x then v8 xs d else v8 xs (x::d)
lemma Q9 {M:ℕ} {e:W (ℕ×ℕ)} {d:W (ℕ×ℕ)} {w:N}
  (h:F4 M e d w=AB):e4 M e d w:=by
 unfold F4 at h;simp only[ah,cj,beq_eq,i8,j2,t9] at h;obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨f,_⟩,_⟩,hlo⟩,hhi⟩,hs1⟩,hs0⟩,ha0⟩,ha⟩,hb⟩,hc⟩,hnc⟩:=h;refine ⟨f,hlo,hhi,hs1,hs0,ha0,?_,?_,hc,hnc⟩
 . rw[ha];exact iU w.tt d
 . rw[hb];exact iV w.tt d
def step (w:W ac) (g:Gate):W ac:=w++[g.op.eval (g.inputs.map fun i=>w.getD i AC)]
def i2 (N:W (W ac)) (i:ℕ):ℕ:=x8 (N.map fun w=>w.getD i AC)
lemma kK (N:W (W ac)) (i r:ℕ) :
  (N.map fun w=>w.getD i AC).getD r AC=(N.getD r []).getD i AC:=by
 simp only[cw,BS];cases N[r]?<;>simp
lemma x0 (N:W (W ac)) (i r:ℕ) :
  (i2 N i).testBit r=(N.getD r []).getD i AC:=by
 rw[i2,Az,kK]
lemma Be {N:W (W ac)} {r:ℕ} (h:r < N.length):N.getD r [] ∈ N:=by
 simp only[cw,cx h,Option.getD_some];exact cc h
lemma Bd {N:W (W ac)} {r:ℕ} (h:N.length<=r):N.getD r []=[]:=by
 simp[BD h]
lemma kM {w:W ac} {g:Gate} {i:ℕ} (hi:i≠w.length) :
  (step w g).getD i AC=w.getD i AC:=by
 simp only[step,cw];rcases Nat.lt_or_gt_of_ne hi with h | h
 . rw[List.getElem?_append_left h]
 . rw[BD (by simp;omega),BD (by omega)]
lemma kL {w:W ac} {g:Gate} :
  (step w g).getD w.length AC=g.op.eval (g.inputs.map fun i=>w.getD i AC):=by
 simp[step]
lemma Ie (N:W (W ac)) (g:Gate) (r:ℕ) :
  (N.map (fun w=>step w g)).getD r []=if r < N.length then step (N.getD r []) g else []:=by
 simp only[cw,BS]
 by_cases h:r < N.length
 . simp[h]
 . simp[h]
lemma Bj {N:W (W ac)} {L:ℕ} (hl:∀ w ∈ N,w.length=L) (g:Gate) {i:ℕ}
  (hi:i≠L):i2 (N.map (fun w=>step w g)) i=i2 N i:=by
 apply aw;intro r;rw[x0,x0,Ie]
 by_cases h:r < N.length
 . simp only[h,↓reduceIte];rw[kM (by rw[hl _ (Be h)];exact hi)]
 . simp only[h,↓reduceIte];rw[Bd (cy h)]
lemma kV {N:W (W ac)} {L:ℕ} (hl:∀ w ∈ N,w.length=L) {i:ℕ}
  (hi:L<=i):i2 N i=0:=by
 apply aw;intro r;rw[x0,cp]
 by_cases h:r < N.length
 . exact List.getD_eq_default _ _ (by rw[hl _ (Be h)];exact hi)
 . rw[Bd (cy h)];rfl
lemma lO {N:W (W ac)} (hN:N.length=j3) (i r:ℕ) (hr:j3<=r) :
  (i2 N i).testBit r=AC:=by
 rw[x0,Bd (by omega)];rfl
lemma Ik {x:ℕ} (hx:∀ r,j3<=r->x.testBit r=AC):x&&&d4=x:=by
 apply aw;intro r;rw[ar,A0]
 by_cases h:r < j3<;>simp[h];exact hx r (cy h)
lemma In {x:ℕ} (hx:∀ r,j3<=r->x.testBit r=AC):x|||d4=d4:=by
 apply aw;intro r;rw[au,A0]
 by_cases h:r < j3<;>simp[h];exact hx r (cy h)
def Bl (g:Gate):Prop:=g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)/\g.inputs.length<=2
lemma y9 {N:W (W ac)} {L:ℕ} (hl:∀ w ∈ N,w.length=L)
  (hN:N.length=j3) (g:Gate) (z:ℕ)
  (hz:∀ r,(r < j3->z.testBit r =
    g.op.eval (g.inputs.map fun i=>(N.getD r []).getD i AC)) /\
   (j3<=r->z.testBit r=AC)) :
  i2 (N.map (fun w=>step w g)) L=z:=by
 apply aw;intro r;rw[x0,Ie]
 by_cases h:r < N.length
 . simp only[h,↓reduceIte];have:=kL (w:=N.getD r []) (g:=g);rw[hl _ (Be h)] at this;rw[this,(hz r).1 (hN ▸ h)]
 . simp only[h,↓reduceIte];rw[(hz r).2 (by omega)];rfl
def Ip:GateOp->ac
 | GateOp.not=>AB
 | _=>AC
def x5 (gs:W Gate):ℕ:=(gs.filter fun g=>Ip g.op).length
lemma hQ (C:Circuit):x5 C.gates=PEqualNP.NotBracket.notCount C:=by
 unfold x5 PEqualNP.NotBracket.notCount;congr 1;apply List.filter_congr;intro g _
 cases g.op<;>rfl
lemma kX {N:W (W ac)} {L:ℕ} (hl:∀ w ∈ N,w.length=L)
  (hN:N.length=j3) (av:ad ℕ) (d:∀ i,k7 d4 av (i2 N i))
  (g:Gate) (hg:Bl g) :
  ∃ z,(k7 d4 av z\/(∃ a ∈ av,∃ b ∈ av,a≠b/\z ∈ f1 d4 a b) \/
    (g.op=GateOp.not/\∃ a ∈ av,z ∈ g8 d4 a)) /\
   i2 (N.map (fun w=>step w g)) L=z:=by
 obtain ⟨op,inputs⟩:=g;obtain ⟨l,n⟩:=hg;simp only[Set.mem_insert_iff,Set.mem_singleton_iff] at l;simp only at n;have hi:=lO hN;have m:∀ r,j3<=r->d4.testBit r=AC:=fun r hr=>by rw[A0];simp;omega
 have hmk':∀ r,r < j3->d4.testBit r=AB:=fun r hr=>by rw[A0];simp;omega
 match inputs,n with
 | [],_ =>
  rcases l with rfl | rfl | rfl
  . refine ⟨d4,inl (inr (inl rfl)),y9 hl hN _ _ ?_⟩;intro r;exact ⟨fun hr=>by simp[hmk' r hr,GateOp.eval],m r⟩
  . refine ⟨0,inl (inl rfl),y9 hl hN _ _ ?_⟩;intro r;exact ⟨fun _=>by simp[GateOp.eval],fun _=>by simp⟩
  . refine ⟨d4,inl (inr (inl rfl)),y9 hl hN _ _ ?_⟩;intro r;exact ⟨fun hr=>by simp[hmk' r hr,GateOp.eval],m r⟩
 | [i],_ =>
  rcases l with rfl | rfl | rfl
  . refine ⟨i2 N i,inl (d i),y9 hl hN _ _ ?_⟩;intro r;exact ⟨fun _=>by simp[x0,GateOp.eval],hi i r⟩
  . refine ⟨i2 N i,inl (d i),y9 hl hN _ _ ?_⟩;intro r;exact ⟨fun _=>by simp[x0,GateOp.eval],hi i r⟩
  . refine ⟨d4^^^i2 N i,?_,y9 hl hN _ _ ?_⟩
    . rcases d i with h0 | h1 | k
      . left;right;left;simp[h0]
      . left;left;simp[h1]
      . by_cases f:d4^^^i2 N i=0
        . exact inl (inl f)
        . by_cases e:d4^^^i2 N i=d4
          . exact inl (inr (inl e))
          . exact inr (inr ⟨rfl,i2 N i,k,bi.mpr ⟨dd _,f,e⟩⟩)
    . intro r;exact ⟨fun hr=>by simp[hmk' r hr,x0,GateOp.eval],
       fun hr=>by simp[m r hr,hi i r hr]⟩
 | [i,j],_ =>
  rcases l with rfl | rfl | rfl
  . refine ⟨i2 N i&&&i2 N j,?_,y9 hl hN _ _ ?_⟩
    . by_cases f:i2 N i&&&i2 N j=0
      . exact inl (inl f)
      . by_cases e:i2 N i&&&i2 N j=d4
        . exact inl (inr (inl e))
        . rcases d i with hi0 | hi1 | p
          . simp[hi0] at f
          . left;rw[hi1,bo,Ik (hi j)];exact d j
          . rcases d j with hj0 | hj1 | o
            . simp[hj0] at f
            . left;rw[hj1,Ik (hi i)];exact d i
            . by_cases he:i2 N i=i2 N j
              . left;rw[he,cm];exact d j
              . exact inr (inl ⟨_,p,_,o,he,bi.mpr ⟨by simp,f,e⟩⟩)
    . intro r;exact ⟨fun _=>by simp[x0,GateOp.eval],fun hr=>by simp[hi i r hr]⟩
  . refine ⟨i2 N i|||i2 N j,?_,y9 hl hN _ _ ?_⟩
    . by_cases f:i2 N i|||i2 N j=0
      . exact inl (inl f)
      . by_cases e:i2 N i|||i2 N j=d4
        . exact inl (inr (inl e))
        . rcases d i with hi0 | hi1 | p
          . left;rw[hi0,BR];exact d j
          . rw[hi1,bl,In (hi j)] at e;exact absurd rfl e
          . rcases d j with hj0 | hj1 | o
            . left;rw[hj0,cs];exact d i
            . rw[hj1,In (hi i)] at e;exact absurd rfl e
            . by_cases he:i2 N i=i2 N j
              . left;rw[he,Nat.or_self];exact d j
              . exact inr (inl ⟨_,p,_,o,he,bi.mpr ⟨by simp,f,e⟩⟩)
    . intro r;exact ⟨fun _=>by simp[x0,GateOp.eval],fun hr=>by simp[hi i r hr,hi j r hr]⟩
  . refine ⟨d4^^^i2 N i,?_,y9 hl hN _ _ ?_⟩
    . rcases d i with h0 | h1 | k
      . left;right;left;simp[h0]
      . left;left;simp[h1]
      . by_cases f:d4^^^i2 N i=0
        . exact inl (inl f)
        . by_cases e:d4^^^i2 N i=d4
          . exact inl (inr (inl e))
          . exact inr (inr ⟨rfl,i2 N i,k,bi.mpr ⟨dd _,f,e⟩⟩)
    . intro r;exact ⟨fun hr=>by simp[hmk' r hr,x0,GateOp.eval],
       fun hr=>by simp[m r hr,hi i r hr]⟩
 | _::_::_::_,h=>simp at h
def K0 (gs:W Gate) (N:W (W ac)):W (W ac):=gs.foldl (fun N g=>N.map (fun w=>step w g)) N
lemma lA (gs:W Gate) :
  ∀ N,K0 gs N=N.map (fun w=>gs.foldl step w):=by
 induction gs with
 | nil=>intro N;simp[K0]
 | cons g gs ih=>intro N;show K0 gs (N.map (fun w=>step w g))=_;rw[ih,List.map_map];rfl
lemma lB (gs:W Gate) (hg:∀ g ∈ gs,Bl g)
  (m:i1≠0) (l:i1≠d4) :
  ∀ (L:ℕ) (N:W (W ac)) (av:ad ℕ),(∀ w ∈ N,w.length=L)->N.length=j3 ->
   (∀ i,k7 d4 av (i2 N i))->∀ o,i2 (K0 gs N) o=i1 ->
   l5 (f1 d4) (g8 d4) i1 gs.length (x5 gs) av:=by
 induction gs with
 | nil =>
  intro L N av _ _ d o ho;rcases (ho ▸ d o) with h0 | h1 | hmem
  . exact absurd h0 m
  . exact absurd h1 l
  . exact hmem
 | cons g gs ih =>
  intro L N av hl hN d o ho;obtain ⟨z,hz,f⟩:=kX hl hN av d g (hg g (by simp))
  have hl':∀ w ∈ N.map (fun w=>step w g),w.length=L+1:=by
   intro w hw;obtain ⟨w0,k,rfl⟩:=az.mp hw;simp[step,hl w0 k]
  have hN':(N.map (fun w=>step w g)).length=j3:=by simp[hN]
  have e:x5 gs<=x5 (g::gs):=by
   unfold x5;rw[BG];split_ifs<;>simp
  rw[bg];rcases hz with hin | ⟨a,ha,b,hb,n,hz⟩ | ⟨j,a,ha,hz⟩
  . have hinv':∀ i,k7 d4 av (i2 (N.map (fun w=>step w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw[f];exact hin
     . rw[Bj hl g hi];exact d i
    exact inl (C4 (ih (fun g hg'=>hg g (ch _ hg')) (L+1) _ av hl' hN' hinv' o ho) e)
  . have hinv':∀ i,k7 d4 (insert z av) (i2 (N.map (fun w=>step w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw[f];exact inr (inr (cg _ _))
     . rw[Bj hl g hi];rcases d i with h0 | h1 | hm
       . exact inl h0
       . exact inr (inl h1)
       . exact inr (inr (cv hm))
    exact inr (inl ⟨a,ha,b,hb,n,z,hz,
     C4 (ih (fun g hg'=>hg g (ch _ hg')) (L+1) _ (insert z av) hl' hN' hinv' o ho) e⟩)
  . have hinv':∀ i,k7 d4 (insert z av) (i2 (N.map (fun w=>step w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw[f];exact inr (inr (cg _ _))
     . rw[Bj hl g hi];rcases d i with h0 | h1 | hm
       . exact inl h0
       . exact inr (inl h1)
       . exact inr (inr (cv hm))
    have hnc_succ:x5 (g::gs)=x5 gs+1:=by
     unfold x5;rw[BG,ite_eq_left (by simp[Ip,j])];simp
    have h:x5 (g::gs) - 1=x5 gs:=by omega
    exact inr (inr ⟨by omega,a,ha,z,hz,
     h.symm ▸ ih (fun g hg'=>hg g (ch _ hg')) (L+1) _ (insert z av) hl' hN' hinv' o ho⟩)
lemma mM:z4.length=j3:=by decide +kernel
lemma Io:∀ w ∈ z4,w.length=12:=by decide +kernel
lemma I3:i1≠0/\i1≠d4/\i1&&&d4=i1:=by decide +kernel
lemma lS:(AH 12).all (fun i =>
 let x:=i2 z4 i
 beq x 0||beq x d4||(a5.map (fun u=>land u d4)).contains x)=AB:=by decide +kernel
lemma lR:x8 (Im.map (fun p=>(12529996754:ℕ).testBit (6*p.1.val+p.2.val)))=i1:=by decide +kernel
def Q5 (i j w:Nat):Nat:=O4 (BX 2 i) fun pi=>O4 (BX 2 j) fun pj=>AA (motive:=fun _=>Nat) (xor w (lor pi pj)) w (Bool.beq (beq (land w pi) 0) (beq (land w pj) 0))
lemma qaf (i j w:Nat):Q5 i j w=if w.testBit i=w.testBit j then w else w^^^((2^i)|||(2^j)):=by
 unfold Q5;rw[Br,Br,S5,S5];cases w.testBit i<;>cases w.testBit j<;>rfl
lemma jH (i j w k:Nat) :
  (Q5 i j w).testBit k=w.testBit (Equiv.swap i j k):=by
 rw[qaf]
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
def n2:W (Nat×Nat)->Nat->Nat
 | [],w=>w
 | (i,j)::xs,w=>Q5 i j (n2 xs w)
def As:W (Nat×Nat)->Equiv.Perm Nat
 | []=>Equiv.refl _
 | (i,j)::xs=>(Equiv.swap i j).trans (As xs)
lemma I1 (xs:W (Nat×Nat)) (w k:Nat) :
  (n2 xs w).testBit k=w.testBit (As xs k):=by
 induction xs generalizing k with
 | nil=>rfl
 | cons p tail ih =>
  rcases p with ⟨i,j⟩;exact (jH i j _ k).trans (ih _)
lemma jF (xs:W (Nat×Nat)):Function.Injective (n2 xs):=by
 intro x y eq;apply aw;intro k;obtain ⟨j,rfl⟩:=(As xs).surjective k;simpa only[I1] using congrArg (fun z:Nat=>z.testBit j) eq
lemma jE (xs:W (Nat×Nat)) (a b:Nat) :
  n2 xs (a&&&b)=n2 xs a&&&n2 xs b:=by
 apply aw;intro j;simp only[I1,ar]
lemma jN (xs:W (Nat×Nat)) (a b:Nat) :
  n2 xs (a|||b)=n2 xs a|||n2 xs b:=by
 apply aw;intro j;simp only[I1,au]
lemma jG (xs:W (Nat×Nat)) (a b:Nat) :
  n2 xs (a^^^b)=n2 xs a^^^n2 xs b:=by
 apply aw;intro j;simp only[I1,ay]
lemma iW (xs:W (Nat×Nat)):n2 xs 0=0:=by
 apply aw;intro j;simp[I1]
lemma iH (xs:W (Nat×Nat)) (m g:Nat) (k nu:Nat) (s:ad Nat) :
  l5 (f1 m) (g8 m) g k nu s ->
  l5 (f1 (n2 xs m)) (g8 (n2 xs m))
   (n2 xs g) k nu (s.image (n2 xs)):=by
 let f:=n2 xs;have fi:Function.Injective f:=jF xs;have z0:f 0=0:=iW xs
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
      . exact bh.mpr (inl (jE xs a b))
      . rcases bj.mp h with rfl;exact bh.mpr (inr (bj.mpr (jN xs a b)))
    . simpa only[Finset.image_insert] using ih nu _ d
  . obtain ⟨member,pr⟩:=bi.mp hz
    refine inr (inr ⟨j,f a,AO f ha,f z,bi.mpr
     ⟨?_,proper pr⟩,?_⟩)
    . rcases bj.mp member with rfl;exact bj.mpr (jG xs m a)
    . simpa only[Finset.image_insert] using ih (nu - 1) _ d
def m0 (M:ℕ) (A:W ℕ):ad ℕ:=(A.map (·&&&M)).toFinset.filter (fun w=>w≠0/\w≠M)
def V (M:ℕ) (A:W ℕ) (k:ℕ):Prop:=¬ l5 (f1 M) (g8 M) (i1&&&M) k 1 (m0 M A)
def A7:W ℕ->ℕ->W ℕ
 | [],_=>[]
 | x::xs,am=>if am % 2=1 then x::A7 xs (am/2) else A7 xs (am/2)
def B (am:ℕ):W ℕ:=A7 a5 am
lemma iY {M k:ℕ} (h:d5 M k):V M a5 k:=h
lemma Hn {M k:ℕ} (h:V M a5 k):d5 M k:=h
lemma lE {M:ℕ} {A A':W ℕ} (h:∀ a ∈ A,a ∈ A'):m0 M A ⊆ m0 M A':=by
 intro x hx;simp only[m0,bi,aF,az] at hx ⊢;obtain ⟨⟨a,ha,rfl⟩,h0,h1⟩:=hx;exact ⟨⟨a,h a ha,rfl⟩,h0,h1⟩
lemma Gx {M k:ℕ} {A A':W ℕ} (h:∀ a ∈ A,a ∈ A')
  (h':V M A' k):V M A k :=
 fun hb=>h' (E5 hb (lE h))
lemma iP {M k:ℕ} {A A':W ℕ} (h:A.all (fun a=>A'.contains a)=AB)
  (h':V M A' k):V M A k :=
 Gx (fun a ha=>bu.mp (bt.mp h a ha)) h'
lemma Q4 (L:W ℕ):∀ (am a:ℕ),a ∈ A7 L am->a ∈ L:=by
 induction L with
 | nil=>intro am a ha;simp[A7] at ha
 | cons x xs ih =>
  intro am a ha;simp only[A7] at ha;split_ifs at ha
  . rcases aN.mp ha with rfl | h'
    . exact aN.mpr (inl rfl)
    . exact aN.mpr (inr (ih _ _ h'))
  . exact aN.mpr (inr (ih _ _ ha))
lemma hU (am:ℕ) {M k:ℕ} (h:d5 M k):V M (B am) k :=
 Gx (fun a ha=>Q4 a5 am a ha) h
def U (M:ℕ) (A:W ℕ) (K:ℕ) (d:W ℕ):Prop:=∀ (zs:W ℕ) (S:ad ℕ),zs.length<=K->S ⊆ m0 M A->(∀ r ∈ d,r&&&M ∈ S)->¬ n8 (f1 M) (g8 M) (i1&&&M) 1 0 zs S
lemma Z4 {M K:ℕ} {A:W ℕ} (h:U M A K []) :
  V M A K:=by
 intro hb;obtain ⟨zs,e,S,hS,d⟩:=jM hb;exact h zs S e hS (fun _ hr=>nomatch hr) d
lemma jW (w:ℕ) {M K:ℕ} {A A' f:W ℕ}
  (hA:A.all (fun a=>a==w||A'.contains a)=AB)
  (h1:U M A' K f) (h2:U M A K (w::f)):U M A K f:=by
 intro zs S h hS d e
 by_cases hw:w&&&M ∈ S
 . refine h2 zs S h hS ?_ e;intro r hr;rcases aN.mp hr with rfl | hr'
   . exact hw
   . exact d r hr'
 . refine h1 zs S h ?_ d e;intro x hx;have g:=hS hx;simp only[m0,bi,aF,az] at g ⊢;obtain ⟨⟨a,ha,rfl⟩,h0,h1'⟩:=g;refine ⟨⟨a,?_,rfl⟩,h0,h1'⟩;have hb:=bt.mp hA a ha;simp only[af,beq_iff_eq,bu] at hb;rcases hb with rfl | hmem
   . exact absurd hx hw
   . exact hmem
def K1 (M:ℕ) (d:W ℕ) (l:W N):ac:=d.all (fun r=>(l.map N.tt).contains (land r M))
def m8 (M d:ℕ) (f:W (ℕ×ℕ)) (A:W ℕ):W N :=
 let e:=u9 M d (AH j3)
 let raw:=(A.map (fun x=>land x M)).filter (fun y=>!beq y 0&&!beq y M)
 (v8 raw []).map (G6 e f)
def y6 (M d h k i j K:ℕ) (e:W (ℕ×ℕ)) (f:W N)
  (A:W ℕ):ac :=
 let g:=u9 M d (AH j3)
 beq (land M d4) M &&
 beq d (land i1 M)&&!beq d 0&&!beq d M &&
 beq h (xor M d) &&
 beq k (2^g.length - 1) &&
 beq i (g3 e.length) &&
 beq j (l8 K e) &&
 ble K 15 &&
 e.all (fun p=>beq (land p.1 M) p.1 &&
  !beq (land i1 p.1) 0&&!beq (land i1 p.1) p.1 &&
  ble 1 p.2&&ble p.2 (16+K)) &&
 decide (f.map N.tt).Nodup &&
 f.all (F4 M g e) &&
 A.all (fun x=>let y:=land x M;beq y 0||beq y M||(f.map N.tt).contains y) &&
 f.all (fun w=>(A.map (fun x=>land x M)).contains w.tt)
def d7 (M d g j h i K:ℕ) (e:W (ℕ×ℕ)):ac :=
 let f:=u9 M d (AH j3)
 beq (land M d4) M &&
 beq d (land i1 M)&&!beq d 0&&!beq d M &&
 beq g (xor M d) &&
 beq j (2^f.length - 1) &&
 beq h (g3 e.length) &&
 beq i (l8 K e) &&
 ble K 15 &&
 e.all (fun p=>beq (land p.1 M) p.1 &&
  !beq (land i1 p.1) 0&&!beq (land i1 p.1) p.1 &&
  ble 1 p.2&&ble p.2 (16+K))
def i6 (M d f g:ℕ):ac :=
 let e:=u9 M d (AH j3)
 beq (land M d4) M &&
 beq d (land i1 M)&&!beq d 0&&!beq d M &&
 beq f (xor M d) &&
 beq g (2^e.length - 1)
def a6 (M e f K:ℕ) (d:W (ℕ×ℕ)):ac :=
 beq e (g3 d.length) &&
 beq f (l8 K d) &&
 ble K 15 &&
 d.all (fun p=>beq (land p.1 M) p.1 &&
  !beq (land i1 p.1) 0&&!beq (land i1 p.1) p.1 &&
  ble 1 p.2&&ble p.2 (16+K))
lemma a7 {M d e i g h K:ℕ} {f:W (ℕ×ℕ)}
  (hb:i6 M d e i=AB)
  (hl:a6 M g h K f=AB) :
  d7 M d e i g h K f=AB:=by
 unfold d7;unfold i6 at hb;unfold a6 at hl;simp only[ah] at hb hl ⊢;exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨hb.1.1.1.1.1,hb.1.1.1.1.2⟩,hb.1.1.1.2⟩,hb.1.1.2⟩,hb.1.2⟩,hb.2⟩,hl.1.1.1⟩,hl.1.1.2⟩,hl.1.2⟩,hl.2⟩
lemma jS (M d g j h i K:ℕ) (f:W (ℕ×ℕ)) (e:W N)
  (A:W ℕ) :
  y6 M d g j h i K f e A =
   (d7 M d g j h i K f &&
   decide (e.map N.tt).Nodup &&
   e.all (F4 M (u9 M d (AH j3)) f) &&
   A.all (fun x=>let y:=land x M;beq y 0||beq y M||(e.map N.tt).contains y) &&
   e.all (fun w=>(A.map (fun x=>land x M)).contains w.tt)):=rfl
lemma Id:∀ (xs d:W ℕ) (y:ℕ),y ∈ v8 xs d<->y ∈ xs\/y ∈ d:=by
 intro xs
 induction xs with
 | nil=>intro d y;simp[v8]
 | cons x xs ih =>
  intro d y
  by_cases hc:d.contains x=AB
  . have hx:x ∈ d:=bu.mp hc;rw[v8,ite_eq_left hc,ih,aN];constructor
    . rintro (h | h)
      . exact inl (inr h)
      . exact inr h
    . rintro ((rfl | h) | h)
      . exact inr hx
      . exact inl h
      . exact inr h
  . rw[v8,ite_eq_right hc,ih,aN,aN];tauto
lemma jT:∀ (xs d:W ℕ),d.Nodup->(v8 xs d).Nodup:=by
 intro xs
 induction xs with
 | nil=>intro d h;rw[v8];exact List.nodup_reverse.mpr h
 | cons x xs ih =>
  intro d h
  by_cases hc:d.contains x=AB
  . rw[v8,ite_eq_left hc];exact ih d h
  . rw[v8,ite_eq_right hc];exact ih _ (bf.mpr ⟨fun hx=>hc (bu.mpr hx),h⟩)
lemma mN (d e:W (ℕ×ℕ)) (w:ℕ):(G6 d e w).tt=w:=rfl
lemma kY (d e:W (ℕ×ℕ)) :
  ∀ L:W ℕ,(L.map (G6 d e)).map N.tt=L:=by
 intro L
 induction L with
 | nil=>rfl
 | cons x L ih=>simp only[bL,ih,mN]
lemma Ih (M d:ℕ) (e:W (ℕ×ℕ)) (A:W ℕ) :
  (m8 M d e A).map N.tt =
   v8 ((A.map (fun x=>land x M)).filter (fun y=>!beq y 0&&!beq y M)) [] :=
 kY _ _ _
lemma kW {M:ℕ} {d e:W (ℕ×ℕ)} {y:ℕ} (hy:land y M=y)
  (h0:beq y 0=AC) (h1:beq y M=AC) :
  F4 M d e (G6 d e y)=AB:=by
 unfold F4 G6;simp only[hy,h0,h1,aj,Nat.beq_refl,ap]
lemma If {M d:ℕ} {e:W (ℕ×ℕ)} {A:W ℕ} {w:N}
  (hw:w ∈ m8 M d e A) :
  ∃ x ∈ A,w=G6 (u9 M d (AH j3)) e (land x M) /\
   beq (land x M) 0=AC/\beq (land x M) M=AC:=by
 simp only[m8,az] at hw;obtain ⟨y,hy,rfl⟩:=hw;have h:=(Id _ [] y).mp hy
 simp only[List.not_mem_nil,or_false,ca,az,ah,
  cj] at h
 obtain ⟨⟨x,hx,rfl⟩,h0,h1⟩:=h;exact ⟨x,hx,rfl,h0,h1⟩
lemma Aq {M d f j g i K:ℕ} {e:W (ℕ×ℕ)} {A:W ℕ}
  (h:d7 M d f j g i K e=AB) :
  y6 M d f j g i K e (m8 M d e A) A=AB:=by
 rw[jS,h,ak];simp only[ah,decide_eq_true_eq,bt];refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩
 . rw[Ih];exact jT _ _ List.nodup_nil
 . intro w hw;obtain ⟨x,_,rfl,h0,h1⟩:=If hw;exact kW (by rw[i8,i8,bn,cm]) h0 h1
 . intro x hx
   show (beq (land x M) 0||beq (land x M) M ||
    ((m8 M d e A).map N.tt).contains (land x M))=AB
   rw[Ih]
   cases h0:beq (land x M) 0
   . cases h1:beq (land x M) M
     . simp only[ao];apply bu.mpr;apply (Id _ _ _).mpr;left;simp only[ca,az,ah,cj];exact ⟨⟨x,hx,rfl⟩,h0,h1⟩
     . simp
   . simp
 . intro w hw;obtain ⟨x,hx,rfl,_,_⟩:=If hw;exact bu.mpr (az.mpr ⟨x,hx,rfl⟩)
lemma I {α:Type} {P:α->Prop} {a:α} {l:W α} (ha:P a) (hl:∀ x ∈ l,P x) :
 ∀ x ∈ a::l,P x:=lF ha hl
lemma hY {M k1 k2:ℕ} {A:W ℕ} (d:k1<=k2)
  (h:V M A k2):V M A k1 :=
 fun hb=>h (J0 hb d (le_refl 1))
lemma iX {M K:ℕ} {A d req':W ℕ}
  (e:req'.all (fun r=>d.contains r)=AB) (h:U M A K req'):U M A K d :=
 fun zs S i hS f g =>
  h zs S i hS (fun r hr=>f r (bu.mp (bt.mp e r hr))) g
lemma gZ {M K:ℕ} {A:W ℕ} (e:W ℕ) (h:V M A K) :
  U M A K e:=by
 intro zs S f hS _ d;exact h (E5 (J0 (Gv (o4 d)) f (le_refl 1)) hS)
lemma Ic {M d xe zv m o K:ℕ} {e:W (ℕ×ℕ)} {z:W N}
  {A zu:W ℕ}
  (zr:y6 M d xe zv m o K e z A=AB)
  (hL:∀ p ∈ e,V p.1 A (p.2 - 1))
  (xb:∀ l ∈ z.sublists.filter (fun l=>K1 M zu l&&y3 zv m o K l),
   ∀ zs:W ℕ,zs.length<=K->¬ n8 (f1 M) (g8 M) d 1 0 zs (l.map N.tt).toFinset) :
  U M A K zu:=by
 unfold y6 at zr
 simp only[ah,cj,beq_eq,ble_eq,i8,t9,
  decide_eq_true_eq,bt,af,bu] at zr
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨zh,k⟩,xi⟩,xh⟩,hngoal⟩,xd⟩,x1⟩,x2⟩,hK15⟩,zi⟩,
  zk⟩,zj⟩,zf⟩,ze⟩:=zr
 have ya:d≠0:=fun he=>by simp[he] at xi
 have y2:d≠M:=fun he=>by simp[he] at xh
 let i:=u9 M d (AH j3)
 have v:∀ pq ∈ i,M.testBit pq.1=AB/\d.testBit pq.1=AB /\
   M.testBit pq.2=AB/\d.testBit pq.2=AC:=Au M d (AH j3)
 have z1:∀ p ∈ e,p.1&&&M=p.1/\d&&&p.1≠0/\d&&&p.1≠p.1 /\
   1<=p.2/\¬ l5 (f1 p.1) (g8 p.1) (d&&&p.1) (p.2 - 1) 1 (m0 p.1 A):=by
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
 have za:(l.map N.tt).Nodup:=by
  have xj:(l.map N.tt).Sublist (z.map N.tt):=List.Sublist.map N.tt List.filter_sublist;exact zk.sublist xj
 have j:∀ w ∈ l,e4 M i e w:=fun w hw =>
  Q9 (zj w (ca.mp hw).1)
 have zq:(l.map N.tt).toFinset=S:=by
  ext x;simp only[l,aF,az,ca,decide_eq_true_eq];constructor
  . rintro ⟨w,⟨_,xz⟩,rfl⟩;exact xz
  . intro xo;have zl:=xa xo;simp only[m0,bi,aF,az] at zl;rcases zl with ⟨⟨u,zd,rfl⟩,xx,xw⟩;rcases zf u zd with (h0 | h1) | s
    . exact absurd h0 xx
    . exact absurd h1 xw
    . obtain ⟨w,xf,zm⟩:=az.mp s;exact ⟨w,⟨xf,zm.symm ▸ xo⟩,zm⟩
 have hpor':n8 (f1 M) (g8 M) d 1 0 zs (l.map N.tt).toFinset:=zq ▸ xc;have htr':=o4 hpor'
 have zt:l.length<=K+1:=by
  have:=o7 htr';rw[bR za,cb] at this;omega
 have xn:=P3 K e (by omega)
  (fun p hp=>⟨(y p hp).1,by have:=(y p hp).2;omega⟩)
 have zo:=J6 j (by omega)
 have zb:=m3 e.length (l8 K e) (g6 l) xn.1 zo.1 (fun g f=>by
  have s:e.getD g (0,0) ∈ e:=by
   rw[cw,cx f];exact cc f
  have:=y _ s;rw[xn.2 g f,(zo.2 g f).1];have:=(zo.2 g f).2;omega)
 have zz:r7 (fun M'=>m0 M' A) e K 1 (o - g6 l) l:=by
  rw[x2];refine ⟨zb.1,fun g f=>?_⟩
  have s:e.getD g (0,0) ∈ e:=by
   rw[cw,cx f];exact cc f
  have yi:=z1 _ s;have hlb:=y _ s;rw[zb.2 g f,xn.2 g f,(zo.2 g f).1];have hsl:=(zo.2 g f).2;refine ⟨by omega,0,0,m0 (e.getD g (0,0)).1 A,by omega,de _,?_,by omega⟩;intro w hw;have zn:w ∈ z:=(ca.mp hw).1;obtain ⟨u,zd,xg⟩:=az.mp (ze w zn)
  have xy:w.tt&&&(e.getD g (0,0)).1=u&&&(e.getD g (0,0)).1:=by
   rw[<- xg,bn,bo M _,yi.1]
  rw[xy]
  by_cases h0:u&&&(e.getD g (0,0)).1=0
  . exact inl h0
  . by_cases h1:u&&&(e.getD g (0,0)).1=(e.getD g (0,0)).1
    . exact inr (inl h1)
    . exact inr (inr (bi.mpr ⟨aF.mpr (az.mpr ⟨u,zd,rfl⟩),h0,h1⟩))
 have xm:(o - g6 l)&&&m=m:=by
  rw[x1];exact E2 (avM_fn:=fun M'=>m0 M' A) z1 za j zz htr' t
 have yh:l.isEmpty=AC:=by
  cases hl:l
  . exfalso;have h1:=E0 v j htr';rw[hl,A5] at h1
    have zx:0 < i.length:=by
     have xt:∃ b < j3,M.testBit b=AB/\d.testBit b=AB:=by
      by_contra zc;push Not at zc;apply ya;apply aw;intro b;rw[cp]
      by_cases hb':b < j3
      . by_cases z0:M.testBit b=AB
        . exact df.mpr (zc b hb' z0)
        . have xl:M.testBit b=AC:=df.mpr z0;rw[k,ar,xl,br]
      . have z0:M.testBit b=AC:=by
         have:=congrArg (fun n=>n.testBit b) zh;rw[ar,A0] at this;simp[hb'] at this;exact this
        rw[k,ar,z0,br]
     have xu:∃ b < j3,M.testBit b=AB/\d.testBit b=AC:=by
      by_contra zc;push Not at zc;apply y2;apply aw;intro b
      by_cases hb':b < j3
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
      simp only[i,Aj,J5,BF,az,ca,List.mem_range,
       ah,cj]
      exact ⟨p,⟨xk,yf,ye⟩,q,⟨yd,yc,yb⟩,rfl⟩
     exact List.length_pos_of_mem s
    have hpow:1 < 2^i.length:=Nat.one_lt_pow (Nat.ne_of_gt zx) (by decide);omega
  . rfl
 have yg:y3 zv m o K l=AB:=by
  unfold y3;simp only[yh,aj,ak,ah,ble_eq,beq_eq,i8];refine ⟨⟨⟨zt,xm⟩,?_⟩,?_⟩
  . rw[xd]
    cases xv:beq l.length (K+1)
    . simp only[aj];exact E0 v j htr'
    . simp only[ai];exact C3 v za j htr' t (beq_eq.mp xv)
  . split_ifs with h
    . rw[xd];exact Ac v za j htr' t h
    . rfl
 have zw:K1 M zu l=AB:=by
  simp only[K1,bt,i8,bu];intro r hr;have xs:=xr r hr;rw[<- zq] at xs;exact aF.mp xs
 have zp:l ∈ z.sublists.filter (fun l=>K1 M zu l&&y3 zv m o K l) :=
  ca.mpr ⟨zy,by simp[zw,yg]⟩
 exact xb l zp zs t hpor'
lemma iI {M d ze zn o j K:ℕ} {e:W (ℕ×ℕ)} {f:W N}
  {A:W ℕ}
  (zt:y6 M d ze zn o j K e f A=AB)
  (hL:∀ p ∈ e,V p.1 A (p.2 - 1))
  (zv:y3 zn o j K f=AB ->
   !l6 M d ze zn o K AB 0 (sub j (g6 f)) f=AB) :
  U M A K A:=by
 unfold y6 at zt
 simp only[ah,cj,beq_eq,ble_eq,i8,t9,
  decide_eq_true_eq,bt,af,bu] at zt
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨zk,t⟩,xb⟩,xa⟩,zx⟩,zr⟩,zj⟩,zy⟩,hK15⟩,zl⟩,
  g⟩,zm⟩,zg⟩,z2⟩:=zt
 have xm:d≠0:=fun he=>by simp[he] at xb
 have xl:d≠M:=fun he=>by simp[he] at xa
 let s:=u9 M d (AH j3)
 have r:∀ pq ∈ s,M.testBit pq.1=AB/\d.testBit pq.1=AB /\
   M.testBit pq.2=AB/\d.testBit pq.2=AC:=Au M d (AH j3)
 have v:∀ p ∈ e,p.1&&&M=p.1/\d&&&p.1≠0/\d&&&p.1≠p.1 /\
   1<=p.2/\¬ l5 (f1 p.1) (g8 p.1) (d&&&p.1) (p.2 - 1) 1 (m0 p.1 A):=by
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
 have m:∀ w ∈ f,e4 M s e w:=fun w hw=>Q9 (zm w hw)
 have xe:(f.map N.tt).toFinset=S:=by
  rw[<- xf];ext x;simp only[l,aF,az,ca,decide_eq_true_eq];constructor
  . rintro ⟨w,⟨_,xv⟩,rfl⟩;exact xv
  . intro xi;have zo:=zz xi;simp only[m0,bi,aF,az] at zo;rcases zo with ⟨⟨u,z1,rfl⟩,xt,xs⟩;rcases zg u z1 with (h0 | h1) | y
    . exact absurd h0 xt
    . exact absurd h1 xs
    . obtain ⟨w,x2,zp⟩:=az.mp y;exact ⟨w,⟨x2,zp.symm ▸ xi⟩,zp⟩
 have hpor':n8 (f1 M) (g8 M) d 1 0 zs (f.map N.tt).toFinset:=xe ▸ x1;have htr':=o4 hpor'
 have zu:f.length<=K+1:=by
  have:=o7 htr';rw[bR g,cb] at this;omega
 have xh:=P3 K e (by omega)
  (fun p hp=>⟨(z0 p hp).1,by have:=(z0 p hp).2;omega⟩)
 have zq:=J6 m (by omega)
 have zc:=m3 e.length (l8 K e) (g6 f) xh.1 zq.1 (fun k i=>by
  have y:e.getD k (0,0) ∈ e:=by
   rw[cw,cx i];exact cc i
  have:=z0 _ y;rw[xh.2 k i,(zq.2 k i).1];have:=(zq.2 k i).2;omega)
 have zi:r7 (fun M'=>m0 M' A) e K 1 (j - g6 f) f:=by
  rw[zy];refine ⟨zc.1,fun k i=>?_⟩
  have y:e.getD k (0,0) ∈ e:=by
   rw[cw,cx i];exact cc i
  have yc:=v _ y;have hlb:=z0 _ y;rw[zc.2 k i,xh.2 k i,(zq.2 k i).1];have hsl:=(zq.2 k i).2;refine ⟨by omega,0,0,m0 (e.getD k (0,0)).1 A,by omega,de _,?_,by omega⟩;intro w hw;obtain ⟨u,z1,zf⟩:=az.mp (z2 w hw)
  have xu:w.tt&&&(e.getD k (0,0)).1=u&&&(e.getD k (0,0)).1:=by
   rw[<- zf,bn,bo M _,yc.1]
  rw[xu]
  by_cases h0:u&&&(e.getD k (0,0)).1=0
  . exact inl h0
  . by_cases h1:u&&&(e.getD k (0,0)).1=(e.getD k (0,0)).1
    . exact inr (inl h1)
    . exact inr (inr (bi.mpr ⟨aF.mpr (az.mpr ⟨u,z1,rfl⟩),h0,h1⟩))
 have xg:(j - g6 f)&&&o=o:=by
  rw[zj];exact E2 (avM_fn:=fun M'=>m0 M' A) v g m zi htr' z
 have yb:f.isEmpty=AC:=by
  cases hl:f
  . exfalso;have h1:=E0 r m htr';rw[hl,A5] at h1
    have zw:0 < s.length:=by
     have xp:∃ b < j3,M.testBit b=AB/\d.testBit b=AB:=by
      by_contra zd;push Not at zd;apply xm;apply aw;intro b;rw[cp]
      by_cases hb':b < j3
      . by_cases za:M.testBit b=AB
        . exact df.mpr (zd b hb' za)
        . have xd:M.testBit b=AC:=df.mpr za;rw[t,ar,xd,br]
      . have za:M.testBit b=AC:=by
         have:=congrArg (fun n=>n.testBit b) zk;rw[ar,A0] at this;simp[hb'] at this;exact this
        rw[t,ar,za,br]
     have xq:∃ b < j3,M.testBit b=AB/\d.testBit b=AC:=by
      by_contra zd;push Not at zd;apply xl;apply aw;intro b
      by_cases hb':b < j3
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
      simp only[s,Aj,J5,BF,az,ca,List.mem_range,
       ah,cj]
      exact ⟨p,⟨xc,y2,y1⟩,q,⟨xz,xy,xx⟩,rfl⟩
     exact List.length_pos_of_mem y
    have hpow:1 < 2^s.length:=Nat.one_lt_pow (Nat.ne_of_gt zw) (by decide);omega
  . rfl
 have ya:y3 zn o j K f=AB:=by
  unfold y3;simp only[yb,aj,ak,ah,ble_eq,beq_eq,i8];refine ⟨⟨⟨zu,xg⟩,?_⟩,?_⟩
  . rw[zr]
    cases xr:beq f.length (K+1)
    . simp only[aj];exact E0 r m htr'
    . simp only[ai];exact C3 r g m htr' z (beq_eq.mp xr)
  . split_ifs with h
    . rw[zr];exact Ac r g m htr' z h
    . rfl
 have h1:=Hq (avM_fn:=fun M'=>m0 M' A) xm xl r v K AB 0
  (j - g6 f) zs f g m zi hpor' z
 rw[<- zx,<- zr,<- zj] at h1;have h2:=zv ya;change !l6 M d ze zn o K AB 0 (j - g6 f) f=AB at h2;rw[h1] at h2;exact Bool.noConfusion h2
lemma Z9 {M d f j g h K:ℕ} {e:W (ℕ×ℕ)} {A:W ℕ}
  (k:d7 M d f j g h K e=AB)
  (hL:∀ p ∈ e,V p.1 A (p.2 - 1))
  (i:([⟨0,sub h (g6 (m8 M d e A)),m8 M d e A⟩]:W j4).all
   (fun s=>!l6 M d f j g K AB s.ls s.pz s.ws)=AB) :
  U M A K A :=
 iI (Aq k) hL (fun _=>by simpa using i)
lemma iK {K m:ℕ}
  (d:a5.all (fun x=>(land x d4==x)&&(x != 0)&&(x != d4))=AB)
  (h:U d4 (B m) K (B m)) (zs:W ℕ) (hk:zs.length<=K) :
  ¬ n8 (f1 d4) (g8 d4) i1 1 0 zs (B m).toFinset:=by
 have valid {x:ℕ} (hx:x ∈ B m):x&&&d4=x/\x≠0/\x≠d4:=by
  have hp:=bt.mp d x (Q4 a5 m x hx);simpa[ah,i8,and_assoc] using hp
 have ht:i1&&&d4=i1:=I3.2.2;rw[<- ht];apply h zs (B m).toFinset hk
 . intro x hx;have hm:=aF.mp hx;have hp:=valid hm;exact bi.mpr ⟨aF.mpr (az.mpr ⟨x,hm,hp.1⟩),hp.2⟩
 . intro x hx;rw[(valid hx).1];exact aF.mpr hx
lemma b6 {M k:ℕ} {A A':W ℕ} (h:A.all (fun a=>A'.contains a)=AB) (h':V M A' k):V M A k:=iP h h'
lemma c0 (am:ℕ) {M k:ℕ} (h:d5 M k):V M (B am) k:=hU am h
lemma H7 {M k1 k2:ℕ} {A:W ℕ} (d:k1<=k2) (h:V M A k2):V M A k1:=hY d h
lemma b9 {M k:ℕ} (h:d5 M k):V M a5 k:=h
lemma d9 {M k:ℕ} (h:V M a5 k):d5 M k:=h
lemma b4 (w:ℕ) {M K:ℕ} {A A' d:W ℕ}
 (hA:A.all (fun a=>a==w||A'.contains a)=AB) (h1:U M A' K d) (h2:U M A K (w::d)):U M A K d:=jW w hA h1 h2
lemma b3 {M K:ℕ} {A d req':W ℕ} (e:req'.all (fun r=>d.contains r)=AB) (h:U M A K req'):U M A K d:=iX e h
lemma m1 {M K:ℕ} {A:W ℕ} (d:W ℕ) (h:V M A K):U M A K d:=gZ d h
lemma g2 {M K:ℕ} {A:W ℕ} (h:U M A K []):V M A K:=Z4 h
lemma J {a b:ac} (h:(a&&b)=AB):a=AB:=(ah a b ▸ h).1
lemma O {a b:ac} (h:(a&&b)=AB):b=AB:=(ah a b ▸ h).2
lemma F {a b c d:ac} (h:(((a&&b)&&c)&&d)=AB):a=AB:=J (J (J h))
lemma E {a b c d:ac} (h:(((a&&b)&&c)&&d)=AB):b=AB:=O (J (J h))
lemma H {a b c d:ac} (h:(((a&&b)&&c)&&d)=AB):c=AB:=O (J h)
lemma G {a b c d:ac} (h:(((a&&b)&&c)&&d)=AB):d=AB:=O h
def R8 (M:ℕ) (A:W ℕ):W ℕ:=(A.map (fun a=>land a M)).filter (fun y=>!beq y 0&&!beq y M)
lemma Gs {M:ℕ} {A:W ℕ} {x:ℕ} :
  x ∈ R8 M A<->x ∈ m0 M A:=by
 simp only[R8,m0,ca,az,bi,aF,
  ah,cj,i8]
 constructor
 . rintro ⟨⟨a,ha,rfl⟩,h0,h1⟩;exact ⟨⟨a,ha,rfl⟩,fun h=>by simp[h] at h0,fun h=>by simp[h] at h1⟩
 . rintro ⟨⟨a,ha,rfl⟩,h0,h1⟩;exact ⟨⟨a,ha,rfl⟩,df.mpr (fun h=>h0 (beq_eq.mp h)),df.mpr (fun h=>h1 (beq_eq.mp h))⟩
def Ho:Nat->Nat->W (Nat×Nat)
 | 0,_=>[]
 | k+1,n=>(n % 64,(n/64) % 64)::Ho k (n/4096)
def Y (n:ℕ):W (ℕ×ℕ):=if n=0 then [] else Ho ((n.log2+12)/12) n
def X (xs:W (ℕ×ℕ)) (M M':ℕ) (A A':W ℕ):ac:=beq (n2 xs M) M'&&beq (n2 xs (land i1 M)) (land i1 M')&&(R8 M A).all (fun x=>(R8 M' A').contains (n2 xs x))
lemma Z {xs:W (ℕ×ℕ)} {M M' k:ℕ} {A A':W ℕ}
  (d:X xs M M' A A'=AB)
  (h:V M' A' k):V M A k:=by
 unfold X at d;simp only[ah,beq_eq,i8,bt,bu] at d;obtain ⟨⟨hM,hT⟩,e⟩:=d;intro hb;have hb':=iH xs M (i1&&&M) k 1 (m0 M A) hb;rw[hM,hT] at hb';apply h;apply E5 hb';intro y hy;obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hy;exact Gs.mp (e x (Gs.mpr hx))
lemma An:∀ (xs:W ℕ) (m:ℕ),xs.Nodup->(A7 xs m).Nodup
 | [],_,_=>List.nodup_nil
 | x::xs,m,d=>by
  rw[bf] at d
  unfold A7
  split_ifs
  . rw[bf]
    exact ⟨fun e=>d.1 (Q4 xs (m/2) x e),An xs (m/2) d.2⟩
  . exact An xs (m/2) d.2
def g9 (M_sub K_sub K:ℕ) (A:W ℕ):ac:=beq (land M_sub d4) M_sub&&!beq (land i1 M_sub) 0&&!beq (land i1 M_sub) M_sub&&ble K ((A.filter (fun u=>g7 M_sub u)).length+K_sub)
lemma h9 {M_sub K_sub K m:ℕ}
  (p:a5.all (fun x=>(land x d4==x)&&(x != 0)&&(x != d4))=AB)
  (z1:a5.Nodup)
  (d:g9 M_sub K_sub K (B m)=AB)
  (hL:V M_sub (B m) K_sub) :
  U d4 (B m) K (B m):=by
 unfold g9 at d;simp only[ah,cj,beq_eq,ble_eq,i8] at d;obtain ⟨⟨⟨j,o⟩,n⟩,hlen_ge⟩:=d;have z0:i1&&&M_sub≠0:=fun h=>by simp[h] at o
 have z:i1&&&M_sub≠M_sub:=fun h=>by simp[h] at n
 have ht:i1&&&d4=i1:=I3.2.2
 have valid {x:ℕ} (hx:x ∈ B m):x&&&d4=x/\x≠0/\x≠d4:=by
  have hp:=bt.mp p x (Q4 a5 m x hx);simpa[ah,i8,and_assoc] using hp
 intro zs S hzs_le i s k;rw[ht] at k
 have r:S=(B m).toFinset:=by
  ext x;constructor
  . intro hx;have v:=i hx;simp only[m0,bi,aF,az] at v;rcases v with ⟨⟨u,hu,rfl⟩,_,_⟩;rw[(valid hu).1];exact aF.mpr hu
  . intro hx;have hu:=aF.mp hx;have hr:=s x hu
    rwa [(valid hu).1] at hr
 subst r;have y:=o4 k
 have g:∀ t ∈ (B m).toFinset,k7 M_sub (m0 M_sub (B m)) (t&&&M_sub):=by
  intro t l;have hu:=aF.mp l
  by_cases h0:t&&&M_sub=0
  . exact inl h0
  . by_cases h1:t&&&M_sub=M_sub
    . exact inr (inl h1)
    . exact inr (inr (bi.mpr ⟨aF.mpr (az.mpr ⟨t,hu,rfl⟩),h0,h1⟩))
 obtain ⟨mc,hmc_le,z2⟩:=Gt j z0 z zs 1 (B m).toFinset (m0 M_sub (B m)) y g;have q:(B m).Nodup:=An a5 m z1
 have f:((B m).toFinset.filter (fun w=>g7 M_sub w=AB)) =
   ((B m).filter (fun w=>g7 M_sub w)).toFinset:=by
  ext x;simp
 have hflt_card:((B m).toFinset.filter (fun w=>g7 M_sub w=AB)).card =
   ((B m).filter (fun w=>g7 M_sub w)).length:=by
  rw[f,bR (q.filter _)]
 have e:mc<=K_sub:=by omega
 exact hL (J0 z2 e (le_refl 1))
def E7 (e d K:ℕ) (g:W ℕ) (M:ℕ) :
  W N->W ℕ->ℕ->ℕ->ℕ->W N->W j4
 | [],_,len,pz,cut1,f =>
   AA (motive:=fun _=>W j4) []
    (let l:=f.reverse
     AA (motive:=fun _=>W j4) [] [⟨0,pz,l⟩]
      (AA
       (AA AB (l9 e l) (beq len K))
       (beq (d0 AC l) e)
       (beq len (K+1))))
    (!f.isEmpty&&beq cut1 e)
 | w::ws,sufs,len,pz,cut1,f =>
   AE (motive:=fun _=>W j4) []
    (fun h sufsTl _ =>
     let om :=
      AA (motive:=fun _=>W j4)
       (AA (motive:=fun _=>W j4) []
        (E7 e d K g M ws sufsTl len pz cut1 f)
        (beq (lor cut1 h) e))
       []
       (g.any (fun r=>beq (land r M) w.tt))
     let incl :=
      AA (motive:=fun _=>W j4) []
       (O4 (sub pz w.c) fun pz' =>
        AA (motive:=fun _=>W j4) []
         (O4 (lor cut1 w.s1) fun cut1' =>
          AA (motive:=fun _=>W j4) []
           (E7 e d K g M ws sufsTl (succ len) pz' cut1' (w::f))
           (beq (lor cut1' h) e))
         (beq (land pz' d) d))
       (ble (succ len) (K+1))
     om++incl)
    sufs
def t8 (h e f K:ℕ) (g:W ℕ) (M:ℕ) (d:W N):W j4:=E7 h e K g M d (F5 AB d) 0 f 0 []
lemma kU (l1 l2:W N):g6 (l1++l2)=g6 l1+g6 l2:=by
 induction l1 with
 | nil=>simp[g6]
 | cons w ws ih=>change w.c+g6 (ws++l2)=(w.c+g6 ws)+g6 l2;omega
lemma lC {M:ℕ} {d:W (ℕ×ℕ)} {e:W (ℕ×ℕ)} {w:N}
  (hw:e4 M d e w) (r:ℕ) (hr:d.length<=r):w.s1.testBit r=AC:=by
 rw[hw.hs1,hw.hlo,hw.hhi,ay,u5,u4];have hn:¬ r < d.length:=by omega
 simp[hn]
lemma Z6 {M:ℕ} {e:W (ℕ×ℕ)} {f:W (ℕ×ℕ)} {d:ac}
  {ws:W N} (g:∀ w ∈ ws,e4 M e f w) (r:ℕ) (hr:e.length<=r) :
  (d0 d ws).testBit r=AC:=by
 rw[m4];simp only[AQ];intro w hw;have h1:=lC (g w hw) r hr
 cases d
 . change ¬ (w.s0.testBit r=AB);rw[(g w hw).hs0,ar,h1,br];decide
 . change ¬ (w.s1.testBit r=AB);rw[h1];decide
lemma Gw {M:ℕ} {d:W (ℕ×ℕ)} {f:W (ℕ×ℕ)}
  {ws:W N} (g:∀ w ∈ ws,e4 M d f w) (h:d0 AC ws=2^d.length - 1) :
  d0 AB ws=2^d.length - 1:=by
 apply aw;intro r
 by_cases hr:r < d.length
 . have hm:(2^d.length - 1).testBit r=AB:=by rw[ax];simpa using hr
   rw[hm];have hf:=congrArg (fun x=>x.testBit r) h;rw[hm,m4,bz] at hf;obtain ⟨w,hw,e⟩:=hf;rw[m4,bz];refine ⟨w,hw,?_⟩;change w.s0.testBit r=AB at e;rw[(g w hw).hs0,ar,ah] at e;exact e.2
 . have i:d.length<=r:=by omega
   rw[Z6 g r i,ax];simp[hr]
lemma Gq {M:ℕ} {d:W (ℕ×ℕ)} {e:W (ℕ×ℕ)}
  {l1 l2 ws:W N} (i:l2.Sublist ws)
  (h:∀ w ∈ l1,e4 M d e w) (g:∀ w ∈ ws,e4 M d e w)
  (f:d0 AB (l1++l2)=2^d.length - 1) :
  lor (d0 AB l1) (d0 AB ws)=2^d.length - 1:=by
 apply aw;intro r;change ((d0 AB l1)|||(d0 AB ws)).testBit r=_;rw[au]
 by_cases hr:r < d.length
 . have hm:(2^d.length - 1).testBit r=AB:=by rw[ax];simpa using hr
   rw[hm];have hf:=congrArg (fun x=>x.testBit r) f;rw[hm,z9,au,af] at hf;rcases hf with h1 | h2
   . rw[h1,an]
   . rw[m4,bz] at h2;obtain ⟨w,hw,l⟩:=h2
     have k:(d0 AB ws).testBit r=AB:=by
      rw[m4,bz];exact ⟨w,i.subset hw,l⟩
     rw[k,BV]
 . have j:d.length<=r:=by omega
   rw[Z6 h r j,Z6 g r j,ax];simp[hr]
lemma iT {M K:ℕ} {l:W (ℕ×ℕ)} {d:W (ℕ×ℕ)}
  (hK15:K<=15) (h:∀ p ∈ d,1<=p.2/\p.2<=16+K)
  {p q:W N} (m:∀ w ∈ p,e4 M l d w) (o:∀ w ∈ q,e4 M l d w)
  (t:(p++q).length<=K+1)
  (hg:(l8 K d - g6 (p++q))&&&g3 d.length=g3 d.length) :
  (l8 K d - g6 p)&&&g3 d.length=g3 d.length:=by
 have u:=P3 K d (by omega)
  (fun r hr=>⟨(h r hr).1,by have:=(h r hr).2;omega⟩)
 have n:∀ w ∈ p++q,e4 M l d w:=fun w hw=>by
  rcases bp.mp hw with hp | hq
  . exact m w hp
  . exact o w hq
 have g:=J6 n (by omega);have j:=J6 m (by simp at t;omega)
 have i:=m3 d.length (l8 K d) (g6 (p++q)) u.1 g.1 (fun f e=>by
  have s:d.getD f (0,0) ∈ d:=by
   rw[cw,cx e];exact cc e
  have:=h _ s;rw[u.2 f e,(g.2 f e).1];have:=(g.2 f e).2;omega)
 have k:=m3 d.length (l8 K d) (g6 p) u.1 j.1 (fun f e=>by
  have s:d.getD f (0,0) ∈ d:=by
   rw[cw,cx e];exact cc e
  have:=h _ s;rw[u.2 f e,(j.2 f e).1];have:=(j.2 f e).2;simp at t;omega)
 rw[v4 d.length _ i.1] at hg;rw[v4 d.length _ k.1];intro f e;have h1:=hg f e;rw[i.2 f e,(g.2 f e).1] at h1;rw[k.2 f e,(j.2 f e).1]
 have hle_sl:i4 p f<=i4 (p++q) f:=by
  clear h1 i k g j u hg n m o t
  induction p with
  | nil=>simp[i4]
  | cons w ws ih=>simp only[ci,i4];exact Nat.add_le_add_left ih _
 omega
lemma Gr {M K:ℕ} {e:W (ℕ×ℕ)} {lanes:W (ℕ×ℕ)} {zb:W ℕ}
  (zu:K<=15) (zj:∀ p ∈ lanes,1<=p.2/\p.2<=16+K) :
  ∀ (ws d l2:W N),
   l2.Sublist ws ->
   ((d.reverse++ws).map N.tt).Nodup ->
   (∀ w ∈ d.reverse++ws,e4 M e lanes w) ->
   K1 M zb (d.reverse++l2)=AB ->
   y3 (2^e.length - 1) (g3 lanes.length) (l8 K lanes) K (d.reverse++l2)=AB ->
   (⟨0,l8 K lanes - g6 (d.reverse++l2),d.reverse++l2⟩:j4) ∈
    E7 (2^e.length - 1) (g3 lanes.length) K zb M ws (F5 AB ws)
     d.length (l8 K lanes - g6 d.reverse) (d0 AB d.reverse) d:=by
 intro ws;induction ws with
 | nil =>
  intro d l2 t _ o _ q
  cases t
  simp only[List.append_nil] at o q ⊢;unfold y3 at q;simp only[ah,cj,ble_eq,beq_eq,i8] at q;obtain ⟨⟨⟨⟨zw,hlen⟩,hgd⟩,hnc⟩,zs⟩:=q
  have z2:(!d.isEmpty)=AB:=by
   cases d with
   | nil=>simp at zw
   | cons _ _=>rfl
  have zq:d0 AB d.reverse=2^e.length - 1:=by
   cases f:d.length.beq (K+1)
   . simp[f] at hnc;exact hnc
   . simp[f] at hnc;exact Gw o hnc
  unfold E7
  have zi:(!d.isEmpty&&beq (d0 AB d.reverse) (2^e.length - 1))=AB:=by
   simp[z2,zq]
  have zh:AA
    (AA AB (l9 (2^e.length - 1) d.reverse) (beq d.length K))
    (beq (d0 AC d.reverse) (2^e.length - 1))
    (beq d.length (K+1))=AB:=by
   cases h1:d.length.beq (K+1)
   . simp only[h8]
     cases h2:d.length.beq K
     . rfl
     . simp only[↓reduceIte];have zt:d.length=K:=beq_eq.mp h2;simp[zt] at zs;exact zs
   . simp[h1] at hnc;exact beq_eq.mpr hnc
  rw[zi]
  change (⟨0,l8 K lanes - g6 d.reverse,d.reverse⟩:j4) ∈
   AA (motive:=fun _=>W j4) [] [⟨0,l8 K lanes - g6 d.reverse,d.reverse⟩]
    (AA
     (AA AB (l9 (2^e.length - 1) d.reverse) (beq d.length K))
     (beq (d0 AC d.reverse) (2^e.length - 1))
     (beq d.length (K+1)))
  rw[zh];exact List.mem_singleton_self _
 | cons w ws ih =>
  intro d l2 t zg o z1 q;have h:∀ x ∈ d.reverse,e4 M e lanes x:=fun x hx=>o x (List.mem_append_left _ hx);have zl:e4 M e lanes w:=o w (BE _ (List.mem_cons_self));have j:∀ x ∈ ws,e4 M e lanes x:=fun x hx=>o x (BE _ (ch _ hx))
  have zm:∀ x ∈ d.reverse++l2,e4 M e lanes x:=fun x hx=>by
   rcases bp.mp hx with ha | hl
   . exact h x ha
   . exact o x (BE _ (t.subset hl))
  have i:=q;unfold y3 at i;simp only[ah,cj,ble_eq,beq_eq,i8] at i
  have l:d0 AB (d.reverse++l2)=2^e.length - 1:=by
   have hnc:=i.1.2
   cases f:(d.length+l2.length).beq (K+1)
   . simp[f] at hnc;exact hnc
   . simp[f] at hnc;exact Gw zm hnc
  rw[kS AB (w::ws)];unfold E7;simp only[bp]
  cases t with
  | cons _ hsub' =>
   left
   have v:zb.any (fun r=>beq (land r M) w.tt)=AC:=by
    cases ze:zb.any (fun r=>beq (land r M) w.tt)
    . rfl
    . exfalso;obtain ⟨r,zn,zo⟩:=bz.mp ze;have g:=bt.mp z1 r zn;rw[bu] at g;have zc:land r M=w.tt:=beq_eq.mp zo;rw[zc] at g;rw[AY,List.nodup_append] at zg;obtain ⟨hnd1,zk,zp⟩:=zg;rw[bL,bf] at zk;rw[AY,bp] at g;rcases g with z0 | za
      . exact zp w.tt z0 w.tt (List.mem_cons_self) rfl
      . exact zk.1 ((List.Sublist.map N.tt hsub').subset za)
   have k:lor (d0 AB d.reverse) (d0 AB ws)=2^e.length - 1 :=
    Gq hsub' h j l
   simp only[v,k,Nat.beq_refl]
   have hnd':((d.reverse++ws).map N.tt).Nodup:=by
    have u:(d.reverse++ws).Sublist (d.reverse++(w::ws)) :=
     List.Sublist.append (List.Sublist.refl _) (List.sublist_cons_self w ws)
    exact zg.sublist (u.map N.tt)
   have hwf':∀ x ∈ d.reverse++ws,e4 M e lanes x:=fun x hx=>by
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
   have zd:g6 (w::d).reverse=g6 d.reverse+w.c:=by
    rw[be,kU];change g6 d.reverse+(w.c+0)=_;omega
   have zf:sub (l8 K lanes - g6 d.reverse) w.c =
     l8 K lanes - g6 (w::d).reverse:=by
    rw[zd];exact Nat.sub_sub _ _ _
   have m:∀ x ∈ (w::d).reverse,e4 M e lanes x:=fun x hx=>by
    rw[be,bp,BO] at hx;rcases hx with ha | rfl
    . exact h x ha
    . exact zl
   have hwf_l2':∀ x ∈ l2',e4 M e lanes x:=fun x hx=>j x (hsub'.subset hx)
   have y:(l8 K lanes - g6 (w::d).reverse)&&&g3 lanes.length =
     g3 lanes.length:=by
    apply iT zu zj m hwf_l2'
    . rw[n];exact i.1.1.1.2
    . rw[n];exact i.1.1.2
   have z:lor (d0 AB d.reverse) w.s1=d0 AB (w::d).reverse:=by
    rw[be,z9];change (d0 AB d.reverse)|||w.s1=(d0 AB d.reverse)|||(w.s1|||0);simp
   have k:lor (d0 AB (w::d).reverse) (d0 AB ws)=2^e.length - 1:=by
    apply Gq hsub' m j;rw[n];exact l
   simp only[s,h8,↓reduceIte,Br,zf,i8,y,Nat.beq_refl,z,k]
   have hnd':(((w::d).reverse++ws).map N.tt).Nodup:=by
    simpa[be,bd] using zg
   have hwf':∀ x ∈ (w::d).reverse++ws,e4 M e lanes x:=by
    simpa[be,bd] using o
   have zr:=ih (w::d) l2' hsub' hnd' hwf' (by rw[n];exact z1) (by rw[n];exact q);simpa[n] using zr
lemma jO {M e z1 zf k g K:ℕ} {d:W (ℕ×ℕ)} {m:W N}
  {A zr:W ℕ}
  (zc:y6 M e z1 zf k g K d m A=AB)
  (hL:∀ p ∈ d,V p.1 A (p.2 - 1))
  (zq:(t8 zf k g K zr M m).all
   (fun s=>!l6 M e z1 zf k K AB s.ls s.pz s.ws)=AB) :
  U M A K zr:=by
 have zz:=zc;unfold y6 at zc
 simp only[ah,cj,beq_eq,ble_eq,i8,t9,
  decide_eq_true_eq,bt,af,bu] at zc
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub,zv⟩,zx⟩,zw⟩,zo⟩,zi⟩,r⟩,t⟩,xb⟩,v⟩,
  n⟩,zd⟩,hcov_inpw⟩,z2⟩:=zc
 have xe:e≠0:=fun he=>by simp[he] at zx
 have xd:e≠M:=fun he=>by simp[he] at zw
 let z0:=u9 M e (AH j3)
 have zn:∀ pq ∈ z0,M.testBit pq.1=AB/\e.testBit pq.1=AB /\
   M.testBit pq.2=AB/\e.testBit pq.2=AC:=Au M e (AH j3)
 have o:∀ p ∈ d,p.1&&&M=p.1/\e&&&p.1≠0/\e&&&p.1≠p.1 /\
   1<=p.2/\¬ l5 (f1 p.1) (g8 p.1) (e&&&p.1) (p.2 - 1) 1 (m0 p.1 A):=by
  intro p hp;obtain ⟨⟨⟨⟨za,xa⟩,x2⟩,xf⟩,_⟩:=v p hp
  have q:e&&&p.1=i1&&&p.1:=by
   rw[zv,bn,bo M p.1,za]
  refine ⟨za,?_,?_,xf,?_⟩
  . rw[q];intro he;simp[he] at xa
  . rw[q];intro he;simp[he] at x2
  . rw[q];exact hL p hp
 have i:∀ p ∈ d,1<=p.2/\p.2<=16+K:=fun p hp=>⟨(v p hp).1.2,(v p hp).2⟩;have x:∀ w ∈ m,e4 M z0 d w:=fun w hw=>Q9 (zd w hw);apply Ic zz hL;intro l hl zs zl hpor';obtain ⟨z,zk⟩:=ca.mp hl;have j:l.Sublist m:=List.mem_sublists.mp z;obtain ⟨zm,zy⟩:=ah _ _ ▸ zk
 have ze:(⟨0,g - g6 l,l⟩:j4) ∈ t8 zf k g K zr M m:=by
  unfold t8;rw[zi,r,t]
  have h1:=Gr xb i m [] l j
   (by simpa using n) (by simpa using x)
   (by simpa using zm) (by simpa[zi,r,t] using zy)
  simpa[g6,d0] using h1
 have zg:∀ w ∈ l,e4 M z0 d w:=fun w hw=>x w (j.subset hw);have zj:(l.map N.tt).Nodup:=n.sublist (j.map N.tt);have htr':=o4 hpor'
 have hcard_l:l.length<=K+1:=by
  have:=o7 htr';rw[bR zj,cb] at this;omega
 have x1:=P3 K d (by omega)
  (fun p hp=>⟨(i p hp).1,by have:=(i p hp).2;omega⟩)
 have zh:=J6 zg (by omega)
 have y:=m3 d.length (l8 K d) (g6 l) x1.1 zh.1 (fun h f=>by
  have zb:d.getD h (0,0) ∈ d:=by
   rw[cw,cx f];exact cc f
  have:=i _ zb;rw[x1.2 h f,(zh.2 h f).1];have:=(zh.2 h f).2;omega)
 have zp:r7 (fun M'=>m0 M' A) d K 1 (g - g6 l) l:=by
  rw[t];refine ⟨y.1,fun h f=>?_⟩
  have zb:d.getD h (0,0) ∈ d:=by
   rw[cw,cx f];exact cc f
  have xg:=o _ zb;have hlb:=i _ zb;rw[y.2 h f,x1.2 h f,(zh.2 h f).1];have hsl:=(zh.2 h f).2;refine ⟨by omega,0,0,m0 (d.getD h (0,0)).1 A,by omega,de _,?_,by omega⟩;intro w hw;obtain ⟨u,zt,zu⟩:=az.mp (z2 w (j.subset hw))
  have xc:w.tt&&&(d.getD h (0,0)).1=u&&&(d.getD h (0,0)).1:=by
   rw[<- zu,bn,bo M _,xg.1]
  rw[xc]
  by_cases h0:u&&&(d.getD h (0,0)).1=0
  . exact inl h0
  . by_cases h1:u&&&(d.getD h (0,0)).1=(d.getD h (0,0)).1
    . exact inr (inl h1)
    . exact inr (inr (bi.mpr ⟨aF.mpr (az.mpr ⟨u,zt,rfl⟩),h0,h1⟩))
 have h1:=Hq (avM_fn:=fun M'=>m0 M' A) xe xd zn o K AB 0
  (g - g6 l) zs l zj zg zp hpor' zl
 rw[<- zo,<- zi,<- r] at h1;have h2:=bt.mp zq ⟨0,g - g6 l,l⟩ ze;change !l6 M e z1 zf k K AB 0 (g - g6 l) l=AB at h2;rw[h1] at h2;exact Bool.noConfusion h2
lemma a8 {M d g j f h K:ℕ} {e:W (ℕ×ℕ)} {A k:W ℕ}
  (l:d7 M d g j f h K e=AB)
  (hL:∀ p ∈ e,V p.1 A (p.2 - 1))
  (i:(t8 j f h K k M (m8 M d e A)).all
   (fun s=>!l6 M d g j f K AB s.ls s.pz s.ws)=AB) :
  U M A K k :=
 jO (Aq l) hL i
lemma d8 {M d g j f h K:ℕ} {e:W (ℕ×ℕ)} {A:W ℕ}
  (k:d7 M d g j f h K e=AB)
  (hL:∀ p ∈ e,V p.1 A (p.2 - 1))
  (i:(t8 j f h K [] M (m8 M d e A)).all
   (fun s=>!l6 M d g j f K AB s.ls s.pz s.ws)=AB) :
  V M A K :=
 Z4 (a8 k hL i)
lemma w9 {M d g j f h K:ℕ} {e:W (ℕ×ℕ)}
  (k:d7 M d g j f h K e=AB)
  (hL:∀ p ∈ e,d5 p.1 (p.2 - 1))
  (i:(t8 j f h K [] M (m8 M d e a5)).all
   (fun s=>!l6 M d g j f K AB s.ls s.pz s.ws)=AB) :
  d5 M K :=
 Hn (d8 k (fun p hp=>iY (hL p hp)) i)
abbrev C8 (cell target ngoal m60 guard k:ℕ) (s:j4):ac :=
 !l6 cell target ngoal m60 guard k AB s.ls s.pz s.ws
abbrev Iq (cell target ngoal m60 guard k:ℕ) (q:ac×j4):ac :=
 !l6 cell target ngoal m60 guard k q.1 q.2.ls q.2.pz q.2.ws
abbrev a4 (M T NG M60 GD BI K:ℕ) (req:W ℕ) (L:W (ℕ×ℕ)) (A:W ℕ):ac :=
 (t8 M60 GD BI K req M (m8 M T L A)).all (C8 M T NG M60 GD K)
lemma kP {K u t:ℕ} {masks:W ℕ}
  (z1:d7 d4 i1 t u 0 0 K []=AB)
  (v:a5.all (fun x=>(land x d4==x)&&(x != 0)&&(x != d4))=AB)
  (z0:(t8 u 0 0 K [] d4 (m8 d4 i1 [] a5)).all
   (fun s=>masks.any (fun m=>s.ws.map N.tt==B m))=AB)
  (every:∀ m ∈ masks,U d4 (B m) K (B m)) :
  d5 d4 K:=by
 have d:=Aq (A:=a5) z1;have z:=d;unfold y6 at d
 simp only[ah,cj,beq_eq,ble_eq,i8,t9,
  decide_eq_true_eq,bt,af,bu] at d
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_,_⟩,_⟩,_⟩,_⟩,q⟩,hguard⟩,hbinit⟩,z2⟩,_⟩,
  i⟩,g⟩,_⟩,_⟩:=d
 let r:=u9 d4 i1 (AH j3)
 have k:∀ w ∈ m8 d4 i1 [] a5,e4 d4 r [] w :=
  fun w hw=>Q9 (g w hw)
 apply Hn;apply Z4;apply Ic z a3;intro l hl zs hz hp;obtain ⟨f,n⟩:=ca.mp hl;have p:l.Sublist (m8 d4 i1 [] a5):=List.mem_sublists.mp f;obtain ⟨o,y⟩:=ah _ _ ▸ n
 have j:(⟨0,0 - g6 l,l⟩:j4) ∈
   t8 u 0 0 K [] d4 (m8 d4 i1 [] a5):=by
  unfold t8
  have h1:=Gr (lanes:=[]) z2 (fun _ h=>by cases h)
   (m8 d4 i1 [] a5) [] l p
   (by simpa using i) (by simpa using k)
   (by simpa using o) (by simpa[q,g3,l8] using y)
  rw[q];simpa[g6,d0,g3,l8] using h1
 have h:=bt.mp z0 ⟨0,0 - g6 l,l⟩ j;obtain ⟨m,hm,he⟩:=bz.mp h;have e:=beq_iff_eq.mp he;rw[e] at hp;exact iK v (every m hm) zs hz hp
abbrev dg:=[(872418612,8)]
abbrev dh:=[(55616679987,11)]
abbrev di:=[(1006636860,9)]
abbrev dj:=[(63250341946,11)]
abbrev dk:=[(62174527545,11)]
abbrev dl:=[(55616679987,10)]
abbrev dm:=[(53448278065,9)]
abbrev dn:=[(53435433009,8)]
abbrev dp:=[(54774411315,11)]
abbrev dq:=[(1039654781,13),(1005567739,13)]
abbrev dr:=[(49085153280,9)]
abbrev ds:=[(40358906176,9)]
abbrev dt:=[(1039404864,11)]
abbrev du:=[(1022365440,10)]
abbrev dv:=[(784001920,11)]
abbrev dw:=[(732868651,11)]
abbrev dx:=[(13581555,10)]
abbrev dy:=B 4031
abbrev dz:=B 3071
abbrev ea:=B 4079
abbrev eb:=B 3583
abbrev ec:=B 4087
abbrev ed:=B 3967
abbrev ee:=B 4091
abbrev ef:=B 4094
abbrev eg:=B 4093
abbrev eh:=B 2047
abbrev ei:=B 3839
abbrev ej:=B 3951
abbrev ek:=B 4063
abbrev el:=B 3567
abbrev em:=B 3807
abbrev en:=B 3963
abbrev eo:=B 3063
abbrev ep:=B 4023
abbrev er:=B 3070
abbrev es:=B 3055
abbrev et:=B 2031
abbrev eu:=B 3067
abbrev ev:=B 2045
abbrev ew:=B 4015
abbrev ex:=B 3823
abbrev ey:=B 4027
abbrev ez:=B 3935
abbrev fa:=B 3575
abbrev fb:=B 3838
abbrev fc:=B 3069
abbrev fd:=B 3831
abbrev fe:=B 3999
abbrev ff:=B 3959
abbrev fg:=B 2046
abbrev fh:=B 3837
abbrev fj:=B 2039
abbrev fk:=B 3966
abbrev fl:=B 3579
abbrev fm:=B 3039
abbrev fo:=B 3581
abbrev fp:=B 3965
abbrev fq:=B 4030
abbrev fr:=B 2015
abbrev fs:=B 3582
abbrev ft:=B 3551
abbrev fu:=B 3835
abbrev fv:=B 2043
abbrev fw:=B 4029
abbrev fx:=1056964608
abbrev fy:=17452565520
abbrev fz:=2181570690
abbrev ga:=8726282760
abbrev gb:=4363141380
abbrev gc:=1090785345
abbrev gf:=16515072
abbrev gg:=34905131040
abbrev gh:=0xfffffffffffffffffffffffffffffffffffffff
abbrev gi:=0xfffffffffffffffffffffffff
abbrev gj:=258048
abbrev gk:=0x7fffffffffffffff
abbrev gl:=67645734912
abbrev gm:=0x7ffffffffffffffffffffffff
abbrev gn:=0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffff
abbrev gp:=0xffffffffffffffff
abbrev gq:=64356331579
abbrev gr:=0x3ffffffffffffffffffffffffffffffffffffff
abbrev gu:=55630049331
abbrev gv:=1040445374
abbrev gw:=1022365500
abbrev gx:=62174527545
abbrev gy:=46903767040
abbrev gz:=55616679987
abbrev ia:=1073741823
abbrev ib:=0xffffffffffffffffffffffff
abbrev ic:=0xfffffffffffffff
abbrev ie:=528349151
abbrev ig:=0x20820820
abbrev ii:=0x7fffffffffffffffffffffffffffffffffff
abbrev ij:=31632656221
abbrev ik:=14646775
abbrev il:=0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
abbrev im:=1057226751
abbrev io:=1039654781
abbrev ip:=0x820820
abbrev iq:=903089525
abbrev ir:=55630049280
abbrev it:=49085156160
abbrev iu:=57797512565
abbrev iv:=0x7ffffffff
abbrev iw:=1005567739
abbrev ix:=801045440
abbrev iy:=0x20820
abbrev iz:=64340865083
abbrev ja:=29451202560
abbrev jb:=0x20820820820
abbrev jc:=63265546240
abbrev jd:=0x820820820820
abbrev je:=1005563963
abbrev jf:=66537656189
abbrev jg:=63265546298
abbrev jh:=53448278065
abbrev ji:=46892494891
abbrev jj:=31632654365
abbrev jk:=0x820820820820820820820820820820820820820820820
abbrev jl:=988520506
abbrev jm:=771943342
abbrev jn:=788724719
abbrev jo:=477102108
abbrev jp:=0x820820820820820820820820
abbrev jq:=38168309760
abbrev jr:=0x820820820
abbrev js:=664697280
abbrev jt:=27269529600
abbrev ju:=66521665405
abbrev jv:=37590282240
abbrev jw:=12528947218
abbrev jx:=0xfffffffff
abbrev jy:=0x20820820820820
abbrev jz:=53448278016
abbrev kc:=51827384361
abbrev kd:=51825287201
abbrev ke:=1022365440
abbrev kf:=906194358
abbrev kg:=20406153216
abbrev kh:=1056698240
abbrev kk:=44722028544
abbrev kl:=990097467
abbrev km:=971247225
abbrev kn:=187478016
abbrev ko:=3804762130
abbrev kp:=520222687
abbrev kq:=27262976025
abbrev kr:=872418612
abbrev ks:=783999022
abbrev kt:=323825664
abbrev ku:=62174527488
abbrev kv:=40358906176
abbrev kx:=469763868
abbrev ky:=13581555
abbrev kz:=62159585337
abbrev la:=54774411315
abbrev lc:=477103872
abbrev ld:=44711280640
abbrev lf:=443129856
abbrev lg:=1863687
abbrev lh:=587345955
abbrev li:=425985600
abbrev lj:=0x20820820820820820
abbrev lk:=63250341946
abbrev ll:=29444124699
abbrev lm:=971477049
abbrev ln:=855846963
abbrev lp:=718836690
abbrev lq:=587348160
abbrev lr:=354771981
abbrev lu:=184594443
abbrev lv:=173577170
abbrev lw:=31625054045
abbrev lx:=22548579669
abbrev ly:=20724920320
abbrev lz:=749734656
abbrev ma:=704676754
abbrev mb:=453097179
abbrev md:=453095451
abbrev me:=436314138
abbrev mf:=354905133
abbrev mg:=335768620
abbrev mh:=0xffffffff
abbrev mi:=14160338
abbrev mj:=62292230202
abbrev ml:=40349206848
abbrev mm:=21829518349
abbrev mo:=954204160
abbrev mq:=822086769
abbrev mr:=766774080
abbrev ms:=613419264
abbrev mt:=460175040
abbrev mu:=392000960
abbrev mv:=0x7fffffffffffff
abbrev mw:=0xfffff
abbrev mx:=855850227
abbrev my:=835129393
abbrev mz:=477103900
abbrev nd:=60144222264
abbrev nf:=52626194481
abbrev ng:=51827179561
abbrev nh:=24702186944
abbrev ni:=10347347984
abbrev nj:=9803137872
abbrev nl:=9318435
abbrev nm:=749914880
abbrev nn:=732868651
abbrev np:=704680914
abbrev nq:=684720912
abbrev nr:=630458688
abbrev nt:=620910912
abbrev nv:=503441310
abbrev nx:=460173312
abbrev ny:=419532825
abbrev nz:=391999511
abbrev oa:=352545837
abbrev ob:=337644588
abbrev oc:=0xffffffffffffff
abbrev od:=64356331520
abbrev oe:=57811406144
abbrev og:=55629840384
abbrev oh:=55616679936
abbrev oi:=55616471091
abbrev oj:=53435433009
abbrev ol:=47994374912
abbrev oo:=38740953088
abbrev oq:=34379014144
abbrev os:=31625052189
abbrev ot:=30072112924
abbrev ou:=22906406208
abbrev ov:=12524752896
abbrev ow:=10344203072
abbrev ox:=14114165
abbrev oy:=0x4408c274430678860a44b3527d465605741889a
abbrev oz:=988524160
abbrev pa:=766958400
abbrev pb:=721596459
abbrev pc:=684757840
abbrev pd:=511303710
abbrev pe:=443023360
abbrev pf:=436207642
abbrev pg:=354896941
abbrev ph:=221564928
abbrev pk:=0x820820820820820
abbrev pl:=0x19e1df2612a22e3
abbrev pm:=61083746304
abbrev pn:=20401094675
abbrev po:=14683704
abbrev pp:=14180155392
abbrev pt:=13045809
abbrev pu:=971247168
abbrev pv:=954204216
abbrev pw:=732871360
abbrev px:=714642368
abbrev py:=5592384
abbrev ra:=550502736
abbrev rb:=528347167
abbrev rc:=494260253
abbrev rd:=357827925
abbrev re:=352586789
abbrev rf:=318844947
abbrev rg:=9320640
abbrev rh:=6125015
abbrev ri:=5370020160
abbrev rj:=486437
abbrev rk:=3271569408
abbrev rl:=1006636860
abbrev rm:=889412981
abbrev rn:=79059
abbrev ro:=698616384
abbrev rp:=56186899493
abbrev rq:=55629840435
abbrev rr:=51825287168
abbrev rt:=51825025065
abbrev ru:=494262080
abbrev rv:=29451091968
abbrev rx:=22554084693
abbrev ry:=22554084672
abbrev rz:=12515840018
abbrev sc:=11998638080
abbrev sd:=86403072
abbrev se:=7989150
abbrev sf:=6923904
abbrev sg:=5244180
abbrev sh:=116508
abbrev si:=954433536
abbrev sj:=954207800
abbrev sk:=838860850
abbrev sl:=822284337
abbrev sn:=784001920
abbrev so:=7633661952
abbrev sp:=738200320
abbrev sq:=715825194
abbrev sr:=494262109
abbrev ss:=486659933
abbrev su:=3804762112
abbrev sv:=255651855
abbrev sw:=1610613072
abbrev sx:=1039404864
abbrev sy:=1022607420
abbrev s2:=5591061
abbrev s3:=62292467770
abbrev s4:=56189258797
abbrev s5:=52613349425
abbrev s6:=51810345000
abbrev s7:=46892318763
abbrev s8:=45108338688
abbrev s9:=42530245056
abbrev ta:=22906404885
abbrev tb:=12848241
abbrev tc:=12529996754
abbrev td:=11455201298
abbrev te:=11184768
abbrev tf:=10348397392
abbrev tg:=0x820820820820820820820820820
abbrev th:=0x820820820820820820
abbrev ti:=7341852
abbrev tj:=5506389
abbrev tk:=956534841
abbrev tm:=822086720
abbrev tn:=771943296
abbrev tp:=717787154
abbrev tq:=704680898
abbrev tr:=637536640
abbrev ts:=528349120
abbrev tu:=511180830
abbrev tv:=426086400
abbrev tw:=385971648
abbrev tx:=287776809
abbrev ty:=255651840
abbrev tz:=9853248
abbrev ua:=65431146300
abbrev ub:=56706993460
abbrev uc:=56186899501
abbrev ud:=51825082401
abbrev ue:=51825025057
abbrev uf:=49085153280
abbrev ug:=45801971754
abbrev uh:=42530402304
abbrev ui:=34376654889
abbrev uj:=31632656192
abbrev uk:=27924209664
abbrev ul:=26843545625
abbrev um:=22554083349
abbrev uo:=21829517325
abbrev uq:=20401172499
abbrev ur:=17467514880
abbrev ut:=12515840002
abbrev uu:=11983687680
abbrev uv:=10334765904
abbrev uw:=0x8a28e28628e28619249659e79e79e79659649659e79e7
abbrev ux:=0x466477c834a10c70d88e0d26d38543d61587598da45c
abbrev uy:=0x120530d5116
abbrev uz:=939753528
abbrev va:=939527736
abbrev vb:=87381
abbrev vc:=869219571
abbrev vd:=84043821
abbrev ve:=834931776
abbrev vf:=717787858
abbrev vg:=704679954
abbrev vh:=698781696
abbrev vi:=630610240
abbrev vj:=477102080
abbrev vk:=419432025
abbrev vl:=392000983
abbrev vm:=369190294
abbrev vn:=287779881
abbrev vo:=251719695
abbrev vp:=234939278
abbrev vq:=184594432
abbrev vr:=170434560
abbrev vs:=15445690
abbrev vt:=0x3fffffffffffff
abbrev vu:=9803137040
abbrev vv:=5592405
abbrev vw:=3791654930
abbrev vx:=1057222719
abbrev vy:=0x4407415c43c66c754a0cb60d490612653656757
abbrev vz:=0x40088270530678840a60b3527d40566574588da
abbrev wc:=62277263418
abbrev wd:=61069066296
abbrev we:=57811406197
abbrev wf:=56189479981
abbrev wg:=53435432960
abbrev wh:=47982840576
abbrev wi:=45108166656
abbrev wj:=43631247360
abbrev wk:=42540468672
abbrev wl:=42530404800
abbrev wm:=38168309795
abbrev wn:=30064772892
abbrev wo:=14176747533
abbrev wp:=13897077
abbrev wq:=11995754507
abbrev wr:=0x4837846058566d78dc
abbrev wt:=0x31e3a03e1422
abbrev wu:=0x3063c940a44b
abbrev wv:=869010624
abbrev ww:=817889328
abbrev wx:=7454748
abbrev wy:=718832512
abbrev wz:=680526592
abbrev xd:=654473664
abbrev xe:=580391360
abbrev xf:=511305600
abbrev xg:=5059776
abbrev xh:=352412685
abbrev xi:=337865728
abbrev xj:=204472332
abbrev xk:=167810002
abbrev xl:=119304640
abbrev xm:=0x3ffff
abbrev xn:=0x218a2
abbrev xo:=7518056448
abbrev xp:=3222024192
abbrev xq:=8652897
abbrev xr:=84305920
abbrev xt:=2928640
abbrev xu:=16510910
abbrev xv:=0x6024833040466484c934a70e58f6d4
abbrev xw:=0x24628b3cc4115525970d805909a11d
abbrev xx:=0x269a68a18e78a79e49249268a28a7
abbrev xy:=0x20820820820820820820820820820
abbrev xz:=971476992
abbrev ya:=903086133
abbrev yc:=869010675
abbrev yd:=839065650
abbrev ye:=749734700
abbrev yf:=749731840
abbrev yg:=738380544
abbrev yh:=717783058
abbrev yi:=714637314
abbrev yj:=704817834
abbrev yk:=688033792
abbrev yl:=664537536
abbrev ym:=570425746
abbrev yn:=494143296
abbrev yo:=352408917
abbrev yp:=335768612
abbrev yq:=289738752
abbrev yr:=285417513
abbrev yu:=270737448
abbrev yv:=204473088
abbrev yw:=119304192
abbrev yx:=117469184
abbrev yy:=108186
abbrev yz:=64440241980
abbrev zd:=63250104378
abbrev ze:=56922213749
abbrev zf:=56187161600
abbrev zg:=54525952050
abbrev zh:=52626194432
abbrev zi:=51827384320
abbrev zj:=51827179520
abbrev zk:=51825082368
abbrev zl:=51810344960
abbrev zm:=46903767083
abbrev zn:=39738149184
abbrev zo:=38738855936
abbrev zp:=38723913728
abbrev zq:=38168166400
abbrev zr:=35442266112
abbrev zt:=33814345664
abbrev zu:=33806217247
abbrev zv:=32220243840
abbrev zw:=32212377630
abbrev zx:=30072111132
abbrev zy:=25082032151
abbrev zz:=22906406229
abbrev L0:=21475189760
abbrev L1:=20406075392
abbrev L8:=17465417728
abbrev St:=16357847055
abbrev aa0:=15032442894
abbrev aa1:=12528947200
abbrev aa2:=11978969090
abbrev aa3:=11455201280
abbrev aa4:=10737459210
abbrev aa5:=10347347968
abbrev aa6:=0x863924964923924924924964861
abbrev aa7:=8785953
abbrev aa8:=6030807
abbrev aa9:=3728270
abbrev ab0:=9270461184
abbrev ab1:=69361708
abbrev ab2:=3259502592
abbrev ab3:=3226997184
abbrev ab4:=1624244544
abbrev ab5:=1623195664
abbrev ab6:=1056694334
abbrev ab7:=1039650877
abbrev ab8:=1023663997
abbrev ab9:=0x8e29218a28a38a29249e7927
abbrev ac0:=0x8e28e29669a28e59659e79e7
abbrev ac1:=0x8a28a28e3a279e79249668a3
abbrev ac2:=0x78684988a8cb
abbrev ac3:=0x7867c788a8cb
abbrev ac4:=0x228a28a2
abbrev ac5:=0x19e1df2a22e3
abbrev ac6:=0x19e1df2612a2
abbrev ac7:=0x18c2cd20f6127536955d951b
abbrev ac8:=0x228e68a79e79e79a3965962
abbrev ac9:=0x20820820820820820820820
abbrev ad0:=0xc02463cc552
abbrev ad1:=990101243
abbrev ad2:=973319866
abbrev ad3:=971243577
abbrev ad4:=937393600
abbrev ad5:=937168320
abbrev ad6:=91542
abbrev ad7:=903306613
abbrev ad8:=886050100
abbrev ad9:=835129344
abbrev ae0:=714638208
abbrev ae1:=704679938
abbrev ae2:=704676738
abbrev ae3:=684720896
abbrev ae4:=683672144
abbrev ae5:=553650273
abbrev ae6:=503318430
abbrev ae7:=385971671
abbrev ae8:=352674816
abbrev ae9:=337644544
abbrev af0:=337641484
abbrev af1:=335635468
abbrev af2:=287575081
abbrev af3:=167805842
abbrev af4:=0x5865085c954b29271875b
abbrev af5:=0x4505d601805915c11d8e2
abbrev af6:=9701696
abbrev af7:=6817408
abbrev af8:=4526097
abbrev af9:=212211
abbrev ag0:=145635
abbrev ag1:=0x1fffffffffffffffffff
abbrev ag2:=0x30444954d639a31b35c
abbrev ag3:=(kx,6)
abbrev ag4:=(lh,6)
abbrev ag5:=(kt,7)
abbrev ag6:=(jq,7)
abbrev ag7:=(sh,6)
abbrev ag8:=(kk,7)
abbrev ag9:=(sg,5)
abbrev ah0:=(nt,6)
abbrev ah1:=(ld,5)
abbrev ah2:=(jm,9)
abbrev ah3:=(pa,10)
abbrev ah4:=(gy,10)
abbrev ah5:=(rn,6)
abbrev ah6:=(rk,5)
abbrev ah7:=(ox,9)
abbrev ah8:=(mz,8)
abbrev ah9:=(ms,5)
abbrev ai0:=(mq,8)
abbrev ai1:=(kg,7)
abbrev ai2:=(jz,6)
abbrev ai3:=(jo,6)
lemma h7:a5.all (fun x=>(Nat.land x d4==x)&&(x != 0)&&(x != d4))=AB:=by decide +kernel
lemma i0:a5.Nodup:=by decide +kernel
abbrev gV:List (ℕ×ℕ):=[]
abbrev gW:List (ℕ×ℕ):=[]
abbrev gX:List (ℕ×ℕ):=[]
abbrev fR:=[ag9]
abbrev fS:=[(lz,8),ah9,(yf,5),(7341824,5),(lc,7)]
abbrev fT:List (ℕ×ℕ):=[]
abbrev fU:=[(yq,5),ai1]
abbrev fV:=[(vr,5)]
abbrev fW:=[(kn,7),(lf,7)]
abbrev fX:=[(mo,5),(yn,9),(pu,9),(lz,8)]
abbrev fY:List (ℕ×ℕ):=[]
abbrev fZ:=[(vj,5)]
abbrev gA:=[(xt,5),(vr,5),(vq,5)]
abbrev gB:=[(lu,8)]
abbrev gC:=[(yq,5),(yw,7),ag5,(323826880,9),(py,8)]
abbrev gD:List (ℕ×ℕ):=[]
abbrev gE:=[(tr,5),(yx,5),(lq,7)]
abbrev gF:List (ℕ×ℕ):=[]
abbrev gG:=[(me,7),(pe,5),(jo,8),(238608398,9),(lf,6),(pf,5)]
abbrev gH:=[(jt,8),(ly,9),(L1,5),(tv,8),(uk,7)]
abbrev Os:=[(te,8),(sf,8),(si,8),(954207744,8)]
abbrev Ot:=[(yw,7)]
abbrev Ou:=[(xl,8),(630607872,7),(lq,7),(tz,7),(rg,6)]
abbrev Ov:=[(ry,7)]
abbrev Ow:=[ag5,(xg,7),(357913920,8),(xl,8)]
abbrev Ox:=[(lu,7),(aa4,5),ah6]
abbrev Oy:=[(ry,7),(xg,7),ai1,(7518056896,8),(py,6)]
abbrev Oz:List (ℕ×ℕ):=[]
abbrev Pa:=[ai2,(jt,6),(pm,6),(kk,6)]
abbrev Pb:=[(jz,7),(kv,8),(ou,8),(wg,5),(tm,5),(zn,7),(ve,6)]
abbrev Pc:=[(973316154,9)]
abbrev Pd:=[(me,8)]
abbrev Pe:=[(md,9)]
abbrev Pf:=[(kq,6)]
abbrev Pg:=[(me,7),(tk,8)]
abbrev Ph:=[(kl,10)]
abbrev Pi:=[(tj,6)]
abbrev Pj:=[(aa8,7),(vv,8),(lg,6),ah5]
abbrev Pk:=[(se,10),(ks,10),(xf,10),(oz,10),(yz,10),(sy,10),(vx,11),(jl,9)]
abbrev Pl:List (ℕ×ℕ):=[]
abbrev Pm:=[(kr,8),(af6,5),ai0,(nr,8)]
abbrev Pn:=dh
abbrev Po:=[(xg,7),(rn,7),(pt,8),(nl,8),(af8,5),(798723,5)]
abbrev Pp:=dp
abbrev Pq:=dh
abbrev Pr:=[(rg,8),(xg,8),(pt,7),(tb,6)]
abbrev Ps:=[(ir,11)]
abbrev Pt:=dp
abbrev Pu:=[(822284288,5),(lh,7),(rf,7)]
abbrev Pv:=dn
abbrev Pw:=dn
abbrev Px:=[(nf,7),(jz,7)]
abbrev Py:=[ag5,ag6,ai1,(jz,7),(jv,7)]
abbrev Pz:=[(ln,9),(my,9),(ir,10),(la,10),(xp,5),(rf,7),ai1,(nl,7),ag6,ag5,(jh,9)]
abbrev Qa:=[(jq,8)]
abbrev Qb:=[(jv,8)]
abbrev Qc:=[(tr,5)]
abbrev Qd:=[ag8,(jv,7),(sc,8)]
abbrev Qe:=[(jv,7),ag6,(vh,7),(vq,5)]
abbrev Qf:=[(jv,7),ah1,ag6]
abbrev Qg:=[(mu,10),(oe,10),ah4,(ln,9),(my,9),(ky,10),(41886316992,10)]
abbrev Qh:=[ai0,(po,7),(6293016,5),(li,7)]
abbrev Qi:=[ai0,(oj,8),(lx,7),(kr,8),(ml,6)]
abbrev Qj:=[(vb,8),(ny,8),(vk,8),(sh,8)]
abbrev Qk:=[(lw,11)]
abbrev Ql:=[(iu,11)]
abbrev Qm:=[ai0,(kr,8),(ae5,5),(tm,5),(ml,7)]
abbrev Qn:=[(iu,11)]
abbrev Qo:List (ℕ×ℕ):=[]
abbrev Qp:=[(ub,7),(wn,7),(wd,7),(rl,9)]
abbrev Qq:=[(kq,7)]
abbrev Qr:=[(yw,7),(rf,7),ag5,(lg,7),(s2,7)]
abbrev Qs:=[(oj,8),(ua,10),(wn,7),(s5,5),(ul,5),(os,8),(lw,10)]
abbrev Qt:=[(lx,8)]
abbrev Qu:=[ai0]
abbrev Qv:=dg
abbrev Qw:=dn
abbrev Qx:=[(ub,7),(s5,5),(lx,7)]
abbrev Qy:=[(ua,10),(lw,10),(iu,10),(ul,5),(wn,7),(os,8),(vk,7),(kz,9),(956305017,9)]
abbrev Qz:List (ℕ×ℕ):=[]
abbrev Ra:=[(yg,6)]
abbrev Rb:=[(yj,8)]
abbrev Rc:List (ℕ×ℕ):=[]
abbrev Rd:=[(ve,6),(kv,8),ai2]
abbrev Re:=[(sy,9),ai3,(wx,6),(tk,9),(s2,6)]
abbrev Rf:=[(nt,8)]
abbrev Rg:=[(ml,6),(ri,5)]
abbrev Rh:=[(vi,9)]
abbrev Ri:=[(xd,9)]
abbrev Rj:=[(lq,7),(tr,5),ah0]
abbrev Rk:=[(pv,7),(si,7),(lf,7),(ww,5),(14909496,6)]
abbrev Rl:=[(uz,8)]
abbrev Rm:=[(kn,8)]
abbrev Rn:=[(sc,9)]
abbrev Ro:=[(nx,9)]
abbrev Rp:=[(58254,6)]
abbrev Rq:=[(rv,8),ah6,(uk,7)]
abbrev Rr:=[(rv,8),ah6,(kt,6),(lf,6),(kn,7),(xt,5)]
abbrev Rs:=[(uz,7),(lf,6)]
abbrev Rt:=[(lf,6),(ww,5),(mo,5),(uz,7),(pv,7)]
abbrev Ru:=[(mb,10)]
abbrev Rv:=[(me,7),(ny,7),ag3]
abbrev Rw:=[(vp,8),(mb,9)]
abbrev Rx:=[(sq,8)]
abbrev Ry:=[(11182122,7)]
abbrev Rz:List (ℕ×ℕ):=[]
abbrev Sa:List (ℕ×ℕ):=[]
abbrev Sb:=[(mb,9),(nv,9)]
abbrev Sc:List (ℕ×ℕ):=[]
abbrev Sd:=[(mb,9),ag7,(vo,7)]
abbrev Se:=dr
abbrev Sf:=ds
abbrev Sg:=[(pp,8)]
abbrev Sh:=ds
abbrev Si:=[(pp,7),(yf,5),(kv,8)]
abbrev Sj:=[(rl,9),(rm,10),ah2,(ab7,11),(se,10),(664697319,10),ai3,ah3,ah8]
abbrev Sk:=[(pf,5),(pe,5)]
abbrev Sl:=[ag6,(tr,5),ah6,(zq,5),(yx,5),(lq,7),(xd,9),(s9,9)]
abbrev Sm:=dj
abbrev Sn:=dj
abbrev So:=[(kr,8),(tb,6),ai0,(630458725,8)]
abbrev Sp:=dh
abbrev Sq:=[(ll,11)]
abbrev Sr:=dh
abbrev Ss:=[(wp,9)]
abbrev Su:=[(zq,5),(sk,5)]
abbrev Sv:=[(ad8,9)]
abbrev Sw:=[(tj,8)]
abbrev Sx:=dg
abbrev Sy:=[(tb,6),ag9,(ve,6),(tj,6)]
abbrev Sz:=[(tk,9),ag4,(gz,10),(ll,10),(uq,7),(pf,5),(kz,9),(lk,10),(kq,6),(ny,6)]
abbrev Ta:=[(ad1,12)]
abbrev Tb:=[(jl,11)]
abbrev Tc:=[(lm,11)]
abbrev Td:=dw
abbrev Te:=[ai0,(ro,8),(sj,9)]
abbrev Tf:=[(lm,11)]
abbrev Tg:=dw
abbrev Th:=[(798723,5),(af8,5),(vh,7),ag5,(nl,7),(11182122,7),(ln,9),(my,9),(nn,10),(pt,6)]
abbrev Ti:=[(pd,11)]
abbrev Tj:=[(nz,11)]
abbrev Tk:=[ag5,(ad9,7),(oh,7)]
abbrev Tl:=[(kq,8)]
abbrev Tm:=[(um,6)]
abbrev Tn:=[(os,8),(ta,7),(jt,7),(jo,7)]
abbrev To:=[(jt,8)]
abbrev Tp:=[(jt,7),(ul,5),(ta,7),(kq,7),(zx,7),(um,6)]
abbrev Tq:=[(jt,7),(ul,5),ai3,(ta,7),(kq,7)]
abbrev Tr:=[(lc,6),(vk,7),(kx,7),(rd,8),(ss,10),(ru,10),(rc,10),(li,7)]
abbrev Ts:=[(rb,12)]
abbrev Tt:=[(lh,7)]
abbrev Tu:=[(vb,7)]
abbrev Tv:List (ℕ×ℕ):=[]
abbrev Tw:=[ah5,(95703,8),(318846163,8),(385970199,8),(yo,8),(vm,7),(tw,7)]
abbrev Tx:=[ag5,(py,6)]
abbrev Ty:=[ag5,(af8,5),(nz,10),(ae7,10),(mu,10),(rh,10),(vm,7)]
abbrev Tz:=[(vl,12)]
abbrev Ua:=[ah6,ag5]
abbrev Ub:=[(tz,8),(aa7,5),(pt,7),(py,8),(wp,9)]
abbrev Uc:=[(sv,11)]
abbrev Ud:=[(nz,10),(3727374,7),(lg,7),(wx,7),(sv,10),(mt,10),(mb,10),(rc,10),(s2,6)]
abbrev Ue:=[(je,12),(ie,13)]
abbrev Uf:List (ℕ×ℕ):=[]
abbrev Ug:=[(so,6)]
abbrev Uh:=[(ou,8),(rd,8)]
abbrev Ui:=[(kr,8),ag9,(3380,5),(rx,9),(um,6),(40358906213,10)]
abbrev Uj:=[(ad7,12)]
abbrev Uk:=dt
abbrev Ul:=dt
abbrev Um:=[(sr,12)]
abbrev Un:=[(rm,11)]
abbrev Uo:=[(ku,9)]
abbrev Up:=[(61083746360,9)]
abbrev Uq:=[(kz,9)]
abbrev Ur:=dm
abbrev Us:=[ai2,(wj,5),ah1,ag8,(nf,6)]
abbrev Ut:=di
abbrev Uu:=[(sj,9)]
abbrev Uv:=[ah9,(11537152,5),(nr,7),(ro,7)]
abbrev Uw:=[(ke,9)]
abbrev Ux:=[(sp,5),(335545620,5),(po,7),(ti,7),(va,6)]
abbrev Uy:=[(jo,8)]
abbrev Uz:=[(lw,10)]
abbrev Va:=[(ny,6),(jo,7),(s2,7),(ph,6),(tv,6)]
abbrev Vb:=[(jj,10)]
abbrev Vc:=[(mz,9)]
abbrev Vd:=[(oh,8)]
abbrev Ve:=[(og,8)]
abbrev Vf:=[(ad9,7),ag5]
abbrev Vg:=[(jv,7),ai1]
abbrev Vh:=[ai2]
abbrev Vi:=[(jv,6),(oh,7),ai2,(kt,6),(og,7)]
abbrev Vj:=[(jo,7),(xj,5),ag3,(rd,7),(494143325,9),(uj,9),(lc,6)]
abbrev Vk:=[ah3,(km,10),(ny,6),(ve,6),(pu,8),(mo,5),(gw,10),(xj,5),(lm,10),(rm,10),(lc,6),(sr,11)]
abbrev Vl:=dk
abbrev Vm:=[(tr,5),(yl,8),(wv,8),(391906752,8)]
abbrev Vn:=[ah1,ag8,(wj,5),(yk,5),(wm,9),(vh,7),(45812981802,10),ah4]
abbrev Vo:=[(zm,12)]
abbrev Vp:=[(md,9),(pe,5),(lm,10),(sq,9),(nx,9),(pf,5)]
abbrev Vq:=[(je,12)]
abbrev Vr:=dh
abbrev Vs:=[(ug,8),(sk,5),(me,7),(zd,8)]
abbrev Vt:=[(pb,9)]
abbrev Vu:=[ag6,(lu,7),(s7,8),(ug,8)]
abbrev Vv:=[(lu,8)]
abbrev Vw:=[(s7,8),ag6,(aa4,5),(wq,8)]
abbrev Vx:=[(lu,7),(s7,8),(143395,5),ah6,ag4]
abbrev Vy:=[(lk,10),ag6,(s7,8),(ji,10),(sk,5),(oi,9),(md,9)]
abbrev Vz:=[(iz,12)]
abbrev Wa:=[(s8,7)]
abbrev Wb:=[(lf,7)]
abbrev Wc:=[(vr,5)]
abbrev Wd:=[ag6,(s8,7),(jv,6)]
abbrev We:=[ag8,(wi,5),ah1,(s8,7)]
abbrev Wf:=[ag6,ag8,(sc,8)]
abbrev Wg:=[ah1,(wi,5),ag8]
abbrev Wh:=[(ku,8),(yk,5),(pe,5),(oh,8),(xz,8),(jc,9),ah4]
abbrev Wi:=[(sk,5),(lm,10),(gz,10),(gx,10),(ny,6),(xz,8),(md,8),(sq,8),(ug,8),(pf,5),(pe,5),(ji,10),(yk,5),(jc,9),(od,11),(jl,10),(rf,6),ai2,(jt,6)]
abbrev Wj:=dq
abbrev Wk:=[(iq,11)]
abbrev Wl:=dt
abbrev Wm:=du
abbrev Wn:=[(iq,11)]
abbrev Wo:=dk
abbrev Wp:=di
abbrev Wq:=du
abbrev Wr:=[(sj,8),ah9]
abbrev Ws:=[(jo,7),(ke,9),(po,6)]
abbrev Wt:=[(lc,6),(mo,5)]
abbrev Wu:=[(ww,5),ag9,(ti,7),(pv,7),(ke,8),(rl,9)]
abbrev Wv:=[(lz,8)]
abbrev Ww:=[(wh,6),(yv,5),(47994372096,7),(47256177408,7)]
abbrev Wx:=[(ke,9)]
abbrev Wy:List (ℕ×ℕ):=[]
abbrev Wz:=[(lz,6)]
abbrev Xa:=[ah8,(lc,6),(lz,6),ai3,ag3,(ye,7),ah9,ag9]
abbrev Xb:=[ah8,(po,6),(sj,8),(lc,6),(lz,6),ai3,ag3,(ye,7)]
abbrev Xc:=[(iu,10),ag8,(ro,7),(ml,7),(mr,9),(tb,6),(tm,5),(11537152,5),ah9,(wj,5),ah1,(gx,10),(nf,6),(ze,9),(gw,10)]
abbrev Xd:=[(903306560,11)]
abbrev Xe:=du
abbrev Xf:=[(ru,11)]
abbrev Xg:=[(15978300,11)]
abbrev Xh:=[(oi,9)]
abbrev Xi:=[(20719939603,9)]
abbrev Xj:=[ah6,(zg,6),(ln,8)]
abbrev Xk:=dm
abbrev Xl:=[(pm,8)]
abbrev Xm:=[(ku,9)]
abbrev Xn:=[(kz,8),(jt,6),ag8,(nd,7)]
abbrev Xo:=[(kq,6),(pm,7),(kz,8),(jt,6),(nd,6)]
abbrev Xp:=[(yq,5),(ru,10),(iq,10),(py,7),(11717376,7),(nm,9),(lm,10)]
abbrev Xq:=[(lu,7),(kn,7),ag4,(sq,8)]
abbrev Xr:=[(L1,5),(rv,9),(xt,5),ai1,(lf,7),(jc,10),(ir,10),ah4,(pe,5)]
abbrev Xs:=[(1005567680,12)]
abbrev Xt:=[(vs,11)]
abbrev Xu:=[(yn,9),(xf,10),(nx,9),(vj,5),(ph,6),(ty,9)]
abbrev Xv:=[(988524218,12)]
abbrev Xw:=[(mt,11)]
abbrev Xx:=[(ky,11)]
abbrev Xy:=[(ir,10)]
abbrev Xz:=dl
abbrev Ya:=dl
abbrev Yb:=dn
abbrev Yc:=[(ly,9)]
abbrev Yd:=dm
abbrev Ye:=[(my,9)]
abbrev Yf:=[(ln,9)]
abbrev Yg:=dg
abbrev Yh:=dg
abbrev Yi:=[(rn,7),(ln,9),(12483,5),(tm,5),(lq,7)]
abbrev Yj:=[ag9,(3380,5),ah9]
abbrev Yk:=[(rf,6),ag4,(oh,7)]
abbrev Yl:=[(s5,5),(kt,6),ai2,(gz,9),(ir,9),(la,9)]
abbrev Ym:=dl
abbrev Yn:=[(my,9)]
abbrev Yo:=dl
abbrev Yp:=[ai1,(aa7,5),(my,8),(zr,5),(jv,7),(jh,8)]
abbrev Yq:=dm
abbrev Yr:List (ℕ×ℕ):=[]
abbrev Ys:=[(la,9),(ir,9),(nl,6),(kt,6),(jq,6),(nf,6),(og,7),(gz,9),(yd,5),(pt,6)]
abbrev Yt:=[(lm,10),(xz,8),(sf,7),(rg,7),(pw,10),(km,10),(mt,10),(oz,10),(nl,6),(vc,11),(te,6)]
abbrev Yu:=dq
abbrev Yv:=dj
abbrev Yw:=[(45108338730,9)]
abbrev Yx:=[(lk,10)]
abbrev Yy:=[(mj,9)]
abbrev Yz:=[(jc,10)]
abbrev Za:=[(zg,6),(jl,9),(zd,8),(jc,9),(mj,8)]
abbrev Zb:=[(yx,5)]
abbrev Zc:=[(yj,8),(tr,5),(sp,5),(704815146,6),(738380588,8),(637692326,8)]
abbrev Zd:=[(jm,10)]
abbrev Ze:=[(905973174,9)]
abbrev Zf:=dg
abbrev Zg:=di
abbrev It:=[(yy,7),(vp,8),ag3,ag7]
abbrev Iu:=[(nv,10)]
abbrev Iv:=[(yd,5),(ad6,5),(vm,7)]
abbrev Iw:=[(yd,5),(ad6,5)]
abbrev Ix:=[(1430,5),(58254,6),(vp,8),(ad2,9),(kf,8)]
abbrev Iy:=[(od,12)]
abbrev Iz:=dj
abbrev Ja:=[(855641331,9),(13372659,9),(wv,9)]
abbrev Jb:=[(rq,11)]
abbrev Jc:=dw
abbrev Jd:=[(xt,5),(s7,8),(172074,5),(143395,5),(mj,8),(rv,8),(ja,10),(ll,10),(jl,9),(kl,10),(ji,10),(gz,10),(jg,11),(ln,8),ah4,(la,9)]
abbrev Je:=[(s3,11)]
abbrev Jf:=dk
abbrev Jg:=dp
abbrev Jh:=dk
abbrev Ji:=[(jh,9),(pn,5),(og,8)]
abbrev Jj:=[(wi,5),ah1,(pn,5),(27924103168,5),(nd,7),ag8,(nf,7),(jh,9),ah4,(jt,6),(kq,6),(wc,7),(rq,10),(ll,9),(gz,10),(ja,9)]
abbrev Jk:=[(ti,7),(gw,10),(sp,5),(83220,5),(aa9,8),(js,10),(se,10),(ts,11),(gv,11),(iw,13),(mr,9)]
abbrev Jl:=[(iw,13)]
abbrev Jm:=[(ab8,12)]
abbrev Jn:=[(io,13)]
abbrev Jo:=[(vc,12)]
abbrev Jp:=di
abbrev Jq:=[(vm,7)]
abbrev Jr:List (ℕ×ℕ):=[]
abbrev Js:=[(1430,5),(sk,5),(872631604,7)]
abbrev Jt:=[(yy,6),(vm,7),ag7,(ad6,5)]
abbrev Ju:=[ag7,(kf,9),(nv,9),ah2]
abbrev Jv:=dg
abbrev Jw:=[ah2,(kf,9),ag7,ag3]
abbrev Jx:=[(rh,10)]
abbrev Jy:=[(13372659,9)]
abbrev Jz:=dx
abbrev Ka:=[(rh,9),(tj,6),ah7,(1430,5),(af6,5),(83220,5),(3380,5),(1331520,5)]
abbrev Kb:=[(ky,9),(rh,9),(rg,6),(ag0,5),(vb,6),(af9,7),ah7,(1430,5),(af6,5)]
abbrev Kc:=[(ky,11)]
abbrev Kd:=[(ad6,5),(rg,6),ah5,(py,6),(vb,6),(af9,7),ah7,(lg,7),(nl,7)]
abbrev Ke:=[(s2,6),(lg,6),(py,7),(rg,7),ag9]
abbrev Kf:=[(wp,9)]
abbrev Kg:=[(rh,9),(aa8,7),(pt,6),(nl,6),ah7,(xq,5),(py,7),(rg,7)]
abbrev Kh:=[(rh,9),(s2,6),(lg,6),(vb,6),ah7,(3380,5),ag9,(1331520,5)]
abbrev Ki:=dx
abbrev Kj:=[(1235,5),(rn,7),(143395,5)]
abbrev Kk:=[(ky,9),(s2,6),(tb,6),(nl,6),(vb,6),ah7,(1235,5),(rn,7)]
abbrev Kl:=dx
abbrev Km:=[(ky,9),(rh,9),(tz,6),(ad6,5),(rg,6),(s2,6),(lg,6),ah5,(tb,6),(tj,6),(aa8,7),(pt,6),(nl,6),(ag0,5),(py,6),(vb,6),(af9,7),ah7]
abbrev Kn:=[ah3,(rb,11),(ph,7),ah8,ah2,(sy,9),ag3,(wx,6),(lg,6),ah9,(iq,10),(kp,10),(gv,11),(ab6,11),(ad4,11),(xu,11)]
abbrev Ko:=[(te,7),(tn,8),(11714560,5),(238608384,7),(nm,9)]
abbrev Kp:=dv
abbrev Kq:=[(nm,10)]
abbrev Kr:=dv
abbrev Ks:=[(oz,11)]
abbrev Kt:=dv
abbrev Ku:=[(nm,9),(xf,10),(11714560,5),(tn,8),(7456512,7),(si,7),(ke,9),(oz,10)]
abbrev Kv:=[(kh,12)]
abbrev Kw:=[(kl,10),(jc,10)]
abbrev Kx:=[(gu,11)]
abbrev Ky:=[(se,10),(mb,10)]
abbrev Kz:=[(mz,9)]
abbrev La:=[(ot,9)]
abbrev Lb:=[(ot,9)]
abbrev Lc:=[(pp,8)]
abbrev Ld:=[(rx,9)]
abbrev Le:=[(pp,7),ag3,(ri,5),ah8,(ot,8),(um,6),ai3]
abbrev Lf:=[(rb,11)]
abbrev Lg:=[(ru,10),(mt,10)]
abbrev Lh:=[(ts,11)]
abbrev Li:=[(rb,11)]
abbrev Lj:=[(mt,10)]
abbrev Lk:=[(nz,10)]
abbrev Ll:=[(xf,10)]
abbrev Lm:=[(rc,10)]
abbrev Ln:=[(vv,8),ah8,(ty,8),(md,8),(pd,9),(li,6),(sf,6),ah5,ag7,(lg,6),(7456540,8)]
abbrev Lo:=[(js,10),(mr,9)]
abbrev Lp:=[ah3,(js,10)]
abbrev Lq:=dr
abbrev Lr:=[(jt,8)]
abbrev Ls:=dr
abbrev Lt:=[(mr,9)]
abbrev Lu:=[(kk,6),ah1,(zn,7),(40358903808,7),(mr,8)]
abbrev Lv:=[ah3,(pw,10)]
abbrev Lw:=[(pw,10),(nm,9)]
abbrev Lx:=[(nm,9)]
abbrev Ly:=[ah3]
abbrev Lz:=[(pw,10)]
abbrev Ma:=[(js,10)]
abbrev Mb:=[(mr,9)]
abbrev Mc:=[(ty,8),(ro,6),(lq,6),(te,6),(vi,8)]
abbrev Md:=[(gv,11)]
abbrev Me:=[(mx,10)]
abbrev Mf:=[(gv,11)]
abbrev Mg:=[(vx,11)]
abbrev Mh:=[(mx,10)]
abbrev Mi:=[(ln,9),(mb,10)]
abbrev Mj:=[(ad1,12)]
abbrev Mk:=[(vx,11)]
abbrev Ml:=[(kl,10)]
abbrev Mm:=[(ss,10)]
abbrev Mn:=[ag3,ag7,(kf,8),(ad2,9)]
abbrev Mo:=[ag3,(va,6),(kf,8),(nv,9)]
abbrev Mp:=[ah2,(nv,9)]
abbrev Mq:=di
abbrev Mr:=[ag3,ag7,(va,6),(yy,6),(ae6,7),(kf,8)]
abbrev Ms:=[ah2]
abbrev Mt:=[ah0,ag4,(vo,7),(tn,8)]
abbrev Mu:=[ah0,ag4,ah2,(vo,7)]
abbrev Mv:=[ah0,(lq,6),(ae5,5),(vp,8)]
abbrev Mw:=[ah0,ag4,(lq,6),ah2,(vo,7)]
abbrev Mx:=[(lq,7)]
abbrev My:=[ah0,ag4,(lq,6),(vo,7)]
abbrev Mz:=[(mx,9),(va,6),ah0,ag4,(af9,7),(gv,10),(jn,10)]
abbrev Na:=[(mb,9),(mx,9),ag3,ag7,(va,6),ah5,ah0,ag4,(md,8),(ae6,7),(gv,10),(jn,10)]
abbrev Nb:=[ag3,(rf,6),ai3,(lz,6),ah8,(vi,8),(sy,9),(sj,8),(pu,8),(md,8),(tz,6),(lq,6),ah5,(sf,6),ag4,(li,6),(ty,8),(vv,8),(vs,9),(mx,9),(iw,12),(ie,12),(ix,11),(gw,10),(ik,11),(im,12),(xu,11),(jn,10),(ab6,11),(ad4,11)]
abbrev Nc:=[(os,7),(lx,6)]
abbrev Nd:=ds
abbrev Nf:=[(ri,5),(xo,6)]
abbrev Ng:List (ℕ×ℕ):=[]
abbrev Nh:=[(24696156183,8)]
abbrev Ni:=[(so,6),(wo,5),(aa0,6)]
abbrev Nj:=[(os,7),(wo,5),(so,6),(zy,9),(St,9),(zw,8),(aa0,6)]
abbrev Nk:=[(nh,9),(pp,7),(so,6),(xo,6),(zv,9)]
abbrev Nl:=[(zx,7),(lw,9),(wk,10),(32220120990,10),(49404373888,9),(57811402805,10),(zu,11),(zt,12),(ml,6)]
lemma c4:(((((((((((X (Y 0x18110c28d) 1235 12483 ef dy)&&(X (Y 0x7867c788a) pn 1235 ef ef))&&((X (Y 0xc06de65f722) pf pn ef ef)&&(X (Y 0x7417036c45d959b55c) mo pf ea ef)))&&((X (Y 0x15575611b) ww mo dz ea)&&(X (Y 0x2042c551669c) ms ww ei dz)))&&((X (Y 0x7476c970a5d3) mo af7 dz dz)&&(X (Y 0x51669c) yf mo ei dz)))&&(((((X (Y 0x4c1543584) pe pf ec ef)&&(X (Y 0x51321925b29c) 7341824 pe ec ec))&&((X (Y 0x74868b5d4) ms ms eh ei)&&(X (Y 0x50854b2576dd) yv ms eb eh)))&&((X (Y 0x50858929509a11b) sg yv dz eb)&&(X (Y 0x1427486c970a5d4) pv ti dz dz)))&&((X (Y 0x4033043458957967d779b49c4dd) kg pv dy dz)&&(X (Y 0x5cc8cd4507935d68e2) jv kg ec dy))))&&(((((X (Y 0x4110120531178a3) uq jv ef ec)&&(X (Y 0x48050158478c80d89019e21f2a2) ry uq ec ef))&&((X (Y 0x2465526de6a0722) lc ry ec ec)&&(fd.all (fun a=>ei.contains a))))&&((fd.all (fun a=>ec.contains a))&&(X (Y 0x50938a68b3d66d745c) nm ke fo fd)))&&((g9 nm 9 14 fo)&&(X (Y 0x80088520628b092117) 21474837780 xq ef ec))))&&(((((X (Y 0x6826c450854a6a00e2) xj 21474837780 ea ef)&&(X (Y 0x214331445549a5db) aa7 xj ec ea))&&((X (Y 0x600705411597) yq aa7 ec ec)&&(X (Y 0x4115978a3) kg jv ec ec)))&&((eo.all (fun a=>ec.contains a))&&(X (Y 0x58c28d7105522536d655819955c51e21f6a2) yn ly el eo)))&&((X (Y 0xc20030443c830934a6d4615656) lu ti ed dz)&&(X (Y 0x4804c1543) kn lu ed ed))))&&((((((((X (Y 0x3c13433046d961c) vq pf ee ef)&&(X (Y 0x4cc64f558) vr vq ed ee))&&((ej.all (fun a=>ed.contains a))&&(X (Y 0x58c54d5cf4902922532d51967186d975b) pu nx el ej)))&&((X (Y 0x2486d4695757) lz lz el fd)&&(el.all (fun a=>ea.contains a))))&&((g9 sx 10 14 el)&&(X (Y 0x683504715) jo jo ea eb)))&&(((((X (Y ag2) lg jo ee ea)&&(X (Y 0x38050148d) lg lg dy ee))&&((X (Y 0x600641682) yw lg dy dy)&&(X (Y 0x8c28838447547156d615a85b89c) wd jo dz eb)))&&((X (Y 0x585b89c79d623) kq wd dz dz)&&(X (Y 0x8808c378471875b59e5e14a2) jz kq dy dz)))&&((X (Y 0x4d765d31e422363) kt jz dy dy)&&(X (Y 0x5944955d689a79b8dc) zh vj dy eb))))&&(((((X (Y 0x79631731e8e2463) zr zh ec dy)&&(X (Y 0x4cc4913524d705e023) 798723 zr ee ec))&&((X (Y 0x5403c14cc) xt 798723 ed ee)&&(en.all (fun a=>ed.contains a))))&&((en.all (fun a=>ee.contains a))&&(X (Y 0x120530d5) lu kn en en)))&&((X (Y 0x40058128370548d18f6114984d91db4dd) 323826880 pb ep en)&&(X (Y 0x40030138358c48d50f29819921b) py lu ep en))))&&(((((ep.all (fun a=>ec.contains a))&&(ep.all (fun a=>dy.contains a)))&&((X (Y ux) lk mu fs ep)&&(g9 lk 10 14 fs)))&&((X (Y 0x4003c134310c7186d9) me lu eb ed)&&(X (Y 0x4d765d) pe mo ea ea)))&&((X (Y 0x6927156d609811b0dc51e1210e2) jo jt el eo)&&(X (Y 0x2801c120420608a) 1430 1235 eg ef)))))&&((((((((X (Y 0x6c16827442472ca) sp 1430 eg eg)&&(X (Y 0x74864968b1db) tr sp ea eg))&&((X (Y 0x8008550c491392517) 1331205 aa7 ee ec)&&(X (Y 0x14044204c34e0d23d4) 172074 1331205 ed ee)))&&((X (Y 0x10100388d78f8d1) s5 172074 dz ed)&&(X (Y 0x60064468531e3623a3) yx s5 ed dz)))&&((X (Y 0x19e1df2a2) rn uq ef ef)&&(X (Y 0x6006417442ca450) lq rn ea ef)))&&(((((ej.all (fun a=>ea.contains a))&&(X (Y 0x4c664704834b50c68d08e0915586d90da3dd) 238608398 xd el ej))&&((X (Y 0x6006827442ca5d6) nr tj a5 a5)&&(X (Y 0x58650854b2922577186dd) lc nr a5 a5)))&&((X (Y 0x1c84d435a3db41c) sf lc a5 a5)&&(X (Y 0x6476c970a) lf sf a5 a5)))&&((X (Y 0xd511605765d) pf mo ea ea)&&(el.all (fun a=>eb.contains a)))))&&(((((X (Y 0x14244e5d47d98da85b89c) s3 pd ft el)&&(g9 s3 10 14 ft))&&((X (Y 0x4804c17867c7) xp 12483 dy dy)&&(X (Y 0x58c88d793) L1 xp ec dy)))&&((X (Y 0x31e3e1422) tv jt eo eo)&&(X (Y 0xc03cc6de65f722) me uq ef ef)))&&((X (Y 0x4c15435847d985b89c) uk me ec ef)&&(X (Y 0x10c70d58f0d26d31587595db45c05e75f5e1462) jl ja fl eo))))&&(((((g9 jl 10 14 fl)&&(X (Y 0x5cc54d4cf4522d82591db) te kn fa en))&&((X (Y 0x58c54d4cf4122982591db) sf kn fa en)&&(X (Y 0x58c54d5cf4125d34557186d975b) si kn fa en)))&&((X (Y 0x58c54d5cf2922532d57186d975b) 954207744 kn fa en)&&(g9 oz 10 14 fa)))&&((X (Y 0x48054350469c31e3e13a2) ph kq ei dz)&&(X (Y 0x50c48e5cf45569875b) 630607872 ph dy ei)))))&&((((((((X (Y 0x45061265375619e1df2e2) lq kg dy dy)&&(X (Y 0x38d4505135d619e21f2e2) tz kg dy dy))&&((X (Y 0x530d5116) yy sf a5 a5)&&(X (Y 0x318930f) rn yy a5 a5)))&&((X (Y 0x4804c15c42ca450) rg rn a5 a5)&&(X (Y xw) se js eb dy)))&&((X (Y 0x19e1df2a2) xg kg dy dy)&&(X (Y 0x78c80d89051319e21f2a2) ry kg dy dy)))&&(((((X (Y 0x31e3a0422) 357913920 ou dy dy)&&(X (Y 0x6c664774868a3cc44e4505525d45d60d805915a09c) ks mu eb dy))&&((X (Y 0x530d57d985b) aa4 vr ed ed)&&(X (Y 0x64c60d6126537de) rk xp ed dy)))&&((X (Y 0x38030134350c48d4cf8187997db21e19f1e1) 7518056896 wq dy ed)&&(X (Y 0x48050158420738d) py rn a5 a5)))&&((X (Y 0x2463cc5526de65f6a0722) xf nh eb dy)&&(X (Y 0x6c664774870a3cc44e5525d485e8e0) jc nh eb dy))))&&(((((X (Y 0x1df2612a22e3) oz jc eb eb)&&(X (Y 0x19e2a22e3) ve jz a5 a5))&&((X (Y 0x58648a54b2577186dd) li ve a5 a5)&&(X (Y 0x2060920d5116698) kx li a5 a5)))&&((X (Y 0x318981a79b89c) lx kx a5 a5)&&(X (Y 0x31e3a0422) vb lx a5 a5)))&&((X (Y 0xc02463cc) sh vb a5 a5)&&(X (Y 0x278884988a60e6cf710) kq sh a5 a5))))&&(((((X (Y 0x480543584) jt kq a5 a5)&&(X (Y 0x4804c15047867c780a390) xo rn a5 a5))&&((X (Y 0x44e5d48e0) jv xo a5 a5)&&(X (Y 0x612653757) jq jv a5 a5)))&&((X (Y 0x5cc54d4918d885979d6df) kk jq a5 a5)&&(X (Y 0x8928d585771875b59e) pm kk a5 a5)))&&((X (Y 0x19e2612a22e3) pu ku a5 a5)&&(X (Y 0x10658940a70b0d23d66d715845c) 954433592 pu a5 a5)))))=AB:=by decide +kernel
lemma b7:(((((((((((X (Y 0x308530f39149551719b29c21d) vv 954433592 a5 a5)&&(X (Y 0x6006827442ca78c80e8d05d6) kv vv a5 a5))&&((X (Y 0x8c078488575e622723) wg s5 dy dz)&&(X (Y 0x19e2a22e3) tm wg dy dy)))&&((X (Y ac7) nr kn eh ed)&&(X (Y 0x5c650848b8d881a79d) zn nr dy eh)))&&((X (Y 0x2462ca5525d60d809a15c11d85e8e2) yz oe eb dy)&&(X (Y 0x6823835046856c83c954a38b6543554d60576203214a2023) sv yz ee eb)))&&(((((X (Y 0x3805016833cc54d68e6cf4125931147154585d915a75b) sy sv eb ee)&&(X (Y 0x7466486c970a1520540d511645835a3db41c) 973316154 yn fl el))&&((X (Y 0x4003c134310c7186d9) me lu fs en)&&(X (Y 0x3063c940a34b0120d511605765d) md pu el el)))&&((X (Y 0x31e3e1422463) tk kz eb eb)&&(eb.all (fun a=>a==fx||el.contains a))))&&(([63,gj,fx].all (fun r=>(fx::[63,gj]).contains r))&&(eb.all (fun a=>a==63||fs.contains a)))))&&((((([63,gj].all (fun r=>(63::[gj]).contains r))&&(eb.all (fun a=>a==gj||fl.contains a)))&&(([gj].all (fun r=>(gj::[]).contains r))&&(X (Y 0x6827036c450858954a) jo kx a5 a5)))&&((X (Y ag2) lg jo a5 a5)&&(X (Y 0xc01426c664774870a3cc44e5525d4) jl rh a5 a5)))&&((X (Y 0x2802042c520c0902d171869c) kr sl fb eu)&&(X (Y 0x6827447052ca) kr kr ex fb))))&&(((((X (Y 0x14274870a68b) kr kr ev ex)&&(X (Y 0x18818949a51b5dd) af6 sp eg eg))&&((X (Y 0x218861a) mq kr ev ev)&&(X (Y ac7) nr kn ev en)))&&((ev.all (fun a=>eg.contains a))&&(X (Y oy) gz iq fq ev)))&&((X (Y 0x1205311619e1df2a2) rn kg dy dy)&&(X (Y 0x1420035d449545a31b41c) pt jo ey el))))&&((((((((X (Y 0x1420030445d44954d645a31b35c) nl jo ey el)&&(X (Y 0x29211725e5620e3) 6293016 zh eg dy))&&((X (Y 0x330940a495) af8 6293016 ee eg)&&(ey.all (fun a=>dy.contains a))))&&((ey.all (fun a=>ee.contains a))&&(X (Y ac3) la ky ey ey)))&&((X (Y vz) gz iq ew ev)&&(X (Y 0x5cc48d4cf4525d34552d81991db) rg kn ep en)))&&(((((X (Y 0x58c48d4cf4125934152981991db) xg kn ep en)&&(X (Y 0x5d601815c11d31e462423) pt jz dy dy))&&((X (Y 0x1425d48da85b89c) nd jo a5 a5)&&(X (Y 0x34951a12a22e3) tb nd a5 a5)))&&((X (Y 0x6006417447057867c78ca88b4505d6) ir ky ep ep)&&(X (Y 0x14200344e30f5d44957d98da79b89c) la pd fe el)))&&((X (Y 0x60070528b597) 289670208 xq ec ec)&&(X (Y 0x10670a15275609869c) 872415284 289670208 eh ec))))&&(((((X (Y 0x1422da29c21d) 3380 872415284 ei eh)&&(X (Y 0x60274470530844a40b) 822284288 3380 dy ei))&&((X (Y 0x14244e612653754) lh lg dy dy)&&(X (Y 0x60064170240e612653114) rf lg dy dy)))&&((X (Y 0x88058170578c48d8906118d85d9) jh ln ek dy)&&(fe.all (fun a=>ek.contains a))))&&((X (Y 0x8807848c578c8908d1718) oj sl fq eu)&&(X (Y 0x8c078488574c6107118988dc79d) oj sl ew eu))))&&(((((X (Y 0x5d601815c11d8e2) nf jz dy dy)&&(dy.all (fun a=>a==fx||ew.contains a)))&&(([63,fx,gl].all (fun r=>(fx::[63,gl]).contains r))&&(dy.all (fun a=>a==63||fq.contains a))))&&(([63,gl].all (fun r=>(63::[gl]).contains r))&&(dy.all (fun a=>a==gl||fe.contains a))))&&(([gl].all (fun r=>(gl::[]).contains r))&&(X (Y 0x31e422463) my jh dy dy)))))&&((((((((X (Y 0x4506126537568e2) jq kg dy dy)&&(X (Y 0x4505d68e2) jv kg dy dy))&&((X (Y af5) la ir dy dy)&&(X (Y 0x5cc48e4cf4525d435515801a05b) nl ph dy ei)))&&(([63,gj,gf,fx,gl].all (fun r=>(gl::[63,gj,gf,fx]).contains r))&&(dy.all (fun a=>a==gf||ep.contains a))))&&(([63,gj,gf,fx].all (fun r=>(gf::[63,gj,fx]).contains r))&&(dy.all (fun a=>a==gj||ey.contains a))))&&((((([63,gj].all (fun r=>(gj::[63]).contains r))&&([63].all (fun r=>(63::[]).contains r)))&&((X (Y ac5) vc gu dy dy)&&(g9 vc 11 14 fw)))&&((fw.all (fun a=>dy.contains a))&&(g9 gz 10 14 ew)))&&((g9 gz 10 14 fq)&&(g9 la 10 14 fe))))&&(((((g9 la 10 14 ey)&&(g9 ir 10 14 ep))&&((X (Y 0x74c60d64f4527536158d87997db) jq kn ew en)&&(X (Y 0x5cc48d4cf4525d34558d87997db) jv kn ep en)))&&((X (Y wr) kk pv ek dz)&&(X (Y 0x4c67c764834b5528536d43d755879955a31d) sc yl fe ej)))&&((fe.all (fun a=>dy.contains a))&&(X (Y 0x4833046053d66d745c) vh pv ee dz))))&&(((((X (Y 0x8d579685775b61c) ld mo dy dz)&&([gj,gf,fx,gl].all (fun r=>(gj::[gf,fx,gl]).contains r)))&&(([gf,fx,gl].all (fun r=>(gl::[gf,fx]).contains r))&&([gf,fx].all (fun r=>(gf::[fx]).contains r))))&&(([fx].all (fun r=>(fx::[]).contains r))&&(X (Y 0x4505d601805915c11d19e1df2e22a3) ky ir dy dy)))&&((X (Y 0x2ca4505d68e2) 41886316992 nh dy dy)&&(X (Y 0x18c2902d1) mq sl fc eu)))))&&((((((((X (Y 0x10c28e58f0d22541582da5db) po ph eg ei)&&(X (Y 0x2921962577186dd19e2a2563) li jz dz dy))&&((fc.all (fun a=>eg.contains a))&&(fc.all (fun a=>dz.contains a))))&&((g9 km 10 14 fc)&&(X (Y 0x14274870a68b) kr kr fg fb)))&&((X (Y 0x6827447052ca) kr kr es fg)&&(X (Y 0x218861a) mq kr es es)))&&(((((X (Y 0x14074c7106118d889c79d) oj sl es eu)&&(X (Y 0x2d22161978d881c79d6a2) ml jz eh dy))&&((X (Y 0x28b01809a11d8a3) lx ml dz eh)&&(X (Y 0x6006827442ca8e2) ml lx a5 a5)))&&((es.all (fun a=>dz.contains a))&&(g9 iu 10 14 es)))&&((X (Y uy) ll ja er eo)&&(g9 ll 10 14 er))))&&(((((X (Y ac2) gx km fm fc)&&(g9 gx 10 14 fm))&&((X (Y wu) lm km eu fc)&&(g9 lm 10 14 eu)))&&((g9 ja 10 14 eo)&&(X (Y 0x19e2612a2) li jt eo eo)))&&((X (Y 0x20620909201511639831b41c) vb li er eo)&&(X (Y 0x120d5116) ny tv er eo))))&&(((((X (Y 0x120d5116) vk li er eo)&&(X (Y 0x20c24f2900920d511639825b29c) sh tv er eo))&&((X (Y 0x78c80e84f890) lw ss er er)&&(X (Y 0x14074660b612757) ae5 xq eg ec)))&&((X (Y 0x2d829c19d19e2a22e3) tm wg eh dy)&&(ev.all (fun a=>eh.contains a))))&&((X (Y 0x6006827447052ca8e2) iu iu fc ev)&&(X (Y 0x78c8908d1) oj sl fm eu)))))=AB:=by decide +kernel
lemma a9:(((((((((((X (Y 0x24628b0d809a11d85e8a3) wn ml dz eh)&&(X (Y 0x7846050d28566d78dc) kz jh dz ek))&&((X (Y 0x8069821e2612a22e3) rl kz dz dz)&&(X (Y 0x8548957960da11b01c) ul vj dz eb)))&&((X (Y 0x10140d593) s2 lg dy dy)&&(X (Y 0x88084180278478c0cd80e8902922532141967186d9) lw nz dz dy)))&&((fm.all (fun a=>dz.contains a))&&(X (Y 0x9201511681879b89c21e1a12a2) lx jt er eo)))&&(((((dz.all (fun a=>a==gl||fm.contains a))&&([63,4032,fx,gl].all (fun r=>(gl::[63,4032,fx]).contains r)))&&((dz.all (fun a=>a==fx||es.contains a))&&([63,4032,fx].all (fun r=>(fx::[63,4032]).contains r))))&&((dz.all (fun a=>a==4032||fc.contains a))&&([63,4032].all (fun r=>(4032::[63]).contains r))))&&((dz.all (fun a=>a==63||er.contains a))&&(X (Y 0x6027036c419429525601a) vk jo dz eb))))&&(((((X (Y 0x218861a) 956305017 rl dz dz)&&([63,4032,fx].all (fun r=>(4032::[63,fx]).contains r)))&&(([63,fx].all (fun r=>(fx::[63]).contains r))&&(X (Y 0x31e3a03e1422463) ab8 ju dz dz)))&&((g9 ab8 11 14 dz)&&(X (Y 0x440744610352656057) ln my ee dy)))&&((X (Y 0x2802412042c520c0cd0902d17186d969c) rl ln ef ee)&&(X (Y 0x2c044274430860a41a31e3a0422463) rm iu ea dz))))&&(((((X (Y 0x6006827447052ca450) rm rm ef ea)&&(X (Y 0x3a03e1463) yg wh eb eb))&&((X (Y 0x7c704864934b8cd14e74f8590da) ug tn ea eb)&&(X (Y 0x1df2612e3) yj ug ea ea)))&&((et.all (fun a=>ea.contains a))&&(eh.all (fun a=>a==fx||et.contains a))))&&((X (Y 0x7411422c344564774864934b68d44e74f6d9) jm jm ee eh)&&(X (Y 0x3c13823434452476d9) jm jm ef ee))))&&((((((((X (Y 0x2ca5d601809a15c11d8e2) ze oe a5 a5)&&(X (Y 0x31e3a0422463) ox ze a5 a5))&&((X (Y 0xc01426c674870a68b3cc44e5525d4) sy ox a5 a5)&&(X (Y 0x39a3db41c) wx jo a5 a5)))&&((X (Y 0x23083c940a44b61a) tk rl ef ef)&&(X (Y 0x330f495) s2 wx a5 a5)))&&((X (Y 0x6006827442ca31e3a0462) nt lx et er)&&(ew.all (fun a=>dy.contains a))))&&(((((X (Y 0x18818979481549a79b) ri yv ei eb)&&(em.all (fun a=>ei.contains a)))&&((X (Y 0x5c650848b45839a31d31e3a0463) vi kv ex em)&&(X (Y 0x6826037441892ca30f450) nt sh a5 a5)))&&((ea.all (fun a=>a==fz||ej.contains a))&&([gc,fz,gb,gg].all (fun r=>(fz::[gc,gb,gg]).contains r))))&&((ea.all (fun a=>a==gb||ex.contains a))&&([gc,gb,gg].all (fun r=>(gb::[gc,gg]).contains r)))))&&(((((ea.all (fun a=>a==gc||ew.contains a))&&([gc,gg].all (fun r=>(gc::[gg]).contains r)))&&((ea.all (fun a=>a==gg||et.contains a))&&([gg].all (fun r=>(gg::[]).contains r))))&&((X (Y xw) se js ef ea)&&(X (Y 0x5c154358444d759) si me ec ef)))&&((X (Y 0x4c1543584) lf me ec ef)&&(X (Y 0x3e1422463) 14909496 nd a5 a5))))&&(((((eo.all (fun a=>dz.contains a))&&(X (Y 0xc01426c674870a3cc44e) uz vb er er))&&((X (Y 0x481c934b08e04f0910da1db05d) 58254 yg eg eb)&&(X (Y 0x7816024837c76484c988d70e58f8536d4) rv aa9 ed eg)))&&((X (Y 0x7d985b89c) uk lf ez ej)&&(ez.all (fun a=>ed.contains a))))&&((X (Y 0x14244e5d4) nl lg a5 a5)&&(X (Y 0x612653757) lh nl a5 a5)))))&&((((((((X (Y 0x60064170541111d) rf lh a5 a5)&&(X (Y 0x4804c1584) kt rf a5 a5))&&((ed.all (fun a=>a==gl||ez.contains a))&&([gj,fx,gl].all (fun r=>(gl::[gj,fx]).contains r))))&&((ed.all (fun a=>a==fx||ej.contains a))&&([gj,fx].all (fun r=>(fx::[gj]).contains r))))&&((ed.all (fun a=>a==gj||en.contains a))&&(X (Y ac6) mt ja ed ed)))&&(((((X (Y 0x464c934a10c58f0d209821951b39c) se mt eg ed)&&(X (Y 0x1426477486c970a44e5d4) jl se ea eg))&&((es.all (fun a=>ea.contains a))&&(X (Y 0x3e1422463) uz wd dz dz)))&&((eu.all (fun a=>dz.contains a))&&(dz.all (fun a=>a==gj||eu.contains a))))&&(([63,gj,gf,fx].all (fun r=>(gj::[63,gf,fx]).contains r))&&([63,gf,fx].all (fun r=>(fx::[63,gf]).contains r)))))&&((((([63,gf].all (fun r=>(63::[gf]).contains r))&&(dz.all (fun a=>a==gf||eo.contains a)))&&(([gf].all (fun r=>(gf::[]).contains r))&&(X (Y 0x18148330460528d58f7112536d71d925b29c1dd) mt jl ee dz)))&&((X (Y uy) mb mt ee ee)&&(X (Y 0x6cc0ce71211441501a) ny ph ef ei)))&&((X (Y 0x856476c968b39121d) vp yj eg ea)&&(X (Y 0x4807816023044c67c764834a58c88d70e5528536d43d6) ja rh a5 a5))))&&(((((X (Y uy) ll ja a5 a5)&&(X (Y ac6) mb ll a5 a5))&&((X (Y 0x1426477486c944e5d4) sq aa9 ea eg)&&(X (Y 0x443c934a44b4d6) 11182122 po ee eg)))&&((fv.all (fun a=>ee.contains a))&&(eh.all (fun a=>a==gf||fj.contains a))))&&(([gj,gf,fx].all (fun r=>(gf::[gj,fx]).contains r))&&(eh.all (fun a=>a==gj||fv.contains a))))))&&(((((((([gj,fx].all (fun r=>(gj::[fx]).contains r))&&(X (Y 0x20138238368528d40e10f7112531144156d71d929a21b1dd) nv ks ea eh))&&((X (Y 0x4004433043458928d57967d771875b65d) oh ad3 a5 a5)&&(X (Y 0x3cc4500d805915c11d85e8e2) wc oh a5 a5)))&&((X (Y 0x58128370548d18f01061151f2210a26a3) rd wc a5 a5)&&(X (Y 0x60230404664834a0d26d43d639c) vo rd a5 a5)))&&((a5.all (fun a=>a==fx||ea.contains a))&&([63,4032,gj,fx].all (fun r=>(fx::[63,4032,gj]).contains r))))&&(((((a5.all (fun a=>a==4032||eg.contains a))&&([63,4032,gj].all (fun r=>(4032::[63,gj]).contains r)))&&((a5.all (fun a=>a==63||ef.contains a))&&(a5.all (fun a=>a==gj||ee.contains a))))&&((X (Y 0x1816024833046484c934a70e58f51b) vl kp a5 a5)&&(X (Y 0x6006416827442ca4505d615c) 664697319 vl a5 a5)))&&((X (Y 0x5c67488cb5526d485755855a79d6de560563) uf kv ex em)&&(X (Y uy) md nx ej ej))))&&(((((X (Y 0x60018148378474c2cd5cf8d069821951b81c) kv md fh ej)&&(X (Y 0x78684980a51669c) pp li fd eo))&&((X (Y 0x78c80e84f) pp ph ei ei)&&(ei.all (fun a=>a==gl||em.contains a))))&&(([4032,gf,fx,gl].all (fun r=>(gl::[4032,gf,fx]).contains r))&&(ei.all (fun a=>a==gf||fd.contains a))))&&(([4032,gf,fx].all (fun r=>(gf::[4032,fx]).contains r))&&(ei.all (fun a=>a==4032||fh.contains a)))))&&((((([4032,fx].all (fun r=>(4032::[fx]).contains r))&&(ei.all (fun a=>a==fx||ex.contains a)))&&((X (Y 0x31e3a03e1463) pa it ei ei)&&(X (Y ad0) 7456540 vv a5 a5)))&&((X (Y 0x80e84f890) ot 7456540 a5 a5)&&(X (Y 0x6a06e1722) mz ot a5 a5)))&&((fb.all (fun a=>ef.contains a))&&(fb.all (fun a=>ei.contains a))))))=AB:=by decide +kernel
lemma c6:(((((((((((X (Y 0x612653757) jq jv ea ec)&&(X (Y 0x6006417448e2) zq pn ea ef))&&((X (Y 0x7c18028c37841d32142d519675b61c) s9 tu ej ej)&&(X (Y 0x6c664774870b3cc44e4110d805915a11d85e8e08a3) lk wl fk ej)))&&((X (Y 0x2821842c518800a71a61c) mq kr fg ev)&&(X (Y 0x58650848a71811e0a0022) rd ou dz dy)))&&((X (Y 0x6006827442ca5d615c) 630458725 rd eh dz)&&(fg.all (fun a=>eh.contains a))))&&(((((X (Y oy) gz iq fg fg)&&(X (Y 0x45061265375601805915c8e2) wm ly et eo))&&((X (Y 0x2c05c118c48d2d129859911d21e51f0a3) wp wm er et)&&(X (Y 0x15511605775b65d) sk mo ea ea)))&&((X (Y 0x2c05c174429859921e51f6a20a3) ad8 oi eo ej)&&(X (Y 0x10108318c28d20f49859951b) tj lu fc en)))&&(([63,4032,gf,fx].all (fun r=>(fx::[63,4032,gf]).contains r))&&([63,4032,gf].all (fun r=>(4032::[63,gf]).contains r)))))&&((((([63,gf].all (fun r=>(gf::[63]).contains r))&&(X (Y vz) gz iq ef dz))&&((X (Y 0x18160200330464818934a70e30f1936d4015316) mb se ef eb)&&(X (Y 0x7867c784988a) ll mb ef ef)))&&((X (Y 0x78c84f8908d1) kz tk ef ef)&&(X (Y ux) lk mu ef dy)))&&((X (Y 0x3063c940a0120d5116) ny li a5 a5)&&(ef.all (fun a=>a==gc||fq.contains a)))))&&((((([gc,fz,ga,fy,gg].all (fun r=>(gc::[fz,ga,fy,gg]).contains r))&&(ef.all (fun a=>a==fy||er.contains a)))&&(([fz,ga,fy,gg].all (fun r=>(fy::[fz,ga,gg]).contains r))&&(ef.all (fun a=>a==gg||fg.contains a))))&&(([fz,ga,gg].all (fun r=>(gg::[fz,ga]).contains r))&&(ef.all (fun a=>a==ga||fs.contains a))))&&(([fz,ga].all (fun r=>(ga::[fz]).contains r))&&(ef.all (fun a=>a==fz||fk.contains a)))))&&(((((((([fz].all (fun r=>(fz::[]).contains r))&&(X (Y pl) ad1 iz ef ef))&&((ef.all (fun a=>a==gb||fb.contains a))&&([gb].all (fun r=>(gb::[]).contains r))))&&((X (Y vy) nn ky en ep)&&(X (Y 0x18c2cd24f5d3759) ro kn ev en)))&&((X (Y 0x28b59701809a11d8a3) rx kv em em)&&(X (Y 0xc01426c674870a5525d425e2e0722) sj rx ev em)))&&(((((X (Y wu) lm km fv ev)&&(X (Y vy) nn ky ey ey))&&((X (Y 0x60064170240e594) kt lg ee ee)&&(X (Y 0x14244e5d4) nl lg ee ee)))&&((X (Y 0x31e422463) my jh ee ek)&&(X (Y 0x60d01049161265305665775915c3de6df0e2563) nn ir ee dy)))&&((X (Y 0x3495321422463) pt nd a5 a5)&&(ee.all (fun a=>a==gc||ey.contains a)))))&&(((((ee.all (fun a=>a==gg||fv.contains a))&&([fz,ga,fy,gg].all (fun r=>(gg::[fz,ga,fy]).contains r)))&&((ee.all (fun a=>a==fz||en.contains a))&&([fz,ga,fy].all (fun r=>(fz::[ga,fy]).contains r))))&&((ee.all (fun a=>a==fy||eu.contains a))&&([ga,fy].all (fun r=>(fy::[ga]).contains r))))&&((ee.all (fun a=>a==ga||fl.contains a))&&([ga].all (fun r=>(ga::[]).contains r)))))&&(((((X (Y 0xc00856c664770a68b3cc391552517) pd ky fl ey)&&(X (Y 0x4003823433045865084c948a04f71865b) nz ss ey er))&&((X (Y 0x6827036c4214295256) kx jo dz eb)&&(X (Y wt) ss lw dz dz)))&&((X (Y 0x40044330458c5cf49071875b) ad9 ny ee ef)&&(eu.all (fun a=>ee.contains a))))&&((X (Y 0x58c28d7107115522536d63d755819955c6dd51e21f6a23a3) ru ir es eu)&&(X (Y 0x120d5116) kq jt er eo)))))&&((((((((X (Y 0x8578688a80b517) um tb a5 a5)&&(X (Y 0x480543584) jt kq dz dz))&&((X (Y 0x8584988a80b517) zx po ek eg)&&(fm.all (fun a=>ek.contains a))))&&(([63,gf,fx,gl].all (fun r=>(gl::[63,gf,fx]).contains r))&&([63,gf,fx].all (fun r=>(gf::[63,fx]).contains r))))&&((X (Y wt) rc jj dz dz)&&(X (Y xv) rb sr fu es)))&&(((((X (Y 0x40058170248d60e654) nz nz ee dy)&&(X (Y 0x40030134338510c40d10f0912981991db21d) 95703 pb dz dy))&&((X (Y 0x40010128370540d18f6114181191db11d) 318846163 pb ee dy)&&(X (Y 0x40030138210c40d292193214) vb lg dz dy)))&&((X (Y 0x60230404664834a70e) 385970199 yo eu eu)&&(X (Y 0x3806822046853526541d605741871a29c21d) vm ya ee dy)))&&((X (Y 0x4003823043452922141961d771865d) tw ya dz dy)&&(X (Y 0x308530f3914955171d919b29c21d) rh jl dz dz))))&&(((((X (Y 0x5cc48d50f4525d33952d819921b) tz kn ep en)&&(X (Y 0x18c48d0102925931162d85d915c21e51f0a2) wp ly ep en))&&((X (Y 0x3806825046853c66c854a0cb60e4906113526544d6057) sv ox en ep)&&(X (Y 0xc03cc552) 3727374 lg ee ee)))&&((X (Y 0x853c940a38b517) wx po ee eg)&&(X (Y 0x6024833046d43d639c31e3a03e1422) rc jj ee dz)))&&(([gc,fz,gb,ga,fy].all (fun r=>(fz::[gc,gb,ga,fy]).contains r))&&([gc,gb,ga,fy].all (fun r=>(fy::[gc,gb,ga]).contains r)))))&&(((((ee.all (fun a=>a==gb||fu.contains a))&&([gc,gb,ga].all (fun r=>(gb::[gc,ga]).contains r)))&&(([gc,ga].all (fun r=>(gc::[ga]).contains r))&&(X (Y 0x282204594) sg sg ei dz)))&&((X (Y 0x58650848b29259789881a79d11e0a0023) rx kv fb em)&&(X (Y 0x58c28d70e89149819949a79d51e21f4a04a3) ou uh ex em)))&&((X (Y 0x18c48d60e01129859971a11d21e51f7200a3) rd uh ex em)&&(X (Y 0x6006827442ca5d615c8e2) 40358906213 zz fb ex)))))&&((((((((X (Y 0x6006827447052ca5d631e3a0462423) ad7 we ex fb)&&(X (Y 0x5865085c948a54b71875b) sx sx et el))&&((X (Y 0x28040270530860b45a31e3a0422463) rm iu ew ev)&&(X (Y 0x8466c854b8d2754818) it it ea ei)))&&((X (Y 0x31e3a03e1463) pa it ea ea)&&(X (Y 0x78c8cd84f8905d3759) ku nx et ej)))&&((X (Y 0x88058170384c54d6cf7108d85d975b15c) 61083746360 md fj ej)&&(fg.all (fun a=>ef.contains a))))&&(((((fr.all (fun a=>ek.contains a))&&(X (Y 0x8488cb6d475755a) wj ms eh eh))&&((X (Y 0x8d885b79d) ld ld eh dy)&&(X (Y 0x7868488cb6126d475755a) kk nr eh eh)))&&((X (Y 0x34957a1) nf nd a5 a5)&&(eh.all (fun a=>a==gl||fr.contains a))))&&((eh.all (fun a=>a==63||fg.contains a))&&([63,gf,fx].all (fun r=>(63::[gf,fx]).contains r)))))&&(((((X (Y wr) gx gx ea eh)&&(X (Y 0x19e2612a22e3) km gx ea ea))&&((X (Y 0x5d42da25b21d) 11537152 yf eh ei)&&(X (Y 0x2486126d475755a) ro nr eh eh)))&&((X (Y af4) ke mr eb eh)&&(fo.all (fun a=>eb.contains a))))&&((X (Y 0x40238311441529a21b) 83220 xj eg ea)&&(X (Y 0x68e710) 335545620 83220 eg eg))))&&(((((X (Y 0x50858954a09a11b0dc) ti lc eg ec)&&(X (Y 0x7466c970a1520d51162d8) va li a5 a5))&&((eg.all (fun a=>a==ga||fo.contains a))&&([ga,fy,gg].all (fun r=>(ga::[fy,gg]).contains r))))&&((eg.all (fun a=>a==gg||ev.contains a))&&([fy,gg].all (fun r=>(gg::[fy]).contains r))))&&((eg.all (fun a=>a==fy||fc.contains a))&&([fy].all (fun r=>(fy::[]).contains r))))))=AB:=by decide +kernel
lemma c5:(((((((((((X (Y 0x1427486c970a68b5d4) gw gw ea eg)&&(X (Y wu) lm km ea ea))&&((X (Y 0x3063c938a51669c) ph li a5 a5)&&(X (Y 0x3063c940a) tv li a5 a5)))&&((ew.all (fun a=>ea.contains a))&&(X (Y 0x78c80e84f890) jj rc ew ew)))&&((X (Y 0xc02465526de6a0722) mz rx ex em)&&(X (Y 0x58650848a54b2577186dd11e0a00220e3) 494143325 oe a5 a5)))&&(((((X (Y 0x6467c834a61279431671889a41c75e8e0462) oh ou ea dy)&&(X (Y 0x467c810c28d88e0120537940987d981a) 24696063447 xl ef dy))&&((X (Y 0x8c07c18827845c64c758848a75e65f720622) og 24696063447 ek ef)&&(a5.all (fun a=>a==gf||ec.contains a))))&&(([gj,gf,fx,gl].all (fun r=>(gf::[gj,fx,gl]).contains r))&&([gj,fx,gl].all (fun r=>(gj::[fx,gl]).contains r))))&&((a5.all (fun a=>a==gl||ek.contains a))&&([fx,gl].all (fun r=>(gl::[fx]).contains r)))))&&(((((X (Y af5) la ir a5 a5)&&(X (Y 0xc03cc55285e) s3 la a5 a5))&&((X (Y 0x1df2612a22e3) vs s3 a5 a5)&&(X (Y 0x856476c970a68b391517) pd vs a5 a5)))&&((X (Y 0x18160248378428d70e58f8902536d485621981c) uj pd a5 a5)&&([gc,gb,ga,fy].all (fun r=>(gb::[gc,ga,fy]).contains r))))&&(([gc,ga,fy].all (fun r=>(gc::[ga,fy]).contains r))&&(ea.all (fun a=>a==fy||es.contains a)))))&&(((((ea.all (fun a=>a==ga||el.contains a))&&(X (Y wt) sr ij ea ea))&&(([gc,gb,ga,fy,gg].all (fun r=>(gc::[gb,ga,fy,gg]).contains r))&&([gb,ga,fy,gg].all (fun r=>(fy::[gb,ga,gg]).contains r))))&&(([gb,ga,gg].all (fun r=>(gg::[gb,ga]).contains r))&&([gb,ga].all (fun r=>(ga::[gb]).contains r))))&&((X (Y 0x48318460558970b6d7) km km es ev)&&(X (Y ac2) gx km es es))))&&((((((((X (Y 0x74c60d6cf458759) yk vq ea ee)&&(X (Y 0x4805c154344d759) vh lu eh ed))&&((X (Y 0x5c18c354d84f8d15938951175997db11d) mj sq ed ea)&&(X (Y 0x6416037447054955d61df1a12e22a3) wv mj ed ed)))&&((X (Y 0x5817022834c76484c948d60e18f51951b) 391906752 vp ed eg)&&(X (Y 0x3c66c78480ca54b3526537d40566574587598da15c) 45812981802 ad5 et ej)))&&((X (Y 0x5cc8cd74f793615859) gy gy ec dy)&&(X (Y 0x60d78f4917538d57db) gy gy eh ec)))&&(((((et.all (fun a=>eh.contains a))&&(X (Y 0x4c664704834b5586d90da3dd5de3df160463) sq s9 el ej))&&((X (Y 0x3063c940a34b4d765d) nx pu el el)&&(X (Y 0x530d5116) me lf ej ej)))&&((X (Y 0x7c18838448c56537156d6757) zd mj ed ed)&&(X (Y 0x8477887c98cb0cd00e04f1516d961a) s7 tn ed eb)))&&((X (Y 0x44074160d3de6df0e3) pb wm fk et)&&(X (Y 0x30f4506536157567d979b8dc) jq lf ez ej))))&&(((((X (Y 0x330f) 143395 172074 ed ed)&&([63,gj,fx,gl].all (fun r=>(gl::[63,gj,fx]).contains r)))&&(([63,gj,fx].all (fun r=>(gj::[63,fx]).contains r))&&(ed.all (fun a=>a==63||fk.contains a))))&&((X (Y 0x60064174470545019e1df2e22a3) mx gz ea ef)&&(X (Y ac3) gz mx ea ea)))&&((X (Y 0x31e3e1422463) xz ku a5 a5)&&(X (Y 0x60230404664834a70e0d26d43d6) md vv a5 a5))))&&(((((X (Y 0x4407418c360d78f7db) ji ji ea ed)&&(X (Y 0x4505d67d985b8dc) s8 lf ez ej))&&(([fx,gl].all (fun r=>(fx::[gl]).contains r))&&(X (Y 0x70d58f8916d38577dd) jc jc ea ed)))&&((fr.all (fun a=>eh.contains a))&&(X (Y 0x8cd5cf8537d985b) wi vr ek ed)))&&((X (Y 0x78c8cd84f759) ld vq ek ee)&&(X (Y 0x5cc54d4cf4528d88597db) s8 kn eb ed)))))&&((((((((ft.all (fun a=>ek.contains a))&&(ft.all (fun a=>eb.contains a)))&&((ek.all (fun a=>a==gc||fe.contains a))&&([gc,fz,ga,gg].all (fun r=>(gc::[fz,ga,gg]).contains r))))&&((ek.all (fun a=>a==ga||ft.contains a))&&([fz,ga,gg].all (fun r=>(ga::[fz,gg]).contains r))))&&((ek.all (fun a=>a==fz||ez.contains a))&&([fz,gg].all (fun r=>(fz::[gg]).contains r))))&&(((((ek.all (fun a=>a==gg||fr.contains a))&&(X (Y 0x5cc8cd74f793615859) gy gy ed ek))&&((X (Y 0x60d78f4917538d57db) gy gy ea ed)&&([gc,fz,ga,fy,gg].all (fun r=>(fz::[gc,ga,fy,gg]).contains r))))&&(([gc,ga,fy,gg].all (fun r=>(gc::[ga,fy,gg]).contains r))&&(X (Y pl) iw gq ea ea)))&&((X (Y 0x7486c970a68b5d4) ke ke fj fd)&&(X (Y ac2) gx km fr ev))))&&(((((X (Y 0x6006827447052ca8e2) iu iu eh dz)&&(X (Y 0x1427486c970a5d42da) sj mz a5 a5))&&(([63,4032,gf,fx].all (fun r=>(gf::[63,4032,fx]).contains r))&&(eh.all (fun a=>a==4032||ev.contains a))))&&((X (Y 0xc0246552) po tb a5 a5)&&(X (Y 0x6827036c450858954a) lc ti eb dz)))&&((X (Y 0x7486c968a5d45d68da85b81c) 47994372096 lc eb eb)&&(X (Y 0x2ca5d681a85b8dc) 47256177408 lc eb eb))))&&(((((X (Y 0x6c854b7546201a14a3) mr ol eg eb)&&(X (Y af4) ke mr ec eg))&&((a5.all (fun a=>a==gb||ei.contains a))&&([63,4032,gf,fx,gb,ga,fy,gg].all (fun r=>(gb::[63,4032,gf,fx,ga,fy,gg]).contains r))))&&(([63,4032,gf,fx,ga,fy,gg].all (fun r=>(63::[4032,gf,fx,ga,fy,gg]).contains r))&&([4032,gf,fx,ga,fy,gg].all (fun r=>(gf::[4032,fx,ga,fy,gg]).contains r))))&&(([4032,fx,ga,fy,gg].all (fun r=>(fx::[4032,ga,fy,gg]).contains r))&&([4032,ga,fy,gg].all (fun r=>(4032::[ga,fy,gg]).contains r))))))&&((((((((a5.all (fun a=>a==fy||dz.contains a))&&([ga,fy,gg].all (fun r=>(fy::[ga,gg]).contains r)))&&((a5.all (fun a=>a==ga||eb.contains a))&&([ga,gg].all (fun r=>(ga::[gg]).contains r))))&&((a5.all (fun a=>a==gg||eh.contains a))&&([63,4032,gf,fx,gl].all (fun r=>(gl::[63,4032,gf,fx]).contains r))))&&(([63,4032,gf,fx].all (fun r=>(4032::[63,gf,fx]).contains r))&&(X (Y 0x31e3a03e1422463) io jf eh eh)))&&(((((fj.all (fun a=>eh.contains a))&&(X (Y 0x40058170228348d60e18f4525d37542d575921b) 903306560 sv ep en))&&((X (Y 0x48018130460550620738a68b58c38d7115522533d66d7) ru ky eo ey)&&(X (Y 0x4405c11422c33cc54d2ce24f4125931142952d811915a21b) 15978300 sv fa en)))&&((X (Y 0x7006c168360558c54d50f49189285381579729825921b19d) uj nn ec ee)&&(X (Y wt) ru uj ec ec)))&&((fk.all (fun a=>ef.contains a))&&(X (Y 0x1408d87d989c79d) oi oi ez ej))))&&(((((X (Y 0x12053116) 20719939603 ly en en)&&(X (Y 0x10804914b88e7cf8d171a65b) zg yg ed eb))&&((X (Y 0x60048378460571859b89c79d5e18e2) jh kz ec eb)&&(X (Y 0x31e422463) my jh ec ec)))&&((X (Y 0x440744610352656057) ln my ed ec)&&([63,gj,fx,gl].all (fun r=>(gj::[63,fx,gl]).contains r))))&&(([63,fx,gl].all (fun r=>(gl::[63,fx]).contains r))&&(X (Y 0x2c05c174418c48d6102d129859921e51f6a20a3) iq gz ec ed))))&&(((((X (Y 0x31e3a0422) py ry ec ec)&&(X (Y 0x3cc38d55251325e21f2e3) 11717376 jv ec ec))&&((X (Y 0x50938a68b3d66d745c) nm ke ec eb)&&(X (Y wr) gx gx ef dy)))&&((fs.all (fun a=>ef.contains a))&&(X (Y 0x8808418c358c54d5cf7186d975b) pm lu fa en)))&&((X (Y 0x58c54d5cf4908928538d57967186d975b) ku nx el ej)&&(X (Y 0x84988a8cb) nd po ek eg)))))=AB:=by decide +kernel
lemma c8:(((((((((((X (Y 0x8838448c57156d6757) pm pv eb dz)&&(eb.all (fun a=>a==gl||ft.contains a)))&&((eb.all (fun a=>a==gf||fa.contains a))&&(X (Y 0x4831846052566d72dc19e2612a22e3) km gx ec eb)))&&((X (Y wu) lm km ec ec)&&(ec.all (fun a=>a==ga||fa.contains a))))&&(([gc,gb,ga,fy,gg].all (fun r=>(ga::[gc,gb,fy,gg]).contains r))&&(ec.all (fun a=>a==fy||eo.contains a))))&&((((([gc,gb,fy,gg].all (fun r=>(fy::[gc,gb,gg]).contains r))&&(ec.all (fun a=>a==gb||fd.contains a)))&&((ec.all (fun a=>a==gc||ep.contains a))&&(ec.all (fun a=>a==gg||fj.contains a))))&&((X (Y 0x8467c778888b5584d949a59d6de4df560723) rv s9 ff ej)&&(X (Y 0x70d58f8916d38577dd) jc jc ec eb)))&&((X (Y 0x40058188370548d78f6116125d38d57577597db) ir nn ff ej)&&(ff.all (fun a=>ec.contains a)))))&&(((((ff.all (fun a=>ed.contains a))&&(X (Y pl) 1005567680 od ff ff))&&((X (Y ad0) vs ky fa ep)&&(X (Y 0x3063c938a34b5164d769c65d) ty pu el el)))&&((X (Y 0x466476484c934a10c70d70e58f0d26d36d41587592da5db45c) 988524218 ts fj el)&&(X (Y ac6) mt ja eo eo)))&&((X (Y 0x1c84d435a3db41c) sf lc ec ec)&&(X (Y 0x4804c15c42ca450) rg rn ec ef))))&&(((((X (Y 0x19e1df2612e3) pw gy ec ec)&&(X (Y 0x4804c1543584) mt mb ec ef))&&((X (Y 0x70d58f2916d32571dd1df2612a22e3) oz jc ec eb)&&(ed.all (fun a=>a==gf||ff.contains a))))&&((er.all (fun a=>ef.contains a))&&(X (Y 0x2c05c174420650768a08b20c48d610091698599) iq mx eg dy)))&&((fh.all (fun a=>eg.contains a))&&(ei.all (fun a=>a==63||fb.contains a)))))&&((((((((X (Y oy) gz iq ek ei)&&([63,gj,fx,gl,fz].all (fun r=>(gl::[63,gj,fx,fz]).contains r)))&&((a5.all (fun a=>a==fz||ed.contains a))&&([63,gj,fx,fz].all (fun r=>(fz::[63,gj,fx]).contains r))))&&(([63,gj,gf,fx,gl,fz].all (fun r=>(gj::[63,gf,fx,gl,fz]).contains r))&&([63,gf,fx,gl,fz].all (fun r=>(gl::[63,gf,fx,fz]).contains r))))&&(([63,gf,fx,fz].all (fun r=>(gf::[63,fx,fz]).contains r))&&([63,fx,fz].all (fun r=>(fx::[63,fz]).contains r))))&&((((([63,fz].all (fun r=>(63::[fz]).contains r))&&(X (Y 0x8020138520634b10c28d411) ad6 ag0 a5 a5))&&((X (Y 0x14264774870a44e) yd ad6 a5 a5)&&([63,gj,gf,fx,gl,gc,fz,fy].all (fun r=>(gl::[63,gj,gf,fx,gc,fz,fy]).contains r))))&&(([63,gj,gf,fx,gc,fz,fy].all (fun r=>(gf::[63,gj,fx,gc,fz,fy]).contains r))&&([63,gj,fx,gc,fz,fy].all (fun r=>(fx::[63,gj,gc,fz,fy]).contains r))))&&(([63,gj,gc,fz,fy].all (fun r=>(gj::[63,gc,fz,fy]).contains r))&&([63,gc,fz,fy].all (fun r=>(63::[gc,fz,fy]).contains r)))))&&(((((a5.all (fun a=>a==gc||dy.contains a))&&([gc,fz,fy].all (fun r=>(gc::[fz,fy]).contains r)))&&(([fz,fy].all (fun r=>(fy::[fz]).contains r))&&(X (Y ac5) vc gu a5 a5)))&&((X (Y 0x2ca4505d6) te sf a5 a5)&&(ec.all (fun a=>a==fz||ff.contains a))))&&((X (Y 0x6416826037441892ca30f4504955d6) js se eg eg)&&(X (Y 0x3cc4505525d60d805915c85e8e2) 45108338730 ly en en))))&&(((((X (Y 0x5864c75c854b8987d98da85d11e05f1600e3) mj s9 ez ej)&&([63,gj,gf,fx,gl].all (fun r=>(gf::[63,gj,fx,gl]).contains r)))&&((X (Y 0x18148330460528d58f7112536d71d925b29c1dd21f5213a26a3) ts jg eg ed)&&(X (Y 0x2d521625775b69c) sp mo ea ea)))&&((X (Y 0x1426477486c944e) 704815146 58254 ea eg)&&(X (Y 0x2466c73c80ca3cc68d0902d875945a15c) 738380588 tw et ej)))&&((X (Y 0x1c664704834a04c68d08e0902d875915a45c) 637692326 tw et ej)&&(X (Y 0x1426477486c968b44e) jm jm fh et)))))&&((((((((X (Y 0x20468570b0541d6657) 905973174 ad8 fp eo)&&(X (Y 0x4033c43452952561d73db41c05d) yy pv eb dz))&&((fo.all (fun a=>eg.contains a))&&(X (Y 0x7414421432c570d40e10f2916d31142d525771a75b1dd) ad2 ks eg eh)))&&(([fz,gb,ga,fy,gg].all (fun r=>(ga::[fz,gb,fy,gg]).contains r))&&([fz,gb,fy,gg].all (fun r=>(fy::[fz,gb,gg]).contains r))))&&(([fz,gb,gg].all (fun r=>(gg::[fz,gb]).contains r))&&(eg.all (fun a=>a==fz||fp.contains a))))&&((((([fz,gb].all (fun r=>(fz::[gb]).contains r))&&(eg.all (fun a=>a==gb||fh.contains a)))&&((X (Y 0x1402d81d929c19d19e1df2a22e3) 855641331 oi fp ej)&&(X (Y 0x1420035d44951d92da19b29c) 13372659 tu fp ej)))&&((X (Y 0x5c64c758848b4984d929a5dd5de4df7204a3) wv s9 fp ej)&&(X (Y ac3) rq yc ez fp)))&&((X (Y uy) ll ja ed ed)&&(X (Y 0x4003c13433044457186d9) kl kl ed eb))))&&((((([63,gj,gf,fx,gl].all (fun r=>(gj::[63,gf,fx,gl]).contains r))&&(X (Y 0x8807c1784) pn pn ek ef))&&((X (Y 0x7d38958567d985b89c) 27924103168 pe ek ec)&&(X (Y 0x378988a8cb495) nf po ek eg)))&&(([gc,fz,ga,fy,gg].all (fun r=>(gg::[gc,fz,ga,fy]).contains r))&&([gc,fz,ga,fy].all (fun r=>(gc::[fz,ga,fy]).contains r))))&&((ek.all (fun a=>a==fy||fm.contains a))&&([fz,ga,fy].all (fun r=>(fy::[fz,ga]).contains r)))))&&(((((X (Y pl) iw gq eg ek)&&(X (Y pl) iw gq ed ed))&&((X (Y xv) rb sr ei ea)&&(X (Y 0x1426477486c968b44e) jm jm ei eh)))&&((X (Y 0x209053095116) 1430 af7 dz dz)&&(X (Y 0x64604871211475e160) sk ri dz ec)))&&((X (Y 0x3a0422463) 872631604 ub dz dz)&&(X (Y 0x1c12822042c540e71a) kf kf ei dz)))))&&((((((((fu.all (fun a=>ei.contains a))&&(fu.all (fun a=>ee.contains a)))&&(([63,4032,gj,fx].all (fun r=>(4032::[63,gj,fx]).contains r))&&(ei.all (fun a=>a==gj||fu.contains a))))&&((X (Y 0x50848b19739a31d) 1331520 ms ei ei)&&(fh.all (fun a=>ei.contains a))))&&((X (Y 0x318930f495) ky vs a5 a5)&&(X (Y 0x330f1df1a12a22e3) af9 wc a5 a5)))&&((((([gc,fz,gb,fy].all (fun r=>(gb::[gc,fz,fy]).contains r))&&(eg.all (fun a=>a==gc||fw.contains a)))&&(([fz,fy].all (fun r=>(fz::[fy]).contains r))&&([4032,gc,fy].all (fun r=>(gc::[4032,fy]).contains r))))&&(([4032,gj,gc,gb,fy].all (fun r=>(gc::[4032,gj,gb,fy]).contains r))&&([4032,gj,gb,fy].all (fun r=>(gb::[4032,gj,fy]).contains r))))&&((fq.all (fun a=>dy.contains a))&&(fk.all (fun a=>ed.contains a)))))&&((((([4032,gj,gf,gc,fz,gb,fy].all (fun r=>(fz::[4032,gj,gf,gc,gb,fy]).contains r))&&([4032,gj,gf,gc,gb,fy].all (fun r=>(gc::[4032,gj,gf,gb,fy]).contains r)))&&((X (Y 0x5c650848b45839a31d) tz nr a5 a5)&&([63,4032,gj,gf,gc,gb,fy].all (fun r=>(gc::[63,4032,gj,gf,gb,fy]).contains r))))&&(([63,4032,gj,gf,gb,fy].all (fun r=>(63::[4032,gj,gf,gb,fy]).contains r))&&([4032,gj,gf,gb,fy].all (fun r=>(gb::[4032,gj,gf,fy]).contains r))))&&(([4032,gj,gf,fy].all (fun r=>(gf::[4032,gj,fy]).contains r))&&([4032,gj,fy].all (fun r=>(gj::[4032,fy]).contains r)))))&&((((([4032,fy].all (fun r=>(4032::[fy]).contains r))&&(X (Y ad0) xu ik a5 a5))&&((X (Y 0x1426477486c970a68b44e5d4) ab6 xu a5 a5)&&(X (Y 0x6416826037447051892ca30f4504955d6) ad4 xu a5 a5)))&&((X (Y 0x3cc4505525d625e1df2e2) te kg eb dy)&&(X (Y 0x38d513) 3461120 xt ei ed)))&&((X (Y 0x50c54e5cf5525d4455) 11714560 3461120 eb ei)&&(X (Y 0x50c54d4cf3926986d9) 238608384 kn eb ed)))))=AB:=by decide +kernel
lemma d6:((((((((((X (Y 0x3a03e1463) nm ol eb eb)&&((fl.all (fun a=>eb.contains a))&&(X (Y 0x6477486c968b44e5d4) sn sn el fo)))&&(X (Y 0x39a3db41c) 7456512 lc eb eb))&&((X (Y 0x4033c44457156d6757) si pv eb dz)&&(eb.all (fun a=>a==4032||fo.contains a))))&&(((([4032,gj,gf,fx].all (fun r=>(4032::[gj,gf,fx]).contains r))&&((X (Y 0x6006827442ca4505d6) vi vv a5 a5)&&(X (Y 0x19e1df2e3) lq jq a5 a5)))&&(X (Y 0x4804c154350439069c) ty md a5 a5))&&((X (Y ac5) mx gz a5 a5)&&(X (Y pl) iw gq a5 a5))))&&((((X (Y 0x58650854b29225789881a85d11e0a00e3) ot kv fb em)&&((X (Y 0x10c28d58f8900d225385609821951b81c) ot nx fh ej)&&([63,fx].all (fun r=>(63::[fx]).contains r))))&&(X (Y 0x6024833040466484c934a6d43d639c31e3a03e1422) rb ij ea ei))&&(([63,4032,gj,gf,fx,gc,fz,gb,ga,fy].all (fun r=>(fy::[63,4032,gj,gf,fx,gc,fz,gb,ga]).contains r))&&([63,4032,gj,gf,fx,gc,fz,gb,ga].all (fun r=>(ga::[63,4032,gj,gf,fx,gc,fz,gb]).contains r)))))&&(((([63,4032,gj,gf,fx,gc,fz,gb].all (fun r=>(gc::[63,4032,gj,gf,fx,fz,gb]).contains r))&&(([63,4032,gj,gf,fx,fz,gb].all (fun r=>(fz::[63,4032,gj,gf,fx,gb]).contains r))&&([63,4032,gj,gf,fx,gb].all (fun r=>(gb::[63,4032,gj,gf,fx]).contains r))))&&(([63,4032,gj,gf,fx].all (fun r=>(4032::[63,gj,gf,fx]).contains r))&&(X (Y 0x8466c854b8d2754818) uf kv ew em)))&&((X (Y 0x8128d579685769875b69c51e822) uf ku fe eo)&&(fw.all (fun a=>eg.contains a)))))&&(((((((X (Y 0x5c650848b8d881a79d) 40358903808 ml dy eh)&&((X (Y 0x5085c948a54b19675b61c) mr ke dy dz)&&(dy.all (fun a=>a==4032||fw.contains a))))&&([4032,fx,gl].all (fun r=>(4032::[fx,gl]).contains r)))&&((X (Y 0x3c66c854b45275439831e3a03e1463) pa it ee dy)&&(X (Y 0x7466c764960b5cc54d4cf491) pw pw ee ec)))&&((((X (Y 0x19e1df2612e3) pw gy ed ed)&&((X (Y 0x19e2612e3) ro kk a5 a5)&&([4032,gj,gf,fx,gc,fz,gb,ga,gg].all (fun r=>(gg::[4032,gj,gf,fx,gc,fz,gb,ga]).contains r))))&&(([4032,gj,gf,fx,gc,fz,gb,ga].all (fun r=>(gc::[4032,gj,gf,fx,fz,gb,ga]).contains r))&&([4032,gj,gf,fx,fz,gb,ga].all (fun r=>(fz::[4032,gj,gf,fx,gb,ga]).contains r))))&&(([4032,gj,gf,fx,gb,ga].all (fun r=>(gb::[4032,gj,gf,fx,ga]).contains r))&&([4032,gj,gf,fx,ga].all (fun r=>(ga::[4032,gj,gf,fx]).contains r)))))&&(((([4032,gj,gf,fx].all (fun r=>(gf::[4032,gj,fx]).contains r))&&(([4032,gj,fx].all (fun r=>(gj::[4032,fx]).contains r))&&([4032,fx].all (fun r=>(fx::[4032]).contains r))))&&([4032].all (fun r=>(4032::[]).contains r)))&&(([4032,gc,gb,ga].all (fun r=>(ga::[4032,gc,gb]).contains r))&&(X (Y 0x5525d60d805915c11d85e8e2) mj og a5 a5))))&&((((X (Y 0x8551765f6e17226a3) tu mj a5 a5)&&((X (Y 0x6416827036c41d3214295256) ae6 tu a5 a5)&&([63,4032,gj,fx].all (fun r=>(63::[4032,gj,fx]).contains r))))&&(([63,4032,gj,fx,gb,ga].all (fun r=>(fx::[63,4032,gj,gb,ga]).contains r))&&([63,4032,gj,gb,ga].all (fun r=>(gj::[63,4032,gb,ga]).contains r))))&&(([63,4032,gb,ga].all (fun r=>(4032::[63,gb,ga]).contains r))&&([63,gb,ga].all (fun r=>(63::[gb,ga]).contains r))))))&&((((((([63,4032,gj,fx,gc,fz,gb,ga,fy,gg].all (fun r=>(gg::[63,4032,gj,fx,gc,fz,gb,ga,fy]).contains r))&&(([63,4032,gj,fx,gc,fz,gb,ga,fy].all (fun r=>(fy::[63,4032,gj,fx,gc,fz,gb,ga]).contains r))&&([63,4032,gj,fx,gc,fz,gb,ga].all (fun r=>(fz::[63,4032,gj,fx,gc,gb,ga]).contains r))))&&([63,4032,gj,fx,gc,gb,ga].all (fun r=>(ga::[63,4032,gj,fx,gc,gb]).contains r)))&&(([63,4032,gj,fx,gc,gb].all (fun r=>(63::[4032,gj,fx,gc,gb]).contains r))&&([4032,gj,fx,gc,gb].all (fun r=>(gj::[4032,fx,gc,gb]).contains r))))&&(((([4032,fx,gc,gb].all (fun r=>(fx::[4032,gc,gb]).contains r))&&(([4032,gc,gb].all (fun r=>(4032::[gc,gb]).contains r))&&([gc,gb].all (fun r=>(gc::[gb]).contains r))))&&([63,4032,gj,gf,fx,gc,fz,gb,ga,fy,gg].all (fun r=>(ga::[63,4032,gj,gf,fx,gc,fz,gb,fy,gg]).contains r)))&&(([63,4032,gj,gf,fx,gc,fz,gb,fy,gg].all (fun r=>(gb::[63,4032,gj,gf,fx,gc,fz,fy,gg]).contains r))&&([63,4032,gj,gf,fx,gc,fz,fy,gg].all (fun r=>(gc::[63,4032,gj,gf,fx,fz,fy,gg]).contains r)))))&&(((([63,4032,gj,gf,fx,fz,fy,gg].all (fun r=>(gg::[63,4032,gj,gf,fx,fz,fy]).contains r))&&(([63,4032,gj,gf,fx,fz,fy].all (fun r=>(fy::[63,4032,gj,gf,fx,fz]).contains r))&&([63,4032,gj,gf,fx,fz].all (fun r=>(fz::[63,4032,gj,gf,fx]).contains r))))&&(g9 ia 13 14 fh))&&((g9 ad7 11 14 ex)&&(g9 we 11 14 fb))))&&((((X (Y 0x6027840d26d485681c) os ta ek dz)&&((em.all (fun a=>ek.contains a))&&(X (Y 0x24628b5525970d805909a11d85e8a3) 32220120990 wk em em)))&&((X (Y 0x2463cc55285e) zv nh em em)&&(X (Y 0x2ca4505d68e2) 49404373888 zv em em)))&&((X (Y 0x248378460578858988a70b61a5db8dc020521022623) 57811402805 ua ek dz)&&(X (Y 0x3cc4110d805909a11d85e8a3) zw uh em em)))))&&(((((((X (Y 0x330f7a1) 24696156183 zw em em)&&((X (Y 0x3cc0d805909a85e) aa0 so em em)&&(g9 rb 11 14 fu)))&&(g9 ke 9 14 fd))&&((g9 ia 13 14 ei)&&(g9 km 10 14 ev)))&&((((g9 sx 10 14 et)&&((g9 gz 10 14 fg)&&(g9 gx 10 14 fr)))&&((g9 lm 10 14 fv)&&(g9 ke 9 14 fj)))&&((g9 jf 12 14 eh)&&(g9 yc 10 14 fp))))&&((((g9 wl 10 14 ej)&&((g9 lk 10 14 fk)&&(g9 rq 10 14 ez)))&&(g9 nn 10 14 en))&&((g9 od 11 14 ff)&&(g9 gq 12 14 ed))))&&((((g9 iw 12 14 eg)&&((g9 ia 13 14 ea)&&(g9 iz 11 14 ef)))&&((g9 gq 12 14 ek)&&(g9 je 11 14 ee)))&&((g9 ia 13 14 ec)&&(g9 ia 13 14 (B 4095))))))=AB:=by decide +kernel
lemma j9:((((((((d7 lz wz 69208064 xm 0 0 7 gV)&&(d7 12483 4290 8193 255 0 0 4 gW))&&((d7 af7 4719232 2098176 255 0 0 4 gX)&&(d7 ti 5243664 2098188 mw 32 33 6 fR)))&&((d7 ke ae3 ae9 iv ig 0x22924921 9 fS)&&(d7 xq 8388672 264225 255 0 0 4 fT)))&&((d7 ly ab2 L8 jx 2080 2147 8 fU)&&(d7 lf 172523520 270606336 mw 32 33 6 fV)))&&(((((d7 nx 172527616 287645696 jx 2080 2145 8 fW)&&(d7 sx 684720960 354683904 oc ip 0x8a1865 10 fX))&&((d7 vj 139460608 337641472 511 0 0 4 fY)&&(d7 jo 139460624 af0 mw 32 33 6 fZ)))&&((d7 kn 168333312 19144704 mw iy 0x228a2 7 gA)&&(d7 pb ae1 16916521 jx 32 32 8 gB)))&&((d7 jt 9802088448 17467441152 mw 0 0 7 gD)&&(d7 xd 570429888 84043776 jx iy 0x218e3 8 gE))))&&(((((d7 tj 5243216 263173 mw 0 0 5 gF)&&(d7 pd 173572114 337731596 gp jr 0x964862963 10 gG))&&((d7 oz 717783680 270740480 gk ip 0x8a28a2 10 Os)&&(d7 xl 35131840 84172800 iv 32 32 7 Ot)))&&((d7 ou 1078985024 21827421184 iv 32 32 7 Ov)&&(d7 wq aa2 16785417 mh iy 0x228a0 7 Ox)))&&((d7 nh ab3 L0 gk ig 0x238628a2 9 Oy)&&(d7 jz 1623195648 zk mw 0 0 5 Oz))))&&(((((d7 ku aa5 zj jx ip 0x861861 7 Pa)&&(d7 oe ab4 zf gk jb 0x238a4921862 9 Pb))&&((d7 kz 10334765072 51824820265 iv 32 33 7 Pf)&&(d7 vx vg 352542765 ag1 32 32 10 Ph)))&&((d7 aa8 5767634 263173 mh 32 32 6 Pi)&&(d7 rh 5771730 353285 gk ip 0x8a2821 8 Pj)))&&((d7 sl 536875024 285409313 xm 0 0 7 Pl)&&(d7 ky 13111506 470049 gp jr 0x9658a28e3 10 Po))))=AB:=by decide +kernel
lemma k4:((((((((d7 ky 13111506 470049 gp ip 0x9238a2 10 Pr)&&(d7 ln 570429458 285417505 iv iy 0x21863 8 Pu))&&((d7 yl 580387264 84150272 mh 32 34 7 Qc)&&(d7 km ae4 af2 gk ip 0x8e58e2 10 Qh)))&&((d7 ss 134255440 352404493 gk ip 0x8a28a2 10 Qj)&&(d7 ub 536871184 56170122276 0x7ffffff 0 0 6 Qo)))&&((d7 ua 9261024016 56170122284 ic ip 0x8228a2 9 Qp)&&(d7 os 9797894160 21827158029 mh 32 32 7 Qq)))&&(((((d7 nz 39325714 352673797 gk ig ac4 9 Qr)&&(d7 wh 9261024000 38721816576 mw 0 0 5 Qz))&&((d7 tn 704676736 67266560 iv 32 33 7 Ra)&&(d7 oe ab4 zf gk iy 0x22822 8 Rd)))&&((d7 ab7 684757008 354893869 ib ig 0x24864921 10 Re)&&(d7 kv 1620050240 zo jx 2080 2274 8 Rg)))&&((d7 sc 11979493376 19144704 mh 32 32 8 Rm)&&(d7 aa9 1606530 2121740 iv 32 33 7 Rp))))&&(((((d7 ad3 683671568 287572009 iv 0 0 6 Sc)&&(d7 tu 173539346 af0 iv 2080 2275 8 Sk))&&((d7 wl 3791655360 38738749440 gp jd 0x8618e5965963 10 Sl)&&(d7 oi 3791650834 51824820257 jx 2080 2275 8 Su)))&&((d7 km ae4 af2 gk iy xn 10 Te)&&(d7 ta 1078984720 21827420165 mh 32 32 6 Tm)))&&((d7 sr 139498320 354763789 gm jd 0x9218618e4925 11 Tr)&&(d7 pb ae1 16916521 jx 32 32 7 Tt))))&&(((((d7 yo 4432 352404485 mh 32 32 7 Tu)&&(d7 ya 550502416 352583717 iv 0 0 6 Tv))&&((d7 ae7 33558994 352412677 gk jb 0x228a1861863 9 Tw)&&(d7 vl 39326162 352674821 gi jb 0x248618619a4 11 Ty)))&&((d7 ly ab2 L8 jx 2080 2147 8 Ua)&&(d7 ox 13635920 478245 gk ig 0x218a3962 10 Ub)))&&((d7 so 3254784000 4378877952 mw 0 0 5 Uf)&&(d7 uh 3791654912 38738747392 iv 32 33 7 Ug))))=AB:=by decide +kernel
lemma k5:((((((((d7 zz 1078985040 21827421189 vt 2080 2145 9 Uh)&&(d7 we 1624244560 56187161637 ib jr 0x8658a69a3 11 Ui))&&((d7 mr 680526656 86247424 iv ip 0x8618e3 8 Uv)&&(d7 rc 139497488 354762765 ic ig 0x238e28a3 9 Va)))&&((d7 og 3804758016 zk iv 32 32 6 Vh)&&(d7 ad5 584581568 352586752 vt ip 0x861864 9 Vm)))&&((d7 zm 12524752898 34379014185 gm jd 0x8619229a6926 11 Vn)&&(d7 lk 11442094098 51808247848 gp ip 0x862921 9 Vs)))&&(((((d7 od aa1 zi gm jb 0x208628a5962 10 Wh)&&(d7 ke ae3 ae9 iv 2080 2209 7 Wt))&&((d7 ol ab0 zp iv 32 32 8 Wv)&&(d7 ol ab0 zp iv ip 0x8618e2 8 Ww)))&&((d7 lz wz 69208064 xm 0 0 5 Wy)&&(d7 ye wz 69208108 jx 32 32 6 Wz)))&&((d7 nn 713592834 19275817 gp ip 0x8638a2 9 Xq)&&(d7 od aa1 zi gm jy 0x268618649268a6 11 Xr))))&&(((((d7 ts 173577152 354771968 gm jr 0x8a59a2862 11 Xu)&&(d7 mx 570429650 285420577 gk ig 0x22924822 9 Yi))&&((d7 ag0 4290 141345 mw 0 0 4 Yr)&&(d7 tw 33558976 352412672 iv 32 34 7 Zb)))&&((d7 nv af3 af1 gp ip 0x8e3862 9 It)&&(d7 yc 583532754 285477921 gk iy 0x21861 10 Ja)))&&((d7 rq 3804758034 ud gk iy 0x21920 9 Ji)&&(d7 ri 1074790720 4295229440 255 0 0 4 Jr))))&&(((((d7 nv af3 af1 gp ip 0x8e2862 8 Jt)&&(d7 sn ae0 69363712 ic ig 0x218e58a3 10 Ko))&&((d7 sn ae0 69363712 ic 32 32 10 Kq)&&(d7 ku aa5 zj jx 32 32 8 Lr)))&&((d7 lw 9797894992 21827159053 gk 2080 2209 8 Nc)&&(d7 wk 3801612736 zo ic 32 32 9 Nd)))&&((d7 nh ab3 L0 gk 2080 2211 8 Nf)&&(d7 wo 9797894144 4378853389 xm 0 0 4 Ng))))=AB:=by decide +kernel
lemma W9:((((d7 zy 3254784018 21827248133 ic 32 32 8 Nh)&&(d7 St aa2 4378877965 gp iy 0x228e2 8 Ni))&&(d7 zu 11978969106 21827248141 gm jb 0x248a1864963 10 Nj))&&(d7 zt 11984737216 21829608448 gr ig 0x22965922 11 Nk))=AB:=by decide +kernel
lemma b5:((((((((i6 mu 39326144 ae8 gp)&&(i6 ja uu ur gk))&&((i6 js xe xr gk)&&(i6 kl vg yr oc)))&&((i6 d4 tc wf il)&&(i6 iq ra re gk)))&&((i6 gu ko kd gi)&&(i6 jh ab5 ud iv)))&&(((((i6 ir su rr gp)&&(i6 gy ov oq ic))&&((i6 iu sw rp mv)&&(i6 ju uv uc ib)))&&((i6 jm ae2 67266604 gp)&&(i6 jl yh yu gk)))&&((i6 kp xk xh gi)&&(i6 ks yi ab1 gp))))&&(((((i6 it ow oo gk)&&(i6 ia lp mf gn))&&((i6 iz rz rt gi)&&(i6 je tp tx gi)))&&((i6 ie lv lr gh)&&(i6 jj vu uo ic)))&&((i6 io pc pg gr)&&(i6 gx ni ng gk))))&&(((((i6 gw nq ob gp)&&(i6 ij nj mm gm))&&((i6 gq jw kc gh)&&(i6 ji ut ui gk)))&&((i6 jc aa3 zl gk)&&(i6 jf tf s4 gr)))&&((i6 gz vw ue gk)&&(i6 iw vf vn gh))))=AB:=by decide +kernel
lemma e7:(((((i6 jg td s6 gm)&&(i6 gv ma mg gm))&&((i6 kf ym yp ic)&&(i6 ik mi rj gi)))&&((i6 kh wy xi gm)&&(i6 ix px sd ib)))&&((i6 im np oa ii)&&(i6 jn tq vd gi)))=AB:=by decide +kernel
lemma f3:((((((((((a6 mu ig 0x228638e5 10 gC)&&(a6 ja ig 0x238a5862 10 gH))&&(a6 js ig 0x238a28a1 9 Ou))&&(a6 mu ip 0x8618a2 9 Ow))&&((((a6 kl 32 32 9 Pc)&&(a6 kl 32 33 9 Pd))&&(a6 kl 32 32 9 Pe))&&(a6 kl 2080 2146 9 Pg)))&&((((a6 d4 jd 0x963924924924 14 Pk)&&(a6 iq ip 0x8a2962 10 Pm))&&(a6 gu 32 32 11 Pn))&&(a6 gu 32 32 11 Pp)))&&((((a6 gu 32 32 11 Pq)&&(a6 gu 32 32 11 Ps))&&(a6 gu 32 32 11 Pt))&&(a6 jh 32 32 8 Pv)))&&(((((((a6 jh 32 32 8 Pw)&&(a6 jh 2080 2145 8 Px))&&(a6 ir ig ac4 9 Py))&&(a6 gu lj 0x229249249268618a2 11 Pz))&&((((a6 gy 32 33 9 Qa)&&(a6 gy 32 33 9 Qb))&&(a6 gy iy xn 9 Qd))&&(a6 gy ip 0x9228a2 9 Qe)))&&((((a6 gy iy 0x22922 9 Qf)&&(a6 d4 jb 0x24925964924 14 Qg))&&(a6 iu ig 0x248a38a2 10 Qi))&&(a6 ju 32 32 11 Qk)))&&((((a6 ju 32 32 11 Ql)&&(a6 iu ig 0x239658a2 10 Qm))&&(a6 ju 32 32 11 Qn))&&(a6 ju jb 0x218e69a4863 11 Qs))))&&(((((((a6 iu 32 33 9 Qt)&&(a6 iu 32 33 9 Qu))&&(a6 iu 32 33 9 Qv))&&(a6 iu 32 33 9 Qw))&&((((a6 iu iy 0x22922 9 Qx)&&(a6 ju jy 0x228a48e49a1861 11 Qy))&&(a6 jm 32 32 8 Rb))&&(a6 jm 0 0 8 Rc)))&&((((a6 js 32 33 9 Rf)&&(a6 js 32 32 9 Rh))&&(a6 js 32 32 9 Ri))&&(a6 js iy 0x23922 9 Rj)))&&((((a6 jl ig 0x239228a2 9 Rk)&&(a6 jl 32 33 9 Rl))&&(a6 ja 32 32 9 Rn))&&(a6 ja 32 32 9 Ro))))&&(((((((a6 ja iy 0x22921 9 Rq)&&(a6 ja jr 0x9228e3921 9 Rr))&&(a6 jl 2080 2274 9 Rs))&&(a6 jl ig 0x228a4923 9 Rt))&&((((a6 kp 32 31 9 Ru)&&(a6 kp iy 0x238a2 9 Rv))&&(a6 kp 2080 2081 9 Rw))&&(a6 ks 32 32 8 Rx)))&&((((a6 ks 32 33 8 Ry)&&(a6 ks 0 0 8 Rz))&&(a6 ks 0 0 8 Sa))&&(a6 kp 2080 2080 9 Sb)))&&((((a6 kp iy 0x228e0 9 Sd)&&(a6 it 32 32 9 Se))&&(a6 it 32 32 9 Sf))&&(a6 it 32 33 9 Sg))))=AB:=by decide +kernel
lemma f4:((((((((((a6 it 32 32 9 Sh)&&(a6 it iy 0x21922 9 Si))&&(a6 ia jy 0x258e78e38a48e4 13 Sj))&&(a6 iz 32 32 11 Sm))&&((((a6 iz 32 32 11 Sn)&&(a6 iq ip 0x8a2922 10 So))&&(a6 iz 32 32 11 Sp))&&(a6 iz 32 32 11 Sq)))&&((((a6 iz 32 32 11 Sr)&&(a6 iq 32 32 9 Ss))&&(a6 iq 32 32 9 Sv))&&(a6 iq 32 33 9 Sw)))&&((((a6 iq 32 33 9 Sx)&&(a6 iq ip 0x8e3923 9 Sy))&&(a6 iz pk 0x9658629a4861962 11 Sz))&&(a6 ia 32 33 13 Ta)))&&(((((((a6 je 32 32 11 Tb)&&(a6 je 32 32 11 Tc))&&(a6 je 32 32 11 Td))&&(a6 je 32 32 11 Tf))&&((((a6 je 32 32 11 Tg)&&(a6 je pk 0x9618a29249249a6 11 Th))&&(a6 ie 32 33 12 Ti))&&(a6 ie 32 33 12 Tj)))&&((((a6 ir iy 0x228a2 9 Tk)&&(a6 jj 32 33 9 Tl))&&(a6 jj ip 0x8a28a1 9 Tn))&&(a6 jj 32 33 9 To)))&&((((a6 jj jr 0x8e28a2922 9 Tp)&&(a6 jj ig 0x228a3922 9 Tq))&&(a6 ie 32 32 12 Ts))&&(a6 mu 2080 2274 9 Tx))))&&(((((((a6 ie 32 32 12 Tz)&&(a6 ie 32 33 12 Uc))&&(a6 ie jy 0x268a28a2965962 12 Ud))&&(a6 ia 2080 2081 13 Ue))&&((((a6 io 32 32 12 Uj)&&(a6 io 32 33 12 Uk))&&(a6 io 32 33 12 Ul))&&(a6 io 32 32 12 Um)))&&((((a6 io 32 33 12 Un)&&(a6 gx 32 32 9 Uo))&&(a6 gx 32 32 9 Up))&&(a6 gx 32 32 9 Uq)))&&((((a6 gx 32 32 9 Ur)&&(a6 gx ig 0x238a4923 9 Us))&&(a6 gw 32 32 9 Ut))&&(a6 gw 32 32 9 Uu))))&&(((((((a6 gw 32 32 9 Uw)&&(a6 gw ig 0x238a2924 9 Ux))&&(a6 ij 32 34 10 Uy))&&(a6 ij 32 32 10 Uz))&&((((a6 ij 32 32 10 Vb)&&(a6 ij 32 33 10 Vc))&&(a6 ir 32 32 8 Vd))&&(a6 ir 32 32 8 Ve)))&&((((a6 ir 2080 2145 8 Vf)&&(a6 ir 2080 2145 8 Vg))&&(a6 ir ig 0x218a2862 8 Vi))&&(a6 ij jb 0x248618e4963 10 Vj)))&&((((a6 io th 0x8668a29e29e49a68a2 12 Vk)&&(a6 gq 32 33 12 Vl))&&(a6 gq 32 32 12 Vo))&&(a6 je jr 0x9a28a19a2 11 Vp))))=AB:=by decide +kernel
lemma f5:((((((((((a6 gq 32 32 12 Vq)&&(a6 gq 32 33 12 Vr))&&(a6 ji 32 32 9 Vt))&&(a6 ji ip 0x8618a2 9 Vu))&&((((a6 ji 32 33 9 Vv)&&(a6 ji ip 0x8648a1 9 Vw))&&(a6 ji ig 0x23924862 9 Vx))&&(a6 iz jb 0x228a6863921 11 Vy)))&&((((a6 gq 32 32 12 Vz)&&(a6 jc 32 33 8 Wa))&&(a6 jc 32 33 8 Wb))&&(a6 jc 32 35 8 Wc)))&&((((a6 gy iy 0x238a2 9 Wd)&&(a6 gy ip 0x8a4922 9 We))&&(a6 gy iy xn 9 Wf))&&(a6 gy iy 0x22924 9 Wg)))&&(((((((a6 gq xy xx 12 Wi)&&(a6 ia 2080 2080 13 Wj))&&(a6 jf 32 33 12 Wk))&&(a6 jf 32 33 12 Wl))&&((((a6 jf 32 34 12 Wm)&&(a6 jf 32 33 12 Wn))&&(a6 jf 32 33 12 Wo))&&(a6 gw 32 32 9 Wp)))&&((((a6 gw 32 31 9 Wq)&&(a6 gw 2080 2337 9 Wr))&&(a6 gw iy 0x23822 9 Ws))&&(a6 gw jr 0x8218a2924 9 Wu)))&&((((a6 gw 32 32 9 Wx)&&(a6 gw jd 0x9248a38e38e1 9 Xa))&&(a6 gw jd 0x8a38e38e18e1 9 Xb))&&(a6 jf ac9 ac8 12 Xc))))&&(((((((a6 io 32 33 12 Xd)&&(a6 io 32 34 12 Xe))&&(a6 io 32 33 12 Xf))&&(a6 io 32 33 12 Xg))&&((((a6 gz 32 32 9 Xh)&&(a6 gz 32 32 9 Xi))&&(a6 gz iy 0x218e4 9 Xj))&&(a6 gx 32 32 9 Xk)))&&((((a6 gx 32 33 9 Xl)&&(a6 gx 32 32 9 Xm))&&(a6 gx ip 0x8a28e1 9 Xn))&&(a6 gx ig 0x238e18a3 9 Xo)))&&((((a6 io jb 0x228e59628a7 12 Xp)&&(a6 iw 32 32 12 Xs))&&(a6 iw 32 33 12 Xt))&&(a6 iw 32 32 12 Xv))))&&(((((((a6 iw 32 33 12 Xw)&&(a6 iw 32 33 12 Xx))&&(a6 gu 32 32 10 Xy))&&(a6 gu 32 32 10 Xz))&&((((a6 gu 32 32 10 Ya)&&(a6 gu 32 34 10 Yb))&&(a6 gu 32 33 10 Yc))&&(a6 gu 32 33 10 Yd)))&&((((a6 gu 32 33 10 Ye)&&(a6 gz 32 31 8 Yf))&&(a6 iq 32 33 9 Yg))&&(a6 iq 32 33 9 Yh)))&&((((a6 iq iy 0x24924 9 Yj)&&(a6 gz iy xn 8 Yk))&&(a6 gu jr 0x861864925 10 Yl))&&(a6 gu 32 32 10 Ym))))=AB:=by decide +kernel
lemma f6:((((((((((a6 gu 32 33 10 Yn)&&(a6 gu 32 32 10 Yo))&&(a6 gu jr 0x8a3962963 10 Yp))&&(a6 gu 32 33 10 Yq))&&((((a6 gu pk 0x925863924924861 10 Ys)&&(a6 iw lj 0x268668a28a2965922 12 Yt))&&(a6 ia 2080 2080 13 Yu))&&(a6 jg 32 31 10 Yv)))&&((((a6 jg 32 33 10 Yw)&&(a6 jg 32 32 10 Yx))&&(a6 jg 32 33 10 Yy))&&(a6 jg 32 32 10 Yz)))&&((((a6 jg ig 0x22862864 10 Za)&&(a6 jm jr 0x8618e4921 9 Zc))&&(a6 gv 32 32 10 Zd))&&(a6 gv 32 33 10 Ze)))&&(((((((a6 gv 32 34 10 Zf)&&(a6 gv 32 33 10 Zg))&&(a6 gv 32 32 10 Iu))&&(a6 kf iy 0x208a2 7 Iv))&&((((a6 kf 2080 2210 7 Iw)&&(a6 gv ig 0x22862925 10 Ix))&&(a6 gq 32 32 12 Iy))&&(a6 gq 32 33 12 Iz)))&&((((a6 gq 32 33 12 Jb)&&(a6 gq 32 33 12 Jc))&&(a6 gq jp ab9 12 Jd))&&(a6 gq 32 33 12 Je)))&&((((a6 gq 32 33 12 Jf)&&(a6 gq 32 33 12 Jg))&&(a6 gq 32 33 12 Jh))&&(a6 gq jp ac0 12 Jj))))&&(((((((a6 ia lj 0x248228a38e5a288e6 13 Jk)&&(a6 ia 32 32 13 Jl))&&(a6 ia 32 33 13 Jm))&&(a6 ia 32 32 13 Jn))&&((((a6 ia 32 33 13 Jo)&&(a6 gv 32 33 10 Jp))&&(a6 kf 32 33 8 Jq))&&(a6 kf iy 0x218e3 8 Js)))&&((((a6 gv ip 0x861864 10 Ju)&&(a6 gv 32 34 10 Jv))&&(a6 gv ip 0x924861 10 Jw))&&(a6 ik 32 32 10 Jx)))&&((((a6 ik 32 33 10 Jy)&&(a6 ik 32 32 10 Jz))&&(a6 ik jd 0x965965961921 10 Ka))&&(a6 ik jy 0x259618e4964861 10 Kb))))&&(((((((a6 ik 32 31 10 Kc)&&(a6 ik jy 0x238e18e4924925 10 Kd))&&(a6 ik ig 0x258e3924 10 Ke))&&(a6 ik 32 33 10 Kf))&&((((a6 ik jd 0x8e39619248e1 10 Kg)&&(a6 ik jd 0x965961924921 10 Kh))&&(a6 ik 32 32 10 Ki))&&(a6 ik iy 0x258e5 10 Kj)))&&((((a6 ik jd 0x8e5864924921 10 Kk)&&(a6 ik 32 32 10 Kl))&&(a6 ik tg aa6 10 Km))&&(a6 ia jp ac1 13 Kn)))&&((((a6 kh 32 32 11 Kp)&&(a6 kh 32 32 11 Kr))&&(a6 kh 32 32 11 Ks))&&(a6 kh 32 32 11 Kt))))=AB:=by decide +kernel
lemma f7:((((((((a6 kh jd 0x8629248e6862 11 Ku)&&((a6 ia 32 33 13 Kv)&&(a6 gq 2080 2145 11 Kw)))&&((((a6 gq 32 32 11 Kx)&&(a6 ie 2080 2145 11 Ky))&&(a6 ij 32 33 10 Kz))&&(a6 ij 32 33 10 La)))&&((((a6 ij 32 33 10 Lb)&&(a6 ij 32 34 10 Lc))&&(a6 ij 32 33 10 Ld))&&(a6 ij jb 0x249228a5923 10 Le)))&&((((a6 ie 32 32 11 Lf)&&(a6 ie 2080 2145 11 Lg))&&(a6 ie 32 32 11 Lh))&&(a6 ie 32 32 11 Li)))&&(((((a6 ie 32 33 11 Lj)&&((a6 ie 32 33 11 Lk)&&(a6 ie 32 33 11 Ll)))&&((((a6 ie 32 33 11 Lm)&&(a6 ie lj 0x239659659628e38e3 11 Ln))&&(a6 ix 2080 2144 10 Lo))&&(a6 ix 2080 2080 10 Lp)))&&((((a6 it 32 32 9 Lq)&&(a6 it 32 32 9 Ls))&&(a6 it 32 32 9 Lt))&&(a6 it ig 0x218a2923 9 Lu)))&&((((a6 ix 2080 2080 10 Lv)&&(a6 ix 2080 2144 10 Lw))&&(a6 ix 32 33 10 Lx))&&(a6 ix 32 32 10 Ly))))&&(((((a6 ix 32 32 10 Lz)&&((a6 ix 32 32 10 Ma)&&(a6 ix 32 33 10 Mb)))&&((((a6 ix ig 0x22924922 10 Mc)&&(a6 im 32 32 11 Md))&&(a6 im 32 33 11 Me))&&(a6 im 32 32 11 Mf)))&&((((a6 im 32 32 11 Mg)&&(a6 im 32 33 11 Mh))&&(a6 im 2080 2146 11 Mi))&&(a6 im 32 31 11 Mj)))&&((((a6 im 32 32 11 Mk)&&(a6 im 32 33 11 Ml))&&(a6 im 32 33 11 Mm))&&(a6 gv ip 0x8218e3 9 Mn))))&&(((((a6 gv ip 0x8218e3 9 Mo)&&((a6 gv 2080 2080 9 Mp)&&(a6 gv 32 32 9 Mq)))&&((((a6 gv jr 0x8628e38e3 9 Mr)&&(a6 jn 32 32 9 Ms))&&(a6 jn ip 0x8628e3 9 Mt))&&(a6 jn ip 0x8a08e3 9 Mu)))&&((((a6 jn ip 0x8648e3 9 Mv)&&(a6 jn ig 0x228238e3 9 Mw))&&(a6 jn 32 34 9 Mx))&&(a6 jn ip 0x8a38e3 9 My)))&&((((a6 im jb 0x21864965962 11 Mz)&&(a6 im th 0x8619239659659658a2 11 Na))&&(a6 ia jk uw 13 Nb))&&(a6 d4 jy 0x288a3925924967 14 Nl))))=AB:=by decide +kernel
lemma q7:(((((((a4 lz wz 69208064 xm 0 0 7 [] gV fd)&&(a4 12483 4290 8193 255 0 0 4 [] gW dy))&&(a4 af7 4719232 2098176 255 0 0 4 [] gX dz))&&(a4 ti 5243664 2098188 mw 32 33 6 [] fR dz))&&((((a4 xq 8388672 264225 255 0 0 4 [] fT ec)&&(a4 ly ab2 L8 jx 2080 2147 8 [] fU eo))&&(a4 lf 172523520 270606336 mw 32 33 6 [] fV ej))&&(a4 nx 172527616 287645696 jx 2080 2145 8 [] fW ej)))&&((((a4 sx 684720960 354683904 oc ip 0x8a1865 10 [] fX el)&&(a4 vj 139460608 337641472 511 0 0 4 [] fY eb))&&(a4 jo 139460624 af0 mw 32 33 6 [] fZ eb))&&(a4 kn 168333312 19144704 mw iy 0x228a2 7 [] gA en)))&&((((a4 pb ae1 16916521 jx 32 32 8 [] gB en)&&(a4 jt 9802088448 17467441152 mw 0 0 7 [] gD eo))&&(a4 xd 570429888 84043776 jx iy 0x218e3 8 [] gE ej))&&(a4 tj 5243216 263173 mw 0 0 5 [] gF a5)))=AB:=by decide +kernel
lemma t4:(((((a4 pd 173572114 337731596 gp jr 0x964862963 10 [] gG el)&&((a4 ja uu ur gk ig 0x238a5862 10 [] gH eo)&&(a4 oz 717783680 270740480 gk ip 0x8a28a2 10 [] Os fa)))&&((((a4 xl 35131840 84172800 iv 32 32 7 [] Ot dy)&&(a4 js xe xr gk ig 0x238a28a1 9 [] Ou dy))&&(a4 ou 1078985024 21827421184 iv 32 32 7 [] Ov dy))&&(a4 mu 39326144 ae8 gp ip 0x8618a2 9 [] Ow dy)))&&((((a4 wq aa2 16785417 mh iy 0x228a0 7 [] Ox ed)&&(a4 nh ab3 L0 gk ig 0x238628a2 9 [] Oy dy))&&(a4 jz 1623195648 zk mw 0 0 5 [] Oz a5))&&(a4 ku aa5 zj jx ip 0x861861 7 [] Pa a5)))&&((((a4 oe ab4 zf gk jb 0x238a4921862 9 [] Pb dy)&&(a4 kl vg yr oc 32 32 9 [] Pc fl))&&(a4 kl vg yr oc 32 33 9 [gj] Pd fs))&&(a4 kl vg yr oc 32 32 9 [63,gj] Pe el)))=AB:=by decide +kernel
lemma q8:(((((((a4 kz 10334765072 51824820265 iv 32 33 7 [] Pf eb)&&(a4 vx vg 352542765 ag1 32 32 10 [] Ph eb))&&(a4 aa8 5767634 263173 mh 32 32 6 [] Pi a5))&&(a4 rh 5771730 353285 gk ip 0x8a2821 8 [] Pj a5))&&((((a4 sl 536875024 285409313 xm 0 0 7 [] Pl eu)&&(a4 iq ra re gk ip 0x8a2962 10 [] Pm ev))&&(a4 gu ko kd gi 32 32 11 [] Pn fq))&&(a4 ky 13111506 470049 gp jr 0x9658a28e3 10 [] Po ey)))&&((((a4 gu ko kd gi 32 32 11 [63] Pp ey)&&(a4 gu ko kd gi 32 32 11 [63,gj] Pq ew))&&(a4 ky 13111506 470049 gp ip 0x9238a2 10 [] Pr ep))&&(a4 gu ko kd gi 32 32 11 [63,gj,fx] Ps ep)))&&((((a4 gu ko kd gi 32 32 11 [63,gj,gf,fx] Pt fe)&&(a4 ln 570429458 285417505 iv iy 0x21863 8 [] Pu dy))&&(a4 jh ab5 ud iv 32 32 8 [gl] Pv fq))&&(a4 jh ab5 ud iv 32 32 8 [63,gl] Pw ew)))=AB:=by decide +kernel
lemma t5:(((((a4 jh ab5 ud iv 2080 2145 8 [63,fx,gl] Px dy)&&((a4 ir su rr gp ig ac4 9 [] Py dy)&&(a4 gy ov oq ic 32 33 9 [] Qa ew)))&&((((a4 gy ov oq ic 32 33 9 [fx] Qb ep)&&(a4 yl 580387264 84150272 mh 32 34 7 [] Qc ej))&&(a4 gy ov oq ic iy xn 9 [gf,fx] Qd fe))&&(a4 gy ov oq ic ip 0x9228a2 9 [gf,fx,gl] Qe ey)))&&((((a4 km ae4 af2 gk ip 0x8e58e2 10 [] Qh fc)&&(a4 ss 134255440 352404493 gk ip 0x8a28a2 10 [] Qj er))&&(a4 ju uv uc ib 32 32 11 [] Qk er))&&(a4 ju uv uc ib 32 32 11 [63] Ql es)))&&((((a4 ju uv uc ib 32 32 11 [63,fx] Qn fc)&&(a4 ub 536871184 56170122276 0x7ffffff 0 0 6 [] Qo dz))&&(a4 ua 9261024016 56170122284 ic ip 0x8228a2 9 [] Qp dz))&&(a4 os 9797894160 21827158029 mh 32 32 7 [] Qq dz)))=AB:=by decide +kernel
lemma q9:(((((((a4 nz 39325714 352673797 gk ig ac4 9 [] Qr dy)&&(a4 iu sw rp mv 32 33 9 [] Qt er))&&(a4 iu sw rp mv 32 33 9 [63] Qu fc))&&(a4 iu sw rp mv 32 33 9 [63,4032] Qv es))&&((((a4 iu sw rp mv 32 33 9 [63,4032,fx] Qw fm)&&(a4 wh 9261024000 38721816576 mw 0 0 5 [] Qz eb))&&(a4 jm ae2 67266604 gp 32 32 8 [] Rb et))&&(a4 js xe xr gk 32 33 9 [] Rf et)))&&((((a4 kv 1620050240 zo jx 2080 2274 8 [] Rg em)&&(a4 js xe xr gk 32 32 9 [gc,gg] Rh ex))&&(a4 js xe xr gk 32 32 9 [gc,gb,gg] Ri ej))&&(a4 jl yh yu gk ig 0x239228a2 9 [] Rk eo)))&&((((a4 jl yh yu gk 32 33 9 [gf] Rl er)&&(a4 sc 11979493376 19144704 mh 32 32 8 [] Rm en))&&(a4 ja uu ur gk 32 32 9 [] Rn en))&&(a4 ja uu ur gk 32 32 9 [gj] Ro ej)))=AB:=by decide +kernel
lemma x9:(((((a4 aa9 1606530 2121740 iv 32 33 7 [] Rp eg)&&(a4 ja uu ur gk iy 0x22921 9 [gj,fx] Rq ez))&&((a4 jl yh yu gk 2080 2274 9 [63,gf,fx] Rs eu)&&((a4 kp xk xh gi 32 31 9 [] Ru ee)&&(a4 kp xk xh gi iy 0x238a2 9 [gj] Rv ef))))&&((a4 kp xk xh gi 2080 2081 9 [63,gj] Rw eg)&&((a4 ks yi ab1 gp 32 32 8 [] Rx et)&&(a4 ks yi ab1 gp 32 33 8 [fx] Ry fv))))&&((a4 ks yi ab1 gp 0 0 8 [gj,fx] Rz fj)&&((a4 ks yi ab1 gp 0 0 8 [gj,gf,fx] Sa eh)&&(a4 kp xk xh gi 2080 2080 9 [63,4032,gj] Sb ea))))=AB:=by decide +kernel
lemma r0:(((((((a4 ad3 683671568 287572009 iv 0 0 6 [] Sc a5)&&(a4 kp xk xh gi iy 0x228e0 9 [63,4032,gj,fx] Sd a5))&&(a4 it ow oo gk 32 32 9 [] Se ex))&&(a4 it ow oo gk 32 32 9 [fx] Sf fh))&&((((a4 it ow oo gk 32 33 9 [4032,fx] Sg fd)&&(a4 it ow oo gk 32 32 9 [4032,gf,fx] Sh em))&&(a4 it ow oo gk iy 0x21922 9 [4032,gf,fx,gl] Si ei))&&(a4 tu 173539346 af0 iv 2080 2275 8 [] Sk ej)))&&((((a4 iz rz rt gi 32 32 11 [] Sm fk)&&(a4 iz rz rt gi 32 32 11 [fz] Sn fs))&&(a4 iz rz rt gi 32 32 11 [fz,ga] Sp fg))&&(a4 iz rz rt gi 32 32 11 [fz,ga,gg] Sq er)))&&((((a4 iz rz rt gi 32 32 11 [fz,ga,fy,gg] Sr fq)&&(a4 iq ra re gk 32 32 9 [] Ss er))&&(a4 oi 3791650834 51824820257 jx 2080 2275 8 [] Su ej))&&(a4 iq ra re gk 32 32 9 [63] Sv eo)))=AB:=by decide +kernel
lemma r3:(((((((a4 iq ra re gk 32 33 9 [63,gf] Sw fc)&&(a4 iq ra re gk 32 33 9 [63,4032,gf] Sx es))&&(a4 ia lp mf gn 32 33 13 [gb] Ta ef))&&(a4 je tp tx gi 32 32 11 [] Tb fl))&&((((a4 je tp tx gi 32 32 11 [ga] Tc eu)&&(a4 je tp tx gi 32 32 11 [ga,fy] Td en))&&(a4 km ae4 af2 gk iy xn 10 [] Te ev))&&(a4 je tp tx gi 32 32 11 [fz,ga,fy] Tf fv)))&&((((a4 je tp tx gi 32 32 11 [fz,ga,fy,gg] Tg ey)&&(a4 ie lv lr gh 32 33 12 [] Ti fl))&&(a4 ie lv lr gh 32 33 12 [ga] Tj ey))&&(a4 jj vu uo ic 32 33 9 [] Tl er)))&&((((a4 ta 1078984720 21827420165 mh 32 32 6 [] Tm dz)&&(a4 jj vu uo ic ip 0x8a28a1 9 [63] Tn es))&&(a4 jj vu uo ic 32 33 9 [63,fx] To eo))&&(a4 jj vu uo ic jr 0x8e28a2922 9 [63,gf,fx] Tp fm)))=AB:=by decide +kernel
lemma r4:(((((((a4 jj vu uo ic ig 0x228a3922 9 [63,gf,fx,gl] Tq dz)&&(a4 ie lv lr gh 32 32 12 [gc,ga] Ts fu))&&(a4 pb ae1 16916521 jx 32 32 7 [] Tt dy))&&(a4 yo 4432 352404485 mh 32 32 7 [] Tu eu))&&((((a4 ya 550502416 352583717 iv 0 0 6 [] Tv dy)&&(a4 ae7 33558994 352412677 gk jb 0x228a1861863 9 [] Tw eu))&&(a4 ie lv lr gh 32 32 12 [gc,gb,ga] Tz eu))&&(a4 ly ab2 L8 jx 2080 2147 8 [] Ua en)))&&((((a4 ox 13635920 478245 gk ig 0x218a3962 10 [] Ub ep)&&(a4 ie lv lr gh 32 33 12 [gc,gb,ga,fy] Uc en))&&(a4 ia lp mf gn 2080 2081 13 [63] Ue ee))&&(a4 so 3254784000 4378877952 mw 0 0 5 [] Uf em)))&&((((a4 uh 3791654912 38738747392 iv 32 33 7 [] Ug em)&&(a4 io pc pg gr 32 32 12 [] Uj ex))&&(a4 io pc pg gr 32 33 12 [gb] Uk el))&&(a4 io pc pg gr 32 33 12 [gb,ga] Ul et)))=AB:=by decide +kernel
lemma r5:(((((((a4 io pc pg gr 32 32 12 [gb,ga,gg] Um es)&&(a4 io pc pg gr 32 33 12 [gb,ga,fy,gg] Un ew))&&(a4 gx ni ng gk 32 32 9 [] Uo et))&&(a4 gx ni ng gk 32 32 9 [fx] Up fj))&&((((a4 gx ni ng gk 32 32 9 [gf,fx] Uq fg)&&(a4 gx ni ng gk 32 32 9 [63,gf,fx] Ur fr))&&(a4 gw nq ob gp 32 32 9 [] Ut fc))&&(a4 gw nq ob gp 32 32 9 [fy] Uu ev)))&&((((a4 mr 680526656 86247424 iv ip 0x8618e3 8 [] Uv eh)&&(a4 gw nq ob gp 32 32 9 [fy,gg] Uw fo))&&(a4 ij nj mm gm 32 34 10 [] Uy el))&&(a4 ij nj mm gm 32 32 10 [ga] Uz es)))&&((((a4 ij nj mm gm 32 32 10 [ga,fy] Vb ew)&&(a4 ij nj mm gm 32 33 10 [gc,ga,fy] Vc ex))&&(a4 ir su rr gp 32 32 8 [] Vd ea))&&(a4 ir su rr gp 32 32 8 [fx] Ve ek)))=AB:=by decide +kernel
lemma p6:(((((((a4 ir su rr gp 2080 2145 8 [fx,gl] Vf ee)&&(a4 ir su rr gp 2080 2145 8 [gj,fx,gl] Vg ec))&&(a4 og 3804758016 zk iv 32 32 6 [] Vh a5))&&(a4 ir su rr gp ig 0x218a2862 8 [gj,gf,fx,gl] Vi a5))&&((((a4 gq jw kc gh 32 33 12 [] Vl es)&&(a4 gq jw kc gh 32 32 12 [fy] Vo et))&&(a4 je tp tx gi jr 0x9a28a19a2 11 [] Vp el))&&(a4 gq jw kc gh 32 32 12 [fy,gg] Vq el)))&&((((a4 gq jw kc gh 32 33 12 [ga,fy,gg] Vr ew)&&(a4 lk 11442094098 51808247848 gp ip 0x862921 9 [] Vs ej))&&(a4 ji ut ui gk 32 32 9 [] Vt fk))&&(a4 ji ut ui gk ip 0x8618a2 9 [63] Vu ej)))&&((((a4 ji ut ui gk 32 33 9 [63,fx] Vv en)&&(a4 ji ut ui gk ip 0x8648a1 9 [63,gj,fx] Vw ez))&&(a4 iz rz rt gi jb 0x228a6863921 11 [] Vy ej))&&(a4 gq jw kc gh 32 32 12 [gc,ga,fy,gg] Vz ej)))=AB:=by decide +kernel
lemma p7:(((((((a4 jc aa3 zl gk 32 33 8 [] Wa ez)&&(a4 jc aa3 zl gk 32 33 8 [gl] Wb ej))&&(a4 jc aa3 zl gk 32 35 8 [fx,gl] Wc ed))&&(a4 gy ov oq ic iy 0x238a2 9 [gg] Wd ez))&&((((a4 gy ov oq ic iy xn 9 [fz,ga,gg] Wf fe)&&(a4 od aa1 zi gm jb 0x208628a5962 10 [] Wh ea))&&(a4 ia lp mf gn 2080 2080 13 [63,gj] Wj ea))&&(a4 jf tf s4 gr 32 33 12 [] Wk fg)))&&((((a4 jf tf s4 gr 32 33 12 [63] Wl et)&&(a4 jf tf s4 gr 32 34 12 [63,fx] Wm fj))&&(a4 jf tf s4 gr 32 33 12 [63,gf,fx] Wn ev))&&(a4 jf tf s4 gr 32 33 12 [63,4032,gf,fx] Wo fr)))&&((((a4 gw nq ob gp 32 32 9 [] Wp ef)&&(a4 gw nq ob gp 32 31 9 [63,4032,fx] Wq fj))&&(a4 gw nq ob gp iy 0x23822 9 [] Ws eb))&&(a4 ke ae3 ae9 iv 2080 2209 7 [] Wt dz)))=AB:=by decide +kernel
lemma p8:(((((((a4 gw nq ob gp jr 0x8218a2924 9 [] Wu dz)&&(a4 ol ab0 zp iv 32 32 8 [] Wv el))&&(a4 gw nq ob gp 32 32 9 [] Wx ec))&&(a4 lz wz 69208064 xm 0 0 5 [] Wy a5))&&((((a4 ye wz 69208108 jx 32 32 6 [] Wz a5)&&(a4 io pc pg gr 32 33 12 [gg] Xd ep))&&(a4 io pc pg gr 32 34 12 [gc,gg] Xe fd))&&(a4 io pc pg gr 32 33 12 [gc,gb,gg] Xf eo)))&&((((a4 io pc pg gr 32 33 12 [gc,gb,fy,gg] Xg fa)&&(a4 gz vw ue gk 32 32 9 [63,fx] Xh ez))&&(a4 gz vw ue gk 32 32 9 [63,fx,gl] Xi en))&&(a4 gx ni ng gk 32 32 9 [] Xk dy)))&&((((a4 gx ni ng gk 32 33 9 [63] Xl fa)&&(a4 gx ni ng gk 32 32 9 [63,gf] Xm el))&&(a4 gx ni ng gk ip 0x8a28e1 9 [63,gf,fx] Xn ft))&&(a4 nn 713592834 19275817 gp ip 0x8638a2 9 [] Xq ej)))=AB:=by decide +kernel
lemma p9:(((((((a4 od aa1 zi gm jy 0x268618649268a6 11 [] Xr ff)&&(a4 iw vf vn gh 32 32 12 [] Xs ff))&&(a4 iw vf vn gh 32 33 12 [fz] Xt fa))&&(a4 ts 173577152 354771968 gm jr 0x8a59a2862 11 [] Xu el))&&((((a4 iw vf vn gh 32 32 12 [fz,ga] Xv fj)&&(a4 iw vf vn gh 32 33 12 [fz,ga,gg] Xw eo))&&(a4 iw vf vn gh 32 33 12 [fz,ga,fy,gg] Xx ep))&&(a4 gu ko kd gi 32 32 10 [] Xy ff)))&&((((a4 gu ko kd gi 32 32 10 [gf] Xz ed)&&(a4 gu ko kd gi 32 32 10 [fz] Ya er))&&(a4 gu ko kd gi 32 34 10 [63,fz] Yb es))&&(a4 gu ko kd gi 32 33 10 [63,fx,fz] Yc eo)))&&((((a4 gu ko kd gi 32 33 10 [63,gf,fx,fz] Yd fm)&&(a4 gu ko kd gi 32 33 10 [63,gf,fx,gl,fz] Ye eu))&&(a4 gz vw ue gk 32 31 8 [] Yf ee))&&(a4 iq ra re gk 32 33 9 [] Yg fb)))=AB:=by decide +kernel
lemma q0:(((((((a4 iq ra re gk 32 33 9 [63] Yh ex)&&(a4 mx 570429650 285420577 gk ig 0x22924822 9 [] Yi dy))&&(a4 gz vw ue gk iy xn 8 [63,gj,fx,gl,fz] Yk a5))&&(a4 gu ko kd gi 32 32 10 [gc,fz,fy] Ym ef))&&((((a4 gu ko kd gi 32 33 10 [63,gc,fz,fy] Yn ee)&&(a4 gu ko kd gi 32 32 10 [63,gj,gc,fz,fy] Yo ea))&&(a4 gu ko kd gi jr 0x8a3962963 10 [63,gj,fx,gc,fz,fy] Yp ec))&&(a4 gu ko kd gi 32 33 10 [63,gj,gf,fx,gc,fz,fy] Yq ek)))&&((((a4 ag0 4290 141345 mw 0 0 4 [] Yr a5)&&(a4 ia lp mf gn 2080 2080 13 [63,gj,fx] Yu ec))&&(a4 jg td s6 gm 32 31 10 [] Yv fk))&&(a4 jg td s6 gm 32 33 10 [63] Yw en)))&&((((a4 jg td s6 gm 32 32 10 [63,gj] Yx ej)&&(a4 jg td s6 gm 32 33 10 [63,gj,fx] Yy ez))&&(a4 jg td s6 gm 32 32 10 [63,gj,fx,gl] Yz ff))&&(a4 tw 33558976 352412672 iv 32 34 7 [] Zb ej)))=AB:=by decide +kernel
lemma q1:(((((((a4 jm ae2 67266604 gp jr 0x8618e4921 9 [] Zc et)&&(a4 gv ma mg gm 32 32 10 [] Zd fh))&&(a4 gv ma mg gm 32 33 10 [gb] Ze fp))&&(a4 gv ma mg gm 32 34 10 [fz,gb] Zf ev))&&((((a4 gv ma mg gm 32 33 10 [fz,gb,gg] Zg fc)&&(a4 nv af3 af1 gp ip 0x8e3862 9 [] It fo))&&(a4 gv ma mg gm 32 32 10 [fz,gb,fy,gg] Iu fo))&&(a4 kf ym yp ic iy 0x208a2 7 [] Iv ee)))&&((((a4 kf ym yp ic 2080 2210 7 [gj] Iw a5)&&(a4 gq jw kc gh 32 32 12 [fx] Iy ff))&&(a4 gq jw kc gh 32 33 12 [gf,fx] Iz fk))&&(a4 gq jw kc gh 32 33 12 [63,gf,fx] Jb ez)))&&((((a4 gq jw kc gh 32 33 12 [63,gf,fx,gl] Jc en)&&(a4 gq jw kc gh 32 33 12 [fz] Je ft))&&(a4 gq jw kc gh 32 33 12 [fz,ga] Jf fm))&&(a4 gq jw kc gh 32 33 12 [fz,ga,fy] Jg fe)))=AB:=by decide +kernel
lemma q2:(((((((a4 gq jw kc gh 32 33 12 [gc,fz,ga,fy] Jh fr)&&(a4 rq 3804758034 ud gk iy 0x21920 9 [] Ji ek))&&(a4 ia lp mf gn lj 0x248228a38e5a288e6 13 [63,gj,gf,fx] Jk eg))&&(a4 ia lp mf gn 32 32 13 [63,4032,gj,gf,fx] Jl ed))&&((((a4 ia lp mf gn 32 33 13 [63,4032,gj,gf,fx,fz] Jm dz)&&(a4 ia lp mf gn 32 32 13 [63,4032,gj,gf,fx,fz,fy] Jn eh))&&(a4 ia lp mf gn 32 33 13 [63,4032,gj,gf,fx,fz,fy,gg] Jo dy))&&(a4 gv ma mg gm 32 33 10 [] Jp fb)))&&((((a4 kf ym yp ic 32 33 8 [] Jq eu)&&(a4 ri 1074790720 4295229440 255 0 0 4 [] Jr ec))&&(a4 kf ym yp ic iy 0x218e3 8 [gj] Js dz))&&(a4 nv af3 af1 gp ip 0x8e2862 8 [] Jt ee)))&&((((a4 gv ma mg gm 32 34 10 [63,gj] Jv ex)&&(a4 ik mi rj gi 32 32 10 [] Jx dz))&&(a4 ik mi rj gi 32 33 10 [fy] Jy fp))&&(a4 ik mi rj gi 32 32 10 [fz,fy] Jz fw)))=AB:=by decide +kernel
lemma q3:(((((((a4 ik mi rj gi 32 31 10 [4032,fy] Kc ey)&&(a4 ik mi rj gi 32 33 10 [4032,gj,gb,fy] Kf ep))&&(a4 ik mi rj gi 32 32 10 [4032,gj,gf,gb,fy] Ki fq))&&(a4 ik mi rj gi 32 32 10 [63,4032,gj,gf,gb,fy] Kl dy))&&((((a4 kh wy xi gm 32 32 11 [] Kp fl)&&(a4 sn ae0 69363712 ic 32 32 10 [] Kq fo))&&(a4 kh wy xi gm 32 32 11 [gj] Kr el))&&(a4 kh wy xi gm 32 32 11 [gj,fx] Ks fa)))&&((((a4 kh wy xi gm 32 32 11 [gj,gf,fx] Kt fo)&&(a4 ia lp mf gn 32 33 13 [63,4032,gj,gf,fx,gc,fz,gb,fy,gg] Kv eb))&&(a4 gq jw kc gh 2080 2145 11 [] Kw eb))&&(a4 gq jw kc gh 32 32 11 [ga] Kx a5)))&&((((a4 ie lv lr gh 2080 2145 11 [] Ky ef)&&(a4 ij nj mm gm 32 33 10 [] Kz ex))&&(a4 ij nj mm gm 32 33 10 [fx] La fb))&&(a4 ij nj mm gm 32 33 10 [63,fx] Lb fh)))=AB:=by decide +kernel
lemma q4:(((((((a4 ij nj mm gm 32 34 10 [63,4032,fx] Lc fd)&&(a4 ij nj mm gm 32 33 10 [63,4032,gf,fx] Ld em))&&(a4 ie lv lr gh 32 32 11 [63,gj] Lf ea))&&(a4 ie lv lr gh 2080 2145 11 [63,gj,fx] Lg ec))&&((((a4 ie lv lr gh 32 32 11 [63,gj,gf,fx] Lh eg)&&(a4 ie lv lr gh 32 32 11 [63,4032,gj,gf,fx] Li ei))&&(a4 ie lv lr gh 32 33 11 [63,4032,gj,gf,fx,gb] Lj ed))&&(a4 ie lv lr gh 32 33 11 [63,4032,gj,gf,fx,fz,gb] Lk dy)))&&((((a4 ie lv lr gh 32 33 11 [63,4032,gj,gf,fx,gc,fz,gb] Ll eb)&&(a4 ie lv lr gh 32 33 11 [63,4032,gj,gf,fx,gc,fz,gb,ga] Lm dz))&&(a4 ix px sd ib 2080 2144 10 [] Lo eg))&&(a4 ix px sd ib 2080 2080 10 [4032] Lp ea)))&&((((a4 it ow oo gk 32 32 9 [] Lq ew)&&(a4 ku aa5 zj jx 32 32 8 [] Lr eo))&&(a4 it ow oo gk 32 32 9 [fx] Ls fe))&&(a4 it ow oo gk 32 32 9 [fx,gl] Lt fw)))=AB:=by decide +kernel
lemma q5:(((((((a4 ix px sd ib 2080 2080 10 [4032,fx] Lv ee)&&(a4 ix px sd ib 2080 2144 10 [4032,gj,fx] Lw ec))&&(a4 ix px sd ib 32 33 10 [4032,gj,gf,fx] Lx eb))&&(a4 ix px sd ib 32 32 10 [4032,gj,gf,fx,ga] Ly ei))&&((((a4 ix px sd ib 32 32 10 [4032,gj,gf,fx,gb,ga] Lz ed)&&(a4 ix px sd ib 32 32 10 [4032,gj,gf,fx,fz,gb,ga] Ma dy))&&(a4 ix px sd ib 32 33 10 [4032,gj,gf,fx,gc,fz,gb,ga] Mb eh))&&(a4 im np oa ii 32 32 11 [] Md ei)))&&((((a4 im np oa ii 32 33 11 [gb] Me dy)&&(a4 im np oa ii 32 32 11 [gc,gb] Mf eg))&&(a4 im np oa ii 32 32 11 [4032,gc,gb] Mg el))&&(a4 im np oa ii 32 33 11 [4032,gc,gb,ga] Mh ea)))&&((((a4 im np oa ii 2080 2146 11 [4032,fx,gc,gb] Mi ee)&&(a4 im np oa ii 32 31 11 [4032,gj,fx,gc,gb] Mj ef))&&(a4 im np oa ii 32 32 11 [63,4032,gj,fx,gc,gb] Mk eb))&&(a4 im np oa ii 32 33 11 [63,4032,gj,fx,gc,gb,ga] Ml ed)))=AB:=by decide +kernel
lemma q6:(((((((a4 im np oa ii 32 33 11 [63,4032,gj,fx,gc,fz,gb,ga] Mm dz)&&(a4 gv ma mg gm ip 0x8218e3 9 [] Mn eg))&&(a4 gv ma mg gm ip 0x8218e3 9 [4032] Mo ea))&&(a4 gv ma mg gm 2080 2080 9 [4032,fx] Mp ee))&&((((a4 gv ma mg gm 32 32 9 [4032,gj,fx] Mq ef)&&(a4 jn tq vd gi 32 32 9 [] Ms ei))&&(a4 jn tq vd gi ip 0x8628e3 9 [gb] Mt eb))&&(a4 jn tq vd gi ip 0x8a08e3 9 [gb,ga] Mu ef)))&&((((a4 jn tq vd gi ip 0x8648e3 9 [63,gb,ga] Mv eg)&&(a4 jn tq vd gi ig 0x228238e3 9 [63,4032,gb,ga] Mw ee))&&(a4 jn tq vd gi 32 34 9 [63,4032,gj,gb,ga] Mx ea))&&(a4 jn tq vd gi ip 0x8a38e3 9 [63,4032,gj,fx,gb,ga] My a5)))&&((((a4 lw 9797894992 21827159053 gk 2080 2209 8 [] Nc em)&&(a4 wk 3801612736 zo ic 32 32 9 [] Nd em))&&(a4 nh ab3 L0 gk 2080 2211 8 [] Nf em))&&(a4 wo 9797894144 4378853389 xm 0 0 4 [] Ng em)))=AB:=by decide +kernel
lemma Zh:((a4 zy 3254784018 21827248133 ic 32 32 8 [] Nh em)&&(a4 St aa2 4378877965 gp iy 0x228e2 8 [] Ni em))=AB:=by decide +kernel
abbrev EC:=F j9
lemma s0:V lz fd 7:=d8 (J (F EC)) a3 (F (F q7))
lemma s1:V 12483 dy 4:=d8 (O (F EC)) a3 (E (F q7))
abbrev CS:=F c4
abbrev HY:=F CS
lemma i7:V 1235 ef 4:=Z (J (F HY)) s1
lemma Gp:V pn ef 4:=Z (O (F HY)) i7
lemma Z1:V pf ef 4:=Z (J (E HY)) Gp
lemma D8:V mo ea 4:=Z (O (E HY)) Z1
lemma Z2:V ww dz 4:=Z (J (H HY)) D8
lemma H8:V ms ei 4:=Z (O (H HY)) Z2
lemma gY:V af7 dz 4:=d8 (J (E EC)) a3 (H (F q7))
lemma Z3:V mo dz 4:=Z (J (G HY)) gY
lemma Fz:V yf ei 4:=Z (O (G HY)) Z3
abbrev HZ:=E CS
lemma Ga:V pe ec 4:=Z (J (F HZ)) Z1
lemma N4:V ms eh 4:=Z (J (E HZ)) H8
lemma Gb:V yv eb 4:=Z (O (E HZ)) N4
lemma X0:V sg dz 4:=Z (J (H HZ)) Gb
lemma X1:V ti dz 6:=d8 (O (E EC)) (I X0 a3) (G (F q7))
lemma z5:V pv dz 6:=Z (O (H HZ)) X1
lemma w7:V kg dy 6:=Z (J (G HZ)) z5
lemma G8:V jv ec 6:=Z (O (G HZ)) w7
abbrev GA:=H CS
lemma X2:V uq ef 6:=Z (J (F GA)) G8
lemma gI:V ry ec 6:=Z (O (F GA)) X2
lemma Gc:V lc ec 6:=Z (J (E GA)) gI
lemma qag:a4 ke ae3 ae9 iv ig 0x22924921 9 [] fS fd=AB:=by decide +kernel
abbrev LS:=H GA
lemma X3:V ke fd 9:=d8 (J (H EC)) (I s0 (I (b6 (O (E GA)) H8) (I (b6 (O (E GA)) Fz) (I (b6 (J LS) (Z (O (F HZ)) Ga)) (I (b6 (J LS) Gc) a3))))) qag
lemma gJ:V nm fo 9:=Z (O LS) X3
lemma X4:V xq ec 4:=d8 (O (H EC)) a3 (F (E q7))
abbrev GK:=G CS
lemma X5:V xj ea 4:=Z (J (F GK)) (Z (O (G GA)) X4)
lemma X6:V aa7 ec 4:=Z (O (F GK)) X5
lemma Gd:V yq ec 4:=Z (J (E GK)) X6
lemma X7:V kg ec 6:=Z (O (E GK)) G8
abbrev LD:=H GK
abbrev MX:=J LD
lemma X8:V ly eo 8:=d8 (J (G EC)) (I (b6 MX Gd) (I (b6 MX X7) a3)) (E (E q7))
lemma Ge:V yn el 8:=Z (O LD) X8
lemma D6:V lu ed 6:=Z (J (G GK)) X1
lemma G9:V kn ed 6:=Z (O (G GK)) D6
abbrev CE:=E c4
abbrev EQ:=F CE
lemma N5:V vq ee 4:=Z (J (F EQ)) Z1
lemma N6:V vr ed 4:=Z (O (F EQ)) N5
abbrev KA:=E EQ
abbrev MF:=J KA
lemma H0:V lf ej 6:=d8 (O (G EC)) (I (b6 MF N6) a3) (H (E q7))
abbrev ED:=E j9
lemma H1:V nx ej 8:=d8 (J (F ED)) (I (b6 MF G9) (I H0 a3)) (G (E q7))
lemma X9:V pu el 8:=Z (O KA) H1
abbrev LE:=H EQ
lemma gK:V lz el 7:=Z (J LE) s0
abbrev MY:=O LE
lemma Gf:V sx el 10:=d8 (O (F ED)) (I (b6 MY D8) (I Ge (I X9 (I gK a3)))) (F (H q7))
lemma Y0:V vj eb 4:=d8 (J (E ED)) a3 (E (H q7))
lemma N7:V jo eb 6:=d8 (O (E ED)) (I Y0 a3) (H (H q7))
lemma Y1:V jo ea 6:=Z (O (G EQ)) N7
abbrev IA:=E CE
lemma H2:V lg ee 6:=Z (J (F IA)) Y1
lemma H3:V lg dy 6:=Z (O (F IA)) H2
lemma Gg:V yw dy 6:=Z (J (E IA)) H3
lemma Gh:V wd dz 6:=Z (O (E IA)) N7
lemma H4:V kq dz 6:=Z (J (H IA)) Gh
lemma B9:V jz dy 6:=Z (O (H IA)) H4
lemma N8:V kt dy 6:=Z (J (G IA)) B9
lemma gL:V zh dy 4:=Z (O (G IA)) Y0
abbrev GX:=H CE
lemma gM:V zr ec 4:=Z (J (F GX)) gL
lemma Gi:V 798723 ee 4:=Z (O (F GX)) gM
lemma N9:V xt ed 4:=Z (J (E GX)) Gi
lemma v0:V kn en 7:=d8 (J (H ED)) (I (b6 (O (E GX)) N9) (I (b6 (O (E GX)) N6) (I (b6 (J (H GX)) N5) a3))) (G (H q7))
lemma H5:V lu en 7:=Z (O (H GX)) v0
lemma gN:V py ep 7:=Z (O (G GX)) H5
lemma qah:a4 mu 39326144 ae8 gp ig 0x228638e5 10 [] gC ep=AB:=by decide +kernel
abbrev CI:=F b5
abbrev DH:=F f3
abbrev GN:=G CE
abbrev IB:=F CI
abbrev LT:=F GN
lemma gO:V lk fs 10:=Z (J (E GN)) (d8 (a7 (J IB) (F (F DH))) (I (b6 (J LT) Gd) (I (b6 (O LT) Gg) (I (b6 (O LT) N8) (I (Z (J (G GX)) (d8 (O (H ED)) (I H5 a3) (F (G q7)))) (I gN a3))))) qah)
lemma gP:V me eb 6:=Z (J (H GN)) D6
lemma O0:V pe ea 4:=Z (O (H GN)) D8
lemma C0:V jt eo 7:=d8 (J (G ED)) a3 (E (G q7))
lemma Y2:V jo el 7:=Z (J (G GN)) C0
lemma Y3:V 1430 eg 4:=Z (O (G GN)) i7
abbrev CG:=H c4
abbrev IC:=F CG
lemma Y4:V sp eg 4:=Z (J (F IC)) Y3
lemma H6:V tr ea 4:=Z (O (F IC)) Y4
lemma Gj:V 172074 ed 4:=Z (O (E IC)) (Z (J (E IC)) X6)
lemma O1:V s5 dz 4:=Z (J (H IC)) Gj
lemma Gk:V yx ed 4:=Z (O (H IC)) O1
lemma Y5:V rn ef 6:=Z (J (G IC)) X2
lemma Y6:V lq ea 6:=Z (O (G IC)) Y5
abbrev EP:=E CG
abbrev JV:=F EP
abbrev ME:=J JV
lemma Gl:V xd ej 8:=d8 (O (G ED)) (I (b6 ME H6) (I (b6 MF Gk) (I (b6 ME Y6) a3))) (H (G q7))
abbrev EE:=H j9
lemma O2:d5 tj 5:=w9 (J (F EE)) a3 (G (G q7))
lemma gQ:d5 nr 5:=d9 (Z (J (E EP)) (b9 O2))
lemma D7:d5 lc 5:=d9 (Z (O (E EP)) (b9 gQ))
lemma O3:d5 sf 5:=d9 (Z (J (H EP)) (b9 D7))
lemma Y7:d5 lf 5:=d9 (Z (O (H EP)) (b9 O3))
lemma Y8:V pf ea 4:=Z (J (G EP)) D8
lemma gR:V pd el 10:=d8 (O (F EE)) (I (b6 (O (G EP)) gP) (I (b6 MY O0) (I Y2 (I (Z (O JV) Gl) (I (c0 3567 Y7) (I (b6 MY Y8) a3)))))) (J (F t4))
abbrev ID:=H CG
lemma gS:V s3 ft 10:=Z (J (F ID)) gR
lemma Gm:V xp dy 4:=Z (J (E ID)) s1
lemma gT:V L1 ec 4:=Z (O (E ID)) Gm
lemma Gn:V tv eo 7:=Z (J (H ID)) C0
lemma Y9:V me ef 6:=Z (O (H ID)) X2
lemma Z0:V ja eo 10:=d8 (a7 (O IB) (E (F DH))) (I C0 (I X8 (I (b6 MX gT) (I Gn (I (b6 MX (Z (J (G ID)) Y9)) a3))))) (J (O (F t4)))
lemma gU:V jl fl 10:=Z (O (G ID)) Z0
abbrev IE:=G CG
lemma Zi:V oz fa 10:=d8 (J (E EE)) (I (Z (O (F IE)) v0) (I (Z (J (E IE)) v0) (I (Z (O (E IE)) v0) (I (Z (J (H IE)) v0) a3)))) (O (O (F t4)))
lemma Cf:V xl dy 7:=d8 (O (E EE)) (I Gg a3) (F (E t4))
lemma F7:V ph ei 6:=Z (J (G IE)) H4
abbrev CZ:=G c4
abbrev IF:=F CZ
lemma Zj:V lq dy 6:=Z (J (F IF)) w7
lemma Cg:d5 yy 5:=d9 (Z (J (E IF)) (b9 O3))
lemma y4:d5 rn 5:=d9 (Z (O (E IF)) (b9 Cg))
lemma S9:d5 rg 5:=d9 (Z (J (H IF)) (b9 y4))
abbrev HM:=E CI
lemma Ch:V js dy 9:=d8 (a7 (J HM) (H (F DH))) (I Cf (I (Z (O (G IE)) F7) (I Zj (I (Z (O (F IF)) w7) (I (c0 4031 S9) a3))))) (E (E t4))
lemma Zk:V se eb 9:=Z (O (H IF)) Ch
lemma Ci:V xg dy 6:=Z (J (G IF)) w7
lemma Zl:V ry dy 6:=Z (O (G IF)) w7
lemma T0:V ou dy 7:=d8 (J (H EE)) (I Zl a3) (H (E t4))
abbrev IG:=E CZ
lemma Cj:V mu dy 9:=d8 (a7 (J IB) (G (F DH))) (I N8 (I Ci (I (Z (J (F IG)) T0) (I Cf a3)))) (G (E t4))
lemma Zm:V aa4 ed 4:=Z (J (E IG)) N6
lemma D0:V rk ed 4:=Z (O (E IG)) Gm
lemma Zn:V wq ed 7:=d8 (O (H EE)) (I D6 (I Zm (I D0 a3))) (F (H t4))
lemma T1:d5 py 5:=d9 (Z (O (H IG)) (b9 y4))
lemma Ck:V nh dy 9:=d8 (J (G EE)) (I Zl (I Ci (I w7 (I (Z (J (H IG)) Zn) (I (c0 4031 T1) a3))))) (E (H t4))
lemma T2:V xf eb 9:=Z (J (G IG)) Ck
lemma T3:V jc eb 9:=Z (O (G IG)) Ck
abbrev IH:=H CZ
lemma Zo:V oz eb 9:=Z (J (F IH)) T3
lemma B2:d5 jz 5:=w9 (O (G EE)) a3 (H (H t4))
lemma K8:d5 ve 5:=d9 (Z (O (F IH)) (b9 B2))
lemma D1:d5 li 5:=d9 (Z (J (E IH)) (b9 K8))
lemma t1:d5 kx 5:=d9 (Z (O (E IH)) (b9 D1))
lemma Cl:d5 lx 5:=d9 (Z (J (H IH)) (b9 t1))
lemma F8:d5 vb 5:=d9 (Z (O (H IH)) (b9 Cl))
lemma x7:d5 sh 5:=d9 (Z (J (G IH)) (b9 F8))
lemma K9:d5 kq 5:=d9 (Z (O (G IH)) (b9 x7))
abbrev II:=G CZ
lemma L2:d5 jt 5:=d9 (Z (J (F II)) (b9 K9))
lemma Cm:d5 xo 5:=d9 (Z (O (F II)) (b9 y4))
lemma Cn:d5 jv 5:=d9 (Z (J (E II)) (b9 Cm))
lemma Co:d5 jq 5:=d9 (Z (O (E II)) (b9 Cn))
lemma T4:d5 kk 5:=d9 (Z (J (H II)) (b9 Co))
abbrev EF:=G j9
lemma Cp:d5 ku 7:=w9 (J (F EF)) (I B2 (I L2 (I (d9 (Z (O (H II)) (b9 T4))) (I T4 a3)))) (G (H t4))
lemma Cq:d5 pu 7:=d9 (Z (J (G II)) (b9 Cp))
abbrev CJ:=F b7
abbrev IJ:=F CJ
lemma D2:d5 vv 7:=d9 (Z (J (F IJ)) (b9 (d9 (Z (O (G II)) (b9 Cq)))))
lemma Cr:d5 kv 7:=d9 (Z (O (F IJ)) (b9 D2))
lemma Cs:V wg dy 4:=Z (J (E IJ)) O1
lemma Zp:V tm dy 4:=Z (O (E IJ)) Cs
lemma T5:V nr eh 6:=Z (J (H IJ)) G9
lemma Zq:V zn dy 6:=Z (O (H IJ)) T5
lemma Zr:V oe dy 9:=d8 (O (F EF)) (I B9 (I (c0 4031 Cr) (I T0 (I Cs (I Zp (I Zq (I (c0 4031 K8) a3))))))) (F (G t4))
lemma Zs:V yz eb 9:=Z (J (G IJ)) Zr
lemma Zt:V sv ee 9:=Z (O (G IJ)) Zs
abbrev FD:=E CJ
lemma Zu:V md el 8:=Z (O (E FD)) X9
lemma T6:V kz eb 7:=d8 (J (E EF)) (I (c0 3583 K9) a3) (F (F q8))
lemma zL:a4 kl vg yr oc 2080 2146 9 [63,gj,fx] Pg eb=AB:=by decide +kernel
abbrev FJ:=H CJ
abbrev KP:=G FD
abbrev KT:=E FJ
abbrev MQ:=J KT
abbrev MR:=J KP
lemma Ct:V kl eb 9:=g2 (b4 gj (O (F FJ)) (a8 (a7 (O HM) (F (E DH))) (I (Z (O (F FD)) Ge) a3) (E (G t4))) (b3 MQ (b4 63 (O KP) (a8 (a7 (O HM) (E (E DH))) (I (Z (J (E FD)) H5) a3) (H (G t4))) (b3 (J (F FJ)) (b4 fx (O (H FD)) (a8 (a7 (O HM) (H (E DH))) (I Zu a3) (G (G t4))) (b3 MR (a8 (a7 (O HM) (G (E DH))) (I gP (I (Z (J (H FD)) T6) a3)) zL)))))))
lemma Cu:V vx eb 10:=d8 (O (E EF)) (I Ct a3) (E (F q8))
lemma Cv:d5 aa8 6:=w9 (J (H EF)) (I O2 a3) (H (F q8))
lemma y5:d5 jo 5:=d9 (Z (O KT) (b9 t1))
lemma D3:d5 lg 5:=d9 (Z (J (H FJ)) (b9 y5))
lemma D4:d5 rh 8:=w9 (O (H EF)) (I Cv (I D2 (I D3 (I y4 a3)))) (G (F q8))
lemma Cw:d5 jl 8:=d9 (Z (O (H FJ)) (b9 D4))
abbrev Op:=m8 d4 tc Pk eb
abbrev zH:=C8 d4 tc wf il jd
abbrev q1d:List j4:=[⟨0,Nat.sub 0x963924924924 (g6 Op),Op⟩]
lemma zM:q1d.all (zH 14)=AB:=by decide +kernel
lemma F9:V sl eu 7:=d8 (J (G EF)) a3 (F (E q8))
lemma T7:V kr fb 7:=Z (J (G FJ)) F9
lemma Cx:V kr ex 7:=Z (O (G FJ)) T7
abbrev HB:=G CJ
lemma L3:V kr ev 7:=Z (J (F HB)) Cx
lemma Cy:V af6 eg 4:=Z (O (F HB)) Y4
lemma Cz:V mq ev 7:=Z (J (E HB)) L3
abbrev t2wPGl:=H CI
abbrev KM:=O t2wPGl
lemma Da:V iq ev 10:=d8 (a7 KM (E (H DH))) (I L3 (I (b6 (J (H HB)) Cy) (I Cz (I (Z (O (E HB)) v0) a3)))) (E (E q8))
lemma Db:V gz fq 10:=Z (O (H HB)) Da
lemma Zv:V rn dy 6:=Z (J (G HB)) w7
abbrev CN:=E b7
abbrev GB:=F CN
lemma Zw:V 6293016 eg 4:=Z (O (F GB)) gL
lemma Dc:V af8 ee 4:=Z (J (E GB)) Zw
lemma L4:V ky ey 10:=d8 (O (G EF)) (I (b6 (O (E GB)) Ci) (I (b6 (O (E GB)) Zv) (I (Z (O (G HB)) Y2) (I (Z (J (F GB)) Y2) (I (b6 (J (H GB)) Dc) (I (b6 (J (H GB)) Gi) a3)))))) (G (E q8))
lemma Zx:V la ey 10:=Z (O (H GB)) L4
lemma Dd:V gz ew 10:=Z (J (G GB)) Da
abbrev IK:=E CN
lemma Zy:V pt dy 6:=Z (O (F IK)) B9
lemma L5:d5 nd 5:=d9 (Z (J (E IK)) (b9 y5))
lemma B3:d5 tb 5:=d9 (Z (O (E IK)) (b9 L5))
abbrev EG:=F k4
lemma T8:V ky ep 10:=d8 (J (F EG)) (I (Z (O (G GB)) v0) (I (Z (J (F IK)) v0) (I (b6 (O LT) Zy) (I (c0 4023 B3) a3)))) (H (H q8))
lemma Zz:V ir ep 10:=Z (J (H IK)) T8
lemma De:V la fe 10:=Z (O (H IK)) gR
abbrev HC:=H CN
lemma L6:V 3380 ei 4:=Z (J (F HC)) (Z (O (G IK)) (Z (J (G IK)) X4))
lemma aA:V lh dy 6:=Z (J (E HC)) H3
lemma Df:V rf dy 6:=Z (O (E HC)) H3
lemma T9:V ln dy 8:=d8 (O (F EG)) (I (Z (O (F HC)) L6) (I aA (I Df a3))) (E (G q8))
lemma B4:V jh ek 8:=Z (J (H HC)) T9
abbrev DI:=E f3
abbrev EU:=G CI
abbrev FN:=G CN
lemma Dg:V jh dy 8:=g2 (b4 gl (O (H FN)) (m1 [] (b6 (O (H HC)) B4)) (b3 (J (G FN)) (b4 63 (O (E FN)) (a8 (a7 (O EU) (G (G DH))) (I (Z (J (G HC)) F9) a3) (H (G q8))) (b3 (J (H FN)) (b4 fx (O (F FN)) (a8 (a7 (O EU) (F (F DI))) (I (Z (O (G HC)) F9) a3) (G (G q8))) (b3 (J (E FN)) (a8 (a7 (O EU) (E (F DI))) (I (Z (J (F FN)) B9) (I B9 a3)) (J (F t5)))))))))
lemma Dh:V my dy 8:=Z (O (G FN)) Dg
abbrev CB:=H b7
abbrev GO:=F CB
lemma L7:V jq dy 6:=Z (J (F GO)) w7
lemma U0:V jv dy 6:=Z (O (F GO)) w7
abbrev CR:=E b5
abbrev FO:=F CR
abbrev LF:=J FO
lemma U1:V ir dy 9:=d8 (a7 LF (H (F DI))) (I N8 (I L7 (I w7 (I B9 (I U0 a3))))) (J (O (F t5)))
lemma zN:a4 gu ko kd gi lj 0x229249249268618a2 11 [63,gj,gf,fx,gl] Pz dy=AB:=by decide +kernel
abbrev ER:=E CB
abbrev JX:=J EU
abbrev JY:=F ER
abbrev MG:=O JY
lemma aB:V gu dy 11:=g2 (b4 63 (O (E FN)) (a8 (a7 JX (H (H DH))) (I Db a3) (H (E q8))) (b3 MG (b4 gj (O (G GO)) (a8 (a7 JX (G (H DH))) (I Zx a3) (F (H q8))) (b3 (J JY) (b4 fx (O (F FN)) (a8 (a7 JX (F (G DH))) (I Dd a3) (E (H q8))) (b3 MR (b4 gf (O (H GO)) (a8 (a7 JX (E (G DH))) (I Zz a3) (G (H q8))) (b3 (J (G GO)) (b4 gl (O (H FN)) (a8 (a7 JX (H (G DH))) (I De a3) (F (G q8))) (b3 (J (H GO)) (a8 (a7 JX (G (F DI))) (I T9 (I Dh (I U1 (I (Z (J (E GO)) U1) (I Gm (I Df (I w7 (I (Z (O (E GO)) F7) (I L7 (I N8 (I Dg a3))))))))))) zN)))))))))))
lemma aC:V vc dy 11:=Z (J (E ER)) aB
abbrev HN:=H CB
lemma G0:V kk ek 6:=Z (J (H HN)) z5
lemma aD:V yl ej 7:=d8 (J (E EG)) (I (b6 ME H6) a3) (E (E t5))
lemma aE:V sc fe 7:=Z (O (H HN)) aD
lemma aG:V vh ee 6:=Z (O (G HN)) z5
abbrev FB:=G CB
lemma Di:V ld dy 4:=Z (J (F FB)) Z3
lemma zO:a4 gy ov oq ic iy 0x22922 9 [gj,gf,fx,gl] Qf dy=AB:=by decide +kernel
abbrev KI:=H FB
abbrev KQ:=O FO
abbrev ML:=J KI
lemma aH:V gy dy 9:=g2 (b4 fx (O (F FN)) (a8 (a7 KQ (F (E DI))) (I (Z (J (E HN)) v0) a3) (O (O (F t5)))) (b3 ML (b4 gf (O (H GO)) (a8 (a7 KQ (E (E DI))) (I (Z (O (E HN)) v0) a3) (F (E t5))) (b3 (O (E FB)) (b4 gl (O (H FN)) (a8 (a7 KQ (H (E DI))) (I (b6 (O (H HC)) G0) (I (b6 (J (G HN)) U0) (I aE a3))) (H (E t5))) (b3 (J (E FB)) (b4 gj (O (G GO)) (a8 (a7 KQ (G (E DI))) (I (b6 (O (E GB)) U0) (I (b6 (O (E GB)) L7) (I (b6 (J (H GB)) aG) (I (b6 (J (H GB)) N5) a3)))) (G (E t5))) (b3 (O (F FB)) (a8 (a7 KQ (F (H DI))) (I U0 (I Di (I L7 a3))) zO)))))))))
lemma U2:V ky dy 9:=Z (O KI) U1
abbrev Oq:=m8 d4 tc Qg dy
abbrev zI:=C8 d4 tc wf il jb
abbrev q1e:List j4:=[⟨0,Nat.sub 0x24925964924 (g6 Oq),Oq⟩]
lemma zP:q1e.all (zI 14)=AB:=by decide +kernel
lemma aI:V mq fc 7:=Z (O (G FB)) F9
abbrev CP:=G b7
abbrev GY:=F CP
lemma D5:V po eg 6:=Z (J (F GY)) F7
lemma aJ:V li dz 6:=Z (O (F GY)) B9
lemma Dj:V km fc 10:=d8 (O (E EG)) (I aI (I (b6 (J (E GY)) D5) (I (b6 (J (E GY)) Zw) (I (b6 (O (E GY)) aJ) a3)))) (F (H t5))
lemma aK:V kr fg 7:=Z (O (H GY)) T7
lemma U3:V kr es 7:=Z (J (G GY)) aK
abbrev FE:=E CP
lemma aL:V oj es 7:=Z (J (F FE)) F9
lemma L9:V ml eh 6:=Z (O (F FE)) B9
lemma aM:V lx dz 6:=Z (J (E FE)) L9
lemma Dk:d5 ml 5:=d9 (Z (O (E FE)) (b9 Cl))
lemma zQ:a4 iu sw rp mv ig 0x248a38a2 10 [] Qi es=AB:=by decide +kernel
abbrev GP:=E CR
abbrev KE:=H FE
abbrev LG:=J GP
abbrev MI:=J KE
lemma aO:V iu es 10:=d8 (a7 LG (H (H DI))) (I (Z (O (G GY)) U3) (I aL (I (b6 MI aM) (I U3 (I (c0 3055 Dk) a3))))) zQ
lemma aP:V ll er 10:=Z (J (G FE)) Z0
abbrev IL:=H CP
lemma aQ:V gx fm 10:=Z (J (F IL)) Dj
lemma aR:V lm eu 10:=Z (J (E IL)) Dj
lemma Dl:V li eo 7:=Z (O (H IL)) C0
lemma aS:V vb er 7:=Z (J (G IL)) Dl
abbrev HO:=G CP
lemma aT:V ss er 10:=d8 (J (H EG)) (I aS (I (Z (O (G IL)) Gn) (I (Z (J (F HO)) Dl) (I (Z (O (F HO)) Gn) a3)))) (E (H t5))
lemma aU:V ae5 eg 4:=Z (O (E HO)) X4
lemma aV:V tm eh 4:=Z (J (H HO)) Cs
lemma zR:a4 iu sw rp mv ig 0x239658a2 10 [] Qm ev=AB:=by decide +kernel
lemma aW:V iu ev 10:=d8 (a7 LG (E (G DI))) (I Cz (I L3 (I (b6 (J (H HB)) aU) (I (b6 (O (H HO)) aV) (I (b6 (O (H HO)) L9) a3))))) zR
lemma aX:V oj fm 7:=Z (O (G HO)) F9
lemma Dm:V ub dz 6:=d8 (O (H EG)) a3 (E (G t5))
abbrev CA:=F a9
abbrev FK:=F CA
lemma Dn:V wn dz 6:=Z (J (F FK)) L9
lemma aY:V kz dz 8:=Z (O (F FK)) B4
lemma M0:V rl dz 8:=Z (J (E FK)) aY
lemma Do:V ua dz 9:=d8 (J (G EG)) (I Dm (I Dn (I Gh (I M0 a3)))) (H (G t5))
lemma U4:V ul dz 4:=Z (O (E FK)) Y0
lemma Dp:V os dz 7:=d8 (O (G EG)) (I H4 a3) (G (G t5))
lemma aZ:V s2 dy 6:=Z (J (H FK)) H3
abbrev EH:=E k4
lemma Dq:V nz dy 9:=d8 (J (F EH)) (I Gg (I Df (I N8 (I H3 (I aZ a3))))) (F (F q9))
lemma U5:V lw dz 9:=Z (O (H FK)) Dq
lemma zS:a4 ju uv uc ib jb 0x218e69a4863 11 [63,4032,fx] Qs fm=AB:=by decide +kernel
abbrev KJ:=G FK
lemma bA:V lx er 7:=Z (O KJ) C0
lemma zT:a4 iu sw rp mv iy 0x22922 9 [63,4032,fx,gl] Qx dz=AB:=by decide +kernel
abbrev DJ:=H f3
abbrev ES:=E CA
abbrev LH:=G ES
abbrev LI:=E ES
abbrev LU:=F ES
abbrev MZ:=J LH
abbrev NA:=J LI
lemma Dr:V iu dz 9:=g2 (b4 63 MZ (a8 (a7 LG (F (F DJ))) (I bA a3) (E (F q9))) (b3 MG (b4 4032 (J (H ES)) (a8 (a7 LG (E (F DJ))) (I aI a3) (H (F q9))) (b3 (O (H ES)) (b4 fx NA (a8 (a7 LG (H (F DJ))) (I U3 a3) (G (F q9))) (b3 (O LI) (b4 gl (J LU) (a8 (a7 LG (G (F DJ))) (I aX a3) (F (E q9))) (b3 (O LU) (a8 (a7 LG (F (E DJ))) (I Dm (I O1 (I aM a3))) zT)))))))))
lemma bB:V vk dz 6:=Z (O LH) N7
lemma zU:a4 ju uv uc ib jy 0x228a48e49a1861 11 [63,4032,fx,gl] Qy dz=AB:=by decide +kernel
abbrev FP:=H CA
abbrev KU:=E FP
abbrev MM:=J KJ
abbrev MS:=J KU
lemma bC:V ab8 dz 11:=Z (O KU) (g2 (b4 63 MZ (a8 (a7 (O GP) (G (H DI))) (I (Z (J (E HO)) aT) a3) (H (H t5))) (b3 MG (b4 fx NA (a8 (a7 (O GP) (F (G DI))) (I aO a3) (G (H t5))) (b3 MS (b4 4032 (J (H ES)) (a8 (a7 (O GP) (H (G DI))) (I (Z (J (G HO)) aW) a3) (F (G t5))) (b3 (O (F FP)) (b4 gl (J LU) (a8 (a7 (O GP) (G (G DI))) (I aX (I (b6 MM Do) (I (b6 MM Dn) (I (b6 MM O1) (I (b6 MM U4) (I (b6 MM Dp) (I (b6 MM U5) a3))))))) zS) (b3 (O LU) (a8 (a7 (O GP) (E (E DJ))) (I Do (I U5 (I Dr (I U4 (I Dn (I Dp (I bB (I aY (I (Z (J (F FP)) M0) a3))))))))) zU))))))))))
lemma U6:V ln ee 8:=Z (O (H FP)) Dh
lemma M1:V rl ef 8:=Z (J (G FP)) U6
lemma bD:V rm ea 9:=Z (O (G FP)) Dr
lemma bE:V wh eb 5:=d8 (O (F EH)) a3 (E (E q9))
abbrev FC:=G CA
lemma Ds:V yg eb 5:=Z (O (F FC)) bE
lemma zV:a4 tn 704676736 67266560 iv 32 33 7 [] Ra eb=AB:=by decide +kernel
lemma M2:V tn eb 7:=d8 (J (E EH)) (I Ds a3) zV
lemma U7:V ug ea 7:=Z (J (E FC)) M2
lemma Dt:V yj ea 7:=Z (O (E FC)) U7
lemma zW:a4 jm ae2 67266604 gp 0 0 8 [fx] Rc eh=AB:=by decide +kernel
abbrev JG:=H CR
abbrev KC:=H FC
abbrev MP:=J KC
lemma bF:V jm eh 8:=g2 (b4 fx (O KC) (a8 (a7 (J JG) (H (E DJ))) (I (b6 MP Dt) a3) (H (E q9))) (b3 ML (a8 (a7 (J JG) (G (E DJ))) a3 zW)))
lemma U8:V jm ee 8:=Z (J (G FC)) bF
lemma bG:V jm ef 8:=Z (O (G FC)) U8
lemma zX:a4 oe ab4 zf gk iy 0x22822 8 [] Rd a5=AB:=by decide +kernel
lemma bH:d5 oe 8:=w9 (O (E EH)) (I K8 (I Cr (I B2 a3))) zX
abbrev CH:=E a9
abbrev HP:=F CH
lemma bI:d5 ze 8:=d9 (Z (J (F HP)) (b9 bH))
lemma B5:d5 ox 8:=d9 (Z (O (F HP)) (b9 bI))
lemma Du:d5 sy 8:=d9 (Z (J (E HP)) (b9 B5))
lemma Dv:d5 wx 5:=d9 (Z (O (E HP)) (b9 y5))
lemma Dw:V tk ef 8:=Z (J (H HP)) M1
lemma G1:d5 s2 5:=d9 (Z (O (H HP)) (b9 Dv))
lemma zY:a4 ab7 684757008 354893869 ib ig 0x24864921 10 [] Re ef=AB:=by decide +kernel
abbrev GC:=E CH
lemma Dx:V ri ei 4:=Z (J (F GC)) Gb
lemma B6:V kv em 8:=d8 (O (H EH)) (I (c0 3807 Dk) (I (b6 (O (F GC)) Dx) a3)) (F (H q9))
lemma B7:d5 nt 5:=d9 (Z (O (E GC)) (b9 x7))
lemma zZ:a4 js xe xr gk iy 0x23922 9 [gc,fz,gb,gg] Rj ea=AB:=by decide +kernel
abbrev FL:=H CH
abbrev LJ:=E FL
abbrev LV:=F FL
lemma bJ:V js ea 9:=g2 (b4 gg (J LJ) (a8 (a7 (J HM) (F (H DJ))) (I (Z (J (G HP)) bA) a3) (G (E q9))) (b3 (O LJ) (b4 gc (J LV) (m1 [gg] (b6 (O (G HP)) Ch)) (b3 (O LV) (b4 gb (J (G GC)) (a8 (a7 (J HM) (E (H DJ))) (I (Z (J (E GC)) B6) a3) (E (H q9))) (b3 (O (G GC)) (b4 fz (J (H GC)) (a8 (a7 (J HM) (H (H DJ))) (I Gl a3) (H (H q9))) (b3 (O (H GC)) (a8 (a7 (J HM) (G (H DJ))) (I Y6 (I H6 (I (c0 4079 B7) a3))) zZ)))))))))
lemma bK:V se ef 9:=Z (J (H FL)) bJ
lemma bM:V lf ec 6:=Z (J (G FL)) Y9
abbrev GE:=G CH
lemma Dy:V 58254 eg 5:=Z (J (E GE)) Ds
lemma Dz:V aa9 eg 7:=d8 (O (G EH)) (I Dy a3) (J (F x9))
lemma Ea:V rv ed 7:=Z (O (E GE)) Dz
lemma G2:d5 nl 5:=d9 (Z (J (G GE)) (b9 D3))
lemma w6:d5 lh 5:=d9 (Z (O (G GE)) (b9 G2))
abbrev CD:=H a9
abbrev EV:=F CD
lemma U9:d5 rf 5:=d9 (Z (J (F EV)) (b9 w6))
lemma V0:d5 kt 5:=d9 (Z (O (F EV)) (b9 U9))
lemma qa:a4 ja uu ur gk jr 0x9228e3921 9 [gj,fx,gl] Rr ed=AB:=by decide +kernel
abbrev DK:=G f3
abbrev KV:=H EV
abbrev LK:=E EV
abbrev LL:=H GE
abbrev LW:=G EV
abbrev NB:=J KV
abbrev NC:=J LK
abbrev ND:=O LL
lemma Eb:V ja ed 9:=g2 (b4 gj (J LW) (a8 (a7 (O IB) (H (G DJ))) (I (d8 (J (G EH)) (I v0 a3) (E (G q9))) a3) (H (G q9))) (b3 MQ (b4 fx NB (a8 (a7 (O IB) (G (G DJ))) (I H1 a3) (G (G q9))) (b3 (O KV) (b4 gl NC (a8 (a7 (O IB) (F (F DK))) (I (b6 ND Ea) (I (b6 ND D0) (I (Z (J LL) H0) a3))) (O (F x9))) (b3 (O LK) (a8 (a7 (O IB) (E (F DK))) (I Ea (I D0 (I (c0 3967 V0) (I (c0 3967 Y7) (I G9 (I N9 a3)))))) qa)))))))
lemma bN:V mt ed 9:=Z (O LW) Eb
abbrev FQ:=E CD
lemma Ec:V se eg 9:=Z (J (F FQ)) bN
lemma bO:V jl ea 9:=Z (O (F FQ)) Ec
lemma bP:V uz dz 6:=Z (O (E FQ)) Gh
lemma qb:a4 jl yh yu gk ig 0x228a4923 9 [63,gj,gf,fx] Rt dz=AB:=by decide +kernel
abbrev GQ:=H CD
abbrev KW:=H FQ
lemma bQ:V jl dz 9:=g2 (b4 gf (O (F GQ)) (a8 (a7 (O JG) (F (G DJ))) (I (b6 (J (F GE)) z5) (I (b6 MX (Z (O (H FL)) Y9)) (I (b6 MX bM) (I (b6 (J (F GE)) Z2) (I (c0 3063 (d9 (Z (O (G FL)) (b9 L5)))) a3))))) (G (H q9))) (b3 (J (E GQ)) (b4 63 MZ (a8 (a7 (O JG) (E (G DJ))) (I (Z (O (F GE)) aS) a3) (F (G q9))) (b3 (J (F GQ)) (b4 fx NA (m1 [63,gf] (b6 (J (E FQ)) bO)) (b3 (O (G FQ)) (b4 gj (O KW) (a8 (a7 (O JG) (H (F DK))) (I (b6 (J KW) bP) (I (c0 3067 Y7) a3)) (J (E x9))) (b3 (J (G FQ)) (a8 (a7 (O JG) (G (F DK))) (I (c0 3071 Y7) (I Z2 (I Z3 (I bP (I z5 a3))))) qb)))))))))
lemma bS:V mt ee 9:=Z (O (E GQ)) bQ
lemma Ed:V mb ee 9:=Z (J (H GQ)) bS
lemma bT:V ny ef 6:=Z (O (H GQ)) F7
lemma M3:V vp eg 7:=Z (J (G GQ)) Dt
lemma bU:d5 ja 8:=d9 (Z (O (G GQ)) (b9 D4))
abbrev GR:=G CD
lemma bV:d5 ll 8:=d9 (Z (J (F GR)) (b9 bU))
lemma V1:d5 mb 8:=d9 (Z (O (F GR)) (b9 bV))
lemma V2:V sq ea 7:=Z (J (E GR)) Dz
lemma bW:V 11182122 ee 6:=Z (O (E GR)) D5
abbrev BY:=G a9
abbrev FF:=F BY
abbrev HQ:=G CR
lemma bX:V ks eh 8:=g2 (b4 fx (O KC) (a8 (a7 (O HQ) (G (E DK))) (I (b6 MP V2) a3) (J (O (H x9)))) (b3 ML (b4 gj (O (G GR)) (a8 (a7 (O HQ) (F (H DK))) (I (b6 (J (H GR)) bW) a3) (O (O (H x9)))) (b3 (J (F FF)) (b4 gf (O (H GR)) (a8 (a7 (O HQ) (E (H DK))) a3 (J (G x9))) (b3 (J (G GR)) (a8 (a7 (O HQ) (H (H DK))) a3 (J (O (G x9))))))))))
lemma bY:V nv ea 8:=Z (O (F FF)) bX
abbrev EI:=H k4
lemma V3:d5 oh 6:=d9 (Z (J (E FF)) (b9 (w9 (J (F EI)) a3 (F (F r0)))))
lemma Ee:d5 wc 6:=d9 (Z (O (E FF)) (b9 V3))
lemma bZ:d5 rd 6:=d9 (Z (J (H FF)) (b9 Ee))
lemma M4:d5 vo 6:=d9 (Z (O (H FF)) (b9 bZ))
abbrev EO:=E BY
abbrev JW:=E EO
abbrev KF:=G FF
abbrev KN:=F EO
abbrev MH:=O JW
abbrev MJ:=J KF
abbrev MN:=J JW
abbrev MO:=J KN
lemma cA:d5 kp 9:=d9 (g2 (b4 gj MH (a8 (a7 (J HQ) (F (E DK))) (I Ed a3) (J (O (E x9)))) (b3 MQ (b4 63 MN (a8 (a7 (J HQ) (E (E DK))) (I Y9 (I bT (I (c0 4094 t1) a3))) (O (O (E x9)))) (b3 (J (F FJ)) (b4 4032 MO (a8 (a7 (J HQ) (H (E DK))) (I M3 (I (c0 4093 V1) a3)) (J (H x9))) (b3 (O KN) (b4 fx MJ (a8 (a7 (J HQ) (G (H DK))) (I (c0 4079 V1) (I bY a3)) (O (O (G x9)))) (b3 (O KF) (a8 (a7 (J HQ) (F (G DK))) (I (b9 V1) (I (b9 x7) (I (b9 M4) a3))) (E (F r0))))))))))))
lemma Ef:V md ej 8:=Z (O (G EO)) H1
abbrev GF:=H BY
lemma cB:V pp fd 7:=Z (O (F GF)) Dl
lemma Eg:V pp ei 6:=Z (J (E GF)) F7
abbrev BZ:=H b5
abbrev DL:=F f4
abbrev EY:=F BZ
abbrev FG:=G BY
abbrev KR:=J EY
lemma cC:V it ei 9:=g2 (b4 fx (O (F FG)) (a8 (a7 KR (E (G DK))) (I (Z (J (G EO)) B6) a3) (H (F r0))) (b3 ML (b4 4032 (O (G GF)) (a8 (a7 KR (H (G DK))) (I (Z (J (F GF)) Ef) a3) (G (F r0))) (b3 (J (F FG)) (b4 gf (O (H GF)) (a8 (a7 KR (G (G DK))) (I cB a3) (F (E r0))) (b3 (J (G GF)) (b4 gl (O (E GF)) (a8 (a7 KR (F (F DL))) (I B6 a3) (E (E r0))) (b3 (J (H GF)) (a8 (a7 KR (E (F DL))) (I Eg (I Fz (I (c0 3839 Cr) a3))) (H (E r0)))))))))))
lemma Eh:V pa ei 9:=Z (J (E FG)) cC
lemma cD:d5 7456540 7:=d9 (Z (O (E FG)) (b9 D2))
lemma cE:d5 ot 7:=d9 (Z (J (H FG)) (b9 cD))
lemma B8:d5 mz 7:=d9 (Z (O (H FG)) (b9 cE))
lemma qc:a4 ia lp mf gn jy 0x258e78e38a48e4 13 [] Sj fb=AB:=by decide +kernel
abbrev CU:=F c6
abbrev IM:=F CU
lemma Ei:V jq ea 6:=Z (J (F IM)) G8
lemma cF:V zq ea 4:=Z (O (F IM)) Gp
lemma cG:V tu ej 8:=d8 (O (F EI)) (I (b6 ME Y8) (I (b6 ME O0) a3)) (G (E r0))
lemma M5:V s9 ej 8:=Z (J (E IM)) cG
lemma qd:a4 wl 3791655360 38738749440 gp jd 0x8618e5965963 10 [] Sl ej=AB:=by decide +kernel
lemma cH:V wl ej 10:=d8 (J (E EI)) (I (b6 ME Ei) (I (b6 ME H6) (I (b6 MF D0) (I (b6 ME cF) (I (b6 MF Gk) (I (b6 ME Y6) (I Gl (I M5 a3)))))))) qd
lemma V4:V lk fk 10:=Z (O (E IM)) cH
lemma cI:V rd dz 7:=Z (O (H IM)) T0
lemma qe:a4 iq ra re gk ip 0x8a2922 10 [] So fg=AB:=by decide +kernel
lemma cJ:V iq fg 10:=d8 (a7 KM (E (E DL))) (I aK (I (c0 2046 B3) (I (Z (J (H IM)) L3) (I (b6 (O (G IM)) (Z (J (G IM)) cI)) a3)))) qe
abbrev IN:=E CU
lemma cK:V gz fg 10:=Z (J (F IN)) cJ
lemma Ej:V wm et 8:=Z (O (F IN)) X8
lemma V5:V sk ea 4:=Z (O (E IN)) D8
lemma V6:V oi ej 8:=d8 (O (E EI)) (I (b6 ME cF) (I (b6 ME V5) a3)) (H (G r0))
lemma cL:V ad8 eo 8:=Z (J (H IN)) V6
lemma qf:a4 iq ra re gk ip 0x8e3923 9 [63,4032,gf,fx] Sy dz=AB:=by decide +kernel
abbrev HD:=H CU
lemma G3:V gz ef 9:=Z (O (F HD)) (g2 (b4 63 MZ (a8 (a7 KM (E (H DL))) (I (Z (J (E IN)) Ej) a3) (E (G r0))) (b3 MG (b4 gf (O (F GQ)) (a8 (a7 KM (H (H DL))) (I cL a3) (G (G r0))) (b3 (J (F HD)) (b4 4032 (J (H ES)) (a8 (a7 KM (G (H DL))) (I (Z (O (H IN)) H5) a3) (F (F r3))) (b3 (O (G IN)) (b4 fx NA (a8 (a7 KM (F (G DL))) (I U3 a3) (E (F r3))) (b3 (J (G IN)) (a8 (a7 KM (E (G DL))) (I (c0 3071 B3) (I X0 (I (c0 3071 K8) (I (c0 3071 O2) a3)))) qf))))))))))
lemma Ek:V mb ef 9:=Z (J (E HD)) Zk
lemma cM:V kz ef 8:=Z (J (H HD)) Dw
lemma V7:d5 ny 5:=d9 (Z (J (G HD)) (b9 D1))
lemma qg:a4 iz rz rt gi pk 0x9658629a4861962 11 [gc,fz,ga,fy,gg] Sz ef=AB:=by decide +kernel
abbrev CF:=E c6
abbrev FV:=G CU
abbrev FW:=F CF
abbrev GG:=E BZ
abbrev LM:=J GG
lemma cN:V iz ef 11:=g2 (b4 fz (O (G FV)) (a8 (a7 LM (G (F DL))) (I V4 a3) (F (H r0))) (b3 (J (F FW)) (b4 ga (O (H FV)) (a8 (a7 LM (F (E DL))) (I gO a3) (E (H r0))) (b3 (J (G FV)) (b4 gg (O (E FV)) (a8 (a7 LM (H (E DL))) (I cK a3) (H (H r0))) (b3 (J (H FV)) (b4 fy (O (F FV)) (a8 (a7 LM (G (E DL))) (I aP a3) (G (H r0))) (b3 (J (E FV)) (b4 gc (O (G HD)) (a8 (a7 LM (F (H DL))) (I Db a3) (F (G r0))) (b3 (J (F FV)) (a8 (a7 LM (H (G DL))) (I Dw (I (c0 4094 w6) (I G3 (I (Z (O (E HD)) Ek) (I X2 (I Z1 (I cM (I (Z (O (H HD)) Cj) (I (c0 4094 K9) (I (c0 4094 V7) a3)))))))))) qg)))))))))))
lemma cO:V ad1 ef 11:=Z (O (F FW)) cN
lemma El:V nn en 10:=Z (J (H FW)) T8
lemma Em:V rx em 8:=Z (J (G FW)) B6
lemma cP:V sj ev 8:=Z (O (G FW)) Em
lemma V8:V km ev 10:=d8 (J (H EI)) (I Cz (I (Z (O (H FW)) v0) (I cP a3))) (H (E r3))
abbrev HE:=E CF
lemma cQ:V lm fv 10:=Z (J (F HE)) V8
lemma G4:V kt ee 6:=Z (J (E HE)) H2
lemma cR:V nl ee 6:=Z (O (E HE)) H2
lemma En:V my ee 8:=Z (J (H HE)) B4
lemma cS:V nn ee 9:=Z (O (H HE)) U1
lemma V9:d5 pt 5:=d9 (Z (J (G HE)) (b9 L5))
lemma qh:a4 je tp tx gi pk 0x9618a29249249a6 11 [gc,fz,ga,fy,gg] Th ee=AB:=by decide +kernel
abbrev DM:=E f4
abbrev FX:=H CF
abbrev LN:=O GG
abbrev LX:=G FX
lemma cT:V je ee 11:=g2 (b4 ga (J LX) (a8 (a7 LN (F (F DM))) (I gU a3) (G (F r3))) (b3 (O LX) (b4 fy (J (H FX)) (a8 (a7 LN (E (F DM))) (I aR a3) (F (E r3))) (b3 (O (H FX)) (b4 fz (J (E FX)) (a8 (a7 LN (H (F DM))) (I El a3) (E (E r3))) (b3 (O (E FX)) (b4 gg (J (F FX)) (a8 (a7 LN (G (F DM))) (I cQ a3) (G (E r3))) (b3 (O (F FX)) (b4 gc (O (G HE)) (a8 (a7 LN (F (E DM))) (I (Z (O (F HE)) L4) a3) (F (H r3))) (b3 (J (F FV)) (a8 (a7 LN (E (E DM))) (I Gi (I Dc (I aG (I G4 (I cR (I bW (I U6 (I En (I cS (I (c0 4091 V9) a3)))))))))) qh)))))))))))
abbrev FH:=G CF
lemma cU:V ss dz 9:=Z (O (E FH)) U5
abbrev KG:=H FH
lemma cV:V ad9 ee 6:=Z (J KG) bT
lemma qi:a4 ir su rr gp iy 0x228a2 9 [] Tk eu=AB:=by decide +kernel
abbrev CW:=H c6
abbrev GH:=F CW
lemma W0:d5 um 5:=d9 (Z (J (F GH)) (b9 B3))
lemma W1:V ta dz 6:=d8 (O (H EI)) (I (c0 3071 W0) a3) (F (G r3))
lemma Eo:V jt dz 6:=Z (O (F GH)) H4
lemma cW:V zx ek 6:=Z (J (E GH)) D5
abbrev EZ:=H BZ
abbrev LO:=H GH
lemma cX:V jj dz 9:=g2 (b4 63 MZ (a8 (a7 (O EZ) (E (H DM))) (I (Z (O (G FH)) C0) a3) (G (H r3))) (b3 MG (b4 fx NA (a8 (a7 (O EZ) (H (H DM))) (I (b6 MI Dp) (I (b6 MI W1) (I (b6 MI Eo) (I (b6 (J (E FQ)) Y1) a3)))) (E (G r3))) (b3 MS (b4 gf (O (F GQ)) (a8 (a7 (O EZ) (G (H DM))) (I C0 a3) (H (G r3))) (b3 (O LO) (b4 gl (J LU) (a8 (a7 (O EZ) (F (G DM))) (I (b6 MM Eo) (I (b6 MM U4) (I (b6 MM W1) (I (b6 MM H4) (I (b6 (O (E GH)) cW) (I (c0 3039 W0) a3)))))) (G (G r3))) (b3 (J LO) (a8 (a7 (O EZ) (E (G DM))) (I Eo (I U4 (I (c0 3071 y5) (I W1 (I H4 a3))))) (F (F r4)))))))))))
lemma cY:V rc dz 9:=Z (J (G GH)) cX
lemma qj:a4 sr 139498320 354763789 gm jd 0x9218618e4925 11 [] Tr es=AB:=by decide +kernel
abbrev MK:=O KG
lemma cZ:V sr es 11:=d8 (J (G EI)) (I (c0 3055 D7) (I (b6 MI bB) (I (b6 MI (Z (J (E FH)) N7)) (I (b6 MI cI) (I (b6 MI cU) (I (Z (J (G FH)) (d8 (a7 LF (F (H DM))) (I (b6 MK G4) (I (b6 MK cV) (I (c0 3067 V3) a3))) qi)) (I (b6 MI cY) (I (b6 MI aJ) a3)))))))) qj
lemma dB:V rb fu 11:=Z (O (G GH)) cZ
abbrev IP:=E CW
lemma dC:V nz ee 9:=Z (J (F IP)) Dq
lemma dD:V pb dy 7:=d8 (O (G EI)) (I aA a3) (H (F r4))
abbrev EJ:=G k4
lemma dE:V yo eu 7:=d8 (J (F EJ)) (I (b6 (J KW) (Z (O (E IP)) H3)) a3) (G (F r4))
lemma dF:V ya dy 6:=d8 (O (F EJ)) a3 (F (E r4))
lemma M6:V vm ee 6:=Z (O (H IP)) dF
lemma qk:a4 mu 39326144 ae8 gp 2080 2274 9 [] Tx eu=AB:=by decide +kernel
lemma dG:V rh dz 9:=Z (O (G IP)) bQ
lemma ql:a4 vl 39326162 352674821 gi jb 0x248618619a4 11 [] Ty eu=AB:=by decide +kernel
lemma Ep:V ly en 8:=d8 (J (H EJ)) (I (b6 (O (E GX)) D0) (I (b6 (J (H GX)) G4) a3)) (G (E r4))
abbrev IQ:=H CW
lemma dH:V wp ep 8:=Z (O (F IQ)) Ep
lemma Eq:V sv en 10:=Z (J (E IQ)) (d8 (O (H EJ)) (I (Z (J (F IQ)) v0) (I (b6 (J LT) X6) (I (b6 (O LT) Zy) (I gN (I dH a3))))) (F (H r4)))
lemma qm:a4 ie lv lr gh jy 0x268a28a2965962 12 [gc,fz,gb,ga,fy] Ud ee=AB:=by decide +kernel
abbrev DN:=H f4
abbrev IR:=G CW
abbrev KB:=J EZ
lemma dI:V ie ee 12:=g2 (b4 ga (J LX) (a8 (a7 KB (H (E DM))) (I (Z (J (F FH)) L4) a3) (E (H r3))) (b3 (O LX) (b4 gc (O (G HE)) (a8 (a7 KB (G (E DM))) (I (Z (O (F FH)) aT) a3) (H (H r3))) (b3 (J (E IR)) (b4 gb (J (F IR)) (a8 (a7 KB (H (G DM))) (I dB a3) (E (F r4))) (b3 (O (F IR)) (b4 fy (J (H FX)) (a8 (a7 KB (F (F DN))) (I (d8 (O (E EJ)) (I (b6 MK G4) (I (b6 MK Dc) (I (b6 MK dC) (I (d8 (J (E EJ)) (I (c0 3067 y4) (I (b6 (J KW) (Z (O (F IP)) dD)) (I (b6 MK (Z (J (E IP)) dD)) (I (Z (J (H IP)) dE) (I dE (I (b6 MK M6) (I (b6 (J KW) (Z (J (G IP)) dF)) a3))))))) (E (E r4))) (I (d8 (a7 (J IB) (G (G DM))) (I (b6 MK G4) (I (c0 3067 T1) a3)) qk) (I (b6 (J KW) dG) (I (b6 MK M6) a3))))))) ql) a3) (H (E r4))) (b3 (O (G IQ)) (b4 fz (J (E FX)) (a8 (a7 KB (E (F DN))) (I Eq a3) (E (H r4))) (b3 (J (G IQ)) (a8 (a7 KB (H (F DN))) (I dC (I (Z (O (E IQ)) H2) (I H2 (I (Z (J (H IQ)) D5) (I Zt (I bS (I Ed (I (Z (O (H IQ)) cX) (I (c0 4091 G1) a3))))))))) qm)))))))))))
lemma M7:V sg ei 4:=Z (O (E IR)) X0
lemma M8:V so em 5:=d8 (J (G EJ)) a3 (G (H r4))
lemma Er:V uh em 7:=d8 (O (G EJ)) (I M8 a3) (F (G r4))
lemma qn:a4 zz 1078985040 21827421189 vt 2080 2145 9 [] Uh ex=AB:=by decide +kernel
lemma qo:a4 we 1624244560 56187161637 ib jr 0x8658a69a3 11 [] Ui fb=AB:=by decide +kernel
abbrev EK:=F k5
abbrev KS:=G FG
lemma dJ:V we fb 11:=d8 (O (F EK)) (I T7 (I (b6 (O KS) M7) (I (b6 (O KS) L6) (I (Z (J (H IR)) B6) (I (c0 3838 W0) (I (Z (O (G IR)) (d8 (J (F EK)) (I (Z (O (H IR)) Er) (I (Z (J (G IR)) Er) a3)) qn)) a3)))))) qo
abbrev CQ:=G c6
abbrev HR:=F CQ
lemma dK:V ad7 ex 11:=Z (J (F HR)) dJ
lemma Es:V sx et 10:=Z (O (F HR)) Gf
lemma dL:V pa ea 9:=Z (J (H HR)) (Z (O (E HR)) cC)
abbrev GS:=E CQ
lemma Et:V wj eh 4:=Z (O (F GS)) N4
lemma Eu:V ld eh 4:=Z (J (E GS)) Di
lemma Ev:V kk eh 6:=Z (O (E GS)) T5
lemma Ew:d5 nf 5:=d9 (Z (J (H GS)) (b9 L5))
lemma qp:a4 gx ni ng gk ig 0x238a4923 9 [63,gf,fx,gl] Us eh=AB:=by decide +kernel
abbrev FA:=G BZ
abbrev KO:=O FA
lemma dM:V gx eh 9:=g2 (b4 fx (O KC) (a8 (a7 KO (E (H DN))) (I (Z (O (H HR)) H1) a3) (H (F r5))) (b3 ML (b4 gf (O (H GR)) (a8 (a7 KO (H (H DN))) (I (Z (J (G HR)) Ef) a3) (G (F r5))) (b3 (O (E FB)) (b4 63 (J (G GS)) (a8 (a7 KO (G (H DN))) (I (b6 (O (G HR)) cM) a3) (F (E r5))) (b3 (O (G GS)) (b4 gl (O (H GS)) (a8 (a7 KO (F (G DN))) (I (b6 (J (F GS)) B4) a3) (E (E r5))) (b3 (J LO) (a8 (a7 KO (E (G DN))) (I (c0 2047 B2) (I Et (I Eu (I Ev (I (c0 2047 Ew) a3))))) qp)))))))))
abbrev HS:=H CQ
lemma dN:V gx ea 9:=Z (J (F HS)) dM
lemma dP:V km ea 9:=Z (O (F HS)) dN
lemma dQ:V 11537152 eh 4:=Z (J (E HS)) Fz
lemma dR:V ro eh 6:=Z (O (E HS)) T5
lemma Ex:V mr eh 8:=d8 (J (E EK)) (I N4 (I dQ (I T5 (I dR a3)))) (F (H r5))
lemma W2:V ke eb 8:=Z (J (H HS)) Ex
lemma Ey:V 83220 eg 4:=Z (J (G HS)) X5
abbrev FY:=G CQ
lemma dS:V ti eg 6:=Z (J (F FY)) Gc
lemma M9:d5 va 5:=d9 (Z (O (F FY)) (b9 D1))
lemma qq:a4 gw nq ob gp ig 0x238a2924 9 [ga,fy,gg] Ux eg=AB:=by decide +kernel
abbrev CC:=G b5
abbrev DO:=G f4
abbrev EW:=F CC
abbrev KH:=J EW
lemma dT:U gw eg 9 [ga,fy,gg]:=a8 (a7 KH (E (F DO))) (I Y4 (I (Z (O (G HS)) Ey) (I D5 (I dS (I (c0 4093 M9) a3))))) qq
lemma Ez:V gw eg 9:=g2 (b4 fy (J (G FY)) (a8 (a7 KH (H (G DN))) (I (b6 (O (E GY)) M0) a3) (H (E r5))) (b3 (O (G FY)) (b4 gg (J (H FY)) (a8 (a7 KH (G (G DN))) (I cP a3) (G (E r5))) (b3 (O (H FY)) (b4 ga (J (E FY)) (a8 (a7 KH (F (F DO))) (I (b6 (O (H HS)) W2) a3) (E (H r5))) (b3 (O (E FY)) dT))))))
abbrev CO:=F c5
abbrev IS:=F CO
lemma Fa:V gw ea 9:=Z (J (F IS)) Ez
lemma Fb:V lm ea 9:=Z (O (F IS)) dP
lemma dU:d5 ph 5:=d9 (Z (J (E IS)) (b9 D1))
lemma qr:a4 rc 139497488 354762765 ic ig 0x238e28a3 9 [] Va ew=AB:=by decide +kernel
lemma dV:V mz ex 8:=Z (J (G IS)) Em
abbrev FM:=E CO
lemma dW:V oh ea 7:=Z (J (F FM)) T0
abbrev KX:=E FM
lemma dX:V og ek 7:=Z (J KX) (Z (O (F FM)) Cf)
lemma Fc:d5 og 6:=w9 (J (H EK)) (I B2 a3) (H (F p6))
abbrev MT:=O KX
lemma Fd:d5 ir 8:=d9 (g2 (b4 fx MJ (a8 (a7 LF (H (E DO))) (I dW a3) (H (G r5))) (b3 ML (b4 gl (J (G FM)) (a8 (a7 LF (G (E DO))) (I dX a3) (G (G r5))) (b3 (O (G FM)) (b4 gj MH (a8 (a7 LF (F (H DO))) (I cV (I G4 a3)) (F (F p6))) (b3 (O (H FM)) (b4 gf MT (a8 (a7 LF (E (H DO))) (I G8 (I X7 a3)) (E (F p6))) (b3 (J (H FM)) (a8 (a7 LF (H (H DO))) (I (b9 Cn) (I (b9 V3) (I (b9 B2) (I (b9 V0) (I (b9 Fc) a3))))) (G (F p6))))))))))))
abbrev HF:=H CO
lemma W3:d5 la 8:=d9 (Z (J (F HF)) (b9 Fd))
lemma Fe:d5 vs 8:=d9 (Z (J (E HF)) (b9 (d9 (Z (O (F HF)) (b9 W3)))))
lemma dY:d5 pd 8:=d9 (Z (O (E HF)) (b9 Fe))
lemma qs:a4 ij nj mm gm jb 0x248618e4963 10 [gc,gb,ga,fy] Vj ea=AB:=by decide +kernel
abbrev GT:=G CO
abbrev KK:=O EW
lemma dZ:V sr ea 10:=Z (O (F GT)) (g2 (b4 ga (J (F GT)) (a8 (a7 KK (H (F DO))) (I Y2 a3) (H (H r5))) (b3 (O LX) (b4 fy (O (G HF)) (a8 (a7 KK (G (F DO))) (I (b6 MI U5) a3) (G (H r5))) (b3 (O (H FX)) (b4 gc (J LV) (a8 (a7 KK (F (E DO))) (I (Z (O (H IS)) (d8 (O (E EK)) (I (c0 4015 V7) (I (b6 (J (H IS)) Y1) (I (b6 (O (G HP)) aZ) (I (c0 4015 dU) (I (c0 4015 (d9 (Z (O (E IS)) (b9 D1)))) a3))))) qr)) a3) (F (G r5))) (b3 (J (G HF)) (b4 gb (J (G GC)) (a8 (a7 KK (E (E DO))) (I dV a3) (E (G r5))) (b3 (O (H HF)) (a8 (a7 KK (G (H DO))) (I Y1 (I X5 (I (c0 4079 t1) (I (c0 4079 bZ) (I (c0 4079 (d9 (Z (O (G IS)) (b9 bH)))) (I (c0 4079 (d9 (Z (J (H HF)) (b9 dY)))) (I (c0 4079 D7) a3))))))) qs))))))))))
lemma qt:a4 io pc pg gr th 0x8668a29e29e49a68a2 12 [gc,gb,ga,fy,gg] Vk ea=AB:=by decide +kernel
abbrev CV:=E c5
abbrev IT:=F CV
lemma Ff:V yk ea 4:=Z (J (F IT)) N5
lemma W4:V mj ed 7:=Z (J (E IT)) V2
lemma qu:a4 ad5 584581568 352586752 vt ip 0x861864 9 [] Vm ej=AB:=by decide +kernel
lemma Fg:V gy ec 9:=Z (J (G IT)) aH
lemma eA:V gy eh 9:=Z (O (G IT)) Fg
lemma qv:a4 zm 12524752898 34379014185 gm jd 0x8619229a6926 11 [] Vn et=AB:=by decide +kernel
abbrev GU:=E CV
lemma eB:V nx el 8:=Z (J (E GU)) X9
lemma eC:V zd ed 7:=Z (J (H GU)) W4
lemma eD:V lk ej 9:=d8 (O (G EK)) (I (b6 ME U7) (I (b6 ME V5) (I (Z (O (E GU)) H0) (I (b6 MF eC) a3)))) (E (H p6))
lemma N0:V s7 ed 7:=Z (O (H GU)) M2
lemma eE:V jq ez 6:=Z (O (G GU)) H0
abbrev GV:=H CV
lemma Fh:V 143395 ed 4:=Z (J (F GV)) Gj
lemma qw:a4 ji ut ui gk ig 0x23924862 9 [63,gj,fx,gl] Vx ed=AB:=by decide +kernel
abbrev DP:=F f5
abbrev EX:=E CC
lemma Fi:V ji ed 9:=g2 (b4 63 (O (E GV)) (a8 (a7 (O EX) (H (F DP))) (I (Z (J (G GU)) Ej) a3) (H (H p6))) (b3 MG (b4 fx NB (a8 (a7 (O EX) (G (F DP))) (I (b6 ME Ei) (I (b6 MF D6) (I (b6 MF N0) (I (b6 ME U7) a3)))) (G (H p6))) (b3 MS (b4 gj (J LW) (a8 (a7 (O EX) (F (E DP))) (I H5 a3) (F (G p6))) (b3 (J (E GV)) (b4 gl NC (a8 (a7 (O EX) (E (E DP))) (I (b6 ND N0) (I eE (I (b6 ND Zm) (I (b6 ND Zn) a3)))) (E (G p6))) (b3 (O (F GV)) (a8 (a7 (O EX) (H (E DP))) (I D6 (I N0 (I Fh (I D0 (I (c0 3967 w6) a3))))) qw)))))))))
lemma eF:V mx ea 9:=Z (J (H GV)) G3
lemma W5:V gz ea 9:=Z (O (H GV)) eF
lemma Fj:d5 xz 7:=d9 (Z (J (G GV)) (b9 Cp))
lemma N1:d5 md 7:=d9 (Z (O (G GV)) (b9 D2))
abbrev IU:=G CV
lemma eG:V s8 ez 6:=Z (O (F IU)) H0
abbrev HT:=H CC
lemma eH:V jc ed 8:=g2 (b4 gl NC (a8 (a7 (J HT) (E (H DP))) (I eG a3) (F (F p7))) (b3 (J (G FN)) (b4 fx NB (a8 (a7 (J HT) (H (H DP))) (I H0 a3) (E (F p7))) (b3 (J (E IU)) (a8 (a7 (J HT) (G (H DP))) (I N6 a3) (H (F p7)))))))
lemma eI:V jc ea 8:=Z (O (E IU)) eH
lemma Fk:V wi ek 4:=Z (O (H IU)) N6
lemma Fl:V ld ek 4:=Z (J (G IU)) N5
lemma qx:a4 gy ov oq ic ip 0x8a4922 9 [fz,gg] We ft=AB:=by decide +kernel
lemma qy:a4 gy ov oq ic iy 0x22924 9 [gc,fz,ga,gg] Wg ek=AB:=by decide +kernel
abbrev CM:=H c5
abbrev FR:=F CM
abbrev HU:=E CM
abbrev LP:=F FR
lemma eJ:V gy ek 9:=g2 (b4 gg (J (F HU)) (m1 [] (b6 (J (H IU)) eA)) (b3 (O LJ) (b4 fz (J (G FR)) (a8 (a7 KQ (F (G DP))) (I eE (I eG (I (c0 3935 Cn) a3))) (G (F p7))) (b3 (O (G FR)) (b4 ga (J (H FR)) (a8 (a7 KQ (E (G DP))) (I (b6 (J LP) G0) (I (b6 (J LP) Fk) (I (b6 (J LP) Fl) (I (b6 (O LP) (Z (O (G IU)) G9)) a3)))) qx) (b3 (O (H FR)) (b4 gc (J (E FR)) (a8 (a7 KQ (H (G DP))) (I (b6 (J (G HN)) L7) (I (b6 (O (H HC)) G0) (I aE a3))) (F (E p7))) (b3 (O (E FR)) (a8 (a7 KQ (G (G DP))) (I Fl (I Fk (I G0 a3))) qy)))))))))
lemma Fm:V gy ed 9:=Z (O (F HU)) eJ
lemma qz:a4 gq jw kc gh xy xx 12 [gc,fz,ga,fy,gg] Wi ea=AB:=by decide +kernel
abbrev DQ:=E f5
abbrev EL:=E k5
abbrev JZ:=J EX
abbrev LY:=F GU
lemma eK:V gq ea 12:=g2 (b4 fy (O (G HF)) (a8 (a7 JZ (E (G DO))) (I (Z (O (G GT)) (Z (J (G GT)) V8)) a3) (F (E p6))) (b3 (O (G FY)) (b4 gg (J LJ) (a8 (a7 JZ (H (G DO))) (I (d8 (J (G EK)) (I (b6 (J LY) Eu) (I (b6 (J LY) Ev) (I (b6 (J LY) Et) (I (b6 MP Ff) (I Ej (I (b6 (J LY) (Z (O (F IT)) D6)) (I (Z (O (H IT)) (d8 (O (H EK)) (I (b6 ME H6) (I aD (I (b6 MF (Z (O (E IT)) W4)) (I (b6 MF (Z (J (H IT)) M3)) a3)))) qu)) (I (b6 (J LY) eA) a3)))))))) qv) a3) (E (E p6))) (b3 (O (H FY)) (b4 ga (J (F GT)) (a8 (a7 JZ (F (F DP))) (I (d8 (a7 LN (G (G DO))) (I Zu (I (b6 MY O0) (I (b6 MY Fb) (I (Z (O LY) M5) (I eB (I (b6 MY Y8) a3)))))) (H (E p6))) a3) (G (E p6))) (b3 (O (E FY)) (b4 gc (J LV) (a8 (a7 JZ (E (F DP))) (I Dd a3) (F (H p6))) (b3 (J (H HU)) (b4 fz (J (H GC)) (a8 (a7 JZ (F (H DP))) (I (d8 (a7 LM (G (E DP))) (I eD (I (b6 ME Ei) (I (b6 MF N0) (I (b6 MF Fi) (I (b6 ME V5) (I V6 (I Ef a3))))))) (H (G p6))) a3) (G (G p6))) (b3 (O (E HU)) (a8 (a7 JZ (F (F DQ))) (I V5 (I Fb (I W5 (I dN (I (c0 4079 V7) (I (c0 4079 Fj) (I (c0 4079 N1) (I V2 (I U7 (I Y8 (I O0 (I (Z (J (F IU)) Fi) (I Ff (I eI (I (d8 (J (F EL)) (I (c0 4079 Cp) (I Ff (I O0 (I dW (I (c0 4079 Fj) (I eI (I (Z (J (E HU)) Fm) a3))))))) (E (E p7))) (I bO (I (c0 4079 U9) (I (c0 4079 B2) (I (c0 4079 L2) a3))))))))))))))))))) qz)))))))))))
lemma Fn:V ke fj 9:=Z (J (G HU)) X3
lemma Fo:V gx fr 10:=Z (O (G HU)) V8
lemma eL:V gw ef 9:=d8 (a7 KH (G (E DQ))) (I M1 a3) (F (G p7))
abbrev HG:=H CM
lemma Fp:d5 sj 7:=d9 (Z (O (F HG)) (b9 B8))
lemma q10:a4 gw nq ob gp 2080 2337 9 [63,4032,gf,fx] Wr eh=AB:=by decide +kernel
lemma eM:d5 po 5:=d9 (Z (J (H HG)) (b9 B3))
lemma eN:V ke dz 7:=d8 (O (F EL)) (I (c0 3071 D7) (I Z3 a3)) (G (G p7))
lemma Fq:V lc eb 6:=Z (O (H HG)) X1
lemma q11:a4 ol ab0 zp iv ip 0x8618e2 8 [fx] Ww eb=AB:=by decide +kernel
lemma eO:V ol eb 8:=g2 (b4 fx (O (H FD)) (a8 (J (E EL)) (I gK a3) (E (F p8))) (b3 ML (a8 (O (E EL)) (I bE (I Gb (I (Z (J (G HG)) Fq) (I (Z (O (G HG)) Fq) a3)))) q11)))
abbrev GI:=G CM
lemma W6:V mr eg 8:=Z (J (F GI)) eO
lemma W7:d5 lz 5:=w9 (J (H EL)) a3 (G (F p8))
lemma eP:d5 ye 6:=w9 (O (H EL)) (I W7 a3) (F (E p8))
lemma q12:a4 gw nq ob gp jd 0x9248a38e38e1 9 [63,4032,gf,fx,ga,fy,gg] Xa ei=AB:=by decide +kernel
lemma q13:a4 gw nq ob gp jd 0x8a38e38e18e1 9 [63,4032,gf,fx,gb,ga,fy,gg] Xb a5=AB:=by decide +kernel
abbrev CL:=G c5
abbrev ET:=F CL
abbrev KY:=E ET
abbrev KZ:=E GI
abbrev LQ:=F ET
abbrev LZ:=H ET
abbrev MU:=J KY
abbrev MV:=J KZ
abbrev NE:=J LQ
lemma eQ:d5 gw 9:=d9 (g2 (b4 gg (J LZ) (b4 63 (J (G GS)) (m1 [] (b6 (O (G HR)) eL)) (b3 MG (b4 fx (O KC) (m1 [63] (b6 MP Fa)) (b3 MS (b4 4032 (O (E HG)) (m1 [63,fx] (b6 (J (H HB)) Ez)) (b3 (O (F FP)) (b4 gf (O (H GR)) (a8 (a7 KH (F (H DQ))) (I Fn a3) (E (G p7))) (b3 (J (E HG)) (a8 (a7 KH (E (H DQ))) (I (c0 2047 Fp) (I N4 a3)) q10))))))))) (b3 (O LJ) (b4 ga MU (m1 [gg] (d8 (a7 KH (H (H DQ))) (I N7 (I W2 (I (c0 3583 eM) a3))) (H (G p7)))) (b3 (O KY) (b4 fy NE (m1 [ga,gg] (d8 (a7 KH (G (H DQ))) (I Z2 (I X0 (I X1 (I z5 (I eN (I M0 a3)))))) (F (F p8)))) (b3 (O LQ) (b4 4032 MO dT (b3 (O (G GI)) (b4 fx MJ (m1 [4032,ga,fy,gg] Fa) (b3 (J (G GI)) (b4 gf MT (m1 [4032,fx,ga,fy,gg] (d8 (a7 KH (F (G DQ))) (I (Z (O (F GI)) W6) a3) (H (F p8)))) (b3 (O (H GI)) (b4 63 MN (m1 [4032,gf,fx,ga,fy,gg] eL) (b3 (J (H GI)) (b4 gb MV (a8 (a7 KH (E (G DQ))) (I (c0 3839 B8) (I (c0 3839 D7) (I (c0 3839 W7) (I (c0 3839 y5) (I (c0 3839 t1) (I (c0 3839 eP) (I H8 (I M7 a3)))))))) q12) (b3 (O KZ) (a8 (a7 KH (H (G DQ))) (I (b9 B8) (I (b9 eM) (I (b9 Fp) (I (b9 D7) (I (b9 W7) (I (b9 y5) (I (b9 t1) (I (b9 eP) a3)))))))) q13))))))))))))))))))
lemma q14:a4 jf tf s4 gr ac9 ac8 12 [63,4032,gf,fx,gl] Xc eh=AB:=by decide +kernel
abbrev MA:=O HT
lemma eR:V jf eh 12:=g2 (b4 63 (J (G GS)) (a8 (a7 MA (H (F DQ))) (I cJ a3) (G (E p7))) (b3 MG (b4 fx (O KC) (a8 (a7 MA (G (F DQ))) (I Es a3) (F (H p7))) (b3 MS (b4 gf (O (H GR)) (a8 (a7 MA (F (E DQ))) (I Fn a3) (E (H p7))) (b3 (O LO) (b4 4032 (O (E HG)) (a8 (a7 MA (E (E DQ))) (I Da a3) (H (H p7))) (b3 (J (G ET)) (b4 gl (O (H GS)) (a8 (a7 MA (H (E DQ))) (I Fo a3) (G (H p7))) (b3 (O LZ) (a8 (a7 MA (G (G DQ))) (I (Z (J (F HG)) Dr) (I Ev (I dR (I L9 (I Ex (I (c0 2047 B3) (I aV (I dQ (I N4 (I Et (I Eu (I dM (I (c0 2047 Ew) (I (c0 2047 bI) (I (c0 2047 eQ) a3))))))))))))))) q14)))))))))))
lemma eS:V io eh 12:=Z (O (G ET)) eR
abbrev HH:=E CL
lemma eT:V ru ec 9:=Z (O (H HH)) (Z (J (H HH)) cS)
abbrev IV:=H CL
lemma eU:V zg ed 5:=Z (O (F IV)) Ds
lemma eV:V jh ec 7:=Z (J (E IV)) T6
lemma eW:V my ec 7:=Z (O (E IV)) eV
lemma eX:V ln ed 7:=Z (J (H IV)) eW
lemma q15:a4 gz vw ue gk iy 0x218e4 9 [63,gj,fx,gl] Xj ed=AB:=by decide +kernel
abbrev DR:=H f5
abbrev GZ:=G CC
lemma W8:V gz ed 9:=g2 (b4 63 (O (E GV)) (m1 [] (b6 (J (G HH)) G3)) (b3 MG (b4 fx NB (m1 [63] (b6 ME W5)) (b3 MS (b4 gl NC (a8 (a7 (J GZ) (F (E DR))) (I (Z (O (G HH)) V6) a3) (E (H p8))) (b3 (J (G IV)) (b4 gj (J LW) (a8 (a7 (J GZ) (E (E DR))) (I (Z (J (F IV)) Ep) a3) (H (H p8))) (b3 (O (H IV)) (a8 (a7 (J GZ) (H (E DR))) (I D0 (I eU (I eX a3))) q15)))))))))
lemma eY:V iq ec 9:=Z (O (G IV)) W8
abbrev IW:=G CL
lemma Fr:V py ec 6:=Z (J (F IW)) gI
lemma eZ:V nm ec 8:=Z (J (E IW)) W2
lemma fB:V nd ek 6:=Z (O (G IW)) D5
lemma q16:a4 gx ni ng gk ig 0x238e18a3 9 [63,gf,fx,gl] Xo eb=AB:=by decide +kernel
abbrev CK:=F c8
abbrev HA:=F CK
lemma fC:V km ec 9:=Z (O (E HA)) (g2 (b4 63 (O KP) (m1 [] (b6 (J (H IW)) (Z (O (E IW)) (d8 (a7 KO (G (E DR))) (I Dg a3) (G (H p8)))))) (b3 MG (b4 gf (J (E HA)) (a8 (a7 KO (F (H DR))) (I (Z (O (H IW)) H5) a3) (F (G p8))) (b3 (J (F HD)) (b4 fx (O (H FD)) (a8 (a7 KO (E (H DR))) (I (Z (J (G IW)) H1) a3) (E (G p8))) (b3 (O (G FQ)) (b4 gl (O (F HA)) (a8 (a7 KO (H (H DR))) (I (b6 (O LP) T6) (I (c0 3551 L2) (I (b6 (J LP) G0) (I (b6 (J LP) fB) a3)))) (H (G p8))) (b3 (J LO) (a8 (a7 KO (G (H DR))) (I (c0 3583 K9) (I (Z (J (F HA)) z5) (I T6 (I (c0 3583 L2) (I (c0 3583 L5) a3))))) q16))))))))))
lemma fD:V lm ec 9:=Z (J (H HA)) fC
lemma q17:a4 io pc pg gr jb 0x228e59628a7 12 [gc,gb,ga,fy,gg] Xp ec=AB:=by decide +kernel
abbrev FI:=E CK
lemma fE:V jc ec 9:=Z (O (H FI)) T3
abbrev LA:=G FI
lemma fF:V ir ff 9:=Z (J LA) (d8 (J (G EL)) (I (b6 MF D6) (I (b6 MF G9) (I (c0 3951 w6) (I (b6 ME V2) a3)))) (G (G p8)))
abbrev IX:=H CK
abbrev MW:=O LA
lemma Fs:V od ff 11:=d8 (O (G EL)) (I (b6 MW gT) (I (Z (J (H FI)) M5) (I (b6 (J (F IX)) N9) (I (b6 MW X7) (I (b6 MW bM) (I (b6 MW fE) (I fF (I (b6 MW Fg) (I (b6 MW Ga) a3))))))))) (F (F p9))
lemma Ft:V rg ec 6:=Z (O (G IX)) Y5
abbrev FT:=G CK
lemma Fu:V pw ec 9:=Z (J (F FT)) Fg
lemma fG:V mt ec 9:=Z (O (F FT)) Ek
lemma q92:U gz ef 8 [gj]:=m1 [gj] (H7 (by decide) (G3))
lemma q93:U gz ea 8 [63,gj]:=m1 [63,gj] (H7 (by decide) (W5))
lemma q94:U gz ed 8 [63,gj,fx]:=m1 [63,gj,fx] (H7 (by decide) (W8))
abbrev EM:=H k5
lemma fH:V mx dy 9:=d8 (O (F EM)) (I Zv (I T9 (I s1 (I Zp (I Zj a3))))) (E (F q0))
lemma q18:a4 iq ra re gk iy 0x24924 9 [63,4032,gf,fx] Yj ei=AB:=by decide +kernel
abbrev DS:=G f5
abbrev LB:=G FT
lemma fI:V iq ei 9:=g2 (b4 63 (O LB) (a8 (a7 KM (H (H DS))) (I T7 a3) (G (G p9))) (b3 MG (b4 fx (O (F FG)) (a8 (a7 KM (G (H DS))) (I Cx a3) (F (F q0))) (b3 MS (b4 gf (O (H GF)) (m1 [63,fx] (b6 (J LS) eY)) (b3 (O LO) (b4 4032 (O (G GF)) (m1 [63,gf,fx] (b6 (J LB) (Z (O (H FT)) fH))) (b3 (J (G ET)) (a8 (a7 KM (F (G DS))) (I M7 (I L6 (I H8 a3))) q18)))))))))
abbrev CT:=E c8
abbrev GM:=F CT
lemma fJ:V gz ek 9:=Z (J (F GM)) fI
lemma q9f:U gz ek 8 [63,gj,fx,fz]:=m1 [63,gj,fx,fz] (H7 (by decide) (fJ))
abbrev LR:=E GM
abbrev NF:=J LR
lemma Fv:d5 gz 8:=d9 (g2 (b4 gj MH (a8 (a7 (J GZ) (E (H DS))) (I U6 a3) (H (G p9))) (b3 MQ (b4 63 MN q92 (b3 (J (F FJ)) (b4 fx MJ q93 (b3 MR (b4 fz NF q94 (b3 (O LR) (b4 gl (J (G FM)) q9f (b3 (O (F GM)) (a8 (a7 (J GZ) (E (G DS))) (I (b9 U9) (I (b9 w6) (I (b9 V3) a3))) (H (F q0))))))))))))))
lemma q19:a4 gu ko kd gi jr 0x861864925 10 [63,gj,gf,fx,gl,fz] Yl dz=AB:=by decide +kernel
lemma q9s:U gu dy 10 [fz,fy]:=m1 [fz,fy] (H7 (by decide) (aB))
lemma Fw:d5 ag0 4:=w9 (J (E EM)) a3 (F (H q0))
abbrev IY:=E CT
lemma G5:d5 ad6 4:=d9 (Z (O (F IY)) (b9 Fw))
lemma Fx:d5 yd 4:=d9 (Z (J (E IY)) (b9 G5))
lemma q1a:a4 gu ko kd gi pk 0x925863924924861 10 [63,gj,gf,fx,gl,gc,fz,fy] Ys a5=AB:=by decide +kernel
abbrev DT:=F f6
abbrev GJ:=H CT
abbrev LC:=F GJ
abbrev NH:=J LC
lemma fK:d5 gu 10:=d9 (g2 (b4 fz NF (b4 gf (O (E FT)) (a8 (a7 JX (H (F DS))) (I fF a3) (G (E p9))) (b3 (J (E GQ)) (a8 (a7 JX (G (F DS))) (I W8 a3) (F (H p9))))) (b3 (J (F FW)) (b4 fy NE (b4 63 MZ (a8 (a7 JX (F (E DS))) (I (b6 (J (H FT)) G3) a3) (E (H p9))) (b3 (J (F IY)) (b4 fx NA (a8 (a7 JX (E (E DS))) (I aL a3) (H (H p9))) (b3 (O (G GM)) (b4 gf (O (F GQ)) (a8 (a7 JX (H (E DS))) (I X8 a3) (G (H p9))) (b3 (J (G GM)) (b4 gl (J LU) (a8 (a7 JX (G (E DS))) (I (b6 (O (E GH)) B4) a3) (F (G p9))) (b3 (O (H GM)) (b4 gj (O KW) (a8 (a7 JX (F (H DS))) (I (b6 MK En) a3) (E (G p9))) (b3 (J (H GM)) (a8 (a7 JX (H (G DS))) (I O1 (I (c0 3071 V0) (I (c0 3071 B2) (I (c0 3071 Fv) (I (c0 3071 Fd) (I (c0 3071 W3) a3)))))) q19))))))))))) (b3 (J (E GJ)) (b4 gc NH q9s (b3 (O LC) (b4 63 MN (a8 (a7 JX (G (G DS))) (I G3 a3) (G (F q0))) (b3 (O (G IY)) (b4 gj MH (a8 (a7 JX (F (F DT))) (I En a3) (F (E q0))) (b3 (J (G IY)) (b4 fx MJ (a8 (a7 JX (E (F DT))) (I W5 a3) (E (E q0))) (b3 (O (H IY)) (b4 gf MT (a8 (a7 JX (H (F DT))) (I X7 (I X6 (I eW (I gM (I G8 (I eV a3)))))) (H (E q0))) (b3 (J (H IY)) (b4 gl (J (G FM)) (a8 (a7 JX (G (F DT))) (I B4 a3) (G (E q0))) (b3 (O (E IY)) (a8 (a7 JX (F (E DT))) (I (b9 W3) (I (b9 Fd) (I (b9 G2) (I (b9 V0) (I (b9 Co) (I (b9 Ew) (I (b9 Fc) (I (b9 Fv) (I (b9 Fx) (I (b9 V9) a3)))))))))) q1a))))))))))))))))))
lemma fL:d5 te 5:=d9 (Z (J (H GJ)) (b9 O3))
lemma q1b:a4 iw vf vn gh lj 0x268668a28a2965922 12 [gc,fz,ga,fy,gg] Yt ec=AB:=by decide +kernel
lemma fM:V js eg 9:=Z (J (G GJ)) Ec
lemma q1c:a4 jg td s6 gm ig 0x22862864 10 [63,gj,gf,fx,gl] Za ed=AB:=by decide +kernel
abbrev DE:=F e7
abbrev IZ:=G CT
abbrev JM:=J DE
lemma fN:V jg ed 10:=g2 (b4 63 (O (E GV)) (a8 (a7 JM (G (E DT))) (I V4 a3) (H (H q0))) (b3 MG (b4 gj (J LW) (a8 (a7 JM (F (H DT))) (I (Z (O (G GJ)) Ep) a3) (G (H q0))) (b3 (J JY) (b4 fx NB (a8 (a7 JM (E (H DT))) (I eD a3) (F (G q0))) (b3 MR (b4 gl NC (a8 (a7 JM (H (H DT))) (I (Z (J (F IZ)) M5) a3) (E (G q0))) (b3 (O (F GV)) (b4 gf (O (E FT)) (a8 (a7 JM (G (H DT))) (I (b6 MW fE) a3) (H (G q0))) (b3 (O (F IZ)) (a8 (a7 JM (F (G DT))) (I eU (I (c0 3967 Cw) (I eC (I eH (I W4 a3))))) q1c)))))))))))
lemma fP:V ts eg 10:=Z (J (E IZ)) fN
lemma fQ:V tw ej 7:=d8 (O (E EM)) (I (b6 MF Gk) a3) (G (G q0))
abbrev CX:=H c8
abbrev HV:=F CX
lemma Nm:V ad2 eg 8:=Z (O (E HV)) bX
abbrev DF:=E e7
abbrev DU:=E f6
lemma S2:d5 kf 7:=d9 (g2 (b4 gj MH (a8 (a7 (J DF) (G (F DU))) (I (c0 4091 Fx) (I (c0 4091 G5) (I M6 a3))) (G (E q1))) (b3 MQ (a8 (a7 (J DF) (F (E DU))) (I (b9 Fx) (I (b9 G5) a3)) (F (H q1))))))
lemma mZ:a4 gv ma mg gm ig 0x22862925 10 [fz,gb,ga,fy,gg] Ix eg=AB:=by decide +kernel
abbrev FZ:=O DE
abbrev HW:=E CX
abbrev MB:=E FW
lemma Bx:V gv eg 10:=g2 (b4 gb (O (F HW)) (a8 (a7 FZ (H (G DT))) (I (Z (O (G IZ)) (d8 (a7 (J JG) (E (G DT))) (I (b6 MP Dt) (I (b6 MP H6) (I (b6 MP (Z (O (E IZ)) D8)) (I (b6 MP (Z (J (H IZ)) Dy)) (I (Z (O (H IZ)) fQ) (I (Z (J (G IZ)) fQ) a3)))))) (F (F q1)))) a3) (E (F q1))) (b3 (O MB) (b4 fz (O (G HV)) (a8 (a7 FZ (G (G DT))) (I (Z (J (F HV)) cL) a3) (H (F q1))) (b3 (J (F HW)) (b4 gg (J (H FY)) (a8 (a7 FZ (F (F DU))) (I L3 a3) (G (F q1))) (b3 (J (G HV)) (b4 fy (J (G FY)) (a8 (a7 FZ (E (F DU))) (I (b6 (O (E GY)) M0) a3) (F (E q1))) (b3 (O (H HV)) (b4 ga (J (E FY)) (a8 (a7 FZ (H (F DU))) (I (d8 (J (H EM)) (I (b6 (O (H HS)) (Z (O (F HV)) z5)) (I (b6 (J (E HV)) M3) (I (c0 3581 t1) (I (c0 3581 x7) a3)))) (E (E q1))) a3) (H (E q1))) (b3 (J (H HV)) (a8 (a7 FZ (E (E DU))) (I Y3 (I Dy (I M3 (I Nm (I (c0 4093 S2) a3))))) mZ)))))))))))
lemma Nn:V 13372659 fp 8:=Z (O (E HW)) cG
lemma nA:a4 yc 583532754 285477921 gk iy 0x21861 10 [] Ja fp=AB:=by decide +kernel
lemma No:V yc fp 10:=d8 (O (H EM)) (I (Z (J (E HW)) V6) (I Nn (I (Z (J (H HW)) M5) a3))) nA
lemma Np:V rq ez 10:=Z (O (H HW)) No
lemma Nq:V kl ed 9:=Z (O (G HW)) Ct
lemma nB:a4 gq jw kc gh jp ab9 12 [63,gj,gf,fx,gl] Jd ed=AB:=by decide +kernel
abbrev JA:=H CX
lemma By:V gq ed 12:=g2 (b4 fx NB (m1 [] (b6 ME eK)) (b3 ML (b4 gf (O (E FT)) (a8 (a7 JZ (H (E DU))) (I Fs a3) (E (H q1))) (b3 (O (E FB)) (b4 63 (O (E GV)) (a8 (a7 JZ (G (E DU))) (I V4 a3) (H (H q1))) (b3 (O (G GS)) (b4 gl NC (a8 (a7 JZ (F (H DU))) (I Np a3) (G (H q1))) (b3 (J LO) (b4 gj (J LW) (a8 (a7 JZ (E (H DU))) (I El a3) (F (G q1))) (b3 (J (F JA)) (a8 (a7 JZ (H (H DU))) (I N9 (I N0 (I Gj (I Fh (I W4 (I Ea (I Eb (I (Z (J (G HW)) Eb) (I (c0 3967 Cw) (I Nq (I Fi (I W8 (I fN (I eX (I Fm (I (c0 3967 W3) a3)))))))))))))))) nB)))))))))))
lemma Nr:V pn ek 4:=Z (O (F JA)) Gp
abbrev mR:=m8 gq jw Jj ek
abbrev mV:=C8 gq jw kc gh jp
abbrev Bu:=t8 gh jp ac0 12 [gc,fz,ga,fy,gg] gq mR
abbrev S1:=Bu.flatMap (fun s=>w3 gq gh jp 11 (AB,s))
abbrev R9:=Iq gq jw kc gh jp 11
lemma mC:(S1.take 10).all (R9)=AB:=by decide +kernel
lemma mD:((S1.drop 10).take 9).all (R9)=AB:=by decide +kernel
lemma mE:(S1.drop 19).all (R9)=AB:=by decide +kernel
lemma mO:S1.all (R9)=AB:=Go mC (qax mD mE)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nC:Bu.all (mV 12)=AB:=Hb gq jw kc gh jp 9 Bu (by decide +kernel) mO
lemma Ns:V gq ek 12:=g2 (b4 fz (J (G FR)) (m1 [] (b6 ND By)) (b3 (J (F FW)) (b4 ga (J (H FR)) (a8 (a7 JZ (G (H DU))) (I gS a3) (E (G q1))) (b3 (J (G FV)) (b4 fy (J (G JA)) (a8 (a7 JZ (F (G DU))) (I aQ a3) (H (G q1))) (b3 (O (G JA)) (b4 gc (J (E FR)) (a8 (a7 JZ (E (G DU))) (I De a3) (G (G q1))) (b3 (O (H JA)) (b4 gg (J (F HU)) (a8 (a7 JZ (H (G DU))) (I Fo a3) (F (F q2))) (b3 (J (H JA)) (a8 (a7 JZ (G (G DU))) (I Fk (I Fl (I Nr (I (Z (J (E JA)) Ga) (I fB (I G0 (I (Z (O (E JA)) D5) (I B4 (I eJ (I (c0 4063 L2) (I (c0 4063 K9) (I (c0 4063 Ee) (I (d8 (J (G EM)) (I B4 (I Nr (I dX a3))) (E (F q2))) (I (c0 4063 bV) (I fJ (I (c0 4063 bU) a3)))))))))))))))) nC)))))))))))
abbrev JB:=G CX
lemma Nt:V iw eg 12:=Z (J (F JB)) Ns
lemma Nu:V rb ei 10:=Z (J (E JB)) dZ
lemma Bz:V jm ei 8:=Z (O (E JB)) bF
abbrev DV:=H f6
lemma Nv:V kf ei 8:=Z (O (G JB)) (g2 (b4 gj (O KW) (a8 (a7 (J DF) (H (E DV))) (I (b6 MK M6) a3) (F (H q2))) (b3 MQ (a8 (a7 (J DF) (G (E DV))) (I (Z (J (H JB)) gY) (I (Z (O (H JB)) (d8 (O (G EM)) a3 (E (H q2)))) (I (Z (J (G JB)) Dm) a3))) (H (H q2))))))
abbrev EN:=G k5
lemma Nw:V nv ee 8:=d8 (J (F EN)) (I (c0 4091 Cg) (I M6 (I (c0 4091 x7) (I (c0 4091 G5) a3)))) (G (H q2))
lemma nD:a4 gv ma mg gm ip 0x861864 10 [63] Ju fu=AB:=by decide +kernel
lemma nE:a4 gv ma mg gm ip 0x924861 10 [63,4032,gj,fx] Jw ei=AB:=by decide +kernel
abbrev CY:=G c8
abbrev HI:=F CY
abbrev NI:=J KS
lemma Nx:V gv ei 10:=g2 (b4 63 (O LB) (a8 (a7 FZ (E (E DV))) (I (b6 NI M1) a3) (G (E q2))) (b3 MG (b4 gj (O (E HI)) (a8 (a7 FZ (F (H DV))) (I (c0 3835 x7) (I (b6 (J (F HI)) Nv) (I (b6 (O (F HI)) Nw) (I (b6 (O (F HI)) U8) a3)))) nD) (b3 (J JY) (b4 fx (O (F FG)) (a8 (a7 FZ (E (H DV))) (I Cx a3) (F (G q2))) (b3 MR (b4 4032 (O (G GF)) (m1 [63,gj,fx] (b6 (J LB) Bx)) (b3 (J (E HI)) (a8 (a7 FZ (H (H DV))) (I Bz (I Nv (I (c0 3839 x7) (I (c0 3839 t1) a3)))) nE)))))))))
lemma Ny:V 1331520 ei 4:=Z (J (H HI)) H8
lemma nF:a4 ik mi rj gi jd 0x965965961921 10 [gc,fz,fy] Ka fh=AB:=by decide +kernel
lemma Ca:d5 ky 8:=d9 (Z (J (G HI)) (b9 Fe))
lemma S3:d5 af9 6:=d9 (Z (O (G HI)) (b9 Ee))
lemma nG:a4 ik mi rj gi jy 0x259618e4964861 10 [gc,fz,gb,fy] Kb eg=AB:=by decide +kernel
lemma nH:a4 ik mi rj gi jy 0x238e18e4924925 10 [4032,gc,fy] Kd ee=AB:=by decide +kernel
lemma nI:a4 ik mi rj gi ig 0x258e3924 10 [4032,gj,fy] Ke fd=AB:=by decide +kernel
lemma nJ:a4 ik mi rj gi jd 0x8e39619248e1 10 [4032,gj,gc,gb,fy] Kg ec=AB:=by decide +kernel
lemma nK:a4 ik mi rj gi jd 0x965961924921 10 [4032,gj,gf,fy] Kh ei=AB:=by decide +kernel
lemma nL:a4 ik mi rj gi iy 0x258e5 10 [4032,gj,gf,gc,gb,fy] Kj fk=AB:=by decide +kernel
lemma nM:a4 ik mi rj gi jd 0x8e5864924921 10 [4032,gj,gf,gc,fz,gb,fy] Kk ef=AB:=by decide +kernel
abbrev JC:=H CY
lemma Nz:d5 tz 5:=d9 (Z (J (E JC)) (b9 gQ))
abbrev mS:=m8 ik mi Km a5
abbrev Bs:=C8 ik mi rj gi tg
abbrev Bv:=t8 gi tg aa6 10 [63,4032,gj,gf,gc,gb,fy] ik mS
lemma mF:(Bv.take 2).all (Bs 10)=AB:=by decide +kernel
lemma mG:(Bv.drop 2).all (Bs 10)=AB:=by decide +kernel
lemma nN:Bv.all (Bs 10)=AB:=Go mF mG
abbrev DW:=G f6
abbrev FU:=O DF
abbrev JD:=E CY
abbrev JE:=G CY
lemma Oa:d5 ik 10:=d9 (g2 (b4 fy NE (a8 (a7 FU (G (H DV))) (I dG a3) (E (G q2))) (b3 (O (G FY)) (b4 4032 MO (b4 fz (O (G HV)) (a8 (a7 FU (F (G DV))) (I Nn a3) (H (G q2))) (b3 (J (E JD)) (b4 gc (O (F JD)) (a8 (a7 FU (E (G DV))) (I (b6 (J (H ER)) U2) a3) (G (G q2))) (b3 (O LC) (b4 gb (O (F HW)) (a8 (a7 FU (H (G DV))) (I (c0 3837 D4) (I (c0 3837 O2) (I (c0 3837 B5) (I (b6 (J LB) Y3) (I (b6 (J LB) Cy) (I (b6 (J LB) Ey) (I (b6 (O (H HI)) L6) (I (b6 (O (H HI)) Ny) a3)))))))) nF) (b3 (J (F JD)) (a8 (a7 FU (G (G DV))) (I (c0 4093 Ca) (I (c0 4093 D4) (I (c0 4093 S9) (I (c0 4093 Fw) (I (c0 4093 F8) (I (c0 4093 S3) (I (c0 4093 B5) (I Y3 (I Cy a3))))))))) nG))))))) (b3 (J (F JE)) (b4 gj MH (b4 gc (O (G HE)) (a8 (a7 FU (F (F DW))) (I L4 a3) (F (F q3))) (b3 (O (E JD)) (a8 (a7 FU (E (F DW))) (I (c0 4091 G5) (I (c0 4091 S9) (I (c0 4091 y4) (I (c0 4091 T1) (I (c0 4091 F8) (I (c0 4091 S3) (I (c0 4091 B5) (I H2 (I cR a3))))))))) nH))) (b3 (O (G JC)) (b4 gf MT (b4 gb (O (F FI)) (a8 (a7 FU (H (F DW))) (I (c0 3831 G1) (I (c0 3831 D3) (I (b6 (J LS) Fr) (I (b6 (J LS) Ft) (I (b6 (O (E GA)) M7) a3))))) nI) (b3 (O (H JD)) (b4 gc (J (E FI)) (a8 (a7 FU (G (F DW))) (I dH a3) (E (F q3))) (b3 (J (H JD)) (a8 (a7 FU (F (E DW))) (I (c0 4087 D4) (I (c0 4087 Cv) (I (c0 4087 V9) (I (c0 4087 G2) (I (c0 4087 B5) (I X4 (I Fr (I Ft a3)))))))) nJ))))) (b3 (J (G JC)) (b4 gb MV (a8 (a7 FU (E (E DW))) (I (c0 3839 D4) (I (c0 3839 G1) (I (c0 3839 D3) (I (c0 3839 F8) (I (c0 3839 B5) (I L6 (I M7 (I Ny a3)))))))) nK) (b3 (O (H JC)) (b4 63 MN (b4 gc (O (G HD)) (a8 (a7 FU (H (E DW))) (I (b6 (J (G JD)) U2) a3) (H (F q3))) (b3 (O (F JC)) (b4 fz (O (G FV)) (a8 (a7 FU (G (E DW))) (I (b6 (J (G HH)) i7) (I (b6 (J (G HH)) Y5) (I (b6 (O (G JD)) Fh) a3))) nL) (b3 (J (F JC)) (a8 (a7 FU (F (H DW))) (I (c0 4094 Ca) (I (c0 4094 G1) (I (c0 4094 B3) (I (c0 4094 G2) (I (c0 4094 F8) (I (c0 4094 B5) (I i7 (I Y5 a3)))))))) nM))))) (b3 (J (H JC)) (b4 gc NH (a8 (a7 FU (E (H DW))) (I U2 a3) (G (F q3))) (b3 (O (E JC)) (a8 (a7 FU (H (H DW))) (I (b9 Ca) (I (b9 D4) (I (b9 Nz) (I (b9 G5) (I (b9 S9) (I (b9 G1) (I (b9 D3) (I (b9 y4) (I (b9 B3) (I (b9 O2) (I (b9 Cv) (I (b9 V9) (I (b9 G2) (I (b9 Fw) (I (b9 T1) (I (b9 F8) (I (b9 S3) (I (b9 B5) a3)))))))))))))))))) nN))))))))))))))))
lemma S4:d5 xu 10:=d9 (Z (O (F JE)) (b9 Oa))
lemma Ob:d5 ab6 10:=d9 (Z (J (E JE)) (b9 S4))
lemma Oc:d5 ad4 10:=d9 (Z (O (E JE)) (b9 S4))
lemma nO:a4 ia lp mf gn jp ac1 13 [63,4032,gj,gf,fx,gc,fz,fy,gg] Kn ei=AB:=by decide +kernel
lemma Od:V 11714560 eb 4:=Z (J (G JE)) (Z (O (H JE)) N9)
abbrev DA:=F d6
abbrev HJ:=F DA
lemma Cb:V nm eb 8:=Z (F HJ) eO
lemma nP:a4 sn ae0 69363712 ic ig 0x218e58a3 10 [] Ko fl=AB:=by decide +kernel
lemma Oe:V sn fo 10:=d8 (J (E EN)) (I gJ a3) (E (E q3))
lemma nQ:a4 kh wy xi gm jd 0x8629248e6862 11 [4032,gj,gf,fx] Ku eb=AB:=by decide +kernel
abbrev JN:=E DA
lemma Of:d5 vi 7:=d9 (Z (J (E JN)) (b9 D2))
lemma K4:d5 lq 5:=d9 (Z (O (E JN)) (b9 Co))
lemma Cc:d5 ty 7:=d9 (Z (H JN) (b9 N1))
lemma Cd:d5 mx 8:=d9 (Z (J (G JN)) (b9 Fv))
lemma sR:U ie ee 11 [63]:=m1 [63] (H7 (by decide) (dI))
lemma nR:a4 ij nj mm gm jb 0x249228a5923 10 [63,4032,gf,fx,gl] Le ei=AB:=by decide +kernel
lemma nS:a4 ie lv lr gh lj 0x239659659628e38e3 11 [63,4032,gj,gf,fx,gc,fz,gb,ga,fy] Ln a5=AB:=by decide +kernel
lemma nT:a4 it ow oo gk ig 0x218a2923 9 [4032,fx,gl] Lu dy=AB:=by decide +kernel
lemma nU:a4 ix px sd ib ig 0x22924922 10 [4032,gj,gf,fx,gc,fz,gb,ga,gg] Mc a5=AB:=by decide +kernel
abbrev DB:=E d6
abbrev HX:=H DB
abbrev JH:=G DB
lemma Og:d5 ae6 6:=d9 (Z (J (E JH)) (b9 (d9 (Z (F JH) (b9 (d9 (Z (O (G HX)) (b9 Fc))))))))
lemma nV:a4 gv ma mg gm jr 0x8628e38e3 9 [63,4032,gj,fx] Mr a5=AB:=by decide +kernel
abbrev DX:=H f7
abbrev DY:=G f7
lemma Oh:d5 gv 9:=d9 (g2 (b4 4032 MO (a8 (a7 FZ (G (G DX))) (I (c0 4093 t1) (I (c0 4093 x7) (I (c0 4093 S2) (I Nm a3)))) (E (F q6))) (b3 (H HX) (b4 fx MJ (a8 (a7 FZ (J (F DY))) (I (c0 4079 t1) (I (c0 4079 M9) (I (c0 4079 S2) (I bY a3)))) (H (F q6))) (b3 (O (E HX)) (b4 gj MH (a8 (a7 FZ (J (O (F DY)))) (I U8 (I Nw a3)) (G (F q6))) (b3 (J (E HX)) (b4 63 MN (a8 (a7 FZ (O (O (F DY)))) (I M1 a3) (F (E q6))) (b3 (O (E JH)) (a8 (a7 FZ (F (E DY))) (I (b9 t1) (I (b9 x7) (I (b9 M9) (I (b9 Cg) (I (b9 Og) (I (b9 S2) a3)))))) nV))))))))))
abbrev DG:=G e7
abbrev JI:=O DG
lemma Ce:d5 jn 9:=d9 (g2 (b4 gb MV (a8 (a7 JI (E (E DY))) (I Bz a3) (E (E q6))) (b3 (O MB) (b4 ga MU (a8 (a7 JI (H (E DY))) (I (c0 3583 B7) (I (c0 3583 w6) (I (c0 3583 M4) (I M2 a3)))) (H (E q6))) (b3 (O (H GT)) (b4 63 MN (a8 (a7 JI (G (E DY))) (I (c0 4094 B7) (I (c0 4094 w6) (I bG (I (c0 4094 M4) a3)))) (G (E q6))) (b3 (O (G JH)) (b4 4032 MO (a8 (a7 JI (F (H DY))) (I (c0 4093 B7) (I (c0 4093 K4) (I aU (I M3 a3)))) (F (H q6))) (b3 (J (G JH)) (b4 gj MH (a8 (a7 JI (E (H DY))) (I (c0 4091 B7) (I (c0 4091 w6) (I (c0 4091 K4) (I U8 (I (c0 4091 M4) a3))))) (E (H q6))) (b3 (O (H JH)) (b4 fx MJ (a8 (a7 JI (H (H DY))) (I Y6 a3) (H (H q6))) (b3 (J (H JH)) (a8 (a7 JI (G (H DY))) (I (b9 B7) (I (b9 w6) (I (b9 K4) (I (b9 M4) a3)))) (G (H q6))))))))))))))))
lemma nW:a4 im np oa ii jb 0x21864965962 11 [63,4032,gj,fx,gc,fz,gb,ga,fy] Mz eh=AB:=by decide +kernel
lemma nX:a4 im np oa ii th 0x8619239659659658a2 11 [63,4032,gj,fx,gc,fz,gb,ga,fy,gg] Na a5=AB:=by decide +kernel
abbrev mT:=m8 ia lp Nb a5
abbrev mW:=C8 ia lp mf gn jk
abbrev Bw:=t8 gn jk uw 13 [63,4032,gj,gf,fx,gc,fz,gb,ga,fy,gg] ia mT
abbrev Bt:=Bw.flatMap (fun s=>w3 ia gn jk 12 (AB,s))
abbrev Bp:=Iq ia lp mf gn jk 12
lemma mH:(Bt.take 19).all (Bp)=AB:=by decide +kernel
lemma mI:(Bt.drop 19).all (Bp)=AB:=by decide +kernel
lemma mP:Bt.all (Bp)=AB:=Go mH mI
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma nY:Bw.all (mW 13)=AB:=Hb ia lp mf gn jk 10 Bw (by decide +kernel) mP
abbrev DC:=H d6
abbrev DZ:=F f7
abbrev EA:=E f7
abbrev EB:=H e7
abbrev GW:=J DG
abbrev HK:=O EB
abbrev JF:=G DA
abbrev JJ:=E DB
abbrev JO:=H DA
abbrev JP:=F DB
abbrev JQ:=E DC
abbrev JR:=F DC
abbrev KD:=O EY
lemma xK:U ia a5 13 [63,4032,gj,gf,fx,gc,fz,gb,ga,fy,gg]:=a8 (a7 KD (H (G DY))) (I (b9 t1) (I (b9 U9) (I (b9 y5) (I (b9 W7) (I (b9 B8) (I (b9 Of) (I (b9 Du) (I (b9 Fp) (I (b9 Cq) (I (b9 N1) (I (b9 Nz) (I (b9 K4) (I (b9 y4) (I (b9 O3) (I (b9 w6) (I (b9 D1) (I (b9 Cc) (I (b9 D2) (I (b9 Fe) (I (b9 Cd) (I (b9 (d9 (Z (O (G JN)) (b9 (d9 (g2 (b4 ga MU (a8 (a7 JZ (O (O (F DZ)))) (I Ct (I T3 a3)) (H (H q3))) (b3 (O LX) (a8 (a7 JZ (F (E DZ))) (I (b9 fK) a3) (G (H q3))))))))))) (I (b9 (d9 (g2 (b4 63 MN (a8 (a7 KB (E (E DZ))) (I bK (I Ek a3)) (F (G q3))) (b3 MG (b4 gj MH sR (b3 (J JY) (b4 fx MJ (a8 (a7 KB (F (G DZ))) (I (Z (H JO) (g2 (b4 fx (O (F FG)) (a8 (a7 KK (H (E DZ))) (I dV a3) (E (G q3))) (b3 ML (b4 63 (O LB) (a8 (a7 KK (G (E DZ))) (I (Z (F JO) B6) a3) (H (G q3))) (b3 (O (E JO)) (b4 4032 (O (G GF)) (a8 (a7 KK (F (H DZ))) (I (Z (J (E JO)) H1) a3) (G (G q3))) (b3 (O (F FP)) (b4 gf (O (H GF)) (a8 (a7 KK (E (H DZ))) (I cB a3) (F (F q4))) (b3 (J (E HG)) (b4 gl (O (E GF)) (a8 (a7 KK (H (H DZ))) (I Em a3) (E (F q4))) (b3 (O LZ) (a8 (a7 KK (G (H DZ))) (I Eg (I (c0 3839 t1) (I Dx (I (c0 3839 B8) (I (c0 3839 cE) (I (c0 3839 W0) (I (c0 3839 y5) a3))))))) nR))))))))))))) a3) (H (F q4))) (b3 MR (b4 gf MT (a8 (a7 KB (E (G DZ))) (I eT (I fG a3)) (G (F q4))) (b3 (J (G GO)) (b4 4032 MO (a8 (a7 KB (H (G DZ))) (I fP a3) (F (E q4))) (b3 (J (H JF)) (b4 gb MV (a8 (a7 KB (G (G DZ))) (I Nu a3) (E (E q4))) (b3 (O (E JF)) (b4 fz NF (a8 (a7 KB (J (F EA))) (I bN a3) (H (E q4))) (b3 (J (E JF)) (b4 gc NH (a8 (a7 KB (J (O (F EA)))) (I Dq a3) (G (E q4))) (b3 (F JF) (b4 ga MU (a8 (a7 KB (O (O (F EA)))) (I T2 a3) (F (H q4))) (b3 (O (G JO)) (b4 fy NE (a8 (a7 KB (F (E EA))) (I cY a3) (E (H q4))) (b3 (J (G JO)) (a8 (a7 KB (E (E EA))) (I (b9 D2) (I (b9 B8) (I (b9 Cc) (I (b9 N1) (I (b9 dY) (I (b9 D1) (I (b9 O3) (I (b9 y4) (I (b9 x7) (I (b9 D3) (I (b9 cD) a3))))))))))) nS)))))))))))))))))))))))) (I (b9 (d9 (g2 (b4 4032 MO (a8 (a7 HK (H (E EA))) (I fM (I W6 a3)) (H (H q4))) (b3 (H HX) (b4 fx MJ (a8 (a7 HK (G (E EA))) (I dL (I bJ a3)) (G (H q4))) (b3 (O (E HX)) (b4 gj MH (a8 (a7 HK (F (G EA))) (I (Z (J (G JP)) (g2 (b4 fx (O (F FN)) (a8 (a7 KR (F (H EA))) (I (Z (O (H JF)) B6) a3) (F (G q4))) (b3 ML (b4 gl (O (H FN)) (a8 (a7 KR (E (H EA))) (I (Z (J (G JF)) (d8 (O (E EN)) (I C0 a3) (E (G q4)))) a3) (H (G q4))) (b3 (O (G FM)) (b4 4032 (O (E JP)) (a8 (a7 KR (H (H EA))) (I (b6 (O (G JF)) W6) a3) (G (G q4))) (b3 (H JP) (a8 (a7 KR (G (H EA))) (I (c0 4031 T4) (I Di (I Zq (I (Z (F JP) L9) (I (Z (J (E JP)) eN) a3))))) nT))))))))) (I (Z (O (G JP)) Fu) a3)) (F (F q5))) (b3 (J (E HX)) (b4 gf MT (a8 (a7 HK (E (G EA))) (I Fu (I eZ a3)) (E (F q5))) (b3 (F HX) (b4 ga MU (a8 (a7 HK (H (G EA))) (I Cb a3) (H (F q5))) (b3 (O (G JJ)) (b4 gb MV (a8 (a7 HK (G (G EA))) (I Eh a3) (G (F q5))) (b3 (J (G JJ)) (b4 fz NF (a8 (a7 HK (J (F DX))) (I (Z (F JJ) Fm) a3) (F (E q5))) (b3 (O (H JJ)) (b4 gc NH (a8 (a7 HK (J (O (F DX)))) (I Ch a3) (E (E q5))) (b3 (J (H JJ)) (b4 gg (J LZ) (a8 (a7 HK (O (O (F DX)))) (I Ex a3) (H (E q5))) (b3 (O (E JJ)) (a8 (a7 HK (F (E DX))) (I (b9 Cc) (I (b9 (d9 (Z (J (E JJ)) (b9 T4)))) (I (b9 K4) (I (b9 fL) (I (b9 Of) a3))))) nU)))))))))))))))))))))) (I (b9 eQ) (I (b9 Oa) (I (b9 (d9 (g2 (b4 gb MV (a8 (a7 GW (E (E DX))) (I Nx a3) (G (E q5))) (b3 (O MB) (b4 gc NH (a8 (a7 GW (H (E DX))) (I fH a3) (F (H q5))) (b3 (O (E JQ)) (b4 4032 MO (a8 (a7 GW (G (E DX))) (I Bx a3) (E (H q5))) (b3 (J (E JQ)) (b4 fx MJ (b4 ga (J (F GT)) (a8 (a7 GW (F (H DX))) (I (b6 (O (G EP)) Cu) a3) (H (H q5))) (b3 (J (G HX)) (a8 (a7 GW (E (H DX))) (I eF a3) (G (H q5))))) (b3 (F JQ) (b4 gj MH (a8 (a7 GW (H (H DX))) (I U6 (I Ed a3)) (F (G q5))) (b3 (O (G JR)) (b4 63 MN (a8 (a7 GW (G (H DX))) (I cO a3) (E (G q5))) (b3 (J (G JR)) (b4 ga MU (a8 (a7 GW (F (G DX))) (I Cu a3) (H (G q5))) (b3 (H JR) (b4 fz NF (a8 (a7 GW (E (G DX))) (I Nq a3) (G (G q5))) (b3 (O (E JR)) (b4 fy NE (a8 (a7 GW (H (G DX))) (I cU a3) (F (F q6))) (b3 (J (E JR)) (b4 gg (J LZ) (a8 (a7 GW (F (G DY))) (I (c0 2047 Cd) (I (c0 2047 M9) (I (c0 2047 B7) (I (c0 2047 w6) (I (c0 2047 S3) (I (c0 2047 Oh) (I (c0 2047 Ce) a3))))))) nW) (b3 (F JR) (a8 (a7 GW (E (G DY))) (I (b9 V1) (I (b9 Cd) (I (b9 t1) (I (b9 x7) (I (b9 M9) (I (b9 y4) (I (b9 B7) (I (b9 w6) (I (b9 N1) (I (b9 Og) (I (b9 Oh) (I (b9 Ce) a3)))))))))))) nX)))))))))))))))))))))))) (I (b9 S4) (I (b9 Ce) (I (b9 Ob) (I (b9 Oc) a3)))))))))))))))))))))))))))))) nY
abbrev JS:=H DC
abbrev KL:=J FA
abbrev MC:=O GZ
abbrev MD:=E HJ
lemma K5:d5 ia 13:=d9 (g2 (b4 63 MN (b4 gb (J MB) (a8 (a7 KD (H (F DL))) (I (b6 NI M1) (I (b6 NI (Z (J (F FC)) bD)) (I (b6 NI bG) (I (b6 NI (d8 (J (H EH)) (I (c0 4094 Du) (I (c0 4094 y5) (I (c0 4094 Dv) (I Dw (I (c0 4094 G1) a3))))) zY)) (I (b6 NI bK) (I (c0 3838 (d9 (Z (O (H EO)) (b9 (d9 (Z (J (H EO)) (b9 cA))))))) (I (c0 3838 y5) (I (b6 (O KS) Eh) (I (c0 3838 B8) a3))))))))) qc) (b3 (O MB) (a8 (a7 KD (G (G DL))) (I cO a3) (H (F r3))))) (b3 MG (b4 gj MH (a8 (a7 KD (G (F DN))) (I cT (I dI a3)) (H (H r4))) (b3 (J JY) (b4 fx MJ (a8 (a7 KD (E (F DQ))) (I (g2 (b4 gb (J (G GC)) (a8 (a7 KL (F (E DN))) (I dK a3) (E (G r4))) (b3 (O MB) (b4 ga (J (F GT)) (a8 (a7 KL (E (E DN))) (I Gf a3) (H (G r4))) (b3 (O (H GT)) (b4 gg (J LJ) (a8 (a7 KL (H (E DN))) (I Es a3) (G (G r4))) (b3 (J (H GT)) (b4 fy (O (G HF)) (a8 (a7 KL (G (E DN))) (I cZ a3) (F (F r5))) (b3 (O (E GT)) (b4 gc (J LV) (a8 (a7 KL (F (H DN))) (I (Z (J (E HR)) aW) a3) (E (F r5))) (b3 (J (E GT)) (a8 (a7 KL (F (G DO))) (I dL (I dP (I (c0 4079 V7) (I (c0 4079 K8) (I (c0 4079 Cq) (I D8 (I Fa (I X5 (I Fb (I bD (I (c0 4079 D7) (I dZ a3)))))))))))) qt)))))))))))) (I (Z (O (H HU)) eK) a3)) (H (E p7))) (b3 MR (b4 gf MT (a8 (a7 KD (H (E DT))) (I (g2 (b4 gg (O (E FI)) (m1 [] (b6 (J (F HH)) eS)) (b3 (O LJ) (b4 gc (J (E FI)) (a8 (a7 KL (F (F DR))) (I (Z (O (F HH)) Eq) a3) (E (E p8))) (b3 (O LV) (b4 gb (O (F FI)) (a8 (a7 KL (E (F DR))) (I X3 a3) (H (E p8))) (b3 (O (G GC)) (b4 fy (O (G HA)) (a8 (a7 KL (H (F DR))) (I (Z (J (E HH)) L4) a3) (G (E p8))) (b3 (J (F FI)) (b4 ga (O (H HA)) (a8 (a7 KL (G (F DR))) (I (Z (O (E HH)) Eq) a3) (F (H p8))) (b3 (J (G HA)) (a8 (a7 KL (F (G DR))) (I Gd (I eT (I eY (I Fr (I (Z (O (F IW)) G8) (I eZ (I fD a3))))))) q17)))))))))))) (I (g2 (b4 fz (O (H GJ)) (a8 (a7 MC (E (G DR))) (I (Z (O (F IX)) Fs) a3) (E (F p9))) (b3 (J (F FW)) (b4 ga (O (H HA)) (a8 (a7 MC (H (G DR))) (I (Z (J (E IX)) T8) a3) (H (F p9))) (b3 (J (G FV)) (b4 gg (O (E FI)) (a8 (a7 MC (G (G DR))) (I (Z (J (H IX)) (d8 (J (F EM)) (I Ge (I (b6 (O (G EP)) T2) (I eB (I (b6 (O (G EP)) Y0) (I (c0 3567 dU) (I (Z (O (E IX)) X9) a3)))))) (G (F p9)))) a3) (F (E p9))) (b3 (J (H FV)) (b4 fy (O (G HA)) (a8 (a7 MC (F (F DS))) (I (Z (O (H IX)) Z0) a3) (E (E p9))) (b3 (J (E FV)) (b4 gc (J (E FI)) (a8 (a7 MC (E (F DS))) (I T8 a3) (H (E p9))) (b3 (J (F FV)) (a8 (a7 MC (E (E DT))) (I fD (I (c0 4087 Fj) (I (Z (J (G IX)) Gc) (I Ft (I Fu (I fC (I fG (I (Z (J (E FT)) T3) (I (c0 4087 G2) (I (c0 4087 (d9 (Z (O (E GJ)) (b9 fK)))) (I (c0 4087 fL) a3))))))))))) q1b)))))))))))) a3)) (E (H q0))) (b3 (J (G GO)) (b4 4032 MO (a8 (a7 KD (F (F DV))) (I dS (I Ez (I Y4 (I Ey (I Dz (I fM (I Ec (I fP (I Bx (I Nt (I W6 a3))))))))))) (H (F q2))) (b3 (J (H JF)) (b4 fz NF (a8 (a7 KD (E (F DV))) (I (Z (O (F JB)) By) a3) (G (F q2))) (b3 (O (E JS)) (b4 fy NE (a8 (a7 KD (H (F DV))) (I bC a3) (F (E q2))) (b3 (J (E JS)) (b4 gg (J LZ) (a8 (a7 KD (G (F DV))) (I eS a3) (E (E q2))) (b3 (F JS) (b4 gc NH (a8 (a7 KD (F (E DV))) (I aC a3) (H (E q2))) (b3 (O (G JQ)) (b4 gb MV (a8 (a7 KD (G (H DW))) (I Eh (I Nu (I F7 (I (c0 3839 B8) (I Bz (I (c0 3839 Du) (I (c0 3839 t1) (I (c0 3839 Dv) (I (c0 3839 D3) (I H8 (I fI (I (c0 3839 cA) (I Nx (I (c0 3839 Ob) (I (c0 3839 Oc) (I (c0 3839 S4) a3)))))))))))))))) nO) (b3 (J (G JQ)) (b4 ga MU (a8 (a7 KD (J (O (F DZ)))) (I (g2 (b4 gj (O (F FJ)) (a8 (a7 (J EB) (F (G DW))) (I (d8 (O (F EN)) (I (b6 (J MD) (Z (J (H JE)) w7)) (I (b6 (J MD) M2) (I (b6 (J MD) Od) (I (b6 (J MD) (Z (O (G JE)) G9)) (I (b6 (J MD) Cb) a3))))) nP) a3) (F (E q3))) (b3 MQ (b4 fx (O (H FD)) (a8 (a7 (J EB) (E (G DW))) (I (Z (O MD) Oe) a3) (H (E q3))) (b3 (O KV) (b4 gf (J (E HA)) (a8 (a7 (J EB) (H (G DW))) (I Zi a3) (G (E q3))) (b3 (J (G GR)) (b4 4032 (O (G HJ)) (a8 (a7 (J EB) (G (G DW))) (I Oe a3) (F (H q3))) (b3 (F JN) (a8 (a7 (J EB) (J (F DZ))) (I Cb (I T2 (I Od (I M2 (I (Z (H HJ) Fq) (I (Z (J (G HJ)) z5) (I W2 (I Zo a3)))))))) nQ)))))))))) a3) (E (H q3))) (b3 (H JQ) xK)))))))))))))))))))))))
abbrev HL:=G DC
lemma Oi:V os ek 6:=Z (F HL) W1
lemma Oj:V wk em 9:=d8 (O (H EN)) (I B6 a3) (E (G q6))
lemma Ok:V nh em 8:=d8 (J (G EN)) (I (b6 (O (F GC)) Dx) (I (c0 3807 Cm) a3)) (H (G q6))
lemma Ol:V zv em 8:=Z (J (H HL)) Ok
lemma Om:V wo em 4:=d8 (O (G EN)) a3 (G (G q6))
lemma On:V zw em 7:=Z (O (G HL)) Er
abbrev DD:=G d6
abbrev JT:=F DD
lemma Oo:V aa0 em 5:=Z (J (E JT)) M8
lemma nZ:a4 zu 11978969106 21827248141 gm jb 0x248a1864963 10 [] Nj em=AB:=by decide +kernel
lemma oA:a4 zt 11984737216 21829608448 gr ig 0x22965922 11 [] Nk em=AB:=by decide +kernel
abbrev Is:=m8 d4 tc Nl em
abbrev mX:=C8 d4 tc wf il jy
abbrev oC:List j4:=[⟨0,Nat.sub 0x288a3925924967 (g6 Is),Is⟩]
lemma oB:oC.all (mX 14)=AB:=by decide +kernel
abbrev lM:List ℕ:=[3581,3567,3582,3551,3579,3575,3583,4029,4015,4030,3999,4027,4023,4031,3069,3055,3070,3039,3067,3063,3071,3837,3823,3838,3807,3835,3831,3839,2045,2031,2046,2015,2043,2039,2047,3965,3951,3966,3935,3963,3959,3967,4093,4079,4094,4063,4091,4087,4095]
lemma lQ:d7 d4 i1 wf il 0 0 14 []=AB:=by decide +kernel
lemma kN:(t8 il 0 0 14 [] d4 (m8 d4 i1 [] a5)).all (fun s=>lM.any (fun m=>s.ws.map N.tt==B m))=AB:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev JK:=E DD
abbrev JL:=G DD
abbrev JU:=H DD
lemma kR:d5 d4 14:=kP lQ h7 kN (I (h9 h7 i0 (J (G GA)) gJ) (I (h9 h7 i0 (J (G EQ)) Gf) (I (h9 h7 i0 (O (E GN)) gO) (I (h9 h7 i0 (O (F ID)) gS) (I (h9 h7 i0 (J (F IE)) gU) (I (h9 h7 i0 (O (H IE)) Zi) (I (Z9 (a7 (J t2wPGl) (F (H DH))) (I Zk (I (Z (O (F IG)) Cj) (I T2 (I Zo (I Zs (I (Z (J (F FD)) Zt) (I Cu (I (c0 3583 Cw) a3)))))))) zM) (I (h9 h7 i0 (O (E ER)) (b6 (J (H ER)) aC)) (I (h9 h7 i0 (O (H ER)) Dd) (I (h9 h7 i0 (J (G ER)) Db) (I (h9 h7 i0 (O (G ER)) De) (I (h9 h7 i0 (J (F HN)) Zx) (I (h9 h7 i0 (O (F HN)) Zz) (I (Z9 (a7 (J t2wPGl) (E (H DI))) (I Cj (I Zr (I aH (I T9 (I Dh (I U2 (I (Z (J (G FB)) Ck) a3))))))) zP) (I (h9 h7 i0 (J (H GY)) Dj) (I (h9 h7 i0 (O KE) aO) (I (h9 h7 i0 (O (G FE)) aP) (I (h9 h7 i0 (O (F IL)) aQ) (I (h9 h7 i0 (O (E IL)) aR) (I (h9 h7 i0 (J (H IL)) Z0) (I (h9 h7 i0 (J (H FP)) bC) (I (h9 h7 i0 (H JS) (c0 3837 K5)) (I (h9 h7 i0 (J (G JS)) dK) (I (h9 h7 i0 (O (G JS)) dJ) (I (Z9 (a7 (J t2wPGl) (G (G DY))) (I (b6 (J (E HL)) cW) (I (d8 (J (H EN)) (I (b6 (J (E HL)) Oi) (I (c0 3807 Cl) a3)) (F (G q6))) (I Oj (I (Z (O (E HL)) Oj) (I (Z (O (H HL)) Ol) (I (b6 (J (E HL)) (Z (J (G HL)) Do)) (I (d8 (H W9) (I (b6 (J (E HL)) Oi) (I Om (I M8 (I (d8 (F W9) (I (Z (F JT) On) a3) (J Zh)) (I (d8 (E W9) (I M8 (I Om (I Oo a3))) (O Zh)) (I On (I Oo a3))))))) nZ) (I (d8 (G W9) (I Ok (I (b6 (O (F GC)) Eg) (I M8 (I (c0 3807 Cm) (I Ol a3))))) oA) (I (c0 3807 Dk) a3))))))))) oB) (I (h9 h7 i0 (O (E JT)) dB) (I (h9 h7 i0 (H JT) X3) (I (h9 h7 i0 (J (G JT)) (c0 3839 K5)) (I (h9 h7 i0 (O (G JT)) V8) (I (h9 h7 i0 (F JK) Es) (I (h9 h7 i0 (J (E JK)) cK) (I (h9 h7 i0 (O (E JK)) Fo) (I (h9 h7 i0 (J (H JK)) cQ) (I (h9 h7 i0 (O (H JK)) Fn) (I (h9 h7 i0 (J (G JK)) eR) (I (h9 h7 i0 (O (G JK)) No) (I (h9 h7 i0 (F JU) cH) (I (h9 h7 i0 (J (E JU)) V4) (I (h9 h7 i0 (O (E JU)) Np) (I (h9 h7 i0 (H JU) El) (I (h9 h7 i0 (J (G JU)) Fs) (I (h9 h7 i0 (O (G JU)) By) (I (h9 h7 i0 (F JL) Nt) (I (h9 h7 i0 (J (E JL)) (c0 4079 K5)) (I (h9 h7 i0 (O (E JL)) cN) (I (h9 h7 i0 (J (H JL)) Ns) (I (h9 h7 i0 (O (H JL)) cT) (I (h9 h7 i0 (J (G JL)) (c0 4087 K5)) (I (h9 h7 i0 (O (G JL)) (c0 4095 K5)) a3)))))))))))))))))))))))))))))))))))))))))))))))))
theorem refute_core (C:Circuit) (hF:∀ g ∈ C.gates,Bl g)
  (hN:PEqualNP.NotBracket.notCount C ≤ 1) (hs:C.size ≤ 14)
  (hrep:PEqualNP.Represents.Represents (fun (u:Fin 6) (v:Fin 6)=>(12529996754:ℕ).testBit (6*u.val+v.val)) C):False:=by
 have hinv:∀ i,k7 d4 (Fy d4) (i2 z4 i):=by
  intro i;by_cases h:i < 12
  . have hm:=List.all_eq_true.mp lS i (List.mem_range.mpr h)
    simp only [Bool.or_eq_true,Nat.beq_eq,List.contains_iff_mem] at hm
    rcases hm with (h0 | h1) | hmem
    . exact Or.inl h0
    . exact Or.inr (Or.inl h1)
    . by_cases hx0:i2 z4 i=0
      . exact Or.inl hx0
      . by_cases hx1:i2 z4 i=d4
        . exact Or.inr (Or.inl hx1)
        . obtain ⟨u,hu,heq⟩:=List.mem_map.mp hmem
          exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u,hu,heq⟩),hx0,hx1⟩))
  . exact Or.inl (kV Io (Nat.le_of_not_lt h))
 have hfin:i2 (K0 C.gates z4) C.output=i1:=by
  rw [← lR,i2,lA,List.map_map]
  congr 1;unfold z4;rw [List.map_map]
  apply List.map_congr_left;intro p _;exact hrep p.1 p.2
 have hb:=J0 (nu2:=1) (lB C.gates hF I3.1 I3.2.1 12 z4 (Fy d4) Io mM hinv C.output hfin) hs (by rw [hQ];exact hN)
 rw [← I3.2.2] at hb
 exact kR hb
end CircP
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity in
theorem mY (C:Circuit) (hf:FanInTwo C)
  (_:NestedCover.ReadsBack 12 C)
  (hn:PEqualNP.NotBracket.notCount C ≤ 1)
  (hr:PEqualNP.Represents.Represents (fun (u v:Fin 6) =>
   (12529996754:ℕ).testBit (6*u.val+v.val)) C):15 ≤ C.size:=by
 by_contra h
 exact PEqualNP.Outside.V_meta_124902__k15_aux.refute_core C
  (fun g hg=>⟨(hf g hg).1,(hf g hg).2⟩) hn (by omega) hr
def Bn:PEqualNP.CircuitLowerBounds.Circuit:=⟨[⟨.or,[6,11]⟩,⟨.and,[4,12]⟩,⟨.or,[3,13]⟩,⟨.or,[6,9]⟩,⟨.or,[2,15]⟩,⟨.or,[10,15]⟩,⟨.or,[7,14]⟩,⟨.or,[1,17]⟩,⟨.or,[0,8]⟩,⟨.and,[19,20]⟩,⟨.or,[18,21]⟩,⟨.or,[15,22]⟩,⟨.and,[16,22]⟩,⟨.not,[24]⟩,⟨.and,[23,25]⟩],26⟩
theorem mU:PEqualNP.MetaComplexity.FanInTwo Bn:=by
 intro g hg
 simp only [Bn,List.mem_cons,List.not_mem_nil,or_false] at hg
 rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
end
end PEqualNP.Outside.V_meta_124902__k15_aux
open PEqualNP.Outside.V_meta_124902__k15_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_124902__k15 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 12529996754 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.NotBracket.notCount C ≤ 1 →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 12529996754 (6 * i.val + j.val)) C →
  15 ≤ C.size) := by
  refine ⟨⟨Bn, mU, ?_, ?_, ?_, ?_⟩, fun C hb hrb hn hr => mY C hb hrb hn hr⟩
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · unfold PEqualNP.NotBracket.notCount
    decide +kernel
  · decide +kernel
  · unfold PEqualNP.Represents.Represents
    decide +kernel
