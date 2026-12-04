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
namespace PEqualNP.Outside.V_meta_124765__k15_aux
open Bool renaming rec -> AA, and_left_comm -> AY, and_assoc -> BA, and_self -> BF, toNat_true -> BG, or_true -> BY, or_eq_false_iff -> CE, or_assoc -> CM
open Nat renaming rec -> AB, zero_lt_succ -> AD, testBit_mod_two_pow -> AK, testBit_div_two_pow -> AL, succ_lt_succ -> AS, testBit_shiftRight -> AZ, shiftRight_eq_div_pow -> BM, testBit_two_pow_of_ne -> BN, le_succ_of_le -> BO, pow_mul -> BP, zero_or -> BQ, xor_assoc -> BR, testBit_two_pow_self -> BS, mul -> BX, testBit_and -> CA, le_refl -> CD, pred -> CF, pow -> CG, add_comm -> CP, and_zero -> CQ, beq_refl -> CS, sub -> CT
open List renaming rec -> AC, toFinset_cons -> AE, range -> AF, eq_nil_of_length_eq_zero -> AG, any_map -> AN, any_eq_false -> AO, getD_cons_zero -> AT, getD_cons_succ -> AU, map_append -> AW, append_of_mem -> AX, mem_append_right -> BB, mem_flatMap -> BC, filter_cons -> BD, perm_middle -> BE, mem_singleton -> BL, reverse_nil -> BW, length_pos_of_mem -> BZ, contains_iff_mem -> CB, take_append_drop -> CC, filter_sublist -> CL, map_map -> CR
open Finset renaming insert_eq_of_mem -> AH, disjoint_empty_right -> AI, union_subset_union_right -> AJ, mem_image_of_mem -> AM, filter_insert -> AP, singleton_injective -> AQ, mem_union -> AR, empty_subset -> AV, insert_erase -> BH, notMem_empty -> BJ, insert_comm -> BK, pair_comm -> BT, filter_singleton -> BU, card_pair -> BV, union_subset -> CH, union_insert -> CI, filter_union -> CJ, image_insert -> CK, card -> CU
open Function renaming comp -> CN, Injective -> CO
noncomputable section
open Nat (beq_eq ble_eq)
open Or (inl inr)
abbrev W:=List
abbrev ac:=Bool
abbrev ad:=Finset
lemma ae:(false=true)=False:=Bool.false_eq_true
lemma af(a b:Bool):((a||b)=true)=(a=true\/b=true):=Bool.or_eq_true a b
lemma ag{a b:Bool}:((a&&b)=true)↔(a=true/\b=true):=Bool.and_eq_true_iff
lemma ah(a b:Bool):((a&&b)=true)=(a=true/\b=true):=Bool.and_eq_true a b
lemma ai:(!true)=false:=rfl
lemma aj:(!false)=true:=rfl
lemma ak(b:Bool):(true&&b)=b:=Bool.true_and b
lemma al(b:Bool):(false&&b)=false:=Bool.false_and b
lemma an(b:Bool):(true||b)=true:=Bool.true_or b
lemma ao(b:Bool):(false||b)=b:=Bool.false_or b
lemma ap(b:Bool):(b&&true)=b:=Bool.and_true b
lemma aq{α:Type*}{l1 l2:List α}{p:α->Bool}:(l1++l2).any p=(l1.any p||l2.any p):=List.any_append
lemma ar(x y i:ℕ):(x&&&y).testBit i=(x.testBit i&&y.testBit i):=CA x y i
lemma au(x y i:ℕ):(x|||y).testBit i=(x.testBit i||y.testBit i):=Nat.testBit_or x y i
lemma aw{x y:ℕ}(h:∀i,x.testBit i=y.testBit i):x=y:=Nat.eq_of_testBit_eq h
lemma ax(n i:ℕ):(2^n-1).testBit i=decide (i<n):=Nat.testBit_two_pow_sub_one n i
lemma ay(x y i:ℕ):(x^^^y).testBit i=xor (x.testBit i) (y.testBit i):=Nat.testBit_xor x y i
lemma az{α β:Type*}{f:α->β}{l:List α}{b:β}:b∈l.map f↔∃a∈l,f a=b:=List.mem_map
lemma aF{α:Type*}[DecidableEq α]{s:List α}{a:α}:a∈s.toFinset↔a∈s:=List.mem_toFinset
lemma aN{α:Type*}{a b:α}{l:List α}:a∈b::l↔a=b\/a∈l:=List.mem_cons
lemma bc{α:Type*}{p:α->Bool}:[].any p=false:=rfl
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
lemma br(b:Bool):(b&&false)=false:=Bool.and_false b
lemma bs{α β γ:Type*}{f:β->γ}{g:α->β}:(f∘g)=(fun x=>f (g x)):=rfl
lemma bt{α:Type*}{l:List α}{p:α->Bool}:(l.all p=true)↔∀x∈l,p x=true:=List.all_eq_true
lemma bu{α:Type*}[BEq α][LawfulBEq α]{a:α}{l:List α}:l.contains a=true↔a∈l:=CB
lemma bv{α:Type*}[DecidableEq α]{a:α}{s:Finset α}(h:a∉s):(insert a s).card=s.card+1:=Finset.card_insert_of_notMem h
lemma bw{α:Type*}[DecidableEq α](s:Finset α){t:Finset α}{a:α}(h:a∈t):a∈s∪t:=Finset.mem_union_right s h
lemma bx{α:Type*}[DecidableEq α]{s:Finset α}(t:Finset α){a:α}(h:a∈s):a∈s∪t:=Finset.mem_union_left t h
lemma bz{α:Type*}{l:List α}{p:α->Bool}:l.any p=true↔∃x∈l,p x=true:=List.any_eq_true
lemma bL{α β:Type*}{f:α->β}{a:α}{l:List α}:(a::l).map f=f a::l.map f:=rfl
lemma bR{α:Type*}[DecidableEq α]{l:List α}(h:l.Nodup):l.toFinset.card=l.length:=List.toFinset_card_of_nodup h
lemma ca{α:Type*}{p:α->Bool}{l:List α}{a:α}:a∈l.filter p↔a∈l/\p a=true:=List.mem_filter
lemma cb{α β:Type*}(f:α->β){l:List α}:(l.map f).length=l.length:=List.length_map f
lemma cc{α:Type*}{l:List α}{n:ℕ}(h:n<l.length):l[n]∈l:=List.getElem_mem h
lemma cd{α:Type*}(a:α):({a}:Finset α).card=1:=Finset.card_singleton a
lemma ce{α:Type*}[DecidableEq α](a:α){s t:Finset α}(h:s⊆t):insert a s⊆insert a t:=Finset.insert_subset_insert a h
lemma cf{α:Type*}[DecidableEq α](s t:Finset α):(s∪t).card<=s.card+t.card:=Finset.card_union_le s t
lemma cg{α:Type*}[DecidableEq α](a:α)(s:Finset α):a∈insert a s:=Finset.mem_insert_self a s
lemma ch{α:Type*}{a:α}(y:α){l:List α}(h:a∈l):a∈y::l:=List.mem_cons_of_mem y h
lemma ci{α:Type*}{a:α}{as bs:List α}:(a::as)++bs=a::(as++bs):=rfl
lemma cj(b:Bool):((!b)=true)=(b=false):=Bool.not_eq_true' b
lemma cl{m n k:ℕ}(h:m<k*n):m/k<n:=Nat.div_lt_of_lt_mul h
lemma cm(x:ℕ):x&&&x=x:=Nat.and_self x
lemma cn(n m:ℕ):n^(m+1)=n^m*n:=Nat.pow_succ n m
lemma co(n m:ℕ):n*m=m*n:=Nat.mul_comm n m
lemma cp(i:ℕ):(0:ℕ).testBit i=false:=Nat.zero_testBit i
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
lemma df{b:Bool}:b=false↔b≠true:=Bool.eq_false_iff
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
def Hg (isU:ac) (A:ad α) (z:α):Prop :=
 match isU with
 | false=>∃ a b,a≠b/\A={a,b}/\z ∈ bop a b
 | true=>∃ a,A={a}/\z ∈ uop a
def r9 (isU:ac) (s:ad α) (z:α) (s':ad α):Prop:=∃ A d:ad α,Hg bop uop isU A z/\z ∉ s/\s=A ∪ d/\s'=insert z d
def j0:ℕ->W α->ad α->Prop
 | _,[],s=>s={goal}
 | nu,z::zs,s=>∃ s',
   (r9 bop uop false s z s'/\j0 nu zs s') \/
   (0 < nu/\r9 bop uop true s z s'/\j0 (nu - 1) zs s')
variable {bop uop goal}
lemma C6 {k d nu2:ℕ} {av:ad α} (h:k8 bop uop goal k d av) (f:d<=nu2) :
  k8 bop uop goal k nu2 av:=by
 induction k generalizing d nu2 av with
 | zero=>exact h
 | succ k ih =>
  rcases h with e | ⟨a,ha,b,hb,g,z,hz,tail⟩ | ⟨hpos,a,ha,z,hz,tail⟩
  . exact inl (ih e f)
  . exact inr (inl ⟨a,ha,b,hb,g,z,hz,ih tail f⟩)
  . exact inr (inr ⟨by omega,a,ha,z,hz,ih tail (by omega)⟩)
lemma K1 {k n d nu2:ℕ} {av:ad α} (h:k8 bop uop goal k d av)
  (f:k<=n) (e:d<=nu2):k8 bop uop goal n nu2 av:=by
 have h1:k8 bop uop goal k nu2 av:=C6 h e
 induction f with
 | refl=>exact h1
 | step _ ih=>exact inl ih
lemma F1 {k nu:ℕ} {av1 av2:ad α} (h:k8 bop uop goal k nu av1) (d:av1 ⊆ av2) :
  k8 bop uop goal k nu av2:=by
 induction k generalizing nu av1 av2 with
 | zero=>exact d h
 | succ k ih =>
  rcases h with e | ⟨a,ha,b,hb,g,z,hz,tail⟩ | ⟨f,a,ha,z,hz,tail⟩
  . exact inl (ih e d)
  . exact inr (inl ⟨a,d ha,b,d hb,g,z,hz,ih tail (ce z d)⟩)
  . exact inr (inr ⟨f,a,d ha,z,hz,ih tail (ce z d)⟩)
lemma Z0 {u un:ℕ} {d av1 av2:ad α}
  (h:n2 bop uop u un d av1) (f:av2 ⊆ av1):n2 bop uop u un d av2:=by
 induction u generalizing un d with
 | zero=>exact f.trans h
 | succ u ih =>
  rcases h with e | ⟨a,ha,b,hb,i,z,hz,tail⟩ | ⟨g,a,ha,z,hz,tail⟩
  . exact inl (ih e)
  . exact inr (inl ⟨a,ha,b,hb,i,z,hz,ih tail⟩)
  . exact inr (inr ⟨g,a,ha,z,hz,ih tail⟩)
lemma Gg {u un m mn:ℕ} {d av:ad α}
  (hr:n2 bop uop u un d av) (hb:k8 bop uop goal m mn av) :
  k8 bop uop goal (u+m) (un+mn) d:=by
 induction u generalizing un d with
 | zero=>simpa using C6 (F1 hb hr) (Nat.le_add_left mn un)
 | succ u ih =>
  rw[Nat.succ_add];rcases hr with e | ⟨a,ha,b,hb',g,z,hz,tail⟩ | ⟨hpos,a,ha,z,hz,tail⟩
  . exact inl (ih e)
  . exact inr (inl ⟨a,ha,b,hb',g,z,hz,ih tail⟩)
  . have f:un - 1+mn=un+mn - 1:=by omega
    exact inr (inr ⟨by omega,a,ha,z,hz,f ▸ ih tail⟩)
lemma Fs {u un:ℕ} {d av:ad α} (h:n2 bop uop u un d av) :
 n2 bop uop (u+1) un d av:=inl h
lemma Fu {u un:ℕ} {d av:ad α} (h:n2 bop uop u un d av)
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
lemma Fv {u un:ℕ} {d av:ad α} (h:n2 bop uop u un d av)
  {a z:α} (ha:a ∈ av) (hz:z ∈ uop a) :
  n2 bop uop (u+1) (un+1) d (insert z av):=by
 induction u generalizing un d with
 | zero =>
  exact inr (inr ⟨AD un,a,h ha,z,hz,ce z h⟩)
 | succ u ih =>
  rcases h with e | ⟨x,hx,y,hy,f,w,hw,tail⟩ | ⟨hpos,x,hx,w,hw,tail⟩
  . exact inl (ih e)
  . exact inr (inl ⟨x,hx,y,hy,f,w,hw,ih tail⟩)
  . have g:(un - 1)+1=un:=by omega
    exact inr (inr ⟨AD un,x,hx,w,hw,by simpa[g] using ih tail⟩)
lemma Fq {u un:ℕ} {h s s':ad α} {z:α} {isU:ac}
  (hr:n2 bop uop u un h s) (hs:r9 bop uop isU s z s') :
  n2 bop uop (u+1) (un+isU.toNat) h s':=by
 rcases hs with ⟨A,f,g,_,d,rfl⟩;have e:f ⊆ s:=d ▸ cr
 cases isU with
 | false =>
  rcases g with ⟨a,b,i,rfl,hz⟩;have ha:a ∈ s:=d ▸ bx _ (by simp);have hb:b ∈ s:=d ▸ bx _ (by simp);simpa using Z0 (Fu hr ha hb i hz) (ce z e)
 | true =>
  rcases g with ⟨a,rfl,hz⟩;have ha:a ∈ s:=d ▸ bx _ (by simp);simpa using Z0 (Fv hr ha hz) (ce z e)
lemma Fr {d nu2:ℕ} {zs:W α} {s:ad α}
  (h:j0 bop uop goal d zs s) (g:d<=nu2) :
  j0 bop uop goal nu2 zs s:=by
 induction zs generalizing d nu2 s with
 | nil=>exact h
 | cons z zs ih =>
  rcases h with ⟨s',⟨f,e⟩ | ⟨hpos,f,e⟩⟩
  . exact ⟨s',inl ⟨f,ih e g⟩⟩
  . exact ⟨s',inr ⟨by omega,f,ih e (by omega)⟩⟩
lemma Ge {k nu:ℕ} {av:ad α} (h:k8 bop uop goal k nu av) :
  ∃ zs:W α,zs.length<=k/\∃ s ⊆ av,j0 bop uop goal nu zs s:=by
 induction k generalizing nu av with
 | zero=>exact ⟨[],CD 0,{goal},Finset.singleton_subset_iff.mpr h,rfl⟩
 | succ k ih =>
  rcases h with l | ⟨a,ha,b,hb,n,z,hz,tail⟩ | ⟨m,a,ha,z,hz,tail⟩
  . obtain ⟨zs,e,s,hs,i⟩:=ih l;exact ⟨zs,BO e,s,hs,i⟩
  . obtain ⟨zs,e,t,ht,i⟩:=ih tail
    by_cases sub:t ⊆ av
    . exact ⟨zs,BO e,t,sub,i⟩
    . have g:z ∈ t:=by
       by_contra hn;apply sub;intro u hu;rcases bh.mp (ht hu) with rfl | ok
       . exact False.elim (hn hu)
       . exact ok
      have f:z ∉ av:=fun hh=>sub ((AH hh) ▸ ht);let d:=t.erase z
      have j:d ⊆ av:=by
       intro u hu;have hu':=cu.mp hu;exact (bh.mp (ht hu'.2)).resolve_left hu'.1
      let s:ad α:=({a,b}:ad α) ∪ d;have hs:s ⊆ av:=CH (Finset.insert_subset ha (Finset.singleton_subset_iff.mpr hb)) j
      refine ⟨z::zs,Nat.succ_le_succ e,s,hs,insert z d,
       inl ⟨⟨{a,b},d,⟨a,b,n,rfl,hz⟩,fun hm=>f (hs hm),rfl,rfl⟩,?_⟩⟩
      simpa[d,BH g] using i
  . obtain ⟨zs,e,t,ht,i⟩:=ih tail
    by_cases sub:t ⊆ av
    . exact ⟨zs,BO e,t,sub,Fr i (by omega)⟩
    . have g:z ∈ t:=by
       by_contra hn;apply sub;intro u hu;rcases bh.mp (ht hu) with rfl | ok
       . exact False.elim (hn hu)
       . exact ok
      have f:z ∉ av:=fun hh=>sub ((AH hh) ▸ ht);let d:=t.erase z
      have j:d ⊆ av:=by
       intro u hu;have hu':=cu.mp hu;exact (bh.mp (ht hu'.2)).resolve_left hu'.1
      let s:ad α:={a} ∪ d;have hs:s ⊆ av:=CH (Finset.singleton_subset_iff.mpr ha) j
      refine ⟨z::zs,Nat.succ_le_succ e,s,hs,insert z d,
       inr ⟨m,⟨{a},d,⟨a,rfl,hz⟩,fun hm=>f (hs hm),rfl,rfl⟩,?_⟩⟩
      simpa[d,BH g] using i
lemma Fm {nu:ℕ} {zs:W α} {s:ad α} (h:j0 bop uop goal nu zs s) :
  k8 bop uop goal zs.length nu s:=by
 induction zs generalizing nu s with
 | nil=>change s={goal} at h;rw[h];exact dd goal
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,e,i,_,d,rfl⟩,g⟩ | ⟨j,⟨A,e,i,_,d,rfl⟩,g⟩⟩
  . have hb:=ih g;have f:insert z e ⊆ insert z s:=ce z (d ▸ cr);rcases i with ⟨a,b,k,rfl,hz⟩
    exact inr (inl ⟨a,d ▸ bx _ (by simp),
     b,d ▸ bx _ (by simp),k,z,hz,F1 hb f⟩)
  . have hb:=ih g;have f:insert z e ⊆ insert z s:=ce z (d ▸ cr);rcases i with ⟨a,rfl,hz⟩;exact inr (inr ⟨j,a,d ▸ bx _ (by simp),z,hz,F1 hb f⟩)
lemma p3 {nu:ℕ} {zs:W α} {s:ad α} (h:j0 bop uop goal nu zs s) :
  s.card<=zs.length+1:=by
 induction zs generalizing nu s with
 | nil=>change s={goal} at h;simp[h]
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,d,⟨a,b,_,rfl,_⟩,e,rfl,rfl⟩,g⟩ |
            ⟨_,⟨A,d,⟨a,rfl,_⟩,e,rfl,rfl⟩,g⟩⟩
  . have f:z ∉ d:=fun hm=>e (bw _ hm);have ht:=ih g;rw[bv f] at ht;have hu:=cf ({a,b}:ad α) d;have h1:=ct a {b};simp only[cd] at h1;simp only[bg];omega
  . have f:z ∉ d:=fun hm=>e (bw _ hm);have ht:=ih g;rw[bv f] at ht;have hu:=cf ({a}:ad α) d;simp only[cd,bg] at hu ⊢;omega
lemma Yi (D:α->Prop) (hd:D goal)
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
lemma Yj (D:α->Prop) (hd:D goal)
  (e:∀ a b,∀ z ∈ bop a b,D z->D a\/D b)
  {zs:W α} {s:ad α} (h:j0 bop uop goal 0 zs s):∃ w ∈ s,D w:=by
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
lemma Z6 (D:α->Prop) (hd:D goal)
  (i:∀ a b,∀ z ∈ bop a b,D z->D a\/D b)
  {nu:ℕ} {zs:W α} {s:ad α} (h:j0 bop uop goal nu zs s) (hc:s.card=zs.length+1) :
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
def J7 (isU:ac) (ls:ℕ) (s:ad ℕ) (z:ℕ) (s':ad ℕ):Prop:=∃ A d:ad ℕ,Hg bop uop isU A z/\(ls=0\/ls ∈ A\/ls < z)/\z ∉ s/\s=A ∪ d/\s'=insert z d
def n9:ℕ->ℕ->W ℕ->ad ℕ->Prop
 | _,_,[],s=>s={goal}
 | nu,ls,z::zs,s=>∃ s',
   (J7 bop uop false ls s z s'/\n9 nu z zs s') \/
   (0 < nu/\J7 bop uop true ls s z s'/\n9 (nu - 1) z zs s')
variable {bop uop goal}
lemma o6 {nu ls:ℕ} {zs:W ℕ} {s:ad ℕ} (h:n9 bop uop goal nu ls zs s) :
  j0 bop uop goal nu zs s:=by
 induction zs generalizing nu ls s with
 | nil=>exact h
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,d,f,_,hz,hs,hs'⟩,e⟩ | ⟨g,⟨A,d,f,_,hz,hs,hs'⟩,e⟩⟩
  . exact ⟨s',inl ⟨⟨A,d,f,hz,hs,hs'⟩,ih e⟩⟩
  . exact ⟨s',inr ⟨g,⟨A,d,f,hz,hs,hs'⟩,ih e⟩⟩
lemma Yp {nu ls:ℕ} {zs:W ℕ} {s:ad ℕ}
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
lemma Zr {k j:ac} {s0 s1 g0:ad ℕ} {z1 z2:ℕ}
  (h1:r9 bop uop k s0 z1 s1) (h2:r9 bop uop j s1 z2 g0)
  (v:¬ J7 bop uop j z1 s1 z2 g0) :
  (∃ s' ⊆ s0,r9 bop uop k s' z1 g0) \/
  (z2 < z1/\∃ sm,r9 bop uop j s0 z2 sm/\r9 bop uop k sm z1 g0):=by
 rcases h1 with ⟨A1,r1,t,i,hs0,hs1⟩;rcases h2 with ⟨A2,r2,s,g,hs1',u⟩;have y:z1≠z2:=fun he=>g (hs1 ▸ he ▸ cg _ _)
 have o:¬ (z1=0\/z1 ∈ A2\/z1 < z2):=fun hc =>
  v ⟨A2,r2,s,hc,g,hs1',u⟩
 have f:z1 ∉ A2:=fun hm=>o (inr (inl hm))
 have z:z2 < z1:=by
  have hle:z2<=z1:=cy (fun h=>o (inr (inr h)));omega
 have q:z1 ∈ r2:=by
  have hm:z1 ∈ A2 ∪ r2:=hs1' ▸ hs1 ▸ cg _ _;exact (Finset.mem_union.mp hm).resolve_left f
 let Q:=r2.erase z1;have r:z1 ∉ Q:=Finset.notMem_erase z1 r2;have e:r2=insert z1 Q:=(BH q).symm;have n:z1 ∉ r1:=fun hm=>i (hs0 ▸ bw _ hm)
 have d:r1=A2 ∪ Q:=by
  ext x
  have w:x ∈ insert z1 r1<->x ∈ insert z1 (A2 ∪ Q):=by
   have:insert z1 r1=A2 ∪ insert z1 Q:=by rw[<- hs1,hs1',<- e]
   rw[this,CI]
  by_cases hx:x=z1
  . subst hx;simp[n,f,r]
  . simpa[bh,hx] using w
 by_cases m:z2 ∈ s0
 . left;have l:z2 ∉ r1:=fun hm=>g (hs1 ▸ cv hm);have p:z2 ∈ A1:=(Finset.mem_union.mp (hs0 ▸ m)).resolve_right l;refine ⟨A1 ∪ Q,?_,A1,insert z2 Q,t,?_,?_,?_⟩
   . rw[hs0,d];exact AJ cr
   . intro hm;exact i (hs0 ▸ (AJ (d ▸ cr)) hm)
   . ext x;simp only[AR,bh];constructor
     . rintro (h | h)
       . exact inl h
       . exact inr (inr h)
     . rintro (h | rfl | h)
       . exact inl h
       . exact inl p
       . exact inr h
   . rw[u,e,BK]
 . right
   refine ⟨z,insert z2 (A1 ∪ Q),
    ⟨A2,A1 ∪ Q,s,m,?_,rfl⟩,
    ⟨A1,insert z2 Q,t,?_,?_,?_⟩⟩
   . rw[hs0,d];ext x;simp only[AR];tauto
   . intro hm;rcases bh.mp hm with he | hm'
     . exact y he
     . exact i (hs0 ▸ (AJ (d ▸ cr)) hm')
   . rw[CI]
   . rw[u,e,BK]
def F9:W ℕ->W ℕ->Prop
 | [],[]=>False
 | a::xs,b::ys=>a < b\/(a=b/\F9 xs ys)
 | _,_=>False
lemma Yo (d:W ℕ) {xs ys:W ℕ} (h:F9 xs ys) :
  F9 (d++xs) (d++ys):=by
 induction d with
 | nil=>exact h
 | cons a d ih=>exact inr ⟨rfl,ih⟩
lemma aD:∀ (t:ℕ) (P:W ℕ->Prop),
  (∃ xs,xs.length=t/\P xs) ->
  ∃ xs,xs.length=t/\P xs/\∀ ys,ys.length=t->P ys->¬ F9 ys xs:=by
 intro t;induction t with
 | zero =>
  intro P ⟨xs,e,hP⟩;have hx:xs=[]:=AG e;subst hx;exact ⟨[],rfl,hP,fun ys h _=>by rw[AG h];exact id⟩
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
def t8 (bop:ℕ->ℕ->ad ℕ) (uop:ℕ->ad ℕ):ℕ->W ℕ->ad ℕ->ad ℕ->Prop
 | un,[],s0,s=>un=0/\s=s0
 | un,z::zs,s0,s=>∃ sm,
   (r9 bop uop false s0 z sm/\t8 bop uop un zs sm s) \/
   (0 < un/\r9 bop uop true s0 z sm/\t8 bop uop (un - 1) zs sm s)
lemma Zb {u1 u2:ℕ} {p q:W ℕ} {s0 s1 g0:ad ℕ}
  (h1:t8 bop uop u1 p s0 s1) (h2:t8 bop uop u2 q s1 g0) :
  t8 bop uop (u1+u2) (p++q) s0 g0:=by
 induction p generalizing u1 s0 with
 | nil=>rcases h1 with ⟨rfl,rfl⟩;simpa using h2
 | cons z p ih =>
  rcases h1 with ⟨sm,⟨hs,d⟩ | ⟨hpos,hs,d⟩⟩
  . exact ⟨sm,inl ⟨hs,ih d⟩⟩
  . have e:(u1 - 1)+u2=(u1+u2) - 1:=by omega
    exact ⟨sm,inr ⟨by omega,hs,e ▸ ih d⟩⟩
lemma Zs {un:ℕ} {isU:ac} {p:W ℕ} {s0 s1 g0:ad ℕ} {z:ℕ}
  (h1:t8 bop uop un p s0 s1) (h2:r9 bop uop isU s1 z g0) :
  t8 bop uop (un+isU.toNat) (p++[z]) s0 g0:=by
 apply Zb h1
 cases isU with
 | false=>exact ⟨g0,inl ⟨h2,rfl,rfl⟩⟩
 | true=>exact ⟨g0,inr ⟨Nat.zero_lt_one,h2,rfl,rfl⟩⟩
lemma Ya {u1 u2:ℕ} {p q:W ℕ} {s0 s1:ad ℕ}
  (h1:t8 bop uop u1 p s0 s1) (h2:j0 bop uop goal u2 q s1) :
  j0 bop uop goal (u1+u2) (p++q) s0:=by
 induction p generalizing u1 s0 with
 | nil=>rcases h1 with ⟨rfl,rfl⟩;simpa using h2
 | cons z p ih =>
  rcases h1 with ⟨sm,⟨hs,d⟩ | ⟨hpos,hs,d⟩⟩
  . exact ⟨sm,inl ⟨hs,ih d⟩⟩
  . have e:(u1 - 1)+u2=(u1+u2) - 1:=by omega
    exact ⟨sm,inr ⟨by omega,hs,e ▸ ih d⟩⟩
lemma Yl {un:ℕ} {p:W ℕ} {e s0 s:ad ℕ}
  (j:s0 ⊆ e) (h:t8 bop uop un p s0 s) :
  n2 bop uop p.length un e s:=by
 have go:∀ (p:W ℕ) (u un0 un1:ℕ) (s1 g0:ad ℕ),
   n2 bop uop u un0 e s1->t8 bop uop un1 p s1 g0 ->
   n2 bop uop (u+p.length) (un0+un1) e g0:=by
  intro p;induction p with
  | nil =>
   intro u un0 un1 s1 g0 hr f;rcases f with ⟨rfl,rfl⟩;simpa using hr
  | cons z p ih =>
   intro u un0 un1 s1 g0 hr f;rcases f with ⟨sm,⟨i,g⟩ | ⟨hpos,i,g⟩⟩
   . have hr':=Fq hr i;have d:=ih (u+1) un0 un1 sm g0 (by simpa using hr') g;simpa[bg,Nat.add_assoc,CP,Nat.add_left_comm] using d
   . have hr':=Fq hr i;have d:=ih (u+1) (un0+1) (un1 - 1) sm g0 (by simpa using hr') g;have k:(un0+1)+(un1 - 1)=un0+un1:=by omega
     rw[k] at d;simpa[bg,Nat.add_assoc,CP,Nat.add_left_comm] using d
 simpa using go p 0 0 un s0 s j h
lemma Yd:∀ (L:W ℕ) (un:ℕ) (z1:ℕ) (f s:ad ℕ),
  t8 bop uop un (L++[z1]) f s ->
  ∃ (g:ac) (d:ℕ) (e:ad ℕ),
   d+g.toNat=un/\t8 bop uop d L f e/\r9 bop uop g e z1 s:=by
 intro L;induction L with
 | nil =>
  intro un z1 f s hr;simp only[cq] at hr;rcases hr with ⟨sm,⟨hs1,rfl,rfl⟩ | ⟨m,hs1,h0,rfl⟩⟩
  . exact ⟨false,0,f,rfl,⟨rfl,rfl⟩,hs1⟩
  . exact ⟨true,0,f,by simp only[BG];omega,⟨rfl,rfl⟩,hs1⟩
 | cons u us ihp =>
  intro un z1 f s hr;rcases hr with ⟨sm,⟨l,h⟩ | ⟨m,l,h⟩⟩
  . obtain ⟨g,d,e,j,i,k⟩:=ihp un z1 sm s h;exact ⟨g,d,e,j,⟨sm,inl ⟨l,i⟩⟩,k⟩
  . obtain ⟨g,d,e,j,i,k⟩:=ihp (un - 1) z1 sm s h;exact ⟨g,d+1,e,by omega,⟨sm,inr ⟨AD _,l,by simpa using i⟩⟩,k⟩
lemma Yz {m t:ℕ} {ze s0:ad ℕ} {g:W ℕ} (hs0:s0 ⊆ ze)
  (z0:∀ zs,zs.length < t->∀ s ⊆ ze,¬ j0 bop uop goal m zs s)
  (z:∀ ys,ys.length=t->(∃ s' ⊆ ze,j0 bop uop goal m ys s')->¬ F9 ys g) :
  ∀ (k:W ℕ) (l:W ℕ) (h f:ℕ) (s:ad ℕ),
   h+f<=m ->
   l++k=g ->
   g.length=t ->
   t8 bop uop h l s0 s ->
   j0 bop uop goal f k s ->
   n9 bop uop goal f (l.getLastD 0) k s:=by
 intro k;induction k with
 | nil=>intro l h f s _ _ _ _ zl;exact zl
 | cons z2 k ih =>
  intro l h f s hsum j v x zl
  have mk_step:∀ (n:ac) (i:ℕ) (d:ad ℕ),
    n.toNat+i<=f ->
    r9 bop uop n s z2 d ->
    j0 bop uop goal i k d ->
    J7 bop uop n (l.getLastD 0) s z2 d /\
    n9 bop uop goal i z2 k d:=by
   intro n i d hnu2 p e
   have zn:J7 bop uop n (l.getLastD 0) s z2 d:=by
    cases zj:l.reverse with
    | nil =>
     have hp:l=[]:=List.reverse_eq_nil_iff.mp zj;subst hp;rcases p with ⟨A,zt,zz,hz,hs,hs'⟩;exact ⟨A,zt,zz,inl rfl,hz,hs,hs'⟩
    | cons z1 prev_rev =>
     have hp:l=prev_rev.reverse++[z1]:=by
      have:=congrArg List.reverse zj;simpa using this
     have zq:l.getLastD 0=z1:=by rw[hp];simp
     rw[zq];by_contra zx
     obtain ⟨q,zf,zg,hu_eq,u,zu⟩ :=
      Yd prev_rev.reverse h z1 s0 s (hp ▸ x)
     rcases Zr zu p zx with ⟨s',hs'sub,o⟩ | ⟨x1,sm,zc,zb⟩
     . have zm:n2 bop uop prev_rev.reverse.length zf ze s' :=
        Z0 (Yl hs0 u) hs'sub
       have w:j0 bop uop goal (q.toNat+i) (z1::k) s':=by
        cases q with
        | false=>exact ⟨d,inl ⟨o,by simpa using e⟩⟩
        | true=>exact ⟨d,inr ⟨by simp only[BG];omega,o,by simpa using e⟩⟩
       have zr:k8 bop uop goal (1+k.length) (q.toNat+i) s':=by
        simpa[CP] using Fm w
       have zi:k8 bop uop goal (prev_rev.reverse.length+(1+k.length)) m ze :=
        C6 (Gg zm zr) (by omega)
       obtain ⟨zs',hzs'_le,s_w,zv,zk⟩:=Ge zi
       have zp:zs'.length < t:=by
        rw[<- j,hp] at v;simp only[length_append,bg,length_nil] at v;omega
       exact z0 zs' zp s_w zv zk
     . let ys:=prev_rev.reverse++(z2::z1::k)
       have y:j0 bop uop goal (n.toNat+(q.toNat+i)) (z2::z1::k) zg:=by
        have h1:j0 bop uop goal (q.toNat+i) (z1::k) sm:=by
         cases q with
         | false=>exact ⟨d,inl ⟨zb,by simpa using e⟩⟩
         | true=>exact ⟨d,inr ⟨by simp only[BG];omega,zb,by simpa using e⟩⟩
        cases n with
        | false=>exact ⟨sm,inl ⟨zc,by simpa using h1⟩⟩
        | true=>exact ⟨sm,inr ⟨by simp only[BG];omega,zc,by simpa using h1⟩⟩
       have zh:j0 bop uop goal m ys s0 :=
        Fr (Ya u y) (by omega)
       have zd:ys.length=t:=by
        rw[<- j,hp] at v;simp only[ys,length_append,bg,length_nil] at v ⊢;omega
       have zy:F9 ys g:=by
        have x2:g=prev_rev.reverse++(z1::z2::k):=by rw[<- j,hp];simp
        rw[x2];exact Yo prev_rev.reverse (inl x1)
       exact z ys zd ⟨s0,hs0,zh⟩ zy
   have hreach':t8 bop uop (h+n.toNat) (l++[z2]) s0 d:=Zs x p;have heq':(l++[z2])++k=g:=by simpa[bd] using j
   have hlast':(l++[z2]).getLastD 0=z2:=by simp
   have r:=ih (l++[z2]) (h+n.toNat) i d (by omega) heq' v hreach' e;rw[hlast'] at r;exact ⟨zn,r⟩
  rcases zl with ⟨d,⟨p,e⟩ | ⟨zw,p,e⟩⟩
  . obtain ⟨zo,za⟩:=mk_step false f d (by simp) p e;exact ⟨d,inl ⟨zo,za⟩⟩
  . obtain ⟨zo,za⟩:=mk_step true (f - 1) d (by simp;omega) p e;exact ⟨d,inr ⟨zw,zo,za⟩⟩
lemma Zv {k nu:ℕ} {g:ad ℕ} (h:k8 bop uop goal k nu g) :
  ∃ zs:W ℕ,zs.length<=k/\∃ s ⊆ g,n9 bop uop goal nu 0 zs s:=by
 classical
 obtain ⟨m,q,s0,hs0,l⟩:=Ge h
 have j:∃ t:ℕ,∃ zs:W ℕ,zs.length=t/\∃ s ⊆ g,j0 bop uop goal nu zs s :=
  ⟨m.length,m,rfl,s0,hs0,l⟩
 let t:=Nat.find j;have o:t<=k:=le_trans (Nat.find_min' j ⟨m,rfl,s0,hs0,l⟩) q;have i:∃ zs:W ℕ,zs.length=t/\∃ s ⊆ g,j0 bop uop goal nu zs s:=Nat.find_spec j
 have e:∀ zs,zs.length < t->∀ s ⊆ g,¬ j0 bop uop goal nu zs s:=by
  intro zs r s hs n;exact Nat.find_min j r ⟨zs,rfl,s,hs,n⟩
 obtain ⟨zs,d,⟨s,hs,n⟩,f⟩ :=
  aD t (fun xs=>∃ s ⊆ g,j0 bop uop goal nu xs s) i
 refine ⟨zs,d ▸ o,s,hs,?_⟩;have p:=Yz hs e f zs [] 0 nu s (by omega) rfl d ⟨rfl,rfl⟩ n;simpa using p
end Por
section Lists
lemma bZ {β:Type} (L:W β) (f:β->ac) (c:ℕ)
  (h1:(L.take c).all f=true) (h2:(L.drop c).all f=true):L.all f=true:=by
 rw[<- CC c L,all_append,h1,h2];rfl
lemma cJ {β:Type} (L:W β) (f:β->ac) (s c:ℕ)
  (h1:((L.drop s).take c).all f=true) (h2:(L.drop (s+c)).all f=true) :
  (L.drop s).all f=true:=by
 have h2':((L.drop s).drop c).all f=true:=by rwa [List.drop_drop]
 rw[<- CC c (L.drop s),all_append,h1,h2'];rfl
lemma Y5 {β:Type} {L:W β} {f:β->ac} {c:ℕ}
  (h1:(L.take c).all f=true) (h2:(L.drop c).all f=true):L.all f=true :=
 bZ L f c h1 h2
lemma n4 {β:Type} {L:W β} {f:β->ac} {s c:ℕ}
  (h1:((L.drop s).take c).all f=true) (h2:(L.drop (s+c)).all f=true) :
  (L.drop s).all f=true :=
 cJ L f s c h1 h2
lemma a7 {α:Type} {P:α->Prop}:∀ x ∈ ([]:W α),P x:=fun _ h=>nomatch h
lemma cB {α:Type} {P:α->Prop} {a:α} {l:W α} (ha:P a) (hl:∀ x ∈ l,P x) :
 ∀ x ∈ a::l,P x:=fun _ h=>(aN.mp h).elim (fun e=>e ▸ ha) (hl _)
lemma R1 {α:Type} {f:α->ℕ} {goal:ℕ} {ws:W α}
  (hn:(ws.map f).Nodup) (hs:(ws.map f).toFinset={goal}) :
  ∃ a,ws=[a]/\f a=goal:=by
 have hc:=bR hn;rw[hs] at hc
 cases ws with
 | nil=>simp at hc
 | cons w ws =>
  cases ws with
  | nil=>exact ⟨w,rfl,by simpa using hs⟩
  | cons=>simp at hc
lemma Ha {α:Type} {a b:α} {ws:W α} (ha:a ∈ ws) (hb:b ∈ ws) (e:a≠b) :
  ∃ l0 l1 d,ws=l0++(a::(l1++(b::d)))\/ws=l0++(b::(l1++(a::d))):=by
 induction ws with
 | nil=>simp at ha
 | cons x xs ih =>
  simp only[aN] at ha hb;rcases ha with rfl | ha'
  . rcases hb with rfl | hb'
    . exact absurd rfl e
    . obtain ⟨l1,d,rfl⟩:=AX hb';exact ⟨[],l1,d,inl rfl⟩
  . rcases hb with rfl | hb'
    . obtain ⟨l1,d,rfl⟩:=AX ha';exact ⟨[],l1,d,inr rfl⟩
    . obtain ⟨l0,l1,d,h | h⟩:=ih ha' hb'
      . exact ⟨x::l0,l1,d,inl (by simp[h])⟩
      . exact ⟨x::l0,l1,d,inr (by simp[h])⟩
end Lists
section BitPacked
lemma i4 (a b:ℕ):land a b=a&&&b:=rfl
lemma i8 (a b:ℕ):lor a b=a|||b:=rfl
lemma u0 (a b:ℕ):xor a b=a^^^b:=rfl
lemma g5 {α:Type} (f t:α) (c:ac) :
  (AA (motive:=fun _=>α) f t c)=if c=true then t else f:=by
 cases c<;>rfl
def b9 (x l:ℕ):ℕ:=(x>>>(6*l))&&&63
lemma T0 (x l:ℕ):b9 x l=(x/64^l) % 64:=by
 unfold b9;have e:(63:ℕ)=2^6 - 1:=by decide
 have d:(64:ℕ)^l=2^(6*l):=by
  have:(64:ℕ)=2^6:=by decide
  rw[this,<- BP]
 rw[BM,e,Nat.and_two_pow_sub_one_eq_mod,d]
lemma q1 (x:ℕ):b9 x 0=x % 64:=by rw[T0];simp
lemma q0 (x l:ℕ):b9 x (l+1)=b9 (x/64) l:=by
 rw[T0,T0,Nat.div_div_eq_div_mul,cn,co]
lemma v8 (x y l:ℕ):b9 (x&&&y) l=b9 x l&&&b9 y l:=by
 unfold b9;apply aw;intro r;simp only[ar,AZ]
 cases x.testBit (6*l+r)<;>cases y.testBit (6*l+r)<;>cases (63:ℕ).testBit r<;>rfl
lemma q2 (x y l:ℕ):b9 (x|||y) l=b9 x l|||b9 y l:=by
 unfold b9;apply aw;intro r;simp only[ar,au,AZ]
 cases x.testBit (6*l+r)<;>cases y.testBit (6*l+r)<;>cases (63:ℕ).testBit r<;>rfl
lemma Z3:∀ (L x y:ℕ),x < 64^L->y < 64^L ->
  (∀ l < L,b9 x l+b9 y l < 64) ->
  x+y < 64^L/\∀ l < L,b9 (x+y) l=b9 x l+b9 y l:=by
 intro L;induction L with
 | zero =>
  intro x y hx hy _;have j:x=0:=by simp at hx;omega
  have i:y=0:=by simp at hy;omega
  subst j i;exact ⟨by decide,fun l hl=>by omega⟩
 | succ L ih =>
  intro x y hx hy d;have hx':x/64 < 64^L:=cl (by simpa[cn,co] using hx);have hy':y/64 < 64^L:=cl (by simpa[cn,co] using hy);have h0:x % 64+y % 64 < 64:=by simpa[q1] using d 0 (AD L)
  have e:∀ l < L,b9 (x/64) l+b9 (y/64) l < 64:=fun l hl=>by
   simpa[q0] using d (l+1) (AS hl)
  obtain ⟨hlt',f⟩:=ih (x/64) (y/64) hx' hy' e;have h:(x+y)/64=x/64+y/64:=by omega
  have g:(x+y) % 64=x % 64+y % 64:=by omega
  refine ⟨?_,fun l hl=>?_⟩
  . have:64^(L+1)=64*64^L:=by rw[cn,co]
    omega
  . cases l with
    | zero=>rw[q1,q1,q1,g]
    | succ l=>rw[q0,q0,q0,h];exact f l (dc hl)
lemma l9:∀ (L x y:ℕ),x < 64^L->y < 64^L ->
  (∀ l < L,b9 y l<=b9 x l) ->
  x - y < 64^L/\∀ l < L,b9 (x - y) l=b9 x l - b9 y l:=by
 intro L;induction L with
 | zero =>
  intro x y hx hy _;have m:x=0:=by simp at hx;omega
  have j:y=0:=by simp at hy;omega
  subst m j;exact ⟨by decide,fun l hl=>by omega⟩
 | succ L ih =>
  intro x y hx hy g;have hx':x/64 < 64^L:=cl (by simpa[cn,co] using hx);have hy':y/64 < 64^L:=cl (by simpa[cn,co] using hy);have h0:y % 64<=x % 64:=by simpa[q1] using g 0 (AD L)
  have d:∀ l < L,b9 (y/64) l<=b9 (x/64) l:=fun l hl=>by
   simpa[q0] using g (l+1) (AS hl)
  obtain ⟨hlt',e⟩:=ih (x/64) (y/64) hx' hy' d
  have hge_div:y/64<=x/64:=by
   by_contra n;have o:x/64 < y/64:=Nat.lt_of_not_le n
   have:∀ (k a b:ℕ),a < 64^k->b < 64^k->(∀ l < k,b9 b l<=b9 a l)->b<=a:=by
    intro k;induction k with
    | zero=>intro a b ha hb _;simp at ha hb;omega
    | succ k ihk =>
     intro a b ha hb h;have ha':a/64 < 64^k:=cl (by simpa[cn,co] using ha);have hb':b/64 < 64^k:=cl (by simpa[cn,co] using hb);have hhd:b % 64<=a % 64:=by simpa[q1] using h 0 (AD k)
     have htl:=ihk (a/64) (b/64) ha' hb' (fun l hl=>by simpa[q0] using h (l+1) (AS hl))
     omega
   exact absurd (this L (x/64) (y/64) hx' hy' d) (Nat.not_le_of_gt o)
  have i:(x - y)/64=x/64 - y/64:=by omega
  have f:(x - y) % 64=x % 64 - y % 64:=by omega
  refine ⟨lt_of_le_of_lt (Nat.sub_le x y) hx,fun l hl=>?_⟩
  cases l with
  | zero=>rw[q1,q1,q1,f]
  | succ l=>rw[q0,q0,q0,i];exact e l (dc hl)
def f9:ℕ->ℕ
 | 0=>0
 | L+1=>32+64*f9 L
def l4 (K:ℕ):W (ℕ×ℕ)->ℕ
 | []=>0
 | (_,lb)::rest=>(32+K - lb)+64*l4 K rest
lemma v6:∀ (L x:ℕ),x < 64^L ->
  (x&&&f9 L=f9 L<->∀ l < L,32<=b9 x l):=by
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
       rw[ar,d,AK,AK]
       by_cases hr:r < 6
       . simp only[hr,decide_true,ak];rw[<- ar,h]
       . simp[hr]
     . apply aw;intro r;have d:(64:ℕ)=2^6:=by decide
       rw[ar,d,AL,AL,<- ar,h]
   . rintro ⟨hlo,hhi⟩;apply aw;intro r
     by_cases hr:r < 6
     . have d:(64:ℕ)=2^6:=by decide
       have h1:=congrArg (fun n=>n.testBit r) hlo;rw[ar,d,AK,AK] at h1;simp only[hr,decide_true,ak] at h1;rw[ar];exact h1
     . have d:(64:ℕ)=2^6:=by decide
       have hr':r=(r - 6)+6:=by omega
       have h1:=congrArg (fun n=>n.testBit (r - 6)) hhi;rw[ar,d,AL,AL] at h1;rw[hr',ar];exact h1
  rw[e];unfold f9;have hm:(32+64*f9 L) % 64=32:=by omega
  have hd:(32+64*f9 L)/64=f9 L:=by omega
  rw[hm,hd,ih (x/64) hx'];have f:∀ v < 64,(v&&&32=32<->32<=v):=by decide
  rw[f (x % 64) (Nat.mod_lt x (by decide))];constructor
  . rintro ⟨h0,i⟩ l hl
    cases l with
    | zero=>rw[q1];exact h0
    | succ l=>rw[q0];exact i l (dc hl)
  . intro h;exact ⟨by simpa[q1] using h 0 (AD L),
     fun l hl=>by simpa[q0] using h (l+1) (AS hl)⟩
lemma R3 (K:ℕ) (d:W (ℕ×ℕ))
  (hK:K<=30) (h:∀ p ∈ d,1<=p.2/\p.2<=19+K) :
  l4 K d < 64^d.length /\
  ∀ l < d.length,b9 (l4 K d) l=32+K - (d.getD l (0,0)).2:=by
 induction d with
 | nil=>exact ⟨by simp[l4],fun l hl=>by simp at hl⟩
 | cons p e ih =>
  have hp:=h p (by simp);obtain ⟨hlt,f⟩:=ih (fun q hq=>h q (ch _ hq));have hval:32+K - p.2 < 64:=by omega
  unfold l4;refine ⟨?_,fun l hl=>?_⟩
  . simp only[bg,cn,co];omega
  . cases l with
    | zero=>rw[q1];simp only[AT];omega
    | succ l =>
     rw[q0];have g:((32+K - p.2)+64*l4 K e)/64=l4 K e:=by omega
     rw[g];simpa[AU] using f l (dc hl)
lemma v5 {x y L:ℕ} (hx:x < 64^L):x&&&y < 64^L :=
 lt_of_le_of_lt Nat.and_le_left hx
lemma Bb {u v:ℕ} (hu:u<=1) (hv:v<=1):(u|||v)<=1/\((u|||v)=1->u=1\/v=1):=by
 rcases (by omega:u=0\/u=1) with rfl | rfl<;>rcases (by omega:v=0\/v=1) with rfl | rfl<;>decide
lemma T4 {u v:ℕ} (hu:u<=1) (hv:v<=1):(u&&&v)<=1/\((u&&&v)=1->u=1/\v=1):=by
 rcases (by omega:u=0\/u=1) with rfl | rfl<;>rcases (by omega:v=0\/v=1) with rfl | rfl<;>decide
lemma aK {x y:ℕ} (hx:x<=1) (hy:y<=1) :
  (x=0/\y=0->(x&&&y)=0/\x+y=0) /\
  (x=1\/y=1->x+y=(x&&&y)+1):=by
 rcases (by omega:x=0\/x=1) with rfl | rfl<;>rcases (by omega:y=0\/y=1) with rfl | rfl<;>decide
lemma Zi {aa ab ba bb:ℕ} (h1:aa<=1) (h2:ab<=1) (h3:ba<=1) (h4:bb<=1) :
  ((aa|||ab)&&&(ba|||bb))<=((aa|||ba)|||(ab&&&bb)):=by
 rcases (by omega:aa=0\/aa=1) with rfl | rfl<;>rcases (by omega:ab=0\/ab=1) with rfl | rfl <;>
 rcases (by omega:ba=0\/ba=1) with rfl | rfl<;>rcases (by omega:bb=0\/bb=1) with rfl | rfl<;>decide
lemma Zu {aa ab ba bb:ℕ} (h1:aa<=1) (h2:ab<=1) (h3:ba<=1) (h4:bb<=1) :
  ((aa|||ab)&&&(ba|||bb))<=((aa&&&ba)|||(ab|||bb)):=by
 rcases (by omega:aa=0\/aa=1) with rfl | rfl<;>rcases (by omega:ab=0\/ab=1) with rfl | rfl <;>
 rcases (by omega:ba=0\/ba=1) with rfl | rfl<;>rcases (by omega:bb=0\/bb=1) with rfl | rfl<;>decide
lemma aL {u v x y:ℕ} (h1:u<=1) (h2:v<=1) (h3:x<=1) (h4:y<=1) :
  ((u|||x)|||(v&&&y))<=1:=by
 rcases (by omega:u=0\/u=1) with rfl | rfl<;>rcases (by omega:v=0\/v=1) with rfl | rfl <;>
 rcases (by omega:x=0\/x=1) with rfl | rfl<;>rcases (by omega:y=0\/y=1) with rfl | rfl<;>decide
lemma aR {u v x y:ℕ} (h1:u<=1) (h2:v<=1) (h3:x<=1) (h4:y<=1) :
  ((u&&&x)|||(v|||y))<=1:=by
 rcases (by omega:u=0\/u=1) with rfl | rfl<;>rcases (by omega:v=0\/v=1) with rfl | rfl <;>
 rcases (by omega:x=0\/x=1) with rfl | rfl<;>rcases (by omega:y=0\/y=1) with rfl | rfl<;>decide
lemma u6 {x y L:ℕ} (hx:x < 64^L) (hy:y < 64^L):x|||y < 64^L:=by
 have d:(64:ℕ)^L=2^(6*L):=by
  have:(64:ℕ)=2^6:=by decide
  rw[this,<- BP]
 rw[d] at hx hy ⊢;exact Nat.or_lt_two_pow hx hy
def o2:ℕ->ℕ
 | 0=>0
 | n+1=>1+64*o2 n
lemma Ad (L:ℕ):o2 L < 64^L:=by
 induction L with
 | zero=>decide
 | succ L ih =>
  unfold o2;rw[cn,co];omega
lemma J0 (L l:ℕ) (hl:l < L):b9 (o2 L) l=1:=by
 induction L generalizing l with
 | zero=>omega
 | succ L ih =>
  unfold o2
  cases l with
  | zero=>rw[q1];omega
  | succ l =>
   rw[q0];have d:(1+64*o2 L)/64=o2 L:=by omega
   rw[d];exact ih l (dc hl)
lemma Yc (L:ℕ):f9 L=32*o2 L:=by
 induction L with
 | zero=>rfl
 | succ L ih =>
  unfold f9 o2;rw[ih];omega
lemma Zm (L:ℕ):shiftRight (f9 L) 5=o2 L:=by
 change (f9 L)>>>5=o2 L;rw[BM,Yc];have d:(2:ℕ)^5=32:=by decide
 rw[d,Nat.mul_div_cancel_left _ (by decide)]
lemma K4 (x y l:ℕ):b9 (x^^^y) l=b9 x l^^^b9 y l:=by
 unfold b9;apply aw;intro r;simp only[ar,ay,AZ]
 cases x.testBit (6*l+r)<;>cases y.testBit (6*l+r)<;>cases (63:ℕ).testBit r<;>rfl
lemma Gn {x y L:ℕ} (hx:x < 64^L) (hy:y < 64^L):x^^^y < 64^L:=by
 have d:64^L=2^(6*L):=by
  have:(64:ℕ)=2^6:=by decide
  rw[this,<- BP]
 rw[d] at hx hy ⊢;exact Nat.xor_lt_two_pow hx hy
lemma Ga:∀ (L x y:ℕ),x < 64^L->y < 64^L ->
  (∀ l < L,b9 x l=b9 y l)->x=y:=by
 intro L;induction L with
 | zero =>
  intro x y hx hy _;simp at hx hy;omega
 | succ L ih =>
  intro x y hx hy d;have hx':x/64 < 64^L:=cl (by simpa[cn,co] using hx);have hy':y/64 < 64^L:=cl (by simpa[cn,co] using hy);have h0:x % 64=y % 64:=by simpa[q1] using d 0 (AD L)
  have hdiv:x/64=y/64:=ih (x/64) (y/64) hx' hy' (fun l hl=>by
   simpa[q0] using d (l+1) (AS hl))
  omega
lemma aS {aa ab ba bb:ℕ} (h1:aa<=1) (h2:ab<=1) (h3:ba<=1) (h4:bb<=1)
  (ha:¬(aa=1/\ab=1)) (hb:¬(ba=1/\bb=1)) :
  let d:=(aa&&&(1^^^(ba|||bb)))|||(ba&&&(1^^^(aa|||ab)))
  d<=1/\d+((aa|||ab)&&&(ba|||bb))=(aa|||ba)|||(ab&&&bb):=by
 rcases db.mp h1 with rfl | rfl <;>
 rcases db.mp h2 with rfl | rfl <;>
 rcases db.mp h3 with rfl | rfl <;>
 rcases db.mp h4 with rfl | rfl <;>
 first | exact False.elim (ha ⟨rfl,rfl⟩) | exact False.elim (hb ⟨rfl,rfl⟩) | decide
lemma bB {aa ab ba bb:ℕ} (h1:aa<=1) (h2:ab<=1) (h3:ba<=1) (h4:bb<=1)
  (ha:¬(aa=1/\ab=1)) (hb:¬(ba=1/\bb=1)) :
  let d:=(ab&&&(1^^^(ba|||bb)))|||(bb&&&(1^^^(aa|||ab)))
  d<=1/\d+((aa|||ab)&&&(ba|||bb))=(aa&&&ba)|||(ab|||bb):=by
 rcases db.mp h1 with rfl | rfl <;>
 rcases db.mp h2 with rfl | rfl <;>
 rcases db.mp h3 with rfl | rfl <;>
 rcases db.mp h4 with rfl | rfl <;>
 first | exact False.elim (ha ⟨rfl,rfl⟩) | exact False.elim (hb ⟨rfl,rfl⟩) | decide
lemma Ag (a b:ℕ):a<=a|||b:=by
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
lemma Ac (a b:ℕ):a&&&b<=a:=by
 have h:a=(a&&&b)|||a:=by
  apply aw;intro r;simp only[au,ar]
  cases a.testBit r<;>cases b.testBit r<;>rfl
 conv_rhs=>rw[h]
 exact Ag (a&&&b) a
lemma Gb (a b:ℕ):a&&&b<=b:=by
 rw[bo];exact Ac b a
end BitPacked
section MaskOps
def f0 (M a b:ℕ):ad ℕ:=({a&&&b,a|||b}:ad ℕ).filter (fun z=>z≠0/\z≠M)
def g4 (M a:ℕ):ad ℕ:=({M^^^a}:ad ℕ).filter (fun z=>z≠0/\z≠M)
def j8 (M:ℕ) (av:ad ℕ) (x:ℕ):Prop:=x=0\/x=M\/x ∈ av
lemma Gx (M a b:ℕ):f0 M a b=f0 M b a:=by
 simp[f0,bo,bl,BT]
lemma t7 (M a b:ℕ):(a&&&b)&&&M=(a&&&M)&&&(b&&&M):=by
 apply aw;intro r;simp only[ar]
 cases a.testBit r<;>cases b.testBit r<;>cases M.testBit r<;>rfl
lemma u9 (M a b:ℕ):(a|||b)&&&M=(a&&&M)|||(b&&&M):=by
 apply aw;intro r;simp only[ar,au]
 cases a.testBit r<;>cases b.testBit r<;>cases M.testBit r<;>rfl
lemma J8 {M M':ℕ} (d:M'&&&M=M') (a:ℕ):(M^^^a)&&&M'=M'^^^(a&&&M'):=by
 apply aw;intro r;have hm:=congrArg (fun n=>n.testBit r) d;simp only[ar,ay] at hm ⊢;revert hm;cases M'.testBit r<;>cases M.testBit r<;>cases a.testBit r<;>simp
lemma A6 {M x:ℕ} (h:x&&&M=x):x|||M=M:=by
 apply aw;intro r;have hm:=congrArg (fun n=>n.testBit r) h;simp only[ar,au] at hm ⊢;revert hm;cases x.testBit r<;>cases M.testBit r<;>simp
lemma Fw {M M':ℕ} (av:ad ℕ) {a b z:ℕ}
  (ha:j8 M' av (a&&&M')) (hb:j8 M' av (b&&&M'))
  (hz:z ∈ f0 M a b) :
  j8 M' av (z&&&M') \/
  (∃ a' ∈ av,∃ b' ∈ av,a'≠b'/\(z&&&M') ∈ f0 M' a' b'):=by
 simp only[f0,bi,bh,bj] at hz
 by_cases h0:z&&&M'=0
 . exact inl (inl h0)
 . by_cases h1:z&&&M'=M'
   . exact inl (inr (inl h1))
   . rcases hz.1 with rfl | rfl
     . rw[t7] at h0 h1 ⊢;rcases ha with ha0 | ha1 | e
       . simp[ha0] at h0
       . left;rw[ha1,bo,t7];simpa[cm] using hb
       . rcases hb with hb0 | hb1 | d
         . simp[hb0] at h0
         . left;rw[hb1,bn,cm];exact inr (inr e)
         . by_cases he:a&&&M'=b&&&M'
           . left;rw[he,cm];exact inr (inr d)
           . exact inr ⟨a&&&M',e,b&&&M',d,he,
              bi.mpr ⟨by simp,h0,h1⟩⟩
     . rw[u9] at h0 h1 ⊢;rcases ha with ha0 | ha1 | e
       . left;rw[ha0,BQ];exact hb
       . rw[ha1,bl,A6 (by rw[bn,cm])] at h1;exact absurd rfl h1
       . rcases hb with hb0 | hb1 | d
         . left;rw[hb0,cs];exact inr (inr e)
         . rw[hb1,A6 (by rw[bn,cm])] at h1;exact absurd rfl h1
         . by_cases he:a&&&M'=b&&&M'
           . left;rw[he,Nat.or_self];exact inr (inr d)
           . exact inr ⟨a&&&M',e,b&&&M',d,he,
              bi.mpr ⟨by simp,h0,h1⟩⟩
lemma Fx {M M':ℕ} (d:M'&&&M=M') (av:ad ℕ) {a z:ℕ}
  (ha:j8 M' av (a&&&M')) (hz:z ∈ g4 M a) :
  j8 M' av (z&&&M')\/(∃ a' ∈ av,(z&&&M') ∈ g4 M' a'):=by
 simp only[g4,bi,bj] at hz;rcases hz with ⟨rfl,_⟩;rw[J8 d];rcases ha with ha0 | ha1 | e
 . left;right;left;simp[ha0]
 . left;left;simp[ha1]
 . by_cases h0:M'^^^(a&&&M')=0
   . exact inl (inl h0)
   . by_cases h1:M'^^^(a&&&M')=M'
     . exact inl (inr (inl h1))
     . exact inr ⟨a&&&M',e,bi.mpr ⟨dd _,h0,h1⟩⟩
def g3 (M' w:ℕ):ac:=decide (w&&&M'=0\/w&&&M'=M')
lemma v7 (M' w:ℕ):g3 M' w=true<->(w&&&M'=0\/w&&&M'=M'):=by
 unfold g3;simp
lemma Fk {M M' f:ℕ} (z2:M'&&&M=M')
  (zd:f&&&M'≠0) (zc:f&&&M'≠M') :
  ∀ (zs:W ℕ) (nu:ℕ) (s:ad ℕ) (av:ad ℕ),
   j0 (f0 M) (g4 M) f nu zs s ->
   (∀ w ∈ s,j8 M' av (w&&&M')) ->
   ∃ m,m+(s.filter (fun w=>g3 M' w=true)).card<=zs.length /\
    k8 (f0 M') (g4 M') (f&&&M') m nu av:=by
 intro zs;induction zs with
 | nil =>
  intro nu s av z0 n;change s={f} at z0;subst z0
  have zf:g3 M' f=false:=by
   cases h:g3 M' f
   . rfl
   . rcases (v7 M' f).mp h with h0 | h1
     . exact absurd h0 zd
     . exact absurd h1 zc
  have zg:({f}:ad ℕ).filter (fun w=>g3 M' w=true)=∅:=by
   ext x;simp only[bi,bj,BJ,iff_false,not_and];rintro rfl;simp[zf]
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
    have g:(s.filter (fun w=>g3 M' w=true)).card <=
      (d.filter (fun w=>g3 M' w=true)).card +
      (if g3 M' a=true then 1 else 0)+(if g3 M' b=true then 1 else 0):=by
     rw[hs,CJ]
     have hu:=cf (({a,b}:ad ℕ).filter (fun w=>g3 M' w=true))
      (d.filter (fun w=>g3 M' w=true))
     have hpair:(({a,b}:ad ℕ).filter (fun w=>g3 M' w=true)).card <=
       (if g3 M' a=true then 1 else 0)+(if g3 M' b=true then 1 else 0):=by
      rw[AP,BU];split_ifs
      . exact le_trans (ct _ _) (by simp)
      . simp
      . simp
      . simp
     omega
    have hcard_s':((insert z d).filter (fun w=>g3 M' w=true)).card =
      (d.filter (fun w=>g3 M' w=true)).card+(if g3 M' z=true then 1 else 0):=by
     rw[AP];split_ifs with hf
     . rw[bv (fun hm=>za (bi.mp hm).1)]
     . simp
    have r:g3 M' a=true->g3 M' b=true->g3 M' z=true:=by
     intro j l;rw[v7] at j l ⊢;simp only[f0,bi,bh,bj] at hz;rcases hz.1 with rfl | rfl
     . rw[t7];rcases j with h1 | h1<;>rcases l with h2 | h2<;>simp[h1,h2]
     . rw[u9];rcases j with h1 | h1<;>rcases l with h2 | h2<;>simp[h1,h2]
    by_cases t:g3 M' a=true\/g3 M' b=true\/g3 M' z=true
    . have i:j8 M' av (z&&&M'):=by
       rcases t with j | l | y
       . rcases (v7 M' a).mp j with h0 | h1
         . simp only[f0,bi,bh,bj] at hz;rcases hz.1 with rfl | rfl
           . rw[t7,h0];left;simp
           . rw[u9,h0,BQ];exact p
         . simp only[f0,bi,bh,bj] at hz;rcases hz.1 with rfl | rfl
           . rw[t7,h1,bo,bn,cm];exact p
           . rw[u9,h1,bl,A6 (by rw[bn,cm])];right;left;rfl
       . rcases (v7 M' b).mp l with h0 | h1
         . simp only[f0,bi,bh,bj] at hz;rcases hz.1 with rfl | rfl
           . rw[t7,h0];left;simp
           . rw[u9,h0,cs];exact k
         . simp only[f0,bi,bh,bj] at hz;rcases hz.1 with rfl | rfl
           . rw[t7,h1,bn,cm];exact k
           . rw[u9,h1,A6 (by rw[bn,cm])];right;left;rfl
       . rcases (v7 M' z).mp y with h0 | h1
         . exact inl h0
         . exact inr (inl h1)
      have hinv':∀ w ∈ insert z d,j8 M' av (w&&&M'):=fun w hw =>
       (bh.mp hw).elim (fun he=>he ▸ i) (e w)
      obtain ⟨m',hm',hb'⟩:=ih nu (insert z d) av u hinv';refine ⟨m',?_,hb'⟩;simp only[bg]
      cases j:g3 M' a<;>cases l:g3 M' b
      . simp only[j,l,ae,↓reduceIte] at g hcard_s';omega
      . simp only[j,l,ae,↓reduceIte] at g hcard_s';omega
      . simp only[j,l,ae,↓reduceIte] at g hcard_s';omega
      . have y:=r j l;simp only[j,l,y,↓reduceIte] at g hcard_s';omega
    . push Not at t
      obtain ⟨j,l,y⟩:=t;have hfa':g3 M' a=false:=df.mpr j;have hfb':g3 M' b=false:=df.mpr l;have hfz':g3 M' z=false:=df.mpr y;simp only[hfa',hfb',hfz',ae,↓reduceIte,Nat.add_zero] at g hcard_s';rcases Fw av k p hz with i | ⟨a',ha',b',hb',hab',hz'⟩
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
    have o:g3 M' z=g3 M' a:=by
     rw[zb,Bool.eq_iff_iff,v7,v7,J8 z2];constructor
     . rintro (h0 | h1)
       . right;have:=congrArg (M'^^^·) h0;simpa[<- BR] using this
       . left;have:=congrArg (M'^^^·) h1;simpa[<- BR] using this
     . rintro (h0 | h1)
       . right;simp[h0]
       . left;simp[h1]
    have g:(s.filter (fun w=>g3 M' w=true)).card <=
      (d.filter (fun w=>g3 M' w=true)).card+(if g3 M' a=true then 1 else 0):=by
     rw[hs,CJ,BU]
     have hu:=cf (if g3 M' a=true then {a} else ∅)
      (d.filter (fun w=>g3 M' w=true))
     split_ifs at hu ⊢<;>simp only[cd,Finset.card_empty] at hu<;>omega
    have hcard_s':((insert z d).filter (fun w=>g3 M' w=true)).card =
      (d.filter (fun w=>g3 M' w=true)).card+(if g3 M' a=true then 1 else 0):=by
     rw[AP,o];split_ifs with hf
     . rw[bv (fun hm=>za (bi.mp hm).1)]
     . simp
    by_cases j:g3 M' a=true
    . have i:j8 M' av (z&&&M'):=by
       rcases (v7 M' z).mp (o ▸ j) with h0 | h1
       . exact inl h0
       . exact inr (inl h1)
      have hinv':∀ w ∈ insert z d,j8 M' av (w&&&M'):=fun w hw =>
       (bh.mp hw).elim (fun he=>he ▸ i) (e w)
      obtain ⟨m',hm',hb'⟩:=ih (nu - 1) (insert z d) av u hinv';exact ⟨m',by simp only[bg];omega,C6 hb' (by omega)⟩
    . rcases Fx z2 av k hz with i | ⟨a',ha',hz'⟩
      . have hinv':∀ w ∈ insert z d,j8 M' av (w&&&M'):=fun w hw =>
         (bh.mp hw).elim (fun he=>he ▸ i) (e w)
        obtain ⟨m',hm',hb'⟩:=ih (nu - 1) (insert z d) av u hinv';exact ⟨m',by simp only[bg];omega,C6 hb' (by omega)⟩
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
def x9:W ac->ℕ
 | []=>0
 | b::l=>b.toNat+2*x9 l
lemma Ar (l:W ac) (i:ℕ):(x9 l).testBit i=l.getD i false:=by
 induction l generalizing i with
 | nil=>simp[x9]
 | cons b l ih =>
  cases i with
  | zero=>simp only[x9,Nat.testBit_zero,AT];cases b<;>simp
  | succ i =>
   rw[Nat.testBit_add_one,AU,<- ih i];congr 1;simp only[x9];cases b
   . simp
   . simp;omega
lemma U1 (w p:ℕ):beq (land w (CG 2 p)) 0=!w.testBit p:=by
 change (w&&&2^p==0)=!w.testBit p;cases hb:w.testBit p
 . simp only[aj,beq_iff_eq];apply aw;intro k;rw[CA,Nat.testBit_two_pow];by_cases hk:p=k
   . subst hk;simp[hb]
   . simp[hk]
 . simp only[ai,beq_eq_false_iff_ne];intro h0;have:=congrArg (·.testBit p) h0;rw[CA,Nat.testBit_two_pow] at this;simp[hb] at this
def t5 (d:W (ℕ×ℕ)) (w:ℕ):ℕ:=AC (motive:=fun _=>ℕ) 0 (fun pq _ ih=>AA (motive:=fun _=>ℕ) (add 1 (BX 2 ih)) (BX 2 ih) (beq (land w (CG 2 pq.1)) 0)) d
def t4 (d:W (ℕ×ℕ)) (w:ℕ):ℕ:=AC (motive:=fun _=>ℕ) 0 (fun pq _ ih=>AA (motive:=fun _=>ℕ) (add 1 (BX 2 ih)) (BX 2 ih) (beq (land w (CG 2 pq.2)) 0)) d
lemma hZ (d:W (ℕ×ℕ)) (w:ℕ):t5 d w=x9 (d.map fun pq=>w.testBit pq.1):=by
 induction d with
 | nil=>rfl
 | cons pq tl ih =>
  change AA (motive:=fun _=>ℕ) (add 1 (BX 2 (t5 tl w))) (BX 2 (t5 tl w)) (beq (land w (CG 2 pq.1)) 0)=_;rw[U1,ih,bL,x9];cases w.testBit pq.1<;>simp
lemma hY (d:W (ℕ×ℕ)) (w:ℕ):t4 d w=x9 (d.map fun pq=>w.testBit pq.2):=by
 induction d with
 | nil=>rfl
 | cons pq tl ih =>
  change AA (motive:=fun _=>ℕ) (add 1 (BX 2 (t4 tl w))) (BX 2 (t4 tl w)) (beq (land w (CG 2 pq.2)) 0)=_;rw[U1,ih,bL,x9];cases w.testBit pq.2<;>simp
lemma Gl {α:Type} (l:W α) (f:α->ac) (r:ℕ) :
  (l.map f).getD r false=if h:r < l.length then f l[r] else false:=by
 simp only[cw,List.getElem?_map];by_cases h:r < l.length<;>simp[h]
lemma u8 (d:W (ℕ×ℕ)) (w r:ℕ) :
  (t5 d w).testBit r=if h:r < d.length then w.testBit d[r].1 else false:=by
 rw[hZ,Ar,Gl]
lemma u7 (d:W (ℕ×ℕ)) (w r:ℕ) :
  (t4 d w).testBit r=if h:r < d.length then w.testBit d[r].2 else false:=by
 rw[hY,Ar,Gl]
lemma dF (d:W (ℕ×ℕ)) (a b:ℕ):t5 d (a&&&b)=t5 d a&&&t5 d b:=by
 apply aw;intro r;rw[ar,u8,u8,u8];split_ifs<;>simp
lemma dX (d:W (ℕ×ℕ)) (a b:ℕ):t5 d (a|||b)=t5 d a|||t5 d b:=by
 apply aw;intro r;rw[au,u8,u8,u8];split_ifs<;>simp
lemma cP (d:W (ℕ×ℕ)) (a b:ℕ):t4 d (a&&&b)=t4 d a&&&t4 d b:=by
 apply aw;intro r;rw[ar,u7,u7,u7];split_ifs<;>simp
lemma dL (d:W (ℕ×ℕ)) (a b:ℕ):t4 d (a|||b)=t4 d a|||t4 d b:=by
 apply aw;intro r;rw[au,u7,u7,u7];split_ifs<;>simp
lemma dG {M:ℕ} {d:W (ℕ×ℕ)} (hM:∀ pq ∈ d,M.testBit pq.1=true) (a:ℕ) :
  t5 d (M^^^a)=(2^d.length - 1)^^^t5 d a:=by
 apply aw;intro r;rw[ay,ax,u8,u8]
 by_cases hr:r < d.length
 . simp[hr,hM _ (cc hr)]
 . simp[hr]
lemma cQ {M:ℕ} {d:W (ℕ×ℕ)} (hM:∀ pq ∈ d,M.testBit pq.2=true) (a:ℕ) :
  t4 d (M^^^a)=(2^d.length - 1)^^^t4 d a:=by
 apply aw;intro r;rw[ay,ax,u7,u7]
 by_cases hr:r < d.length
 . simp[hr,hM _ (cc hr)]
 . simp[hr]
def K6 (M d:ℕ) (cells:W ℕ):W (ℕ×ℕ):=(cells.filter fun b=>M.testBit b&&d.testBit b).flatMap fun p=>(cells.filter fun b=>M.testBit b&&!d.testBit b).map fun q=>(p,q)
def Av (pq:ℕ×ℕ):ac:=beq (pq.1/6) (pq.2/6)||beq (pq.1 % 6) (pq.2 % 6)
def v4 (M d:ℕ) (cells:W ℕ):W (ℕ×ℕ) :=
 let pos:=cells.filter fun b=>M.testBit b&&d.testBit b
 let neg:=cells.filter fun b=>M.testBit b&&!d.testBit b
 (pos.flatMap fun p=>(neg.filter fun q=>Av (p,q)).map fun q=>(p,q)) ++
 (pos.flatMap fun p=>(neg.filter fun q=>!Av (p,q)).map fun q=>(p,q))
lemma Ab (M d:ℕ) (cells:W ℕ) (pq:ℕ×ℕ) :
  pq ∈ v4 M d cells<->pq ∈ K6 M d cells:=by
 simp only[v4,K6,bp,BC,az,ca];constructor
 . rintro (⟨p,hp,q,⟨hq,_⟩,rfl⟩ | ⟨p,hp,q,⟨hq,_⟩,rfl⟩)
   . exact ⟨p,hp,q,hq,rfl⟩
   . exact ⟨p,hp,q,hq,rfl⟩
 . rintro ⟨p,hp,q,hq,rfl⟩
   cases ha:Av (p,q)
   . right;exact ⟨p,hp,q,⟨hq,by simp[ha]⟩,rfl⟩
   . left;exact ⟨p,hp,q,⟨hq,ha⟩,rfl⟩
lemma Am (M d:ℕ) (cells:W ℕ) :
  ∀ pq ∈ v4 M d cells,
   M.testBit pq.1=true/\d.testBit pq.1=true /\
   M.testBit pq.2=true/\d.testBit pq.2=false:=by
 intro pq e;rw[Ab] at e;simp only[K6,BC,az,ca,ah,cj] at e;rcases e with ⟨p,⟨_,i,g⟩,q,⟨_,h,f⟩,rfl⟩;exact ⟨i,g,h,f⟩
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
structure i3 where
 ls:ℕ
 pz:ℕ
 ws:W J
 deriving DecidableEq
inductive o4 where
 | nil:o4
 | cons:J->ℕ->o4->o4
inductive e8 where
 | nil:e8
 | cons:J->ℕ->ℕ->e8->e8
inductive d8 where
 | nil:d8
 | cons:J->ac->ℕ->d8->d8
section FastEval
def i2 (n:ℕ) (f:ℕ->ac):ac:=f n
def Q3 {α:Type} (n:ℕ) (f:ℕ->α):α:=f n
lemma f4 (n:ℕ) (f:ℕ->ac):i2 n f=f n:=rfl
lemma Bl {α:Type} (n:ℕ) (f:ℕ->α):Q3 n f=f n:=rfl
lemma f1 (x y:ac):AA y true x=(x||y):=by cases x<;>rfl
lemma B4 (x y:ac):(if x=true then true else y)=(x||y):=by cases x<;>rfl
lemma g1 {c t:ac} (h:AA false t c=true) :
 c=true/\t=true:=by cases c<;>simp_all
lemma g2 {c t:ac} (hc:c=true) (ht:t=true) :
 AA false t c=true:=by rw[hc];exact ht
def i5 (ls a b s:ℕ):ac:=AA (AA (AA (AA true false (ble s ls)) true (beq b ls)) true (beq a ls)) true (beq ls 0)
def B6 (ls a s:ℕ):ac:=AA (AA (AA true false (ble s ls)) true (beq a ls)) true (beq ls 0)
lemma dH (ls a b s:ℕ) (h:ls=0\/ls=a\/ls=b\/ls < s):i5 ls a b s=true:=by
 unfold i5;simp only[g5];rcases h with rfl | h | h | hlt
 . simp
 . subst h;simp[beq_eq]
 . subst h;simp[beq_eq]
 . have hble:ble s ls=false:=by
    cases hb:ble s ls
    . rfl
    . have:=ble_eq.mp hb;omega
   split_ifs<;>simp_all
lemma cE (ls a s:ℕ) (h:ls=0\/ls=a\/ls < s):B6 ls a s=true:=by
 unfold B6;simp only[g5];rcases h with rfl | h | hlt
 . simp
 . subst h;simp[beq_eq]
 . have hble:ble s ls=false:=by
    cases hb:ble s ls
    . rfl
    . have:=ble_eq.mp hb;omega
   split_ifs<;>simp_all
lemma p4 (ls a b s:ℕ):i5 ls a b s=true<->ls=0\/a=ls\/b=ls\/ls < s:=by
 unfold i5;simp only[g5]
 by_cases h0:beq ls 0=true
 . simp[beq_eq.mp h0]
 . simp only[h0,ae,↓reduceIte];have h0':ls≠0:=fun he=>h0 (beq_eq.mpr he)
   by_cases ha:beq a ls=true
   . simp[beq_eq.mp ha]
   . simp only[ha,ae,↓reduceIte];have ha':a≠ls:=fun he=>ha (beq_eq.mpr he)
     by_cases hb:beq b ls=true
     . simp[beq_eq.mp hb]
     . simp only[hb,ae,↓reduceIte];have hb':b≠ls:=fun he=>hb (beq_eq.mpr he)
       cases d:ble s ls
       . have e:ls < s:=by
          by_contra hge;have:ble s ls=true:=ble_eq.mpr (by omega);rw[this] at d;cases d
         simp[h0',ha',hb',e]
       . have hle:s<=ls:=ble_eq.mp d;simp[h0',ha',hb',show ¬ ls < s by omega]
def e9 (d:ac) (w:J):ℕ:=AA (motive:=fun _=>ℕ) w.s0 w.s1 d
def c9 (d:ac) (ws:W J):ℕ:=AC (motive:=fun _=>ℕ) 0 (fun w _ ih=>lor (e9 d w) ih) ws
lemma B1 (d:ac):c9 d []=0:=rfl
lemma o7 (d:ac) (w:J) (ws:W J):c9 d (w::ws)=(e9 d w)|||c9 d ws:=rfl
lemma A7 (d:ac) (l1 l2:W J):c9 d (l1++l2)=c9 d l1|||c9 d l2:=by
 induction l1 with
 | nil=>simp[B1]
 | cons x xs ih=>simp[o7,ih,bk]
lemma Aj (d:ac) (l:W J):c9 d l.reverse=c9 d l:=by
 induction l with
 | nil=>rfl
 | cons x xs ih=>rw[be,A7,ih,o7,o7,B1,cs,bl]
lemma m0 (d:ac) (ws:W J) (r:ℕ) :
  (c9 d ws).testBit r=ws.any (fun w=>(e9 d w).testBit r):=by
 induction ws with
 | nil=>simp[B1]
 | cons w ws ih=>simp[o7,ih]
def b3 (ws:W J):ℕ:=AC (motive:=fun _=>ℕ) 0 (fun w _ ih=>lor w.s0 ih) ws
def b5 (ws:W J):ℕ:=AC (motive:=fun _=>ℕ) 0 (fun w _ ih=>lor w.s1 ih) ws
def G1 (d:ac):W J->W ℕ
 | []=>[]
 | _::tl =>
  let e:=G1 d tl
  match tl,e with
  | [],_=>[0]
  | w2::_,g0::_=>lor (e9 d w2) g0::e
  | _,[]=>[0]
lemma bK (d:ac):∀ ws:W J,
  G1 d ws=match ws with | []=>[] | _::tl=>c9 d tl::G1 d tl:=by
 intro ws;induction ws with
 | nil=>rfl
 | cons _ tl ih =>
  cases tl with
  | nil=>rfl
  | cons w2 tl2 =>
   conv_lhs=>unfold G1
   simp only[ih];rfl
lemma m5 (ws:W J):b3 ws=c9 false ws:=by
 induction ws with
 | nil=>rfl
 | cons w ws ih=>change lor w.s0 (b3 ws)=lor w.s0 (c9 false ws);rw[ih]
lemma j7 (ws:W J):b5 ws=c9 true ws:=by
 induction ws with
 | nil=>rfl
 | cons w ws ih=>change lor w.s1 (b5 ws)=lor w.s1 (c9 true ws);rw[ih]
def t1:W J->o4
 | []=>.nil
 | w::tl=>.cons w (b3 tl) (t1 tl)
def f5:W J->e8
 | []=>.nil
 | w::tl=>.cons w (b5 tl) (b3 tl) (f5 tl)
def F8 (l:o4):W J:=o4.rec (motive:=fun _=>W J) [] (fun w _ _ ih=>w::ih) l
def l7 (l:e8):W J:=e8.rec (motive:=fun _=>W J) [] (fun w _ _ _ ih=>w::ih) l
lemma Aa (ws:W J):F8 (t1 ws)=ws:=by
 induction ws with
 | nil=>rfl
 | cons w tl ih=>change w::F8 (t1 tl)=w::tl;rw[ih]
lemma j3 (ws:W J):l7 (f5 ws)=ws:=by
 induction ws with
 | nil=>rfl
 | cons w tl ih=>change w::l7 (f5 tl)=w::tl;rw[ih]
def Bk (ws:W J) (k:ℕ->e8->ac):ac:=AC (motive:=fun _=>(ℕ->ℕ->e8->ac)->ac) (fun k=>k 0 0 .nil) (fun w _ ih k=>ih fun d e tl=>let g:=lor w.s0 d;let f:=lor w.s1 e;k g f (.cons w e d tl)) ws (fun d _ l2=>k d l2)
lemma T6 (ws:W J) (k:ℕ->e8->ac) :
  Bk ws k=k (b3 ws) (f5 ws):=by
 have go:∀ (l:W J) (k2:ℕ->ℕ->e8->ac),
   AC (motive:=fun _=>(ℕ->ℕ->e8->ac)->ac)
    (fun k=>k 0 0 .nil)
    (fun w _ ih k =>
     ih fun d e tl =>
      let g:=lor w.s0 d;
      let f:=lor w.s1 e;
       k g f (.cons w e d tl))
    l k2=k2 (b3 l) (b5 l) (f5 l):=by
  intro l;induction l with
  | nil=>intro _;rfl
  | cons w tl ih =>
   intro k2;rw[ih];rfl
 exact go ws (fun d _ l2=>k d l2)
def f6 (ck:J->ac):W J->d8
 | []=>.nil
 | w::tl=>.cons w (ck w) (b5 tl) (f6 ck tl)
def k9 (l:d8):W J:=d8.rec (motive:=fun _=>W J) [] (fun w _ _ _ ih=>w::ih) l
lemma m7 (ck:J->ac) (ws:W J):k9 (f6 ck ws)=ws:=by
 induction ws with
 | nil=>rfl
 | cons w tl ih=>change w::k9 (f6 ck tl)=w::tl;rw[ih]
def Bh (pz h:ℕ) (ws:W J) (k:ℕ->d8->ac):ac:=AC (motive:=fun _=>(ℕ->ℕ->d8->ac)->ac) (fun k=>k 0 0 .nil) (fun w _ ih k=>ih fun e d tl=>let g:=lor w.s0 e;let f:=lor w.s1 d;AA (k g f (.cons w false d tl)) (k g f (.cons w true d tl)) (beq (land (sub pz w.c) h) h)) ws (fun e _ i=>k e i)
lemma T1 (pz d:ℕ) (ws:W J) (k:ℕ->d8->ac) :
  Bh pz d ws k=k (b3 ws) (f6 (fun w=>beq (land (sub pz w.c) d) d) ws):=by
 have go:∀ (l:W J) (k2:ℕ->ℕ->d8->ac),
   AC (motive:=fun _=>(ℕ->ℕ->d8->ac)->ac)
    (fun k=>k 0 0 .nil)
    (fun w _ ih k =>
     ih fun f e tl =>
      let h:=lor w.s0 f;
      let g:=lor w.s1 e;
       AA
        (k h g (.cons w false e tl))
        (k h g (.cons w true e tl))
        (beq (land (sub pz w.c) d) d))
    l k2=k2 (b3 l) (b5 l) (f6 (fun w=>beq (land (sub pz w.c) d) d) l):=by
  intro l;induction l with
  | nil=>intro _;rfl
  | cons w tl ih =>
   intro k2;rw[ih];simp only[f6]
   cases beq (land (sub pz w.c) d) d<;>rfl
 exact go ws (fun f _ i=>k f i)
def Au (ws:W J) (k:ℕ->d8->ac):ac:=AC (motive:=fun _=>(ℕ->ℕ->d8->ac)->ac) (fun k=>k 0 0 .nil) (fun w _ ih k=>ih fun d e tl=>k (lor w.s0 d) (lor w.s1 e) (.cons w false e tl)) ws (fun d _ f=>k d f)
lemma Go (ws:W J) (k:ℕ->d8->ac) :
  Au ws k=k (b3 ws) (f6 (fun _=>false) ws):=by
 have go:∀ (l:W J) (k2:ℕ->ℕ->d8->ac),
   AC (motive:=fun _=>(ℕ->ℕ->d8->ac)->ac)
    (fun k=>k 0 0 .nil)
    (fun w _ ih k=>ih fun d e tl=>k (lor w.s0 d) (lor w.s1 e) (.cons w false e tl))
    l k2=k2 (b3 l) (b5 l) (f6 (fun _=>false) l):=by
  intro l;induction l with
  | nil=>intro _;rfl
  | cons w tl ih=>intro k2;rw[ih];rfl
 exact go ws (fun d _ f=>k d f)
def T9 (ws:W J) (k:ℕ->o4->ac):ac :=
 AC (motive:=fun _=>(ℕ->o4->ac)->ac)
  (fun k=>k 0 .nil)
  (fun w _ ih k=>ih fun d tl=>let ns:=lor w.s0 d;k ns (.cons w d tl))
  ws k
lemma T5 (ws:W J):∀ k,T9 ws k=k (b3 ws) (t1 ws):=by
 induction ws with
 | nil=>intro _;rfl
 | cons w tl ih=>intro k;change T9 tl _=_;rw[ih];rfl
def f7:W J->ℕ
 | []=>0
 | w::tl=>w.s1|||f7 tl
def e6:W J->ℕ
 | []=>0
 | w::tl=>(w.s1&&&f7 tl)|||e6 tl
lemma K3 (l1 l2:W J):f7 (l1++l2)=f7 l1|||f7 l2:=by
 induction l1 with
 | nil=>simp[f7]
 | cons w tl ih=>simp[f7,ih,bk]
lemma S7 (l1 l2:W J):e6 (l1++l2)=(f7 l1&&&f7 l2)|||e6 l1|||e6 l2:=by
 induction l1 with
 | nil=>simp[f7,e6]
 | cons w tl ih =>
  simp only[ci,e6,f7,K3,ih];apply aw;intro r;simp only[au,ar]
  cases w.s1.testBit r<;>cases (f7 tl).testBit r<;>cases (f7 l2).testBit r<;>cases (e6 tl).testBit r<;>cases (e6 l2).testBit r<;>rfl
lemma S3 (l:W J):f7 l.reverse=f7 l:=by
 induction l with
 | nil=>rfl
 | cons w tl ih=>rw[be,K3,ih];simp[f7,bl]
lemma Ao (l:W J):e6 l.reverse=e6 l:=by
 induction l with
 | nil=>rfl
 | cons w tl ih =>
  rw[be,S7,S3,ih];simp only[f7,e6,cs,CQ];rw[bo,bl]
lemma Ap (ws:W J) (r:ℕ) :
  (f7 ws).testBit r=ws.any (fun w=>w.s1.testBit r):=by
 induction ws with
 | nil=>simp[f7]
 | cons w tl ih=>simp[f7,ih]
lemma J1 (ws:W J) (r:ℕ) :
  (e6 ws).testBit r=false ->
   ∀ w1 ∈ ws,∀ w2 ∈ ws,w1.s1.testBit r=true->w2.s1.testBit r=true->w1=w2:=by
 induction ws with
 | nil=>intro _ _ h;cases h
 | cons w tl ih =>
  intro h w1 e w2 d h1 h2;simp only[e6,au,ar,CE,Bool.and_eq_false_iff] at h;rcases aN.mp e with rfl | hw1'<;>rcases aN.mp d with rfl | hw2'
  . rfl
  . exfalso
    have hs:(f7 tl).testBit r=true:=by
     rw[Ap,bz];exact ⟨w2,hw2',h2⟩
    rcases h.1 with ha | hb
    . rw[h1] at ha;cases ha
    . rw[hs] at hb;cases hb
  . exfalso
    have hs:(f7 tl).testBit r=true:=by
     rw[Ap,bz];exact ⟨w1,hw1',h1⟩
    rcases h.1 with ha | hb
    . rw[h2] at ha;cases ha
    . rw[hs] at hb;cases hb
  . exact ih h.2 w1 hw1' w2 hw2' h1 h2
def v0 (ws:W J) (s d:ℕ) (k:ℕ->ℕ->ac):ac:=AC (motive:=fun _=>ℕ->ℕ->ac) (fun s d=>k s d) (fun w _ ih s d=>ih (lor s w.s1) (lor d (land s w.s1))) ws s d
lemma v9 (ws:W J):∀ s d k,
  v0 ws s d k=k (s|||f7 ws) (d|||(s&&&f7 ws)|||e6 ws):=by
 induction ws with
 | nil=>intro s d k;simp[v0,f7,e6]
 | cons w tl ih =>
  intro s d k;change v0 tl (lor s w.s1) (lor d (land s w.s1)) k=_;rw[ih];congr 1
  . simp only[f7,i8,bk]
  . simp only[f7,e6,i8,i4];apply aw;intro r;simp only[au,ar]
    cases s.testBit r<;>cases w.s1.testBit r<;>cases d.testBit r<;>cases (f7 tl).testBit r<;>cases (e6 tl).testBit r<;>rfl
def Gy (ws:e8) (s d:ℕ) (k:ℕ->ℕ->ac):ac:=e8.rec (motive:=fun _=>ℕ->ℕ->ac) (fun s d=>k s d) (fun w _ _ _ ih s d=>ih (lor s w.s1) (lor d (land s w.s1))) ws s d
lemma aU (ws:e8):∀ s d k,Gy ws s d k=v0 (l7 ws) s d k:=by
 induction ws with
 | nil=>intro _ _ _;rfl
 | cons w _ _ tl ih=>intro s d k;exact ih _ _ k
def m8 (d:ℕ) (w:J):ac:=beq (land d w.s0) 0||beq (land d w.a0) 0
def y4 (d:ℕ) (w:J):ℕ:=if beq (land d w.s0) 0 then (if beq (land d w.a0) 0 then w.s1 else w.a0) else w.s0
def o3 (d:ℕ):W J->ℕ
 | []=>0
 | w::tl=>y4 d w|||o3 d tl
lemma S0 (d:ℕ) (l1 l2:W J) :
  o3 d (l1++l2)=o3 d l1|||o3 d l2:=by
 induction l1 with
 | nil=>simp[o3]
 | cons w tl ih=>simp[o3,ih,bk]
lemma Z9 (d:ℕ) (l:W J):o3 d l.reverse=o3 d l:=by
 induction l with
 | nil=>rfl
 | cons w tl ih=>rw[be,S0,ih];simp[o3,bl]
lemma Zy (d:ℕ) (ws:W J) (r:ℕ) :
  (o3 d ws).testBit r=ws.any (fun w=>(y4 d w).testBit r):=by
 induction ws with
 | nil=>simp[o3]
 | cons w tl ih=>simp[o3,ih]
def o8 (d:ℕ) (ws:W J) (e:ℕ) (k:ℕ->ac):ac:=AC (motive:=fun _=>ℕ->ac) k (fun w _ ih e=>AA (AA false (ih (lor e w.s0)) (beq (land d w.a0) 0)) (AA (ih (lor e w.a0)) (ih (lor e w.s1)) (beq (land d w.a0) 0)) (beq (land d w.s0) 0)) ws e
lemma S6 (d:ℕ) (ws:W J):∀ e k,
  o8 d ws e k=(ws.all (m8 d)&&k (e|||o3 d ws)):=by
 induction ws with
 | nil=>intro e k;simp[o8,o3]
 | cons w tl ih =>
  intro e k
  change AA (motive:=fun _=>ac)
   (AA false (o8 d tl (lor e w.s0) k) (beq (land d w.a0) 0))
   (AA (o8 d tl (lor e w.a0) k) (o8 d tl (lor e w.s1) k) (beq (land d w.a0) 0))
   (beq (land d w.s0) 0)=_
  simp only[g5,ih,all_cons,m8,y4,o3,i8,bk]
  cases beq (land d w.s0) 0<;>cases beq (land d w.a0) 0<;>simp
def K9 (d:ℕ) (ws:e8) (e:ℕ) (k:ℕ->ac):ac:=e8.rec (motive:=fun _=>ℕ->ac) k (fun w _ _ _ ih e=>AA (AA false (ih (lor e w.s0)) (beq (land d w.a0) 0)) (AA (ih (lor e w.a0)) (ih (lor e w.s1)) (beq (land d w.a0) 0)) (beq (land d w.s0) 0)) ws e
lemma aT (d:ℕ) (ws:e8):∀ e k,K9 d ws e k=o8 d (l7 ws) e k:=by
 induction ws with
 | nil=>intro _ _;rfl
 | cons w _ _ tl ih =>
  intro e k
  change AA (motive:=fun _=>ac)
   (AA false (K9 d tl (lor e w.s0) k) (beq (land d w.a0) 0))
   (AA (K9 d tl (lor e w.a0) k) (K9 d tl (lor e w.s1) k) (beq (land d w.a0) 0))
   (beq (land d w.s0) 0)=_
  simp only[ih];rfl
def l5 (f:ℕ) (ws:W J):ac:=v0 ws 0 0 fun _ d=>let e:=xor f d;o8 e ws 0 fun g=>beq g f
lemma K2 (d:ℕ) (ws:W J) :
  l5 d ws=(ws.all (m8 (d^^^e6 ws))&&beq (o3 (d^^^e6 ws) ws) d):=by
 unfold l5;rw[v9,S6];simp
def Ae (k h g f:ℕ) (i j:W J) (e:e8):ac :=
 v0 i g 0 fun s1 d1 =>
 v0 j s1 d1 fun g0 d2 =>
 Gy e g0 d2 fun _ d3 =>
  let d:=xor k d3;
   let go (l:ℕ):ac :=
    o8 d i l fun c1 =>
    o8 d j c1 fun c2 =>
    K9 d e c2 fun c3=>beq c3 k
   AA
    (AA false (go h) (beq (land d f) 0))
    (AA (go f) (go g) (beq (land d f) 0))
    (beq (land d h) 0)
def B7 (e d f g ks0 ka0:ℕ):ac:=let o0:=lor d f;AA (AA (let o1:=lor d g;AA (beq (lor o1 ka0) e) true (beq (lor o1 ks0) e)) true (beq (lor o0 ka0) e)) true (beq (lor o0 ks0) e)
def e7 (e f d:W J):W J:=e.reverse++(f.reverse++d)
lemma R2 (g:ℕ) (nw:J) (e f:W J) (d:e8) :
  Ae g nw.s0 nw.s1 nw.a0 e f d =
   l5 g (nw::e7 e f (l7 d)):=by
 unfold Ae;rw[v9,v9,aU,v9,K2]
 have i :
   ((((0|||(nw.s1&&&f7 e)|||e6 e) |||
    ((nw.s1|||f7 e)&&&f7 f)|||e6 f) |||
    (((nw.s1|||f7 e)|||f7 f)&&&f7 (l7 d))|||e6 (l7 d))) =
   e6 (nw::e7 e f (l7 d)):=by
  simp only[e7,e6,S7,K3,Ao,S3];apply aw;intro r;simp only[au,ar,cp]
  cases nw.s1.testBit r<;>cases (f7 e).testBit r<;>cases (e6 e).testBit r <;>
  cases (f7 f).testBit r<;>cases (e6 f).testBit r <;>
  cases (f7 (l7 d)).testBit r<;>cases (e6 (l7 d)).testBit r<;>rfl
 rw[show xor g _=g^^^e6 (nw::e7 e f (l7 d)) from congrArg (g^^^·) i]
 set h:=g^^^e6 (nw::e7 e f (l7 d))
 simp only[g5,aT,S6,e7,all_cons,all_append,all_reverse,
  m8,y4,o3,S0,Z9,bk,BA]
 cases beq (land h nw.s0) 0<;>cases beq (land h nw.a0) 0 <;>
 simp
def As (ws:d8) (s d:ℕ) (k:ℕ->ℕ->ac):ac:=d8.rec (motive:=fun _=>ℕ->ℕ->ac) (fun s d=>k s d) (fun w _ _ _ ih s d=>ih (lor s w.s1) (lor d (land s w.s1))) ws s d
lemma Gk (ws:d8):∀ s d k,As ws s d k=v0 (k9 ws) s d k:=by
 induction ws with
 | nil=>intro _ _ _;rfl
 | cons w _ _ tl ih=>intro s d k;exact ih _ _ k
def B0 (d:ℕ) (ws:d8) (e:ℕ) (k:ℕ->ac):ac:=d8.rec (motive:=fun _=>ℕ->ac) k (fun w _ _ _ ih e=>AA (AA false (ih (lor e w.s0)) (beq (land d w.a0) 0)) (AA (ih (lor e w.a0)) (ih (lor e w.s1)) (beq (land d w.a0) 0)) (beq (land d w.s0) 0)) ws e
lemma Gj (d:ℕ) (ws:d8):∀ e k,B0 d ws e k=o8 d (k9 ws) e k:=by
 induction ws with
 | nil=>intro _ _;rfl
 | cons w _ _ tl ih =>
  intro e k
  change AA (motive:=fun _=>ac)
   (AA false (B0 d tl (lor e w.s0) k) (beq (land d w.a0) 0))
   (AA (B0 d tl (lor e w.a0) k) (B0 d tl (lor e w.s1) k) (beq (land d w.a0) 0))
   (beq (land d w.s0) 0)=_
  simp only[ih];rfl
def Q8 (j m k l:ℕ) (e:J) (h i:W J) (f:d8):ac :=
 v0 h (lor k e.s1) (land k e.s1) fun s1 d1 =>
 v0 i s1 d1 fun g0 d2 =>
 As f g0 d2 fun _ d3 =>
 let d:=xor j d3;
  let go (g:ℕ):ac :=
   AA
    (AA false
     (o8 d h (lor g e.s0) fun c1 =>
      o8 d i c1 fun c2 =>
      B0 d f c2 fun c3=>beq c3 j)
     (beq (land d e.a0) 0))
    (AA
     (o8 d h (lor g e.a0) fun c1 =>
      o8 d i c1 fun c2 =>
      B0 d f c2 fun c3=>beq c3 j)
     (o8 d h (lor g e.s1) fun c1 =>
      o8 d i c1 fun c2 =>
      B0 d f c2 fun c3=>beq c3 j)
     (beq (land d e.a0) 0))
    (beq (land d e.s0) 0)
  AA
   (AA false (go m) (beq (land d l) 0))
   (AA (go l) (go k) (beq (land d l) 0))
   (beq (land d m) 0)
lemma A4 (i:ℕ) (nw d:J) (f g:W J) (e:d8) :
  Q8 i nw.s0 nw.s1 nw.a0 d f g e =
   l5 i (nw::d::e7 f g (k9 e)):=by
 unfold Q8;rw[v9,v9,Gk,v9,K2]
 have j :
   ((((land nw.s1 d.s1|||(lor nw.s1 d.s1&&&f7 f)|||e6 f) |||
    ((lor nw.s1 d.s1|||f7 f)&&&f7 g)|||e6 g) |||
    (((lor nw.s1 d.s1|||f7 f)|||f7 g)&&&f7 (k9 e))|||e6 (k9 e))) =
   e6 (nw::d::e7 f g (k9 e)):=by
  simp only[e7,e6,f7,S7,K3,Ao,S3,i4,i8];apply aw;intro r;simp only[au,ar]
  cases nw.s1.testBit r<;>cases d.s1.testBit r<;>cases (f7 f).testBit r <;>
  cases (e6 f).testBit r<;>cases (f7 g).testBit r<;>cases (e6 g).testBit r <;>
  cases (f7 (k9 e)).testBit r<;>cases (e6 (k9 e)).testBit r<;>rfl
 rw[show xor i _=i^^^e6 (nw::d::e7 f g (k9 e)) from congrArg (i^^^·) j]
 set h:=i^^^e6 (nw::d::e7 f g (k9 e))
 simp only[g5,Gj,S6,e7,all_cons,all_append,all_reverse,
  m8,y4,o3,S0,Z9,i8,bk,BA]
 cases beq (land h nw.s0) 0<;>cases beq (land h nw.a0) 0 <;>
 cases beq (land h d.s0) 0<;>cases beq (land h d.a0) 0 <;>
 simp
def Q7 (k h g f:ℕ) (i j:W J) (e:d8):ac :=
 v0 i g 0 fun s1 d1 =>
 v0 j s1 d1 fun g0 d2 =>
 As e g0 d2 fun _ d3 =>
 let d:=xor k d3;
  let go (l:ℕ):ac :=
   o8 d i l fun c1 =>
   o8 d j c1 fun c2 =>
   B0 d e c2 fun c3=>beq c3 k
  AA
   (AA false (go h) (beq (land d f) 0))
   (AA (go f) (go g) (beq (land d f) 0))
   (beq (land d h) 0)
lemma Q4 (g:ℕ) (nw:J) (e f:W J) (d:d8) :
  Q7 g nw.s0 nw.s1 nw.a0 e f d =
   l5 g (nw::e7 e f (k9 d)):=by
 unfold Q7;rw[v9,v9,Gk,v9,K2]
 have i :
   ((((0|||(nw.s1&&&f7 e)|||e6 e) |||
    ((nw.s1|||f7 e)&&&f7 f)|||e6 f) |||
    (((nw.s1|||f7 e)|||f7 f)&&&f7 (k9 d))|||e6 (k9 d))) =
   e6 (nw::e7 e f (k9 d)):=by
  simp only[e7,e6,S7,K3,Ao,S3];apply aw;intro r;simp only[au,ar,cp]
  cases nw.s1.testBit r<;>cases (f7 e).testBit r<;>cases (e6 e).testBit r <;>
  cases (f7 f).testBit r<;>cases (e6 f).testBit r <;>
  cases (f7 (k9 d)).testBit r<;>cases (e6 (k9 d)).testBit r<;>rfl
 rw[show xor g _=g^^^e6 (nw::e7 e f (k9 d)) from congrArg (g^^^·) i]
 set h:=g^^^e6 (nw::e7 e f (k9 d))
 simp only[g5,Gj,S6,e7,all_cons,all_append,all_reverse,
  m8,y4,o3,S0,Z9,bk,BA]
 cases beq (land h nw.s0) 0<;>cases beq (land h nw.a0) 0<;>simp
def Bc (d:ℕ) (ws:W J)
  (k0:ac) (k1:ℕ->ac) (k2:ℕ->ℕ->ac) (k3:ac):ac :=
 AC (motive:=fun _=>ℕ->ℕ->ac)
  (fun v1 v2 =>
   AA (AA (k2 (CF v1) (CF v2)) (k1 (CF v1)) (beq v2 0)) k0 (beq v1 0))
  (fun w _ ih v1 v2 =>
   AA
    (AA
     (AA
      (AA k3 (ih v1 (succ w.tt)) (beq v2 0))
      (ih (succ w.tt) 0) (beq v1 0))
     (ih v1 v2) (beq (land d w.a0) 0))
    (ih v1 v2) (beq (land d w.s0) 0))
  ws 0 0
lemma Gp (d:ℕ) (ws:W J) (k0:ac) (k1:ℕ->ac) (k2:ℕ->ℕ->ac) (k3:ac) :
  Bc d ws k0 k1 k2 k3 =
   match ws.filter (fun w=>!m8 d w) with
   | []=>k0
   | [u1]=>k1 u1.tt
   | [u1,u2]=>k2 u1.tt u2.tt
   | _::_::_::_=>k3:=by
 have go:∀ (l:W J) (f:W J) (v1 v2:ℕ),
   (f=[]/\v1=0/\v2=0 \/
    (∃ u1,f=[u1]/\v1=succ u1.tt/\v2=0) \/
    (∃ u1 u2,f=[u1,u2]/\v1=succ u1.tt/\v2=succ u2.tt)) ->
   AC (motive:=fun _=>ℕ->ℕ->ac)
    (fun v1 v2=>AA (AA (k2 (CF v1) (CF v2)) (k1 (CF v1)) (beq v2 0)) k0 (beq v1 0))
    (fun w _ ih v1 v2=>AA (AA (AA (AA k3 (ih v1 (succ w.tt)) (beq v2 0)) (ih (succ w.tt) 0) (beq v1 0)) (ih v1 v2) (beq (land d w.a0) 0)) (ih v1 v2) (beq (land d w.s0) 0))
    l v1 v2 =
   match f++l.filter (fun w=>!m8 d w) with
   | []=>k0
   | [u1]=>k1 u1.tt
   | [u1,u2]=>k2 u1.tt u2.tt
   | _::_::_::_=>k3:=by
  intro l;induction l with
  | nil =>
   intro f v1 v2 e;rcases e with ⟨rfl,rfl,rfl⟩ | ⟨u1,rfl,rfl,rfl⟩ | ⟨u1,u2,rfl,rfl,rfl⟩<;>rfl
  | cons w tl ih =>
   intro f v1 v2 e;dsimp only;rw[BD];have g:(!m8 d w)=!((beq (land d w.s0) 0)||(beq (land d w.a0) 0)):=rfl;rw[g]
   cases hs:beq (land d w.s0) 0
   . cases ha:beq (land d w.a0) 0
     . simp only[ao,aj,↓reduceIte];rcases e with ⟨rfl,rfl,rfl⟩ | ⟨u1,rfl,rfl,rfl⟩ | ⟨u1,u2,rfl,rfl,rfl⟩
       . exact ih [w] (succ w.tt) 0 (inr (inl ⟨w,rfl,rfl,rfl⟩))
       . have:=ih [u1,w] (succ u1.tt) (succ w.tt) (inr (inr ⟨u1,w,rfl,rfl,rfl⟩));simpa only[ci,cq,Nat.beq,g5,↓reduceIte] using this
       . simp only[ci,Nat.beq,g5];rfl
     . simp only[ao,ai,ae,↓reduceIte];exact ih f v1 v2 e
   . simp only[an,ai,ae,↓reduceIte];exact ih f v1 v2 e
 unfold Bc;exact go ws [] 0 0 (inl ⟨rfl,rfl,rfl⟩)
def D1 (z:ℕ) (ws:W J):ac:=AC (motive:=fun _=>ac) false (fun x _ ih=>AA ih true (beq z x.tt)) ws
lemma dY (z:ℕ) (ws:W J):D1 z ws=(ws.map J.tt).contains z:=by
 induction ws with
 | nil=>rfl
 | cons x xs ih =>
  change AA (motive:=fun _=>ac) (D1 z xs) true (beq z x.tt)=_;rw[g5,ih,bL,List.contains_cons];have hq:beq z x.tt=(z==x.tt):=rfl;rw[hq];cases z==x.tt<;>simp
def v3 (d z:ℕ) (ws:W J):ac:=AA (AA (AA true false (D1 z ws)) false (beq z d)) false (beq z 0)
def n7 (z:ℕ) (ws:W J):ac:=AA (AA true false (D1 z ws)) false (beq z 0)
def n8 (d z:ℕ) (ws:W J):ac:=AA (AA true false (D1 z ws)) false (beq z d)
lemma Gm {d z:ℕ} {ws:W J} (h0:z≠0) (h1:z≠d) (hm:z ∉ ws.map J.tt) :
  v3 d z ws=true:=by
 unfold v3;simp only[g5,dY]
 have b0:beq z 0=false:=by
  cases h:beq z 0
  . rfl
  . exact absurd (beq_eq.mp h) h0
 have b1:beq z d=false:=by
  cases h:beq z d
  . rfl
  . exact absurd (beq_eq.mp h) h1
 have bm:(ws.map J.tt).contains z=false:=by
  cases h:(ws.map J.tt).contains z
  . rfl
  . exact absurd (bu.mp h) hm
 simp only[b0,b1,bm,ae,↓reduceIte]
lemma Ym {d z:ℕ} {ws:W J} (h:v3 d z ws=true) :
  n7 z ws=true:=by
 unfold v3 at h;unfold n7;simp only[g5] at h ⊢
 cases h0:beq z 0<;>cases h1:beq z d<;>cases hm:D1 z ws<;>simp_all
lemma Yu {d z:ℕ} {ws:W J} (h:v3 d z ws=true) :
  n8 d z ws=true:=by
 unfold v3 at h;unfold n8;simp only[g5] at h ⊢
 cases h0:beq z 0<;>cases h1:beq z d<;>cases hm:D1 z ws<;>simp_all
def i7 (xs d:W J) (k:W J->ac):ac:=AC (motive:=fun _=>W J->ac) (fun d=>k d) (fun x _ ih d=>ih (x::d)) xs d
lemma k7 (xs:W J):∀ d k,i7 xs d k=k (xs.reverse++d):=by
 induction xs with
 | nil=>intro _ _;rfl
 | cons x xs ih=>intro d k;change i7 xs (x::d) k=_;rw[ih];simp
def w4 (d:ℕ) (ws:W J):ac:=AC (motive:=fun _=>ac) false (fun a t _=>AC (motive:=fun _=>ac) (beq a.tt d) (fun _ _ _=>false) t) ws
lemma Gv (d:ℕ) (ws:W J):w4 d ws=(ws.map J.tt==[d]):=by
 cases ws with
 | nil=>rfl
 | cons a t =>
  cases t with
  | nil=>simp[w4];rfl
  | cons _ _=>simp[w4]
def w5 (nb:ac) (d e:ℕ) (ws:W J):ac:=AC (motive:=fun _=>ac) false (fun a t _=>AC (motive:=fun _=>ac) (AA (AA false (beq a.tt e) nb) true (beq a.tt d)) (fun b t2 _=>AC (motive:=fun _=>ac) (AA (beq (lor a.tt b.tt) d) true (beq (land a.tt b.tt) d)) (fun _ _ _=>false) t2) t) ws
def z7 (nb:ac) (f d e:ℕ) (ws:W J):ac:=AC (motive:=fun _=>ac) false (fun a t _=>AC (motive:=fun _=>ac) (AA (AA false (beq a.tt e) nb) true (beq a.tt d)) (fun b t2 _=>AC (motive:=fun _=>ac) (let ab:=land a.tt b.tt;let aob:=lor a.tt b.tt;AA (AA (AA (AA (AA false (AA (AA (let na:=xor f a.tt;let nbw:=xor f b.tt;AA (AA (AA (beq (lor a.tt nbw) d) true (beq (land a.tt nbw) d)) true (beq (lor na b.tt) d)) true (beq (land na b.tt) d)) true (beq aob e)) true (beq ab e)) nb) true (beq aob d)) true (beq ab d)) true (beq b.tt d)) true (beq a.tt d)) (fun c t3 _=>AC (motive:=fun _=>ac) (let ab:=land a.tt b.tt;let aob:=lor a.tt b.tt;AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (beq (land (lor b.tt c.tt) a.tt) d) true (beq (lor (land b.tt c.tt) a.tt) d)) true (beq (land (lor a.tt c.tt) b.tt) d)) true (beq (lor (land a.tt c.tt) b.tt) d)) true (beq (land aob c.tt) d)) true (beq (lor ab c.tt) d)) true (beq (lor aob c.tt) d)) true (beq (land ab c.tt) d)) true (beq c.tt d)) true (beq b.tt d)) true (beq a.tt d)) (fun _ _ _=>false) t3) t2) t) ws
def h7 (ws:W J):ℕ:=AC (motive:=fun _=>ℕ) 0 (fun _ _ ih=>succ ih) ws
lemma x7 (ws:W J):h7 ws=ws.length:=by
 induction ws with
 | nil=>rfl
 | cons _ _ ih=>change h7 _+1=_+1;rw[ih]
def j1 (d tt g h f e i:ℕ) (a b:J) (k:J->ac):ac:=AB (motive:=fun _=>ac) false (fun tt _=>AB (motive:=fun _=>ac) false (fun g _=>AB (motive:=fun _=>ac) false (fun h _=>AB (motive:=fun _=>ac) false (fun f _=>AB (motive:=fun _=>ac) false (fun e _=>AB (motive:=fun _=>ac) false (fun i _=>AB (motive:=fun _=>ac) false (fun x _=>AB (motive:=fun _=>ac) false (fun y _=>AB (motive:=fun _=>ac) false (fun zc _=>AB (motive:=fun _=>ac) false (fun znc _=>k ⟨tt,g,h,f,e,i,x,y,zc,znc⟩) (add (xor d zc) 1)) (add (lor x y) 1)) (add (land a.b b.b) 1)) (add (lor a.a b.a) 1)) (add i 1)) (add e 1)) (add f 1)) (add h 1)) (add g 1)) (add tt 1)
def j2 (d tt g h f e i:ℕ) (a b:J) (k:J->ac):ac:=AB (motive:=fun _=>ac) false (fun tt _=>AB (motive:=fun _=>ac) false (fun g _=>AB (motive:=fun _=>ac) false (fun h _=>AB (motive:=fun _=>ac) false (fun f _=>AB (motive:=fun _=>ac) false (fun e _=>AB (motive:=fun _=>ac) false (fun i _=>AB (motive:=fun _=>ac) false (fun x _=>AB (motive:=fun _=>ac) false (fun y _=>AB (motive:=fun _=>ac) false (fun zc _=>AB (motive:=fun _=>ac) false (fun znc _=>k ⟨tt,g,h,f,e,i,x,y,zc,znc⟩) (add (xor d zc) 1)) (add (lor x y) 1)) (add (lor a.b b.b) 1)) (add (land a.a b.a) 1)) (add i 1)) (add e 1)) (add f 1)) (add h 1)) (add g 1)) (add tt 1)
def Bd (k i d ls pz:ℕ) (e:ac) (g:ℕ->ℕ->W J->ac) (ws:W J)
  (a:J) (l j:W J):ac :=
 let tt:=xor k a.tt;
 AA false
  (let f:=sub pz a.c;
   AA false
    (AA false
     (let baseZ0:=lor (lor (b3 l) (b3 j)) a.a0;
      AB (motive:=fun _=>ac) false (fun tt _ =>
      AB (motive:=fun _=>ac) false (fun m _ =>
      AB (motive:=fun _=>ac) false (fun n _ =>
       i7 l j fun r =>
        let nw:J:=⟨tt,m,n,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩
        AA (AA false
          (let h:=sub f a.c;
           AA false
            (AA false
             (AB (motive:=fun _=>ac) false (fun h _=>g tt h (nw::a::r)) (add h 1))
             (beq (lor baseZ0 a.s0) i))
            (beq (land h d) d))
          e) true
         (AA false
          (AB (motive:=fun _=>ac) false (fun f _=>g tt f (nw::r)) (add f 1))
          (beq baseZ0 i)))
       (add (xor i a.hi) 1)) (add (xor i a.lo) 1)) (add tt 1))
     (v3 k tt ws))
    (beq (land f d) d))
  (B6 ls a.tt tt)
def C9 (k j h e ls pz:ℕ) (d:ac) (g:ℕ->ℕ->W J->ac) (ws:W J):W J->W J->ac:=fun l f=>AC (motive:=fun _=>W J->ac) (fun _=>false) (fun a i ih f=>AA (ih (a::f)) true (AA false (Bd k j h ls pz d g ws a f i) (beq (lor e a.s1) j))) l f
def J6 (t e d pz:ℕ) (n:ℕ->ℕ->W J->ac) (ws:W J) (a b:J) (q k:ℕ) (p s:W J) (l:o4) (tt:ℕ):ac:=let i:=land a.lo b.lo;let j:=land a.hi b.hi;let g:=xor i j;let h:=land i g;AA false (let f:=sub pz (lor (land a.a b.nc) (land b.a a.nc));AA false (AA false (let o:=xor g h;j1 d tt i j h g o a b fun nw=>i7 s (F8 l) fun m=>i7 p m fun r=>AB (motive:=fun _=>ac) false (fun f _=>n nw.tt f (nw::r)) (add f 1)) (n7 tt ws)) (beq (land f e) e)) (beq (lor (lor q k) h) t)
def J9 (o u e d pz:ℕ) (n:ℕ->ℕ->W J->ac) (ws:W J) (a b:J) (s k:ℕ) (q t:W J) (l:o4) (tt:ℕ):ac:=let i:=lor a.lo b.lo;let j:=lor a.hi b.hi;let g:=xor i j;let h:=land i g;AA false (let f:=sub pz (lor (land a.b b.nc) (land b.b a.nc));AA false (AA false (let p:=xor g h;j2 d tt i j h g p a b fun nw=>i7 t (F8 l) fun m=>i7 q m fun r=>AB (motive:=fun _=>ac) false (fun f _=>n nw.tt f (nw::r)) (add f 1)) (n8 o tt ws)) (beq (land f e) e)) (beq (lor (lor s k) h) u)
def K0 (o n g d ls pz:ℕ) (j:ℕ->ℕ->W J->ac) (ws:W J)
  (p:o4) (f:W J) (e:ℕ):ac :=
 o4.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
  (fun a _ m ih f e =>
   AA (ih (a::f) (lor e a.s0)) true (o4.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
     (fun b h i ih2 l k =>
      AA (AA (ih2 (b::l) (lor k b.s0)) true (let tt:=lor a.tt b.tt;AA false (J9 o n g d pz j ws a b k h f l i tt) (i5 ls a.tt b.tt tt))) true (let tt:=land a.tt b.tt;AA false (J6 n g d pz j ws a b k h f l i tt) (i5 ls a.tt b.tt tt)))
     m [] e))
  p f e
def F6 (z1 w d e j sz _pz:ℕ) (h:ℕ->ℕ->W J->ac) (ws:W J)
  (u:ac) (a b:J) (z2 y:ℕ) (z z0:W J) (t:o4) (tt i o v:ℕ):ac :=
 let l:=xor o v;
 let n:=land o l;
 let f:=lor (lor z2 y) n;
  let s (k:J->W J->ac):ac :=
   AA false
    (let x:=xor l n;
     AA
      (j1 e tt o v n l x a b fun nw =>
       i7 z0 (F8 t) fun m=>i7 z m fun r=>k nw r)
      (j2 e tt o v n l x a b fun nw =>
       i7 z0 (F8 t) fun m=>i7 z m fun r=>k nw r)
      u)
    (AA (n7 tt ws) (n8 z1 tt ws) u)
  AA (AA (AA (AA false
    (let g:=sub (sub i a.c) b.c;
     AA false (s fun nw r=>AB (motive:=fun _=>ac) false (fun g _=>h nw.tt g (nw::a::b::r)) (add g 1)) (beq (land g d) d))
    (ble (succ sz) j)) true (AA false
    (let p:=sub i b.c;
     AA false (s fun nw r=>AB (motive:=fun _=>ac) false (fun p _=>h nw.tt p (nw::b::r)) (add p 1)) (beq (land p d) d))
    (beq (lor f b.s0) w))) true (AA false
    (let q:=sub i a.c;
     AA false (s fun nw r=>AB (motive:=fun _=>ac) false (fun q _=>h nw.tt q (nw::a::r)) (add q 1)) (beq (land q d) d))
    (beq (lor f a.s0) w))) true (AA false (s fun nw r=>AB (motive:=fun _=>ac) false (fun i _=>h nw.tt i (nw::r)) (add i 1)) (beq f w))
def S8 (m s d e f sz ls pz:ℕ) (l:ℕ->ℕ->W J->ac) (ws:W J) (t:o4) (i:W J) (g:ℕ):ac:=o4.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false) (fun a _ r ih i g=>AA (ih (a::i) (lor g a.s0)) true (o4.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false) (fun b j k ih2 q p=>AA (AA (ih2 (b::q) (lor p b.s0)) true (let tt:=lor a.tt b.tt;AA false (let h:=sub pz (lor (land a.b b.nc) (land b.b a.nc));AA false (let n:=lor a.lo b.lo;let o:=lor a.hi b.hi;F6 m s d e f sz pz l ws true a b p j i q k tt h n o) (beq (land h d) d)) (i5 ls a.tt b.tt tt))) true (let tt:=land a.tt b.tt;AA false (let h:=sub pz (lor (land a.a b.nc) (land b.a a.nc));AA false (let n:=land a.lo b.lo;let o:=land a.hi b.hi;F6 m s d e f sz pz l ws false a b p j i q k tt h n o) (beq (land h d) d)) (i5 ls a.tt b.tt tt))) r [] g)) t i g
def B2 (ls:ℕ)
  (n o:J->J->ℕ->ℕ->ℕ->ℕ->W J->W J->e8->ℕ->ac)
  (l2:e8):ac :=
 let q (a:J) (f:W J) (p:e8) (d e:ℕ):ac :=
  e8.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>false)
   (fun b g h i ih l j k =>
    AA (AA (ih (b::l) (lor j b.s1) (lor k b.s0)) true (o a b j g k h f l i (lor a.tt b.tt))) true (n a b j g k h f l i (land a.tt b.tt)))
   p [] d e
 let u (a:J) (f:W J) (p:e8) (d e:ℕ):ac :=
  e8.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>false)
   (fun b g h i ih l j k =>
    AA (ih (b::l) (lor j b.s1) (lor k b.s0)) true (AA
      (let tt:=lor a.tt b.tt;
       AA (o a b j g k h f l i tt) false (ble tt ls))
      (AA (o a b j g k h f l i (lor a.tt b.tt)) true (n a b j g k h f l i (land a.tt b.tt)))
      (beq b.tt ls)))
   p [] d e
 let v (a:J) (f:W J) (p:e8) (d e:ℕ):ac :=
  e8.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>false)
   (fun b g h i ih l j k =>
    AA (AA (ih (b::l) (lor j b.s1) (lor k b.s0)) true (o a b j g k h f l i (lor a.tt b.tt))) true (AA
      (AA
       (let tt:=land a.tt b.tt;
        AA (n a b j g k h f l i tt) false (ble tt ls))
       false (ble b.tt ls))
      (n a b j g k h f l i (land a.tt b.tt))
      (beq b.tt ls)))
   p [] d e
 let s (a:J) (f:W J) (p:e8) (d e:ℕ):ac :=
  e8.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>false)
   (fun b g h i ih l j k =>
    AA (ih (b::l) (lor j b.s1) (lor k b.s0)) true (let tt:=lor a.tt b.tt;
      AA (o a b j g k h f l i tt) false (ble tt ls)))
   p [] d e
 let t (a:J) (f:W J) (p:e8) (d e:ℕ):ac :=
  e8.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>false)
   (fun b g h i ih l j k =>
    AA (AA (ih (b::l) (lor j b.s1) (lor k b.s0)) true (o a b j g k h f l i (lor a.tt b.tt))) true (AA
      (let tt:=land a.tt b.tt;
       AA (n a b j g k h f l i tt) false (ble tt ls))
      false (ble b.tt ls)))
   p [] d e
 AA
  (e8.rec (motive:=fun _=>ac) false
   (fun a _ _ m _ =>
    AA
     (e8.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>false)
      (fun a _ _ m ih f d e =>
       AA (ih (a::f) (lor d a.s1) (lor e a.s0)) true (AA
         (AA
          (v a f m d e) (u a f m d e) (ble a.tt ls))
         (q a f m d e)
         (beq a.tt ls)))
      l2 [] 0 0)
     (AA (e8.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>false)
       (fun a2 _ _ r ih f d e =>
        AA (ih (a2::f) (lor d a2.s1) (lor e a2.s0)) true (AA
          (t a2 f r d e) (s a2 f r d e) (ble a2.tt ls)))
       m [a] a.s1 a.s0) true (q a [] m 0 0))
     (beq a.tt ls))
   l2)
  (e8.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>false)
   (fun a _ _ m ih f d e =>
    AA (ih (a::f) (lor d a.s1) (lor e a.s0)) true (q a f m d e))
   l2 [] 0 0)
  (beq ls 0)
def x4 (ls:ℕ)
  (k l:J->ac->J->ac->ℕ->ℕ->W J->W J->d8->ℕ->ac)
  (l1:d8):ac :=
 let n (a:J) (ka:ac) (e:W J) (m:d8) (d:ℕ):ac :=
  d8.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
   (fun b kb f g ih i h =>
    AA (AA (ih (b::i) (lor h b.s1)) true (l a ka b kb h f e i g (lor a.tt b.tt))) true (k a ka b kb h f e i g (land a.tt b.tt)))
   m [] d
 let r (a:J) (ka:ac) (e:W J) (m:d8) (d:ℕ):ac :=
  d8.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
   (fun b kb f g ih i h =>
    AA (ih (b::i) (lor h b.s1)) true (AA
      (let tt:=lor a.tt b.tt;
       AA (l a ka b kb h f e i g tt) false (ble tt ls))
      (AA (l a ka b kb h f e i g (lor a.tt b.tt)) true (k a ka b kb h f e i g (land a.tt b.tt)))
      (beq b.tt ls)))
   m [] d
 let s (a:J) (ka:ac) (e:W J) (m:d8) (d:ℕ):ac :=
  d8.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
   (fun b kb f g ih i h =>
    AA (AA (ih (b::i) (lor h b.s1)) true (l a ka b kb h f e i g (lor a.tt b.tt))) true (AA
      (AA
       (let tt:=land a.tt b.tt;
        AA (k a ka b kb h f e i g tt) false (ble tt ls))
       false (ble b.tt ls))
      (k a ka b kb h f e i g (land a.tt b.tt))
      (beq b.tt ls)))
   m [] d
 let p (a:J) (ka:ac) (e:W J) (m:d8) (d:ℕ):ac :=
  d8.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
   (fun b kb f g ih i h =>
    AA (ih (b::i) (lor h b.s1)) true (let tt:=lor a.tt b.tt;
      AA (l a ka b kb h f e i g tt) false (ble tt ls)))
   m [] d
 let q (a:J) (ka:ac) (e:W J) (m:d8) (d:ℕ):ac :=
  d8.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
   (fun b kb f g ih i h =>
    AA (AA (ih (b::i) (lor h b.s1)) true (l a ka b kb h f e i g (lor a.tt b.tt))) true (AA
      (let tt:=land a.tt b.tt;
       AA (k a ka b kb h f e i g tt) false (ble tt ls))
      false (ble b.tt ls)))
   m [] d
 AA
  (d8.rec (motive:=fun _=>ac) false
   (fun a ka _ j _ =>
    AA
     (d8.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
      (fun a ka _ j ih e d =>
       AA (ih (a::e) (lor d a.s1)) true (AA
         (AA
          (s a ka e j d) (r a ka e j d) (ble a.tt ls))
         (n a ka e j d)
         (beq a.tt ls)))
      l1 [] 0)
     (AA (d8.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
       (fun a2 ka2 _ o ih e d =>
        AA (ih (a2::e) (lor d a2.s1)) true (AA
          (q a2 ka2 e o d) (p a2 ka2 e o d) (ble a2.tt ls)))
       j [a] a.s1) true (n a ka [] j 0))
     (beq a.tt ls))
   l1)
  (d8.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
   (fun a ka _ j ih e d =>
    AA (ih (a::e) (lor d a.s1)) true (n a ka e j d))
   l1 [] 0)
  (beq ls 0)
def K5 (d:ℕ) (k:ℕ->ℕ->W J->ac) (ws:W J) (a b:J) (n o:W J) (j:d8) (tt g:ℕ):ac:=AA false (let f:=land a.lo b.lo;let i:=land a.hi b.hi;let e:=xor f i;let h:=land f e;let l:=xor e h;j1 d tt f i h e l a b fun nw=>i7 o (k9 j) fun m=>i7 n m fun r=>AB (motive:=fun _=>ac) false (fun g _=>k nw.tt g (nw::r)) (add g 1)) (n7 tt ws)
def K8 (l d:ℕ) (k:ℕ->ℕ->W J->ac) (ws:W J) (a b:J) (o p:W J) (j:d8) (tt g:ℕ):ac:=AA false (let f:=lor a.lo b.lo;let i:=lor a.hi b.hi;let e:=xor f i;let h:=land f e;let n:=xor e h;j2 d tt f i h e n a b fun nw=>i7 p (k9 j) fun m=>i7 o m fun r=>AB (motive:=fun _=>ac) false (fun g _=>k nw.tt g (nw::r)) (add g 1)) (n8 l tt ws)
def C7 (s f e:ℕ) (p:ℕ->ℕ->W J->ac) (ws:W J) (a b d:J) (j:ℕ) (o q:W J) (k:d8) (tt u n t g:ℕ):ac:=let i:=sub u d.c;AA false (let h:=land n g;let l:=xor g h;AA false (AA false (AA false (j1 e tt n t h g l a b fun nw=>i7 q (k9 k) fun m=>i7 o m fun r=>AB (motive:=fun _=>ac) false (fun i _=>p nw.tt i (nw::d::r)) (add i 1)) (n7 tt ws)) (Q8 s h g l d o q k)) (B7 s j h l d.s0 d.a0)) (beq (land i f) f)
def C8 (t s f e:ℕ) (p:ℕ->ℕ->W J->ac) (ws:W J) (a b d:J) (j:ℕ) (o q:W J) (k:d8) (tt v n u g:ℕ):ac:=let i:=sub v d.c;AA false (let h:=land n g;let l:=xor g h;AA false (AA false (AA false (j2 e tt n u h g l a b fun nw=>i7 q (k9 k) fun m=>i7 o m fun r=>AB (motive:=fun _=>ac) false (fun i _=>p nw.tt i (nw::d::r)) (add i 1)) (n8 t tt ws)) (Q8 s h g l d o q k)) (B7 s j h l d.s0 d.a0)) (beq (land i f) f)
def An (l f e:ℕ) (k:ℕ->ℕ->W J->ac) (ws:W J) (a b:J) (q s:W J) (j:d8) (tt p i n g:ℕ):ac:=let d:=sub (sub p a.c) b.c;AA false (let h:=land i g;AA false (AA false (let o:=xor g h;j1 e tt i n h g o a b fun nw=>i7 s (k9 j) fun m=>i7 q m fun r=>AB (motive:=fun _=>ac) false (fun d _=>k nw.tt d (nw::a::b::r)) (add d 1)) (n7 tt ws)) (beq (lor l h) l)) (beq (land d f) f)
def Aq (n l f e:ℕ) (k:ℕ->ℕ->W J->ac) (ws:W J) (a b:J) (s t:W J) (j:d8) (tt q i o g:ℕ):ac:=let d:=sub (sub q a.c) b.c;AA false (let h:=land i g;AA false (AA false (let p:=xor g h;j2 e tt i o h g p a b fun nw=>i7 t (k9 j) fun m=>i7 s m fun r=>AB (motive:=fun _=>ac) false (fun d _=>k nw.tt d (nw::a::b::r)) (add d 1)) (n8 n tt ws)) (beq (lor l h) l)) (beq (land d f) f)
def E7 (m e d pz:ℕ) (i:ℕ->ℕ->W J->ac) (ws:W J) (a b:J) (k f:ℕ) (j l:W J) (h:d8) (tt:ℕ):ac:=AA false (let g:=sub pz (lor (land a.a b.nc) (land b.a a.nc));AA false (K5 d i ws a b j l h tt g) (beq (land g e) e)) (beq (lor (lor k f) (xor (land a.lo b.lo) (land a.hi b.hi))) m)
def F0 (j n e d pz:ℕ) (i:ℕ->ℕ->W J->ac) (ws:W J) (a b:J) (l f:ℕ) (k m:W J) (h:d8) (tt:ℕ):ac:=AA false (let g:=sub pz (lor (land a.b b.nc) (land b.b a.nc));AA false (K8 j d i ws a b k m h tt g) (beq (land g e) e)) (beq (lor (lor l f) (xor (lor a.lo b.lo) (lor a.hi b.hi))) n)
def R7 (l e d pz:ℕ) (j:ℕ->ℕ->W J->ac) (ws:W J) (a b g:J) (s p:ℕ) (q r:W J) (i:d8) (tt:ℕ):ac:=let k:=sub pz (lor (land a.a b.nc) (land b.a a.nc));AA false (let n:=land a.lo b.lo;let o:=land a.hi b.hi;let m:=xor n o;let f:=lor s p;let h:=lor f m;AA (AA false (C7 l e d j ws a b g f q r i tt k n o m) (beq (lor h g.s1) l)) true (AA false (K5 d j ws a b q r i tt k) (beq h l))) (beq (land k e) e)
def R8 (k m e d pz:ℕ) (j:ℕ->ℕ->W J->ac) (ws:W J) (a b g:J) (t q:ℕ) (r s:W J) (i:d8) (tt:ℕ):ac:=let l:=sub pz (lor (land a.b b.nc) (land b.b a.nc));AA false (let o:=lor a.lo b.lo;let p:=lor a.hi b.hi;let n:=xor o p;let f:=lor t q;let h:=lor f n;AA (AA false (C8 k m e d j ws a b g f r s i tt l o p n) (beq (lor h g.s1) m)) true (AA false (K8 k d j ws a b r s i tt l) (beq h m))) (beq (land l e) e)
def p8 (j e d pz:ℕ) (k:ac) (i:ℕ->ℕ->W J->ac) (ws:W J) (a:J) (ka:ac) (b:J) (kb:ac) (s r:ℕ) (p q:W J) (h:d8) (tt:ℕ):ac:=let l:=sub pz (lor (land a.a b.nc) (land b.a a.nc));AA false (let n:=land a.lo b.lo;let o:=land a.hi b.hi;let m:=xor n o;let f:=lor s r;let g:=lor f m;AA (AA (AA (AA false (An j e d i ws a b p q h tt l n o m) k) true (AA false (AA false (C7 j e d i ws a b b f p q h tt l n o m) (beq (lor g b.s1) j)) kb)) true (AA false (AA false (C7 j e d i ws a b a f p q h tt l n o m) (beq (lor g a.s1) j)) ka)) true (AA false (K5 d i ws a b p q h tt l) (beq g j))) (beq (land l e) e)
def p9 (j k e d pz:ℕ) (l:ac) (i:ℕ->ℕ->W J->ac) (ws:W J) (a:J) (ka:ac) (b:J) (kb:ac) (t s:ℕ) (q r:W J) (h:d8) (tt:ℕ):ac:=let m:=sub pz (lor (land a.b b.nc) (land b.b a.nc));AA false (let o:=lor a.lo b.lo;let p:=lor a.hi b.hi;let n:=xor o p;let f:=lor t s;let g:=lor f n;AA (AA (AA (AA false (Aq j k e d i ws a b q r h tt m o p n) l) true (AA false (AA false (C8 j k e d i ws a b b f q r h tt m o p n) (beq (lor g b.s1) k)) kb)) true (AA false (AA false (C8 j k e d i ws a b a f q r h tt m o p n) (beq (lor g a.s1) k)) ka)) true (AA false (K8 j d i ws a b q r h tt m) (beq g k))) (beq (land m e) e)
def Bf (l e d pz:ℕ) (h:ℕ->ℕ->W J->ac) (ws:W J)
  (a:J) (ka:ac) (b:J) (kb:ac) (j f:ℕ) (i k:W J) (g:d8) (tt:ℕ):ac :=
 AA
  (AA (E7 l e d pz h ws a b j f i k g tt)
       (R7 l e d pz h ws a b b j f i k g tt) kb)
  (AA (R7 l e d pz h ws a b a j f i k g tt)
       (p8 l e d pz false h ws a true b true j f i k g tt) kb) ka
def Bj (i m e d pz:ℕ) (h:ℕ->ℕ->W J->ac) (ws:W J)
  (a:J) (ka:ac) (b:J) (kb:ac) (k f:ℕ) (j l:W J) (g:d8) (tt:ℕ):ac :=
 AA
  (AA (F0 i m e d pz h ws a b k f j l g tt)
       (R8 i m e d pz h ws a b b k f j l g tt) kb)
  (AA (R8 i m e d pz h ws a b a k f j l g tt)
       (p9 i m e d pz false h ws a true b true k f j l g tt) kb) ka
def Ah (v s o k ls pz:ℕ) (r:ℕ->ℕ->W J->ac) (ws:W J) (l1:d8):ac :=
 let dA:=E7 s o k pz r ws
 let dO:=F0 v s o k pz r ws
 let m (a:J) (e:W J) (l:d8) (d:ℕ):ac :=
  d8.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
   (fun b _ f g ih i h =>
    AA (AA (ih (b::i) (lor h b.s1)) true (dO a b h f e i g (lor a.tt b.tt))) true (dA a b h f e i g (land a.tt b.tt)))
   l [] d
 let t (a:J) (e:W J) (l:d8) (d:ℕ):ac :=
  d8.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
   (fun b _ f g ih i h =>
    AA (ih (b::i) (lor h b.s1)) true (AA
      (let tt:=lor a.tt b.tt;
       AA (dO a b h f e i g tt) false (ble tt ls))
      (AA (dO a b h f e i g (lor a.tt b.tt)) true (dA a b h f e i g (land a.tt b.tt)))
      (beq b.tt ls)))
   l [] d
 let u (a:J) (e:W J) (l:d8) (d:ℕ):ac :=
  d8.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
   (fun b _ f g ih i h =>
    AA (AA (ih (b::i) (lor h b.s1)) true (dO a b h f e i g (lor a.tt b.tt))) true (AA
      (AA
       (let tt:=land a.tt b.tt;
        AA (dA a b h f e i g tt) false (ble tt ls))
       false (ble b.tt ls))
      (dA a b h f e i g (land a.tt b.tt))
      (beq b.tt ls)))
   l [] d
 let p (a:J) (e:W J) (l:d8) (d:ℕ):ac :=
  d8.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
   (fun b _ f g ih i h =>
    AA (ih (b::i) (lor h b.s1)) true (let tt:=lor a.tt b.tt;
      AA (dO a b h f e i g tt) false (ble tt ls)))
   l [] d
 let q (a:J) (e:W J) (l:d8) (d:ℕ):ac :=
  d8.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
   (fun b _ f g ih i h =>
    AA (AA (ih (b::i) (lor h b.s1)) true (dO a b h f e i g (lor a.tt b.tt))) true (AA
      (let tt:=land a.tt b.tt;
       AA (dA a b h f e i g tt) false (ble tt ls))
      false (ble b.tt ls)))
   l [] d
 AA
  (d8.rec (motive:=fun _=>ac) false
   (fun a _ _ j _ =>
    AA
     (d8.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
      (fun a _ _ j ih e d =>
       AA (ih (a::e) (lor d a.s1)) true (AA
         (AA
          (u a e j d) (t a e j d) (ble a.tt ls))
         (m a e j d)
         (beq a.tt ls)))
      l1 [] 0)
     (AA (d8.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
       (fun a2 _ _ n ih e d =>
        AA (ih (a2::e) (lor d a2.s1)) true (AA
          (q a2 e n d) (p a2 e n d) (ble a2.tt ls)))
       j [a] a.s1) true (m a [] j 0))
     (beq a.tt ls))
   l1)
  (d8.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
   (fun a _ _ j ih e d =>
    AA (ih (a::e) (lor d a.s1)) true (m a e j d))
   l1 [] 0)
  (beq ls 0)
def G2 (n m h e o ls pz:ℕ) (l:ℕ->ℕ->W J->ac) (ws:W J) (l1d:d8):ac :=
 AA
  (let ck (w:J):=beq (land (sub pz w.c) h) h
   let drA:=E7 m h e pz l ws
   let drO:=F0 n m h e pz l ws
   let doA:=Bf m h e pz l ws
   let doO:=Bj n m h e pz l ws
   v0 ws 0 0 fun _ d =>
   Bc (xor m d) ws
    (Bh pz h ws fun _ p=>x4 ls doA doO p)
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
    (Ah n m h e ls pz l ws l1d))
  (Bh pz h ws fun _ p =>
   x4 ls (p8 m h e pz true l ws) (p9 n m h e pz true l ws) p)
  (beq o m)
def J3 (j g e pz:ℕ) (s:ℕ->ℕ->W J->ac) (ws:W J)
  (a b:J) (u p:ℕ) (q t:W J) (k:d8) (tt:ℕ):ac :=
 let l:=land a.lo b.lo
 let o:=land a.hi b.hi
 let f:=xor l o
 let d:=lor u p
 AA false
  (let i:=sub pz (lor (land a.a b.nc) (land b.a a.nc))
   AA false
    (let h:=land l f
    let n:=xor f h
    AA false
     (AA false
      (AA false
       (j1 e tt l o h f n a b fun nw =>
        i7 t (k9 k) fun m=>i7 q m fun r =>
         AB (motive:=fun _=>ac) false (fun i _=>s nw.tt i (nw::r)) (add i 1))
       (n7 tt ws))
      (Q7 j h f n q t k))
     (AA (beq (lor d n) j) true (beq (lor d h) j)))
    (beq (land i g) g))
  (beq (lor d f) j)
def J5 (u j g e pz:ℕ) (s:ℕ->ℕ->W J->ac) (ws:W J)
  (a b:J) (v p:ℕ) (q t:W J) (k:d8) (tt:ℕ):ac :=
 let l:=lor a.lo b.lo
 let o:=lor a.hi b.hi
 let f:=xor l o
 let d:=lor v p
 AA false
  (let i:=sub pz (lor (land a.b b.nc) (land b.b a.nc))
   AA false
    (let h:=land l f
    let n:=xor f h
    AA false
     (AA false
      (AA false
       (j2 e tt l o h f n a b fun nw =>
        i7 t (k9 k) fun m=>i7 q m fun r =>
         AB (motive:=fun _=>ac) false (fun i _=>s nw.tt i (nw::r)) (add i 1))
       (n8 u tt ws))
      (Q7 j h f n q t k))
     (AA (beq (lor d n) j) true (beq (lor d h) j)))
    (beq (land i g) g))
  (beq (lor d f) j)
def Ba (zc s d g ls pz:ℕ) (v:ℕ->ℕ->W J->ac) (ws:W J) (l2:e8):ac :=
 let bOneG (z0:ac) (a b:J) (t l u n:ℕ) (o p:W J) (f:e8) (tt e x z1:ℕ):ac :=
  let i:=xor x z1
  let j:=land x i
  let w:=lor (lor u n) j
  let z2 (q:ℕ) (k:J->W J->ac):ac :=
   AA false
    (AA
     (j1 g tt x z1 j i q a b fun nw=>i7 p (l7 f) fun m=>i7 o m fun r=>k nw r)
     (j2 g tt x z1 j i q a b fun nw=>i7 p (l7 f) fun m=>i7 o m fun r=>k nw r)
     z0)
    (AA (n7 tt ws) (n8 zc tt ws) z0)
  AA
   (AA
    (AA false
     (let y:=sub e b.c
      AA false (z2 (xor i j) fun nw r=>AB (motive:=fun _=>ac) false (fun y _=>v nw.tt y (nw::b::r)) (add y 1)) (beq (land y d) d))
     (beq (lor w b.s0) s))
    true
    (AA false
     (let z:=sub e a.c
      AA false (z2 (xor i j) fun nw r=>AB (motive:=fun _=>ac) false (fun z _=>v nw.tt z (nw::a::r)) (add z 1)) (beq (land z d) d))
     (beq (lor w a.s0) s)))
   true
   (let h:=lor t l
    AA false
     (let q:=xor i j
     AA false
      (AA false
       (z2 q fun nw r=>AB (motive:=fun _=>ac) false (fun e _=>v nw.tt e (nw::r)) (add e 1))
       (Ae s j i q o p f))
      (AA (beq (lor h q) s) true (beq (lor h j) s)))
     (beq (lor h i) s))
 let za (a b:J) (t l u n:ℕ) (o p:W J) (f:e8) (tt:ℕ):ac :=
  let e:=sub pz (lor (land a.a b.nc) (land b.a a.nc))
  AA false (bOneG false a b t l u n o p f tt e (land a.lo b.lo) (land a.hi b.hi)) (beq (land e d) d)
 let zb (a b:J) (t l u n:ℕ) (o p:W J) (f:e8) (tt:ℕ):ac :=
  let e:=sub pz (lor (land a.b b.nc) (land b.b a.nc))
  AA false (bOneG true a b t l u n o p f tt e (lor a.lo b.lo) (lor a.hi b.hi)) (beq (land e d) d)
 B2 ls za zb l2
def L4 (i h e d g ls pz:ℕ) (f:ℕ->ℕ->W J->ac) (ws:W J) (j:d8):ac :=
 AA
  (x4 ls (fun a _ b _=>J3 h e d pz f ws a b)
          (fun a _ b _=>J5 i h e d pz f ws a b) j)
  (Bk ws fun _ l2=>Ba i h e d ls pz f ws l2)
  (beq g h)
def L6 (zb v d g ls pz:ℕ) (z:ac) (j:ℕ->ℕ->W J->ac) (ws:W J) (l2:e8):ac :=
 let bOneG (w:ac) (a b:J) (t i:ℕ) (o p:W J) (f:e8) (tt e h l:ℕ):ac :=
  let q:=xor h l;
  let n:=lor (lor t i) q;
   let u (k:J->W J->ac):ac :=
    AA false
     (let x:=land h q;
      let z0:=xor q x;
       AA
        (j1 g tt h l x q z0 a b fun nw =>
         i7 p (l7 f) fun m=>i7 o m fun r=>k nw r)
        (j2 g tt h l x q z0 a b fun nw =>
         i7 p (l7 f) fun m=>i7 o m fun r=>k nw r)
        w)
     (AA (n7 tt ws) (n8 zb tt ws) w)
   AA (AA (AA (let s:=sub (sub e a.c) b.c;
     AA false
      (u fun nw r =>
       AA
        (j tt s (nw::a::b::r))
        (AA false (j tt s (nw::a::b::r)) (l5 v (nw::a::b::r)))
        z)
      (beq (land s d) d)) true (AA false
     (let z1:=sub e b.c;
      AA false (u fun nw r=>j tt z1 (nw::b::r)) (beq (land z1 d) d))
     (beq (lor n b.s1) v))) true (AA false
     (let z2:=sub e a.c;
      AA false (u fun nw r=>j tt z2 (nw::a::r)) (beq (land z2 d) d))
     (beq (lor n a.s1) v))) true (AA false (u fun nw r=>j tt e (nw::r)) (beq n v))
 let y (a b:J) (t i _ _:ℕ) (o p:W J) (f:e8) (tt:ℕ):ac :=
  let e:=sub pz (lor (land a.a b.nc) (land b.a a.nc));
   AA false
    (let h:=land a.lo b.lo;let l:=land a.hi b.hi;
     bOneG false a b t i o p f tt e h l)
    (beq (land e d) d)
 let za (a b:J) (t i _ _:ℕ) (o p:W J) (f:e8) (tt:ℕ):ac :=
  let e:=sub pz (lor (land a.b b.nc) (land b.b a.nc));
   AA false
    (let h:=lor a.lo b.lo;let l:=lor a.hi b.hi;
     bOneG true a b t i o p f tt e h l)
    (beq (land e d) d)
 B2 ls y za l2
def T2 (j i k g e nk:ℕ) (f:ℕ->ℕ->W J->ac) (ls pz:ℕ) (ws:W J):ac:=let sz:=h7 ws;let d:=succ nk;AA (AA false (T9 ws fun h l0=>AA false (AA (S8 j k g e d sz ls pz f ws l0 [] 0) (K0 j k g e ls pz f ws l0 [] 0) (beq sz (succ d))) (beq h k)) (ble sz (succ d))) true (w4 i ws)
def T7 (h l j g f nk:ℕ) (i k:ℕ->ℕ->W J->ac) (ls pz:ℕ) (ws:W J):ac:=let sz:=h7 ws;let e:=succ nk;AA (AA false (AA (AA (AA (Bk ws fun d l2=>AA (C9 h j g d ls pz true i ws ws []) true (L6 h j g f ls pz (beq (succ (succ sz)) e) k ws l2)) (Au ws fun d l1d=>AA (C9 h j g d ls pz true i ws ws []) true (G2 h j g f d ls pz k ws l1d)) (beq (succ sz) e)) (Au ws fun d m=>AA (C9 h j g d ls pz false i ws ws []) true (L4 h j g f d ls pz k ws m)) (beq sz e)) (T9 ws fun d l0=>AA false (K0 h j g f ls pz i ws l0 [] 0) (beq d j)) (beq sz (succ e))) (ble sz (succ e))) true (w4 l ws)
def x3 (h d f i g:ℕ):ℕ->(ℕ->ℕ->W J->ac)×(ℕ->ℕ->W J->ac):=let e:=shiftRight g 5;AB (motive:=fun _=>(ℕ->ℕ->W J->ac)×(ℕ->ℕ->W J->ac)) (fun _ _ ws=>w4 d ws,fun _ _ ws=>w4 d ws) (fun k ih=>AB (motive:=fun _=>(ℕ->ℕ->W J->ac)×(ℕ->ℕ->W J->ac)) (fun _ _ ws=>w5 false d f ws,fun _ _ ws=>w5 true d f ws) (fun k1 _=>AB (motive:=fun _=>(ℕ->ℕ->W J->ac)×(ℕ->ℕ->W J->ac)) (fun _ _ ws=>z7 false h d f ws,fun _ _ ws=>z7 true h d f ws) (fun k2 _=>Prod.rec (motive:=fun _=>(ℕ->ℕ->W J->ac)×(ℕ->ℕ->W J->ac)) (fun ih0 ih1=>(T2 h d i g e (succ (succ k2)) ih0,T7 h d i g e (succ (succ k2)) ih0 ih1)) ih) k1) k)
def k4 (g d e h f:ℕ) (k:ℕ) (nb:ac) (ls pz:ℕ) (ws:W J):ac:=if nb then (x3 g d e h f k).2 ls pz ws else (x3 g d e h f k).1 ls pz ws
lemma R5 (f e g h d k:ℕ) :
  x3 f e g h d (k+3) =
   (T2 f e h d (shiftRight d 5) (k+2)
    (x3 f e g h d (k+2)).1,
    T7 f e h d (shiftRight d 5) (k+2)
    (x3 f e g h d (k+2)).1
    (x3 f e g h d (k+2)).2):=by
 rfl
def B5 (d:ℕ) (chkT chkS:ac) (ls pz:ℕ) (c:W J):W i3:=if chkT then (if beq (c9 false c) d then [⟨ls,pz,c⟩] else []) else if chkS then (if l5 d c then [⟨ls,pz,c⟩] else []) else [⟨ls,pz,c⟩]
def j9 (v g f:ℕ) (d:ac) (e sz ls pz:ℕ) (ws:W J)
  (a b:J) (sa sb pmCut:ℕ) (r u:W J) (h:ac):W i3 :=
 let tt:=if h then lor a.tt b.tt else land a.tt b.tt
 if !i5 ls a.tt b.tt tt then [] else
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
  then B5 g false (d&&beq sz e) tt l (nw::r) else []) ++
 (let t:=sub l a.c
  if ble sz e&&beq (land t f) f &&
   ((d&&beq sz e)||beq (lor i sa) g) &&
   (!(d&&beq (succ sz) e)||B7 g other j n a.s0 a.a0)
  then B5 g (d&&beq sz e) (d&&beq (succ sz) e) tt t (nw::a::r) else []) ++
 (let s:=sub l b.c
  if ble sz e&&beq (land s f) f &&
   ((d&&beq sz e)||beq (lor i sb) g) &&
   (!(d&&beq (succ sz) e)||B7 g other j n b.s0 b.a0)
  then B5 g (d&&beq sz e) (d&&beq (succ sz) e) tt s (nw::b::r) else []) ++
 (let o:=sub (sub l a.c) b.c
  if ble (succ sz) e&&beq (land o f) f
  then B5 g (d&&beq (succ sz) e) (d&&beq (succ (succ sz)) e) tt o (nw::a::b::r) else [])
def k6 (h i f:ℕ) (d:ac) (e sz ls pz:ℕ) (ws:W J) (a:J) (sa:ℕ) (j:W J) :
  W J->W J->ℕ->W i3
 | [],_,_=>[]
 | b::g,k,pmCut =>
  let sb:=e9 d b
  let r:=e7 j k g
  j9 h i f d e sz ls pz ws a b sa sb pmCut r g false ++
  j9 h i f d e sz ls pz ws a b sa sb pmCut r g true ++
  k6 h i f d e sz ls pz ws a sa j g (b::k) (lor pmCut sb)
def i6 (g i f:ℕ) (d:ac) (e sz ls pz:ℕ) (ws:W J):W J->W J->ℕ->W i3
 | [],_,_=>[]
 | a::rest,h,preCut =>
  let sa:=e9 d a
  k6 g i f d e sz ls pz ws a sa h rest [] preCut ++
  i6 g i f d e sz ls pz ws rest (a::h) (lor preCut sa)
def F5 (h g d:ℕ) (e sz ls pz:ℕ) (ws:W J) (a:J) (f:ℕ) (r k:W J):W i3 :=
 let tt:=xor h a.tt
 if !B6 ls a.tt tt then [] else
 let i:=sub pz a.c
 if !beq (land i d) d then [] else
 if !v3 h tt ws then [] else
 let l:=xor g a.lo
 let m:=xor g a.hi
 let nw:J:=⟨tt,l,m,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩
 let baseZ0:=lor (lor f (c9 false k)) a.a0
 (if ble sz e&&beq baseZ0 g then [⟨tt,i,nw::r⟩] else []) ++
 (let j:=sub i a.c
  if ble (succ sz) e&&beq (land j d) d&&beq (lor baseZ0 a.s0) g
  then [⟨tt,j,nw::a::r⟩] else [])
def w6 (g i f:ℕ) (e sz ls pz:ℕ) (ws:W J):W J->W J->ℕ->W i3
 | [],_,_=>[]
 | a::post,h,d =>
  F5 g i f e sz ls pz ws a d (h.reverse++post) post ++
  w6 g i f e sz ls pz ws post (a::h) (lor d a.s0)
def t9 (f g e nk:ℕ) (p:ac×i3):W (ac×i3) :=
 let sz:=h7 p.2.ws
 let d:=succ nk
 if !p.1||beq sz (succ d) then
  if beq (c9 false p.2.ws) g then
   (i6 f g e false d sz p.2.ls p.2.pz p.2.ws p.2.ws [] 0).map (fun s=>(false,s))
  else []
 else
  (i6 f g e true d sz p.2.ls p.2.pz p.2.ws p.2.ws [] 0).map (fun s=>(true,s)) ++
  (w6 f g e d sz p.2.ls p.2.pz p.2.ws p.2.ws [] 0).map (fun s=>(false,s))
lemma m1 {α:Type} (c:ac) (l:W α) (f:α->ac) :
  (if c=true then l else []).any f=(c&&l.any f):=by
 cases c<;>simp
lemma m2 (d:ℕ) (chkT chkS:ac) (ls pz:ℕ) (c:W J) (f:i3->ac) :
  (B5 d chkT chkS ls pz c).any f =
   if chkT then (beq (c9 false c) d&&f ⟨ls,pz,c⟩)
   else if chkS then (l5 d c&&f ⟨ls,pz,c⟩)
   else f ⟨ls,pz,c⟩:=by
 unfold B5;cases chkT<;>cases chkS<;>cases beq (c9 false c) d<;>cases l5 d c<;>simp
lemma Q9 (nw a b:J) (e f d:W J) :
  c9 false (nw::a::b::e7 e f d) =
   lor (b3 (e.reverse++a::(f.reverse++b::d))) nw.s0:=by
 simp only[e7,m5,o7,A7,Aj,e9,i8];apply aw;intro r;simp only[au]
 cases nw.s0.testBit r<;>cases a.s0.testBit r<;>cases b.s0.testBit r <;>
 cases (c9 false e).testBit r<;>cases (c9 false f).testBit r<;>cases (c9 false d).testBit r<;>rfl
lemma A5 (nw a:J) (e f d:W J) :
  c9 false (nw::a::e7 e f d) =
   lor (lor (lor (lor (b3 e) (b3 f)) (b3 d)) nw.s0) a.s0:=by
 simp only[e7,m5,o7,A7,Aj,e9,i8];apply aw;intro r;simp only[au]
 cases nw.s0.testBit r<;>cases a.s0.testBit r <;>
 cases (c9 false e).testBit r<;>cases (c9 false f).testBit r<;>cases (c9 false d).testBit r<;>rfl
lemma Zt (o l e d ls pz:ℕ) (j:ℕ->ℕ->W J->ac)
  (ws:W J) (a b:J) (k:ℕ) (m n f:W J) :
  (AA false
   (J6 l e (shiftRight e 5) pz j ws a b k (b3 f) m n (t1 f) (land a.tt b.tt))
   (i5 ls a.tt b.tt (land a.tt b.tt))) =
  (j9 o l e false d (succ d) ls pz ws a b a.s0 b.s0 k (e7 m n f) f false).any
   (fun s=>j s.ls s.pz s.ws):=by
 unfold J6 j1 j9 e7;simp only[g5,k7,Aa,m5,al,ae,↓reduceIte];have hble0:ble (sub (succ d) 1) d=true:=ble_eq.mpr (by change d.succ - 1<=d;omega)
 have i:ble (succ d) d=false:=by
  cases h:ble (succ d) d
  . rfl
  . have:=ble_eq.mp h;omega
 have g:ble (succ (succ d)) d=false:=by
  cases h:ble (succ (succ d)) d
  . rfl
  . have:=ble_eq.mp h;omega
 cases i5 ls a.tt b.tt (land a.tt b.tt)
 . simp
 . simp only[↓reduceIte,ai,ae]
   cases beq (lor (lor k (c9 false f)) (land (land a.lo b.lo) (xor (land a.lo b.lo) (land a.hi b.hi)))) l
   . cases beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) e) e <;>
     cases n7 (land a.tt b.tt) ws<;>simp[i,g]
   . simp only[↓reduceIte]
     cases beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) e) e
     . simp
     . simp only[↓reduceIte,ai,ae]
       cases n7 (land a.tt b.tt) ws<;>simp[i,g,m2]
lemma aA (g m e d ls pz:ℕ) (k:ℕ->ℕ->W J->ac)
  (ws:W J) (a b:J) (l:ℕ) (n o f:W J) :
  (AA false
   (J9 g m e (shiftRight e 5) pz k ws a b l (b3 f) n o (t1 f) (lor a.tt b.tt))
   (i5 ls a.tt b.tt (lor a.tt b.tt))) =
  (j9 g m e false d (succ d) ls pz ws a b a.s0 b.s0 l (e7 n o f) f true).any
   (fun s=>k s.ls s.pz s.ws):=by
 unfold J9 j2 j9 e7;simp only[g5,k7,Aa,m5,al,ae,↓reduceIte];have hble0:ble (sub (succ d) 1) d=true:=ble_eq.mpr (by change d.succ - 1<=d;omega)
 have j:ble (succ d) d=false:=by
  cases h:ble (succ d) d
  . rfl
  . have:=ble_eq.mp h;omega
 have i:ble (succ (succ d)) d=false:=by
  cases h:ble (succ (succ d)) d
  . rfl
  . have:=ble_eq.mp h;omega
 cases i5 ls a.tt b.tt (lor a.tt b.tt)
 . simp
 . simp only[↓reduceIte,ai,ae]
   cases beq (lor (lor l (c9 false f)) (land (lor a.lo b.lo) (xor (lor a.lo b.lo) (lor a.hi b.hi)))) m
   . cases beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) e) e <;>
     cases n8 g (lor a.tt b.tt) ws<;>simp[j,i]
   . simp only[↓reduceIte]
     cases beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) e) e
     . simp
     . simp only[↓reduceIte,ai,ae]
       cases n8 g (lor a.tt b.tt) ws<;>simp[j,i,m2]
lemma R9 (i l d e ls pz:ℕ) (f:ℕ->ℕ->W J->ac) (ws:W J) :
  ∀ m g n,
   K0 i l d (shiftRight d 5) ls pz f ws (t1 m) g n =
    (i6 i l d false e (succ e) ls pz ws m g n).any (fun s=>f s.ls s.pz s.ws):=by
 have o:∀ a g m k j,
   o4.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
    (fun b p h ih2 k j =>
     AA (AA (ih2 (b::k) (lor j b.s0)) true (i2 (lor a.tt b.tt) fun tt=>AA false (J9 i l d (shiftRight d 5) pz f ws a b j p g k h tt) (i5 ls a.tt b.tt tt))) true (i2 (land a.tt b.tt) fun tt=>AA false (J6 l d (shiftRight d 5) pz f ws a b j p g k h tt) (i5 ls a.tt b.tt tt)))
    (t1 m) k j =
   (k6 i l d false e (succ e) ls pz ws a a.s0 g m k j).any (fun s=>f s.ls s.pz s.ws):=by
  intro a g m;induction m with
  | nil=>intro _ _;rfl
  | cons b h ih =>
   intro k j;change AA (motive:=fun _=>ac) (AA (motive:=fun _=>ac) _ true (i2 (lor a.tt b.tt) fun tt=>AA false (J9 i l d (shiftRight d 5) pz f ws a b j (b3 h) g k (t1 h) tt) (i5 ls a.tt b.tt tt))) true (i2 (land a.tt b.tt) fun tt=>AA false (J6 l d (shiftRight d 5) pz f ws a b j (b3 h) g k (t1 h) tt) (i5 ls a.tt b.tt tt))=_;rw[f1,f1,ih];simp only[k6,e9,aq];rw[CM];congr 1
   . rw[f4];simpa only[e7,bd] using Zt i l d e ls pz f ws a b j g k h
   . congr 1;rw[f4];simpa only[e7,bd] using aA i l d e ls pz f ws a b j g k h
 intro m;induction m with
 | nil=>intro _ _;rfl
 | cons a q ih =>
  intro g n
  conv_lhs=>unfold K0
  change AA (motive:=fun _=>ac) (K0 i l d (shiftRight d 5) ls pz f ws (t1 q) (a::g) (lor n a.s0)) true _=_;rw[f1,ih];simp only[i6,e9,aq];congr 1;exact o a g q [] n
lemma Gi (h o d e sz ls pz:ℕ) (l:ℕ->ℕ->W J->ac) (ws:W J)
  (y:sz<=e) :
  ∀ r i n,
   S8 h o d (shiftRight d 5) e sz ls pz l ws (t1 r) i n =
    (i6 h o d false e sz ls pz ws r i n).any (fun s=>l s.ls s.pz s.ws):=by
 have x:ble (sub sz 1) e=true:=ble_eq.mpr (by change sz - 1<=e;omega);have w:ble sz e=true:=ble_eq.mpr y
 have v:∀ (g:ac) (a b:J) (j:ℕ) (i k f:W J),
   (AA false
    (i2 (sub pz (if g then lor (land a.b b.nc) (land b.b a.nc) else lor (land a.a b.nc) (land b.a a.nc))) fun m =>
     AA false
      (i2 (if g then lor a.lo b.lo else land a.lo b.lo) fun p =>
       i2 (if g then lor a.hi b.hi else land a.hi b.hi) fun q =>
        F6 h o d (shiftRight d 5) e sz pz l ws g a b j (b3 f) i k (t1 f)
         (if g then lor a.tt b.tt else land a.tt b.tt) m p q)
      (beq (land m d) d))
    (i5 ls a.tt b.tt (if g then lor a.tt b.tt else land a.tt b.tt))) =
   (j9 h o d false e sz ls pz ws a b a.s0 b.s0 j (e7 i k f) f g).any (fun s=>l s.ls s.pz s.ws):=by
  intro g a b j i k f;unfold F6 j1 j2 j9 e7
  simp only[f4,g5,B4,k7,Aa,m5,x,w,
   al,ak,aj,an,ao,ap]
  cases g<;>simp only[↓reduceIte,ae]
  . cases i5 ls a.tt b.tt (land a.tt b.tt)
    . simp
    . simp only[↓reduceIte,ai,ae]
      cases beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) d) d
      . simp
      . simp only[↓reduceIte,ai,ae]
        cases n7 (land a.tt b.tt) ws
        . simp
        . simp only[↓reduceIte,ai,ae,aq,m1,m2,CM];have hd:∀ (b1 c:ac),(if b1=true then c else false)=(b1&&c):=by intro b1 c;cases b1<;>simp
          simp only[hd,BA];congr 1;congr 1
          . rw[AY]
          . congr 1
            . rw[AY]
  . cases i5 ls a.tt b.tt (lor a.tt b.tt)
    . simp
    . simp only[↓reduceIte,ai,ae]
      cases beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) d) d
      . simp
      . simp only[↓reduceIte,ai,ae]
        cases n8 h (lor a.tt b.tt) ws
        . simp
        . simp only[↓reduceIte,ai,ae,aq,m1,m2,CM];have hd:∀ (b1 c:ac),(if b1=true then c else false)=(b1&&c):=by intro b1 c;cases b1<;>simp
          simp only[hd,BA];congr 1;congr 1
          . rw[AY]
          . congr 1
            . rw[AY]
 intro r;induction r with
 | nil=>intro _ _;rfl
 | cons a u ih =>
  intro i n
  conv_lhs=>unfold S8
  change AA (motive:=fun _=>ac) (S8 h o d (shiftRight d 5) e sz ls pz l ws (t1 u) (a::i) (lor n a.s0)) true _=_;rw[f1,ih];simp only[i6,e9,aq];congr 1;clear ih
  have z:∀ rem2 k j,
    o4.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
     (fun b t f ih2 k j =>
      AA (AA (ih2 (b::k) (lor j b.s0)) true (i2 (lor a.tt b.tt) fun tt =>
        AA false
         (i2 (sub pz (lor (land a.b b.nc) (land b.b a.nc))) fun m =>
          AA false
           (i2 (lor a.lo b.lo) fun p=>i2 (lor a.hi b.hi) fun q =>
            F6 h o d (shiftRight d 5) e sz pz l ws true a b j t i k f tt m p q)
           (beq (land m d) d))
         (i5 ls a.tt b.tt tt))) true (i2 (land a.tt b.tt) fun tt =>
        AA false
         (i2 (sub pz (lor (land a.a b.nc) (land b.a a.nc))) fun m =>
          AA false
           (i2 (land a.lo b.lo) fun p=>i2 (land a.hi b.hi) fun q =>
            F6 h o d (shiftRight d 5) e sz pz l ws false a b j t i k f tt m p q)
           (beq (land m d) d))
         (i5 ls a.tt b.tt tt)))
     (t1 rem2) k j =
    (k6 h o d false e sz ls pz ws a a.s0 i rem2 k j).any (fun s=>l s.ls s.pz s.ws):=by
   intro rem2;induction rem2 with
   | nil=>intro _ _;rfl
   | cons b f ih2 =>
    intro k j;change AA (motive:=fun _=>ac) (AA (motive:=fun _=>ac) _ true (i2 (lor a.tt b.tt) _)) true (i2 (land a.tt b.tt) _)=_;rw[f1,f1,ih2];simp only[k6,e9,aq,bd];congr 1
    . rw[f4];have hF:=v false a b j i k f;simp only[ae,↓reduceIte,e7] at hF;exact hF
    . congr 1;rw[f4];have hT:=v true a b j i k f;simp only[↓reduceIte,e7] at hT;exact hT
  exact z u [] n
lemma Al (i l e j f sz ls pz:ℕ) (d:ac)
  (k:ℕ->ℕ->W J->ac) (ws:W J)
  (t:sz<=f) (u:d=ble (succ sz) f) :
  ∀ o g,
   C9 i l e j ls pz d k ws o g=true ->
    (w6 i l e f sz ls pz ws o g (b3 g)).any (fun s=>k s.ls s.pz s.ws)=true:=by
 have p:ble sz f=true:=ble_eq.mpr t;intro o;induction o with
 | nil=>intro _ h;cases h
 | cons a m ih =>
  intro g h;change AA (motive:=fun _=>ac) (C9 i l e j ls pz d k ws m (a::g)) true _=true at h;rw[f1,af] at h;simp only[w6,aq,af];rcases h with h1 | h2
  . left;unfold F5;simp only[Bd,g5,k7,m5] at h1
    by_cases hw:beq (lor j a.s1) l=true
    . simp only[hw,↓reduceIte] at h1
      by_cases hp:B6 ls a.tt (xor i a.tt)=true
      . simp only[hp,↓reduceIte] at h1
        by_cases hg:beq (land (sub pz a.c) e) e=true
        . simp only[hg,↓reduceIte] at h1
          by_cases hf:v3 i (xor i a.tt) ws=true
          . simp only[hf,↓reduceIte,B4,af] at h1
            simp only[hp,hg,hf,ai,ae,↓reduceIte,aq,
             m1,List.any_cons,bc,bq,p,ak,
             <- u,m5,af]
            rcases h1 with hd | hk
            . left
              by_cases hb:beq (lor (lor (c9 false g) (c9 false m)) a.a0) l=true
              . simp only[hb,↓reduceIte] at hd;exact ag.mpr ⟨hb,hd⟩
              . simp only[hb] at hd;cases hd
            . right
              by_cases ha:d=true
              . simp only[ha,↓reduceIte] at hk
                by_cases n:beq (land (sub (sub pz a.c) a.c) e) e=true
                . simp only[n,↓reduceIte] at hk
                  by_cases q:beq (lor (lor (lor (c9 false g) (c9 false m)) a.a0) a.s0) l=true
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
abbrev I4 (doAnd doOr:J->J->ℕ->ℕ->ℕ->ℕ->W J->W J->e8->ℕ->ac) (a:J) (pre:W J) (l:e8) (mid:W J) (pm1 pm0:ℕ):ac :=
 e8.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>false)
  (fun b suf1 suf0 post ih mid pm1 pm0 =>
   AA (AA (ih (b::mid) (lor pm1 b.s1) (lor pm0 b.s0)) true (i2 (lor a.tt b.tt) fun tt=>doOr a b pm1 suf1 pm0 suf0 pre mid post tt)) true (i2 (land a.tt b.tt) fun tt=>doAnd a b pm1 suf1 pm0 suf0 pre mid post tt)) l mid pm1 pm0
abbrev P4 (ls:ℕ) (doAnd doOr:J->J->ℕ->ℕ->ℕ->ℕ->W J->W J->e8->ℕ->ac) (a:J) (pre:W J) (l:e8) (mid:W J) (pm1 pm0:ℕ):ac :=
 e8.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>false)
  (fun b suf1 suf0 post ih mid pm1 pm0 =>
   AA (ih (b::mid) (lor pm1 b.s1) (lor pm0 b.s0)) true (AA
    (i2 (lor a.tt b.tt) fun tt=>AA (doOr a b pm1 suf1 pm0 suf0 pre mid post tt) false (ble tt ls))
    (AA (i2 (lor a.tt b.tt) fun tt=>doOr a b pm1 suf1 pm0 suf0 pre mid post tt) true (i2 (land a.tt b.tt) fun tt=>doAnd a b pm1 suf1 pm0 suf0 pre mid post tt))
    (beq b.tt ls))) l mid pm1 pm0
abbrev P3 (ls:ℕ) (doAnd doOr:J->J->ℕ->ℕ->ℕ->ℕ->W J->W J->e8->ℕ->ac) (a:J) (pre:W J) (l:e8) (mid:W J) (pm1 pm0:ℕ):ac :=
 e8.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>false)
  (fun b suf1 suf0 post ih mid pm1 pm0 =>
   AA (AA (ih (b::mid) (lor pm1 b.s1) (lor pm0 b.s0)) true (i2 (lor a.tt b.tt) fun tt=>doOr a b pm1 suf1 pm0 suf0 pre mid post tt)) true (AA
    (AA (i2 (land a.tt b.tt) fun tt=>AA (doAnd a b pm1 suf1 pm0 suf0 pre mid post tt) false (ble tt ls)) false (ble b.tt ls))
    (i2 (land a.tt b.tt) fun tt=>doAnd a b pm1 suf1 pm0 suf0 pre mid post tt) (beq b.tt ls))) l mid pm1 pm0
abbrev M0 (ls:ℕ) (doOr:J->J->ℕ->ℕ->ℕ->ℕ->W J->W J->e8->ℕ->ac) (a:J) (pre:W J) (l:e8) (mid:W J) (pm1 pm0:ℕ):ac :=
 e8.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>false)
  (fun b suf1 suf0 post ih mid pm1 pm0 =>
   AA (ih (b::mid) (lor pm1 b.s1) (lor pm0 b.s0)) true (i2 (lor a.tt b.tt) fun tt=>AA (doOr a b pm1 suf1 pm0 suf0 pre mid post tt) false (ble tt ls))) l mid pm1 pm0
abbrev L9 (ls:ℕ) (doAnd doOr:J->J->ℕ->ℕ->ℕ->ℕ->W J->W J->e8->ℕ->ac) (a:J) (pre:W J) (l:e8) (mid:W J) (pm1 pm0:ℕ):ac :=
 e8.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>false)
  (fun b suf1 suf0 post ih mid pm1 pm0 =>
   AA (AA (ih (b::mid) (lor pm1 b.s1) (lor pm0 b.s0)) true (i2 (lor a.tt b.tt) fun tt=>doOr a b pm1 suf1 pm0 suf0 pre mid post tt)) true (AA (i2 (land a.tt b.tt) fun tt=>AA (doAnd a b pm1 suf1 pm0 suf0 pre mid post tt) false (ble tt ls)) false (ble b.tt ls))) l mid pm1 pm0
abbrev U2 (doAnd doOr:J->J->ℕ->ℕ->ℕ->ℕ->W J->W J->e8->ℕ->ac) (l:e8) (pre:W J) (pre1 pre0:ℕ):ac :=
 e8.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>false)
  (fun a _ _ rest ih pre pre1 pre0=>AA (ih (a::pre) (lor pre1 a.s1) (lor pre0 a.s0)) true (I4 doAnd doOr a pre rest [] pre1 pre0)) l pre pre1 pre0
abbrev U3 (ls:ℕ) (doAnd doOr:J->J->ℕ->ℕ->ℕ->ℕ->W J->W J->e8->ℕ->ac) (l:e8) (pre:W J) (pre1 pre0:ℕ):ac :=
 e8.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>false)
  (fun a _ _ rest ih pre pre1 pre0 =>
   AA (ih (a::pre) (lor pre1 a.s1) (lor pre0 a.s0)) true (AA
    (AA (P3 ls doAnd doOr a pre rest [] pre1 pre0) (P4 ls doAnd doOr a pre rest [] pre1 pre0) (ble a.tt ls))
    (I4 doAnd doOr a pre rest [] pre1 pre0) (beq a.tt ls))) l pre pre1 pre0
abbrev U4 (ls:ℕ) (doAnd doOr:J->J->ℕ->ℕ->ℕ->ℕ->W J->W J->e8->ℕ->ac) (l:e8) (pre:W J) (pre1 pre0:ℕ):ac :=
 e8.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>false)
  (fun a2 _ _ rest2 ih pre pre1 pre0 =>
   AA (ih (a2::pre) (lor pre1 a2.s1) (lor pre0 a2.s0)) true (AA (L9 ls doAnd doOr a2 pre rest2 [] pre1 pre0) (M0 ls doOr a2 pre rest2 [] pre1 pre0) (ble a2.tt ls))) l pre pre1 pre0
lemma S2 (v z o k sz ls pz:ℕ) (r:ℕ->ℕ->W J->ac) (ws:W J)
  (p u:J->J->ℕ->ℕ->ℕ->ℕ->W J->W J->e8->ℕ->ac)
  (z1:∀ a b d e f,
   ws=d.reverse++a::(e.reverse++b::f) ->
   i5 ls a.tt b.tt (land a.tt b.tt)=true ->
   p a b (lor (b5 d) (b5 e)) (b5 f) (lor (b3 d) (b3 e)) (b3 f) d e (f5 f) (land a.tt b.tt)=true ->
   (j9 v z o true k sz ls pz ws a b a.s1 b.s1 (lor (b5 d) (b5 e)) (e7 d e f) f false).any (fun s=>r s.ls s.pz s.ws)=true)
  (zf:∀ a b d e f,
   ws=d.reverse++a::(e.reverse++b::f) ->
   i5 ls a.tt b.tt (lor a.tt b.tt)=true ->
   u a b (lor (b5 d) (b5 e)) (b5 f) (lor (b3 d) (b3 e)) (b3 f) d e (f5 f) (lor a.tt b.tt)=true ->
   (j9 v z o true k sz ls pz ws a b a.s1 b.s1 (lor (b5 d) (b5 e)) (e7 d e f) f true).any (fun s=>r s.ls s.pz s.ws)=true) :
  B2 ls p u (f5 ws)=true ->
   (i6 v z o true k sz ls pz ws ws [] 0).any (fun s=>r s.ls s.pz s.ws)=true:=by
 have m:∀ (x:J) (xs:W J),lor (b5 xs) x.s1=b5 (x::xs):=fun x xs=>by
  change b5 xs|||x.s1=x.s1|||b5 xs;exact bl _ _
 have t:∀ (x:J) (xs:W J),lor (b3 xs) x.s0=b3 (x::xs):=fun x xs=>by
  change b3 xs|||x.s0=x.s0|||b3 xs;exact bl _ _
 have j:∀ (d e:W J) (b:J),lor (lor (b5 d) (b5 e)) b.s1=lor (b5 d) (b5 (b::e)):=fun d e b=>by
  change (b5 d|||b5 e)|||b.s1=b5 d|||(b.s1|||b5 e);rw[bk,bl (b5 e) b.s1]
 have q:∀ (d e:W J) (b:J),lor (lor (b3 d) (b3 e)) b.s0=lor (b3 d) (b3 (b::e)):=fun d e b=>by
  change (b3 d|||b3 e)|||b.s0=b3 d|||(b.s0|||b3 e);rw[bk,bl (b3 e) b.s0]
 have i:∀ x y:ℕ,ble x y=false->y < x:=by
  intro x y h;by_contra zr;have:=ble_eq.mpr (cy zr);rw[this] at h;cases h
 unfold B2;dsimp only
 have zd:∀ a d g e,
   ws=d.reverse++a::(e.reverse++g) ->
   (ls=0\/a.tt=ls) ->
   I4 p u a d (f5 g) e (lor (b5 d) (b5 e)) (lor (b3 d) (b3 e))=true ->
   (k6 v z o true k sz ls pz ws a a.s1 d g e (lor (b5 d) (b5 e))).any (fun s=>r s.ls s.pz s.ws)=true:=by
  intro a d g;induction g with
  | nil=>intro _ _ _ h;cases h
  | cons b f ih =>
   intro e l zl h;change AA (motive:=fun _=>ac) (AA (motive:=fun _=>ac) _ true (i2 (lor a.tt b.tt) fun tt=>u a b (lor (b5 d) (b5 e)) (b5 f) (lor (b3 d) (b3 e)) (b3 f) d e (f5 f) tt)) true (i2 (land a.tt b.tt) fun tt=>p a b (lor (b5 d) (b5 e)) (b5 f) (lor (b3 d) (b3 e)) (b3 f) d e (f5 f) tt)=true at h;rw[f1,f1,f4,f4,af,af] at h;simp only[k6,e9,aq,af];rcases h with h1 | h2 | h3
   . left;left;exact z1 a b d e f l (p4 _ _ _ _ |>.mpr (by tauto)) h1
   . left;right;exact zf a b d e f l (p4 _ _ _ _ |>.mpr (by tauto)) h2
   . right;rw[j,q] at h3;rw[j];exact ih (b::e) (by simpa[be,bd] using l) zl h3
 have zs:∀ a d g e,
   ws=d.reverse++a::(e.reverse++g) ->
   P4 ls p u a d (f5 g) e (lor (b5 d) (b5 e)) (lor (b3 d) (b3 e))=true ->
   (k6 v z o true k sz ls pz ws a a.s1 d g e (lor (b5 d) (b5 e))).any (fun s=>r s.ls s.pz s.ws)=true:=by
  intro a d g;induction g with
  | nil=>intro _ _ h;cases h
  | cons b f ih =>
   intro e l h;change AA (motive:=fun _=>ac) _ true _=true at h;rw[f1,af] at h;simp only[k6,e9,aq,af];rcases h with h1 | h2
   . simp only[f4,g5,B4] at h1
     by_cases za:beq b.tt ls=true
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
   P3 ls p u a d (f5 g) e (lor (b5 d) (b5 e)) (lor (b3 d) (b3 e))=true ->
   (k6 v z o true k sz ls pz ws a a.s1 d g e (lor (b5 d) (b5 e))).any (fun s=>r s.ls s.pz s.ws)=true:=by
  intro a d g;induction g with
  | nil=>intro _ _ _ h;cases h
  | cons b f ih =>
   intro e l zh h;change AA (motive:=fun _=>ac) (AA (motive:=fun _=>ac) _ true _) true _=true at h;rw[f1,f1,af,af] at h;simp only[k6,e9,aq,af];rcases h with h1 | h2 | h3
   . left;left;simp only[f4,g5] at h1
     by_cases za:beq b.tt ls=true
     . simp only[za,↓reduceIte] at h1;exact z1 a b d e f l (p4 _ _ _ _ |>.mpr (inr (inr (inl (beq_eq.mp za))))) h1
     . simp only[za,ae,↓reduceIte] at h1
       cases zi:ble b.tt ls
       . simp only[zi,ae,↓reduceIte] at h1
         cases zb:ble (land a.tt b.tt) ls
         . simp only[zb,ae,↓reduceIte] at h1;exact z1 a b d e f l (p4 _ _ _ _ |>.mpr (inr (inr (inr (i _ _ zb))))) h1
         . simp only[zb,↓reduceIte] at h1;cases h1
       . simp only[zi,↓reduceIte] at h1;cases h1
   . left;right;rw[f4] at h2;have z0:ls < lor a.tt b.tt:=lt_of_lt_of_le zh (Ag a.tt b.tt);exact zf a b d e f l (p4 _ _ _ _ |>.mpr (inr (inr (inr z0)))) h2
   . right;rw[j,q] at h3;rw[j];exact ih (b::e) (by simpa[be,bd] using l) zh h3
 have zn:∀ a d g e,
   ws=d.reverse++a::(e.reverse++g) ->
   M0 ls u a d (f5 g) e (lor (b5 d) (b5 e)) (lor (b3 d) (b3 e))=true ->
   (k6 v z o true k sz ls pz ws a a.s1 d g e (lor (b5 d) (b5 e))).any (fun s=>r s.ls s.pz s.ws)=true:=by
  intro a d g;induction g with
  | nil=>intro _ _ h;cases h
  | cons b f ih =>
   intro e l h;change AA (motive:=fun _=>ac) _ true _=true at h;rw[f1,af] at h;simp only[k6,e9,aq,af];rcases h with h1 | h2
   . simp only[f4,g5] at h1
     cases n:ble (lor a.tt b.tt) ls
     . simp only[n,ae,↓reduceIte] at h1;left;right;exact zf a b d e f l (p4 _ _ _ _ |>.mpr (inr (inr (inr (i _ _ n))))) h1
     . simp only[n,↓reduceIte] at h1;cases h1
   . right;rw[j,q] at h2;rw[j];exact ih (b::e) (by simpa[be,bd] using l) h2
 have zo:∀ a d g e,
   ws=d.reverse++a::(e.reverse++g) ->
   ls < a.tt ->
   L9 ls p u a d (f5 g) e (lor (b5 d) (b5 e)) (lor (b3 d) (b3 e))=true ->
   (k6 v z o true k sz ls pz ws a a.s1 d g e (lor (b5 d) (b5 e))).any (fun s=>r s.ls s.pz s.ws)=true:=by
  intro a d g;induction g with
  | nil=>intro _ _ _ h;cases h
  | cons b f ih =>
   intro e l zh h;change AA (motive:=fun _=>ac) (AA (motive:=fun _=>ac) _ true _) true _=true at h;rw[f1,f1,af,af] at h;simp only[k6,e9,aq,af];rcases h with h1 | h2 | h3
   . left;left;simp only[f4,g5] at h1
     cases zi:ble b.tt ls
     . simp only[zi,ae,↓reduceIte] at h1
       cases zb:ble (land a.tt b.tt) ls
       . simp only[zb,ae,↓reduceIte] at h1;exact z1 a b d e f l (p4 _ _ _ _ |>.mpr (inr (inr (inr (i _ _ zb))))) h1
       . simp only[zb,↓reduceIte] at h1;cases h1
     . simp only[zi,↓reduceIte] at h1;cases h1
   . left;right;rw[f4] at h2;have z0:ls < lor a.tt b.tt:=lt_of_lt_of_le zh (Ag a.tt b.tt);exact zf a b d e f l (p4 _ _ _ _ |>.mpr (inr (inr (inr z0)))) h2
   . right;rw[j,q] at h3;rw[j];exact ih (b::e) (by simpa[be,bd] using l) zh h3
 have ze:∀ g d,
   ws=d.reverse++g ->
   ls=0 ->
   U2 p u (f5 g) d (b5 d) (b3 d)=true ->
   (i6 v z o true k sz ls pz ws g d (b5 d)).any (fun s=>r s.ls s.pz s.ws)=true:=by
  intro g;induction g with
  | nil=>intro _ _ _ h;cases h
  | cons a w ih =>
   intro d l zl h;change AA (motive:=fun _=>ac) _ true _=true at h;rw[f1,af] at h;simp only[i6,e9,aq,af];rcases h with h1 | h2
   . left;have z2:b5 d=lor (b5 d) (b5 []):=by change b5 d=b5 d|||0;simp
     have zk:b3 d=lor (b3 d) (b3 []):=by change b3 d=b3 d|||0;simp
     rw[z2,zk] at h1;rw[z2];exact zd a d w [] (by simpa using l) (inl zl) h1
   . right;rw[m,t] at h2;rw[m];exact ih (a::d) (by simpa[be,bd] using l) zl h2
 have zj:∀ g d,
   ws=d.reverse++g ->
   U3 ls p u (f5 g) d (b5 d) (b3 d)=true ->
   (i6 v z o true k sz ls pz ws g d (b5 d)).any (fun s=>r s.ls s.pz s.ws)=true:=by
  intro g;induction g with
  | nil=>intro _ _ h;cases h
  | cons a w ih =>
   intro d l h;change AA (motive:=fun _=>ac) _ true _=true at h;rw[f1,af] at h;simp only[i6,e9,aq,af];rcases h with h1 | h2
   . left;have z2:b5 d=lor (b5 d) (b5 []):=by change b5 d=b5 d|||0;simp
     have zk:b3 d=lor (b3 d) (b3 []):=by change b3 d=b3 d|||0;simp
     rw[z2,zk] at h1;rw[z2];rw[g5] at h1
     by_cases zc:beq a.tt ls=true
     . simp only[zc,↓reduceIte] at h1;exact zd a d w [] (by simpa using l) (inr (beq_eq.mp zc)) h1
     . simp only[zc,ae,↓reduceIte] at h1;rw[g5] at h1
       cases n:ble a.tt ls
       . simp only[n,ae,↓reduceIte] at h1;exact zt a d w [] (by simpa using l) (i _ _ n) h1
       . simp only[n,↓reduceIte] at h1;exact zs a d w [] (by simpa using l) h1
   . right;rw[m,t] at h2;rw[m];exact ih (a::d) (by simpa[be,bd] using l) h2
 have zm:∀ g d,
   ws=d.reverse++g ->
   U4 ls p u (f5 g) d (b5 d) (b3 d)=true ->
   (i6 v z o true k sz ls pz ws g d (b5 d)).any (fun s=>r s.ls s.pz s.ws)=true:=by
  intro g;induction g with
  | nil=>intro _ _ h;cases h
  | cons a2 zg ih =>
   intro d l h;change AA (motive:=fun _=>ac) _ true _=true at h;rw[f1,af] at h;simp only[i6,e9,aq,af];rcases h with h1 | h2
   . left;have z2:b5 d=lor (b5 d) (b5 []):=by change b5 d=b5 d|||0;simp
     have zk:b3 d=lor (b3 d) (b3 []):=by change b3 d=b3 d|||0;simp
     rw[z2,zk] at h1;rw[z2];rw[g5] at h1
     cases n:ble a2.tt ls
     . simp only[n,ae,↓reduceIte] at h1;exact zo a2 d zg [] (by simpa using l) (i _ _ n) h1
     . simp only[n,↓reduceIte] at h1;exact zn a2 d zg [] (by simpa using l) h1
   . right;rw[m,t] at h2;rw[m];exact ih (a2::d) (by simpa[be,bd] using l) h2
 intro h;rw[g5] at h
 by_cases h0:beq ls 0=true
 . simp only[h0,↓reduceIte] at h;exact ze ws [] rfl (beq_eq.mp h0) h
 . simp only[h0,ae,↓reduceIte] at h
   cases ws with
   | nil=>cases h
   | cons a w =>
    change AA (motive:=fun _=>ac) _ _ (beq a.tt ls)=true at h;rw[g5] at h
    by_cases zc:beq a.tt ls=true
    . simp only[zc,↓reduceIte] at h;rw[f1,af] at h;simp only[i6,e9,aq,af];rcases h with h1 | h2
      . left;exact zd a [] w [] rfl (inr (beq_eq.mp zc)) h1
      . right;have zu:b5 [a]=a.s1:=by change a.s1|||0=a.s1;simp
        have zv:b3 [a]=a.s0:=by change a.s0|||0=a.s0;simp
        have zq:lor 0 a.s1=b5 [a]:=by change 0|||a.s1=a.s1|||0;simp
        rw[<- zu,<- zv] at h2;rw[zq];exact zm w [a] rfl h2
    . simp only[zc,ae,↓reduceIte] at h;exact zj (a::w) [] rfl h
lemma R4 (z z2 p l sz ls pz:ℕ) (u:ℕ->ℕ->W J->ac) (ws:W J)
  (zy:(ws.map J.tt).Nodup)
  (q w:J->J->ℕ->ℕ->ℕ->ℕ->W J->W J->e8->ℕ->ac)
  (zf:∀ a b d e f,
   ws=d.reverse++a::(e.reverse++b::f) ->
   (j9 z z2 p true l sz ls pz ws a b a.s1 b.s1 (lor (b5 d) (b5 e)) (e7 d e f) f false).any (fun s=>u s.ls s.pz s.ws)=true ->
   i5 ls a.tt b.tt (land a.tt b.tt)=true /\
   q a b (lor (b5 d) (b5 e)) (b5 f) (lor (b3 d) (b3 e)) (b3 f) d e (f5 f) (land a.tt b.tt)=true)
  (zr:∀ a b d e f,
   ws=d.reverse++a::(e.reverse++b::f) ->
   (j9 z z2 p true l sz ls pz ws a b a.s1 b.s1 (lor (b5 d) (b5 e)) (e7 d e f) f true).any (fun s=>u s.ls s.pz s.ws)=true ->
   i5 ls a.tt b.tt (lor a.tt b.tt)=true /\
   w a b (lor (b5 d) (b5 e)) (b5 f) (lor (b3 d) (b3 e)) (b3 f) d e (f5 f) (lor a.tt b.tt)=true) :
  (i6 z z2 p true l sz ls pz ws ws [] 0).any (fun s=>u s.ls s.pz s.ws)=true ->
   B2 ls q w (f5 ws)=true:=by
 have n:∀ (x:J) (xs:W J),lor (b5 xs) x.s1=b5 (x::xs):=fun x xs=>by
  change b5 xs|||x.s1=x.s1|||b5 xs;exact bl _ _
 have v:∀ (x:J) (xs:W J),lor (b3 xs) x.s0=b3 (x::xs):=fun x xs=>by
  change b3 xs|||x.s0=x.s0|||b3 xs;exact bl _ _
 have j:∀ (d e:W J) (b:J),lor (lor (b5 d) (b5 e)) b.s1=lor (b5 d) (b5 (b::e)):=fun d e b=>by
  change (b5 d|||b5 e)|||b.s1=b5 d|||(b.s1|||b5 e);rw[bk,bl (b5 e) b.s1]
 have r:∀ (d e:W J) (b:J),lor (lor (b3 d) (b3 e)) b.s0=lor (b3 d) (b3 (b::e)):=fun d e b=>by
  change (b3 d|||b3 e)|||b.s0=b3 d|||(b.s0|||b3 e);rw[bk,bl (b3 e) b.s0]
 have i:∀ x y:ℕ,y < x->ble x y=false:=by
  intro x y h;cases hb:ble x y
  . rfl
  . have:=ble_eq.mp hb;omega
 unfold B2;dsimp only
 have zk:∀ a d g e,
   ws=d.reverse++a::(e.reverse++g) ->
   (k6 z z2 p true l sz ls pz ws a a.s1 d g e (lor (b5 d) (b5 e))).any (fun s=>u s.ls s.pz s.ws)=true ->
   I4 q w a d (f5 g) e (lor (b5 d) (b5 e)) (lor (b3 d) (b3 e))=true:=by
  intro a d g;induction g with
  | nil=>intro _ _ h;cases h
  | cons b f ih =>
   intro e m h;simp only[k6,e9,aq,af] at h;change AA (motive:=fun _=>ac) (AA (motive:=fun _=>ac) _ true (i2 (lor a.tt b.tt) fun tt=>w a b (lor (b5 d) (b5 e)) (b5 f) (lor (b3 d) (b3 e)) (b3 f) d e (f5 f) tt)) true (i2 (land a.tt b.tt) fun tt=>q a b (lor (b5 d) (b5 e)) (b5 f) (lor (b3 d) (b3 e)) (b3 f) d e (f5 f) tt)=true;rw[f1,f1,f4,f4,af,af];rcases h with (h1 | h2) | h3
   . left;exact (zf a b d e f m h1).2
   . right;left;simpa only[f4] using (zr a b d e f m h2).2
   . right;right;rw[j] at h3;rw[j,r];exact ih (b::e) (by simpa[be,bd] using m) h3
 have x1:∀ a d g e,
   ws=d.reverse++a::(e.reverse++g) ->
   ls≠0->a.tt≠ls->a.tt<=ls ->
   (k6 z z2 p true l sz ls pz ws a a.s1 d g e (lor (b5 d) (b5 e))).any (fun s=>u s.ls s.pz s.ws)=true ->
   P4 ls q w a d (f5 g) e (lor (b5 d) (b5 e)) (lor (b3 d) (b3 e))=true:=by
  intro a d g;induction g with
  | nil=>intro _ _ _ _ _ h;cases h
  | cons b f ih =>
   intro e m k o ze h;simp only[k6,e9,aq,af] at h;change AA (motive:=fun _=>ac) _ true _=true;rw[f1,af];rcases h with (h1 | h2) | h3
   . left;simp only[f4,g5,B4];have ⟨z0,za⟩:=zf a b d e f m h1;have hpor':=(p4 _ _ _ _).mp z0;have zm:land a.tt b.tt<=ls:=le_trans (Ac a.tt b.tt) ze;have zz:b.tt=ls:=by rcases hpor' with h | h | h | h<;>first | exact absurd h k | exact absurd h o | exact h | omega
     simp only[beq_eq.mpr zz,↓reduceIte,af,za,true_or]
   . left;simp only[f4,g5,B4];have ⟨z0,za⟩:=zr a b d e f m h2
     by_cases zi:beq b.tt ls=true
     . simp only[zi,↓reduceIte,af,za,or_true]
     . have z1:b.tt≠ls:=fun he=>zi (beq_eq.mpr he);have hpor':=(p4 _ _ _ _).mp z0;have zb:ls < lor a.tt b.tt:=by rcases hpor' with h | h | h | h<;>first | exact absurd h k | exact absurd h o | exact absurd h z1 | exact h
       simp only[zi,i _ _ zb,↓reduceIte,ae,za]
   . right;rw[j] at h3;rw[j,r];exact ih (b::e) (by simpa[be,bd] using m) k o ze h3
 have x2:∀ a d g e,
   ws=d.reverse++a::(e.reverse++g) ->
   ls≠0->a.tt≠ls ->
   (k6 z z2 p true l sz ls pz ws a a.s1 d g e (lor (b5 d) (b5 e))).any (fun s=>u s.ls s.pz s.ws)=true ->
   P3 ls q w a d (f5 g) e (lor (b5 d) (b5 e)) (lor (b3 d) (b3 e))=true:=by
  intro a d g;induction g with
  | nil=>intro _ _ _ _ h;cases h
  | cons b f ih =>
   intro e m k o h;simp only[k6,e9,aq,af] at h;change AA (motive:=fun _=>ac) (AA (motive:=fun _=>ac) _ true _) true _=true;rw[f1,f1,af,af];rcases h with (h1 | h2) | h3
   . left;simp only[f4,g5];have ⟨z0,za⟩:=zf a b d e f m h1
     by_cases zi:beq b.tt ls=true
     . simp only[zi,↓reduceIte,za]
     . have z1:b.tt≠ls:=fun he=>zi (beq_eq.mpr he);have hpor':=(p4 _ _ _ _).mp z0;have zb:ls < land a.tt b.tt:=by rcases hpor' with h | h | h | h<;>first | exact absurd h k | exact absurd h o | exact absurd h z1 | exact h
       have zn:ls < b.tt:=lt_of_lt_of_le zb (Gb a.tt b.tt);simp only[zi,i _ _ zn,i _ _ zb,↓reduceIte,ae,za]
   . right;left;simpa only[f4] using (zr a b d e f m h2).2
   . right;right;rw[j] at h3;rw[j,r];exact ih (b::e) (by simpa[be,bd] using m) k o h3
 have zv:∀ a d g e,
   ws=d.reverse++a::(e.reverse++g) ->
   ls≠0->a.tt≠ls->a.tt<=ls->(∀ b ∈ g,b.tt≠ls) ->
   (k6 z z2 p true l sz ls pz ws a a.s1 d g e (lor (b5 d) (b5 e))).any (fun s=>u s.ls s.pz s.ws)=true ->
   M0 ls w a d (f5 g) e (lor (b5 d) (b5 e)) (lor (b3 d) (b3 e))=true:=by
  intro a d g;induction g with
  | nil=>intro _ _ _ _ _ _ h;cases h
  | cons b f ih =>
   intro e m k o ze zd h;have z1:b.tt≠ls:=zd b (by simp);simp only[k6,e9,aq,af] at h;change AA (motive:=fun _=>ac) _ true _=true;rw[f1,af];rcases h with (h1 | h2) | h3
   . exfalso;have hpor':=(p4 _ _ _ _).mp (zf a b d e f m h1).1;have zm:land a.tt b.tt<=ls:=le_trans (Ac a.tt b.tt) ze;rcases hpor' with h | h | h | h<;>first | exact k h | exact o h | exact z1 h | omega
   . left;simp only[f4,g5];have ⟨z0,za⟩:=zr a b d e f m h2;have hpor':=(p4 _ _ _ _).mp z0;have zb:ls < lor a.tt b.tt:=by rcases hpor' with h | h | h | h<;>first | exact absurd h k | exact absurd h o | exact absurd h z1 | exact h
     simp only[i _ _ zb,↓reduceIte,ae,za]
   . right;rw[j] at h3;rw[j,r];exact ih (b::e) (by simpa[be,bd] using m) k o ze (fun x hx=>zd x (by simp[hx])) h3
 have zw:∀ a d g e,
   ws=d.reverse++a::(e.reverse++g) ->
   ls≠0->a.tt≠ls->(∀ b ∈ g,b.tt≠ls) ->
   (k6 z z2 p true l sz ls pz ws a a.s1 d g e (lor (b5 d) (b5 e))).any (fun s=>u s.ls s.pz s.ws)=true ->
   L9 ls q w a d (f5 g) e (lor (b5 d) (b5 e)) (lor (b3 d) (b3 e))=true:=by
  intro a d g;induction g with
  | nil=>intro _ _ _ _ _ h;cases h
  | cons b f ih =>
   intro e m k o zd h;have z1:b.tt≠ls:=zd b (by simp);simp only[k6,e9,aq,af] at h;change AA (motive:=fun _=>ac) (AA (motive:=fun _=>ac) _ true _) true _=true;rw[f1,f1,af,af];rcases h with (h1 | h2) | h3
   . left;simp only[f4,g5];have ⟨z0,za⟩:=zf a b d e f m h1;have hpor':=(p4 _ _ _ _).mp z0;have zb:ls < land a.tt b.tt:=by rcases hpor' with h | h | h | h<;>first | exact absurd h k | exact absurd h o | exact absurd h z1 | exact h
     have zn:ls < b.tt:=lt_of_lt_of_le zb (Gb a.tt b.tt);simp only[i _ _ zn,i _ _ zb,↓reduceIte,ae,za]
   . right;left;simpa only[f4] using (zr a b d e f m h2).2
   . right;right;rw[j] at h3;rw[j,r];exact ih (b::e) (by simpa[be,bd] using m) k o (fun x hx=>zd x (by simp[hx])) h3
 have zl:∀ g d,
   ws=d.reverse++g ->
   (i6 z z2 p true l sz ls pz ws g d (b5 d)).any (fun s=>u s.ls s.pz s.ws)=true ->
   U2 q w (f5 g) d (b5 d) (b3 d)=true:=by
  intro g;induction g with
  | nil=>intro _ _ h;cases h
  | cons a t ih =>
   intro d m h;simp only[i6,e9,aq,af] at h;change AA (motive:=fun _=>ac) _ true _=true;rw[f1,af];rcases h with h1 | h2
   . left;have zg:b5 d=lor (b5 d) (b5 []):=by change b5 d=b5 d|||0;simp
     have zs:b3 d=lor (b3 d) (b3 []):=by change b3 d=b3 d|||0;simp
     rw[zg] at h1;rw[zg,zs];exact zk a d t [] (by simpa using m) h1
   . right;rw[n] at h2;rw[n,v];exact ih (a::d) (by simpa[be,bd] using m) h2
 have zq:∀ g d,
   ws=d.reverse++g ->
   ls≠0 ->
   (i6 z z2 p true l sz ls pz ws g d (b5 d)).any (fun s=>u s.ls s.pz s.ws)=true ->
   U3 ls q w (f5 g) d (b5 d) (b3 d)=true:=by
  intro g;induction g with
  | nil=>intro _ _ _ h;cases h
  | cons a t ih =>
   intro d m k h;simp only[i6,e9,aq,af] at h;change AA (motive:=fun _=>ac) _ true _=true;rw[f1,af];rcases h with h1 | h2
   . left;have zg:b5 d=lor (b5 d) (b5 []):=by change b5 d=b5 d|||0;simp
     have zs:b3 d=lor (b3 d) (b3 []):=by change b3 d=b3 d|||0;simp
     rw[zg] at h1;rw[zg,zs];rw[g5]
     by_cases zj:beq a.tt ls=true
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
   (i6 z z2 p true l sz ls pz ws g d (b5 d)).any (fun s=>u s.ls s.pz s.ws)=true ->
   U4 ls q w (f5 g) d (b5 d) (b3 d)=true:=by
  intro g;induction g with
  | nil=>intro _ _ _ _ h;cases h
  | cons a2 zh ih =>
   intro d m k zd h;have zp:a2.tt≠ls:=zd a2 (by simp);have zc:∀ x ∈ zh,x.tt≠ls:=fun x hx=>zd x (by simp[hx]);simp only[i6,e9,aq,af] at h;change AA (motive:=fun _=>ac) _ true _=true;rw[f1,af];rcases h with h1 | h2
   . left;have zg:b5 d=lor (b5 d) (b5 []):=by change b5 d=b5 d|||0;simp
     have zs:b3 d=lor (b3 d) (b3 []):=by change b3 d=b3 d|||0;simp
     rw[zg] at h1;rw[zg,zs]
     cases zo:ble a2.tt ls
     .
      exact zw a2 d zh [] (by simpa using m) k zp zc h1
     .
      exact zv a2 d zh [] (by simpa using m) k zp (ble_eq.mp zo) zc h1
   . right;rw[n] at h2;rw[n,v];exact ih (a2::d) (by simpa[be,bd] using m) k zc h2
 intro h;rw[g5]
 by_cases h0:beq ls 0=true
 . simp only[h0,↓reduceIte];exact zl ws [] rfl h
 . simp only[h0,ae,↓reduceIte];have k:ls≠0:=fun he=>h0 (beq_eq.mpr he)
   cases ws with
   | nil=>cases h
   | cons a t =>
    change AA (motive:=fun _=>ac) _ _ (beq a.tt ls)=true;rw[g5]
    by_cases zj:beq a.tt ls=true
    . simp only[zj,↓reduceIte];rw[f1,af];simp only[i6,e9,aq,af] at h;rcases h with h1 | h2
      . left;exact zk a [] t [] rfl h1
      . right;have xa:b5 [a]=a.s1:=by change a.s1|||0=a.s1;simp
        have xb:b3 [a]=a.s0:=by change a.s0|||0=a.s0;simp
        have zx:lor 0 a.s1=b5 [a]:=by change 0|||a.s1=a.s1|||0;simp
        have zu:a.tt ∉ t.map J.tt:=(bf.mp zy).1
        have zc:∀ x ∈ t,x.tt≠ls:=fun x hx he =>
         zu (az.mpr ⟨x,hx,he.trans (beq_eq.mp zj).symm⟩)
        rw[zx] at h2;rw[<- xa,<- xb];exact zt t [a] rfl k zc h2
    . simp only[zj,ae,↓reduceIte];exact zq (a::t) [] rfl k h
lemma R6 (ck:J->ac) (ls:ℕ)
  (n o:J->ac->J->ac->ℕ->ℕ->W J->W J->d8->ℕ->ac)
  (fAnd fOr:J->J->ℕ->ℕ->ℕ->ℕ->W J->W J->e8->ℕ->ac)
  (hA:∀ a b f d e h tt,
   n a (ck a) b (ck b) f (b5 h) d e (f6 ck h) tt =
   fAnd a b f (b5 h) (lor (b3 d) (b3 e)) (b3 h) d e (f5 h) tt)
  (hO:∀ a b f d e h tt,
   o a (ck a) b (ck b) f (b5 h) d e (f6 ck h) tt =
   fOr a b f (b5 h) (lor (b3 d) (b3 e)) (b3 h) d e (f5 h) tt)
  (ws:W J) :
  x4 ls n o (f6 ck ws)=B2 ls fAnd fOr (f5 ws):=by
 have m:∀ (x:J) (xs:W J),lor (b3 xs) x.s0=b3 (x::xs):=fun x xs=>by
  change b3 xs|||x.s0=x.s0|||b3 xs;exact bl _ _
 have k:∀ (d e:W J) (b:J),lor (lor (b3 d) (b3 e)) b.s0=lor (b3 d) (b3 (b::e)):=fun d e b=>by
  change (b3 d|||b3 e)|||b.s0=b3 d|||(b.s0|||b3 e);rw[bk,bl (b3 e) b.s0]
 have w:∀ d:W J,b3 d=lor (b3 d) (b3 []):=fun d=>by change b3 d=b3 d|||0;simp
 have z0:∀ a:J,a.s0=b3 [a]:=fun a=>by change a.s0=a.s0|||0;simp
 let iF (a:J) (ka:ac) (d:W J) (g:d8):=d8.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
  (fun b kb j h ih e f=>AA (AA (ih (b::e) (lor f b.s1)) true (o a ka b kb f j d e h (lor a.tt b.tt))) true (n a ka b kb f j d e h (land a.tt b.tt))) g
 let iL (a:J) (ka:ac) (d:W J) (g:d8):=d8.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
  (fun b kb j h ih e f=>AA (ih (b::e) (lor f b.s1)) true (AA (let tt:=lor a.tt b.tt;AA (o a ka b kb f j d e h tt) false (ble tt ls)) (AA (o a ka b kb f j d e h (lor a.tt b.tt)) true (n a ka b kb f j d e h (land a.tt b.tt))) (beq b.tt ls))) g
 let iG (a:J) (ka:ac) (d:W J) (g:d8):=d8.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
  (fun b kb j h ih e f=>AA (AA (ih (b::e) (lor f b.s1)) true (o a ka b kb f j d e h (lor a.tt b.tt))) true (AA (AA (let tt:=land a.tt b.tt;AA (n a ka b kb f j d e h tt) false (ble tt ls)) false (ble b.tt ls)) (n a ka b kb f j d e h (land a.tt b.tt)) (beq b.tt ls))) g
 let iLN (a:J) (ka:ac) (d:W J) (g:d8):=d8.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
  (fun b kb j h ih e f=>AA (ih (b::e) (lor f b.s1)) true (let tt:=lor a.tt b.tt;AA (o a ka b kb f j d e h tt) false (ble tt ls))) g
 let iGN (a:J) (ka:ac) (d:W J) (g:d8):=d8.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
  (fun b kb j h ih e f=>AA (AA (ih (b::e) (lor f b.s1)) true (o a ka b kb f j d e h (lor a.tt b.tt))) true (AA (let tt:=land a.tt b.tt;AA (n a ka b kb f j d e h tt) false (ble tt ls)) false (ble b.tt ls))) g
 have q:∀ a d g e f,iF a (ck a) d (f6 ck g) e f=I4 fAnd fOr a d (f5 g) e f (lor (b3 d) (b3 e)):=by
  intro a d g;induction g with | nil=>intro _ _;rfl | cons b h ih=>intro e f;dsimp only[iF,f6,f5,I4] at ih ⊢;rw[hA,hO,k,ih (b::e) (lor f b.s1)];rfl
 have y:∀ a d g e f,iL a (ck a) d (f6 ck g) e f=P4 ls fAnd fOr a d (f5 g) e f (lor (b3 d) (b3 e)):=by
  intro a d g;induction g with | nil=>intro _ _;rfl | cons b h ih=>intro e f;dsimp only[iL,f6,f5,P4] at ih ⊢;rw[hA,hO,k,ih (b::e) (lor f b.s1)];rfl
 have z:∀ a d g e f,iG a (ck a) d (f6 ck g) e f=P3 ls fAnd fOr a d (f5 g) e f (lor (b3 d) (b3 e)):=by
  intro a d g;induction g with | nil=>intro _ _;rfl | cons b h ih=>intro e f;dsimp only[iG,f6,f5,P3] at ih ⊢;rw[hA,hO,k,ih (b::e) (lor f b.s1)];rfl
 have u:∀ a d g e f,iLN a (ck a) d (f6 ck g) e f=M0 ls fOr a d (f5 g) e f (lor (b3 d) (b3 e)):=by
  intro a d g;induction g with | nil=>intro _ _;rfl | cons b h ih=>intro e f;dsimp only[iLN,f6,f5,M0] at ih ⊢;rw[hO,k,ih (b::e) (lor f b.s1)];rfl
 have v:∀ a d g e f,iGN a (ck a) d (f6 ck g) e f=L9 ls fAnd fOr a d (f5 g) e f (lor (b3 d) (b3 e)):=by
  intro a d g;induction g with | nil=>intro _ _;rfl | cons b h ih=>intro e f;dsimp only[iGN,f6,f5,L9] at ih ⊢;rw[hA,hO,k,ih (b::e) (lor f b.s1)];rfl
 have t:∀ g d i,d8.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false) (fun a ka _ l ih d i=>AA (ih (a::d) (lor i a.s1)) true (iF a ka d l [] i)) (f6 ck g) d i=U2 fAnd fOr (f5 g) d i (b3 d):=by
  intro g;induction g with | nil=>intro _ _;rfl | cons a l ih=>intro d i;dsimp only[f6,f5,U2];rw[q,m,<- w d,ih (a::d) (lor i a.s1)]
 have s:∀ g d i,d8.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false) (fun a ka _ l ih d i=>AA (ih (a::d) (lor i a.s1)) true (AA (AA (iG a ka d l [] i) (iL a ka d l [] i) (ble a.tt ls)) (iF a ka d l [] i) (beq a.tt ls))) (f6 ck g) d i=U3 ls fAnd fOr (f5 g) d i (b3 d):=by
  intro g;induction g with | nil=>intro _ _;rfl | cons a l ih=>intro d i;dsimp only[f6,f5,U3];rw[z,y,q,m,<- w d,ih (a::d) (lor i a.s1)]
 have r:∀ g d i,d8.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false) (fun a2 ka2 _ p ih d i=>AA (ih (a2::d) (lor i a2.s1)) true (AA (iGN a2 ka2 d p [] i) (iLN a2 ka2 d p [] i) (ble a2.tt ls))) (f6 ck g) d i=U4 ls fAnd fOr (f5 g) d i (b3 d):=by
  intro g;induction g with | nil=>intro _ _;rfl | cons a2 p ih=>intro d i;dsimp only[f6,f5,U4];rw[v,u,m,<- w d,ih (a2::d) (lor i a2.s1)]
 unfold x4 B2;dsimp only
 cases beq ls 0
 . cases ws with
   | nil=>rfl
   | cons a l=>change AA (motive:=fun _=>ac) _ _ (beq a.tt ls)=_;have hF:=q a [] l [] 0;dsimp only[iF] at hF;rw[s (a::l) [] 0,r l [a] a.s1,hF,<- z0 a];rfl
 . exact t ws [] 0
lemma C3 (j e d pz:ℕ) (h:ℕ->ℕ->W J->ac) (ws:W J)
  (a b:J) (i f:ℕ) (k l:W J) (g:d8) (tt:ℕ) :
  E7 j e d pz h ws a b i f k l g tt =
  p8 j e d pz false h ws a false b false i f k l g tt:=by
 unfold E7 p8;dsimp only
 cases beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) e) e <;>
 cases beq (lor (lor i f) (xor (land a.lo b.lo) (land a.hi b.hi))) j<;>simp[g5]
lemma C4 (i k e d pz:ℕ) (h:ℕ->ℕ->W J->ac) (ws:W J)
  (a b:J) (j f:ℕ) (l m:W J) (g:d8) (tt:ℕ) :
  F0 i k e d pz h ws a b j f l m g tt =
  p9 i k e d pz false h ws a false b false j f l m g tt:=by
 unfold F0 p9;dsimp only
 cases beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) e) e <;>
 cases beq (lor (lor j f) (xor (lor a.lo b.lo) (lor a.hi b.hi))) k<;>simp[g5]
lemma F2 (l e d pz:ℕ) (h:ℕ->ℕ->W J->ac) (ws:W J)
  (a:J) (ka:ac) (b:J) (kb:ac) (j f:ℕ) (i k:W J) (g:d8) (tt:ℕ) :
  Bf l e d pz h ws a ka b kb j f i k g tt =
  p8 l e d pz false h ws a ka b kb j f i k g tt:=by
 unfold Bf
 cases ka<;>cases kb
 . exact C3 ..
 . simp[R7,p8,g5]
 . simp[R7,p8,g5]
 . rfl
lemma F4 (i m e d pz:ℕ) (h:ℕ->ℕ->W J->ac) (ws:W J)
  (a:J) (ka:ac) (b:J) (kb:ac) (k f:ℕ) (j l:W J) (g:d8) (tt:ℕ) :
  Bj i m e d pz h ws a ka b kb k f j l g tt =
  p9 i m e d pz false h ws a ka b kb k f j l g tt:=by
 unfold Bj
 cases ka<;>cases kb
 . exact C4 ..
 . simp[R8,p9,g5]
 . simp[R8,p9,g5]
 . rfl
lemma Fy (g h e d ls pz:ℕ) (f:ℕ->ℕ->W J->ac) (ws:W J) (l1:d8) :
  Ah g h e d ls pz f ws l1 =
  x4 ls (fun a _ b _=>E7 h e d pz f ws a b)
         (fun a _ b _=>F0 g h e d pz f ws a b) l1:=by
 unfold Ah x4;rfl
lemma Z1 {m e d pz:ℕ} {w0:ac} {i:ℕ->ℕ->W J->ac} {ws:W J}
  {a:J} {ka:ac} {b:J} {kb:ac} {k f:ℕ} {j l:W J} {g:d8} {tt:ℕ} :
  p8 m e d pz w0 i ws a false b false k f j l g tt=true ->
  p8 m e d pz w0 i ws a ka b kb k f j l g tt=true:=by
 unfold p8;dsimp only
 cases beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) e) e
 . intro h;cases h
 . cases ka<;>cases kb<;>cases w0<;>simp[g5]<;>tauto
lemma Z2 {j n e d pz:ℕ} {w0:ac} {i:ℕ->ℕ->W J->ac} {ws:W J}
  {a:J} {ka:ac} {b:J} {kb:ac} {l f:ℕ} {k m:W J} {g:d8} {tt:ℕ} :
  p9 j n e d pz w0 i ws a false b false l f k m g tt=true ->
  p9 j n e d pz w0 i ws a ka b kb l f k m g tt=true:=by
 unfold p9;dsimp only
 cases beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) e) e
 . intro h;cases h
 . cases ka<;>cases kb<;>cases w0<;>simp[g5]<;>tauto
abbrev e5 (guard:ℕ) (isOr:ac) (a b:J):J :=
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
abbrev A9 (cell m60 guard maxNext sz pz:ℕ) (next:ℕ->ℕ->W J->ac) (ws:W J) (isOr:ac) (a b:J) (pre mid post:W J):ac :=
 i2 (sub pz (if isOr then lor (land a.b b.nc) (land b.b a.nc) else lor (land a.a b.nc) (land b.a a.nc))) fun pz0 =>
  AA false
   (i2 (if isOr then lor a.lo b.lo else land a.lo b.lo) fun zlo =>
    i2 (if isOr then lor a.hi b.hi else land a.hi b.hi) fun zhi =>
    i2 (xor zlo zhi) fun zs1 =>
    i2 (lor (lor (lor (b5 pre) (b5 mid)) (b5 post)) zs1) fun baseZ =>
     let tt:=if isOr then lor a.tt b.tt else land a.tt b.tt
     let mkC (k:J->W J->ac):ac :=
      AA false (i2 (land zlo zs1) fun zs0=>i2 (xor zs1 zs0) fun za0=>AA (j1 (shiftRight guard 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>i7 mid (l7 (f5 post)) fun m=>i7 pre m fun r=>k nw r) (j2 (shiftRight guard 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>i7 mid (l7 (f5 post)) fun m=>i7 pre m fun r=>k nw r) isOr) (AA (n7 tt ws) (n8 cell tt ws) isOr)
     AA (AA (AA (i2 (sub (sub pz0 a.c) b.c) fun pzab=>AA false (mkC fun nw r=>AA (next tt pzab (nw::a::b::r)) (AA false (next tt pzab (nw::a::b::r)) (l5 m60 (nw::a::b::r))) (beq (succ (succ sz)) maxNext)) (beq (land pzab guard) guard)) true (AA false (i2 (sub pz0 b.c) fun pzb=>AA false (mkC fun nw r=>next tt pzb (nw::b::r)) (beq (land pzb guard) guard)) (beq (lor baseZ b.s1) m60))) true (AA false (i2 (sub pz0 a.c) fun pza=>AA false (mkC fun nw r=>next tt pza (nw::a::r)) (beq (land pza guard) guard)) (beq (lor baseZ a.s1) m60))) true (AA false (mkC fun nw r=>next tt pz0 (nw::r)) (beq baseZ m60)))
   (beq (land pz0 guard) guard)
lemma cG (m j d e sz ls pz:ℕ) (l:ℕ->ℕ->W J->ac) (ws:W J)
  (zk:succ sz=e) :
  G2 m j d (shiftRight d 5) (b3 ws) ls pz l ws (f6 (fun _=>false) ws)=true ->
   (i6 m j d true e sz ls pz ws ws [] 0).any (fun s=>l s.ls s.pz s.ws)=true:=by
 have zb:ble (sub sz 1) e=true:=ble_eq.mpr (by change sz - 1<=e;omega);have za:ble sz e=true:=ble_eq.mpr (by omega);have z2:ble (succ sz) e=true:=ble_eq.mpr (by omega);have ze:beq sz e=false:=by cases h:beq sz e with | false=>rfl | true=>have:=beq_eq.mp h;omega
 have zd:beq (succ sz) e=true:=beq_eq.mpr zk;have zc:beq (succ (succ sz)) e=false:=by cases h:beq (succ (succ sz)) e with | false=>rfl | true=>have:=beq_eq.mp h;omega
 have v:∀ (ck':J->ac) (q:ac) a b g i f,
   ws=g.reverse++a::(i.reverse++b::f) ->
   i5 ls a.tt b.tt (if q then lor a.tt b.tt else land a.tt b.tt)=true ->
   (if q then p9 m j d (shiftRight d 5) pz (beq (b3 ws) j) l ws
    a (beq (land (sub pz a.c) d) d) b (beq (land (sub pz b.c) d) d)
    (lor (b5 g) (b5 i)) (b5 f) g i (f6 ck' f) (lor a.tt b.tt)
    else p8 j d (shiftRight d 5) pz (beq (b3 ws) j) l ws
    a (beq (land (sub pz a.c) d) d) b (beq (land (sub pz b.c) d) d)
    (lor (b5 g) (b5 i)) (b5 f) g i (f6 ck' f) (land a.tt b.tt))=true ->
   (j9 m j d true e sz ls pz ws a b a.s1 b.s1 (lor (b5 g) (b5 i)) (e7 g i f) f q).any (fun s=>l s.ls s.pz s.ws)=true:=by
  intro ck' q a b g i f t o h
  cases q<;>(
   simp only[p8,p9,ae,↓reduceIte] at o h;obtain ⟨zl,h⟩:=g1 h;rw[f1,f1,f1,af,af,af] at h;unfold j9
   simp only[ae,↓reduceIte,o,zl,ai,zb,za,z2,ze,zd,zc,
    aj,ak,an,ao,ap,
    j7]
   rcases h with h1 | h2 | h3 | h4
   . obtain ⟨hb,h1⟩:=g1 h1
     first | unfold K5 at h1 | unfold K8 at h1
     obtain ⟨hf,h1⟩:=g1 h1;simp only[j7] at hb
     (first | unfold j1 at h1 | unfold j2 at h1)
     simp only[k7,m7] at h1;simp only[hf,ai,ae,↓reduceIte,aq,m1,m2,af];left;left;left;exact ag.mpr ⟨hb,h1⟩
   . obtain ⟨_,h2⟩:=g1 h2;obtain ⟨hb,h2⟩:=g1 h2;simp only[j7] at hb
     first | unfold C7 at h2 | unfold C8 at h2
     obtain ⟨zh,h2⟩:=g1 h2;obtain ⟨u,h2⟩:=g1 h2;simp only[j7] at u;obtain ⟨r,h2⟩:=g1 h2;obtain ⟨hf,h2⟩:=g1 h2
     (first | unfold j1 at h2 | unfold j2 at h2);simp only[k7,m7] at h2
     simp only[hf,ai,ae,↓reduceIte,aq,m1,m2,af]
     first
     | (have hd:=A4 j (e5 d false a b) a g i (f6 ck' f);simp only[e5,ae,↓reduceIte,m7] at hd;rw[hd] at r)
     | (have hd:=A4 j (e5 d true a b) a g i (f6 ck' f);simp only[e5,↓reduceIte,m7] at hd;rw[hd] at r)
     left;left;right;exact ag.mpr ⟨ag.mpr ⟨ag.mpr ⟨zh,hb⟩,u⟩,ag.mpr ⟨r,h2⟩⟩
   . obtain ⟨_,h3⟩:=g1 h3;obtain ⟨hb,h3⟩:=g1 h3;simp only[j7] at hb
     first | unfold C7 at h3 | unfold C8 at h3
     obtain ⟨zg,h3⟩:=g1 h3;obtain ⟨u,h3⟩:=g1 h3;simp only[j7] at u;obtain ⟨r,h3⟩:=g1 h3;obtain ⟨hf,h3⟩:=g1 h3
     (first | unfold j1 at h3 | unfold j2 at h3);simp only[k7,m7] at h3
     simp only[hf,ai,ae,↓reduceIte,aq,m1,m2,af]
     first
     | (have hd:=A4 j (e5 d false a b) b g i (f6 ck' f);simp only[e5,ae,↓reduceIte,m7] at hd;rw[hd] at r)
     | (have hd:=A4 j (e5 d true a b) b g i (f6 ck' f);simp only[e5,↓reduceIte,m7] at hd;rw[hd] at r)
     left;right;exact ag.mpr ⟨ag.mpr ⟨ag.mpr ⟨zg,hb⟩,u⟩,ag.mpr ⟨r,h3⟩⟩
   . obtain ⟨zf,h4⟩:=g1 h4;have z1:b3 ws=j:=beq_eq.mp zf
     first | unfold An at h4 | unfold Aq at h4
     obtain ⟨z0,h4⟩:=g1 h4;obtain ⟨y,h4⟩:=g1 h4;obtain ⟨hf,h4⟩:=g1 h4
     conv at y=>arg 1;arg 1;rw[<- z1]
     (first | unfold j1 at h4 | unfold j2 at h4);simp only[k7,m7] at h4
     simp only[hf,ai,ae,↓reduceIte,aq,m1,m2,af]
     first
     | (have hc:=(Q9 (e5 d false a b) a b g i f).symm;simp only[e5,ae,↓reduceIte] at hc;rw[<- t] at hc;rw[hc] at y)
     | (have hc:=(Q9 (e5 d true a b) a b g i f).symm;simp only[e5,↓reduceIte] at hc;rw[<- t] at hc;rw[hc] at y)
     right;exact ag.mpr ⟨z0,ag.mpr ⟨y,h4⟩⟩)
 let ck (w:J):=beq (land (sub pz w.c) d) d
 have x:∀ (ck':J->ac) (fA fO:J->ac->J->ac->ℕ->ℕ->W J->W J->d8->ℕ->ac),
   (∀ a b p k g i f tt,fA a (ck' a) b (ck' b) p k g i f tt=true->p8 j d (shiftRight d 5) pz (beq (b3 ws) j) l ws a (ck a) b (ck b) p k g i f tt=true) ->
   (∀ a b p k g i f tt,fO a (ck' a) b (ck' b) p k g i f tt=true->p9 m j d (shiftRight d 5) pz (beq (b3 ws) j) l ws a (ck a) b (ck b) p k g i f tt=true) ->
   x4 ls fA fO (f6 ck' ws)=true ->
    (i6 m j d true e sz ls pz ws ws [] 0).any (fun s=>l s.ls s.pz s.ws)=true:=by
  intro ck' fA fO zn zm z
  rw[R6 ck' ls fA fO
   (fun a b p k _ _ g i f tt=>fA a (ck' a) b (ck' b) p k g i (f6 ck' (l7 f)) tt)
   (fun a b p k _ _ g i f tt=>fO a (ck' a) b (ck' b) p k g i (f6 ck' (l7 f)) tt)
   (fun _ _ _ _ _ _ _=>by simp only[j3])
   (fun _ _ _ _ _ _ _=>by simp only[j3]) ws] at z
  exact S2 m j d e sz ls pz l ws _ _
   (fun a b g i f t o h=>v ck' false a b g i f t o (by simpa only[j3,ae,↓reduceIte] using zn a b _ _ g i _ _ h))
   (fun a b g i f t o h=>v ck' true a b g i f t o (by simpa only[j3,↓reduceIte] using zm a b _ _ g i _ _ h)) z
 unfold G2
 cases n:beq (b3 ws) j
 . rw[v9];dsimp only;rw[Gp]
   cases ws.filter (fun w=>!m8 (xor j (0|||(0&&&f7 ws)|||e6 ws)) w) with
   | nil =>
    rw[T1];exact x ck _ _ (fun _ _ _ _ _ _ _ _=>by rw[n,F2];exact id) (fun _ _ _ _ _ _ _ _=>by rw[n,F4];exact id)
   | cons u1 zj =>
    cases zj with
    | nil =>
     exact x (fun _=>false) _ _
      (fun a b _ _ _ _ _ _ h=>by rw[n];cases ha:beq a.tt u1.tt<;>cases hb:beq b.tt u1.tt<;>simp only[ha,hb] at h<;>first | (rw[F2] at h;exact h) | (rw[C3] at h;exact Z1 h))
      (fun a b _ _ _ _ _ _ h=>by rw[n];cases ha:beq a.tt u1.tt<;>cases hb:beq b.tt u1.tt<;>simp only[ha,hb] at h<;>first | (rw[F4] at h;exact h) | (rw[C4] at h;exact Z2 h))
    | cons u2 zi =>
     cases zi with
     | nil =>
      exact x (fun _=>false) _ _
       (fun a b _ _ _ _ _ _ h=>by rw[n];cases ha:beq a.tt u1.tt<;>cases hb:beq b.tt u2.tt<;>simp only[ha,hb] at h<;>first | (rw[F2] at h;exact h) | (rw[C3] at h;exact Z1 h))
       (fun a b _ _ _ _ _ _ h=>by rw[n];cases ha:beq a.tt u1.tt<;>cases hb:beq b.tt u2.tt<;>simp only[ha,hb] at h<;>first | (rw[F4] at h;exact h) | (rw[C4] at h;exact Z2 h))
     | cons u3 tl3 =>
      rw[Fy];exact x (fun _=>false) _ _ (fun _ _ _ _ _ _ _ _ h=>by rw[n];rw[C3] at h;exact Z1 h) (fun _ _ _ _ _ _ _ _ h=>by rw[n];rw[C4] at h;exact Z2 h)
 . rw[T1];exact x ck _ _ (fun _ _ _ _ _ _ _ _=>by rw[n];exact id) (fun _ _ _ _ _ _ _ _=>by rw[n];exact id)
lemma cF (l j e d ls pz:ℕ) (k:ℕ->ℕ->W J->ac) (ws:W J) :
  L4 l j e (shiftRight e 5) (b3 ws) ls pz k ws (f6 (fun _=>false) ws)=true ->
   (i6 l j e true d d ls pz ws ws [] 0).any (fun s=>k s.ls s.pz s.ws)=true:=by
 have u:ble (sub d 1) d=true:=ble_eq.mpr (by change d - 1<=d;omega);have t:ble d d=true:=ble_eq.mpr (le_refl _);have r:ble (succ d) d=false:=by cases h:ble (succ d) d with | false=>rfl | true=>have:=ble_eq.mp h;omega
 have w:beq d d=true:=beq_eq.mpr rfl;have v:beq (succ d) d=false:=by cases h:beq (succ d) d with | false=>rfl | true=>have:=beq_eq.mp h;omega
 unfold L4
 cases beq (b3 ws) j
 . intro x
   rw[R6 (fun _=>false) ls _ _
    (fun a b y p _ _ g i f tt=>J3 j e (shiftRight e 5) pz k ws a b y p g i (f6 (fun _=>false) (l7 f)) tt)
    (fun a b y p _ _ g i f tt=>J5 l j e (shiftRight e 5) pz k ws a b y p g i (f6 (fun _=>false) (l7 f)) tt)
    (fun _ _ _ _ _ _ _=>by simp only[j3])
    (fun _ _ _ _ _ _ _=>by simp only[j3]) ws] at x
   refine S2 l j e d d ls pz k ws _ _ ?_ ?_ x
   all_goals (
    intro a b g i f _ q h;dsimp only[J3,J5] at h;simp only[j3] at h;obtain ⟨hb,h⟩:=g1 h;obtain ⟨z,h⟩:=g1 h;obtain ⟨m,h⟩:=g1 h;obtain ⟨n,h⟩:=g1 h;obtain ⟨hf,h⟩:=g1 h;simp only[j7] at hb m;rw[f1] at m
    (first | unfold j1 at h | unfold j2 at h);simp only[k7,m7] at h
    unfold j9
    simp only[ae,↓reduceIte,q,z,hf,ai,u,t,r,w,v,
     aj,ak,al,an,ao,ap,
     j7,aq,bc,m1,m2,af,bq]
    first
    | (have hd:=Q4 j (e5 e false a b) g i (f6 (fun _=>false) f);simp only[e5,ae,↓reduceIte,m7] at hd;rw[hd] at n)
    | (have hd:=Q4 j (e5 e true a b) g i (f6 (fun _=>false) f);simp only[e5,↓reduceIte,m7] at hd;rw[hd] at n)
    left;left;exact ag.mpr ⟨ag.mpr ⟨hb,m⟩,ag.mpr ⟨n,h⟩⟩)
 . rw[T6];unfold Ba;refine S2 l j e d d ls pz k ws _ _ ?_ ?_
   all_goals (
    intro a b g i f _ q h;dsimp only at h;obtain ⟨z,h⟩:=g1 h;rw[f1,af] at h;unfold j9
    simp only[ae,↓reduceIte,q,z,ai,u,t,r,w,v,
     aj,ak,al,an,ao,ap,
     j7]
    rcases h with h1 | z2
    . obtain ⟨hb,h1⟩:=g1 h1;simp only[j7] at hb;obtain ⟨m,h1⟩:=g1 h1;simp only[j7] at m;obtain ⟨n,h1⟩:=g1 h1;obtain ⟨hf,h1⟩:=g1 h1
      (first | unfold j1 at h1 | unfold j2 at h1);simp only[k7,j3] at h1
      simp only[hf,ai,ae,↓reduceIte,aq,bc,m1,m2,af,bq]
      first
      | (have hd:=R2 j (e5 e false a b) g i (f5 f);simp only[e5,ae,↓reduceIte,j3] at hd;rw[hd] at n)
      | (have hd:=R2 j (e5 e true a b) g i (f5 f);simp only[e5,↓reduceIte,j3] at hd;rw[hd] at n)
      rw[f1] at m;left;left;exact ag.mpr ⟨ag.mpr ⟨hb,m⟩,ag.mpr ⟨n,h1⟩⟩
    . rw[f1,af] at z2;rcases z2 with h2 | h3
      . obtain ⟨o,h2⟩:=g1 h2;obtain ⟨z1,h2⟩:=g1 h2;obtain ⟨hf,h2⟩:=g1 h2
        (first | unfold j1 at h2 | unfold j2 at h2);simp only[k7,j3] at h2
        simp only[hf,ai,ae,↓reduceIte,aq,bc,m1,m2,af,bq]
        first
        | (have hc:=(A5 (e5 e false a b) a g i f).symm;simp only[e5,ae,↓reduceIte] at hc;rw[hc] at o)
        | (have hc:=(A5 (e5 e true a b) a g i f).symm;simp only[e5,↓reduceIte] at hc;rw[hc] at o)
        left;right;exact ag.mpr ⟨z1,ag.mpr ⟨o,h2⟩⟩
      . obtain ⟨o,h3⟩:=g1 h3;obtain ⟨z0,h3⟩:=g1 h3;obtain ⟨hf,h3⟩:=g1 h3
        (first | unfold j1 at h3 | unfold j2 at h3);simp only[k7,j3] at h3
        simp only[hf,ai,ae,↓reduceIte,aq,bc,m1,m2,af,bq]
        first
        | (have hc:=(A5 (e5 e false a b) b g i f).symm;simp only[e5,ae,↓reduceIte] at hc;rw[hc] at o)
        | (have hc:=(A5 (e5 e true a b) b g i f).symm;simp only[e5,↓reduceIte] at hc;rw[hc] at o)
        right;exact ag.mpr ⟨z0,ag.mpr ⟨o,h3⟩⟩)
lemma cH (m n f d sz ls pz:ℕ) (k:ℕ->ℕ->W J->ac) (ws:W J)
  (hsz:succ sz < d) :
  L6 m n f (shiftRight f 5) ls pz (beq (succ (succ sz)) d) k ws (f5 ws)=true ->
   (i6 m n f true d sz ls pz ws ws [] 0).any (fun s=>k s.ls s.pz s.ws)=true:=by
 have u:ble (sub sz 1) d=true:=ble_eq.mpr (by change sz - 1<=d;omega);have t:ble sz d=true:=ble_eq.mpr (by omega);have r:ble (succ sz) d=true:=ble_eq.mpr (by omega);have w:beq sz d=false:=by cases h:beq sz d with | false=>rfl | true=>have:=beq_eq.mp h;omega
 have v:beq (succ sz) d=false:=by cases h:beq (succ sz) d with | false=>rfl | true=>have:=beq_eq.mp h;omega
 have o:∀ (l:ac) a b i j e,
   ws=i.reverse++a::(j.reverse++b::e) ->
   i5 ls a.tt b.tt (if l then lor a.tt b.tt else land a.tt b.tt)=true ->
   A9 m n f d sz pz k ws l a b i j e=true ->
   (j9 m n f true d sz ls pz ws a b a.s1 b.s1 (lor (b5 i) (b5 j)) (e7 i j e) e l).any (fun s=>k s.ls s.pz s.ws)=true:=by
  intro l a b i j e _ g h
  cases l<;>(
   simp only[A9,ae,↓reduceIte] at g h;rw[f4] at h;obtain ⟨z,h⟩:=g1 h;rw[f4,f4,f4,f4,f1,f1,f1,af,af,af] at h;unfold j9
   simp only[ae,↓reduceIte,g,z,ai,u,t,r,w,v,
    aj,ak,an,ao,ap,
    j7]
   rcases h with h1 | h2 | h3 | h4
   . obtain ⟨hb,h1⟩:=g1 h1;obtain ⟨hf,h1⟩:=g1 h1;simp only[j7] at hb;rw[f4,f4] at h1;(first | unfold j1 at h1 | unfold j2 at h1);simp only[k7,j3] at h1;simp only[hf,ai,ae,↓reduceIte,aq,m1,m2,af];left;left;left;exact ag.mpr ⟨hb,h1⟩
   . obtain ⟨hb,h2⟩:=g1 h2;simp only[j7] at hb;rw[f4] at h2;obtain ⟨y,h2⟩:=g1 h2;obtain ⟨hf,h2⟩:=g1 h2;rw[f4,f4] at h2;(first | unfold j1 at h2 | unfold j2 at h2);simp only[k7,j3] at h2;simp only[hf,ai,ae,↓reduceIte,aq,m1,m2,af];left;left;right;exact ag.mpr ⟨ag.mpr ⟨y,hb⟩,h2⟩
   . obtain ⟨hb,h3⟩:=g1 h3;simp only[j7] at hb;rw[f4] at h3;obtain ⟨x,h3⟩:=g1 h3;obtain ⟨hf,h3⟩:=g1 h3;rw[f4,f4] at h3;(first | unfold j1 at h3 | unfold j2 at h3);simp only[k7,j3] at h3;simp only[hf,ai,ae,↓reduceIte,aq,m1,m2,af];left;right;exact ag.mpr ⟨ag.mpr ⟨x,hb⟩,h3⟩
   . rw[f4] at h4;obtain ⟨q,h4⟩:=g1 h4;obtain ⟨hf,h4⟩:=g1 h4;rw[f4,f4] at h4;(first | unfold j1 at h4 | unfold j2 at h4);simp only[k7,j3] at h4;simp only[hf,ai,ae,↓reduceIte,aq,m1,m2,af];right;rw[ah];refine ⟨q,?_⟩
     cases hc:beq (succ (succ sz)) d
     . simp only[hc,ae,↓reduceIte] at h4 ⊢;exact h4
     . simp only[hc,↓reduceIte] at h4 ⊢;obtain ⟨z0,h4⟩:=g1 h4;exact ag.mpr ⟨z0,h4⟩)
 unfold L6
 exact S2 m n f d sz ls pz k ws _ _
  (fun a b i j e p g h=>o false a b i j e p g (by simpa only[A9,f4,ae,↓reduceIte] using h))
  (fun a b i j e p g h=>o true a b i j e p g (by simpa only[A9,f4,↓reduceIte] using h))
lemma bV (f i m g e k2:ℕ) (p:ac×i3) :
  k4 f i m g e (succ (succ (succ k2))) p.1 p.2.ls p.2.pz p.2.ws=true ->
   (w4 i p.2.ws||(t9 f g e (succ (succ k2)) p).any
    (fun q=>k4 f i m g e (succ (succ k2)) q.1 q.2.ls q.2.pz q.2.ws))=true:=by
 cases s:p.1
 . unfold k4 t9;simp only[s,ae,↓reduceIte,aj,an,R5];unfold T2;simp only[f1,T5,m5,af];intro h;rcases h with hg | d
   . exact inl hg
   . right;obtain ⟨r,d⟩:=g1 d;obtain ⟨o,d⟩:=g1 d;simp only[o,↓reduceIte,AN,bs]
     cases n:beq (h7 p.2.ws) (succ (succ (succ (succ k2))))
     . rw[n] at d
       have w:h7 p.2.ws<=succ (succ (succ k2)):=by
        have h1:=ble_eq.mp r
        have hne:h7 p.2.ws≠succ (succ (succ (succ k2))):=fun he=>by
         rw[beq_eq.mpr he] at n;cases n
        omega
       rw[Gi f g e (succ (succ (succ k2))) (h7 p.2.ws) p.2.ls p.2.pz _ p.2.ws w] at d;exact d
     . rw[n] at d;rw[beq_eq.mp n];rw[R9 f g e (succ (succ (succ k2))) p.2.ls p.2.pz _ p.2.ws] at d;exact d
 . unfold k4 t9;simp only[s,↓reduceIte,ai,ao,R5];unfold T7;simp only[f1,T5,T6,Go,m5,af];intro h;rcases h with hg | d
   . exact inl hg
   . right;obtain ⟨r,d⟩:=g1 d;have hle_all:h7 p.2.ws<=succ (succ (succ (succ k2))):=ble_eq.mp r
     cases j:beq (h7 p.2.ws) (succ (succ (succ (succ k2))))
     . rw[j] at d;simp only[↓reduceIte,ae,aq,AN,bs,af]
       have hneT:h7 p.2.ws≠succ (succ (succ (succ k2))):=fun he=>by
        rw[beq_eq.mpr he] at j;cases j
       cases l:beq (h7 p.2.ws) (succ (succ (succ k2)))
       . rw[l] at d
         have hne0:h7 p.2.ws≠succ (succ (succ k2)):=fun he=>by
          rw[beq_eq.mpr he] at l;cases l
         cases k:beq (succ (h7 p.2.ws)) (succ (succ (succ k2)))
         . rw[k] at d;rw[af] at d
           have hne1:succ (h7 p.2.ws)≠succ (succ (succ k2)):=fun he=>by
            rw[beq_eq.mpr he] at k;cases k
           have v:succ (h7 p.2.ws) < succ (succ (succ k2)):=by omega
           rcases d with hb | hu
           . left;exact cH f g e (succ (succ (succ k2))) (h7 p.2.ws) p.2.ls p.2.pz _ p.2.ws v hb
           . right;exact Al f g e (c9 false p.2.ws) (succ (succ (succ k2))) (h7 p.2.ws) p.2.ls p.2.pz true _ p.2.ws (by omega) (ble_eq.mpr (by omega)).symm p.2.ws [] hu
         . rw[k] at d;rw[af] at d;have t:succ (h7 p.2.ws)=succ (succ (succ k2)):=beq_eq.mp k;rcases d with hb | hu
           . left;exact cG f g e (succ (succ (succ k2))) (h7 p.2.ws) p.2.ls p.2.pz _ p.2.ws t (by simpa[m5] using hb)
           . right;exact Al f g e (c9 false p.2.ws) (succ (succ (succ k2))) (h7 p.2.ws) p.2.ls p.2.pz true _ p.2.ws (by omega) (ble_eq.mpr (by omega)).symm p.2.ws [] hu
       . rw[l] at d;rw[af] at d;have u:h7 p.2.ws=succ (succ (succ k2)):=beq_eq.mp l;rcases d with hb | hu
         . left;rw[u];exact cF f g e (succ (succ (succ k2))) p.2.ls p.2.pz _ p.2.ws (by simpa[m5] using hb)
         . right
           have y:false=ble (succ (h7 p.2.ws)) (succ (succ (succ k2))):=by
            cases x:ble (succ (h7 p.2.ws)) (succ (succ (succ k2))) with
            | false=>rfl
            | true=>have:=ble_eq.mp x;omega
           exact Al f g e (c9 false p.2.ws) (succ (succ (succ k2))) (h7 p.2.ws) p.2.ls p.2.pz false _ p.2.ws (by omega) y p.2.ws [] hu
     . rw[j] at d;obtain ⟨o,d⟩:=g1 d;simp only[o,↓reduceIte,AN,bs];rw[beq_eq.mp j];rw[R9 f g e (succ (succ (succ k2))) p.2.ls p.2.pz _ p.2.ws] at d;exact d
lemma Q6 (f d g i e k2:ℕ) (ps:W (ac×i3))
  (k:ps.all (fun p=>!w4 d p.2.ws)=true)
  (j:(ps.flatMap (t9 f i e (succ (succ k2)))).all
   (fun q=>!k4 f d g i e (succ (succ k2)) q.1 q.2.ls q.2.pz q.2.ws)=true) :
  ps.all (fun p=>!k4 f d g i e (succ (succ (succ k2))) p.1 p.2.ls p.2.pz p.2.ws)=true:=by
 rw[bt] at k j ⊢;intro p hp;have hg:w4 d p.2.ws=false:=by simpa using k p hp
 rw[cj]
 cases h:k4 f d g i e (succ (succ (succ k2))) p.1 p.2.ls p.2.pz p.2.ws
 . rfl
 . exfalso;have l:=bV f d g i e k2 p h;rw[hg,ao,bz] at l;obtain ⟨q,hq,m⟩:=l;have hm:q ∈ ps.flatMap (t9 f i e (succ (succ k2))):=List.mem_flatMap.mpr ⟨p,hp,hq⟩;have:=j q hm;simp[m] at this
lemma Yx (g d f h e k2:ℕ) (rs:W i3)
  (j:rs.all (fun s=>!w4 d s.ws)=true)
  (i:(rs.flatMap (fun s=>t9 g h e (succ (succ k2)) (true,s))).all
   (fun q=>!k4 g d f h e (succ (succ k2)) q.1 q.2.ls q.2.pz q.2.ws)=true) :
  rs.all (fun s=>!k4 g d f h e (succ (succ (succ k2))) true s.ls s.pz s.ws)=true:=by
 have h1:=Q6 g d f h e k2 (rs.map (fun s=>(true,s)))
  (by simpa[List.all_map,CN] using j)
  (by simpa[List.flatMap_map,CN] using i)
 simpa[List.all_map,CN] using h1
def f8 (ws:W J):ℕ:=AC (motive:=fun _=>ℕ) 0 (fun x _ ih=>add x.c ih) ws
def y5 (f d e k:ℕ) (l:W J):ac:=!l.isEmpty&&ble l.length (k+1)&&beq (land (sub e (f8 l)) d) d&&beq (c9 (!beq l.length (k+1)) l) f&&(if beq l.length k then l5 f l else true)
end FastEval
section Soundness
def L1 (x L:ℕ) (P:ℕ->Prop):Prop:=x < 64^L/\∀ l < L,b9 x l<=1/\(b9 x l=1->P l)
structure e0 (M:ℕ) (pairs:W (ℕ×ℕ)) (lanes:W (ℕ×ℕ)) (w:J):Prop where
 sub:w.tt&&&M=w.tt
 hlo:w.lo=t5 pairs w.tt
 hhi:w.hi=t4 pairs w.tt
 hs1:w.s1=w.lo^^^w.hi
 hs0:w.s0=w.lo&&&w.s1
 ha0:w.a0=w.s1^^^w.s0
 ha:L1 w.a lanes.length (fun l=>w.tt&&&(lanes.getD l (0,0)).1=0)
 hb:L1 w.b lanes.length (fun l=>w.tt&&&(lanes.getD l (0,0)).1=(lanes.getD l (0,0)).1)
 hc:w.c=w.a|||w.b
 hnc:w.nc=o2 lanes.length^^^w.c
lemma n6 {M:ℕ} {e:W (ℕ×ℕ)} {d:W (ℕ×ℕ)} {w:J}
  (hw:e0 M e d w) :
  L1 w.c d.length (fun l=>g3 (d.getD l (0,0)).1 w.tt=true):=by
 refine ⟨hw.hc ▸ u6 hw.ha.1 hw.hb.1,fun l hl=>?_⟩;rw[hw.hc,q2];have ⟨i,h⟩:=hw.ha.2 l hl;have ⟨g,f⟩:=hw.hb.2 l hl;obtain ⟨h1,h2⟩:=Bb i g;refine ⟨h1,fun he=>(v7 _ _).mpr ?_⟩;rcases h2 he with ha | hb
 . exact inl (h ha)
 . exact inr (f hb)
lemma n5 {M:ℕ} {d:W (ℕ×ℕ)} {e:W (ℕ×ℕ)} {w:J}
  (hw:e0 M d e w) (r:ℕ) :
  w.s0.testBit r=if h:r < d.length then (w.tt.testBit d[r].1&&!w.tt.testBit d[r].2) else false:=by
 rw[hw.hs0,hw.hs1,hw.hlo,hw.hhi,ar,ay,u8,u7];split_ifs with hr
 . cases w.tt.testBit d[r].1<;>cases w.tt.testBit d[r].2<;>rfl
 . rfl
lemma n0 {M:ℕ} {d:W (ℕ×ℕ)} {e:W (ℕ×ℕ)} {w:J}
  (hw:e0 M d e w) (r:ℕ) :
  w.s1.testBit r=if h:r < d.length then (w.tt.testBit d[r].1 != w.tt.testBit d[r].2) else false:=by
 rw[hw.hs1,hw.hlo,hw.hhi,ay,u8,u7];split_ifs with hr
 . cases w.tt.testBit d[r].1<;>cases w.tt.testBit d[r].2<;>rfl
 . rfl
lemma w9 {M:ℕ} {d:W (ℕ×ℕ)} {e:W (ℕ×ℕ)} {w:J}
  (hw:e0 M d e w) (r:ℕ) :
  w.a0.testBit r=if h:r < d.length then (!w.tt.testBit d[r].1&&w.tt.testBit d[r].2) else false:=by
 rw[hw.ha0,hw.hs0,hw.hs1,hw.hlo,hw.hhi,ay,ar,ay,u8,u7];split_ifs with hr
 . cases w.tt.testBit d[r].1<;>cases w.tt.testBit d[r].2<;>rfl
 . rfl
lemma aQ {M:ℕ} {d:W (ℕ×ℕ)} {e:W (ℕ×ℕ)} {w:J}
  (hw:e0 M d e w):w.s0|||w.a0=w.s1:=by
 rw[hw.ha0,hw.hs0];apply aw;intro r;simp only[au,ay,ar]
 cases w.lo.testBit r<;>cases w.s1.testBit r<;>rfl
lemma dJ {M:ℕ} {e:W (ℕ×ℕ)} {d:W (ℕ×ℕ)} {a b:J}
  (ha:e0 M e d a) (hb:e0 M e d b) :
  let tt:=a.tt&&&b.tt
  let lo:=a.lo&&&b.lo
  let hi:=a.hi&&&b.hi
  let s1:=lo^^^hi
  let s0:=lo&&&s1
  let a0:=s1^^^s0
  let xa:=a.a|||b.a
  let xb:=a.b&&&b.b
  let xc:=xa|||xb
  e0 M e d ⟨tt,lo,hi,s0,s1,a0,xa,xb,xc,o2 d.length^^^xc⟩:=by
 refine ⟨?_,?_,?_,rfl,rfl,rfl,?_,?_,rfl,rfl⟩
 . rw[t7,ha.sub,hb.sub]
 . rw[ha.hlo,hb.hlo,dF]
 . rw[ha.hhi,hb.hhi,cP]
 . refine ⟨u6 ha.ha.1 hb.ha.1,fun l hl=>?_⟩;rw[q2];have ⟨u1,uP⟩:=ha.ha.2 l hl;have ⟨v1,vP⟩:=hb.ha.2 l hl;obtain ⟨h1,h2⟩:=Bb u1 v1;refine ⟨h1,fun he=>?_⟩;dsimp only;rw[t7];rcases h2 he with h | h
   . rw[uP h,Nat.zero_and]
   . rw[vP h,CQ]
 . refine ⟨v5 ha.hb.1,fun l hl=>?_⟩;rw[v8];have ⟨u1,uP⟩:=ha.hb.2 l hl;have ⟨v1,vP⟩:=hb.hb.2 l hl;obtain ⟨h1,h2⟩:=T4 u1 v1;refine ⟨h1,fun he=>?_⟩;dsimp only;rw[t7,uP (h2 he).1,vP (h2 he).2,cm]
lemma dZ {M:ℕ} {e:W (ℕ×ℕ)} {d:W (ℕ×ℕ)} {a b:J}
  (ha:e0 M e d a) (hb:e0 M e d b) :
  let tt:=a.tt|||b.tt
  let lo:=a.lo|||b.lo
  let hi:=a.hi|||b.hi
  let s1:=lo^^^hi
  let s0:=lo&&&s1
  let a0:=s1^^^s0
  let xa:=a.a&&&b.a
  let xb:=a.b|||b.b
  let xc:=xa|||xb
  e0 M e d ⟨tt,lo,hi,s0,s1,a0,xa,xb,xc,o2 d.length^^^xc⟩:=by
 refine ⟨?_,?_,?_,rfl,rfl,rfl,?_,?_,rfl,rfl⟩
 . rw[u9,ha.sub,hb.sub]
 . rw[ha.hlo,hb.hlo,dX]
 . rw[ha.hhi,hb.hhi,dL]
 . refine ⟨v5 ha.ha.1,fun l hl=>?_⟩;rw[v8];have ⟨u1,uP⟩:=ha.ha.2 l hl;have ⟨v1,vP⟩:=hb.ha.2 l hl;obtain ⟨h1,h2⟩:=T4 u1 v1;refine ⟨h1,fun he=>?_⟩;dsimp only;rw[u9,uP (h2 he).1,vP (h2 he).2];rfl
 . refine ⟨u6 ha.hb.1 hb.hb.1,fun l hl=>?_⟩;rw[q2];have ⟨u1,uP⟩:=ha.hb.2 l hl;have ⟨v1,vP⟩:=hb.hb.2 l hl;obtain ⟨h1,h2⟩:=Bb u1 v1;refine ⟨h1,fun he=>?_⟩;dsimp only;rw[u9];rcases h2 he with h | h
   . rw[uP h,bl,A6 (by rw[bn,cm])]
   . rw[vP h,A6 (by rw[bn,cm])]
lemma dK {M:ℕ} {d:W (ℕ×ℕ)} {e:W (ℕ×ℕ)} {a:J}
  (j:∀ pq ∈ d,M.testBit pq.1=true/\M.testBit pq.2=true)
  (f:∀ p ∈ e,p.1&&&M=p.1)
  (ha:e0 M d e a) :
  let k:=2^d.length - 1
  let lo:=k^^^a.lo
  let hi:=k^^^a.hi
  e0 M d e ⟨M^^^a.tt,lo,hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 . apply aw;intro r;have i:=congrArg (fun n=>n.testBit r) ha.sub;simp only[ar,ay] at i ⊢;revert i;cases M.testBit r<;>cases a.tt.testBit r<;>simp
 . rw[ha.hlo,dG (fun pq h=>(j pq h).1)]
 . rw[ha.hhi,cQ (fun pq h=>(j pq h).2)]
 . rw[ha.hs1];apply aw;intro r;simp only[ay]
   cases (2^d.length - 1).testBit r<;>cases a.lo.testBit r<;>cases a.hi.testBit r<;>rfl
 . rw[ha.ha0,ha.hs0,ha.hs1,ha.hlo,ha.hhi];apply aw;intro r;simp only[ar,ay,ax,u8,u7]
   by_cases hr:r < d.length
   . simp only[hr,↓reduceDIte,decide_true]
     cases a.tt.testBit d[r].1<;>cases a.tt.testBit d[r].2<;>rfl
   . simp[hr]
 . rw[ha.ha0];apply aw;intro r;simp only[ay]
   cases a.s1.testBit r<;>cases a.s0.testBit r<;>rfl
 . refine ⟨ha.hb.1,fun l hl=>?_⟩;obtain ⟨h1,hP⟩:=ha.hb.2 l hl;refine ⟨h1,fun he=>?_⟩
   have g:e.getD l (0,0) ∈ e:=by
    rw[cw,cx hl];exact cc hl
   dsimp only;rw[J8 (f _ g),hP he,Nat.xor_self]
 . refine ⟨ha.ha.1,fun l hl=>?_⟩;obtain ⟨h1,hP⟩:=ha.ha.2 l hl;refine ⟨h1,fun he=>?_⟩
   have g:e.getD l (0,0) ∈ e:=by
    rw[cw,cx hl];exact cc hl
   dsimp only;rw[J8 (f _ g),hP he,Nat.xor_zero]
 . rw[ha.hc,bl]
 . exact ha.hnc
lemma bI {M:ℕ} {o:W (ℕ×ℕ)} {e:W (ℕ×ℕ)} {a b:J} {pz:ℕ}
  (z0:∀ p ∈ e,p.1≠0)
  (ha:e0 M o e a) (hb:e0 M o e b)
  (m:pz < 64^e.length)
  (g:∀ l < e.length,32<=b9 pz l)
  (v:∀ l < e.length,b9 pz l<=62)
  (r:ac) :
  (if r then sub pz (lor (land a.b b.nc) (land b.b a.nc))
   else sub pz (lor (land a.a b.nc) (land b.a a.nc))) =
  (pz+(a.c&&&b.c)) - ((if r then a.a&&&b.a else a.a|||b.a)|||(if r then a.b|||b.b else a.b&&&b.b)):=by
 have n:∀ (w:J),e0 M o e w->∀ l < e.length,¬(b9 w.a l=1/\b9 w.b l=1):=by
  intro w hw l hl ⟨h1,h2⟩
  have z1:e.getD l (0,0) ∈ e:=by
   rw[cw,cx hl];exact cc hl
  have h0:=(hw.ha.2 l hl).2 h1;have hM:=(hw.hb.2 l hl).2 h2;exact z0 _ z1 (hM.symm.trans h0)
 have hnc_lt_a:a.nc < 64^e.length:=ha.hnc ▸ Gn (Ad _) (n6 ha).1;have hnc_lt_b:b.nc < 64^e.length:=hb.hnc ▸ Gn (Ad _) (n6 hb).1;have x:a.c < 64^e.length:=(n6 ha).1;have hbc_lt:b.c < 64^e.length:=(n6 hb).1
 have j:=Z3 e.length pz (a.c&&&b.c) m (v5 x) (fun l hl=>by
  rw[v8];have:=v l hl;have:=((n6 ha).2 l hl).1;have:=((n6 hb).2 l hl).1;have:=(T4 (by omega:b9 a.c l<=1) (by omega:b9 b.c l<=1)).1;omega)
 cases r<;>simp only[↓reduceIte,ae,i4,i8]
 . set d:=(a.a&&&b.nc)|||(b.a&&&a.nc)
   set zc:=(a.a|||b.a)|||(a.b&&&b.b)
   have q:d < 64^e.length:=u6 (v5 ha.ha.1) (v5 hb.ha.1);have k:zc < 64^e.length:=u6 (u6 ha.ha.1 hb.ha.1) (v5 ha.hb.1)
   have f:∀ l < e.length,b9 d l<=1/\b9 d l+b9 (a.c&&&b.c) l=b9 zc l:=by
    intro l hl;have h1:=(ha.ha.2 l hl).1;have h2:=(ha.hb.2 l hl).1;have h3:=(hb.ha.2 l hl).1;have h4:=(hb.hb.2 l hl).1;have h5:=n a ha l hl;have h6:=n b hb l hl;have u:=aS h1 h2 h3 h4 h5 h6
    have t:b9 a.nc l=1^^^(b9 a.a l|||b9 a.b l):=by
     rw[ha.hnc,ha.hc,K4,J0 _ _ hl,q2]
    have s:b9 b.nc l=1^^^(b9 b.a l|||b9 b.b l):=by
     rw[hb.hnc,hb.hc,K4,J0 _ _ hl,q2]
    have z:b9 a.c l=b9 a.a l|||b9 a.b l:=by rw[ha.hc,q2]
    have y:b9 b.c l=b9 b.a l|||b9 b.b l:=by rw[hb.hc,q2]
    simpa[d,zc,q2,v8,t,s,z,y] using u
   have i:=l9 e.length pz d m q (fun l hl=>by
    have:=g l hl;have:=(f l hl).1;omega)
   have h:=l9 e.length (pz+(a.c&&&b.c)) zc j.1 k (fun l hl=>by
    rw[j.2 l hl];have:=g l hl;have:=(f l hl).1;have:=(f l hl).2;omega)
   exact Ga e.length _ _ i.1 h.1 (fun l hl=>by
    change b9 (pz - d) l=b9 (pz+(a.c&&&b.c) - zc) l;rw[i.2 l hl,h.2 l hl,j.2 l hl];have:=g l hl;have:=(f l hl).1;have:=(f l hl).2;omega)
 . set d:=(a.b&&&b.nc)|||(b.b&&&a.nc)
   set zc:=(a.a&&&b.a)|||(a.b|||b.b)
   have q:d < 64^e.length:=u6 (v5 ha.hb.1) (v5 hb.hb.1);have k:zc < 64^e.length:=u6 (v5 ha.ha.1) (u6 ha.hb.1 hb.hb.1)
   have f:∀ l < e.length,b9 d l<=1/\b9 d l+b9 (a.c&&&b.c) l=b9 zc l:=by
    intro l hl;have h1:=(ha.ha.2 l hl).1;have h2:=(ha.hb.2 l hl).1;have h3:=(hb.ha.2 l hl).1;have h4:=(hb.hb.2 l hl).1;have h5:=n a ha l hl;have h6:=n b hb l hl;have u:=bB h1 h2 h3 h4 h5 h6
    have t:b9 a.nc l=1^^^(b9 a.a l|||b9 a.b l):=by
     rw[ha.hnc,ha.hc,K4,J0 _ _ hl,q2]
    have s:b9 b.nc l=1^^^(b9 b.a l|||b9 b.b l):=by
     rw[hb.hnc,hb.hc,K4,J0 _ _ hl,q2]
    have z:b9 a.c l=b9 a.a l|||b9 a.b l:=by rw[ha.hc,q2]
    have y:b9 b.c l=b9 b.a l|||b9 b.b l:=by rw[hb.hc,q2]
    simpa[d,zc,q2,v8,t,s,z,y] using u
   have i:=l9 e.length pz d m q (fun l hl=>by
    have:=g l hl;have:=(f l hl).1;omega)
   have h:=l9 e.length (pz+(a.c&&&b.c)) zc j.1 k (fun l hl=>by
    rw[j.2 l hl];have:=g l hl;have:=(f l hl).1;have:=(f l hl).2;omega)
   exact Ga e.length _ _ i.1 h.1 (fun l hl=>by
    change b9 (pz - d) l=b9 (pz+(a.c&&&b.c) - zc) l;rw[i.2 l hl,h.2 l hl,j.2 l hl];have:=g l hl;have:=(f l hl).1;have:=(f l hl).2;omega)
lemma Ys {M:ℕ} {e:W (ℕ×ℕ)} {d:W (ℕ×ℕ)} {a b:J}
  (ha:e0 M e d a) (hb:e0 M e d b) (f:ac) :
  ∀ l < d.length,
   let za:=if f then a.a&&&b.a else a.a|||b.a
   let zb:=if f then a.b|||b.b else a.b&&&b.b
   let zc:=za|||zb
   b9 (a.c&&&b.c) l<=b9 zc l:=by
 intro l hl;have h1:=(ha.ha.2 l hl).1;have h2:=(ha.hb.2 l hl).1;have h3:=(hb.ha.2 l hl).1;have h4:=(hb.hb.2 l hl).1;rw[ha.hc,hb.hc]
 cases f<;>simp only[↓reduceIte,ae,v8,q2]
 . exact Zi h1 h2 h3 h4
 . exact Zu h1 h2 h3 h4
lemma cL (M p q a b z:ℕ) (hz:z ∈ f0 M a b)
  (hd:z.testBit p≠z.testBit q) :
  a.testBit p≠a.testBit q\/b.testBit p≠b.testBit q:=by
 simp only[f0,bi,bh,bj] at hz
 rcases hz.1 with rfl | rfl<;>revert hd <;>
  simp only[ar,au] <;>
  cases a.testBit p<;>cases a.testBit q<;>cases b.testBit p<;>cases b.testBit q<;>simp
lemma dI (M p q:ℕ) (hp:M.testBit p=true) (hq:M.testBit q=true)
  (a z:ℕ) (hz:z ∈ g4 M a) (hd:z.testBit p≠z.testBit q) :
  a.testBit p≠a.testBit q:=by
 simp only[g4,bi,bj] at hz;rcases hz with ⟨rfl,_⟩;revert hd;simp only[ay,hp,hq]
 cases a.testBit p<;>cases a.testBit q<;>simp
lemma F7 (M p q a b z:ℕ) (hz:z ∈ f0 M a b)
  (hd:z.testBit p=true/\z.testBit q=false) :
  (a.testBit p=true/\a.testBit q=false)\/(b.testBit p=true/\b.testBit q=false):=by
 simp only[f0,bi,bh,bj] at hz
 rcases hz.1 with rfl | rfl<;>revert hd <;>
  simp only[ar,au] <;>
  cases a.testBit p<;>cases a.testBit q<;>cases b.testBit p<;>cases b.testBit q<;>simp
lemma cC (M p q a b z:ℕ) (hz:z ∈ f0 M a b)
  (hd:z.testBit p=false/\z.testBit q=true) :
  (a.testBit p=false/\a.testBit q=true)\/(b.testBit p=false/\b.testBit q=true):=by
 simp only[f0,bi,bh,bj] at hz
 rcases hz.1 with rfl | rfl<;>revert hd <;>
  simp only[ar,au] <;>
  cases a.testBit p<;>cases a.testBit q<;>cases b.testBit p<;>cases b.testBit q<;>simp
lemma E6 {M f:ℕ} {e:W (ℕ×ℕ)} {i:W (ℕ×ℕ)}
  (hp:∀ pq ∈ e,M.testBit pq.1=true/\f.testBit pq.1=true /\
            M.testBit pq.2=true/\f.testBit pq.2=false)
  {nu:ℕ} {zs:W ℕ} {ws:W J} (k:∀ w ∈ ws,e0 M e i w)
  (h:j0 (f0 M) (g4 M) f nu zs (ws.map J.tt).toFinset) :
  c9 true ws=2^e.length - 1:=by
 apply aw;intro r;rw[m0,ax]
 by_cases hr:r < e.length
 . simp only[hr,decide_true,bz];have g:=hp _ (cc hr);have l:f.testBit e[r].1≠f.testBit e[r].2:=by simp[g.2.1,g.2.2.2]
   obtain ⟨t,ht,hd⟩:=Yi (fun w=>w.testBit e[r].1≠w.testBit e[r].2)
    l (cL M e[r].1 e[r].2) (dI M e[r].1 e[r].2 g.1 g.2.2.1) h
   obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp ht);refine ⟨w,hw,?_⟩;change w.s1.testBit r=true;rw[n0 (k w hw)];simp[hr,hd]
 . simp only[hr,decide_false]
   cases h1:ws.any (fun w=>(e9 true w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,hw,j⟩:=bz.mp h1;change w.s1.testBit r=true at j;rw[n0 (k w hw)] at j;simp[hr] at j
lemma Z7 {M e:ℕ} {d:W (ℕ×ℕ)} {f:W (ℕ×ℕ)}
  (hp:∀ pq ∈ d,M.testBit pq.1=true/\e.testBit pq.1=true /\
            M.testBit pq.2=true/\e.testBit pq.2=false)
  {zs:W ℕ} {ws:W J} (i:∀ w ∈ ws,e0 M d f w)
  (h:j0 (f0 M) (g4 M) e 0 zs (ws.map J.tt).toFinset) :
  c9 false ws=2^d.length - 1:=by
 apply aw;intro r;rw[m0,ax]
 by_cases hr:r < d.length
 . simp only[hr,decide_true,bz];have j:=hp _ (cc hr);have k:e.testBit d[r].1=true/\e.testBit d[r].2=false:=⟨j.2.1,j.2.2.2⟩
   obtain ⟨t,ht,hd⟩:=Yj (fun w=>w.testBit d[r].1=true/\w.testBit d[r].2=false)
    k (F7 M d[r].1 d[r].2) h
   obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp ht);refine ⟨w,hw,?_⟩;change w.s0.testBit r=true;rw[n5 (i w hw)];simp[hr,hd.1,hd.2]
 . simp only[hr,decide_false]
   cases h1:ws.any (fun w=>(e9 false w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,hw,g⟩:=bz.mp h1;change w.s0.testBit r=true at g;rw[n5 (i w hw)] at g;simp[hr] at g
lemma C5 {M e:ℕ} {d:W (ℕ×ℕ)} {g:W (ℕ×ℕ)}
  (hp:∀ pq ∈ d,M.testBit pq.1=true/\e.testBit pq.1=true /\
            M.testBit pq.2=true/\e.testBit pq.2=false)
  {k nu:ℕ} {zs:W ℕ} {ws:W J} (n:(ws.map J.tt).Nodup)
  (l:∀ w ∈ ws,e0 M d g w)
  (h:j0 (f0 M) (g4 M) e nu zs (ws.map J.tt).toFinset)
  (hle:zs.length<=k) (hc:ws.length=k+1) :
  c9 false ws=2^d.length - 1:=by
 have f:=p3 h;rw[bR n,cb,hc] at f;have j:zs.length=k:=by omega
 apply aw;intro r;rw[m0,ax]
 by_cases hr:r < d.length
 . simp only[hr,decide_true,bz];have m:=hp _ (cc hr);have o:e.testBit d[r].1=true/\e.testBit d[r].2=false:=⟨m.2.1,m.2.2.2⟩
   obtain ⟨t,ht,hd⟩:=Z6 (fun w=>w.testBit d[r].1=true/\w.testBit d[r].2=false)
    o (F7 M d[r].1 d[r].2) h (by rw[bR n,cb,hc,j])
   obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp ht);refine ⟨w,hw,?_⟩;change w.s0.testBit r=true;rw[n5 (l w hw)];simp[hr,hd.1,hd.2]
 . simp only[hr,decide_false]
   cases h1:ws.any (fun w=>(e9 false w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,hw,i⟩:=bz.mp h1;change w.s0.testBit r=true at i;rw[n5 (l w hw)] at i;simp[hr] at i
lemma Y8 {M j:ℕ} {d:W (ℕ×ℕ)}
  (hp:∀ pq ∈ d,M.testBit pq.1=true/\j.testBit pq.1=true /\
            M.testBit pq.2=true/\j.testBit pq.2=false) :
  ∀ (zs:W ℕ) (nu:ℕ) (s:ad ℕ),j0 (f0 M) (g4 M) j nu zs s->s.card=zs.length ->
  ∃ R S:ad ℕ,R ⊆ s/\S ⊆ s/\Disjoint R S /\
   ∀ r (hr:r < d.length),
    (∃ w ∈ R,w.testBit d[r].1=true/\w.testBit d[r].2=false) \/
    (∃ w ∈ S,w.testBit d[r].1=false/\w.testBit d[r].2=true):=by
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
       . rw[BK,AH ha'] at hc;have:=ct b e;omega
       . rw[AH hb'] at hc;have:=ct a e;omega
      have k:(insert z e).card=zs.length+1:=by
       rw[bv q];omega
      refine ⟨s,∅,de _,AV _,AI _,fun r hr=>?_⟩;have o:=hp _ (cc hr)
      obtain ⟨w,hw,hd⟩:=Z6 (fun w=>w.testBit d[r].1=true/\w.testBit d[r].2=false)
       ⟨o.2.1,o.2.2.2⟩ (F7 M d[r].1 d[r].2) t k
      rcases bh.mp hw with rfl | hw'
      . rcases F7 M d[r].1 d[r].2 a b w hz hd with h1 | h2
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
            . subst v;rcases F7 M d[r].1 d[r].2 a b w hz z2 with h1 | h2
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
              . subst v;rcases cC M d[r].1 d[r].2 a b w hz z1 with h1 | h2
                . exact inr ⟨a,by simp,h1⟩
                . exact inr ⟨b,by simp,h2⟩
              . exact inr ⟨w,by simp[v,hw],z1⟩
        . have g:R' ⊆ e:=fun u hu=>(bh.mp (hR' hu)).resolve_left (fun he=>zb (he ▸ hu));have f:S' ⊆ e:=fun u hu=>(bh.mp (hS' hu)).resolve_left (fun he=>za (he ▸ hu));exact ⟨R',S',g.trans (fun u hu=>hs' ▸ by simp[hu]),f.trans (fun u hu=>hs' ▸ by simp[hu]),n,z0⟩
  . have q:z ∉ e:=fun hm=>y (hs ▸ bw _ hm);have l:=p3 t;rw[bv q] at l;have hs':s=insert a e:=by rw[hs];ext x;simp
    have i:a ∉ e:=by
     intro hm;rw[hs',AH hm] at hc;simp only[bg] at hc;omega
    have zk:s.card=e.card+1:=by rw[hs',bv i]
    have k:(insert z e).card=zs.length+1:=by
     rw[bv q];simp only[bg] at hc;omega
    have zi:z=M^^^a:=bj.mp (bi.mp hz).1
    refine ⟨e,{a},fun u hu=>hs' ▸ by simp[hu],Finset.singleton_subset_iff.mpr (hs' ▸ by simp),
     Finset.disjoint_singleton_right.mpr i,fun r hr=>?_⟩
    have o:=hp _ (cc hr)
    obtain ⟨w,hw,hd⟩:=Z6 (fun w=>w.testBit d[r].1=true/\w.testBit d[r].2=false)
     ⟨o.2.1,o.2.2.2⟩ (F7 M d[r].1 d[r].2) t k
    rcases bh.mp hw with rfl | hw'
    . right;refine ⟨a,dd _,?_⟩;rw[zi,ay,ay,o.1,o.2.2.1] at hd
      cases ha1:a.testBit d[r].1<;>cases ha2:a.testBit d[r].2<;>simp_all
    . exact inl ⟨w,hw',hd⟩
lemma Ft {M:ℕ} {e:W (ℕ×ℕ)} {z1:W (ℕ×ℕ)}
  (ws:W J) (h:∀ w ∈ ws,e0 M e z1 w)
  (R S:ad ℕ)
  (hR:R ⊆ (ws.map J.tt).toFinset) (hS:S ⊆ (ws.map J.tt).toFinset) (q:Disjoint R S)
  (z:∀ r (hr:r < e.length),
   (∃ u ∈ R,u.testBit e[r].1=true/\u.testBit e[r].2=false) \/
   (∃ u ∈ S,u.testBit e[r].1=false/\u.testBit e[r].2=true)) :
  l5 (2^e.length - 1) ws=true:=by
 rw[K2,ah]
 set z0:=2^e.length - 1
 set d:=z0^^^e6 ws
 have y:∀ w ∈ ws,land d w.s0≠0->w.tt ∈ R:=by
  intro w hw o
  have z2:∃ r,(d&&&w.s0).testBit r=true:=by
   by_contra v;push Not at v;apply o;apply aw;intro r;have h0:(d&&&w.s0).testBit r=false:=by cases hb:(d&&&w.s0).testBit r with | false=>rfl | true=>exact absurd hb (v r)
   rw[i4,cp,h0]
  obtain ⟨r,f⟩:=z2;rw[ar,ah] at f;have l:=f.2;rw[n5 (h w hw)] at l;split_ifs at l with hr;rw[ah,cj] at l;have j:w.s1.testBit r=true:=by rw[n0 (h w hw)];simp[hr,l.1,l.2]
  have k:(e6 ws).testBit r=false:=by
   have ho:=f.1;simp only[d,z0,ay,ax,hr,decide_true] at ho
   cases hd:(e6 ws).testBit r<;>simp[hd] at ho ⊢
  rcases z r hr with ⟨u,hu,g,i⟩ | ⟨u,hu,g,i⟩
  . obtain ⟨w',hw',rfl⟩:=az.mp (aF.mp (hR hu));have hw'_s1:w'.s1.testBit r=true:=by rw[n0 (h w' hw')];simp[hr,g,i]
    have p:=J1 ws r k w hw w' hw' j hw'_s1;exact p ▸ hu
  . exfalso;obtain ⟨w',hw',rfl⟩:=az.mp (aF.mp (hS hu));have hw'_s1:w'.s1.testBit r=true:=by rw[n0 (h w' hw')];simp[hr,g,i]
    have p:=J1 ws r k w hw w' hw' j hw'_s1;rw[<- p,l.1] at g;cases g
 have x:∀ w ∈ ws,land d w.a0≠0->w.tt ∈ S:=by
  intro w hw o
  have z2:∃ r,(d&&&w.a0).testBit r=true:=by
   by_contra v;push Not at v;apply o;apply aw;intro r;have h0:(d&&&w.a0).testBit r=false:=by cases hb:(d&&&w.a0).testBit r with | false=>rfl | true=>exact absurd hb (v r)
   rw[i4,cp,h0]
  obtain ⟨r,f⟩:=z2;rw[ar,ah] at f;have m:=f.2;rw[w9 (h w hw)] at m;split_ifs at m with hr;rw[ah,cj] at m;have j:w.s1.testBit r=true:=by rw[n0 (h w hw)];simp[hr,m.1,m.2]
  have k:(e6 ws).testBit r=false:=by
   have ho:=f.1;simp only[d,z0,ay,ax,hr,decide_true] at ho
   cases hd:(e6 ws).testBit r<;>simp[hd] at ho ⊢
  rcases z r hr with ⟨u,hu,g,i⟩ | ⟨u,hu,g,i⟩
  . exfalso;obtain ⟨w',hw',rfl⟩:=az.mp (aF.mp (hR hu));have hw'_s1:w'.s1.testBit r=true:=by rw[n0 (h w' hw')];simp[hr,g,i]
    have p:=J1 ws r k w hw w' hw' j hw'_s1;rw[<- p,m.1] at g;cases g
  . obtain ⟨w',hw',rfl⟩:=az.mp (aF.mp (hS hu));have hw'_s1:w'.s1.testBit r=true:=by rw[n0 (h w' hw')];simp[hr,g,i]
    have p:=J1 ws r k w hw w' hw' j hw'_s1;exact p ▸ hu
 constructor
 . rw[bt];intro w hw;unfold m8;rw[af]
   by_cases h1:land d w.s0=0
   . exact inl (beq_eq.mpr h1)
   . right;apply beq_eq.mpr;by_contra h2;exact cz.mp q (y w hw h1) (x w hw h2)
 . rw[beq_eq];apply aw;intro r;rw[Zy,ax]
   by_cases hr:r < e.length
   . simp only[hr,decide_true,bz];rcases z r hr with ⟨u,hu,g,i⟩ | ⟨u,hu,g,i⟩
     . obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp (hR hu));refine ⟨w,hw,?_⟩
       have s:beq (land d w.a0) 0=true:=beq_eq.mpr (by
        by_contra o;exact cz.mp q hu (x w hw o))
       unfold y4;simp only[s,↓reduceIte]
       by_cases t:beq (land d w.s0) 0=true
       . simp only[t,↓reduceIte];rw[n0 (h w hw)];simp[hr,g,i]
       . simp only[t,ae,↓reduceIte];rw[n5 (h w hw)];simp[hr,g,i]
     . obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp (hS hu));refine ⟨w,hw,?_⟩
       have t:beq (land d w.s0) 0=true:=beq_eq.mpr (by
        by_contra o;exact Finset.disjoint_right.mp q hu (y w hw o))
       unfold y4;simp only[t,↓reduceIte]
       by_cases s:beq (land d w.a0) 0=true
       . simp only[s,↓reduceIte];rw[n0 (h w hw)];simp[hr,g,i]
       . simp only[s,ae,↓reduceIte];rw[w9 (h w hw)];simp[hr,g,i]
   . simp only[hr,decide_false]
     cases ha:ws.any (fun w=>(y4 d w).testBit r)
     . rfl
     . exfalso;obtain ⟨w,hw,n⟩:=bz.mp ha;unfold y4 at n;split_ifs at n
       . rw[n0 (h w hw)] at n;simp[hr] at n
       . rw[w9 (h w hw)] at n;simp[hr] at n
       . rw[n5 (h w hw)] at n;simp[hr] at n
lemma Z4 {M d:ℕ} {f:W (ℕ×ℕ)} {l:W (ℕ×ℕ)}
  (hp:∀ pq ∈ f,M.testBit pq.1=true/\d.testBit pq.1=true /\
            M.testBit pq.2=true/\d.testBit pq.2=false)
  {k nu:ℕ} {zs:W ℕ} {ws:W J} (m:(ws.map J.tt).Nodup)
  (j:∀ w ∈ ws,e0 M f l w)
  (h:j0 (f0 M) (g4 M) d nu zs (ws.map J.tt).toFinset)
  (hle:zs.length<=k) (hc:ws.length=k) :
  l5 (2^f.length - 1) ws=true:=by
 have g:=p3 h;rw[bR m,cb,hc] at g
 by_cases htight:zs.length+1=k
 . have o:=C5 hp m j h (CD _) (by omega);refine Ft ws j (ws.map J.tt).toFinset ∅ (de _) (AV _) (AI _) (fun r hr=>?_);left;have i:=congrArg (fun x=>x.testBit r) o;rw[m0,ax] at i;simp only[hr,decide_true,bz] at i;obtain ⟨w,hw,e⟩:=i;change w.s0.testBit r=true at e;rw[n5 (j w hw)] at e;simp only[hr,↓reduceDIte,ah,cj] at e;exact ⟨w.tt,aF.mpr (az.mpr ⟨w,hw,rfl⟩),e.1,e.2⟩
 . have p:zs.length=k:=by omega
   obtain ⟨R,S,hR,hS,n,q⟩ :=
    Y8 hp zs nu (ws.map J.tt).toFinset h (by rw[bR m,cb,hc,p])
   exact Ft ws j R S hR hS n q
lemma Zz {M j:ℕ} {d:W (ℕ×ℕ)} {p:W (ℕ×ℕ)}
  (hp:∀ pq ∈ d,M.testBit pq.1=true/\j.testBit pq.1=true /\
            M.testBit pq.2=true/\j.testBit pq.2=false)
  {k nu:ℕ} {zs:W ℕ} {nw:J} {r:W J} (z0:((nw::r).map J.tt).Nodup)
  (s:∀ w ∈ nw::r,e0 M d p w)
  (h:j0 (f0 M) (g4 M) j nu zs ((nw::r).map J.tt).toFinset)
  (hle:zs.length<=k) (hc:(nw::r).length=k) :
  (beq (lor (c9 true r) nw.s0) (2^d.length - 1) ||
   beq (lor (c9 true r) nw.a0) (2^d.length - 1))=true:=by
 have o:=p3 h;rw[bR z0,cb,hc] at o
 have t:∃ R S:ad ℕ,R ⊆ ((nw::r).map J.tt).toFinset/\S ⊆ ((nw::r).map J.tt).toFinset/\Disjoint R S /\
   ∀ i (hi:i < d.length),
    (∃ u ∈ R,u.testBit d[i].1=true/\u.testBit d[i].2=false) \/
    (∃ u ∈ S,u.testBit d[i].1=false/\u.testBit d[i].2=true):=by
  by_cases htight:zs.length+1=k
  . have z2:=C5 hp z0 s h (CD _) (by omega);refine ⟨((nw::r).map J.tt).toFinset,∅,de _,AV _,AI _,fun i hi=>?_⟩;left;have q:=congrArg (fun x=>x.testBit i) z2;rw[m0,ax] at q;simp only[hi,decide_true,bz] at q;obtain ⟨w,hw,n⟩:=q;change w.s0.testBit i=true at n;rw[n5 (s w hw)] at n;simp only[hi,↓reduceDIte,ah,cj] at n;exact ⟨w.tt,aF.mpr (az.mpr ⟨w,hw,rfl⟩),n.1,n.2⟩
  . exact Y8 hp zs nu _ h (by rw[bR z0,cb,hc];omega)
 obtain ⟨R,S,hR,hS,z1,z⟩:=t;have e:=s nw (by simp);have g:∀ w ∈ r,e0 M d p w:=fun w hw=>s w (by simp[hw])
 have y:∀ i,d.length<=i->(c9 true r).testBit i=false:=fun i hi=>by
  rw[m0];simp only[AO];intro w hw;change ¬ w.s1.testBit i=true;rw[n0 (g w hw)];simp[show ¬ i < d.length by omega]
 rw[af,beq_eq,beq_eq]
 by_cases v:nw.tt ∈ R
 . left;apply aw;intro i;rw[i8,au,ax]
   by_cases hi:i < d.length
   . simp only[hi,decide_true,af];rcases z i hi with ⟨u,hu,m,l⟩ | ⟨u,hu,m,l⟩
     . obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp (hR hu));rcases aN.mp hw with rfl | f
       . right;rw[n5 e];simp[hi,m,l]
       . left;rw[m0,bz];refine ⟨w,f,?_⟩;change w.s1.testBit i=true;rw[n0 (g w f)];simp[hi,m,l]
     . obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp (hS hu));rcases aN.mp hw with rfl | f
       . exact absurd hu (cz.mp z1 v)
       . left;rw[m0,bz];refine ⟨w,f,?_⟩;change w.s1.testBit i=true;rw[n0 (g w f)];simp[hi,m,l]
   . simp only[hi,decide_false,y i (cy hi),ao];rw[n5 e];simp[hi]
 . right;apply aw;intro i;rw[i8,au,ax]
   by_cases hi:i < d.length
   . simp only[hi,decide_true,af];rcases z i hi with ⟨u,hu,m,l⟩ | ⟨u,hu,m,l⟩
     . obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp (hR hu));rcases aN.mp hw with rfl | f
       . exact absurd hu v
       . left;rw[m0,bz];refine ⟨w,f,?_⟩;change w.s1.testBit i=true;rw[n0 (g w f)];simp[hi,m,l]
     . obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp (hS hu));rcases aN.mp hw with rfl | f
       . right;rw[w9 e];simp[hi,m,l]
       . left;rw[m0,bz];refine ⟨w,f,?_⟩;change w.s1.testBit i=true;rw[n0 (g w f)];simp[hi,m,l]
   . simp only[hi,decide_false,y i (cy hi),ao];rw[w9 e];simp[hi]
lemma Gh {M j:ℕ} {d:W (ℕ×ℕ)} {s:W (ℕ×ℕ)}
  (hp:∀ pq ∈ d,M.testBit pq.1=true/\j.testBit pq.1=true /\
            M.testBit pq.2=true/\j.testBit pq.2=false)
  {k nu:ℕ} {zs:W ℕ} {nw kw:J} {r:W J} (z2:((nw::kw::r).map J.tt).Nodup)
  (v:∀ w ∈ nw::kw::r,e0 M d s w)
  (h:j0 (f0 M) (g4 M) j nu zs ((nw::kw::r).map J.tt).toFinset)
  (hle:zs.length<=k) (hc:(nw::kw::r).length=k) :
  B7 (2^d.length - 1) (c9 true r) nw.s0 nw.a0 kw.s0 kw.a0=true:=by
 have q:=p3 h;rw[bR z2,cb,hc] at q
 have z:∃ R S:ad ℕ,R ⊆ ((nw::kw::r).map J.tt).toFinset/\S ⊆ ((nw::kw::r).map J.tt).toFinset/\Disjoint R S /\
   ∀ i (hi:i < d.length),
    (∃ u ∈ R,u.testBit d[i].1=true/\u.testBit d[i].2=false) \/
    (∃ u ∈ S,u.testBit d[i].1=false/\u.testBit d[i].2=true):=by
  by_cases htight:zs.length+1=k
  . have za:=C5 hp z2 v h (CD _) (by omega);refine ⟨((nw::kw::r).map J.tt).toFinset,∅,de _,AV _,AI _,fun i hi=>?_⟩;left;have y:=congrArg (fun x=>x.testBit i) za;rw[m0,ax] at y;simp only[hi,decide_true,bz] at y;obtain ⟨w,hw,m⟩:=y;change w.s0.testBit i=true at m;rw[n5 (v w hw)] at m;simp only[hi,↓reduceDIte,ah,cj] at m;exact ⟨w.tt,aF.mpr (az.mpr ⟨w,hw,rfl⟩),m.1,m.2⟩
  . exact Y8 hp zs nu _ h (by rw[bR z2,cb,hc];omega)
 obtain ⟨R,S,hR,hS,l,zc⟩:=z;have e:=v nw (by simp);have f:=v kw (by simp);have n:∀ w ∈ r,e0 M d s w:=fun w hw=>v w (by simp[hw])
 have zb:∀ i,d.length<=i->(c9 true r).testBit i=false:=fun i hi=>by
  rw[m0];simp only[AO];intro w hw;change ¬ w.s1.testBit i=true;rw[n0 (n w hw)];simp[show ¬ i < d.length by omega]
 have g:∀ (b1 b2:ac),
   (b1=true->nw.tt ∉ S)->(b1=false->nw.tt ∉ R) ->
   (b2=true->kw.tt ∉ S)->(b2=false->kw.tt ∉ R) ->
   lor (lor (c9 true r) (if b1 then nw.s0 else nw.a0)) (if b2 then kw.s0 else kw.a0)=2^d.length - 1:=by
  intro b1 b2 zd ze zf zg;apply aw;intro i;rw[i8,i8,au,au,ax]
  by_cases hi:i < d.length
  . simp only[hi,decide_true,af];rcases zc i hi with ⟨u,hu,p,o⟩ | ⟨u,hu,p,o⟩
    . obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp (hR hu));rcases aN.mp hw with rfl | hw'
      . cases b1;· exact absurd hu (ze rfl)
        . left;right;simp only[↓reduceIte];rw[n5 e];simp[hi,p,o]
      . rcases aN.mp hw' with rfl | t
        . cases b2;· exact absurd hu (zg rfl)
          . right;simp only[↓reduceIte];rw[n5 f];simp[hi,p,o]
        . left;left;rw[m0,bz];refine ⟨w,t,?_⟩;change w.s1.testBit i=true;rw[n0 (n w t)];simp[hi,p,o]
    . obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp (hS hu));rcases aN.mp hw with rfl | hw'
      . cases b1;· left;right;simp only[↓reduceIte,ae];rw[w9 e];simp[hi,p,o]
        . exact absurd hu (zd rfl)
      . rcases aN.mp hw' with rfl | t
        . cases b2;· right;simp only[↓reduceIte,ae];rw[w9 f];simp[hi,p,o]
          . exact absurd hu (zf rfl)
        . left;left;rw[m0,bz];refine ⟨w,t,?_⟩;change w.s1.testBit i=true;rw[n0 (n w t)];simp[hi,p,o]
  . simp only[hi,decide_false,zb i (cy hi),ao]
    cases b1<;>cases b2<;>simp only[↓reduceIte,ae]
    . rw[w9 e,w9 f];simp[hi]
    . rw[w9 e,n5 f];simp[hi]
    . rw[n5 e,w9 f];simp[hi]
    . rw[n5 e,n5 f];simp[hi]
 unfold B7;simp only[f1,af,beq_eq]
 by_cases z0:nw.tt ∈ R<;>by_cases z1:kw.tt ∈ R
 . left;exact g true true (fun _=>cz.mp l z0) (by simp) (fun _=>cz.mp l z1) (by simp)
 . right;left;exact g true false (fun _=>cz.mp l z0) (by simp) (by simp) (fun _=>z1)
 . right;right;left;exact g false true (by simp) (fun _=>z0) (fun _=>cz.mp l z1) (by simp)
 . right;right;right;exact g false false (by simp) (fun _=>z0) (by simp) (fun _=>z1)
lemma Z8 {M d:ℕ} {nb:ac} {zs:W ℕ} {ws:W J}
  (j:(ws.map J.tt).Nodup)
  (h:j0 (f0 M) (g4 M) d nb.toNat zs (ws.map J.tt).toFinset) (s:zs.length<=1) :
  w5 nb d (M^^^d) ws=true:=by
 cases zs with
 | nil =>
  obtain ⟨a,rfl,ha⟩:=R1 j h;simp[w5,ha]
 | cons z zs =>
  have p:zs=[]:=AG (by simp only[bg] at s;omega);subst p
  rcases h with ⟨s',⟨⟨A,e,⟨a,b,u,rfl,hz⟩,i,hs,rfl⟩,f⟩ |
            ⟨n,⟨A,e,⟨a,rfl,hz⟩,i,hs,rfl⟩,f⟩⟩
  . change insert z e={d} at f;have k:z ∉ e:=fun hm=>i (hs ▸ bw _ hm)
    have m:e=∅:=by
     have hc:=congrArg CU f;rw[bv k,cd] at hc;exact Finset.card_eq_zero.mp (by omega)
    subst m;have l:z=d:=AQ (by simpa using f);subst l;have hs':(ws.map J.tt).toFinset={a,b}:=by simpa using hs
    have o:ws.length=2:=by
     rw[<- cb J.tt,<- bR j,hs',BV u]
    match ws,o,hs' with
    | [x,y],_,hs' =>
     have g:({x.tt,y.tt}:ad ℕ)={a,b}:=by simpa using hs'
     have q:(x.tt=a/\y.tt=b)\/(x.tt=b/\y.tt=a):=by
      have hx:x.tt ∈ ({a,b}:ad ℕ):=g ▸ by simp
      have hy:y.tt ∈ ({a,b}:ad ℕ):=g ▸ by simp
      simp only[bh,bj] at hx hy;have r:x.tt≠y.tt:=by simpa using (bf.mp j).1
      rcases hx with h1 | h1<;>rcases hy with h2 | h2 <;>
       first | exact absurd (h1.trans h2.symm) r | exact inl ⟨h1,h2⟩ | exact inr ⟨h1,h2⟩
     simp only[f0,bi,bh,bj] at hz;rcases q with ⟨h1,h2⟩ | ⟨h1,h2⟩
     . rcases hz.1 with he | he<;>simp[w5,f1,h1,h2,<- he]
     . rcases hz.1 with he | he
       . simp only[w5,f1,af,beq_eq,i4];left;rw[h1,h2,bo,<- he]
       . simp only[w5,f1,af,beq_eq,i8];right;rw[h1,h2,bl,<- he]
  . cases nb with
    | false=>simp at n
    | true =>
     change insert z e={d} at f;have k:z ∉ e:=fun hm=>i (hs ▸ bw _ hm)
     have m:e=∅:=by
      have hc:=congrArg CU f;rw[bv k,cd] at hc;exact Finset.card_eq_zero.mp (by omega)
     subst m;have l:z=d:=AQ (by simpa using f);subst l;have hs':(ws.map J.tt).toFinset={a}:=by simpa using hs
     obtain ⟨x,rfl,hx⟩:=R1 j hs';simp only[g4,bi,bj] at hz
     have t:a=M^^^z:=by
      have:=congrArg (M^^^·) hz.1;simpa[<- BR] using this.symm
     simp[w5,f1,hx,t]
lemma Gc {M e:ℕ} {nb:ac} {zs:W ℕ} {ws:W J}
  (xd:(ws.map J.tt).Nodup) (zu:∀ w ∈ ws,w.tt&&&M=w.tt) (xb:e≠0) (xa:e≠M)
  (h:j0 (f0 M) (g4 M) e nb.toNat zs (ws.map J.tt).toFinset) (hle:zs.length<=2) :
  z7 nb M e (M^^^e) ws=true:=by
 have j:∀ a:ℕ,a&&&M=a->(M^^^a)&&&a=0/\(M^^^a)|||a=M:=by
  intro a ha;constructor
  . apply aw;intro r;have hr:=congrArg (fun n=>n.testBit r) ha;simp only[ar,ay,cp] at hr ⊢;revert hr;cases M.testBit r<;>cases a.testBit r<;>simp
  . apply aw;intro r;have hr:=congrArg (fun n=>n.testBit r) ha;simp only[ar,au,ay] at hr ⊢;revert hr;cases M.testBit r<;>cases a.testBit r<;>simp
 by_cases h1:zs.length<=1
 . have zw:=Z8 xd h h1
   cases ws with
   | nil=>simp[w5] at zw
   | cons a t =>
    cases t with
    | nil=>simpa[z7,w5] using zw
    | cons b t2 =>
     cases t2 with
     | nil =>
      simp only[w5,f1,af,beq_eq] at zw;simp only[z7,f1,af,beq_eq];rcases zw with h | h
      . right;right;left;exact h
      . right;right;right;left;exact h
     | cons _ _=>simp[w5] at zw
 . have zy:zs.length=2:=by omega
   have ze:=p3 h;rw[bR xd,cb,zy] at ze
   match zs,zy with
   | [z1,z2],_ =>
    have xv:∃ za o s1 g0,
      za.toNat+o.toNat<=nb.toNat /\
      r9 (f0 M) (g4 M) za (ws.map J.tt).toFinset z1 s1 /\
      r9 (f0 M) (g4 M) o s1 z2 g0/\g0={e}:=by
     rcases h with ⟨s1,⟨hs1,⟨g0,⟨zj,zd⟩ | ⟨xu,zj,zd⟩⟩⟩ | ⟨xw,hs1,⟨g0,⟨zj,zd⟩ | ⟨xu,zj,zd⟩⟩⟩⟩
     . exact ⟨false,false,s1,g0,by simp,hs1,zj,zd⟩
     . exact ⟨false,true,s1,g0,by simp;omega,hs1,zj,zd⟩
     . exact ⟨true,false,s1,g0,by simp;omega,hs1,zj,zd⟩
     . exact ⟨true,true,s1,g0,by cases nb<;>simp at xw xu,hs1,zj,zd⟩
    obtain ⟨za,o,s1,g0,zh,⟨A1,d,z,xk,hs0,rfl⟩,⟨A2,zr,s,xj,hs1,rfl⟩,zd⟩:=xv;have xr:z2 ∉ zr:=fun hm=>xj (hs1 ▸ bw _ hm)
    have xt:zr=∅:=by
     have hc:=congrArg CU zd;rw[bv xr,cd] at hc;exact Finset.card_eq_zero.mp (by omega)
    subst xt;have hz2g:z2=e:=AQ (by simpa using zd);subst z2;have hs1':insert z1 d=A2:=by simpa using hs1
    have zl:z1 ∉ d:=fun hm=>xk (hs0 ▸ bw _ hm)
    have x2:ws≠[]:=by
     intro he;subst he;simp only[List.map_nil,List.toFinset_nil] at hs0
     cases za
     . rcases z with ⟨a,_,_,rfl,_⟩;exact absurd (hs0 ▸ bx _ (by simp):a ∈ (∅:ad ℕ)) (BJ a)
     . rcases z with ⟨a,rfl,_⟩;exact absurd (hs0 ▸ bx _ (by simp):a ∈ (∅:ad ℕ)) (BJ a)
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
       have zb:=j a (xs ▸ zu x (by simp));simp only[f0,bi,bh,bj] at l;rcases m with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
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
       simp only[f0,bi,bh,bj] at zc;rcases xf with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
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
       obtain ⟨w,hw,zk⟩:=zg;simp only[f0,bi,bh,bj] at l
       have zi:e=z1&&&w\/e=z1|||w:=by
        rcases zk with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        . exact l.1
        . rcases l.1 with h | h
          . left;rw[h,bo]
          . right;rw[h,bl]
       have g:∀ p q:ℕ,(p&&&q)&&&p=p&&&q/\(p&&&q)|||p=p /\
         (p|||q)&&&p=p/\(p|||q)|||p=p|||q:=fun p q=>by
        refine ⟨?_,?_,?_,?_⟩<;>(apply aw;intro r;simp only[ar,au];cases p.testBit r<;>cases q.testBit r<;>rfl)
       simp only[z7,f1,af,beq_eq,i4,i8];rcases zn with rfl | rfl<;>rcases hw with rfl | rfl<;>rcases zi with h | h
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
         have h1:=bj.mp (bi.mp l).1;rw[<- xi] at h1;have:=congrArg (M^^^·) h1;simpa[<- BR] using this.symm
        simp only[z7,f1,af,beq_eq,i4,i8,u0];rcases zn with he | he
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
        obtain ⟨w,hw,zk⟩:=zg;simp only[f0,bi,bh,bj] at l
        have zi:e=z1&&&w\/e=z1|||w:=by
         rcases zk with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
         . exact l.1
         . rcases l.1 with h | h
           . left;rw[h,bo]
           . right;rw[h,bl]
        simp only[z7,f1,af,beq_eq,i4,i8,u0];rcases xp with rfl | rfl<;>rcases hw with rfl | rfl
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
       . rcases s with ⟨u,v,z0,rfl,_⟩;have xm:(insert z1 d).card=2:=by rw[hs1',BV z0]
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
        have xm:(insert z1 d).card=2:=by rw[hs1',BV z0]
        rw[bv zl] at xm;omega
       obtain ⟨c,xl⟩:=Finset.card_eq_one.mp zp;subst xl
       have m:(u=z1/\v=c)\/(u=c/\v=z1):=by
        have h1:u ∈ ({z1,c}:ad ℕ):=hs1' ▸ by simp
        have h2:v ∈ ({z1,c}:ad ℕ):=hs1' ▸ by simp
        simp only[bh,bj] at h1 h2
        rcases h1 with rfl | rfl<;>rcases h2 with rfl | rfl <;>
         first | exact absurd rfl z0 | exact inl ⟨rfl,rfl⟩ | exact inr ⟨rfl,rfl⟩
       have zz:({a,b,c}:ad ℕ)={x.tt,y.tt,w.tt}:=by
        rw[xg];ext q;simp only[AR,bh,bj];tauto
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
       simp only[f0,bi,bh,bj] at zc l
       have zi:e=z1&&&c\/e=z1|||c:=by
        rcases m with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        . exact l.1
        . rcases l.1 with h | h
          . left;rw[h,bo]
          . right;rw[h,bl]
       simp only[z7,f1,af,beq_eq,i4,i8]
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
def i1 (ws:W J) (l:ℕ):ℕ:=(ws.map fun w=>b9 w.c l).sum
lemma Za {M:ℕ} {e:W (ℕ×ℕ)} {d:W (ℕ×ℕ)}
  {ws:W J} (k:(ws.map J.tt).Nodup) (i:∀ w ∈ ws,e0 M e d w)
  {l:ℕ} (hl:l < d.length) :
  i1 ws l<=((ws.map J.tt).toFinset.filter (fun t=>g3 (d.getD l (0,0)).1 t=true)).card:=by
 induction ws with
 | nil=>simp[i1]
 | cons w f ih =>
  have hnd':=bf.mp k;have g:=i w (by simp);have h:∀ x ∈ f,e0 M e d x:=fun x hx=>i x (ch _ hx);have iht:=ih hnd'.2 h;have ⟨hc1,m⟩:=(n6 g).2 l hl;simp only[i1,bL,da,AE,AP]
  have j:w.tt ∉ (f.map J.tt).toFinset.filter (fun t=>g3 (d.getD l (0,0)).1 t=true) :=
   fun hm=>hnd'.1 (aF.mp (bi.mp hm).1)
  by_cases hf:g3 (d.getD l (0,0)).1 w.tt=true
  . simp only[hf,↓reduceIte,bv j];unfold i1 at iht;omega
  . have n:b9 w.c l=0:=by
     by_contra hne;exact hf (m (by omega))
    simp only[hf,n,Nat.zero_add];exact iht
def t0 (f:ℕ->ad ℕ) (d:W (ℕ×ℕ)) (k nu pz:ℕ) (ws:W J):Prop :=
 pz < 64^d.length /\
 ∀ l < d.length,
  let e:=(d.getD l (0,0)).1
  let lb_l:=(d.getD l (0,0)).2
  b9 pz l<=62 /\
  ∃ u un:ℕ,∃ av:ad ℕ,
   un+nu<=1 /\
   n2 (f0 e) (g4 e) u un (f e) av /\
   (∀ w ∈ ws,j8 e av (w.tt&&&e)) /\
   b9 pz l+lb_l+i1 ws l=32+u+k
lemma Zl {d:ℕ->ad ℕ} {e:W (ℕ×ℕ)} {k f nu2 pz:ℕ} {ws:W J}
  (h:t0 d e k nu2 pz ws) (hle:f<=nu2) :
  t0 d e k f pz ws:=by
 refine ⟨h.1,fun l hl=>?_⟩;obtain ⟨j,u,un,av,hun,hr,i,g⟩:=h.2 l hl;exact ⟨j,u,un,av,by omega,hr,i,g⟩
lemma E8 {M e:ℕ} {avM_fn:ℕ->ad ℕ} {n:W (ℕ×ℕ)} {d:W (ℕ×ℕ)}
  (s:∀ p ∈ d,p.1&&&M=p.1/\e&&&p.1≠0/\e&&&p.1≠p.1 /\
   1<=p.2/\¬ k8 (f0 p.1) (g4 p.1) (e&&&p.1) (p.2 - 1) 1 (avM_fn p.1))
  {k nu pz:ℕ} {zs:W ℕ} {ws:W J}
  (z2:(ws.map J.tt).Nodup) (y:∀ w ∈ ws,e0 M n d w)
  (j:t0 avM_fn d k nu pz ws)
  (z0:j0 (f0 M) (g4 M) e nu zs (ws.map J.tt).toFinset) (hle:zs.length<=k) :
  pz&&&f9 d.length=f9 d.length:=by
 rw[v6 d.length pz j.1];intro l hl
 have v:d.getD l (0,0) ∈ d:=by
  rw[cw,cx hl];exact cc hl
 obtain ⟨f,q,o,hlb1,z1⟩:=s _ v;obtain ⟨_,u,un,av,z,r,h,heq⟩:=j.2 l hl
 have i:∀ t ∈ (ws.map J.tt).toFinset,j8 (d.getD l (0,0)).1 av (t&&&(d.getD l (0,0)).1):=by
  intro t ht;obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp ht);exact h w hw
 obtain ⟨m,hm_le,x⟩:=Fk f q o zs nu (ws.map J.tt).toFinset av z0 i;have g:=Gg r x
 have hge_lb:(d.getD l (0,0)).2<=u+m:=by
  by_contra hlt;exact z1 (K1 g (by omega) z)
 have hfc:=Za z2 y hl;omega
lemma Yv {k m i:ℕ} {d:ac} {g sz ls pz:ℕ} {ws l:W J} {a b:J} :
  ∀ (l1 j:W J) (e:ℕ) (f:W J) (c:i3),
   (c ∈ j9 k m i d g sz ls pz ws a b (e9 d a) (e9 d b)
      (lor e (c9 d l1)) (e7 l (l1.reverse++j) f) f false \/
    c ∈ j9 k m i d g sz ls pz ws a b (e9 d a) (e9 d b)
      (lor e (c9 d l1)) (e7 l (l1.reverse++j) f) f true) ->
   c ∈ k6 k m i d g sz ls pz ws a (e9 d a) l (l1++(b::f)) j e:=by
 intro l1;induction l1 with
 | nil =>
  intro j e f c hc;simp only[cq,k6,bp,BW,B1,i8,cs] at hc ⊢;rcases hc with h | h
  . exact inl (inl h)
  . exact inl (inr h)
 | cons y ys ih =>
  intro j e f c hc;simp only[ci,k6,bp];right;apply ih (y::j) (lor e (e9 d y)) f c;simpa[be,bd,o7,i8,bk] using hc
lemma Yw {j k h:ℕ} {d:ac} {g sz ls pz:ℕ} {ws:W J} {a b:J} :
  ∀ (l0 i:W J) (e:ℕ) (l1 f:W J) (c:i3),
   (c ∈ j9 j k h d g sz ls pz ws a b (e9 d a) (e9 d b)
      (lor (lor e (c9 d l0)) (c9 d l1)) (e7 (l0.reverse++i) l1.reverse f) f false \/
    c ∈ j9 j k h d g sz ls pz ws a b (e9 d a) (e9 d b)
      (lor (lor e (c9 d l0)) (c9 d l1)) (e7 (l0.reverse++i) l1.reverse f) f true) ->
   c ∈ i6 j k h d g sz ls pz ws (l0++(a::(l1++(b::f)))) i e:=by
 intro l0;induction l0 with
 | nil =>
  intro i e l1 f c hc;simp only[cq,i6,bp,BW,B1,i8,cs] at hc ⊢;left;exact Yv l1 [] e f c (by simpa using hc)
 | cons y ys ih =>
  intro i e l1 f c hc;simp only[ci,i6,bp];right;apply ih (y::i) (lor e (e9 d y)) l1 f c;simpa[be,bd,o7,i8,bk] using hc
lemma aE {i j g:ℕ} {f sz ls pz:ℕ} {ws:W J} {a:J} :
  ∀ (l0 h:W J) (d:ℕ) (e:W J) (c:i3),
   c ∈ F5 i j g f sz ls pz ws a (lor d (c9 false l0)) ((l0.reverse++h).reverse++e) e ->
   c ∈ w6 i j g f sz ls pz ws (l0++(a::e)) h d:=by
 intro l0;induction l0 with
 | nil =>
  intro h d e c hc;simp only[cq,w6,bp,BW,B1,i8,cs] at hc ⊢;left;exact hc
 | cons y ys ih =>
  intro h d e c hc;simp only[ci,w6,bp];right;apply ih (y::h) (lor d y.s0) e c;simpa[be,bd,o7,e9,i8,bk] using hc
lemma Gq {l1 l2:W J} (hp:l1.Perm l2) (l:ℕ):i1 l1 l=i1 l2 l :=
 (hp.map _).sum_eq
lemma Yh {M:ℕ} {y:ℕ->ad ℕ} {zh:W (ℕ×ℕ)} {e:W (ℕ×ℕ)}
  {k nu pz:ℕ} {ws r:W J} {a b nw:J} (m:ac)
  (j:e0 M zh e a) (n:e0 M zh e b)
  (s:nw.tt=if m then a.tt|||b.tt else a.tt&&&b.tt)
  (zd:nw.c=(if m then a.a&&&b.a else a.a|||b.a)|||(if m then a.b|||b.b else a.b&&&b.b))
  (zq:nw.tt ∈ f0 M a.tt b.tt)
  (v:ws.Perm (a::b::r))
  (ze:t0 y e (k+1) nu pz ws)
  (zl:∀ l < e.length,32<=b9 pz l)
  (z2 z1:ac) :
  let z0:=(pz+(a.c&&&b.c)) - nw.c
  let pz':=match z2,z1 with
   | false,false=>z0
   | true,false=>z0 - a.c
   | false,true=>z0 - b.c
   | true,true=>(z0 - a.c) - b.c
  let xb:=match z2,z1 with
   | false,false=>nw::r
   | true,false=>nw::a::r
   | false,true=>nw::b::r
   | true,true=>nw::a::b::r
  t0 y e k nu pz' xb /\
  (z0 < 64^e.length/\∀ l < e.length,b9 z0 l<=62 /\
   b9 z0 l+b9 nw.c l=b9 pz l+b9 (a.c&&&b.c) l):=by
 have g:=n6 j;have h:=n6 n;have zn:a.c&&&b.c < 64^e.length:=v5 g.1
 have zp:nw.c < 64^e.length:=by
  rw[zd];cases m<;>simp only[↓reduceIte,ae]
  . exact u6 (u6 j.ha.1 n.ha.1) (v5 j.hb.1)
  . exact u6 (v5 j.ha.1) (u6 j.hb.1 n.hb.1)
 have z:∀ l < e.length,b9 nw.c l<=1:=by
  intro l hl;rw[zd];have h1:=(j.ha.2 l hl).1;have h2:=(j.hb.2 l hl).1;have h3:=(n.ha.2 l hl).1;have h4:=(n.hb.2 l hl).1
  cases m<;>simp only[↓reduceIte,ae,v8,q2]
  . exact aL h1 h2 h3 h4
  . exact aR h1 h2 h3 h4
 have zg:∀ l < e.length,b9 (a.c&&&b.c) l<=1:=by
  intro l hl;rw[v8];have h1:=(g.2 l hl).1;have h2:=(h.2 l hl).1;exact (T4 h1 h2).1
 have zm:=Z3 e.length pz (a.c&&&b.c) ze.1 zn (fun l hl=>by
  have:=(ze.2 l hl).1;have:=zg l hl;omega)
 have o:=l9 e.length (pz+(a.c&&&b.c)) nw.c zm.1 zp (fun l hl=>by
  rw[zm.2 l hl];have:=zl l hl;have:=z l hl;omega)
 have xa:=Ys j n m
 have d:∀ l < e.length,b9 ((pz+(a.c&&&b.c)) - nw.c) l<=62 /\
   31<=b9 ((pz+(a.c&&&b.c)) - nw.c) l /\
   b9 ((pz+(a.c&&&b.c)) - nw.c) l+b9 nw.c l=b9 pz l+b9 (a.c&&&b.c) l:=by
  intro l hl;rw[o.2 l hl,zm.2 l hl];have zw:=(ze.2 l hl).1;have h32:=zl l hl;have hcz:=z l hl;have hle_cz:b9 (a.c&&&b.c) l<=b9 nw.c l:=by rw[zd];exact xa l hl
  omega
 have i:∀ l (hl:l < e.length),
   let zo:=(e.getD l (0,0)).1;let lb_l:=(e.getD l (0,0)).2
   ∃ u' un':ℕ,∃ av':ad ℕ,
    un'+nu<=1 /\
    n2 (f0 zo) (g4 zo) u' un' (y zo) av' /\
    (∀ w ∈ (nw::a::b::r),j8 zo av' (w.tt&&&zo)) /\
    b9 ((pz+(a.c&&&b.c)) - nw.c) l+lb_l+i1 (nw::r) l=32+u'+k:=by
  intro l hl;obtain ⟨_,u,un,av,zt,zc,f,heq⟩:=ze.2 l hl;have q:a ∈ ws:=v.mem_iff.mpr (by simp);have p:b ∈ ws:=v.mem_iff.mpr (by simp);have zb:∀ x ∈ r,x ∈ ws:=fun x hx=>v.mem_iff.mpr (by simp[hx])
  have hsum_ws:i1 ws l=b9 a.c l+b9 b.c l+i1 r l:=by
   rw[Gq v l];simp only[i1,bL,da];omega
  have hsum_nwr:i1 (nw::r) l=b9 nw.c l+i1 r l:=by
   simp only[i1,bL,da]
  have ⟨_,_,zk⟩:=d l hl;have zz:=(g.2 l hl).1;have zy:=(h.2 l hl).1
  by_cases t:b9 a.c l=0/\b9 b.c l=0
  . rcases Fw av (f a q) (f b p) zq with za | ⟨a',ha',b',hb',hab',hz'⟩
    . refine ⟨u+1,un,av,zt,Fs zc,?_,?_⟩
      . intro w hw;simp only[aN] at hw;rcases hw with rfl | hwa | hwb | zj
        . exact za
        . rw[hwa];exact f a q
        . rw[hwb];exact f b p
        . exact f w (zb w zj)
      . have x1:b9 (a.c&&&b.c) l=0:=by rw[v8,t.1,t.2];rfl
        omega
    . refine ⟨u+1,un,insert (nw.tt&&&(e.getD l (0,0)).1) av,zt,Fu zc ha' hb' hab' hz',?_,?_⟩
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
      . have x1:b9 (a.c&&&b.c) l=0:=by rw[v8,t.1,t.2];rfl
        omega
  . have zs:b9 a.c l=1\/b9 b.c l=1:=by omega
    have za:j8 (e.getD l (0,0)).1 av (nw.tt&&&(e.getD l (0,0)).1):=by
     rcases zs with zv | zu
     . rcases (v7 _ _).mp ((g.2 l hl).2 zv) with h0 | h1
       . rw[s];cases m<;>simp only[↓reduceIte,ae]
         . rw[t7,h0];left;simp
         . rw[u9,h0,BQ];exact f b p
       . rw[s];cases m<;>simp only[↓reduceIte,ae]
         . rw[t7,h1,bo,bn,cm];exact f b p
         . rw[u9,h1,bl,A6 (by rw[bn,cm])];right;left;rfl
     . rcases (v7 _ _).mp ((h.2 l hl).2 zu) with h0 | h1
       . rw[s];cases m<;>simp only[↓reduceIte,ae]
         . rw[t7,h0];left;simp
         . rw[u9,h0,cs];exact f a q
       . rw[s];cases m<;>simp only[↓reduceIte,ae]
         . rw[t7,h1,bn,cm];exact f a q
         . rw[u9,h1,A6 (by rw[bn,cm])];right;left;rfl
    refine ⟨u,un,av,zt,zc,?_,?_⟩
    . intro w hw;simp only[aN] at hw;rcases hw with rfl | hwa | hwb | zj
      . exact za
      . rw[hwa];exact f a q
      . rw[hwb];exact f b p
      . exact f w (zb w zj)
    . have hrel:=(aK zz zy).2 zs;rw[v8] at zk;omega
 refine ⟨?_,o.1,fun l hl=>⟨(d l hl).1,(d l hl).2.2⟩⟩
 cases z2<;>cases z1
 . refine ⟨o.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=i l hl;exact ⟨(d l hl).1,u',un',av',hun',hr',fun w hw=>hav' w (by simp only[aN] at hw ⊢;tauto),heq'⟩
 . have zx:=l9 e.length ((pz+(a.c&&&b.c)) - nw.c) b.c o.1 h.1
    (fun l hl=>by have:=(d l hl).2.1;have:=(h.2 l hl).1;omega)
   refine ⟨zx.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=i l hl;have zw:=(d l hl).1;have x2:=(d l hl).2.1;have zu:=(h.2 l hl).1;rw[zx.2 l hl];refine ⟨by omega,u',un',av',hun',hr',fun w hw=>hav' w (by simp only[aN] at hw ⊢;tauto),?_⟩
   have zi:i1 (nw::b::r) l=b9 b.c l+i1 (nw::r) l:=by
    simp only[i1,bL,da];omega
   dsimp only at heq' ⊢;rw[zi];omega
 . have zf:=l9 e.length ((pz+(a.c&&&b.c)) - nw.c) a.c o.1 g.1
    (fun l hl=>by have:=(d l hl).2.1;have:=(g.2 l hl).1;omega)
   refine ⟨zf.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=i l hl;have zw:=(d l hl).1;have x2:=(d l hl).2.1;have zv:=(g.2 l hl).1;rw[zf.2 l hl];refine ⟨by omega,u',un',av',hun',hr',fun w hw=>hav' w (by simp only[aN] at hw ⊢;tauto),?_⟩
   have zi:i1 (nw::a::r) l=b9 a.c l+i1 (nw::r) l:=by
    simp only[i1,bL,da];omega
   dsimp only at heq' ⊢;rw[zi];omega
 . have zf:=l9 e.length ((pz+(a.c&&&b.c)) - nw.c) a.c o.1 g.1
    (fun l hl=>by have:=(d l hl).2.1;have:=(g.2 l hl).1;omega)
   have zr:=l9 e.length (((pz+(a.c&&&b.c)) - nw.c) - a.c) b.c zf.1 h.1
    (fun l hl=>by rw[zf.2 l hl];have:=(d l hl).2.1;have:=(g.2 l hl).1;have:=(h.2 l hl).1;omega)
   refine ⟨zr.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=i l hl;have zw:=(d l hl).1;have x2:=(d l hl).2.1;have zv:=(g.2 l hl).1;have zu:=(h.2 l hl).1;rw[zr.2 l hl,zf.2 l hl];refine ⟨by omega,u',un',av',hun',hr',hav',?_⟩
   have zi:i1 (nw::a::b::r) l=b9 a.c l+b9 b.c l+i1 (nw::r) l:=by
    simp only[i1,bL,da];omega
   dsimp only at heq' ⊢;rw[zi];omega
lemma Yn {M:ℕ} {m:ℕ->ad ℕ} {zc:W (ℕ×ℕ)} {d:W (ℕ×ℕ)}
  (y:∀ p ∈ d,p.1&&&M=p.1)
  {k pz:ℕ} {ws r:W J} {a nw:J}
  (zd:e0 M zc d a)
  (za:nw.tt=M^^^a.tt) (ze:nw.c=a.c)
  (z2:nw.tt ∈ g4 M a.tt)
  (v:ws.Perm (a::r))
  (n:t0 m d (k+1) 1 pz ws)
  (i:∀ l < d.length,32<=b9 pz l)
  (o:ac) :
  let z:=pz - a.c
  let pz':=if o then z - a.c else z
  let zh:=if o then nw::a::r else nw::r
  t0 m d k 0 pz' zh /\
  (z < 64^d.length/\∀ l < d.length,b9 z l<=62/\b9 z l=b9 pz l - b9 a.c l):=by
 have g:=n6 zd
 have e:=l9 d.length pz a.c n.1 g.1 (fun l hl=>by
  have:=i l hl;have:=(g.2 l hl).1;omega)
 have h:∀ l (hl:l < d.length),
   let z1:=(d.getD l (0,0)).1;let lb_l:=(d.getD l (0,0)).2
   ∃ u' un':ℕ,∃ av':ad ℕ,
    un'+0<=1 /\
    n2 (f0 z1) (g4 z1) u' un' (m z1) av' /\
    (∀ w ∈ (nw::a::r),j8 z1 av' (w.tt&&&z1)) /\
    b9 (pz - a.c) l+lb_l+i1 (nw::r) l=32+u'+k:=by
  intro l hl
  have zb:d.getD l (0,0) ∈ d:=by
   rw[cw,cx hl];exact cc hl
  obtain ⟨_,u,un,av,hun,t,f,heq⟩:=n.2 l hl;have j:a ∈ ws:=v.mem_iff.mpr (by simp);have s:∀ x ∈ r,x ∈ ws:=fun x hx=>v.mem_iff.mpr (by simp[hx])
  have hsum_ws:i1 ws l=b9 a.c l+i1 r l:=by
   rw[Gq v l];simp only[i1,bL,da]
  have hsum_nwr:i1 (nw::r) l=b9 a.c l+i1 r l:=by
   simp only[i1,bL,da,ze]
  have hca1:=(g.2 l hl).1;have zg:=i l hl;rw[e.2 l hl]
  by_cases hca0:b9 a.c l=0
  . rcases Fx (y _ zb) av (f a j) z2 with q | ⟨a',ha',hz'⟩
    . refine ⟨u+1,un,av,by omega,Fs t,?_,by omega⟩;intro w hw;simp only[aN] at hw;rcases hw with rfl | hwa | z0
      . exact q
      . rw[hwa];exact f a j
      . exact f w (s w z0)
    . refine ⟨u+1,un+1,insert (nw.tt&&&(d.getD l (0,0)).1) av,by omega,Fv t ha' hz',?_,by omega⟩;intro w hw;simp only[aN] at hw;rcases hw with rfl | hwa | z0
      . exact inr (inr (cg _ _))
      . rw[hwa];rcases f a j with h0 | h1 | hm
        . exact inl h0
        . exact inr (inl h1)
        . exact inr (inr (cv hm))
      . rcases f w (s w z0) with h0 | h1 | hm
        . exact inl h0
        . exact inr (inl h1)
        . exact inr (inr (cv hm))
  . have hca1':b9 a.c l=1:=by omega
    have q:j8 (d.getD l (0,0)).1 av (nw.tt&&&(d.getD l (0,0)).1):=by
     rw[za,J8 (y _ zb)];rcases (v7 _ _).mp ((g.2 l hl).2 hca1') with h0 | h1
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
   have hsc:i1 (nw::a::r) l=b9 a.c l+i1 (nw::r) l:=by
    simp only[i1,bL,da];omega
   rw[e.2 l hl] at heq';omega
lemma Z5 {M:ℕ} {d u:W (ℕ×ℕ)}
  (i g sz ls pz:ℕ) (e:ac) (l:ℕ->ℕ->W J->ac) (ws:W J)
  (z1:∀ w ∈ ws,e0 M d u w)
  (zb:sz<=g) (ze:e=ble (succ sz) g) :
  ∀ n f,
   ws=f.reverse++n ->
   (w6 M (2^d.length - 1) i g sz ls pz ws n f (b3 f)).any (fun s=>l s.ls s.pz s.ws)=true ->
    C9 M (2^d.length - 1) i (b3 ws) ls pz e l ws n f=true:=by
 have z:ble sz g=true:=ble_eq.mpr zb;intro n;induction n with
 | nil=>intro _ _ h;cases h
 | cons a m ih =>
  intro f y h;simp only[w6,aq,af] at h;change AA (motive:=fun _=>ac) (C9 M (2^d.length - 1) i (b3 ws) ls pz e l ws m (a::f)) true _=true;rw[f1,af];rcases h with h1 | h2
  . left;unfold F5 at h1
    cases hp':B6 ls a.tt (xor M a.tt)
    . simp only[hp',aj,↓reduceIte,bc,ae] at h1
    cases hg':beq (land (sub pz a.c) i) i
    . simp only[hp',hg',ai,aj,ae,↓reduceIte,bc] at h1
    cases hf':v3 M (xor M a.tt) ws
    . simp only[hp',hg',hf',ai,aj,ae,↓reduceIte,bc] at h1
    simp only[hp',hg',hf',ai,ae,↓reduceIte,aq,m1,List.any_cons,bc,bq,z,ak,<- ze,m5,af] at h1;simp only[Bd,g5,B4,k7,m5]
    have p:beq (lor (c9 false ws) a.s1) (2^d.length - 1)=true:=by
     have z0:a ∈ ws:=y ▸ by simp
     have o:=z1 a z0
     have zc:∀ r,d.length<=r->(c9 false ws|||a.s1).testBit r=false:=fun r hr=>by
      rw[au,m0,n0 o]
      have h1:ws.any (fun w=>(e9 false w).testBit r)=false:=by
       simp only[AO];intro w hw;change ¬ w.s0.testBit r=true;rw[n5 (z1 w hw)];simp[show ¬ r < d.length by omega]
      simp[h1,show ¬ r < d.length by omega]
     have k:∀ (x:ℕ),lor (lor (c9 false f) (c9 false m)) a.a0=x ->
       (x=2^d.length - 1\/lor x a.s0=2^d.length - 1) ->
       lor (c9 false ws) a.s1=2^d.length - 1:=by
      intro x hx v;apply aw;intro r;rw[i8,ax]
      by_cases hr:r < d.length
      . simp only[hr,decide_true]
        have t:(x|||a.s0).testBit r=true:=by
         rcases v with rfl | v
         . rw[au,ax];simp[hr]
         . rw[<- i8,v,ax];simp[hr]
        rw[<- hx] at t
        have q:c9 false ws|||a.s1=((c9 false f|||c9 false m)|||a.a0)|||a.s0:=by
         rw[y,A7,Aj,o7,<- aQ o];apply aw;intro j;simp only[au,e9]
         cases (c9 false f).testBit j<;>cases (c9 false m).testBit j<;>cases a.s0.testBit j<;>cases a.a0.testBit j<;>rfl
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
lemma Q5 {L pz δ c:ℕ}
  (n:pz < 64^L) (j:∀ l < L,32<=b9 pz l)
  (hδ_lt:δ < 64^L) (hδ_le:∀ l < L,b9 δ l<=1)
  (k:c < 64^L) (m:∀ l < L,b9 c l<=1)
  (h1:beq (land (sub pz δ) (f9 L)) (f9 L)=true)
  (h2:beq (land (sub (sub pz δ) c) (f9 L)) (f9 L)=true) :
  beq (land (sub pz c) (f9 L)) (f9 L)=true:=by
 have d:=l9 L pz δ n hδ_lt (fun l hl=>by have:=j l hl;have:=hδ_le l hl;omega)
 have i:∀ l < L,32<=b9 (pz - δ) l :=
  (v6 L (pz - δ) d.1).mp (by simpa[i4,beq_eq] using h1)
 have f:=l9 L (pz - δ) c d.1 k (fun l hl=>by have:=i l hl;have:=m l hl;omega)
 have g:∀ l < L,32<=b9 (pz - δ - c) l :=
  (v6 L (pz - δ - c) f.1).mp (by simpa[i4,beq_eq] using h2)
 have e:=l9 L pz c n k (fun l hl=>by have:=j l hl;have:=m l hl;omega)
 exact beq_eq.mpr ((v6 L (pz - c) e.1).mpr fun l hl=>by
  have hA:=d.2 l hl;have hB:=f.2 l hl;have hC:=e.2 l hl;have hG:=g l hl;omega)
lemma Fz {L x1 y1 x2 y2:ℕ}
  (h:x1 < 64^L/\∀ l < L,b9 x1 l<=1)
  (f:y1 < 64^L/\∀ l < L,b9 y1 l<=1)
  (g:x2 < 64^L/\∀ l < L,b9 x2 l<=1)
  (e:y2 < 64^L/\∀ l < L,b9 y2 l<=1) :
  lor (land x1 y1) (land x2 y2) < 64^L /\
  ∀ l < L,b9 (lor (land x1 y1) (land x2 y2)) l<=1:=by
 have d:∀ a b:ℕ,a < 64^L->b < 64^L->(a&&&b) < 64^L/\(a|||b) < 64^L:=by
  intro a b ha hb;have i:(64:ℕ)^L=2^(6*L):=by rw[BP]
  rw[i] at ha hb ⊢;constructor
  . exact Nat.and_lt_two_pow a hb
  . exact Nat.or_lt_two_pow ha hb
 have h1:=(d x1 y1 h.1 f.1).1;have h2:=(d x2 y2 g.1 e.1).1;refine ⟨(d _ _ h1 h2).2,fun l hl=>?_⟩;simp only[i8,i4,q2,v8];have a1:=h.2 l hl;have b1:=f.2 l hl;have a2:=g.2 l hl;have b2:=e.2 l hl
 have:∀ p q r s:ℕ,p<=1->q<=1->r<=1->s<=1->((p&&&q)|||(r&&&s))<=1:=by
  intro p q r s hp hq hr hs
  interval_cases p<;>interval_cases q<;>interval_cases r<;>interval_cases s<;>decide
 exact this _ _ _ _ a1 b1 a2 b2
lemma T3 {M:ℕ} {e d:W (ℕ×ℕ)} {w:J} (hw:e0 M e d w) :
  w.nc < 64^d.length/\∀ l < d.length,b9 w.nc l<=1:=by
 have hc:=n6 hw;have h1:o2 d.length < 64^d.length:=Ad d.length;have f:(64:ℕ)^d.length=2^(6*d.length):=by rw[BP]
 rw[hw.hnc];refine ⟨by rw[f];exact Nat.xor_lt_two_pow (f ▸ h1) (f ▸ hc.1),fun l hl=>?_⟩;rw[K4,J0 d.length l hl];have hcl:=(hc.2 l hl).1
 interval_cases b9 w.c l<;>decide
lemma Fp {M:ℕ} {e j:W (ℕ×ℕ)} {ws:W J} {a b:J} (f:ac)
  (k:∀ w ∈ ws,e0 M e j w) (ha:a ∈ ws) (hb:b ∈ ws)
  (h:lor (b3 ws) (land (if f then lor a.lo b.lo else land a.lo b.lo)
   (xor (if f then lor a.lo b.lo else land a.lo b.lo)
        (if f then lor a.hi b.hi else land a.hi b.hi)))=2^e.length - 1) :
  b3 ws=2^e.length - 1:=by
 apply aw;intro r;have ha':=k a ha;have hb':=k b hb;have g:=congrArg (fun x=>x.testBit r) h;rw[i8,i4,u0,au,ar,ay] at g;rw[<- g]
 cases d:(b3 ws).testBit r
 . simp only[ao]
   have m:a.s0.testBit r=false:=by
    by_contra h1;have ht:a.s0.testBit r=true:=by cases h2:a.s0.testBit r<;>simp_all
    have i:(b3 ws).testBit r=true:=by
     rw[m5,m0,bz];exact ⟨a,ha,ht⟩
    rw[i] at d;cases d
   have l:b.s0.testBit r=false:=by
    by_contra h1;have ht:b.s0.testBit r=true:=by cases h2:b.s0.testBit r<;>simp_all
    have i:(b3 ws).testBit r=true:=by
     rw[m5,m0,bz];exact ⟨b,hb,ht⟩
    rw[i] at d;cases d
   rw[ha'.hs0,ha'.hs1,ar,ay] at m;rw[hb'.hs0,hb'.hs1,ar,ay] at l
   cases f<;>simp only[ae,↓reduceIte,i4,i8,ar,au] <;>
   cases hal:a.lo.testBit r<;>cases hah:a.hi.testBit r<;>cases hbl:b.lo.testBit r<;>cases hbh:b.hi.testBit r<;>simp_all
 . simp
lemma aI {M:ℕ} {d e:W (ℕ×ℕ)} {a b:J}
  (ha:e0 M d e a) (hb:e0 M d e b) (f:ac) (r:ℕ) :
  (let g:=if f then lor a.lo b.lo else land a.lo b.lo
   let h:=if f then lor a.hi b.hi else land a.hi b.hi
   land g (xor g h)).testBit r=true->a.s0.testBit r=true\/b.s0.testBit r=true:=by
 cases f <;>
  simp only[ae,↓reduceIte,ha.hs0,ha.hs1,hb.hs0,hb.hs1,
   i4,i8,u0,ar,au,ay] <;>
  cases a.lo.testBit r<;>cases a.hi.testBit r<;>cases b.lo.testBit r<;>cases b.hi.testBit r<;>simp
lemma aJ {M:ℕ} {d e:W (ℕ×ℕ)} {a b:J}
  (ha:e0 M d e a) (hb:e0 M d e b) (f:ac) (r:ℕ) :
  (let g:=if f then lor a.lo b.lo else land a.lo b.lo
   let h:=if f then lor a.hi b.hi else land a.hi b.hi
   xor g h).testBit r=true->a.s1.testBit r=true\/b.s1.testBit r=true:=by
 cases f <;>
  simp only[ae,↓reduceIte,ha.hs1,hb.hs1,
   i4,i8,u0,ar,au,ay] <;>
  cases a.lo.testBit r<;>cases a.hi.testBit r<;>cases b.lo.testBit r<;>cases b.hi.testBit r<;>simp
lemma S1 {ws e f d:W J} {a b w:J}
  (g:ws=e.reverse++a::(f.reverse++b::d)) (h:w ∈ e7 e f d):w ∈ ws:=by
 rw[g];unfold e7 at h;simp only[bp,List.mem_reverse] at h ⊢;rcases h with h | h | h<;>simp[h]
lemma R0 {M:ℕ} {d f:W (ℕ×ℕ)} {guard:ℕ} {ws i j h:W J} {a b k:J} {isOr:ac}
  (l:∀ w ∈ ws,e0 M d f w) (g:ws=i.reverse++a::(j.reverse++b::h))
  (hk:k=a\/k=b)
  (o:c9 false (e5 guard isOr a b::k::e7 i j h)=2^d.length - 1) :
  b3 ws=2^d.length - 1:=by
 rw[m5];have ha:e0 M d f a:=l a (g ▸ by simp)
 have hb:e0 M d f b:=l b (g ▸ by simp)
 apply aw;intro r;rw[ax,m0]
 by_cases hr:r < d.length
 . simp only[hr,decide_true,bz]
   have n:(c9 false (e5 guard isOr a b::k::e7 i j h)).testBit r=true:=by
    rw[o,ax];simp[hr]
   rw[m0,bz] at n;rcases n with ⟨w,m,e⟩;simp only[aN] at m;rcases m with rfl | rfl | p
   . rcases aI ha hb isOr r e with ha' | hb'
     . exact ⟨a,g ▸ by simp,ha'⟩
     . exact ⟨b,g ▸ by simp,hb'⟩
   . rcases hk with rfl | rfl
     . exact ⟨w,g ▸ by simp,e⟩
     . exact ⟨w,g ▸ by simp,e⟩
   . exact ⟨w,S1 g p,e⟩
 . simp only[hr,decide_false,AO];intro w hw;change ¬ w.s0.testBit r=true;rw[n5 (l w hw)];simp[hr]
lemma Yb (ws:W J) (r:ℕ) :
  (e6 ws).testBit r=true <->
   ∃ l1 w1 l2 w2 l3,ws=l1++w1::l2++w2::l3/\w1.s1.testBit r=true/\w2.s1.testBit r=true:=by
 induction ws with
 | nil =>
  simp only[e6,cp,ae,false_iff,not_exists];intro l1 w1 l2 w2 l3 ⟨h,_⟩;cases l1<;>cases h
 | cons w tl ih =>
  simp only[e6,au,ar,af,ah,Ap,bz,ih];constructor
  . rintro (⟨hw,⟨w2,f,e⟩⟩ | ⟨l1,w1,l2,w2,l3,g,h1,h2⟩)
    . obtain ⟨l2,l3,rfl⟩:=AX f;exact ⟨[],w,l2,w2,l3,by simp,hw,e⟩
    . exact ⟨w::l1,w1,l2,w2,l3,by simp[g],h1,h2⟩
  . rintro ⟨l1,w1,l2,w2,l3,d,h1,h2⟩
    cases l1 with
    | nil =>
     simp only[cq] at d;rcases d with ⟨rfl,rfl⟩;left;exact ⟨h1,⟨w2,by simp,h2⟩⟩
    | cons x l1' =>
     simp only[ci,List.cons.injEq] at d;rcases d with ⟨rfl,rfl⟩;right;exact ⟨l1',w1,l2,w2,l3,rfl,h1,h2⟩
lemma E4 {M:ℕ} {e q:W (ℕ×ℕ)} {n:ℕ}
  {ws k l d:W J} {a b i w:J} {p:ac}
  (zt:(ws.map J.tt).Nodup) (zh:∀ u ∈ ws,e0 M e q u)
  (z:ws=k.reverse++a::(l.reverse++b::d))
  (zj:i=a\/i=b) (t:w ∈ e7 k l d)
  (v:m8 ((2^e.length - 1)^^^e6 ws) w=false) :
  l5 (2^e.length - 1) (e5 n p a b::i::e7 k l d)=false:=by
 set o:=2^e.length - 1
 have ha:e0 M e q a:=zh a (z ▸ by simp)
 have hb:e0 M e q b:=zh b (z ▸ by simp)
 have zc:w ∈ ws:=S1 z t;have s:e0 M e q w:=zh w zc
 have j:(a::b::e7 k l d).map J.tt |>.Nodup:=by
  have hp:List.Perm (a::b::e7 k l d) ws:=by
   rw[z];unfold e7;have h1:List.Perm (k.reverse++a::(l.reverse++b::d)) (a::(k.reverse++(l.reverse++b::d))):=BE
   have h2:List.Perm (k.reverse++(l.reverse++b::d)) (b::(k.reverse++(l.reverse++d))):=by
    rw[<- bd];exact List.perm_middle.trans (by simp)
   exact (h1.trans (List.Perm.cons a h2)).symm
  exact (hp.map J.tt).nodup_iff.mpr zt
 have zo:w.tt≠a.tt:=fun zk=>(bf.mp j).1 (zk ▸ az.mpr ⟨w,ch _ t,rfl⟩);have zn:w.tt≠b.tt:=fun zk=>(bf.mp (bf.mp j).2).1 (zk ▸ az.mpr ⟨w,t,rfl⟩);have z1:(e7 k l d).map J.tt |>.Nodup:=(bf.mp (bf.mp j).2).2
 set g:=e5 n p a b::i::e7 k l d
 have za:∀ r,w.s1.testBit r=true->(e6 ws).testBit r=false->(e6 g).testBit r=false:=by
  intro r z2 zi;by_contra htrue;have ht:(e6 g).testBit r=true:=by cases h:(e6 g).testBit r<;>simp_all
  rw[Yb] at ht;have x:∀ u ∈ ws,u.s1.testBit r=true->u=w:=fun u hu zq=>J1 ws r zi u hu w zc zq z2;have ha0:a.s1.testBit r=false:=by cases h:a.s1.testBit r with | false=>rfl | true=>exact absurd (congrArg J.tt (x a (z ▸ by simp) h)).symm zo
  have hb0:b.s1.testBit r=false:=by cases h:b.s1.testBit r with | false=>rfl | true=>exact absurd (congrArg J.tt (x b (z ▸ by simp) h)).symm zn
  have zl:(e5 n p a b).s1.testBit r=false:=by
   cases h:(e5 n p a b).s1.testBit r with
   | false=>rfl
   | true=>rcases aJ ha hb p r h with ha' | hb'<;>simp_all
  have zw:i.s1.testBit r=false:=by rcases zj with rfl | rfl<;>assumption
  rcases ht with ⟨l1,u1,l2,u2,l3,y,zd,zr⟩
  have ze:∃ l1',l1=e5 n p a b::i::l1':=by
   cases l1 with
   | nil=>simp only[g,cq] at y;rw[<- (List.cons.inj y).1,zl] at zd;cases zd
   | cons x1 l1a =>
    cases l1a with
    | nil=>simp only[g,ci,cq] at y;rw[<- (List.cons.inj (List.cons.inj y).2).1,zw] at zd;cases zd
    | cons x2 l1'=>simp only[g,ci] at y;exact ⟨l1',by rw[(List.cons.inj y).1,(List.cons.inj (List.cons.inj y).2).1]⟩
  rcases ze with ⟨l1',rfl⟩;simp only[g,ci,List.cons.injEq] at y;have z0:e7 k l d=l1'++u1::l2++u2::l3:=y.2.2;have zy:u1=w:=x u1 (S1 z (z0 ▸ by simp)) zd
  have zx:u2=w:=x u2 (S1 z (z0 ▸ by simp)) zr
  subst zy;subst zx;rw[z0] at z1;simp only[bd,AW,bL,List.nodup_append,bf,bp,aN] at z1;exact z1.2.1.2.2 _ (inl rfl) _ (inl rfl) rfl
 have zb:m8 (o^^^e6 g) w=false:=by
  unfold m8 at v ⊢;simp only[CE] at v ⊢
  have m:∀ f:ℕ,(∀ r,f.testBit r=true->w.s1.testBit r=true) ->
    beq (land (o^^^e6 ws) f) 0=false->beq (land (o^^^e6 g) f) 0=false:=by
   intro f zu zm;have zs:land (o^^^e6 ws) f≠0:=fun hz=>by rw[beq_eq.mpr hz] at zm;cases zm
   by_contra htr;have hz':land (o^^^e6 g) f=0:=beq_eq.mp (by cases h:beq (land (o^^^e6 g) f) 0<;>simp_all);apply zs;apply aw;intro r;rw[cp,i4,ar]
   cases hm:f.testBit r
   . simp
   . simp only[ap];have z2:=zu r hm;have zv:r < e.length:=by have hs:=n0 s r;rw[z2] at hs;by_contra hge;simp[hge] at hs
     have zg:o.testBit r=true:=by simp[o,zv]
     have h0':((o^^^e6 g)&&&f).testBit r=false:=by rw[<- i4,hz',cp]
     rw[ar,hm,ap,ay,zg] at h0'
     cases hd:(e6 ws).testBit r
     . rw[za r z2 hd] at h0';cases h0'
     . rw[ay,zg,hd];rfl
  refine ⟨m w.s0 (fun r hr=>?_) v.1,m w.a0 (fun r hr=>?_) v.2⟩
  . rw[s.hs0,ar,ah] at hr;exact hr.2
  . rw[s.ha0,s.hs0,ay,ar] at hr
    cases zp:w.s1.testBit r<;>simp[zp] at hr;rfl
 rw[K2]
 have zf:g.all (m8 (o^^^e6 g))=false:=by
  rw[List.all_eq_false];exact ⟨w,ch _ (ch _ t),by simp[zb]⟩
 simp[zf]
lemma E9 {ws e f d:W J} {a b w:J}
  (g:ws=e.reverse++a::(f.reverse++b::d))
  (hw:w ∈ ws) (j:w.tt≠a.tt) (i:w.tt≠b.tt):w ∈ e7 e f d:=by
 rw[g] at hw;unfold e7;simp only[bp,aN] at hw ⊢;rcases hw with h | rfl | h | rfl | h
 . exact inl h
 . exact absurd rfl j
 . exact inr (inl h)
 . exact absurd rfl i
 . exact inr (inr h)
lemma Fl {ws:W J} (d:(ws.map J.tt).Nodup)
  {x y:J} (hx:x ∈ ws) (hy:y ∈ ws) (e:x.tt=y.tt):x=y:=by
 induction ws with
 | nil=>cases hx
 | cons z zs ih =>
  simp only[bL,bf,az] at d;rcases aN.mp hx with rfl | hx'<;>rcases aN.mp hy with rfl | hy'
  . rfl
  . exact absurd ⟨y,hy',e.symm⟩ d.1
  . exact absurd ⟨x,hx',e⟩ d.1
  . exact ih d.2 hx' hy'
lemma Zk {ws l n j:W J} {a b u1 u2:J}
  (g:(ws.map J.tt).Nodup) (h:ws=l.reverse++a::(n.reverse++b::j))
  (P:J->ac) (hf:ws.filter P=[u1,u2]) (o:¬ (a.tt=u1.tt/\b.tt=u2.tt)) :
  ∃ w ∈ e7 l n j,P w=true:=by
 have e:u1 ∈ ws.filter P:=by rw[hf];simp
 have d:u2 ∈ ws.filter P:=by rw[hf];simp
 by_cases h1:u1.tt≠a.tt/\u1.tt≠b.tt
 . exact ⟨u1,E9 h (ca.mp e).1 h1.1 h1.2,(ca.mp e).2⟩
 by_cases h2:u2.tt≠a.tt/\u2.tt≠b.tt
 . exact ⟨u2,E9 h (ca.mp d).1 h2.1 h2.2,(ca.mp d).2⟩
 exfalso;have f:((ws.filter P).map J.tt).Nodup:=g.sublist (List.filter_sublist.map J.tt);rw[hf] at f;have k:u1.tt≠u2.tt:=by simp only[bL,List.map_nil,bf,BL] at f;exact f.1
 have h1':u1.tt=a.tt\/u1.tt=b.tt:=by by_cases ha:u1.tt=a.tt;exact inl ha;right;by_contra hb;exact h1 ⟨ha,hb⟩
 have h2':u2.tt=a.tt\/u2.tt=b.tt:=by by_cases ha:u2.tt=a.tt;exact inl ha;right;by_contra hb;exact h2 ⟨ha,hb⟩
 rcases h1' with h1a | m<;>rcases h2' with q | h2b
 . exact k (h1a.trans q.symm)
 . exact o ⟨h1a.symm,h2b.symm⟩
 . rw[h] at hf g
   have i:a.tt≠b.tt:=by
    rw[AW,bL,AW,bL] at g;exact fun he=>(bf.mp (List.nodup_append.mp g).2.1).1 (by simp[he])
   have s:P a=true:=by rw[<- Fl g (h ▸ (ca.mp d).1) (by simp) q];exact (ca.mp d).2
   have r:P b=true:=by rw[<- Fl g (h ▸ (ca.mp e).1) (by simp) m];exact (ca.mp e).2
   simp only[List.filter_append,BD,s,r,↓reduceIte] at hf
   cases hp:l.reverse.filter P with
   | nil=>rw[hp,cq] at hf;exact i ((List.cons.inj hf).1 ▸ m)
   | cons x xs=>rw[hp,ci] at hf;have p:=congrArg List.length hf;simp at p;omega
 . exact k (m.trans h2b.symm)
lemma Zj {ws k l i:W J} {a b u1 u2 u3:J} {us:W J}
  (m:(ws.map J.tt).Nodup) (j:ws=k.reverse++a::(l.reverse++b::i))
  (P:J->ac) (hf:ws.filter P=u1::u2::u3::us) :
  ∃ w ∈ e7 k l i,P w=true:=by
 have d:((ws.filter P).map J.tt).Nodup:=m.sublist (List.filter_sublist.map J.tt);rw[hf] at d;simp only[bL,bf,aN,not_or] at d;have g:u1 ∈ ws.filter P:=by rw[hf];simp
 have f:u2 ∈ ws.filter P:=by rw[hf];simp
 have e:u3 ∈ ws.filter P:=by rw[hf];simp
 by_cases c1:u1.tt≠a.tt/\u1.tt≠b.tt
 . exact ⟨u1,E9 j (ca.mp g).1 c1.1 c1.2,(ca.mp g).2⟩
 by_cases c2:u2.tt≠a.tt/\u2.tt≠b.tt
 . exact ⟨u2,E9 j (ca.mp f).1 c2.1 c2.2,(ca.mp f).2⟩
 by_cases c3:u3.tt≠a.tt/\u3.tt≠b.tt
 . exact ⟨u3,E9 j (ca.mp e).1 c3.1 c3.2,(ca.mp e).2⟩
 exfalso;have e1:u1.tt=a.tt\/u1.tt=b.tt:=by by_cases h:u1.tt=a.tt;exact inl h;right;by_contra h';exact c1 ⟨h,h'⟩
 have e2:u2.tt=a.tt\/u2.tt=b.tt:=by by_cases h:u2.tt=a.tt;exact inl h;right;by_contra h';exact c2 ⟨h,h'⟩
 have e3:u3.tt=a.tt\/u3.tt=b.tt:=by by_cases h:u3.tt=a.tt;exact inl h;right;by_contra h';exact c3 ⟨h,h'⟩
 rcases e1 with h1 | h1<;>rcases e2 with h2 | h2<;>rcases e3 with h3 | h3 <;>
  first | exact d.1.1 (h1.trans h2.symm) | exact d.1.2.1 (h1.trans h3.symm) | exact d.2.1.1 (h2.trans h3.symm)
lemma aO {M:ℕ} {zd n:W (ℕ×ℕ)} (j sz ls pz:ℕ)
  (t:ℕ->ℕ->W J->ac) (ws:W J)
  (ze:(ws.map J.tt).Nodup) (za:∀ w ∈ ws,e0 M zd n w)
  (z0:pz < 64^n.length) (zf:∀ l < n.length,32<=b9 pz l)
  (xk:succ sz=j) :
  (i6 M (2^zd.length - 1) (f9 n.length) true j sz ls pz ws ws [] 0).any (fun s=>t s.ls s.pz s.ws)=true ->
   G2 M (2^zd.length - 1) (f9 n.length) (shiftRight (f9 n.length) 5) (b3 ws) ls pz t ws (f6 (fun _=>false) ws)=true:=by
 let e:=f9 n.length;let k:=2^zd.length - 1;let ck (w:J):=beq (land (sub pz w.c) e) e;have x2:ble (sub sz 1) j=true:=ble_eq.mpr (by change sz - 1<=j;omega);have x1:ble sz j=true:=ble_eq.mpr (by omega);have zz:ble (succ sz) j=true:=ble_eq.mpr (by omega);have xc:beq sz j=false:=by cases h:beq sz j with | false=>rfl | true=>have:=beq_eq.mp h;omega
 have xb:beq (succ sz) j=true:=beq_eq.mpr xk;have xa:beq (succ (succ sz)) j=false:=by cases h:beq (succ (succ sz)) j with | false=>rfl | true=>have:=beq_eq.mp h;omega
 have zu:∀ (ck':J->ac) (m:ac) (f:J->J->ac) a b g i d,
   ws=g.reverse++a::(i.reverse++b::d) ->
   ((l5 k (e5 e m a b::a::e7 g i d)=true \/
    l5 k (e5 e m a b::b::e7 g i d)=true)->f a b=true) ->
   (j9 M k e true j sz ls pz ws a b a.s1 b.s1 (lor (b5 g) (b5 i)) (e7 g i d) d m).any (fun s=>t s.ls s.pz s.ws)=true ->
   i5 ls a.tt b.tt (if m then lor a.tt b.tt else land a.tt b.tt)=true /\
   (if m then p9 M k e (shiftRight e 5) pz (beq (b3 ws) k) t ws
    a (f a b&&ck a) b (f a b&&ck b)
    (lor (b5 g) (b5 i)) (b5 d) g i (f6 ck' d) (lor a.tt b.tt)
    else p8 k e (shiftRight e 5) pz (beq (b3 ws) k) t ws
    a (f a b&&ck a) b (f a b&&ck b)
    (lor (b5 g) (b5 i)) (b5 d) g i (f6 ck' d) (land a.tt b.tt))=true:=by
  intro ck' m f a b g i d o zk h;have zn:a ∈ ws:=o ▸ by simp
  have zm:b ∈ ws:=o ▸ by simp
  have q:=za a zn;have p:=za b zm;have z2:a.c < 64^n.length/\∀ l < n.length,b9 a.c l<=1:=⟨(n6 q).1,fun l hl=>((n6 q).2 l hl).1⟩;have z1:b.c < 64^n.length/\∀ l < n.length,b9 b.c l<=1:=⟨(n6 p).1,fun l hl=>((n6 p).2 l hl).1⟩;have hδ_and:=Fz ⟨q.ha.1,fun l hl=>(q.ha.2 l hl).1⟩ (T3 p) ⟨p.ha.1,fun l hl=>(p.ha.2 l hl).1⟩ (T3 q);have hδ_or:=Fz ⟨q.hb.1,fun l hl=>(q.hb.2 l hl).1⟩ (T3 p) ⟨p.hb.1,fun l hl=>(p.hb.2 l hl).1⟩ (T3 q)
  cases m<;>(
   unfold j9 at h
   simp only[ae,↓reduceIte,x2,x1,zz,xc,xb,xa,
    aj,ak,an,ao,ap,j7] at h
   first
   | (
    cases u:i5 ls a.tt b.tt (land a.tt b.tt)
    . rw[u] at h;simp at h
    cases z:beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) e) e
    . rw[u,z] at h;simp at h
    cases hf:n7 (land a.tt b.tt) ws
    . rw[u,z,hf] at h;simp at h
    simp only[u,z,hf,ai,ae,↓reduceIte,aq,m1,m2,af] at h)
   | (
    cases u:i5 ls a.tt b.tt (lor a.tt b.tt)
    . rw[u] at h;simp at h
    cases z:beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) e) e
    . rw[u,z] at h;simp at h
    cases hf:n8 M (lor a.tt b.tt) ws
    . rw[u,z,hf] at h;simp at h
    simp only[u,z,hf,ai,ae,↓reduceIte,aq,m1,m2,af] at h)
   refine ⟨u,?_⟩;simp only[p8,p9,ae,↓reduceIte];apply g2 z;rw[f1,f1,f1,af,af,af];rcases h with ((h1 | h2) | h3) | h4
   . left;obtain ⟨hb,hn⟩:=ag.mp h1;simp only[<- j7] at hb;apply g2 hb
     first | unfold K5 | unfold K8
     apply g2 hf;(first | unfold j1 | unfold j2);simp only[k7,m7];exact hn
   . right;left;obtain ⟨h1',h2'⟩:=ag.mp h2;obtain ⟨h1'',zq⟩:=ag.mp h1';obtain ⟨zx,hb⟩:=ag.mp h1'';obtain ⟨zg,hn⟩:=ag.mp h2';have xg:f a b=true:=zk (inl (by simpa[e5] using zg))
     have xm:ck a=true:=by
      first
      | exact Q5 z0 zf hδ_and.1 hδ_and.2 z2.1 z2.2 z zx
      | exact Q5 z0 zf hδ_or.1 hδ_or.2 z2.1 z2.2 z zx
     apply g2 (by simp[xg,xm]);simp only[<- j7] at hb;apply g2 hb
     first | unfold C7 | unfold C8
     apply g2 zx;simp only[<- j7] at zq;apply g2 zq
     first
     | (have hd:=A4 k (e5 e false a b) a g i (f6 ck' d);simp only[e5,ae,↓reduceIte,m7] at hd;rw[<- hd] at zg)
     | (have hd:=A4 k (e5 e true a b) a g i (f6 ck' d);simp only[e5,↓reduceIte,m7] at hd;rw[<- hd] at zg)
     apply g2 zg;apply g2 hf;(first | unfold j1 | unfold j2);simp only[k7,m7];exact hn
   . right;right;left;obtain ⟨h1',h2'⟩:=ag.mp h3;obtain ⟨h1'',zq⟩:=ag.mp h1';obtain ⟨zv,hb⟩:=ag.mp h1'';obtain ⟨zg,hn⟩:=ag.mp h2';have xg:f a b=true:=zk (inr (by simpa[e5] using zg))
     have xl:ck b=true:=by
      first
      | exact Q5 z0 zf hδ_and.1 hδ_and.2 z1.1 z1.2 z zv
      | exact Q5 z0 zf hδ_or.1 hδ_or.2 z1.1 z1.2 z zv
     apply g2 (by simp[xg,xl]);simp only[<- j7] at hb;apply g2 hb
     first | unfold C7 | unfold C8
     apply g2 zv;simp only[<- j7] at zq;apply g2 zq
     first
     | (have hd:=A4 k (e5 e false a b) b g i (f6 ck' d);simp only[e5,ae,↓reduceIte,m7] at hd;rw[<- hd] at zg)
     | (have hd:=A4 k (e5 e true a b) b g i (f6 ck' d);simp only[e5,↓reduceIte,m7] at hd;rw[<- hd] at zg)
     apply g2 zg;apply g2 hf;(first | unfold j1 | unfold j2);simp only[k7,m7];exact hn
   . right;right;right;obtain ⟨zw,h2'⟩:=ag.mp h4;obtain ⟨zl,hn⟩:=ag.mp h2'
     first
     | (have hc:=(Q9 (e5 e false a b) a b g i d).symm;simp only[e5,ae,↓reduceIte] at hc;rw[<- o] at hc;rw[<- hc] at zl;have y:=Fp false za zn zm (beq_eq.mp zl);have zo:beq (b3 ws) k=true:=beq_eq.mpr y;apply g2 zo;unfold An;apply g2 zw;rw[y] at zl;apply g2 zl)
     | (have hc:=(Q9 (e5 e true a b) a b g i d).symm;simp only[e5,↓reduceIte] at hc;rw[<- o] at hc;rw[<- hc] at zl;have y:=Fp true za zn zm (beq_eq.mp zl);have zo:beq (b3 ws) k=true:=beq_eq.mpr y;apply g2 zo;unfold Aq;apply g2 zw;rw[y] at zl;apply g2 zl)
     apply g2 hf;(first | unfold j1 | unfold j2);simp only[k7,m7];exact hn)
 have r:∀ (ck':J->ac) (f:J->J->ac)
   (fA fO:J->ac->J->ac->ℕ->ℕ->W J->W J->d8->ℕ->ac),
   (∀ m a b g i d,ws=g.reverse++a::(i.reverse++b::d) ->
    (l5 k (e5 e m a b::a::e7 g i d)=true \/
     l5 k (e5 e m a b::b::e7 g i d)=true)->f a b=true) ->
   (∀ a b zc x g i d tt,p8 k e (shiftRight e 5) pz (beq (b3 ws) k) t ws a (f a b&&ck a) b (f a b&&ck b) zc x g i d tt=true->fA a (ck' a) b (ck' b) zc x g i d tt=true) ->
   (∀ a b zc x g i d tt,p9 M k e (shiftRight e 5) pz (beq (b3 ws) k) t ws a (f a b&&ck a) b (f a b&&ck b) zc x g i d tt=true->fO a (ck' a) b (ck' b) zc x g i d tt=true) ->
   (i6 M k e true j sz ls pz ws ws [] 0).any (fun s=>t s.ls s.pz s.ws)=true ->
   x4 ls fA fO (f6 ck' ws)=true:=by
  intro ck' f fA fO zk xo xn v
  rw[R6 ck' ls fA fO
   (fun a b zc x _ _ g i d tt=>fA a (ck' a) b (ck' b) zc x g i (f6 ck' (l7 d)) tt)
   (fun a b zc x _ _ g i d tt=>fO a (ck' a) b (ck' b) zc x g i (f6 ck' (l7 d)) tt)
   (fun _ _ _ _ _ _ _=>by simp only[j3])
   (fun _ _ _ _ _ _ _=>by simp only[j3]) ws]
  exact R4 M k e j sz ls pz t ws ze _ _
   (fun a b g i d o h=>by have ⟨hp,hd⟩:=zu ck' false f a b g i d o (zk false a b g i d o) h;exact ⟨hp,by simpa only[j3,ae,↓reduceIte] using xo a b _ _ g i _ _ (by simpa only[ae,↓reduceIte] using hd)⟩)
   (fun a b g i d o h=>by have ⟨hp,hd⟩:=zu ck' true f a b g i d o (zk true a b g i d o) h;exact ⟨hp,by simpa only[j3,↓reduceIte] using xn a b _ _ g i _ _ (by simpa only[↓reduceIte] using hd)⟩) v
 intro v;change G2 M k e (shiftRight e 5) (b3 ws) ls pz t ws (f6 (fun _=>false) ws)=true;unfold G2
 cases zb:beq (b3 ws) k
 . rw[v9];simp only[BQ,Nat.zero_and,u0];rw[Gp]
   cases hf:ws.filter (fun w=>!m8 (k^^^e6 ws) w) with
   | nil =>
    rw[T1];exact r ck (fun _ _=>true) _ _ (fun _ _ _ _ _ _ _ _=>rfl) (fun _ _ _ _ _ _ _ _=>by rw[zb];simp only[ak,F2];exact id) (fun _ _ _ _ _ _ _ _=>by rw[zb];simp only[ak,F4];exact id) v
   | cons u1 xj =>
    cases xj with
    | nil =>
     have xf:∀ m a b g i d,ws=g.reverse++a::(i.reverse++b::d) ->
       (l5 k (e5 e m a b::a::e7 g i d)=true \/
        l5 k (e5 e m a b::b::e7 g i d)=true)->(beq a.tt u1.tt||beq b.tt u1.tt)=true:=by
      intro m a b g i d o hd;rw[af,beq_eq,beq_eq];by_contra zy;push Not at zy;have zt:u1 ∈ ws.filter (fun w=>!m8 (k^^^e6 ws) w):=by rw[hf];simp
      have zs:=E9 o (ca.mp zt).1 zy.1.symm zy.2.symm;have zr:m8 (k^^^e6 ws) u1=false:=by simpa using (ca.mp zt).2
      rcases hd with hda | zj
      . rw[E4 ze za o (inl rfl) zs zr] at hda;cases hda
      . rw[E4 ze za o (inr rfl) zs zr] at zj;cases zj
     exact r (fun _=>false) (fun a b=>beq a.tt u1.tt||beq b.tt u1.tt) _ _ xf
      (fun a b _ _ _ _ _ _=>by rw[zb];cases beq a.tt u1.tt<;>cases beq b.tt u1.tt<;>simp only[ao,an,al,ak,F2,C3];all_goals exact id)
      (fun a b _ _ _ _ _ _=>by rw[zb];cases beq a.tt u1.tt<;>cases beq b.tt u1.tt<;>simp only[ao,an,al,ak,F4,C4];all_goals exact id) v
    | cons u2 xi =>
     cases xi with
     | nil =>
      have xe:∀ m a b g i d,ws=g.reverse++a::(i.reverse++b::d) ->
        (l5 k (e5 e m a b::a::e7 g i d)=true \/
         l5 k (e5 e m a b::b::e7 g i d)=true)->(beq a.tt u1.tt&&beq b.tt u2.tt)=true:=by
       intro m a b g i d o hd;rw[ah,beq_eq,beq_eq];by_contra xh;obtain ⟨w,zi,zp⟩:=Zk ze o (fun w=>!m8 (k^^^e6 ws) w) hf xh;have zh:m8 (k^^^e6 ws) w=false:=by simpa using zp
       rcases hd with hda | zj
       . rw[E4 ze za o (inl rfl) zi zh] at hda;cases hda
       . rw[E4 ze za o (inr rfl) zi zh] at zj;cases zj
      exact r (fun _=>false) (fun a b=>beq a.tt u1.tt&&beq b.tt u2.tt) _ _ xe
       (fun a b _ _ _ _ _ _=>by rw[zb];cases beq a.tt u1.tt<;>cases beq b.tt u2.tt<;>simp only[al,ak,F2,C3];all_goals exact id)
       (fun a b _ _ _ _ _ _=>by rw[zb];cases beq a.tt u1.tt<;>cases beq b.tt u2.tt<;>simp only[al,ak,F4,C4];all_goals exact id) v
     | cons u3 tl3 =>
      have xd:∀ m a b g i d,ws=g.reverse++a::(i.reverse++b::d) ->
        (l5 k (e5 e m a b::a::e7 g i d)=true \/
         l5 k (e5 e m a b::b::e7 g i d)=true)->false=true:=by
       intro m a b g i d o hd;obtain ⟨w,zi,zp⟩:=Zj ze o (fun w=>!m8 (k^^^e6 ws) w) hf;have zh:m8 (k^^^e6 ws) w=false:=by simpa using zp
       rcases hd with hda | zj
       . rw[E4 ze za o (inl rfl) zi zh] at hda;cases hda
       . rw[E4 ze za o (inr rfl) zi zh] at zj;cases zj
      rw[Fy];exact r (fun _=>false) (fun _ _=>false) _ _ xd (fun _ _ _ _ _ _ _ _=>by rw[zb];simp only[al,C3];exact id) (fun _ _ _ _ _ _ _ _=>by rw[zb];simp only[al,C4];exact id) v
 . rw[T1];exact r ck (fun _ _=>true) _ _ (fun _ _ _ _ _ _ _ _=>rfl) (fun _ _ _ _ _ _ _ _=>by rw[zb];simp only[ak];exact id) (fun _ _ _ _ _ _ _ _=>by rw[zb];simp only[ak];exact id) v
lemma aM {M:ℕ} {n za:W (ℕ×ℕ)} (guard d ls pz:ℕ)
  (m:ℕ->ℕ->W J->ac) (ws:W J)
  (ze:(ws.map J.tt).Nodup) (z0:∀ w ∈ ws,e0 M n za w) :
  (i6 M (2^n.length - 1) guard true d d ls pz ws ws [] 0).any (fun s=>m s.ls s.pz s.ws)=true ->
   L4 M (2^n.length - 1) guard (shiftRight guard 5) (b3 ws) ls pz m ws (f6 (fun _=>false) ws)=true:=by
 set l:=2^n.length - 1
 have v:ble (sub d 1) d=true:=ble_eq.mpr (by change d - 1<=d;omega);have u:ble d d=true:=ble_eq.mpr (le_refl _);have t:ble (succ d) d=false:=by cases h:ble (succ d) d with | false=>rfl | true=>have:=ble_eq.mp h;omega
 have y:beq d d=true:=beq_eq.mpr rfl;have x:beq (succ d) d=false:=by cases h:beq (succ d) d with | false=>rfl | true=>have:=beq_eq.mp h;omega
 intro r;unfold L4
 cases z1:beq (b3 ws) l
 . rw[R6 (fun _=>false) ls _ _
    (fun a b z2 q _ _ i j f tt=>J3 l guard (shiftRight guard 5) pz m ws a b z2 q i j (f6 (fun _=>false) (l7 f)) tt)
    (fun a b z2 q _ _ i j f tt=>J5 M l guard (shiftRight guard 5) pz m ws a b z2 q i j (f6 (fun _=>false) (l7 f)) tt)
    (fun _ _ _ _ _ _ _=>by simp only[j3])
    (fun _ _ _ _ _ _ _=>by simp only[j3]) ws]
   refine R4 M l guard d d ls pz m ws ze _ _ ?_ ?_ r
   all_goals (
    intro a b i j f z h;unfold j9 at h
    simp only[ae,↓reduceIte,v,u,t,y,x,
     aj,ak,al,an,ap,j7] at h
    first
    | (
     cases e:i5 ls a.tt b.tt (land a.tt b.tt)
     . rw[e] at h;simp at h
     cases g:beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) guard) guard
     . rw[e,g] at h;simp at h
     cases hf:n7 (land a.tt b.tt) ws
     . rw[e,g,hf] at h;simp at h
     simp only[e,g,hf,ai,ae,↓reduceIte,aq,bc,m1,m2,af,bq] at h)
    | (
     cases e:i5 ls a.tt b.tt (lor a.tt b.tt)
     . rw[e] at h;simp at h
     cases g:beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) guard) guard
     . rw[e,g] at h;simp at h
     cases hf:n8 M (lor a.tt b.tt) ws
     . rw[e,g,hf] at h;simp at h
     simp only[e,g,hf,ai,ae,↓reduceIte,aq,bc,m1,m2,af,bq] at h)
    refine ⟨rfl,?_⟩
    first | unfold J3 | unfold J5
    simp only[j3];rcases h with (h1 | h2) | h3
    . obtain ⟨h1',h2'⟩:=ag.mp h1;obtain ⟨hb,o⟩:=ag.mp h1';obtain ⟨p,hn⟩:=ag.mp h2';simp only[<- j7] at hb;apply g2 hb;apply g2 g;simp only[<- j7] at o;rw[<- f1] at o;apply g2 o
      first
      | (have hd:=Q4 l (e5 guard false a b) i j (f6 (fun _=>false) f);simp only[e5,ae,↓reduceIte,m7] at hd;rw[<- hd] at p)
      | (have hd:=Q4 l (e5 guard true a b) i j (f6 (fun _=>false) f);simp only[e5,↓reduceIte,m7] at hd;rw[<- hd] at p)
      apply g2 p;apply g2 hf;(first | unfold j1 | unfold j2);simp only[k7,m7];exact hn
    . exfalso;obtain ⟨_,h2'⟩:=ag.mp h2;obtain ⟨k,_⟩:=ag.mp h2'
      have zb:b3 ws=l:=by
       first
       | exact R0 z0 z (inl rfl) (isOr:=false) (guard:=guard) (beq_eq.mp (by simpa[e5] using k))
       | exact R0 z0 z (inl rfl) (isOr:=true) (guard:=guard) (beq_eq.mp (by simpa[e5] using k))
      rw[beq_eq.mpr zb] at z1;cases z1
    . exfalso;obtain ⟨_,h3'⟩:=ag.mp h3;obtain ⟨k,_⟩:=ag.mp h3'
      have zb:b3 ws=l:=by
       first
       | exact R0 z0 z (inr rfl) (isOr:=false) (guard:=guard) (beq_eq.mp (by simpa[e5] using k))
       | exact R0 z0 z (inr rfl) (isOr:=true) (guard:=guard) (beq_eq.mp (by simpa[e5] using k))
      rw[beq_eq.mpr zb] at z1;cases z1)
 . rw[T6];unfold Ba;refine R4 M l guard d d ls pz m ws ze _ _ ?_ ?_ r
   all_goals (
    intro a b i j f _ h;unfold j9 at h
    simp only[ae,↓reduceIte,v,u,t,y,x,
     aj,ak,al,an,ap,j7] at h
    first
    | (
     cases e:i5 ls a.tt b.tt (land a.tt b.tt)
     . rw[e] at h;simp at h
     cases g:beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) guard) guard
     . rw[e,g] at h;simp at h
     cases hf:n7 (land a.tt b.tt) ws
     . rw[e,g,hf] at h;simp at h
     simp only[e,g,hf,ai,ae,↓reduceIte,aq,bc,m1,m2,af,bq] at h)
    | (
     cases e:i5 ls a.tt b.tt (lor a.tt b.tt)
     . rw[e] at h;simp at h
     cases g:beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) guard) guard
     . rw[e,g] at h;simp at h
     cases hf:n8 M (lor a.tt b.tt) ws
     . rw[e,g,hf] at h;simp at h
     simp only[e,g,hf,ai,ae,↓reduceIte,aq,bc,m1,m2,af,bq] at h)
    refine ⟨rfl,?_⟩;dsimp only;apply g2 g;rw[f1,af];rcases h with (h1 | h2) | h3
    . left;obtain ⟨h1',h2'⟩:=ag.mp h1;obtain ⟨hb,o⟩:=ag.mp h1';obtain ⟨p,hn⟩:=ag.mp h2';simp only[<- j7] at hb;apply g2 hb;simp only[<- j7] at o;rw[<- f1] at o;apply g2 o
      first
      | (have hd:=R2 l (e5 guard false a b) i j (f5 f);simp only[e5,ae,↓reduceIte,j3] at hd;rw[<- hd] at p)
      | (have hd:=R2 l (e5 guard true a b) i j (f5 f);simp only[e5,↓reduceIte,j3] at hd;rw[<- hd] at p)
      apply g2 p;apply g2 hf;(first | unfold j1 | unfold j2);simp only[k7,j3];exact hn
    . right;rw[f1,af];left;obtain ⟨zd,h2'⟩:=ag.mp h2;obtain ⟨k,hn⟩:=ag.mp h2'
      first
      | (have hc:=(A5 (e5 guard false a b) a i j f).symm;simp only[e5,ae,↓reduceIte] at hc;rw[<- hc] at k)
      | (have hc:=(A5 (e5 guard true a b) a i j f).symm;simp only[e5,↓reduceIte] at hc;rw[<- hc] at k)
      apply g2 k;apply g2 zd;apply g2 hf;(first | unfold j1 | unfold j2);simp only[k7,j3];exact hn
    . right;rw[f1,af];right;obtain ⟨zc,h2'⟩:=ag.mp h3;obtain ⟨k,hn⟩:=ag.mp h2'
      first
      | (have hc:=(A5 (e5 guard false a b) b i j f).symm;simp only[e5,ae,↓reduceIte] at hc;rw[<- hc] at k)
      | (have hc:=(A5 (e5 guard true a b) b i j f).symm;simp only[e5,↓reduceIte] at hc;rw[<- hc] at k)
      apply g2 k;apply g2 zc;apply g2 hf;(first | unfold j1 | unfold j2);simp only[k7,j3];exact hn)
lemma aP (i o e d sz ls pz:ℕ) (l:ℕ->ℕ->W J->ac) (ws:W J)
  (z0:(ws.map J.tt).Nodup) (hsz:succ sz < d) :
  (i6 i o e true d sz ls pz ws ws [] 0).any (fun s=>l s.ls s.pz s.ws)=true ->
   L6 i o e (shiftRight e 5) ls pz (beq (succ (succ sz)) d) l ws (f5 ws)=true:=by
 have v:ble (sub sz 1) d=true:=ble_eq.mpr (by change sz - 1<=d;omega);have u:ble sz d=true:=ble_eq.mpr (by omega);have t:ble (succ sz) d=true:=ble_eq.mpr (by omega);have x:beq sz d=false:=by cases h:beq sz d with | false=>rfl | true=>have:=beq_eq.mp h;omega
 have w:beq (succ sz) d=false:=by cases h:beq (succ sz) d with | false=>rfl | true=>have:=beq_eq.mp h;omega
 have p:∀ (m:ac) a b j k g,
   ws=j.reverse++a::(k.reverse++b::g) ->
   (j9 i o e true d sz ls pz ws a b a.s1 b.s1 (lor (b5 j) (b5 k)) (e7 j k g) g m).any (fun s=>l s.ls s.pz s.ws)=true ->
   i5 ls a.tt b.tt (if m then lor a.tt b.tt else land a.tt b.tt)=true /\
   A9 i o e d sz pz l ws m a b j k g=true:=by
  intro m a b j k g _ h
  cases m<;>(
   unfold j9 at h
   simp only[ae,↓reduceIte,v,u,t,x,w,
    aj,ak,an,ao,ap,j7] at h
   first
   | (
    cases f:i5 ls a.tt b.tt (land a.tt b.tt)
    . simp only[f,aj,↓reduceIte,bc,ae] at h
    cases n:beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) e) e
    . simp only[f,n,ai,aj,ae,↓reduceIte,bc] at h
    cases hf:n7 (land a.tt b.tt) ws
    . simp only[f,n,hf,ai,aj,ae,↓reduceIte,bc] at h
    simp only[f,n,hf,ai,ae,↓reduceIte,aq,m1,m2,af] at h)
   | (
    cases f:i5 ls a.tt b.tt (lor a.tt b.tt)
    . simp only[f,aj,↓reduceIte,bc,ae] at h
    cases n:beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) e) e
    . simp only[f,n,ai,aj,ae,↓reduceIte,bc] at h
    cases hf:n8 i (lor a.tt b.tt) ws
    . simp only[f,n,hf,ai,aj,ae,↓reduceIte,bc] at h
    simp only[f,n,hf,ai,ae,↓reduceIte,aq,m1,m2,af] at h)
   refine ⟨f,?_⟩;simp only[A9,ae,↓reduceIte];rw[f4];apply g2 n;rw[f4,f4,f4,f4,f1,f1,f1,af,af,af];rcases h with ((h1 | h2) | h3) | h4
   . left;obtain ⟨hb,hn⟩:=ag.mp h1;simp only[<- j7] at hb;apply g2 hb;apply g2 hf;rw[f4,f4]
     (first | unfold j1 | unfold j2);simp only[k7,j3];exact hn
   . right;left;obtain ⟨h1',hn⟩:=ag.mp h2;obtain ⟨z,hb⟩:=ag.mp h1';simp only[<- j7] at hb;apply g2 hb;rw[f4];apply g2 z;apply g2 hf;rw[f4,f4]
     (first | unfold j1 | unfold j2);simp only[k7,j3];exact hn
   . right;right;left;obtain ⟨h1',hn⟩:=ag.mp h3;obtain ⟨y,hb⟩:=ag.mp h1';simp only[<- j7] at hb;apply g2 hb;rw[f4];apply g2 y;apply g2 hf;rw[f4,f4]
     (first | unfold j1 | unfold j2);simp only[k7,j3];exact hn
   . right;right;right;obtain ⟨r,h2'⟩:=ag.mp h4;rw[f4];apply g2 r;apply g2 hf;rw[f4,f4]
     (first | unfold j1 | unfold j2);simp only[k7,j3]
     cases hc:beq (succ (succ sz)) d
     . simp only[hc,ae,↓reduceIte] at h2' ⊢;exact h2'
     . simp only[hc,↓reduceIte] at h2' ⊢;obtain ⟨z1,hn⟩:=ag.mp h2';exact g2 z1 hn)
 unfold L6
 exact R4 i o e d sz ls pz l ws z0 _ _
  (fun a b j k g q h=>by
   have ⟨hp,hd⟩:=p false a b j k g q h;exact ⟨hp,by simpa only[A9,f4,ae,↓reduceIte] using hd⟩)
  (fun a b j k g q h=>by
   have ⟨hp,hd⟩:=p true a b j k g q h;exact ⟨hp,by simpa only[A9,f4,↓reduceIte] using hd⟩)
lemma aH {M target:ℕ} {pairs lanes:W (ℕ×ℕ)} (f k:ℕ) (nb:ac) (st0:i3)
  (p:(st0.ws.map J.tt).Nodup) (g:∀ w ∈ st0.ws,e0 M pairs lanes w)
  (n:st0.pz < 64^lanes.length) (r:∀ l < lanes.length,32<=b9 st0.pz l)
  (t:st0.ws.length<=k+4) :
  (w4 target st0.ws||(t9 M (2^pairs.length - 1) (f9 lanes.length) (k+2) (nb,st0)).any
   (fun q=>k4 M target f (2^pairs.length - 1) (f9 lanes.length) (k+2) q.1 q.2.ls q.2.pz q.2.ws))=true ->
   k4 M target f (2^pairs.length - 1) (f9 lanes.length) (k+3) nb st0.ls st0.pz st0.ws=true:=by
 have o:ble (h7 st0.ws) (succ (succ (k+2)))=true:=by
  rw[x7];exact ble_eq.mpr t
 cases nb
 . unfold k4 t9;simp only[ae,↓reduceIte,aj,an,R5];unfold T2;simp only[g5,B4,T5,m5,o,af];intro h;rcases h with hg | d
   . exact inl hg
   . right
     cases hc:beq (c9 false st0.ws) (2^pairs.length - 1)
     . simp[hc] at d
     . simp only[hc,↓reduceIte,AN,bs,ae] at d ⊢
       cases m:beq (h7 st0.ws) (succ (succ (k+2)))
       . simp only[↓reduceIte,ae]
         have y:h7 st0.ws<=succ (k+2):=by
          rw[x7] at m ⊢;have hne:st0.ws.length≠k+4:=fun he=>by rw[beq_eq.mpr he] at m;cases m
          omega
         rw[Gi M (2^pairs.length - 1) (f9 lanes.length) (succ (k+2)) (h7 st0.ws) st0.ls st0.pz _ st0.ws y];exact d
       . simp only[↓reduceIte];rw[beq_eq.mp m] at d;rw[R9 M (2^pairs.length - 1) (f9 lanes.length) (succ (k+2)) st0.ls st0.pz _ st0.ws];exact d
 . unfold k4 t9;simp only[↓reduceIte,ai,ao,R5];unfold T7;simp only[g5,B4,T5,T6,Go,m5,o,af];intro h;rcases h with hg | d
   . exact inl hg
   . right
     cases e:beq (h7 st0.ws) (succ (succ (k+2)))
     . simp only[e,↓reduceIte,ae,aq,AN,bs,af] at d ⊢;have s:h7 st0.ws≠k+4:=fun he=>by rw[beq_eq.mpr he] at e;cases e
       rw[x7] at s
       cases j:beq (h7 st0.ws) (succ (k+2))
       . simp only[↓reduceIte,ae];have hne0:st0.ws.length≠k+3:=fun he=>by rw[x7,beq_eq.mpr he] at j;cases j
         cases i:beq (succ (h7 st0.ws)) (succ (k+2))
         . simp only[↓reduceIte,ae,af];have hne1:succ st0.ws.length≠k+3:=fun he=>by rw[x7,beq_eq.mpr he] at i;cases i
           have x:succ (h7 st0.ws) < succ (k+2):=by rw[x7];omega
           rcases d with hb | hu
           . left;exact aP M (2^pairs.length - 1) (f9 lanes.length) (succ (k+2)) (h7 st0.ws) st0.ls st0.pz _ st0.ws p x hb
           . right;rw[<- m5];exact Z5 (f9 lanes.length) (succ (k+2)) (h7 st0.ws) st0.ls st0.pz true _ st0.ws g (by rw[x7];omega) (ble_eq.mpr (by rw[x7];omega)).symm st0.ws [] rfl hu
         . simp only[↓reduceIte,af];have u:succ (h7 st0.ws)=succ (k+2):=beq_eq.mp i;rcases d with hb | hu
           . left;rw[<- m5];exact aO (succ (k+2)) (h7 st0.ws) st0.ls st0.pz _ st0.ws p g n r u hb
           . right;rw[<- m5];exact Z5 (f9 lanes.length) (succ (k+2)) (h7 st0.ws) st0.ls st0.pz true _ st0.ws g (by rw[x7];omega) (ble_eq.mpr (by rw[x7];omega)).symm st0.ws [] rfl hu
       . simp only[↓reduceIte,af];have v:h7 st0.ws=succ (k+2):=beq_eq.mp j;rcases d with hb | hu
         . left;rw[v] at hb;rw[<- m5];exact aM (f9 lanes.length) (succ (k+2)) st0.ls st0.pz _ st0.ws p g hb
         . right
           have z0:false=ble (succ (h7 st0.ws)) (succ (k+2)):=by
            cases z:ble (succ (h7 st0.ws)) (succ (k+2))
            . rfl
            . have:=ble_eq.mp z;omega
           rw[<- m5];exact Z5 (f9 lanes.length) (succ (k+2)) (h7 st0.ws) st0.ls st0.pz false _ st0.ws g (by omega) z0 st0.ws [] rfl hu
     . simp only[e,↓reduceIte] at d ⊢
       cases hc:beq (c9 false st0.ws) (2^pairs.length - 1)
       . simp[hc] at d
       . simp only[hc,↓reduceIte,AN,bs,ae] at d ⊢;rw[beq_eq.mp e] at d;rw[R9 M (2^pairs.length - 1) (f9 lanes.length) (succ (k+2)) st0.ls st0.pz _ st0.ws];exact d
lemma bM {M y:ℕ} {xh:ℕ->ad ℕ} {n:W (ℕ×ℕ)} {f:W (ℕ×ℕ)}
  (hp:∀ pq ∈ n,M.testBit pq.1=true/\y.testBit pq.1=true /\
            M.testBit pq.2=true/\y.testBit pq.2=false)
  (xn:∀ p ∈ f,p.1&&&M=p.1/\y&&&p.1≠0/\y&&&p.1≠p.1 /\
   1<=p.2/\¬ k8 (f0 p.1) (g4 p.1) (y&&&p.1) (p.2 - 1) 1 (xh p.1))
  {k ls pz:ℕ} {nb:ac} {zs:W ℕ} {ws:W J}
  (yf:(ws.map J.tt).Nodup) (yb:∀ w ∈ ws,e0 M n f w)
  (xx:t0 xh f (k+3) nb.toNat pz ws)
  (ue:n9 (f0 M) (g4 M) y nb.toNat ls zs (ws.map J.tt).toFinset)
  (va:zs.length<=k+3) (vl:ws.map J.tt≠[y]) :
  ∃ (c:i3) (nb':ac),
   (if !nb||beq ws.length (k+4) then
     c9 false ws=2^n.length - 1/\nb'=false /\
     c ∈ i6 M (2^n.length - 1) (f9 f.length) false (k+3) ws.length ls pz ws ws [] 0
    else
     (nb'=true/\c ∈ i6 M (2^n.length - 1) (f9 f.length) true (k+3) ws.length ls pz ws ws [] 0) \/
     (nb'=false/\c ∈ w6 M (2^n.length - 1) (f9 f.length) (k+3) ws.length ls pz ws ws [] 0)) /\
   ∃ zs',zs'.length<=k+2 /\
    (c.ws.map J.tt).Nodup/\(∀ w ∈ c.ws,e0 M n f w) /\
    t0 xh f (k+2) nb'.toNat c.pz c.ws /\
    n9 (f0 M) (g4 M) y nb'.toNat c.ls zs' (c.ws.map J.tt).toFinset:=by
 have uz:=o6 ue
 cases zs with
 | nil =>
  obtain ⟨x,rfl,hx⟩:=R1 yf ue;exact absurd (by simp[hx]) vl
 | cons z zs' =>
  let z0:=2^n.length - 1;let gd:=f9 f.length
  have xv:∀ l < f.length,32<=b9 pz l :=
   (v6 f.length pz xx.1).mp (E8 xn yf yb xx uz va)
  have hle':zs'.length<=k+2:=by simp only[bg] at va;omega
  have x2:∀ (nu_c:ℕ) (g:ad ℕ) (zx:j0 (f0 M) (g4 M) y nu_c zs' (insert z g))
    (chkT chkS:ac) (cls zi:ℕ) (m:W J),
    (m.map J.tt).Nodup->(∀ w ∈ m,e0 M n f w) ->
    (m.map J.tt).toFinset=insert z g ->
    (chkT=true->m.length=k+3)->(chkS=true->m.length=k+2) ->
    ⟨cls,zi,m⟩ ∈ B5 z0 chkT chkS cls zi m:=by
   intro nu_c g zx chkT chkS cls zi m hnc u zh hT hS;unfold B5;cases chkT
   . simp only[ae,↓reduceIte]
     cases chkS
     . simp
     . have hd:=Z4 hp hnc u (zh ▸ zx) hle' (hS rfl);simp[hd,z0]
   . have h0:=C5 hp hnc u (zh ▸ zx) hle' (hT rfl);simp[h0,z0]
  rcases ue with ⟨s',⟨⟨A,g,⟨a_tt,b_tt,ut,rfl,hz⟩,y1,xo,hs,rfl⟩,zl⟩ |
            ⟨vi,⟨A,g,⟨a_tt,rfl,hz⟩,y1,xo,hs,rfl⟩,zl⟩⟩
  . have zx:=o6 zl;have xr:z ∉ g:=fun hm=>xo (hs ▸ bw _ hm);have xj:=p3 zx;rw[bv xr] at xj;have ya:a_tt ∈ ws.map J.tt:=aF.mp (hs ▸ bx _ (by simp));have us:b_tt ∈ ws.map J.tt:=aF.mp (hs ▸ bx _ (by simp));obtain ⟨wa,yo,rfl⟩:=az.mp ya;obtain ⟨wb,yn,rfl⟩:=az.mp us;have uv:wa≠wb:=fun he=>ut (congrArg J.tt he)
    have go:∀ {d:ac} {nu_out:ℕ} {a b:J} {l0 l1 t:W J},
      nu_out<=nb.toNat ->
      ws=l0++(a::(l1++(b::t))) ->
      (ws.map J.tt).toFinset=({a.tt,b.tt}:ad ℕ) ∪ g ->
      z ∈ f0 M a.tt b.tt ->
      (ls=0\/ls=a.tt\/ls=b.tt\/ls < z) ->
      n9 (f0 M) (g4 M) y nu_out z zs' (insert z g) ->
      (∀ m:W J,(m.map J.tt).Nodup->(∀ w ∈ m,e0 M n f w) ->
       (m.map J.tt).toFinset=insert z g->c9 d m=z0) ->
      ∃ c ∈ i6 M z0 gd d (k+3) ws.length ls pz ws ws [] 0,
       ∃ zs',zs'.length<=k+2 /\
        (c.ws.map J.tt).Nodup/\(∀ w ∈ c.ws,e0 M n f w) /\
        t0 xh f (k+2) nu_out c.pz c.ws /\
        n9 (f0 M) (g4 M) y nu_out c.ls zs' (c.ws.map J.tt).toFinset:=by
     intro d nu_out a b l0 l1 t uo xi ua hz' ud xf ur;have q:=o6 xf;let r:=l0++l1++t
     have ze:ws.Perm (a::b::r):=by
      rw[xi];have p1:(l0++(a::(l1++(b::t)))).Perm (a::(l0++(l1++(b::t)))):=BE
      have p2:(l0++(l1++(b::t))).Perm (b::(l0++l1++t)):=by
       simpa[bd] using (BE (l₁:=l0++l1) (a:=b) (l₂:=t))
      exact p1.trans (p2.cons a)
     have xg:((a::b::r).map J.tt).Nodup:=(ze.map J.tt).nodup_iff.mp yf;have xm:a.tt ∉ r.map J.tt:=fun hm=>(bf.mp xg).1 (ch _ hm);have yl:b.tt ∉ r.map J.tt:=(bf.mp (bf.mp xg).2).1;have xd:(r.map J.tt).Nodup:=(bf.mp (bf.mp xg).2).2;have hab':a.tt≠b.tt:=fun he=>(bf.mp xg).1 (by simp[he]);have ul:ws.length=r.length+2:=by simpa using ze.length_eq
     have zg:e0 M n f a:=yb a (ze.mem_iff.mpr (by simp));have xc:e0 M n f b:=yb b (ze.mem_iff.mpr (by simp));have xb:∀ w ∈ r,e0 M n f w:=fun w hw=>yb w (ze.mem_iff.mpr (by simp[hw]));have z2:=bi.mp hz'
     have uq:v3 M z ws=true :=
      Gm z2.2.1 z2.2.2 (fun hm=>xo (aF.mpr hm))
     have un:i5 ls a.tt b.tt z=true:=dH ls a.tt b.tt z ud
     have ux:∃ e:ac,z=if e then a.tt|||b.tt else a.tt&&&b.tt:=by
      simp only[bh,bj] at z2;rcases z2.1 with h | h
      . exact ⟨false,h⟩
      . exact ⟨true,h⟩
     obtain ⟨e,zw⟩:=ux;let ys:=if e then a.lo|||b.lo else a.lo&&&b.lo;let yx:=if e then a.hi|||b.hi else a.hi&&&b.hi;let ye:=ys^^^yx;let yr:=ys&&&ye;let za:=if e then a.a&&&b.a else a.a|||b.a;let zb:=if e then a.b|||b.b else a.b&&&b.b;let zc:=za|||zb;let vd:=ye^^^yr;let znc:=o2 f.length^^^zc;let nw:J:=⟨z,ys,yx,yr,ye,vd,za,zb,zc,znc⟩
     have zr:e0 M n f nw:=by
      cases e<;>simp only[↓reduceIte,ae] at zw ys yx ye yr za zb zc nw ⊢
      . subst zw;exact dJ zg xc
      . subst zw;exact dZ zg xc
     have zy:∀ v,v ∈ r.map J.tt<->v ∈ g/\v≠a.tt/\v≠b.tt:=by
      intro v
      have yk:(ws.map J.tt).toFinset=insert a.tt (insert b.tt (r.map J.tt).toFinset):=by
       ext x;simp[(ze.map J.tt).mem_iff]
      have he:v ∈ insert a.tt (insert b.tt (r.map J.tt).toFinset)<->v ∈ ({a.tt,b.tt}:ad ℕ) ∪ g:=by
       rw[<- yk,<- ua]
      simp only[bh,AR,bj,aF] at he;constructor
      . intro hv;have h1:v≠a.tt:=fun h=>xm (h ▸ hv);have h2:v≠b.tt:=fun h=>yl (h ▸ hv);rcases he.mp (inr (inr hv)) with (h | h) | hr
        . exact absurd h h1
        . exact absurd h h2
        . exact ⟨hr,h1,h2⟩
      . rintro ⟨hv,h1,h2⟩;rcases he.mpr (inr hv) with h | h | hr
        . exact absurd h h1
        . exact absurd h h2
        . exact hr
     let o:ac:=decide (a.tt ∈ g);let zu:ac:=decide (b.tt ∈ g);let zd:=(pz+(a.c&&&b.c)) - nw.c;have yg:=Yh (nw:=nw) e zg xc zw rfl hz' ze (Zl xx uo) xv o zu;have zm:=yg.1;have zn:=yg.2.1
     have ym:∃ m zi,
       m=(match o,zu with | false,false=>nw::r | true,false=>nw::a::r | false,true=>nw::b::r | true,true=>nw::a::b::r) /\
       zi=(match o,zu with | false,false=>zd | true,false=>zd - a.c | false,true=>zd - b.c | true,true=>(zd - a.c) - b.c) /\
       (m.map J.tt).Nodup/\(∀ w ∈ m,e0 M n f w) /\
       (m.map J.tt).toFinset=insert z g/\m.length<=k+3:=by
      have xa:z ∉ r.map J.tt:=fun hm=>xr (zy z |>.mp hm).1;have xy:z≠a.tt:=fun he=>xo (ua ▸ by simp[he])
      have u1:z≠b.tt:=fun he=>xo (ua ▸ by simp[he])
      cases x1:o<;>cases yu:zu
      . have ha':a.tt ∉ g:=by simpa[o] using x1
        have hb':b.tt ∉ g:=by simpa[zu] using yu
        have z1:((nw::r).map J.tt).Nodup:=bf.mpr ⟨xa,xd⟩
        have zp:((nw::r).map J.tt).toFinset=insert z g:=by
         ext v;simp only[bL,AE,bh,aF,zy,nw];constructor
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
         ext v;simp only[bL,AE,bh,aF,zy,nw];constructor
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
         ext v;simp only[bL,AE,bh,aF,zy,nw];constructor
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
         ext v;simp only[bL,AE,bh,aF,zy,nw];constructor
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
     obtain ⟨m,zi,zv,zq,hnc,u,zh,s⟩:=ym;have hstep_inv':t0 xh f (k+2) nu_out zi m:=by rw[zv,zq];exact zm
     have zf:zi&&&gd=gd:=E8 xn hnc u hstep_inv' (zh ▸ q) hle'
     have xt:zd&&&gd=gd:=by
      rw[v6 f.length zd zn];intro l hl;have yq:=(v6 f.length zi hstep_inv'.1).mp zf l hl
      have hsub_le:b9 zi l<=b9 zd l:=by
       rw[zq];have zt:=n6 zg;have xq:=n6 xc
       have uu:∀ j < f.length,31<=b9 zd j:=by
        intro j hj;have hq:b9 zd j+b9 nw.c j=b9 pz j+b9 (a.c&&&b.c) j:=(yg.2.2 j hj).2;have:=xv j hj;have:=(n6 zr).2 j hj |>.1;omega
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
     have uh:c9 d m=z0:=ur m hnc u zh
     have zz:lor (lor (lor 0 (c9 d l0)) (c9 d l1)) (c9 d t)=c9 d r:=by
      simp[r,A7,bk]
     have uw:⟨z,zi,m⟩ ∈ j9 M z0 gd d (k+3) ws.length ls pz ws a b (e9 d a) (e9 d b)
       (lor (lor 0 (c9 d l0)) (c9 d l1)) r t e:=by
      unfold j9
      have hpor':i5 ls a.tt b.tt (if e then lor a.tt b.tt else land a.tt b.tt)=true:=by
       cases e<;>simp only[↓reduceIte,ae] at zw ⊢<;>simpa[i4,i8,<- zw] using un
      have hfr':(if e then n8 M z ws else n7 z ws)=true:=by
       cases e<;>simp only[↓reduceIte,ae]
       . exact Ym uq
       . exact Yu uq
      have vc:∀ p ∈ f,p.1≠0:=fun p hp h0=>(xn p hp).2.1 (by rw[h0,CQ])
      have uc:(if e then sub pz (lor (land a.b b.nc) (land b.b a.nc))
        else sub pz (lor (land a.a b.nc) (land b.a a.nc)))=zd:=by
       have h1:=bI vc zg xc xx.1 xv (fun l hl=>(xx.2 l hl).1) e;simpa[zd,nw,zc,za,zb] using h1
      have yj:beq (land zd gd) gd=true:=beq_eq.mpr xt;simp only[hpor',uc,yj,ai,ae,↓reduceIte]
      have xl:lor (lor (lor (lor 0 (c9 d l0)) (c9 d l1)) (c9 d t)) (if d then ye else yr) =
        e9 d nw|||c9 d r:=by
       rw[zz,i8,bl];cases d<;>rfl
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
       have vf:gd>>>5=o2 f.length:=Zm f.length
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
        e9 d nw|||c9 d r:=by
       cases e<;>simpa[ys,yx,ye,yr,i4,i8,u0] using xl
      rw[y2,uy,yw,zz,yz,yy];simp only[hfr',ai,ae,↓reduceIte,bp]
      cases x1:o<;>cases yu:zu<;>simp only[x1,yu] at zv zq
      . subst zv;subst zq;left;left;left;have zo:ble (sub ws.length 1) (k+3)=true:=ble_eq.mpr (by change ws.length - 1<=k+3;simp at s;omega);have zj:beq (e9 d nw|||c9 d r) z0=true:=by simpa[beq_eq,o7] using uh
        have ve:(!(d&&beq ws.length (k+3))||(beq (lor (c9 d r) nw.s0) z0||beq (lor (c9 d r) nw.a0) z0))=true:=by
         cases ui:d&&beq ws.length (k+3)
         . simp
         . simp only[ai,ao];obtain ⟨rfl,v2⟩:=ag.mp ui;have hlen0':=beq_eq.mp v2;exact Zz hp hnc u (zh ▸ q) hle' (by simp;omega)
        simp only[zo,zj,ve,BF,↓reduceIte]
        exact x2 nu_out g q false (d&&beq ws.length (k+3)) z zd (nw::r) hnc u zh (by simp)
         (fun h=>by have yv:=beq_eq.mp (ag.mp h).2;simp;omega)
      . subst zv;subst zq;left;right;have zo:ble ws.length (k+3)=true:=ble_eq.mpr (by simp at s;omega);have xe:beq (land (sub zd b.c) gd) gd=true:=beq_eq.mpr zf
        have zj:beq (lor (e9 d nw|||c9 d r) (e9 d b)) z0=true:=by
         rw[beq_eq,i8,<- uh,o7,o7];apply aw;intro i;simp only[au]
         cases (e9 d nw).testBit i<;>cases (c9 d r).testBit i<;>cases (e9 d b).testBit i<;>rfl
        have u2:(!(d&&beq (succ ws.length) (k+3))||B7 z0 (c9 d r) nw.s0 nw.a0 b.s0 b.a0)=true:=by
         cases ui:d&&beq (succ ws.length) (k+3)
         . simp
         . simp only[ai,ao];obtain ⟨rfl,yh⟩:=ag.mp ui;have hlen1':=beq_eq.mp yh;exact Gh hp hnc u (zh ▸ q) hle' (by simp;omega)
        simp only[zo,xe,zj,u2,BY,BF,↓reduceIte]
        exact x2 nu_out g q (d&&beq ws.length (k+3)) (d&&beq (succ ws.length) (k+3)) z (zd - b.c) (nw::b::r) hnc u zh
         (fun h=>by have yv:=beq_eq.mp (ag.mp h).2;simp;omega)
         (fun h=>by have yv:=beq_eq.mp (ag.mp h).2;simp;omega)
      . subst zv;subst zq;left;left;right;have zo:ble ws.length (k+3)=true:=ble_eq.mpr (by simp at s;omega);have xe:beq (land (sub zd a.c) gd) gd=true:=beq_eq.mpr zf
        have zj:beq (lor (e9 d nw|||c9 d r) (e9 d a)) z0=true:=by
         rw[beq_eq,i8,<- uh,o7,o7];apply aw;intro i;simp only[au]
         cases (e9 d nw).testBit i<;>cases (c9 d r).testBit i<;>cases (e9 d a).testBit i<;>rfl
        have u2:(!(d&&beq (succ ws.length) (k+3))||B7 z0 (c9 d r) nw.s0 nw.a0 a.s0 a.a0)=true:=by
         cases ui:d&&beq (succ ws.length) (k+3)
         . simp
         . simp only[ai,ao];obtain ⟨rfl,yh⟩:=ag.mp ui;have hlen1':=beq_eq.mp yh;exact Gh hp hnc u (zh ▸ q) hle' (by simp;omega)
        simp only[zo,xe,zj,u2,BY,BF,↓reduceIte]
        exact x2 nu_out g q (d&&beq ws.length (k+3)) (d&&beq (succ ws.length) (k+3)) z (zd - a.c) (nw::a::r) hnc u zh
         (fun h=>by have yv:=beq_eq.mp (ag.mp h).2;simp;omega)
         (fun h=>by have yv:=beq_eq.mp (ag.mp h).2;simp;omega)
      . subst zv;subst zq;right;have zo:ble (succ ws.length) (k+3)=true:=ble_eq.mpr (by simp at s;omega);have xe:beq (land (sub (sub zd a.c) b.c) gd) gd=true:=beq_eq.mpr zf;simp only[zo,xe,BF,↓reduceIte]
        exact x2 nu_out g q (d&&beq (succ ws.length) (k+3)) (d&&beq (succ (succ ws.length)) (k+3)) z ((zd - a.c) - b.c) (nw::a::b::r) hnc u zh
         (fun h=>by have yv:=beq_eq.mp (ag.mp h).2;simp;omega)
         (fun h=>by have yv:=beq_eq.mp (ag.mp h).2;simp;omega)
     have yt:⟨z,zi,m⟩ ∈ i6 M z0 gd d (k+3) ws.length ls pz ws ws [] 0:=by
      have u3:⟨z,zi,m⟩ ∈ i6 M z0 gd d (k+3) ws.length ls pz ws (l0++(a::(l1++(b::t)))) [] 0:=by
       apply Yw l0 [] 0 l1 t ⟨z,zi,m⟩;have vh:e7 (l0.reverse++[]) l1.reverse t=r:=by simp[e7,r]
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
    by_cases xk:(!nb||beq ws.length (k+4))=true
    . have yd:c9 false ws=z0:=by
       rcases Bool.or_eq_true_iff.mp xk with hnb0 | xz
       . cases nb with
         | false=>exact Z7 hp yb uz
         | true=>simp at hnb0
       . exact C5 hp yf yb uz va (beq_eq.mp xz)
      have zk:n9 (f0 M) (g4 M) y 0 z zs' (insert z g):=by
       rcases Bool.or_eq_true_iff.mp xk with hnb0 | xz
       . cases nb with
         | false=>simpa using zl
         | true=>simp at hnb0
       . have hlen_t:ws.length=k+4:=beq_eq.mp xz
         have hwr:ws.length<=g.card+2:=by
          rw[<- cb J.tt,<- bR yf,hs];have h1:=cf ({wa.tt,wb.tt}:ad ℕ) g;have h2:=ct wa.tt {wb.tt};simp at h2;omega
         have vb:(insert z g).card=zs'.length+1:=by
          rw[bv xr];omega
         exact Yp zl vb
      have xp:∀ (m:W J),(m.map J.tt).Nodup->(∀ w ∈ m,e0 M n f w) ->
        (m.map J.tt).toFinset=insert z g->c9 false m=z0:=fun m _ u zh =>
       Z7 hp u (zh ▸ o6 zk)
      obtain ⟨l0,l1,t,xi | xi⟩:=Ha yo yn uv
      . obtain ⟨c,hc,rest_ex⟩:=go (d:=false) (nu_out:=0) (Nat.zero_le _) xi hs hz xu zk xp;exact ⟨c,false,by simp[xk,yd,hc,z0,gd],rest_ex⟩
      . obtain ⟨c,hc,rest_ex⟩:=go (d:=false) (nu_out:=0) (Nat.zero_le _) xi (by rw[hs,BT]) (Gx M wa.tt wb.tt ▸ hz) (by tauto) zk xp;exact ⟨c,false,by simp[xk,yd,hc,z0,gd],rest_ex⟩
    . have vj:nb=true:=by
       cases nb with
       | false=>simp at xk
       | true=>rfl
      subst vj
      have yc:beq ws.length (k+4)=false:=by
       cases hb:beq ws.length (k+4)
       . rfl
       . exfalso;exact xk (by simp[hb])
      obtain ⟨l0,l1,t,xi | xi⟩:=Ha yo yn uv
      . obtain ⟨c,hc,rest_ex⟩:=go (d:=true) (nu_out:=1) (le_refl _) xi hs hz xu zl (fun _ _ u zh=>E6 hp u (zh ▸ zx));exact ⟨c,true,by simp[yc,hc,z0,gd],rest_ex⟩
      . obtain ⟨c,hc,rest_ex⟩:=go (d:=true) (nu_out:=1) (le_refl _) xi (by rw[hs,BT]) (Gx M wa.tt wb.tt ▸ hz) (by tauto) zl (fun _ _ u zh=>E6 hp u (zh ▸ zx));exact ⟨c,true,by simp[yc,hc,z0,gd],rest_ex⟩
  . cases nb with
    | false=>simp at vi
    | true =>
     have zk:n9 (f0 M) (g4 M) y 0 z zs' (insert z g):=by simpa using zl
     have xs:=o6 zk;have xr:z ∉ g:=fun hm=>xo (hs ▸ bw _ hm);have xj:=p3 xs;rw[bv xr] at xj;have ya:a_tt ∈ ws.map J.tt:=aF.mp (hs ▸ bx _ (by simp));obtain ⟨a,uj,rfl⟩:=az.mp ya;have z2:=bi.mp hz;have xw:z=M^^^a.tt:=bj.mp z2.1
     have uk:ws.length<=k+3:=by
      rw[<- cb J.tt,<- bR yf,hs];have:=cf ({a.tt}:ad ℕ) g;rw[cd] at this;omega
     have uq:v3 M z ws=true :=
      Gm z2.2.1 z2.2.2 (fun hm=>xo (aF.mpr hm))
     have um:B6 ls a.tt z=true:=cE ls a.tt z (by
      rcases y1 with h0 | hm | v1
      . exact inl h0
      . exact inr (inl (bj.mp hm))
      . exact inr (inr v1))
     obtain ⟨l0,t,xi⟩:=AX uj;let r:=l0++t;have ze:ws.Perm (a::r):=by rw[xi];exact BE
     have yp:((a::r).map J.tt).Nodup:=(ze.map J.tt).nodup_iff.mp yf;have xm:a.tt ∉ r.map J.tt:=(bf.mp yp).1;have xd:(r.map J.tt).Nodup:=(bf.mp yp).2;have ul:ws.length=r.length+1:=by simpa using ze.length_eq
     have zg:e0 M n f a:=yb a uj;have xb:∀ w ∈ r,e0 M n f w:=fun w hw=>yb w (ze.mem_iff.mpr (by simp[hw]));let nw:J:=⟨z,z0^^^a.lo,z0^^^a.hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩
     have zr:e0 M n f nw:=by
      subst xw;exact dK (fun pq h=>⟨(hp pq h).1,(hp pq h).2.2.1⟩) (fun p h=>(xn p h).1) zg
     have zy:∀ v,v ∈ r.map J.tt<->v ∈ g/\v≠a.tt:=by
      intro v
      have yk:(ws.map J.tt).toFinset=insert a.tt (r.map J.tt).toFinset:=by
       ext x;simp[(ze.map J.tt).mem_iff]
      have he:v ∈ insert a.tt (r.map J.tt).toFinset<->v ∈ ({a.tt}:ad ℕ) ∪ g:=by rw[<- yk,<- hs]
      simp only[bh,AR,bj,aF] at he;constructor
      . intro hv;have up:v≠a.tt:=fun h=>xm (h ▸ hv);rcases he.mp (inr hv) with h1 | hr
        . exact absurd h1 up
        . exact ⟨hr,up⟩
      . rintro ⟨hv,up⟩;rcases he.mpr (inr hv) with h1 | hr
        . exact absurd h1 up
        . exact hr
     let o:ac:=decide (a.tt ∈ g);have yg:=Yn (nw:=nw) (fun p h=>(xn p h).1) zg xw rfl hz ze xx xv o;have zm:=yg.1;have zn:=yg.2.1;have xa:z ∉ r.map J.tt:=fun hm=>xr (zy z |>.mp hm).1;have xy:z≠a.tt:=fun he=>xo (hs ▸ by simp[he])
     let m:=if o then nw::a::r else nw::r;let zi:=if o then (pz - a.c) - a.c else pz - a.c
     have z1:(m.map J.tt).Nodup:=by
      cases x1:o<;>simp only[m,x1,↓reduceIte,ae]
      . exact bf.mpr ⟨xa,xd⟩
      . exact bf.mpr ⟨by simp[nw,xy,xa],bf.mpr ⟨xm,xd⟩⟩
     have u:∀ w ∈ m,e0 M n f w:=by
      cases x1:o<;>simp only[m,x1,↓reduceIte,ae]
      . intro w hw;rcases aN.mp hw with rfl | hw;exact zr;exact xb w hw
      . intro w hw;rcases aN.mp hw with rfl | hw;exact zr;rcases aN.mp hw with rfl | hw;exact zg;exact xb w hw
     have zh:(m.map J.tt).toFinset=insert z g:=by
      cases x1:o<;>simp only[m,x1,↓reduceIte,ae]
      . have ha':a.tt ∉ g:=by simpa[o] using x1
        ext v;simp only[bL,AE,bh,aF,zy,nw];constructor
        . rintro (rfl | ⟨hv,_⟩);exact inl rfl;exact inr hv
        . rintro (rfl | hv);exact inl rfl;exact inr ⟨hv,fun h=>ha' (h ▸ hv)⟩
      . have ha':a.tt ∈ g:=by simpa[o] using x1
        ext v;simp only[bL,AE,bh,aF,zy,nw];constructor
        . rintro (rfl | rfl | ⟨hv,_⟩);exact inl rfl;exact inr ha';exact inr hv
        . rintro (rfl | hv);exact inl rfl
          by_cases h1:v=a.tt
          . exact inr (inl h1)
          . exact inr (inr ⟨hv,h1⟩)
     have s:m.length<=k+3:=by
      rw[<- cb J.tt,<- bR z1,zh,bv xr];omega
     have zf:zi&&&gd=gd:=E8 xn z1 u zm (zh ▸ xs) hle'
     have xt:(pz - a.c)&&&gd=gd:=by
      rw[v6 f.length (pz - a.c) zn];intro l hl;have yq:=(v6 f.length zi zm.1).mp zf l hl
      cases x1:o<;>simp only[zi,x1,↓reduceIte,ae] at yq
      . exact yq
      . have zt:=n6 zg
        have ub:=l9 f.length (pz - a.c) a.c zn zt.1
         (fun j hj=>by rw[(yg.2.2 j hj).2];have:=xv j hj;have:=(zt.2 j hj).1;omega)
        rw[ub.2 l hl] at yq;omega
     have yi:c9 false m=z0:=Z7 hp u (zh ▸ xs)
     have zz:lor (lor 0 (c9 false l0)) (c9 false t)=c9 false r:=by
      simp[r,A7]
     have vk:⟨z,zi,m⟩ ∈ F5 M z0 gd (k+3) ws.length ls pz ws a (lor 0 (c9 false l0)) r t:=by
      unfold F5;have hpor':B6 ls a.tt (xor M a.tt)=true:=by simpa[u0,<- xw] using um
      have hpz0':beq (land (sub pz a.c) gd) gd=true:=beq_eq.mpr xt;have hfr':v3 M (xor M a.tt) ws=true:=by simpa[u0,<- xw] using uq
      simp only[hpor',ai,ae,↓reduceIte,hpz0',hfr',bp]
      have y2:(⟨xor M a.tt,xor z0 a.lo,xor z0 a.hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩:J)=nw:=by
       simp[nw,xw]
      have xl:lor (lor (lor 0 (c9 false l0)) (c9 false t)) a.a0 =
        e9 false nw|||c9 false r:=by
       rw[zz,i8,bl];rfl
      rw[y2,xl,show xor M a.tt=z from xw.symm]
      cases x1:o<;>simp only[m,zi,x1,↓reduceIte,ae] at z1 u zh s zf yi ⊢
      . left;have zo:ble ws.length (k+3)=true:=ble_eq.mpr uk;have zj:beq (e9 false nw|||c9 false r) z0=true:=by simpa[beq_eq,o7] using yi
        simp[zo,zj]
      . right;have zo:ble (succ ws.length) (k+3)=true:=ble_eq.mpr (by simp at s;omega);have xe:beq (land (sub (sub pz a.c) a.c) gd) gd=true:=beq_eq.mpr zf
        have zj:beq (lor (e9 false nw|||c9 false r) a.s0) z0=true:=by
         rw[beq_eq,i8,<- yi,o7,o7];apply aw;intro i;simp only[au]
         change ((e9 false nw).testBit i||(c9 false r).testBit i||(e9 false a).testBit i) =
             ((e9 false nw).testBit i||((e9 false a).testBit i||(c9 false r).testBit i))
         cases (e9 false nw).testBit i<;>cases (c9 false r).testBit i<;>cases (e9 false a).testBit i<;>rfl
        simp only[zo,xe,zj,BF,↓reduceIte,BL];rfl
     have ug:⟨z,zi,m⟩ ∈ w6 M z0 gd (k+3) ws.length ls pz ws ws [] 0:=by
      have u3:⟨z,zi,m⟩ ∈ w6 M z0 gd (k+3) ws.length ls pz ws (l0++(a::t)) [] 0:=by
       apply aE l0 [] 0 t ⟨z,zi,m⟩;simpa[r] using vk
      rwa [<- xi] at u3
     have uf:beq ws.length (k+4)=false:=by
      cases hb:beq ws.length (k+4)
      . rfl
      . have:=beq_eq.mp hb;omega
     exact ⟨⟨z,zi,m⟩,false,by simp[uf,ug,z0,gd],zs',hle',z1,u,zm,zh ▸ zk⟩
lemma Gf {M target:ℕ} {avM_fn:ℕ->ad ℕ} {pairs:W (ℕ×ℕ)} {lanes:W (ℕ×ℕ)}
  (z:target≠0) (y:target≠M)
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  (t:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1<=p.2/\¬ k8 (f0 p.1) (g4 p.1) (target&&&p.1) (p.2 - 1) 1 (avM_fn p.1)) :
  ∀ (k:ℕ) (nb:ac) (ls pz:ℕ) (zs:W ℕ) (ws:W J),
   (ws.map J.tt).Nodup->(∀ w ∈ ws,e0 M pairs lanes w) ->
   t0 avM_fn lanes k nb.toNat pz ws ->
   n9 (f0 M) (g4 M) target nb.toNat ls zs (ws.map J.tt).toFinset ->
   zs.length<=k ->
   k4 M target (M^^^target) (2^pairs.length - 1) (f9 lanes.length) k nb ls pz ws=true:=by
 intro k;induction k with
 | zero =>
  intro nb ls pz zs ws e _ _ d f;have z0:zs=[]:=AG (by omega);subst z0;obtain ⟨x,rfl,hx⟩:=R1 e d
  cases nb<;>simp[k4,x3,Gv,hx]
 | succ k ih =>
  cases k with
  | zero =>
   intro nb ls pz zs ws e _ _ d f
   cases nb
   . unfold k4 x3;simp only[ae,↓reduceIte];exact Z8 e (o6 d) f
   . unfold k4 x3;simp only[↓reduceIte];exact Z8 e (o6 d) f
  | succ k =>
   cases k with
   | zero =>
    intro nb ls pz zs ws e m _ d f
    cases nb
    . unfold k4 x3;simp only[ae,↓reduceIte];exact Gc e (fun w hw=>(m w hw).sub) z y (o6 d) f
    . unfold k4 x3;simp only[↓reduceIte];exact Gc e (fun w hw=>(m w hw).sub) z y (o6 d) f
   | succ k =>
    intro nb ls pz zs ws e m j d f
    have o:ws.length<=k+4:=by
     have hc:=p3 (o6 d);rw[bR e,cb] at hc;omega
    have n:∀ l < lanes.length,32<=b9 pz l :=
     (v6 lanes.length pz j.1).mp (E8 t e m j (o6 d) f)
    apply aH (M:=M) (target:=target) (pairs:=pairs) (lanes:=lanes) (M^^^target) k nb ⟨ls,pz,ws⟩
     e m j.1 n o
    rw[af]
    by_cases hg:ws.map J.tt=[target]
    . left;simp[Gv,hg]
    . right;obtain ⟨c,nb',i,zs',hle',hnc,q,h,g⟩:=bM hp t e m j d f hg;unfold t9;simp only[x7]
      by_cases r:(!nb||beq ws.length (k+4))=true
      . simp only[r,↓reduceIte] at i ⊢;obtain ⟨s,rfl,v⟩:=i;have u:beq (c9 false ws) (2^pairs.length - 1)=true:=beq_eq.mpr s;simp only[u,↓reduceIte,AN,bs,bz];exact ⟨c,v,ih false c.ls c.pz zs' c.ws hnc q h g hle'⟩
      . simp only[r,ae,↓reduceIte,aq,AN,bs,af,bz] at i ⊢;rcases i with ⟨rfl,v⟩ | ⟨rfl,z1⟩
        . left;exact ⟨c,v,ih true c.ls c.pz zs' c.ws hnc q h g hle'⟩
        . right;exact ⟨c,z1,ih false c.ls c.pz zs' c.ws hnc q h g hle'⟩
def z3 (tt:ℕ):W (ℕ×ℕ)->ℕ
 | []=>0
 | (m,_)::rest=>(if beq (land tt m) 0 then 1 else 0)+64*z3 tt rest
def z4 (tt:ℕ):W (ℕ×ℕ)->ℕ
 | []=>0
 | (m,_)::rest=>(if beq (land tt m) m then 1 else 0)+64*z4 tt rest
lemma Zd (tt:ℕ) (d:W (ℕ×ℕ)) :
  L1 (z3 tt d) d.length (fun l=>tt&&&(d.getD l (0,0)).1=0):=by
 induction d with
 | nil=>exact ⟨by simp[z3],fun l hl=>by simp at hl⟩
 | cons p e ih =>
  unfold z3;have f:(if beq (land tt p.1) 0 then 1 else 0)<=1:=by split_ifs<;>decide
  refine ⟨?_,fun l hl=>?_⟩
  . simp only[bg,cn,co];have:=ih.1;omega
  . cases l with
    | zero =>
     rw[q1];simp only[AT]
     have hm:((if beq (land tt p.1) 0 then 1 else 0)+64*z3 tt e) % 64 =
       (if beq (land tt p.1) 0 then 1 else 0):=by omega
     rw[hm];refine ⟨f,fun he=>?_⟩;simpa[beq_eq,i4] using he
    | succ l =>
     rw[q0]
     have hd:((if beq (land tt p.1) 0 then 1 else 0)+64*z3 tt e)/64 =
       z3 tt e:=by omega
     rw[hd];simpa[AU] using ih.2 l (dc hl)
lemma Ze (tt:ℕ) (d:W (ℕ×ℕ)) :
  L1 (z4 tt d) d.length (fun l=>tt&&&(d.getD l (0,0)).1=(d.getD l (0,0)).1):=by
 induction d with
 | nil=>exact ⟨by simp[z4],fun l hl=>by simp at hl⟩
 | cons p e ih =>
  unfold z4;have f:(if beq (land tt p.1) p.1 then 1 else 0)<=1:=by split_ifs<;>decide
  refine ⟨?_,fun l hl=>?_⟩
  . simp only[bg,cn,co];have:=ih.1;omega
  . cases l with
    | zero =>
     rw[q1];simp only[AT]
     have hm:((if beq (land tt p.1) p.1 then 1 else 0)+64*z4 tt e) % 64 =
       (if beq (land tt p.1) p.1 then 1 else 0):=by omega
     rw[hm];refine ⟨f,fun he=>?_⟩;simpa[beq_eq,i4] using he
    | succ l =>
     rw[q0]
     have hd:((if beq (land tt p.1) p.1 then 1 else 0)+64*z4 tt e)/64 =
       z4 tt e:=by omega
     rw[hd];simpa[AU] using ih.2 l (dc hl)
lemma K7 {M:ℕ} {h:W (ℕ×ℕ)} {d:W (ℕ×ℕ)}
  {ws:W J} (o:∀ w ∈ ws,e0 M h d w) (i:ws.length<=63) :
  f8 ws < 64^d.length /\
  ∀ l < d.length,b9 (f8 ws) l=i1 ws l/\i1 ws l<=ws.length:=by
 induction ws with
 | nil =>
  exact ⟨Nat.pos_of_ne_zero (by positivity),fun l _=>⟨by simp[f8,i1,T0],by simp[i1]⟩⟩
 | cons w e ih =>
  have k:=o w (by simp);have m:∀ x ∈ e,e0 M h d x:=fun x hx=>o x (ch _ hx);have ⟨n,g⟩:=ih m (by simp only[bg] at i;omega);have f:=n6 k
  have j:=Z3 d.length w.c (f8 e) f.1 n (fun l hl=>by
   have:=(f.2 l hl).1;have:=(g l hl).1;have:=(g l hl).2;simp only[bg] at i;omega)
  refine ⟨j.1,fun l hl=>?_⟩
  change b9 (w.c+f8 e) l=b9 w.c l+i1 e l /\
   b9 w.c l+i1 e l<=e.length+1
  rw[j.2 l hl,(g l hl).1];have:=(f.2 l hl).1;have:=(g l hl).2;exact ⟨rfl,by omega⟩
end Soundness
section CircP
def i9:ℕ:=36
def c4:ℕ:=68719476735
def g6:ℕ:=5013543441
lemma cD:c4=2^i9 - 1:=by decide +kernel
lemma A8 (r:ℕ):c4.testBit r=decide (r < i9):=by
 rw[cD,ax]
def Hb:W (Fin 6×Fin 6):=[(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,0),(1,1),(1,2),(1,3),(1,4),(1,5),(2,0),(2,1),(2,2),(2,3),(2,4),(2,5),(3,0),(3,1),(3,2),(3,3),(3,4),(3,5),(4,0),(4,1),(4,2),(4,3),(4,4),(4,5),(5,0),(5,1),(5,2),(5,3),(5,4),(5,5)]
def eE (p:Fin 6×Fin 6):W ac:=PEqualNP.Represents.oneEach p.1 p.2
def z8:W (W ac):=Hb.map eE
def Y:W ℕ:=[63,4032,258048,16515072,1056964608,67645734912,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040]
def Ev (M:ℕ):ad ℕ:=(Y.map (·&&&M)).toFinset.filter (fun w=>w≠0/\w≠M)
def a6 (M k:ℕ):Prop:=¬ k8 (f0 M) (g4 M) (g6&&&M) k 1 (Ev M)
def G0 (M:ℕ) (e:W (ℕ×ℕ)) (d:W (ℕ×ℕ)) (w:J):ac:=beq (land w.tt M) w.tt&&!beq w.tt 0&&!beq w.tt M&&beq w.lo (t5 e w.tt)&&beq w.hi (t4 e w.tt)&&beq w.s1 (xor w.lo w.hi)&&beq w.s0 (land w.lo w.s1)&&beq w.a0 (xor w.s1 w.s0)&&beq w.a (z3 w.tt d)&&beq w.b (z4 w.tt d)&&beq w.c (lor w.a w.b)&&beq w.nc (xor (o2 d.length) w.c)
def I3 (e:W (ℕ×ℕ)) (d:W (ℕ×ℕ)) (w:ℕ):J :=
 let lo:=t5 e w
 let hi:=t4 e w
 let s1:=xor lo hi
 let s0:=land lo s1
 let a0:=xor s1 s0
 let a:=z3 w d
 let b:=z4 w d
 let c:=lor a b
 let nc:=xor (o2 d.length) c
 ⟨w,lo,hi,s0,s1,a0,a,b,c,nc⟩
def w3:W ℕ->W ℕ->W ℕ
 | [],d=>d.reverse
 | x::xs,d=>if d.contains x then w3 xs d else w3 xs (x::d)
lemma S9 {M:ℕ} {e:W (ℕ×ℕ)} {d:W (ℕ×ℕ)} {w:J}
  (h:G0 M e d w=true):e0 M e d w:=by
 unfold G0 at h;simp only[ah,cj,beq_eq,i4,i8,u0] at h;obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨f,_⟩,_⟩,hlo⟩,hhi⟩,hs1⟩,hs0⟩,ha0⟩,ha⟩,hb⟩,hc⟩,hnc⟩:=h;refine ⟨f,hlo,hhi,hs1,hs0,ha0,?_,?_,hc,hnc⟩
 . rw[ha];exact Zd w.tt d
 . rw[hb];exact Ze w.tt d
def step (w:W ac) (g:Gate):W ac:=w++[g.op.eval (g.inputs.map fun i=>w.getD i false)]
def g7 (J:W (W ac)) (i:ℕ):ℕ:=x9 (J.map fun w=>w.getD i false)
lemma aV (J:W (W ac)) (i r:ℕ) :
  (J.map fun w=>w.getD i false).getD r false=(J.getD r []).getD i false:=by
 simp only[cw,List.getElem?_map];cases J[r]?<;>simp
lemma x0 (J:W (W ac)) (i r:ℕ) :
  (g7 J i).testBit r=(J.getD r []).getD i false:=by
 rw[g7,Ar,aV]
lemma Az {J:W (W ac)} {r:ℕ} (h:r < J.length):J.getD r [] ∈ J:=by
 simp only[cw,cx h,Option.getD_some];exact cc h
lemma Ay {J:W (W ac)} {r:ℕ} (h:J.length<=r):J.getD r []=[]:=by
 simp[List.getElem?_eq_none h]
lemma aX {w:W ac} {g:Gate} {i:ℕ} (hi:i≠w.length) :
  (step w g).getD i false=w.getD i false:=by
 simp only[step,cw];rcases Nat.lt_or_gt_of_ne hi with h | h
 . rw[List.getElem?_append_left h]
 . rw[List.getElem?_eq_none (by simp;omega),List.getElem?_eq_none (by omega)]
lemma aW {w:W ac} {g:Gate} :
  (step w g).getD w.length false=g.op.eval (g.inputs.map fun i=>w.getD i false):=by
 simp[step]
lemma Gt (J:W (W ac)) (g:Gate) (r:ℕ) :
  (J.map (fun w=>step w g)).getD r []=if r < J.length then step (J.getD r []) g else []:=by
 simp only[cw,List.getElem?_map]
 by_cases h:r < J.length
 . simp[h]
 . simp[h]
lemma Be {J:W (W ac)} {L:ℕ} (hl:∀ w ∈ J,w.length=L) (g:Gate) {i:ℕ}
  (hi:i≠L):g7 (J.map (fun w=>step w g)) i=g7 J i:=by
 apply aw;intro r;rw[x0,x0,Gt]
 by_cases h:r < J.length
 . simp only[h,↓reduceIte];rw[aX (by rw[hl _ (Az h)];exact hi)]
 . simp only[h,↓reduceIte];rw[Ay (cy h)]
lemma bO {J:W (W ac)} {L:ℕ} (hl:∀ w ∈ J,w.length=L) {i:ℕ}
  (hi:L<=i):g7 J i=0:=by
 apply aw;intro r;rw[x0,cp]
 by_cases h:r < J.length
 . exact List.getD_eq_default _ _ (by rw[hl _ (Az h)];exact hi)
 . rw[Ay (cy h)];rfl
lemma cK {J:W (W ac)} (hN:J.length=i9) (i r:ℕ) (hr:i9<=r) :
  (g7 J i).testBit r=false:=by
 rw[x0,Ay (by omega)];rfl
lemma Gz {x:ℕ} (hx:∀ r,i9<=r->x.testBit r=false):x&&&c4=x:=by
 apply aw;intro r;rw[ar,A8]
 by_cases h:r < i9<;>simp[h];exact hx r (cy h)
lemma Hc {x:ℕ} (hx:∀ r,i9<=r->x.testBit r=false):x|||c4=c4:=by
 apply aw;intro r;rw[au,A8]
 by_cases h:r < i9<;>simp[h];exact hx r (cy h)
def Bg (g:Gate):Prop:=g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)/\g.inputs.length<=2
lemma z6 {J:W (W ac)} {L:ℕ} (hl:∀ w ∈ J,w.length=L)
  (hN:J.length=i9) (g:Gate) (z:ℕ)
  (hz:∀ r,(r < i9->z.testBit r =
    g.op.eval (g.inputs.map fun i=>(J.getD r []).getD i false)) /\
   (i9<=r->z.testBit r=false)) :
  g7 (J.map (fun w=>step w g)) L=z:=by
 apply aw;intro r;rw[x0,Gt]
 by_cases h:r < J.length
 . simp only[h,↓reduceIte];have:=aW (w:=J.getD r []) (g:=g);rw[hl _ (Az h)] at this;rw[this,(hz r).1 (hN ▸ h)]
 . simp only[h,↓reduceIte];rw[(hz r).2 (by omega)];rfl
def He:GateOp->ac
 | GateOp.not=>true
 | _=>false
def x5 (gs:W Gate):ℕ:=(gs.filter fun g=>He g.op).length
lemma Ye (C:Circuit):x5 C.gates=PEqualNP.NotBracket.notCount C:=by
 unfold x5 PEqualNP.NotBracket.notCount;congr 1;apply List.filter_congr;intro g _
 cases g.op<;>rfl
lemma bQ {J:W (W ac)} {L:ℕ} (hl:∀ w ∈ J,w.length=L)
  (hN:J.length=i9) (av:ad ℕ) (d:∀ i,j8 c4 av (g7 J i))
  (g:Gate) (hg:Bg g) :
  ∃ z,(j8 c4 av z\/(∃ a ∈ av,∃ b ∈ av,a≠b/\z ∈ f0 c4 a b) \/
    (g.op=GateOp.not/\∃ a ∈ av,z ∈ g4 c4 a)) /\
   g7 (J.map (fun w=>step w g)) L=z:=by
 obtain ⟨op,inputs⟩:=g;obtain ⟨l,n⟩:=hg;simp only[Set.mem_insert_iff,Set.mem_singleton_iff] at l;simp only at n;have hi:=cK hN;have m:∀ r,i9<=r->c4.testBit r=false:=fun r hr=>by rw[A8];simp;omega
 have hmk':∀ r,r < i9->c4.testBit r=true:=fun r hr=>by rw[A8];simp;omega
 match inputs,n with
 | [],_ =>
  rcases l with rfl | rfl | rfl
  . refine ⟨c4,inl (inr (inl rfl)),z6 hl hN _ _ ?_⟩;intro r;exact ⟨fun hr=>by simp[hmk' r hr,GateOp.eval],m r⟩
  . refine ⟨0,inl (inl rfl),z6 hl hN _ _ ?_⟩;intro r;exact ⟨fun _=>by simp[GateOp.eval],fun _=>by simp⟩
  . refine ⟨c4,inl (inr (inl rfl)),z6 hl hN _ _ ?_⟩;intro r;exact ⟨fun hr=>by simp[hmk' r hr,GateOp.eval],m r⟩
 | [i],_ =>
  rcases l with rfl | rfl | rfl
  . refine ⟨g7 J i,inl (d i),z6 hl hN _ _ ?_⟩;intro r;exact ⟨fun _=>by simp[x0,GateOp.eval],hi i r⟩
  . refine ⟨g7 J i,inl (d i),z6 hl hN _ _ ?_⟩;intro r;exact ⟨fun _=>by simp[x0,GateOp.eval],hi i r⟩
  . refine ⟨c4^^^g7 J i,?_,z6 hl hN _ _ ?_⟩
    . rcases d i with h0 | h1 | k
      . left;right;left;simp[h0]
      . left;left;simp[h1]
      . by_cases f:c4^^^g7 J i=0
        . exact inl (inl f)
        . by_cases e:c4^^^g7 J i=c4
          . exact inl (inr (inl e))
          . exact inr (inr ⟨rfl,g7 J i,k,bi.mpr ⟨dd _,f,e⟩⟩)
    . intro r;exact ⟨fun hr=>by simp[hmk' r hr,x0,GateOp.eval],
       fun hr=>by simp[m r hr,hi i r hr]⟩
 | [i,j],_ =>
  rcases l with rfl | rfl | rfl
  . refine ⟨g7 J i&&&g7 J j,?_,z6 hl hN _ _ ?_⟩
    . by_cases f:g7 J i&&&g7 J j=0
      . exact inl (inl f)
      . by_cases e:g7 J i&&&g7 J j=c4
        . exact inl (inr (inl e))
        . rcases d i with hi0 | hi1 | p
          . simp[hi0] at f
          . left;rw[hi1,bo,Gz (hi j)];exact d j
          . rcases d j with hj0 | hj1 | o
            . simp[hj0] at f
            . left;rw[hj1,Gz (hi i)];exact d i
            . by_cases he:g7 J i=g7 J j
              . left;rw[he,cm];exact d j
              . exact inr (inl ⟨_,p,_,o,he,bi.mpr ⟨by simp,f,e⟩⟩)
    . intro r;exact ⟨fun _=>by simp[x0,GateOp.eval],fun hr=>by simp[hi i r hr]⟩
  . refine ⟨g7 J i|||g7 J j,?_,z6 hl hN _ _ ?_⟩
    . by_cases f:g7 J i|||g7 J j=0
      . exact inl (inl f)
      . by_cases e:g7 J i|||g7 J j=c4
        . exact inl (inr (inl e))
        . rcases d i with hi0 | hi1 | p
          . left;rw[hi0,BQ];exact d j
          . rw[hi1,bl,Hc (hi j)] at e;exact absurd rfl e
          . rcases d j with hj0 | hj1 | o
            . left;rw[hj0,cs];exact d i
            . rw[hj1,Hc (hi i)] at e;exact absurd rfl e
            . by_cases he:g7 J i=g7 J j
              . left;rw[he,Nat.or_self];exact d j
              . exact inr (inl ⟨_,p,_,o,he,bi.mpr ⟨by simp,f,e⟩⟩)
    . intro r;exact ⟨fun _=>by simp[x0,GateOp.eval],fun hr=>by simp[hi i r hr,hi j r hr]⟩
  . refine ⟨c4^^^g7 J i,?_,z6 hl hN _ _ ?_⟩
    . rcases d i with h0 | h1 | k
      . left;right;left;simp[h0]
      . left;left;simp[h1]
      . by_cases f:c4^^^g7 J i=0
        . exact inl (inl f)
        . by_cases e:c4^^^g7 J i=c4
          . exact inl (inr (inl e))
          . exact inr (inr ⟨rfl,g7 J i,k,bi.mpr ⟨dd _,f,e⟩⟩)
    . intro r;exact ⟨fun hr=>by simp[hmk' r hr,x0,GateOp.eval],
       fun hr=>by simp[m r hr,hi i r hr]⟩
 | _::_::_::_,h=>simp at h
def L2 (gs:W Gate) (J:W (W ac)):W (W ac):=gs.foldl (fun J g=>J.map (fun w=>step w g)) J
lemma bW (gs:W Gate) :
  ∀ J,L2 gs J=J.map (fun w=>gs.foldl step w):=by
 induction gs with
 | nil=>intro J;simp[L2]
 | cons g gs ih=>intro J;show L2 gs (J.map (fun w=>step w g))=_;rw[ih,CR];rfl
lemma bX (gs:W Gate) (hg:∀ g ∈ gs,Bg g)
  (m:g6≠0) (l:g6≠c4) :
  ∀ (L:ℕ) (J:W (W ac)) (av:ad ℕ),(∀ w ∈ J,w.length=L)->J.length=i9 ->
   (∀ i,j8 c4 av (g7 J i))->∀ o,g7 (L2 gs J) o=g6 ->
   k8 (f0 c4) (g4 c4) g6 gs.length (x5 gs) av:=by
 induction gs with
 | nil =>
  intro L J av _ _ d o ho;rcases (ho ▸ d o) with h0 | h1 | hmem
  . exact absurd h0 m
  . exact absurd h1 l
  . exact hmem
 | cons g gs ih =>
  intro L J av hl hN d o ho;obtain ⟨z,hz,f⟩:=bQ hl hN av d g (hg g (by simp))
  have hl':∀ w ∈ J.map (fun w=>step w g),w.length=L+1:=by
   intro w hw;obtain ⟨w0,k,rfl⟩:=az.mp hw;simp[step,hl w0 k]
  have hN':(J.map (fun w=>step w g)).length=i9:=by simp[hN]
  have e:x5 gs<=x5 (g::gs):=by
   unfold x5;rw[BD];split_ifs<;>simp
  rw[bg];rcases hz with hin | ⟨a,ha,b,hb,n,hz⟩ | ⟨j,a,ha,hz⟩
  . have hinv':∀ i,j8 c4 av (g7 (J.map (fun w=>step w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw[f];exact hin
     . rw[Be hl g hi];exact d i
    exact inl (C6 (ih (fun g hg'=>hg g (ch _ hg')) (L+1) _ av hl' hN' hinv' o ho) e)
  . have hinv':∀ i,j8 c4 (insert z av) (g7 (J.map (fun w=>step w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw[f];exact inr (inr (cg _ _))
     . rw[Be hl g hi];rcases d i with h0 | h1 | hm
       . exact inl h0
       . exact inr (inl h1)
       . exact inr (inr (cv hm))
    exact inr (inl ⟨a,ha,b,hb,n,z,hz,
     C6 (ih (fun g hg'=>hg g (ch _ hg')) (L+1) _ (insert z av) hl' hN' hinv' o ho) e⟩)
  . have hinv':∀ i,j8 c4 (insert z av) (g7 (J.map (fun w=>step w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw[f];exact inr (inr (cg _ _))
     . rw[Be hl g hi];rcases d i with h0 | h1 | hm
       . exact inl h0
       . exact inr (inl h1)
       . exact inr (inr (cv hm))
    have hnc_succ:x5 (g::gs)=x5 gs+1:=by
     unfold x5;rw[BD,ite_eq_left (by simp[He,j])];simp
    have h:x5 (g::gs) - 1=x5 gs:=by omega
    exact inr (inr ⟨by omega,a,ha,z,hz,
     h.symm ▸ ih (fun g hg'=>hg g (ch _ hg')) (L+1) _ (insert z av) hl' hN' hinv' o ho⟩)
lemma eB:z8.length=i9:=by decide +kernel
lemma Hd:∀ w ∈ z8,w.length=12:=by decide +kernel
lemma J4:g6≠0/\g6≠c4/\g6&&&c4=g6:=by decide +kernel
lemma cO:(AF 12).all (fun i =>
 let x:=g7 z8 i
 beq x 0||beq x c4||(Y.map (fun u=>land u c4)).contains x)=true:=by decide +kernel
lemma cN:x9 (Hb.map (fun p=>(5013543441:ℕ).testBit (6*p.1.val+p.2.val)))=g6:=by decide +kernel
def S5 (i j w:Nat):Nat:=Q3 (CG 2 i) fun pi=>Q3 (CG 2 j) fun pj=>AA (motive:=fun _=>Nat) (xor w (lor pi pj)) w (Bool.beq (beq (land w pi) 0) (beq (land w pj) 0))
lemma q35 (i j w:Nat):S5 i j w=if w.testBit i=w.testBit j then w else w^^^((2^i)|||(2^j)):=by
 unfold S5;rw[Bl,Bl,U1,U1];cases w.testBit i<;>cases w.testBit j<;>rfl
lemma Zq (i j w k:Nat) :
  (S5 i j w).testBit k=w.testBit (Equiv.swap i j k):=by
 rw[q35]
 by_cases eqij:i=j
 . subst j;simp
 by_cases ki:k=i
 . subst k;simp only[Equiv.swap_apply_left]
   by_cases h:w.testBit i=w.testBit j
   . simpa only[ite_eq_left h] using h
   . simp only[ite_eq_right h,ay,au,BS,an]
     cases a:w.testBit i<;>cases b:w.testBit j<;>simp_all
 by_cases kj:k=j
 . subst k;simp only[Equiv.swap_apply_right]
   by_cases h:w.testBit i=w.testBit j
   . simpa only[ite_eq_left h] using h.symm
   . simp only[ite_eq_right h,ay,au,
      BS,BY]
     cases a:w.testBit i<;>cases b:w.testBit j<;>simp_all
 . rw[Equiv.swap_apply_of_ne_of_ne ki kj]
   split
   . rfl
   . simp[BN (Ne.symm ki),
      BN (Ne.symm kj)]
def n1:W (Nat×Nat)->Nat->Nat
 | [],w=>w
 | (i,j)::xs,w=>S5 i j (n1 xs w)
def Ak:W (Nat×Nat)->Equiv.Perm Nat
 | []=>Equiv.refl _
 | (i,j)::xs=>(Equiv.swap i j).trans (Ak xs)
lemma J2 (xs:W (Nat×Nat)) (w k:Nat) :
  (n1 xs w).testBit k=w.testBit (Ak xs k):=by
 induction xs generalizing k with
 | nil=>rfl
 | cons p tail ih =>
  rcases p with ⟨i,j⟩;exact (Zq i j _ k).trans (ih _)
lemma Zo (xs:W (Nat×Nat)):CO (n1 xs):=by
 intro x y eq;apply aw;intro k;obtain ⟨j,rfl⟩:=(Ak xs).surjective k;simpa only[J2] using congrArg (fun z:Nat=>z.testBit j) eq
lemma Zn (xs:W (Nat×Nat)) (a b:Nat) :
  n1 xs (a&&&b)=n1 xs a&&&n1 xs b:=by
 apply aw;intro j;simp only[J2,ar]
lemma Zw (xs:W (Nat×Nat)) (a b:Nat) :
  n1 xs (a|||b)=n1 xs a|||n1 xs b:=by
 apply aw;intro j;simp only[J2,au]
lemma Zp (xs:W (Nat×Nat)) (a b:Nat) :
  n1 xs (a^^^b)=n1 xs a^^^n1 xs b:=by
 apply aw;intro j;simp only[J2,ay]
lemma Zf (xs:W (Nat×Nat)):n1 xs 0=0:=by
 apply aw;intro j;simp[J2]
lemma Yq (xs:W (Nat×Nat)) (m g:Nat) (k nu:Nat) (s:ad Nat) :
  k8 (f0 m) (g4 m) g k nu s ->
  k8 (f0 (n1 xs m)) (g4 (n1 xs m))
   (n1 xs g) k nu (s.image (n1 xs)):=by
 let f:=n1 xs;have fi:CO f:=Zo xs;have z0:f 0=0:=Zf xs
 have proper {x:Nat} (hn:x≠0/\x≠m):f x≠0/\f x≠f m :=
  ⟨fun eq=>hn.1 (fi (eq.trans z0.symm)),fun eq=>hn.2 (fi eq)⟩
 induction k generalizing nu s with
 | zero =>
  intro h;exact AM f h
 | succ k ih =>
  rintro (i | ⟨a,ha,b,hb,ne,z,hz,d⟩ | ⟨j,a,ha,z,hz,d⟩)
  . exact inl (ih nu s i)
  . obtain ⟨member,pr⟩:=bi.mp hz
    refine inr (inl ⟨f a,AM f ha,f b,AM f hb,
     fun e=>ne (fi e),f z,bi.mpr ⟨?_,proper pr⟩,?_⟩)
    . rcases bh.mp member with rfl | h
      . exact bh.mpr (inl (Zn xs a b))
      . rcases bj.mp h with rfl;exact bh.mpr (inr (bj.mpr (Zw xs a b)))
    . simpa only[CK] using ih nu _ d
  . obtain ⟨member,pr⟩:=bi.mp hz
    refine inr (inr ⟨j,f a,AM f ha,f z,bi.mpr
     ⟨?_,proper pr⟩,?_⟩)
    . rcases bj.mp member with rfl;exact bj.mpr (Zp xs m a)
    . simpa only[CK] using ih (nu - 1) _ d
def l6 (M:ℕ) (A:W ℕ):ad ℕ:=(A.map (·&&&M)).toFinset.filter (fun w=>w≠0/\w≠M)
def Z (M:ℕ) (A:W ℕ) (k:ℕ):Prop:=¬ k8 (f0 M) (g4 M) (g6&&&M) k 1 (l6 M A)
def B3:W ℕ->ℕ->W ℕ
 | [],_=>[]
 | x::xs,am=>if am % 2=1 then x::B3 xs (am/2) else B3 xs (am/2)
def B (am:ℕ):W ℕ:=B3 Y am
lemma Zh {M k:ℕ} (h:a6 M k):Z M Y k:=h
lemma Gd {M k:ℕ} (h:Z M Y k):a6 M k:=h
lemma cA {M:ℕ} {A A':W ℕ} (h:∀ a ∈ A,a ∈ A'):l6 M A ⊆ l6 M A':=by
 intro x hx;simp only[l6,bi,aF,az] at hx ⊢;obtain ⟨⟨a,ha,rfl⟩,h0,h1⟩:=hx;exact ⟨⟨a,h a ha,rfl⟩,h0,h1⟩
lemma Fo {M k:ℕ} {A A':W ℕ} (h:∀ a ∈ A,a ∈ A')
  (h':Z M A' k):Z M A k :=
 fun hb=>h' (F1 hb (cA h))
lemma Yy {M k:ℕ} {A A':W ℕ} (h:A.all (fun a=>A'.contains a)=true)
  (h':Z M A' k):Z M A k :=
 Fo (fun a ha=>bu.mp (bt.mp h a ha)) h'
lemma S4 (L:W ℕ):∀ (am a:ℕ),a ∈ B3 L am->a ∈ L:=by
 induction L with
 | nil=>intro am a ha;simp[B3] at ha
 | cons x xs ih =>
  intro am a ha;simp only[B3] at ha;split_ifs at ha
  . rcases aN.mp ha with rfl | h'
    . exact aN.mpr (inl rfl)
    . exact aN.mpr (inr (ih _ _ h'))
  . exact aN.mpr (inr (ih _ _ ha))
lemma Yg (am:ℕ) {M k:ℕ} (h:a6 M k):Z M (B am) k :=
 Fo (fun a ha=>S4 Y am a ha) h
def a4 (M:ℕ) (A:W ℕ) (K:ℕ) (d:W ℕ):Prop:=∀ (zs:W ℕ) (S:ad ℕ),zs.length<=K->S ⊆ l6 M A->(∀ r ∈ d,r&&&M ∈ S)->¬ n9 (f0 M) (g4 M) (g6&&&M) 1 0 zs S
lemma Y7 {M K:ℕ} {A:W ℕ} (h:a4 M A K []) :
  Z M A K:=by
 intro hb;obtain ⟨zs,e,S,hS,d⟩:=Zv hb;exact h zs S e hS (fun _ hr=>nomatch hr) d
lemma aG (w:ℕ) {M K:ℕ} {A A' f:W ℕ}
  (hA:A.all (fun a=>a==w||A'.contains a)=true)
  (h1:a4 M A' K f) (h2:a4 M A K (w::f)):a4 M A K f:=by
 intro zs S h hS d e
 by_cases hw:w&&&M ∈ S
 . refine h2 zs S h hS ?_ e;intro r hr;rcases aN.mp hr with rfl | hr'
   . exact hw
   . exact d r hr'
 . refine h1 zs S h ?_ d e;intro x hx;have g:=hS hx;simp only[l6,bi,aF,az] at g ⊢;obtain ⟨⟨a,ha,rfl⟩,h0,h1'⟩:=g;refine ⟨⟨a,?_,rfl⟩,h0,h1'⟩;have hb:=bt.mp hA a ha;simp only[af,beq_iff_eq,bu] at hb;rcases hb with rfl | hmem
   . exact absurd hx hw
   . exact hmem
def L3 (M:ℕ) (d:W ℕ) (l:W J):ac:=d.all (fun r=>(l.map J.tt).contains (land r M))
def m3 (M d:ℕ) (f:W (ℕ×ℕ)) (A:W ℕ):W J :=
 let e:=v4 M d (AF i9)
 let raw:=(A.map (fun x=>land x M)).filter (fun y=>!beq y 0&&!beq y M)
 (w3 raw []).map (I3 e f)
def y9 (M d h k i j K:ℕ) (e:W (ℕ×ℕ)) (f:W J)
  (A:W ℕ):ac :=
 let g:=v4 M d (AF i9)
 beq (land M c4) M &&
 beq d (land g6 M)&&!beq d 0&&!beq d M &&
 beq h (xor M d) &&
 beq k (2^g.length - 1) &&
 beq i (f9 e.length) &&
 beq j (l4 K e) &&
 ble K 15 &&
 e.all (fun p=>beq (land p.1 M) p.1 &&
  !beq (land g6 p.1) 0&&!beq (land g6 p.1) p.1 &&
  ble 1 p.2&&ble p.2 (16+K)) &&
 decide (f.map J.tt).Nodup &&
 f.all (G0 M g e) &&
 A.all (fun x=>let y:=land x M;beq y 0||beq y M||(f.map J.tt).contains y) &&
 f.all (fun w=>(A.map (fun x=>land x M)).contains w.tt)
def d0 (M d g j h i K:ℕ) (e:W (ℕ×ℕ)):ac :=
 let f:=v4 M d (AF i9)
 beq (land M c4) M &&
 beq d (land g6 M)&&!beq d 0&&!beq d M &&
 beq g (xor M d) &&
 beq j (2^f.length - 1) &&
 beq h (f9 e.length) &&
 beq i (l4 K e) &&
 ble K 15 &&
 e.all (fun p=>beq (land p.1 M) p.1 &&
  !beq (land g6 p.1) 0&&!beq (land g6 p.1) p.1 &&
  ble 1 p.2&&ble p.2 (16+K))
def m6 (M d f g:ℕ):ac :=
 let e:=v4 M d (AF i9)
 beq (land M c4) M &&
 beq d (land g6 M)&&!beq d 0&&!beq d M &&
 beq f (xor M d) &&
 beq g (2^e.length - 1)
def c5 (M e f K:ℕ) (d:W (ℕ×ℕ)):ac :=
 beq e (f9 d.length) &&
 beq f (l4 K d) &&
 ble K 15 &&
 d.all (fun p=>beq (land p.1 M) p.1 &&
  !beq (land g6 p.1) 0&&!beq (land g6 p.1) p.1 &&
  ble 1 p.2&&ble p.2 (16+K))
lemma c7 {M d e i g h K:ℕ} {f:W (ℕ×ℕ)}
  (hb:m6 M d e i=true)
  (hl:c5 M g h K f=true) :
  d0 M d e i g h K f=true:=by
 unfold d0;unfold m6 at hb;unfold c5 at hl;simp only[ah] at hb hl ⊢;exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨hb.1.1.1.1.1,hb.1.1.1.1.2⟩,hb.1.1.1.2⟩,hb.1.1.2⟩,hb.1.2⟩,hb.2⟩,hl.1.1.1⟩,hl.1.1.2⟩,hl.1.2⟩,hl.2⟩
lemma aB (M d g j h i K:ℕ) (f:W (ℕ×ℕ)) (e:W J)
  (A:W ℕ) :
  y9 M d g j h i K f e A =
   (d0 M d g j h i K f &&
   decide (e.map J.tt).Nodup &&
   e.all (G0 M (v4 M d (AF i9)) f) &&
   A.all (fun x=>let y:=land x M;beq y 0||beq y M||(e.map J.tt).contains y) &&
   e.all (fun w=>(A.map (fun x=>land x M)).contains w.tt)):=rfl
lemma Gs:∀ (xs d:W ℕ) (y:ℕ),y ∈ w3 xs d<->y ∈ xs\/y ∈ d:=by
 intro xs
 induction xs with
 | nil=>intro d y;simp[w3]
 | cons x xs ih =>
  intro d y
  by_cases hc:d.contains x=true
  . have hx:x ∈ d:=bu.mp hc;rw[w3,ite_eq_left hc,ih,aN];constructor
    . rintro (h | h)
      . exact inl (inr h)
      . exact inr h
    . rintro ((rfl | h) | h)
      . exact inr hx
      . exact inl h
      . exact inr h
  . rw[w3,ite_eq_right hc,ih,aN,aN];tauto
lemma aC:∀ (xs d:W ℕ),d.Nodup->(w3 xs d).Nodup:=by
 intro xs
 induction xs with
 | nil=>intro d h;rw[w3];exact List.nodup_reverse.mpr h
 | cons x xs ih =>
  intro d h
  by_cases hc:d.contains x=true
  . rw[w3,ite_eq_left hc];exact ih d h
  . rw[w3,ite_eq_right hc];exact ih _ (bf.mpr ⟨fun hx=>hc (bu.mpr hx),h⟩)
lemma eC (d e:W (ℕ×ℕ)) (w:ℕ):(I3 d e w).tt=w:=rfl
lemma bU (d e:W (ℕ×ℕ)) :
  ∀ L:W ℕ,(L.map (I3 d e)).map J.tt=L:=by
 intro L
 induction L with
 | nil=>rfl
 | cons x L ih=>simp only[bL,ih,eC]
lemma Gw (M d:ℕ) (e:W (ℕ×ℕ)) (A:W ℕ) :
  (m3 M d e A).map J.tt =
   w3 ((A.map (fun x=>land x M)).filter (fun y=>!beq y 0&&!beq y M)) [] :=
 bU _ _ _
lemma bP {M:ℕ} {d e:W (ℕ×ℕ)} {y:ℕ} (hy:land y M=y)
  (h0:beq y 0=false) (h1:beq y M=false) :
  G0 M d e (I3 d e y)=true:=by
 unfold G0 I3;simp only[hy,h0,h1,aj,CS,ap]
lemma Gu {M d:ℕ} {e:W (ℕ×ℕ)} {A:W ℕ} {w:J}
  (hw:w ∈ m3 M d e A) :
  ∃ x ∈ A,w=I3 (v4 M d (AF i9)) e (land x M) /\
   beq (land x M) 0=false/\beq (land x M) M=false:=by
 simp only[m3,az] at hw;obtain ⟨y,hy,rfl⟩:=hw;have h:=(Gs _ [] y).mp hy
 simp only[List.not_mem_nil,or_false,ca,az,ah,
  cj] at h
 obtain ⟨⟨x,hx,rfl⟩,h0,h1⟩:=h;exact ⟨x,hx,rfl,h0,h1⟩
lemma Ai {M d f j g i K:ℕ} {e:W (ℕ×ℕ)} {A:W ℕ}
  (h:d0 M d f j g i K e=true) :
  y9 M d f j g i K e (m3 M d e A) A=true:=by
 rw[aB,h,ak];simp only[ah,decide_eq_true_eq,bt];refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩
 . rw[Gw];exact aC _ _ List.nodup_nil
 . intro w hw;obtain ⟨x,_,rfl,h0,h1⟩:=Gu hw;exact bP (by rw[i4,i4,bn,cm]) h0 h1
 . intro x hx
   show (beq (land x M) 0||beq (land x M) M ||
    ((m3 M d e A).map J.tt).contains (land x M))=true
   rw[Gw]
   cases h0:beq (land x M) 0
   . cases h1:beq (land x M) M
     . simp only[ao];apply bu.mpr;apply (Gs _ _ _).mpr;left;simp only[ca,az,ah,cj];exact ⟨⟨x,hx,rfl⟩,h0,h1⟩
     . simp
   . simp
 . intro w hw;obtain ⟨x,hx,rfl,_,_⟩:=Gu hw;exact bu.mpr (az.mpr ⟨x,hx,rfl⟩)
lemma E {α:Type} {P:α->Prop} {a:α} {l:W α} (ha:P a) (hl:∀ x ∈ l,P x) :
 ∀ x ∈ a::l,P x:=cB ha hl
lemma Yk {M k1 k2:ℕ} {A:W ℕ} (d:k1<=k2)
  (h:Z M A k2):Z M A k1 :=
 fun hb=>h (K1 hb d (le_refl 1))
lemma Zg {M K:ℕ} {A d req':W ℕ}
  (e:req'.all (fun r=>d.contains r)=true) (h:a4 M A K req'):a4 M A K d :=
 fun zs S i hS f g =>
  h zs S i hS (fun r hr=>f r (bu.mp (bt.mp e r hr))) g
lemma Xz {M K:ℕ} {A:W ℕ} (e:W ℕ) (h:Z M A K) :
  a4 M A K e:=by
 intro zs S f hS _ d;exact h (F1 (K1 (Fm (o6 d)) f (le_refl 1)) hS)
lemma Gr {M d xe zv m o K:ℕ} {e:W (ℕ×ℕ)} {z:W J}
  {A zu:W ℕ}
  (zr:y9 M d xe zv m o K e z A=true)
  (hL:∀ p ∈ e,Z p.1 A (p.2 - 1))
  (xb:∀ l ∈ z.sublists.filter (fun l=>L3 M zu l&&y5 zv m o K l),
   ∀ zs:W ℕ,zs.length<=K->¬ n9 (f0 M) (g4 M) d 1 0 zs (l.map J.tt).toFinset) :
  a4 M A K zu:=by
 unfold y9 at zr
 simp only[ah,cj,beq_eq,ble_eq,i4,u0,
  decide_eq_true_eq,bt,af,bu] at zr
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨zh,k⟩,xi⟩,xh⟩,hngoal⟩,xd⟩,x1⟩,x2⟩,hK15⟩,zi⟩,
  zk⟩,zj⟩,zf⟩,ze⟩:=zr
 have ya:d≠0:=fun he=>by simp[he] at xi
 have y2:d≠M:=fun he=>by simp[he] at xh
 let i:=v4 M d (AF i9)
 have v:∀ pq ∈ i,M.testBit pq.1=true/\d.testBit pq.1=true /\
   M.testBit pq.2=true/\d.testBit pq.2=false:=Am M d (AF i9)
 have z1:∀ p ∈ e,p.1&&&M=p.1/\d&&&p.1≠0/\d&&&p.1≠p.1 /\
   1<=p.2/\¬ k8 (f0 p.1) (g4 p.1) (d&&&p.1) (p.2 - 1) 1 (l6 p.1 A):=by
  intro p hp;obtain ⟨⟨⟨⟨zg,xq⟩,xp⟩,xk⟩,_⟩:=zi p hp
  have z2:d&&&p.1=g6&&&p.1:=by
   rw[k,bn,bo M p.1,zg]
  refine ⟨zg,?_,?_,xk,?_⟩
  . rw[z2];intro he;simp[he] at xq
  . rw[z2];intro he;simp[he] at xp
  . rw[z2];exact hL p hp
 have y:∀ p ∈ e,1<=p.2/\p.2<=16+K:=by
  intro p hp;have hc:=zi p hp;exact ⟨hc.1.2,hc.2⟩
 intro zs S t xa xr xc;rw[<- k] at xc;let l:=z.filter (fun w=>decide (w.tt ∈ S));have zy:l ∈ z.sublists:=List.mem_sublists.mpr CL
 have za:(l.map J.tt).Nodup:=by
  have xj:(l.map J.tt).Sublist (z.map J.tt):=List.Sublist.map J.tt CL;exact zk.sublist xj
 have j:∀ w ∈ l,e0 M i e w:=fun w hw =>
  S9 (zj w (ca.mp hw).1)
 have zq:(l.map J.tt).toFinset=S:=by
  ext x;simp only[l,aF,az,ca,decide_eq_true_eq];constructor
  . rintro ⟨w,⟨_,xz⟩,rfl⟩;exact xz
  . intro xo;have zl:=xa xo;simp only[l6,bi,aF,az] at zl;rcases zl with ⟨⟨u,zd,rfl⟩,xx,xw⟩;rcases zf u zd with (h0 | h1) | s
    . exact absurd h0 xx
    . exact absurd h1 xw
    . obtain ⟨w,xf,zm⟩:=az.mp s;exact ⟨w,⟨xf,zm.symm ▸ xo⟩,zm⟩
 have hpor':n9 (f0 M) (g4 M) d 1 0 zs (l.map J.tt).toFinset:=zq ▸ xc;have htr':=o6 hpor'
 have zt:l.length<=K+1:=by
  have:=p3 htr';rw[bR za,cb] at this;omega
 have xn:=R3 K e (by omega)
  (fun p hp=>⟨(y p hp).1,by have:=(y p hp).2;omega⟩)
 have zo:=K7 j (by omega)
 have zb:=l9 e.length (l4 K e) (f8 l) xn.1 zo.1 (fun g f=>by
  have s:e.getD g (0,0) ∈ e:=by
   rw[cw,cx f];exact cc f
  have:=y _ s;rw[xn.2 g f,(zo.2 g f).1];have:=(zo.2 g f).2;omega)
 have zz:t0 (fun M'=>l6 M' A) e K 1 (o - f8 l) l:=by
  rw[x2];refine ⟨zb.1,fun g f=>?_⟩
  have s:e.getD g (0,0) ∈ e:=by
   rw[cw,cx f];exact cc f
  have yi:=z1 _ s;have hlb:=y _ s;rw[zb.2 g f,xn.2 g f,(zo.2 g f).1];have hsl:=(zo.2 g f).2;refine ⟨by omega,0,0,l6 (e.getD g (0,0)).1 A,by omega,de _,?_,by omega⟩;intro w hw;have zn:w ∈ z:=(ca.mp hw).1;obtain ⟨u,zd,xg⟩:=az.mp (ze w zn)
  have xy:w.tt&&&(e.getD g (0,0)).1=u&&&(e.getD g (0,0)).1:=by
   rw[<- xg,bn,bo M _,yi.1]
  rw[xy]
  by_cases h0:u&&&(e.getD g (0,0)).1=0
  . exact inl h0
  . by_cases h1:u&&&(e.getD g (0,0)).1=(e.getD g (0,0)).1
    . exact inr (inl h1)
    . exact inr (inr (bi.mpr ⟨aF.mpr (az.mpr ⟨u,zd,rfl⟩),h0,h1⟩))
 have xm:(o - f8 l)&&&m=m:=by
  rw[x1];exact E8 (avM_fn:=fun M'=>l6 M' A) z1 za j zz htr' t
 have yh:l.isEmpty=false:=by
  cases hl:l
  . exfalso;have h1:=E6 v j htr';rw[hl,B1] at h1
    have zx:0 < i.length:=by
     have xt:∃ b < i9,M.testBit b=true/\d.testBit b=true:=by
      by_contra zc;push Not at zc;apply ya;apply aw;intro b;rw[cp]
      by_cases hb':b < i9
      . by_cases z0:M.testBit b=true
        . exact df.mpr (zc b hb' z0)
        . have xl:M.testBit b=false:=df.mpr z0;rw[k,ar,xl,br]
      . have z0:M.testBit b=false:=by
         have:=congrArg (fun n=>n.testBit b) zh;rw[ar,A8] at this;simp[hb'] at this;exact this
        rw[k,ar,z0,br]
     have xu:∃ b < i9,M.testBit b=true/\d.testBit b=false:=by
      by_contra zc;push Not at zc;apply y2;apply aw;intro b
      by_cases hb':b < i9
      . by_cases z0:M.testBit b=true
        . have y1:d.testBit b=true:=by
           cases h:d.testBit b
           . exact absurd h (zc b hb' z0)
           . rfl
          rw[y1,z0]
        . have xl:M.testBit b=false:=df.mpr z0;rw[k,ar,xl,br]
      . have z0:M.testBit b=false:=by
         have:=congrArg (fun n=>n.testBit b) zh;rw[ar,A8] at this;simp[hb'] at this;exact this
        rw[k,ar,z0,br]
     obtain ⟨p,xk,yf,ye⟩:=xt;obtain ⟨q,yd,yc,yb⟩:=xu
     have s:(p,q) ∈ i:=by
      simp only[i,Ab,K6,BC,az,ca,List.mem_range,
       ah,cj]
      exact ⟨p,⟨xk,yf,ye⟩,q,⟨yd,yc,yb⟩,rfl⟩
     exact BZ s
    have hpow:1 < 2^i.length:=Nat.one_lt_pow (Nat.ne_of_gt zx) (by decide);omega
  . rfl
 have yg:y5 zv m o K l=true:=by
  unfold y5;simp only[yh,aj,ak,ah,ble_eq,beq_eq,i4];refine ⟨⟨⟨zt,xm⟩,?_⟩,?_⟩
  . rw[xd]
    cases xv:beq l.length (K+1)
    . simp only[aj];exact E6 v j htr'
    . simp only[ai];exact C5 v za j htr' t (beq_eq.mp xv)
  . split_ifs with h
    . rw[xd];exact Z4 v za j htr' t h
    . rfl
 have zw:L3 M zu l=true:=by
  simp only[L3,bt,i4,bu];intro r hr;have xs:=xr r hr;rw[<- zq] at xs;exact aF.mp xs
 have zp:l ∈ z.sublists.filter (fun l=>L3 M zu l&&y5 zv m o K l) :=
  ca.mpr ⟨zy,by simp[zw,yg]⟩
 exact xb l zp zs t hpor'
lemma Yr {M d ze zn o j K:ℕ} {e:W (ℕ×ℕ)} {f:W J}
  {A:W ℕ}
  (zt:y9 M d ze zn o j K e f A=true)
  (hL:∀ p ∈ e,Z p.1 A (p.2 - 1))
  (zv:y5 zn o j K f=true ->
   !k4 M d ze zn o K true 0 (sub j (f8 f)) f=true) :
  a4 M A K A:=by
 unfold y9 at zt
 simp only[ah,cj,beq_eq,ble_eq,i4,u0,
  decide_eq_true_eq,bt,af,bu] at zt
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨zk,t⟩,xb⟩,xa⟩,zx⟩,zr⟩,zj⟩,zy⟩,hK15⟩,zl⟩,
  g⟩,zm⟩,zg⟩,z2⟩:=zt
 have xm:d≠0:=fun he=>by simp[he] at xb
 have xl:d≠M:=fun he=>by simp[he] at xa
 let s:=v4 M d (AF i9)
 have r:∀ pq ∈ s,M.testBit pq.1=true/\d.testBit pq.1=true /\
   M.testBit pq.2=true/\d.testBit pq.2=false:=Am M d (AF i9)
 have v:∀ p ∈ e,p.1&&&M=p.1/\d&&&p.1≠0/\d&&&p.1≠p.1 /\
   1<=p.2/\¬ k8 (f0 p.1) (g4 p.1) (d&&&p.1) (p.2 - 1) 1 (l6 p.1 A):=by
  intro p hp;obtain ⟨⟨⟨⟨zh,xk⟩,xj⟩,xc⟩,_⟩:=zl p hp
  have zb:d&&&p.1=g6&&&p.1:=by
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
 have m:∀ w ∈ f,e0 M s e w:=fun w hw=>S9 (zm w hw)
 have xe:(f.map J.tt).toFinset=S:=by
  rw[<- xf];ext x;simp only[l,aF,az,ca,decide_eq_true_eq];constructor
  . rintro ⟨w,⟨_,xv⟩,rfl⟩;exact xv
  . intro xi;have zo:=zz xi;simp only[l6,bi,aF,az] at zo;rcases zo with ⟨⟨u,z1,rfl⟩,xt,xs⟩;rcases zg u z1 with (h0 | h1) | y
    . exact absurd h0 xt
    . exact absurd h1 xs
    . obtain ⟨w,x2,zp⟩:=az.mp y;exact ⟨w,⟨x2,zp.symm ▸ xi⟩,zp⟩
 have hpor':n9 (f0 M) (g4 M) d 1 0 zs (f.map J.tt).toFinset:=xe ▸ x1;have htr':=o6 hpor'
 have zu:f.length<=K+1:=by
  have:=p3 htr';rw[bR g,cb] at this;omega
 have xh:=R3 K e (by omega)
  (fun p hp=>⟨(z0 p hp).1,by have:=(z0 p hp).2;omega⟩)
 have zq:=K7 m (by omega)
 have zc:=l9 e.length (l4 K e) (f8 f) xh.1 zq.1 (fun k i=>by
  have y:e.getD k (0,0) ∈ e:=by
   rw[cw,cx i];exact cc i
  have:=z0 _ y;rw[xh.2 k i,(zq.2 k i).1];have:=(zq.2 k i).2;omega)
 have zi:t0 (fun M'=>l6 M' A) e K 1 (j - f8 f) f:=by
  rw[zy];refine ⟨zc.1,fun k i=>?_⟩
  have y:e.getD k (0,0) ∈ e:=by
   rw[cw,cx i];exact cc i
  have yc:=v _ y;have hlb:=z0 _ y;rw[zc.2 k i,xh.2 k i,(zq.2 k i).1];have hsl:=(zq.2 k i).2;refine ⟨by omega,0,0,l6 (e.getD k (0,0)).1 A,by omega,de _,?_,by omega⟩;intro w hw;obtain ⟨u,z1,zf⟩:=az.mp (z2 w hw)
  have xu:w.tt&&&(e.getD k (0,0)).1=u&&&(e.getD k (0,0)).1:=by
   rw[<- zf,bn,bo M _,yc.1]
  rw[xu]
  by_cases h0:u&&&(e.getD k (0,0)).1=0
  . exact inl h0
  . by_cases h1:u&&&(e.getD k (0,0)).1=(e.getD k (0,0)).1
    . exact inr (inl h1)
    . exact inr (inr (bi.mpr ⟨aF.mpr (az.mpr ⟨u,z1,rfl⟩),h0,h1⟩))
 have xg:(j - f8 f)&&&o=o:=by
  rw[zj];exact E8 (avM_fn:=fun M'=>l6 M' A) v g m zi htr' z
 have yb:f.isEmpty=false:=by
  cases hl:f
  . exfalso;have h1:=E6 r m htr';rw[hl,B1] at h1
    have zw:0 < s.length:=by
     have xp:∃ b < i9,M.testBit b=true/\d.testBit b=true:=by
      by_contra zd;push Not at zd;apply xm;apply aw;intro b;rw[cp]
      by_cases hb':b < i9
      . by_cases za:M.testBit b=true
        . exact df.mpr (zd b hb' za)
        . have xd:M.testBit b=false:=df.mpr za;rw[t,ar,xd,br]
      . have za:M.testBit b=false:=by
         have:=congrArg (fun n=>n.testBit b) zk;rw[ar,A8] at this;simp[hb'] at this;exact this
        rw[t,ar,za,br]
     have xq:∃ b < i9,M.testBit b=true/\d.testBit b=false:=by
      by_contra zd;push Not at zd;apply xl;apply aw;intro b
      by_cases hb':b < i9
      . by_cases za:M.testBit b=true
        . have xw:d.testBit b=true:=by
           cases h:d.testBit b
           . exact absurd h (zd b hb' za)
           . rfl
          rw[xw,za]
        . have xd:M.testBit b=false:=df.mpr za;rw[t,ar,xd,br]
      . have za:M.testBit b=false:=by
         have:=congrArg (fun n=>n.testBit b) zk;rw[ar,A8] at this;simp[hb'] at this;exact this
        rw[t,ar,za,br]
     obtain ⟨p,xc,y2,y1⟩:=xp;obtain ⟨q,xz,xy,xx⟩:=xq
     have y:(p,q) ∈ s:=by
      simp only[s,Ab,K6,BC,az,ca,List.mem_range,
       ah,cj]
      exact ⟨p,⟨xc,y2,y1⟩,q,⟨xz,xy,xx⟩,rfl⟩
     exact BZ y
    have hpow:1 < 2^s.length:=Nat.one_lt_pow (Nat.ne_of_gt zw) (by decide);omega
  . rfl
 have ya:y5 zn o j K f=true:=by
  unfold y5;simp only[yb,aj,ak,ah,ble_eq,beq_eq,i4];refine ⟨⟨⟨zu,xg⟩,?_⟩,?_⟩
  . rw[zr]
    cases xr:beq f.length (K+1)
    . simp only[aj];exact E6 r m htr'
    . simp only[ai];exact C5 r g m htr' z (beq_eq.mp xr)
  . split_ifs with h
    . rw[zr];exact Z4 r g m htr' z h
    . rfl
 have h1:=Gf (avM_fn:=fun M'=>l6 M' A) xm xl r v K true 0
  (j - f8 f) zs f g m zi hpor' z
 rw[<- zx,<- zr,<- zj] at h1;have h2:=zv ya;change !k4 M d ze zn o K true 0 (j - f8 f) f=true at h2;rw[h1] at h2;exact Bool.noConfusion h2
lemma E5 {M d f j g h K:ℕ} {e:W (ℕ×ℕ)} {A:W ℕ}
  (k:d0 M d f j g h K e=true)
  (hL:∀ p ∈ e,Z p.1 A (p.2 - 1))
  (i:([⟨0,sub h (f8 (m3 M d e A)),m3 M d e A⟩]:W i3).all
   (fun s=>!k4 M d f j g K true s.ls s.pz s.ws)=true) :
  a4 M A K A :=
 Yr (Ai k) hL (fun _=>by simpa using i)
lemma Yt {K m:ℕ}
  (d:Y.all (fun x=>(land x c4==x)&&(x != 0)&&(x != c4))=true)
  (h:a4 c4 (B m) K (B m)) (zs:W ℕ) (hk:zs.length<=K) :
  ¬ n9 (f0 c4) (g4 c4) g6 1 0 zs (B m).toFinset:=by
 have valid {x:ℕ} (hx:x ∈ B m):x&&&c4=x/\x≠0/\x≠c4:=by
  have hp:=bt.mp d x (S4 Y m x hx);simpa[ah,i4,and_assoc] using hp
 have ht:g6&&&c4=g6:=J4.2.2;rw[<- ht];apply h zs (B m).toFinset hk
 . intro x hx;have hm:=aF.mp hx;have hp:=valid hm;exact bi.mpr ⟨aF.mpr (az.mpr ⟨x,hm,hp.1⟩),hp.2⟩
 . intro x hx;rw[(valid hx).1];exact aF.mpr hx
lemma b7 {M k:ℕ} {A A':W ℕ} (h:A.all (fun a=>A'.contains a)=true) (h':Z M A' k):Z M A k:=Yy h h'
lemma a5 (am:ℕ) {M k:ℕ} (h:a6 M k):Z M (B am) k:=Yg am h
lemma q3J {M k1 k2:ℕ} {A:W ℕ} (d:k1<=k2) (h:Z M A k2):Z M A k1:=Yk d h
lemma a3 {M k:ℕ} (h:a6 M k):Z M Y k:=h
lemma a9 {M k:ℕ} (h:Z M Y k):a6 M k:=h
lemma d7 (w:ℕ) {M K:ℕ} {A A' d:W ℕ}
 (hA:A.all (fun a=>a==w||A'.contains a)=true) (h1:a4 M A' K d) (h2:a4 M A K (w::d)):a4 M A K d:=aG w hA h1 h2
lemma d6 {M K:ℕ} {A d req':W ℕ} (e:req'.all (fun r=>d.contains r)=true) (h:a4 M A K req'):a4 M A K d:=Zg e h
lemma q6 {M K:ℕ} {A:W ℕ} (d:W ℕ) (h:Z M A K):a4 M A K d:=Xz d h
lemma n3 {M K:ℕ} {A:W ℕ} (h:a4 M A K []):Z M A K:=Y7 h
lemma X {a b:ac} (h:(a&&b)=true):a=true:=(ah a b ▸ h).1
lemma N {a b:ac} (h:(a&&b)=true):b=true:=(ah a b ▸ h).2
lemma I {a b c d:ac} (h:(((a&&b)&&c)&&d)=true):a=true:=X (X (X h))
lemma H {a b c d:ac} (h:(((a&&b)&&c)&&d)=true):b=true:=N (X (X h))
lemma G {a b c d:ac} (h:(((a&&b)&&c)&&d)=true):c=true:=N (X h)
lemma F {a b c d:ac} (h:(((a&&b)&&c)&&d)=true):d=true:=N h
def T8 (M:ℕ) (A:W ℕ):W ℕ:=(A.map (fun a=>land a M)).filter (fun y=>!beq y 0&&!beq y M)
lemma Fj {M:ℕ} {A:W ℕ} {x:ℕ} :
  x ∈ T8 M A<->x ∈ l6 M A:=by
 simp only[T8,l6,ca,az,bi,aF,
  ah,cj,i4]
 constructor
 . rintro ⟨⟨a,ha,rfl⟩,h0,h1⟩;exact ⟨⟨a,ha,rfl⟩,fun h=>by simp[h] at h0,fun h=>by simp[h] at h1⟩
 . rintro ⟨⟨a,ha,rfl⟩,h0,h1⟩;exact ⟨⟨a,ha,rfl⟩,df.mpr (fun h=>h0 (beq_eq.mp h)),df.mpr (fun h=>h1 (beq_eq.mp h))⟩
def U (n:ℕ):W (ℕ×ℕ):=if h:n=0 then [] else (n % 64,(n/64) % 64)::U (n/4096)
def O (xs:W (ℕ×ℕ)) (M M':ℕ) (A A':W ℕ):ac:=beq (n1 xs M) M'&&beq (n1 xs (land g6 M)) (land g6 M')&&(T8 M A).all (fun x=>(T8 M' A').contains (n1 xs x))
lemma V {xs:W (ℕ×ℕ)} {M M' k:ℕ} {A A':W ℕ}
  (d:O xs M M' A A'=true)
  (h:Z M' A' k):Z M A k:=by
 unfold O at d;simp only[ah,beq_eq,i4,bt,bu] at d;obtain ⟨⟨hM,hT⟩,e⟩:=d;intro hb;have hb':=Yq xs M (g6&&&M) k 1 (l6 M A) hb;rw[hM,hT] at hb';apply h;apply F1 hb';intro y hy;obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hy;exact Fj.mp (e x (Fj.mpr hx))
lemma Af:∀ (xs:W ℕ) (m:ℕ),xs.Nodup->(B3 xs m).Nodup
 | [],_,_=>List.nodup_nil
 | x::xs,m,d=>by
  rw[bf] at d
  unfold B3
  split_ifs
  . rw[bf]
    exact ⟨fun e=>d.1 (S4 xs (m/2) x e),Af xs (m/2) d.2⟩
  . exact Af xs (m/2) d.2
def g8 (M_sub K_sub K:ℕ) (A:W ℕ):ac:=beq (land M_sub c4) M_sub&&!beq (land g6 M_sub) 0&&!beq (land g6 M_sub) M_sub&&ble K ((A.filter (fun u=>g3 M_sub u)).length+K_sub)
lemma h8 {M_sub K_sub K m:ℕ}
  (p:Y.all (fun x=>(land x c4==x)&&(x != 0)&&(x != c4))=true)
  (z1:Y.Nodup)
  (d:g8 M_sub K_sub K (B m)=true)
  (hL:Z M_sub (B m) K_sub) :
  a4 c4 (B m) K (B m):=by
 unfold g8 at d;simp only[ah,cj,beq_eq,ble_eq,i4] at d;obtain ⟨⟨⟨j,o⟩,n⟩,hlen_ge⟩:=d;have z0:g6&&&M_sub≠0:=fun h=>by simp[h] at o
 have z:g6&&&M_sub≠M_sub:=fun h=>by simp[h] at n
 have ht:g6&&&c4=g6:=J4.2.2
 have valid {x:ℕ} (hx:x ∈ B m):x&&&c4=x/\x≠0/\x≠c4:=by
  have hp:=bt.mp p x (S4 Y m x hx);simpa[ah,i4,and_assoc] using hp
 intro zs S hzs_le i s k;rw[ht] at k
 have r:S=(B m).toFinset:=by
  ext x;constructor
  . intro hx;have v:=i hx;simp only[l6,bi,aF,az] at v;rcases v with ⟨⟨u,hu,rfl⟩,_,_⟩;rw[(valid hu).1];exact aF.mpr hu
  . intro hx;have hu:=aF.mp hx;have hr:=s x hu
    rwa [(valid hu).1] at hr
 subst r;have y:=o6 k
 have g:∀ t ∈ (B m).toFinset,j8 M_sub (l6 M_sub (B m)) (t&&&M_sub):=by
  intro t l;have hu:=aF.mp l
  by_cases h0:t&&&M_sub=0
  . exact inl h0
  . by_cases h1:t&&&M_sub=M_sub
    . exact inr (inl h1)
    . exact inr (inr (bi.mpr ⟨aF.mpr (az.mpr ⟨t,hu,rfl⟩),h0,h1⟩))
 obtain ⟨mc,hmc_le,z2⟩:=Fk j z0 z zs 1 (B m).toFinset (l6 M_sub (B m)) y g;have q:(B m).Nodup:=Af Y m z1
 have f:((B m).toFinset.filter (fun w=>g3 M_sub w=true)) =
   ((B m).filter (fun w=>g3 M_sub w)).toFinset:=by
  ext x;simp
 have hflt_card:((B m).toFinset.filter (fun w=>g3 M_sub w=true)).card =
   ((B m).filter (fun w=>g3 M_sub w)).length:=by
  rw[f,bR (q.filter _)]
 have e:mc<=K_sub:=by omega
 exact hL (K1 z2 e (le_refl 1))
def F3 (e d K:ℕ) (g:W ℕ) (M:ℕ) :
  W J->W ℕ->ℕ->ℕ->ℕ->W J->W i3
 | [],_,len,pz,cut1,f =>
   AA (motive:=fun _=>W i3) []
    (let l:=f.reverse
     AA (motive:=fun _=>W i3) [] [⟨0,pz,l⟩]
      (AA
       (AA true (l5 e l) (beq len K))
       (beq (c9 false l) e)
       (beq len (K+1))))
    (!f.isEmpty&&beq cut1 e)
 | w::ws,sufs,len,pz,cut1,f =>
   AC (motive:=fun _=>W i3) []
    (fun h sufsTl _ =>
     let om :=
      AA (motive:=fun _=>W i3)
       (AA (motive:=fun _=>W i3) []
        (F3 e d K g M ws sufsTl len pz cut1 f)
        (beq (lor cut1 h) e))
       []
       (g.any (fun r=>beq (land r M) w.tt))
     let incl :=
      AA (motive:=fun _=>W i3) []
       (Q3 (sub pz w.c) fun pz' =>
        AA (motive:=fun _=>W i3) []
         (Q3 (lor cut1 w.s1) fun cut1' =>
          AA (motive:=fun _=>W i3) []
           (F3 e d K g M ws sufsTl (succ len) pz' cut1' (w::f))
           (beq (lor cut1' h) e))
         (beq (land pz' d) d))
       (ble (succ len) (K+1))
     om++incl)
    sufs
def x6 (h e f K:ℕ) (g:W ℕ) (M:ℕ) (d:W J):W i3:=F3 h e K g M d (G1 true d) 0 f 0 []
lemma bN (l1 l2:W J):f8 (l1++l2)=f8 l1+f8 l2:=by
 induction l1 with
 | nil=>simp[f8]
 | cons w ws ih=>change w.c+f8 (ws++l2)=(w.c+f8 ws)+f8 l2;omega
lemma bY {M:ℕ} {d:W (ℕ×ℕ)} {e:W (ℕ×ℕ)} {w:J}
  (hw:e0 M d e w) (r:ℕ) (hr:d.length<=r):w.s1.testBit r=false:=by
 rw[hw.hs1,hw.hlo,hw.hhi,ay,u8,u7];have hn:¬ r < d.length:=by omega
 simp[hn]
lemma Y9 {M:ℕ} {e:W (ℕ×ℕ)} {f:W (ℕ×ℕ)} {d:ac}
  {ws:W J} (g:∀ w ∈ ws,e0 M e f w) (r:ℕ) (hr:e.length<=r) :
  (c9 d ws).testBit r=false:=by
 rw[m0];simp only[AO];intro w hw;have h1:=bY (g w hw) r hr
 cases d
 . change ¬ (w.s0.testBit r=true);rw[(g w hw).hs0,ar,h1,br];decide
 . change ¬ (w.s1.testBit r=true);rw[h1];decide
lemma Fn {M:ℕ} {d:W (ℕ×ℕ)} {f:W (ℕ×ℕ)}
  {ws:W J} (g:∀ w ∈ ws,e0 M d f w) (h:c9 false ws=2^d.length - 1) :
  c9 true ws=2^d.length - 1:=by
 apply aw;intro r
 by_cases hr:r < d.length
 . have hm:(2^d.length - 1).testBit r=true:=by rw[ax];simpa using hr
   rw[hm];have hf:=congrArg (fun x=>x.testBit r) h;rw[hm,m0,bz] at hf;obtain ⟨w,hw,e⟩:=hf;rw[m0,bz];refine ⟨w,hw,?_⟩;change w.s0.testBit r=true at e;rw[(g w hw).hs0,ar,ah] at e;exact e.2
 . have i:d.length<=r:=by omega
   rw[Y9 g r i,ax];simp[hr]
lemma Fh {M:ℕ} {d:W (ℕ×ℕ)} {e:W (ℕ×ℕ)}
  {l1 l2 ws:W J} (i:l2.Sublist ws)
  (h:∀ w ∈ l1,e0 M d e w) (g:∀ w ∈ ws,e0 M d e w)
  (f:c9 true (l1++l2)=2^d.length - 1) :
  lor (c9 true l1) (c9 true ws)=2^d.length - 1:=by
 apply aw;intro r;change ((c9 true l1)|||(c9 true ws)).testBit r=_;rw[au]
 by_cases hr:r < d.length
 . have hm:(2^d.length - 1).testBit r=true:=by rw[ax];simpa using hr
   rw[hm];have hf:=congrArg (fun x=>x.testBit r) f;rw[hm,A7,au,af] at hf;rcases hf with h1 | h2
   . rw[h1,an]
   . rw[m0,bz] at h2;obtain ⟨w,hw,l⟩:=h2
     have k:(c9 true ws).testBit r=true:=by
      rw[m0,bz];exact ⟨w,i.subset hw,l⟩
     rw[k,BY]
 . have j:d.length<=r:=by omega
   rw[Y9 h r j,Y9 g r j,ax];simp[hr]
lemma Zc {M K:ℕ} {l:W (ℕ×ℕ)} {d:W (ℕ×ℕ)}
  (hK15:K<=15) (h:∀ p ∈ d,1<=p.2/\p.2<=16+K)
  {p q:W J} (m:∀ w ∈ p,e0 M l d w) (o:∀ w ∈ q,e0 M l d w)
  (t:(p++q).length<=K+1)
  (hg:(l4 K d - f8 (p++q))&&&f9 d.length=f9 d.length) :
  (l4 K d - f8 p)&&&f9 d.length=f9 d.length:=by
 have u:=R3 K d (by omega)
  (fun r hr=>⟨(h r hr).1,by have:=(h r hr).2;omega⟩)
 have n:∀ w ∈ p++q,e0 M l d w:=fun w hw=>by
  rcases bp.mp hw with hp | hq
  . exact m w hp
  . exact o w hq
 have g:=K7 n (by omega);have j:=K7 m (by simp at t;omega)
 have i:=l9 d.length (l4 K d) (f8 (p++q)) u.1 g.1 (fun f e=>by
  have s:d.getD f (0,0) ∈ d:=by
   rw[cw,cx e];exact cc e
  have:=h _ s;rw[u.2 f e,(g.2 f e).1];have:=(g.2 f e).2;omega)
 have k:=l9 d.length (l4 K d) (f8 p) u.1 j.1 (fun f e=>by
  have s:d.getD f (0,0) ∈ d:=by
   rw[cw,cx e];exact cc e
  have:=h _ s;rw[u.2 f e,(j.2 f e).1];have:=(j.2 f e).2;simp at t;omega)
 rw[v6 d.length _ i.1] at hg;rw[v6 d.length _ k.1];intro f e;have h1:=hg f e;rw[i.2 f e,(g.2 f e).1] at h1;rw[k.2 f e,(j.2 f e).1]
 have hle_sl:i1 p f<=i1 (p++q) f:=by
  clear h1 i k g j u hg n m o t
  induction p with
  | nil=>simp[i1]
  | cons w ws ih=>simp only[ci,i1];exact Nat.add_le_add_left ih _
 omega
lemma Fi {M K:ℕ} {e:W (ℕ×ℕ)} {lanes:W (ℕ×ℕ)} {zb:W ℕ}
  (zu:K<=15) (zj:∀ p ∈ lanes,1<=p.2/\p.2<=16+K) :
  ∀ (ws d l2:W J),
   l2.Sublist ws ->
   ((d.reverse++ws).map J.tt).Nodup ->
   (∀ w ∈ d.reverse++ws,e0 M e lanes w) ->
   L3 M zb (d.reverse++l2)=true ->
   y5 (2^e.length - 1) (f9 lanes.length) (l4 K lanes) K (d.reverse++l2)=true ->
   (⟨0,l4 K lanes - f8 (d.reverse++l2),d.reverse++l2⟩:i3) ∈
    F3 (2^e.length - 1) (f9 lanes.length) K zb M ws (G1 true ws)
     d.length (l4 K lanes - f8 d.reverse) (c9 true d.reverse) d:=by
 intro ws;induction ws with
 | nil =>
  intro d l2 t _ o _ q
  cases t
  simp only[List.append_nil] at o q ⊢;unfold y5 at q;simp only[ah,cj,ble_eq,beq_eq,i4] at q;obtain ⟨⟨⟨⟨zw,hlen⟩,hgd⟩,hnc⟩,zs⟩:=q
  have z2:(!d.isEmpty)=true:=by
   cases d with
   | nil=>simp at zw
   | cons _ _=>rfl
  have zq:c9 true d.reverse=2^e.length - 1:=by
   cases f:d.length.beq (K+1)
   . simp[f] at hnc;exact hnc
   . simp[f] at hnc;exact Fn o hnc
  unfold F3
  have zi:(!d.isEmpty&&beq (c9 true d.reverse) (2^e.length - 1))=true:=by
   simp[z2,zq]
  have zh:AA
    (AA true (l5 (2^e.length - 1) d.reverse) (beq d.length K))
    (beq (c9 false d.reverse) (2^e.length - 1))
    (beq d.length (K+1))=true:=by
   cases h1:d.length.beq (K+1)
   . simp only[g5]
     cases h2:d.length.beq K
     . rfl
     . simp only[↓reduceIte];have zt:d.length=K:=beq_eq.mp h2;simp[zt] at zs;exact zs
   . simp[h1] at hnc;exact beq_eq.mpr hnc
  rw[zi]
  change (⟨0,l4 K lanes - f8 d.reverse,d.reverse⟩:i3) ∈
   AA (motive:=fun _=>W i3) [] [⟨0,l4 K lanes - f8 d.reverse,d.reverse⟩]
    (AA
     (AA true (l5 (2^e.length - 1) d.reverse) (beq d.length K))
     (beq (c9 false d.reverse) (2^e.length - 1))
     (beq d.length (K+1)))
  rw[zh];exact List.mem_singleton_self _
 | cons w ws ih =>
  intro d l2 t zg o z1 q;have h:∀ x ∈ d.reverse,e0 M e lanes x:=fun x hx=>o x (List.mem_append_left _ hx);have zl:e0 M e lanes w:=o w (BB _ (List.mem_cons_self));have j:∀ x ∈ ws,e0 M e lanes x:=fun x hx=>o x (BB _ (ch _ hx))
  have zm:∀ x ∈ d.reverse++l2,e0 M e lanes x:=fun x hx=>by
   rcases bp.mp hx with ha | hl
   . exact h x ha
   . exact o x (BB _ (t.subset hl))
  have i:=q;unfold y5 at i;simp only[ah,cj,ble_eq,beq_eq,i4] at i
  have l:c9 true (d.reverse++l2)=2^e.length - 1:=by
   have hnc:=i.1.2
   cases f:(d.length+l2.length).beq (K+1)
   . simp[f] at hnc;exact hnc
   . simp[f] at hnc;exact Fn zm hnc
  rw[bK true (w::ws)];unfold F3;simp only[bp]
  cases t with
  | cons _ hsub' =>
   left
   have v:zb.any (fun r=>beq (land r M) w.tt)=false:=by
    cases ze:zb.any (fun r=>beq (land r M) w.tt)
    . rfl
    . exfalso;obtain ⟨r,zn,zo⟩:=bz.mp ze;have g:=bt.mp z1 r zn;rw[bu] at g;have zc:land r M=w.tt:=beq_eq.mp zo;rw[zc] at g;rw[AW,List.nodup_append] at zg;obtain ⟨hnd1,zk,zp⟩:=zg;rw[bL,bf] at zk;rw[AW,bp] at g;rcases g with z0 | za
      . exact zp w.tt z0 w.tt (List.mem_cons_self) rfl
      . exact zk.1 ((List.Sublist.map J.tt hsub').subset za)
   have k:lor (c9 true d.reverse) (c9 true ws)=2^e.length - 1 :=
    Fh hsub' h j l
   simp only[v,k,CS]
   have hnd':((d.reverse++ws).map J.tt).Nodup:=by
    have u:(d.reverse++ws).Sublist (d.reverse++(w::ws)) :=
     List.Sublist.append (List.Sublist.refl _) (List.sublist_cons_self w ws)
    exact zg.sublist (u.map J.tt)
   have hwf':∀ x ∈ d.reverse++ws,e0 M e lanes x:=fun x hx=>by
    rcases bp.mp hx with ha | zv
    . exact h x ha
    . exact j x zv
   exact ih d l2 hsub' hnd' hwf' z1 q
  | cons_cons _ hsub' =>
   rename_i l2'
   right
   have s:ble (succ d.length) (K+1)=true:=by
    apply ble_eq.mpr;have hl:=i.1.1.1.2;simp only[length_append,List.length_reverse,bg] at hl;omega
   have n:(w::d).reverse++l2'=d.reverse++(w::l2'):=by simp
   have zd:f8 (w::d).reverse=f8 d.reverse+w.c:=by
    rw[be,bN];change f8 d.reverse+(w.c+0)=_;omega
   have zf:sub (l4 K lanes - f8 d.reverse) w.c =
     l4 K lanes - f8 (w::d).reverse:=by
    rw[zd];exact Nat.sub_sub _ _ _
   have m:∀ x ∈ (w::d).reverse,e0 M e lanes x:=fun x hx=>by
    rw[be,bp,BL] at hx;rcases hx with ha | rfl
    . exact h x ha
    . exact zl
   have hwf_l2':∀ x ∈ l2',e0 M e lanes x:=fun x hx=>j x (hsub'.subset hx)
   have y:(l4 K lanes - f8 (w::d).reverse)&&&f9 lanes.length =
     f9 lanes.length:=by
    apply Zc zu zj m hwf_l2'
    . rw[n];exact i.1.1.1.2
    . rw[n];exact i.1.1.2
   have z:lor (c9 true d.reverse) w.s1=c9 true (w::d).reverse:=by
    rw[be,A7];change (c9 true d.reverse)|||w.s1=(c9 true d.reverse)|||(w.s1|||0);simp
   have k:lor (c9 true (w::d).reverse) (c9 true ws)=2^e.length - 1:=by
    apply Fh hsub' m j;rw[n];exact l
   simp only[s,g5,↓reduceIte,Bl,zf,i4,y,CS,z,k]
   have hnd':(((w::d).reverse++ws).map J.tt).Nodup:=by
    simpa[be,bd] using zg
   have hwf':∀ x ∈ (w::d).reverse++ws,e0 M e lanes x:=by
    simpa[be,bd] using o
   have zr:=ih (w::d) l2' hsub' hnd' hwf' (by rw[n];exact z1) (by rw[n];exact q);simpa[n] using zr
lemma Zx {M e z1 zf k g K:ℕ} {d:W (ℕ×ℕ)} {m:W J}
  {A zr:W ℕ}
  (zc:y9 M e z1 zf k g K d m A=true)
  (hL:∀ p ∈ d,Z p.1 A (p.2 - 1))
  (zq:(x6 zf k g K zr M m).all
   (fun s=>!k4 M e z1 zf k K true s.ls s.pz s.ws)=true) :
  a4 M A K zr:=by
 have zz:=zc;unfold y9 at zc
 simp only[ah,cj,beq_eq,ble_eq,i4,u0,
  decide_eq_true_eq,bt,af,bu] at zc
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub,zv⟩,zx⟩,zw⟩,zo⟩,zi⟩,r⟩,t⟩,xb⟩,v⟩,
  n⟩,zd⟩,hcov_inpw⟩,z2⟩:=zc
 have xe:e≠0:=fun he=>by simp[he] at zx
 have xd:e≠M:=fun he=>by simp[he] at zw
 let z0:=v4 M e (AF i9)
 have zn:∀ pq ∈ z0,M.testBit pq.1=true/\e.testBit pq.1=true /\
   M.testBit pq.2=true/\e.testBit pq.2=false:=Am M e (AF i9)
 have o:∀ p ∈ d,p.1&&&M=p.1/\e&&&p.1≠0/\e&&&p.1≠p.1 /\
   1<=p.2/\¬ k8 (f0 p.1) (g4 p.1) (e&&&p.1) (p.2 - 1) 1 (l6 p.1 A):=by
  intro p hp;obtain ⟨⟨⟨⟨za,xa⟩,x2⟩,xf⟩,_⟩:=v p hp
  have q:e&&&p.1=g6&&&p.1:=by
   rw[zv,bn,bo M p.1,za]
  refine ⟨za,?_,?_,xf,?_⟩
  . rw[q];intro he;simp[he] at xa
  . rw[q];intro he;simp[he] at x2
  . rw[q];exact hL p hp
 have i:∀ p ∈ d,1<=p.2/\p.2<=16+K:=fun p hp=>⟨(v p hp).1.2,(v p hp).2⟩;have x:∀ w ∈ m,e0 M z0 d w:=fun w hw=>S9 (zd w hw);apply Gr zz hL;intro l hl zs zl hpor';obtain ⟨z,zk⟩:=ca.mp hl;have j:l.Sublist m:=List.mem_sublists.mp z;obtain ⟨zm,zy⟩:=ah _ _ ▸ zk
 have ze:(⟨0,g - f8 l,l⟩:i3) ∈ x6 zf k g K zr M m:=by
  unfold x6;rw[zi,r,t]
  have h1:=Fi xb i m [] l j
   (by simpa using n) (by simpa using x)
   (by simpa using zm) (by simpa[zi,r,t] using zy)
  simpa[f8,c9] using h1
 have zg:∀ w ∈ l,e0 M z0 d w:=fun w hw=>x w (j.subset hw);have zj:(l.map J.tt).Nodup:=n.sublist (j.map J.tt);have htr':=o6 hpor'
 have hcard_l:l.length<=K+1:=by
  have:=p3 htr';rw[bR zj,cb] at this;omega
 have x1:=R3 K d (by omega)
  (fun p hp=>⟨(i p hp).1,by have:=(i p hp).2;omega⟩)
 have zh:=K7 zg (by omega)
 have y:=l9 d.length (l4 K d) (f8 l) x1.1 zh.1 (fun h f=>by
  have zb:d.getD h (0,0) ∈ d:=by
   rw[cw,cx f];exact cc f
  have:=i _ zb;rw[x1.2 h f,(zh.2 h f).1];have:=(zh.2 h f).2;omega)
 have zp:t0 (fun M'=>l6 M' A) d K 1 (g - f8 l) l:=by
  rw[t];refine ⟨y.1,fun h f=>?_⟩
  have zb:d.getD h (0,0) ∈ d:=by
   rw[cw,cx f];exact cc f
  have xg:=o _ zb;have hlb:=i _ zb;rw[y.2 h f,x1.2 h f,(zh.2 h f).1];have hsl:=(zh.2 h f).2;refine ⟨by omega,0,0,l6 (d.getD h (0,0)).1 A,by omega,de _,?_,by omega⟩;intro w hw;obtain ⟨u,zt,zu⟩:=az.mp (z2 w (j.subset hw))
  have xc:w.tt&&&(d.getD h (0,0)).1=u&&&(d.getD h (0,0)).1:=by
   rw[<- zu,bn,bo M _,xg.1]
  rw[xc]
  by_cases h0:u&&&(d.getD h (0,0)).1=0
  . exact inl h0
  . by_cases h1:u&&&(d.getD h (0,0)).1=(d.getD h (0,0)).1
    . exact inr (inl h1)
    . exact inr (inr (bi.mpr ⟨aF.mpr (az.mpr ⟨u,zt,rfl⟩),h0,h1⟩))
 have h1:=Gf (avM_fn:=fun M'=>l6 M' A) xe xd zn o K true 0
  (g - f8 l) zs l zj zg zp hpor' zl
 rw[<- zo,<- zi,<- r] at h1;have h2:=bt.mp zq ⟨0,g - f8 l,l⟩ ze;change !k4 M e z1 zf k K true 0 (g - f8 l) l=true at h2;rw[h1] at h2;exact Bool.noConfusion h2
lemma d5 {M d g j f h K:ℕ} {e:W (ℕ×ℕ)} {A k:W ℕ}
  (l:d0 M d g j f h K e=true)
  (hL:∀ p ∈ e,Z p.1 A (p.2 - 1))
  (i:(x6 j f h K k M (m3 M d e A)).all
   (fun s=>!k4 M d g j f K true s.ls s.pz s.ws)=true) :
  a4 M A K k :=
 Zx (Ai l) hL i
lemma d9 {M d g j f h K:ℕ} {e:W (ℕ×ℕ)} {A:W ℕ}
  (k:d0 M d g j f h K e=true)
  (hL:∀ p ∈ e,Z p.1 A (p.2 - 1))
  (i:(x6 j f h K [] M (m3 M d e A)).all
   (fun s=>!k4 M d g j f K true s.ls s.pz s.ws)=true) :
  Z M A K :=
 Y7 (d5 k hL i)
lemma i0 {M d g j f h K:ℕ} {e:W (ℕ×ℕ)}
  (k:d0 M d g j f h K e=true)
  (hL:∀ p ∈ e,a6 p.1 (p.2 - 1))
  (i:(x6 j f h K [] M (m3 M d e Y)).all
   (fun s=>!k4 M d g j f K true s.ls s.pz s.ws)=true) :
  a6 M K :=
 Gd (d9 k (fun p hp=>Zh (hL p hp)) i)
lemma Yf {M d f k h i K:ℕ} {e:W (ℕ×ℕ)} {A:W ℕ} {g:W J}
  (hI:g=m3 M d e A)
  (l:d0 M d f k h i K e=true)
  (hL:∀ p ∈ e,Z p.1 A (p.2 - 1))
  (j:([⟨0,sub i (f8 g),g⟩]:W i3).all
   (fun s=>!k4 M d f k h K true s.ls s.pz s.ws)=true) :
  a4 M A K A:=by
 subst hI;exact E5 l hL j
abbrev D0 (cell target ngoal m60 guard k:ℕ) (s:i3):ac :=
 !k4 cell target ngoal m60 guard k true s.ls s.pz s.ws
abbrev Hf (cell target ngoal m60 guard k:ℕ) (q:ac×i3):ac :=
 !k4 cell target ngoal m60 guard k q.1 q.2.ls q.2.pz q.2.ws
abbrev a8 (M T NG M60 GD BI K:ℕ) (req:W ℕ) (L:W (ℕ×ℕ)) (A:W ℕ):ac :=
 (x6 M60 GD BI K req M (m3 M T L A)).all (D0 M T NG M60 GD K)
lemma bC {K u t:ℕ} {masks:W ℕ}
  (z1:d0 c4 g6 t u 0 0 K []=true)
  (v:Y.all (fun x=>(land x c4==x)&&(x != 0)&&(x != c4))=true)
  (z0:(x6 u 0 0 K [] c4 (m3 c4 g6 [] Y)).all
   (fun s=>masks.any (fun m=>s.ws.map J.tt==B m))=true)
  (every:∀ m ∈ masks,a4 c4 (B m) K (B m)) :
  a6 c4 K:=by
 have d:=Ai (A:=Y) z1;have z:=d;unfold y9 at d
 simp only[ah,cj,beq_eq,ble_eq,i4,u0,
  decide_eq_true_eq,bt,af,bu] at d
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_,_⟩,_⟩,_⟩,_⟩,q⟩,hguard⟩,hbinit⟩,z2⟩,_⟩,
  i⟩,g⟩,_⟩,_⟩:=d
 let r:=v4 c4 g6 (AF i9)
 have k:∀ w ∈ m3 c4 g6 [] Y,e0 c4 r [] w :=
  fun w hw=>S9 (g w hw)
 apply Gd;apply Y7;apply Gr z a7;intro l hl zs hz hp;obtain ⟨f,n⟩:=ca.mp hl;have p:l.Sublist (m3 c4 g6 [] Y):=List.mem_sublists.mp f;obtain ⟨o,y⟩:=ah _ _ ▸ n
 have j:(⟨0,0 - f8 l,l⟩:i3) ∈
   x6 u 0 0 K [] c4 (m3 c4 g6 [] Y):=by
  unfold x6
  have h1:=Fi (lanes:=[]) z2 (fun _ h=>by cases h)
   (m3 c4 g6 [] Y) [] l p
   (by simpa using i) (by simpa using k)
   (by simpa using o) (by simpa[q,f9,l4] using y)
  rw[q];simpa[f8,c9,f9,l4] using h1
 have h:=bt.mp z0 ⟨0,0 - f8 l,l⟩ j;obtain ⟨m,hm,he⟩:=bz.mp h;have e:=beq_iff_eq.mp he;rw[e] at hp;exact Yt v (every m hm) zs hz hp
abbrev dg:=[(64440241980,10)]
abbrev dh:=[(732871360,10)]
abbrev di:=[(15179385,10)]
abbrev dj:=[(64440241980,9),(57996217782,9)]
abbrev dk:=[(40359055360,9)]
abbrev dl:=[(11451072,9)]
abbrev dm:=[(10918505,9)]
abbrev dn:=B 4093
abbrev dp:=B 4094
abbrev dq:=B 4031
abbrev dr:=B 4087
abbrev ds:=B 2047
abbrev dt:=B 3071
abbrev du:=B 4091
abbrev dv:=B 4079
abbrev dw:=B 3583
abbrev dx:=B 3839
abbrev dy:=B 3967
abbrev dz:=B 4063
abbrev ea:=B 3067
abbrev eb:=B 3965
abbrev ec:=B 3951
abbrev ed:=B 3838
abbrev ee:=B 4029
abbrev ef:=B 2039
abbrev eg:=B 3831
abbrev eh:=B 3069
abbrev ei:=B 2045
abbrev ej:=B 3579
abbrev ek:=B 2046
abbrev el:=B 3835
abbrev em:=B 2043
abbrev en:=B 3963
abbrev eo:=B 3582
abbrev ep:=B 3567
abbrev er:=B 3070
abbrev es:=B 3055
abbrev et:=B 4015
abbrev eu:=B 3966
abbrev ev:=B 3959
abbrev ew:=B 2015
abbrev ex:=B 4023
abbrev ey:=B 3581
abbrev ez:=B 3063
abbrev fa:=B 3039
abbrev fb:=B 2031
abbrev fc:=B 4027
abbrev fd:=B 3837
abbrev fe:=B 3575
abbrev ff:=B 4030
abbrev fg:=B 3823
abbrev fh:=34905131040
abbrev fj:=16515072
abbrev fk:=8726282760
abbrev fl:=4363141380
abbrev fm:=0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
abbrev fo:=17452565520
abbrev fp:=2181570690
abbrev fq:=0x3fffffffffffffffffffffffffffffffffffff
abbrev fr:=1056964608
abbrev fs:=67645734912
abbrev ft:=0x7fffffffffffffff
abbrev fu:=1090785345
abbrev fv:=0xfffffffffffffffffffffffff
abbrev fw:=0x820820820820820820820820820820820820820820820820820820820820820820820
abbrev fx:=258048
abbrev fy:=0xffffffffffffffffffffffff
abbrev fz:=67628437438
abbrev ga:=48330365760
abbrev gb:=0x7ffffffffffffffffffffffff
abbrev gc:=0xffffffffffffffff
abbrev gf:=42540625920
abbrev gg:=0xffffffffffffffffffffffffffffffffffff
abbrev gh:=0x820820820
abbrev gi:=64440487740
abbrev gj:=732871403
abbrev gk:=732871360
abbrev gl:=528349151
abbrev gm:=16244605
abbrev gn:=59070447095
abbrev gp:=0x7ffffffff
abbrev gq:=0xfffffffffffffff
abbrev gr:=58902183990
abbrev gu:=0x20820820820
abbrev gv:=56908537205
abbrev gw:=0x820820820820
abbrev gx:=47256177408
abbrev gy:=184550091
abbrev gz:=0x20820820820820
abbrev ia:=0xfffffffff
abbrev ib:=0x7ffffffffffffffffffffff
abbrev ic:=0x20820820
abbrev ie:=64440241980
abbrev ig:=41886157287
abbrev ii:=30072112896
abbrev ij:=25088061463
abbrev ik:=66588250046
abbrev il:=460175040
abbrev im:=117440519
abbrev io:=38664145152
abbrev ip:=0x820820820820820
abbrev iq:=988524218
abbrev ir:=184594432
abbrev it:=5370019845
abbrev iu:=1005567739
abbrev iv:=0xfffffffffffffffffffffffffffffffffffffff
abbrev iw:=0x20820
abbrev ix:=869216307
abbrev iy:=41439725952
abbrev iz:=16357786575
abbrev ja:=0x20820820820820820
abbrev jb:=119275527
abbrev jc:=57996438966
abbrev jd:=5013543441
abbrev je:=15179385
abbrev jf:=0x20820820820820820820
abbrev jg:=57996217782
abbrev jh:=38654855424
abbrev ji:=855850227
abbrev jj:=323825664
abbrev jk:=62615193006
abbrev jl:=50343939
abbrev jm:=23997186048
abbrev jn:=238551936
abbrev jo:=10918505
abbrev jp:=0x820820
abbrev jq:=3408717
abbrev jr:=203889
abbrev js:=318844947
abbrev jt:=63705933294
abbrev ju:=30064885788
abbrev jv:=16357847040
abbrev jw:=0x820820820820820820820820820820820820820
abbrev jx:=0x3ffffffffffffffffffffffffffffffffffffff
abbrev jy:=14683704
abbrev jz:=10652160
abbrev kc:=838864050
abbrev kd:=5013244432
abbrev ke:=0x7fffffffffffff
abbrev kf:=3461952
abbrev kg:=49404185472
abbrev kh:=47256354816
abbrev kk:=15267323904
abbrev kl:=436209306
abbrev km:=0xfffffffffffffffffffff
abbrev kn:=0xfffff
abbrev ko:=4304706048
abbrev kp:=170560
abbrev kq:=65446871100
abbrev kr:=51254590400
abbrev ks:=50478382016
abbrev kt:=32715573150
abbrev ku:=0x820820820820820820820820820820820
abbrev kv:=939753528
abbrev kx:=851968050
abbrev ky:=749731840
abbrev kz:=587204835
abbrev la:=562434048
abbrev lc:=238608384
abbrev ld:=0xffffffffffffff
abbrev lf:=7722845
abbrev lg:=713333249
abbrev lh:=60131853612
abbrev li:=50175937408
abbrev lj:=11983725
abbrev lk:=11983680
abbrev ll:=0x820820820820820820
abbrev lm:=0xffffffff
abbrev ln:=0x20820820820820820820820820820
abbrev lp:=3994560
abbrev lq:=3461120
abbrev lr:=988286650
abbrev lu:=681738240
abbrev lv:=596520960
abbrev lw:=443025024
abbrev lx:=187478016
abbrev ly:=184594443
abbrev lz:=119304192
abbrev ma:=54761580006
abbrev mb:=54525955200
abbrev md:=44025659712
abbrev me:=41886316992
abbrev mf:=23997186070
abbrev mg:=22554169365
abbrev mh:=22548664341
abbrev mi:=14176800768
abbrev mj:=7635496960
abbrev ml:=7518027783
abbrev mm:=4308634128
abbrev mo:=19538154
abbrev mq:=15978300
abbrev mr:=13933073
abbrev ms:=11451072
abbrev mt:=0x20820820820820820820820820
abbrev mu:=869219571
abbrev mv:=801045440
abbrev mw:=732868608
abbrev mx:=587348160
abbrev my:=374865942
abbrev mz:=355034574
abbrev nd:=204473088
abbrev nf:=173314577
abbrev ng:=102236544
abbrev nh:=7454748
abbrev ni:=58888031670
abbrev nj:=55834578228
abbrev nl:=48318569280
abbrev nm:=4308867089
abbrev nn:=40359055360
abbrev np:=37665529856
abbrev nq:=30072112924
abbrev nr:=25082032151
abbrev nt:=13962104832
abbrev nv:=13962052416
abbrev nx:=10750569
abbrev ny:=0x820820820820820820820820
abbrev nz:=0x5002033855463cb5cc
abbrev oa:=8652897
abbrev ob:=732695275
abbrev oc:=460173312
abbrev od:=255651840
abbrev oe:=184549387
abbrev og:=0x9a69a59658a8a28a28a28a28a28a228a38e38e49239659659259659659a69a69a69a8
abbrev oh:=0x20820820820820820820820
abbrev oi:=0x41000000000041041001001001041001040000000000000041041001041041041000
abbrev oj:=0x40001040041040040040040041000040000000000041000001001040000000000000
abbrev ol:=0x40001040041000040040041041000000001040000000000000001040040040000001
abbrev oo:=0x40000001000041000001040000000041000001040041001001000041000000000041
abbrev oq:=0x1041001000001001001000041040000000000001001000040040000000000000000
abbrev os:=0x1040000000000000040001000040000041000041000040000000000000041000041
abbrev ot:=0x1000000001040041001001001040001000000000000000041041001041041041000
abbrev ou:=10918464
abbrev ov:=7341852
abbrev ow:=2311532
abbrev ox:=0x41041000041001000001040000000000041000041001000040000041000041000
abbrev oy:=0x40000000001040040040040001000000000000000041000000000000000041040
abbrev oz:=0x3ffff
abbrev pa:=7518028231
abbrev pb:=4875096064
abbrev pc:=104025
abbrev pd:=822284337
abbrev pe:=732695232
abbrev pf:=721599168
abbrev pg:=51254590447
abbrev ph:=494260253
abbrev pk:=47244643072
abbrev pl:=44023585344
abbrev pm:=42540466215
abbrev pn:=21480079380
abbrev po:=11995754507
abbrev pp:=0x820820820820820820820
abbrev pt:=0x40001040001040001000040000041041040040040000000000041041000041
abbrev pu:=0x1001001040041040040000000000001040000000000000041000000040041
abbrev pv:=8788032
abbrev pw:=7720989
abbrev px:=11184810
abbrev py:=805503024
abbrev ra:=7635468295
abbrev rb:=715825152
abbrev rc:=713333248
abbrev rd:=664537575
abbrev re:=596377635
abbrev rf:=5370040320
abbrev rg:=453097179
abbrev rh:=453095451
abbrev ri:=4308600848
abbrev rj:=233016
abbrev rk:=199728
abbrev rl:=3461133
abbrev rm:=1835463
abbrev rn:=64424759100
abbrev ro:=60144225848
abbrev rp:=55848209716
abbrev rq:=51266911168
abbrev rr:=47256357632
abbrev rt:=42530404800
abbrev ru:=41449684992
abbrev rv:=24702185472
abbrev rx:=14913080
abbrev ry:=14913024
abbrev rz:=14683648
abbrev sc:=13581555
abbrev sd:=12888048384
abbrev se:=12586032
abbrev sf:=237177
abbrev sg:=0x1001040001040000000000000000041000000000001001001001
abbrev sh:=990101243
abbrev si:=973319866
abbrev sj:=956534841
abbrev sk:=817889328
abbrev sl:=784001920
abbrev sn:=698781696
abbrev so:=698613801
abbrev sp:=688033792
abbrev sq:=596377600
abbrev sr:=511303710
abbrev ss:=452986587
abbrev su:=443129856
abbrev sv:=318767123
abbrev sw:=255652800
abbrev sx:=151031817
abbrev sy:=119275975
abbrev s2:=5452615680
abbrev s3:=19538112
abbrev s4:=112347
abbrev s5:=11184768
abbrev s6:=0x8618a18e28a59e79e79e79e79a79e78a39a69a69a49e49a2
abbrev s7:=0x820820820820820820820820820820820820820820820820
abbrev s8:=0x300341382445
abbrev s9:=6657600
abbrev ta:=6656025
abbrev tb:=64440487680
abbrev tc:=63265312442
abbrev td:=62279648686
abbrev te:=60144455168
abbrev tf:=57797726261
abbrev tg:=56706990132
abbrev th:=54023159846
abbrev ti:=48330181485
abbrev tj:=42530245095
abbrev tk:=40349356032
abbrev tm:=39728601408
abbrev tn:=30541874944
abbrev tp:=16106128335
abbrev tq:=15267267456
abbrev tr:=13962105664
abbrev ts:=0x80c84d88e8d151255359421825929a2dd09e0df120163
abbrev tu:=0x6c00c124454564c0cd1d04d17525532d671825929c2dd
abbrev tv:=0x5804017054c634740a64b50c38d0906915583d90dc6dd
abbrev tw:=170601
abbrev tx:=102425
abbrev ty:=971477049
abbrev tz:=954204216
abbrev ua:=783813504
abbrev ub:=721599211
abbrev uc:=688033833
abbrev ud:=647495680
abbrev ue:=436314138
abbrev uf:=426086400
abbrev ug:=37449
abbrev uh:=187433675
abbrev ui:=187433664
abbrev uj:=14909496
abbrev uk:=11717376
abbrev ul:=11537152
abbrev um:=10750528
abbrev uo:=9663677001
abbrev uq:=4879024144
abbrev ur:=4308601360
abbrev ut:=4304668673
abbrev uu:=0x8618e28a29259a59659659659659659659268a2
abbrev uv:=0x8618628a39a59269e79e79e79e68a79e78e3966
abbrev uw:=0x58028140550c20d0903911935175582590dc3dd
abbrev ux:=65514495869
abbrev uy:=56908537152
abbrev uz:=52613563748
abbrev va:=51118272
abbrev vb:=50176122880
abbrev vc:=49085337600
abbrev vd:=49085153325
abbrev ve:=47244823296
abbrev vf:=46182349504
abbrev vg:=44034333248
abbrev vh:=44034330665
abbrev vi:=40812153216
abbrev vj:=39738149221
abbrev vk:=31138631709
abbrev vl:=24702185495
abbrev vm:=212211
abbrev vn:=20754030598
abbrev vo:=16357847055
abbrev vp:=13962052429
abbrev vq:=13958697792
abbrev vr:=0x6066c970a74b
abbrev vs:=0x5802834055463cb5cc
abbrev vt:=0x300341382
abbrev vu:=0x10028659289e
abbrev vv:=988524160
abbrev vw:=9701733
abbrev vx:=8690176
abbrev vy:=852172850
abbrev vz:=800852975
abbrev wc:=717261328
abbrev wd:=698781737
abbrev we:=698613760
abbrev wf:=664697280
abbrev wg:=620908544
abbrev wh:=477102108
abbrev wi:=391999511
abbrev wj:=287909056
abbrev wk:=271262890
abbrev wl:=238551040
abbrev wm:=187478720
abbrev wn:=172265984
abbrev wo:=0x218a39679e79e79e79e38a79a59658628a7
abbrev wp:=0x20820820820820820820820820820820820
abbrev wq:=0x8e18618628a39269a69a69a69a68e4961
abbrev wr:=0x8a18a28a59659e79e69e59659e69a78a2
abbrev wt:=0x2401c21832c43cc34e4506d2654615756
abbrev wu:=7633633735
abbrev wv:=4334030865
abbrev ww:=4294973457
abbrev wx:=1005567680
abbrev wy:=0x4535165d
abbrev wz:=0x269659659659659659659659628a38e3
abbrev xd:=0x20820820820820820820820820820820
abbrev xe:=6657625
abbrev xf:=3195648
abbrev xg:=15179328
abbrev xh:=13315250
abbrev xi:=13048945
abbrev xj:=0x249249e28a49249249249659628a2
abbrev xk:=0x218e49a69259249249248a38618a4
abbrev xl:=988520506
abbrev xm:=988286592
abbrev xn:=954433592
abbrev xo:=805309488
abbrev xp:=717527569
abbrev xq:=715827840
abbrev xr:=443025050
abbrev xt:=391906775
abbrev xu:=369098774
abbrev xv:=323747840
abbrev xw:=306782208
abbrev xx:=288040170
abbrev xy:=255652815
abbrev xz:=67628437376
abbrev ya:=65514495808
abbrev yc:=65447116860
abbrev yd:=64356335296
abbrev ye:=61203521088
abbrev yf:=61083749888
abbrev yg:=55616683251
abbrev yh:=53687838118
abbrev yi:=51266718703
abbrev yj:=48330362880
abbrev yk:=48318569325
abbrev yl:=47244820480
abbrev ym:=46892497600
abbrev yn:=46254940608
abbrev yo:=46173675968
abbrev yp:=44034165312
abbrev yq:=42960322560
abbrev yr:=39738300736
abbrev yu:=38177341475
abbrev yv:=37581488614
abbrev yw:=35433617472
abbrev yx:=35433482337
abbrev yy:=30541873152
abbrev yz:=25088061440
abbrev zd:=23991509014
abbrev ze:=23628088704
abbrev zf:=23628087318
abbrev zg:=19634061312
abbrev zh:=16361779200
abbrev zi:=15267266560
abbrev zj:=15032442880
abbrev zk:=13086229248
abbrev zl:=12888096768
abbrev zm:=11895070720
abbrev zn:=0x9628e28e5
abbrev zo:=0x8a2924924
abbrev zp:=0x6066c974b
abbrev zq:=0x269a49e49249659659659618a2
abbrev zr:=0x24924963865924964924924861
abbrev zt:=9177315
abbrev zu:=7341824
abbrev zv:=6656000
abbrev zw:=6555225
abbrev zx:=6389784
abbrev zy:=6293016
abbrev zz:=5592405
abbrev L0:=2396736
abbrev L5:=7633633287
abbrev L7:=7518056448
abbrev L8:=4999649792
abbrev St:=4462776320
abbrev aa0:=4296278017
abbrev aa1:=3271569408
abbrev aa2:=3271557123
abbrev aa3:=13372659
abbrev aa4:=13110450
abbrev aa5:=120669
abbrev aa6:=10915840
abbrev aa7:=0x8638a49249249258e39648a2
abbrev aa8:=0x8619248a28a49249249a69e4
abbrev aa9:=0x8120738d
abbrev ab0:=0x6066886c974b
abbrev ab1:=0x100286592718
abbrev ab2:=0x259649259659659628a38e3
abbrev ab3:=0x229659259659218a58e48e0
abbrev ab4:=99864
abbrev ab5:=920125494
abbrev ab6:=869219520
abbrev ab7:=851971200
abbrev ab8:=838860850
abbrev ab9:=822083633
abbrev ac0:=801042432
abbrev ac1:=766955520
abbrev ac2:=749734700
abbrev ac3:=714381824
abbrev ac4:=714115584
abbrev ac5:=664694784
abbrev ac6:=583276561
abbrev ac7:=583274513
abbrev ac8:=580126721
abbrev ac9:=570431505
abbrev ad0:=562298913
abbrev ad1:=553650273
abbrev ad2:=528347167
abbrev ad3:=511305630
abbrev ad4:=511182750
abbrev ad5:=460175067
abbrev ad6:=460173339
abbrev ad7:=460064475
abbrev ad8:=460064448
abbrev ad9:=426086425
abbrev ae0:=392000983
abbrev ae1:=302063634
abbrev ae2:=285943010
abbrev ae3:=285941794
abbrev ae4:=255591375
abbrev ae5:=255590415
abbrev ae6:=251719695
abbrev ae7:=221564928
abbrev ae8:=221512525
abbrev ae9:=221511693
abbrev af0:=187478731
abbrev af1:=153391104
abbrev af2:=0x9e79e58e49249e28a5924
abbrev af3:=0x8a59628a59e79659678a7
abbrev af4:=187245
abbrev af5:=0x249249259659618628a3
abbrev af6:=0x238a28a69259659669a4
abbrev af7:=0x218e28e49658e29248e2
abbrev af8:=0x218618629249269a69a3
lemma g9:Y.all (fun x=>(Nat.land x c4==x)&&(x != 0)&&(x != c4))=true:=by decide +kernel
lemma h9:Y.Nodup:=by decide +kernel
abbrev Xs:List (ℕ×ℕ):=[]
abbrev Xt:=[(nh,6)]
abbrev Xu:List (ℕ×ℕ):=[]
abbrev Xv:=[(ug,4)]
abbrev Wm:List (ℕ×ℕ):=[]
abbrev Wn:=[(pf,7),(pl,5),(mx,6),(11995754496,5),(11995710144,4),(45097331328,4)]
abbrev Wo:List (ℕ×ℕ):=[]
abbrev Wp:List (ℕ×ℕ):=[]
abbrev Wq:=[(rk,5),(ab4,5)]
abbrev Wr:List (ℕ×ℕ):=[]
abbrev Ws:=[(zi,4),(6543138816,5),(s2,5),(kk,7),(mi,7)]
abbrev Wt:=[(25769902104,5),(114716,5)]
abbrev Wu:=[(nj,8),(23991418902,8),(tg,8),(kc,7),(iy,7)]
abbrev Wv:=[(39728449893,8)]
abbrev Ww:=[(yq,5),(yl,5)]
abbrev Wx:=[(jr,8)]
abbrev Wy:=[(nj,8)]
abbrev Wz:=[(uo,5),(5368709445,5)]
abbrev Xa:=[(uy,7),(137313,5),(yx,5),(rk,5),(51539610672,5),(yw,5),(jr,7)]
abbrev Xb:=[(kc,7),(kl,7),(rj,7),(xo,5),(kv,7),(ue,7)]
abbrev Xc:=[(vl,8),(sv,5),(js,7),(ra,9),(mf,9),(nr,10),(wi,10),(aa2,5),(ae1,5)]
abbrev Xd:=[(xv,5),(jb,7),(my,7),(ra,9),(mf,9),(nr,10),(jj,8)]
abbrev Ip:=[(L7,5),(23628177408,4),(20406153216,4)]
abbrev Iq:=[(rv,7),(lz,7),(jj,7),(jm,7),(mj,9),(mf,9),(zd,7),(nr,10),(wi,10),(aa1,5)]
abbrev Ir:=[(jb,7),(jl,4),(xv,5),(sv,5),(jm,7),(my,7),(jj,7),(js,7),(lz,7),(ra,9),(mj,9),(mf,9),(zd,7),(rv,7),(nr,10),(wi,10)]
abbrev Is:=[(kr,12)]
abbrev It:List (ℕ×ℕ):=[]
abbrev Iu:=[(ou,6)]
abbrev Iv:List (ℕ×ℕ):=[]
abbrev Iw:List (ℕ×ℕ):=[]
abbrev Ix:List (ℕ×ℕ):=[]
abbrev Iy:List (ℕ×ℕ):=[]
abbrev Iz:=[(ms,7),(lv,6),(sp,5),(lu,5),(la,5),(ir,5),(50344128,5),(aa6,5),(jz,5),(pv,5),(kp,5),(mx,7)]
abbrev Ja:=[(lq,4)]
abbrev Jb:=[(pk,4)]
abbrev Jc:=[(jr,6),(pc,6),(rj,6),(tw,6)]
abbrev Jd:=[(pc,7)]
abbrev Je:=[(rb,6),(we,5),(af1,5),(sq,5),(la,5),(ir,5),(sp,5),(lx,7),(lv,7)]
abbrev Jf:=[(ud,5),(va,5),(re,6),(vw,6),(102236166,5),(630456357,6)]
abbrev Jg:=[(kk,7),(47994552320,8),(zj,5),(wl,5),(3727360,5),(ru,7),(lc,7),(47994372096,7)]
abbrev Jh:=[(rf,5),(pn,5),(mh,7)]
abbrev Ji:=[(ky,5),(ud,5),(nd,5),(ng,5),(jz,5),(xf,5),(749912064,7),(lc,7),(12249984,8),(ua,8)]
abbrev Jj:=[(ac1,9),(lc,7),(ud,5),(sq,5),(lx,6),(lz,6)]
abbrev Jk:=[(vw,6),(zt,5)]
abbrev Jl:=[(lk,9),(12249984,8),(lp,8),(ms,7),(10385856,7)]
abbrev Jm:=[(gk,10),(9853248,6),(kf,7),(od,8),(lq,5),(ul,5),(ud,5),(sq,5),(we,5),(nd,5),(ng,5),(va,5),(ky,5),(jn,7),(lp,8),(ac1,9),(wf,9),(sw,10),(sl,10),(ac0,10),(12516288,10),(pe,8)]
abbrev Jn:=[(wx,12)]
abbrev Jo:List (ℕ×ℕ):=[]
abbrev Jp:=[(ou,8)]
abbrev Jq:=[(mw,9)]
abbrev Jr:=[(zx,4)]
abbrev Js:=[(rl,6),(ta,5)]
abbrev Jt:=[(ui,6),(lx,6),(um,5),(L0,5),(lu,5),(jz,5),(pf,8)]
abbrev Ju:=[(jr,6)]
abbrev Jv:=[(gy,7),(419430425,4),(sv,4),(1625,4),(kl,7)]
abbrev Jw:=[(vm,7),(kz,7),(rk,5),(jl,4),(js,6),(jr,6),(sv,4),(py,5),(xo,5),(ad1,5),(ae1,5),(301991058,5),(50331843,5),(kc,7),(pd,6),(855641331,8)]
abbrev Jx:=[(sf,8),(aa6,5),(jz,5),(pv,5),(kp,5),(rj,6),(jr,6),(zv,5),(uj,7),(zx,5)]
abbrev Jy:=[(su,7),(zv,5),(jj,6),(6922240,5)]
abbrev Jz:=[(rx,9)]
abbrev Ka:=[(lu,5),(jz,5),(xm,8)]
abbrev Kb:=[(xn,8),(kv,6),(kc,6),(lu,5),(vv,9),(kx,7)]
abbrev Kc:=[(3250,5),(jz,5),(se,5),(vv,9),(jy,7),(rz,5)]
abbrev Kd:=[(it,5)]
abbrev Ke:=[(kf,6),(1864128,4),(2929344,5)]
abbrev Kf:=[(xn,8),(839068850,7),(kv,6),(rj,6),(rx,8),(px,7),(lu,5),(sk,5),(ab7,6),(xh,7),(xm,8),(vy,7),(vv,9)]
abbrev Kg:=[(jr,7),(gk,10),(kz,6),(3185,5),(oa,5),(203840,5),(pe,8),(ji,10),(je,10),(iq,11),(jy,7)]
abbrev Kh:=[(ug,5),(tw,6),(oa,5)]
abbrev Ki:=[(ad0,5),(px,7),(jo,8),(kz,7),(wd,8),(ad1,5)]
abbrev Kj:=dh
abbrev Kk:=[(sx,5),(px,7),(jo,8),(gy,7),(wd,8),(150995529,5)]
abbrev Kl:=dh
abbrev Km:=[(174762,4)]
abbrev Kn:=[(ly,6),(px,5),(re,6),(11274987,7),(178923,7),(kz,7),(gy,7)]
abbrev Ko:List (ℕ×ℕ):=[]
abbrev Kp:=[(s5,6)]
abbrev Kq:=dl
abbrev Kr:=dl
abbrev Ks:=[(s5,5)]
abbrev Kt:=[(ms,7),(lv,6),(mx,6),(lx,6),(ui,6),(xq,6),(s5,5),(mw,8)]
abbrev Ku:=dh
abbrev Kv:=dh
abbrev Kw:=dh
abbrev Kx:=dh
abbrev Ky:=[(um,5),(pv,5),(oa,5),(L0,5),(kp,5),(ug,5),(nx,7),(tw,7)]
abbrev Kz:=dm
abbrev La:=[(oa,5),(sx,5),(kz,7),(gy,7),(wd,8),(jo,8)]
abbrev Lb:=dm
abbrev Lc:=[(87381,4)]
abbrev Ld:=[(pc,6),(pw,7),(nh,6),(ov,6),(s9,6),(kf,6),(jq,6),(zz,5),(1625,4),(aa5,7)]
abbrev Le:=[(lv,6),(mx,6),(lx,6),(ui,6),(xq,6),(ou,6),(sn,6),(pe,7),(ms,7)]
abbrev Lf:=[(ob,9),(ub,9),(sn,6),(lv,6),(mx,6),(ou,6),(nx,6),(9320640,5),(lx,6),(ui,6),(s5,5),(gk,9),(178923,7),(2929344,5),(tw,6),(uc,6),(so,6)]
abbrev Lg:=[(sr,10)]
abbrev Lh:=[(ji,10),(xi,8),(ab6,9),(ix,9),(la,5),(oa,5),(sk,5),(ab7,6)]
abbrev Li:=[(so,6),(gj,11),(ab9,5),(3185,5),(je,10),(ty,10),(sh,11),(mu,11),(iq,11),(kc,7),(kz,7)]
abbrev Lj:=[(s9,6),(pc,6),(zy,4),(2359881,4),(ta,5)]
abbrev Lk:=[(kc,6),(jr,7),(ix,9),(ub,9),(ad0,5),(145600,5),(2275,5),(gk,10),(kz,6),(ab9,5),(822284288,5),(la,5),(3185,5),(oa,5),(203840,5),(3250,5),(596379840,6),(pe,8),(698616425,7),(kv,6),(ab6,9),(je,10),(ty,10),(sh,11),(mu,11),(iq,11)]
abbrev Ll:=[(tm,8)]
abbrev Lm:=[(nl,9)]
abbrev Ln:=[(nv,7),(kf,6),(9666036288,5),(um,5),(pv,5),(kp,5),(io,5),(jh,5),(yw,5),(ul,5),(gx,7)]
abbrev Lo:=[(lk,9)]
abbrev Lp:=[(rr,8),(ve,6),(pv,5),(io,5),(jz,5),(153920,5),(kp,5),(vg,7)]
abbrev Lq:=[(vg,7),(kh,7),(nv,7),(lk,9)]
abbrev Lr:=[(14176747520,5),(zj,5),(7633633280,5),(7516221440,5),(kk,7),(mi,7)]
abbrev Ls:=[(rf,5),(io,5),(gx,7),(nt,7),(lk,8),(nl,9)]
abbrev Lt:=[(lk,9)]
abbrev Lu:=[(kf,6),(tr,8),(vg,7),(uk,6),(ou,6),(pl,5),(yp,5),(44034330624,5),(vq,6),(nv,6),(kh,6),(rr,8)]
abbrev Lv:=[(ru,6),(41439723520,4),(587202595,4),(7635468288,6),(re,6),(jb,6),(41449685030,7),(yu,7),(ml,5)]
abbrev Lw:=[(nh,6),(rx,8),(ov,6),(xf,4),(uk,6),(11717420,7)]
abbrev Lx:=[(xl,9),(lr,9)]
abbrev Ly:=[(oa,5),(it,5),(41875933671,7)]
abbrev Lz:=[(jb,6),(kz,7)]
abbrev Ma:=[(lc,6),(uk,6),(lu,5),(647653760,7)]
abbrev Mb:=[(mx,7),(od,8),(lq,5),(uk,6),(gk,10),(wf,9),(sl,9)]
abbrev Mc:=[(od,8),(zl,5),(s2,5),(rf,5),(ir,5),(lq,5),(kk,6),(mi,6),(aa1,5),(nt,7),(16110120960,8)]
abbrev Md:=dl
abbrev Me:=[(vf,10)]
abbrev Mf:=[(ga,10)]
abbrev Mg:=[(22548578325,4),(22548664320,5),(13958643725,5)]
abbrev Mh:=[(sp,5),(ir,5),(kp,5),(kk,6),(vq,6),(pf,8),(yl,5),(jv,8)]
abbrev Mi:=[(rt,10)]
abbrev Mj:=[(vc,10),(kk,6),(rr,8),(aa6,5),(od,8),(uk,6),(lz,6),(lx,6),(ae7,6),(lc,6),(gf,9),(gk,10),(sp,5),(lu,5),(la,5),(47983017984,6),(kp,5),(pv,5),(yq,5),(35987263488,5),(zl,5),(s2,5),(rf,5),(553785408,5),(46182346752,7),(rt,10),(50176125824,10),(me,9),(mv,11),(zh,10),(ks,11),(kr,11)]
abbrev Mk:=[(3640,5),(rz,5)]
abbrev Ml:=[(lw,7),(ni,10),(kt,10),(ii,7),(jy,8)]
abbrev Mm:=[(la,5),(117469184,5),(wg,5),(587345920,5),(lv,7)]
abbrev Mn:=[(ab5,9)]
abbrev Mo:=[(io,5),(pn,5),(13634868,6)]
abbrev Mp:=[(56720621620,9)]
abbrev Mq:=[(tg,8)]
abbrev Mr:=[(xu,5),(872415284,5),(ab8,5),(sk,5),(kx,7),(jm,7)]
abbrev Ms:=[(pn,5),(xu,5),(ab8,5),(sk,5),(kx,7),(jm,6),(my,6)]
abbrev Mt:=[(kx,7),(pd,7),(lv,7),(re,7),(js,7),(jj,7)]
abbrev Mu:=[(jr,7)]
abbrev Mv:=[(kl,7),(ro,8),(61083746360,8),(54539059250,8),(lr,10),(63265312384,9)]
abbrev Mw:=[(ie,10),(3380,5),(tz,7),(jy,7),(kq,10),(kt,10),(ad4,10),(tc,11),(ab5,9)]
abbrev Mx:=[(jb,6),(ob,9),(jq,6),(3408704,4),(jn,6),(ae9,6)]
abbrev My:=[(ie,10),(gr,10),(xu,5),(jm,6),(ii,6),(se,5),(kx,7),(kc,7),(lw,7),(851968000,5),(wh,6),(1820,5),(rz,5),(954204160,5),(kl,7),(tz,7),(jy,7),(kq,10),(kt,10),(ad4,10),(tc,11),(xz,10)]
abbrev Mz:=[(jq,7),(jn,6),(ui,6),(gy,6),(jb,7)]
abbrev Na:=[(sf,9),(ji,10),(mx,7),(rh,9),(sj,9),(si,10)]
abbrev Nb:=[(jj,8),(re,7),(kx,7),(xw,5),(xv,5),(js,8)]
abbrev Nc:=[(jo,9),(pc,6),(s9,6),(zy,5),(rz,5),(jr,7),(jy,7)]
abbrev Nd:=[(jo,9),(jq,7),(ul,5),(3146508,5),(kf,6),(af4,8)]
abbrev Nf:=[(sf,8),(tx,5),(1820,5),(zu,5),(lq,5),(s9,7),(ov,7),(nh,7),(xg,9),(mq,10),(je,10),(lf,10),(lj,10)]
abbrev Ng:=[(yy,6),(ii,6),(nd,4),(408946176,4),(zk,4)]
abbrev Nh:=[(lw,6),(ue,6),(lc,6),(7456540,7)]
abbrev Ni:=[(jb,6)]
abbrev Nj:=[(jq,6)]
abbrev Nk:=[(jr,6)]
abbrev Nl:=[(391905303,6),(374867350,6)]
abbrev Nm:=[(my,6),(jj,6),(js,6),(lz,6),(sy,6),(xt,7),(5768598,4),(rm,4),(87381,4),(79059,4)]
abbrev Nn:=[(il,9),(rg,9),(sw,9),(jn,6),(s9,6),(kf,6),(ad8,7),(ss,7),(xr,7),(uh,7),(lp,7),(aa5,7),(s4,7),(ad3,9),(ae0,9),(1625,4),(xt,7),(ov,7),(jq,7)]
abbrev No:=[(wi,10)]
abbrev Np:=[(sr,10)]
abbrev Nq:=[(nt,8)]
abbrev Nr:=[(wm,9)]
abbrev Ns:=[(ir,5),(lx,7),(uf,7),(lw,6),(su,6)]
abbrev Nt:=[(jj,7),(lw,7),(su,7),(uf,6)]
abbrev Nu:=[(jj,8)]
abbrev Nv:=[(jj,7),(lx,7),(af1,5),(xw,5),(ir,5),(lw,6),(va,5)]
abbrev Nw:=[(rg,10),(sr,10)]
abbrev Nx:=[(kf,6),(jq,6)]
abbrev Ny:=[(wm,7),(uh,7)]
abbrev Nz:=[(443129882,7),(ad9,7)]
abbrev Oa:=[(1625,4)]
abbrev Ob:=[(ad8,7),(ss,7),(xr,7),(uh,7),(425984025,4),(323747859,4),(zw,4)]
abbrev Oc:=[(7190208,7),(xe,7),(s4,7)]
abbrev Od:=[(il,9),(rg,9),(xr,7),(ad9,7),(af0,8),(ad6,8),(ad7,8),(7190235,8),(306708498,4),(153354249,4),(51118083,4)]
abbrev Oe:=[(sw,9),(255651855,9)]
abbrev Of:=[(jb,6)]
abbrev Og:=[(rh,8),(ph,9),(lf,9),(ad5,10),(xy,10),(wh,6),(my,6),(js,6),(jq,6),(sy,7),(pc,7),(kl,7),(gy,7)]
abbrev Oh:=[(ph,9),(lf,9),(xy,10),(my,6),(ae7,6),(ae9,6),(lz,6),(nh,6),(ov,6),(kf,6),(255591360,7),(ae6,7),(aa5,7),(xf,4),(lc,7),(zz,5),(357912597,5)]
abbrev Oi:=[(sw,10)]
abbrev Oj:=[(tx,5)]
abbrev Ok:=[(lq,5)]
abbrev Ol:=[(oc,8),(rh,8),(od,8),(ph,9),(lf,9),(ue,6),(uf,6),(419532825,6),(js,6),(lc,6),(lz,6),(7190208,7),(nh,7),(ta,6),(rl,6)]
abbrev Om:=[(lf,10)]
abbrev On:=[(od,8),(ph,9),(lf,9),(gy,7),(ly,7)]
abbrev Oo:=[(oc,8),(rh,8),(od,8),(ph,9),(lf,9),(wh,6),(su,6),(kl,6),(my,6),(js,6),(lc,6),(jn,6),(gy,6),(lz,6),(jb,6),(nh,6),(ov,6),(kf,6),(jq,6),(pc,6),(54093,5)]
abbrev Op:=[(ie,10),(tb,10)]
abbrev Oq:=[(30072225820,9),(nq,9)]
abbrev Os:=[(mq,10),(ie,10)]
abbrev Ot:=[(rn,10)]
abbrev Ou:=dk
abbrev Ov:=dk
abbrev Ow:=dk
abbrev Ox:=[(mj,9)]
abbrev Oy:=[(39738149184,6),(39738146853,6),(vw,6)]
abbrev Oz:=[(nn,8),(sq,5),(ud,5),(630607872,6),(39738298368,6),(40358903808,6),(mj,8)]
abbrev Pa:=dg
abbrev Pb:=[(jj,7),(xw,5),(mj,9),(zg,5),(jm,7),(25082032128,7)]
abbrev Pc:=[(64440483900,10)]
abbrev Pd:=[(tk,8)]
abbrev Pe:=[(vp,9),(um,5),(nx,7),(2665,4),(pk,4),(gx,7),(ul,5),(yx,5),(38654708004,5)]
abbrev Pf:=[(tk,8)]
abbrev Pg:=[(la,5),(39268122624,5),(wg,5),(40349204480,5),(41449840640,7),(38177484800,7)]
abbrev Ph:=dg
abbrev Pi:=[(rn,10)]
abbrev Pj:=dg
abbrev Pk:=[(ii,6),(rr,8),(ie,9),(tb,9),(te,7),(rx,8),(ve,6),(kh,6),(uk,6),(gx,6),(30072225792,6),(rj,6),(30072111132,5),(nh,6),(47256174636,4),(60144222264,4),(uj,6),(ro,7),(mq,9)]
abbrev Pl:=[(ie,10),(gl,12),(yc,11),(nl,9),(jv,9),(pm,10),(kt,10),(rt,10)]
abbrev Pm:=[(jj,6),(pd,6),(js,6),(vy,8)]
abbrev Pn:=[(ji,10)]
abbrev Po:=[(gl,12),(ub,10),(li,10),(lr,10),(vf,10),(922975735,11),(ig,9),(nq,9)]
abbrev Pp:=[(13958644557,8),(tw,8),(tm,8)]
abbrev Pq:=[(kf,6),(ry,6),(7454720,4),(zu,4)]
abbrev Pr:=[(rz,5),(s9,6),(ga,10),(16244544,8),(ii,7),(64424759040,7),(ye,7),(uy,7)]
abbrev Ps:=[(3146508,5),(je,10),(lj,10),(gi,11),(jy,7),(nx,7),(tw,7),(vq,6),(kp,5),(gv,10),(vp,9),(oa,5),(pv,5),(rz,5),(uo,5),(12884902668,5),(rk,5),(25769805336,5),(25776096768,5),(ov,7),(nq,9),(ti,10),(ya,11)]
abbrev Pt:=[(mw,9),(jo,9),(gl,12),(vc,10),(ji,10),(iz,10),(tj,10)]
abbrev Pu:=[(12848241,5),(zt,5)]
abbrev Pv:=[(wl,4),(li,9),(zk,4),(tq,6),(lw,6),(jn,6),(436207642,4),(443023360,4),(kl,6),(lr,9),(kq,9),(ac2,6),(yf,6),(nq,9)]
abbrev Pw:=[(lr,10)]
abbrev Px:=[(mf,9)]
abbrev Py:=[(li,9),(ua,7),(iy,6),(kc,6),(gr,9),(ac2,6),(xm,8),(ie,10)]
abbrev Pz:=[(ie,10),(kt,10)]
abbrev Qa:=[(tc,11)]
abbrev Qb:=dg
abbrev Qc:=dj
abbrev Qd:=[(10915881,6)]
abbrev Qe:=[(vj,8),(ml,5),(zt,5),(41886154791,7),(41886157248,7)]
abbrev Qf:=dj
abbrev Qg:=[(vi,5),(ml,5),(zt,5)]
abbrev Qh:=[(ie,9),(kg,7),(jg,8),(32212256670,7)]
abbrev Qi:=dg
abbrev Qj:=[(ie,9),(ov,6),(aa4,5),(ii,6),(45108169344,4),(kg,7),(jg,8),(vi,5),(ze,4),(53700198450,4),(5768598,4),(zf,5),(9963942,4),(40812150822,4),(15208122,7)]
abbrev Qk:=[(jy,6),(tz,6),(kq,9),(ik,10),(kc,7),(kl,7),(xo,5)]
abbrev Ql:=dg
abbrev Qm:=[(li,9),(kq,9),(kx,7),(jm,7),(zg,5)]
abbrev Qn:=[(gy,6),(tq,6)]
abbrev Qo:=[(ie,9),(li,9),(vi,5),(ro,7),(iy,6),(tq,6),(lw,6),(jm,6),(ru,6),(jn,6),(gx,6),(kc,6),(kx,6),(jy,6),(kl,6),(yy,6),(my,6),(aa4,5),(wh,6),(47256177452,7),(lr,9),(gr,9),(kq,9),(kt,8),(xz,10),(1056444350,10)]
abbrev Qp:=[(mw,9),(yi,12),(so,7),(kx,7),(mf,9),(tf,10),(sr,10),(nr,10)]
abbrev Qq:=[(wx,12)]
abbrev Qr:=[(jo,8),(se,5),(oa,5),(rk,5),(tx,5),(ug,5),(jy,6),(jr,6),(pc,7),(rj,7)]
abbrev Qs:=[(ji,10)]
abbrev Qt:=[(je,10),(rn,10),(ob,9),(fz,12),(gl,12),(kl,7),(tj,10),(iz,10),(ty,10),(mu,11),(vd,9),(yu,7),(954207800,7),(ae8,7)]
abbrev Qu:=[(zi,4),(5368729605,4),(oe,4),(jl,4),(kk,6),(mi,6),(13958696973,6),(po,7),(ae6,7)]
abbrev Qv:=[(jg,9)]
abbrev Hh:=[(mh,7),(jc,10)]
abbrev Hi:=[(jg,9)]
abbrev Hj:=[(yr,8),(jc,10)]
abbrev Hk:=[(jr,7),(me,9)]
abbrev Hl:=[(ig,9),(jc,10)]
abbrev Hm:=[(jr,7)]
abbrev Hn:=[(5452595205,5),(aa2,5)]
abbrev Ho:=[(pn,5),(se,5),(nj,6)]
abbrev Hp:=[(55834791220,7),(23628177430,7),(xh,7),(jg,9)]
abbrev Hq:=[(jc,10)]
abbrev Hr:=[(me,9)]
abbrev Hs:=[(jr,6),(79059,4),(20401172499,4),(9320640,5),(aa4,5),(zf,5),(L7,5),(mh,6),(13315200,4),(sc,8),(jg,8),(ig,8),(rv,7)]
abbrev Ht:=[(mh,6),(mg,7),(sc,8),(me,8),(jg,8),(ig,8)]
abbrev Hu:=[(lk,9),(xg,9)]
abbrev Hv:=[(sf,8),(s4,7),(178923,7)]
abbrev Hw:=[(lq,5),(nh,7),(253821,9),(lk,8)]
abbrev Hx:=di
abbrev Hy:=[(je,10),(lj,10)]
abbrev Hz:=dm
abbrev Ia:=[(lf,10)]
abbrev Ib:=[(jq,6),(jo,8),(11717420,7)]
abbrev Ic:=[(mq,9),(jq,6),(nh,6),(kf,6),(lq,5),(jr,6),(xi,7),(af4,7),(lk,8),(lj,9),(lf,9),(aa5,7)]
abbrev Id:=di
abbrev Ie:=di
abbrev If:=[(mq,10)]
abbrev Ig:=di
abbrev Ih:=[(rx,8),(lf,9),(jq,6),(sf,8),(jr,6),(uj,6),(kf,6),(ou,6),(nx,6)]
abbrev Ii:=[(ve,6),(tr,8),(rh,8),(oc,8),(sf,8),(rx,8),(sj,8),(xn,8),(gk,9),(li,9),(lr,9),(ix,9),(ob,9),(mu,10),(vo,9),(31138633565,9),(pm,9),(vd,9),(gn,11),(ga,10),(vc,10),(yc,11),(gi,11),(gm,11),(gj,11),(yi,12),(gl,12),(jr,6),(kc,6),(jm,6),(uj,6),(tq,6),(mx,6),(ii,6),(pd,6),(lw,6),(lz,6),(so,6),(yf,6),(fz,12),(gf,9),(kq,9),(gr,9),(vl,8),(sc,8),(783813550,8)]
lemma b6:(((((((((((O (U 0x24b6dd4df520563) jn iy Y Y)&&(O (U 0x8704800969365461549b) jb jn Y Y))&&((O (U 0xc155319825921a) jq jb Y Y)&&(O (U 0x1004063883c9592) nh jq Y Y)))&&((O (U wt) pf pw Y Y)&&(O (U aa9) 54093 45771 Y Y)))&&((O (U 0x2c08c244378830984e) pl 54093 Y Y)&&(O (U 0x18861a05f020163) kz iy Y Y)))&&(((((O (U 0x300341445) mx kz Y Y)&&(O (U 0x6066c964b3517e3) 11995754496 pl Y Y))&&((O (U 0x18a24b61c6dd7a2863) 11995710144 mb Y Y)&&(O (U 0x44734a3cb3d945c25d8df8e2863) 45097331328 mb Y Y)))&&((O (U 0x88640758910b80c38d50f09179881949b01d7de39f4e1063) vl ym Y Y)&&(O (U 0x60300464904a6cf610) oe ab4 dq dp)))&&((O (U 0x64060170311b) sv oe dy dq)&&(O (U 0x40744871375411915a) py ng dp dv))))&&(((((O (U 0x29c2dd) rk py dp dp)&&(O (U 0x6030041856c960a6cb64f0501d1) gy rj dq dp))&&((O (U 0x24084154328688758921881951b) ii gy dn dq)&&(O (U 0x1482c944a014195316120461422) jr ii ds dn)))&&((O (U 0x4560670a64b351) js jr dy ds)&&(O (U 0x2408412cc8cd218819) pk jl Y Y)))&&((O (U 0x6886c964b7e3) zi pk Y Y)&&(O (U 0x8047c568a64b390351) 6543138816 rk dz dp))))&&(((((O (U 0x80478569061139c31d) s2 py dz dp)&&(O (U 0x6c970a74b) kv rj dp dp))&&((O (U 0x8438047c539035169c65d) kk kv dz dp)&&(O (U 0x8438047856cf69061139c31d) mi kv dz dp)))&&((O (U 0xc78d60e48f09881951b05e4e1) ra jv dy dz)&&(O (U 0x10059271889e) mf ra dy dy)))&&((O (U 0x460504a64b090691) im rk dq dp)&&(O (U 0x2c08c144221881939a) jh im dn dq))))&&((((((((O (U 0x14804e1d10201a3) 2275 jh ds dn)&&(O (U 0x1008814050c68473cb) 25769902104 2275 du ds))&&((O (U 0x3c03814050c608710b) 114716 2275 dt ds)&&(ea.all (fun a=>du.contains a))))&&((ea.all (fun a=>dt.contains a))&&(O (U 0x8c288380414e80f8d02e02a1222) nj ju ed ea)))&&((O (U 0x7c288380404e80f7d06607216a2) 23991418902 ju ed ea)&&(O (U 0x8c288380414e80f8d07607216a2) tg ju ed ea)))&&(((((O (U 0x1430452cf2901d175b65d) kc kv dp dp)&&(O (U 0x8007c18c32062c969875b) iy gy dx dq))&&((ed.all (fun a=>dp.contains a))&&(ed.all (fun a=>dx.contains a))))&&((O (U 0x2812022c418540738844a30b31939a19c01d89f8e27a3) gv ni fd ed)&&(O (U 0x14300420e2cf1908e17a2) 39728449893 ju ee ea)))&&((O (U 0x3c05418424585d98da) yq im du dq)&&(O (U 0x8483cb8ce) yl jh dw dn))))&&(((((ej.all (fun a=>du.contains a))&&(ej.all (fun a=>dw.contains a)))&&((O (U 0x18e2cf2910141551173202a1423) jr kh ei ej)&&(O (U 0x14320e2cf2908e1) nj ju eh ea)))&&((O (U 0x40c518a24b790851) uo rk dp dp)&&(O (U 0x78118219881921a) 5368709445 im dp dq)))&&((O (U 0x1817826037c86496a1) wu tp dq dp)&&(O (U 0x2c04418c228640788829831979a89e39f) uy wu dn dq))))&&(((((O (U 0x24054184321851981b) sd oe dn dq)&&(O (U 0x1882c9014155320461) 137313 sd dn dn))&&((O (U 0x7811858c7) yx 2275 dn ds)&&(O (U 0x28840e120163) rk jh dn dn)))&&((O (U 0x28888e8d1120163) 51539610672 jh dn dn)&&(O (U 0x18878e8d1320) yw jh dn dn)))&&((O (U 0x30418544a) jr jr dn ds)&&(dn.all (fun a=>a==fo||eh.contains a))))))&&(((((((([fu,fl,fo,fh].all (fun r=>(fo::[fu,fl,fh]).contains r))&&(dn.all (fun a=>a==fh||ei.contains a)))&&(([fu,fl,fh].all (fun r=>(fh::[fu,fl]).contains r))&&(dn.all (fun a=>a==fu||ee.contains a))))&&(([fu,fl].all (fun r=>(fu::[fl]).contains r))&&(dn.all (fun a=>a==fl||fd.contains a))))&&(([fl].all (fun r=>(fl::[]).contains r))&&(O (U 0x7823046050467c834a64b88e7116a3) nr gv dy dn)))&&(((((O (U 0x4524f2901d165d) kl kv dp dp)&&(O (U 0x1432c974f710) xo ab4 dp dp))&&((O (U wy) ue kv dp dp)&&(O (U 0x3414c364434540758970a64b38d50f69009131949b61c01d) wi si dy dp)))&&((O (U 0x6017827da) aa2 im dp dq)&&(O (U wy) ae1 py dp dp)))&&((eu.all (fun a=>dy.contains a))&&(eu.all (fun a=>dp.contains a)))))&&(((((O (U 0x6406017034d849959b) xv oe dy dq)&&(O (U 0x6406816036860876494d851949b) jb gy dy dq))&&((O (U 0x4c364404550f69009159b65d) my kv dy dp)&&(O (U 0x60e64f7114944d5597320361423) jj kh ec ej)))&&((ec.all (fun a=>dy.contains a))&&(O (U 0x8007c27837c604880950c4ce48f) ml 54093 Y Y)))&&((O (U vt) L7 ml Y Y)&&(O (U 0x8704a00b5194dc49d21f0a21a3) rm mb Y Y))))&&(((((O (U 0x8007c1882386347408512594) 23628177408 rm Y Y)&&(O (U 0x3003414027867c7888594) 20406153216 rm Y Y))&&((O (U 0x4805044c560668a64b390351) lz jr dy ds)&&(O (U 0x4805844c560670a64b351) jj jr dy ds)))&&((O (U 0x4c86497ca695816721) jm ii dy dn)&&(O (U vt) mj ra dy dy)))&&((O (U 0x6407016823464073887181197de89f) zd wu dy dq)&&(O (U 0x3006017823587da) aa1 im du dq)))))&&((((((((en.all (fun a=>dy.contains a))&&(en.all (fun a=>du.contains a)))&&((dy.all (fun a=>a==fx||en.contains a))&&([63,fx,fr].all (fun r=>(fx::[63,fr]).contains r))))&&((dy.all (fun a=>a==fr||ec.contains a))&&([63,fr].all (fun r=>(fr::[63]).contains r))))&&((dy.all (fun a=>a==63||eu.contains a))&&([63].all (fun r=>(63::[]).contains r))))&&(((((O (U 0x7408c14422c464c7cd7ce1d06d28533d42566988197da21c7de1a2) kr ij dz dy)&&(g8 pg 12 14 ew))&&((ew.all (fun a=>dz.contains a))&&(O (U 0x4894ca5cb30f350615656757) lv ry Y Y)))&&((O (U 0x3d425745a25b2dd) jz ky ds dv)&&(O (U 0x6c93cb74f615317) sp jz du ds)))&&((O (U 0x3006033466493cc6cf) ir ug dq dp)&&(O (U 0x3cc54d6cf4585d975b) lu ir du dq))))&&(((((O (U 0x60d48f4587595db) la ir du dq)&&(O (U 0x3006023d26d435e660) ir it du dq))&&((O (U 0x30434560a64b1901d1) 50344128 rk du dp)&&(O (U 0x3c054231231445e5e0) aa6 it du dq)))&&((O (U 0x3c04435465c95cc2cf) jz ug du dp)&&(O (U 0x18d48f4582d95db) pv ir du dq)))&&((O (U 0x2c04422523d419e320) kp it dn dq)&&(O (U 0x4463c930b) kp kp du dn))))&&(((((O (U 0x3001816033466494582d975b) mx gy du dq)&&(O (U 0x2c948c4cd5cf55175b) gk gk dr du))&&((O (U 0x5003835463c948c48f) lq ug Y Y)&&(O (U 0x5002035cc14e2cf195) vw rl dr dq)))&&((O (U 0x300382445) 9853248 vw dr dr)&&(O (U 0xc810900b3d44153171202a11a3) pc gx dp dn)))&&((O (U 0x30060330434664904a3cc6cf610) ly pc dq dp)&&(O (U 0x50020138348c18d48f55825949b) kf ly dr dq)))))=true:=by decide +kernel
lemma c0:(((((((((((O (U 0x40744830b11915a01d71f020623) pd iy Y Y)&&(O (U 0x19829c2dd) jr pd Y Y))&&((O (U 0x3c938a30b210191516497) kf ry Y Y)&&(O (U 0x28840e0121140d5) pc kf Y Y)))&&((O (U 0x4474083cb3d929a25d15f1200e3) rj iy Y Y)&&(O (U 0x48954a5cb00f0d0151195496) nx ry Y Y)))&&((O (U 0x1436067496cb3124553d7) uc nx Y Y)&&(O (U 0x19825b2dd) tw uc Y Y)))&&(((((O (U 0x50020380438554684a3cb5cc8d0) rr sf Y Y)&&(O (U 0x3883c930b1914977a3) tr rr Y Y))&&((O (U 0x38668850960e48f6d435e6604e1) od tr Y Y)&&(O (U 0xc600910b3cc411) tx kp dp dn)))&&((O (U 0x480543504390) lq tx dr dp)&&(O (U 0x5002025d22d455e260) ul it dr dq)))&&((O (U 0x6546957574da65b) ud ky dr dv)&&(O (U 0x4c65c948b64c74f611) sq kp dr dn))))&&(((((O (U 0x4806025d275455e6e0) we it dr dq)&&(O (U 0x500201683558259) nd oe dr dq))&&((O (U 0x207693654) ng ng dr dv)&&(O (U 0x4806011824d81da) va im dr dq)))&&((O (U 0x6d4695757) ky ky dr dv)&&(O (U 0x5002016834c6649558) jn gy dr dq)))&&((O (U 0x4804c154350420a390) lp s4 dr dp)&&(O (U 0x3c03424455464c85cb6d2654757) rb vw dv dr))))&&(((((O (U 0x49461a) we ky dv dv)&&(O (U 0x2cc8cd5cf21881951b) io ir dn dq))&&((O (U 0x6086cb3143d74a0563) af1 io dv dn)&&(O (U 0x4944d561a65b) sq ky dv dv)))&&((O (U 0x60874b494320463) la io dv dn)&&(O (U 0x6066c964b351) ir kp dv dn)))&&((O (U zp) sp kp dv dn)&&(O (U 0x6086496cb3143553d74a04e1363) lx gx dv dn))))&&((((((((O (U 0x60864974b4944d5320361463) lv gx dv dn)&&(O (U 0x2cc14d5cf2520d319801925b2dd) jo mw dq dv))&&((O (U nz) lk jo dr dq)&&(O (U ab0) ac1 lk dr dr)))&&((O (U 0x4360664974b4d5) re nx Y Y)&&(O (U 0x87048693654) 102236166 ng dr dv)))&&((O (U 0x8d00f15169361575751949b) 630456357 rb dr dv)&&(O (U s8) wf rd dr dr)))&&(((((O (U 0x8007c18433863473c9698) kk gy dx dq)&&(O (U vr) sj sf Y Y))&&((O (U 0x5006838043855cc74f8d055885c) 47994552320 sj Y Y)&&(O (U 0x8008417c23983d935a) zj im dx dq)))&&((O (U 0x5004c1543698) wl oe dx dq)&&(O (U 0x5005414c23983d935a) 3727360 im dx dq)))&&((O (U 0x8007c18c350c4cd5cf69875b) ru ly dx dq)&&(O (U 0x5004c15433863473c9698) lc gy dx dq))))&&(((((O (U 0x8008418c350c54d5cf6986d975b) 47994372096 ly dx dq)&&(O (U 0x1cd4ce64f1d119349461531725961a25d21f4a06211a3) sw vb dr dx))&&((O (U 0x5cc44d2cf5582d925b) jz ir dr dq)&&(O (U 0x2c01812831582d911b) 3185 oe ds dq)))&&((O (U 0x2c02441850ca) 2665 3185 dq ds)&&(O (U 0x5002033855463cb) xf 2665 dr dq)))&&((O (U 0x5003816835cc44d74f558759) 749912064 ly dr dq)&&(O (U 0x5003816834c63476495583d9) lc gy dr dq))))&&(((((O (U 0x3007816033043467c764978a3cc84d6cf610) po s4 dq dp)&&(O (U 0x5003812035cc44d2cf5582d925b4de45f1e1) 12249984 po dr dq))&&((O (U 0x38650980b48f791) rf kp dx dn)&&(O (U 0x80088251259489e120) pn it dx dq)))&&((O (U 0x8578688a80b391) mh jr dx ds)&&(O (U 0x6c054224464c4ce1d07525d42d669e5e0222) ua mg dr dx)))&&((O (U 0x4805434c535165d) lx uc Y Y)&&(O (U vt) lz jb Y Y)))))&&((((((((O (U 0x1425d419e1df2e0) zt ml Y Y)&&(O (U s8) 10385856 10226151 dr dr))&&((O (U 0x6c054224464c4ce1d07525d42d661e7601a2) pe mg dr dx)&&(O (U 0x28840e59471a) wx mv dr dr)))&&((ef.all (fun a=>dr.contains a))&&(fe.all (fun a=>dr.contains a))))&&((O (U 0x5cc48f5512d219525719825b2dd) ou sn ey ef)&&(ep.all (fun a=>dv.contains a))))&&(((((O (U 0x18849461a) ui jn Y Y)&&(O (U 0x24c18d2cf5584995db) um ir dw dq))&&((O (U 0x2401823d231455e3e0) L0 it dw dq)&&(O (U 0x7496cb5cf551) lu jz dw ds)))&&((O (U 0x2c95cf551) jz jz dw ds)&&(O (U 0x1000c158c54d4183d9) zx jl Y Y)))&&((O (U wt) pf pw dw dq)&&(dw.all (fun a=>a==fr||ep.contains a)))))&&((((([4032,fx,fj,fr].all (fun r=>(fr::[4032,fx,fj]).contains r))&&(dw.all (fun a=>a==fx||ej.contains a)))&&(([4032,fx,fj].all (fun r=>(fx::[4032,fj]).contains r))&&(dw.all (fun a=>a==4032||ey.contains a))))&&(([4032,fj].all (fun r=>(4032::[fj]).contains r))&&(dw.all (fun a=>a==fj||fe.contains a))))&&(([fj].all (fun r=>(fj::[]).contains r))&&(O (U 0x2c948c4cd5cf55175b) gk gk ds dw))))&&(((((O (U 0x1465c900c48f151) oa kp ds dn)&&(O (U 0x300401445287) 203840 2275 ds ds))&&((O (U 0x2c01c21832445cc4ce48f5507526546156d6) pe pw ds dq)&&(O (U 0x1816036491582d975b) kz gy dp dq)))&&((O (U wy) js pd Y Y)&&(O (U 0x60110c70d) sv jl Y Y)))&&((O (U 0x2c074460a) ad1 3185 dp ds)&&(O (U 0x452901d165d) 301991058 py dp dp)))))&&((((((((O (U 0x40451901d161c65d) 50331843 py dp dp)&&(O (U 0x181603649) gy gy dp dq))&&((O (U 0x60110c70d0d86d9) 419430425 jl Y Y)&&(O (U 0x18110c28d0d8259) 1625 jl Y Y)))&&((O (U 0x1432c975b) 855641331 ss dp dp)&&(O (U 0x7404412c470640764c) ji ji ds dp)))&&((O (U 0x59449741a3db31d) zv ky du dv)&&(O (U 0x4033c444558954a5cb) uj rj du dp)))&&(((((O (U 0x4033c43c940a58f550) zx ab4 du dp)&&(O (U vs) je je ds du))&&((O (U 0x70858940a6d43d66604e1362) su ii dt dn)&&(O (U 0x58c54d48f41849959b) zv ir dt dq)))&&((O (U 0x30034140259471a) jj jb Y Y)&&(O (U 0x58440554a3cb4d0351) 6922240 rk dt dp)))&&((O (U 0x5cc44d2cf1505921532951162982d925b0dc) rx oc ek ea)&&(O (U 0x74c14d44e5cf6d20d35d471811941a59b) xn od Y Y))))&&(((((O (U 0x3c04014426d27137540d811915a) kv jb Y Y)&&(O (U 0x100286718) kc kz Y Y))&&((O (U 0x6c974b) lu jz ds ds)&&(O (U 0x2c01c22832445cc4ce58f5507526547156d6) xm pw ds dq)))&&((O (U 0x70864974b5944d5120061163) kx gx dv dn)&&(fb.all (fun a=>ds.contains a))))&&((fb.all (fun a=>dv.contains a))&&(O (U 0x100286) 3250 2275 ds ds))))&&(((((O (U 0x2c02825d259415e120) se it ds dq)&&(O (U 0x2885941200e1163) jy gx dn dn))&&((O (U 0x5c958f291) rz jz dn ds)&&(ei.all (fun a=>ds.contains a))))&&((ei.all (fun a=>dn.contains a))&&(O (U 0x7404412c470640764c) 839068850 vm ds dp)))&&((O (U 0x4464083c92cc28e5d259415e1200e1) rx tr Y Y)&&(O (U 0x5c04c15421464c70c82d225445e35f3e0) px pa ds dq)))))=true:=by decide +kernel
lemma b4:(((((((((((O (U 0x7407025d259415e120) sk it ds dq)&&(O (U 0x2c01c22835cc4ce58f752654715) ab7 rl ds dq))&&((O (U 0x2c01c12824463474085d259415e35f120) xh pa ds dq)&&(O (U vt) 1864128 rm Y Y)))&&((O (U 0x4804c1543) 2929344 45771 Y Y)&&(O (U 0x4c63470486495cc44d14e74f592413114715) vy lp Y Y)))&&((ds.all (fun a=>a==4032||ei.contains a))&&([63,4032,fr].all (fun r=>(4032::[63,fr]).contains r))))&&(((((ds.all (fun a=>a==fr||fb.contains a))&&(ds.all (fun a=>a==63||ek.contains a)))&&((O (U zp) so nx Y Y)&&(O (U 0x7406025d25d415e760) ad0 it ds dq)))&&((O (U 0xc18d48f1582d95db) oa ir dp dq)&&(O (U zp) wd jo dp dp)))&&((ek.all (fun a=>ds.contains a))&&(ek.all (fun a=>dp.contains a)))))&&(((((O (U 0x6c06023d23140de6e0) sx it dw dq)&&(O (U 0x3c03414420c63471482523532d455e35f5e0) px pa dw dq))&&((O (U 0x418a6cf610) 150995529 ab4 dp dp)&&(eo.all (fun a=>dw.contains a))))&&((eo.all (fun a=>dp.contains a))&&(dw.all (fun a=>a==63||eo.contains a))))&&(([63,fh].all (fun r=>(63::[fh]).contains r))&&(O (U wy) ly uc Y Y))))&&(((((O (U 0x300341402288312353114) 79059 rm Y Y)&&(O (U 0x2401c12c40c614a3cc450) 174762 79059 Y Y))&&((O (U 0x8c67c78488095cc4cd54e50f2d27d3814855) kg lp Y Y)&&(O (U 0x18849405f0200e1163) 11274987 kg Y Y)))&&((O (U 0x2868874085892cc8cd44e5cf5928535d4) te lp Y Y)&&(O (U 0xca3cb1501950163171e1062363) 178923 te Y Y)))&&((ec.all (fun a=>dv.contains a))&&(ev.all (fun a=>dr.contains a)))))&&((((((((O (U 0x4463473c930b5d2) ms ms en eb)&&(O (U 0x2c948c5cf5518e1) yp pl Y Y))&&((O (U 0x4465c93d235e4e11e3) s5 yp Y Y)&&(O (U 0x6404c334574c5cf6d2) mw wd dy dp)))&&((dy.all (fun a=>a==4032||eb.contains a))&&([4032,fx,fj,fr].all (fun r=>(4032::[fx,fj,fr]).contains r))))&&(([fx,fj,fr].all (fun r=>(fx::[fj,fr]).contains r))&&(dy.all (fun a=>a==fj||ev.contains a))))&&((((([fj,fr].all (fun r=>(fj::[fr]).contains r))&&([fr].all (fun r=>(fr::[]).contains r)))&&(([63,fk,fh].all (fun r=>(63::[fk,fh]).contains r))&&(O (U 0x2c948c5cf551) um kp dn dn)))&&((O (U 0x188494320463) pv io dn dn)&&(O (U 0x188494020163) oa io dn dn)))&&((O (U 0xc60d00f0d86d901b) sx ir dp dq)&&(O (U 0x2401833cc55849b) L0 sx dn dp))))&&(((((O (U 0x24c0cd19801925b) ug ir dn dq)&&(O (U 0x1884940200e1163) nx gx dn dn))&&((O (U 0x1882c93144553d70201610e3) tw gx dn dn)&&(O (U 0x100286592) ov jq Y Y)))&&((O (U 0x28840e594) s9 kf Y Y)&&(O (U aa9) 87381 79059 Y Y)))&&((O (U 0x28840e0120531140d5) s4 lp Y Y)&&(O (U aa9) aa5 s4 Y Y))))&&(((((O (U 0x2c01c22032448c67c880984a5cc4ce50f5507526546956d6) li lf Y Y)&&(O (U 0x18849461a05f0200e1163) ob li Y Y))&&((O (U 0x1432c93123534553d775b) ub ob Y Y)&&(O (U zp) sn ou Y Y)))&&((O (U 0x4465c948f35e4e11e3) 9320640 pl Y Y)&&(O (U 0x2062c950c4cd5cf55169875b) ua pf Y Y)))&&((O (U 0x18849461a) pe ua Y Y)&&(Y.all (fun a=>a==fu||dq.contains a))))))&&(((((((([63,4032,fx,fj,fr,fu,fp,fk,fh].all (fun r=>(fu::[63,4032,fx,fj,fr,fp,fk,fh]).contains r))&&(Y.all (fun a=>a==63||dp.contains a)))&&(([63,4032,fx,fj,fr,fp,fk,fh].all (fun r=>(63::[4032,fx,fj,fr,fp,fk,fh]).contains r))&&(Y.all (fun a=>a==4032||dn.contains a))))&&(([4032,fx,fj,fr,fp,fk,fh].all (fun r=>(4032::[fx,fj,fr,fp,fk,fh]).contains r))&&(Y.all (fun a=>a==fx||du.contains a))))&&(([fx,fj,fr,fp,fk,fh].all (fun r=>(fx::[fj,fr,fp,fk,fh]).contains r))&&(Y.all (fun a=>a==fj||dr.contains a))))&&((((([fj,fr,fp,fk,fh].all (fun r=>(fj::[fr,fp,fk,fh]).contains r))&&(Y.all (fun a=>a==fr||dv.contains a)))&&(([fr,fp,fk,fh].all (fun r=>(fr::[fp,fk,fh]).contains r))&&(Y.all (fun a=>a==fp||dy.contains a))))&&(([fp,fk,fh].all (fun r=>(fp::[fk,fh]).contains r))&&(Y.all (fun a=>a==fk||dw.contains a))))&&(([fk,fh].all (fun r=>(fk::[fh]).contains r))&&(Y.all (fun a=>a==fh||ds.contains a)))))&&((((([fh].all (fun r=>(fh::[]).contains r))&&(O (U 0x60670a74b) ab9 3185 ds ds))&&((O (U vr) ty je ds ds)&&(O (U tv) sr ji dt dp)))&&((O (U 0x2402811c21832c43cc40d40e4506d27136546157561982d929a25b15c) sh ad2 ds dt)&&(O (U 0x14244e5d419e2e02a2) xi mg ds dx)))&&((O (U 0x6403411c24c570640728858b75245359431971a) ab6 rd ds dr)&&(O (U 0x5804027034c634864904a5cc44e74f1505d4615) ix lf Y Y))))&&(((((O (U 0x4465c974b48f611) la kp ds dn)&&(O (U 0x300341445) 145600 2275 ds ds))&&((O (U 0x74060170245831941a) 822284288 im ds dq)&&(O (U 0x18d48f6111d31d56572d92db) 596379840 rb ds dv)))&&((O (U 0x1000c158c54d298259) zy jl Y Y)&&(O (U 0xc148c54d198259) 2359881 jl Y Y)))&&((O (U 0x2c01832441462c914a5cc48f5507526156d6) 698616425 xe Y Y)&&([63,4032,fj].all (fun r=>(63::[4032,fj]).contains r))))))&&((((((((ds.all (fun a=>a==fj||ef.contains a))&&(g8 iu 12 14 fb))&&((g8 mv 11 14 ef)&&(O (U 0x2021832c430f4507a18e2) tm ju em ea)))&&((O (U 0x2c08c14422528533d421881939a19e19f320) nl ra dz dy)&&(O (U 0x20324418550954a48b80f850791) nv rj dn dp)))&&((O (U 0x24054184219849979a) 9666036288 im dn dq)&&(O (U 0x21a25b2dd) ul ky dn dv)))&&(((((O (U 0x4473883cb3d939a25d8df863) ve iy Y Y)&&(O (U 0x4465c948f) pv kp ds dn))&&((O (U 0x8c65c980c50f211) io kp ds dn)&&(O (U 0x4483201a3) 153920 jh ds dn)))&&((O (U 0x4483d42573201a3) kp io ds dn)&&(O (U 0x78730948b84d5518d3) vg ms Y Y)))&&(([4032,fx,fj,fs].all (fun r=>(fj::[4032,fx,fs]).contains r))&&([4032,fx,fs].all (fun r=>(4032::[fx,fs]).contains r)))))&&(((((ds.all (fun a=>a==fs||ew.contains a))&&([fx,fs].all (fun r=>(fs::[fx]).contains r)))&&((ds.all (fun a=>a==fx||em.contains a))&&([fx].all (fun r=>(fx::[]).contains r))))&&((O (U 0x5483c984a3958165e04618e2) kh ii dw dn)&&(O (U 0x54884a8164a01a17a2) nv ii dw dn)))&&((O (U nz) lk jo dw dn)&&(O (U 0x2d48d521a81b2dd) io ky dx dv))))&&(((((O (U 0x80950b8d5) gx gx dx dn)&&(O (U 0x38880950b3147954973e07a3) nt gx dx dn))&&((O (U nz) lk jo dx dp)&&(O (U 0x8008417826986d9) 14176747520 im dx dq)))&&((O (U 0x8007c1782698) 7633633280 im dx dq)&&(O (U 0x8007817c239831935a) 7516221440 im dx dq)))&&((O (U 0x8007818436866076c93983193db) mi gy dx dq)&&(O (U 0x2cc18d20e24f4582d921a25b8de8df) nl jv dx dx)))))=true:=by decide +kernel
lemma b8:(((((((((((O (U 0x4463883c930b5d28de) ga ga du dn)&&(O (U 0x20a390516) uk ry Y Y))&&((O (U 0x5464895cb3cc85e) 44034330624 pl Y Y)&&(O (U 0x18724b31939a3dd79f863) vq iy Y Y)))&&((O (U 0x800782843206512) nv jq Y Y)&&(O (U 0x8008c28433864483c95125d4) kh jq Y Y)))&&(([4032,fx,fj,fs,fl,fk,fh].all (fun r=>(4032::[fx,fj,fs,fl,fk,fh]).contains r))&&([fx,fj,fs,fl,fk,fh].all (fun r=>(fx::[fj,fs,fl,fk,fh]).contains r))))&&((((([fj,fs,fl,fk,fh].all (fun r=>(fj::[fs,fl,fk,fh]).contains r))&&(Y.all (fun a=>a==fs||dz.contains a)))&&(([fs,fl,fk,fh].all (fun r=>(fs::[fl,fk,fh]).contains r))&&(Y.all (fun a=>a==fl||dx.contains a))))&&(([fl,fk,fh].all (fun r=>(fl::[fk,fh]).contains r))&&(O (U ab0) vc ga Y Y)))&&((O (U 0x3473883cb6dd863) kk iy Y Y)&&(O (U 0x6066886c9) ae7 kf Y Y))))&&(((((O (U 0x3473883c9) lc jn Y Y)&&(O (U 0x8c67c88095cc4ce50f752654695) ru kf Y Y))&&((O (U 0x68864974b7e1) 41439723520 pk Y Y)&&(O (U 0x64074c14d) 587202595 jl Y Y)))&&((O (U 0x8007c1782512698) 7635468288 jb Y Y)&&(O (U 0x4c60477c86495cc14d8ce74f512093814695) 41449685030 lp Y Y)))&&((O (U 0x4c67c70486495cc8cd14e74f793014615) yu lp Y Y)&&(O (U 0xc15536d985f) vd pm Y Y))))&&(((((O (U 0x3003823434454d565b7e1) gf vd Y Y)&&(O (U 0x4473883cb7596dd8df863) 47983017984 iy Y Y))&&((O (U 0x3044457908d161c) 35987263488 py du dp)&&(O (U 0x3883c9) zl sd du dn)))&&((O (U 0x300781602398819) s2 im du dq)&&(O (U 0x38830b4977a3) rf io du dn)))&&((O (U 0x2c074444560a30b) 553785408 3185 du ds)&&(O (U 0x2c08c14422868874082528533d429e29f320) ye pa dn dq))))&&((((((((O (U 0x44630934a3cb5cc48f4d05518de8e17e2) 46182346752 ye du dn)&&(O (U 0x74068264460544638834a30b1d08de7e2) rt gv du dn))&&((O (U 0x2402013cc38d558519) xf jl Y Y)&&(O (U 0x2060873885092cc14d44e5cf5120d35d4) 11717420 lp Y Y)))&&((O (U 0x3424033c44454c858954a5cb04e6547156d6757) xl mq Y Y)&&(O (U ab1) lr ob Y Y)))&&((O (U 0x7c18438048c520a39051669c) 50176125824 iq Y Y)&&(O (U 0x8348c50f79881b) it sx dp dp)))&&(((((O (U 0x1432c98e1) 41875933671 tp dp dp)&&(O (U s8) me ig du dp))&&((O (U 0x3863093cb50c48f551) lq kp du dn)&&(O (U s8) wf rd du dp)))&&((O (U 0x50c08d68e2105d21537542d615e05f6601e2) 647498150 rv dp dy)&&(O (U 0x341382445) 647653760 647498150 du dp)))&&((O (U 0x6c06816023d239331485881979a) mi jb Y Y)&&(O (U 0x3883c930b4977a3) nt gx du dn))))&&(((((O (U 0x2408415432cc8cd5cf21881951b1de4e1) kg po dn dq)&&(O (U 0x3473883c930b4977a3) 16110120960 kg du dn))&&((dn.all (fun a=>a==fp||eb.contains a))&&([fp].all (fun r=>(fp::[]).contains r))))&&((O (U 0x4463473883c930b5d28de) ks ks du dn)&&(O (U 0x7404422c464c34e1d06d23d425661e6601a2) pf mg du dx)))&&((O (U 0x8800910b7a18a3) 22548578325 pk Y Y)&&(O (U 0x30038140279881989a) 22548664320 im dq dq))))&&(((((O (U 0x810c279881985a) 13958643725 im dq dq)&&(O (U 0x3c03823433046cc68e64f61085e7e17e2) jv vk dw dq))&&((du.all (fun a=>a==fk||ej.contains a))&&([fk].all (fun r=>(fk::[]).contains r))))&&((g8 rq 12 14 em)&&(em.all (fun a=>du.contains a))))&&((g8 iu 12 14 ei)&&(g8 iu 12 14 ek)))))&&((((((((g8 iu 12 14 ds)&&(O (U 0x5804c1543286718) lw gy dt dq))&&((O (U 0x6c08422440c560678860a6cb64c7ce1d005169e6a2863) iz gv dq dn)&&(O (U 0x1001432862c971875b89e8e1) ni iz dt dq)))&&((O (U 0x10028671889e) kt iz dt dq)&&(O (U 0x100286) 3640 2665 dt dq)))&&((eh.all (fun a=>dt.contains a))&&(eh.all (fun a=>dn.contains a))))&&(((((O (U 0x3004425d461e760) la it dq dq)&&(O (U vt) 117469184 im dq dq))&&((O (U 0x60830b68e6917606a3) wg jh dq dn)&&(O (U 0x608309654355760461) 587345920 sd dq dn)))&&((O (U 0x30034144348c4cd5cf75b) lv ly dq dq)&&(fc.all (fun a=>dq.contains a))))&&((O (U 0x10c04d08e151592718) ab5 ac5 er fc)&&(O (U 0x100286592) 13634868 vw dr dr))))&&(((((eg.all (fun a=>dx.contains a))&&(eg.all (fun a=>dr.contains a)))&&((O (U 0x7027446858888ca80b5945d67606a2723) 56720621620 rp ez eg)&&(O (U 0x1421438ce80f8907606a1722) tg ju fa ea)))&&((O (U 0x100718) xu im dt dq)&&(O (U 0x100141718759) 872415284 im dt dq)))&&((O (U 0x708109654055760161) ab8 sd dt dn)&&(O (U 0x1001425925d471e760) sk it dt dq))))&&(((((O (U 0x10014358c4cd5cf71875b) kx ly dt dq)&&(O (U 0x68864970a4d57e1) jm ii dv dn))&&((es.all (fun a=>dt.contains a))&&(es.all (fun a=>dv.contains a))))&&((O (U 0x10059289e) pn it dt dq)&&(O (U 0x8007c188251259469871a) jm jb Y Y)))&&((O (U 0x100592718) my jb Y Y)&&(dt.all (fun a=>a==fr||es.contains a))))))&&(((((((([63,fj,fr,fs].all (fun r=>(fr::[63,fj,fs]).contains r))&&(dt.all (fun a=>a==fs||fa.contains a)))&&(([63,fj,fs].all (fun r=>(fs::[63,fj]).contains r))&&(dt.all (fun a=>a==fj||ez.contains a))))&&(([63,fj].all (fun r=>(fj::[63]).contains r))&&(dt.all (fun a=>a==63||er.contains a))))&&((O (U 0xc155325921a29c2dd85f) ie gr dt dt)&&(O (U 0x1001412982d921a) 3380 im dt dq)))&&(((((O (U 0x70810958b7541556e00e1163) tz gx dt dn)&&(O (U 0x28810958b5941551200e1163) jy gx dt dn))&&((O (U 0xc15536d985f) kq gr dt dt)&&(O (U 0x5802817054c664b50c20d0906915582590dc6dd) ad4 ji dt dp)))&&((O (U 0x100286718) kl gy dt dq)&&(O (U 0x88728810958b8d359415585f1200e1163) ro kg dt dn)))&&((O (U 0x88770810958b8d375415585f6e00e1163) 61083746360 kg dt dn)&&(O (U 0x88770810958b8d3754155660061) 54539059250 kg dt dn))))&&(((((O (U 0x60374470530f45001b) pd kv dv dp)&&(O (U 0x6404c374c14d5cf49b) re ly dv dq))&&((O (U 0x64034134370640710931931b) js gy dv dq)&&(O (U 0x60864970a4944d5320361422) jj ii dv dn)))&&((O (U tu) lr ix dt dv)&&(O (U 0x6c084124454570688758b64c7cd8904d17528d3) 63265312384 sc dt dn)))&&((er.all (fun a=>dt.contains a))&&(O (U 0x800882843206288512594) ii jq Y Y))))&&(((((O (U 0x5802835cc2cf150) se tx dt dp)&&(O (U 0x1001432862c971875b) kc gy dt dq))&&((O (U 0x70858b7546604e3) 851968000 io dt dn)&&(O (U 0x1007066886c9592) wh jq Y Y)))&&((O (U 0x1000c129825921a) 1820 im dt dq)&&(O (U 0x28858b594260563) rz io dt dn)))&&((O (U 0x70858b7546e0563) 954204160 io dt dn)&&(O (U 0x48054350420a) 3408704 1625 Y Y)))))=true:=by decide +kernel
lemma c8:(((((((((((O (U 0xc15536d9) ae9 jb Y Y)&&(O (U 0x8007c18828438c520628851259469871a) xz vz Y Y))&&(([63,4032].all (fun r=>(63::[4032]).contains r))&&(dt.all (fun a=>a==4032||eh.contains a))))&&(([4032].all (fun r=>(4032::[]).contains r))&&(g8 fz 12 14 fa)))&&((fa.all (fun a=>dt.contains a))&&(g8 fz 12 14 es)))&&(((((g8 wx 11 14 ez)&&(ez.all (fun a=>dr.contains a)))&&((O (U 0x44d0121530d51161982d925b29c) sf oc ea ea)&&(O (U 0x18818a4944960200e10a2) jq ii dn dn)))&&((O (U 0xc524b6dd) gy kz Y Y)&&(eb.all (fun a=>dn.contains a))))&&((eb.all (fun a=>dy.contains a))&&(O (U 0x2c02811c218344640734830975271365461515811929a2db) ji ae4 ea eb))))&&(((((O (U 0x120530d5116) rh oc ea ea)&&(O (U vr) sj sf ea ea))&&((O (U 0x40170328544774964f) si si dt dp)&&(g8 sh 11 14 ea)))&&((g8 fz 12 14 eh)&&(g8 fz 12 14 er)))&&((g8 fz 12 14 dt)&&(g8 pg 12 14 (B 3551)))))&&((((((B 3551).all (fun a=>dz.contains a))&&(O (U 0x34740859471a) xw ng dv dv))&&((O (U 0x60e64f711014055117320361423) js kh ec ej)&&(O (U 0x58070140550c68d0903916135175586d90dc3dd) ph ix ep ec)))&&((g8 ph 10 14 ep)&&(O (U 0x3cc40d0d811901b) tx ir dw dq)))&&((O (U 0x2402812020d811921a) 1820 im dw dq)&&(O (U 0x24020328554650958b) zu 2665 dw dq))))&&((((((((O (U 0x3cc38d55851949b) lq ir dw dq)&&(O (U 0x5483cb4941953175a02a1423) s9 gx dw dn))&&((O (U 0x5480ca5940d51161200e10a2) ov ii dw dn)&&(O (U 0x5483c90ca5944151161203a10a2) nh ii dw dn)))&&((O (U vs) xg jo dw dn)&&(O (U 0x8d0ce10f1512132542952d725929a59b2dd0df120421163) mq vb dw dx)))&&((O (U 0x2881140d55a00e1) zy sd dn dn)&&(O (U vs) je je dw dn)))&&(((((O (U uw) lf ix dw dv)&&(O (U 0x24b08e0d1520563) 3146508 jh dn dn))&&((O (U 0x2071882c93933144553d709f0201610e3) af4 kg dn dn)&&(O (U nz) lj lj dw dn)))&&((g8 gm 11 14 fe)&&(fe.all (fun a=>dw.contains a))))&&((g8 gm 11 14 ej)&&(g8 gm 11 14 ey))))&&(((((ey.all (fun a=>dw.contains a))&&(g8 gm 11 14 eo))&&((g8 gm 11 14 dw)&&(g8 pg 12 14 (B 3807))))&&(((B 3807).all (fun a=>dz.contains a))&&(O (U 0x70168274460540738844a30b75961c01d89f8e27a3) tf ni fg ed)))&&((g8 tf 10 14 fg)&&(g8 mv 11 14 eg))))&&(((((g8 rq 12 14 el)&&(el.all (fun a=>du.contains a)))&&((g8 gv 10 14 fd)&&(g8 ni 10 14 ed)))&&((O (U 0x8418828048c555359425929a21c2dd0df) ie gr dx dt)&&(O (U 0x2817034051cd64f2901d119361501631725925d) rg xl Y Y)))&&((O (U 0x4804c1543584) il rg Y Y)&&(O (U 0x4804c154350420a39069c) sw rg Y Y)))))&&((((((((O (U 0x8878488097136d4695599) yy jn Y Y)&&(O (U 0x2402016cc68d558519) nd jl Y Y))&&((O (U 0x28859471a) 408946176 nd Y Y)&&(O (U 0x814855) zk nd Y Y)))&&((O (U 0x7085896d461a49b19c6604e11e2) ad8 tn Y Y)&&(O (U 0x4c864904a49461501661a0dc4a06210a2) ae5 tn Y Y)))&&((O (U 0x6401c24c36d225419a) uh ae5 Y Y)&&(O (U 0x181603649112293715) ss uh Y Y)))&&(((((O (U ab1) xr uh Y Y)&&(O (U 0x28859471a) lw jn Y Y))&&((O (U 0x3474083c90531140d571a) ue jn Y Y)&&(O (U 0x500201683193615259) ae8 ae5 Y Y)))&&((O (U 0x10028659241839a3db) 7456540 ae8 Y Y)&&(O (U 0x4360668864970a4d5) 391905303 7604061 Y Y)))&&((O (U 0x5802817054c664b50c20d090691) 374867350 vm Y Y)&&(O (U 0x8877ca80b5994dc51d223) ze mb Y Y))))&&(((((O (U 0x28859405f1200a2) 5768598 ze Y Y)&&(O (U 0x2885941200e10a2) ov ii dn dn))&&((O (U 0x28324418500b4153d6317) pc jy eo eh)&&(O (U 0x3003833c478680984a48c50f550) nt pc el eo)))&&((O (U 0x60e48f1916d425735e6604e11e3) wm yj et el)&&(O (U 0x5486c93cb4946153175a0721423) uf gx dw dn)))&&((O (U 0x3474083c959471a) su jn Y Y)&&(ep.all (fun a=>dw.contains a)))))&&(((((O (U 0x6067086c940e594) uf kf Y Y)&&(O (U 0x60864b18e1d14a04e3) va jh dv dn))&&((dv.all (fun a=>a==fp||ec.contains a))&&([fu,fp,fk,fo].all (fun r=>(fp::[fu,fk,fo]).contains r))))&&((dv.all (fun a=>a==fo||es.contains a))&&([fu,fk,fo].all (fun r=>(fo::[fu,fk]).contains r))))&&((dv.all (fun a=>a==fk||ep.contains a))&&([fu,fk].all (fun r=>(fk::[fu]).contains r))))))&&((((((((dv.all (fun a=>a==fu||et.contains a))&&([fu].all (fun r=>(fu::[]).contains r)))&&((O (U 0x120530d5116) rg il dv dv)&&(O (U tv) sr ji dv ds)))&&((O (U wy) rh sj Y Y)&&(O (U 0x6066886c970a) ph lf Y Y)))&&((O (U 0x6066c970a) ad9 xe Y Y)&&(O (U 0x2401c21835464c84893cc34e6d2654615) wm 3461965 Y Y)))&&(((((O (U 0x5485894ca6d47156560da11b05c3e0421362) 443129882 tn Y Y)&&(O (U 0x6066c970a) 425984025 zw Y Y))&&((O (U 0x4360664970a4d5) 323747859 zw Y Y)&&(O (U 0x4804c1543584) 7190208 s4 Y Y)))&&((O (U 0x10058c4cd718) 306708498 jl Y Y)&&(O (U 0xc148c54d6d9) 153354249 jl Y Y)))&&((O (U 0x48c4cd) 51118083 jl Y Y)&&(O (U 0x4c364434508d50f6903916d651701949b61c31d) 255651855 xl Y Y))))&&(((((O (U 0x1c24c364418848960a18e50f6904946d6) 255591360 7456540 Y Y)&&(O (U 0xc60870480093cc38d6d2693654615) ae6 lp Y Y))&&((O (U 0x60668870a) 357912597 zz Y Y)&&(O (U 0x40e59471a) oc od Y Y)))&&((O (U 0x6c06037053cc41111d) 419532825 uc Y Y)&&(O (U 0x4083c938a5941200e10a2) nh ii du dn)))&&((O (U 0x3004033c4) tx tx du dp)&&(O (U 0x2880531140d571a) kl jn Y Y))))&&((((([63,4032,fx,fj,fr,fu,fp,fl,fk,fo].all (fun r=>(fu::[63,4032,fx,fj,fr,fp,fl,fk,fo]).contains r))&&([63,4032,fx,fj,fr,fp,fl,fk,fo].all (fun r=>(fk::[63,4032,fx,fj,fr,fp,fl,fo]).contains r)))&&(([63,4032,fx,fj,fr,fp,fl,fo].all (fun r=>(fx::[63,4032,fj,fr,fp,fl,fo]).contains r))&&([63,4032,fj,fr,fp,fl,fo].all (fun r=>(fj::[63,4032,fr,fp,fl,fo]).contains r))))&&(([63,4032,fr,fp,fl,fo].all (fun r=>(fl::[63,4032,fr,fp,fo]).contains r))&&([63,4032,fr,fp,fo].all (fun r=>(63::[4032,fr,fp,fo]).contains r))))&&(([4032,fr,fp,fo].all (fun r=>(fr::[4032,fp,fo]).contains r))&&(Y.all (fun a=>a==fo||dt.contains a))))))=true:=by decide +kernel
lemma d4:((((((((((([4032,fp,fo].all (fun r=>(fo::[4032,fp]).contains r))&&([4032,fp].all (fun r=>(fp::[4032]).contains r)))&&((O (U 0x28688758940a2cc8cd5cf4505928535d621881951b39c) tb il dx dv)&&(O (U 0x88640858910b80c50f09185e5205610e3) 30072225820 nl dw dz)))&&((O (U 0x88628858910b80c28e50f09185e5a05610e3) nq nl dw dz)&&(O (U 0x20608750938a2cc14d5cf4505120d35d63981195db45c) mq il dt dv)))&&((O (U 0x2402022c42850c63cc45085e8e2) rn gv dp dn)&&(O (U 0x6027446857888ca80b4945d64973204623a3) nn rp ex eg)))&&(((((O (U 0x68274460538844a30b5d64978e27a3) nn rp eg eg)&&(O (U 0x8c280478544838a30b5d45d64977606a2623) nn rp ef eg))&&((ev.all (fun a=>dy.contains a))&&(O (U 0x78d80f8d11932152d749951b2dd) 39738149184 rb dr dv)))&&((O (U 0x5c01428c350c14e80f5d4795) 39738146853 rl dr dq)&&(O (U 0x300382445) yr vj dr dr)))&&((O (U 0x60668874b) nn yr dr dr)&&(O (U 0x38d30f69361575751949b) 630607872 rb dr dv))))&&(((((O (U 0x44d30f3918d379581781949b51d) 39738298368 rb dr dv)&&(O (U 0x78d80f8d161369575749951b) 40358903808 rb dr dv))&&((O (U 0x3c084224478e190222) 13958697805 vk du dq)&&(O (U 0x3003423837867c880948c4ce50f61e6606a1) mj 13958697805 dr du)))&&((dr.all (fun a=>a==fp||ev.contains a))&&([fu,fp,fl,fh].all (fun r=>(fp::[fu,fl,fh]).contains r))))&&((dr.all (fun a=>a==fh||ef.contains a))&&(dr.all (fun a=>a==fl||eg.contains a)))))&&((((([fu,fl].all (fun r=>(fl::[fu]).contains r))&&(dr.all (fun a=>a==fu||ex.contains a)))&&((O (U ts) ie gf dr dr)&&(O (U 0x78d60e48f81951b4e1) mj jv dv dx)))&&((O (U 0x7c788859471a) zg ng dv dv)&&(O (U 0x60668870a64b3517e3) 25082032128 uy dv dn)))&&((O (U 0x80c84d88e8d05125535945d68983d98da45c09e0df120162) 64440483900 yz du dv)&&(O (U 0x68260374430f4507a18e2) tk ju em ea))))&&((((((((O (U 0x10c88d28e58f09881921a51b0de85f260561) nq jv dn dx)&&(O (U 0x78284380418818a4944960207a2) vp nq dn dn))&&((O (U 0x1880200e1163) 2665 pk Y Y)&&(O (U 0x8e151) 38654708004 jh dn dn)))&&((O (U 0x30038234344560668864974b4d57e1) gf ti dv dn)&&(O (U 0x60268374478e80f8d03207a1462) tk ju ew ea)))&&((O (U 0x8c65c974b80c50f691) 39268122624 kp ds dn)&&(O (U 0x44874b691320623) wg jh ds dn)))&&(((((O (U 0x8c874b78e6116a3) 40349204480 jh ds dn)&&(O (U 0x38768880950b4537548d535f660361463) 41449840640 kg Y Y))&&((O (U 0x4807816033044c67c764934a5cc8cd74f450) 38177484800 s4 Y Y)&&([fx,fj,fr,fs].all (fun r=>(fs::[fx,fj,fr]).contains r))))&&(([fx,fj,fr].all (fun r=>(fr::[fx,fj]).contains r))&&([fx,fj].all (fun r=>(fx::[fj]).contains r))))&&((O (U ts) ie gf ds ds)&&(O (U 0x2402822c42058468888ca80b3cc40e4500de) rn gv dz dn))))&&(((((O (U vu) ie ti dn dn)&&(O (U 0x80c84d88e8d15125535946986d971a09e0df120163) kq gf Y Y))&&((O (U 0x21a25b29c2dd) ie kq Y Y)&&(O (U 0x8828438048c528840e594) tb mq Y Y)))&&((O (U 0x50954a5cb80f8508d1215516) gx ry Y Y)&&(O (U 0x8008828433864083c9512594) 30072225792 jq Y Y)))&&((O (U 0x1000c159255389e85f) 30072111132 ml Y Y)&&(O (U 0x8008418c28c60c71485125535d4) 47256174636 rm Y Y))))&&(((((O (U 0x1000c11428868478c85925535d4) 60144222264 rm Y Y)&&(O (U 0x1001424064483c95925d4) uj jq Y Y))&&((O (U 0x58954a5cb10f0d01518a1) ro te Y Y)&&([63,4032,fx,fj,fs,fl,fk,fo,fh].all (fun r=>(4032::[63,fx,fj,fs,fl,fk,fo,fh]).contains r))))&&(([63,fx,fj,fs,fl,fk,fo,fh].all (fun r=>(fs::[63,fx,fj,fl,fk,fo,fh]).contains r))&&([63,fx,fj,fl,fk,fo,fh].all (fun r=>(fh::[63,fx,fj,fl,fk,fo]).contains r))))&&(([63,fx,fj,fl,fk,fo].all (fun r=>(fx::[63,fj,fl,fk,fo]).contains r))&&([63,fj,fl,fk,fo].all (fun r=>(fj::[63,fl,fk,fo]).contains r))))))&&(((((((([63,fl,fk,fo].all (fun r=>(63::[fl,fk,fo]).contains r))&&([fl,fk,fo].all (fun r=>(fo::[fl,fk]).contains r)))&&(([fl,fk].all (fun r=>(fk::[fl]).contains r))&&(O (U 0x6886c970a74b) yc gi Y Y)))&&((O (U 0x7c17828048c549449661a61c0207a2) pm gr dx dt)&&(O (U 0x6c00c22448456860c80ca80b64c04e1d07d171e2600e20e3) kt gv dx dn)))&&((O (U 0x8007c17828c32062c969875b39e35f320461) rt iz dx dq)&&(g8 ij 11 14 (B 3935))))&&((((((B 3935).all (fun a=>dy.contains a))&&(g8 ij 11 14 ec))&&((g8 mv 11 14 ev)&&(g8 ij 11 14 en)))&&((O (U 0x10014358c4cd5cf71875b41e4df461) vy po dt dq)&&(O (U 0x7401412c444564c44d1d06d20d32563d775919c) ub ix eb ea)))&&((O (U 0x6c084124454564c7cd1d04d17528d32d669881921c51d) li ix eb ea)&&(O (U tu) lr ix eb ea))))&&(((((O (U 0x7404412c470640764c69e39f2220a3) 922975735 yg eb ea)&&(O (U 0x2c01c11822058c67c778880b5d25d4) ig ig dn dp))&&((g8 ij 11 14 eu)&&(g8 ij 11 14 dy)))&&((g8 pg 12 14 (B 3999))&&((B 3999).all (fun a=>dz.contains a))))&&((O (U 0x420e24f1907a2) 13958644557 ju ee ea)&&(O (U 0x2401832c414a3cc450) tw pc ee eo))))&&(((((O (U 0x38244330420e2cf1908e17a2) tm ju ee ea)&&(O (U ab0) 49073541165 yk et ee))&&((g8 49073541165 10 14 et)&&(g8 mv 11 14 ex)))&&((ex.all (fun a=>dr.contains a))&&(g8 rq 12 14 fc)))&&((fc.all (fun a=>du.contains a))&&(O (U 0x2441850ca00b850791) uo rk dn dp)))))&&((((((((O (U 0x24b08e0d1863) 12884902668 jh dn dn)&&(O (U 0x2400c184229811989a) 25769805336 im dn dq))&&((O (U 0x24054184229859989a) 25776096768 im dn dq)&&(O (U 0x50038158c40d5583d9) 7454720 jl Y Y)))&&((O (U 0x50020158c28d558259) zu jl Y Y)&&(O (U 0x2402812c42058468878ca80b3cc40d450391) 64424759040 vm dn dp)))&&((g8 ux 12 14 ee)&&(ee.all (fun a=>dn.contains a))))&&(((((O (U 0x6c00c124454564c0cd1d04d17525532d66d919c) ob ix ff ec)&&(g8 ob 10 14 ff))&&((O (U 0x6404c334560648930b74c5cf6d2) mw jo dq dn)&&(O (U 0x18130460534a64b711) ji ji dq dp)))&&((O (U 0x1432c975b8e1) tj iz dq dq)&&(g8 pg 12 14 dz)))&&((O (U 0x4c8649695) wl nd Y Y)&&(O (U 0x24b6dd863) tq iy Y Y))))&&(((((O (U 0x486491147150da) 436207642 nd Y Y)&&(O (U 0x4c864959471571a) 443023360 nd Y Y))&&((O (U 0x4801834845cc2cf150592295) 12848241 ta Y Y)&&(O (U 0x2400c16c454520608768a50b512553756) ac2 aa3 Y Y)))&&((O (U 0x2408416c454528688770a58b5928d3756) yf aa3 Y Y)&&([4032,fk].all (fun r=>(4032::[fk]).contains r))))&&((O (U 0x80c7cd88e8d151259469871a09e05f120163) gr gf Y Y)&&(O (U 0x100286592) jy nx Y Y))))&&(((((O (U 0x1460c81095cc54e58f7526d4715) tz kf Y Y)&&(O (U vu) jg ig dp dp))&&((O (U 0x14244e5d4) 10915881 rl dq dq)&&(O (U 0x5c01438c548c5cf7915120958174de0617e3) 41886154791 vh dr dq)))&&((O (U 0x4801837855cc2cf8d15122158174de1e17e3) 41886157248 vh dr dq)&&(O (U vu) jg ig dr dr)))&&((O (U 0x2c01c12025d28de) vi ml Y Y)&&(O (U vu) jg ig Y Y)))))=true:=by decide +kernel
lemma e4:((((((((((O (U 0x8007c18428838467c788810989e1202a1) 32212256670 tp dz dp)&&(O (U 0x1001425925d429e1df2e0) aa4 ml Y Y))&&(O (U 0x5474ca5cb25955c5dd85f862) 45108169344 mb Y Y))&&((O (U 0x14704a10b5d94dc59d8df8e2) 53700198450 mb Y Y)&&(O (U 0x10059289e) zf ml Y Y)))&&((((O (U 0x20720a5194dc5dd09f062163) 9963942 mb Y Y)&&(O (U 0x8007c18c28c67c71485125d4) 40812150822 rm Y Y))&&(O (U 0x2c914a5cb5cf0d05511551161171e10624e3) 15208122 te Y Y))&&(([63,4032,fj,fs].all (fun r=>(4032::[63,fj,fs]).contains r))&&(O (U 0x5894ca5cb10f050151715656757) kx ry Y Y))))&&((((O (U 0x5460c78485cc14d8ce2cf512093814855) 47256177452 lp Y Y)&&(O (U 0x10028671889e) kt iz Y Y))&&(O (U ab1) 1056444350 vz Y Y))&&(([63,4032,fj,fr,fp,fl,fk,fo,fh].all (fun r=>(fr::[63,4032,fj,fp,fl,fk,fo,fh]).contains r))&&([63,4032,fj,fp,fl,fk,fo,fh].all (fun r=>(fj::[63,4032,fp,fl,fk,fo,fh]).contains r)))))&&(((([63,4032,fp,fl,fk,fo,fh].all (fun r=>(63::[4032,fp,fl,fk,fo,fh]).contains r))&&([4032,fp,fl,fk,fo,fh].all (fun r=>(4032::[fp,fl,fk,fo,fh]).contains r)))&&([fp,fl,fk,fo,fh].all (fun r=>(fo::[fp,fl,fk,fh]).contains r)))&&(([fp,fl,fk,fh].all (fun r=>(fl::[fp,fk,fh]).contains r))&&([fp,fk,fh].all (fun r=>(fh::[fp,fk]).contains r)))))&&((((((([fp,fk].all (fun r=>(fp::[fk]).contains r))&&(O (U 0x7c17828438048c518818a49449661a61c0207a2) yi fz Y Y))&&(O (U 0x6086c974b4940200e1163) so gx dv dn))&&((O (U 0x8008827c36867086495125944d589e120061) mf vp dv dn)&&(O (U 0x1817826037c864985a) iz iz dp dq)))&&((((O (U 0x74070168260344640738830915811975b8de89f8e1) tf iz dv dp)&&(O (U 0x64070168260334640738830971811911b7de89f8a1) nr iz dv dp))&&(g8 yd 12 14 dr))&&((g8 rq 12 14 du)&&(g8 ux 12 14 dn))))&&((((O (U 0x14810b5d45971202a3) se io dp dn)&&(O (U 0x1817826037c86491582d98da75b8e1) tj iz dp dq))&&(O (U vr) ty je dp dp))&&((O (U 0x2c02832441465cc58f5507527156d6) 954207800 xe Y Y)&&(O (U 0x6403411c23434c570640728810958b75245359445531971a31b) mu vz Y Y))))&&((((O (U 0x78330408680938a) 5368729605 1625 Y Y)&&((O (U 0x6406cc0cd) oe jl Y Y)&&(O (U 0xc27868488093123d4395) 13958696973 jq Y Y)))&&(O (U 0x3467c70486493cc84d0ce6cf6d2793014615) po lp Y Y))&&((O (U 0x2402812021833cc40d19811921a25b85e89f) 31138633565 vo Y Y)&&(O (U 0x80038108388640710979831981b) mh gy dz dq)))))&&(((((((O (U 0x7c18c28048857c78888ca80b44e4505d45d6) jc jc dz dp)&&(O (U 0x2c01c120218544634738830b5d28de) me ig dn dp))&&(O (U 0x1001414064473882982d939a89e8df) 55834791220 wu dt dq))&&((O (U 0x10040634738859289e) 23628177430 pa dt dq)&&(O (U 0x1001424063474485925d429e35f2e0) xh pa dt dq)))&&((((O (U 0x781602819) 5452595205 im dp dq)&&(O (U 0x10088128229881921a15e8df2e0) nj L5 dt dp))&&(O (U 0x3003414027867c7888312353114) 20401172499 rm Y Y))&&((O (U 0x40738830b11909a01d89f7a3) mh iy Y Y)&&(O (U 0x2c01c12824463474085d2594) 13315200 rm Y Y))))&&((((O (U 0x14244e5d419e1df2e02a2) sc vl Y Y)&&(O (U 0x58040288350c80f795) mg pw Y Y))&&(O (U s8) me ig Y Y))&&(([63,4032,fx,fj,fs,fp,fo,fh].all (fun r=>(fp::[63,4032,fx,fj,fs,fo,fh]).contains r))&&([63,4032,fx,fj,fs,fo,fh].all (fun r=>(fx::[63,4032,fj,fs,fo,fh]).contains r)))))&&(((([63,4032,fj,fs,fo,fh].all (fun r=>(fo::[63,4032,fj,fs,fh]).contains r))&&([63,4032,fj,fs,fh].all (fun r=>(fh::[63,4032,fj,fs]).contains r)))&&([63,4032,fj,fs].all (fun r=>(63::[4032,fj,fs]).contains r)))&&(([4032,fj,fs].all (fun r=>(4032::[fj,fs]).contains r))&&([fj,fs].all (fun r=>(fj::[fs]).contains r))))))&&((((((([fs].all (fun r=>(fs::[]).contains r))&&(O (U 0x28840e594) xg lk dr dr))&&(O (U aa9) 253821 245499 du du))&&((el.all (fun a=>dx.contains a))&&(du.all (fun a=>a==fl||el.contains a))))&&(((([fj,fl].all (fun r=>(fl::[fj]).contains r))&&(O (U uw) lf ix ed ea))&&(O (U 0x38850b3144973e0563) lq io dx dn))&&((O (U 0x5804022835cc44e2cf1505d4195) xi pw Y Y)&&(O (U 0x2402021832c414a3cc450) af4 aa5 Y Y))))&&((((O (U nz) lj lj dx dp)&&(dx.all (fun a=>a==63||ed.contains a)))&&([63,4032,fx,fj,fu].all (fun r=>(63::[4032,fx,fj,fu]).contains r)))&&(([63,4032,fx,fj,fu,fl,fk,fo,fh].all (fun r=>(fk::[63,4032,fx,fj,fu,fl,fo,fh]).contains r))&&([63,4032,fx,fj,fu,fl,fo,fh].all (fun r=>(fo::[63,4032,fx,fj,fu,fl,fh]).contains r)))))&&(((([63,4032,fx,fj,fu,fl,fh].all (fun r=>(fh::[63,4032,fx,fj,fu,fl]).contains r))&&(([63,4032,fx,fj,fu,fl].all (fun r=>(63::[4032,fx,fj,fu,fl]).contains r))&&([4032,fx,fj,fu,fl].all (fun r=>(fl::[4032,fx,fj,fu]).contains r))))&&([4032,fx,fj,fu].all (fun r=>(fu::[4032,fx,fj]).contains r)))&&(([4032,fx,fj].all (fun r=>(4032::[fx,fj]).contains r))&&(O (U 0x6c00c124454568608720a50b64c0cd0904d1752553516) 783813550 sc Y Y)))))=true:=by decide +kernel
lemma j4:((((((((d0 iy 4865394688 36574331264 kn 0 0 5 Xs)&&(d0 pw 5541905 2179084 gp 32 32 6 Xt))&&((d0 ug 37377 72 255 0 0 3 Xu)&&(d0 45771 37377 8394 kn 32 32 4 Xv)))&&((d0 mb 570427392 53955527808 oz 0 0 3 Wm)&&(d0 ym 704682496 46187815104 ft gh 0x8e38a18a0 7 Wn)))&&((d0 ab4 33296 66568 511 0 0 4 Wo)&&(d0 ng 34603008 67633536 255 0 0 4 Wp)))&&(((((d0 rj 35344 197672 kn 2080 2145 6 Wq)&&(d0 jl 33558529 16785410 511 0 0 3 Wr))&&((d0 jv St zm gp ic 0x218638e4 8 Ws)&&(d0 ju 4295000080 25769885708 oz 2080 2210 7 Wt)))&&((d0 ni 4865394704 54022636966 ke ic 0x238e28a2 10 Wu)&&(d0 kh 4304437248 42951917568 kn 2080 2210 7 Ww)))&&((d0 tp 4294967809 11811160526 0x7ffffff 2080 2145 6 Wz)&&(d0 si 704678416 268641450 ft gh 0x8a29228a2 9 Xb))))&&(((((d0 rv 4300476416 20401709056 gp iw 0x228a1 6 Ip)&&(d0 pg 4999649793 46254940654 gg 32 32 12 Is))&&((d0 ou vx 2228288 oz 0 0 5 It)&&(d0 ms vx 2760896 ia 32 32 6 Iu)))&&((d0 ry 12618240 2294784 kn 0 0 5 Iv)&&(d0 ky 680525824 69206016 255 0 0 4 Iw)))&&((d0 ug 37377 72 255 0 0 4 Ix)&&(d0 it aa0 1073741828 255 0 0 4 Iy))))&&(((((d0 rl 1347585 2113548 kn 32 33 5 Ja)&&(d0 gx 4304407040 42951770368 kn 32 34 6 Jb))&&((d0 sf 39441 197736 ia jp 0x861861 7 Jc)&&(d0 s4 37393 74954 gp 32 32 7 Jd)))&&((d0 mw 713330688 19537920 gp gz 0x218638e38e38e2 8 Je)&&(d0 rd ac8 84410854 ft gh 0x8a38a28e3 8 Jf)))&&((d0 vb 5009080320 45167042560 ft gw 0x8a28a4924862 9 Jg)&&(d0 mg 4300476433 18253692932 gp iw 0x208a2 7 Jh))))=true:=by decide +kernel
lemma j5:((((((((d0 sl ac4 69886336 gc ip 0x8618a2924924924 9 Ji)&&(d0 ac0 714379264 86663168 ld gh 0x8e39248a0 9 Jj))&&((d0 10226151 9701377 524774 gp 2080 2144 6 Jk)&&(d0 12516288 9738752 2777536 ld ic 0x228a1860 9 Jl)))&&((d0 mv ac3 86663616 fv ku wq 11 Jm)&&(d0 sn 679776256 19005440 oz 0 0 7 Jo)))&&((d0 ta 4493329 2162696 oz 32 32 4 Jr)&&(d0 pw 5541905 2179084 gp 2080 2209 7 Js)))&&(((((d0 vm 6161 206050 lm 32 32 6 Ju)&&(d0 ss 167772689 285213898 gp ic 0x208e38e0 7 Jv))&&((d0 ji ac9 285418722 gq ny aa7 9 Jw)&&(d0 oc 172265472 287907840 ia jp 0x8e28e1 8 Jy)))&&((d0 vv 717261312 271262848 gc iw 0x208e3 8 Ka)&&(d0 pa aa0 3221750214 lm 32 33 6 Kd)))&&((d0 lp 1348096 2646464 gp iw 0x218a0 6 Ke)&&(d0 jo 8690177 2228328 gp iw 0x22862 7 Kh))))&&(((((d0 px 8423936 2760874 lm 32 32 4 Km)&&(d0 s5 8423936 2760832 kn 0 0 5 Ko))&&((d0 ms vx 2760896 ia 32 34 8 Kp)&&(d0 xq 713067008 2760832 gp 32 32 5 Ks)))&&((d0 jo 8690177 2228328 gp gw 0x8618e38e38e3 8 Ky)&&(d0 zz 5509137 83268 ia 32 32 4 Lc)))&&((d0 lf 5542417 2180428 gc ip 0x8648e28a28a2862 8 Ld)&&(d0 ad2 173314065 355033102 gb 32 32 10 Lg))))&&(((((d0 mu ac6 ae2 gb gw 0x9259658618a0 10 Lh)&&(d0 xe 4493841 2163784 gp ic 0x218a2820 6 Lj))&&((d0 jv St zm gp gh 0x8618e38e3 8 Lr)&&(d0 pm 4875091969 37665374246 ft gz 0x238618a28a4922 8 Lv)))&&((d0 mq 13666832 2311468 ft gh 0x862922822 8 Lw)&&(d0 rd ac8 84410854 ft 2080 2146 8 Lz)))&&((d0 sl ac4 69886336 gc jp 0x8638a2 8 Ma)&&(d0 mv ac3 86663616 fv gu 0x218609258a3 10 Mb))))=true:=by decide +kernel
lemma j6:((((((((d0 zh 4464087040 11897692160 ft ja 0x218a48e3924924921 9 Mc)&&(d0 vf vx 46173659328 gq 32 32 9 Md))&&((d0 ks ko yo fy 32 32 10 Me)&&(d0 ks ko yo fy 32 32 10 Mf)))&&((d0 vk 4295004177 26843627532 gp iw 0x228a3 7 Mg)&&(d0 kr L8 yn fy gw 0x8a58a4925965 10 Mh)))&&((d0 kr L8 yn fy 32 32 10 Mi)&&(d0 rq 5009349120 46257562048 jx s7 s6 12 Mj)))&&(((((d0 jy 12585488 2098216 kn 2080 2210 7 Mk)&&(d0 ac5 580128768 84566016 ia ic 0x218e38e3 8 Mm))&&((d0 rp ri 51539608868 ia iw 0x228e3 8 Mo)&&(d0 sc 12851217 730338 ft 32 33 8 Mu)))&&((d0 tc 717228560 62548083882 fy gh 0x8608a28a3 10 Mv)&&(d0 vz 714344961 86508014 gb gh 0x8e3963823 9 Mx)))&&((d0 ae4 169083393 86507982 gq ic 0x228e38e2 9 Mz)&&(d0 sh 704682513 285418730 gb gh 0x8628a4862 11 Na))))&&(((((d0 lj 9738753 2244972 gc gh 0x8639248a0 9 Nd)&&(d0 tn 4434428416 26107446528 gp ic 0x228a2820 6 Ng))&&((d0 ad3 173048336 338257294 ib jp 0x8628a2 8 Nh)&&(d0 sy 34865153 84410822 lm 32 31 5 Ni)))&&((d0 7604061 5505553 2098508 ia 32 31 5 Nj)&&(d0 vm 6161 206050 lm 32 31 5 Nk)))&&((d0 xt 39059473 352847302 gq 2080 2080 6 Nl)&&(d0 ae0 39063569 352937414 ib ip 0x9249248628a28a2 8 Nm))))&&(((((d0 yj 4304703488 44025659392 ia 32 32 8 Nq)&&(d0 3461965 1348097 2113868 ia 2080 2080 6 Nx))&&((d0 af0 168071681 19407050 ld 2080 2080 7 Ny)&&(d0 ad6 172265489 287907850 gc 2080 2080 7 Nz)))&&((d0 zw 4456977 2098248 kn 32 31 3 Oa)&&(d0 ad7 172229137 287835338 ft gu 0x238e3820820 7 Ob)))&&((d0 7190235 4493841 2696394 ft iw iw 7 Oc)&&(d0 ad5 172266001 287909066 gb ja 0x259658618618a2820 9 Od))))=true:=by decide +kernel
lemma m9:(((((((d0 xy 169120257 86532558 fy 2080 2080 9 Oe)&&(d0 sy 34865153 84410822 lm 32 32 6 Of))&&(d0 ta 4493329 2162696 oz 32 32 5 Oj))&&((d0 rl 1347585 2113548 kn 32 32 5 Ok)&&(d0 vj ut 35433480548 ia iw 0x21861 7 Oy)))&&((((d0 yz 4334030848 20754030592 gq gh 0x8a2920922 9 Pb)&&((d0 ti 4304669185 44025512300 ft gz 0x249248a5962920 9 Pe)&&(d0 yg ac9 55046251746 km 32 32 10 Pn)))&&(d0 yk 4295006721 44023562604 gq iw 0x228a2 10 Pp))&&((d0 16244544 13933056 2311488 ld jp 0x8e3861 7 Pq)&&(d0 ya 4308900352 61205595456 gb gw 0x8e38e38a0925 10 Pr))))&&((((d0 ux 4308900369 61205595500 jx wp wo 12 Ps)&&(d0 aa3 12847121 525538 ia 2080 2080 5 Pu))&&(d0 vh 8687617 44025643048 gp 32 32 6 Qd))&&((d0 iz 4462739969 11895046606 ke 2080 2145 7 Qn)&&(d0 yd 717527552 63638807744 fq 32 32 12 Qq))))&&((((d0 mu ac6 ae2 gb 32 32 10 Qs)&&((d0 vo 4462776321 11895070734 gq gz 0x218628a2924924 8 Qu)&&(d0 L5 4328521729 3305111558 oz 2080 2080 5 Hn)))&&(d0 jg ri 53687616934 gq iw 0x228e3 8 Ho))&&((d0 245499 39441 206058 0x3fffffffffffff iw 0x21860 8 Hv)&&(d0 lj 9738753 2244972 gc iw 0x21822 8 Ib))))=true:=by decide +kernel
lemma c6:(((((((m6 gv ww uz ke)&&(m6 ij wv vn fy))&&(m6 gk rc s3 ft))&&((m6 iu xp xx iv)&&(m6 je 12884497 2294888 ft)))&&((((m6 iq wc wk gb)&&(m6 gj lg mo fv))&&(m6 ga ko md gc))&&((m6 ig ut yv gq)&&(m6 fz kd jk fq))))&&((((m6 gr uq th ft)&&(m6 ix ac7 ae3 gc))&&(m6 gm mr ow fv))&&((m6 gl nf mz fq)&&(m6 il wn wj ft))))&&((((m6 gi mm lh fy)&&((m6 gf pb np ft)&&(m6 c4 jd jt fm)))&&(m6 ik ur td ib))&&((m6 jc ri yh km)&&(m6 gn nm ma gg))))=true:=by decide +kernel
lemma f2:((((((((((c5 gv 32 33 9 Wv)&&(c5 gv 32 33 9 Wx))&&(c5 gv 32 33 9 Wy))&&(c5 gv gu 0x22924924922 9 Xa))&&((((c5 ij gz 0x269a18628a49a3 11 Xc)&&(c5 ij gu 0x238628a4926 11 Xd))&&(c5 ij ip 0x9a18648a2924924 11 Iq))&&(c5 ij ny aa8 11 Ir)))&&((((c5 gk ll 0x8a49249249249248e2 9 Iz)&&(c5 iu 32 32 12 Jn))&&(c5 gk 32 33 9 Jp))&&(c5 gk 32 32 9 Jq)))&&((((c5 gk gu 0x219249248e3 9 Jt)&&(c5 je ip 0x9229238e4924921 9 Jx))&&(c5 iq 32 33 10 Jz))&&(c5 iq gh 0x8e1964922 10 Kb)))&&(((((((c5 iq gh 0x963865965 10 Kc)&&(c5 iq jf af7 10 Kf))&&(c5 iu ja 0x258628a49e79e68a5 12 Kg))&&(c5 gj gh zn 10 Ki))&&((((c5 gj 32 32 10 Kj)&&(c5 gj gh zn 10 Kk))&&(c5 gj 32 32 10 Kl))&&(c5 gj gu 0x238e38e4964 10 Kn)))&&((((c5 gk 32 32 9 Kq)&&(c5 gk 32 32 9 Kr))&&(c5 gk gw 0x8648e38e38e2 9 Kt))&&(c5 gj 32 32 10 Ku)))&&((((c5 gj 32 32 10 Kv)&&(c5 gj 32 32 10 Kw))&&(c5 gj 32 32 10 Kx))&&(c5 gj 32 33 10 Kz))))&&(((((((c5 gj gh 0x8a28e3965 10 La)&&(c5 gj 32 33 10 Lb))&&(c5 gk gz 0x218628a28a28a2 8 Le))&&(c5 gj mt zr 10 Lf))&&((((c5 iu ja 0x259618618a29e7866 12 Li)&&(c5 iu jw uv 12 Lk))&&(c5 ga 32 33 9 Ll))&&(c5 ga 32 32 9 Lm)))&&((((c5 ga ja 0x229249249249248e2 9 Ln)&&(c5 ga 32 32 9 Lo))&&(c5 ga gw 0x8a49249248e1 9 Lp))&&(c5 ga jp 0x8228a2 9 Lq)))&&((((c5 ga gh 0x8218a2924 9 Ls)&&(c5 ga 32 32 9 Lt))&&(c5 ga ll 0x8638e39249238e2863 9 Lu))&&(c5 iq 2080 2080 9 Lx))))&&(((((((c5 ig iw 0x218e3 8 Ly)&&(c5 fz ic 0x249628a5 12 Ml))&&(c5 gr 32 32 9 Mn))&&(c5 gr 32 32 9 Mp))&&((((c5 gr 32 33 9 Mq)&&(c5 gr gh zo 9 Mr))&&(c5 gr gu 0x238e2924924 9 Ms))&&(c5 ix gh 0x8a28a28a2 9 Mt)))&&((((c5 fz gz 0x238628a29659e2 12 Mw)&&(c5 fz ku wr 12 My))&&(c5 ix gh 0x8a59638e2 10 Nb))&&(c5 je gu 0x228a49238e0 9 Nc)))&&((((c5 gm jf af8 11 Nf)&&(c5 gl ln xj 11 Nn))&&(c5 gl 32 33 11 No))&&(c5 gl 32 33 11 Np))))=true:=by decide +kernel
lemma f3:((((((((((c5 il 32 32 9 Nr)&&(c5 il ic 0x238e28a4 9 Ns))&&(c5 il jp 0x8e28a2 9 Nt))&&(c5 il 32 33 9 Nu))&&((((c5 il gu 0x248e49248a2 9 Nv)&&(c5 gl 2080 2145 11 Nw))&&(c5 gl jf af5 11 Og))&&(c5 gl mt zq 11 Oh)))&&((((c5 gl 32 33 11 Oi)&&(c5 gl oh ab2 11 Ol))&&(c5 gl 32 33 11 Om))&&(c5 gl ic 0x249228a3 11 On)))&&((((c5 gl xd wz 11 Oo)&&(c5 gi 2080 2080 10 Op))&&(c5 gi 2080 2145 10 Oq))&&(c5 gi 2080 2080 10 Os)))&&(((((((c5 gi 32 32 10 Ot)&&(c5 gf 32 32 9 Ou))&&(c5 gf 32 32 9 Ov))&&(c5 gf 32 32 9 Ow))&&((((c5 gf 32 32 9 Ox)&&(c5 gf gu 0x218e38e4921 9 Oz))&&(c5 gi 32 32 10 Pa))&&(c5 gi 32 32 10 Pc)))&&((((c5 gf 32 33 9 Pd)&&(c5 gf 32 33 9 Pf))&&(c5 gf gh zo 9 Pg))&&(c5 gi 32 32 10 Ph)))&&((((c5 gi 32 32 10 Pi)&&(c5 gi 32 32 10 Pj))&&(c5 gi ln xk 10 Pk))&&(c5 c4 gw 0x9249259638a4 14 Pl))))&&(((((((c5 ix jp 0x8638e3 9 Pm)&&(c5 c4 gw 0x9658e4924922 14 Po))&&(c5 c4 gu 0x24924922965 14 Pt))&&(c5 fz pp af3 11 Pv))&&((((c5 fz 32 33 11 Pw)&&(c5 fz 32 34 11 Px))&&(c5 fz gw 0x863962965922 11 Py))&&(c5 fz 2080 2145 11 Pz)))&&((((c5 fz 32 32 11 Qa)&&(c5 fz 32 33 11 Qb))&&(c5 ik 2080 2080 9 Qc))&&(c5 ig ic 0x218638e0 8 Qe)))&&((((c5 ik 2080 2080 9 Qf)&&(c5 ig iw 0x228a2 7 Qg))&&(c5 ik jp 0x8a18a0 9 Qh))&&(c5 ik 32 31 9 Qi))))&&(((((((c5 ik oh ab3 9 Qj)&&(c5 fz gu 0x26924862965 11 Qk))&&(c5 fz 32 33 11 Ql))&&(c5 fz ic 0x269248a2 11 Qm))&&((((c5 fz jw uu 11 Qo)&&(c5 c4 gw 0x9249259e78a5 14 Qp))&&(c5 je ip 0x8a28e3924924921 9 Qr))&&(c5 c4 pp af2 14 Qt)))&&((((c5 jc 32 32 9 Qv)&&(c5 gn 2080 2083 10 Hh))&&(c5 jc 32 32 9 Hi))&&(c5 gn 2080 2082 10 Hj)))&&((((c5 gn 2080 2147 10 Hk)&&(c5 gn 2080 2081 10 Hl))&&(c5 gn 32 35 10 Hm))&&(c5 jc jp 0x8228a2 9 Hp))))=true:=by decide +kernel
lemma p5:(((((((c5 gn 32 32 10 Hq)&&(c5 gn 32 33 10 Hr))&&(c5 gn jf af6 10 Hs))&&(c5 gn gh 0x8a28a28e4 10 Ht))&&((((c5 gm 2080 2145 10 Hu)&&(c5 gm jp 0x8a18e5 10 Hw))&&(c5 gm 32 32 10 Hx))&&(c5 gm 2080 2080 10 Hy)))&&((((c5 gm 32 33 10 Hz)&&(c5 gm 32 32 10 Ia))&&(c5 gm ll 0x8e18628e3925924921 10 Ic))&&(c5 gm 32 32 10 Id)))&&((((c5 gm 32 32 10 Ie)&&(c5 gm 32 32 10 If))&&(c5 gm 32 32 10 Ig))&&((c5 gm gz 0x249249248a4862 10 Ih)&&(c5 c4 fw og 14 Ii))))=true:=by decide +kernel
lemma q8:(((((((a8 iy 4865394688 36574331264 kn 0 0 5 [] Xs Y)&&(a8 pw 5541905 2179084 gp 32 32 6 [] Xt Y))&&(a8 ug 37377 72 255 0 0 3 [] Xu Y))&&(a8 45771 37377 8394 kn 32 32 4 [] Xv Y))&&((((a8 mb 570427392 53955527808 oz 0 0 3 [] Wm Y)&&(a8 ym 704682496 46187815104 ft gh 0x8e38a18a0 7 [] Wn Y))&&(a8 ab4 33296 66568 511 0 0 4 [] Wo dp))&&(a8 ng 34603008 67633536 255 0 0 4 [] Wp dv)))&&((((a8 rj 35344 197672 kn 2080 2145 6 [] Wq dp)&&(a8 jl 33558529 16785410 511 0 0 3 [] Wr Y))&&(a8 ju 4295000080 25769885708 oz 2080 2210 7 [] Wt ea))&&(a8 gv ww uz ke 32 33 9 [fl] Wv ee)))&&((((a8 kh 4304437248 42951917568 kn 2080 2210 7 [] Ww ej)&&(a8 gv ww uz ke 32 33 9 [fu,fl] Wx ei))&&(a8 gv ww uz ke 32 33 9 [fu,fl,fh] Wy eh))&&(a8 tp 4294967809 11811160526 0x7ffffff 2080 2145 6 [] Wz dp)))=true:=by decide +kernel
lemma q9:(((((((a8 si 704678416 268641450 ft gh 0x8a29228a2 9 [] Xb dp)&&(a8 ij wv vn fy gu 0x238628a4926 11 [63] Xd ec))&&(a8 rv 4300476416 20401709056 gp iw 0x228a1 6 [] Ip dy))&&(a8 pg 4999649793 46254940654 gg 32 32 12 [] Is dz))&&((((a8 ou vx 2228288 oz 0 0 5 [] It Y)&&(a8 ms vx 2760896 ia 32 32 6 [] Iu Y))&&(a8 ry 12618240 2294784 kn 0 0 5 [] Iv Y))&&(a8 ky 680525824 69206016 255 0 0 4 [] Iw dv)))&&((((a8 ug 37377 72 255 0 0 4 [] Ix dp)&&(a8 it aa0 1073741828 255 0 0 4 [] Iy dq))&&(a8 rl 1347585 2113548 kn 32 33 5 [] Ja dq))&&(a8 gx 4304407040 42951770368 kn 32 34 6 [] Jb dn)))&&((((a8 sf 39441 197736 ia jp 0x861861 7 [] Jc Y)&&(a8 s4 37393 74954 gp 32 32 7 [] Jd dp))&&(a8 rd ac8 84410854 ft gh 0x8a38a28e3 8 [] Jf dr))&&(a8 vb 5009080320 45167042560 ft gw 0x8a28a4924862 9 [] Jg dx)))=true:=by decide +kernel
lemma r0:(((((((a8 mg 4300476433 18253692932 gp iw 0x208a2 7 [] Jh dx)&&(a8 sl ac4 69886336 gc ip 0x8618a2924924924 9 [] Ji dr))&&(a8 ac0 714379264 86663168 ld gh 0x8e39248a0 9 [] Jj dr))&&(a8 10226151 9701377 524774 gp 2080 2144 6 [] Jk dr))&&((((a8 iu xp xx iv 32 32 12 [] Jn ef)&&(a8 sn 679776256 19005440 oz 0 0 7 [] Jo ef))&&(a8 gk rc s3 ft 32 33 9 [fj] Jp ey))&&(a8 gk rc s3 ft 32 32 9 [] Jq dv)))&&((((a8 ta 4493329 2162696 oz 32 32 4 [] Jr Y)&&(a8 pw 5541905 2179084 gp 2080 2209 7 [] Js dq))&&(a8 vm 6161 206050 lm 32 32 6 [] Ju dp))&&(a8 ss 167772689 285213898 gp ic 0x208e38e0 7 [] Jv dp)))&&((((a8 oc 172265472 287907840 ia jp 0x8e28e1 8 [] Jy ea)&&(a8 iq wc wk gb 32 33 10 [] Jz ek))&&(a8 vv 717261312 271262848 gc iw 0x208e3 8 [] Ka ds))&&(a8 iq wc wk gb gh 0x8e1964922 10 [63] Kb fb)))=true:=by decide +kernel
lemma r3:(((((((a8 pa aa0 3221750214 lm 32 33 6 [] Kd dq)&&(a8 lp 1348096 2646464 gp iw 0x218a0 6 [] Ke Y))&&(a8 iu xp xx iv ja 0x258628a49e79e68a5 12 [fj] Kg ei))&&(a8 jo 8690177 2228328 gp iw 0x22862 7 [] Kh dp))&&((((a8 gj lg mo fv gh zn 10 [] Ki ek)&&(a8 gj lg mo fv 32 32 10 [63] Kj ds))&&(a8 gj lg mo fv gh zn 10 [fh] Kk eo))&&(a8 gj lg mo fv 32 32 10 [63,fh] Kl dw)))&&((((a8 px 8423936 2760874 lm 32 32 4 [] Km Y)&&(a8 s5 8423936 2760832 kn 0 0 5 [] Ko eb))&&(a8 gk rc s3 ft 32 32 9 [fj,fr] Kq en))&&(a8 gk rc s3 ft 32 32 9 [fx,fj,fr] Kr eb)))&&((((a8 xq 713067008 2760832 gp 32 32 5 [] Ks Y)&&(a8 gj lg mo fv 32 32 10 [63,fk,fh] Ku dy))&&(a8 gj lg mo fv 32 32 10 [fp,fk,fh] Kv dv))&&(a8 gj lg mo fv 32 32 10 [fr,fp,fk,fh] Kw dr)))=true:=by decide +kernel
lemma r4:(((((((a8 gj lg mo fv 32 32 10 [fj,fr,fp,fk,fh] Kx du)&&(a8 jo 8690177 2228328 gp gw 0x8618e38e38e3 8 [] Ky dn))&&(a8 gj lg mo fv 32 33 10 [fx,fj,fr,fp,fk,fh] Kz dn))&&(a8 gj lg mo fv gh 0x8a28e3965 10 [4032,fx,fj,fr,fp,fk,fh] La dp))&&((((a8 gj lg mo fv 32 33 10 [63,4032,fx,fj,fr,fp,fk,fh] Lb dq)&&(a8 zz 5509137 83268 ia 32 32 4 [] Lc Y))&&(a8 ad2 173314065 355033102 gb 32 32 10 [] Lg dt))&&(a8 mu ac6 ae2 gb gw 0x9259658618a0 10 [] Lh ds)))&&((((a8 iu xp xx iv ja 0x259618618a29e7866 12 [4032,fj] Li ek)&&(a8 xe 4493841 2163784 gp ic 0x218a2820 6 [] Lj Y))&&(a8 ga ko md gc 32 33 9 [] Ll em))&&(a8 ga ko md gc 32 32 9 [] Lm dz)))&&((((a8 ga ko md gc 32 32 9 [4032,fx,fs] Lo ef)&&(a8 ga ko md gc jp 0x8228a2 9 [] Lq dw))&&(a8 jv St zm gp gh 0x8618e38e3 8 [] Lr dx))&&(a8 ga ko md gc gh 0x8218a2924 9 [] Ls dx)))=true:=by decide +kernel
lemma y0:(((((a8 ga ko md gc 32 32 9 [] Lt dr)&&(a8 mq 13666832 2311468 ft gh 0x862922822 8 [] Lw Y))&&((a8 iq wc wk gb 2080 2080 9 [] Lx Y)&&((a8 ig ut yv gq iw 0x218e3 8 [] Ly dp)&&(a8 rd ac8 84410854 ft 2080 2146 8 [] Lz dp))))&&((a8 sl ac4 69886336 gc jp 0x8638a2 8 [] Ma du)&&((a8 mv ac3 86663616 fv gu 0x218609258a3 10 [] Mb du)&&(a8 vf vx 46173659328 gq 32 32 9 [] Md eb))))&&((a8 ks ko yo fy 32 32 10 [] Me eb)&&((a8 ks ko yo fy 32 32 10 [fp] Mf dn)&&(a8 vk 4295004177 26843627532 gp iw 0x228a3 7 [] Mg dq))))=true:=by decide +kernel
lemma r5:(((((((a8 kr L8 yn fy gw 0x8a58a4925965 10 [] Mh ej)&&(a8 kr L8 yn fy 32 32 10 [fk] Mi du))&&(a8 jy 12585488 2098216 kn 2080 2210 7 [] Mk eh))&&(a8 fz kd jk fq ic 0x249628a5 12 [] Ml eh))&&((((a8 ac5 580128768 84566016 ia ic 0x218e38e3 8 [] Mm fc)&&(a8 gr uq th ft 32 32 9 [] Mn er))&&(a8 rp ri 51539608868 ia iw 0x228e3 8 [] Mo eg))&&(a8 gr uq th ft 32 32 9 [63] Mp ez)))&&((((a8 gr uq th ft 32 33 9 [63,fj] Mq fa)&&(a8 gr uq th ft gh zo 9 [63,fj,fs] Mr es))&&(a8 ix ac7 ae3 gc gh 0x8a28a28a2 9 [] Mt dv))&&(a8 sc 12851217 730338 ft 32 33 8 [] Mu dn)))&&((((a8 tc 717228560 62548083882 fy gh 0x8608a28a3 10 [] Mv dt)&&(a8 fz kd jk fq gz 0x238628a29659e2 12 [4032] Mw er))&&(a8 vz 714344961 86508014 gb gh 0x8e3963823 9 [] Mx Y))&&(a8 sh 704682513 285418730 gb gh 0x8628a4862 11 [] Na ea)))=true:=by decide +kernel
lemma r6:(((((((a8 ix ac7 ae3 gc gh 0x8a59638e2 10 [] Nb ec)&&(a8 je 12884497 2294888 ft gu 0x228a49238e0 9 [] Nc dn))&&(a8 lj 9738753 2244972 gc gh 0x8639248a0 9 [] Nd dn))&&(a8 tn 4434428416 26107446528 gp ic 0x228a2820 6 [] Ng Y))&&((((a8 ad3 173048336 338257294 ib jp 0x8628a2 8 [] Nh Y)&&(a8 sy 34865153 84410822 lm 32 31 5 [] Ni Y))&&(a8 7604061 5505553 2098508 ia 32 31 5 [] Nj Y))&&(a8 vm 6161 206050 lm 32 31 5 [] Nk Y)))&&((((a8 xt 39059473 352847302 gq 2080 2080 6 [] Nl Y)&&(a8 ae0 39063569 352937414 ib ip 0x9249248628a28a2 8 [] Nm Y))&&(a8 gl nf mz fq 32 33 11 [4032] No dy))&&(a8 gl nf mz fq 32 33 11 [4032,fp] Np dt)))&&((((a8 yj 4304703488 44025659392 ia 32 32 8 [] Nq el)&&(a8 il wn wj ft 32 32 9 [] Nr et))&&(a8 il wn wj ft ic 0x238e28a4 9 [fu] Ns ep))&&(a8 il wn wj ft jp 0x8e28a2 9 [fu,fk] Nt es)))=true:=by decide +kernel
lemma r7:(((((((a8 il wn wj ft 32 33 9 [fu,fk,fo] Nu ec)&&(a8 il wn wj ft gu 0x248e49248a2 9 [fu,fp,fk,fo] Nv dv))&&(a8 gl nf mz fq 2080 2145 11 [4032,fp,fo] Nw dv))&&(a8 3461965 1348097 2113868 ia 2080 2080 6 [] Nx Y))&&((((a8 af0 168071681 19407050 ld 2080 2080 7 [] Ny Y)&&(a8 ad6 172265489 287907850 gc 2080 2080 7 [] Nz Y))&&(a8 zw 4456977 2098248 kn 32 31 3 [] Oa Y))&&(a8 ad7 172229137 287835338 ft gu 0x238e3820820 7 [] Ob Y)))&&((((a8 7190235 4493841 2696394 ft iw iw 7 [] Oc Y)&&(a8 ad5 172266001 287909066 gb ja 0x259658618618a2820 9 [] Od Y))&&(a8 xy 169120257 86532558 fy 2080 2080 9 [] Oe Y))&&(a8 sy 34865153 84410822 lm 32 32 6 [] Of dp)))&&((((a8 gl nf mz fq 32 33 11 [63,4032,fr,fp,fl,fo] Oi dr)&&(a8 ta 4493329 2162696 oz 32 32 5 [] Oj du))&&(a8 rl 1347585 2113548 kn 32 32 5 [] Ok du))&&(a8 gl nf mz fq 32 33 11 [63,4032,fx,fj,fr,fp,fl,fo] Om dw)))=true:=by decide +kernel
lemma r8:(((((((a8 gi mm lh fy 2080 2080 10 [] Op dx)&&(a8 gi mm lh fy 2080 2145 10 [fl] Oq dw))&&(a8 gi mm lh fy 2080 2080 10 [fl,fk] Os dt))&&(a8 gi mm lh fy 32 32 10 [fl,fk,fo] Ot dp))&&((((a8 gf pb np ft 32 32 9 [] Ou ex)&&(a8 gf pb np ft 32 32 9 [fu] Ov eg))&&(a8 gf pb np ft 32 32 9 [fu,fl] Ow ef))&&(a8 gf pb np ft 32 32 9 [fu,fl,fh] Ox ev)))&&((((a8 vj ut 35433480548 ia iw 0x21861 7 [] Oy dr)&&(a8 gi mm lh fy 32 32 10 [63,fl,fk,fo] Pa dr))&&(a8 yz 4334030848 20754030592 gq gh 0x8a2920922 9 [] Pb dv))&&(a8 gi mm lh fy 32 32 10 [63,fj,fl,fk,fo] Pc du)))&&((((a8 gf pb np ft 32 33 9 [fj] Pd em)&&(a8 ti 4304669185 44025512300 ft gz 0x249248a5962920 9 [] Pe dn))&&(a8 gf pb np ft 32 33 9 [fx,fj,fr] Pf ew))&&(a8 gi mm lh fy 32 32 10 [63,fx,fj,fl,fk,fo] Ph ds)))=true:=by decide +kernel
lemma q3:(((((((a8 gi mm lh fy 32 32 10 [63,fx,fj,fl,fk,fo,fh] Pi dz)&&(a8 gi mm lh fy 32 32 10 [63,fx,fj,fs,fl,fk,fo,fh] Pj dn))&&(a8 yg ac9 55046251746 km 32 32 10 [] Pn ea))&&(a8 yk 4295006721 44023562604 gq iw 0x228a2 10 [] Pp ee))&&((((a8 16244544 13933056 2311488 ld jp 0x8e3861 7 [] Pq Y)&&(a8 aa3 12847121 525538 ia 2080 2080 5 [] Pu Y))&&(a8 fz kd jk fq 32 33 11 [fk] Pw eb))&&(a8 fz kd jk fq 32 34 11 [4032,fk] Px dy)))&&((((a8 fz kd jk fq 2080 2145 11 [fp,fk,fh] Pz dx)&&(a8 fz kd jk fq 32 32 11 [fp,fl,fk,fh] Qa dt))&&(a8 fz kd jk fq 32 33 11 [fp,fl,fk,fo,fh] Qb dn))&&(a8 ik ur td ib 2080 2080 9 [] Qc dp)))&&((((a8 vh 8687617 44025643048 gp 32 32 6 [] Qd dq)&&(a8 ig ut yv gq ic 0x218638e0 8 [] Qe dr))&&(a8 ik ur td ib 2080 2080 9 [63] Qf dr))&&(a8 ig ut yv gq iw 0x228a2 7 [] Qg Y)))=true:=by decide +kernel
lemma q4:(((((((a8 ik ur td ib jp 0x8a18a0 9 [63,fj] Qh dz)&&(a8 ik ur td ib 32 31 9 [63,fj,fs] Qi dn))&&(a8 fz kd jk fq gu 0x26924862965 11 [4032,fp,fl,fk,fo,fh] Qk dp))&&(a8 fz kd jk fq 32 33 11 [63,4032,fp,fl,fk,fo,fh] Ql dr))&&((((a8 iz 4462739969 11895046606 ke 2080 2145 7 [] Qn Y)&&(a8 yd 717527552 63638807744 fq 32 32 12 [] Qq dr))&&(a8 mu ac6 ae2 gb 32 32 10 [] Qs dp))&&(a8 jc ri yh km 32 32 9 [] Qv dp)))&&((((a8 gn nm ma gg 2080 2083 10 [] Hh dz)&&(a8 jc ri yh km 32 32 9 [] Hi dr))&&(a8 gn nm ma gg 2080 2082 10 [fs] Hj dr))&&(a8 gn nm ma gg 2080 2147 10 [fj,fs] Hk dn)))&&((((a8 gn nm ma gg 2080 2081 10 [4032,fj,fs] Hl dp)&&(a8 gn nm ma gg 32 35 10 [63,4032,fj,fs] Hm ds))&&(a8 L5 4328521729 3305111558 oz 2080 2080 5 [] Hn dp))&&(a8 jg ri 53687616934 gq iw 0x228e3 8 [] Ho dt)))=true:=by decide +kernel
lemma q5:(((((((a8 jc ri yh km jp 0x8228a2 9 [] Hp dt)&&(a8 gn nm ma gg 32 32 10 [63,4032,fj,fs,fh] Hq dt))&&(a8 gn nm ma gg 32 33 10 [63,4032,fj,fs,fo,fh] Hr du))&&(a8 gn nm ma gg gh 0x8a28a28e4 10 [63,4032,fx,fj,fs,fp,fo,fh] Ht Y))&&((((a8 gm mr ow fv 2080 2145 10 [] Hu dr)&&(a8 245499 39441 206058 0x3fffffffffffff iw 0x21860 8 [] Hv du))&&(a8 gm mr ow fv jp 0x8a18e5 10 [fj] Hw el))&&(a8 gm mr ow fv 32 32 10 [fj,fl] Hx du)))&&((((a8 gm mr ow fv 2080 2080 10 [fx,fj] Hy dn)&&(a8 gm mr ow fv 32 33 10 [4032,fx,fj] Hz dq))&&(a8 gm mr ow fv 32 32 10 [4032,fx,fj,fu] Ia ed))&&(a8 lj 9738753 2244972 gc iw 0x21822 8 [] Ib dp)))&&((((a8 gm mr ow fv 32 32 10 [4032,fx,fj,fu,fl] Id dp)&&(a8 gm mr ow fv 32 32 10 [63,4032,fx,fj,fu,fl] Ie ds))&&(a8 gm mr ow fv 32 32 10 [63,4032,fx,fj,fu,fl,fh] If dt))&&(a8 gm mr ow fv 32 32 10 [63,4032,fx,fj,fu,fl,fo,fh] Ig dw)))=true:=by decide +kernel
lemma s0:a6 iy 5:=i0 (X (I (I j4))) a7 (I (I q8))
lemma s1:a6 jn 5:=a9 (V (X (I (I (I b6)))) (a3 s0))
lemma g0:a6 jb 5:=a9 (V (N (I (I (I b6)))) (a3 s1))
lemma p0:a6 jq 5:=a9 (V (X (H (I (I b6)))) (a3 g0))
lemma E3:a6 nh 5:=a9 (V (N (H (I (I b6)))) (a3 p0))
lemma Y6:a6 pw 6:=i0 (N (I (I j4))) (E E3 a7) (H (I q8))
lemma Xw:a6 pf 6:=a9 (V (X (G (I (I b6)))) (a3 Y6))
lemma Xx:a6 ug 3:=i0 (X (H (I j4))) a7 (G (I q8))
lemma Xy:a6 45771 4:=i0 (N (H (I j4))) (E Xx a7) (F (I q8))
lemma Fg:a6 54093 4:=a9 (V (N (G (I (I b6)))) (a3 Xy))
lemma I5:a6 pl 4:=a9 (V (X (F (I (I b6)))) (a3 Fg))
lemma P5:a6 kz 5:=a9 (V (N (F (I (I b6)))) (a3 s0))
lemma P6:a6 mx 5:=a9 (V (X (I (H (I b6)))) (a3 P5))
lemma D9:a6 mb 3:=i0 (X (G (I j4))) a7 (I (H q8))
lemma Ew:a6 vl 7:=a9 (V (X (G (H (I b6)))) (a3 (i0 (N (G (I j4))) (E Xw (E I5 (E P6 (E (a9 (V (N (I (H (I b6)))) (a3 I5))) (E (a9 (V (X (H (H (I b6)))) (a3 D9))) (E (a9 (V (N (H (H (I b6)))) (a3 D9))) a7)))))) (H (H q8)))))
lemma P7:Z ab4 dp 4:=d9 (X (F (I j4))) a7 (G (H q8))
lemma I6:Z oe dq 4:=V (N (G (H (I b6)))) P7
lemma Xe:Z sv dy 4:=V (X (F (H (I b6)))) I6
lemma P8:Z ng dv 4:=d9 (N (F (I j4))) a7 (F (H q8))
lemma E0:Z py dp 4:=V (N (F (H (I b6)))) P8
lemma A0:Z rk dp 4:=V (X (I (G (I b6)))) E0
lemma I7:Z rj dp 6:=d9 (X (I (H j4))) (E A0 (E P7 a7)) (I (G q8))
lemma p7:Z gy dq 6:=V (N (I (G (I b6)))) I7
lemma u4:Z ii dn 6:=V (X (H (G (I b6)))) p7
lemma C1:Z jr ds 6:=V (N (H (G (I b6)))) u4
lemma Xf:Z js dy 6:=V (X (G (G (I b6)))) C1
lemma o5:a6 jl 3:=i0 (N (I (H j4))) a7 (H (G q8))
lemma I8:a6 pk 3:=a9 (V (N (G (G (I b6)))) (a3 o5))
lemma Xg:a6 zi 3:=a9 (V (X (F (G (I b6)))) (a3 I8))
lemma C2:Z kv dp 6:=V (N (I (F (I b6)))) I7
lemma q36:a8 jv St zm gp ic 0x218638e4 8 [] Ws dz=true:=by decide +kernel
lemma I9:Z ra dy 8:=V (X (G (F (I b6)))) (d9 (X (H (H j4))) (E (a5 4063 Xg) (E (V (N (F (G (I b6)))) A0) (E (V (X (I (F (I b6)))) E0) (E (V (X (H (F (I b6)))) C2) (E (V (N (H (F (I b6)))) C2) a7))))) q36)
lemma P9:Z mf dy 8:=V (N (G (F (I b6)))) I9
lemma l8:Z im dq 4:=V (X (F (F (I b6)))) A0
lemma u5:Z jh dn 4:=V (N (F (F (I b6)))) l8
lemma E1:Z 2275 ds 4:=V (X (I (I (H b6)))) u5
lemma y3:Z ju ea 7:=d9 (N (H (H j4))) (E (b7 (N (H (I (H b6)))) (V (N (I (I (H b6)))) E1)) (E (b7 (X (G (I (H b6)))) (V (X (H (I (H b6)))) E1)) a7)) (G (G q8))
lemma Q0:Z kc dp 6:=V (X (I (H (H b6)))) C2
lemma q37:a8 ni 4865394704 54022636966 ke ic 0x238e28a2 10 [] Wu ed=true:=by decide +kernel
lemma Ex:Z ni ed 10:=d9 (X (G (H j4))) (E (V (N (G (I (H b6)))) y3) (E (V (X (F (I (H b6)))) y3) (E (V (N (F (I (H b6)))) y3) (E (b7 (X (H (H (H b6)))) Q0) (E (b7 (N (H (H (H b6)))) (V (N (I (H (H b6)))) p7)) a7))))) q37
lemma Xh:Z gv fd 10:=V (X (G (H (H b6)))) Ex
lemma q3p:a4 gv fd 9 []:=q6 [] (q3J (by decide) (Xh))
lemma Xi:Z yq du 4:=V (X (F (H (H b6)))) l8
lemma Xj:Z yl dw 4:=V (N (F (H (H b6)))) u5
lemma Ey:Z kh ej 7:=d9 (N (G (H j4))) (E (b7 (X (I (G (H b6)))) Xi) (E (b7 (N (I (G (H b6)))) Xj) a7)) (I (F q8))
lemma Ez:Z tp dp 6:=d9 (X (F (H j4))) (E (V (X (G (G (H b6)))) A0) (E (V (N (G (G (H b6)))) l8) a7)) (F (F q8))
lemma Fa:Z wu dq 6:=V (X (F (G (H b6)))) Ez
lemma Fb:Z uy dn 6:=V (N (F (G (H b6)))) Fa
lemma Q1:Z sd dn 4:=V (X (I (F (H b6)))) I6
lemma Xk:Z yx dn 4:=V (X (H (F (H b6)))) E1
lemma Xl:Z rk dn 4:=V (N (H (F (H b6)))) u5
lemma Xm:Z yw dn 4:=V (N (G (F (H b6)))) u5
lemma Y2:Z jr dn 6:=V (X (F (F (H b6)))) C1
lemma q38:a8 gv ww uz ke gu 0x22924924922 9 [fu,fl,fo,fh] Xa dn=true:=by decide +kernel
lemma E2:Z gv dn 9:=n3 (d7 fl (N (G (I (G b6)))) q3p (d6 (X (F (I (G b6)))) (d7 fu (N (H (I (G b6)))) (d5 (c7 (I (I c6)) (I (I (I f2)))) (E (V (N (G (H (H b6)))) y3) a7) (F (G q8))) (d6 (X (G (I (G b6)))) (d7 fh (N (I (I (G b6)))) (d5 (c7 (I (I c6)) (H (I (I f2)))) (E (V (X (H (G (H b6)))) Ey) a7) (H (F q8))) (d6 (X (H (I (G b6)))) (d7 fo (N (F (F (H b6)))) (d5 (c7 (I (I c6)) (G (I (I f2)))) (E (V (N (H (G (H b6)))) y3) a7) (G (F q8))) (d6 (X (I (I (G b6)))) (d5 (c7 (I (I c6)) (F (I (I f2)))) (E Fb (E (V (N (I (F (H b6)))) Q1) (E Xk (E Xl (E (V (X (G (F (H b6)))) u5) (E Xm (E Y2 a7))))))) q38)))))))))
lemma Y3:Z nr dy 9:=V (N (F (I (G b6)))) E2
lemma Q2:Z kl dp 6:=V (X (I (H (G b6)))) C2
lemma Fc:Z xo dp 4:=V (N (I (H (G b6)))) P7
lemma Xn:Z si dp 9:=d9 (N (F (H j4))) (E Q0 (E Q2 (E I7 (E Fc (E C2 (E (V (X (H (H (G b6)))) C2) a7)))))) (I (I q9))
lemma Y4:Z wi dy 9:=V (N (H (H (G b6)))) Xn
lemma Xo:Z aa2 dp 4:=V (X (G (H (G b6)))) l8
lemma Xp:Z ae1 dp 4:=V (N (G (H (G b6)))) E0
lemma q39:a8 ij wv vn fy gz 0x269a18628a49a3 11 [] Xc eu=true:=by decide +kernel
lemma Fd:Z xv dy 4:=V (X (I (G (G b6)))) I6
lemma Fe:Z jb dy 6:=V (N (I (G (G b6)))) p7
lemma Xq:Z my dy 6:=V (X (H (G (G b6)))) C2
lemma Ff:Z jj ec 7:=V (N (H (G (G b6)))) Ey
lemma A3:a6 ml 4:=a9 (V (N (G (G (G b6)))) (a3 Fg))
lemma Xr:a6 L7 4:=a9 (V (X (F (G (G b6)))) (a3 A3))
lemma y8:a6 rm 3:=a9 (V (N (F (G (G b6)))) (a3 D9))
lemma U5:Z rv dy 6:=d9 (X (I (G j4))) (E (a5 3967 Xr) (E (a5 3967 (a9 (V (X (I (F (G b6)))) (a3 y8)))) (E (a5 3967 (a9 (V (N (I (F (G b6)))) (a3 y8)))) a7))) (G (I q9))
lemma Qw:Z lz dy 6:=V (X (H (F (G b6)))) C1
lemma Qx:Z jj dy 6:=V (N (H (F (G b6)))) C1
lemma Qy:Z jm dy 6:=V (X (G (F (G b6)))) u4
lemma Bo:Z mj dy 8:=V (N (G (F (G b6)))) I9
lemma Qz:Z zd dy 6:=V (X (F (F (G b6)))) Fa
lemma Ra:Z aa1 du 4:=V (N (F (F (G b6)))) l8
lemma iA:a8 ij wv vn fy ip 0x9a18648a2924924 11 [63,fr] Iq en=true:=by decide +kernel
lemma iB:a8 ij wv vn fy ny aa8 11 [63,fx,fr] Ir dy=true:=by decide +kernel
lemma G3:Z ij dy 11:=n3 (d7 63 (X (F (I (F b6)))) (d5 (c7 (H (I c6)) (I (H (I f2)))) (E (a5 3966 Ew) (E (b7 (X (F (H (G b6)))) Xe) (E (b7 (X (F (H (G b6)))) Xf) (E (b7 (X (F (H (G b6)))) I9) (E (b7 (X (F (H (G b6)))) P9) (E (b7 (X (F (H (G b6)))) Y3) (E (b7 (X (F (H (G b6)))) Y4) (E (b7 (N (F (H (G b6)))) Xo) (E (b7 (N (F (H (G b6)))) Xp) a7))))))))) q39) (d6 (N (F (I (F b6)))) (d7 fr (X (G (I (F b6)))) (d5 (c7 (H (I c6)) (H (H (I f2)))) (E (b7 (X (G (G (G b6)))) Fd) (E (b7 (X (G (G (G b6)))) Fe) (E (b7 (X (G (G (G b6)))) Xq) (E (b7 (X (G (G (G b6)))) I9) (E (b7 (X (G (G (G b6)))) P9) (E (b7 (X (G (G (G b6)))) Y3) (E Ff a7))))))) (H (I q9))) (d6 (N (G (I (F b6)))) (d7 fx (X (H (I (F b6)))) (d5 (c7 (H (I c6)) (G (H (I f2)))) (E (b7 (X (I (I (F b6)))) U5) (E (b7 (X (I (I (F b6)))) Qw) (E (b7 (X (I (I (F b6)))) Qx) (E (b7 (X (I (I (F b6)))) Qy) (E (b7 (X (I (I (F b6)))) Bo) (E (b7 (X (I (I (F b6)))) P9) (E (b7 (X (I (I (F b6)))) Qz) (E (b7 (X (I (I (F b6)))) Y3) (E (b7 (X (I (I (F b6)))) Y4) (E (b7 (N (I (I (F b6)))) Ra) a7)))))))))) iA) (d6 (N (H (I (F b6)))) (d5 (c7 (H (I c6)) (F (H (I f2)))) (E Fe (E (a5 3967 o5) (E Fd (E Xe (E Qy (E Xq (E Qx (E Xf (E Qw (E I9 (E Bo (E P9 (E Qz (E U5 (E Y3 (E Y4 a7)))))))))))))))) iB)))))))
lemma M1:Z pg dz 12:=d9 (N (I (G j4))) (E (V (X (I (H (F b6)))) G3) a7) (F (I q9))
lemma G4:a6 ou 5:=i0 (X (H (G j4))) a7 (I (H q9))
lemma M2:a6 ms 6:=i0 (N (H (G j4))) (E G4 a7) (H (H q9))
lemma D2:a6 ry 5:=i0 (X (G (G j4))) a7 (G (H q9))
lemma U6:a6 lv 5:=a9 (V (N (H (H (F b6)))) (a3 D2))
lemma B8:Z ky dv 4:=d9 (N (G (G j4))) a7 (F (H q9))
lemma B9:Z jz ds 4:=V (X (G (H (F b6)))) B8
lemma Bp:Z sp du 4:=V (N (G (H (F b6)))) B9
lemma U7:Z ug dp 4:=d9 (X (F (G j4))) a7 (I (G q9))
lemma w7:Z ir dq 4:=V (X (F (H (F b6)))) U7
lemma Bq:Z lu du 4:=V (N (F (H (F b6)))) w7
lemma Rb:Z la du 4:=V (X (I (G (F b6)))) w7
lemma t6:Z it dq 4:=d9 (N (F (G j4))) a7 (H (G q9))
lemma Br:Z ir du 4:=V (N (I (G (F b6)))) t6
lemma Bs:Z aa6 du 4:=V (N (H (G (F b6)))) t6
lemma Rc:Z jz du 4:=V (X (G (G (F b6)))) U7
lemma Bt:Z pv du 4:=V (N (G (G (F b6)))) w7
lemma q7:Z kp dn 4:=V (X (F (G (F b6)))) t6
lemma U8:Z kp du 4:=V (N (F (G (F b6)))) q7
lemma Bu:Z mx du 6:=V (X (I (F (F b6)))) p7
lemma iC:a8 gk rc s3 ft ll 0x8a49249249249248e2 9 [] Iz du=true:=by decide +kernel
lemma M3:Z gk du 9:=d9 (c7 (G (I c6)) (I (G (I f2)))) (E (a5 4091 M2) (E (a5 4091 U6) (E Bp (E Bq (E Rb (E Br (E (V (X (H (G (F b6)))) A0) (E Bs (E Rc (E Bt (E U8 (E Bu a7)))))))))))) iC
lemma U9:Z gk dr 9:=V (N (I (F (F b6)))) M3
lemma M4:Z rl dq 5:=d9 (X (I (F j4))) (E (a5 4031 (a9 (V (X (H (F (F b6)))) (a3 Xx)))) a7) (G (G q9))
lemma G5:Z vw dr 5:=V (N (H (F (F b6)))) M4
lemma p6:Z gx dn 6:=d9 (N (I (F j4))) (E (a5 4093 I8) a7) (F (G q9))
lemma V0:Z pc dp 6:=V (N (G (F (F b6)))) p6
lemma C0:Z ly dq 6:=V (X (F (F (F b6)))) V0
lemma M5:a6 pd 5:=a9 (V (X (I (I (I c0)))) (a3 s0))
lemma y6:a6 jr 5:=a9 (V (N (I (I (I c0)))) (a3 M5))
lemma o9:a6 kf 5:=a9 (V (X (H (I (I c0)))) (a3 D2))
lemma M6:a6 pc 5:=a9 (V (N (H (I (I c0)))) (a3 o9))
lemma V1:a6 rj 5:=a9 (V (X (G (I (I c0)))) (a3 s0))
lemma G6:a6 nx 5:=a9 (V (N (G (I (I c0)))) (a3 D2))
lemma M7:a6 uc 5:=a9 (V (X (F (I (I c0)))) (a3 G6))
lemma Bv:a6 tw 5:=a9 (V (N (F (I (I c0)))) (a3 M7))
lemma D3:a6 sf 7:=i0 (X (H (F j4))) (E y6 (E M6 (E V1 (E Bv a7)))) (I (F q9))
lemma M8:a6 rr 7:=a9 (V (X (I (H (I c0)))) (a3 D3))
lemma V2:a6 tr 7:=a9 (V (N (I (H (I c0)))) (a3 M8))
lemma z9:a6 od 7:=a9 (V (X (H (H (I c0)))) (a3 V2))
lemma V3:Z tx dp 4:=V (N (H (H (I c0)))) q7
lemma M9:Z ud dr 4:=V (X (F (H (I c0)))) B8
lemma Bw:Z sq dr 4:=V (N (F (H (I c0)))) q7
lemma Rd:Z nd dr 4:=V (N (I (G (I c0)))) I6
lemma Re:Z ng dr 4:=V (X (H (G (I c0)))) P8
lemma Rf:Z va dr 4:=V (N (H (G (I c0)))) l8
lemma Rg:Z ky dr 4:=V (X (G (G (I c0)))) B8
lemma Rh:Z s4 dp 7:=d9 (N (H (F j4))) (E V0 a7) (H (F q9))
lemma Ri:Z lp dr 7:=V (X (F (G (I c0)))) Rh
lemma D4:Z rb dv 5:=V (N (F (G (I c0)))) G5
lemma w8:Z io dn 4:=V (N (I (F (I c0)))) w7
lemma Rj:Z af1 dv 4:=V (X (H (F (I c0)))) w8
lemma Bx:Z ir dv 4:=V (N (G (F (I c0)))) q7
lemma By:Z lx dv 6:=V (N (F (F (I c0)))) p6
lemma Rk:Z lv dv 6:=V (X (I (I (H c0)))) p6
lemma iD:a8 mw 713330688 19537920 gp gz 0x218638e38e38e2 8 [] Je dv=true:=by decide +kernel
lemma Bz:Z mw dv 8:=d9 (X (G (F j4))) (E D4 (E (V (X (I (F (I c0)))) B8) (E Rj (E (V (N (H (F (I c0)))) B8) (E (V (X (G (F (I c0)))) w8) (E Bx (E (V (X (F (F (I c0)))) q7) (E By (E Rk a7))))))))) iD
lemma V4:Z jo dq 8:=V (N (I (I (H c0)))) Bz
lemma G7:Z lk dr 8:=V (X (H (I (H c0)))) V4
lemma Rl:Z ac1 dr 8:=V (N (H (I (H c0)))) G7
lemma Ca:a6 re 5:=a9 (V (X (G (I (H c0)))) (a3 G6))
lemma Rm:Z rd dr 8:=d9 (N (G (F j4))) (E M9 (E Rf (E (a5 4087 Ca) (E G5 (E (V (N (G (I (H c0)))) P8) (E (V (X (F (I (H c0)))) D4) a7)))))) (G (F q9))
lemma Rn:Z kk dx 6:=V (X (I (H (H c0)))) p7
lemma Cb:a6 sj 7:=a9 (V (N (I (H (H c0)))) (a3 D3))
lemma Ro:Z zj dx 4:=V (N (H (H (H c0)))) l8
lemma Rp:Z lc dx 6:=V (N (F (H (H c0)))) p7
lemma Rq:Z vb dx 9:=d9 (X (F (F j4))) (E Rn (E (a5 3839 (a9 (V (X (H (H (H c0)))) (a3 Cb)))) (E Ro (E (V (X (G (H (H c0)))) I6) (E (V (N (G (H (H c0)))) l8) (E (V (X (F (H (H c0)))) C0) (E Rp (E (V (X (I (G (H c0)))) C0) a7)))))))) (F (F q9))
lemma Rr:Z sw dr 9:=V (N (I (G (H c0)))) Rq
lemma D5:Z 3185 ds 4:=V (N (H (G (H c0)))) I6
lemma Cc:Z 2665 dq 4:=V (X (G (G (H c0)))) D5
lemma Rs:Z lc dr 6:=V (N (F (G (H c0)))) p7
lemma Cd:Z po dq 7:=V (X (I (F (H c0)))) Rh
lemma Rt:Z 12249984 dr 7:=V (N (I (F (H c0)))) Cd
lemma Ru:Z rf dx 4:=V (X (H (F (H c0)))) q7
lemma Rv:Z pn dx 4:=V (N (H (F (H c0)))) t6
lemma V5:Z mg dx 7:=d9 (N (F (F j4))) (E Ru (E Rv (E (V (X (G (F (H c0)))) C1) a7))) (I (I r0))
lemma G8:a6 lx 5:=a9 (V (X (F (F (H c0)))) (a3 M7))
lemma D6:a6 lz 5:=a9 (V (N (F (F (H c0)))) (a3 g0))
lemma V6:a6 zt 4:=a9 (V (X (I (I (G c0)))) (a3 A3))
lemma iE:a8 12516288 9738752 2777536 ld ic 0x228a1860 9 [] Jl dr=true:=by decide +kernel
lemma iH:a8 mv ac3 86663616 fv ku wq 11 [] Jm dr=true:=by decide +kernel
lemma N0:Z mv dr 11:=d9 (X (G (I j5))) (E U9 (E (V (X (G (F (F b6)))) G5) (E (V (N (F (F (F b6)))) C0) (E (a5 4087 z9) (E (V (X (G (H (I c0)))) V3) (E (V (N (G (H (I c0)))) t6) (E M9 (E Bw (E (V (X (I (G (I c0)))) t6) (E Rd (E Re (E Rf (E Rg (E (V (N (G (G (I c0)))) p7) (E Ri (E Rl (E (V (N (F (I (H c0)))) Rm) (E Rr (E (d9 (X (I (I j5))) (E Rg (E M9 (E Rd (E Re (E (V (X (H (G (H c0)))) w7) (E (V (N (G (G (H c0)))) Cc) (E (V (X (F (G (H c0)))) C0) (E Rs (E Rt (E (V (N (G (F (H c0)))) V5) a7)))))))))) (H (I r0))) (E (d9 (N (I (I j5))) (E Rl (E Rs (E M9 (E Bw (E (a5 4087 G8) (E (a5 4087 D6) a7)))))) (G (I r0))) (E (d9 (N (H (I j5))) (E G7 (E Rt (E Ri (E (a5 4087 M2) (E (V (N (I (I (G c0)))) (d9 (X (H (I j5))) (E G5 (E (a5 4087 V6) a7)) (F (I r0)))) a7))))) iE) (E (V (X (H (I (G c0)))) V5) a7)))))))))))))))))))))) iH
lemma Ce:Z wx dr 11:=V (N (H (I (G c0)))) N0
lemma Cf:Z gk dv 9:=d9 (c7 (G (I c6)) (F (G (I f2)))) (E Bz a7) (F (H r0))
lemma N1:a6 ui 5:=a9 (V (X (I (H (G c0)))) (a3 s1))
lemma Cg:a6 ta 4:=i0 (X (F (I j5))) (E (a9 (V (N (G (H (G c0)))) (a3 o5))) a7) (I (G r0))
lemma Ch:Z pw dq 7:=d9 (N (F (I j5))) (E M4 (E (a5 4031 Cg) a7)) (H (G r0))
lemma iI:a8 gk rc s3 ft gu 0x219249248e3 9 [4032,fx,fj,fr] Jt dw=true:=by decide +kernel
lemma Rw:Z gk dw 9:=n3 (d7 fj (N (G (G (G c0)))) (q6 [] (b7 (N (G (I (G c0)))) U9)) (d6 (X (F (G (G c0)))) (d7 4032 (N (H (G (G c0)))) (d5 (c7 (G (I c6)) (G (G (I f2)))) (E (V (X (F (I (G c0)))) (d9 (N (G (I j5))) a7 (H (H r0)))) a7) (G (H r0))) (d6 (X (G (G (G c0)))) (d7 fx (N (I (G (G c0)))) (q6 [4032,fj] (b7 (X (I (G (H b6)))) M3)) (d6 (X (H (G (G c0)))) (d7 fr (N (F (H (G c0)))) (q6 [4032,fx,fj] (b7 (N (F (I (G c0)))) Cf)) (d6 (X (I (G (G c0)))) (d5 (c7 (G (I c6)) (I (F (I f2)))) (E (a5 3583 N1) (E (a5 3583 G8) (E (V (N (I (H (G c0)))) w7) (E (V (X (H (H (G c0)))) t6) (E (V (N (H (H (G c0)))) B9) (E (V (X (G (H (G c0)))) B9) (E (V (X (F (H (G c0)))) Ch) a7))))))) iI)))))))))
lemma Ci:Z gk ds 9:=V (N (F (G (G c0)))) Rw
lemma Cj:Z oa ds 4:=V (X (I (F (G c0)))) q7
lemma Rx:Z 203840 ds 4:=V (N (I (F (G c0)))) E1
lemma Ry:Z pe ds 7:=V (X (H (F (G c0)))) Ch
lemma Ck:Z vm dp 6:=d9 (X (I (H j5))) (E (a5 4094 y6) a7) (G (G r0))
lemma G9:Z kz dp 6:=V (N (H (F (G c0)))) p7
lemma H0:a6 js 5:=a9 (V (X (G (F (G c0)))) (a3 M5))
lemma Rz:a6 sv 3:=a9 (V (N (G (F (G c0)))) (a3 o5))
lemma Sa:Z ad1 dp 4:=V (X (F (F (G c0)))) D5
lemma N2:Z gy dp 6:=V (N (I (I (F c0)))) p7
lemma H1:a6 1625 3:=a9 (V (N (H (I (F c0)))) (a3 o5))
lemma iJ:a8 ji ac9 285418722 gq ny aa7 9 [] Jw dp=true:=by decide +kernel
lemma N3:Z ji dp 9:=d9 (X (H (H j5))) (E Ck (E G9 (E A0 (E (a5 4094 o5) (E (a5 4094 H0) (E (a5 4094 y6) (E (a5 4094 Rz) (E E0 (E Fc (E Sa (E Xp (E (V (N (F (F (G c0)))) E0) (E (V (X (I (I (F c0)))) E0) (E Q0 (E (a5 4094 M5) (E (V (X (G (I (F c0)))) (d9 (N (I (H j5))) (E N2 (E (a5 4094 (a9 (V (X (H (I (F c0)))) (a3 o5)))) (E (a5 4094 Rz) (E (a5 4094 H1) (E Q2 a7))))) (F (G r0)))) a7)))))))))))))))) iJ
lemma Cl:Z ji ds 9:=V (N (G (I (F c0)))) N3
lemma iK:a8 je 12884497 2294888 ft ip 0x9229238e4924921 9 [] Jx du=true:=by decide +kernel
lemma Sb:Z je du 9:=d9 (c7 (N (F (I c6))) (H (F (I f2)))) (E (a5 4091 D3) (E Bs (E Rc (E Bt (E U8 (E (a5 4091 V1) (E (a5 4091 y6) (E (V (X (F (I (F c0)))) B8) (E (V (N (F (I (F c0)))) I7) (E (V (X (I (H (F c0)))) P7) a7)))))))))) iK
lemma N4:Z je ds 9:=V (N (I (H (F c0)))) Sb
lemma Sc:Z su dt 6:=V (X (H (H (F c0)))) u4
lemma Cm:a6 jj 5:=a9 (V (X (G (H (F c0)))) (a3 g0))
lemma Cn:Z oc ea 8:=d9 (N (H (H j5))) (E (b7 (X (G (I (H b6)))) Sc) (E (b7 (X (G (I (H b6)))) (V (N (H (H (F c0)))) w7)) (E (a5 3067 Cm) (E (b7 (X (G (I (H b6)))) (V (N (G (H (F c0)))) A0)) a7)))) (I (F r0))
lemma Co:a6 xn 7:=a9 (V (N (F (H (F c0)))) (a3 z9))
lemma Cp:a6 kv 5:=a9 (V (X (I (G (F c0)))) (a3 g0))
lemma N5:a6 kc 5:=a9 (V (N (I (G (F c0)))) (a3 P5))
lemma Cq:Z lu ds 4:=V (X (H (G (F c0)))) B9
lemma Cr:Z xm ds 7:=V (N (H (G (F c0)))) Ch
lemma Cs:Z vv ds 8:=d9 (X (G (H j5))) (E Cq (E B9 (E Cr a7))) (G (F r0))
lemma N6:Z kx dv 6:=V (X (G (G (F c0)))) p6
lemma Sd:Z 3250 ds 4:=V (N (F (G (F c0)))) E1
lemma V7:Z jy dn 6:=V (N (I (F (F c0)))) p6
lemma N7:Z rz dn 4:=V (X (H (F (F c0)))) B9
lemma iM:a8 iq wc wk gb gh 0x963865965 10 [63,fr] Kc ei=true:=by decide +kernel
lemma N8:a6 rx 7:=a9 (V (X (F (F (F c0)))) (a3 V2))
lemma H2:Z pa dq 6:=d9 (N (G (H j5))) (E t6 a7) (I (I r3))
lemma Se:Z px ds 6:=V (N (F (F (F c0)))) H2
lemma Sf:Z sk ds 4:=V (X (I (I (I b4)))) t6
lemma Sg:Z ab7 ds 5:=V (N (I (I (I b4)))) M4
lemma Sh:a6 2929344 4:=a9 (V (X (G (I (I b4)))) (a3 Xy))
lemma x8:a6 lp 6:=i0 (X (F (H j5))) (E o9 (E (a9 (V (N (H (I (I b4)))) (a3 y8))) (E Sh a7))) (H (I r3))
lemma iN:a8 iq wc wk gb jf af7 10 [63,4032,fr] Kf ds=true:=by decide +kernel
lemma Ct:Z iq ds 10:=n3 (d7 63 (N (I (H (I b4)))) (d5 (c7 (I (H c6)) (G (F (I f2)))) (E (V (X (F (H (F c0)))) Cn) a7) (H (F r0))) (d6 (N (F (I (F b6)))) (d7 fr (X (I (H (I b4)))) (d5 (c7 (I (H c6)) (F (F (I f2)))) (E (a5 2031 Co) (E (a5 2031 Cp) (E (a5 2031 N5) (E (b7 (N (G (G (F c0)))) Cq) (E (b7 (N (G (G (F c0)))) Cs) (E (b7 (X (F (G (F c0)))) N6) a7)))))) (F (F r0))) (d6 (N (G (I (F b6)))) (d7 4032 (X (F (I (I b4)))) (d5 (c7 (I (H c6)) (I (I (H f2)))) (E (b7 (N (H (F (F c0)))) Sd) (E (b7 (N (H (F (F c0)))) B9) (E (b7 (N (H (F (F c0)))) (V (X (I (F (F c0)))) t6)) (E (b7 (N (H (F (F c0)))) Cs) (E (b7 (X (G (F (F c0)))) V7) (E (b7 (X (G (F (F c0)))) N7) a7)))))) iM) (d6 (N (F (I (I b4)))) (d5 (c7 (I (H c6)) (H (I (H f2)))) (E (a5 2047 Co) (E (V (N (G (F (F c0)))) Ck) (E (a5 2047 Cp) (E (a5 2047 V1) (E (a5 2047 N8) (E Se (E Cq (E Sf (E Sg (E (V (X (H (I (I b4)))) H2) (E Cr (E (a5 2047 (a9 (V (N (G (I (I b4)))) (a3 x8)))) (E Cs a7))))))))))))) iN)))))))
lemma Cu:a6 so 5:=a9 (V (X (H (H (I b4)))) (a3 G6))
lemma Si:Z ad0 ds 4:=V (N (H (H (I b4)))) t6
lemma V8:Z oa dp 4:=V (X (G (H (I b4)))) w7
lemma D7:Z jo dp 7:=d9 (N (F (H j5))) (E U7 (E (a5 4094 Bv) (E V8 a7))) (F (I r3))
lemma V9:Z wd dp 7:=V (N (G (H (I b4)))) D7
lemma W0:a6 79059 3:=a9 (V (X (I (F (I b4)))) (a3 y8))
lemma W1:a6 kg 6:=a9 (V (X (H (F (I b4)))) (a3 x8))
lemma W2:a6 te 6:=a9 (V (X (G (F (I b4)))) (a3 x8))
lemma Cv:a6 178923 6:=a9 (V (N (G (F (I b4)))) (a3 W2))
lemma iO:a8 gj lg mo fv gu 0x238e38e4964 10 [fk,fh] Kn eu=true:=by decide +kernel
lemma iP:a8 ms vx 2760896 ia 32 34 8 [] Kp eb=true:=by decide +kernel
lemma Cw:Z ms eb 8:=d9 (X (H (G j5))) (E (d9 (N (I (G j5))) a7 (H (G r3))) a7) iP
lemma Sj:a6 yp 4:=a9 (V (N (I (I (H b4)))) (a3 I5))
lemma Cx:a6 s5 4:=a9 (V (X (H (I (H b4)))) (a3 Sj))
lemma Sk:a6 xq 5:=i0 (N (H (G j5))) (E Cx a7) (I (F r3))
lemma iQ:a8 gk rc s3 ft gw 0x8648e38e38e2 9 [4032,fx,fj,fr] Kt dy=true:=by decide +kernel
lemma Cy:Z um dn 4:=V (N (H (H (H b4)))) q7
lemma Cz:Z pv dn 4:=V (X (G (H (H b4)))) w8
lemma Sl:Z oa dn 4:=V (N (G (H (H b4)))) w8
lemma Da:Z sx dp 4:=V (X (F (H (H b4)))) w7
lemma Db:Z nx dn 6:=V (N (I (G (H b4)))) p6
lemma Sm:Z tw dn 6:=V (X (H (G (H b4)))) p6
lemma H3:Z jo dn 8:=d9 (X (G (G j5))) (E Cy (E Cz (E Sl (E (V (N (F (H (H b4)))) Da) (E q7 (E (V (X (I (G (H b4)))) w7) (E Db (E Sm a7)))))))) (H (I r4))
lemma N9:a6 ov 5:=a9 (V (N (H (G (H b4)))) (a3 p0))
lemma O0:a6 s9 5:=a9 (V (X (G (G (H b4)))) (a3 o9))
lemma Sn:a6 87381 3:=a9 (V (N (G (G (H b4)))) (a3 W0))
lemma Dc:a6 zz 4:=i0 (N (G (G j5))) (E Sn a7) (H (H r4))
lemma H4:a6 s4 6:=a9 (V (X (F (G (H b4)))) (a3 x8))
lemma O1:a6 aa5 6:=a9 (V (N (F (G (H b4)))) (a3 H4))
lemma iR:a8 lf 5542417 2180428 gc ip 0x8648e28a28a2862 8 [] Ld Y=true:=by decide +kernel
lemma y7:a6 lf 8:=i0 (X (F (G j5))) (E M6 (E Y6 (E E3 (E N9 (E O0 (E o9 (E p0 (E Dc (E H1 (E O1 a7)))))))))) iR
lemma H5:a6 li 8:=a9 (V (X (I (F (H b4)))) (a3 y7))
lemma H6:a6 ob 8:=a9 (V (N (I (F (H b4)))) (a3 H5))
lemma So:a6 ub 8:=a9 (V (X (H (F (H b4)))) (a3 H6))
lemma Sp:a6 sn 5:=a9 (V (N (H (F (H b4)))) (a3 G4))
lemma Sq:a6 9320640 4:=a9 (V (X (G (F (H b4)))) (a3 I5))
lemma Sr:a6 ua 6:=a9 (V (N (G (F (H b4)))) (a3 Xw))
lemma iS:a8 gk rc s3 ft gz 0x218628a28a28a2 8 [] Le Y=true:=by decide +kernel
lemma Ss:a6 gk 8:=i0 (c7 (G (I c6)) (G (I (G f2)))) (E U6 (E P6 (E G8 (E N1 (E Sk (E G4 (E Sp (E (a9 (V (X (F (F (H b4)))) (a3 Sr))) (E M2 a7))))))))) iS
lemma iT:a8 gj lg mo fv mt zr 10 [63,4032,fx,fj,fr,fu,fp,fk,fh] Lf Y=true:=by decide +kernel
lemma Su:a6 gj 10:=a9 (n3 (d7 fh (N (F (H (G b4)))) (d7 63 (N (I (H (I b4)))) (d5 (c7 (H (H c6)) (F (I (H f2)))) (E (b7 (X (F (H (I b4)))) Si) (E (b7 (X (F (H (I b4)))) Se) (E (b7 (N (F (H (I b4)))) D7) (E (b7 (N (F (H (I b4)))) G9) (E (b7 (N (F (H (I b4)))) V9) (E (b7 (N (F (H (I b4)))) Sa) a7)))))) (I (H r3))) (d6 (N (F (I (F b6)))) (d5 (c7 (H (H c6)) (I (H (H f2)))) (E Ci a7) (H (H r3))))) (d6 (X (I (G (G b4)))) (d7 fk (N (G (H (G b4)))) (d7 63 (N (G (G (I b4)))) (d5 (c7 (H (H c6)) (H (H (H f2)))) (E (b7 (N (H (G (I b4)))) (V (X (I (G (I b4)))) t6)) (E (b7 (N (H (G (I b4)))) (V (N (I (G (I b4)))) H2)) (E (b7 (X (G (G (I b4)))) D7) (E (b7 (X (G (G (I b4)))) N2) (E (b7 (X (G (G (I b4)))) V9) (E (b7 (X (G (G (I b4)))) (V (X (H (G (I b4)))) P7)) a7)))))) (G (H r3))) (d6 (X (F (G (I b4)))) (d5 (c7 (H (H c6)) (G (H (H f2)))) (E Rw a7) (F (H r3))))) (d6 (X (F (H (G b4)))) (d7 fp (N (H (H (G b4)))) (d7 63 (X (F (I (F b6)))) (d5 (c7 (H (H c6)) (F (H (H f2)))) (E (a5 3966 (a9 (V (N (F (G (I b4)))) (a3 M7)))) (E (a5 3966 (i0 (X (I (G j5))) (E (a9 (V (N (I (F (I b4)))) (a3 W0))) a7) (I (G r3)))) (E (a5 3966 Ca) (E (a5 3966 (a9 (V (N (H (F (I b4)))) (a3 W1)))) (E (a5 3966 Cv) (E (b7 (N (F (H (G b6)))) G9) (E (b7 (N (F (H (G b6)))) N2) a7))))))) iO) (d6 (X (H (H (H b4)))) (d5 (c7 (H (H c6)) (F (G (H f2)))) (E (n3 (d7 fr (X (G (I (F b6)))) (q6 [] (b7 (X (F (F (I b4)))) Cf)) (d6 (N (I (H (H b4)))) (d7 fj (N (F (I (H b4)))) (q6 [fr] (b7 (N (F (F (I b4)))) U9)) (d6 (X (I (H (H b4)))) (d7 fx (X (H (I (F b6)))) (d5 (c7 (G (I c6)) (I (G (H f2)))) (E (V (X (I (I (H b4)))) Cw) a7) (G (G r3))) (d6 (X (F (I (H b4)))) (d7 4032 (X (G (I (H b4)))) (d5 (c7 (G (I c6)) (H (G (H f2)))) (E Cw a7) (F (G r3))) (d6 (N (G (I (H b4)))) (d5 (c7 (G (I c6)) (G (G (H f2)))) (E (a5 3967 M2) (E (a5 3967 U6) (E (a5 3967 P6) (E (a5 3967 G8) (E (a5 3967 N1) (E (a5 3967 Sk) (E (a5 3967 Cx) (E (V (N (H (I (H b4)))) V9) a7)))))))) iQ)))))))))) a7) (H (F r3))))) (d6 (X (G (H (G b4)))) (d7 fr (N (I (H (G b4)))) (d5 (c7 (H (H c6)) (I (F (H f2)))) (E Cf a7) (G (F r3))) (d6 (X (H (H (G b4)))) (d7 fj (N (F (I (G b4)))) (d5 (c7 (H (H c6)) (H (F (H f2)))) (E U9 a7) (F (F r3))) (d6 (X (I (H (G b4)))) (d7 fx (N (G (I (G b4)))) (d5 (c7 (H (H c6)) (G (F (H f2)))) (E M3 a7) (I (I r4))) (d6 (X (F (I (G b4)))) (d7 4032 (N (H (I (G b4)))) (d5 (c7 (H (H c6)) (F (F (H f2)))) (E H3 a7) (G (I r4))) (d6 (X (G (I (G b4)))) (d7 63 (N (I (I (G b4)))) (d5 (c7 (H (H c6)) (I (I (G f2)))) (E V8 (E Da (E G9 (E N2 (E V9 (E D7 a7)))))) (F (I r4))) (d6 (X (H (I (G b4)))) (d7 fu (N (F (F (H b4)))) (d5 (c7 (H (H c6)) (H (I (G f2)))) (E V4 a7) (I (H r4))) (d6 (X (I (I (G b4)))) (d5 (c7 (H (H c6)) (F (I (G f2)))) (E (a3 H6) (E (a3 So) (E (a3 Sp) (E (a3 U6) (E (a3 P6) (E (a3 G4) (E (a3 G6) (E (a3 Sq) (E (a3 G8) (E (a3 N1) (E (a3 Cx) (E (a3 Ss) (E (a3 Cv) (E (a3 Sh) (E (a3 Bv) (E (a3 M7) (E (a3 Cu) a7))))))))))))))))) iT))))))))))))))))))))
lemma Sv:Z ab9 ds 4:=V (N (I (G (G b4)))) D5
lemma Sw:Z ty ds 9:=V (X (H (G (G b4)))) N4
lemma Sx:Z sr dt 9:=V (N (H (G (G b4)))) N3
lemma Sy:Z sh ds 10:=V (X (G (G (G b4)))) (d9 (N (F (G j5))) (E Sx a7) (G (H r4)))
lemma Sz:Z ab6 ds 8:=V (X (F (G (G b4)))) Rm
lemma Dd:a6 ix 8:=a9 (V (N (F (G (G b4)))) (a3 y7))
lemma De:Z la ds 4:=V (X (I (F (G b4)))) q7
lemma Ta:Z mu ds 10:=d9 (X (I (F j5))) (E Cl (E (V (N (G (G (G b4)))) V5) (E Sz (E (a5 2047 Dd) (E De (E Cj (E Sf (E Sg a7)))))))) (F (H r4))
lemma W3:a6 xe 6:=i0 (N (I (F j5))) (E O0 (E M6 (E (a9 (V (X (G (F (G b4)))) (a3 o5))) (E (a9 (V (N (G (F (G b4)))) (a3 o5))) (E Cg a7))))) (H (G r4))
lemma iU:a8 iu xp xx iv jw uv 12 [63,4032,fj] Lk ds=true:=by decide +kernel
lemma W4:Z iu ds 12:=n3 (d7 fj (X (I (I (F b4)))) (d5 (c7 (X (F (I c6))) (H (G (I f2)))) (E (b7 (X (G (I (G c0)))) Ce) a7) (I (H r0))) (d6 (X (F (G (G c0)))) (d7 4032 (X (F (I (I b4)))) (d5 (c7 (X (F (I c6))) (G (I (H f2)))) (E (b7 (N (H (F (F c0)))) C1) (E (b7 (N (H (F (F c0)))) Ci) (E (a5 2045 P5) (E (b7 (N (H (F (F c0)))) D5) (E (b7 (N (H (F (F c0)))) Cj) (E (b7 (N (H (F (F c0)))) Rx) (E (b7 (N (H (F (F c0)))) Ry) (E (b7 (N (H (F (F c0)))) Cl) (E (b7 (N (H (F (F c0)))) N4) (E (b7 (N (H (F (F c0)))) Ct) (E (b7 (X (G (F (F c0)))) V7) a7))))))))))) (G (I r3))) (d6 (X (G (G (G c0)))) (d7 63 (N (I (H (I b4)))) (d5 (c7 (X (F (I c6))) (I (H (G f2)))) (E (a5 2046 Cu) (E (a5 2046 Su) (E (b7 (X (F (H (I b4)))) Sv) (E (b7 (X (F (H (I b4)))) D5) (E (b7 (X (F (H (I b4)))) N4) (E (b7 (X (F (H (I b4)))) Sw) (E (b7 (X (F (H (I b4)))) Sy) (E (b7 (X (F (H (I b4)))) Ta) (E (b7 (X (F (H (I b4)))) Ct) (E (b7 (N (F (H (I b4)))) Q0) (E (b7 (N (F (H (I b4)))) G9) a7))))))))))) (I (G r4))) (d6 (N (F (F (G b4)))) (d5 (c7 (X (F (I c6))) (H (H (G f2)))) (E (a5 2047 N5) (E C1 (E (a5 2047 Dd) (E (a5 2047 So) (E Si (E (V (N (I (F (G b4)))) E1) (E E1 (E Ci (E (a5 2047 P5) (E Sv (E (V (X (H (F (G b4)))) l8) (E De (E D5 (E Cj (E Rx (E Sd (E (V (N (H (F (G b4)))) D4) (E Ry (E (a5 2047 (a9 (V (X (F (F (G b4)))) (a3 W3)))) (E (a5 2047 Cp) (E Sz (E N4 (E Sw (E Sy (E Ta (E Ct a7)))))))))))))))))))))))))) iU)))))))
lemma Df:Z nl dz 8:=V (X (G (I (F b4)))) I9
lemma Tb:Z ga dz 9:=d9 (c7 (G (H c6)) (F (H (G f2)))) (E Df a7) (F (G r4))
lemma Dg:Z ul dn 4:=V (N (F (I (F b4)))) B8
lemma iV:a8 ga ko md gc ja 0x229249249249248e2 9 [] Ln dn=true:=by decide +kernel
lemma O2:Z ga dn 9:=d9 (c7 (G (H c6)) (I (G (G f2)))) (E (V (N (G (I (F b4)))) I7) (E (a5 4093 o9) (E (V (X (F (I (F b4)))) l8) (E Cy (E Cz (E q7 (E w8 (E u5 (E Xm (E Dg (E p6 a7))))))))))) iV
lemma Dh:a6 ve 5:=a9 (V (X (I (H (F b4)))) (a3 s0))
lemma Di:a6 vg 6:=a9 (V (N (G (H (F b4)))) (a3 M2))
lemma iW:a8 ga ko md gc gw 0x8a49249248e1 9 [4032,fx,fj,fs] Lp ds=true:=by decide +kernel
lemma Tc:Z io dx 4:=V (N (F (G (F b4)))) B8
lemma Dj:Z lk dx 7:=V (X (H (F (F b4)))) D7
lemma W5:Z jv dx 8:=d9 (X (H (F j5))) (E (V (N (H (F (F b4)))) l8) (E Ro (E (V (X (G (F (F b4)))) l8) (E (V (N (G (F (F b4)))) l8) (E Rn (E (V (X (F (F (F b4)))) p7) a7)))))) (G (F r4))
lemma Td:Z nl dx 8:=V (N (F (F (F b4)))) W5
lemma H7:a6 uk 5:=a9 (V (N (I (I (I b8)))) (a3 D2))
lemma Dk:a6 vq 5:=a9 (V (N (H (I (I b8)))) (a3 s0))
lemma Te:a6 kh 5:=a9 (V (N (G (I (I b8)))) (a3 p0))
lemma iX:a8 ga ko md gc ll 0x8638e39249238e2863 9 [4032,fx,fj,fs,fl,fk,fh] Lu Y=true:=by decide +kernel
lemma Tf:a6 ga 9:=a9 (n3 (d7 fh (N (F (H (G b4)))) (d7 fx (X (H (G (F b4)))) (d5 (c7 (G (H c6)) (G (H (G f2)))) (E (V (N (H (I (F b4)))) y3) a7) (G (G r4))) (d6 (N (H (G (F b4)))) (d7 fs (X (I (G (F b4)))) (q6 [fx] (b7 (X (H (H (F b6)))) Tb)) (d6 (N (I (G (F b4)))) (d7 4032 (X (F (I (I b4)))) (q6 [fx,fs] (b7 (X (G (F (F c0)))) O2)) (d6 (N (F (H (F b4)))) (d7 fj (X (I (I (F b4)))) (d5 (c7 (G (H c6)) (H (G (G f2)))) (E (b7 (X (G (I (G c0)))) G7) a7) (I (F r4))) (d6 (X (F (H (F b4)))) (d5 (c7 (G (H c6)) (G (G (G f2)))) (E (a5 2047 M8) (E (a5 2047 Dh) (E (V (N (I (H (F b4)))) q7) (E (V (X (H (H (F b4)))) q7) (E B9 (E (V (N (H (H (F b4)))) u5) (E (V (X (G (H (F b4)))) w8) (E (a5 2047 Di) a7)))))))) iW))))))))) (d6 (X (I (G (G b4)))) (d7 fk (N (G (H (G b4)))) (q6 [fh] (d9 (c7 (G (H c6)) (F (G (G f2)))) (E (a5 3583 Di) (E (V (X (G (G (F b4)))) u4) (E (V (N (G (G (F b4)))) u4) (E (V (X (F (G (F b4)))) H3) a7)))) (H (F r4)))) (d6 (X (F (H (G b4)))) (d7 fl (N (H (H (I b8)))) (q6 [fk,fh] (d9 (c7 (G (H c6)) (I (F (G f2)))) (E Ru (E Tc (E (V (X (I (F (F b4)))) p6) (E (V (N (I (F (F b4)))) p6) (E Dj (E Td a7)))))) (F (F r4)))) (d6 (X (G (H (I b8)))) (d7 fs (N (I (H (I b8)))) (q6 [fl,fk,fh] Tb) (d6 (X (H (H (I b8)))) (d7 fj (N (F (I (G b4)))) (q6 [fs,fl,fk,fh] (d9 (c7 (G (H c6)) (H (F (G f2)))) (E G7 a7) (X (I y0)))) (d6 (X (I (H (I b8)))) (d7 fx (N (G (I (G b4)))) (q6 [fj,fs,fl,fk,fh] (V (X (I (I (I b8)))) O2)) (d6 (N (F (I (I b8)))) (d7 4032 (N (H (I (G b4)))) (q6 [fx,fj,fs,fl,fk,fh] O2) (d6 (X (F (I (I b8)))) (d5 (c7 (G (H c6)) (G (F (G f2)))) (E (a3 o9) (E (a3 V2) (E (a3 Di) (E (a3 H7) (E (a3 G4) (E (a3 I5) (E (a3 Sj) (E (a3 (a9 (V (X (H (I (I b8)))) (a3 I5)))) (E (a3 Dk) (E (a3 (a9 (V (X (G (I (I b8)))) (a3 p0)))) (E (a3 Te) (E (a3 M8) a7)))))))))))) iX))))))))))))))))
lemma Dl:a6 vc 9:=a9 (V (N (G (H (I b8)))) (a3 Tf))
lemma W6:a6 kk 5:=a9 (V (X (F (H (I b8)))) (a3 s0))
lemma Tg:a6 ae7 5:=a9 (V (N (F (H (I b8)))) (a3 o9))
lemma O3:a6 lc 5:=a9 (V (X (I (G (I b8)))) (a3 s1))
lemma Th:a6 ru 5:=a9 (V (N (I (G (I b8)))) (a3 o9))
lemma Ti:a6 yu 6:=a9 (V (X (F (G (I b8)))) (a3 x8))
lemma iY:a8 pm 4875091969 37665374246 ft gz 0x238618a28a4922 8 [] Lv Y=true:=by decide +kernel
lemma Tj:a6 pm 8:=i0 (N (H (F j5))) (E Th (E (a9 (V (X (H (G (I b8)))) (a3 I8))) (E (a9 (V (N (H (G (I b8)))) (a3 o5))) (E (a9 (V (X (G (G (I b8)))) (a3 g0))) (E Ca (E g0 (E (a9 (V (N (G (G (I b8)))) (a3 x8))) (E Ti (E A3 a7))))))))) iY
lemma Dm:a6 vd 8:=a9 (V (N (F (G (I b8)))) (a3 Tj))
lemma W7:a6 gf 8:=a9 (V (X (I (F (I b8)))) (a3 Dm))
lemma Tk:Z zl du 4:=V (N (H (F (I b8)))) Q1
lemma Tl:Z s2 du 4:=V (X (G (F (I b8)))) l8
lemma Tm:Z rf du 4:=V (N (G (F (I b8)))) w8
lemma Tn:Z ye dn 6:=V (N (F (F (I b8)))) H2
lemma To:Z rt du 9:=V (N (I (I (H b8)))) E2
lemma Tp:a6 xf 3:=a9 (V (X (H (I (H b8)))) (a3 o5))
lemma Tq:a6 11717420 6:=a9 (V (N (H (I (H b8)))) (a3 x8))
lemma W8:a6 mq 8:=i0 (X (G (F j5))) (E E3 (E N8 (E N9 (E Tp (E H7 (E Tq a7)))))) (N (I y0))
lemma Dn:a6 xl 8:=a9 (V (X (G (I (H b8)))) (a3 W8))
lemma W9:a6 lr 8:=a9 (V (N (G (I (H b8)))) (a3 H6))
lemma O4:Z ig dp 8:=d9 (c7 (X (F (H c6))) (I (I (F f2)))) (E V8 (E (V (N (F (I (H b8)))) Da) (E (V (X (I (H (H b8)))) Ez) a7))) (X (N (H y0)))
lemma Tr:Z me du 8:=V (N (I (H (H b8)))) O4
lemma X0:Z lq du 4:=V (X (H (H (H b8)))) q7
lemma Ts:a6 mi 5:=a9 (V (X (F (H (H b8)))) (a3 g0))
lemma O5:Z kg dn 7:=V (X (I (G (H b8)))) Cd
lemma iZ:a8 zh 4464087040 11897692160 ft ja 0x218a48e3924924921 9 [] Mc du=true:=by decide +kernel
lemma Tt:Z vf eb 9:=d9 (N (I (I j6))) (E Cw a7) (N (N (G y0)))
lemma Tu:Z vk dq 7:=d9 (X (G (I j6))) (E (a5 4031 (a9 (V (X (F (G (H b8)))) (a3 I8)))) (E (V (N (F (G (H b8)))) l8) (E (V (X (I (F (H b8)))) l8) a7))) (N (N (F y0)))
lemma jA:a8 rq 5009349120 46257562048 jx s7 s6 12 [] Mj du=true:=by decide +kernel
lemma X1:Z rq du 12:=d9 (N (F (I j6))) (E (a5 4091 Dl) (E (a5 4091 W6) (E (a5 4091 M8) (E Bs (E (a5 4091 z9) (E (a5 4091 H7) (E (a5 4091 D6) (E (a5 4091 G8) (E (a5 4091 Tg) (E (a5 4091 O3) (E (a5 4091 W7) (E M3 (E Bp (E Bq (E Rb (E (a5 4091 (a9 (V (N (I (F (I b8)))) (a3 s0)))) (E U8 (E Bt (E Xi (E (V (X (H (F (I b8)))) E0) (E Tk (E Tl (E Tm (E (V (X (F (F (I b8)))) D5) (E (V (X (I (I (H b8)))) Tn) (E To (E (a5 4091 (a9 (V (X (F (I (H b8)))) (a3 (i0 (c7 (I (H c6)) (F (F (G f2)))) (E Dn (E W9 a7)) (X (H y0))))))) (E Tr (E (d9 (N (F (F j5))) (E Bu (E (a5 4091 z9) (E X0 (E (a5 4091 H7) (E M3 (E (V (N (H (H (H b8)))) (d9 (N (G (F j5))) (E (a5 4094 g0) (E G9 a7)) (N (N (H y0))))) (E (d9 (X (F (F j5))) (E (a5 4091 O3) (E (a5 4091 H7) (E Bq (E (V (N (G (H (H b8)))) (V (X (G (H (H b8)))) U5)) a7)))) (X (G y0))) a7))))))) (X (N (G y0)))) (E (d9 (X (I (I j6))) (E (a5 4091 z9) (E Tk (E Tl (E Tm (E Br (E X0 (E (a5 4091 W6) (E (a5 4091 Ts) (E Ra (E (V (N (F (H (H b8)))) p6) (E (V (N (I (G (H b8)))) O5) a7))))))))))) iZ) (E (V (X (G (G (H b8)))) (n3 (d7 fp (X (H (G (H b8)))) (d5 (X (H (I j6))) (E Tt a7) (X (F y0))) (d6 (N (H (G (H b8)))) (d5 (N (H (I j6))) (E O2 a7) (X (N (F y0)))))))) (E (n3 (d7 fk (X (H (F (H b8)))) (d5 (N (G (I j6))) (E (b7 (X (I (G (H b6)))) Bp) (E (b7 (X (I (G (H b6)))) Br) (E (b7 (X (I (G (H b6)))) U8) (E (a5 3579 W6) (E (a5 3579 Dk) (E (b7 (X (I (G (H b6)))) (V (N (G (G (H b8)))) V5)) (E (b7 (N (I (G (H b6)))) Xj) (E (b7 (N (I (G (H b6)))) (V (N (I (F (H b8)))) Tu)) a7)))))))) (I (I r5))) (d6 (N (H (F (H b8)))) (d5 (X (F (I j6))) (E To a7) (H (I r5)))))) a7)))))))))))))))))))))))))))))))) jA
lemma Do:Z lw dt 6:=V (N (I (I (G b8)))) p7
lemma D8:Z iz dq 9:=V (X (H (I (G b8)))) E2
lemma Dp:Z kt dt 9:=V (X (G (I (G b8)))) D8
lemma Tv:Z jy eh 7:=d9 (X (I (H j6))) (E (b7 (X (F (I (G b8)))) (V (N (G (I (G b8)))) Cc)) (E (b7 (N (F (I (G b8)))) N7) a7)) (G (I r5))
lemma Tw:Z ab5 er 8:=V (X (F (H (G b8)))) (d9 (N (I (H j6))) (E (b7 (N (G (H (G b8)))) (V (X (I (H (G b8)))) t6)) (E (b7 (N (G (H (G b8)))) (V (N (I (H (G b8)))) l8)) (E (b7 (N (G (H (G b8)))) (V (X (H (H (G b8)))) u5)) (E (b7 (N (G (H (G b8)))) (V (N (H (H (G b8)))) Q1)) (E (b7 (N (G (H (G b8)))) (V (X (G (H (G b8)))) C0)) a7))))) (I (H r5)))
lemma X2:Z rp eg 8:=d9 (X (H (H j6))) (E (b7 (X (I (G (G b8)))) Tc) (E (b7 (X (I (G (G b8)))) Rv) (E (b7 (N (I (G (G b8)))) (V (N (F (H (G b8)))) G5)) a7))) (G (H r5))
lemma Dq:Z xu dt 4:=V (X (G (G (G b8)))) l8
lemma Tx:Z ab8 dt 4:=V (X (F (G (G b8)))) Q1
lemma Ty:Z sk dt 4:=V (N (F (G (G b8)))) t6
lemma Dr:Z kx dt 6:=V (X (I (F (G b8)))) C0
lemma Ds:Z jm dv 6:=V (N (I (F (G b8)))) u4
lemma Tz:Z pn dt 4:=V (X (G (F (G b8)))) t6
lemma X3:a6 jm 5:=a9 (V (N (G (F (G b8)))) (a3 g0))
lemma H8:a6 my 5:=a9 (V (X (F (F (G b8)))) (a3 g0))
lemma jB:a8 gr uq th ft gu 0x238e2924924 9 [63,fj,fr,fs] Ms dt=true:=by decide +kernel
lemma O6:Z gr dt 9:=n3 (d7 63 (N (G (I (F b8)))) (d5 (c7 (I (G c6)) (G (I (F f2)))) (E Tw a7) (H (H r5))) (d6 (N (F (I (F b6)))) (d7 fj (N (H (I (F b8)))) (d5 (c7 (I (G c6)) (F (I (F f2)))) (E (V (X (H (G (G b8)))) X2) a7) (F (H r5))) (d6 (X (G (I (F b8)))) (d7 fs (N (I (I (F b8)))) (d5 (c7 (I (G c6)) (I (H (F f2)))) (E (V (N (H (G (G b8)))) y3) a7) (I (G r5))) (d6 (X (H (I (F b8)))) (d7 fr (N (F (F (G b8)))) (d5 (c7 (I (G c6)) (H (H (F f2)))) (E (b7 (X (H (F (G b8)))) Dq) (E (b7 (X (H (F (G b8)))) (V (N (G (G (G b8)))) l8)) (E (b7 (X (H (F (G b8)))) Tx) (E (b7 (X (H (F (G b8)))) Ty) (E (b7 (X (H (F (G b8)))) Dr) (E (b7 (N (H (F (G b8)))) Ds) a7)))))) (H (G r5))) (d6 (X (I (I (F b8)))) (d5 (c7 (I (G c6)) (G (H (F f2)))) (E Tz (E Dq (E Tx (E Ty (E Dr (E (a5 3071 X3) (E (a5 3071 H8) a7))))))) jB)))))))))
lemma Dt:Z ie dt 9:=V (X (F (I (F b8)))) O6
lemma Ua:Z tz dt 6:=V (X (I (H (F b8)))) p6
lemma Ub:Z jy dt 6:=V (N (I (H (F b8)))) p6
lemma Uc:Z kq dt 9:=V (X (H (H (F b8)))) O6
lemma Ud:Z ad4 dt 9:=V (N (H (H (F b8)))) N3
lemma Ue:Z kl dt 6:=V (X (G (H (F b8)))) p7
lemma Uf:Z re dv 6:=V (N (I (G (F b8)))) C0
lemma X4:Z jj dv 6:=V (N (H (G (F b8)))) u4
lemma Ug:Z ix dv 9:=d9 (c7 (H (G c6)) (F (H (F f2)))) (E N6 (E (V (X (I (G (F b8)))) C2) (E Rk (E Uf (E (V (X (H (G (F b8)))) p7) (E X4 a7)))))) (G (G r5))
lemma Du:Z tc dt 10:=d9 (X (G (H j6))) (E Ue (E (V (N (G (H (F b8)))) O5) (E (V (X (F (H (F b8)))) O5) (E (V (N (F (H (F b8)))) O5) (E (V (X (G (G (F b8)))) Ug) (E (V (N (G (G (F b8)))) (d9 (N (H (H j6))) (E Y2 a7) (F (G r5)))) a7)))))) (I (F r5))
lemma O7:a6 ii 5:=a9 (V (N (F (G (F b8)))) (a3 p0))
lemma Uh:Z se dt 4:=V (X (I (F (F b8)))) V3
lemma X5:a6 wh 5:=a9 (V (N (H (F (F b8)))) (a3 p0))
lemma Ui:a6 ae9 5:=a9 (V (X (I (I (I c8)))) (a3 g0))
lemma Dv:a6 vz 9:=i0 (N (G (H j6))) (E g0 (E H6 (E p0 (E (a9 (V (N (F (F (F b8)))) (a3 H1))) (E s1 (E Ui a7)))))) (G (F r5))
lemma Uj:a6 xz 9:=a9 (V (N (I (I (I c8)))) (a3 Dv))
lemma jC:a8 fz kd jk fq ku wr 12 [63,4032] My dt=true:=by decide +kernel
lemma O8:Z fz dt 12:=n3 (d7 4032 (N (H (I (I c8)))) (d5 (c7 (N (F (H c6))) (H (I (F f2)))) (E (b7 (X (F (I (G b8)))) Do) (E (b7 (X (F (I (G b8)))) (V (N (H (I (G b8)))) D8)) (E (b7 (X (F (I (G b8)))) Dp) (E (b7 (N (F (I (G b8)))) u4) (E Tv a7))))) (F (I r5))) (d6 (X (G (I (I c8)))) (d7 63 (N (G (I (F b8)))) (d5 (c7 (N (F (H c6))) (I (G (F f2)))) (E (b7 (X (F (G (F b8)))) Dt) (E (b7 (X (F (G (F b8)))) (V (N (F (I (F b8)))) l8)) (E (b7 (X (F (G (F b8)))) Ua) (E (b7 (X (F (G (F b8)))) Ub) (E (b7 (X (F (G (F b8)))) Uc) (E (b7 (X (F (G (F b8)))) Dp) (E (b7 (X (F (G (F b8)))) Ud) (E (b7 (X (F (G (F b8)))) Du) (E Tw a7))))))))) (H (F r5))) (d6 (X (H (I (I c8)))) (d5 (c7 (N (F (H c6))) (H (G (F f2)))) (E Dt (E O6 (E Dq (E (a5 3071 X3) (E (a5 3071 O7) (E Uh (E Dr (E (V (N (I (F (F b8)))) p7) (E Do (E (V (X (H (F (F b8)))) w8) (E (a5 3071 X5) (E (V (X (G (F (F b8)))) l8) (E (V (N (G (F (F b8)))) w8) (E (V (X (F (F (F b8)))) w8) (E Ue (E Ua (E Ub (E Uc (E Dp (E Ud (E Du (E (a5 3071 Uj) a7)))))))))))))))))))))) jC)))))
lemma Uk:Z sf ea 8:=V (X (H (H (I c8)))) Cn
lemma Dw:Z jq dn 6:=V (N (H (H (I c8)))) u4
lemma Dx:a6 gy 5:=a9 (V (X (G (H (I c8)))) (a3 P5))
lemma jD:a8 ae4 169083393 86507982 gq ic 0x228e38e2 9 [] Mz eb=true:=by decide +kernel
lemma Ul:Z ji ea 9:=V (N (F (H (I c8)))) (d9 (X (F (H j6))) (E (b7 (N (G (H (I c8)))) Dw) (E (a5 3965 s1) (E (a5 3965 N1) (E (a5 3965 Dx) (E (b7 (X (F (H (I c8)))) Fe) a7))))) jD)
lemma Dy:Z xw dv 4:=V (N (I (F (I c8)))) P8
lemma Um:Z ix ec 10:=d9 (c7 (H (G c6)) (G (G (F f2)))) (E Ff (E (b7 (X (F (F (I b4)))) Uf) (E (b7 (X (F (F (I b4)))) N6) (E (b7 (X (F (F (I b4)))) Dy) (E (b7 (X (G (G (G b6)))) Fd) (E (V (X (H (F (I c8)))) Ey) a7)))))) (I (I r6))
lemma Dz:Z je dn 9:=d9 (c7 (N (F (I c6))) (F (G (F f2)))) (E H3 (E (a5 4093 M6) (E (a5 4093 O0) (E (V (X (F (I (H c8)))) Q1) (E N7 (E Y2 (E V7 a7))))))) (H (I r6))
lemma Un:Z je dw 9:=V (N (F (I (H c8)))) Dz
lemma Uo:Z lf dw 9:=V (X (I (H (H c8)))) Ug
lemma Up:Z 3146508 dn 4:=V (N (I (H (H c8)))) u5
lemma Ea:Z lj dn 9:=d9 (X (I (G j6))) (E H3 (E Dw (E Dg (E Up (E (a5 4093 o9) (E (V (X (H (H (H c8)))) O5) a7)))))) (G (I r6))
lemma jE:a8 gm mr ow fv jf af8 11 [] Nf dw=true:=by decide +kernel
lemma O9:Z gm dw 11:=d9 (c7 (G (G c6)) (I (F (F f2)))) (E (a5 3583 D3) (E (V (N (G (F (I c8)))) w7) (E (V (X (F (F (I c8)))) l8) (E (V (N (F (F (I c8)))) Cc) (E (V (X (I (I (H c8)))) w7) (E (V (N (I (I (H c8)))) p6) (E (V (X (H (I (H c8)))) u4) (E (V (N (H (I (H c8)))) u4) (E (V (X (G (I (H c8)))) H3) (E (V (N (G (I (H c8)))) Rq) (E Un (E Uo (E (V (N (H (H (H c8)))) Ea) a7))))))))))))) jE
lemma Eb:Z ie dx 9:=V (X (G (F (H c8)))) O6
lemma X6:a6 rg 8:=a9 (V (N (G (F (H c8)))) (a3 Dn))
lemma Uq:a6 il 8:=a9 (V (X (F (F (H c8)))) (a3 X6))
lemma Ur:a6 sw 8:=a9 (V (N (F (F (H c8)))) (a3 X6))
lemma Us:a6 yy 5:=a9 (V (X (I (I (G c8)))) (a3 s1))
lemma H9:a6 nd 3:=a9 (V (N (I (I (G c8)))) (a3 o5))
lemma Ut:a6 zk 3:=a9 (V (N (H (I (G c8)))) (a3 H9))
lemma Ec:a6 tn 6:=i0 (N (I (G j6))) (E Us (E O7 (E H9 (E (a9 (V (X (H (I (G c8)))) (a3 H9))) (E Ut a7))))) (F (I r6))
lemma Uu:a6 ad8 6:=a9 (V (X (G (I (G c8)))) (a3 Ec))
lemma Uv:a6 ae5 6:=a9 (V (N (G (I (G c8)))) (a3 Ec))
lemma P0:a6 uh 6:=a9 (V (X (F (I (G c8)))) (a3 Uv))
lemma Uw:a6 ss 6:=a9 (V (N (F (I (G c8)))) (a3 P0))
lemma Ed:a6 xr 6:=a9 (V (X (I (H (G c8)))) (a3 P0))
lemma I0:a6 lw 5:=a9 (V (N (I (H (G c8)))) (a3 s1))
lemma Ux:a6 ue 5:=a9 (V (X (H (H (G c8)))) (a3 s1))
lemma Uy:a6 ae8 6:=a9 (V (N (H (H (G c8)))) (a3 Uv))
lemma Uz:a6 7456540 6:=a9 (V (X (G (H (G c8)))) (a3 Uy))
lemma Va:a6 xt 6:=i0 (X (F (G j6))) (E (a9 (V (N (G (H (G c8)))) (a3 (i0 (X (G (G j6))) (E p0 a7) (G (H r6)))))) (E (a9 (V (X (F (H (G c8)))) (a3 (i0 (N (G (G j6))) (E y6 a7) (F (H r6)))))) a7)) (I (G r6))
lemma Vb:a6 ze 3:=a9 (V (N (F (H (G c8)))) (a3 D9))
lemma Vc:a6 5768598 3:=a9 (V (X (I (G (G c8)))) (a3 Vb))
lemma Vd:Z ov dn 6:=V (N (I (G (G c8)))) u4
lemma jF:a8 gl nf mz fq ln xj 11 [] Nn dn=true:=by decide +kernel
lemma Ve:Z pc eo 7:=V (X (H (G (G c8)))) Tv
lemma Vf:a6 su 5:=a9 (V (X (F (G (G c8)))) (a3 s1))
lemma Vg:a6 uf 5:=a9 (V (X (I (F (G c8)))) (a3 o9))
lemma Ee:Z il dv 9:=n3 (d7 fu (X (I (I (F c8)))) (d5 (c7 (N (F (G c6))) (I (I (I f3)))) (E (V (X (G (G (G c8)))) (d9 (X (I (F j6))) (E (V (N (H (G (G c8)))) Ve) a7) (I (F r6)))) a7) (H (F r6))) (d6 (N (I (I (F c8)))) (d7 fk (X (F (F (G c8)))) (d5 (c7 (N (F (G c6))) (H (I (I f3)))) (E (b7 (N (F (I (G c0)))) Bx) (E (b7 (N (F (I (G c0)))) By) (E (b7 (N (F (G (G c8)))) (V (N (G (G (G c8)))) p6)) (E (a5 3567 I0) (E (a5 3567 Vf) a7))))) (G (F r6))) (d6 (N (F (F (G c8)))) (d7 fo (X (G (F (G c8)))) (d5 (c7 (N (F (G c6))) (G (I (I f3)))) (E (b7 (N (H (F (G b8)))) X4) (E (b7 (X (H (F (G b8)))) Do) (E (b7 (X (H (F (G b8)))) Sc) (E (a5 3055 Vg) a7)))) (F (F r6))) (d6 (N (G (F (G c8)))) (d7 fp (X (H (F (G c8)))) (d5 (c7 (N (F (G c6))) (F (I (I f3)))) (E Ff a7) (I (I r7))) (d6 (N (H (F (G c8)))) (d5 (c7 (N (F (G c6))) (I (H (I f3)))) (E X4 (E By (E Rj (E Dy (E Bx (E (a5 4079 I0) (E (V (N (I (F (G c8)))) u5) a7))))))) (H (I r7)))))))))))
lemma Vh:Z sr dv 9:=V (N (H (I (F c8)))) Cl
lemma X7:a6 rh 7:=a9 (V (X (G (I (F c8)))) (a3 Cb))
lemma P1:a6 ph 8:=a9 (V (N (G (I (F c8)))) (a3 y7))
lemma Vi:a6 ad9 6:=a9 (V (X (F (I (F c8)))) (a3 W3))
lemma Ef:a6 zw 3:=i0 (X (G (F j6))) (E H1 a7) (G (H r7))
lemma Vj:a6 7190208 6:=a9 (V (N (H (H (F c8)))) (a3 H4))
lemma Vk:a6 xy 9:=i0 (I (I m9)) (E Ur (E (a9 (V (N (F (H (F c8)))) (a3 Dn))) a7)) (G (G r7))
lemma jG:a8 gl nf mz fq jf af5 11 [4032,fr,fp,fo] Og dp=true:=by decide +kernel
lemma Vl:a6 ae6 6:=a9 (V (N (I (G (F c8)))) (a3 x8))
lemma jH:a8 gl nf mz fq mt zq 11 [63,4032,fr,fp,fo] Oh dx=true:=by decide +kernel
lemma Eg:a6 oc 7:=a9 (V (N (H (G (F c8)))) (a3 z9))
lemma Vm:Z nh du 6:=V (N (G (G (F c8)))) u4
lemma jI:a8 gl nf mz fq oh ab2 11 [63,4032,fj,fr,fp,fl,fo] Ol du=true:=by decide +kernel
lemma jJ:a8 gl nf mz fq ic 0x249228a3 11 [63,4032,fx,fj,fr,fp,fl,fk,fo] On dq=true:=by decide +kernel
lemma Eh:a6 kl 5:=a9 (V (N (F (G (F c8)))) (a3 s1))
lemma jK:a8 gl nf mz fq xd wz 11 [63,4032,fx,fj,fr,fu,fp,fl,fk,fo] Oo Y=true:=by decide +kernel
lemma P2:a6 gl 11:=a9 (n3 (d7 4032 (N (H (I (G b4)))) (d5 (c7 (X (F (G c6))) (H (F (F f2)))) (E (a5 4093 Uq) (E (a5 4093 X6) (E (a5 4093 Ur) (E (a5 4093 s1) (E (a5 4093 O0) (E (a5 4093 o9) (E (a5 4093 Uu) (E (a5 4093 Uw) (E (a5 4093 Ed) (E (a5 4093 P0) (E (a5 4093 x8) (E (a5 4093 O1) (E (a5 4093 H4) (E (a5 4093 (i0 (X (H (G j6))) (E I0 (E Ux (E O3 (E Uz a7)))) (I (H r6)))) (E (a5 4093 (i0 (N (F (G j6))) (E H8 (E Cm (E H0 (E D6 (E (i0 (N (H (G j6))) (E g0 a7) (H (H r6))) (E Va (E Vc (E y8 (E Sn (E W0 a7)))))))))) (H (G r6)))) (E (a5 4093 H1) (E (a5 4093 Va) (E Vd (E Dw a7))))))))))))))))))) jF) (d6 (X (G (I (I c8)))) (d7 fp (N (H (H (G b4)))) (d5 (c7 (X (F (G c6))) (G (F (F f2)))) (E Y4 a7) (G (G r6))) (d6 (N (I (I (I d4)))) (d7 fo (N (F (F (F c8)))) (d5 (c7 (X (F (G c6))) (F (F (F f2)))) (E Sx a7) (F (G r6))) (d6 (X (I (I (I d4)))) (d7 fr (N (I (H (G b4)))) (d5 (c7 (X (F (G c6))) (H (H (I f3)))) (E (V (X (H (I (F c8)))) Ee) (E Vh a7)) (G (I r7))) (d6 (X (F (F (F c8)))) (d7 63 (N (I (I (G b4)))) (d5 (c7 (X (F (G c6))) (G (H (I f3)))) (E (a5 4094 X7) (E (a5 4094 P1) (E (a5 4094 y7) (E (a5 4094 (i0 (N (F (F j6))) (E Uq (E X6 (E Ed (E Vi (E (i0 (X (H (F j6))) (E (a9 (V (N (F (I (F c8)))) (a3 (i0 (N (I (F j6))) (E o9 (E p0 a7)) (F (I r7)))))) (E P0 a7)) (I (H r7))) (E (i0 (N (H (F j6))) (E (a9 (V (X (I (H (F c8)))) (a3 Ec))) (E Vi a7)) (H (H r7))) (E (i0 (N (G (F j6))) (E Uu (E Uw (E Ed (E P0 (E (a9 (V (N (I (H (F c8)))) (a3 Ef))) (E (a9 (V (X (H (H (F c8)))) (a3 Ef))) (E Ef a7))))))) (F (H r7))) (E (i0 (X (F (F j6))) (E Vj (E W3 (E H4 a7))) (I (G r7))) (E (a9 (V (X (G (H (F c8)))) (a3 o5))) (E (a9 (V (N (G (H (F c8)))) (a3 o5))) (E (a9 (V (X (F (H (F c8)))) (a3 o5))) a7))))))))))) (H (G r7)))) (E (a5 4094 Vk) (E (a5 4094 X5) (E (a5 4094 H8) (E (a5 4094 H0) (E (a5 4094 p0) (E (d9 (H (I m9)) (E (a5 4094 g0) a7) (F (G r7))) (E V0 (E Q2 (E N2 a7))))))))))))) jG) (d6 (N (G (F (F c8)))) (d7 fl (N (H (H (I b8)))) (d5 (c7 (X (F (G c6))) (F (H (I f3)))) (E (a5 3839 P1) (E (a5 3839 y7) (E (a5 3839 Vk) (E (a5 3839 H8) (E (a5 3839 Tg) (E (a5 3839 Ui) (E (a5 3839 D6) (E (a5 3839 E3) (E (a5 3839 N9) (E (a5 3839 o9) (E (a5 3839 (a9 (V (X (I (G (F c8)))) (a3 Uz)))) (E (a5 3839 Vl) (E (a5 3839 O1) (E (a5 3839 Tp) (E Rp (E (a5 3839 Dc) (E (a5 3839 (a9 (V (X (H (G (F c8)))) (a3 Dc)))) a7))))))))))))))))) jH) (d6 (X (G (F (F c8)))) (d7 fj (N (F (I (G b4)))) (d5 (c7 (X (F (G c6))) (I (G (I f3)))) (E Rr a7) (I (F r7))) (d6 (N (H (F (F c8)))) (d7 fx (N (G (I (G b4)))) (d5 (c7 (X (F (G c6))) (H (G (I f3)))) (E (a5 4091 Eg) (E (a5 4091 X7) (E (a5 4091 z9) (E (a5 4091 P1) (E (a5 4091 y7) (E (a5 4091 Ux) (E (a5 4091 Vg) (E (a5 4091 (a9 (V (X (G (G (F c8)))) (a3 M7)))) (E (a5 4091 H0) (E (a5 4091 O3) (E (a5 4091 D6) (E (a5 4091 Vj) (E Vm (E (d9 (G (I m9)) (E (V (X (F (G (F c8)))) V3) a7) (H (F r7))) (E (d9 (X (F (I m9))) (E X0 a7) (G (F r7))) a7))))))))))))))) jI) (d6 (X (H (F (F c8)))) (d7 fk (N (G (H (G b4)))) (d5 (c7 (X (F (G c6))) (G (G (I f3)))) (E Uo a7) (F (F r7))) (d6 (N (I (F (F c8)))) (d7 fu (N (F (F (H b4)))) (d5 (c7 (X (F (G c6))) (F (G (I f3)))) (E (a5 4031 z9) (E (a5 4031 P1) (E (a5 4031 y7) (E p7 (E C0 a7))))) jJ) (d6 (X (I (F (F c8)))) (d5 (c7 (X (F (G c6))) (I (F (I f3)))) (E (a3 Eg) (E (a3 X7) (E (a3 z9) (E (a3 P1) (E (a3 y7) (E (a3 X5) (E (a3 Vf) (E (a3 Eh) (E (a3 H8) (E (a3 H0) (E (a3 O3) (E (a3 s1) (E (a3 Dx) (E (a3 D6) (E (a3 g0) (E (a3 E3) (E (a3 N9) (E (a3 o9) (E (a3 p0) (E (a3 M6) (E (a3 Fg) a7))))))))))))))))))))) jK))))))))))))))))))))))
lemma Vn:Z nq dw 8:=V (X (G (I (I d4)))) Df
lemma Vo:Z mq dt 9:=V (N (G (I (I d4)))) Ee
lemma Vp:Z rn dp 9:=V (X (F (I (I d4)))) E2
lemma Vq:Z vj dr 7:=d9 (N (F (I m9))) (E (V (N (H (H (I d4)))) D4) (E (V (X (G (H (I d4)))) M4) (E G5 a7))) (I (G r8))
lemma Vr:Z yr dr 7:=V (N (G (H (I d4)))) Vq
lemma jL:a8 gf pb np ft gu 0x218e38e4921 9 [fu,fp,fl,fh] Oz dr=true:=by decide +kernel
lemma Vs:Z gf dr 9:=n3 (d7 fu (N (I (F (I d4)))) (d5 (c7 (X (H (F c6))) (H (I (H f3)))) (E (V (N (F (I (I d4)))) X2) a7) (I (H r8))) (d6 (N (I (I (F c8)))) (d7 fl (N (F (G (I d4)))) (d5 (c7 (X (H (F c6))) (G (I (H f3)))) (E (V (X (I (H (I d4)))) X2) a7) (H (H r8))) (d6 (X (I (F (I d4)))) (d7 fh (X (F (G (I d4)))) (d5 (c7 (X (H (F c6))) (F (I (H f3)))) (E (V (N (I (H (I d4)))) X2) a7) (G (H r8))) (d6 (X (H (I (G b6)))) (d7 fp (X (G (G (I d4)))) (d5 (c7 (X (H (F c6))) (I (H (H f3)))) (E (b7 (X (H (H (I d4)))) Bo) a7) (F (H r8))) (d6 (N (G (G (I d4)))) (d5 (c7 (X (H (F c6))) (H (H (H f3)))) (E (V (X (F (H (I d4)))) Vr) (E Bw (E M9 (E (V (N (F (H (I d4)))) D4) (E (V (X (I (G (I d4)))) D4) (E (V (N (I (G (I d4)))) D4) (E (V (N (H (G (I d4)))) (V (X (H (G (I d4)))) Tu)) a7))))))) jL)))))))))
lemma Vt:Z ie dr 9:=V (X (H (F (I d4)))) Vs
lemma Vu:Z zg dv 4:=V (X (G (F (I d4)))) P8
lemma Ei:Z nq dn 8:=V (X (I (I (H d4)))) W5
lemma Ej:Z vp dn 8:=V (N (I (I (H d4)))) Ei
lemma Ek:Z ti dn 9:=d9 (X (H (H m9))) (E Ej (E Cy (E Db (E (a5 4093 (a9 (V (X (H (I (H d4)))) (a3 I8)))) (E (a5 4093 I8) (E p6 (E Dg (E Xk (E (V (N (H (I (H d4)))) u5) a7))))))))) (H (F r8))
lemma jM:a8 gf pb np ft gh zo 9 [fx,fj,fr,fs] Pg ds=true:=by decide +kernel
lemma Vv:Z ie ds 9:=V (X (F (H (H d4)))) (n3 (d7 fj (X (I (I (F b4)))) (q6 [] (b7 (X (G (I (G c0)))) Vs)) (d6 (X (F (G (G c0)))) (d7 fx (X (H (G (F b4)))) (d5 (c7 (X (H (F c6))) (I (G (H f3)))) (E (V (N (F (F (I d4)))) y3) a7) (I (F r8))) (d6 (N (G (H (H d4)))) (d7 fr (X (I (H (I b4)))) (q6 [fx,fj] (b7 (X (F (G (F c0)))) (V (X (G (I (H d4)))) Ek))) (d6 (X (G (H (H d4)))) (d7 fs (X (I (G (F b4)))) (d5 (c7 (X (H (F c6))) (H (G (H f3)))) (E (V (N (G (I (H d4)))) y3) a7) (G (F r8))) (d6 (N (H (H (H d4)))) (d5 (c7 (X (H (F c6))) (G (G (H f3)))) (E De (E (V (X (F (I (H d4)))) q7) (E (V (N (F (I (H d4)))) u5) (E (V (X (I (H (H d4)))) u5) (E (a5 2047 (a9 (V (N (I (H (H d4)))) (a3 W1)))) (E (a5 2047 (a9 (V (X (H (H (H d4)))) (a3 H4)))) a7)))))) jM))))))))))
lemma El:Z ie dn 9:=V (X (I (G (H d4)))) Ek
lemma I1:a6 kq 8:=a9 (V (N (I (G (H d4)))) (a3 W7))
lemma I2:a6 ie 8:=a9 (V (X (H (G (H d4)))) (a3 I1))
lemma Vw:a6 gx 5:=a9 (V (X (G (G (H d4)))) (a3 D2))
lemma Em:a6 uj 5:=a9 (V (N (I (F (H d4)))) (a3 p0))
lemma Vx:a6 ro 6:=a9 (V (X (H (F (H d4)))) (a3 W2))
lemma jN:a8 gi mm lh fy ln xk 10 [63,4032,fx,fj,fs,fl,fk,fo,fh] Pk Y=true:=by decide +kernel
lemma En:a6 gi 10:=a9 (n3 (d7 fl (N (H (H (I b8)))) (d5 (c7 (I (F c6)) (H (F (I f3)))) (E Eb (E (V (X (H (I (I d4)))) Ee) a7)) (I (I r8))) (d6 (X (F (I (G b6)))) (d7 fk (N (G (H (G b4)))) (d5 (c7 (I (F c6)) (G (F (I f3)))) (E (V (N (H (I (I d4)))) Df) (E Vn a7)) (H (I r8))) (d6 (X (H (I (G d4)))) (d7 fo (N (F (F (F c8)))) (d5 (c7 (I (F c6)) (F (F (I f3)))) (E Vo (E Dt a7)) (G (I r8))) (d6 (N (I (I (G d4)))) (d7 63 (N (I (I (G b4)))) (d5 (c7 (I (F c6)) (I (I (H f3)))) (E Vp a7) (F (I r8))) (d6 (X (I (I (G d4)))) (d7 fj (N (F (I (G b4)))) (d5 (c7 (I (F c6)) (G (H (H f3)))) (E Vt a7) (H (G r8))) (d6 (N (F (F (H d4)))) (d7 fx (N (G (I (G b4)))) (d5 (c7 (I (F c6)) (F (H (H f3)))) (E (V (X (F (F (I d4)))) (d9 (I (H m9)) (E X4 (E Dy (E (V (N (H (F (I d4)))) W5) (E Vu (E Ds (E (V (N (G (F (I d4)))) Fb) a7)))))) (G (G r8)))) a7) (F (G r8))) (d6 (X (F (F (H d4)))) (d7 fh (N (F (H (G b4)))) (d5 (c7 (I (F c6)) (F (G (H f3)))) (E Vv a7) (F (F r8))) (d6 (N (G (F (H d4)))) (d7 fs (N (I (H (I b8)))) (d5 (c7 (I (F c6)) (I (F (H f3)))) (E (V (N (F (H (H d4)))) E2) a7) (I (I q3))) (d6 (X (G (F (H d4)))) (d7 4032 (N (H (I (G b4)))) (d5 (c7 (I (F c6)) (H (F (H f3)))) (E El a7) (H (I q3))) (d6 (N (H (F (H d4)))) (d5 (c7 (I (F c6)) (G (F (H f3)))) (E (a3 O7) (E (a3 M8) (E (a3 I2) (E (a3 (a9 (V (N (H (G (H d4)))) (a3 W8)))) (E (a3 W2) (E (a3 N8) (E (a3 Dh) (E (a3 Te) (E (a3 H7) (E (a3 Vw) (E (a3 (a9 (V (N (G (G (H d4)))) (a3 p0)))) (E (a3 V1) (E (a3 (a9 (V (X (F (G (H d4)))) (a3 A3)))) (E (a3 E3) (E (a3 (a9 (V (N (F (G (H d4)))) (a3 y8)))) (E (a3 (a9 (V (X (I (F (H d4)))) (a3 y8)))) (E (a3 Em) (E (a3 Vx) (E (a3 W8) a7))))))))))))))))))) jN))))))))))))))))))))
lemma Vy:a6 yc 10:=a9 (V (N (H (I (G d4)))) (a3 En))
lemma Vz:Z kt dx 9:=V (N (G (I (G d4)))) E2
abbrev Ik:=m3 c4 jd Pl dx
abbrev hQ:=D0 c4 jd jt fm gw
abbrev kD:List i3:=[⟨0,CT 0x9249259638a4 (f8 Ik),Ik⟩]
lemma jO:kD.all (hQ 14)=true:=by decide +kernel
lemma jP:a8 ix ac7 ae3 gc jp 0x8638e3 9 [] Pm ea=true:=by decide +kernel
lemma X8:Z ix ea 9:=d9 (c7 (H (G c6)) (I (I (G f3)))) (E (a5 3067 Cm) (E (a5 3067 M5) (E (a5 3067 H0) (E (b7 (X (G (I (H b6)))) (V (X (G (H (G d4)))) Cd)) a7)))) jP
lemma Wa:Z lr eb 9:=V (N (F (H (G d4)))) X8
abbrev Il:=m3 c4 jd Po eb
abbrev hU:=D0 c4 jd jt fm gw
abbrev kE:List i3:=[⟨0,CT 0x9658e4924922 (f8 Il),Il⟩]
lemma jQ:kE.all (hU 14)=true:=by decide +kernel
lemma jR:a8 ya 4308900352 61205595456 gb gw 0x8e38e38a0925 10 [] Pr dn=true:=by decide +kernel
lemma jS:a8 ux 4308900369 61205595500 jx wp wo 12 [] Ps dn=true:=by decide +kernel
lemma Wb:Z ux dn 12:=d9 (I (G m9)) (E Up (E Dz (E Ea (E (a5 4093 En) (E V7 (E Db (E Sm (E (a5 4093 Dk) (E q7 (E E2 (E Ej (E Sl (E Cz (E N7 (E (V (N (F (F (G d4)))) A0) (E (V (X (I (I (F d4)))) u5) (E Xl (E (V (N (I (I (F d4)))) l8) (E (V (X (H (I (F d4)))) l8) (E Vd (E Ei (E Ek (E (d9 (N (F (H m9))) (E N7 (E (a5 4093 O0) (E O2 (E (a5 4093 (i0 (X (F (H m9))) (E o9 (E D2 (E (a9 (V (N (H (I (F d4)))) (a3 o5))) (E (a9 (V (X (G (I (F d4)))) (a3 o5))) a7)))) (I (H q3)))) (E u4 (E (V (N (G (I (F d4)))) Ck) (E Tn (E Fb a7)))))))) jR) a7))))))))))))))))))))))) jS
abbrev Im:=m3 c4 jd Pt dq
abbrev hV:=D0 c4 jd jt fm gu
abbrev kF:List i3:=[⟨0,CT 0x24924922965 (f8 Im),Im⟩]
lemma jT:kF.all (hV 14)=true:=by decide +kernel
lemma X9:a6 tq 5:=a9 (V (N (F (H (F d4)))) (a3 s0))
lemma Wc:a6 aa3 5:=i0 (H (G m9)) (E (a9 (V (X (H (G (F d4)))) (a3 Cg))) (E V6 a7)) (H (H q3))
lemma Wd:a6 ac2 5:=a9 (V (N (H (G (F d4)))) (a3 Wc))
lemma We:a6 yf 5:=a9 (V (X (G (G (F d4)))) (a3 Wc))
lemma jU:a8 fz kd jk fq pp af3 11 [] Pv dw=true:=by decide +kernel
lemma Eo:a6 gr 8:=a9 (V (X (F (G (F d4)))) (a3 W7))
lemma jV:a8 fz kd jk fq gw 0x863962965922 11 [fp,fk] Py ds=true:=by decide +kernel
lemma Ep:a6 jy 5:=a9 (V (N (F (G (F d4)))) (a3 G6))
lemma Wf:Z jg dp 8:=V (N (I (F (F d4)))) O4
lemma Wg:Z vh dq 6:=d9 (G (G m9)) (E (V (X (H (F (F d4)))) M4) a7) (I (F q3))
lemma Wh:Z jg dr 8:=V (N (G (F (F d4)))) (d9 (c7 (X (F (H c6))) (F (G (G f3)))) (E Vq (E (a5 4087 A3) (E (a5 4087 V6) (E (V (N (H (F (F d4)))) Wg) (E (V (X (G (F (F d4)))) Wg) a7))))) (H (F q3)))
lemma Eq:a6 vi 4:=a9 (V (X (F (F (F d4)))) (a3 A3))
lemma Y0:a6 ig 7:=i0 (c7 (X (F (H c6))) (H (F (G f3)))) (E Eq (E A3 (E V6 a7))) (F (F q3))
lemma Y1:a6 jg 7:=a9 (V (N (F (F (F d4)))) (a3 Y0))
lemma Er:a6 aa4 4:=a9 (V (H (I (I e4))) (a3 A3))
lemma Wi:a6 zf 4:=a9 (V (N (F (I (I e4)))) (a3 A3))
lemma jW:a8 ik ur td ib oh ab3 9 [63,4032,fj,fs] Qj Y=true:=by decide +kernel
lemma jX:a8 fz kd jk fq ic 0x269248a2 11 [63,4032,fj,fp,fl,fk,fo,fh] Qm dv=true:=by decide +kernel
lemma jY:a8 fz kd jk fq jw uu 11 [63,4032,fj,fr,fp,fl,fk,fo,fh] Qo Y=true:=by decide +kernel
lemma Es:a6 fz 11:=a9 (n3 (d7 fk (N (G (H (G b4)))) (d5 (c7 (N (F (H c6))) (F (I (G f3)))) (E (a5 3583 (a9 (V (X (F (H (F d4)))) (a3 H9)))) (E (a5 3583 H5) (E (a5 3583 Ut) (E (a5 3583 X9) (E (a5 3583 I0) (E (a5 3583 s1) (E (a5 3583 (a9 (V (X (I (G (F d4)))) (a3 H9)))) (E (a5 3583 (a9 (V (N (I (G (F d4)))) (a3 H9)))) (E (a5 3583 Eh) (E (a5 3583 W9) (E (a5 3583 I1) (E (a5 3583 Wd) (E (a5 3583 We) (E Vn a7)))))))))))))) jU) (d6 (N (H (F (H b8)))) (d7 fp (N (H (H (G b4)))) (d7 4032 (X (G (I (H b4)))) (d5 (c7 (N (F (H c6))) (I (H (G f3)))) (E Wa a7) (G (H q3))) (d6 (N (G (G (F d4)))) (d5 (c7 (N (F (H c6))) (H (H (G f3)))) (E P9 a7) (F (H q3))))) (d6 (I (I (H e4))) (d7 fh (N (F (H (G b4)))) (d5 (c7 (N (F (H c6))) (G (H (G f3)))) (E (a5 2047 H5) (E (a5 2047 Sr) (E (a5 2047 s0) (E (a5 2047 N5) (E (a5 2047 Eo) (E (a5 2047 Wd) (E Cr (E Vv a7)))))))) jV) (d6 (N (F (F (I e4)))) (d7 fl (N (H (H (I b8)))) (d5 (c7 (N (F (H c6))) (F (H (G f3)))) (E Eb (E Vz a7)) (I (G q3))) (d6 (X (F (F (I e4)))) (d7 fo (N (F (F (F c8)))) (d5 (c7 (N (F (H c6))) (I (G (G f3)))) (E Du a7) (H (G q3))) (d6 (G (F (I e4))) (d7 4032 (N (H (I (G b4)))) (d5 (c7 (N (F (H c6))) (H (G (G f3)))) (E El a7) (G (G q3))) (d6 (H (F (I e4))) (d7 63 (N (I (I (G b4)))) (d5 (c7 (N (F (H c6))) (H (I (F f3)))) (E (a5 4094 Ep) (E (a5 4094 (a9 (V (X (I (F (F d4)))) (a3 o9)))) (E (a5 4094 I1) (E (a5 4094 (a9 (n3 (d7 63 (N (I (I (G b4)))) (d5 (c7 (G (F c6)) (G (G (G f3)))) (E (a5 4094 I2) (E Wf a7)) (F (G q3))) (d6 (N (F (I (F b6)))) (d7 fj (N (F (I (G b4)))) (d5 (c7 (G (F c6)) (I (F (G f3)))) (E (a5 4087 I2) (E Wh a7)) (G (F q3))) (d6 (X (G (I (F b8)))) (d7 fs (N (I (H (I b8)))) (d5 (c7 (G (F c6)) (G (F (G f3)))) (E (a5 4063 I2) (E (a5 4063 W1) (E (a5 4063 Y1) (E (V (I (I (I e4))) Ez) a7)))) (I (I q4))) (d6 (X (H (I (F b8)))) (d7 4032 (N (H (I (G b4)))) (d5 (c7 (G (F c6)) (F (F (G f3)))) (E El a7) (H (I q4))) (d6 (X (F (H (I e4)))) (d5 (c7 (G (F c6)) (I (I (F f3)))) (E (a3 I2) (E (a3 N9) (E (a3 Er) (E (a3 O7) (E (a3 (a9 (V (G (I (I e4))) (a3 D9)))) (E (a3 W1) (E (a3 Y1) (E (a3 Eq) (E (a3 Vb) (E (a3 (a9 (V (X (F (I (I e4)))) (a3 D9)))) (E (a3 Vc) (E (a3 Wi) (E (a3 (a9 (V (I (H (I e4))) (a3 D9)))) (E (a3 (a9 (V (H (H (I e4))) (a3 y8)))) (E (a3 (a9 (V (G (H (I e4))) (a3 W2)))) a7))))))))))))))) jW)))))))))))) (E Q0 (E Q2 (E Fc a7))))))) (G (I q4))) (d6 (I (F (I e4))) (d7 fj (N (F (I (G b4)))) (d5 (c7 (N (F (H c6))) (G (I (F f3)))) (E Vt a7) (F (I q4))) (d6 (N (F (G (I e4)))) (d7 fr (N (I (H (G b4)))) (d5 (c7 (N (F (H c6))) (F (I (F f3)))) (E (a5 4079 H5) (E (a5 4079 I1) (E N6 (E Ds (E Vu a7))))) jX) (d6 (X (F (G (I e4)))) (d5 (c7 (N (F (H c6))) (I (H (F f3)))) (E (a3 I2) (E (a3 H5) (E (a3 Eq) (E (a3 Vx) (E (a3 s0) (E (a3 X9) (E (a3 I0) (E (a3 X3) (E (a3 Th) (E (a3 s1) (E (a3 Vw) (E (a3 N5) (E (a3 (a9 (V (N (F (H (I e4)))) (a3 D2)))) (E (a3 Ep) (E (a3 Eh) (E (a3 Us) (E (a3 H8) (E (a3 Er) (E (a3 X5) (E (a3 (a9 (V (I (G (I e4))) (a3 x8)))) (E (a3 W9) (E (a3 Eo) (E (a3 I1) (E (a3 (a9 (V (H (G (I e4))) (a3 (i0 (X (F (G m9))) (E Dx (E X9 a7)) (I (H q4))))))) (E (a3 Uj) (E (a3 (a9 (V (G (G (I e4))) (a3 Dv)))) a7)))))))))))))))))))))))))) jY))))))))))))))))))))
lemma Wj:a6 yi 11:=a9 (V (H (I (H e4))) (a3 Es))
lemma Et:Z iz dp 9:=V (N (F (I (H e4)))) D8
abbrev In:=m3 c4 jd Qp dv
abbrev hW:=D0 c4 jd jt fm gw
abbrev kG:List i3:=[⟨0,CT 0x9249259e78a5 (f8 In),In⟩]
lemma jZ:kG.all (hW 14)=true:=by decide +kernel
lemma kA:a8 je 12884497 2294888 ft ip 0x8a28e3924924921 9 [] Qr dp=true:=by decide +kernel
lemma Eu:Z je dp 9:=d9 (c7 (N (F (I c6))) (G (H (F f3)))) (E D7 (E (V (I (G (H e4))) w8) (E V8 (E A0 (E V3 (E U7 (E (a5 4094 Ep) (E (a5 4094 y6) (E V0 (E I7 a7)))))))))) kA
abbrev Io:=m3 c4 jd Qt dp
abbrev hX:=D0 c4 jd jt fm pp
abbrev kH:List i3:=[⟨0,CT af2 (f8 Io),Io⟩]
lemma kB:kH.all (hX 14)=true:=by decide +kernel
lemma kC:a8 vo 4462776321 11895070734 gq gz 0x218628a2924924 8 [] Qu Y=true:=by decide +kernel
lemma Wk:a6 vo 8:=i0 (X (H (F m9))) (E Xg (E (a9 (V (I (F (H e4))) (a3 H1))) (E (a9 (V (X (H (F (H e4)))) (a3 o5))) (E o5 (E W6 (E Ts (E (a9 (V (N (H (F (H e4)))) (a3 p0))) (E (a9 (V (G (F (H e4))) (a3 x8))) (E Vl a7))))))))) kC
lemma Wl:Z jc dp 9:=d9 (c7 (X (F (F c6))) (I (G (F f3)))) (E Wf a7) (F (H q4))
lemma Ij:a6 mh 5:=a9 (V (X (F (H (G e4)))) (a3 s0))
lemma U0:a6 sc 7:=a9 (V (I (G (G e4))) (a3 Ew))
lemma eI:a8 gn nm ma gg jf af6 10 [63,4032,fx,fj,fs,fo,fh] Hs dy=true:=by decide +kernel
lemma eJ:a8 gm mr ow fv ll 0x8e18628e3925924921 10 [63,4032,fx,fj,fu] Ic dx=true:=by decide +kernel
lemma eK:a8 gm mr ow fv gz 0x249249248a4862 10 [63,4032,fx,fj,fu,fl,fk,fo,fh] Ih Y=true:=by decide +kernel
def Bm:List J:=[⟨63,0x7ffffffc00000000000000000007fff,0x380038003800e0007000f000700078007001e001c003800000000208202100100100040878f,0x7ffffffc00000000000000000007870,0x380038003800e0007000f000700078007001e001c003fffffffc0208202100100100040f870,0x380038003800e0007000f000700078007001e001c0038000000002082021001001000408000,pu,0,pu,0x41041040040040001000001001041041041040001041041041041000041041001000⟩,⟨4032,0x1fffffff800000000000000000000001fff8000,0x1c003c003c00700078007000380038007800e00000000000e001c040000400420800278f0810,0x1fffffff8000000000000000000000018708000,0x1c003c003c00700078007000380038007800e1fffffff800e001c04000040042080038708810,0x1c003c003c00700078007000380038007800e00000000000e001c04000040042080020000810,ox,0,ox,0x41000000041000040041040001041041041000041000040041001041000041000041⟩,⟨0x3f000,0x7ffffffe0000000000000000000000000007ffe0000000,0xe001c003c003800380038001c003c00000000000e003c007001e00810008208401e3c8001000,0x7ffffffe00000000000000000000000000061c20000000,0xe001c003c003800380038001c003c07ffffffe00e003c007001e008100082084061c28001000,0xe001c003c003800380038001c003c00000000000e003c007001e008100082084000008001000,oj,0,oj,0x1040001000001001001001000041001041041041000041040040001041041041041⟩,⟨0xfc0000,0x1ffffffffffffffff800000000000000000000000000001fffff80000000000,0x3000600040004000000000000000000008003000300040018006000000410c318320000100000,0x1ffffffffffffffff8000000000000000000000000000013ce7c80000000000,0x300060004000401ffffffffffffffff8080030003000400180060000004113ce7ca0000100000,0x30006000400040000000000000000000080030003000400180060000004100000020000100000,sg,0,sg,0x41041041041041040040001040001041041041041041000041041041040040040040⟩,⟨0x3f000000,0x7ffffffffffe00000000000000000000000000000000000000001ffffe0000000000000000,0xc000000000000001c000c0006000c0007000c001c003800600180010e38e00420400400002020,0x7ffffffffffe000000000000000000000000000000000000000011c71e0000000000000000,0xc007ffffffffffe1c000c0006000c0007000c001c0038006001800111c71e0420400400002020,0xc000000000000001c000c0006000c0007000c001c003800600180010000000420400400002020,os,0,os,0x40001041041041041001040041001041000041000041001041041041041000041000⟩,⟨0xfc0000000,0xfff800000000000000000000000000000000000000000000000003fe000000000000000000000,0x780078007801e000f000f800f0007800f001e003c007801e003e1041010800840810204040,0xfff8000000000000000000000000000000000000000000000000001e000000000000000000000,0xffff80078007801e000f000f800f0007800f001e003c007801e0001f041010800840810204040,0x780078007801e000f000f800f0007800f001e003c007801e00001041010800840810204040,oi,0,oi,0x41041041000000040040040000040001041041041041000000040000000000041⟩,⟨0x41041041,0xffff8000fffe00000000001fffc00000000000f80fe000007f,0x404080408040810240814100a0800000908000024004800a02000020208200000c80c20810070,0xffff8000fffe00000000001fffc000000000003003c000000f,0x404080408040810240814100a08ffff8908fffe24004800a03fffc202082000003003c081000f,0x404080408040810240814100a0800000908000024004800a02000020208200000000000810000,ol,0,ol,0x1040001000041001001000000041041040001041041041041040001001001041040⟩,⟨0x82082082,0x7ffe00000000000000000000000000000000000000000001fe0000000000000000,0x128924894488000409120a11051104890911122412484490942224400011e4108102041020081,0x7ffe00000000000000000000000000000000000000000000e00000000000000000,0x12892489448fffe409120a1105110489091112241248449094222440000e04108102041020081,0x128924894488000409120a1105110489091112241248449094222440000004108102041020081,pt,0,pt,0x41041001040001040001040041001041000000001001001041041041000000041000⟩,⟨0x104104104,0xfff80000000000000000000ffff000000000000000000000000003fe00000003f000000000000,0x91009100a20922094200000491022204440848109042808481e410400027004082040102,0xfff80000000000000000000ffff000000000000000000000000003e0000000018000000000000,0xfff8091009100a209220942ffff04910222044408481090428084be0410400018004082040102,0x91009100a209220942000004910222044408481090428084800410400000004082040102,ot,0,ot,0x40041041040001000040040040001040041041041041041000000040000000000041⟩,⟨0x208208208,0x7fff800000000000000000007fff00000003fff800000000007e00000007f0003f8000,0x20124020000140480044004200220020000220882100002100440080046008210261000308204,0x7fff800000000000000000007fff00000003fff800000000003800000001e0000f0000,0x20124027fff940480044004200220027fff22088213fffa10044008003800821021e0000f0204,0x20124020000140480044004200220020000220882100002100440080000008210200000000204,oq,0,oq,0x40000040041040040040041000001041041041040040041001001041041041041041⟩,⟨0x410410410,0xffff000000000000000000000007ffe000000000000fc0000000007f80,0x8504120212021411240000044a049202440488110812100000909100820800cc0008104087800,0xffff000000000000000000000007ffe000000000000300000000000780,0x8504120212021411240ffff44a049202440488110812107ffe909100820800300008104080780,0x8504120212021411240000044a049202440488110812100000909100820800000008104080000,oo,0,oo,0x1041040041000041040001041041000041040001000040040041000041041041000⟩,⟨gh,0x7fff80000001ffff00000000000000000001fffc0000000000001f8001f00000001fc00000,0x8200004202420800008208810482044004801000020224041010201180013000010218400408,0x7fff80000001ffff00000000000000000001fffc0000000000000e0000c000000007800000,0x827fffc2024209ffff82088104820440048011fffe0224041010200e0000c000010207800408,0x8200004202420800008208810482044004801000020224041010200000000000010200000408,oy,0,oy,0x41001041041040001001001001040041041041041041000041041041041041000001⟩]
lemma eA:Bm=m3 c4 jd Ii (B 4095):=by decide +kernel
abbrev eG:=D0 c4 jd jt fm fw
abbrev Bn:List i3:=[⟨0,CT og (f8 Bm),Bm⟩]
abbrev k5:=Bn.flatMap (fun s=>t9 c4 fm fw 13 (true,s))
abbrev m4:=Hf c4 jd jt fm fw 13
abbrev z5:=Hf c4 jd jt fm fw 12
abbrev Aw:=(k5.take 1).flatMap (t9 c4 fm fw 12)
lemma bD:(Aw.take 19).all (z5)=true:=by decide +kernel
lemma bE:(Aw.drop 19).all (z5)=true:=by decide +kernel
lemma bS:Aw.all (z5)=true:=Y5 bD bE
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma dM:(k5.take 1).all (m4)=true:=Q6 c4 jd jt fm fw 10 (k5.take 1) (by decide +kernel) bS
lemma dN:((k5.drop 1).take 1).all (m4)=true:=by decide +kernel
lemma dP:((k5.drop 2).take 1).all (m4)=true:=by decide +kernel
lemma dQ:((k5.drop 3).take 2).all (m4)=true:=by decide +kernel
lemma dR:((k5.drop 5).take 3).all (m4)=true:=by decide +kernel
lemma dS:((k5.drop 8).take 1).all (m4)=true:=by decide +kernel
abbrev Ax:=((k5.drop 9).take 1).flatMap (t9 c4 fm fw 12)
lemma bG:(Ax.take 25).all (z5)=true:=by decide +kernel
lemma bH:(Ax.drop 25).all (z5)=true:=by decide +kernel
lemma bT:Ax.all (z5)=true:=Y5 bG bH
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma dT:((k5.drop 9).take 1).all (m4)=true:=Q6 c4 jd jt fm fw 10 ((k5.drop 9).take 1) (by decide +kernel) bT
lemma dU:((k5.drop 10).take 1).all (m4)=true:=by decide +kernel
lemma dV:((k5.drop 11).take 5).all (m4)=true:=by decide +kernel
lemma dW:((k5.drop 16).take 1).all (m4)=true:=by decide +kernel
lemma cR:((k5.drop 17).take 1).all (m4)=true:=by decide +kernel
lemma cS:((k5.drop 18).take 1).all (m4)=true:=by decide +kernel
lemma cT:((k5.drop 19).take 1).all (m4)=true:=by decide +kernel
lemma cU:((k5.drop 20).take 6).all (m4)=true:=by decide +kernel
lemma cV:((k5.drop 26).take 1).all (m4)=true:=by decide +kernel
lemma cW:((k5.drop 27).take 2).all (m4)=true:=by decide +kernel
lemma cX:((k5.drop 29).take 4).all (m4)=true:=by decide +kernel
lemma cY:((k5.drop 33).take 8).all (m4)=true:=by decide +kernel
abbrev At:=((k5.drop 41).take 1).flatMap (t9 c4 fm fw 12)
lemma aY:(At.take 13).all (z5)=true:=by decide +kernel
lemma aZ:(At.drop 13).all (z5)=true:=by decide +kernel
lemma bF:At.all (z5)=true:=Y5 aY aZ
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cZ:((k5.drop 41).take 1).all (m4)=true:=Q6 c4 jd jt fm fw 10 ((k5.drop 41).take 1) (by decide +kernel) bF
lemma dB:((k5.drop 42).take 1).all (m4)=true:=by decide +kernel
lemma dC:((k5.drop 43).take 2).all (m4)=true:=by decide +kernel
lemma dD:((k5.drop 45).take 13).all (m4)=true:=by decide +kernel
lemma dE:(k5.drop 58).all (m4)=true:=by decide +kernel
lemma eD:k5.all (m4)=true:=Y5 dM (n4 dN (n4 dP (n4 dQ (n4 dR (n4 dS (n4 dT (n4 dU (n4 dV (n4 dW (n4 cR (n4 cS (n4 cT (n4 cU (n4 cV (n4 cW (n4 cX (n4 cY (n4 cZ (n4 dB (n4 dC (n4 dD dE)))))))))))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma eL:Bn.all (eG 14)=true:=Yx c4 jd jt fm fw 11 Bn (by decide +kernel) eD
abbrev cI:List ℕ:=[2015,2031,2039,2043,2045,2046,2047,3039,3055,3063,3067,3069,3070,3071,3551,3567,3575,3579,3581,3582,3583,3807,3823,3831,3835,3837,3838,3839,3935,3951,3959,3963,3965,3966,3967,3999,4015,4023,4027,4029,4030,4031,4063,4079,4087,4091,4093,4094,4095]
lemma cM:d0 c4 g6 jt fm 0 0 14 []=true:=by decide +kernel
lemma bA:(x6 fm 0 0 14 [] c4 (m3 c4 g6 [] Y)).all (fun s=>cI.any (fun m=>s.ws.map J.tt==B m))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bJ:a6 c4 14:=bC cM g9 bA (E (h8 g9 h9 (N (I (H (F b6)))) (b7 (X (H (H (F b6)))) M1)) (E (h8 g9 h9 (N (I (I (F b4)))) (b7 (N (G (G (F c0)))) W4)) (E (h8 g9 h9 (X (H (I (F b4)))) (b7 (X (G (I (G c0)))) N0)) (E (h8 g9 h9 (X (G (F (H b8)))) (b7 (N (G (F (H b8)))) X1)) (E (h8 g9 h9 (X (F (F (H b8)))) (b7 (N (H (F (F c0)))) W4)) (E (h8 g9 h9 (N (F (F (H b8)))) (b7 (X (F (H (I b4)))) W4)) (E (h8 g9 h9 (X (I (I (G b8)))) W4) (E (h8 g9 h9 (N (G (I (I c8)))) (b7 (X (F (I (I c8)))) O8)) (E (h8 g9 h9 (N (F (I (I c8)))) (b7 (X (H (F (G b8)))) O8)) (E (h8 g9 h9 (X (I (H (I c8)))) (b7 (N (I (H (I c8)))) Ce)) (E (h8 g9 h9 (N (H (G (I c8)))) (d9 (N (F (H j6))) (E Uk (E Ul (E (b7 (N (H (I (H b6)))) Bu) (E (V (X (I (G (I c8)))) Cn) (E (V (N (I (G (I c8)))) Uk) (E (b7 (X (G (I (H b6)))) (V (X (H (G (I c8)))) Xn)) a7)))))) (F (F r5)))) (E (h8 g9 h9 (X (G (G (I c8)))) (b7 (X (F (I (G b8)))) O8)) (E (h8 g9 h9 (N (G (G (I c8)))) (b7 (X (F (G (F b8)))) O8)) (E (h8 g9 h9 (X (F (G (I c8)))) O8) (E (h8 g9 h9 (N (F (G (I c8)))) (b7 (X (I (F (I c8)))) M1)) (E (h8 g9 h9 (X (G (F (I c8)))) (V (N (H (F (I c8)))) Um)) (E (h8 g9 h9 (X (G (H (H c8)))) (b7 (N (G (H (H c8)))) O9)) (E (h8 g9 h9 (X (F (H (H c8)))) (b7 (N (I (G (H b6)))) O9)) (E (h8 g9 h9 (N (F (H (H c8)))) (b7 (X (I (G (H c8)))) O9)) (E (h8 g9 h9 (N (I (G (H c8)))) (b7 (N (H (G (I b4)))) O9)) (E (h8 g9 h9 (X (H (G (H c8)))) O9) (E (h8 g9 h9 (N (H (G (H c8)))) (b7 (X (G (G (H c8)))) M1)) (E (h8 g9 h9 (X (F (G (H c8)))) (V (N (G (G (H c8)))) Ex)) (E (h8 g9 h9 (N (F (G (H c8)))) (b7 (N (I (G (G b8)))) N0)) (E (h8 g9 h9 (X (I (F (H c8)))) (b7 (N (I (F (H c8)))) X1)) (E (h8 g9 h9 (X (H (F (H c8)))) Xh) (E (h8 g9 h9 (N (H (F (H c8)))) Ex) (E (E5 (c7 (N (H (F c6))) (F (F (H f3)))) (E Eb (E (a5 3839 P2) (E (a5 3839 Vy) (E Td (E W5 (E (V (X (G (I (G d4)))) O6) (E Vz (E (V (X (F (I (G d4)))) D8) a7)))))))) jO) (E (h8 g9 h9 (N (F (I (G d4)))) (b7 (X (I (H (G d4)))) G3)) (E (h8 g9 h9 (N (I (H (G d4)))) (b7 (X (G (G (G b6)))) G3)) (E (h8 g9 h9 (X (H (H (G d4)))) (b7 (N (F (F (I b4)))) N0)) (E (h8 g9 h9 (N (H (H (G d4)))) (b7 (X (I (I (F b6)))) G3)) (E (E5 (c7 (N (H (F c6))) (H (I (G f3)))) (E (a5 3965 P2) (E (V (N (G (H (G d4)))) X8) (E (V (X (F (H (G d4)))) X8) (E Wa (E Tt (E (V (X (I (G (G d4)))) (d9 (N (H (H m9))) (E Ul a7) (G (I q3)))) (E (b7 (N (G (H (I c8)))) (V (N (I (G (G d4)))) O4)) (E (b7 (N (G (H (I c8)))) Ei) a7)))))))) jQ) (E (h8 g9 h9 (X (H (G (G d4)))) (b7 (X (F (H (G b6)))) G3)) (E (h8 g9 h9 (N (H (G (G d4)))) G3) (E (h8 g9 h9 (X (G (G (G d4)))) (b7 (N (G (G (G d4)))) M1)) (E (h8 g9 h9 (X (H (F (G d4)))) (V (N (I (F (G d4)))) (d9 (G (H m9)) (E (V (X (F (G (G d4)))) y3) (E (V (N (F (G (G d4)))) Ve) (E (V (X (I (F (G d4)))) y3) a7))) (F (I q3))))) (E (h8 g9 h9 (N (H (F (G d4)))) (b7 (X (G (F (G d4)))) N0)) (E (h8 g9 h9 (N (G (F (G d4)))) (b7 (X (F (F (G d4)))) X1)) (E (h8 g9 h9 (X (F (I (F d4)))) (b7 (N (F (I (F d4)))) Wb)) (E (h8 g9 h9 (N (I (H (F d4)))) (V (X (I (H (F d4)))) Um)) (E (E5 (c7 (N (H (F c6))) (G (I (G f3)))) (E (V (X (H (H (F d4)))) H3) (E V4 (E (a5 4031 P2) (E (a5 4031 Dl) (E (V (N (H (H (F d4)))) N3) (E D8 (E (V (X (G (H (F d4)))) D8) a7))))))) jT) (E (h8 g9 h9 (N (G (H (F d4)))) M1) (E (E5 (c7 (N (H (F c6))) (H (H (F f3)))) (E Bz (E (a5 4079 Wj) (E (V (G (I (H e4))) p6) (E N6 (E (V (X (F (I (H e4)))) Ej) (E (V (I (H (H e4))) Et) (E Vh (E (V (H (H (H e4))) Et) a7)))))))) jZ) (E (h8 g9 h9 (G (H (H e4))) (d9 (N (F (G m9))) (E Ce a7) (H (H q4)))) (E (h8 g9 h9 (X (F (H (H e4)))) X1) (E (h8 g9 h9 (N (F (H (H e4)))) Wb) (E (E5 (c7 (N (H (F c6))) (F (H (F f3)))) (E Eu (E Vp (E (a5 4094 H6) (E (a5 4094 Es) (E (a5 4094 P2) (E Q2 (E (V (H (G (H e4))) D8) (E Et (E (V (G (G (H e4))) Eu) (E (d9 (I (F m9)) (E N3 a7) (G (H q4))) (E (a5 4094 Dm) (E (a5 4094 Ti) (E (a5 4094 (a9 (V (X (F (G (H e4)))) (a3 W3)))) (E (a5 4094 Uy) a7)))))))))))))) kB) (E (Yf eA (c7 (N (H (F c6))) (N (F (F p5)))) (E (a5 4095 Dh) (E (a5 4095 V2) (E (a5 4095 X7) (E (a5 4095 Eg) (E (a5 4095 D3) (E (a5 4095 N8) (E (a5 4095 Cb) (E (a5 4095 Co) (E (a5 4095 Ss) (E (a5 4095 H5) (E (a5 4095 W9) (E (a5 4095 Dd) (E (a5 4095 H6) (E (a5 4095 (a9 (V (N (F (G (H e4)))) (a3 Dv)))) (E (a5 4095 Wk) (E (a5 4095 (a9 (V (X (F (F (H e4)))) (a3 Wk)))) (E (a5 4095 Tj) (E (a5 4095 Dm) (E (a5 4095 (a9 (n3 (d7 fs (N (I (H (I b8)))) (d5 (c7 (N (F (F c6))) (H (G (F f3)))) (E (V (N (F (F (H e4)))) p7) (E (V (I (I (G e4))) Wl) a7)) (I (G q4))) (d6 (I (I (F e4))) (d7 fj (N (F (I (G b4)))) (d5 (c7 (N (F (F c6))) (F (G (F f3)))) (E Vr (E (d9 (c7 (X (F (F c6))) (G (G (F f3)))) (E Wh a7) (H (G q4))) a7)) (G (G q4))) (d6 (N (F (F (G e4)))) (d7 4032 (N (H (I (G b4)))) (d5 (c7 (N (F (F c6))) (I (F (F f3)))) (E Y2 (E (V (H (I (G e4))) O4) a7)) (F (G q4))) (d6 (X (F (F (G e4)))) (d7 63 (N (I (I (G b4)))) (d5 (c7 (N (F (F c6))) (H (F (F f3)))) (E O4 (E Wl a7)) (I (F q4))) (d6 (G (F (G e4))) (d7 fh (N (F (H (G b4)))) (d5 (c7 (N (F (F c6))) (G (F (F f3)))) (E C1 a7) (H (F q4))) (d6 (H (F (G e4))) (d7 fo (N (F (F (F c8)))) (d5 (c7 (N (F (F c6))) (I (I p5))) (E (d9 (c7 (X (F (F c6))) (F (F (F f3)))) (E (V (G (I (G e4))) Fa) (E (V (X (F (I (G e4)))) H2) (E (V (N (F (I (G e4)))) H2) (E (d9 (G (F m9)) (E Tz (E Uh (E (V (H (H (G e4))) (d9 (N (H (F m9))) (E (V (I (H (G e4))) l8) (E Xo a7)) (G (F q4)))) a7))) (F (F q4))) a7)))) (I (I q5))) a7) (H (I q5))) (d6 (I (F (G e4))) (d7 fx (N (G (I (G b4)))) (d5 (c7 (N (F (F c6))) (H (I p5))) (E Tr a7) (G (I q5))) (d6 (N (F (G (G e4)))) (d7 fp (N (H (H (G b4)))) (d5 (c7 (N (F (F c6))) (G (I p5))) (E (a5 3967 y6) (E (a5 3967 W0) (E (a5 3967 (a9 (V (G (H (G e4))) (a3 y8)))) (E (a5 3967 Sq) (E (a5 3967 Er) (E (a5 3967 Wi) (E (a5 3967 Xr) (E (a5 3967 Ij) (E (a5 3967 (a9 (V (N (F (H (G e4)))) (a3 y8)))) (E (a5 3967 U0) (E (a5 3967 Y1) (E (a5 3967 Y0) (E U5 a7))))))))))))) eI) (d6 (X (F (G (G e4)))) (d5 (c7 (N (F (F c6))) (F (I p5))) (E (a3 Ij) (E (a3 (a9 (V (H (G (G e4))) (a3 Y6)))) (E (a3 U0) (E (a3 (a9 (V (G (G (G e4))) (a3 Y0)))) (E (a3 Y1) (E (a3 Y0) a7)))))) (F (I q5)))))))))))))))))))))) (E (a5 4095 Tf) (E (a5 4095 Dl) (E (a5 4095 Vy) (E (a5 4095 En) (E (a5 4095 (a9 (n3 (d7 fj (N (F (I (G b4)))) (d5 (c7 (G (G c6)) (I (H p5))) (E G7 (E (V (H (I (F e4))) G7) a7)) (I (H q5))) (d6 (X (F (G (G c0)))) (d7 fx (N (G (I (G b4)))) (d7 fl (N (F (I (F e4)))) (d5 (c7 (G (G c6)) (H (H p5))) (E (b7 (N (I (F (H c8)))) X0) (E (b7 (N (I (F (H c8)))) Vm) (E (b7 (N (I (F (H c8)))) (V (G (I (F e4))) (d9 (X (F (F m9))) (E (a5 4091 D3) (E (a5 4091 H4) (E (a5 4091 Cv) a7))) (H (H q5))))) (E (b7 (X (F (I (F e4)))) Dj) a7)))) (G (H q5))) (d6 (I (H (F e4))) (d5 (c7 (G (G c6)) (G (H p5))) (E Sb a7) (F (H q5))))) (d6 (N (G (H (H d4)))) (d7 4032 (N (H (I (G b4)))) (d5 (c7 (G (G c6)) (F (H p5))) (E Dz (E Ea a7)) (I (G q5))) (d6 (X (F (F (F e4)))) (d7 fu (N (F (F (H b4)))) (d5 (c7 (G (G c6)) (I (G p5))) (E V4 a7) (H (G q5))) (d6 (G (F (F e4))) (d7 fl (N (H (H (I b8)))) (d7 63 (H (G (F e4))) (d5 (c7 (G (G c6)) (H (G p5))) (E (V (H (H (F e4))) X8) a7) (G (G q5))) (d6 (G (G (F e4))) (d5 (c7 (G (G c6)) (G (G p5))) (E (a5 3839 W8) (E (a5 3839 p0) (E (a5 3839 E3) (E (a5 3839 o9) (E (V (G (H (F e4))) w8) (E (a5 3839 y6) (E (a5 3839 (a9 (V (X (F (H (F e4)))) (a3 Y6)))) (E (a5 3839 (a9 (V (N (F (H (F e4)))) (a3 O1)))) (E Dj (E (V (I (G (F e4))) (d9 (N (F (F m9))) (E (a5 4094 p0) (E D7 (E (a5 4094 Tq) a7))) (F (G q5)))) (E (a5 3839 y7) (E (a5 3839 O1) a7)))))))))))) eJ))) (d6 (N (H (F (F e4)))) (d7 63 (N (I (I (G b4)))) (d5 (c7 (G (G c6)) (F (G p5))) (E Eu a7) (I (F q5))) (d6 (X (H (F (F e4)))) (d7 fh (N (F (H (G b4)))) (d5 (c7 (G (G c6)) (I (F p5))) (E N4 a7) (H (F q5))) (d6 (I (F (F e4))) (d7 fo (N (F (F (F c8)))) (d5 (c7 (G (G c6)) (H (F p5))) (E Vo a7) (G (F q5))) (d6 (N (F (G (F e4)))) (d7 fk (N (G (H (G b4)))) (d5 (c7 (G (G c6)) (G (F p5))) (E Un a7) (F (F q5))) (d6 (X (F (G (F e4)))) (d5 (c7 (G (G c6)) (X (F (F p5)))) (E (a3 N8) (E (a3 y7) (E (a3 p0) (E (a3 D3) (E (a3 y6) (E (a3 Em) (E (a3 o9) (E (a3 G4) (E (a3 G6) a7))))))))) eK)))))))))))))))))))))) (E (a5 4095 Su) (E (a5 4095 Wj) (E (a5 4095 P2) (E (a5 4095 y6) (E (a5 4095 N5) (E (a5 4095 X3) (E (a5 4095 Em) (E (a5 4095 X9) (E (a5 4095 P6) (E (a5 4095 O7) (E (a5 4095 M5) (E (a5 4095 I0) (E (a5 4095 D6) (E (a5 4095 Cu) (E (a5 4095 We) (E (a5 4095 Es) (E (a5 4095 W7) (E (a5 4095 I1) (E (a5 4095 Eo) (E (a5 4095 Ew) (E (a5 4095 U0) (E (a5 4095 (a9 (V (N (F (F (F e4)))) (a3 U0)))) a7)))))))))))))))))))))))))))))))))))))))))))))) eL) a7)))))))))))))))))))))))))))))))))))))))))))))))))
theorem refute_core (C:Circuit) (hF:∀ g ∈ C.gates,Bg g)
  (hN:PEqualNP.NotBracket.notCount C ≤ 1) (hs:C.size ≤ 14)
  (hrep:PEqualNP.Represents.Represents (fun (u:Fin 6) (v:Fin 6)=>(5013543441:ℕ).testBit (6*u.val+v.val)) C):False:=by
 have hinv:∀ i,j8 c4 (Ev c4) (g7 z8 i):=by
  intro i;by_cases h:i < 12
  . have hm:=List.all_eq_true.mp cO i (List.mem_range.mpr h)
    simp only [Bool.or_eq_true,Nat.beq_eq,CB] at hm
    rcases hm with (h0 | h1) | hmem
    . exact Or.inl h0
    . exact Or.inr (Or.inl h1)
    . by_cases hx0:g7 z8 i=0
      . exact Or.inl hx0
      . by_cases hx1:g7 z8 i=c4
        . exact Or.inr (Or.inl hx1)
        . obtain ⟨u,hu,heq⟩:=List.mem_map.mp hmem
          exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u,hu,heq⟩),hx0,hx1⟩))
  . exact Or.inl (bO Hd (Nat.le_of_not_lt h))
 have hfin:g7 (L2 C.gates z8) C.output=g6:=by
  rw [← cN,g7,bW,CR]
  congr 1;unfold z8;rw [CR]
  apply List.map_congr_left;intro p _;exact hrep p.1 p.2
 have hb:=K1 (nu2:=1) (bX C.gates hF J4.1 J4.2.1 12 z8 (Ev c4) Hd eB hinv C.output hfin) hs (by rw [Ye];exact hN)
 rw [← J4.2.2] at hb
 exact bJ hb
end CircP
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity in
theorem eH (C:Circuit) (hf:FanInTwo C)
  (_:NestedCover.ReadsBack 12 C)
  (hn:PEqualNP.NotBracket.notCount C ≤ 1)
  (hr:PEqualNP.Represents.Represents (fun (u v:Fin 6) =>
   (5013543441:ℕ).testBit (6*u.val+v.val)) C):15 ≤ C.size:=by
 by_contra h
 exact PEqualNP.Outside.V_meta_124765__k15_aux.refute_core C
  (fun g hg=>⟨(hf g hg).1,(hf g hg).2⟩) hn (by omega) hr
def Bi:PEqualNP.CircuitLowerBounds.Circuit:=⟨[⟨.or,[3,9]⟩,⟨.or,[1,6]⟩,⟨.or,[4,8]⟩,⟨.or,[2,11]⟩,⟨.or,[7,12]⟩,⟨.or,[0,12]⟩,⟨.or,[5,16]⟩,⟨.or,[11,18]⟩,⟨.and,[14,19]⟩,⟨.or,[10,13]⟩,⟨.or,[12,13]⟩,⟨.and,[17,21]⟩,⟨.and,[15,22]⟩,⟨.or,[20,24]⟩,⟨.or,[23,25]⟩],26⟩
theorem eF:PEqualNP.MetaComplexity.FanInTwo Bi:=by
 intro g hg
 simp only [Bi,List.mem_cons,List.not_mem_nil,or_false] at hg
 rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
end
end PEqualNP.Outside.V_meta_124765__k15_aux
open PEqualNP.Outside.V_meta_124765__k15_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_124765__k15 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 5013543441 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.NotBracket.notCount C ≤ 1 →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 5013543441 (6 * i.val + j.val)) C →
  15 ≤ C.size) := by
  refine ⟨⟨Bi, eF, ?_, ?_, ?_, ?_⟩, fun C hb hrb hn hr => eH C hb hrb hn hr⟩
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · unfold PEqualNP.NotBracket.notCount
    decide +kernel
  · decide +kernel
  · unfold PEqualNP.Represents.Represents
    decide +kernel
