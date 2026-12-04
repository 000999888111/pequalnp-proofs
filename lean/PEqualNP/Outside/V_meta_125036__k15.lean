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
namespace PEqualNP.Outside.V_meta_125036__k15_aux
open Bool renaming rec -> AA, and_left_comm -> AY, and_assoc -> BA, and_self -> BF, toNat_true -> BG, noConfusion -> BX, or_true -> BZ, or_eq_false_iff -> CF, or_assoc -> CN
open Nat renaming rec -> AB, zero_lt_succ -> AD, testBit_mod_two_pow -> AK, testBit_div_two_pow -> AL, succ_lt_succ -> AS, testBit_shiftRight -> AZ, shiftRight_eq_div_pow -> BM, testBit_two_pow_of_ne -> BN, le_succ_of_le -> BO, pow_mul -> BP, zero_or -> BQ, xor_assoc -> BR, testBit_two_pow_self -> BS, mul -> BY, testBit_and -> CB, le_refl -> CE, pred -> CG, pow -> CH, add_comm -> CQ, and_zero -> CR, beq_refl -> CT
open List renaming rec -> AC, toFinset_cons -> AE, range -> AF, eq_nil_of_length_eq_zero -> AG, any_map -> AN, any_eq_false -> AO, getD_cons_zero -> AT, getD_cons_succ -> AU, map_append -> AW, append_of_mem -> AX, mem_append_right -> BB, mem_flatMap -> BC, filter_cons -> BD, perm_middle -> BE, mem_singleton -> BL, reverse_nil -> BW, length_pos_of_mem -> CA, contains_iff_mem -> CC, take_append_drop -> CD, filter_sublist -> CM, map_map -> CS
open Finset renaming insert_eq_of_mem -> AH, disjoint_empty_right -> AI, union_subset_union_right -> AJ, mem_image_of_mem -> AM, filter_insert -> AP, singleton_injective -> AQ, mem_union -> AR, empty_subset -> AV, insert_erase -> BH, notMem_empty -> BJ, insert_comm -> BK, pair_comm -> BT, filter_singleton -> BU, card_pair -> BV, union_subset -> CI, union_insert -> CJ, filter_union -> CK, image_insert -> CL, card -> CU
open Function renaming comp -> CO, Injective -> CP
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
lemma ar(x y i:ℕ):(x&&&y).testBit i=(x.testBit i&&y.testBit i):=CB x y i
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
lemma bu{α:Type*}[BEq α][LawfulBEq α]{a:α}{l:List α}:l.contains a=true↔a∈l:=CC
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
def Hw (isU:ac) (A:ad α) (z:α):Prop :=
 match isU with
 | false=>∃ a b,a≠b/\A={a,b}/\z ∈ bop a b
 | true=>∃ a,A={a}/\z ∈ uop a
def t1 (isU:ac) (s:ad α) (z:α) (s':ad α):Prop:=∃ A d:ad α,Hw bop uop isU A z/\z ∉ s/\s=A ∪ d/\s'=insert z d
def j2:ℕ->W α->ad α->Prop
 | _,[],s=>s={goal}
 | nu,z::zs,s=>∃ s',
   (t1 bop uop false s z s'/\j2 nu zs s') \/
   (0 < nu/\t1 bop uop true s z s'/\j2 (nu - 1) zs s')
variable {bop uop goal}
lemma E5 {k d nu2:ℕ} {av:ad α} (h:l5 bop uop goal k d av) (f:d<=nu2) :
  l5 bop uop goal k nu2 av:=by
 induction k generalizing d nu2 av with
 | zero=>exact h
 | succ k ih =>
  rcases h with e | ⟨a,ha,b,hb,g,z,hz,tail⟩ | ⟨hpos,a,ha,z,hz,tail⟩
  . exact inl (ih e f)
  . exact inr (inl ⟨a,ha,b,hb,g,z,hz,ih tail f⟩)
  . exact inr (inr ⟨by omega,a,ha,z,hz,ih tail (by omega)⟩)
lemma S3 {k n d nu2:ℕ} {av:ad α} (h:l5 bop uop goal k d av)
  (f:k<=n) (e:d<=nu2):l5 bop uop goal n nu2 av:=by
 have h1:l5 bop uop goal k nu2 av:=E5 h e
 induction f with
 | refl=>exact h1
 | step _ ih=>exact inl ih
lemma H2 {k nu:ℕ} {av1 av2:ad α} (h:l5 bop uop goal k nu av1) (d:av1 ⊆ av2) :
  l5 bop uop goal k nu av2:=by
 induction k generalizing nu av1 av2 with
 | zero=>exact d h
 | succ k ih =>
  rcases h with e | ⟨a,ha,b,hb,g,z,hz,tail⟩ | ⟨f,a,ha,z,hz,tail⟩
  . exact inl (ih e d)
  . exact inr (inl ⟨a,d ha,b,d hb,g,z,hz,ih tail (ce z d)⟩)
  . exact inr (inr ⟨f,a,d ha,z,hz,ih tail (ce z d)⟩)
lemma Ab {u un:ℕ} {d av1 av2:ad α}
  (h:n4 bop uop u un d av1) (f:av2 ⊆ av1):n4 bop uop u un d av2:=by
 induction u generalizing un d with
 | zero=>exact f.trans h
 | succ u ih =>
  rcases h with e | ⟨a,ha,b,hb,i,z,hz,tail⟩ | ⟨g,a,ha,z,hz,tail⟩
  . exact inl (ih e)
  . exact inr (inl ⟨a,ha,b,hb,i,z,hz,ih tail⟩)
  . exact inr (inr ⟨g,a,ha,z,hz,ih tail⟩)
lemma Gx {u un m mn:ℕ} {d av:ad α}
  (hr:n4 bop uop u un d av) (hb:l5 bop uop goal m mn av) :
  l5 bop uop goal (u+m) (un+mn) d:=by
 induction u generalizing un d with
 | zero=>simpa using E5 (H2 hb hr) (Nat.le_add_left mn un)
 | succ u ih =>
  rw[Nat.succ_add];rcases hr with e | ⟨a,ha,b,hb',g,z,hz,tail⟩ | ⟨hpos,a,ha,z,hz,tail⟩
  . exact inl (ih e)
  . exact inr (inl ⟨a,ha,b,hb',g,z,hz,ih tail⟩)
  . have f:un - 1+mn=un+mn - 1:=by omega
    exact inr (inr ⟨by omega,a,ha,z,hz,f ▸ ih tail⟩)
lemma Gj {u un:ℕ} {d av:ad α} (h:n4 bop uop u un d av) :
 n4 bop uop (u+1) un d av:=inl h
lemma Gl {u un:ℕ} {d av:ad α} (h:n4 bop uop u un d av)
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
lemma Gm {u un:ℕ} {d av:ad α} (h:n4 bop uop u un d av)
  {a z:α} (ha:a ∈ av) (hz:z ∈ uop a) :
  n4 bop uop (u+1) (un+1) d (insert z av):=by
 induction u generalizing un d with
 | zero =>
  exact inr (inr ⟨AD un,a,h ha,z,hz,ce z h⟩)
 | succ u ih =>
  rcases h with e | ⟨x,hx,y,hy,f,w,hw,tail⟩ | ⟨hpos,x,hx,w,hw,tail⟩
  . exact inl (ih e)
  . exact inr (inl ⟨x,hx,y,hy,f,w,hw,ih tail⟩)
  . have g:(un - 1)+1=un:=by omega
    exact inr (inr ⟨AD un,x,hx,w,hw,by simpa[g] using ih tail⟩)
lemma Gg {u un:ℕ} {h s s':ad α} {z:α} {isU:ac}
  (hr:n4 bop uop u un h s) (hs:t1 bop uop isU s z s') :
  n4 bop uop (u+1) (un+isU.toNat) h s':=by
 rcases hs with ⟨A,f,g,_,d,rfl⟩;have e:f ⊆ s:=d ▸ cr
 cases isU with
 | false =>
  rcases g with ⟨a,b,i,rfl,hz⟩;have ha:a ∈ s:=d ▸ bx _ (by simp);have hb:b ∈ s:=d ▸ bx _ (by simp);simpa using Ab (Gl hr ha hb i hz) (ce z e)
 | true =>
  rcases g with ⟨a,rfl,hz⟩;have ha:a ∈ s:=d ▸ bx _ (by simp);simpa using Ab (Gm hr ha hz) (ce z e)
lemma Gh {d nu2:ℕ} {zs:W α} {s:ad α}
  (h:j2 bop uop goal d zs s) (g:d<=nu2) :
  j2 bop uop goal nu2 zs s:=by
 induction zs generalizing d nu2 s with
 | nil=>exact h
 | cons z zs ih =>
  rcases h with ⟨s',⟨f,e⟩ | ⟨hpos,f,e⟩⟩
  . exact ⟨s',inl ⟨f,ih e g⟩⟩
  . exact ⟨s',inr ⟨by omega,f,ih e (by omega)⟩⟩
lemma Gv {k nu:ℕ} {av:ad α} (h:l5 bop uop goal k nu av) :
  ∃ zs:W α,zs.length<=k/\∃ s ⊆ av,j2 bop uop goal nu zs s:=by
 induction k generalizing nu av with
 | zero=>exact ⟨[],CE 0,{goal},Finset.singleton_subset_iff.mpr h,rfl⟩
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
      let s:ad α:=({a,b}:ad α) ∪ d;have hs:s ⊆ av:=CI (Finset.insert_subset ha (Finset.singleton_subset_iff.mpr hb)) j
      refine ⟨z::zs,Nat.succ_le_succ e,s,hs,insert z d,
       inl ⟨⟨{a,b},d,⟨a,b,n,rfl,hz⟩,fun hm=>f (hs hm),rfl,rfl⟩,?_⟩⟩
      simpa[d,BH g] using i
  . obtain ⟨zs,e,t,ht,i⟩:=ih tail
    by_cases sub:t ⊆ av
    . exact ⟨zs,BO e,t,sub,Gh i (by omega)⟩
    . have g:z ∈ t:=by
       by_contra hn;apply sub;intro u hu;rcases bh.mp (ht hu) with rfl | ok
       . exact False.elim (hn hu)
       . exact ok
      have f:z ∉ av:=fun hh=>sub ((AH hh) ▸ ht);let d:=t.erase z
      have j:d ⊆ av:=by
       intro u hu;have hu':=cu.mp hu;exact (bh.mp (ht hu'.2)).resolve_left hu'.1
      let s:ad α:={a} ∪ d;have hs:s ⊆ av:=CI (Finset.singleton_subset_iff.mpr ha) j
      refine ⟨z::zs,Nat.succ_le_succ e,s,hs,insert z d,
       inr ⟨m,⟨{a},d,⟨a,rfl,hz⟩,fun hm=>f (hs hm),rfl,rfl⟩,?_⟩⟩
      simpa[d,BH g] using i
lemma Gb {nu:ℕ} {zs:W α} {s:ad α} (h:j2 bop uop goal nu zs s) :
  l5 bop uop goal zs.length nu s:=by
 induction zs generalizing nu s with
 | nil=>change s={goal} at h;rw[h];exact dd goal
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,e,i,_,d,rfl⟩,g⟩ | ⟨j,⟨A,e,i,_,d,rfl⟩,g⟩⟩
  . have hb:=ih g;have f:insert z e ⊆ insert z s:=ce z (d ▸ cr);rcases i with ⟨a,b,k,rfl,hz⟩
    exact inr (inl ⟨a,d ▸ bx _ (by simp),
     b,d ▸ bx _ (by simp),k,z,hz,H2 hb f⟩)
  . have hb:=ih g;have f:insert z e ⊆ insert z s:=ce z (d ▸ cr);rcases i with ⟨a,rfl,hz⟩;exact inr (inr ⟨j,a,d ▸ bx _ (by simp),z,hz,H2 hb f⟩)
lemma p4 {nu:ℕ} {zs:W α} {s:ad α} (h:j2 bop uop goal nu zs s) :
  s.card<=zs.length+1:=by
 induction zs generalizing nu s with
 | nil=>change s={goal} at h;simp[h]
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,d,⟨a,b,_,rfl,_⟩,e,rfl,rfl⟩,g⟩ |
            ⟨_,⟨A,d,⟨a,rfl,_⟩,e,rfl,rfl⟩,g⟩⟩
  . have f:z ∉ d:=fun hm=>e (bw _ hm);have ht:=ih g;rw[bv f] at ht;have hu:=cf ({a,b}:ad α) d;have h1:=ct a {b};simp only[cd] at h1;simp only[bg];omega
  . have f:z ∉ d:=fun hm=>e (bw _ hm);have ht:=ih g;rw[bv f] at ht;have hu:=cf ({a}:ad α) d;simp only[cd,bg] at hu ⊢;omega
lemma cL (D:α->Prop) (hd:D goal)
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
lemma cM (D:α->Prop) (hd:D goal)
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
lemma Aj (D:α->Prop) (hd:D goal)
  (i:∀ a b,∀ z ∈ bop a b,D z->D a\/D b)
  {nu:ℕ} {zs:W α} {s:ad α} (h:j2 bop uop goal nu zs s) (hc:s.card=zs.length+1) :
  ∃ w ∈ s,D w:=by
 induction zs generalizing nu s with
 | nil=>change s={goal} at h;exact ⟨goal,by simp[h],hd⟩
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,d,⟨a,b,_,rfl,hz⟩,e,rfl,rfl⟩,g⟩ |
            ⟨_,⟨A,d,⟨a,rfl,_⟩,e,rfl,rfl⟩,g⟩⟩
  . have f:z ∉ d:=fun hm=>e (bw _ hm);have ht:=p4 g;rw[bv f] at ht;have hu:=cf ({a,b}:ad α) d;have h1:=ct a {b};simp only[cd] at h1
    have hcard':(insert z d).card=zs.length+1:=by
     rw[bv f];simp only[bg] at hc;omega
    obtain ⟨w,hw,hD⟩:=ih g hcard';rcases bh.mp hw with rfl | hw
    . rcases i a b w hz hD with ha | hb
      . exact ⟨a,bx _ (by simp),ha⟩
      . exact ⟨b,bx _ (by simp),hb⟩
    . exact ⟨w,bw _ hw,hD⟩
  . have f:z ∉ d:=fun hm=>e (bw _ hm);have ht:=p4 g;rw[bv f] at ht;have hu:=cf ({a}:ad α) d;simp only[cd,bg] at hu hc;omega
end Live
section Por
variable (bop:ℕ->ℕ->ad ℕ) (uop:ℕ->ad ℕ) (goal:ℕ)
def L3 (isU:ac) (ls:ℕ) (s:ad ℕ) (z:ℕ) (s':ad ℕ):Prop:=∃ A d:ad ℕ,Hw bop uop isU A z/\(ls=0\/ls ∈ A\/ls < z)/\z ∉ s/\s=A ∪ d/\s'=insert z d
def n9:ℕ->ℕ->W ℕ->ad ℕ->Prop
 | _,_,[],s=>s={goal}
 | nu,ls,z::zs,s=>∃ s',
   (L3 bop uop false ls s z s'/\n9 nu z zs s') \/
   (0 < nu/\L3 bop uop true ls s z s'/\n9 (nu - 1) z zs s')
variable {bop uop goal}
lemma o6 {nu ls:ℕ} {zs:W ℕ} {s:ad ℕ} (h:n9 bop uop goal nu ls zs s) :
  j2 bop uop goal nu zs s:=by
 induction zs generalizing nu ls s with
 | nil=>exact h
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,d,f,_,hz,hs,hs'⟩,e⟩ | ⟨g,⟨A,d,f,_,hz,hs,hs'⟩,e⟩⟩
  . exact ⟨s',inl ⟨⟨A,d,f,hz,hs,hs'⟩,ih e⟩⟩
  . exact ⟨s',inr ⟨g,⟨A,d,f,hz,hs,hs'⟩,ih e⟩⟩
lemma cR {nu ls:ℕ} {zs:W ℕ} {s:ad ℕ}
  (h:n9 bop uop goal nu ls zs s) (hc:s.card=zs.length+1) :
  n9 bop uop goal 0 ls zs s:=by
 induction zs generalizing nu ls s with
 | nil=>exact h
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,d,i,j,e,hs,rfl⟩,g⟩ | ⟨_,⟨A,d,i,_,e,hs,rfl⟩,g⟩⟩
  . have f:z ∉ d:=fun hm=>e (hs ▸ bw _ hm);have ht:=p4 (o6 g);rw[bv f] at ht;rcases i with ⟨a,b,k,rfl,hz⟩;have hu:=cf ({a,b}:ad ℕ) d;have h1:=ct a {b};simp only[cd] at h1
    have hcard':(insert z d).card=zs.length+1:=by
     rw[bv f];rw[hs] at hc;simp only[bg] at hc;omega
    exact ⟨insert z d,inl ⟨⟨{a,b},d,⟨a,b,k,rfl,hz⟩,j,e,hs,rfl⟩,ih g hcard'⟩⟩
  . have f:z ∉ d:=fun hm=>e (hs ▸ bw _ hm);have ht:=p4 (o6 g);rw[bv f] at ht;rcases i with ⟨a,rfl,_⟩;have hu:=cf ({a}:ad ℕ) d;rw[hs] at hc;simp only[cd,bg] at hu hc;omega
lemma dT {k j:ac} {s0 s1 g9:ad ℕ} {z1 z2:ℕ}
  (h1:t1 bop uop k s0 z1 s1) (h2:t1 bop uop j s1 z2 g9)
  (v:¬ L3 bop uop j z1 s1 z2 g9) :
  (∃ s' ⊆ s0,t1 bop uop k s' z1 g9) \/
  (z2 < z1/\∃ sm,t1 bop uop j s0 z2 sm/\t1 bop uop k sm z1 g9):=by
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
   rw[this,CJ]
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
   . rw[CJ]
   . rw[u,e,BK]
def I0:W ℕ->W ℕ->Prop
 | [],[]=>False
 | a::xs,b::ys=>a < b\/(a=b/\I0 xs ys)
 | _,_=>False
lemma cQ (d:W ℕ) {xs ys:W ℕ} (h:I0 xs ys) :
  I0 (d++xs) (d++ys):=by
 induction d with
 | nil=>exact h
 | cons a d ih=>exact inr ⟨rfl,ih⟩
lemma eF:∀ (t:ℕ) (P:W ℕ->Prop),
  (∃ xs,xs.length=t/\P xs) ->
  ∃ xs,xs.length=t/\P xs/\∀ ys,ys.length=t->P ys->¬ I0 ys xs:=by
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
def u0 (bop:ℕ->ℕ->ad ℕ) (uop:ℕ->ad ℕ):ℕ->W ℕ->ad ℕ->ad ℕ->Prop
 | un,[],s0,s=>un=0/\s=s0
 | un,z::zs,s0,s=>∃ sm,
   (t1 bop uop false s0 z sm/\u0 bop uop un zs sm s) \/
   (0 < un/\t1 bop uop true s0 z sm/\u0 bop uop (un - 1) zs sm s)
lemma dC {u1 u2:ℕ} {p q:W ℕ} {s0 s1 g9:ad ℕ}
  (h1:u0 bop uop u1 p s0 s1) (h2:u0 bop uop u2 q s1 g9) :
  u0 bop uop (u1+u2) (p++q) s0 g9:=by
 induction p generalizing u1 s0 with
 | nil=>rcases h1 with ⟨rfl,rfl⟩;simpa using h2
 | cons z p ih =>
  rcases h1 with ⟨sm,⟨hs,d⟩ | ⟨hpos,hs,d⟩⟩
  . exact ⟨sm,inl ⟨hs,ih d⟩⟩
  . have e:(u1 - 1)+u2=(u1+u2) - 1:=by omega
    exact ⟨sm,inr ⟨by omega,hs,e ▸ ih d⟩⟩
lemma dU {un:ℕ} {isU:ac} {p:W ℕ} {s0 s1 g9:ad ℕ} {z:ℕ}
  (h1:u0 bop uop un p s0 s1) (h2:t1 bop uop isU s1 z g9) :
  u0 bop uop (un+isU.toNat) (p++[z]) s0 g9:=by
 apply dC h1
 cases isU with
 | false=>exact ⟨g9,inl ⟨h2,rfl,rfl⟩⟩
 | true=>exact ⟨g9,inr ⟨Nat.zero_lt_one,h2,rfl,rfl⟩⟩
lemma cD {u1 u2:ℕ} {p q:W ℕ} {s0 s1:ad ℕ}
  (h1:u0 bop uop u1 p s0 s1) (h2:j2 bop uop goal u2 q s1) :
  j2 bop uop goal (u1+u2) (p++q) s0:=by
 induction p generalizing u1 s0 with
 | nil=>rcases h1 with ⟨rfl,rfl⟩;simpa using h2
 | cons z p ih =>
  rcases h1 with ⟨sm,⟨hs,d⟩ | ⟨hpos,hs,d⟩⟩
  . exact ⟨sm,inl ⟨hs,ih d⟩⟩
  . have e:(u1 - 1)+u2=(u1+u2) - 1:=by omega
    exact ⟨sm,inr ⟨by omega,hs,e ▸ ih d⟩⟩
lemma cN {un:ℕ} {p:W ℕ} {e s0 s:ad ℕ}
  (j:s0 ⊆ e) (h:u0 bop uop un p s0 s) :
  n4 bop uop p.length un e s:=by
 have go:∀ (p:W ℕ) (u un0 un1:ℕ) (s1 g9:ad ℕ),
   n4 bop uop u un0 e s1->u0 bop uop un1 p s1 g9 ->
   n4 bop uop (u+p.length) (un0+un1) e g9:=by
  intro p;induction p with
  | nil =>
   intro u un0 un1 s1 g9 hr f;rcases f with ⟨rfl,rfl⟩;simpa using hr
  | cons z p ih =>
   intro u un0 un1 s1 g9 hr f;rcases f with ⟨sm,⟨i,g⟩ | ⟨hpos,i,g⟩⟩
   . have hr':=Gg hr i;have d:=ih (u+1) un0 un1 sm g9 (by simpa using hr') g;simpa[bg,Nat.add_assoc,CQ,Nat.add_left_comm] using d
   . have hr':=Gg hr i;have d:=ih (u+1) (un0+1) (un1 - 1) sm g9 (by simpa using hr') g;have k:(un0+1)+(un1 - 1)=un0+un1:=by omega
     rw[k] at d;simpa[bg,Nat.add_assoc,CQ,Nat.add_left_comm] using d
 simpa using go p 0 0 un s0 s j h
lemma cG:∀ (L:W ℕ) (un:ℕ) (z1:ℕ) (f s:ad ℕ),
  u0 bop uop un (L++[z1]) f s ->
  ∃ (g:ac) (d:ℕ) (e:ad ℕ),
   d+g.toNat=un/\u0 bop uop d L f e/\t1 bop uop g e z1 s:=by
 intro L;induction L with
 | nil =>
  intro un z1 f s hr;simp only[cq] at hr;rcases hr with ⟨sm,⟨hs1,rfl,rfl⟩ | ⟨m,hs1,h0,rfl⟩⟩
  . exact ⟨false,0,f,rfl,⟨rfl,rfl⟩,hs1⟩
  . exact ⟨true,0,f,by simp only[BG];omega,⟨rfl,rfl⟩,hs1⟩
 | cons u us ihp =>
  intro un z1 f s hr;rcases hr with ⟨sm,⟨l,h⟩ | ⟨m,l,h⟩⟩
  . obtain ⟨g,d,e,j,i,k⟩:=ihp un z1 sm s h;exact ⟨g,d,e,j,⟨sm,inl ⟨l,i⟩⟩,k⟩
  . obtain ⟨g,d,e,j,i,k⟩:=ihp (un - 1) z1 sm s h;exact ⟨g,d+1,e,by omega,⟨sm,inr ⟨AD _,l,by simpa using i⟩⟩,k⟩
lemma cZ {m t:ℕ} {ze s0:ad ℕ} {g:W ℕ} (hs0:s0 ⊆ ze)
  (z0:∀ zs,zs.length < t->∀ s ⊆ ze,¬ j2 bop uop goal m zs s)
  (z:∀ ys,ys.length=t->(∃ s' ⊆ ze,j2 bop uop goal m ys s')->¬ I0 ys g) :
  ∀ (k:W ℕ) (l:W ℕ) (h f:ℕ) (s:ad ℕ),
   h+f<=m ->
   l++k=g ->
   g.length=t ->
   u0 bop uop h l s0 s ->
   j2 bop uop goal f k s ->
   n9 bop uop goal f (l.getLastD 0) k s:=by
 intro k;induction k with
 | nil=>intro l h f s _ _ _ _ zl;exact zl
 | cons z2 k ih =>
  intro l h f s hsum j v x zl
  have mk_step:∀ (n:ac) (i:ℕ) (d:ad ℕ),
    n.toNat+i<=f ->
    t1 bop uop n s z2 d ->
    j2 bop uop goal i k d ->
    L3 bop uop n (l.getLastD 0) s z2 d /\
    n9 bop uop goal i z2 k d:=by
   intro n i d hnu2 p e
   have zn:L3 bop uop n (l.getLastD 0) s z2 d:=by
    cases zj:l.reverse with
    | nil =>
     have hp:l=[]:=List.reverse_eq_nil_iff.mp zj;subst hp;rcases p with ⟨A,zt,zz,hz,hs,hs'⟩;exact ⟨A,zt,zz,inl rfl,hz,hs,hs'⟩
    | cons z1 prev_rev =>
     have hp:l=prev_rev.reverse++[z1]:=by
      have:=congrArg List.reverse zj;simpa using this
     have zq:l.getLastD 0=z1:=by rw[hp];simp
     rw[zq];by_contra zx
     obtain ⟨q,zf,zg,hu_eq,u,zu⟩ :=
      cG prev_rev.reverse h z1 s0 s (hp ▸ x)
     rcases dT zu p zx with ⟨s',hs'sub,o⟩ | ⟨x1,sm,zc,zb⟩
     . have zm:n4 bop uop prev_rev.reverse.length zf ze s' :=
        Ab (cN hs0 u) hs'sub
       have w:j2 bop uop goal (q.toNat+i) (z1::k) s':=by
        cases q with
        | false=>exact ⟨d,inl ⟨o,by simpa using e⟩⟩
        | true=>exact ⟨d,inr ⟨by simp only[BG];omega,o,by simpa using e⟩⟩
       have zr:l5 bop uop goal (1+k.length) (q.toNat+i) s':=by
        simpa[CQ] using Gb w
       have zi:l5 bop uop goal (prev_rev.reverse.length+(1+k.length)) m ze :=
        E5 (Gx zm zr) (by omega)
       obtain ⟨zs',hzs'_le,s_w,zv,zk⟩:=Gv zi
       have zp:zs'.length < t:=by
        rw[<- j,hp] at v;simp only[length_append,bg,length_nil] at v;omega
       exact z0 zs' zp s_w zv zk
     . let ys:=prev_rev.reverse++(z2::z1::k)
       have y:j2 bop uop goal (n.toNat+(q.toNat+i)) (z2::z1::k) zg:=by
        have h1:j2 bop uop goal (q.toNat+i) (z1::k) sm:=by
         cases q with
         | false=>exact ⟨d,inl ⟨zb,by simpa using e⟩⟩
         | true=>exact ⟨d,inr ⟨by simp only[BG];omega,zb,by simpa using e⟩⟩
        cases n with
        | false=>exact ⟨sm,inl ⟨zc,by simpa using h1⟩⟩
        | true=>exact ⟨sm,inr ⟨by simp only[BG];omega,zc,by simpa using h1⟩⟩
       have zh:j2 bop uop goal m ys s0 :=
        Gh (cD u y) (by omega)
       have zd:ys.length=t:=by
        rw[<- j,hp] at v;simp only[ys,length_append,bg,length_nil] at v ⊢;omega
       have zy:I0 ys g:=by
        have x2:g=prev_rev.reverse++(z1::z2::k):=by rw[<- j,hp];simp
        rw[x2];exact cQ prev_rev.reverse (inl x1)
       exact z ys zd ⟨s0,hs0,zh⟩ zy
   have hreach':u0 bop uop (h+n.toNat) (l++[z2]) s0 d:=dU x p;have heq':(l++[z2])++k=g:=by simpa[bd] using j
   have hlast':(l++[z2]).getLastD 0=z2:=by simp
   have r:=ih (l++[z2]) (h+n.toNat) i d (by omega) heq' v hreach' e;rw[hlast'] at r;exact ⟨zn,r⟩
  rcases zl with ⟨d,⟨p,e⟩ | ⟨zw,p,e⟩⟩
  . obtain ⟨zo,za⟩:=mk_step false f d (by simp) p e;exact ⟨d,inl ⟨zo,za⟩⟩
  . obtain ⟨zo,za⟩:=mk_step true (f - 1) d (by simp;omega) p e;exact ⟨d,inr ⟨zw,zo,za⟩⟩
lemma dX {k nu:ℕ} {g:ad ℕ} (h:l5 bop uop goal k nu g) :
  ∃ zs:W ℕ,zs.length<=k/\∃ s ⊆ g,n9 bop uop goal nu 0 zs s:=by
 classical
 obtain ⟨m,q,s0,hs0,l⟩:=Gv h
 have j:∃ t:ℕ,∃ zs:W ℕ,zs.length=t/\∃ s ⊆ g,j2 bop uop goal nu zs s :=
  ⟨m.length,m,rfl,s0,hs0,l⟩
 let t:=Nat.find j;have o:t<=k:=le_trans (Nat.find_min' j ⟨m,rfl,s0,hs0,l⟩) q;have i:∃ zs:W ℕ,zs.length=t/\∃ s ⊆ g,j2 bop uop goal nu zs s:=Nat.find_spec j
 have e:∀ zs,zs.length < t->∀ s ⊆ g,¬ j2 bop uop goal nu zs s:=by
  intro zs r s hs n;exact Nat.find_min j r ⟨zs,rfl,s,hs,n⟩
 obtain ⟨zs,d,⟨s,hs,n⟩,f⟩ :=
  eF t (fun xs=>∃ s ⊆ g,j2 bop uop goal nu xs s) i
 refine ⟨zs,d ▸ o,s,hs,?_⟩;have p:=cZ hs e f zs [] 0 nu s (by omega) rfl d ⟨rfl,rfl⟩ n;simpa using p
end Por
section Lists
lemma gS {β:Type} (L:W β) (f:β->ac) (c:ℕ)
  (h1:(L.take c).all f=true) (h2:(L.drop c).all f=true):L.all f=true:=by
 rw[<- CD c L,all_append,h1,h2];rfl
lemma hJ {β:Type} (L:W β) (f:β->ac) (s c:ℕ)
  (h1:((L.drop s).take c).all f=true) (h2:(L.drop (s+c)).all f=true) :
  (L.drop s).all f=true:=by
 have h2':((L.drop s).drop c).all f=true:=by rwa [List.drop_drop]
 rw[<- CD c (L.drop s),all_append,h1,h2'];rfl
lemma B3 {β:Type} {L:W β} {f:β->ac} {c:ℕ}
  (h1:(L.take c).all f=true) (h2:(L.drop c).all f=true):L.all f=true :=
 gS L f c h1 h2
lemma p3 {β:Type} {L:W β} {f:β->ac} {s c:ℕ}
  (h1:((L.drop s).take c).all f=true) (h2:(L.drop (s+c)).all f=true) :
  (L.drop s).all f=true :=
 hJ L f s c h1 h2
lemma a3 {α:Type} {P:α->Prop}:∀ x ∈ ([]:W α),P x:=fun _ h=>nomatch h
lemma gU {α:Type} {P:α->Prop} {a:α} {l:W α} (ha:P a) (hl:∀ x ∈ l,P x) :
 ∀ x ∈ a::l,P x:=fun _ h=>(aN.mp h).elim (fun e=>e ▸ ha) (hl _)
lemma Q7 {α:Type} {f:α->ℕ} {goal:ℕ} {ws:W α}
  (hn:(ws.map f).Nodup) (hs:(ws.map f).toFinset={goal}) :
  ∃ a,ws=[a]/\f a=goal:=by
 have hc:=bR hn;rw[hs] at hc
 cases ws with
 | nil=>simp at hc
 | cons w ws =>
  cases ws with
  | nil=>exact ⟨w,rfl,by simpa using hs⟩
  | cons=>simp at hc
lemma Hr {α:Type} {a b:α} {ws:W α} (ha:a ∈ ws) (hb:b ∈ ws) (e:a≠b) :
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
lemma j0 (a b:ℕ):lor a b=a|||b:=rfl
lemma u6 (a b:ℕ):xor a b=a^^^b:=rfl
lemma g5 {α:Type} (f t:α) (c:ac) :
  (AA (motive:=fun _=>α) f t c)=if c=true then t else f:=by
 cases c<;>rfl
def c7 (x l:ℕ):ℕ:=(x>>>(6*l))&&&63
lemma S8 (x l:ℕ):c7 x l=(x/64^l) % 64:=by
 unfold c7;have e:(63:ℕ)=2^6 - 1:=by decide
 have d:(64:ℕ)^l=2^(6*l):=by
  have:(64:ℕ)=2^6:=by decide
  rw[this,<- BP]
 rw[BM,e,Nat.and_two_pow_sub_one_eq_mod,d]
lemma q0 (x:ℕ):c7 x 0=x % 64:=by rw[S8];simp
lemma p9 (x l:ℕ):c7 x (l+1)=c7 (x/64) l:=by
 rw[S8,S8,Nat.div_div_eq_div_mul,cn,co]
lemma w5 (x y l:ℕ):c7 (x&&&y) l=c7 x l&&&c7 y l:=by
 unfold c7;apply aw;intro r;simp only[ar,AZ]
 cases x.testBit (6*l+r)<;>cases y.testBit (6*l+r)<;>cases (63:ℕ).testBit r<;>rfl
lemma q1 (x y l:ℕ):c7 (x|||y) l=c7 x l|||c7 y l:=by
 unfold c7;apply aw;intro r;simp only[ar,au,AZ]
 cases x.testBit (6*l+r)<;>cases y.testBit (6*l+r)<;>cases (63:ℕ).testBit r<;>rfl
lemma Ag:∀ (L x y:ℕ),x < 64^L->y < 64^L ->
  (∀ l < L,c7 x l+c7 y l < 64) ->
  x+y < 64^L/\∀ l < L,c7 (x+y) l=c7 x l+c7 y l:=by
 intro L;induction L with
 | zero =>
  intro x y hx hy _;have j:x=0:=by simp at hx;omega
  have i:y=0:=by simp at hy;omega
  subst j i;exact ⟨by decide,fun l hl=>by omega⟩
 | succ L ih =>
  intro x y hx hy d;have hx':x/64 < 64^L:=cl (by simpa[cn,co] using hx);have hy':y/64 < 64^L:=cl (by simpa[cn,co] using hy);have h0:x % 64+y % 64 < 64:=by simpa[q0] using d 0 (AD L)
  have e:∀ l < L,c7 (x/64) l+c7 (y/64) l < 64:=fun l hl=>by
   simpa[p9] using d (l+1) (AS hl)
  obtain ⟨hlt',f⟩:=ih (x/64) (y/64) hx' hy' e;have h:(x+y)/64=x/64+y/64:=by omega
  have g:(x+y) % 64=x % 64+y % 64:=by omega
  refine ⟨?_,fun l hl=>?_⟩
  . have:64^(L+1)=64*64^L:=by rw[cn,co]
    omega
  . cases l with
    | zero=>rw[q0,q0,q0,g]
    | succ l=>rw[p9,p9,p9,h];exact f l (dc hl)
lemma m5:∀ (L x y:ℕ),x < 64^L->y < 64^L ->
  (∀ l < L,c7 y l<=c7 x l) ->
  x - y < 64^L/\∀ l < L,c7 (x - y) l=c7 x l - c7 y l:=by
 intro L;induction L with
 | zero =>
  intro x y hx hy _;have m:x=0:=by simp at hx;omega
  have j:y=0:=by simp at hy;omega
  subst m j;exact ⟨by decide,fun l hl=>by omega⟩
 | succ L ih =>
  intro x y hx hy g;have hx':x/64 < 64^L:=cl (by simpa[cn,co] using hx);have hy':y/64 < 64^L:=cl (by simpa[cn,co] using hy);have h0:y % 64<=x % 64:=by simpa[q0] using g 0 (AD L)
  have d:∀ l < L,c7 (y/64) l<=c7 (x/64) l:=fun l hl=>by
   simpa[p9] using g (l+1) (AS hl)
  obtain ⟨hlt',e⟩:=ih (x/64) (y/64) hx' hy' d
  have hge_div:y/64<=x/64:=by
   by_contra n;have o:x/64 < y/64:=Nat.lt_of_not_le n
   have:∀ (k a b:ℕ),a < 64^k->b < 64^k->(∀ l < k,c7 b l<=c7 a l)->b<=a:=by
    intro k;induction k with
    | zero=>intro a b ha hb _;simp at ha hb;omega
    | succ k ihk =>
     intro a b ha hb h;have ha':a/64 < 64^k:=cl (by simpa[cn,co] using ha);have hb':b/64 < 64^k:=cl (by simpa[cn,co] using hb);have hhd:b % 64<=a % 64:=by simpa[q0] using h 0 (AD k)
     have htl:=ihk (a/64) (b/64) ha' hb' (fun l hl=>by simpa[p9] using h (l+1) (AS hl))
     omega
   exact absurd (this L (x/64) (y/64) hx' hy' d) (Nat.not_le_of_gt o)
  have i:(x - y)/64=x/64 - y/64:=by omega
  have f:(x - y) % 64=x % 64 - y % 64:=by omega
  refine ⟨lt_of_le_of_lt (Nat.sub_le x y) hx,fun l hl=>?_⟩
  cases l with
  | zero=>rw[q0,q0,q0,f]
  | succ l=>rw[p9,p9,p9,i];exact e l (dc hl)
def f8:ℕ->ℕ
 | 0=>0
 | L+1=>32+64*f8 L
def l9 (K:ℕ):W (ℕ×ℕ)->ℕ
 | []=>0
 | (_,lb)::rest=>(32+K - lb)+64*l9 K rest
lemma w3:∀ (L x:ℕ),x < 64^L ->
  (x&&&f8 L=f8 L<->∀ l < L,32<=c7 x l):=by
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
  rw[e];unfold f8;have hm:(32+64*f8 L) % 64=32:=by omega
  have hd:(32+64*f8 L)/64=f8 L:=by omega
  rw[hm,hd,ih (x/64) hx'];have f:∀ v < 64,(v&&&32=32<->32<=v):=by decide
  rw[f (x % 64) (Nat.mod_lt x (by decide))];constructor
  . rintro ⟨h0,i⟩ l hl
    cases l with
    | zero=>rw[q0];exact h0
    | succ l=>rw[p9];exact i l (dc hl)
  . intro h;exact ⟨by simpa[q0] using h 0 (AD L),
     fun l hl=>by simpa[p9] using h (l+1) (AS hl)⟩
lemma Q9 (K:ℕ) (d:W (ℕ×ℕ))
  (hK:K<=30) (h:∀ p ∈ d,1<=p.2/\p.2<=19+K) :
  l9 K d < 64^d.length /\
  ∀ l < d.length,c7 (l9 K d) l=32+K - (d.getD l (0,0)).2:=by
 induction d with
 | nil=>exact ⟨by simp[l9],fun l hl=>by simp at hl⟩
 | cons p e ih =>
  have hp:=h p (by simp);obtain ⟨hlt,f⟩:=ih (fun q hq=>h q (ch _ hq));have hval:32+K - p.2 < 64:=by omega
  unfold l9;refine ⟨?_,fun l hl=>?_⟩
  . simp only[bg,cn,co];omega
  . cases l with
    | zero=>rw[q0];simp only[AT];omega
    | succ l =>
     rw[p9];have g:((32+K - p.2)+64*l9 K e)/64=l9 K e:=by omega
     rw[g];simpa[AU] using f l (dc hl)
lemma v9 {x y L:ℕ} (hx:x < 64^L):x&&&y < 64^L :=
 lt_of_le_of_lt Nat.and_le_left hx
lemma Bo {u v:ℕ} (hu:u<=1) (hv:v<=1):(u|||v)<=1/\((u|||v)=1->u=1\/v=1):=by
 rcases (by omega:u=0\/u=1) with rfl | rfl<;>rcases (by omega:v=0\/v=1) with rfl | rfl<;>decide
lemma T2 {u v:ℕ} (hu:u<=1) (hv:v<=1):(u&&&v)<=1/\((u&&&v)=1->u=1/\v=1):=by
 rcases (by omega:u=0\/u=1) with rfl | rfl<;>rcases (by omega:v=0\/v=1) with rfl | rfl<;>decide
lemma eL {x y:ℕ} (hx:x<=1) (hy:y<=1) :
  (x=0/\y=0->(x&&&y)=0/\x+y=0) /\
  (x=1\/y=1->x+y=(x&&&y)+1):=by
 rcases (by omega:x=0\/x=1) with rfl | rfl<;>rcases (by omega:y=0\/y=1) with rfl | rfl<;>decide
lemma dJ {aa ab ba bb:ℕ} (h1:aa<=1) (h2:ab<=1) (h3:ba<=1) (h4:bb<=1) :
  ((aa|||ab)&&&(ba|||bb))<=((aa|||ba)|||(ab&&&bb)):=by
 rcases (by omega:aa=0\/aa=1) with rfl | rfl<;>rcases (by omega:ab=0\/ab=1) with rfl | rfl <;>
 rcases (by omega:ba=0\/ba=1) with rfl | rfl<;>rcases (by omega:bb=0\/bb=1) with rfl | rfl<;>decide
lemma dW {aa ab ba bb:ℕ} (h1:aa<=1) (h2:ab<=1) (h3:ba<=1) (h4:bb<=1) :
  ((aa|||ab)&&&(ba|||bb))<=((aa&&&ba)|||(ab|||bb)):=by
 rcases (by omega:aa=0\/aa=1) with rfl | rfl<;>rcases (by omega:ab=0\/ab=1) with rfl | rfl <;>
 rcases (by omega:ba=0\/ba=1) with rfl | rfl<;>rcases (by omega:bb=0\/bb=1) with rfl | rfl<;>decide
lemma eM {u v x y:ℕ} (h1:u<=1) (h2:v<=1) (h3:x<=1) (h4:y<=1) :
  ((u|||x)|||(v&&&y))<=1:=by
 rcases (by omega:u=0\/u=1) with rfl | rfl<;>rcases (by omega:v=0\/v=1) with rfl | rfl <;>
 rcases (by omega:x=0\/x=1) with rfl | rfl<;>rcases (by omega:y=0\/y=1) with rfl | rfl<;>decide
lemma eR {u v x y:ℕ} (h1:u<=1) (h2:v<=1) (h3:x<=1) (h4:y<=1) :
  ((u&&&x)|||(v|||y))<=1:=by
 rcases (by omega:u=0\/u=1) with rfl | rfl<;>rcases (by omega:v=0\/v=1) with rfl | rfl <;>
 rcases (by omega:x=0\/x=1) with rfl | rfl<;>rcases (by omega:y=0\/y=1) with rfl | rfl<;>decide
lemma v0 {x y L:ℕ} (hx:x < 64^L) (hy:y < 64^L):x|||y < 64^L:=by
 have d:(64:ℕ)^L=2^(6*L):=by
  have:(64:ℕ)=2^6:=by decide
  rw[this,<- BP]
 rw[d] at hx hy ⊢;exact Nat.or_lt_two_pow hx hy
def o2:ℕ->ℕ
 | 0=>0
 | n+1=>1+64*o2 n
lemma Aq (L:ℕ):o2 L < 64^L:=by
 induction L with
 | zero=>decide
 | succ L ih =>
  unfold o2;rw[cn,co];omega
lemma K4 (L l:ℕ) (hl:l < L):c7 (o2 L) l=1:=by
 induction L generalizing l with
 | zero=>omega
 | succ L ih =>
  unfold o2
  cases l with
  | zero=>rw[q0];omega
  | succ l =>
   rw[p9];have d:(1+64*o2 L)/64=o2 L:=by omega
   rw[d];exact ih l (dc hl)
lemma cF (L:ℕ):f8 L=32*o2 L:=by
 induction L with
 | zero=>rfl
 | succ L ih =>
  unfold f8 o2;rw[ih];omega
lemma dN (L:ℕ):shiftRight (f8 L) 5=o2 L:=by
 change (f8 L)>>>5=o2 L;rw[BM,cF];have d:(2:ℕ)^5=32:=by decide
 rw[d,Nat.mul_div_cancel_left _ (by decide)]
lemma M1 (x y l:ℕ):c7 (x^^^y) l=c7 x l^^^c7 y l:=by
 unfold c7;apply aw;intro r;simp only[ar,ay,AZ]
 cases x.testBit (6*l+r)<;>cases y.testBit (6*l+r)<;>cases (63:ℕ).testBit r<;>rfl
lemma He {x y L:ℕ} (hx:x < 64^L) (hy:y < 64^L):x^^^y < 64^L:=by
 have d:64^L=2^(6*L):=by
  have:(64:ℕ)=2^6:=by decide
  rw[this,<- BP]
 rw[d] at hx hy ⊢;exact Nat.xor_lt_two_pow hx hy
lemma Gr:∀ (L x y:ℕ),x < 64^L->y < 64^L ->
  (∀ l < L,c7 x l=c7 y l)->x=y:=by
 intro L;induction L with
 | zero =>
  intro x y hx hy _;simp at hx hy;omega
 | succ L ih =>
  intro x y hx hy d;have hx':x/64 < 64^L:=cl (by simpa[cn,co] using hx);have hy':y/64 < 64^L:=cl (by simpa[cn,co] using hy);have h0:x % 64=y % 64:=by simpa[q0] using d 0 (AD L)
  have hdiv:x/64=y/64:=ih (x/64) (y/64) hx' hy' (fun l hl=>by
   simpa[p9] using d (l+1) (AS hl))
  omega
lemma eS {aa ab ba bb:ℕ} (h1:aa<=1) (h2:ab<=1) (h3:ba<=1) (h4:bb<=1)
  (ha:¬(aa=1/\ab=1)) (hb:¬(ba=1/\bb=1)) :
  let d:=(aa&&&(1^^^(ba|||bb)))|||(ba&&&(1^^^(aa|||ab)))
  d<=1/\d+((aa|||ab)&&&(ba|||bb))=(aa|||ba)|||(ab&&&bb):=by
 rcases db.mp h1 with rfl | rfl <;>
 rcases db.mp h2 with rfl | rfl <;>
 rcases db.mp h3 with rfl | rfl <;>
 rcases db.mp h4 with rfl | rfl <;>
 first | exact False.elim (ha ⟨rfl,rfl⟩) | exact False.elim (hb ⟨rfl,rfl⟩) | decide
lemma fH {aa ab ba bb:ℕ} (h1:aa<=1) (h2:ab<=1) (h3:ba<=1) (h4:bb<=1)
  (ha:¬(aa=1/\ab=1)) (hb:¬(ba=1/\bb=1)) :
  let d:=(ab&&&(1^^^(ba|||bb)))|||(bb&&&(1^^^(aa|||ab)))
  d<=1/\d+((aa|||ab)&&&(ba|||bb))=(aa&&&ba)|||(ab|||bb):=by
 rcases db.mp h1 with rfl | rfl <;>
 rcases db.mp h2 with rfl | rfl <;>
 rcases db.mp h3 with rfl | rfl <;>
 rcases db.mp h4 with rfl | rfl <;>
 first | exact False.elim (ha ⟨rfl,rfl⟩) | exact False.elim (hb ⟨rfl,rfl⟩) | decide
lemma At (a b:ℕ):a<=a|||b:=by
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
lemma Ap (a b:ℕ):a&&&b<=a:=by
 have h:a=(a&&&b)|||a:=by
  apply aw;intro r;simp only[au,ar]
  cases a.testBit r<;>cases b.testBit r<;>rfl
 conv_rhs=>rw[h]
 exact At (a&&&b) a
lemma Gs (a b:ℕ):a&&&b<=b:=by
 rw[bo];exact Ap b a
end BitPacked
section MaskOps
def e8 (M a b:ℕ):ad ℕ:=({a&&&b,a|||b}:ad ℕ).filter (fun z=>z≠0/\z≠M)
def g4 (M a:ℕ):ad ℕ:=({M^^^a}:ad ℕ).filter (fun z=>z≠0/\z≠M)
def k6 (M:ℕ) (av:ad ℕ) (x:ℕ):Prop:=x=0\/x=M\/x ∈ av
lemma Ho (M a b:ℕ):e8 M a b=e8 M b a:=by
 simp[e8,bo,bl,BT]
lemma t9 (M a b:ℕ):(a&&&b)&&&M=(a&&&M)&&&(b&&&M):=by
 apply aw;intro r;simp only[ar]
 cases a.testBit r<;>cases b.testBit r<;>cases M.testBit r<;>rfl
lemma v5 (M a b:ℕ):(a|||b)&&&M=(a&&&M)|||(b&&&M):=by
 apply aw;intro r;simp only[ar,au]
 cases a.testBit r<;>cases b.testBit r<;>cases M.testBit r<;>rfl
lemma L5 {M M':ℕ} (d:M'&&&M=M') (a:ℕ):(M^^^a)&&&M'=M'^^^(a&&&M'):=by
 apply aw;intro r;have hm:=congrArg (fun n=>n.testBit r) d;simp only[ar,ay] at hm ⊢;revert hm;cases M'.testBit r<;>cases M.testBit r<;>cases a.testBit r<;>simp
lemma B7 {M x:ℕ} (h:x&&&M=x):x|||M=M:=by
 apply aw;intro r;have hm:=congrArg (fun n=>n.testBit r) h;simp only[ar,au] at hm ⊢;revert hm;cases x.testBit r<;>cases M.testBit r<;>simp
lemma Gn {M M':ℕ} (av:ad ℕ) {a b z:ℕ}
  (ha:k6 M' av (a&&&M')) (hb:k6 M' av (b&&&M'))
  (hz:z ∈ e8 M a b) :
  k6 M' av (z&&&M') \/
  (∃ a' ∈ av,∃ b' ∈ av,a'≠b'/\(z&&&M') ∈ e8 M' a' b'):=by
 simp only[e8,bi,bh,bj] at hz
 by_cases h0:z&&&M'=0
 . exact inl (inl h0)
 . by_cases h1:z&&&M'=M'
   . exact inl (inr (inl h1))
   . rcases hz.1 with rfl | rfl
     . rw[t9] at h0 h1 ⊢;rcases ha with ha0 | ha1 | e
       . simp[ha0] at h0
       . left;rw[ha1,bo,t9];simpa[cm] using hb
       . rcases hb with hb0 | hb1 | d
         . simp[hb0] at h0
         . left;rw[hb1,bn,cm];exact inr (inr e)
         . by_cases he:a&&&M'=b&&&M'
           . left;rw[he,cm];exact inr (inr d)
           . exact inr ⟨a&&&M',e,b&&&M',d,he,
              bi.mpr ⟨by simp,h0,h1⟩⟩
     . rw[v5] at h0 h1 ⊢;rcases ha with ha0 | ha1 | e
       . left;rw[ha0,BQ];exact hb
       . rw[ha1,bl,B7 (by rw[bn,cm])] at h1;exact absurd rfl h1
       . rcases hb with hb0 | hb1 | d
         . left;rw[hb0,cs];exact inr (inr e)
         . rw[hb1,B7 (by rw[bn,cm])] at h1;exact absurd rfl h1
         . by_cases he:a&&&M'=b&&&M'
           . left;rw[he,Nat.or_self];exact inr (inr d)
           . exact inr ⟨a&&&M',e,b&&&M',d,he,
              bi.mpr ⟨by simp,h0,h1⟩⟩
lemma Go {M M':ℕ} (d:M'&&&M=M') (av:ad ℕ) {a z:ℕ}
  (ha:k6 M' av (a&&&M')) (hz:z ∈ g4 M a) :
  k6 M' av (z&&&M')\/(∃ a' ∈ av,(z&&&M') ∈ g4 M' a'):=by
 simp only[g4,bi,bj] at hz;rcases hz with ⟨rfl,_⟩;rw[L5 d];rcases ha with ha0 | ha1 | e
 . left;right;left;simp[ha0]
 . left;left;simp[ha1]
 . by_cases h0:M'^^^(a&&&M')=0
   . exact inl (inl h0)
   . by_cases h1:M'^^^(a&&&M')=M'
     . exact inl (inr (inl h1))
     . exact inr ⟨a&&&M',e,bi.mpr ⟨dd _,h0,h1⟩⟩
def g3 (M' w:ℕ):ac:=decide (w&&&M'=0\/w&&&M'=M')
lemma w4 (M' w:ℕ):g3 M' w=true<->(w&&&M'=0\/w&&&M'=M'):=by
 unfold g3;simp
lemma Fz {M M' f:ℕ} (z2:M'&&&M=M')
  (zd:f&&&M'≠0) (zc:f&&&M'≠M') :
  ∀ (zs:W ℕ) (nu:ℕ) (s:ad ℕ) (av:ad ℕ),
   j2 (e8 M) (g4 M) f nu zs s ->
   (∀ w ∈ s,k6 M' av (w&&&M')) ->
   ∃ m,m+(s.filter (fun w=>g3 M' w=true)).card<=zs.length /\
    l5 (e8 M') (g4 M') (f&&&M') m nu av:=by
 intro zs;induction zs with
 | nil =>
  intro nu s av z0 n;change s={f} at z0;subst z0
  have zf:g3 M' f=false:=by
   cases h:g3 M' f
   . rfl
   . rcases (w4 M' f).mp h with h0 | h1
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
    have e:∀ w ∈ d,k6 M' av (w&&&M'):=fun w hw =>
     n w (hs ▸ bw _ hw)
    have q:a ∈ s:=hs ▸ bx _ (by simp);have z1:b ∈ s:=hs ▸ bx _ (by simp);have k:=n a q;have p:=n b z1
    have g:(s.filter (fun w=>g3 M' w=true)).card <=
      (d.filter (fun w=>g3 M' w=true)).card +
      (if g3 M' a=true then 1 else 0)+(if g3 M' b=true then 1 else 0):=by
     rw[hs,CK]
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
     intro j l;rw[w4] at j l ⊢;simp only[e8,bi,bh,bj] at hz;rcases hz.1 with rfl | rfl
     . rw[t9];rcases j with h1 | h1<;>rcases l with h2 | h2<;>simp[h1,h2]
     . rw[v5];rcases j with h1 | h1<;>rcases l with h2 | h2<;>simp[h1,h2]
    by_cases t:g3 M' a=true\/g3 M' b=true\/g3 M' z=true
    . have i:k6 M' av (z&&&M'):=by
       rcases t with j | l | y
       . rcases (w4 M' a).mp j with h0 | h1
         . simp only[e8,bi,bh,bj] at hz;rcases hz.1 with rfl | rfl
           . rw[t9,h0];left;simp
           . rw[v5,h0,BQ];exact p
         . simp only[e8,bi,bh,bj] at hz;rcases hz.1 with rfl | rfl
           . rw[t9,h1,bo,bn,cm];exact p
           . rw[v5,h1,bl,B7 (by rw[bn,cm])];right;left;rfl
       . rcases (w4 M' b).mp l with h0 | h1
         . simp only[e8,bi,bh,bj] at hz;rcases hz.1 with rfl | rfl
           . rw[t9,h0];left;simp
           . rw[v5,h0,cs];exact k
         . simp only[e8,bi,bh,bj] at hz;rcases hz.1 with rfl | rfl
           . rw[t9,h1,bn,cm];exact k
           . rw[v5,h1,B7 (by rw[bn,cm])];right;left;rfl
       . rcases (w4 M' z).mp y with h0 | h1
         . exact inl h0
         . exact inr (inl h1)
      have hinv':∀ w ∈ insert z d,k6 M' av (w&&&M'):=fun w hw =>
       (bh.mp hw).elim (fun he=>he ▸ i) (e w)
      obtain ⟨m',hm',hb'⟩:=ih nu (insert z d) av u hinv';refine ⟨m',?_,hb'⟩;simp only[bg]
      cases j:g3 M' a<;>cases l:g3 M' b
      . simp only[j,l,ae,↓reduceIte] at g hcard_s';omega
      . simp only[j,l,ae,↓reduceIte] at g hcard_s';omega
      . simp only[j,l,ae,↓reduceIte] at g hcard_s';omega
      . have y:=r j l;simp only[j,l,y,↓reduceIte] at g hcard_s';omega
    . push Not at t
      obtain ⟨j,l,y⟩:=t;have hfa':g3 M' a=false:=df.mpr j;have hfb':g3 M' b=false:=df.mpr l;have hfz':g3 M' z=false:=df.mpr y;simp only[hfa',hfb',hfz',ae,↓reduceIte,Nat.add_zero] at g hcard_s';rcases Gn av k p hz with i | ⟨a',ha',b',hb',hab',hz'⟩
      . have hinv':∀ w ∈ insert z d,k6 M' av (w&&&M'):=fun w hw =>
         (bh.mp hw).elim (fun he=>he ▸ i) (e w)
        obtain ⟨m',hm',hbm'⟩:=ih nu (insert z d) av u hinv';exact ⟨m',by simp only[bg];omega,hbm'⟩
      . have hinv':∀ w ∈ insert z d,k6 M' (insert (z&&&M') av) (w&&&M'):=by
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
    have e:∀ w ∈ d,k6 M' av (w&&&M'):=fun w hw =>
     n w (hs ▸ bw _ hw)
    have q:a ∈ s:=hs ▸ bx _ (by simp);have k:=n a q;have zb:z=M^^^a:=(bj.mp (bi.mp hz).1)
    have o:g3 M' z=g3 M' a:=by
     rw[zb,Bool.eq_iff_iff,w4,w4,L5 z2];constructor
     . rintro (h0 | h1)
       . right;have:=congrArg (M'^^^·) h0;simpa[<- BR] using this
       . left;have:=congrArg (M'^^^·) h1;simpa[<- BR] using this
     . rintro (h0 | h1)
       . right;simp[h0]
       . left;simp[h1]
    have g:(s.filter (fun w=>g3 M' w=true)).card <=
      (d.filter (fun w=>g3 M' w=true)).card+(if g3 M' a=true then 1 else 0):=by
     rw[hs,CK,BU]
     have hu:=cf (if g3 M' a=true then {a} else ∅)
      (d.filter (fun w=>g3 M' w=true))
     split_ifs at hu ⊢<;>simp only[cd,Finset.card_empty] at hu<;>omega
    have hcard_s':((insert z d).filter (fun w=>g3 M' w=true)).card =
      (d.filter (fun w=>g3 M' w=true)).card+(if g3 M' a=true then 1 else 0):=by
     rw[AP,o];split_ifs with hf
     . rw[bv (fun hm=>za (bi.mp hm).1)]
     . simp
    by_cases j:g3 M' a=true
    . have i:k6 M' av (z&&&M'):=by
       rcases (w4 M' z).mp (o ▸ j) with h0 | h1
       . exact inl h0
       . exact inr (inl h1)
      have hinv':∀ w ∈ insert z d,k6 M' av (w&&&M'):=fun w hw =>
       (bh.mp hw).elim (fun he=>he ▸ i) (e w)
      obtain ⟨m',hm',hb'⟩:=ih (nu - 1) (insert z d) av u hinv';exact ⟨m',by simp only[bg];omega,E5 hb' (by omega)⟩
    . rcases Go z2 av k hz with i | ⟨a',ha',hz'⟩
      . have hinv':∀ w ∈ insert z d,k6 M' av (w&&&M'):=fun w hw =>
         (bh.mp hw).elim (fun he=>he ▸ i) (e w)
        obtain ⟨m',hm',hb'⟩:=ih (nu - 1) (insert z d) av u hinv';exact ⟨m',by simp only[bg];omega,E5 hb' (by omega)⟩
      . have hinv':∀ w ∈ insert z d,k6 M' (insert (z&&&M') av) (w&&&M'):=by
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
def y8:W ac->ℕ
 | []=>0
 | b::l=>b.toNat+2*y8 l
lemma Bd (l:W ac) (i:ℕ):(y8 l).testBit i=l.getD i false:=by
 induction l generalizing i with
 | nil=>simp[y8]
 | cons b l ih =>
  cases i with
  | zero=>simp only[y8,Nat.testBit_zero,AT];cases b<;>simp
  | succ i =>
   rw[Nat.testBit_add_one,AU,<- ih i];congr 1;simp only[y8];cases b
   . simp
   . simp;omega
lemma U0 (w p:ℕ):beq (land w (CH 2 p)) 0=!w.testBit p:=by
 change (w&&&2^p==0)=!w.testBit p;cases hb:w.testBit p
 . simp only[aj,beq_iff_eq];apply aw;intro k;rw[CB,Nat.testBit_two_pow];by_cases hk:p=k
   . subst hk;simp[hb]
   . simp[hk]
 . simp only[ai,beq_eq_false_iff_ne];intro h0;have:=congrArg (·.testBit p) h0;rw[CB,Nat.testBit_two_pow] at this;simp[hb] at this
def t7 (d:W (ℕ×ℕ)) (w:ℕ):ℕ:=AC (motive:=fun _=>ℕ) 0 (fun pq _ ih=>AA (motive:=fun _=>ℕ) (add 1 (BY 2 ih)) (BY 2 ih) (beq (land w (CH 2 pq.1)) 0)) d
def t6 (d:W (ℕ×ℕ)) (w:ℕ):ℕ:=AC (motive:=fun _=>ℕ) 0 (fun pq _ ih=>AA (motive:=fun _=>ℕ) (add 1 (BY 2 ih)) (BY 2 ih) (beq (land w (CH 2 pq.2)) 0)) d
lemma nH (d:W (ℕ×ℕ)) (w:ℕ):t7 d w=y8 (d.map fun pq=>w.testBit pq.1):=by
 induction d with
 | nil=>rfl
 | cons pq tl ih =>
  change AA (motive:=fun _=>ℕ) (add 1 (BY 2 (t7 tl w))) (BY 2 (t7 tl w)) (beq (land w (CH 2 pq.1)) 0)=_;rw[U0,ih,bL,y8];cases w.testBit pq.1<;>simp
lemma nG (d:W (ℕ×ℕ)) (w:ℕ):t6 d w=y8 (d.map fun pq=>w.testBit pq.2):=by
 induction d with
 | nil=>rfl
 | cons pq tl ih =>
  change AA (motive:=fun _=>ℕ) (add 1 (BY 2 (t6 tl w))) (BY 2 (t6 tl w)) (beq (land w (CH 2 pq.2)) 0)=_;rw[U0,ih,bL,y8];cases w.testBit pq.2<;>simp
lemma Hc {α:Type} (l:W α) (f:α->ac) (r:ℕ) :
  (l.map f).getD r false=if h:r < l.length then f l[r] else false:=by
 simp only[cw,List.getElem?_map];by_cases h:r < l.length<;>simp[h]
lemma v4 (d:W (ℕ×ℕ)) (w r:ℕ) :
  (t7 d w).testBit r=if h:r < d.length then w.testBit d[r].1 else false:=by
 rw[nH,Bd,Hc]
lemma v3 (d:W (ℕ×ℕ)) (w r:ℕ) :
  (t6 d w).testBit r=if h:r < d.length then w.testBit d[r].2 else false:=by
 rw[nG,Bd,Hc]
lemma iD (d:W (ℕ×ℕ)) (a b:ℕ):t7 d (a&&&b)=t7 d a&&&t7 d b:=by
 apply aw;intro r;rw[ar,v4,v4,v4];split_ifs<;>simp
lemma iX (d:W (ℕ×ℕ)) (a b:ℕ):t7 d (a|||b)=t7 d a|||t7 d b:=by
 apply aw;intro r;rw[au,v4,v4,v4];split_ifs<;>simp
lemma hY (d:W (ℕ×ℕ)) (a b:ℕ):t6 d (a&&&b)=t6 d a&&&t6 d b:=by
 apply aw;intro r;rw[ar,v3,v3,v3];split_ifs<;>simp
lemma iM (d:W (ℕ×ℕ)) (a b:ℕ):t6 d (a|||b)=t6 d a|||t6 d b:=by
 apply aw;intro r;rw[au,v3,v3,v3];split_ifs<;>simp
lemma iE {M:ℕ} {d:W (ℕ×ℕ)} (hM:∀ pq ∈ d,M.testBit pq.1=true) (a:ℕ) :
  t7 d (M^^^a)=(2^d.length - 1)^^^t7 d a:=by
 apply aw;intro r;rw[ay,ax,v4,v4]
 by_cases hr:r < d.length
 . simp[hr,hM _ (cc hr)]
 . simp[hr]
lemma hZ {M:ℕ} {d:W (ℕ×ℕ)} (hM:∀ pq ∈ d,M.testBit pq.2=true) (a:ℕ) :
  t6 d (M^^^a)=(2^d.length - 1)^^^t6 d a:=by
 apply aw;intro r;rw[ay,ax,v3,v3]
 by_cases hr:r < d.length
 . simp[hr,hM _ (cc hr)]
 . simp[hr]
def M3 (M d:ℕ) (cells:W ℕ):W (ℕ×ℕ):=(cells.filter fun b=>M.testBit b&&d.testBit b).flatMap fun p=>(cells.filter fun b=>M.testBit b&&!d.testBit b).map fun q=>(p,q)
def Bg (pq:ℕ×ℕ):ac:=beq (pq.1/6) (pq.2/6)||beq (pq.1 % 6) (pq.2 % 6)
def v8 (M d:ℕ) (cells:W ℕ):W (ℕ×ℕ) :=
 let pos:=cells.filter fun b=>M.testBit b&&d.testBit b
 let neg:=cells.filter fun b=>M.testBit b&&!d.testBit b
 (pos.flatMap fun p=>(neg.filter fun q=>Bg (p,q)).map fun q=>(p,q)) ++
 (pos.flatMap fun p=>(neg.filter fun q=>!Bg (p,q)).map fun q=>(p,q))
lemma Ao (M d:ℕ) (cells:W ℕ) (pq:ℕ×ℕ) :
  pq ∈ v8 M d cells<->pq ∈ M3 M d cells:=by
 simp only[v8,M3,bp,BC,az,ca];constructor
 . rintro (⟨p,hp,q,⟨hq,_⟩,rfl⟩ | ⟨p,hp,q,⟨hq,_⟩,rfl⟩)
   . exact ⟨p,hp,q,hq,rfl⟩
   . exact ⟨p,hp,q,hq,rfl⟩
 . rintro ⟨p,hp,q,hq,rfl⟩
   cases ha:Bg (p,q)
   . right;exact ⟨p,hp,q,⟨hq,by simp[ha]⟩,rfl⟩
   . left;exact ⟨p,hp,q,⟨hq,ha⟩,rfl⟩
lemma Ay (M d:ℕ) (cells:W ℕ) :
  ∀ pq ∈ v8 M d cells,
   M.testBit pq.1=true/\d.testBit pq.1=true /\
   M.testBit pq.2=true/\d.testBit pq.2=false:=by
 intro pq e;rw[Ao] at e;simp only[M3,BC,az,ca,ah,cj] at e;rcases e with ⟨p,⟨_,i,g⟩,q,⟨_,h,f⟩,rfl⟩;exact ⟨i,g,h,f⟩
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
structure i9 where
 ls:ℕ
 pz:ℕ
 ws:W J
 deriving DecidableEq
inductive o5 where
 | nil:o5
 | cons:J->ℕ->o5->o5
inductive e6 where
 | nil:e6
 | cons:J->ℕ->ℕ->e6->e6
inductive d7 where
 | nil:d7
 | cons:J->ac->ℕ->d7->d7
section FastEval
def i3 (n:ℕ) (f:ℕ->ac):ac:=f n
def Q0 {α:Type} (n:ℕ) (f:ℕ->α):α:=f n
lemma f4 (n:ℕ) (f:ℕ->ac):i3 n f=f n:=rfl
lemma Bz {α:Type} (n:ℕ) (f:ℕ->α):Q0 n f=f n:=rfl
lemma e9 (x y:ac):AA y true x=(x||y):=by cases x<;>rfl
lemma C6 (x y:ac):(if x=true then true else y)=(x||y):=by cases x<;>rfl
lemma f9 {c t:ac} (h:AA false t c=true) :
 c=true/\t=true:=by cases c<;>simp_all
lemma g1 {c t:ac} (hc:c=true) (ht:t=true) :
 AA false t c=true:=by rw[hc];exact ht
def i5 (ls a b s:ℕ):ac:=AA (AA (AA (AA true false (ble s ls)) true (beq b ls)) true (beq a ls)) true (beq ls 0)
def C8 (ls a s:ℕ):ac:=AA (AA (AA true false (ble s ls)) true (beq a ls)) true (beq ls 0)
lemma iH (ls a b s:ℕ) (h:ls=0\/ls=a\/ls=b\/ls < s):i5 ls a b s=true:=by
 unfold i5;simp only[g5];rcases h with rfl | h | h | hlt
 . simp
 . subst h;simp[beq_eq]
 . subst h;simp[beq_eq]
 . have hble:ble s ls=false:=by
    cases hb:ble s ls
    . rfl
    . have:=ble_eq.mp hb;omega
   split_ifs<;>simp_all
lemma gX (ls a s:ℕ) (h:ls=0\/ls=a\/ls < s):C8 ls a s=true:=by
 unfold C8;simp only[g5];rcases h with rfl | h | hlt
 . simp
 . subst h;simp[beq_eq]
 . have hble:ble s ls=false:=by
    cases hb:ble s ls
    . rfl
    . have:=ble_eq.mp hb;omega
   split_ifs<;>simp_all
lemma p5 (ls a b s:ℕ):i5 ls a b s=true<->ls=0\/a=ls\/b=ls\/ls < s:=by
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
def e7 (d:ac) (w:J):ℕ:=AA (motive:=fun _=>ℕ) w.s0 w.s1 d
def d4 (d:ac) (ws:W J):ℕ:=AC (motive:=fun _=>ℕ) 0 (fun w _ ih=>lor (e7 d w) ih) ws
lemma C3 (d:ac):d4 d []=0:=rfl
lemma o7 (d:ac) (w:J) (ws:W J):d4 d (w::ws)=(e7 d w)|||d4 d ws:=rfl
lemma B8 (d:ac) (l1 l2:W J):d4 d (l1++l2)=d4 d l1|||d4 d l2:=by
 induction l1 with
 | nil=>simp[C3]
 | cons x xs ih=>simp[o7,ih,bk]
lemma Av (d:ac) (l:W J):d4 d l.reverse=d4 d l:=by
 induction l with
 | nil=>rfl
 | cons x xs ih=>rw[be,B8,ih,o7,o7,C3,cs,bl]
lemma m6 (d:ac) (ws:W J) (r:ℕ) :
  (d4 d ws).testBit r=ws.any (fun w=>(e7 d w).testBit r):=by
 induction ws with
 | nil=>simp[C3]
 | cons w ws ih=>simp[o7,ih]
def c4 (ws:W J):ℕ:=AC (motive:=fun _=>ℕ) 0 (fun w _ ih=>lor w.s0 ih) ws
def c5 (ws:W J):ℕ:=AC (motive:=fun _=>ℕ) 0 (fun w _ ih=>lor w.s1 ih) ws
def I2 (d:ac):W J->W ℕ
 | []=>[]
 | _::tl =>
  let e:=I2 d tl
  match tl,e with
  | [],_=>[0]
  | w2::_,g9::_=>lor (e7 d w2) g9::e
  | _,[]=>[0]
lemma gB (d:ac):∀ ws:W J,
  I2 d ws=match ws with | []=>[] | _::tl=>d4 d tl::I2 d tl:=by
 intro ws;induction ws with
 | nil=>rfl
 | cons _ tl ih =>
  cases tl with
  | nil=>rfl
  | cons w2 tl2 =>
   conv_lhs=>unfold I2
   simp only[ih];rfl
lemma m9 (ws:W J):c4 ws=d4 false ws:=by
 induction ws with
 | nil=>rfl
 | cons w ws ih=>change lor w.s0 (c4 ws)=lor w.s0 (d4 false ws);rw[ih]
lemma k5 (ws:W J):c5 ws=d4 true ws:=by
 induction ws with
 | nil=>rfl
 | cons w ws ih=>change lor w.s1 (c5 ws)=lor w.s1 (d4 true ws);rw[ih]
def t5:W J->o5
 | []=>.nil
 | w::tl=>.cons w (c4 tl) (t5 tl)
def f5:W J->e6
 | []=>.nil
 | w::tl=>.cons w (c5 tl) (c4 tl) (f5 tl)
def H9 (l:o5):W J:=o5.rec (motive:=fun _=>W J) [] (fun w _ _ ih=>w::ih) l
def m3 (l:e6):W J:=e6.rec (motive:=fun _=>W J) [] (fun w _ _ _ ih=>w::ih) l
lemma An (ws:W J):H9 (t5 ws)=ws:=by
 induction ws with
 | nil=>rfl
 | cons w tl ih=>change w::H9 (t5 tl)=w::tl;rw[ih]
lemma j7 (ws:W J):m3 (f5 ws)=ws:=by
 induction ws with
 | nil=>rfl
 | cons w tl ih=>change w::m3 (f5 tl)=w::tl;rw[ih]
def By (ws:W J) (k:ℕ->e6->ac):ac:=AC (motive:=fun _=>(ℕ->ℕ->e6->ac)->ac) (fun k=>k 0 0 .nil) (fun w _ ih k=>ih fun d e tl=>let g:=lor w.s0 d;let f:=lor w.s1 e;k g f (.cons w e d tl)) ws (fun d _ l2=>k d l2)
lemma T6 (ws:W J) (k:ℕ->e6->ac) :
  By ws k=k (c4 ws) (f5 ws):=by
 have go:∀ (l:W J) (k2:ℕ->ℕ->e6->ac),
   AC (motive:=fun _=>(ℕ->ℕ->e6->ac)->ac)
    (fun k=>k 0 0 .nil)
    (fun w _ ih k =>
     ih fun d e tl =>
      let g:=lor w.s0 d;
      let f:=lor w.s1 e;
       k g f (.cons w e d tl))
    l k2=k2 (c4 l) (c5 l) (f5 l):=by
  intro l;induction l with
  | nil=>intro _;rfl
  | cons w tl ih =>
   intro k2;rw[ih];rfl
 exact go ws (fun d _ l2=>k d l2)
def f6 (ck:J->ac):W J->d7
 | []=>.nil
 | w::tl=>.cons w (ck w) (c5 tl) (f6 ck tl)
def l6 (l:d7):W J:=d7.rec (motive:=fun _=>W J) [] (fun w _ _ _ ih=>w::ih) l
lemma n0 (ck:J->ac) (ws:W J):l6 (f6 ck ws)=ws:=by
 induction ws with
 | nil=>rfl
 | cons w tl ih=>change w::l6 (f6 ck tl)=w::tl;rw[ih]
def Bv (pz h:ℕ) (ws:W J) (k:ℕ->d7->ac):ac:=AC (motive:=fun _=>(ℕ->ℕ->d7->ac)->ac) (fun k=>k 0 0 .nil) (fun w _ ih k=>ih fun e d tl=>let g:=lor w.s0 e;let f:=lor w.s1 d;AA (k g f (.cons w false d tl)) (k g f (.cons w true d tl)) (beq (land (sub pz w.c) h) h)) ws (fun e _ i=>k e i)
lemma S9 (pz d:ℕ) (ws:W J) (k:ℕ->d7->ac) :
  Bv pz d ws k=k (c4 ws) (f6 (fun w=>beq (land (sub pz w.c) d) d) ws):=by
 have go:∀ (l:W J) (k2:ℕ->ℕ->d7->ac),
   AC (motive:=fun _=>(ℕ->ℕ->d7->ac)->ac)
    (fun k=>k 0 0 .nil)
    (fun w _ ih k =>
     ih fun f e tl =>
      let h:=lor w.s0 f;
      let g:=lor w.s1 e;
       AA
        (k h g (.cons w false e tl))
        (k h g (.cons w true e tl))
        (beq (land (sub pz w.c) d) d))
    l k2=k2 (c4 l) (c5 l) (f6 (fun w=>beq (land (sub pz w.c) d) d) l):=by
  intro l;induction l with
  | nil=>intro _;rfl
  | cons w tl ih =>
   intro k2;rw[ih];simp only[f6]
   cases beq (land (sub pz w.c) d) d<;>rfl
 exact go ws (fun f _ i=>k f i)
def Bf (ws:W J) (k:ℕ->d7->ac):ac:=AC (motive:=fun _=>(ℕ->ℕ->d7->ac)->ac) (fun k=>k 0 0 .nil) (fun w _ ih k=>ih fun d e tl=>k (lor w.s0 d) (lor w.s1 e) (.cons w false e tl)) ws (fun d _ f=>k d f)
lemma Hf (ws:W J) (k:ℕ->d7->ac) :
  Bf ws k=k (c4 ws) (f6 (fun _=>false) ws):=by
 have go:∀ (l:W J) (k2:ℕ->ℕ->d7->ac),
   AC (motive:=fun _=>(ℕ->ℕ->d7->ac)->ac)
    (fun k=>k 0 0 .nil)
    (fun w _ ih k=>ih fun d e tl=>k (lor w.s0 d) (lor w.s1 e) (.cons w false e tl))
    l k2=k2 (c4 l) (c5 l) (f6 (fun _=>false) l):=by
  intro l;induction l with
  | nil=>intro _;rfl
  | cons w tl ih=>intro k2;rw[ih];rfl
 exact go ws (fun d _ f=>k d f)
def T9 (ws:W J) (k:ℕ->o5->ac):ac :=
 AC (motive:=fun _=>(ℕ->o5->ac)->ac)
  (fun k=>k 0 .nil)
  (fun w _ ih k=>ih fun d tl=>let ns:=lor w.s0 d;k ns (.cons w d tl))
  ws k
lemma T5 (ws:W J):∀ k,T9 ws k=k (c4 ws) (t5 ws):=by
 induction ws with
 | nil=>intro _;rfl
 | cons w tl ih=>intro k;change T9 tl _=_;rw[ih];rfl
def f7:W J->ℕ
 | []=>0
 | w::tl=>w.s1|||f7 tl
def e4:W J->ℕ
 | []=>0
 | w::tl=>(w.s1&&&f7 tl)|||e4 tl
lemma M0 (l1 l2:W J):f7 (l1++l2)=f7 l1|||f7 l2:=by
 induction l1 with
 | nil=>simp[f7]
 | cons w tl ih=>simp[f7,ih,bk]
lemma S5 (l1 l2:W J):e4 (l1++l2)=(f7 l1&&&f7 l2)|||e4 l1|||e4 l2:=by
 induction l1 with
 | nil=>simp[f7,e4]
 | cons w tl ih =>
  simp only[ci,e4,f7,M0,ih];apply aw;intro r;simp only[au,ar]
  cases w.s1.testBit r<;>cases (f7 tl).testBit r<;>cases (f7 l2).testBit r<;>cases (e4 tl).testBit r<;>cases (e4 l2).testBit r<;>rfl
lemma S0 (l:W J):f7 l.reverse=f7 l:=by
 induction l with
 | nil=>rfl
 | cons w tl ih=>rw[be,M0,ih];simp[f7,bl]
lemma Ba (l:W J):e4 l.reverse=e4 l:=by
 induction l with
 | nil=>rfl
 | cons w tl ih =>
  rw[be,S5,S0,ih];simp only[f7,e4,cs,CR];rw[bo,bl]
lemma Bb (ws:W J) (r:ℕ) :
  (f7 ws).testBit r=ws.any (fun w=>w.s1.testBit r):=by
 induction ws with
 | nil=>simp[f7]
 | cons w tl ih=>simp[f7,ih]
lemma K5 (ws:W J) (r:ℕ) :
  (e4 ws).testBit r=false ->
   ∀ w1 ∈ ws,∀ w2 ∈ ws,w1.s1.testBit r=true->w2.s1.testBit r=true->w1=w2:=by
 induction ws with
 | nil=>intro _ _ h;cases h
 | cons w tl ih =>
  intro h w1 e w2 d h1 h2;simp only[e4,au,ar,CF,Bool.and_eq_false_iff] at h;rcases aN.mp e with rfl | hw1'<;>rcases aN.mp d with rfl | hw2'
  . rfl
  . exfalso
    have hs:(f7 tl).testBit r=true:=by
     rw[Bb,bz];exact ⟨w2,hw2',h2⟩
    rcases h.1 with ha | hb
    . rw[h1] at ha;cases ha
    . rw[hs] at hb;cases hb
  . exfalso
    have hs:(f7 tl).testBit r=true:=by
     rw[Bb,bz];exact ⟨w1,hw1',h1⟩
    rcases h.1 with ha | hb
    . rw[h2] at ha;cases ha
    . rw[hs] at hb;cases hb
  . exact ih h.2 w1 hw1' w2 hw2' h1 h2
def v6 (ws:W J) (s d:ℕ) (k:ℕ->ℕ->ac):ac:=AC (motive:=fun _=>ℕ->ℕ->ac) (fun s d=>k s d) (fun w _ ih s d=>ih (lor s w.s1) (lor d (land s w.s1))) ws s d
lemma w6 (ws:W J):∀ s d k,
  v6 ws s d k=k (s|||f7 ws) (d|||(s&&&f7 ws)|||e4 ws):=by
 induction ws with
 | nil=>intro s d k;simp[v6,f7,e4]
 | cons w tl ih =>
  intro s d k;change v6 tl (lor s w.s1) (lor d (land s w.s1)) k=_;rw[ih];congr 1
  . simp only[f7,j0,bk]
  . simp only[f7,e4,j0,i4];apply aw;intro r;simp only[au,ar]
    cases s.testBit r<;>cases w.s1.testBit r<;>cases d.testBit r<;>cases (f7 tl).testBit r<;>cases (e4 tl).testBit r<;>rfl
def Hp (ws:e6) (s d:ℕ) (k:ℕ->ℕ->ac):ac:=e6.rec (motive:=fun _=>ℕ->ℕ->ac) (fun s d=>k s d) (fun w _ _ _ ih s d=>ih (lor s w.s1) (lor d (land s w.s1))) ws s d
lemma eU (ws:e6):∀ s d k,Hp ws s d k=v6 (m3 ws) s d k:=by
 induction ws with
 | nil=>intro _ _ _;rfl
 | cons w _ _ tl ih=>intro s d k;exact ih _ _ k
def n1 (d:ℕ) (w:J):ac:=beq (land d w.s0) 0||beq (land d w.a0) 0
def z3 (d:ℕ) (w:J):ℕ:=if beq (land d w.s0) 0 then (if beq (land d w.a0) 0 then w.s1 else w.a0) else w.s0
def o3 (d:ℕ):W J->ℕ
 | []=>0
 | w::tl=>z3 d w|||o3 d tl
lemma R6 (d:ℕ) (l1 l2:W J) :
  o3 d (l1++l2)=o3 d l1|||o3 d l2:=by
 induction l1 with
 | nil=>simp[o3]
 | cons w tl ih=>simp[o3,ih,bk]
lemma Am (d:ℕ) (l:W J):o3 d l.reverse=o3 d l:=by
 induction l with
 | nil=>rfl
 | cons w tl ih=>rw[be,R6,ih];simp[o3,bl]
lemma eA (d:ℕ) (ws:W J) (r:ℕ) :
  (o3 d ws).testBit r=ws.any (fun w=>(z3 d w).testBit r):=by
 induction ws with
 | nil=>simp[o3]
 | cons w tl ih=>simp[o3,ih]
def o8 (d:ℕ) (ws:W J) (e:ℕ) (k:ℕ->ac):ac:=AC (motive:=fun _=>ℕ->ac) k (fun w _ ih e=>AA (AA false (ih (lor e w.s0)) (beq (land d w.a0) 0)) (AA (ih (lor e w.a0)) (ih (lor e w.s1)) (beq (land d w.a0) 0)) (beq (land d w.s0) 0)) ws e
lemma S4 (d:ℕ) (ws:W J):∀ e k,
  o8 d ws e k=(ws.all (n1 d)&&k (e|||o3 d ws)):=by
 induction ws with
 | nil=>intro e k;simp[o8,o3]
 | cons w tl ih =>
  intro e k
  change AA (motive:=fun _=>ac)
   (AA false (o8 d tl (lor e w.s0) k) (beq (land d w.a0) 0))
   (AA (o8 d tl (lor e w.a0) k) (o8 d tl (lor e w.s1) k) (beq (land d w.a0) 0))
   (beq (land d w.s0) 0)=_
  simp only[g5,ih,all_cons,n1,z3,o3,j0,bk]
  cases beq (land d w.s0) 0<;>cases beq (land d w.a0) 0<;>simp
def M6 (d:ℕ) (ws:e6) (e:ℕ) (k:ℕ->ac):ac:=e6.rec (motive:=fun _=>ℕ->ac) k (fun w _ _ _ ih e=>AA (AA false (ih (lor e w.s0)) (beq (land d w.a0) 0)) (AA (ih (lor e w.a0)) (ih (lor e w.s1)) (beq (land d w.a0) 0)) (beq (land d w.s0) 0)) ws e
lemma eT (d:ℕ) (ws:e6):∀ e k,M6 d ws e k=o8 d (m3 ws) e k:=by
 induction ws with
 | nil=>intro _ _;rfl
 | cons w _ _ tl ih =>
  intro e k
  change AA (motive:=fun _=>ac)
   (AA false (M6 d tl (lor e w.s0) k) (beq (land d w.a0) 0))
   (AA (M6 d tl (lor e w.a0) k) (M6 d tl (lor e w.s1) k) (beq (land d w.a0) 0))
   (beq (land d w.s0) 0)=_
  simp only[ih];rfl
def m0 (f:ℕ) (ws:W J):ac:=v6 ws 0 0 fun _ d=>let e:=xor f d;o8 e ws 0 fun g=>beq g f
lemma L9 (d:ℕ) (ws:W J) :
  m0 d ws=(ws.all (n1 (d^^^e4 ws))&&beq (o3 (d^^^e4 ws) ws) d):=by
 unfold m0;rw[w6,S4];simp
def Ar (k h g f:ℕ) (i j:W J) (e:e6):ac :=
 v6 i g 0 fun s1 d1 =>
 v6 j s1 d1 fun g9 d2 =>
 Hp e g9 d2 fun _ d3 =>
  let d:=xor k d3;
   let go (l:ℕ):ac :=
    o8 d i l fun c1 =>
    o8 d j c1 fun c2 =>
    M6 d e c2 fun c3=>beq c3 k
   AA
    (AA false (go h) (beq (land d f) 0))
    (AA (go f) (go g) (beq (land d f) 0))
    (beq (land d h) 0)
def C9 (e d f g ks0 ka0:ℕ):ac:=let o0:=lor d f;AA (AA (let o1:=lor d g;AA (beq (lor o1 ka0) e) true (beq (lor o1 ks0) e)) true (beq (lor o0 ka0) e)) true (beq (lor o0 ks0) e)
def e5 (e f d:W J):W J:=e.reverse++(f.reverse++d)
lemma Q8 (g:ℕ) (nw:J) (e f:W J) (d:e6) :
  Ar g nw.s0 nw.s1 nw.a0 e f d =
   m0 g (nw::e5 e f (m3 d)):=by
 unfold Ar;rw[w6,w6,eU,w6,L9]
 have i :
   ((((0|||(nw.s1&&&f7 e)|||e4 e) |||
    ((nw.s1|||f7 e)&&&f7 f)|||e4 f) |||
    (((nw.s1|||f7 e)|||f7 f)&&&f7 (m3 d))|||e4 (m3 d))) =
   e4 (nw::e5 e f (m3 d)):=by
  simp only[e5,e4,S5,M0,Ba,S0];apply aw;intro r;simp only[au,ar,cp]
  cases nw.s1.testBit r<;>cases (f7 e).testBit r<;>cases (e4 e).testBit r <;>
  cases (f7 f).testBit r<;>cases (e4 f).testBit r <;>
  cases (f7 (m3 d)).testBit r<;>cases (e4 (m3 d)).testBit r<;>rfl
 rw[show xor g _=g^^^e4 (nw::e5 e f (m3 d)) from congrArg (g^^^·) i]
 set h:=g^^^e4 (nw::e5 e f (m3 d))
 simp only[g5,eT,S4,e5,all_cons,all_append,all_reverse,
  n1,z3,o3,R6,Am,bk,BA]
 cases beq (land h nw.s0) 0<;>cases beq (land h nw.a0) 0 <;>
 simp
def Be (ws:d7) (s d:ℕ) (k:ℕ->ℕ->ac):ac:=d7.rec (motive:=fun _=>ℕ->ℕ->ac) (fun s d=>k s d) (fun w _ _ _ ih s d=>ih (lor s w.s1) (lor d (land s w.s1))) ws s d
lemma Hb (ws:d7):∀ s d k,Be ws s d k=v6 (l6 ws) s d k:=by
 induction ws with
 | nil=>intro _ _ _;rfl
 | cons w _ _ tl ih=>intro s d k;exact ih _ _ k
def C1 (d:ℕ) (ws:d7) (e:ℕ) (k:ℕ->ac):ac:=d7.rec (motive:=fun _=>ℕ->ac) k (fun w _ _ _ ih e=>AA (AA false (ih (lor e w.s0)) (beq (land d w.a0) 0)) (AA (ih (lor e w.a0)) (ih (lor e w.s1)) (beq (land d w.a0) 0)) (beq (land d w.s0) 0)) ws e
lemma Ha (d:ℕ) (ws:d7):∀ e k,C1 d ws e k=o8 d (l6 ws) e k:=by
 induction ws with
 | nil=>intro _ _;rfl
 | cons w _ _ tl ih =>
  intro e k
  change AA (motive:=fun _=>ac)
   (AA false (C1 d tl (lor e w.s0) k) (beq (land d w.a0) 0))
   (AA (C1 d tl (lor e w.a0) k) (C1 d tl (lor e w.s1) k) (beq (land d w.a0) 0))
   (beq (land d w.s0) 0)=_
  simp only[ih];rfl
def Q4 (j m k l:ℕ) (e:J) (h i:W J) (f:d7):ac :=
 v6 h (lor k e.s1) (land k e.s1) fun s1 d1 =>
 v6 i s1 d1 fun g9 d2 =>
 Be f g9 d2 fun _ d3 =>
 let d:=xor j d3;
  let go (g:ℕ):ac :=
   AA
    (AA false
     (o8 d h (lor g e.s0) fun c1 =>
      o8 d i c1 fun c2 =>
      C1 d f c2 fun c3=>beq c3 j)
     (beq (land d e.a0) 0))
    (AA
     (o8 d h (lor g e.a0) fun c1 =>
      o8 d i c1 fun c2 =>
      C1 d f c2 fun c3=>beq c3 j)
     (o8 d h (lor g e.s1) fun c1 =>
      o8 d i c1 fun c2 =>
      C1 d f c2 fun c3=>beq c3 j)
     (beq (land d e.a0) 0))
    (beq (land d e.s0) 0)
  AA
   (AA false (go m) (beq (land d l) 0))
   (AA (go l) (go k) (beq (land d l) 0))
   (beq (land d m) 0)
lemma B4 (i:ℕ) (nw d:J) (f g:W J) (e:d7) :
  Q4 i nw.s0 nw.s1 nw.a0 d f g e =
   m0 i (nw::d::e5 f g (l6 e)):=by
 unfold Q4;rw[w6,w6,Hb,w6,L9]
 have j :
   ((((land nw.s1 d.s1|||(lor nw.s1 d.s1&&&f7 f)|||e4 f) |||
    ((lor nw.s1 d.s1|||f7 f)&&&f7 g)|||e4 g) |||
    (((lor nw.s1 d.s1|||f7 f)|||f7 g)&&&f7 (l6 e))|||e4 (l6 e))) =
   e4 (nw::d::e5 f g (l6 e)):=by
  simp only[e5,e4,f7,S5,M0,Ba,S0,i4,j0];apply aw;intro r;simp only[au,ar]
  cases nw.s1.testBit r<;>cases d.s1.testBit r<;>cases (f7 f).testBit r <;>
  cases (e4 f).testBit r<;>cases (f7 g).testBit r<;>cases (e4 g).testBit r <;>
  cases (f7 (l6 e)).testBit r<;>cases (e4 (l6 e)).testBit r<;>rfl
 rw[show xor i _=i^^^e4 (nw::d::e5 f g (l6 e)) from congrArg (i^^^·) j]
 set h:=i^^^e4 (nw::d::e5 f g (l6 e))
 simp only[g5,Ha,S4,e5,all_cons,all_append,all_reverse,
  n1,z3,o3,R6,Am,j0,bk,BA]
 cases beq (land h nw.s0) 0<;>cases beq (land h nw.a0) 0 <;>
 cases beq (land h d.s0) 0<;>cases beq (land h d.a0) 0 <;>
 simp
def Q3 (k h g f:ℕ) (i j:W J) (e:d7):ac :=
 v6 i g 0 fun s1 d1 =>
 v6 j s1 d1 fun g9 d2 =>
 Be e g9 d2 fun _ d3 =>
 let d:=xor k d3;
  let go (l:ℕ):ac :=
   o8 d i l fun c1 =>
   o8 d j c1 fun c2 =>
   C1 d e c2 fun c3=>beq c3 k
  AA
   (AA false (go h) (beq (land d f) 0))
   (AA (go f) (go g) (beq (land d f) 0))
   (beq (land d h) 0)
lemma Q1 (g:ℕ) (nw:J) (e f:W J) (d:d7) :
  Q3 g nw.s0 nw.s1 nw.a0 e f d =
   m0 g (nw::e5 e f (l6 d)):=by
 unfold Q3;rw[w6,w6,Hb,w6,L9]
 have i :
   ((((0|||(nw.s1&&&f7 e)|||e4 e) |||
    ((nw.s1|||f7 e)&&&f7 f)|||e4 f) |||
    (((nw.s1|||f7 e)|||f7 f)&&&f7 (l6 d))|||e4 (l6 d))) =
   e4 (nw::e5 e f (l6 d)):=by
  simp only[e5,e4,S5,M0,Ba,S0];apply aw;intro r;simp only[au,ar,cp]
  cases nw.s1.testBit r<;>cases (f7 e).testBit r<;>cases (e4 e).testBit r <;>
  cases (f7 f).testBit r<;>cases (e4 f).testBit r <;>
  cases (f7 (l6 d)).testBit r<;>cases (e4 (l6 d)).testBit r<;>rfl
 rw[show xor g _=g^^^e4 (nw::e5 e f (l6 d)) from congrArg (g^^^·) i]
 set h:=g^^^e4 (nw::e5 e f (l6 d))
 simp only[g5,Ha,S4,e5,all_cons,all_append,all_reverse,
  n1,z3,o3,R6,Am,bk,BA]
 cases beq (land h nw.s0) 0<;>cases beq (land h nw.a0) 0<;>simp
def Bp (d:ℕ) (ws:W J)
  (k0:ac) (k1:ℕ->ac) (k2:ℕ->ℕ->ac) (k3:ac):ac :=
 AC (motive:=fun _=>ℕ->ℕ->ac)
  (fun v1 v2 =>
   AA (AA (k2 (CG v1) (CG v2)) (k1 (CG v1)) (beq v2 0)) k0 (beq v1 0))
  (fun w _ ih v1 v2 =>
   AA
    (AA
     (AA
      (AA k3 (ih v1 (succ w.tt)) (beq v2 0))
      (ih (succ w.tt) 0) (beq v1 0))
     (ih v1 v2) (beq (land d w.a0) 0))
    (ih v1 v2) (beq (land d w.s0) 0))
  ws 0 0
lemma Hg (d:ℕ) (ws:W J) (k0:ac) (k1:ℕ->ac) (k2:ℕ->ℕ->ac) (k3:ac) :
  Bp d ws k0 k1 k2 k3 =
   match ws.filter (fun w=>!n1 d w) with
   | []=>k0
   | [u1]=>k1 u1.tt
   | [u1,u2]=>k2 u1.tt u2.tt
   | _::_::_::_=>k3:=by
 have go:∀ (l:W J) (f:W J) (v1 v2:ℕ),
   (f=[]/\v1=0/\v2=0 \/
    (∃ u1,f=[u1]/\v1=succ u1.tt/\v2=0) \/
    (∃ u1 u2,f=[u1,u2]/\v1=succ u1.tt/\v2=succ u2.tt)) ->
   AC (motive:=fun _=>ℕ->ℕ->ac)
    (fun v1 v2=>AA (AA (k2 (CG v1) (CG v2)) (k1 (CG v1)) (beq v2 0)) k0 (beq v1 0))
    (fun w _ ih v1 v2=>AA (AA (AA (AA k3 (ih v1 (succ w.tt)) (beq v2 0)) (ih (succ w.tt) 0) (beq v1 0)) (ih v1 v2) (beq (land d w.a0) 0)) (ih v1 v2) (beq (land d w.s0) 0))
    l v1 v2 =
   match f++l.filter (fun w=>!n1 d w) with
   | []=>k0
   | [u1]=>k1 u1.tt
   | [u1,u2]=>k2 u1.tt u2.tt
   | _::_::_::_=>k3:=by
  intro l;induction l with
  | nil =>
   intro f v1 v2 e;rcases e with ⟨rfl,rfl,rfl⟩ | ⟨u1,rfl,rfl,rfl⟩ | ⟨u1,u2,rfl,rfl,rfl⟩<;>rfl
  | cons w tl ih =>
   intro f v1 v2 e;dsimp only;rw[BD];have g:(!n1 d w)=!((beq (land d w.s0) 0)||(beq (land d w.a0) 0)):=rfl;rw[g]
   cases hs:beq (land d w.s0) 0
   . cases ha:beq (land d w.a0) 0
     . simp only[ao,aj,↓reduceIte];rcases e with ⟨rfl,rfl,rfl⟩ | ⟨u1,rfl,rfl,rfl⟩ | ⟨u1,u2,rfl,rfl,rfl⟩
       . exact ih [w] (succ w.tt) 0 (inr (inl ⟨w,rfl,rfl,rfl⟩))
       . have:=ih [u1,w] (succ u1.tt) (succ w.tt) (inr (inr ⟨u1,w,rfl,rfl,rfl⟩));simpa only[ci,cq,Nat.beq,g5,↓reduceIte] using this
       . simp only[ci,Nat.beq,g5];rfl
     . simp only[ao,ai,ae,↓reduceIte];exact ih f v1 v2 e
   . simp only[an,ai,ae,↓reduceIte];exact ih f v1 v2 e
 unfold Bp;exact go ws [] 0 0 (inl ⟨rfl,rfl,rfl⟩)
def E9 (z:ℕ) (ws:W J):ac:=AC (motive:=fun _=>ac) false (fun x _ ih=>AA ih true (beq z x.tt)) ws
lemma iY (z:ℕ) (ws:W J):E9 z ws=(ws.map J.tt).contains z:=by
 induction ws with
 | nil=>rfl
 | cons x xs ih =>
  change AA (motive:=fun _=>ac) (E9 z xs) true (beq z x.tt)=_;rw[g5,ih,bL,List.contains_cons];have hq:beq z x.tt=(z==x.tt):=rfl;rw[hq];cases z==x.tt<;>simp
def v7 (d z:ℕ) (ws:W J):ac:=AA (AA (AA true false (E9 z ws)) false (beq z d)) false (beq z 0)
def n7 (z:ℕ) (ws:W J):ac:=AA (AA true false (E9 z ws)) false (beq z 0)
def n8 (d z:ℕ) (ws:W J):ac:=AA (AA true false (E9 z ws)) false (beq z d)
lemma Hd {d z:ℕ} {ws:W J} (h0:z≠0) (h1:z≠d) (hm:z ∉ ws.map J.tt) :
  v7 d z ws=true:=by
 unfold v7;simp only[g5,iY]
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
lemma cO {d z:ℕ} {ws:W J} (h:v7 d z ws=true) :
  n7 z ws=true:=by
 unfold v7 at h;unfold n7;simp only[g5] at h ⊢
 cases h0:beq z 0<;>cases h1:beq z d<;>cases hm:E9 z ws<;>simp_all
lemma cV {d z:ℕ} {ws:W J} (h:v7 d z ws=true) :
  n8 d z ws=true:=by
 unfold v7 at h;unfold n8;simp only[g5] at h ⊢
 cases h0:beq z 0<;>cases h1:beq z d<;>cases hm:E9 z ws<;>simp_all
def i8 (xs d:W J) (k:W J->ac):ac:=AC (motive:=fun _=>W J->ac) (fun d=>k d) (fun x _ ih d=>ih (x::d)) xs d
lemma l4 (xs:W J):∀ d k,i8 xs d k=k (xs.reverse++d):=by
 induction xs with
 | nil=>intro _ _;rfl
 | cons x xs ih=>intro d k;change i8 xs (x::d) k=_;rw[ih];simp
def w9 (d:ℕ) (ws:W J):ac:=AC (motive:=fun _=>ac) false (fun a t _=>AC (motive:=fun _=>ac) (beq a.tt d) (fun _ _ _=>false) t) ws
lemma Hm (d:ℕ) (ws:W J):w9 d ws=(ws.map J.tt==[d]):=by
 cases ws with
 | nil=>rfl
 | cons a t =>
  cases t with
  | nil=>simp[w9];rfl
  | cons _ _=>simp[w9]
def x0 (nb:ac) (d e:ℕ) (ws:W J):ac:=AC (motive:=fun _=>ac) false (fun a t _=>AC (motive:=fun _=>ac) (AA (AA false (beq a.tt e) nb) true (beq a.tt d)) (fun b t2 _=>AC (motive:=fun _=>ac) (AA (beq (lor a.tt b.tt) d) true (beq (land a.tt b.tt) d)) (fun _ _ _=>false) t2) t) ws
def A7 (nb:ac) (f d e:ℕ) (ws:W J):ac:=AC (motive:=fun _=>ac) false (fun a t _=>AC (motive:=fun _=>ac) (AA (AA false (beq a.tt e) nb) true (beq a.tt d)) (fun b t2 _=>AC (motive:=fun _=>ac) (let ab:=land a.tt b.tt;let aob:=lor a.tt b.tt;AA (AA (AA (AA (AA false (AA (AA (let na:=xor f a.tt;let nbw:=xor f b.tt;AA (AA (AA (beq (lor a.tt nbw) d) true (beq (land a.tt nbw) d)) true (beq (lor na b.tt) d)) true (beq (land na b.tt) d)) true (beq aob e)) true (beq ab e)) nb) true (beq aob d)) true (beq ab d)) true (beq b.tt d)) true (beq a.tt d)) (fun c t3 _=>AC (motive:=fun _=>ac) (let ab:=land a.tt b.tt;let aob:=lor a.tt b.tt;AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (beq (land (lor b.tt c.tt) a.tt) d) true (beq (lor (land b.tt c.tt) a.tt) d)) true (beq (land (lor a.tt c.tt) b.tt) d)) true (beq (lor (land a.tt c.tt) b.tt) d)) true (beq (land aob c.tt) d)) true (beq (lor ab c.tt) d)) true (beq (lor aob c.tt) d)) true (beq (land ab c.tt) d)) true (beq c.tt d)) true (beq b.tt d)) true (beq a.tt d)) (fun _ _ _=>false) t3) t2) t) ws
def h9 (ws:W J):ℕ:=AC (motive:=fun _=>ℕ) 0 (fun _ _ ih=>succ ih) ws
lemma y6 (ws:W J):h9 ws=ws.length:=by
 induction ws with
 | nil=>rfl
 | cons _ _ ih=>change h9 _+1=_+1;rw[ih]
def j3 (d tt g h f e i:ℕ) (a b:J) (k:J->ac):ac:=AB (motive:=fun _=>ac) false (fun tt _=>AB (motive:=fun _=>ac) false (fun g _=>AB (motive:=fun _=>ac) false (fun h _=>AB (motive:=fun _=>ac) false (fun f _=>AB (motive:=fun _=>ac) false (fun e _=>AB (motive:=fun _=>ac) false (fun i _=>AB (motive:=fun _=>ac) false (fun x _=>AB (motive:=fun _=>ac) false (fun y _=>AB (motive:=fun _=>ac) false (fun zc _=>AB (motive:=fun _=>ac) false (fun znc _=>k ⟨tt,g,h,f,e,i,x,y,zc,znc⟩) (add (xor d zc) 1)) (add (lor x y) 1)) (add (land a.b b.b) 1)) (add (lor a.a b.a) 1)) (add i 1)) (add e 1)) (add f 1)) (add h 1)) (add g 1)) (add tt 1)
def j4 (d tt g h f e i:ℕ) (a b:J) (k:J->ac):ac:=AB (motive:=fun _=>ac) false (fun tt _=>AB (motive:=fun _=>ac) false (fun g _=>AB (motive:=fun _=>ac) false (fun h _=>AB (motive:=fun _=>ac) false (fun f _=>AB (motive:=fun _=>ac) false (fun e _=>AB (motive:=fun _=>ac) false (fun i _=>AB (motive:=fun _=>ac) false (fun x _=>AB (motive:=fun _=>ac) false (fun y _=>AB (motive:=fun _=>ac) false (fun zc _=>AB (motive:=fun _=>ac) false (fun znc _=>k ⟨tt,g,h,f,e,i,x,y,zc,znc⟩) (add (xor d zc) 1)) (add (lor x y) 1)) (add (lor a.b b.b) 1)) (add (land a.a b.a) 1)) (add i 1)) (add e 1)) (add f 1)) (add h 1)) (add g 1)) (add tt 1)
def Bq (k i d ls pz:ℕ) (e:ac) (g:ℕ->ℕ->W J->ac) (ws:W J)
  (a:J) (l j:W J):ac :=
 let tt:=xor k a.tt;
 AA false
  (let f:=sub pz a.c;
   AA false
    (AA false
     (let baseZ0:=lor (lor (c4 l) (c4 j)) a.a0;
      AB (motive:=fun _=>ac) false (fun tt _ =>
      AB (motive:=fun _=>ac) false (fun m _ =>
      AB (motive:=fun _=>ac) false (fun n _ =>
       i8 l j fun r =>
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
     (v7 k tt ws))
    (beq (land f d) d))
  (C8 ls a.tt tt)
def E8 (k j h e ls pz:ℕ) (d:ac) (g:ℕ->ℕ->W J->ac) (ws:W J):W J->W J->ac:=fun l f=>AC (motive:=fun _=>W J->ac) (fun _=>false) (fun a i ih f=>AA (ih (a::f)) true (AA false (Bq k j h ls pz d g ws a f i) (beq (lor e a.s1) j))) l f
def L2 (t e d pz:ℕ) (n:ℕ->ℕ->W J->ac) (ws:W J) (a b:J) (q k:ℕ) (p s:W J) (l:o5) (tt:ℕ):ac:=let i:=land a.lo b.lo;let j:=land a.hi b.hi;let g:=xor i j;let h:=land i g;AA false (let f:=sub pz (lor (land a.a b.nc) (land b.a a.nc));AA false (AA false (let o:=xor g h;j3 d tt i j h g o a b fun nw=>i8 s (H9 l) fun m=>i8 p m fun r=>AB (motive:=fun _=>ac) false (fun f _=>n nw.tt f (nw::r)) (add f 1)) (n7 tt ws)) (beq (land f e) e)) (beq (lor (lor q k) h) t)
def L6 (o u e d pz:ℕ) (n:ℕ->ℕ->W J->ac) (ws:W J) (a b:J) (s k:ℕ) (q t:W J) (l:o5) (tt:ℕ):ac:=let i:=lor a.lo b.lo;let j:=lor a.hi b.hi;let g:=xor i j;let h:=land i g;AA false (let f:=sub pz (lor (land a.b b.nc) (land b.b a.nc));AA false (AA false (let p:=xor g h;j4 d tt i j h g p a b fun nw=>i8 t (H9 l) fun m=>i8 q m fun r=>AB (motive:=fun _=>ac) false (fun f _=>n nw.tt f (nw::r)) (add f 1)) (n8 o tt ws)) (beq (land f e) e)) (beq (lor (lor s k) h) u)
def L7 (o n g d ls pz:ℕ) (j:ℕ->ℕ->W J->ac) (ws:W J)
  (p:o5) (f:W J) (e:ℕ):ac :=
 o5.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
  (fun a _ m ih f e =>
   AA (ih (a::f) (lor e a.s0)) true (o5.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
     (fun b h i ih2 l k =>
      AA (AA (ih2 (b::l) (lor k b.s0)) true (let tt:=lor a.tt b.tt;AA false (L6 o n g d pz j ws a b k h f l i tt) (i5 ls a.tt b.tt tt))) true (let tt:=land a.tt b.tt;AA false (L2 n g d pz j ws a b k h f l i tt) (i5 ls a.tt b.tt tt)))
     m [] e))
  p f e
def H7 (z1 w d e j sz _pz:ℕ) (h:ℕ->ℕ->W J->ac) (ws:W J)
  (u:ac) (a b:J) (z2 y:ℕ) (z z0:W J) (t:o5) (tt i o v:ℕ):ac :=
 let l:=xor o v;
 let n:=land o l;
 let f:=lor (lor z2 y) n;
  let s (k:J->W J->ac):ac :=
   AA false
    (let x:=xor l n;
     AA
      (j3 e tt o v n l x a b fun nw =>
       i8 z0 (H9 t) fun m=>i8 z m fun r=>k nw r)
      (j4 e tt o v n l x a b fun nw =>
       i8 z0 (H9 t) fun m=>i8 z m fun r=>k nw r)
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
def S6 (m s d e f sz ls pz:ℕ) (l:ℕ->ℕ->W J->ac) (ws:W J) (t:o5) (i:W J) (g:ℕ):ac:=o5.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false) (fun a _ r ih i g=>AA (ih (a::i) (lor g a.s0)) true (o5.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false) (fun b j k ih2 q p=>AA (AA (ih2 (b::q) (lor p b.s0)) true (let tt:=lor a.tt b.tt;AA false (let h:=sub pz (lor (land a.b b.nc) (land b.b a.nc));AA false (let n:=lor a.lo b.lo;let o:=lor a.hi b.hi;H7 m s d e f sz pz l ws true a b p j i q k tt h n o) (beq (land h d) d)) (i5 ls a.tt b.tt tt))) true (let tt:=land a.tt b.tt;AA false (let h:=sub pz (lor (land a.a b.nc) (land b.a a.nc));AA false (let n:=land a.lo b.lo;let o:=land a.hi b.hi;H7 m s d e f sz pz l ws false a b p j i q k tt h n o) (beq (land h d) d)) (i5 ls a.tt b.tt tt))) r [] g)) t i g
def C4 (ls:ℕ)
  (n o:J->J->ℕ->ℕ->ℕ->ℕ->W J->W J->e6->ℕ->ac)
  (l2:e6):ac :=
 let q (a:J) (f:W J) (p:e6) (d e:ℕ):ac :=
  e6.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>false)
   (fun b g h i ih l j k =>
    AA (AA (ih (b::l) (lor j b.s1) (lor k b.s0)) true (o a b j g k h f l i (lor a.tt b.tt))) true (n a b j g k h f l i (land a.tt b.tt)))
   p [] d e
 let u (a:J) (f:W J) (p:e6) (d e:ℕ):ac :=
  e6.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>false)
   (fun b g h i ih l j k =>
    AA (ih (b::l) (lor j b.s1) (lor k b.s0)) true (AA
      (let tt:=lor a.tt b.tt;
       AA (o a b j g k h f l i tt) false (ble tt ls))
      (AA (o a b j g k h f l i (lor a.tt b.tt)) true (n a b j g k h f l i (land a.tt b.tt)))
      (beq b.tt ls)))
   p [] d e
 let v (a:J) (f:W J) (p:e6) (d e:ℕ):ac :=
  e6.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>false)
   (fun b g h i ih l j k =>
    AA (AA (ih (b::l) (lor j b.s1) (lor k b.s0)) true (o a b j g k h f l i (lor a.tt b.tt))) true (AA
      (AA
       (let tt:=land a.tt b.tt;
        AA (n a b j g k h f l i tt) false (ble tt ls))
       false (ble b.tt ls))
      (n a b j g k h f l i (land a.tt b.tt))
      (beq b.tt ls)))
   p [] d e
 let s (a:J) (f:W J) (p:e6) (d e:ℕ):ac :=
  e6.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>false)
   (fun b g h i ih l j k =>
    AA (ih (b::l) (lor j b.s1) (lor k b.s0)) true (let tt:=lor a.tt b.tt;
      AA (o a b j g k h f l i tt) false (ble tt ls)))
   p [] d e
 let t (a:J) (f:W J) (p:e6) (d e:ℕ):ac :=
  e6.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>false)
   (fun b g h i ih l j k =>
    AA (AA (ih (b::l) (lor j b.s1) (lor k b.s0)) true (o a b j g k h f l i (lor a.tt b.tt))) true (AA
      (let tt:=land a.tt b.tt;
       AA (n a b j g k h f l i tt) false (ble tt ls))
      false (ble b.tt ls)))
   p [] d e
 AA
  (e6.rec (motive:=fun _=>ac) false
   (fun a _ _ m _ =>
    AA
     (e6.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>false)
      (fun a _ _ m ih f d e =>
       AA (ih (a::f) (lor d a.s1) (lor e a.s0)) true (AA
         (AA
          (v a f m d e) (u a f m d e) (ble a.tt ls))
         (q a f m d e)
         (beq a.tt ls)))
      l2 [] 0 0)
     (AA (e6.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>false)
       (fun a2 _ _ r ih f d e =>
        AA (ih (a2::f) (lor d a2.s1) (lor e a2.s0)) true (AA
          (t a2 f r d e) (s a2 f r d e) (ble a2.tt ls)))
       m [a] a.s1 a.s0) true (q a [] m 0 0))
     (beq a.tt ls))
   l2)
  (e6.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>false)
   (fun a _ _ m ih f d e =>
    AA (ih (a::f) (lor d a.s1) (lor e a.s0)) true (q a f m d e))
   l2 [] 0 0)
  (beq ls 0)
def y4 (ls:ℕ)
  (k l:J->ac->J->ac->ℕ->ℕ->W J->W J->d7->ℕ->ac)
  (l1:d7):ac :=
 let n (a:J) (ka:ac) (e:W J) (m:d7) (d:ℕ):ac :=
  d7.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
   (fun b kb f g ih i h =>
    AA (AA (ih (b::i) (lor h b.s1)) true (l a ka b kb h f e i g (lor a.tt b.tt))) true (k a ka b kb h f e i g (land a.tt b.tt)))
   m [] d
 let r (a:J) (ka:ac) (e:W J) (m:d7) (d:ℕ):ac :=
  d7.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
   (fun b kb f g ih i h =>
    AA (ih (b::i) (lor h b.s1)) true (AA
      (let tt:=lor a.tt b.tt;
       AA (l a ka b kb h f e i g tt) false (ble tt ls))
      (AA (l a ka b kb h f e i g (lor a.tt b.tt)) true (k a ka b kb h f e i g (land a.tt b.tt)))
      (beq b.tt ls)))
   m [] d
 let s (a:J) (ka:ac) (e:W J) (m:d7) (d:ℕ):ac :=
  d7.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
   (fun b kb f g ih i h =>
    AA (AA (ih (b::i) (lor h b.s1)) true (l a ka b kb h f e i g (lor a.tt b.tt))) true (AA
      (AA
       (let tt:=land a.tt b.tt;
        AA (k a ka b kb h f e i g tt) false (ble tt ls))
       false (ble b.tt ls))
      (k a ka b kb h f e i g (land a.tt b.tt))
      (beq b.tt ls)))
   m [] d
 let p (a:J) (ka:ac) (e:W J) (m:d7) (d:ℕ):ac :=
  d7.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
   (fun b kb f g ih i h =>
    AA (ih (b::i) (lor h b.s1)) true (let tt:=lor a.tt b.tt;
      AA (l a ka b kb h f e i g tt) false (ble tt ls)))
   m [] d
 let q (a:J) (ka:ac) (e:W J) (m:d7) (d:ℕ):ac :=
  d7.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
   (fun b kb f g ih i h =>
    AA (AA (ih (b::i) (lor h b.s1)) true (l a ka b kb h f e i g (lor a.tt b.tt))) true (AA
      (let tt:=land a.tt b.tt;
       AA (k a ka b kb h f e i g tt) false (ble tt ls))
      false (ble b.tt ls)))
   m [] d
 AA
  (d7.rec (motive:=fun _=>ac) false
   (fun a ka _ j _ =>
    AA
     (d7.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
      (fun a ka _ j ih e d =>
       AA (ih (a::e) (lor d a.s1)) true (AA
         (AA
          (s a ka e j d) (r a ka e j d) (ble a.tt ls))
         (n a ka e j d)
         (beq a.tt ls)))
      l1 [] 0)
     (AA (d7.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
       (fun a2 ka2 _ o ih e d =>
        AA (ih (a2::e) (lor d a2.s1)) true (AA
          (q a2 ka2 e o d) (p a2 ka2 e o d) (ble a2.tt ls)))
       j [a] a.s1) true (n a ka [] j 0))
     (beq a.tt ls))
   l1)
  (d7.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
   (fun a ka _ j ih e d =>
    AA (ih (a::e) (lor d a.s1)) true (n a ka e j d))
   l1 [] 0)
  (beq ls 0)
def M2 (d:ℕ) (k:ℕ->ℕ->W J->ac) (ws:W J) (a b:J) (n o:W J) (j:d7) (tt g:ℕ):ac:=AA false (let f:=land a.lo b.lo;let i:=land a.hi b.hi;let e:=xor f i;let h:=land f e;let l:=xor e h;j3 d tt f i h e l a b fun nw=>i8 o (l6 j) fun m=>i8 n m fun r=>AB (motive:=fun _=>ac) false (fun g _=>k nw.tt g (nw::r)) (add g 1)) (n7 tt ws)
def M5 (l d:ℕ) (k:ℕ->ℕ->W J->ac) (ws:W J) (a b:J) (o p:W J) (j:d7) (tt g:ℕ):ac:=AA false (let f:=lor a.lo b.lo;let i:=lor a.hi b.hi;let e:=xor f i;let h:=land f e;let n:=xor e h;j4 d tt f i h e n a b fun nw=>i8 p (l6 j) fun m=>i8 o m fun r=>AB (motive:=fun _=>ac) false (fun g _=>k nw.tt g (nw::r)) (add g 1)) (n8 l tt ws)
def E6 (s f e:ℕ) (p:ℕ->ℕ->W J->ac) (ws:W J) (a b d:J) (j:ℕ) (o q:W J) (k:d7) (tt u n t g:ℕ):ac:=let i:=sub u d.c;AA false (let h:=land n g;let l:=xor g h;AA false (AA false (AA false (j3 e tt n t h g l a b fun nw=>i8 q (l6 k) fun m=>i8 o m fun r=>AB (motive:=fun _=>ac) false (fun i _=>p nw.tt i (nw::d::r)) (add i 1)) (n7 tt ws)) (Q4 s h g l d o q k)) (C9 s j h l d.s0 d.a0)) (beq (land i f) f)
def E7 (t s f e:ℕ) (p:ℕ->ℕ->W J->ac) (ws:W J) (a b d:J) (j:ℕ) (o q:W J) (k:d7) (tt v n u g:ℕ):ac:=let i:=sub v d.c;AA false (let h:=land n g;let l:=xor g h;AA false (AA false (AA false (j4 e tt n u h g l a b fun nw=>i8 q (l6 k) fun m=>i8 o m fun r=>AB (motive:=fun _=>ac) false (fun i _=>p nw.tt i (nw::d::r)) (add i 1)) (n8 t tt ws)) (Q4 s h g l d o q k)) (C9 s j h l d.s0 d.a0)) (beq (land i f) f)
def Az (l f e:ℕ) (k:ℕ->ℕ->W J->ac) (ws:W J) (a b:J) (q s:W J) (j:d7) (tt p i n g:ℕ):ac:=let d:=sub (sub p a.c) b.c;AA false (let h:=land i g;AA false (AA false (let o:=xor g h;j3 e tt i n h g o a b fun nw=>i8 s (l6 j) fun m=>i8 q m fun r=>AB (motive:=fun _=>ac) false (fun d _=>k nw.tt d (nw::a::b::r)) (add d 1)) (n7 tt ws)) (beq (lor l h) l)) (beq (land d f) f)
def Bc (n l f e:ℕ) (k:ℕ->ℕ->W J->ac) (ws:W J) (a b:J) (s t:W J) (j:d7) (tt q i o g:ℕ):ac:=let d:=sub (sub q a.c) b.c;AA false (let h:=land i g;AA false (AA false (let p:=xor g h;j4 e tt i o h g p a b fun nw=>i8 t (l6 j) fun m=>i8 s m fun r=>AB (motive:=fun _=>ac) false (fun d _=>k nw.tt d (nw::a::b::r)) (add d 1)) (n8 n tt ws)) (beq (lor l h) l)) (beq (land d f) f)
def G8 (m e d pz:ℕ) (i:ℕ->ℕ->W J->ac) (ws:W J) (a b:J) (k f:ℕ) (j l:W J) (h:d7) (tt:ℕ):ac:=AA false (let g:=sub pz (lor (land a.a b.nc) (land b.a a.nc));AA false (M2 d i ws a b j l h tt g) (beq (land g e) e)) (beq (lor (lor k f) (xor (land a.lo b.lo) (land a.hi b.hi))) m)
def H1 (j n e d pz:ℕ) (i:ℕ->ℕ->W J->ac) (ws:W J) (a b:J) (l f:ℕ) (k m:W J) (h:d7) (tt:ℕ):ac:=AA false (let g:=sub pz (lor (land a.b b.nc) (land b.b a.nc));AA false (M5 j d i ws a b k m h tt g) (beq (land g e) e)) (beq (lor (lor l f) (xor (lor a.lo b.lo) (lor a.hi b.hi))) n)
def R3 (l e d pz:ℕ) (j:ℕ->ℕ->W J->ac) (ws:W J) (a b g:J) (s p:ℕ) (q r:W J) (i:d7) (tt:ℕ):ac:=let k:=sub pz (lor (land a.a b.nc) (land b.a a.nc));AA false (let n:=land a.lo b.lo;let o:=land a.hi b.hi;let m:=xor n o;let f:=lor s p;let h:=lor f m;AA (AA false (E6 l e d j ws a b g f q r i tt k n o m) (beq (lor h g.s1) l)) true (AA false (M2 d j ws a b q r i tt k) (beq h l))) (beq (land k e) e)
def R4 (k m e d pz:ℕ) (j:ℕ->ℕ->W J->ac) (ws:W J) (a b g:J) (t q:ℕ) (r s:W J) (i:d7) (tt:ℕ):ac:=let l:=sub pz (lor (land a.b b.nc) (land b.b a.nc));AA false (let o:=lor a.lo b.lo;let p:=lor a.hi b.hi;let n:=xor o p;let f:=lor t q;let h:=lor f n;AA (AA false (E7 k m e d j ws a b g f r s i tt l o p n) (beq (lor h g.s1) m)) true (AA false (M5 k d j ws a b r s i tt l) (beq h m))) (beq (land l e) e)
def p7 (j e d pz:ℕ) (k:ac) (i:ℕ->ℕ->W J->ac) (ws:W J) (a:J) (ka:ac) (b:J) (kb:ac) (s r:ℕ) (p q:W J) (h:d7) (tt:ℕ):ac:=let l:=sub pz (lor (land a.a b.nc) (land b.a a.nc));AA false (let n:=land a.lo b.lo;let o:=land a.hi b.hi;let m:=xor n o;let f:=lor s r;let g:=lor f m;AA (AA (AA (AA false (Az j e d i ws a b p q h tt l n o m) k) true (AA false (AA false (E6 j e d i ws a b b f p q h tt l n o m) (beq (lor g b.s1) j)) kb)) true (AA false (AA false (E6 j e d i ws a b a f p q h tt l n o m) (beq (lor g a.s1) j)) ka)) true (AA false (M2 d i ws a b p q h tt l) (beq g j))) (beq (land l e) e)
def p8 (j k e d pz:ℕ) (l:ac) (i:ℕ->ℕ->W J->ac) (ws:W J) (a:J) (ka:ac) (b:J) (kb:ac) (t s:ℕ) (q r:W J) (h:d7) (tt:ℕ):ac:=let m:=sub pz (lor (land a.b b.nc) (land b.b a.nc));AA false (let o:=lor a.lo b.lo;let p:=lor a.hi b.hi;let n:=xor o p;let f:=lor t s;let g:=lor f n;AA (AA (AA (AA false (Bc j k e d i ws a b q r h tt m o p n) l) true (AA false (AA false (E7 j k e d i ws a b b f q r h tt m o p n) (beq (lor g b.s1) k)) kb)) true (AA false (AA false (E7 j k e d i ws a b a f q r h tt m o p n) (beq (lor g a.s1) k)) ka)) true (AA false (M5 j d i ws a b q r h tt m) (beq g k))) (beq (land m e) e)
def Bs (l e d pz:ℕ) (h:ℕ->ℕ->W J->ac) (ws:W J)
  (a:J) (ka:ac) (b:J) (kb:ac) (j f:ℕ) (i k:W J) (g:d7) (tt:ℕ):ac :=
 AA
  (AA (G8 l e d pz h ws a b j f i k g tt)
       (R3 l e d pz h ws a b b j f i k g tt) kb)
  (AA (R3 l e d pz h ws a b a j f i k g tt)
       (p7 l e d pz false h ws a true b true j f i k g tt) kb) ka
def Bx (i m e d pz:ℕ) (h:ℕ->ℕ->W J->ac) (ws:W J)
  (a:J) (ka:ac) (b:J) (kb:ac) (k f:ℕ) (j l:W J) (g:d7) (tt:ℕ):ac :=
 AA
  (AA (H1 i m e d pz h ws a b k f j l g tt)
       (R4 i m e d pz h ws a b b k f j l g tt) kb)
  (AA (R4 i m e d pz h ws a b a k f j l g tt)
       (p8 i m e d pz false h ws a true b true k f j l g tt) kb) ka
def Au (v s o k ls pz:ℕ) (r:ℕ->ℕ->W J->ac) (ws:W J) (l1:d7):ac :=
 let dA:=G8 s o k pz r ws
 let dO:=H1 v s o k pz r ws
 let m (a:J) (e:W J) (l:d7) (d:ℕ):ac :=
  d7.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
   (fun b _ f g ih i h =>
    AA (AA (ih (b::i) (lor h b.s1)) true (dO a b h f e i g (lor a.tt b.tt))) true (dA a b h f e i g (land a.tt b.tt)))
   l [] d
 let t (a:J) (e:W J) (l:d7) (d:ℕ):ac :=
  d7.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
   (fun b _ f g ih i h =>
    AA (ih (b::i) (lor h b.s1)) true (AA
      (let tt:=lor a.tt b.tt;
       AA (dO a b h f e i g tt) false (ble tt ls))
      (AA (dO a b h f e i g (lor a.tt b.tt)) true (dA a b h f e i g (land a.tt b.tt)))
      (beq b.tt ls)))
   l [] d
 let u (a:J) (e:W J) (l:d7) (d:ℕ):ac :=
  d7.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
   (fun b _ f g ih i h =>
    AA (AA (ih (b::i) (lor h b.s1)) true (dO a b h f e i g (lor a.tt b.tt))) true (AA
      (AA
       (let tt:=land a.tt b.tt;
        AA (dA a b h f e i g tt) false (ble tt ls))
       false (ble b.tt ls))
      (dA a b h f e i g (land a.tt b.tt))
      (beq b.tt ls)))
   l [] d
 let p (a:J) (e:W J) (l:d7) (d:ℕ):ac :=
  d7.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
   (fun b _ f g ih i h =>
    AA (ih (b::i) (lor h b.s1)) true (let tt:=lor a.tt b.tt;
      AA (dO a b h f e i g tt) false (ble tt ls)))
   l [] d
 let q (a:J) (e:W J) (l:d7) (d:ℕ):ac :=
  d7.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
   (fun b _ f g ih i h =>
    AA (AA (ih (b::i) (lor h b.s1)) true (dO a b h f e i g (lor a.tt b.tt))) true (AA
      (let tt:=land a.tt b.tt;
       AA (dA a b h f e i g tt) false (ble tt ls))
      false (ble b.tt ls)))
   l [] d
 AA
  (d7.rec (motive:=fun _=>ac) false
   (fun a _ _ j _ =>
    AA
     (d7.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
      (fun a _ _ j ih e d =>
       AA (ih (a::e) (lor d a.s1)) true (AA
         (AA
          (u a e j d) (t a e j d) (ble a.tt ls))
         (m a e j d)
         (beq a.tt ls)))
      l1 [] 0)
     (AA (d7.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
       (fun a2 _ _ n ih e d =>
        AA (ih (a2::e) (lor d a2.s1)) true (AA
          (q a2 e n d) (p a2 e n d) (ble a2.tt ls)))
       j [a] a.s1) true (m a [] j 0))
     (beq a.tt ls))
   l1)
  (d7.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
   (fun a _ _ j ih e d =>
    AA (ih (a::e) (lor d a.s1)) true (m a e j d))
   l1 [] 0)
  (beq ls 0)
def I3 (n m h e o ls pz:ℕ) (l:ℕ->ℕ->W J->ac) (ws:W J) (l1d:d7):ac :=
 AA
  (let ck (w:J):=beq (land (sub pz w.c) h) h
   let drA:=G8 m h e pz l ws
   let drO:=H1 n m h e pz l ws
   let doA:=Bs m h e pz l ws
   let doO:=Bx n m h e pz l ws
   v6 ws 0 0 fun _ d =>
   Bp (xor m d) ws
    (Bv pz h ws fun _ p=>y4 ls doA doO p)
    (fun v1 =>
     y4 ls
      (fun a _ b _ j f i k g tt =>
       AA (AA (drA a b j f i k g tt) (doA a (ck a) b (ck b) j f i k g tt) (beq b.tt v1))
        (doA a (ck a) b (ck b) j f i k g tt) (beq a.tt v1))
      (fun a _ b _ j f i k g tt =>
       AA (AA (drO a b j f i k g tt) (doO a (ck a) b (ck b) j f i k g tt) (beq b.tt v1))
        (doO a (ck a) b (ck b) j f i k g tt) (beq a.tt v1))
      l1d)
    (fun v1 v2 =>
     y4 ls
      (fun a _ b _ j f i k g tt =>
       AA (drA a b j f i k g tt)
        (AA (drA a b j f i k g tt) (doA a (ck a) b (ck b) j f i k g tt) (beq b.tt v2))
        (beq a.tt v1))
      (fun a _ b _ j f i k g tt =>
       AA (drO a b j f i k g tt)
        (AA (drO a b j f i k g tt) (doO a (ck a) b (ck b) j f i k g tt) (beq b.tt v2))
        (beq a.tt v1))
      l1d)
    (Au n m h e ls pz l ws l1d))
  (Bv pz h ws fun _ p =>
   y4 ls (p7 m h e pz true l ws) (p8 n m h e pz true l ws) p)
  (beq o m)
def K7 (j g e pz:ℕ) (s:ℕ->ℕ->W J->ac) (ws:W J)
  (a b:J) (u p:ℕ) (q t:W J) (k:d7) (tt:ℕ):ac :=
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
       (j3 e tt l o h f n a b fun nw =>
        i8 t (l6 k) fun m=>i8 q m fun r =>
         AB (motive:=fun _=>ac) false (fun i _=>s nw.tt i (nw::r)) (add i 1))
       (n7 tt ws))
      (Q3 j h f n q t k))
     (AA (beq (lor d n) j) true (beq (lor d h) j)))
    (beq (land i g) g))
  (beq (lor d f) j)
def K9 (u j g e pz:ℕ) (s:ℕ->ℕ->W J->ac) (ws:W J)
  (a b:J) (v p:ℕ) (q t:W J) (k:d7) (tt:ℕ):ac :=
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
       (j4 e tt l o h f n a b fun nw =>
        i8 t (l6 k) fun m=>i8 q m fun r =>
         AB (motive:=fun _=>ac) false (fun i _=>s nw.tt i (nw::r)) (add i 1))
       (n8 u tt ws))
      (Q3 j h f n q t k))
     (AA (beq (lor d n) j) true (beq (lor d h) j)))
    (beq (land i g) g))
  (beq (lor d f) j)
def Bn (zc s d g ls pz:ℕ) (v:ℕ->ℕ->W J->ac) (ws:W J) (l2:e6):ac :=
 let bOneG (z0:ac) (a b:J) (t l u n:ℕ) (o p:W J) (f:e6) (tt e x z1:ℕ):ac :=
  let i:=xor x z1
  let j:=land x i
  let w:=lor (lor u n) j
  let z2 (q:ℕ) (k:J->W J->ac):ac :=
   AA false
    (AA
     (j3 g tt x z1 j i q a b fun nw=>i8 p (m3 f) fun m=>i8 o m fun r=>k nw r)
     (j4 g tt x z1 j i q a b fun nw=>i8 p (m3 f) fun m=>i8 o m fun r=>k nw r)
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
       (Ar s j i q o p f))
      (AA (beq (lor h q) s) true (beq (lor h j) s)))
     (beq (lor h i) s))
 let za (a b:J) (t l u n:ℕ) (o p:W J) (f:e6) (tt:ℕ):ac :=
  let e:=sub pz (lor (land a.a b.nc) (land b.a a.nc))
  AA false (bOneG false a b t l u n o p f tt e (land a.lo b.lo) (land a.hi b.hi)) (beq (land e d) d)
 let zb (a b:J) (t l u n:ℕ) (o p:W J) (f:e6) (tt:ℕ):ac :=
  let e:=sub pz (lor (land a.b b.nc) (land b.b a.nc))
  AA false (bOneG true a b t l u n o p f tt e (lor a.lo b.lo) (lor a.hi b.hi)) (beq (land e d) d)
 C4 ls za zb l2
def N1 (i h e d g ls pz:ℕ) (f:ℕ->ℕ->W J->ac) (ws:W J) (j:d7):ac :=
 AA
  (y4 ls (fun a _ b _=>K7 h e d pz f ws a b)
          (fun a _ b _=>K9 i h e d pz f ws a b) j)
  (By ws fun _ l2=>Bn i h e d ls pz f ws l2)
  (beq g h)
def N2 (zb v d g ls pz:ℕ) (z:ac) (j:ℕ->ℕ->W J->ac) (ws:W J) (l2:e6):ac :=
 let bOneG (w:ac) (a b:J) (t i:ℕ) (o p:W J) (f:e6) (tt e h l:ℕ):ac :=
  let q:=xor h l;
  let n:=lor (lor t i) q;
   let u (k:J->W J->ac):ac :=
    AA false
     (let x:=land h q;
      let z0:=xor q x;
       AA
        (j3 g tt h l x q z0 a b fun nw =>
         i8 p (m3 f) fun m=>i8 o m fun r=>k nw r)
        (j4 g tt h l x q z0 a b fun nw =>
         i8 p (m3 f) fun m=>i8 o m fun r=>k nw r)
        w)
     (AA (n7 tt ws) (n8 zb tt ws) w)
   AA (AA (AA (let s:=sub (sub e a.c) b.c;
     AA false
      (u fun nw r =>
       AA
        (j tt s (nw::a::b::r))
        (AA false (j tt s (nw::a::b::r)) (m0 v (nw::a::b::r)))
        z)
      (beq (land s d) d)) true (AA false
     (let z1:=sub e b.c;
      AA false (u fun nw r=>j tt z1 (nw::b::r)) (beq (land z1 d) d))
     (beq (lor n b.s1) v))) true (AA false
     (let z2:=sub e a.c;
      AA false (u fun nw r=>j tt z2 (nw::a::r)) (beq (land z2 d) d))
     (beq (lor n a.s1) v))) true (AA false (u fun nw r=>j tt e (nw::r)) (beq n v))
 let y (a b:J) (t i _ _:ℕ) (o p:W J) (f:e6) (tt:ℕ):ac :=
  let e:=sub pz (lor (land a.a b.nc) (land b.a a.nc));
   AA false
    (let h:=land a.lo b.lo;let l:=land a.hi b.hi;
     bOneG false a b t i o p f tt e h l)
    (beq (land e d) d)
 let za (a b:J) (t i _ _:ℕ) (o p:W J) (f:e6) (tt:ℕ):ac :=
  let e:=sub pz (lor (land a.b b.nc) (land b.b a.nc));
   AA false
    (let h:=lor a.lo b.lo;let l:=lor a.hi b.hi;
     bOneG true a b t i o p f tt e h l)
    (beq (land e d) d)
 C4 ls y za l2
def T0 (j i k g e nk:ℕ) (f:ℕ->ℕ->W J->ac) (ls pz:ℕ) (ws:W J):ac:=let sz:=h9 ws;let d:=succ nk;AA (AA false (T9 ws fun h l0=>AA false (AA (S6 j k g e d sz ls pz f ws l0 [] 0) (L7 j k g e ls pz f ws l0 [] 0) (beq sz (succ d))) (beq h k)) (ble sz (succ d))) true (w9 i ws)
def T7 (h l j g f nk:ℕ) (i k:ℕ->ℕ->W J->ac) (ls pz:ℕ) (ws:W J):ac:=let sz:=h9 ws;let e:=succ nk;AA (AA false (AA (AA (AA (By ws fun d l2=>AA (E8 h j g d ls pz true i ws ws []) true (N2 h j g f ls pz (beq (succ (succ sz)) e) k ws l2)) (Bf ws fun d l1d=>AA (E8 h j g d ls pz true i ws ws []) true (I3 h j g f d ls pz k ws l1d)) (beq (succ sz) e)) (Bf ws fun d m=>AA (E8 h j g d ls pz false i ws ws []) true (N1 h j g f d ls pz k ws m)) (beq sz e)) (T9 ws fun d l0=>AA false (L7 h j g f ls pz i ws l0 [] 0) (beq d j)) (beq sz (succ e))) (ble sz (succ e))) true (w9 l ws)
def y3 (h d f i g:ℕ):ℕ->(ℕ->ℕ->W J->ac)×(ℕ->ℕ->W J->ac):=let e:=shiftRight g 5;AB (motive:=fun _=>(ℕ->ℕ->W J->ac)×(ℕ->ℕ->W J->ac)) (fun _ _ ws=>w9 d ws,fun _ _ ws=>w9 d ws) (fun k ih=>AB (motive:=fun _=>(ℕ->ℕ->W J->ac)×(ℕ->ℕ->W J->ac)) (fun _ _ ws=>x0 false d f ws,fun _ _ ws=>x0 true d f ws) (fun k1 _=>AB (motive:=fun _=>(ℕ->ℕ->W J->ac)×(ℕ->ℕ->W J->ac)) (fun _ _ ws=>A7 false h d f ws,fun _ _ ws=>A7 true h d f ws) (fun k2 _=>Prod.rec (motive:=fun _=>(ℕ->ℕ->W J->ac)×(ℕ->ℕ->W J->ac)) (fun ih0 ih1=>(T0 h d i g e (succ (succ k2)) ih0,T7 h d i g e (succ (succ k2)) ih0 ih1)) ih) k1) k)
def k8 (g d e h f:ℕ) (k:ℕ) (nb:ac) (ls pz:ℕ) (ws:W J):ac:=if nb then (y3 g d e h f k).2 ls pz ws else (y3 g d e h f k).1 ls pz ws
lemma R1 (f e g h d k:ℕ) :
  y3 f e g h d (k+3) =
   (T0 f e h d (shiftRight d 5) (k+2)
    (y3 f e g h d (k+2)).1,
    T7 f e h d (shiftRight d 5) (k+2)
    (y3 f e g h d (k+2)).1
    (y3 f e g h d (k+2)).2):=by
 rfl
def C7 (d:ℕ) (chkT chkS:ac) (ls pz:ℕ) (c:W J):W i9:=if chkT then (if beq (d4 false c) d then [⟨ls,pz,c⟩] else []) else if chkS then (if m0 d c then [⟨ls,pz,c⟩] else []) else [⟨ls,pz,c⟩]
def k7 (v g f:ℕ) (d:ac) (e sz ls pz:ℕ) (ws:W J)
  (a b:J) (sa sb pmCut:ℕ) (r u:W J) (h:ac):W i9 :=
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
 let other:=lor pmCut (d4 d u)
 let i:=lor other (if d then m else j)
 (if ble (sub sz 1) e&&beq i g &&
   (!(d&&beq sz e)||(beq (lor other j) g||beq (lor other n) g))
  then C7 g false (d&&beq sz e) tt l (nw::r) else []) ++
 (let t:=sub l a.c
  if ble sz e&&beq (land t f) f &&
   ((d&&beq sz e)||beq (lor i sa) g) &&
   (!(d&&beq (succ sz) e)||C9 g other j n a.s0 a.a0)
  then C7 g (d&&beq sz e) (d&&beq (succ sz) e) tt t (nw::a::r) else []) ++
 (let s:=sub l b.c
  if ble sz e&&beq (land s f) f &&
   ((d&&beq sz e)||beq (lor i sb) g) &&
   (!(d&&beq (succ sz) e)||C9 g other j n b.s0 b.a0)
  then C7 g (d&&beq sz e) (d&&beq (succ sz) e) tt s (nw::b::r) else []) ++
 (let o:=sub (sub l a.c) b.c
  if ble (succ sz) e&&beq (land o f) f
  then C7 g (d&&beq (succ sz) e) (d&&beq (succ (succ sz)) e) tt o (nw::a::b::r) else [])
def k9 (h i f:ℕ) (d:ac) (e sz ls pz:ℕ) (ws:W J) (a:J) (sa:ℕ) (j:W J) :
  W J->W J->ℕ->W i9
 | [],_,_=>[]
 | b::g,k,pmCut =>
  let sb:=e7 d b
  let r:=e5 j k g
  k7 h i f d e sz ls pz ws a b sa sb pmCut r g false ++
  k7 h i f d e sz ls pz ws a b sa sb pmCut r g true ++
  k9 h i f d e sz ls pz ws a sa j g (b::k) (lor pmCut sb)
def i7 (g i f:ℕ) (d:ac) (e sz ls pz:ℕ) (ws:W J):W J->W J->ℕ->W i9
 | [],_,_=>[]
 | a::rest,h,preCut =>
  let sa:=e7 d a
  k9 g i f d e sz ls pz ws a sa h rest [] preCut ++
  i7 g i f d e sz ls pz ws rest (a::h) (lor preCut sa)
def H6 (h g d:ℕ) (e sz ls pz:ℕ) (ws:W J) (a:J) (f:ℕ) (r k:W J):W i9 :=
 let tt:=xor h a.tt
 if !C8 ls a.tt tt then [] else
 let i:=sub pz a.c
 if !beq (land i d) d then [] else
 if !v7 h tt ws then [] else
 let l:=xor g a.lo
 let m:=xor g a.hi
 let nw:J:=⟨tt,l,m,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩
 let baseZ0:=lor (lor f (d4 false k)) a.a0
 (if ble sz e&&beq baseZ0 g then [⟨tt,i,nw::r⟩] else []) ++
 (let j:=sub i a.c
  if ble (succ sz) e&&beq (land j d) d&&beq (lor baseZ0 a.s0) g
  then [⟨tt,j,nw::a::r⟩] else [])
def x3 (g i f:ℕ) (e sz ls pz:ℕ) (ws:W J):W J->W J->ℕ->W i9
 | [],_,_=>[]
 | a::post,h,d =>
  H6 g i f e sz ls pz ws a d (h.reverse++post) post ++
  x3 g i f e sz ls pz ws post (a::h) (lor d a.s0)
def o4 (f g e nk:ℕ) (p:ac×i9):W (ac×i9) :=
 let sz:=h9 p.2.ws
 let d:=succ nk
 if !p.1||beq sz (succ d) then
  if beq (d4 false p.2.ws) g then
   (i7 f g e false d sz p.2.ls p.2.pz p.2.ws p.2.ws [] 0).map (fun s=>(false,s))
  else []
 else
  (i7 f g e true d sz p.2.ls p.2.pz p.2.ws p.2.ws [] 0).map (fun s=>(true,s)) ++
  (x3 f g e d sz p.2.ls p.2.pz p.2.ws p.2.ws [] 0).map (fun s=>(false,s))
lemma m7 {α:Type} (c:ac) (l:W α) (f:α->ac) :
  (if c=true then l else []).any f=(c&&l.any f):=by
 cases c<;>simp
lemma m8 (d:ℕ) (chkT chkS:ac) (ls pz:ℕ) (c:W J) (f:i9->ac) :
  (C7 d chkT chkS ls pz c).any f =
   if chkT then (beq (d4 false c) d&&f ⟨ls,pz,c⟩)
   else if chkS then (m0 d c&&f ⟨ls,pz,c⟩)
   else f ⟨ls,pz,c⟩:=by
 unfold C7;cases chkT<;>cases chkS<;>cases beq (d4 false c) d<;>cases m0 d c<;>simp
lemma Q5 (nw a b:J) (e f d:W J) :
  d4 false (nw::a::b::e5 e f d) =
   lor (c4 (e.reverse++a::(f.reverse++b::d))) nw.s0:=by
 simp only[e5,m9,o7,B8,Av,e7,j0];apply aw;intro r;simp only[au]
 cases nw.s0.testBit r<;>cases a.s0.testBit r<;>cases b.s0.testBit r <;>
 cases (d4 false e).testBit r<;>cases (d4 false f).testBit r<;>cases (d4 false d).testBit r<;>rfl
lemma B6 (nw a:J) (e f d:W J) :
  d4 false (nw::a::e5 e f d) =
   lor (lor (lor (lor (c4 e) (c4 f)) (c4 d)) nw.s0) a.s0:=by
 simp only[e5,m9,o7,B8,Av,e7,j0];apply aw;intro r;simp only[au]
 cases nw.s0.testBit r<;>cases a.s0.testBit r <;>
 cases (d4 false e).testBit r<;>cases (d4 false f).testBit r<;>cases (d4 false d).testBit r<;>rfl
lemma dV (o l e d ls pz:ℕ) (j:ℕ->ℕ->W J->ac)
  (ws:W J) (a b:J) (k:ℕ) (m n f:W J) :
  (AA false
   (L2 l e (shiftRight e 5) pz j ws a b k (c4 f) m n (t5 f) (land a.tt b.tt))
   (i5 ls a.tt b.tt (land a.tt b.tt))) =
  (k7 o l e false d (succ d) ls pz ws a b a.s0 b.s0 k (e5 m n f) f false).any
   (fun s=>j s.ls s.pz s.ws):=by
 unfold L2 j3 k7 e5;simp only[g5,l4,An,m9,al,ae,↓reduceIte];have hble0:ble (sub (succ d) 1) d=true:=ble_eq.mpr (by change d.succ - 1<=d;omega)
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
   cases beq (lor (lor k (d4 false f)) (land (land a.lo b.lo) (xor (land a.lo b.lo) (land a.hi b.hi)))) l
   . cases beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) e) e <;>
     cases n7 (land a.tt b.tt) ws<;>simp[i,g]
   . simp only[↓reduceIte]
     cases beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) e) e
     . simp
     . simp only[↓reduceIte,ai,ae]
       cases n7 (land a.tt b.tt) ws<;>simp[i,g,m8]
lemma eC (g m e d ls pz:ℕ) (k:ℕ->ℕ->W J->ac)
  (ws:W J) (a b:J) (l:ℕ) (n o f:W J) :
  (AA false
   (L6 g m e (shiftRight e 5) pz k ws a b l (c4 f) n o (t5 f) (lor a.tt b.tt))
   (i5 ls a.tt b.tt (lor a.tt b.tt))) =
  (k7 g m e false d (succ d) ls pz ws a b a.s0 b.s0 l (e5 n o f) f true).any
   (fun s=>k s.ls s.pz s.ws):=by
 unfold L6 j4 k7 e5;simp only[g5,l4,An,m9,al,ae,↓reduceIte];have hble0:ble (sub (succ d) 1) d=true:=ble_eq.mpr (by change d.succ - 1<=d;omega)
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
   cases beq (lor (lor l (d4 false f)) (land (lor a.lo b.lo) (xor (lor a.lo b.lo) (lor a.hi b.hi)))) m
   . cases beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) e) e <;>
     cases n8 g (lor a.tt b.tt) ws<;>simp[j,i]
   . simp only[↓reduceIte]
     cases beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) e) e
     . simp
     . simp only[↓reduceIte,ai,ae]
       cases n8 g (lor a.tt b.tt) ws<;>simp[j,i,m8]
lemma R5 (i l d e ls pz:ℕ) (f:ℕ->ℕ->W J->ac) (ws:W J) :
  ∀ m g n,
   L7 i l d (shiftRight d 5) ls pz f ws (t5 m) g n =
    (i7 i l d false e (succ e) ls pz ws m g n).any (fun s=>f s.ls s.pz s.ws):=by
 have o:∀ a g m k j,
   o5.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
    (fun b p h ih2 k j =>
     AA (AA (ih2 (b::k) (lor j b.s0)) true (i3 (lor a.tt b.tt) fun tt=>AA false (L6 i l d (shiftRight d 5) pz f ws a b j p g k h tt) (i5 ls a.tt b.tt tt))) true (i3 (land a.tt b.tt) fun tt=>AA false (L2 l d (shiftRight d 5) pz f ws a b j p g k h tt) (i5 ls a.tt b.tt tt)))
    (t5 m) k j =
   (k9 i l d false e (succ e) ls pz ws a a.s0 g m k j).any (fun s=>f s.ls s.pz s.ws):=by
  intro a g m;induction m with
  | nil=>intro _ _;rfl
  | cons b h ih =>
   intro k j;change AA (motive:=fun _=>ac) (AA (motive:=fun _=>ac) _ true (i3 (lor a.tt b.tt) fun tt=>AA false (L6 i l d (shiftRight d 5) pz f ws a b j (c4 h) g k (t5 h) tt) (i5 ls a.tt b.tt tt))) true (i3 (land a.tt b.tt) fun tt=>AA false (L2 l d (shiftRight d 5) pz f ws a b j (c4 h) g k (t5 h) tt) (i5 ls a.tt b.tt tt))=_;rw[e9,e9,ih];simp only[k9,e7,aq];rw[CN];congr 1
   . rw[f4];simpa only[e5,bd] using dV i l d e ls pz f ws a b j g k h
   . congr 1;rw[f4];simpa only[e5,bd] using eC i l d e ls pz f ws a b j g k h
 intro m;induction m with
 | nil=>intro _ _;rfl
 | cons a q ih =>
  intro g n
  conv_lhs=>unfold L7
  change AA (motive:=fun _=>ac) (L7 i l d (shiftRight d 5) ls pz f ws (t5 q) (a::g) (lor n a.s0)) true _=_;rw[e9,ih];simp only[i7,e7,aq];congr 1;exact o a g q [] n
lemma Gz (h o d e sz ls pz:ℕ) (l:ℕ->ℕ->W J->ac) (ws:W J)
  (y:sz<=e) :
  ∀ r i n,
   S6 h o d (shiftRight d 5) e sz ls pz l ws (t5 r) i n =
    (i7 h o d false e sz ls pz ws r i n).any (fun s=>l s.ls s.pz s.ws):=by
 have x:ble (sub sz 1) e=true:=ble_eq.mpr (by change sz - 1<=e;omega);have w:ble sz e=true:=ble_eq.mpr y
 have v:∀ (g:ac) (a b:J) (j:ℕ) (i k f:W J),
   (AA false
    (i3 (sub pz (if g then lor (land a.b b.nc) (land b.b a.nc) else lor (land a.a b.nc) (land b.a a.nc))) fun m =>
     AA false
      (i3 (if g then lor a.lo b.lo else land a.lo b.lo) fun p =>
       i3 (if g then lor a.hi b.hi else land a.hi b.hi) fun q =>
        H7 h o d (shiftRight d 5) e sz pz l ws g a b j (c4 f) i k (t5 f)
         (if g then lor a.tt b.tt else land a.tt b.tt) m p q)
      (beq (land m d) d))
    (i5 ls a.tt b.tt (if g then lor a.tt b.tt else land a.tt b.tt))) =
   (k7 h o d false e sz ls pz ws a b a.s0 b.s0 j (e5 i k f) f g).any (fun s=>l s.ls s.pz s.ws):=by
  intro g a b j i k f;unfold H7 j3 j4 k7 e5
  simp only[f4,g5,C6,l4,An,m9,x,w,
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
        . simp only[↓reduceIte,ai,ae,aq,m7,m8,CN];have hd:∀ (b1 c:ac),(if b1=true then c else false)=(b1&&c):=by intro b1 c;cases b1<;>simp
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
        . simp only[↓reduceIte,ai,ae,aq,m7,m8,CN];have hd:∀ (b1 c:ac),(if b1=true then c else false)=(b1&&c):=by intro b1 c;cases b1<;>simp
          simp only[hd,BA];congr 1;congr 1
          . rw[AY]
          . congr 1
            . rw[AY]
 intro r;induction r with
 | nil=>intro _ _;rfl
 | cons a u ih =>
  intro i n
  conv_lhs=>unfold S6
  change AA (motive:=fun _=>ac) (S6 h o d (shiftRight d 5) e sz ls pz l ws (t5 u) (a::i) (lor n a.s0)) true _=_;rw[e9,ih];simp only[i7,e7,aq];congr 1;clear ih
  have z:∀ rem2 k j,
    o5.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
     (fun b t f ih2 k j =>
      AA (AA (ih2 (b::k) (lor j b.s0)) true (i3 (lor a.tt b.tt) fun tt =>
        AA false
         (i3 (sub pz (lor (land a.b b.nc) (land b.b a.nc))) fun m =>
          AA false
           (i3 (lor a.lo b.lo) fun p=>i3 (lor a.hi b.hi) fun q =>
            H7 h o d (shiftRight d 5) e sz pz l ws true a b j t i k f tt m p q)
           (beq (land m d) d))
         (i5 ls a.tt b.tt tt))) true (i3 (land a.tt b.tt) fun tt =>
        AA false
         (i3 (sub pz (lor (land a.a b.nc) (land b.a a.nc))) fun m =>
          AA false
           (i3 (land a.lo b.lo) fun p=>i3 (land a.hi b.hi) fun q =>
            H7 h o d (shiftRight d 5) e sz pz l ws false a b j t i k f tt m p q)
           (beq (land m d) d))
         (i5 ls a.tt b.tt tt)))
     (t5 rem2) k j =
    (k9 h o d false e sz ls pz ws a a.s0 i rem2 k j).any (fun s=>l s.ls s.pz s.ws):=by
   intro rem2;induction rem2 with
   | nil=>intro _ _;rfl
   | cons b f ih2 =>
    intro k j;change AA (motive:=fun _=>ac) (AA (motive:=fun _=>ac) _ true (i3 (lor a.tt b.tt) _)) true (i3 (land a.tt b.tt) _)=_;rw[e9,e9,ih2];simp only[k9,e7,aq,bd];congr 1
    . rw[f4];have hF:=v false a b j i k f;simp only[ae,↓reduceIte,e5] at hF;exact hF
    . congr 1;rw[f4];have hT:=v true a b j i k f;simp only[↓reduceIte,e5] at hT;exact hT
  exact z u [] n
lemma Ax (i l e j f sz ls pz:ℕ) (d:ac)
  (k:ℕ->ℕ->W J->ac) (ws:W J)
  (t:sz<=f) (u:d=ble (succ sz) f) :
  ∀ o g,
   E8 i l e j ls pz d k ws o g=true ->
    (x3 i l e f sz ls pz ws o g (c4 g)).any (fun s=>k s.ls s.pz s.ws)=true:=by
 have p:ble sz f=true:=ble_eq.mpr t;intro o;induction o with
 | nil=>intro _ h;cases h
 | cons a m ih =>
  intro g h;change AA (motive:=fun _=>ac) (E8 i l e j ls pz d k ws m (a::g)) true _=true at h;rw[e9,af] at h;simp only[x3,aq,af];rcases h with h1 | h2
  . left;unfold H6;simp only[Bq,g5,l4,m9] at h1
    by_cases hw:beq (lor j a.s1) l=true
    . simp only[hw,↓reduceIte] at h1
      by_cases hp:C8 ls a.tt (xor i a.tt)=true
      . simp only[hp,↓reduceIte] at h1
        by_cases hg:beq (land (sub pz a.c) e) e=true
        . simp only[hg,↓reduceIte] at h1
          by_cases hf:v7 i (xor i a.tt) ws=true
          . simp only[hf,↓reduceIte,C6,af] at h1
            simp only[hp,hg,hf,ai,ae,↓reduceIte,aq,
             m7,List.any_cons,bc,bq,p,ak,
             <- u,m9,af]
            rcases h1 with hd | hk
            . left
              by_cases hb:beq (lor (lor (d4 false g) (d4 false m)) a.a0) l=true
              . simp only[hb,↓reduceIte] at hd;exact ag.mpr ⟨hb,hd⟩
              . simp only[hb] at hd;cases hd
            . right
              by_cases ha:d=true
              . simp only[ha,↓reduceIte] at hk
                by_cases n:beq (land (sub (sub pz a.c) a.c) e) e=true
                . simp only[n,↓reduceIte] at hk
                  by_cases q:beq (lor (lor (lor (d4 false g) (d4 false m)) a.a0) a.s0) l=true
                  . simp only[q,↓reduceIte] at hk;exact ag.mpr ⟨ag.mpr ⟨ag.mpr ⟨ha,n⟩,q⟩,hk⟩
                  . simp only[q] at hk;cases hk
                . simp only[n] at hk;cases hk
              . simp only[ha] at hk;cases hk
          . simp only[hf] at h1;cases h1
        . simp only[hg] at h1;cases h1
      . simp only[hp] at h1;cases h1
    . simp only[hw] at h1;cases h1
  . right
    have r:c4 (a::g)=lor (c4 g) a.s0:=by
     change a.s0|||c4 g=c4 g|||a.s0;exact bl _ _
    rw[<- r];exact ih (a::g) h2
abbrev K1 (doAnd doOr:J->J->ℕ->ℕ->ℕ->ℕ->W J->W J->e6->ℕ->ac) (a:J) (pre:W J) (l:e6) (mid:W J) (pm1 pm0:ℕ):ac :=
 e6.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>false)
  (fun b suf1 suf0 post ih mid pm1 pm0 =>
   AA (AA (ih (b::mid) (lor pm1 b.s1) (lor pm0 b.s0)) true (i3 (lor a.tt b.tt) fun tt=>doOr a b pm1 suf1 pm0 suf0 pre mid post tt)) true (i3 (land a.tt b.tt) fun tt=>doAnd a b pm1 suf1 pm0 suf0 pre mid post tt)) l mid pm1 pm0
abbrev P1 (ls:ℕ) (doAnd doOr:J->J->ℕ->ℕ->ℕ->ℕ->W J->W J->e6->ℕ->ac) (a:J) (pre:W J) (l:e6) (mid:W J) (pm1 pm0:ℕ):ac :=
 e6.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>false)
  (fun b suf1 suf0 post ih mid pm1 pm0 =>
   AA (ih (b::mid) (lor pm1 b.s1) (lor pm0 b.s0)) true (AA
    (i3 (lor a.tt b.tt) fun tt=>AA (doOr a b pm1 suf1 pm0 suf0 pre mid post tt) false (ble tt ls))
    (AA (i3 (lor a.tt b.tt) fun tt=>doOr a b pm1 suf1 pm0 suf0 pre mid post tt) true (i3 (land a.tt b.tt) fun tt=>doAnd a b pm1 suf1 pm0 suf0 pre mid post tt))
    (beq b.tt ls))) l mid pm1 pm0
abbrev P0 (ls:ℕ) (doAnd doOr:J->J->ℕ->ℕ->ℕ->ℕ->W J->W J->e6->ℕ->ac) (a:J) (pre:W J) (l:e6) (mid:W J) (pm1 pm0:ℕ):ac :=
 e6.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>false)
  (fun b suf1 suf0 post ih mid pm1 pm0 =>
   AA (AA (ih (b::mid) (lor pm1 b.s1) (lor pm0 b.s0)) true (i3 (lor a.tt b.tt) fun tt=>doOr a b pm1 suf1 pm0 suf0 pre mid post tt)) true (AA
    (AA (i3 (land a.tt b.tt) fun tt=>AA (doAnd a b pm1 suf1 pm0 suf0 pre mid post tt) false (ble tt ls)) false (ble b.tt ls))
    (i3 (land a.tt b.tt) fun tt=>doAnd a b pm1 suf1 pm0 suf0 pre mid post tt) (beq b.tt ls))) l mid pm1 pm0
abbrev N4 (ls:ℕ) (doOr:J->J->ℕ->ℕ->ℕ->ℕ->W J->W J->e6->ℕ->ac) (a:J) (pre:W J) (l:e6) (mid:W J) (pm1 pm0:ℕ):ac :=
 e6.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>false)
  (fun b suf1 suf0 post ih mid pm1 pm0 =>
   AA (ih (b::mid) (lor pm1 b.s1) (lor pm0 b.s0)) true (i3 (lor a.tt b.tt) fun tt=>AA (doOr a b pm1 suf1 pm0 suf0 pre mid post tt) false (ble tt ls))) l mid pm1 pm0
abbrev N3 (ls:ℕ) (doAnd doOr:J->J->ℕ->ℕ->ℕ->ℕ->W J->W J->e6->ℕ->ac) (a:J) (pre:W J) (l:e6) (mid:W J) (pm1 pm0:ℕ):ac :=
 e6.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>false)
  (fun b suf1 suf0 post ih mid pm1 pm0 =>
   AA (AA (ih (b::mid) (lor pm1 b.s1) (lor pm0 b.s0)) true (i3 (lor a.tt b.tt) fun tt=>doOr a b pm1 suf1 pm0 suf0 pre mid post tt)) true (AA (i3 (land a.tt b.tt) fun tt=>AA (doAnd a b pm1 suf1 pm0 suf0 pre mid post tt) false (ble tt ls)) false (ble b.tt ls))) l mid pm1 pm0
abbrev U1 (doAnd doOr:J->J->ℕ->ℕ->ℕ->ℕ->W J->W J->e6->ℕ->ac) (l:e6) (pre:W J) (pre1 pre0:ℕ):ac :=
 e6.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>false)
  (fun a _ _ rest ih pre pre1 pre0=>AA (ih (a::pre) (lor pre1 a.s1) (lor pre0 a.s0)) true (K1 doAnd doOr a pre rest [] pre1 pre0)) l pre pre1 pre0
abbrev U2 (ls:ℕ) (doAnd doOr:J->J->ℕ->ℕ->ℕ->ℕ->W J->W J->e6->ℕ->ac) (l:e6) (pre:W J) (pre1 pre0:ℕ):ac :=
 e6.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>false)
  (fun a _ _ rest ih pre pre1 pre0 =>
   AA (ih (a::pre) (lor pre1 a.s1) (lor pre0 a.s0)) true (AA
    (AA (P0 ls doAnd doOr a pre rest [] pre1 pre0) (P1 ls doAnd doOr a pre rest [] pre1 pre0) (ble a.tt ls))
    (K1 doAnd doOr a pre rest [] pre1 pre0) (beq a.tt ls))) l pre pre1 pre0
abbrev U3 (ls:ℕ) (doAnd doOr:J->J->ℕ->ℕ->ℕ->ℕ->W J->W J->e6->ℕ->ac) (l:e6) (pre:W J) (pre1 pre0:ℕ):ac :=
 e6.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>false)
  (fun a2 _ _ rest2 ih pre pre1 pre0 =>
   AA (ih (a2::pre) (lor pre1 a2.s1) (lor pre0 a2.s0)) true (AA (N3 ls doAnd doOr a2 pre rest2 [] pre1 pre0) (N4 ls doOr a2 pre rest2 [] pre1 pre0) (ble a2.tt ls))) l pre pre1 pre0
lemma R9 (v z o k sz ls pz:ℕ) (r:ℕ->ℕ->W J->ac) (ws:W J)
  (p u:J->J->ℕ->ℕ->ℕ->ℕ->W J->W J->e6->ℕ->ac)
  (z1:∀ a b d e f,
   ws=d.reverse++a::(e.reverse++b::f) ->
   i5 ls a.tt b.tt (land a.tt b.tt)=true ->
   p a b (lor (c5 d) (c5 e)) (c5 f) (lor (c4 d) (c4 e)) (c4 f) d e (f5 f) (land a.tt b.tt)=true ->
   (k7 v z o true k sz ls pz ws a b a.s1 b.s1 (lor (c5 d) (c5 e)) (e5 d e f) f false).any (fun s=>r s.ls s.pz s.ws)=true)
  (zf:∀ a b d e f,
   ws=d.reverse++a::(e.reverse++b::f) ->
   i5 ls a.tt b.tt (lor a.tt b.tt)=true ->
   u a b (lor (c5 d) (c5 e)) (c5 f) (lor (c4 d) (c4 e)) (c4 f) d e (f5 f) (lor a.tt b.tt)=true ->
   (k7 v z o true k sz ls pz ws a b a.s1 b.s1 (lor (c5 d) (c5 e)) (e5 d e f) f true).any (fun s=>r s.ls s.pz s.ws)=true) :
  C4 ls p u (f5 ws)=true ->
   (i7 v z o true k sz ls pz ws ws [] 0).any (fun s=>r s.ls s.pz s.ws)=true:=by
 have m:∀ (x:J) (xs:W J),lor (c5 xs) x.s1=c5 (x::xs):=fun x xs=>by
  change c5 xs|||x.s1=x.s1|||c5 xs;exact bl _ _
 have t:∀ (x:J) (xs:W J),lor (c4 xs) x.s0=c4 (x::xs):=fun x xs=>by
  change c4 xs|||x.s0=x.s0|||c4 xs;exact bl _ _
 have j:∀ (d e:W J) (b:J),lor (lor (c5 d) (c5 e)) b.s1=lor (c5 d) (c5 (b::e)):=fun d e b=>by
  change (c5 d|||c5 e)|||b.s1=c5 d|||(b.s1|||c5 e);rw[bk,bl (c5 e) b.s1]
 have q:∀ (d e:W J) (b:J),lor (lor (c4 d) (c4 e)) b.s0=lor (c4 d) (c4 (b::e)):=fun d e b=>by
  change (c4 d|||c4 e)|||b.s0=c4 d|||(b.s0|||c4 e);rw[bk,bl (c4 e) b.s0]
 have i:∀ x y:ℕ,ble x y=false->y < x:=by
  intro x y h;by_contra zr;have:=ble_eq.mpr (cy zr);rw[this] at h;cases h
 unfold C4;dsimp only
 have zd:∀ a d g e,
   ws=d.reverse++a::(e.reverse++g) ->
   (ls=0\/a.tt=ls) ->
   K1 p u a d (f5 g) e (lor (c5 d) (c5 e)) (lor (c4 d) (c4 e))=true ->
   (k9 v z o true k sz ls pz ws a a.s1 d g e (lor (c5 d) (c5 e))).any (fun s=>r s.ls s.pz s.ws)=true:=by
  intro a d g;induction g with
  | nil=>intro _ _ _ h;cases h
  | cons b f ih =>
   intro e l zl h;change AA (motive:=fun _=>ac) (AA (motive:=fun _=>ac) _ true (i3 (lor a.tt b.tt) fun tt=>u a b (lor (c5 d) (c5 e)) (c5 f) (lor (c4 d) (c4 e)) (c4 f) d e (f5 f) tt)) true (i3 (land a.tt b.tt) fun tt=>p a b (lor (c5 d) (c5 e)) (c5 f) (lor (c4 d) (c4 e)) (c4 f) d e (f5 f) tt)=true at h;rw[e9,e9,f4,f4,af,af] at h;simp only[k9,e7,aq,af];rcases h with h1 | h2 | h3
   . left;left;exact z1 a b d e f l (p5 _ _ _ _ |>.mpr (by tauto)) h1
   . left;right;exact zf a b d e f l (p5 _ _ _ _ |>.mpr (by tauto)) h2
   . right;rw[j,q] at h3;rw[j];exact ih (b::e) (by simpa[be,bd] using l) zl h3
 have zs:∀ a d g e,
   ws=d.reverse++a::(e.reverse++g) ->
   P1 ls p u a d (f5 g) e (lor (c5 d) (c5 e)) (lor (c4 d) (c4 e))=true ->
   (k9 v z o true k sz ls pz ws a a.s1 d g e (lor (c5 d) (c5 e))).any (fun s=>r s.ls s.pz s.ws)=true:=by
  intro a d g;induction g with
  | nil=>intro _ _ h;cases h
  | cons b f ih =>
   intro e l h;change AA (motive:=fun _=>ac) _ true _=true at h;rw[e9,af] at h;simp only[k9,e7,aq,af];rcases h with h1 | h2
   . simp only[f4,g5,C6] at h1
     by_cases za:beq b.tt ls=true
     . simp only[za,↓reduceIte,af] at h1;have zp:b.tt=ls:=beq_eq.mp za;rcases h1 with ha1 | ho1
       . left;left;exact z1 a b d e f l (p5 _ _ _ _ |>.mpr (inr (inr (inl zp)))) ha1
       . left;right;exact zf a b d e f l (p5 _ _ _ _ |>.mpr (inr (inr (inl zp)))) ho1
     . simp only[za,ae,↓reduceIte] at h1
       cases n:ble (lor a.tt b.tt) ls
       . simp only[n,ae,↓reduceIte] at h1;left;right;exact zf a b d e f l (p5 _ _ _ _ |>.mpr (inr (inr (inr (i _ _ n))))) h1
       . simp only[n,↓reduceIte] at h1;cases h1
   . right;rw[j,q] at h2;rw[j];exact ih (b::e) (by simpa[be,bd] using l) h2
 have zt:∀ a d g e,
   ws=d.reverse++a::(e.reverse++g) ->
   ls < a.tt ->
   P0 ls p u a d (f5 g) e (lor (c5 d) (c5 e)) (lor (c4 d) (c4 e))=true ->
   (k9 v z o true k sz ls pz ws a a.s1 d g e (lor (c5 d) (c5 e))).any (fun s=>r s.ls s.pz s.ws)=true:=by
  intro a d g;induction g with
  | nil=>intro _ _ _ h;cases h
  | cons b f ih =>
   intro e l zh h;change AA (motive:=fun _=>ac) (AA (motive:=fun _=>ac) _ true _) true _=true at h;rw[e9,e9,af,af] at h;simp only[k9,e7,aq,af];rcases h with h1 | h2 | h3
   . left;left;simp only[f4,g5] at h1
     by_cases za:beq b.tt ls=true
     . simp only[za,↓reduceIte] at h1;exact z1 a b d e f l (p5 _ _ _ _ |>.mpr (inr (inr (inl (beq_eq.mp za))))) h1
     . simp only[za,ae,↓reduceIte] at h1
       cases zi:ble b.tt ls
       . simp only[zi,ae,↓reduceIte] at h1
         cases zb:ble (land a.tt b.tt) ls
         . simp only[zb,ae,↓reduceIte] at h1;exact z1 a b d e f l (p5 _ _ _ _ |>.mpr (inr (inr (inr (i _ _ zb))))) h1
         . simp only[zb,↓reduceIte] at h1;cases h1
       . simp only[zi,↓reduceIte] at h1;cases h1
   . left;right;rw[f4] at h2;have z0:ls < lor a.tt b.tt:=lt_of_lt_of_le zh (At a.tt b.tt);exact zf a b d e f l (p5 _ _ _ _ |>.mpr (inr (inr (inr z0)))) h2
   . right;rw[j,q] at h3;rw[j];exact ih (b::e) (by simpa[be,bd] using l) zh h3
 have zn:∀ a d g e,
   ws=d.reverse++a::(e.reverse++g) ->
   N4 ls u a d (f5 g) e (lor (c5 d) (c5 e)) (lor (c4 d) (c4 e))=true ->
   (k9 v z o true k sz ls pz ws a a.s1 d g e (lor (c5 d) (c5 e))).any (fun s=>r s.ls s.pz s.ws)=true:=by
  intro a d g;induction g with
  | nil=>intro _ _ h;cases h
  | cons b f ih =>
   intro e l h;change AA (motive:=fun _=>ac) _ true _=true at h;rw[e9,af] at h;simp only[k9,e7,aq,af];rcases h with h1 | h2
   . simp only[f4,g5] at h1
     cases n:ble (lor a.tt b.tt) ls
     . simp only[n,ae,↓reduceIte] at h1;left;right;exact zf a b d e f l (p5 _ _ _ _ |>.mpr (inr (inr (inr (i _ _ n))))) h1
     . simp only[n,↓reduceIte] at h1;cases h1
   . right;rw[j,q] at h2;rw[j];exact ih (b::e) (by simpa[be,bd] using l) h2
 have zo:∀ a d g e,
   ws=d.reverse++a::(e.reverse++g) ->
   ls < a.tt ->
   N3 ls p u a d (f5 g) e (lor (c5 d) (c5 e)) (lor (c4 d) (c4 e))=true ->
   (k9 v z o true k sz ls pz ws a a.s1 d g e (lor (c5 d) (c5 e))).any (fun s=>r s.ls s.pz s.ws)=true:=by
  intro a d g;induction g with
  | nil=>intro _ _ _ h;cases h
  | cons b f ih =>
   intro e l zh h;change AA (motive:=fun _=>ac) (AA (motive:=fun _=>ac) _ true _) true _=true at h;rw[e9,e9,af,af] at h;simp only[k9,e7,aq,af];rcases h with h1 | h2 | h3
   . left;left;simp only[f4,g5] at h1
     cases zi:ble b.tt ls
     . simp only[zi,ae,↓reduceIte] at h1
       cases zb:ble (land a.tt b.tt) ls
       . simp only[zb,ae,↓reduceIte] at h1;exact z1 a b d e f l (p5 _ _ _ _ |>.mpr (inr (inr (inr (i _ _ zb))))) h1
       . simp only[zb,↓reduceIte] at h1;cases h1
     . simp only[zi,↓reduceIte] at h1;cases h1
   . left;right;rw[f4] at h2;have z0:ls < lor a.tt b.tt:=lt_of_lt_of_le zh (At a.tt b.tt);exact zf a b d e f l (p5 _ _ _ _ |>.mpr (inr (inr (inr z0)))) h2
   . right;rw[j,q] at h3;rw[j];exact ih (b::e) (by simpa[be,bd] using l) zh h3
 have ze:∀ g d,
   ws=d.reverse++g ->
   ls=0 ->
   U1 p u (f5 g) d (c5 d) (c4 d)=true ->
   (i7 v z o true k sz ls pz ws g d (c5 d)).any (fun s=>r s.ls s.pz s.ws)=true:=by
  intro g;induction g with
  | nil=>intro _ _ _ h;cases h
  | cons a w ih =>
   intro d l zl h;change AA (motive:=fun _=>ac) _ true _=true at h;rw[e9,af] at h;simp only[i7,e7,aq,af];rcases h with h1 | h2
   . left;have z2:c5 d=lor (c5 d) (c5 []):=by change c5 d=c5 d|||0;simp
     have zk:c4 d=lor (c4 d) (c4 []):=by change c4 d=c4 d|||0;simp
     rw[z2,zk] at h1;rw[z2];exact zd a d w [] (by simpa using l) (inl zl) h1
   . right;rw[m,t] at h2;rw[m];exact ih (a::d) (by simpa[be,bd] using l) zl h2
 have zj:∀ g d,
   ws=d.reverse++g ->
   U2 ls p u (f5 g) d (c5 d) (c4 d)=true ->
   (i7 v z o true k sz ls pz ws g d (c5 d)).any (fun s=>r s.ls s.pz s.ws)=true:=by
  intro g;induction g with
  | nil=>intro _ _ h;cases h
  | cons a w ih =>
   intro d l h;change AA (motive:=fun _=>ac) _ true _=true at h;rw[e9,af] at h;simp only[i7,e7,aq,af];rcases h with h1 | h2
   . left;have z2:c5 d=lor (c5 d) (c5 []):=by change c5 d=c5 d|||0;simp
     have zk:c4 d=lor (c4 d) (c4 []):=by change c4 d=c4 d|||0;simp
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
   U3 ls p u (f5 g) d (c5 d) (c4 d)=true ->
   (i7 v z o true k sz ls pz ws g d (c5 d)).any (fun s=>r s.ls s.pz s.ws)=true:=by
  intro g;induction g with
  | nil=>intro _ _ h;cases h
  | cons a2 zg ih =>
   intro d l h;change AA (motive:=fun _=>ac) _ true _=true at h;rw[e9,af] at h;simp only[i7,e7,aq,af];rcases h with h1 | h2
   . left;have z2:c5 d=lor (c5 d) (c5 []):=by change c5 d=c5 d|||0;simp
     have zk:c4 d=lor (c4 d) (c4 []):=by change c4 d=c4 d|||0;simp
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
    . simp only[zc,↓reduceIte] at h;rw[e9,af] at h;simp only[i7,e7,aq,af];rcases h with h1 | h2
      . left;exact zd a [] w [] rfl (inr (beq_eq.mp zc)) h1
      . right;have zu:c5 [a]=a.s1:=by change a.s1|||0=a.s1;simp
        have zv:c4 [a]=a.s0:=by change a.s0|||0=a.s0;simp
        have zq:lor 0 a.s1=c5 [a]:=by change 0|||a.s1=a.s1|||0;simp
        rw[<- zu,<- zv] at h2;rw[zq];exact zm w [a] rfl h2
    . simp only[zc,ae,↓reduceIte] at h;exact zj (a::w) [] rfl h
lemma R0 (z z2 p l sz ls pz:ℕ) (u:ℕ->ℕ->W J->ac) (ws:W J)
  (zy:(ws.map J.tt).Nodup)
  (q w:J->J->ℕ->ℕ->ℕ->ℕ->W J->W J->e6->ℕ->ac)
  (zf:∀ a b d e f,
   ws=d.reverse++a::(e.reverse++b::f) ->
   (k7 z z2 p true l sz ls pz ws a b a.s1 b.s1 (lor (c5 d) (c5 e)) (e5 d e f) f false).any (fun s=>u s.ls s.pz s.ws)=true ->
   i5 ls a.tt b.tt (land a.tt b.tt)=true /\
   q a b (lor (c5 d) (c5 e)) (c5 f) (lor (c4 d) (c4 e)) (c4 f) d e (f5 f) (land a.tt b.tt)=true)
  (zr:∀ a b d e f,
   ws=d.reverse++a::(e.reverse++b::f) ->
   (k7 z z2 p true l sz ls pz ws a b a.s1 b.s1 (lor (c5 d) (c5 e)) (e5 d e f) f true).any (fun s=>u s.ls s.pz s.ws)=true ->
   i5 ls a.tt b.tt (lor a.tt b.tt)=true /\
   w a b (lor (c5 d) (c5 e)) (c5 f) (lor (c4 d) (c4 e)) (c4 f) d e (f5 f) (lor a.tt b.tt)=true) :
  (i7 z z2 p true l sz ls pz ws ws [] 0).any (fun s=>u s.ls s.pz s.ws)=true ->
   C4 ls q w (f5 ws)=true:=by
 have n:∀ (x:J) (xs:W J),lor (c5 xs) x.s1=c5 (x::xs):=fun x xs=>by
  change c5 xs|||x.s1=x.s1|||c5 xs;exact bl _ _
 have v:∀ (x:J) (xs:W J),lor (c4 xs) x.s0=c4 (x::xs):=fun x xs=>by
  change c4 xs|||x.s0=x.s0|||c4 xs;exact bl _ _
 have j:∀ (d e:W J) (b:J),lor (lor (c5 d) (c5 e)) b.s1=lor (c5 d) (c5 (b::e)):=fun d e b=>by
  change (c5 d|||c5 e)|||b.s1=c5 d|||(b.s1|||c5 e);rw[bk,bl (c5 e) b.s1]
 have r:∀ (d e:W J) (b:J),lor (lor (c4 d) (c4 e)) b.s0=lor (c4 d) (c4 (b::e)):=fun d e b=>by
  change (c4 d|||c4 e)|||b.s0=c4 d|||(b.s0|||c4 e);rw[bk,bl (c4 e) b.s0]
 have i:∀ x y:ℕ,y < x->ble x y=false:=by
  intro x y h;cases hb:ble x y
  . rfl
  . have:=ble_eq.mp hb;omega
 unfold C4;dsimp only
 have zk:∀ a d g e,
   ws=d.reverse++a::(e.reverse++g) ->
   (k9 z z2 p true l sz ls pz ws a a.s1 d g e (lor (c5 d) (c5 e))).any (fun s=>u s.ls s.pz s.ws)=true ->
   K1 q w a d (f5 g) e (lor (c5 d) (c5 e)) (lor (c4 d) (c4 e))=true:=by
  intro a d g;induction g with
  | nil=>intro _ _ h;cases h
  | cons b f ih =>
   intro e m h;simp only[k9,e7,aq,af] at h;change AA (motive:=fun _=>ac) (AA (motive:=fun _=>ac) _ true (i3 (lor a.tt b.tt) fun tt=>w a b (lor (c5 d) (c5 e)) (c5 f) (lor (c4 d) (c4 e)) (c4 f) d e (f5 f) tt)) true (i3 (land a.tt b.tt) fun tt=>q a b (lor (c5 d) (c5 e)) (c5 f) (lor (c4 d) (c4 e)) (c4 f) d e (f5 f) tt)=true;rw[e9,e9,f4,f4,af,af];rcases h with (h1 | h2) | h3
   . left;exact (zf a b d e f m h1).2
   . right;left;simpa only[f4] using (zr a b d e f m h2).2
   . right;right;rw[j] at h3;rw[j,r];exact ih (b::e) (by simpa[be,bd] using m) h3
 have x1:∀ a d g e,
   ws=d.reverse++a::(e.reverse++g) ->
   ls≠0->a.tt≠ls->a.tt<=ls ->
   (k9 z z2 p true l sz ls pz ws a a.s1 d g e (lor (c5 d) (c5 e))).any (fun s=>u s.ls s.pz s.ws)=true ->
   P1 ls q w a d (f5 g) e (lor (c5 d) (c5 e)) (lor (c4 d) (c4 e))=true:=by
  intro a d g;induction g with
  | nil=>intro _ _ _ _ _ h;cases h
  | cons b f ih =>
   intro e m k o ze h;simp only[k9,e7,aq,af] at h;change AA (motive:=fun _=>ac) _ true _=true;rw[e9,af];rcases h with (h1 | h2) | h3
   . left;simp only[f4,g5,C6];have ⟨z0,za⟩:=zf a b d e f m h1;have hpor':=(p5 _ _ _ _).mp z0;have zm:land a.tt b.tt<=ls:=le_trans (Ap a.tt b.tt) ze;have zz:b.tt=ls:=by rcases hpor' with h | h | h | h<;>first | exact absurd h k | exact absurd h o | exact h | omega
     simp only[beq_eq.mpr zz,↓reduceIte,af,za,true_or]
   . left;simp only[f4,g5,C6];have ⟨z0,za⟩:=zr a b d e f m h2
     by_cases zi:beq b.tt ls=true
     . simp only[zi,↓reduceIte,af,za,or_true]
     . have z1:b.tt≠ls:=fun he=>zi (beq_eq.mpr he);have hpor':=(p5 _ _ _ _).mp z0;have zb:ls < lor a.tt b.tt:=by rcases hpor' with h | h | h | h<;>first | exact absurd h k | exact absurd h o | exact absurd h z1 | exact h
       simp only[zi,i _ _ zb,↓reduceIte,ae,za]
   . right;rw[j] at h3;rw[j,r];exact ih (b::e) (by simpa[be,bd] using m) k o ze h3
 have x2:∀ a d g e,
   ws=d.reverse++a::(e.reverse++g) ->
   ls≠0->a.tt≠ls ->
   (k9 z z2 p true l sz ls pz ws a a.s1 d g e (lor (c5 d) (c5 e))).any (fun s=>u s.ls s.pz s.ws)=true ->
   P0 ls q w a d (f5 g) e (lor (c5 d) (c5 e)) (lor (c4 d) (c4 e))=true:=by
  intro a d g;induction g with
  | nil=>intro _ _ _ _ h;cases h
  | cons b f ih =>
   intro e m k o h;simp only[k9,e7,aq,af] at h;change AA (motive:=fun _=>ac) (AA (motive:=fun _=>ac) _ true _) true _=true;rw[e9,e9,af,af];rcases h with (h1 | h2) | h3
   . left;simp only[f4,g5];have ⟨z0,za⟩:=zf a b d e f m h1
     by_cases zi:beq b.tt ls=true
     . simp only[zi,↓reduceIte,za]
     . have z1:b.tt≠ls:=fun he=>zi (beq_eq.mpr he);have hpor':=(p5 _ _ _ _).mp z0;have zb:ls < land a.tt b.tt:=by rcases hpor' with h | h | h | h<;>first | exact absurd h k | exact absurd h o | exact absurd h z1 | exact h
       have zn:ls < b.tt:=lt_of_lt_of_le zb (Gs a.tt b.tt);simp only[zi,i _ _ zn,i _ _ zb,↓reduceIte,ae,za]
   . right;left;simpa only[f4] using (zr a b d e f m h2).2
   . right;right;rw[j] at h3;rw[j,r];exact ih (b::e) (by simpa[be,bd] using m) k o h3
 have zv:∀ a d g e,
   ws=d.reverse++a::(e.reverse++g) ->
   ls≠0->a.tt≠ls->a.tt<=ls->(∀ b ∈ g,b.tt≠ls) ->
   (k9 z z2 p true l sz ls pz ws a a.s1 d g e (lor (c5 d) (c5 e))).any (fun s=>u s.ls s.pz s.ws)=true ->
   N4 ls w a d (f5 g) e (lor (c5 d) (c5 e)) (lor (c4 d) (c4 e))=true:=by
  intro a d g;induction g with
  | nil=>intro _ _ _ _ _ _ h;cases h
  | cons b f ih =>
   intro e m k o ze zd h;have z1:b.tt≠ls:=zd b (by simp);simp only[k9,e7,aq,af] at h;change AA (motive:=fun _=>ac) _ true _=true;rw[e9,af];rcases h with (h1 | h2) | h3
   . exfalso;have hpor':=(p5 _ _ _ _).mp (zf a b d e f m h1).1;have zm:land a.tt b.tt<=ls:=le_trans (Ap a.tt b.tt) ze;rcases hpor' with h | h | h | h<;>first | exact k h | exact o h | exact z1 h | omega
   . left;simp only[f4,g5];have ⟨z0,za⟩:=zr a b d e f m h2;have hpor':=(p5 _ _ _ _).mp z0;have zb:ls < lor a.tt b.tt:=by rcases hpor' with h | h | h | h<;>first | exact absurd h k | exact absurd h o | exact absurd h z1 | exact h
     simp only[i _ _ zb,↓reduceIte,ae,za]
   . right;rw[j] at h3;rw[j,r];exact ih (b::e) (by simpa[be,bd] using m) k o ze (fun x hx=>zd x (by simp[hx])) h3
 have zw:∀ a d g e,
   ws=d.reverse++a::(e.reverse++g) ->
   ls≠0->a.tt≠ls->(∀ b ∈ g,b.tt≠ls) ->
   (k9 z z2 p true l sz ls pz ws a a.s1 d g e (lor (c5 d) (c5 e))).any (fun s=>u s.ls s.pz s.ws)=true ->
   N3 ls q w a d (f5 g) e (lor (c5 d) (c5 e)) (lor (c4 d) (c4 e))=true:=by
  intro a d g;induction g with
  | nil=>intro _ _ _ _ _ h;cases h
  | cons b f ih =>
   intro e m k o zd h;have z1:b.tt≠ls:=zd b (by simp);simp only[k9,e7,aq,af] at h;change AA (motive:=fun _=>ac) (AA (motive:=fun _=>ac) _ true _) true _=true;rw[e9,e9,af,af];rcases h with (h1 | h2) | h3
   . left;simp only[f4,g5];have ⟨z0,za⟩:=zf a b d e f m h1;have hpor':=(p5 _ _ _ _).mp z0;have zb:ls < land a.tt b.tt:=by rcases hpor' with h | h | h | h<;>first | exact absurd h k | exact absurd h o | exact absurd h z1 | exact h
     have zn:ls < b.tt:=lt_of_lt_of_le zb (Gs a.tt b.tt);simp only[i _ _ zn,i _ _ zb,↓reduceIte,ae,za]
   . right;left;simpa only[f4] using (zr a b d e f m h2).2
   . right;right;rw[j] at h3;rw[j,r];exact ih (b::e) (by simpa[be,bd] using m) k o (fun x hx=>zd x (by simp[hx])) h3
 have zl:∀ g d,
   ws=d.reverse++g ->
   (i7 z z2 p true l sz ls pz ws g d (c5 d)).any (fun s=>u s.ls s.pz s.ws)=true ->
   U1 q w (f5 g) d (c5 d) (c4 d)=true:=by
  intro g;induction g with
  | nil=>intro _ _ h;cases h
  | cons a t ih =>
   intro d m h;simp only[i7,e7,aq,af] at h;change AA (motive:=fun _=>ac) _ true _=true;rw[e9,af];rcases h with h1 | h2
   . left;have zg:c5 d=lor (c5 d) (c5 []):=by change c5 d=c5 d|||0;simp
     have zs:c4 d=lor (c4 d) (c4 []):=by change c4 d=c4 d|||0;simp
     rw[zg] at h1;rw[zg,zs];exact zk a d t [] (by simpa using m) h1
   . right;rw[n] at h2;rw[n,v];exact ih (a::d) (by simpa[be,bd] using m) h2
 have zq:∀ g d,
   ws=d.reverse++g ->
   ls≠0 ->
   (i7 z z2 p true l sz ls pz ws g d (c5 d)).any (fun s=>u s.ls s.pz s.ws)=true ->
   U2 ls q w (f5 g) d (c5 d) (c4 d)=true:=by
  intro g;induction g with
  | nil=>intro _ _ _ h;cases h
  | cons a t ih =>
   intro d m k h;simp only[i7,e7,aq,af] at h;change AA (motive:=fun _=>ac) _ true _=true;rw[e9,af];rcases h with h1 | h2
   . left;have zg:c5 d=lor (c5 d) (c5 []):=by change c5 d=c5 d|||0;simp
     have zs:c4 d=lor (c4 d) (c4 []):=by change c4 d=c4 d|||0;simp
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
   (i7 z z2 p true l sz ls pz ws g d (c5 d)).any (fun s=>u s.ls s.pz s.ws)=true ->
   U3 ls q w (f5 g) d (c5 d) (c4 d)=true:=by
  intro g;induction g with
  | nil=>intro _ _ _ _ h;cases h
  | cons a2 zh ih =>
   intro d m k zd h;have zp:a2.tt≠ls:=zd a2 (by simp);have zc:∀ x ∈ zh,x.tt≠ls:=fun x hx=>zd x (by simp[hx]);simp only[i7,e7,aq,af] at h;change AA (motive:=fun _=>ac) _ true _=true;rw[e9,af];rcases h with h1 | h2
   . left;have zg:c5 d=lor (c5 d) (c5 []):=by change c5 d=c5 d|||0;simp
     have zs:c4 d=lor (c4 d) (c4 []):=by change c4 d=c4 d|||0;simp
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
    . simp only[zj,↓reduceIte];rw[e9,af];simp only[i7,e7,aq,af] at h;rcases h with h1 | h2
      . left;exact zk a [] t [] rfl h1
      . right;have xa:c5 [a]=a.s1:=by change a.s1|||0=a.s1;simp
        have xb:c4 [a]=a.s0:=by change a.s0|||0=a.s0;simp
        have zx:lor 0 a.s1=c5 [a]:=by change 0|||a.s1=a.s1|||0;simp
        have zu:a.tt ∉ t.map J.tt:=(bf.mp zy).1
        have zc:∀ x ∈ t,x.tt≠ls:=fun x hx he =>
         zu (az.mpr ⟨x,hx,he.trans (beq_eq.mp zj).symm⟩)
        rw[zx] at h2;rw[<- xa,<- xb];exact zt t [a] rfl k zc h2
    . simp only[zj,ae,↓reduceIte];exact zq (a::t) [] rfl k h
lemma R2 (ck:J->ac) (ls:ℕ)
  (n o:J->ac->J->ac->ℕ->ℕ->W J->W J->d7->ℕ->ac)
  (fAnd fOr:J->J->ℕ->ℕ->ℕ->ℕ->W J->W J->e6->ℕ->ac)
  (hA:∀ a b f d e h tt,
   n a (ck a) b (ck b) f (c5 h) d e (f6 ck h) tt =
   fAnd a b f (c5 h) (lor (c4 d) (c4 e)) (c4 h) d e (f5 h) tt)
  (hO:∀ a b f d e h tt,
   o a (ck a) b (ck b) f (c5 h) d e (f6 ck h) tt =
   fOr a b f (c5 h) (lor (c4 d) (c4 e)) (c4 h) d e (f5 h) tt)
  (ws:W J) :
  y4 ls n o (f6 ck ws)=C4 ls fAnd fOr (f5 ws):=by
 have m:∀ (x:J) (xs:W J),lor (c4 xs) x.s0=c4 (x::xs):=fun x xs=>by
  change c4 xs|||x.s0=x.s0|||c4 xs;exact bl _ _
 have k:∀ (d e:W J) (b:J),lor (lor (c4 d) (c4 e)) b.s0=lor (c4 d) (c4 (b::e)):=fun d e b=>by
  change (c4 d|||c4 e)|||b.s0=c4 d|||(b.s0|||c4 e);rw[bk,bl (c4 e) b.s0]
 have w:∀ d:W J,c4 d=lor (c4 d) (c4 []):=fun d=>by change c4 d=c4 d|||0;simp
 have z0:∀ a:J,a.s0=c4 [a]:=fun a=>by change a.s0=a.s0|||0;simp
 let iF (a:J) (ka:ac) (d:W J) (g:d7):=d7.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
  (fun b kb j h ih e f=>AA (AA (ih (b::e) (lor f b.s1)) true (o a ka b kb f j d e h (lor a.tt b.tt))) true (n a ka b kb f j d e h (land a.tt b.tt))) g
 let iL (a:J) (ka:ac) (d:W J) (g:d7):=d7.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
  (fun b kb j h ih e f=>AA (ih (b::e) (lor f b.s1)) true (AA (let tt:=lor a.tt b.tt;AA (o a ka b kb f j d e h tt) false (ble tt ls)) (AA (o a ka b kb f j d e h (lor a.tt b.tt)) true (n a ka b kb f j d e h (land a.tt b.tt))) (beq b.tt ls))) g
 let iG (a:J) (ka:ac) (d:W J) (g:d7):=d7.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
  (fun b kb j h ih e f=>AA (AA (ih (b::e) (lor f b.s1)) true (o a ka b kb f j d e h (lor a.tt b.tt))) true (AA (AA (let tt:=land a.tt b.tt;AA (n a ka b kb f j d e h tt) false (ble tt ls)) false (ble b.tt ls)) (n a ka b kb f j d e h (land a.tt b.tt)) (beq b.tt ls))) g
 let iLN (a:J) (ka:ac) (d:W J) (g:d7):=d7.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
  (fun b kb j h ih e f=>AA (ih (b::e) (lor f b.s1)) true (let tt:=lor a.tt b.tt;AA (o a ka b kb f j d e h tt) false (ble tt ls))) g
 let iGN (a:J) (ka:ac) (d:W J) (g:d7):=d7.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
  (fun b kb j h ih e f=>AA (AA (ih (b::e) (lor f b.s1)) true (o a ka b kb f j d e h (lor a.tt b.tt))) true (AA (let tt:=land a.tt b.tt;AA (n a ka b kb f j d e h tt) false (ble tt ls)) false (ble b.tt ls))) g
 have q:∀ a d g e f,iF a (ck a) d (f6 ck g) e f=K1 fAnd fOr a d (f5 g) e f (lor (c4 d) (c4 e)):=by
  intro a d g;induction g with | nil=>intro _ _;rfl | cons b h ih=>intro e f;dsimp only[iF,f6,f5,K1] at ih ⊢;rw[hA,hO,k,ih (b::e) (lor f b.s1)];rfl
 have y:∀ a d g e f,iL a (ck a) d (f6 ck g) e f=P1 ls fAnd fOr a d (f5 g) e f (lor (c4 d) (c4 e)):=by
  intro a d g;induction g with | nil=>intro _ _;rfl | cons b h ih=>intro e f;dsimp only[iL,f6,f5,P1] at ih ⊢;rw[hA,hO,k,ih (b::e) (lor f b.s1)];rfl
 have z:∀ a d g e f,iG a (ck a) d (f6 ck g) e f=P0 ls fAnd fOr a d (f5 g) e f (lor (c4 d) (c4 e)):=by
  intro a d g;induction g with | nil=>intro _ _;rfl | cons b h ih=>intro e f;dsimp only[iG,f6,f5,P0] at ih ⊢;rw[hA,hO,k,ih (b::e) (lor f b.s1)];rfl
 have u:∀ a d g e f,iLN a (ck a) d (f6 ck g) e f=N4 ls fOr a d (f5 g) e f (lor (c4 d) (c4 e)):=by
  intro a d g;induction g with | nil=>intro _ _;rfl | cons b h ih=>intro e f;dsimp only[iLN,f6,f5,N4] at ih ⊢;rw[hO,k,ih (b::e) (lor f b.s1)];rfl
 have v:∀ a d g e f,iGN a (ck a) d (f6 ck g) e f=N3 ls fAnd fOr a d (f5 g) e f (lor (c4 d) (c4 e)):=by
  intro a d g;induction g with | nil=>intro _ _;rfl | cons b h ih=>intro e f;dsimp only[iGN,f6,f5,N3] at ih ⊢;rw[hA,hO,k,ih (b::e) (lor f b.s1)];rfl
 have t:∀ g d i,d7.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false) (fun a ka _ l ih d i=>AA (ih (a::d) (lor i a.s1)) true (iF a ka d l [] i)) (f6 ck g) d i=U1 fAnd fOr (f5 g) d i (c4 d):=by
  intro g;induction g with | nil=>intro _ _;rfl | cons a l ih=>intro d i;dsimp only[f6,f5,U1];rw[q,m,<- w d,ih (a::d) (lor i a.s1)]
 have s:∀ g d i,d7.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false) (fun a ka _ l ih d i=>AA (ih (a::d) (lor i a.s1)) true (AA (AA (iG a ka d l [] i) (iL a ka d l [] i) (ble a.tt ls)) (iF a ka d l [] i) (beq a.tt ls))) (f6 ck g) d i=U2 ls fAnd fOr (f5 g) d i (c4 d):=by
  intro g;induction g with | nil=>intro _ _;rfl | cons a l ih=>intro d i;dsimp only[f6,f5,U2];rw[z,y,q,m,<- w d,ih (a::d) (lor i a.s1)]
 have r:∀ g d i,d7.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false) (fun a2 ka2 _ p ih d i=>AA (ih (a2::d) (lor i a2.s1)) true (AA (iGN a2 ka2 d p [] i) (iLN a2 ka2 d p [] i) (ble a2.tt ls))) (f6 ck g) d i=U3 ls fAnd fOr (f5 g) d i (c4 d):=by
  intro g;induction g with | nil=>intro _ _;rfl | cons a2 p ih=>intro d i;dsimp only[f6,f5,U3];rw[v,u,m,<- w d,ih (a2::d) (lor i a2.s1)]
 unfold y4 C4;dsimp only
 cases beq ls 0
 . cases ws with
   | nil=>rfl
   | cons a l=>change AA (motive:=fun _=>ac) _ _ (beq a.tt ls)=_;have hF:=q a [] l [] 0;dsimp only[iF] at hF;rw[s (a::l) [] 0,r l [a] a.s1,hF,<- z0 a];rfl
 . exact t ws [] 0
lemma E2 (j e d pz:ℕ) (h:ℕ->ℕ->W J->ac) (ws:W J)
  (a b:J) (i f:ℕ) (k l:W J) (g:d7) (tt:ℕ) :
  G8 j e d pz h ws a b i f k l g tt =
  p7 j e d pz false h ws a false b false i f k l g tt:=by
 unfold G8 p7;dsimp only
 cases beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) e) e <;>
 cases beq (lor (lor i f) (xor (land a.lo b.lo) (land a.hi b.hi))) j<;>simp[g5]
lemma E3 (i k e d pz:ℕ) (h:ℕ->ℕ->W J->ac) (ws:W J)
  (a b:J) (j f:ℕ) (l m:W J) (g:d7) (tt:ℕ) :
  H1 i k e d pz h ws a b j f l m g tt =
  p8 i k e d pz false h ws a false b false j f l m g tt:=by
 unfold H1 p8;dsimp only
 cases beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) e) e <;>
 cases beq (lor (lor j f) (xor (lor a.lo b.lo) (lor a.hi b.hi))) k<;>simp[g5]
lemma H3 (l e d pz:ℕ) (h:ℕ->ℕ->W J->ac) (ws:W J)
  (a:J) (ka:ac) (b:J) (kb:ac) (j f:ℕ) (i k:W J) (g:d7) (tt:ℕ) :
  Bs l e d pz h ws a ka b kb j f i k g tt =
  p7 l e d pz false h ws a ka b kb j f i k g tt:=by
 unfold Bs
 cases ka<;>cases kb
 . exact E2 ..
 . simp[R3,p7,g5]
 . simp[R3,p7,g5]
 . rfl
lemma H5 (i m e d pz:ℕ) (h:ℕ->ℕ->W J->ac) (ws:W J)
  (a:J) (ka:ac) (b:J) (kb:ac) (k f:ℕ) (j l:W J) (g:d7) (tt:ℕ) :
  Bx i m e d pz h ws a ka b kb k f j l g tt =
  p8 i m e d pz false h ws a ka b kb k f j l g tt:=by
 unfold Bx
 cases ka<;>cases kb
 . exact E3 ..
 . simp[R4,p8,g5]
 . simp[R4,p8,g5]
 . rfl
lemma Gp (g h e d ls pz:ℕ) (f:ℕ->ℕ->W J->ac) (ws:W J) (l1:d7) :
  Au g h e d ls pz f ws l1 =
  y4 ls (fun a _ b _=>G8 h e d pz f ws a b)
         (fun a _ b _=>H1 g h e d pz f ws a b) l1:=by
 unfold Au y4;rfl
lemma Ac {m e d pz:ℕ} {w0:ac} {i:ℕ->ℕ->W J->ac} {ws:W J}
  {a:J} {ka:ac} {b:J} {kb:ac} {k f:ℕ} {j l:W J} {g:d7} {tt:ℕ} :
  p7 m e d pz w0 i ws a false b false k f j l g tt=true ->
  p7 m e d pz w0 i ws a ka b kb k f j l g tt=true:=by
 unfold p7;dsimp only
 cases beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) e) e
 . intro h;cases h
 . cases ka<;>cases kb<;>cases w0<;>simp[g5]<;>tauto
lemma Af {j n e d pz:ℕ} {w0:ac} {i:ℕ->ℕ->W J->ac} {ws:W J}
  {a:J} {ka:ac} {b:J} {kb:ac} {l f:ℕ} {k m:W J} {g:d7} {tt:ℕ} :
  p8 j n e d pz w0 i ws a false b false l f k m g tt=true ->
  p8 j n e d pz w0 i ws a ka b kb l f k m g tt=true:=by
 unfold p8;dsimp only
 cases beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) e) e
 . intro h;cases h
 . cases ka<;>cases kb<;>cases w0<;>simp[g5]<;>tauto
abbrev e0 (guard:ℕ) (isOr:ac) (a b:J):J :=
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
abbrev C0 (cell m60 guard maxNext sz pz:ℕ) (next:ℕ->ℕ->W J->ac) (ws:W J) (isOr:ac) (a b:J) (pre mid post:W J):ac :=
 i3 (sub pz (if isOr then lor (land a.b b.nc) (land b.b a.nc) else lor (land a.a b.nc) (land b.a a.nc))) fun pz0 =>
  AA false
   (i3 (if isOr then lor a.lo b.lo else land a.lo b.lo) fun zlo =>
    i3 (if isOr then lor a.hi b.hi else land a.hi b.hi) fun zhi =>
    i3 (xor zlo zhi) fun zs1 =>
    i3 (lor (lor (lor (c5 pre) (c5 mid)) (c5 post)) zs1) fun baseZ =>
     let tt:=if isOr then lor a.tt b.tt else land a.tt b.tt
     let mkC (k:J->W J->ac):ac :=
      AA false (i3 (land zlo zs1) fun zs0=>i3 (xor zs1 zs0) fun za0=>AA (j3 (shiftRight guard 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>i8 mid (m3 (f5 post)) fun m=>i8 pre m fun r=>k nw r) (j4 (shiftRight guard 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>i8 mid (m3 (f5 post)) fun m=>i8 pre m fun r=>k nw r) isOr) (AA (n7 tt ws) (n8 cell tt ws) isOr)
     AA (AA (AA (i3 (sub (sub pz0 a.c) b.c) fun pzab=>AA false (mkC fun nw r=>AA (next tt pzab (nw::a::b::r)) (AA false (next tt pzab (nw::a::b::r)) (m0 m60 (nw::a::b::r))) (beq (succ (succ sz)) maxNext)) (beq (land pzab guard) guard)) true (AA false (i3 (sub pz0 b.c) fun pzb=>AA false (mkC fun nw r=>next tt pzb (nw::b::r)) (beq (land pzb guard) guard)) (beq (lor baseZ b.s1) m60))) true (AA false (i3 (sub pz0 a.c) fun pza=>AA false (mkC fun nw r=>next tt pza (nw::a::r)) (beq (land pza guard) guard)) (beq (lor baseZ a.s1) m60))) true (AA false (mkC fun nw r=>next tt pz0 (nw::r)) (beq baseZ m60)))
   (beq (land pz0 guard) guard)
lemma gZ (m j d e sz ls pz:ℕ) (l:ℕ->ℕ->W J->ac) (ws:W J)
  (zk:succ sz=e) :
  I3 m j d (shiftRight d 5) (c4 ws) ls pz l ws (f6 (fun _=>false) ws)=true ->
   (i7 m j d true e sz ls pz ws ws [] 0).any (fun s=>l s.ls s.pz s.ws)=true:=by
 have zb:ble (sub sz 1) e=true:=ble_eq.mpr (by change sz - 1<=e;omega);have za:ble sz e=true:=ble_eq.mpr (by omega);have z2:ble (succ sz) e=true:=ble_eq.mpr (by omega);have ze:beq sz e=false:=by cases h:beq sz e with | false=>rfl | true=>have:=beq_eq.mp h;omega
 have zd:beq (succ sz) e=true:=beq_eq.mpr zk;have zc:beq (succ (succ sz)) e=false:=by cases h:beq (succ (succ sz)) e with | false=>rfl | true=>have:=beq_eq.mp h;omega
 have v:∀ (ck':J->ac) (q:ac) a b g i f,
   ws=g.reverse++a::(i.reverse++b::f) ->
   i5 ls a.tt b.tt (if q then lor a.tt b.tt else land a.tt b.tt)=true ->
   (if q then p8 m j d (shiftRight d 5) pz (beq (c4 ws) j) l ws
    a (beq (land (sub pz a.c) d) d) b (beq (land (sub pz b.c) d) d)
    (lor (c5 g) (c5 i)) (c5 f) g i (f6 ck' f) (lor a.tt b.tt)
    else p7 j d (shiftRight d 5) pz (beq (c4 ws) j) l ws
    a (beq (land (sub pz a.c) d) d) b (beq (land (sub pz b.c) d) d)
    (lor (c5 g) (c5 i)) (c5 f) g i (f6 ck' f) (land a.tt b.tt))=true ->
   (k7 m j d true e sz ls pz ws a b a.s1 b.s1 (lor (c5 g) (c5 i)) (e5 g i f) f q).any (fun s=>l s.ls s.pz s.ws)=true:=by
  intro ck' q a b g i f t o h
  cases q<;>(
   simp only[p7,p8,ae,↓reduceIte] at o h;obtain ⟨zl,h⟩:=f9 h;rw[e9,e9,e9,af,af,af] at h;unfold k7
   simp only[ae,↓reduceIte,o,zl,ai,zb,za,z2,ze,zd,zc,
    aj,ak,an,ao,ap,
    k5]
   rcases h with h1 | h2 | h3 | h4
   . obtain ⟨hb,h1⟩:=f9 h1
     first | unfold M2 at h1 | unfold M5 at h1
     obtain ⟨hf,h1⟩:=f9 h1;simp only[k5] at hb
     (first | unfold j3 at h1 | unfold j4 at h1)
     simp only[l4,n0] at h1;simp only[hf,ai,ae,↓reduceIte,aq,m7,m8,af];left;left;left;exact ag.mpr ⟨hb,h1⟩
   . obtain ⟨_,h2⟩:=f9 h2;obtain ⟨hb,h2⟩:=f9 h2;simp only[k5] at hb
     first | unfold E6 at h2 | unfold E7 at h2
     obtain ⟨zh,h2⟩:=f9 h2;obtain ⟨u,h2⟩:=f9 h2;simp only[k5] at u;obtain ⟨r,h2⟩:=f9 h2;obtain ⟨hf,h2⟩:=f9 h2
     (first | unfold j3 at h2 | unfold j4 at h2);simp only[l4,n0] at h2
     simp only[hf,ai,ae,↓reduceIte,aq,m7,m8,af]
     first
     | (have hd:=B4 j (e0 d false a b) a g i (f6 ck' f);simp only[e0,ae,↓reduceIte,n0] at hd;rw[hd] at r)
     | (have hd:=B4 j (e0 d true a b) a g i (f6 ck' f);simp only[e0,↓reduceIte,n0] at hd;rw[hd] at r)
     left;left;right;exact ag.mpr ⟨ag.mpr ⟨ag.mpr ⟨zh,hb⟩,u⟩,ag.mpr ⟨r,h2⟩⟩
   . obtain ⟨_,h3⟩:=f9 h3;obtain ⟨hb,h3⟩:=f9 h3;simp only[k5] at hb
     first | unfold E6 at h3 | unfold E7 at h3
     obtain ⟨zg,h3⟩:=f9 h3;obtain ⟨u,h3⟩:=f9 h3;simp only[k5] at u;obtain ⟨r,h3⟩:=f9 h3;obtain ⟨hf,h3⟩:=f9 h3
     (first | unfold j3 at h3 | unfold j4 at h3);simp only[l4,n0] at h3
     simp only[hf,ai,ae,↓reduceIte,aq,m7,m8,af]
     first
     | (have hd:=B4 j (e0 d false a b) b g i (f6 ck' f);simp only[e0,ae,↓reduceIte,n0] at hd;rw[hd] at r)
     | (have hd:=B4 j (e0 d true a b) b g i (f6 ck' f);simp only[e0,↓reduceIte,n0] at hd;rw[hd] at r)
     left;right;exact ag.mpr ⟨ag.mpr ⟨ag.mpr ⟨zg,hb⟩,u⟩,ag.mpr ⟨r,h3⟩⟩
   . obtain ⟨zf,h4⟩:=f9 h4;have z1:c4 ws=j:=beq_eq.mp zf
     first | unfold Az at h4 | unfold Bc at h4
     obtain ⟨z0,h4⟩:=f9 h4;obtain ⟨y,h4⟩:=f9 h4;obtain ⟨hf,h4⟩:=f9 h4
     conv at y=>arg 1;arg 1;rw[<- z1]
     (first | unfold j3 at h4 | unfold j4 at h4);simp only[l4,n0] at h4
     simp only[hf,ai,ae,↓reduceIte,aq,m7,m8,af]
     first
     | (have hc:=(Q5 (e0 d false a b) a b g i f).symm;simp only[e0,ae,↓reduceIte] at hc;rw[<- t] at hc;rw[hc] at y)
     | (have hc:=(Q5 (e0 d true a b) a b g i f).symm;simp only[e0,↓reduceIte] at hc;rw[<- t] at hc;rw[hc] at y)
     right;exact ag.mpr ⟨z0,ag.mpr ⟨y,h4⟩⟩)
 let ck (w:J):=beq (land (sub pz w.c) d) d
 have x:∀ (ck':J->ac) (fA fO:J->ac->J->ac->ℕ->ℕ->W J->W J->d7->ℕ->ac),
   (∀ a b p k g i f tt,fA a (ck' a) b (ck' b) p k g i f tt=true->p7 j d (shiftRight d 5) pz (beq (c4 ws) j) l ws a (ck a) b (ck b) p k g i f tt=true) ->
   (∀ a b p k g i f tt,fO a (ck' a) b (ck' b) p k g i f tt=true->p8 m j d (shiftRight d 5) pz (beq (c4 ws) j) l ws a (ck a) b (ck b) p k g i f tt=true) ->
   y4 ls fA fO (f6 ck' ws)=true ->
    (i7 m j d true e sz ls pz ws ws [] 0).any (fun s=>l s.ls s.pz s.ws)=true:=by
  intro ck' fA fO zn zm z
  rw[R2 ck' ls fA fO
   (fun a b p k _ _ g i f tt=>fA a (ck' a) b (ck' b) p k g i (f6 ck' (m3 f)) tt)
   (fun a b p k _ _ g i f tt=>fO a (ck' a) b (ck' b) p k g i (f6 ck' (m3 f)) tt)
   (fun _ _ _ _ _ _ _=>by simp only[j7])
   (fun _ _ _ _ _ _ _=>by simp only[j7]) ws] at z
  exact R9 m j d e sz ls pz l ws _ _
   (fun a b g i f t o h=>v ck' false a b g i f t o (by simpa only[j7,ae,↓reduceIte] using zn a b _ _ g i _ _ h))
   (fun a b g i f t o h=>v ck' true a b g i f t o (by simpa only[j7,↓reduceIte] using zm a b _ _ g i _ _ h)) z
 unfold I3
 cases n:beq (c4 ws) j
 . rw[w6];dsimp only;rw[Hg]
   cases ws.filter (fun w=>!n1 (xor j (0|||(0&&&f7 ws)|||e4 ws)) w) with
   | nil =>
    rw[S9];exact x ck _ _ (fun _ _ _ _ _ _ _ _=>by rw[n,H3];exact id) (fun _ _ _ _ _ _ _ _=>by rw[n,H5];exact id)
   | cons u1 zj =>
    cases zj with
    | nil =>
     exact x (fun _=>false) _ _
      (fun a b _ _ _ _ _ _ h=>by rw[n];cases ha:beq a.tt u1.tt<;>cases hb:beq b.tt u1.tt<;>simp only[ha,hb] at h<;>first | (rw[H3] at h;exact h) | (rw[E2] at h;exact Ac h))
      (fun a b _ _ _ _ _ _ h=>by rw[n];cases ha:beq a.tt u1.tt<;>cases hb:beq b.tt u1.tt<;>simp only[ha,hb] at h<;>first | (rw[H5] at h;exact h) | (rw[E3] at h;exact Af h))
    | cons u2 zi =>
     cases zi with
     | nil =>
      exact x (fun _=>false) _ _
       (fun a b _ _ _ _ _ _ h=>by rw[n];cases ha:beq a.tt u1.tt<;>cases hb:beq b.tt u2.tt<;>simp only[ha,hb] at h<;>first | (rw[H3] at h;exact h) | (rw[E2] at h;exact Ac h))
       (fun a b _ _ _ _ _ _ h=>by rw[n];cases ha:beq a.tt u1.tt<;>cases hb:beq b.tt u2.tt<;>simp only[ha,hb] at h<;>first | (rw[H5] at h;exact h) | (rw[E3] at h;exact Af h))
     | cons u3 tl3 =>
      rw[Gp];exact x (fun _=>false) _ _ (fun _ _ _ _ _ _ _ _ h=>by rw[n];rw[E2] at h;exact Ac h) (fun _ _ _ _ _ _ _ _ h=>by rw[n];rw[E3] at h;exact Af h)
 . rw[S9];exact x ck _ _ (fun _ _ _ _ _ _ _ _=>by rw[n];exact id) (fun _ _ _ _ _ _ _ _=>by rw[n];exact id)
lemma gY (l j e d ls pz:ℕ) (k:ℕ->ℕ->W J->ac) (ws:W J) :
  N1 l j e (shiftRight e 5) (c4 ws) ls pz k ws (f6 (fun _=>false) ws)=true ->
   (i7 l j e true d d ls pz ws ws [] 0).any (fun s=>k s.ls s.pz s.ws)=true:=by
 have u:ble (sub d 1) d=true:=ble_eq.mpr (by change d - 1<=d;omega);have t:ble d d=true:=ble_eq.mpr (le_refl _);have r:ble (succ d) d=false:=by cases h:ble (succ d) d with | false=>rfl | true=>have:=ble_eq.mp h;omega
 have w:beq d d=true:=beq_eq.mpr rfl;have v:beq (succ d) d=false:=by cases h:beq (succ d) d with | false=>rfl | true=>have:=beq_eq.mp h;omega
 unfold N1
 cases beq (c4 ws) j
 . intro x
   rw[R2 (fun _=>false) ls _ _
    (fun a b y p _ _ g i f tt=>K7 j e (shiftRight e 5) pz k ws a b y p g i (f6 (fun _=>false) (m3 f)) tt)
    (fun a b y p _ _ g i f tt=>K9 l j e (shiftRight e 5) pz k ws a b y p g i (f6 (fun _=>false) (m3 f)) tt)
    (fun _ _ _ _ _ _ _=>by simp only[j7])
    (fun _ _ _ _ _ _ _=>by simp only[j7]) ws] at x
   refine R9 l j e d d ls pz k ws _ _ ?_ ?_ x
   all_goals (
    intro a b g i f _ q h;dsimp only[K7,K9] at h;simp only[j7] at h;obtain ⟨hb,h⟩:=f9 h;obtain ⟨z,h⟩:=f9 h;obtain ⟨m,h⟩:=f9 h;obtain ⟨n,h⟩:=f9 h;obtain ⟨hf,h⟩:=f9 h;simp only[k5] at hb m;rw[e9] at m
    (first | unfold j3 at h | unfold j4 at h);simp only[l4,n0] at h
    unfold k7
    simp only[ae,↓reduceIte,q,z,hf,ai,u,t,r,w,v,
     aj,ak,al,an,ao,ap,
     k5,aq,bc,m7,m8,af,bq]
    first
    | (have hd:=Q1 j (e0 e false a b) g i (f6 (fun _=>false) f);simp only[e0,ae,↓reduceIte,n0] at hd;rw[hd] at n)
    | (have hd:=Q1 j (e0 e true a b) g i (f6 (fun _=>false) f);simp only[e0,↓reduceIte,n0] at hd;rw[hd] at n)
    left;left;exact ag.mpr ⟨ag.mpr ⟨hb,m⟩,ag.mpr ⟨n,h⟩⟩)
 . rw[T6];unfold Bn;refine R9 l j e d d ls pz k ws _ _ ?_ ?_
   all_goals (
    intro a b g i f _ q h;dsimp only at h;obtain ⟨z,h⟩:=f9 h;rw[e9,af] at h;unfold k7
    simp only[ae,↓reduceIte,q,z,ai,u,t,r,w,v,
     aj,ak,al,an,ao,ap,
     k5]
    rcases h with h1 | z2
    . obtain ⟨hb,h1⟩:=f9 h1;simp only[k5] at hb;obtain ⟨m,h1⟩:=f9 h1;simp only[k5] at m;obtain ⟨n,h1⟩:=f9 h1;obtain ⟨hf,h1⟩:=f9 h1
      (first | unfold j3 at h1 | unfold j4 at h1);simp only[l4,j7] at h1
      simp only[hf,ai,ae,↓reduceIte,aq,bc,m7,m8,af,bq]
      first
      | (have hd:=Q8 j (e0 e false a b) g i (f5 f);simp only[e0,ae,↓reduceIte,j7] at hd;rw[hd] at n)
      | (have hd:=Q8 j (e0 e true a b) g i (f5 f);simp only[e0,↓reduceIte,j7] at hd;rw[hd] at n)
      rw[e9] at m;left;left;exact ag.mpr ⟨ag.mpr ⟨hb,m⟩,ag.mpr ⟨n,h1⟩⟩
    . rw[e9,af] at z2;rcases z2 with h2 | h3
      . obtain ⟨o,h2⟩:=f9 h2;obtain ⟨z1,h2⟩:=f9 h2;obtain ⟨hf,h2⟩:=f9 h2
        (first | unfold j3 at h2 | unfold j4 at h2);simp only[l4,j7] at h2
        simp only[hf,ai,ae,↓reduceIte,aq,bc,m7,m8,af,bq]
        first
        | (have hc:=(B6 (e0 e false a b) a g i f).symm;simp only[e0,ae,↓reduceIte] at hc;rw[hc] at o)
        | (have hc:=(B6 (e0 e true a b) a g i f).symm;simp only[e0,↓reduceIte] at hc;rw[hc] at o)
        left;right;exact ag.mpr ⟨z1,ag.mpr ⟨o,h2⟩⟩
      . obtain ⟨o,h3⟩:=f9 h3;obtain ⟨z0,h3⟩:=f9 h3;obtain ⟨hf,h3⟩:=f9 h3
        (first | unfold j3 at h3 | unfold j4 at h3);simp only[l4,j7] at h3
        simp only[hf,ai,ae,↓reduceIte,aq,bc,m7,m8,af,bq]
        first
        | (have hc:=(B6 (e0 e false a b) b g i f).symm;simp only[e0,ae,↓reduceIte] at hc;rw[hc] at o)
        | (have hc:=(B6 (e0 e true a b) b g i f).symm;simp only[e0,↓reduceIte] at hc;rw[hc] at o)
        right;exact ag.mpr ⟨z0,ag.mpr ⟨o,h3⟩⟩)
lemma hE (m n f d sz ls pz:ℕ) (k:ℕ->ℕ->W J->ac) (ws:W J)
  (hsz:succ sz < d) :
  N2 m n f (shiftRight f 5) ls pz (beq (succ (succ sz)) d) k ws (f5 ws)=true ->
   (i7 m n f true d sz ls pz ws ws [] 0).any (fun s=>k s.ls s.pz s.ws)=true:=by
 have u:ble (sub sz 1) d=true:=ble_eq.mpr (by change sz - 1<=d;omega);have t:ble sz d=true:=ble_eq.mpr (by omega);have r:ble (succ sz) d=true:=ble_eq.mpr (by omega);have w:beq sz d=false:=by cases h:beq sz d with | false=>rfl | true=>have:=beq_eq.mp h;omega
 have v:beq (succ sz) d=false:=by cases h:beq (succ sz) d with | false=>rfl | true=>have:=beq_eq.mp h;omega
 have o:∀ (l:ac) a b i j e,
   ws=i.reverse++a::(j.reverse++b::e) ->
   i5 ls a.tt b.tt (if l then lor a.tt b.tt else land a.tt b.tt)=true ->
   C0 m n f d sz pz k ws l a b i j e=true ->
   (k7 m n f true d sz ls pz ws a b a.s1 b.s1 (lor (c5 i) (c5 j)) (e5 i j e) e l).any (fun s=>k s.ls s.pz s.ws)=true:=by
  intro l a b i j e _ g h
  cases l<;>(
   simp only[C0,ae,↓reduceIte] at g h;rw[f4] at h;obtain ⟨z,h⟩:=f9 h;rw[f4,f4,f4,f4,e9,e9,e9,af,af,af] at h;unfold k7
   simp only[ae,↓reduceIte,g,z,ai,u,t,r,w,v,
    aj,ak,an,ao,ap,
    k5]
   rcases h with h1 | h2 | h3 | h4
   . obtain ⟨hb,h1⟩:=f9 h1;obtain ⟨hf,h1⟩:=f9 h1;simp only[k5] at hb;rw[f4,f4] at h1;(first | unfold j3 at h1 | unfold j4 at h1);simp only[l4,j7] at h1;simp only[hf,ai,ae,↓reduceIte,aq,m7,m8,af];left;left;left;exact ag.mpr ⟨hb,h1⟩
   . obtain ⟨hb,h2⟩:=f9 h2;simp only[k5] at hb;rw[f4] at h2;obtain ⟨y,h2⟩:=f9 h2;obtain ⟨hf,h2⟩:=f9 h2;rw[f4,f4] at h2;(first | unfold j3 at h2 | unfold j4 at h2);simp only[l4,j7] at h2;simp only[hf,ai,ae,↓reduceIte,aq,m7,m8,af];left;left;right;exact ag.mpr ⟨ag.mpr ⟨y,hb⟩,h2⟩
   . obtain ⟨hb,h3⟩:=f9 h3;simp only[k5] at hb;rw[f4] at h3;obtain ⟨x,h3⟩:=f9 h3;obtain ⟨hf,h3⟩:=f9 h3;rw[f4,f4] at h3;(first | unfold j3 at h3 | unfold j4 at h3);simp only[l4,j7] at h3;simp only[hf,ai,ae,↓reduceIte,aq,m7,m8,af];left;right;exact ag.mpr ⟨ag.mpr ⟨x,hb⟩,h3⟩
   . rw[f4] at h4;obtain ⟨q,h4⟩:=f9 h4;obtain ⟨hf,h4⟩:=f9 h4;rw[f4,f4] at h4;(first | unfold j3 at h4 | unfold j4 at h4);simp only[l4,j7] at h4;simp only[hf,ai,ae,↓reduceIte,aq,m7,m8,af];right;rw[ah];refine ⟨q,?_⟩
     cases hc:beq (succ (succ sz)) d
     . simp only[hc,ae,↓reduceIte] at h4 ⊢;exact h4
     . simp only[hc,↓reduceIte] at h4 ⊢;obtain ⟨z0,h4⟩:=f9 h4;exact ag.mpr ⟨z0,h4⟩)
 unfold N2
 exact R9 m n f d sz ls pz k ws _ _
  (fun a b i j e p g h=>o false a b i j e p g (by simpa only[C0,f4,ae,↓reduceIte] using h))
  (fun a b i j e p g h=>o true a b i j e p g (by simpa only[C0,f4,↓reduceIte] using h))
lemma gO (f i m g e k2:ℕ) (p:ac×i9) :
  k8 f i m g e (succ (succ (succ k2))) p.1 p.2.ls p.2.pz p.2.ws=true ->
   (w9 i p.2.ws||(o4 f g e (succ (succ k2)) p).any
    (fun q=>k8 f i m g e (succ (succ k2)) q.1 q.2.ls q.2.pz q.2.ws))=true:=by
 cases s:p.1
 . unfold k8 o4;simp only[s,ae,↓reduceIte,aj,an,R1];unfold T0;simp only[e9,T5,m9,af];intro h;rcases h with hg | d
   . exact inl hg
   . right;obtain ⟨r,d⟩:=f9 d;obtain ⟨o,d⟩:=f9 d;simp only[o,↓reduceIte,AN,bs]
     cases n:beq (h9 p.2.ws) (succ (succ (succ (succ k2))))
     . rw[n] at d
       have w:h9 p.2.ws<=succ (succ (succ k2)):=by
        have h1:=ble_eq.mp r
        have hne:h9 p.2.ws≠succ (succ (succ (succ k2))):=fun he=>by
         rw[beq_eq.mpr he] at n;cases n
        omega
       rw[Gz f g e (succ (succ (succ k2))) (h9 p.2.ws) p.2.ls p.2.pz _ p.2.ws w] at d;exact d
     . rw[n] at d;rw[beq_eq.mp n];rw[R5 f g e (succ (succ (succ k2))) p.2.ls p.2.pz _ p.2.ws] at d;exact d
 . unfold k8 o4;simp only[s,↓reduceIte,ai,ao,R1];unfold T7;simp only[e9,T5,T6,Hf,m9,af];intro h;rcases h with hg | d
   . exact inl hg
   . right;obtain ⟨r,d⟩:=f9 d;have hle_all:h9 p.2.ws<=succ (succ (succ (succ k2))):=ble_eq.mp r
     cases j:beq (h9 p.2.ws) (succ (succ (succ (succ k2))))
     . rw[j] at d;simp only[↓reduceIte,ae,aq,AN,bs,af]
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
           . left;exact hE f g e (succ (succ (succ k2))) (h9 p.2.ws) p.2.ls p.2.pz _ p.2.ws v hb
           . right;exact Ax f g e (d4 false p.2.ws) (succ (succ (succ k2))) (h9 p.2.ws) p.2.ls p.2.pz true _ p.2.ws (by omega) (ble_eq.mpr (by omega)).symm p.2.ws [] hu
         . rw[k] at d;rw[af] at d;have t:succ (h9 p.2.ws)=succ (succ (succ k2)):=beq_eq.mp k;rcases d with hb | hu
           . left;exact gZ f g e (succ (succ (succ k2))) (h9 p.2.ws) p.2.ls p.2.pz _ p.2.ws t (by simpa[m9] using hb)
           . right;exact Ax f g e (d4 false p.2.ws) (succ (succ (succ k2))) (h9 p.2.ws) p.2.ls p.2.pz true _ p.2.ws (by omega) (ble_eq.mpr (by omega)).symm p.2.ws [] hu
       . rw[l] at d;rw[af] at d;have u:h9 p.2.ws=succ (succ (succ k2)):=beq_eq.mp l;rcases d with hb | hu
         . left;rw[u];exact gY f g e (succ (succ (succ k2))) p.2.ls p.2.pz _ p.2.ws (by simpa[m9] using hb)
         . right
           have y:false=ble (succ (h9 p.2.ws)) (succ (succ (succ k2))):=by
            cases x:ble (succ (h9 p.2.ws)) (succ (succ (succ k2))) with
            | false=>rfl
            | true=>have:=ble_eq.mp x;omega
           exact Ax f g e (d4 false p.2.ws) (succ (succ (succ k2))) (h9 p.2.ws) p.2.ls p.2.pz false _ p.2.ws (by omega) y p.2.ws [] hu
     . rw[j] at d;obtain ⟨o,d⟩:=f9 d;simp only[o,↓reduceIte,AN,bs];rw[beq_eq.mp j];rw[R5 f g e (succ (succ (succ k2))) p.2.ls p.2.pz _ p.2.ws] at d;exact d
lemma B5 (f d g i e k2:ℕ) (ps:W (ac×i9))
  (k:ps.all (fun p=>!w9 d p.2.ws)=true)
  (j:(ps.flatMap (o4 f i e (succ (succ k2)))).all
   (fun q=>!k8 f d g i e (succ (succ k2)) q.1 q.2.ls q.2.pz q.2.ws)=true) :
  ps.all (fun p=>!k8 f d g i e (succ (succ (succ k2))) p.1 p.2.ls p.2.pz p.2.ws)=true:=by
 rw[bt] at k j ⊢;intro p hp;have hg:w9 d p.2.ws=false:=by simpa using k p hp
 rw[cj]
 cases h:k8 f d g i e (succ (succ (succ k2))) p.1 p.2.ls p.2.pz p.2.ws
 . rfl
 . exfalso;have l:=gO f d g i e k2 p h;rw[hg,ao,bz] at l;obtain ⟨q,hq,m⟩:=l;have hm:q ∈ ps.flatMap (o4 f i e (succ (succ k2))):=List.mem_flatMap.mpr ⟨p,hp,hq⟩;have:=j q hm;simp[m] at this
lemma Gi (g d f h e k2:ℕ) (rs:W i9)
  (j:rs.all (fun s=>!w9 d s.ws)=true)
  (i:(rs.flatMap (fun s=>o4 g h e (succ (succ k2)) (true,s))).all
   (fun q=>!k8 g d f h e (succ (succ k2)) q.1 q.2.ls q.2.pz q.2.ws)=true) :
  rs.all (fun s=>!k8 g d f h e (succ (succ (succ k2))) true s.ls s.pz s.ws)=true:=by
 have h1:=B5 g d f h e k2 (rs.map (fun s=>(true,s)))
  (by simpa[List.all_map,CO] using j)
  (by simpa[List.flatMap_map,CO] using i)
 simpa[List.all_map,CO] using h1
def g0 (ws:W J):ℕ:=AC (motive:=fun _=>ℕ) 0 (fun x _ ih=>add x.c ih) ws
def u5 (f d e k:ℕ) (l:W J):ac:=!l.isEmpty&&ble l.length (k+1)&&beq (land (sub e (g0 l)) d) d&&beq (d4 (!beq l.length (k+1)) l) f&&(if beq l.length k then m0 f l else true)
end FastEval
section Soundness
def M7 (x L:ℕ) (P:ℕ->Prop):Prop:=x < 64^L/\∀ l < L,c7 x l<=1/\(c7 x l=1->P l)
structure d9 (M:ℕ) (pairs:W (ℕ×ℕ)) (lanes:W (ℕ×ℕ)) (w:J):Prop where
 sub:w.tt&&&M=w.tt
 hlo:w.lo=t7 pairs w.tt
 hhi:w.hi=t6 pairs w.tt
 hs1:w.s1=w.lo^^^w.hi
 hs0:w.s0=w.lo&&&w.s1
 ha0:w.a0=w.s1^^^w.s0
 ha:M7 w.a lanes.length (fun l=>w.tt&&&(lanes.getD l (0,0)).1=0)
 hb:M7 w.b lanes.length (fun l=>w.tt&&&(lanes.getD l (0,0)).1=(lanes.getD l (0,0)).1)
 hc:w.c=w.a|||w.b
 hnc:w.nc=o2 lanes.length^^^w.c
lemma n6 {M:ℕ} {e:W (ℕ×ℕ)} {d:W (ℕ×ℕ)} {w:J}
  (hw:d9 M e d w) :
  M7 w.c d.length (fun l=>g3 (d.getD l (0,0)).1 w.tt=true):=by
 refine ⟨hw.hc ▸ v0 hw.ha.1 hw.hb.1,fun l hl=>?_⟩;rw[hw.hc,q1];have ⟨i,h⟩:=hw.ha.2 l hl;have ⟨g,f⟩:=hw.hb.2 l hl;obtain ⟨h1,h2⟩:=Bo i g;refine ⟨h1,fun he=>(w4 _ _).mpr ?_⟩;rcases h2 he with ha | hb
 . exact inl (h ha)
 . exact inr (f hb)
lemma n5 {M:ℕ} {d:W (ℕ×ℕ)} {e:W (ℕ×ℕ)} {w:J}
  (hw:d9 M d e w) (r:ℕ) :
  w.s0.testBit r=if h:r < d.length then (w.tt.testBit d[r].1&&!w.tt.testBit d[r].2) else false:=by
 rw[hw.hs0,hw.hs1,hw.hlo,hw.hhi,ar,ay,v4,v3];split_ifs with hr
 . cases w.tt.testBit d[r].1<;>cases w.tt.testBit d[r].2<;>rfl
 . rfl
lemma n2 {M:ℕ} {d:W (ℕ×ℕ)} {e:W (ℕ×ℕ)} {w:J}
  (hw:d9 M d e w) (r:ℕ) :
  w.s1.testBit r=if h:r < d.length then (w.tt.testBit d[r].1 != w.tt.testBit d[r].2) else false:=by
 rw[hw.hs1,hw.hlo,hw.hhi,ay,v4,v3];split_ifs with hr
 . cases w.tt.testBit d[r].1<;>cases w.tt.testBit d[r].2<;>rfl
 . rfl
lemma x9 {M:ℕ} {d:W (ℕ×ℕ)} {e:W (ℕ×ℕ)} {w:J}
  (hw:d9 M d e w) (r:ℕ) :
  w.a0.testBit r=if h:r < d.length then (!w.tt.testBit d[r].1&&w.tt.testBit d[r].2) else false:=by
 rw[hw.ha0,hw.hs0,hw.hs1,hw.hlo,hw.hhi,ay,ar,ay,v4,v3];split_ifs with hr
 . cases w.tt.testBit d[r].1<;>cases w.tt.testBit d[r].2<;>rfl
 . rfl
lemma eQ {M:ℕ} {d:W (ℕ×ℕ)} {e:W (ℕ×ℕ)} {w:J}
  (hw:d9 M d e w):w.s0|||w.a0=w.s1:=by
 rw[hw.ha0,hw.hs0];apply aw;intro r;simp only[au,ay,ar]
 cases w.lo.testBit r<;>cases w.s1.testBit r<;>rfl
lemma iJ {M:ℕ} {e:W (ℕ×ℕ)} {d:W (ℕ×ℕ)} {a b:J}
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
  d9 M e d ⟨tt,lo,hi,s0,s1,a0,xa,xb,xc,o2 d.length^^^xc⟩:=by
 refine ⟨?_,?_,?_,rfl,rfl,rfl,?_,?_,rfl,rfl⟩
 . rw[t9,ha.sub,hb.sub]
 . rw[ha.hlo,hb.hlo,iD]
 . rw[ha.hhi,hb.hhi,hY]
 . refine ⟨v0 ha.ha.1 hb.ha.1,fun l hl=>?_⟩;rw[q1];have ⟨u1,uP⟩:=ha.ha.2 l hl;have ⟨v1,vP⟩:=hb.ha.2 l hl;obtain ⟨h1,h2⟩:=Bo u1 v1;refine ⟨h1,fun he=>?_⟩;dsimp only;rw[t9];rcases h2 he with h | h
   . rw[uP h,Nat.zero_and]
   . rw[vP h,CR]
 . refine ⟨v9 ha.hb.1,fun l hl=>?_⟩;rw[w5];have ⟨u1,uP⟩:=ha.hb.2 l hl;have ⟨v1,vP⟩:=hb.hb.2 l hl;obtain ⟨h1,h2⟩:=T2 u1 v1;refine ⟨h1,fun he=>?_⟩;dsimp only;rw[t9,uP (h2 he).1,vP (h2 he).2,cm]
lemma iZ {M:ℕ} {e:W (ℕ×ℕ)} {d:W (ℕ×ℕ)} {a b:J}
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
  d9 M e d ⟨tt,lo,hi,s0,s1,a0,xa,xb,xc,o2 d.length^^^xc⟩:=by
 refine ⟨?_,?_,?_,rfl,rfl,rfl,?_,?_,rfl,rfl⟩
 . rw[v5,ha.sub,hb.sub]
 . rw[ha.hlo,hb.hlo,iX]
 . rw[ha.hhi,hb.hhi,iM]
 . refine ⟨v9 ha.ha.1,fun l hl=>?_⟩;rw[w5];have ⟨u1,uP⟩:=ha.ha.2 l hl;have ⟨v1,vP⟩:=hb.ha.2 l hl;obtain ⟨h1,h2⟩:=T2 u1 v1;refine ⟨h1,fun he=>?_⟩;dsimp only;rw[v5,uP (h2 he).1,vP (h2 he).2];rfl
 . refine ⟨v0 ha.hb.1 hb.hb.1,fun l hl=>?_⟩;rw[q1];have ⟨u1,uP⟩:=ha.hb.2 l hl;have ⟨v1,vP⟩:=hb.hb.2 l hl;obtain ⟨h1,h2⟩:=Bo u1 v1;refine ⟨h1,fun he=>?_⟩;dsimp only;rw[v5];rcases h2 he with h | h
   . rw[uP h,bl,B7 (by rw[bn,cm])]
   . rw[vP h,B7 (by rw[bn,cm])]
lemma iK {M:ℕ} {d:W (ℕ×ℕ)} {e:W (ℕ×ℕ)} {a:J}
  (j:∀ pq ∈ d,M.testBit pq.1=true/\M.testBit pq.2=true)
  (f:∀ p ∈ e,p.1&&&M=p.1)
  (ha:d9 M d e a) :
  let k:=2^d.length - 1
  let lo:=k^^^a.lo
  let hi:=k^^^a.hi
  d9 M d e ⟨M^^^a.tt,lo,hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 . apply aw;intro r;have i:=congrArg (fun n=>n.testBit r) ha.sub;simp only[ar,ay] at i ⊢;revert i;cases M.testBit r<;>cases a.tt.testBit r<;>simp
 . rw[ha.hlo,iE (fun pq h=>(j pq h).1)]
 . rw[ha.hhi,hZ (fun pq h=>(j pq h).2)]
 . rw[ha.hs1];apply aw;intro r;simp only[ay]
   cases (2^d.length - 1).testBit r<;>cases a.lo.testBit r<;>cases a.hi.testBit r<;>rfl
 . rw[ha.ha0,ha.hs0,ha.hs1,ha.hlo,ha.hhi];apply aw;intro r;simp only[ar,ay,ax,v4,v3]
   by_cases hr:r < d.length
   . simp only[hr,↓reduceDIte,decide_true]
     cases a.tt.testBit d[r].1<;>cases a.tt.testBit d[r].2<;>rfl
   . simp[hr]
 . rw[ha.ha0];apply aw;intro r;simp only[ay]
   cases a.s1.testBit r<;>cases a.s0.testBit r<;>rfl
 . refine ⟨ha.hb.1,fun l hl=>?_⟩;obtain ⟨h1,hP⟩:=ha.hb.2 l hl;refine ⟨h1,fun he=>?_⟩
   have g:e.getD l (0,0) ∈ e:=by
    rw[cw,cx hl];exact cc hl
   dsimp only;rw[L5 (f _ g),hP he,Nat.xor_self]
 . refine ⟨ha.ha.1,fun l hl=>?_⟩;obtain ⟨h1,hP⟩:=ha.ha.2 l hl;refine ⟨h1,fun he=>?_⟩
   have g:e.getD l (0,0) ∈ e:=by
    rw[cw,cx hl];exact cc hl
   dsimp only;rw[L5 (f _ g),hP he,Nat.xor_zero]
 . rw[ha.hc,bl]
 . exact ha.hnc
lemma fZ {M:ℕ} {o:W (ℕ×ℕ)} {e:W (ℕ×ℕ)} {a b:J} {pz:ℕ}
  (z0:∀ p ∈ e,p.1≠0)
  (ha:d9 M o e a) (hb:d9 M o e b)
  (m:pz < 64^e.length)
  (g:∀ l < e.length,32<=c7 pz l)
  (v:∀ l < e.length,c7 pz l<=62)
  (r:ac) :
  (if r then sub pz (lor (land a.b b.nc) (land b.b a.nc))
   else sub pz (lor (land a.a b.nc) (land b.a a.nc))) =
  (pz+(a.c&&&b.c)) - ((if r then a.a&&&b.a else a.a|||b.a)|||(if r then a.b|||b.b else a.b&&&b.b)):=by
 have n:∀ (w:J),d9 M o e w->∀ l < e.length,¬(c7 w.a l=1/\c7 w.b l=1):=by
  intro w hw l hl ⟨h1,h2⟩
  have z1:e.getD l (0,0) ∈ e:=by
   rw[cw,cx hl];exact cc hl
  have h0:=(hw.ha.2 l hl).2 h1;have hM:=(hw.hb.2 l hl).2 h2;exact z0 _ z1 (hM.symm.trans h0)
 have hnc_lt_a:a.nc < 64^e.length:=ha.hnc ▸ He (Aq _) (n6 ha).1;have hnc_lt_b:b.nc < 64^e.length:=hb.hnc ▸ He (Aq _) (n6 hb).1;have x:a.c < 64^e.length:=(n6 ha).1;have hbc_lt:b.c < 64^e.length:=(n6 hb).1
 have j:=Ag e.length pz (a.c&&&b.c) m (v9 x) (fun l hl=>by
  rw[w5];have:=v l hl;have:=((n6 ha).2 l hl).1;have:=((n6 hb).2 l hl).1;have:=(T2 (by omega:c7 a.c l<=1) (by omega:c7 b.c l<=1)).1;omega)
 cases r<;>simp only[↓reduceIte,ae,i4,j0]
 . set d:=(a.a&&&b.nc)|||(b.a&&&a.nc)
   set zc:=(a.a|||b.a)|||(a.b&&&b.b)
   have q:d < 64^e.length:=v0 (v9 ha.ha.1) (v9 hb.ha.1);have k:zc < 64^e.length:=v0 (v0 ha.ha.1 hb.ha.1) (v9 ha.hb.1)
   have f:∀ l < e.length,c7 d l<=1/\c7 d l+c7 (a.c&&&b.c) l=c7 zc l:=by
    intro l hl;have h1:=(ha.ha.2 l hl).1;have h2:=(ha.hb.2 l hl).1;have h3:=(hb.ha.2 l hl).1;have h4:=(hb.hb.2 l hl).1;have h5:=n a ha l hl;have h6:=n b hb l hl;have u:=eS h1 h2 h3 h4 h5 h6
    have t:c7 a.nc l=1^^^(c7 a.a l|||c7 a.b l):=by
     rw[ha.hnc,ha.hc,M1,K4 _ _ hl,q1]
    have s:c7 b.nc l=1^^^(c7 b.a l|||c7 b.b l):=by
     rw[hb.hnc,hb.hc,M1,K4 _ _ hl,q1]
    have z:c7 a.c l=c7 a.a l|||c7 a.b l:=by rw[ha.hc,q1]
    have y:c7 b.c l=c7 b.a l|||c7 b.b l:=by rw[hb.hc,q1]
    simpa[d,zc,q1,w5,t,s,z,y] using u
   have i:=m5 e.length pz d m q (fun l hl=>by
    have:=g l hl;have:=(f l hl).1;omega)
   have h:=m5 e.length (pz+(a.c&&&b.c)) zc j.1 k (fun l hl=>by
    rw[j.2 l hl];have:=g l hl;have:=(f l hl).1;have:=(f l hl).2;omega)
   exact Gr e.length _ _ i.1 h.1 (fun l hl=>by
    change c7 (pz - d) l=c7 (pz+(a.c&&&b.c) - zc) l;rw[i.2 l hl,h.2 l hl,j.2 l hl];have:=g l hl;have:=(f l hl).1;have:=(f l hl).2;omega)
 . set d:=(a.b&&&b.nc)|||(b.b&&&a.nc)
   set zc:=(a.a&&&b.a)|||(a.b|||b.b)
   have q:d < 64^e.length:=v0 (v9 ha.hb.1) (v9 hb.hb.1);have k:zc < 64^e.length:=v0 (v9 ha.ha.1) (v0 ha.hb.1 hb.hb.1)
   have f:∀ l < e.length,c7 d l<=1/\c7 d l+c7 (a.c&&&b.c) l=c7 zc l:=by
    intro l hl;have h1:=(ha.ha.2 l hl).1;have h2:=(ha.hb.2 l hl).1;have h3:=(hb.ha.2 l hl).1;have h4:=(hb.hb.2 l hl).1;have h5:=n a ha l hl;have h6:=n b hb l hl;have u:=fH h1 h2 h3 h4 h5 h6
    have t:c7 a.nc l=1^^^(c7 a.a l|||c7 a.b l):=by
     rw[ha.hnc,ha.hc,M1,K4 _ _ hl,q1]
    have s:c7 b.nc l=1^^^(c7 b.a l|||c7 b.b l):=by
     rw[hb.hnc,hb.hc,M1,K4 _ _ hl,q1]
    have z:c7 a.c l=c7 a.a l|||c7 a.b l:=by rw[ha.hc,q1]
    have y:c7 b.c l=c7 b.a l|||c7 b.b l:=by rw[hb.hc,q1]
    simpa[d,zc,q1,w5,t,s,z,y] using u
   have i:=m5 e.length pz d m q (fun l hl=>by
    have:=g l hl;have:=(f l hl).1;omega)
   have h:=m5 e.length (pz+(a.c&&&b.c)) zc j.1 k (fun l hl=>by
    rw[j.2 l hl];have:=g l hl;have:=(f l hl).1;have:=(f l hl).2;omega)
   exact Gr e.length _ _ i.1 h.1 (fun l hl=>by
    change c7 (pz - d) l=c7 (pz+(a.c&&&b.c) - zc) l;rw[i.2 l hl,h.2 l hl,j.2 l hl];have:=g l hl;have:=(f l hl).1;have:=(f l hl).2;omega)
lemma cT {M:ℕ} {e:W (ℕ×ℕ)} {d:W (ℕ×ℕ)} {a b:J}
  (ha:d9 M e d a) (hb:d9 M e d b) (f:ac) :
  ∀ l < d.length,
   let za:=if f then a.a&&&b.a else a.a|||b.a
   let zb:=if f then a.b|||b.b else a.b&&&b.b
   let zc:=za|||zb
   c7 (a.c&&&b.c) l<=c7 zc l:=by
 intro l hl;have h1:=(ha.ha.2 l hl).1;have h2:=(ha.hb.2 l hl).1;have h3:=(hb.ha.2 l hl).1;have h4:=(hb.hb.2 l hl).1;rw[ha.hc,hb.hc]
 cases f<;>simp only[↓reduceIte,ae,w5,q1]
 . exact dJ h1 h2 h3 h4
 . exact dW h1 h2 h3 h4
lemma hU (M p q a b z:ℕ) (hz:z ∈ e8 M a b)
  (hd:z.testBit p≠z.testBit q) :
  a.testBit p≠a.testBit q\/b.testBit p≠b.testBit q:=by
 simp only[e8,bi,bh,bj] at hz
 rcases hz.1 with rfl | rfl<;>revert hd <;>
  simp only[ar,au] <;>
  cases a.testBit p<;>cases a.testBit q<;>cases b.testBit p<;>cases b.testBit q<;>simp
lemma iI (M p q:ℕ) (hp:M.testBit p=true) (hq:M.testBit q=true)
  (a z:ℕ) (hz:z ∈ g4 M a) (hd:z.testBit p≠z.testBit q) :
  a.testBit p≠a.testBit q:=by
 simp only[g4,bi,bj] at hz;rcases hz with ⟨rfl,_⟩;revert hd;simp only[ay,hp,hq]
 cases a.testBit p<;>cases a.testBit q<;>simp
lemma H8 (M p q a b z:ℕ) (hz:z ∈ e8 M a b)
  (hd:z.testBit p=true/\z.testBit q=false) :
  (a.testBit p=true/\a.testBit q=false)\/(b.testBit p=true/\b.testBit q=false):=by
 simp only[e8,bi,bh,bj] at hz
 rcases hz.1 with rfl | rfl<;>revert hd <;>
  simp only[ar,au] <;>
  cases a.testBit p<;>cases a.testBit q<;>cases b.testBit p<;>cases b.testBit q<;>simp
lemma gV (M p q a b z:ℕ) (hz:z ∈ e8 M a b)
  (hd:z.testBit p=false/\z.testBit q=true) :
  (a.testBit p=false/\a.testBit q=true)\/(b.testBit p=false/\b.testBit q=true):=by
 simp only[e8,bi,bh,bj] at hz
 rcases hz.1 with rfl | rfl<;>revert hd <;>
  simp only[ar,au] <;>
  cases a.testBit p<;>cases a.testBit q<;>cases b.testBit p<;>cases b.testBit q<;>simp
lemma G7 {M f:ℕ} {e:W (ℕ×ℕ)} {i:W (ℕ×ℕ)}
  (hp:∀ pq ∈ e,M.testBit pq.1=true/\f.testBit pq.1=true /\
            M.testBit pq.2=true/\f.testBit pq.2=false)
  {nu:ℕ} {zs:W ℕ} {ws:W J} (k:∀ w ∈ ws,d9 M e i w)
  (h:j2 (e8 M) (g4 M) f nu zs (ws.map J.tt).toFinset) :
  d4 true ws=2^e.length - 1:=by
 apply aw;intro r;rw[m6,ax]
 by_cases hr:r < e.length
 . simp only[hr,decide_true,bz];have g:=hp _ (cc hr);have l:f.testBit e[r].1≠f.testBit e[r].2:=by simp[g.2.1,g.2.2.2]
   obtain ⟨t,ht,hd⟩:=cL (fun w=>w.testBit e[r].1≠w.testBit e[r].2)
    l (hU M e[r].1 e[r].2) (iI M e[r].1 e[r].2 g.1 g.2.2.1) h
   obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp ht);refine ⟨w,hw,?_⟩;change w.s1.testBit r=true;rw[n2 (k w hw)];simp[hr,hd]
 . simp only[hr,decide_false]
   cases h1:ws.any (fun w=>(e7 true w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,hw,j⟩:=bz.mp h1;change w.s1.testBit r=true at j;rw[n2 (k w hw)] at j;simp[hr] at j
lemma Ak {M e:ℕ} {d:W (ℕ×ℕ)} {f:W (ℕ×ℕ)}
  (hp:∀ pq ∈ d,M.testBit pq.1=true/\e.testBit pq.1=true /\
            M.testBit pq.2=true/\e.testBit pq.2=false)
  {zs:W ℕ} {ws:W J} (i:∀ w ∈ ws,d9 M d f w)
  (h:j2 (e8 M) (g4 M) e 0 zs (ws.map J.tt).toFinset) :
  d4 false ws=2^d.length - 1:=by
 apply aw;intro r;rw[m6,ax]
 by_cases hr:r < d.length
 . simp only[hr,decide_true,bz];have j:=hp _ (cc hr);have k:e.testBit d[r].1=true/\e.testBit d[r].2=false:=⟨j.2.1,j.2.2.2⟩
   obtain ⟨t,ht,hd⟩:=cM (fun w=>w.testBit d[r].1=true/\w.testBit d[r].2=false)
    k (H8 M d[r].1 d[r].2) h
   obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp ht);refine ⟨w,hw,?_⟩;change w.s0.testBit r=true;rw[n5 (i w hw)];simp[hr,hd.1,hd.2]
 . simp only[hr,decide_false]
   cases h1:ws.any (fun w=>(e7 false w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,hw,g⟩:=bz.mp h1;change w.s0.testBit r=true at g;rw[n5 (i w hw)] at g;simp[hr] at g
lemma E4 {M e:ℕ} {d:W (ℕ×ℕ)} {g:W (ℕ×ℕ)}
  (hp:∀ pq ∈ d,M.testBit pq.1=true/\e.testBit pq.1=true /\
            M.testBit pq.2=true/\e.testBit pq.2=false)
  {k nu:ℕ} {zs:W ℕ} {ws:W J} (n:(ws.map J.tt).Nodup)
  (l:∀ w ∈ ws,d9 M d g w)
  (h:j2 (e8 M) (g4 M) e nu zs (ws.map J.tt).toFinset)
  (hle:zs.length<=k) (hc:ws.length=k+1) :
  d4 false ws=2^d.length - 1:=by
 have f:=p4 h;rw[bR n,cb,hc] at f;have j:zs.length=k:=by omega
 apply aw;intro r;rw[m6,ax]
 by_cases hr:r < d.length
 . simp only[hr,decide_true,bz];have m:=hp _ (cc hr);have o:e.testBit d[r].1=true/\e.testBit d[r].2=false:=⟨m.2.1,m.2.2.2⟩
   obtain ⟨t,ht,hd⟩:=Aj (fun w=>w.testBit d[r].1=true/\w.testBit d[r].2=false)
    o (H8 M d[r].1 d[r].2) h (by rw[bR n,cb,hc,j])
   obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp ht);refine ⟨w,hw,?_⟩;change w.s0.testBit r=true;rw[n5 (l w hw)];simp[hr,hd.1,hd.2]
 . simp only[hr,decide_false]
   cases h1:ws.any (fun w=>(e7 false w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,hw,i⟩:=bz.mp h1;change w.s0.testBit r=true at i;rw[n5 (l w hw)] at i;simp[hr] at i
lemma Z9 {M j:ℕ} {d:W (ℕ×ℕ)}
  (hp:∀ pq ∈ d,M.testBit pq.1=true/\j.testBit pq.1=true /\
            M.testBit pq.2=true/\j.testBit pq.2=false) :
  ∀ (zs:W ℕ) (nu:ℕ) (s:ad ℕ),j2 (e8 M) (g4 M) j nu zs s->s.card=zs.length ->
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
  . have q:z ∉ e:=fun hm=>y (hs ▸ bw _ hm);have l:=p4 t;rw[bv q] at l;have hs':s=insert a (insert b e):=by rw[hs];ext x;simp
    by_cases m:a ∈ e\/b ∈ e
    . have hrc:e.card >= zs.length:=by
       rw[hs'] at hc;simp only[bg] at hc;rcases m with ha' | hb'
       . rw[BK,AH ha'] at hc;have:=ct b e;omega
       . rw[AH hb'] at hc;have:=ct a e;omega
      have k:(insert z e).card=zs.length+1:=by
       rw[bv q];omega
      refine ⟨s,∅,de _,AV _,AI _,fun r hr=>?_⟩;have o:=hp _ (cc hr)
      obtain ⟨w,hw,hd⟩:=Aj (fun w=>w.testBit d[r].1=true/\w.testBit d[r].2=false)
       ⟨o.2.1,o.2.2.2⟩ (H8 M d[r].1 d[r].2) t k
      rcases bh.mp hw with rfl | hw'
      . rcases H8 M d[r].1 d[r].2 a b w hz hd with h1 | h2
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
            . subst v;rcases H8 M d[r].1 d[r].2 a b w hz z2 with h1 | h2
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
              . subst v;rcases gV M d[r].1 d[r].2 a b w hz z1 with h1 | h2
                . exact inr ⟨a,by simp,h1⟩
                . exact inr ⟨b,by simp,h2⟩
              . exact inr ⟨w,by simp[v,hw],z1⟩
        . have g:R' ⊆ e:=fun u hu=>(bh.mp (hR' hu)).resolve_left (fun he=>zb (he ▸ hu));have f:S' ⊆ e:=fun u hu=>(bh.mp (hS' hu)).resolve_left (fun he=>za (he ▸ hu));exact ⟨R',S',g.trans (fun u hu=>hs' ▸ by simp[hu]),f.trans (fun u hu=>hs' ▸ by simp[hu]),n,z0⟩
  . have q:z ∉ e:=fun hm=>y (hs ▸ bw _ hm);have l:=p4 t;rw[bv q] at l;have hs':s=insert a e:=by rw[hs];ext x;simp
    have i:a ∉ e:=by
     intro hm;rw[hs',AH hm] at hc;simp only[bg] at hc;omega
    have zk:s.card=e.card+1:=by rw[hs',bv i]
    have k:(insert z e).card=zs.length+1:=by
     rw[bv q];simp only[bg] at hc;omega
    have zi:z=M^^^a:=bj.mp (bi.mp hz).1
    refine ⟨e,{a},fun u hu=>hs' ▸ by simp[hu],Finset.singleton_subset_iff.mpr (hs' ▸ by simp),
     Finset.disjoint_singleton_right.mpr i,fun r hr=>?_⟩
    have o:=hp _ (cc hr)
    obtain ⟨w,hw,hd⟩:=Aj (fun w=>w.testBit d[r].1=true/\w.testBit d[r].2=false)
     ⟨o.2.1,o.2.2.2⟩ (H8 M d[r].1 d[r].2) t k
    rcases bh.mp hw with rfl | hw'
    . right;refine ⟨a,dd _,?_⟩;rw[zi,ay,ay,o.1,o.2.2.1] at hd
      cases ha1:a.testBit d[r].1<;>cases ha2:a.testBit d[r].2<;>simp_all
    . exact inl ⟨w,hw',hd⟩
lemma Gk {M:ℕ} {e:W (ℕ×ℕ)} {z1:W (ℕ×ℕ)}
  (ws:W J) (h:∀ w ∈ ws,d9 M e z1 w)
  (R S:ad ℕ)
  (hR:R ⊆ (ws.map J.tt).toFinset) (hS:S ⊆ (ws.map J.tt).toFinset) (q:Disjoint R S)
  (z:∀ r (hr:r < e.length),
   (∃ u ∈ R,u.testBit e[r].1=true/\u.testBit e[r].2=false) \/
   (∃ u ∈ S,u.testBit e[r].1=false/\u.testBit e[r].2=true)) :
  m0 (2^e.length - 1) ws=true:=by
 rw[L9,ah]
 set z0:=2^e.length - 1
 set d:=z0^^^e4 ws
 have y:∀ w ∈ ws,land d w.s0≠0->w.tt ∈ R:=by
  intro w hw o
  have z2:∃ r,(d&&&w.s0).testBit r=true:=by
   by_contra v;push Not at v;apply o;apply aw;intro r;have h0:(d&&&w.s0).testBit r=false:=by cases hb:(d&&&w.s0).testBit r with | false=>rfl | true=>exact absurd hb (v r)
   rw[i4,cp,h0]
  obtain ⟨r,f⟩:=z2;rw[ar,ah] at f;have l:=f.2;rw[n5 (h w hw)] at l;split_ifs at l with hr;rw[ah,cj] at l;have j:w.s1.testBit r=true:=by rw[n2 (h w hw)];simp[hr,l.1,l.2]
  have k:(e4 ws).testBit r=false:=by
   have ho:=f.1;simp only[d,z0,ay,ax,hr,decide_true] at ho
   cases hd:(e4 ws).testBit r<;>simp[hd] at ho ⊢
  rcases z r hr with ⟨u,hu,g,i⟩ | ⟨u,hu,g,i⟩
  . obtain ⟨w',hw',rfl⟩:=az.mp (aF.mp (hR hu));have hw'_s1:w'.s1.testBit r=true:=by rw[n2 (h w' hw')];simp[hr,g,i]
    have p:=K5 ws r k w hw w' hw' j hw'_s1;exact p ▸ hu
  . exfalso;obtain ⟨w',hw',rfl⟩:=az.mp (aF.mp (hS hu));have hw'_s1:w'.s1.testBit r=true:=by rw[n2 (h w' hw')];simp[hr,g,i]
    have p:=K5 ws r k w hw w' hw' j hw'_s1;rw[<- p,l.1] at g;cases g
 have x:∀ w ∈ ws,land d w.a0≠0->w.tt ∈ S:=by
  intro w hw o
  have z2:∃ r,(d&&&w.a0).testBit r=true:=by
   by_contra v;push Not at v;apply o;apply aw;intro r;have h0:(d&&&w.a0).testBit r=false:=by cases hb:(d&&&w.a0).testBit r with | false=>rfl | true=>exact absurd hb (v r)
   rw[i4,cp,h0]
  obtain ⟨r,f⟩:=z2;rw[ar,ah] at f;have m:=f.2;rw[x9 (h w hw)] at m;split_ifs at m with hr;rw[ah,cj] at m;have j:w.s1.testBit r=true:=by rw[n2 (h w hw)];simp[hr,m.1,m.2]
  have k:(e4 ws).testBit r=false:=by
   have ho:=f.1;simp only[d,z0,ay,ax,hr,decide_true] at ho
   cases hd:(e4 ws).testBit r<;>simp[hd] at ho ⊢
  rcases z r hr with ⟨u,hu,g,i⟩ | ⟨u,hu,g,i⟩
  . exfalso;obtain ⟨w',hw',rfl⟩:=az.mp (aF.mp (hR hu));have hw'_s1:w'.s1.testBit r=true:=by rw[n2 (h w' hw')];simp[hr,g,i]
    have p:=K5 ws r k w hw w' hw' j hw'_s1;rw[<- p,m.1] at g;cases g
  . obtain ⟨w',hw',rfl⟩:=az.mp (aF.mp (hS hu));have hw'_s1:w'.s1.testBit r=true:=by rw[n2 (h w' hw')];simp[hr,g,i]
    have p:=K5 ws r k w hw w' hw' j hw'_s1;exact p ▸ hu
 constructor
 . rw[bt];intro w hw;unfold n1;rw[af]
   by_cases h1:land d w.s0=0
   . exact inl (beq_eq.mpr h1)
   . right;apply beq_eq.mpr;by_contra h2;exact cz.mp q (y w hw h1) (x w hw h2)
 . rw[beq_eq];apply aw;intro r;rw[eA,ax]
   by_cases hr:r < e.length
   . simp only[hr,decide_true,bz];rcases z r hr with ⟨u,hu,g,i⟩ | ⟨u,hu,g,i⟩
     . obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp (hR hu));refine ⟨w,hw,?_⟩
       have s:beq (land d w.a0) 0=true:=beq_eq.mpr (by
        by_contra o;exact cz.mp q hu (x w hw o))
       unfold z3;simp only[s,↓reduceIte]
       by_cases t:beq (land d w.s0) 0=true
       . simp only[t,↓reduceIte];rw[n2 (h w hw)];simp[hr,g,i]
       . simp only[t,ae,↓reduceIte];rw[n5 (h w hw)];simp[hr,g,i]
     . obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp (hS hu));refine ⟨w,hw,?_⟩
       have t:beq (land d w.s0) 0=true:=beq_eq.mpr (by
        by_contra o;exact Finset.disjoint_right.mp q hu (y w hw o))
       unfold z3;simp only[t,↓reduceIte]
       by_cases s:beq (land d w.a0) 0=true
       . simp only[s,↓reduceIte];rw[n2 (h w hw)];simp[hr,g,i]
       . simp only[s,ae,↓reduceIte];rw[x9 (h w hw)];simp[hr,g,i]
   . simp only[hr,decide_false]
     cases ha:ws.any (fun w=>(z3 d w).testBit r)
     . rfl
     . exfalso;obtain ⟨w,hw,n⟩:=bz.mp ha;unfold z3 at n;split_ifs at n
       . rw[n2 (h w hw)] at n;simp[hr] at n
       . rw[x9 (h w hw)] at n;simp[hr] at n
       . rw[n5 (h w hw)] at n;simp[hr] at n
lemma Ah {M d:ℕ} {f:W (ℕ×ℕ)} {l:W (ℕ×ℕ)}
  (hp:∀ pq ∈ f,M.testBit pq.1=true/\d.testBit pq.1=true /\
            M.testBit pq.2=true/\d.testBit pq.2=false)
  {k nu:ℕ} {zs:W ℕ} {ws:W J} (m:(ws.map J.tt).Nodup)
  (j:∀ w ∈ ws,d9 M f l w)
  (h:j2 (e8 M) (g4 M) d nu zs (ws.map J.tt).toFinset)
  (hle:zs.length<=k) (hc:ws.length=k) :
  m0 (2^f.length - 1) ws=true:=by
 have g:=p4 h;rw[bR m,cb,hc] at g
 by_cases htight:zs.length+1=k
 . have o:=E4 hp m j h (CE _) (by omega);refine Gk ws j (ws.map J.tt).toFinset ∅ (de _) (AV _) (AI _) (fun r hr=>?_);left;have i:=congrArg (fun x=>x.testBit r) o;rw[m6,ax] at i;simp only[hr,decide_true,bz] at i;obtain ⟨w,hw,e⟩:=i;change w.s0.testBit r=true at e;rw[n5 (j w hw)] at e;simp only[hr,↓reduceDIte,ah,cj] at e;exact ⟨w.tt,aF.mpr (az.mpr ⟨w,hw,rfl⟩),e.1,e.2⟩
 . have p:zs.length=k:=by omega
   obtain ⟨R,S,hR,hS,n,q⟩ :=
    Z9 hp zs nu (ws.map J.tt).toFinset h (by rw[bR m,cb,hc,p])
   exact Gk ws j R S hR hS n q
lemma eB {M j:ℕ} {d:W (ℕ×ℕ)} {p:W (ℕ×ℕ)}
  (hp:∀ pq ∈ d,M.testBit pq.1=true/\j.testBit pq.1=true /\
            M.testBit pq.2=true/\j.testBit pq.2=false)
  {k nu:ℕ} {zs:W ℕ} {nw:J} {r:W J} (z0:((nw::r).map J.tt).Nodup)
  (s:∀ w ∈ nw::r,d9 M d p w)
  (h:j2 (e8 M) (g4 M) j nu zs ((nw::r).map J.tt).toFinset)
  (hle:zs.length<=k) (hc:(nw::r).length=k) :
  (beq (lor (d4 true r) nw.s0) (2^d.length - 1) ||
   beq (lor (d4 true r) nw.a0) (2^d.length - 1))=true:=by
 have o:=p4 h;rw[bR z0,cb,hc] at o
 have t:∃ R S:ad ℕ,R ⊆ ((nw::r).map J.tt).toFinset/\S ⊆ ((nw::r).map J.tt).toFinset/\Disjoint R S /\
   ∀ i (hi:i < d.length),
    (∃ u ∈ R,u.testBit d[i].1=true/\u.testBit d[i].2=false) \/
    (∃ u ∈ S,u.testBit d[i].1=false/\u.testBit d[i].2=true):=by
  by_cases htight:zs.length+1=k
  . have z2:=E4 hp z0 s h (CE _) (by omega);refine ⟨((nw::r).map J.tt).toFinset,∅,de _,AV _,AI _,fun i hi=>?_⟩;left;have q:=congrArg (fun x=>x.testBit i) z2;rw[m6,ax] at q;simp only[hi,decide_true,bz] at q;obtain ⟨w,hw,n⟩:=q;change w.s0.testBit i=true at n;rw[n5 (s w hw)] at n;simp only[hi,↓reduceDIte,ah,cj] at n;exact ⟨w.tt,aF.mpr (az.mpr ⟨w,hw,rfl⟩),n.1,n.2⟩
  . exact Z9 hp zs nu _ h (by rw[bR z0,cb,hc];omega)
 obtain ⟨R,S,hR,hS,z1,z⟩:=t;have e:=s nw (by simp);have g:∀ w ∈ r,d9 M d p w:=fun w hw=>s w (by simp[hw])
 have y:∀ i,d.length<=i->(d4 true r).testBit i=false:=fun i hi=>by
  rw[m6];simp only[AO];intro w hw;change ¬ w.s1.testBit i=true;rw[n2 (g w hw)];simp[show ¬ i < d.length by omega]
 rw[af,beq_eq,beq_eq]
 by_cases v:nw.tt ∈ R
 . left;apply aw;intro i;rw[j0,au,ax]
   by_cases hi:i < d.length
   . simp only[hi,decide_true,af];rcases z i hi with ⟨u,hu,m,l⟩ | ⟨u,hu,m,l⟩
     . obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp (hR hu));rcases aN.mp hw with rfl | f
       . right;rw[n5 e];simp[hi,m,l]
       . left;rw[m6,bz];refine ⟨w,f,?_⟩;change w.s1.testBit i=true;rw[n2 (g w f)];simp[hi,m,l]
     . obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp (hS hu));rcases aN.mp hw with rfl | f
       . exact absurd hu (cz.mp z1 v)
       . left;rw[m6,bz];refine ⟨w,f,?_⟩;change w.s1.testBit i=true;rw[n2 (g w f)];simp[hi,m,l]
   . simp only[hi,decide_false,y i (cy hi),ao];rw[n5 e];simp[hi]
 . right;apply aw;intro i;rw[j0,au,ax]
   by_cases hi:i < d.length
   . simp only[hi,decide_true,af];rcases z i hi with ⟨u,hu,m,l⟩ | ⟨u,hu,m,l⟩
     . obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp (hR hu));rcases aN.mp hw with rfl | f
       . exact absurd hu v
       . left;rw[m6,bz];refine ⟨w,f,?_⟩;change w.s1.testBit i=true;rw[n2 (g w f)];simp[hi,m,l]
     . obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp (hS hu));rcases aN.mp hw with rfl | f
       . right;rw[x9 e];simp[hi,m,l]
       . left;rw[m6,bz];refine ⟨w,f,?_⟩;change w.s1.testBit i=true;rw[n2 (g w f)];simp[hi,m,l]
   . simp only[hi,decide_false,y i (cy hi),ao];rw[x9 e];simp[hi]
lemma Gy {M j:ℕ} {d:W (ℕ×ℕ)} {s:W (ℕ×ℕ)}
  (hp:∀ pq ∈ d,M.testBit pq.1=true/\j.testBit pq.1=true /\
            M.testBit pq.2=true/\j.testBit pq.2=false)
  {k nu:ℕ} {zs:W ℕ} {nw kw:J} {r:W J} (z2:((nw::kw::r).map J.tt).Nodup)
  (v:∀ w ∈ nw::kw::r,d9 M d s w)
  (h:j2 (e8 M) (g4 M) j nu zs ((nw::kw::r).map J.tt).toFinset)
  (hle:zs.length<=k) (hc:(nw::kw::r).length=k) :
  C9 (2^d.length - 1) (d4 true r) nw.s0 nw.a0 kw.s0 kw.a0=true:=by
 have q:=p4 h;rw[bR z2,cb,hc] at q
 have z:∃ R S:ad ℕ,R ⊆ ((nw::kw::r).map J.tt).toFinset/\S ⊆ ((nw::kw::r).map J.tt).toFinset/\Disjoint R S /\
   ∀ i (hi:i < d.length),
    (∃ u ∈ R,u.testBit d[i].1=true/\u.testBit d[i].2=false) \/
    (∃ u ∈ S,u.testBit d[i].1=false/\u.testBit d[i].2=true):=by
  by_cases htight:zs.length+1=k
  . have za:=E4 hp z2 v h (CE _) (by omega);refine ⟨((nw::kw::r).map J.tt).toFinset,∅,de _,AV _,AI _,fun i hi=>?_⟩;left;have y:=congrArg (fun x=>x.testBit i) za;rw[m6,ax] at y;simp only[hi,decide_true,bz] at y;obtain ⟨w,hw,m⟩:=y;change w.s0.testBit i=true at m;rw[n5 (v w hw)] at m;simp only[hi,↓reduceDIte,ah,cj] at m;exact ⟨w.tt,aF.mpr (az.mpr ⟨w,hw,rfl⟩),m.1,m.2⟩
  . exact Z9 hp zs nu _ h (by rw[bR z2,cb,hc];omega)
 obtain ⟨R,S,hR,hS,l,zc⟩:=z;have e:=v nw (by simp);have f:=v kw (by simp);have n:∀ w ∈ r,d9 M d s w:=fun w hw=>v w (by simp[hw])
 have zb:∀ i,d.length<=i->(d4 true r).testBit i=false:=fun i hi=>by
  rw[m6];simp only[AO];intro w hw;change ¬ w.s1.testBit i=true;rw[n2 (n w hw)];simp[show ¬ i < d.length by omega]
 have g:∀ (b1 b2:ac),
   (b1=true->nw.tt ∉ S)->(b1=false->nw.tt ∉ R) ->
   (b2=true->kw.tt ∉ S)->(b2=false->kw.tt ∉ R) ->
   lor (lor (d4 true r) (if b1 then nw.s0 else nw.a0)) (if b2 then kw.s0 else kw.a0)=2^d.length - 1:=by
  intro b1 b2 zd ze zf zg;apply aw;intro i;rw[j0,j0,au,au,ax]
  by_cases hi:i < d.length
  . simp only[hi,decide_true,af];rcases zc i hi with ⟨u,hu,p,o⟩ | ⟨u,hu,p,o⟩
    . obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp (hR hu));rcases aN.mp hw with rfl | hw'
      . cases b1;· exact absurd hu (ze rfl)
        . left;right;simp only[↓reduceIte];rw[n5 e];simp[hi,p,o]
      . rcases aN.mp hw' with rfl | t
        . cases b2;· exact absurd hu (zg rfl)
          . right;simp only[↓reduceIte];rw[n5 f];simp[hi,p,o]
        . left;left;rw[m6,bz];refine ⟨w,t,?_⟩;change w.s1.testBit i=true;rw[n2 (n w t)];simp[hi,p,o]
    . obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp (hS hu));rcases aN.mp hw with rfl | hw'
      . cases b1;· left;right;simp only[↓reduceIte,ae];rw[x9 e];simp[hi,p,o]
        . exact absurd hu (zd rfl)
      . rcases aN.mp hw' with rfl | t
        . cases b2;· right;simp only[↓reduceIte,ae];rw[x9 f];simp[hi,p,o]
          . exact absurd hu (zf rfl)
        . left;left;rw[m6,bz];refine ⟨w,t,?_⟩;change w.s1.testBit i=true;rw[n2 (n w t)];simp[hi,p,o]
  . simp only[hi,decide_false,zb i (cy hi),ao]
    cases b1<;>cases b2<;>simp only[↓reduceIte,ae]
    . rw[x9 e,x9 f];simp[hi]
    . rw[x9 e,n5 f];simp[hi]
    . rw[n5 e,x9 f];simp[hi]
    . rw[n5 e,n5 f];simp[hi]
 unfold C9;simp only[e9,af,beq_eq]
 by_cases z0:nw.tt ∈ R<;>by_cases z1:kw.tt ∈ R
 . left;exact g true true (fun _=>cz.mp l z0) (by simp) (fun _=>cz.mp l z1) (by simp)
 . right;left;exact g true false (fun _=>cz.mp l z0) (by simp) (by simp) (fun _=>z1)
 . right;right;left;exact g false true (by simp) (fun _=>z0) (fun _=>cz.mp l z1) (by simp)
 . right;right;right;exact g false false (by simp) (fun _=>z0) (by simp) (fun _=>z1)
lemma Al {M d:ℕ} {nb:ac} {zs:W ℕ} {ws:W J}
  (j:(ws.map J.tt).Nodup)
  (h:j2 (e8 M) (g4 M) d nb.toNat zs (ws.map J.tt).toFinset) (s:zs.length<=1) :
  x0 nb d (M^^^d) ws=true:=by
 cases zs with
 | nil =>
  obtain ⟨a,rfl,ha⟩:=Q7 j h;simp[x0,ha]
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
     simp only[e8,bi,bh,bj] at hz;rcases q with ⟨h1,h2⟩ | ⟨h1,h2⟩
     . rcases hz.1 with he | he<;>simp[x0,e9,h1,h2,<- he]
     . rcases hz.1 with he | he
       . simp only[x0,e9,af,beq_eq,i4];left;rw[h1,h2,bo,<- he]
       . simp only[x0,e9,af,beq_eq,j0];right;rw[h1,h2,bl,<- he]
  . cases nb with
    | false=>simp at n
    | true =>
     change insert z e={d} at f;have k:z ∉ e:=fun hm=>i (hs ▸ bw _ hm)
     have m:e=∅:=by
      have hc:=congrArg CU f;rw[bv k,cd] at hc;exact Finset.card_eq_zero.mp (by omega)
     subst m;have l:z=d:=AQ (by simpa using f);subst l;have hs':(ws.map J.tt).toFinset={a}:=by simpa using hs
     obtain ⟨x,rfl,hx⟩:=Q7 j hs';simp only[g4,bi,bj] at hz
     have t:a=M^^^z:=by
      have:=congrArg (M^^^·) hz.1;simpa[<- BR] using this.symm
     simp[x0,e9,hx,t]
lemma Gt {M e:ℕ} {nb:ac} {zs:W ℕ} {ws:W J}
  (xd:(ws.map J.tt).Nodup) (zu:∀ w ∈ ws,w.tt&&&M=w.tt) (xb:e≠0) (xa:e≠M)
  (h:j2 (e8 M) (g4 M) e nb.toNat zs (ws.map J.tt).toFinset) (hle:zs.length<=2) :
  A7 nb M e (M^^^e) ws=true:=by
 have j:∀ a:ℕ,a&&&M=a->(M^^^a)&&&a=0/\(M^^^a)|||a=M:=by
  intro a ha;constructor
  . apply aw;intro r;have hr:=congrArg (fun n=>n.testBit r) ha;simp only[ar,ay,cp] at hr ⊢;revert hr;cases M.testBit r<;>cases a.testBit r<;>simp
  . apply aw;intro r;have hr:=congrArg (fun n=>n.testBit r) ha;simp only[ar,au,ay] at hr ⊢;revert hr;cases M.testBit r<;>cases a.testBit r<;>simp
 by_cases h1:zs.length<=1
 . have zw:=Al xd h h1
   cases ws with
   | nil=>simp[x0] at zw
   | cons a t =>
    cases t with
    | nil=>simpa[A7,x0] using zw
    | cons b t2 =>
     cases t2 with
     | nil =>
      simp only[x0,e9,af,beq_eq] at zw;simp only[A7,e9,af,beq_eq];rcases zw with h | h
      . right;right;left;exact h
      . right;right;right;left;exact h
     | cons _ _=>simp[x0] at zw
 . have zy:zs.length=2:=by omega
   have ze:=p4 h;rw[bR xd,cb,zy] at ze
   match zs,zy with
   | [z1,z2],_ =>
    have xv:∃ za o s1 g9,
      za.toNat+o.toNat<=nb.toNat /\
      t1 (e8 M) (g4 M) za (ws.map J.tt).toFinset z1 s1 /\
      t1 (e8 M) (g4 M) o s1 z2 g9/\g9={e}:=by
     rcases h with ⟨s1,⟨hs1,⟨g9,⟨zj,zd⟩ | ⟨xu,zj,zd⟩⟩⟩ | ⟨xw,hs1,⟨g9,⟨zj,zd⟩ | ⟨xu,zj,zd⟩⟩⟩⟩
     . exact ⟨false,false,s1,g9,by simp,hs1,zj,zd⟩
     . exact ⟨false,true,s1,g9,by simp;omega,hs1,zj,zd⟩
     . exact ⟨true,false,s1,g9,by simp;omega,hs1,zj,zd⟩
     . exact ⟨true,true,s1,g9,by cases nb<;>simp at xw xu,hs1,zj,zd⟩
    obtain ⟨za,o,s1,g9,zh,⟨A1,d,z,xk,hs0,rfl⟩,⟨A2,zr,s,xj,hs1,rfl⟩,zd⟩:=xv;have xr:z2 ∉ zr:=fun hm=>xj (hs1 ▸ bw _ hm)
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
       simp only[A7,e9,af,beq_eq,i4,j0];rcases zn with rfl | rfl<;>rcases hw with rfl | rfl<;>rcases zi with h | h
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
        simp only[A7,e9,af,beq_eq,i4,j0,u6];rcases zn with he | he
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
        simp only[A7,e9,af,beq_eq,i4,j0,u6];rcases xp with rfl | rfl<;>rcases hw with rfl | rfl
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
       simp only[e8,bi,bh,bj] at zc l
       have zi:e=z1&&&c\/e=z1|||c:=by
        rcases m with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        . exact l.1
        . rcases l.1 with h | h
          . left;rw[h,bo]
          . right;rw[h,bl]
       simp only[A7,e9,af,beq_eq,i4,j0]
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
def i2 (ws:W J) (l:ℕ):ℕ:=(ws.map fun w=>c7 w.c l).sum
lemma dB {M:ℕ} {e:W (ℕ×ℕ)} {d:W (ℕ×ℕ)}
  {ws:W J} (k:(ws.map J.tt).Nodup) (i:∀ w ∈ ws,d9 M e d w)
  {l:ℕ} (hl:l < d.length) :
  i2 ws l<=((ws.map J.tt).toFinset.filter (fun t=>g3 (d.getD l (0,0)).1 t=true)).card:=by
 induction ws with
 | nil=>simp[i2]
 | cons w f ih =>
  have hnd':=bf.mp k;have g:=i w (by simp);have h:∀ x ∈ f,d9 M e d x:=fun x hx=>i x (ch _ hx);have iht:=ih hnd'.2 h;have ⟨hc1,m⟩:=(n6 g).2 l hl;simp only[i2,bL,da,AE,AP]
  have j:w.tt ∉ (f.map J.tt).toFinset.filter (fun t=>g3 (d.getD l (0,0)).1 t=true) :=
   fun hm=>hnd'.1 (aF.mp (bi.mp hm).1)
  by_cases hf:g3 (d.getD l (0,0)).1 w.tt=true
  . simp only[hf,↓reduceIte,bv j];unfold i2 at iht;omega
  . have n:c7 w.c l=0:=by
     by_contra hne;exact hf (m (by omega))
    simp only[hf,n,Nat.zero_add];exact iht
def t4 (f:ℕ->ad ℕ) (d:W (ℕ×ℕ)) (k nu pz:ℕ) (ws:W J):Prop :=
 pz < 64^d.length /\
 ∀ l < d.length,
  let e:=(d.getD l (0,0)).1
  let lb_l:=(d.getD l (0,0)).2
  c7 pz l<=62 /\
  ∃ u un:ℕ,∃ av:ad ℕ,
   un+nu<=1 /\
   n4 (e8 e) (g4 e) u un (f e) av /\
   (∀ w ∈ ws,k6 e av (w.tt&&&e)) /\
   c7 pz l+lb_l+i2 ws l=32+u+k
lemma dM {d:ℕ->ad ℕ} {e:W (ℕ×ℕ)} {k f nu2 pz:ℕ} {ws:W J}
  (h:t4 d e k nu2 pz ws) (hle:f<=nu2) :
  t4 d e k f pz ws:=by
 refine ⟨h.1,fun l hl=>?_⟩;obtain ⟨j,u,un,av,hun,hr,i,g⟩:=h.2 l hl;exact ⟨j,u,un,av,by omega,hr,i,g⟩
lemma G9 {M e:ℕ} {avM_fn:ℕ->ad ℕ} {n:W (ℕ×ℕ)} {d:W (ℕ×ℕ)}
  (s:∀ p ∈ d,p.1&&&M=p.1/\e&&&p.1≠0/\e&&&p.1≠p.1 /\
   1<=p.2/\¬ l5 (e8 p.1) (g4 p.1) (e&&&p.1) (p.2 - 1) 1 (avM_fn p.1))
  {k nu pz:ℕ} {zs:W ℕ} {ws:W J}
  (z2:(ws.map J.tt).Nodup) (y:∀ w ∈ ws,d9 M n d w)
  (j:t4 avM_fn d k nu pz ws)
  (z0:j2 (e8 M) (g4 M) e nu zs (ws.map J.tt).toFinset) (hle:zs.length<=k) :
  pz&&&f8 d.length=f8 d.length:=by
 rw[w3 d.length pz j.1];intro l hl
 have v:d.getD l (0,0) ∈ d:=by
  rw[cw,cx hl];exact cc hl
 obtain ⟨f,q,o,hlb1,z1⟩:=s _ v;obtain ⟨_,u,un,av,z,r,h,heq⟩:=j.2 l hl
 have i:∀ t ∈ (ws.map J.tt).toFinset,k6 (d.getD l (0,0)).1 av (t&&&(d.getD l (0,0)).1):=by
  intro t ht;obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp ht);exact h w hw
 obtain ⟨m,hm_le,x⟩:=Fz f q o zs nu (ws.map J.tt).toFinset av z0 i;have g:=Gx r x
 have hge_lb:(d.getD l (0,0)).2<=u+m:=by
  by_contra hlt;exact z1 (S3 g (by omega) z)
 have hfc:=dB z2 y hl;omega
lemma cW {k m i:ℕ} {d:ac} {g sz ls pz:ℕ} {ws l:W J} {a b:J} :
  ∀ (l1 j:W J) (e:ℕ) (f:W J) (c:i9),
   (c ∈ k7 k m i d g sz ls pz ws a b (e7 d a) (e7 d b)
      (lor e (d4 d l1)) (e5 l (l1.reverse++j) f) f false \/
    c ∈ k7 k m i d g sz ls pz ws a b (e7 d a) (e7 d b)
      (lor e (d4 d l1)) (e5 l (l1.reverse++j) f) f true) ->
   c ∈ k9 k m i d g sz ls pz ws a (e7 d a) l (l1++(b::f)) j e:=by
 intro l1;induction l1 with
 | nil =>
  intro j e f c hc;simp only[cq,k9,bp,BW,C3,j0,cs] at hc ⊢;rcases hc with h | h
  . exact inl (inl h)
  . exact inl (inr h)
 | cons y ys ih =>
  intro j e f c hc;simp only[ci,k9,bp];right;apply ih (y::j) (lor e (e7 d y)) f c;simpa[be,bd,o7,j0,bk] using hc
lemma cX {j k h:ℕ} {d:ac} {g sz ls pz:ℕ} {ws:W J} {a b:J} :
  ∀ (l0 i:W J) (e:ℕ) (l1 f:W J) (c:i9),
   (c ∈ k7 j k h d g sz ls pz ws a b (e7 d a) (e7 d b)
      (lor (lor e (d4 d l0)) (d4 d l1)) (e5 (l0.reverse++i) l1.reverse f) f false \/
    c ∈ k7 j k h d g sz ls pz ws a b (e7 d a) (e7 d b)
      (lor (lor e (d4 d l0)) (d4 d l1)) (e5 (l0.reverse++i) l1.reverse f) f true) ->
   c ∈ i7 j k h d g sz ls pz ws (l0++(a::(l1++(b::f)))) i e:=by
 intro l0;induction l0 with
 | nil =>
  intro i e l1 f c hc;simp only[cq,i7,bp,BW,C3,j0,cs] at hc ⊢;left;exact cW l1 [] e f c (by simpa using hc)
 | cons y ys ih =>
  intro i e l1 f c hc;simp only[ci,i7,bp];right;apply ih (y::i) (lor e (e7 d y)) l1 f c;simpa[be,bd,o7,j0,bk] using hc
lemma eG {i j g:ℕ} {f sz ls pz:ℕ} {ws:W J} {a:J} :
  ∀ (l0 h:W J) (d:ℕ) (e:W J) (c:i9),
   c ∈ H6 i j g f sz ls pz ws a (lor d (d4 false l0)) ((l0.reverse++h).reverse++e) e ->
   c ∈ x3 i j g f sz ls pz ws (l0++(a::e)) h d:=by
 intro l0;induction l0 with
 | nil =>
  intro h d e c hc;simp only[cq,x3,bp,BW,C3,j0,cs] at hc ⊢;left;exact hc
 | cons y ys ih =>
  intro h d e c hc;simp only[ci,x3,bp];right;apply ih (y::h) (lor d y.s0) e c;simpa[be,bd,o7,e7,j0,bk] using hc
lemma Hh {l1 l2:W J} (hp:l1.Perm l2) (l:ℕ):i2 l1 l=i2 l2 l :=
 (hp.map _).sum_eq
lemma cK {M:ℕ} {y:ℕ->ad ℕ} {zh:W (ℕ×ℕ)} {e:W (ℕ×ℕ)}
  {k nu pz:ℕ} {ws r:W J} {a b nw:J} (m:ac)
  (j:d9 M zh e a) (n:d9 M zh e b)
  (s:nw.tt=if m then a.tt|||b.tt else a.tt&&&b.tt)
  (zd:nw.c=(if m then a.a&&&b.a else a.a|||b.a)|||(if m then a.b|||b.b else a.b&&&b.b))
  (zq:nw.tt ∈ e8 M a.tt b.tt)
  (v:ws.Perm (a::b::r))
  (ze:t4 y e (k+1) nu pz ws)
  (zl:∀ l < e.length,32<=c7 pz l)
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
  t4 y e k nu pz' xb /\
  (z0 < 64^e.length/\∀ l < e.length,c7 z0 l<=62 /\
   c7 z0 l+c7 nw.c l=c7 pz l+c7 (a.c&&&b.c) l):=by
 have g:=n6 j;have h:=n6 n;have zn:a.c&&&b.c < 64^e.length:=v9 g.1
 have zp:nw.c < 64^e.length:=by
  rw[zd];cases m<;>simp only[↓reduceIte,ae]
  . exact v0 (v0 j.ha.1 n.ha.1) (v9 j.hb.1)
  . exact v0 (v9 j.ha.1) (v0 j.hb.1 n.hb.1)
 have z:∀ l < e.length,c7 nw.c l<=1:=by
  intro l hl;rw[zd];have h1:=(j.ha.2 l hl).1;have h2:=(j.hb.2 l hl).1;have h3:=(n.ha.2 l hl).1;have h4:=(n.hb.2 l hl).1
  cases m<;>simp only[↓reduceIte,ae,w5,q1]
  . exact eM h1 h2 h3 h4
  . exact eR h1 h2 h3 h4
 have zg:∀ l < e.length,c7 (a.c&&&b.c) l<=1:=by
  intro l hl;rw[w5];have h1:=(g.2 l hl).1;have h2:=(h.2 l hl).1;exact (T2 h1 h2).1
 have zm:=Ag e.length pz (a.c&&&b.c) ze.1 zn (fun l hl=>by
  have:=(ze.2 l hl).1;have:=zg l hl;omega)
 have o:=m5 e.length (pz+(a.c&&&b.c)) nw.c zm.1 zp (fun l hl=>by
  rw[zm.2 l hl];have:=zl l hl;have:=z l hl;omega)
 have xa:=cT j n m
 have d:∀ l < e.length,c7 ((pz+(a.c&&&b.c)) - nw.c) l<=62 /\
   31<=c7 ((pz+(a.c&&&b.c)) - nw.c) l /\
   c7 ((pz+(a.c&&&b.c)) - nw.c) l+c7 nw.c l=c7 pz l+c7 (a.c&&&b.c) l:=by
  intro l hl;rw[o.2 l hl,zm.2 l hl];have zw:=(ze.2 l hl).1;have h32:=zl l hl;have hcz:=z l hl;have hle_cz:c7 (a.c&&&b.c) l<=c7 nw.c l:=by rw[zd];exact xa l hl
  omega
 have i:∀ l (hl:l < e.length),
   let zo:=(e.getD l (0,0)).1;let lb_l:=(e.getD l (0,0)).2
   ∃ u' un':ℕ,∃ av':ad ℕ,
    un'+nu<=1 /\
    n4 (e8 zo) (g4 zo) u' un' (y zo) av' /\
    (∀ w ∈ (nw::a::b::r),k6 zo av' (w.tt&&&zo)) /\
    c7 ((pz+(a.c&&&b.c)) - nw.c) l+lb_l+i2 (nw::r) l=32+u'+k:=by
  intro l hl;obtain ⟨_,u,un,av,zt,zc,f,heq⟩:=ze.2 l hl;have q:a ∈ ws:=v.mem_iff.mpr (by simp);have p:b ∈ ws:=v.mem_iff.mpr (by simp);have zb:∀ x ∈ r,x ∈ ws:=fun x hx=>v.mem_iff.mpr (by simp[hx])
  have hsum_ws:i2 ws l=c7 a.c l+c7 b.c l+i2 r l:=by
   rw[Hh v l];simp only[i2,bL,da];omega
  have hsum_nwr:i2 (nw::r) l=c7 nw.c l+i2 r l:=by
   simp only[i2,bL,da]
  have ⟨_,_,zk⟩:=d l hl;have zz:=(g.2 l hl).1;have zy:=(h.2 l hl).1
  by_cases t:c7 a.c l=0/\c7 b.c l=0
  . rcases Gn av (f a q) (f b p) zq with za | ⟨a',ha',b',hb',hab',hz'⟩
    . refine ⟨u+1,un,av,zt,Gj zc,?_,?_⟩
      . intro w hw;simp only[aN] at hw;rcases hw with rfl | hwa | hwb | zj
        . exact za
        . rw[hwa];exact f a q
        . rw[hwb];exact f b p
        . exact f w (zb w zj)
      . have x1:c7 (a.c&&&b.c) l=0:=by rw[w5,t.1,t.2];rfl
        omega
    . refine ⟨u+1,un,insert (nw.tt&&&(e.getD l (0,0)).1) av,zt,Gl zc ha' hb' hab' hz',?_,?_⟩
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
      . have x1:c7 (a.c&&&b.c) l=0:=by rw[w5,t.1,t.2];rfl
        omega
  . have zs:c7 a.c l=1\/c7 b.c l=1:=by omega
    have za:k6 (e.getD l (0,0)).1 av (nw.tt&&&(e.getD l (0,0)).1):=by
     rcases zs with zv | zu
     . rcases (w4 _ _).mp ((g.2 l hl).2 zv) with h0 | h1
       . rw[s];cases m<;>simp only[↓reduceIte,ae]
         . rw[t9,h0];left;simp
         . rw[v5,h0,BQ];exact f b p
       . rw[s];cases m<;>simp only[↓reduceIte,ae]
         . rw[t9,h1,bo,bn,cm];exact f b p
         . rw[v5,h1,bl,B7 (by rw[bn,cm])];right;left;rfl
     . rcases (w4 _ _).mp ((h.2 l hl).2 zu) with h0 | h1
       . rw[s];cases m<;>simp only[↓reduceIte,ae]
         . rw[t9,h0];left;simp
         . rw[v5,h0,cs];exact f a q
       . rw[s];cases m<;>simp only[↓reduceIte,ae]
         . rw[t9,h1,bn,cm];exact f a q
         . rw[v5,h1,B7 (by rw[bn,cm])];right;left;rfl
    refine ⟨u,un,av,zt,zc,?_,?_⟩
    . intro w hw;simp only[aN] at hw;rcases hw with rfl | hwa | hwb | zj
      . exact za
      . rw[hwa];exact f a q
      . rw[hwb];exact f b p
      . exact f w (zb w zj)
    . have hrel:=(eL zz zy).2 zs;rw[w5] at zk;omega
 refine ⟨?_,o.1,fun l hl=>⟨(d l hl).1,(d l hl).2.2⟩⟩
 cases z2<;>cases z1
 . refine ⟨o.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=i l hl;exact ⟨(d l hl).1,u',un',av',hun',hr',fun w hw=>hav' w (by simp only[aN] at hw ⊢;tauto),heq'⟩
 . have zx:=m5 e.length ((pz+(a.c&&&b.c)) - nw.c) b.c o.1 h.1
    (fun l hl=>by have:=(d l hl).2.1;have:=(h.2 l hl).1;omega)
   refine ⟨zx.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=i l hl;have zw:=(d l hl).1;have x2:=(d l hl).2.1;have zu:=(h.2 l hl).1;rw[zx.2 l hl];refine ⟨by omega,u',un',av',hun',hr',fun w hw=>hav' w (by simp only[aN] at hw ⊢;tauto),?_⟩
   have zi:i2 (nw::b::r) l=c7 b.c l+i2 (nw::r) l:=by
    simp only[i2,bL,da];omega
   dsimp only at heq' ⊢;rw[zi];omega
 . have zf:=m5 e.length ((pz+(a.c&&&b.c)) - nw.c) a.c o.1 g.1
    (fun l hl=>by have:=(d l hl).2.1;have:=(g.2 l hl).1;omega)
   refine ⟨zf.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=i l hl;have zw:=(d l hl).1;have x2:=(d l hl).2.1;have zv:=(g.2 l hl).1;rw[zf.2 l hl];refine ⟨by omega,u',un',av',hun',hr',fun w hw=>hav' w (by simp only[aN] at hw ⊢;tauto),?_⟩
   have zi:i2 (nw::a::r) l=c7 a.c l+i2 (nw::r) l:=by
    simp only[i2,bL,da];omega
   dsimp only at heq' ⊢;rw[zi];omega
 . have zf:=m5 e.length ((pz+(a.c&&&b.c)) - nw.c) a.c o.1 g.1
    (fun l hl=>by have:=(d l hl).2.1;have:=(g.2 l hl).1;omega)
   have zr:=m5 e.length (((pz+(a.c&&&b.c)) - nw.c) - a.c) b.c zf.1 h.1
    (fun l hl=>by rw[zf.2 l hl];have:=(d l hl).2.1;have:=(g.2 l hl).1;have:=(h.2 l hl).1;omega)
   refine ⟨zr.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=i l hl;have zw:=(d l hl).1;have x2:=(d l hl).2.1;have zv:=(g.2 l hl).1;have zu:=(h.2 l hl).1;rw[zr.2 l hl,zf.2 l hl];refine ⟨by omega,u',un',av',hun',hr',hav',?_⟩
   have zi:i2 (nw::a::b::r) l=c7 a.c l+c7 b.c l+i2 (nw::r) l:=by
    simp only[i2,bL,da];omega
   dsimp only at heq' ⊢;rw[zi];omega
lemma cP {M:ℕ} {m:ℕ->ad ℕ} {zc:W (ℕ×ℕ)} {d:W (ℕ×ℕ)}
  (y:∀ p ∈ d,p.1&&&M=p.1)
  {k pz:ℕ} {ws r:W J} {a nw:J}
  (zd:d9 M zc d a)
  (za:nw.tt=M^^^a.tt) (ze:nw.c=a.c)
  (z2:nw.tt ∈ g4 M a.tt)
  (v:ws.Perm (a::r))
  (n:t4 m d (k+1) 1 pz ws)
  (i:∀ l < d.length,32<=c7 pz l)
  (o:ac) :
  let z:=pz - a.c
  let pz':=if o then z - a.c else z
  let zh:=if o then nw::a::r else nw::r
  t4 m d k 0 pz' zh /\
  (z < 64^d.length/\∀ l < d.length,c7 z l<=62/\c7 z l=c7 pz l - c7 a.c l):=by
 have g:=n6 zd
 have e:=m5 d.length pz a.c n.1 g.1 (fun l hl=>by
  have:=i l hl;have:=(g.2 l hl).1;omega)
 have h:∀ l (hl:l < d.length),
   let z1:=(d.getD l (0,0)).1;let lb_l:=(d.getD l (0,0)).2
   ∃ u' un':ℕ,∃ av':ad ℕ,
    un'+0<=1 /\
    n4 (e8 z1) (g4 z1) u' un' (m z1) av' /\
    (∀ w ∈ (nw::a::r),k6 z1 av' (w.tt&&&z1)) /\
    c7 (pz - a.c) l+lb_l+i2 (nw::r) l=32+u'+k:=by
  intro l hl
  have zb:d.getD l (0,0) ∈ d:=by
   rw[cw,cx hl];exact cc hl
  obtain ⟨_,u,un,av,hun,t,f,heq⟩:=n.2 l hl;have j:a ∈ ws:=v.mem_iff.mpr (by simp);have s:∀ x ∈ r,x ∈ ws:=fun x hx=>v.mem_iff.mpr (by simp[hx])
  have hsum_ws:i2 ws l=c7 a.c l+i2 r l:=by
   rw[Hh v l];simp only[i2,bL,da]
  have hsum_nwr:i2 (nw::r) l=c7 a.c l+i2 r l:=by
   simp only[i2,bL,da,ze]
  have hca1:=(g.2 l hl).1;have zg:=i l hl;rw[e.2 l hl]
  by_cases hca0:c7 a.c l=0
  . rcases Go (y _ zb) av (f a j) z2 with q | ⟨a',ha',hz'⟩
    . refine ⟨u+1,un,av,by omega,Gj t,?_,by omega⟩;intro w hw;simp only[aN] at hw;rcases hw with rfl | hwa | z0
      . exact q
      . rw[hwa];exact f a j
      . exact f w (s w z0)
    . refine ⟨u+1,un+1,insert (nw.tt&&&(d.getD l (0,0)).1) av,by omega,Gm t ha' hz',?_,by omega⟩;intro w hw;simp only[aN] at hw;rcases hw with rfl | hwa | z0
      . exact inr (inr (cg _ _))
      . rw[hwa];rcases f a j with h0 | h1 | hm
        . exact inl h0
        . exact inr (inl h1)
        . exact inr (inr (cv hm))
      . rcases f w (s w z0) with h0 | h1 | hm
        . exact inl h0
        . exact inr (inl h1)
        . exact inr (inr (cv hm))
  . have hca1':c7 a.c l=1:=by omega
    have q:k6 (d.getD l (0,0)).1 av (nw.tt&&&(d.getD l (0,0)).1):=by
     rw[za,L5 (y _ zb)];rcases (w4 _ _).mp ((g.2 l hl).2 hca1') with h0 | h1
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
 . have zf:=m5 d.length (pz - a.c) a.c e.1 g.1
    (fun l hl=>by rw[e.2 l hl];have:=i l hl;have:=(g.2 l hl).1;omega)
   refine ⟨zf.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=h l hl;have h62:=(n.2 l hl).1;have zg:=i l hl;have hca:=(g.2 l hl).1;rw[zf.2 l hl,e.2 l hl];refine ⟨by omega,u',un',av',hun',hr',hav',?_⟩
   have hsc:i2 (nw::a::r) l=c7 a.c l+i2 (nw::r) l:=by
    simp only[i2,bL,da];omega
   rw[e.2 l hl] at heq';omega
lemma Ai {M:ℕ} {d u:W (ℕ×ℕ)}
  (i g sz ls pz:ℕ) (e:ac) (l:ℕ->ℕ->W J->ac) (ws:W J)
  (z1:∀ w ∈ ws,d9 M d u w)
  (zb:sz<=g) (ze:e=ble (succ sz) g) :
  ∀ n f,
   ws=f.reverse++n ->
   (x3 M (2^d.length - 1) i g sz ls pz ws n f (c4 f)).any (fun s=>l s.ls s.pz s.ws)=true ->
    E8 M (2^d.length - 1) i (c4 ws) ls pz e l ws n f=true:=by
 have z:ble sz g=true:=ble_eq.mpr zb;intro n;induction n with
 | nil=>intro _ _ h;cases h
 | cons a m ih =>
  intro f y h;simp only[x3,aq,af] at h;change AA (motive:=fun _=>ac) (E8 M (2^d.length - 1) i (c4 ws) ls pz e l ws m (a::f)) true _=true;rw[e9,af];rcases h with h1 | h2
  . left;unfold H6 at h1
    cases hp':C8 ls a.tt (xor M a.tt)
    . simp only[hp',aj,↓reduceIte,bc,ae] at h1
    cases hg':beq (land (sub pz a.c) i) i
    . simp only[hp',hg',ai,aj,ae,↓reduceIte,bc] at h1
    cases hf':v7 M (xor M a.tt) ws
    . simp only[hp',hg',hf',ai,aj,ae,↓reduceIte,bc] at h1
    simp only[hp',hg',hf',ai,ae,↓reduceIte,aq,m7,List.any_cons,bc,bq,z,ak,<- ze,m9,af] at h1;simp only[Bq,g5,C6,l4,m9]
    have p:beq (lor (d4 false ws) a.s1) (2^d.length - 1)=true:=by
     have z0:a ∈ ws:=y ▸ by simp
     have o:=z1 a z0
     have zc:∀ r,d.length<=r->(d4 false ws|||a.s1).testBit r=false:=fun r hr=>by
      rw[au,m6,n2 o]
      have h1:ws.any (fun w=>(e7 false w).testBit r)=false:=by
       simp only[AO];intro w hw;change ¬ w.s0.testBit r=true;rw[n5 (z1 w hw)];simp[show ¬ r < d.length by omega]
      simp[h1,show ¬ r < d.length by omega]
     have k:∀ (x:ℕ),lor (lor (d4 false f) (d4 false m)) a.a0=x ->
       (x=2^d.length - 1\/lor x a.s0=2^d.length - 1) ->
       lor (d4 false ws) a.s1=2^d.length - 1:=by
      intro x hx v;apply aw;intro r;rw[j0,ax]
      by_cases hr:r < d.length
      . simp only[hr,decide_true]
        have t:(x|||a.s0).testBit r=true:=by
         rcases v with rfl | v
         . rw[au,ax];simp[hr]
         . rw[<- j0,v,ax];simp[hr]
        rw[<- hx] at t
        have q:d4 false ws|||a.s1=((d4 false f|||d4 false m)|||a.a0)|||a.s0:=by
         rw[y,B8,Av,o7,<- eQ o];apply aw;intro j;simp only[au,e7]
         cases (d4 false f).testBit j<;>cases (d4 false m).testBit j<;>cases a.s0.testBit j<;>cases a.a0.testBit j<;>rfl
        rw[q];exact t
      . simp only[hr,decide_false];exact zc r (cy hr)
     apply beq_eq.mpr;rcases h1 with hd | hk
     . have hb:=(ag.mp hd).1;exact k _ rfl (inl (beq_eq.mp hb))
     . have hb:=(ag.mp (ag.mp hk).1).2;exact k _ rfl (inr (beq_eq.mp hb))
    simp only[p,hp',hg',hf',↓reduceIte];rw[af];rcases h1 with hd | hk
    . left;obtain ⟨hb,hn⟩:=ag.mp hd;simp only[hb,hn,↓reduceIte]
    . right;obtain ⟨h1',hn⟩:=ag.mp hk;obtain ⟨h2',zd⟩:=ag.mp h1';obtain ⟨ha,z2⟩:=ag.mp h2';simp only[ha,z2,zd,hn,↓reduceIte]
  . right
    have za:c4 (a::f)=lor (c4 f) a.s0:=by
     change a.s0|||c4 f=c4 f|||a.s0;exact bl _ _
    rw[<- za] at h2;exact ih (a::f) (by simpa[be,bd] using y) h2
lemma Q2 {L pz δ c:ℕ}
  (n:pz < 64^L) (j:∀ l < L,32<=c7 pz l)
  (hδ_lt:δ < 64^L) (hδ_le:∀ l < L,c7 δ l<=1)
  (k:c < 64^L) (m:∀ l < L,c7 c l<=1)
  (h1:beq (land (sub pz δ) (f8 L)) (f8 L)=true)
  (h2:beq (land (sub (sub pz δ) c) (f8 L)) (f8 L)=true) :
  beq (land (sub pz c) (f8 L)) (f8 L)=true:=by
 have d:=m5 L pz δ n hδ_lt (fun l hl=>by have:=j l hl;have:=hδ_le l hl;omega)
 have i:∀ l < L,32<=c7 (pz - δ) l :=
  (w3 L (pz - δ) d.1).mp (by simpa[i4,beq_eq] using h1)
 have f:=m5 L (pz - δ) c d.1 k (fun l hl=>by have:=i l hl;have:=m l hl;omega)
 have g:∀ l < L,32<=c7 (pz - δ - c) l :=
  (w3 L (pz - δ - c) f.1).mp (by simpa[i4,beq_eq] using h2)
 have e:=m5 L pz c n k (fun l hl=>by have:=j l hl;have:=m l hl;omega)
 exact beq_eq.mpr ((w3 L (pz - c) e.1).mpr fun l hl=>by
  have hA:=d.2 l hl;have hB:=f.2 l hl;have hC:=e.2 l hl;have hG:=g l hl;omega)
lemma Gq {L x1 y1 x2 y2:ℕ}
  (h:x1 < 64^L/\∀ l < L,c7 x1 l<=1)
  (f:y1 < 64^L/\∀ l < L,c7 y1 l<=1)
  (g:x2 < 64^L/\∀ l < L,c7 x2 l<=1)
  (e:y2 < 64^L/\∀ l < L,c7 y2 l<=1) :
  lor (land x1 y1) (land x2 y2) < 64^L /\
  ∀ l < L,c7 (lor (land x1 y1) (land x2 y2)) l<=1:=by
 have d:∀ a b:ℕ,a < 64^L->b < 64^L->(a&&&b) < 64^L/\(a|||b) < 64^L:=by
  intro a b ha hb;have i:(64:ℕ)^L=2^(6*L):=by rw[BP]
  rw[i] at ha hb ⊢;constructor
  . exact Nat.and_lt_two_pow a hb
  . exact Nat.or_lt_two_pow ha hb
 have h1:=(d x1 y1 h.1 f.1).1;have h2:=(d x2 y2 g.1 e.1).1;refine ⟨(d _ _ h1 h2).2,fun l hl=>?_⟩;simp only[j0,i4,q1,w5];have a1:=h.2 l hl;have b1:=f.2 l hl;have a2:=g.2 l hl;have b2:=e.2 l hl
 have:∀ p q r s:ℕ,p<=1->q<=1->r<=1->s<=1->((p&&&q)|||(r&&&s))<=1:=by
  intro p q r s hp hq hr hs
  interval_cases p<;>interval_cases q<;>interval_cases r<;>interval_cases s<;>decide
 exact this _ _ _ _ a1 b1 a2 b2
lemma T1 {M:ℕ} {e d:W (ℕ×ℕ)} {w:J} (hw:d9 M e d w) :
  w.nc < 64^d.length/\∀ l < d.length,c7 w.nc l<=1:=by
 have hc:=n6 hw;have h1:o2 d.length < 64^d.length:=Aq d.length;have f:(64:ℕ)^d.length=2^(6*d.length):=by rw[BP]
 rw[hw.hnc];refine ⟨by rw[f];exact Nat.xor_lt_two_pow (f ▸ h1) (f ▸ hc.1),fun l hl=>?_⟩;rw[M1,K4 d.length l hl];have hcl:=(hc.2 l hl).1
 interval_cases c7 w.c l<;>decide
lemma Gf {M:ℕ} {e j:W (ℕ×ℕ)} {ws:W J} {a b:J} (f:ac)
  (k:∀ w ∈ ws,d9 M e j w) (ha:a ∈ ws) (hb:b ∈ ws)
  (h:lor (c4 ws) (land (if f then lor a.lo b.lo else land a.lo b.lo)
   (xor (if f then lor a.lo b.lo else land a.lo b.lo)
        (if f then lor a.hi b.hi else land a.hi b.hi)))=2^e.length - 1) :
  c4 ws=2^e.length - 1:=by
 apply aw;intro r;have ha':=k a ha;have hb':=k b hb;have g:=congrArg (fun x=>x.testBit r) h;rw[j0,i4,u6,au,ar,ay] at g;rw[<- g]
 cases d:(c4 ws).testBit r
 . simp only[ao]
   have m:a.s0.testBit r=false:=by
    by_contra h1;have ht:a.s0.testBit r=true:=by cases h2:a.s0.testBit r<;>simp_all
    have i:(c4 ws).testBit r=true:=by
     rw[m9,m6,bz];exact ⟨a,ha,ht⟩
    rw[i] at d;cases d
   have l:b.s0.testBit r=false:=by
    by_contra h1;have ht:b.s0.testBit r=true:=by cases h2:b.s0.testBit r<;>simp_all
    have i:(c4 ws).testBit r=true:=by
     rw[m9,m6,bz];exact ⟨b,hb,ht⟩
    rw[i] at d;cases d
   rw[ha'.hs0,ha'.hs1,ar,ay] at m;rw[hb'.hs0,hb'.hs1,ar,ay] at l
   cases f<;>simp only[ae,↓reduceIte,i4,j0,ar,au] <;>
   cases hal:a.lo.testBit r<;>cases hah:a.hi.testBit r<;>cases hbl:b.lo.testBit r<;>cases hbh:b.hi.testBit r<;>simp_all
 . simp
lemma eJ {M:ℕ} {d e:W (ℕ×ℕ)} {a b:J}
  (ha:d9 M d e a) (hb:d9 M d e b) (f:ac) (r:ℕ) :
  (let g:=if f then lor a.lo b.lo else land a.lo b.lo
   let h:=if f then lor a.hi b.hi else land a.hi b.hi
   land g (xor g h)).testBit r=true->a.s0.testBit r=true\/b.s0.testBit r=true:=by
 cases f <;>
  simp only[ae,↓reduceIte,ha.hs0,ha.hs1,hb.hs0,hb.hs1,
   i4,j0,u6,ar,au,ay] <;>
  cases a.lo.testBit r<;>cases a.hi.testBit r<;>cases b.lo.testBit r<;>cases b.hi.testBit r<;>simp
lemma eK {M:ℕ} {d e:W (ℕ×ℕ)} {a b:J}
  (ha:d9 M d e a) (hb:d9 M d e b) (f:ac) (r:ℕ) :
  (let g:=if f then lor a.lo b.lo else land a.lo b.lo
   let h:=if f then lor a.hi b.hi else land a.hi b.hi
   xor g h).testBit r=true->a.s1.testBit r=true\/b.s1.testBit r=true:=by
 cases f <;>
  simp only[ae,↓reduceIte,ha.hs1,hb.hs1,
   i4,j0,u6,ar,au,ay] <;>
  cases a.lo.testBit r<;>cases a.hi.testBit r<;>cases b.lo.testBit r<;>cases b.hi.testBit r<;>simp
lemma R7 {ws e f d:W J} {a b w:J}
  (g:ws=e.reverse++a::(f.reverse++b::d)) (h:w ∈ e5 e f d):w ∈ ws:=by
 rw[g];unfold e5 at h;simp only[bp,List.mem_reverse] at h ⊢;rcases h with h | h | h<;>simp[h]
lemma Q6 {M:ℕ} {d f:W (ℕ×ℕ)} {guard:ℕ} {ws i j h:W J} {a b k:J} {isOr:ac}
  (l:∀ w ∈ ws,d9 M d f w) (g:ws=i.reverse++a::(j.reverse++b::h))
  (hk:k=a\/k=b)
  (o:d4 false (e0 guard isOr a b::k::e5 i j h)=2^d.length - 1) :
  c4 ws=2^d.length - 1:=by
 rw[m9];have ha:d9 M d f a:=l a (g ▸ by simp)
 have hb:d9 M d f b:=l b (g ▸ by simp)
 apply aw;intro r;rw[ax,m6]
 by_cases hr:r < d.length
 . simp only[hr,decide_true,bz]
   have n:(d4 false (e0 guard isOr a b::k::e5 i j h)).testBit r=true:=by
    rw[o,ax];simp[hr]
   rw[m6,bz] at n;rcases n with ⟨w,m,e⟩;simp only[aN] at m;rcases m with rfl | rfl | p
   . rcases eJ ha hb isOr r e with ha' | hb'
     . exact ⟨a,g ▸ by simp,ha'⟩
     . exact ⟨b,g ▸ by simp,hb'⟩
   . rcases hk with rfl | rfl
     . exact ⟨w,g ▸ by simp,e⟩
     . exact ⟨w,g ▸ by simp,e⟩
   . exact ⟨w,R7 g p,e⟩
 . simp only[hr,decide_false,AO];intro w hw;change ¬ w.s0.testBit r=true;rw[n5 (l w hw)];simp[hr]
lemma cE (ws:W J) (r:ℕ) :
  (e4 ws).testBit r=true <->
   ∃ l1 w1 l2 w2 l3,ws=l1++w1::l2++w2::l3/\w1.s1.testBit r=true/\w2.s1.testBit r=true:=by
 induction ws with
 | nil =>
  simp only[e4,cp,ae,false_iff,not_exists];intro l1 w1 l2 w2 l3 ⟨h,_⟩;cases l1<;>cases h
 | cons w tl ih =>
  simp only[e4,au,ar,af,ah,Bb,bz,ih];constructor
  . rintro (⟨hw,⟨w2,f,e⟩⟩ | ⟨l1,w1,l2,w2,l3,g,h1,h2⟩)
    . obtain ⟨l2,l3,rfl⟩:=AX f;exact ⟨[],w,l2,w2,l3,by simp,hw,e⟩
    . exact ⟨w::l1,w1,l2,w2,l3,by simp[g],h1,h2⟩
  . rintro ⟨l1,w1,l2,w2,l3,d,h1,h2⟩
    cases l1 with
    | nil =>
     simp only[cq] at d;rcases d with ⟨rfl,rfl⟩;left;exact ⟨h1,⟨w2,by simp,h2⟩⟩
    | cons x l1' =>
     simp only[ci,List.cons.injEq] at d;rcases d with ⟨rfl,rfl⟩;right;exact ⟨l1',w1,l2,w2,l3,rfl,h1,h2⟩
lemma G6 {M:ℕ} {e q:W (ℕ×ℕ)} {n:ℕ}
  {ws k l d:W J} {a b i w:J} {p:ac}
  (zt:(ws.map J.tt).Nodup) (zh:∀ u ∈ ws,d9 M e q u)
  (z:ws=k.reverse++a::(l.reverse++b::d))
  (zj:i=a\/i=b) (t:w ∈ e5 k l d)
  (v:n1 ((2^e.length - 1)^^^e4 ws) w=false) :
  m0 (2^e.length - 1) (e0 n p a b::i::e5 k l d)=false:=by
 set o:=2^e.length - 1
 have ha:d9 M e q a:=zh a (z ▸ by simp)
 have hb:d9 M e q b:=zh b (z ▸ by simp)
 have zc:w ∈ ws:=R7 z t;have s:d9 M e q w:=zh w zc
 have j:(a::b::e5 k l d).map J.tt |>.Nodup:=by
  have hp:List.Perm (a::b::e5 k l d) ws:=by
   rw[z];unfold e5;have h1:List.Perm (k.reverse++a::(l.reverse++b::d)) (a::(k.reverse++(l.reverse++b::d))):=BE
   have h2:List.Perm (k.reverse++(l.reverse++b::d)) (b::(k.reverse++(l.reverse++d))):=by
    rw[<- bd];exact List.perm_middle.trans (by simp)
   exact (h1.trans (List.Perm.cons a h2)).symm
  exact (hp.map J.tt).nodup_iff.mpr zt
 have zo:w.tt≠a.tt:=fun zk=>(bf.mp j).1 (zk ▸ az.mpr ⟨w,ch _ t,rfl⟩);have zn:w.tt≠b.tt:=fun zk=>(bf.mp (bf.mp j).2).1 (zk ▸ az.mpr ⟨w,t,rfl⟩);have z1:(e5 k l d).map J.tt |>.Nodup:=(bf.mp (bf.mp j).2).2
 set g:=e0 n p a b::i::e5 k l d
 have za:∀ r,w.s1.testBit r=true->(e4 ws).testBit r=false->(e4 g).testBit r=false:=by
  intro r z2 zi;by_contra htrue;have ht:(e4 g).testBit r=true:=by cases h:(e4 g).testBit r<;>simp_all
  rw[cE] at ht;have x:∀ u ∈ ws,u.s1.testBit r=true->u=w:=fun u hu zq=>K5 ws r zi u hu w zc zq z2;have ha0:a.s1.testBit r=false:=by cases h:a.s1.testBit r with | false=>rfl | true=>exact absurd (congrArg J.tt (x a (z ▸ by simp) h)).symm zo
  have hb0:b.s1.testBit r=false:=by cases h:b.s1.testBit r with | false=>rfl | true=>exact absurd (congrArg J.tt (x b (z ▸ by simp) h)).symm zn
  have zl:(e0 n p a b).s1.testBit r=false:=by
   cases h:(e0 n p a b).s1.testBit r with
   | false=>rfl
   | true=>rcases eK ha hb p r h with ha' | hb'<;>simp_all
  have zw:i.s1.testBit r=false:=by rcases zj with rfl | rfl<;>assumption
  rcases ht with ⟨l1,u1,l2,u2,l3,y,zd,zr⟩
  have ze:∃ l1',l1=e0 n p a b::i::l1':=by
   cases l1 with
   | nil=>simp only[g,cq] at y;rw[<- (List.cons.inj y).1,zl] at zd;cases zd
   | cons x1 l1a =>
    cases l1a with
    | nil=>simp only[g,ci,cq] at y;rw[<- (List.cons.inj (List.cons.inj y).2).1,zw] at zd;cases zd
    | cons x2 l1'=>simp only[g,ci] at y;exact ⟨l1',by rw[(List.cons.inj y).1,(List.cons.inj (List.cons.inj y).2).1]⟩
  rcases ze with ⟨l1',rfl⟩;simp only[g,ci,List.cons.injEq] at y;have z0:e5 k l d=l1'++u1::l2++u2::l3:=y.2.2;have zy:u1=w:=x u1 (R7 z (z0 ▸ by simp)) zd
  have zx:u2=w:=x u2 (R7 z (z0 ▸ by simp)) zr
  subst zy;subst zx;rw[z0] at z1;simp only[bd,AW,bL,List.nodup_append,bf,bp,aN] at z1;exact z1.2.1.2.2 _ (inl rfl) _ (inl rfl) rfl
 have zb:n1 (o^^^e4 g) w=false:=by
  unfold n1 at v ⊢;simp only[CF] at v ⊢
  have m:∀ f:ℕ,(∀ r,f.testBit r=true->w.s1.testBit r=true) ->
    beq (land (o^^^e4 ws) f) 0=false->beq (land (o^^^e4 g) f) 0=false:=by
   intro f zu zm;have zs:land (o^^^e4 ws) f≠0:=fun hz=>by rw[beq_eq.mpr hz] at zm;cases zm
   by_contra htr;have hz':land (o^^^e4 g) f=0:=beq_eq.mp (by cases h:beq (land (o^^^e4 g) f) 0<;>simp_all);apply zs;apply aw;intro r;rw[cp,i4,ar]
   cases hm:f.testBit r
   . simp
   . simp only[ap];have z2:=zu r hm;have zv:r < e.length:=by have hs:=n2 s r;rw[z2] at hs;by_contra hge;simp[hge] at hs
     have zg:o.testBit r=true:=by simp[o,zv]
     have h0':((o^^^e4 g)&&&f).testBit r=false:=by rw[<- i4,hz',cp]
     rw[ar,hm,ap,ay,zg] at h0'
     cases hd:(e4 ws).testBit r
     . rw[za r z2 hd] at h0';cases h0'
     . rw[ay,zg,hd];rfl
  refine ⟨m w.s0 (fun r hr=>?_) v.1,m w.a0 (fun r hr=>?_) v.2⟩
  . rw[s.hs0,ar,ah] at hr;exact hr.2
  . rw[s.ha0,s.hs0,ay,ar] at hr
    cases zp:w.s1.testBit r<;>simp[zp] at hr;rfl
 rw[L9]
 have zf:g.all (n1 (o^^^e4 g))=false:=by
  rw[List.all_eq_false];exact ⟨w,ch _ (ch _ t),by simp[zb]⟩
 simp[zf]
lemma H0 {ws e f d:W J} {a b w:J}
  (g:ws=e.reverse++a::(f.reverse++b::d))
  (hw:w ∈ ws) (j:w.tt≠a.tt) (i:w.tt≠b.tt):w ∈ e5 e f d:=by
 rw[g] at hw;unfold e5;simp only[bp,aN] at hw ⊢;rcases hw with h | rfl | h | rfl | h
 . exact inl h
 . exact absurd rfl j
 . exact inr (inl h)
 . exact absurd rfl i
 . exact inr (inr h)
lemma Ga {ws:W J} (d:(ws.map J.tt).Nodup)
  {x y:J} (hx:x ∈ ws) (hy:y ∈ ws) (e:x.tt=y.tt):x=y:=by
 induction ws with
 | nil=>cases hx
 | cons z zs ih =>
  simp only[bL,bf,az] at d;rcases aN.mp hx with rfl | hx'<;>rcases aN.mp hy with rfl | hy'
  . rfl
  . exact absurd ⟨y,hy',e.symm⟩ d.1
  . exact absurd ⟨x,hx',e⟩ d.1
  . exact ih d.2 hx' hy'
lemma dL {ws l n j:W J} {a b u1 u2:J}
  (g:(ws.map J.tt).Nodup) (h:ws=l.reverse++a::(n.reverse++b::j))
  (P:J->ac) (hf:ws.filter P=[u1,u2]) (o:¬ (a.tt=u1.tt/\b.tt=u2.tt)) :
  ∃ w ∈ e5 l n j,P w=true:=by
 have e:u1 ∈ ws.filter P:=by rw[hf];simp
 have d:u2 ∈ ws.filter P:=by rw[hf];simp
 by_cases h1:u1.tt≠a.tt/\u1.tt≠b.tt
 . exact ⟨u1,H0 h (ca.mp e).1 h1.1 h1.2,(ca.mp e).2⟩
 by_cases h2:u2.tt≠a.tt/\u2.tt≠b.tt
 . exact ⟨u2,H0 h (ca.mp d).1 h2.1 h2.2,(ca.mp d).2⟩
 exfalso;have f:((ws.filter P).map J.tt).Nodup:=g.sublist (List.filter_sublist.map J.tt);rw[hf] at f;have k:u1.tt≠u2.tt:=by simp only[bL,List.map_nil,bf,BL] at f;exact f.1
 have h1':u1.tt=a.tt\/u1.tt=b.tt:=by by_cases ha:u1.tt=a.tt;exact inl ha;right;by_contra hb;exact h1 ⟨ha,hb⟩
 have h2':u2.tt=a.tt\/u2.tt=b.tt:=by by_cases ha:u2.tt=a.tt;exact inl ha;right;by_contra hb;exact h2 ⟨ha,hb⟩
 rcases h1' with h1a | m<;>rcases h2' with q | h2b
 . exact k (h1a.trans q.symm)
 . exact o ⟨h1a.symm,h2b.symm⟩
 . rw[h] at hf g
   have i:a.tt≠b.tt:=by
    rw[AW,bL,AW,bL] at g;exact fun he=>(bf.mp (List.nodup_append.mp g).2.1).1 (by simp[he])
   have s:P a=true:=by rw[<- Ga g (h ▸ (ca.mp d).1) (by simp) q];exact (ca.mp d).2
   have r:P b=true:=by rw[<- Ga g (h ▸ (ca.mp e).1) (by simp) m];exact (ca.mp e).2
   simp only[List.filter_append,BD,s,r,↓reduceIte] at hf
   cases hp:l.reverse.filter P with
   | nil=>rw[hp,cq] at hf;exact i ((List.cons.inj hf).1 ▸ m)
   | cons x xs=>rw[hp,ci] at hf;have p:=congrArg List.length hf;simp at p;omega
 . exact k (m.trans h2b.symm)
lemma dK {ws k l i:W J} {a b u1 u2 u3:J} {us:W J}
  (m:(ws.map J.tt).Nodup) (j:ws=k.reverse++a::(l.reverse++b::i))
  (P:J->ac) (hf:ws.filter P=u1::u2::u3::us) :
  ∃ w ∈ e5 k l i,P w=true:=by
 have d:((ws.filter P).map J.tt).Nodup:=m.sublist (List.filter_sublist.map J.tt);rw[hf] at d;simp only[bL,bf,aN,not_or] at d;have g:u1 ∈ ws.filter P:=by rw[hf];simp
 have f:u2 ∈ ws.filter P:=by rw[hf];simp
 have e:u3 ∈ ws.filter P:=by rw[hf];simp
 by_cases c1:u1.tt≠a.tt/\u1.tt≠b.tt
 . exact ⟨u1,H0 j (ca.mp g).1 c1.1 c1.2,(ca.mp g).2⟩
 by_cases c2:u2.tt≠a.tt/\u2.tt≠b.tt
 . exact ⟨u2,H0 j (ca.mp f).1 c2.1 c2.2,(ca.mp f).2⟩
 by_cases c3:u3.tt≠a.tt/\u3.tt≠b.tt
 . exact ⟨u3,H0 j (ca.mp e).1 c3.1 c3.2,(ca.mp e).2⟩
 exfalso;have e1:u1.tt=a.tt\/u1.tt=b.tt:=by by_cases h:u1.tt=a.tt;exact inl h;right;by_contra h';exact c1 ⟨h,h'⟩
 have e2:u2.tt=a.tt\/u2.tt=b.tt:=by by_cases h:u2.tt=a.tt;exact inl h;right;by_contra h';exact c2 ⟨h,h'⟩
 have e3:u3.tt=a.tt\/u3.tt=b.tt:=by by_cases h:u3.tt=a.tt;exact inl h;right;by_contra h';exact c3 ⟨h,h'⟩
 rcases e1 with h1 | h1<;>rcases e2 with h2 | h2<;>rcases e3 with h3 | h3 <;>
  first | exact d.1.1 (h1.trans h2.symm) | exact d.1.2.1 (h1.trans h3.symm) | exact d.2.1.1 (h2.trans h3.symm)
lemma eO {M:ℕ} {zd n:W (ℕ×ℕ)} (j sz ls pz:ℕ)
  (t:ℕ->ℕ->W J->ac) (ws:W J)
  (ze:(ws.map J.tt).Nodup) (za:∀ w ∈ ws,d9 M zd n w)
  (z0:pz < 64^n.length) (zf:∀ l < n.length,32<=c7 pz l)
  (xk:succ sz=j) :
  (i7 M (2^zd.length - 1) (f8 n.length) true j sz ls pz ws ws [] 0).any (fun s=>t s.ls s.pz s.ws)=true ->
   I3 M (2^zd.length - 1) (f8 n.length) (shiftRight (f8 n.length) 5) (c4 ws) ls pz t ws (f6 (fun _=>false) ws)=true:=by
 let e:=f8 n.length;let k:=2^zd.length - 1;let ck (w:J):=beq (land (sub pz w.c) e) e;have x2:ble (sub sz 1) j=true:=ble_eq.mpr (by change sz - 1<=j;omega);have x1:ble sz j=true:=ble_eq.mpr (by omega);have zz:ble (succ sz) j=true:=ble_eq.mpr (by omega);have xc:beq sz j=false:=by cases h:beq sz j with | false=>rfl | true=>have:=beq_eq.mp h;omega
 have xb:beq (succ sz) j=true:=beq_eq.mpr xk;have xa:beq (succ (succ sz)) j=false:=by cases h:beq (succ (succ sz)) j with | false=>rfl | true=>have:=beq_eq.mp h;omega
 have zu:∀ (ck':J->ac) (m:ac) (f:J->J->ac) a b g i d,
   ws=g.reverse++a::(i.reverse++b::d) ->
   ((m0 k (e0 e m a b::a::e5 g i d)=true \/
    m0 k (e0 e m a b::b::e5 g i d)=true)->f a b=true) ->
   (k7 M k e true j sz ls pz ws a b a.s1 b.s1 (lor (c5 g) (c5 i)) (e5 g i d) d m).any (fun s=>t s.ls s.pz s.ws)=true ->
   i5 ls a.tt b.tt (if m then lor a.tt b.tt else land a.tt b.tt)=true /\
   (if m then p8 M k e (shiftRight e 5) pz (beq (c4 ws) k) t ws
    a (f a b&&ck a) b (f a b&&ck b)
    (lor (c5 g) (c5 i)) (c5 d) g i (f6 ck' d) (lor a.tt b.tt)
    else p7 k e (shiftRight e 5) pz (beq (c4 ws) k) t ws
    a (f a b&&ck a) b (f a b&&ck b)
    (lor (c5 g) (c5 i)) (c5 d) g i (f6 ck' d) (land a.tt b.tt))=true:=by
  intro ck' m f a b g i d o zk h;have zn:a ∈ ws:=o ▸ by simp
  have zm:b ∈ ws:=o ▸ by simp
  have q:=za a zn;have p:=za b zm;have z2:a.c < 64^n.length/\∀ l < n.length,c7 a.c l<=1:=⟨(n6 q).1,fun l hl=>((n6 q).2 l hl).1⟩;have z1:b.c < 64^n.length/\∀ l < n.length,c7 b.c l<=1:=⟨(n6 p).1,fun l hl=>((n6 p).2 l hl).1⟩;have hδ_and:=Gq ⟨q.ha.1,fun l hl=>(q.ha.2 l hl).1⟩ (T1 p) ⟨p.ha.1,fun l hl=>(p.ha.2 l hl).1⟩ (T1 q);have hδ_or:=Gq ⟨q.hb.1,fun l hl=>(q.hb.2 l hl).1⟩ (T1 p) ⟨p.hb.1,fun l hl=>(p.hb.2 l hl).1⟩ (T1 q)
  cases m<;>(
   unfold k7 at h
   simp only[ae,↓reduceIte,x2,x1,zz,xc,xb,xa,
    aj,ak,an,ao,ap,k5] at h
   first
   | (
    cases u:i5 ls a.tt b.tt (land a.tt b.tt)
    . rw[u] at h;simp at h
    cases z:beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) e) e
    . rw[u,z] at h;simp at h
    cases hf:n7 (land a.tt b.tt) ws
    . rw[u,z,hf] at h;simp at h
    simp only[u,z,hf,ai,ae,↓reduceIte,aq,m7,m8,af] at h)
   | (
    cases u:i5 ls a.tt b.tt (lor a.tt b.tt)
    . rw[u] at h;simp at h
    cases z:beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) e) e
    . rw[u,z] at h;simp at h
    cases hf:n8 M (lor a.tt b.tt) ws
    . rw[u,z,hf] at h;simp at h
    simp only[u,z,hf,ai,ae,↓reduceIte,aq,m7,m8,af] at h)
   refine ⟨u,?_⟩;simp only[p7,p8,ae,↓reduceIte];apply g1 z;rw[e9,e9,e9,af,af,af];rcases h with ((h1 | h2) | h3) | h4
   . left;obtain ⟨hb,hn⟩:=ag.mp h1;simp only[<- k5] at hb;apply g1 hb
     first | unfold M2 | unfold M5
     apply g1 hf;(first | unfold j3 | unfold j4);simp only[l4,n0];exact hn
   . right;left;obtain ⟨h1',h2'⟩:=ag.mp h2;obtain ⟨h1'',zq⟩:=ag.mp h1';obtain ⟨zx,hb⟩:=ag.mp h1'';obtain ⟨zg,hn⟩:=ag.mp h2';have xg:f a b=true:=zk (inl (by simpa[e0] using zg))
     have xm:ck a=true:=by
      first
      | exact Q2 z0 zf hδ_and.1 hδ_and.2 z2.1 z2.2 z zx
      | exact Q2 z0 zf hδ_or.1 hδ_or.2 z2.1 z2.2 z zx
     apply g1 (by simp[xg,xm]);simp only[<- k5] at hb;apply g1 hb
     first | unfold E6 | unfold E7
     apply g1 zx;simp only[<- k5] at zq;apply g1 zq
     first
     | (have hd:=B4 k (e0 e false a b) a g i (f6 ck' d);simp only[e0,ae,↓reduceIte,n0] at hd;rw[<- hd] at zg)
     | (have hd:=B4 k (e0 e true a b) a g i (f6 ck' d);simp only[e0,↓reduceIte,n0] at hd;rw[<- hd] at zg)
     apply g1 zg;apply g1 hf;(first | unfold j3 | unfold j4);simp only[l4,n0];exact hn
   . right;right;left;obtain ⟨h1',h2'⟩:=ag.mp h3;obtain ⟨h1'',zq⟩:=ag.mp h1';obtain ⟨zv,hb⟩:=ag.mp h1'';obtain ⟨zg,hn⟩:=ag.mp h2';have xg:f a b=true:=zk (inr (by simpa[e0] using zg))
     have xl:ck b=true:=by
      first
      | exact Q2 z0 zf hδ_and.1 hδ_and.2 z1.1 z1.2 z zv
      | exact Q2 z0 zf hδ_or.1 hδ_or.2 z1.1 z1.2 z zv
     apply g1 (by simp[xg,xl]);simp only[<- k5] at hb;apply g1 hb
     first | unfold E6 | unfold E7
     apply g1 zv;simp only[<- k5] at zq;apply g1 zq
     first
     | (have hd:=B4 k (e0 e false a b) b g i (f6 ck' d);simp only[e0,ae,↓reduceIte,n0] at hd;rw[<- hd] at zg)
     | (have hd:=B4 k (e0 e true a b) b g i (f6 ck' d);simp only[e0,↓reduceIte,n0] at hd;rw[<- hd] at zg)
     apply g1 zg;apply g1 hf;(first | unfold j3 | unfold j4);simp only[l4,n0];exact hn
   . right;right;right;obtain ⟨zw,h2'⟩:=ag.mp h4;obtain ⟨zl,hn⟩:=ag.mp h2'
     first
     | (have hc:=(Q5 (e0 e false a b) a b g i d).symm;simp only[e0,ae,↓reduceIte] at hc;rw[<- o] at hc;rw[<- hc] at zl;have y:=Gf false za zn zm (beq_eq.mp zl);have zo:beq (c4 ws) k=true:=beq_eq.mpr y;apply g1 zo;unfold Az;apply g1 zw;rw[y] at zl;apply g1 zl)
     | (have hc:=(Q5 (e0 e true a b) a b g i d).symm;simp only[e0,↓reduceIte] at hc;rw[<- o] at hc;rw[<- hc] at zl;have y:=Gf true za zn zm (beq_eq.mp zl);have zo:beq (c4 ws) k=true:=beq_eq.mpr y;apply g1 zo;unfold Bc;apply g1 zw;rw[y] at zl;apply g1 zl)
     apply g1 hf;(first | unfold j3 | unfold j4);simp only[l4,n0];exact hn)
 have r:∀ (ck':J->ac) (f:J->J->ac)
   (fA fO:J->ac->J->ac->ℕ->ℕ->W J->W J->d7->ℕ->ac),
   (∀ m a b g i d,ws=g.reverse++a::(i.reverse++b::d) ->
    (m0 k (e0 e m a b::a::e5 g i d)=true \/
     m0 k (e0 e m a b::b::e5 g i d)=true)->f a b=true) ->
   (∀ a b zc x g i d tt,p7 k e (shiftRight e 5) pz (beq (c4 ws) k) t ws a (f a b&&ck a) b (f a b&&ck b) zc x g i d tt=true->fA a (ck' a) b (ck' b) zc x g i d tt=true) ->
   (∀ a b zc x g i d tt,p8 M k e (shiftRight e 5) pz (beq (c4 ws) k) t ws a (f a b&&ck a) b (f a b&&ck b) zc x g i d tt=true->fO a (ck' a) b (ck' b) zc x g i d tt=true) ->
   (i7 M k e true j sz ls pz ws ws [] 0).any (fun s=>t s.ls s.pz s.ws)=true ->
   y4 ls fA fO (f6 ck' ws)=true:=by
  intro ck' f fA fO zk xo xn v
  rw[R2 ck' ls fA fO
   (fun a b zc x _ _ g i d tt=>fA a (ck' a) b (ck' b) zc x g i (f6 ck' (m3 d)) tt)
   (fun a b zc x _ _ g i d tt=>fO a (ck' a) b (ck' b) zc x g i (f6 ck' (m3 d)) tt)
   (fun _ _ _ _ _ _ _=>by simp only[j7])
   (fun _ _ _ _ _ _ _=>by simp only[j7]) ws]
  exact R0 M k e j sz ls pz t ws ze _ _
   (fun a b g i d o h=>by have ⟨hp,hd⟩:=zu ck' false f a b g i d o (zk false a b g i d o) h;exact ⟨hp,by simpa only[j7,ae,↓reduceIte] using xo a b _ _ g i _ _ (by simpa only[ae,↓reduceIte] using hd)⟩)
   (fun a b g i d o h=>by have ⟨hp,hd⟩:=zu ck' true f a b g i d o (zk true a b g i d o) h;exact ⟨hp,by simpa only[j7,↓reduceIte] using xn a b _ _ g i _ _ (by simpa only[↓reduceIte] using hd)⟩) v
 intro v;change I3 M k e (shiftRight e 5) (c4 ws) ls pz t ws (f6 (fun _=>false) ws)=true;unfold I3
 cases zb:beq (c4 ws) k
 . rw[w6];simp only[BQ,Nat.zero_and,u6];rw[Hg]
   cases hf:ws.filter (fun w=>!n1 (k^^^e4 ws) w) with
   | nil =>
    rw[S9];exact r ck (fun _ _=>true) _ _ (fun _ _ _ _ _ _ _ _=>rfl) (fun _ _ _ _ _ _ _ _=>by rw[zb];simp only[ak,H3];exact id) (fun _ _ _ _ _ _ _ _=>by rw[zb];simp only[ak,H5];exact id) v
   | cons u1 xj =>
    cases xj with
    | nil =>
     have xf:∀ m a b g i d,ws=g.reverse++a::(i.reverse++b::d) ->
       (m0 k (e0 e m a b::a::e5 g i d)=true \/
        m0 k (e0 e m a b::b::e5 g i d)=true)->(beq a.tt u1.tt||beq b.tt u1.tt)=true:=by
      intro m a b g i d o hd;rw[af,beq_eq,beq_eq];by_contra zy;push Not at zy;have zt:u1 ∈ ws.filter (fun w=>!n1 (k^^^e4 ws) w):=by rw[hf];simp
      have zs:=H0 o (ca.mp zt).1 zy.1.symm zy.2.symm;have zr:n1 (k^^^e4 ws) u1=false:=by simpa using (ca.mp zt).2
      rcases hd with hda | zj
      . rw[G6 ze za o (inl rfl) zs zr] at hda;cases hda
      . rw[G6 ze za o (inr rfl) zs zr] at zj;cases zj
     exact r (fun _=>false) (fun a b=>beq a.tt u1.tt||beq b.tt u1.tt) _ _ xf
      (fun a b _ _ _ _ _ _=>by rw[zb];cases beq a.tt u1.tt<;>cases beq b.tt u1.tt<;>simp only[ao,an,al,ak,H3,E2];all_goals exact id)
      (fun a b _ _ _ _ _ _=>by rw[zb];cases beq a.tt u1.tt<;>cases beq b.tt u1.tt<;>simp only[ao,an,al,ak,H5,E3];all_goals exact id) v
    | cons u2 xi =>
     cases xi with
     | nil =>
      have xe:∀ m a b g i d,ws=g.reverse++a::(i.reverse++b::d) ->
        (m0 k (e0 e m a b::a::e5 g i d)=true \/
         m0 k (e0 e m a b::b::e5 g i d)=true)->(beq a.tt u1.tt&&beq b.tt u2.tt)=true:=by
       intro m a b g i d o hd;rw[ah,beq_eq,beq_eq];by_contra xh;obtain ⟨w,zi,zp⟩:=dL ze o (fun w=>!n1 (k^^^e4 ws) w) hf xh;have zh:n1 (k^^^e4 ws) w=false:=by simpa using zp
       rcases hd with hda | zj
       . rw[G6 ze za o (inl rfl) zi zh] at hda;cases hda
       . rw[G6 ze za o (inr rfl) zi zh] at zj;cases zj
      exact r (fun _=>false) (fun a b=>beq a.tt u1.tt&&beq b.tt u2.tt) _ _ xe
       (fun a b _ _ _ _ _ _=>by rw[zb];cases beq a.tt u1.tt<;>cases beq b.tt u2.tt<;>simp only[al,ak,H3,E2];all_goals exact id)
       (fun a b _ _ _ _ _ _=>by rw[zb];cases beq a.tt u1.tt<;>cases beq b.tt u2.tt<;>simp only[al,ak,H5,E3];all_goals exact id) v
     | cons u3 tl3 =>
      have xd:∀ m a b g i d,ws=g.reverse++a::(i.reverse++b::d) ->
        (m0 k (e0 e m a b::a::e5 g i d)=true \/
         m0 k (e0 e m a b::b::e5 g i d)=true)->false=true:=by
       intro m a b g i d o hd;obtain ⟨w,zi,zp⟩:=dK ze o (fun w=>!n1 (k^^^e4 ws) w) hf;have zh:n1 (k^^^e4 ws) w=false:=by simpa using zp
       rcases hd with hda | zj
       . rw[G6 ze za o (inl rfl) zi zh] at hda;cases hda
       . rw[G6 ze za o (inr rfl) zi zh] at zj;cases zj
      rw[Gp];exact r (fun _=>false) (fun _ _=>false) _ _ xd (fun _ _ _ _ _ _ _ _=>by rw[zb];simp only[al,E2];exact id) (fun _ _ _ _ _ _ _ _=>by rw[zb];simp only[al,E3];exact id) v
 . rw[S9];exact r ck (fun _ _=>true) _ _ (fun _ _ _ _ _ _ _ _=>rfl) (fun _ _ _ _ _ _ _ _=>by rw[zb];simp only[ak];exact id) (fun _ _ _ _ _ _ _ _=>by rw[zb];simp only[ak];exact id) v
lemma eN {M:ℕ} {n za:W (ℕ×ℕ)} (guard d ls pz:ℕ)
  (m:ℕ->ℕ->W J->ac) (ws:W J)
  (ze:(ws.map J.tt).Nodup) (z0:∀ w ∈ ws,d9 M n za w) :
  (i7 M (2^n.length - 1) guard true d d ls pz ws ws [] 0).any (fun s=>m s.ls s.pz s.ws)=true ->
   N1 M (2^n.length - 1) guard (shiftRight guard 5) (c4 ws) ls pz m ws (f6 (fun _=>false) ws)=true:=by
 set l:=2^n.length - 1
 have v:ble (sub d 1) d=true:=ble_eq.mpr (by change d - 1<=d;omega);have u:ble d d=true:=ble_eq.mpr (le_refl _);have t:ble (succ d) d=false:=by cases h:ble (succ d) d with | false=>rfl | true=>have:=ble_eq.mp h;omega
 have y:beq d d=true:=beq_eq.mpr rfl;have x:beq (succ d) d=false:=by cases h:beq (succ d) d with | false=>rfl | true=>have:=beq_eq.mp h;omega
 intro r;unfold N1
 cases z1:beq (c4 ws) l
 . rw[R2 (fun _=>false) ls _ _
    (fun a b z2 q _ _ i j f tt=>K7 l guard (shiftRight guard 5) pz m ws a b z2 q i j (f6 (fun _=>false) (m3 f)) tt)
    (fun a b z2 q _ _ i j f tt=>K9 M l guard (shiftRight guard 5) pz m ws a b z2 q i j (f6 (fun _=>false) (m3 f)) tt)
    (fun _ _ _ _ _ _ _=>by simp only[j7])
    (fun _ _ _ _ _ _ _=>by simp only[j7]) ws]
   refine R0 M l guard d d ls pz m ws ze _ _ ?_ ?_ r
   all_goals (
    intro a b i j f z h;unfold k7 at h
    simp only[ae,↓reduceIte,v,u,t,y,x,
     aj,ak,al,an,ap,k5] at h
    first
    | (
     cases e:i5 ls a.tt b.tt (land a.tt b.tt)
     . rw[e] at h;simp at h
     cases g:beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) guard) guard
     . rw[e,g] at h;simp at h
     cases hf:n7 (land a.tt b.tt) ws
     . rw[e,g,hf] at h;simp at h
     simp only[e,g,hf,ai,ae,↓reduceIte,aq,bc,m7,m8,af,bq] at h)
    | (
     cases e:i5 ls a.tt b.tt (lor a.tt b.tt)
     . rw[e] at h;simp at h
     cases g:beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) guard) guard
     . rw[e,g] at h;simp at h
     cases hf:n8 M (lor a.tt b.tt) ws
     . rw[e,g,hf] at h;simp at h
     simp only[e,g,hf,ai,ae,↓reduceIte,aq,bc,m7,m8,af,bq] at h)
    refine ⟨rfl,?_⟩
    first | unfold K7 | unfold K9
    simp only[j7];rcases h with (h1 | h2) | h3
    . obtain ⟨h1',h2'⟩:=ag.mp h1;obtain ⟨hb,o⟩:=ag.mp h1';obtain ⟨p,hn⟩:=ag.mp h2';simp only[<- k5] at hb;apply g1 hb;apply g1 g;simp only[<- k5] at o;rw[<- e9] at o;apply g1 o
      first
      | (have hd:=Q1 l (e0 guard false a b) i j (f6 (fun _=>false) f);simp only[e0,ae,↓reduceIte,n0] at hd;rw[<- hd] at p)
      | (have hd:=Q1 l (e0 guard true a b) i j (f6 (fun _=>false) f);simp only[e0,↓reduceIte,n0] at hd;rw[<- hd] at p)
      apply g1 p;apply g1 hf;(first | unfold j3 | unfold j4);simp only[l4,n0];exact hn
    . exfalso;obtain ⟨_,h2'⟩:=ag.mp h2;obtain ⟨k,_⟩:=ag.mp h2'
      have zb:c4 ws=l:=by
       first
       | exact Q6 z0 z (inl rfl) (isOr:=false) (guard:=guard) (beq_eq.mp (by simpa[e0] using k))
       | exact Q6 z0 z (inl rfl) (isOr:=true) (guard:=guard) (beq_eq.mp (by simpa[e0] using k))
      rw[beq_eq.mpr zb] at z1;cases z1
    . exfalso;obtain ⟨_,h3'⟩:=ag.mp h3;obtain ⟨k,_⟩:=ag.mp h3'
      have zb:c4 ws=l:=by
       first
       | exact Q6 z0 z (inr rfl) (isOr:=false) (guard:=guard) (beq_eq.mp (by simpa[e0] using k))
       | exact Q6 z0 z (inr rfl) (isOr:=true) (guard:=guard) (beq_eq.mp (by simpa[e0] using k))
      rw[beq_eq.mpr zb] at z1;cases z1)
 . rw[T6];unfold Bn;refine R0 M l guard d d ls pz m ws ze _ _ ?_ ?_ r
   all_goals (
    intro a b i j f _ h;unfold k7 at h
    simp only[ae,↓reduceIte,v,u,t,y,x,
     aj,ak,al,an,ap,k5] at h
    first
    | (
     cases e:i5 ls a.tt b.tt (land a.tt b.tt)
     . rw[e] at h;simp at h
     cases g:beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) guard) guard
     . rw[e,g] at h;simp at h
     cases hf:n7 (land a.tt b.tt) ws
     . rw[e,g,hf] at h;simp at h
     simp only[e,g,hf,ai,ae,↓reduceIte,aq,bc,m7,m8,af,bq] at h)
    | (
     cases e:i5 ls a.tt b.tt (lor a.tt b.tt)
     . rw[e] at h;simp at h
     cases g:beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) guard) guard
     . rw[e,g] at h;simp at h
     cases hf:n8 M (lor a.tt b.tt) ws
     . rw[e,g,hf] at h;simp at h
     simp only[e,g,hf,ai,ae,↓reduceIte,aq,bc,m7,m8,af,bq] at h)
    refine ⟨rfl,?_⟩;dsimp only;apply g1 g;rw[e9,af];rcases h with (h1 | h2) | h3
    . left;obtain ⟨h1',h2'⟩:=ag.mp h1;obtain ⟨hb,o⟩:=ag.mp h1';obtain ⟨p,hn⟩:=ag.mp h2';simp only[<- k5] at hb;apply g1 hb;simp only[<- k5] at o;rw[<- e9] at o;apply g1 o
      first
      | (have hd:=Q8 l (e0 guard false a b) i j (f5 f);simp only[e0,ae,↓reduceIte,j7] at hd;rw[<- hd] at p)
      | (have hd:=Q8 l (e0 guard true a b) i j (f5 f);simp only[e0,↓reduceIte,j7] at hd;rw[<- hd] at p)
      apply g1 p;apply g1 hf;(first | unfold j3 | unfold j4);simp only[l4,j7];exact hn
    . right;rw[e9,af];left;obtain ⟨zd,h2'⟩:=ag.mp h2;obtain ⟨k,hn⟩:=ag.mp h2'
      first
      | (have hc:=(B6 (e0 guard false a b) a i j f).symm;simp only[e0,ae,↓reduceIte] at hc;rw[<- hc] at k)
      | (have hc:=(B6 (e0 guard true a b) a i j f).symm;simp only[e0,↓reduceIte] at hc;rw[<- hc] at k)
      apply g1 k;apply g1 zd;apply g1 hf;(first | unfold j3 | unfold j4);simp only[l4,j7];exact hn
    . right;rw[e9,af];right;obtain ⟨zc,h2'⟩:=ag.mp h3;obtain ⟨k,hn⟩:=ag.mp h2'
      first
      | (have hc:=(B6 (e0 guard false a b) b i j f).symm;simp only[e0,ae,↓reduceIte] at hc;rw[<- hc] at k)
      | (have hc:=(B6 (e0 guard true a b) b i j f).symm;simp only[e0,↓reduceIte] at hc;rw[<- hc] at k)
      apply g1 k;apply g1 zc;apply g1 hf;(first | unfold j3 | unfold j4);simp only[l4,j7];exact hn)
lemma eP (i o e d sz ls pz:ℕ) (l:ℕ->ℕ->W J->ac) (ws:W J)
  (z0:(ws.map J.tt).Nodup) (hsz:succ sz < d) :
  (i7 i o e true d sz ls pz ws ws [] 0).any (fun s=>l s.ls s.pz s.ws)=true ->
   N2 i o e (shiftRight e 5) ls pz (beq (succ (succ sz)) d) l ws (f5 ws)=true:=by
 have v:ble (sub sz 1) d=true:=ble_eq.mpr (by change sz - 1<=d;omega);have u:ble sz d=true:=ble_eq.mpr (by omega);have t:ble (succ sz) d=true:=ble_eq.mpr (by omega);have x:beq sz d=false:=by cases h:beq sz d with | false=>rfl | true=>have:=beq_eq.mp h;omega
 have w:beq (succ sz) d=false:=by cases h:beq (succ sz) d with | false=>rfl | true=>have:=beq_eq.mp h;omega
 have p:∀ (m:ac) a b j k g,
   ws=j.reverse++a::(k.reverse++b::g) ->
   (k7 i o e true d sz ls pz ws a b a.s1 b.s1 (lor (c5 j) (c5 k)) (e5 j k g) g m).any (fun s=>l s.ls s.pz s.ws)=true ->
   i5 ls a.tt b.tt (if m then lor a.tt b.tt else land a.tt b.tt)=true /\
   C0 i o e d sz pz l ws m a b j k g=true:=by
  intro m a b j k g _ h
  cases m<;>(
   unfold k7 at h
   simp only[ae,↓reduceIte,v,u,t,x,w,
    aj,ak,an,ao,ap,k5] at h
   first
   | (
    cases f:i5 ls a.tt b.tt (land a.tt b.tt)
    . simp only[f,aj,↓reduceIte,bc,ae] at h
    cases n:beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) e) e
    . simp only[f,n,ai,aj,ae,↓reduceIte,bc] at h
    cases hf:n7 (land a.tt b.tt) ws
    . simp only[f,n,hf,ai,aj,ae,↓reduceIte,bc] at h
    simp only[f,n,hf,ai,ae,↓reduceIte,aq,m7,m8,af] at h)
   | (
    cases f:i5 ls a.tt b.tt (lor a.tt b.tt)
    . simp only[f,aj,↓reduceIte,bc,ae] at h
    cases n:beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) e) e
    . simp only[f,n,ai,aj,ae,↓reduceIte,bc] at h
    cases hf:n8 i (lor a.tt b.tt) ws
    . simp only[f,n,hf,ai,aj,ae,↓reduceIte,bc] at h
    simp only[f,n,hf,ai,ae,↓reduceIte,aq,m7,m8,af] at h)
   refine ⟨f,?_⟩;simp only[C0,ae,↓reduceIte];rw[f4];apply g1 n;rw[f4,f4,f4,f4,e9,e9,e9,af,af,af];rcases h with ((h1 | h2) | h3) | h4
   . left;obtain ⟨hb,hn⟩:=ag.mp h1;simp only[<- k5] at hb;apply g1 hb;apply g1 hf;rw[f4,f4]
     (first | unfold j3 | unfold j4);simp only[l4,j7];exact hn
   . right;left;obtain ⟨h1',hn⟩:=ag.mp h2;obtain ⟨z,hb⟩:=ag.mp h1';simp only[<- k5] at hb;apply g1 hb;rw[f4];apply g1 z;apply g1 hf;rw[f4,f4]
     (first | unfold j3 | unfold j4);simp only[l4,j7];exact hn
   . right;right;left;obtain ⟨h1',hn⟩:=ag.mp h3;obtain ⟨y,hb⟩:=ag.mp h1';simp only[<- k5] at hb;apply g1 hb;rw[f4];apply g1 y;apply g1 hf;rw[f4,f4]
     (first | unfold j3 | unfold j4);simp only[l4,j7];exact hn
   . right;right;right;obtain ⟨r,h2'⟩:=ag.mp h4;rw[f4];apply g1 r;apply g1 hf;rw[f4,f4]
     (first | unfold j3 | unfold j4);simp only[l4,j7]
     cases hc:beq (succ (succ sz)) d
     . simp only[hc,ae,↓reduceIte] at h2' ⊢;exact h2'
     . simp only[hc,↓reduceIte] at h2' ⊢;obtain ⟨z1,hn⟩:=ag.mp h2';exact g1 z1 hn)
 unfold N2
 exact R0 i o e d sz ls pz l ws z0 _ _
  (fun a b j k g q h=>by
   have ⟨hp,hd⟩:=p false a b j k g q h;exact ⟨hp,by simpa only[C0,f4,ae,↓reduceIte] using hd⟩)
  (fun a b j k g q h=>by
   have ⟨hp,hd⟩:=p true a b j k g q h;exact ⟨hp,by simpa only[C0,f4,↓reduceIte] using hd⟩)
lemma eI {M target:ℕ} {pairs lanes:W (ℕ×ℕ)} (f k:ℕ) (nb:ac) (st0:i9)
  (p:(st0.ws.map J.tt).Nodup) (g:∀ w ∈ st0.ws,d9 M pairs lanes w)
  (n:st0.pz < 64^lanes.length) (r:∀ l < lanes.length,32<=c7 st0.pz l)
  (t:st0.ws.length<=k+4) :
  (w9 target st0.ws||(o4 M (2^pairs.length - 1) (f8 lanes.length) (k+2) (nb,st0)).any
   (fun q=>k8 M target f (2^pairs.length - 1) (f8 lanes.length) (k+2) q.1 q.2.ls q.2.pz q.2.ws))=true ->
   k8 M target f (2^pairs.length - 1) (f8 lanes.length) (k+3) nb st0.ls st0.pz st0.ws=true:=by
 have o:ble (h9 st0.ws) (succ (succ (k+2)))=true:=by
  rw[y6];exact ble_eq.mpr t
 cases nb
 . unfold k8 o4;simp only[ae,↓reduceIte,aj,an,R1];unfold T0;simp only[g5,C6,T5,m9,o,af];intro h;rcases h with hg | d
   . exact inl hg
   . right
     cases hc:beq (d4 false st0.ws) (2^pairs.length - 1)
     . simp[hc] at d
     . simp only[hc,↓reduceIte,AN,bs,ae] at d ⊢
       cases m:beq (h9 st0.ws) (succ (succ (k+2)))
       . simp only[↓reduceIte,ae]
         have y:h9 st0.ws<=succ (k+2):=by
          rw[y6] at m ⊢;have hne:st0.ws.length≠k+4:=fun he=>by rw[beq_eq.mpr he] at m;cases m
          omega
         rw[Gz M (2^pairs.length - 1) (f8 lanes.length) (succ (k+2)) (h9 st0.ws) st0.ls st0.pz _ st0.ws y];exact d
       . simp only[↓reduceIte];rw[beq_eq.mp m] at d;rw[R5 M (2^pairs.length - 1) (f8 lanes.length) (succ (k+2)) st0.ls st0.pz _ st0.ws];exact d
 . unfold k8 o4;simp only[↓reduceIte,ai,ao,R1];unfold T7;simp only[g5,C6,T5,T6,Hf,m9,o,af];intro h;rcases h with hg | d
   . exact inl hg
   . right
     cases e:beq (h9 st0.ws) (succ (succ (k+2)))
     . simp only[e,↓reduceIte,ae,aq,AN,bs,af] at d ⊢;have s:h9 st0.ws≠k+4:=fun he=>by rw[beq_eq.mpr he] at e;cases e
       rw[y6] at s
       cases j:beq (h9 st0.ws) (succ (k+2))
       . simp only[↓reduceIte,ae];have hne0:st0.ws.length≠k+3:=fun he=>by rw[y6,beq_eq.mpr he] at j;cases j
         cases i:beq (succ (h9 st0.ws)) (succ (k+2))
         . simp only[↓reduceIte,ae,af];have hne1:succ st0.ws.length≠k+3:=fun he=>by rw[y6,beq_eq.mpr he] at i;cases i
           have x:succ (h9 st0.ws) < succ (k+2):=by rw[y6];omega
           rcases d with hb | hu
           . left;exact eP M (2^pairs.length - 1) (f8 lanes.length) (succ (k+2)) (h9 st0.ws) st0.ls st0.pz _ st0.ws p x hb
           . right;rw[<- m9];exact Ai (f8 lanes.length) (succ (k+2)) (h9 st0.ws) st0.ls st0.pz true _ st0.ws g (by rw[y6];omega) (ble_eq.mpr (by rw[y6];omega)).symm st0.ws [] rfl hu
         . simp only[↓reduceIte,af];have u:succ (h9 st0.ws)=succ (k+2):=beq_eq.mp i;rcases d with hb | hu
           . left;rw[<- m9];exact eO (succ (k+2)) (h9 st0.ws) st0.ls st0.pz _ st0.ws p g n r u hb
           . right;rw[<- m9];exact Ai (f8 lanes.length) (succ (k+2)) (h9 st0.ws) st0.ls st0.pz true _ st0.ws g (by rw[y6];omega) (ble_eq.mpr (by rw[y6];omega)).symm st0.ws [] rfl hu
       . simp only[↓reduceIte,af];have v:h9 st0.ws=succ (k+2):=beq_eq.mp j;rcases d with hb | hu
         . left;rw[v] at hb;rw[<- m9];exact eN (f8 lanes.length) (succ (k+2)) st0.ls st0.pz _ st0.ws p g hb
         . right
           have z0:false=ble (succ (h9 st0.ws)) (succ (k+2)):=by
            cases z:ble (succ (h9 st0.ws)) (succ (k+2))
            . rfl
            . have:=ble_eq.mp z;omega
           rw[<- m9];exact Ai (f8 lanes.length) (succ (k+2)) (h9 st0.ws) st0.ls st0.pz false _ st0.ws g (by omega) z0 st0.ws [] rfl hu
     . simp only[e,↓reduceIte] at d ⊢
       cases hc:beq (d4 false st0.ws) (2^pairs.length - 1)
       . simp[hc] at d
       . simp only[hc,↓reduceIte,AN,bs,ae] at d ⊢;rw[beq_eq.mp e] at d;rw[R5 M (2^pairs.length - 1) (f8 lanes.length) (succ (k+2)) st0.ls st0.pz _ st0.ws];exact d
lemma gC {M y:ℕ} {xh:ℕ->ad ℕ} {n:W (ℕ×ℕ)} {f:W (ℕ×ℕ)}
  (hp:∀ pq ∈ n,M.testBit pq.1=true/\y.testBit pq.1=true /\
            M.testBit pq.2=true/\y.testBit pq.2=false)
  (xn:∀ p ∈ f,p.1&&&M=p.1/\y&&&p.1≠0/\y&&&p.1≠p.1 /\
   1<=p.2/\¬ l5 (e8 p.1) (g4 p.1) (y&&&p.1) (p.2 - 1) 1 (xh p.1))
  {k ls pz:ℕ} {nb:ac} {zs:W ℕ} {ws:W J}
  (yf:(ws.map J.tt).Nodup) (yb:∀ w ∈ ws,d9 M n f w)
  (xx:t4 xh f (k+3) nb.toNat pz ws)
  (ue:n9 (e8 M) (g4 M) y nb.toNat ls zs (ws.map J.tt).toFinset)
  (va:zs.length<=k+3) (vl:ws.map J.tt≠[y]) :
  ∃ (c:i9) (nb':ac),
   (if !nb||beq ws.length (k+4) then
     d4 false ws=2^n.length - 1/\nb'=false /\
     c ∈ i7 M (2^n.length - 1) (f8 f.length) false (k+3) ws.length ls pz ws ws [] 0
    else
     (nb'=true/\c ∈ i7 M (2^n.length - 1) (f8 f.length) true (k+3) ws.length ls pz ws ws [] 0) \/
     (nb'=false/\c ∈ x3 M (2^n.length - 1) (f8 f.length) (k+3) ws.length ls pz ws ws [] 0)) /\
   ∃ zs',zs'.length<=k+2 /\
    (c.ws.map J.tt).Nodup/\(∀ w ∈ c.ws,d9 M n f w) /\
    t4 xh f (k+2) nb'.toNat c.pz c.ws /\
    n9 (e8 M) (g4 M) y nb'.toNat c.ls zs' (c.ws.map J.tt).toFinset:=by
 have uz:=o6 ue
 cases zs with
 | nil =>
  obtain ⟨x,rfl,hx⟩:=Q7 yf ue;exact absurd (by simp[hx]) vl
 | cons z zs' =>
  let z0:=2^n.length - 1;let gd:=f8 f.length
  have xv:∀ l < f.length,32<=c7 pz l :=
   (w3 f.length pz xx.1).mp (G9 xn yf yb xx uz va)
  have hle':zs'.length<=k+2:=by simp only[bg] at va;omega
  have x2:∀ (nu_c:ℕ) (g:ad ℕ) (zx:j2 (e8 M) (g4 M) y nu_c zs' (insert z g))
    (chkT chkS:ac) (cls zi:ℕ) (m:W J),
    (m.map J.tt).Nodup->(∀ w ∈ m,d9 M n f w) ->
    (m.map J.tt).toFinset=insert z g ->
    (chkT=true->m.length=k+3)->(chkS=true->m.length=k+2) ->
    ⟨cls,zi,m⟩ ∈ C7 z0 chkT chkS cls zi m:=by
   intro nu_c g zx chkT chkS cls zi m hnc u zh hT hS;unfold C7;cases chkT
   . simp only[ae,↓reduceIte]
     cases chkS
     . simp
     . have hd:=Ah hp hnc u (zh ▸ zx) hle' (hS rfl);simp[hd,z0]
   . have h0:=E4 hp hnc u (zh ▸ zx) hle' (hT rfl);simp[h0,z0]
  rcases ue with ⟨s',⟨⟨A,g,⟨a_tt,b_tt,ut,rfl,hz⟩,y1,xo,hs,rfl⟩,zl⟩ |
            ⟨vi,⟨A,g,⟨a_tt,rfl,hz⟩,y1,xo,hs,rfl⟩,zl⟩⟩
  . have zx:=o6 zl;have xr:z ∉ g:=fun hm=>xo (hs ▸ bw _ hm);have xj:=p4 zx;rw[bv xr] at xj;have ya:a_tt ∈ ws.map J.tt:=aF.mp (hs ▸ bx _ (by simp));have us:b_tt ∈ ws.map J.tt:=aF.mp (hs ▸ bx _ (by simp));obtain ⟨wa,yo,rfl⟩:=az.mp ya;obtain ⟨wb,yn,rfl⟩:=az.mp us;have uv:wa≠wb:=fun he=>ut (congrArg J.tt he)
    have go:∀ {d:ac} {nu_out:ℕ} {a b:J} {l0 l1 t:W J},
      nu_out<=nb.toNat ->
      ws=l0++(a::(l1++(b::t))) ->
      (ws.map J.tt).toFinset=({a.tt,b.tt}:ad ℕ) ∪ g ->
      z ∈ e8 M a.tt b.tt ->
      (ls=0\/ls=a.tt\/ls=b.tt\/ls < z) ->
      n9 (e8 M) (g4 M) y nu_out z zs' (insert z g) ->
      (∀ m:W J,(m.map J.tt).Nodup->(∀ w ∈ m,d9 M n f w) ->
       (m.map J.tt).toFinset=insert z g->d4 d m=z0) ->
      ∃ c ∈ i7 M z0 gd d (k+3) ws.length ls pz ws ws [] 0,
       ∃ zs',zs'.length<=k+2 /\
        (c.ws.map J.tt).Nodup/\(∀ w ∈ c.ws,d9 M n f w) /\
        t4 xh f (k+2) nu_out c.pz c.ws /\
        n9 (e8 M) (g4 M) y nu_out c.ls zs' (c.ws.map J.tt).toFinset:=by
     intro d nu_out a b l0 l1 t uo xi ua hz' ud xf ur;have q:=o6 xf;let r:=l0++l1++t
     have ze:ws.Perm (a::b::r):=by
      rw[xi];have p1:(l0++(a::(l1++(b::t)))).Perm (a::(l0++(l1++(b::t)))):=BE
      have p2:(l0++(l1++(b::t))).Perm (b::(l0++l1++t)):=by
       simpa[bd] using (BE (l₁:=l0++l1) (a:=b) (l₂:=t))
      exact p1.trans (p2.cons a)
     have xg:((a::b::r).map J.tt).Nodup:=(ze.map J.tt).nodup_iff.mp yf;have xm:a.tt ∉ r.map J.tt:=fun hm=>(bf.mp xg).1 (ch _ hm);have yl:b.tt ∉ r.map J.tt:=(bf.mp (bf.mp xg).2).1;have xd:(r.map J.tt).Nodup:=(bf.mp (bf.mp xg).2).2;have hab':a.tt≠b.tt:=fun he=>(bf.mp xg).1 (by simp[he]);have ul:ws.length=r.length+2:=by simpa using ze.length_eq
     have zg:d9 M n f a:=yb a (ze.mem_iff.mpr (by simp));have xc:d9 M n f b:=yb b (ze.mem_iff.mpr (by simp));have xb:∀ w ∈ r,d9 M n f w:=fun w hw=>yb w (ze.mem_iff.mpr (by simp[hw]));have z2:=bi.mp hz'
     have uq:v7 M z ws=true :=
      Hd z2.2.1 z2.2.2 (fun hm=>xo (aF.mpr hm))
     have un:i5 ls a.tt b.tt z=true:=iH ls a.tt b.tt z ud
     have ux:∃ e:ac,z=if e then a.tt|||b.tt else a.tt&&&b.tt:=by
      simp only[bh,bj] at z2;rcases z2.1 with h | h
      . exact ⟨false,h⟩
      . exact ⟨true,h⟩
     obtain ⟨e,zw⟩:=ux;let ys:=if e then a.lo|||b.lo else a.lo&&&b.lo;let yx:=if e then a.hi|||b.hi else a.hi&&&b.hi;let ye:=ys^^^yx;let yr:=ys&&&ye;let za:=if e then a.a&&&b.a else a.a|||b.a;let zb:=if e then a.b|||b.b else a.b&&&b.b;let zc:=za|||zb;let vd:=ye^^^yr;let znc:=o2 f.length^^^zc;let nw:J:=⟨z,ys,yx,yr,ye,vd,za,zb,zc,znc⟩
     have zr:d9 M n f nw:=by
      cases e<;>simp only[↓reduceIte,ae] at zw ys yx ye yr za zb zc nw ⊢
      . subst zw;exact iJ zg xc
      . subst zw;exact iZ zg xc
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
     let o:ac:=decide (a.tt ∈ g);let zu:ac:=decide (b.tt ∈ g);let zd:=(pz+(a.c&&&b.c)) - nw.c;have yg:=cK (nw:=nw) e zg xc zw rfl hz' ze (dM xx uo) xv o zu;have zm:=yg.1;have zn:=yg.2.1
     have ym:∃ m zi,
       m=(match o,zu with | false,false=>nw::r | true,false=>nw::a::r | false,true=>nw::b::r | true,true=>nw::a::b::r) /\
       zi=(match o,zu with | false,false=>zd | true,false=>zd - a.c | false,true=>zd - b.c | true,true=>(zd - a.c) - b.c) /\
       (m.map J.tt).Nodup/\(∀ w ∈ m,d9 M n f w) /\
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
     obtain ⟨m,zi,zv,zq,hnc,u,zh,s⟩:=ym;have hstep_inv':t4 xh f (k+2) nu_out zi m:=by rw[zv,zq];exact zm
     have zf:zi&&&gd=gd:=G9 xn hnc u hstep_inv' (zh ▸ q) hle'
     have xt:zd&&&gd=gd:=by
      rw[w3 f.length zd zn];intro l hl;have yq:=(w3 f.length zi hstep_inv'.1).mp zf l hl
      have hsub_le:c7 zi l<=c7 zd l:=by
       rw[zq];have zt:=n6 zg;have xq:=n6 xc
       have uu:∀ j < f.length,31<=c7 zd j:=by
        intro j hj;have hq:c7 zd j+c7 nw.c j=c7 pz j+c7 (a.c&&&b.c) j:=(yg.2.2 j hj).2;have:=xv j hj;have:=(n6 zr).2 j hj |>.1;omega
       cases o<;>cases zu
       . exact le_refl _
       . rw[(m5 f.length zd b.c zn xq.1 (fun j hj=>by
          have:=uu j hj;have:=(xq.2 j hj).1;omega)).2 l hl];omega
       . rw[(m5 f.length zd a.c zn zt.1 (fun j hj=>by
          have:=uu j hj;have:=(zt.2 j hj).1;omega)).2 l hl];omega
       . have ub:=m5 f.length zd a.c zn zt.1 (fun j hj=>by
          have:=uu j hj;have:=(zt.2 j hj).1;omega)
         have vg:=m5 f.length (zd - a.c) b.c ub.1 xq.1 (fun j hj=>by
          rw[ub.2 j hj];have:=uu j hj;have:=(zt.2 j hj).1;have:=(xq.2 j hj).1;omega)
         rw[vg.2 l hl,ub.2 l hl];omega
      omega
     have uh:d4 d m=z0:=ur m hnc u zh
     have zz:lor (lor (lor 0 (d4 d l0)) (d4 d l1)) (d4 d t)=d4 d r:=by
      simp[r,B8,bk]
     have uw:⟨z,zi,m⟩ ∈ k7 M z0 gd d (k+3) ws.length ls pz ws a b (e7 d a) (e7 d b)
       (lor (lor 0 (d4 d l0)) (d4 d l1)) r t e:=by
      unfold k7
      have hpor':i5 ls a.tt b.tt (if e then lor a.tt b.tt else land a.tt b.tt)=true:=by
       cases e<;>simp only[↓reduceIte,ae] at zw ⊢<;>simpa[i4,j0,<- zw] using un
      have hfr':(if e then n8 M z ws else n7 z ws)=true:=by
       cases e<;>simp only[↓reduceIte,ae]
       . exact cO uq
       . exact cV uq
      have vc:∀ p ∈ f,p.1≠0:=fun p hp h0=>(xn p hp).2.1 (by rw[h0,CR])
      have uc:(if e then sub pz (lor (land a.b b.nc) (land b.b a.nc))
        else sub pz (lor (land a.a b.nc) (land b.a a.nc)))=zd:=by
       have h1:=fZ vc zg xc xx.1 xv (fun l hl=>(xx.2 l hl).1) e;simpa[zd,nw,zc,za,zb] using h1
      have yj:beq (land zd gd) gd=true:=beq_eq.mpr xt;simp only[hpor',uc,yj,ai,ae,↓reduceIte]
      have xl:lor (lor (lor (lor 0 (d4 d l0)) (d4 d l1)) (d4 d t)) (if d then ye else yr) =
        e7 d nw|||d4 d r:=by
       rw[zz,j0,bl];cases d<;>rfl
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
       have vf:gd>>>5=o2 f.length:=dN f.length
       cases e<;>simp only[↓reduceIte,ae] at zw ⊢<;>simp[nw,zw,ys,yx,ye,yr,vd,za,zb,zc,znc,vf]
      have uy:(if e then lor a.tt b.tt else land a.tt b.tt)=z:=by
       cases e<;>simp[zw]
      have yy:land (if e then lor a.lo b.lo else land a.lo b.lo)
        (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi))=nw.s0:=by
       cases e<;>rfl
      have yz:xor (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi))
        (land (if e then lor a.lo b.lo else land a.lo b.lo) (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi)))=nw.a0:=by
       cases e<;>rfl
      have yw:lor (lor (lor (lor 0 (d4 d l0)) (d4 d l1)) (d4 d t))
        (if d then xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi)
         else land (if e then lor a.lo b.lo else land a.lo b.lo) (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi))) =
        e7 d nw|||d4 d r:=by
       cases e<;>simpa[ys,yx,ye,yr,i4,j0,u6] using xl
      rw[y2,uy,yw,zz,yz,yy];simp only[hfr',ai,ae,↓reduceIte,bp]
      cases x1:o<;>cases yu:zu<;>simp only[x1,yu] at zv zq
      . subst zv;subst zq;left;left;left;have zo:ble (sub ws.length 1) (k+3)=true:=ble_eq.mpr (by change ws.length - 1<=k+3;simp at s;omega);have zj:beq (e7 d nw|||d4 d r) z0=true:=by simpa[beq_eq,o7] using uh
        have ve:(!(d&&beq ws.length (k+3))||(beq (lor (d4 d r) nw.s0) z0||beq (lor (d4 d r) nw.a0) z0))=true:=by
         cases ui:d&&beq ws.length (k+3)
         . simp
         . simp only[ai,ao];obtain ⟨rfl,v2⟩:=ag.mp ui;have hlen0':=beq_eq.mp v2;exact eB hp hnc u (zh ▸ q) hle' (by simp;omega)
        simp only[zo,zj,ve,BF,↓reduceIte]
        exact x2 nu_out g q false (d&&beq ws.length (k+3)) z zd (nw::r) hnc u zh (by simp)
         (fun h=>by have yv:=beq_eq.mp (ag.mp h).2;simp;omega)
      . subst zv;subst zq;left;right;have zo:ble ws.length (k+3)=true:=ble_eq.mpr (by simp at s;omega);have xe:beq (land (sub zd b.c) gd) gd=true:=beq_eq.mpr zf
        have zj:beq (lor (e7 d nw|||d4 d r) (e7 d b)) z0=true:=by
         rw[beq_eq,j0,<- uh,o7,o7];apply aw;intro i;simp only[au]
         cases (e7 d nw).testBit i<;>cases (d4 d r).testBit i<;>cases (e7 d b).testBit i<;>rfl
        have u2:(!(d&&beq (succ ws.length) (k+3))||C9 z0 (d4 d r) nw.s0 nw.a0 b.s0 b.a0)=true:=by
         cases ui:d&&beq (succ ws.length) (k+3)
         . simp
         . simp only[ai,ao];obtain ⟨rfl,yh⟩:=ag.mp ui;have hlen1':=beq_eq.mp yh;exact Gy hp hnc u (zh ▸ q) hle' (by simp;omega)
        simp only[zo,xe,zj,u2,BZ,BF,↓reduceIte]
        exact x2 nu_out g q (d&&beq ws.length (k+3)) (d&&beq (succ ws.length) (k+3)) z (zd - b.c) (nw::b::r) hnc u zh
         (fun h=>by have yv:=beq_eq.mp (ag.mp h).2;simp;omega)
         (fun h=>by have yv:=beq_eq.mp (ag.mp h).2;simp;omega)
      . subst zv;subst zq;left;left;right;have zo:ble ws.length (k+3)=true:=ble_eq.mpr (by simp at s;omega);have xe:beq (land (sub zd a.c) gd) gd=true:=beq_eq.mpr zf
        have zj:beq (lor (e7 d nw|||d4 d r) (e7 d a)) z0=true:=by
         rw[beq_eq,j0,<- uh,o7,o7];apply aw;intro i;simp only[au]
         cases (e7 d nw).testBit i<;>cases (d4 d r).testBit i<;>cases (e7 d a).testBit i<;>rfl
        have u2:(!(d&&beq (succ ws.length) (k+3))||C9 z0 (d4 d r) nw.s0 nw.a0 a.s0 a.a0)=true:=by
         cases ui:d&&beq (succ ws.length) (k+3)
         . simp
         . simp only[ai,ao];obtain ⟨rfl,yh⟩:=ag.mp ui;have hlen1':=beq_eq.mp yh;exact Gy hp hnc u (zh ▸ q) hle' (by simp;omega)
        simp only[zo,xe,zj,u2,BZ,BF,↓reduceIte]
        exact x2 nu_out g q (d&&beq ws.length (k+3)) (d&&beq (succ ws.length) (k+3)) z (zd - a.c) (nw::a::r) hnc u zh
         (fun h=>by have yv:=beq_eq.mp (ag.mp h).2;simp;omega)
         (fun h=>by have yv:=beq_eq.mp (ag.mp h).2;simp;omega)
      . subst zv;subst zq;right;have zo:ble (succ ws.length) (k+3)=true:=ble_eq.mpr (by simp at s;omega);have xe:beq (land (sub (sub zd a.c) b.c) gd) gd=true:=beq_eq.mpr zf;simp only[zo,xe,BF,↓reduceIte]
        exact x2 nu_out g q (d&&beq (succ ws.length) (k+3)) (d&&beq (succ (succ ws.length)) (k+3)) z ((zd - a.c) - b.c) (nw::a::b::r) hnc u zh
         (fun h=>by have yv:=beq_eq.mp (ag.mp h).2;simp;omega)
         (fun h=>by have yv:=beq_eq.mp (ag.mp h).2;simp;omega)
     have yt:⟨z,zi,m⟩ ∈ i7 M z0 gd d (k+3) ws.length ls pz ws ws [] 0:=by
      have u3:⟨z,zi,m⟩ ∈ i7 M z0 gd d (k+3) ws.length ls pz ws (l0++(a::(l1++(b::t)))) [] 0:=by
       apply cX l0 [] 0 l1 t ⟨z,zi,m⟩;have vh:e5 (l0.reverse++[]) l1.reverse t=r:=by simp[e5,r]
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
    . have yd:d4 false ws=z0:=by
       rcases Bool.or_eq_true_iff.mp xk with hnb0 | xz
       . cases nb with
         | false=>exact Ak hp yb uz
         | true=>simp at hnb0
       . exact E4 hp yf yb uz va (beq_eq.mp xz)
      have zk:n9 (e8 M) (g4 M) y 0 z zs' (insert z g):=by
       rcases Bool.or_eq_true_iff.mp xk with hnb0 | xz
       . cases nb with
         | false=>simpa using zl
         | true=>simp at hnb0
       . have hlen_t:ws.length=k+4:=beq_eq.mp xz
         have hwr:ws.length<=g.card+2:=by
          rw[<- cb J.tt,<- bR yf,hs];have h1:=cf ({wa.tt,wb.tt}:ad ℕ) g;have h2:=ct wa.tt {wb.tt};simp at h2;omega
         have vb:(insert z g).card=zs'.length+1:=by
          rw[bv xr];omega
         exact cR zl vb
      have xp:∀ (m:W J),(m.map J.tt).Nodup->(∀ w ∈ m,d9 M n f w) ->
        (m.map J.tt).toFinset=insert z g->d4 false m=z0:=fun m _ u zh =>
       Ak hp u (zh ▸ o6 zk)
      obtain ⟨l0,l1,t,xi | xi⟩:=Hr yo yn uv
      . obtain ⟨c,hc,rest_ex⟩:=go (d:=false) (nu_out:=0) (Nat.zero_le _) xi hs hz xu zk xp;exact ⟨c,false,by simp[xk,yd,hc,z0,gd],rest_ex⟩
      . obtain ⟨c,hc,rest_ex⟩:=go (d:=false) (nu_out:=0) (Nat.zero_le _) xi (by rw[hs,BT]) (Ho M wa.tt wb.tt ▸ hz) (by tauto) zk xp;exact ⟨c,false,by simp[xk,yd,hc,z0,gd],rest_ex⟩
    . have vj:nb=true:=by
       cases nb with
       | false=>simp at xk
       | true=>rfl
      subst vj
      have yc:beq ws.length (k+4)=false:=by
       cases hb:beq ws.length (k+4)
       . rfl
       . exfalso;exact xk (by simp[hb])
      obtain ⟨l0,l1,t,xi | xi⟩:=Hr yo yn uv
      . obtain ⟨c,hc,rest_ex⟩:=go (d:=true) (nu_out:=1) (le_refl _) xi hs hz xu zl (fun _ _ u zh=>G7 hp u (zh ▸ zx));exact ⟨c,true,by simp[yc,hc,z0,gd],rest_ex⟩
      . obtain ⟨c,hc,rest_ex⟩:=go (d:=true) (nu_out:=1) (le_refl _) xi (by rw[hs,BT]) (Ho M wa.tt wb.tt ▸ hz) (by tauto) zl (fun _ _ u zh=>G7 hp u (zh ▸ zx));exact ⟨c,true,by simp[yc,hc,z0,gd],rest_ex⟩
  . cases nb with
    | false=>simp at vi
    | true =>
     have zk:n9 (e8 M) (g4 M) y 0 z zs' (insert z g):=by simpa using zl
     have xs:=o6 zk;have xr:z ∉ g:=fun hm=>xo (hs ▸ bw _ hm);have xj:=p4 xs;rw[bv xr] at xj;have ya:a_tt ∈ ws.map J.tt:=aF.mp (hs ▸ bx _ (by simp));obtain ⟨a,uj,rfl⟩:=az.mp ya;have z2:=bi.mp hz;have xw:z=M^^^a.tt:=bj.mp z2.1
     have uk:ws.length<=k+3:=by
      rw[<- cb J.tt,<- bR yf,hs];have:=cf ({a.tt}:ad ℕ) g;rw[cd] at this;omega
     have uq:v7 M z ws=true :=
      Hd z2.2.1 z2.2.2 (fun hm=>xo (aF.mpr hm))
     have um:C8 ls a.tt z=true:=gX ls a.tt z (by
      rcases y1 with h0 | hm | v1
      . exact inl h0
      . exact inr (inl (bj.mp hm))
      . exact inr (inr v1))
     obtain ⟨l0,t,xi⟩:=AX uj;let r:=l0++t;have ze:ws.Perm (a::r):=by rw[xi];exact BE
     have yp:((a::r).map J.tt).Nodup:=(ze.map J.tt).nodup_iff.mp yf;have xm:a.tt ∉ r.map J.tt:=(bf.mp yp).1;have xd:(r.map J.tt).Nodup:=(bf.mp yp).2;have ul:ws.length=r.length+1:=by simpa using ze.length_eq
     have zg:d9 M n f a:=yb a uj;have xb:∀ w ∈ r,d9 M n f w:=fun w hw=>yb w (ze.mem_iff.mpr (by simp[hw]));let nw:J:=⟨z,z0^^^a.lo,z0^^^a.hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩
     have zr:d9 M n f nw:=by
      subst xw;exact iK (fun pq h=>⟨(hp pq h).1,(hp pq h).2.2.1⟩) (fun p h=>(xn p h).1) zg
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
     let o:ac:=decide (a.tt ∈ g);have yg:=cP (nw:=nw) (fun p h=>(xn p h).1) zg xw rfl hz ze xx xv o;have zm:=yg.1;have zn:=yg.2.1;have xa:z ∉ r.map J.tt:=fun hm=>xr (zy z |>.mp hm).1;have xy:z≠a.tt:=fun he=>xo (hs ▸ by simp[he])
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
     have zf:zi&&&gd=gd:=G9 xn z1 u zm (zh ▸ xs) hle'
     have xt:(pz - a.c)&&&gd=gd:=by
      rw[w3 f.length (pz - a.c) zn];intro l hl;have yq:=(w3 f.length zi zm.1).mp zf l hl
      cases x1:o<;>simp only[zi,x1,↓reduceIte,ae] at yq
      . exact yq
      . have zt:=n6 zg
        have ub:=m5 f.length (pz - a.c) a.c zn zt.1
         (fun j hj=>by rw[(yg.2.2 j hj).2];have:=xv j hj;have:=(zt.2 j hj).1;omega)
        rw[ub.2 l hl] at yq;omega
     have yi:d4 false m=z0:=Ak hp u (zh ▸ xs)
     have zz:lor (lor 0 (d4 false l0)) (d4 false t)=d4 false r:=by
      simp[r,B8]
     have vk:⟨z,zi,m⟩ ∈ H6 M z0 gd (k+3) ws.length ls pz ws a (lor 0 (d4 false l0)) r t:=by
      unfold H6;have hpor':C8 ls a.tt (xor M a.tt)=true:=by simpa[u6,<- xw] using um
      have hpz0':beq (land (sub pz a.c) gd) gd=true:=beq_eq.mpr xt;have hfr':v7 M (xor M a.tt) ws=true:=by simpa[u6,<- xw] using uq
      simp only[hpor',ai,ae,↓reduceIte,hpz0',hfr',bp]
      have y2:(⟨xor M a.tt,xor z0 a.lo,xor z0 a.hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩:J)=nw:=by
       simp[nw,xw]
      have xl:lor (lor (lor 0 (d4 false l0)) (d4 false t)) a.a0 =
        e7 false nw|||d4 false r:=by
       rw[zz,j0,bl];rfl
      rw[y2,xl,show xor M a.tt=z from xw.symm]
      cases x1:o<;>simp only[m,zi,x1,↓reduceIte,ae] at z1 u zh s zf yi ⊢
      . left;have zo:ble ws.length (k+3)=true:=ble_eq.mpr uk;have zj:beq (e7 false nw|||d4 false r) z0=true:=by simpa[beq_eq,o7] using yi
        simp[zo,zj]
      . right;have zo:ble (succ ws.length) (k+3)=true:=ble_eq.mpr (by simp at s;omega);have xe:beq (land (sub (sub pz a.c) a.c) gd) gd=true:=beq_eq.mpr zf
        have zj:beq (lor (e7 false nw|||d4 false r) a.s0) z0=true:=by
         rw[beq_eq,j0,<- yi,o7,o7];apply aw;intro i;simp only[au]
         change ((e7 false nw).testBit i||(d4 false r).testBit i||(e7 false a).testBit i) =
             ((e7 false nw).testBit i||((e7 false a).testBit i||(d4 false r).testBit i))
         cases (e7 false nw).testBit i<;>cases (d4 false r).testBit i<;>cases (e7 false a).testBit i<;>rfl
        simp only[zo,xe,zj,BF,↓reduceIte,BL];rfl
     have ug:⟨z,zi,m⟩ ∈ x3 M z0 gd (k+3) ws.length ls pz ws ws [] 0:=by
      have u3:⟨z,zi,m⟩ ∈ x3 M z0 gd (k+3) ws.length ls pz ws (l0++(a::t)) [] 0:=by
       apply eG l0 [] 0 t ⟨z,zi,m⟩;simpa[r] using vk
      rwa [<- xi] at u3
     have uf:beq ws.length (k+4)=false:=by
      cases hb:beq ws.length (k+4)
      . rfl
      . have:=beq_eq.mp hb;omega
     exact ⟨⟨z,zi,m⟩,false,by simp[uf,ug,z0,gd],zs',hle',z1,u,zm,zh ▸ zk⟩
lemma Gw {M target:ℕ} {avM_fn:ℕ->ad ℕ} {pairs:W (ℕ×ℕ)} {lanes:W (ℕ×ℕ)}
  (z:target≠0) (y:target≠M)
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  (t:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1<=p.2/\¬ l5 (e8 p.1) (g4 p.1) (target&&&p.1) (p.2 - 1) 1 (avM_fn p.1)) :
  ∀ (k:ℕ) (nb:ac) (ls pz:ℕ) (zs:W ℕ) (ws:W J),
   (ws.map J.tt).Nodup->(∀ w ∈ ws,d9 M pairs lanes w) ->
   t4 avM_fn lanes k nb.toNat pz ws ->
   n9 (e8 M) (g4 M) target nb.toNat ls zs (ws.map J.tt).toFinset ->
   zs.length<=k ->
   k8 M target (M^^^target) (2^pairs.length - 1) (f8 lanes.length) k nb ls pz ws=true:=by
 intro k;induction k with
 | zero =>
  intro nb ls pz zs ws e _ _ d f;have z0:zs=[]:=AG (by omega);subst z0;obtain ⟨x,rfl,hx⟩:=Q7 e d
  cases nb<;>simp[k8,y3,Hm,hx]
 | succ k ih =>
  cases k with
  | zero =>
   intro nb ls pz zs ws e _ _ d f
   cases nb
   . unfold k8 y3;simp only[ae,↓reduceIte];exact Al e (o6 d) f
   . unfold k8 y3;simp only[↓reduceIte];exact Al e (o6 d) f
  | succ k =>
   cases k with
   | zero =>
    intro nb ls pz zs ws e m _ d f
    cases nb
    . unfold k8 y3;simp only[ae,↓reduceIte];exact Gt e (fun w hw=>(m w hw).sub) z y (o6 d) f
    . unfold k8 y3;simp only[↓reduceIte];exact Gt e (fun w hw=>(m w hw).sub) z y (o6 d) f
   | succ k =>
    intro nb ls pz zs ws e m j d f
    have o:ws.length<=k+4:=by
     have hc:=p4 (o6 d);rw[bR e,cb] at hc;omega
    have n:∀ l < lanes.length,32<=c7 pz l :=
     (w3 lanes.length pz j.1).mp (G9 t e m j (o6 d) f)
    apply eI (M:=M) (target:=target) (pairs:=pairs) (lanes:=lanes) (M^^^target) k nb ⟨ls,pz,ws⟩
     e m j.1 n o
    rw[af]
    by_cases hg:ws.map J.tt=[target]
    . left;simp[Hm,hg]
    . right;obtain ⟨c,nb',i,zs',hle',hnc,q,h,g⟩:=gC hp t e m j d f hg;unfold o4;simp only[y6]
      by_cases r:(!nb||beq ws.length (k+4))=true
      . simp only[r,↓reduceIte] at i ⊢;obtain ⟨s,rfl,v⟩:=i;have u:beq (d4 false ws) (2^pairs.length - 1)=true:=beq_eq.mpr s;simp only[u,↓reduceIte,AN,bs,bz];exact ⟨c,v,ih false c.ls c.pz zs' c.ws hnc q h g hle'⟩
      . simp only[r,ae,↓reduceIte,aq,AN,bs,af,bz] at i ⊢;rcases i with ⟨rfl,v⟩ | ⟨rfl,z1⟩
        . left;exact ⟨c,v,ih true c.ls c.pz zs' c.ws hnc q h g hle'⟩
        . right;exact ⟨c,z1,ih false c.ls c.pz zs' c.ws hnc q h g hle'⟩
def A4 (tt:ℕ):W (ℕ×ℕ)->ℕ
 | []=>0
 | (m,_)::rest=>(if beq (land tt m) 0 then 1 else 0)+64*A4 tt rest
def A5 (tt:ℕ):W (ℕ×ℕ)->ℕ
 | []=>0
 | (m,_)::rest=>(if beq (land tt m) m then 1 else 0)+64*A5 tt rest
lemma dE (tt:ℕ) (d:W (ℕ×ℕ)) :
  M7 (A4 tt d) d.length (fun l=>tt&&&(d.getD l (0,0)).1=0):=by
 induction d with
 | nil=>exact ⟨by simp[A4],fun l hl=>by simp at hl⟩
 | cons p e ih =>
  unfold A4;have f:(if beq (land tt p.1) 0 then 1 else 0)<=1:=by split_ifs<;>decide
  refine ⟨?_,fun l hl=>?_⟩
  . simp only[bg,cn,co];have:=ih.1;omega
  . cases l with
    | zero =>
     rw[q0];simp only[AT]
     have hm:((if beq (land tt p.1) 0 then 1 else 0)+64*A4 tt e) % 64 =
       (if beq (land tt p.1) 0 then 1 else 0):=by omega
     rw[hm];refine ⟨f,fun he=>?_⟩;simpa[beq_eq,i4] using he
    | succ l =>
     rw[p9]
     have hd:((if beq (land tt p.1) 0 then 1 else 0)+64*A4 tt e)/64 =
       A4 tt e:=by omega
     rw[hd];simpa[AU] using ih.2 l (dc hl)
lemma dF (tt:ℕ) (d:W (ℕ×ℕ)) :
  M7 (A5 tt d) d.length (fun l=>tt&&&(d.getD l (0,0)).1=(d.getD l (0,0)).1):=by
 induction d with
 | nil=>exact ⟨by simp[A5],fun l hl=>by simp at hl⟩
 | cons p e ih =>
  unfold A5;have f:(if beq (land tt p.1) p.1 then 1 else 0)<=1:=by split_ifs<;>decide
  refine ⟨?_,fun l hl=>?_⟩
  . simp only[bg,cn,co];have:=ih.1;omega
  . cases l with
    | zero =>
     rw[q0];simp only[AT]
     have hm:((if beq (land tt p.1) p.1 then 1 else 0)+64*A5 tt e) % 64 =
       (if beq (land tt p.1) p.1 then 1 else 0):=by omega
     rw[hm];refine ⟨f,fun he=>?_⟩;simpa[beq_eq,i4] using he
    | succ l =>
     rw[p9]
     have hd:((if beq (land tt p.1) p.1 then 1 else 0)+64*A5 tt e)/64 =
       A5 tt e:=by omega
     rw[hd];simpa[AU] using ih.2 l (dc hl)
lemma M4 {M:ℕ} {h:W (ℕ×ℕ)} {d:W (ℕ×ℕ)}
  {ws:W J} (o:∀ w ∈ ws,d9 M h d w) (i:ws.length<=63) :
  g0 ws < 64^d.length /\
  ∀ l < d.length,c7 (g0 ws) l=i2 ws l/\i2 ws l<=ws.length:=by
 induction ws with
 | nil =>
  exact ⟨Nat.pos_of_ne_zero (by positivity),fun l _=>⟨by simp[g0,i2,S8],by simp[i2]⟩⟩
 | cons w e ih =>
  have k:=o w (by simp);have m:∀ x ∈ e,d9 M h d x:=fun x hx=>o x (ch _ hx);have ⟨n,g⟩:=ih m (by simp only[bg] at i;omega);have f:=n6 k
  have j:=Ag d.length w.c (g0 e) f.1 n (fun l hl=>by
   have:=(f.2 l hl).1;have:=(g l hl).1;have:=(g l hl).2;simp only[bg] at i;omega)
  refine ⟨j.1,fun l hl=>?_⟩
  change c7 (w.c+g0 e) l=c7 w.c l+i2 e l /\
   c7 w.c l+i2 e l<=e.length+1
  rw[j.2 l hl,(g l hl).1];have:=(f.2 l hl).1;have:=(g l hl).2;exact ⟨rfl,by omega⟩
end Soundness
section CircP
def j1:ℕ:=36
def c6:ℕ:=68719476735
def g6:ℕ:=13850747026
lemma gW:c6=2^j1 - 1:=by decide +kernel
lemma B9 (r:ℕ):c6.testBit r=decide (r < j1):=by
 rw[gW,ax]
def Hs:W (Fin 6×Fin 6):=[(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,0),(1,1),(1,2),(1,3),(1,4),(1,5),(2,0),(2,1),(2,2),(2,3),(2,4),(2,5),(3,0),(3,1),(3,2),(3,3),(3,4),(3,5),(4,0),(4,1),(4,2),(4,3),(4,4),(4,5),(5,0),(5,1),(5,2),(5,3),(5,4),(5,5)]
def jG (p:Fin 6×Fin 6):W ac:=PEqualNP.Represents.oneEach p.1 p.2
def A8:W (W ac):=Hs.map jG
def a5:W ℕ:=[63,4032,258048,16515072,1056964608,67645734912,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040]
def Fi (M:ℕ):ad ℕ:=(a5.map (·&&&M)).toFinset.filter (fun w=>w≠0/\w≠M)
def d0 (M k:ℕ):Prop:=¬ l5 (e8 M) (g4 M) (g6&&&M) k 1 (Fi M)
def I1 (M:ℕ) (e:W (ℕ×ℕ)) (d:W (ℕ×ℕ)) (w:J):ac:=beq (land w.tt M) w.tt&&!beq w.tt 0&&!beq w.tt M&&beq w.lo (t7 e w.tt)&&beq w.hi (t6 e w.tt)&&beq w.s1 (xor w.lo w.hi)&&beq w.s0 (land w.lo w.s1)&&beq w.a0 (xor w.s1 w.s0)&&beq w.a (A4 w.tt d)&&beq w.b (A5 w.tt d)&&beq w.c (lor w.a w.b)&&beq w.nc (xor (o2 d.length) w.c)
def K0 (e:W (ℕ×ℕ)) (d:W (ℕ×ℕ)) (w:ℕ):J :=
 let lo:=t7 e w
 let hi:=t6 e w
 let s1:=xor lo hi
 let s0:=land lo s1
 let a0:=xor s1 s0
 let a:=A4 w d
 let b:=A5 w d
 let c:=lor a b
 let nc:=xor (o2 d.length) c
 ⟨w,lo,hi,s0,s1,a0,a,b,c,nc⟩
def w7:W ℕ->W ℕ->W ℕ
 | [],d=>d.reverse
 | x::xs,d=>if d.contains x then w7 xs d else w7 xs (x::d)
lemma S7 {M:ℕ} {e:W (ℕ×ℕ)} {d:W (ℕ×ℕ)} {w:J}
  (h:I1 M e d w=true):d9 M e d w:=by
 unfold I1 at h;simp only[ah,cj,beq_eq,i4,j0,u6] at h;obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨f,_⟩,_⟩,hlo⟩,hhi⟩,hs1⟩,hs0⟩,ha0⟩,ha⟩,hb⟩,hc⟩,hnc⟩:=h;refine ⟨f,hlo,hhi,hs1,hs0,ha0,?_,?_,hc,hnc⟩
 . rw[ha];exact dE w.tt d
 . rw[hb];exact dF w.tt d
def step (w:W ac) (g:Gate):W ac:=w++[g.op.eval (g.inputs.map fun i=>w.getD i false)]
def g7 (J:W (W ac)) (i:ℕ):ℕ:=y8 (J.map fun w=>w.getD i false)
lemma eV (J:W (W ac)) (i r:ℕ) :
  (J.map fun w=>w.getD i false).getD r false=(J.getD r []).getD i false:=by
 simp only[cw,List.getElem?_map];cases J[r]?<;>simp
lemma y0 (J:W (W ac)) (i r:ℕ) :
  (g7 J i).testBit r=(J.getD r []).getD i false:=by
 rw[g7,Bd,eV]
lemma Bm {J:W (W ac)} {r:ℕ} (h:r < J.length):J.getD r [] ∈ J:=by
 simp only[cw,cx h,Option.getD_some];exact cc h
lemma Bl {J:W (W ac)} {r:ℕ} (h:J.length<=r):J.getD r []=[]:=by
 simp[List.getElem?_eq_none h]
lemma eX {w:W ac} {g:Gate} {i:ℕ} (hi:i≠w.length) :
  (step w g).getD i false=w.getD i false:=by
 simp only[step,cw];rcases Nat.lt_or_gt_of_ne hi with h | h
 . rw[List.getElem?_append_left h]
 . rw[List.getElem?_eq_none (by simp;omega),List.getElem?_eq_none (by omega)]
lemma eW {w:W ac} {g:Gate} :
  (step w g).getD w.length false=g.op.eval (g.inputs.map fun i=>w.getD i false):=by
 simp[step]
lemma Hk (J:W (W ac)) (g:Gate) (r:ℕ) :
  (J.map (fun w=>step w g)).getD r []=if r < J.length then step (J.getD r []) g else []:=by
 simp only[cw,List.getElem?_map]
 by_cases h:r < J.length
 . simp[h]
 . simp[h]
lemma Br {J:W (W ac)} {L:ℕ} (hl:∀ w ∈ J,w.length=L) (g:Gate) {i:ℕ}
  (hi:i≠L):g7 (J.map (fun w=>step w g)) i=g7 J i:=by
 apply aw;intro r;rw[y0,y0,Hk]
 by_cases h:r < J.length
 . simp only[h,↓reduceIte];rw[eX (by rw[hl _ (Bm h)];exact hi)]
 . simp only[h,↓reduceIte];rw[Bl (cy h)]
lemma gE {J:W (W ac)} {L:ℕ} (hl:∀ w ∈ J,w.length=L) {i:ℕ}
  (hi:L<=i):g7 J i=0:=by
 apply aw;intro r;rw[y0,cp]
 by_cases h:r < J.length
 . exact List.getD_eq_default _ _ (by rw[hl _ (Bm h)];exact hi)
 . rw[Bl (cy h)];rfl
lemma hQ {J:W (W ac)} (hN:J.length=j1) (i r:ℕ) (hr:j1<=r) :
  (g7 J i).testBit r=false:=by
 rw[y0,Bl (by omega)];rfl
lemma Hq {x:ℕ} (hx:∀ r,j1<=r->x.testBit r=false):x&&&c6=x:=by
 apply aw;intro r;rw[ar,B9]
 by_cases h:r < j1<;>simp[h];exact hx r (cy h)
lemma Ht {x:ℕ} (hx:∀ r,j1<=r->x.testBit r=false):x|||c6=c6:=by
 apply aw;intro r;rw[au,B9]
 by_cases h:r < j1<;>simp[h];exact hx r (cy h)
def Bu (g:Gate):Prop:=g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)/\g.inputs.length<=2
lemma A6 {J:W (W ac)} {L:ℕ} (hl:∀ w ∈ J,w.length=L)
  (hN:J.length=j1) (g:Gate) (z:ℕ)
  (hz:∀ r,(r < j1->z.testBit r =
    g.op.eval (g.inputs.map fun i=>(J.getD r []).getD i false)) /\
   (j1<=r->z.testBit r=false)) :
  g7 (J.map (fun w=>step w g)) L=z:=by
 apply aw;intro r;rw[y0,Hk]
 by_cases h:r < J.length
 . simp only[h,↓reduceIte];have:=eW (w:=J.getD r []) (g:=g);rw[hl _ (Bm h)] at this;rw[this,(hz r).1 (hN ▸ h)]
 . simp only[h,↓reduceIte];rw[(hz r).2 (by omega)];rfl
def Hv:GateOp->ac
 | GateOp.not=>true
 | _=>false
def y5 (gs:W Gate):ℕ:=(gs.filter fun g=>Hv g.op).length
lemma cH (C:Circuit):y5 C.gates=PEqualNP.NotBracket.notCount C:=by
 unfold y5 PEqualNP.NotBracket.notCount;congr 1;apply List.filter_congr;intro g _
 cases g.op<;>rfl
lemma gG {J:W (W ac)} {L:ℕ} (hl:∀ w ∈ J,w.length=L)
  (hN:J.length=j1) (av:ad ℕ) (d:∀ i,k6 c6 av (g7 J i))
  (g:Gate) (hg:Bu g) :
  ∃ z,(k6 c6 av z\/(∃ a ∈ av,∃ b ∈ av,a≠b/\z ∈ e8 c6 a b) \/
    (g.op=GateOp.not/\∃ a ∈ av,z ∈ g4 c6 a)) /\
   g7 (J.map (fun w=>step w g)) L=z:=by
 obtain ⟨op,inputs⟩:=g;obtain ⟨l,n⟩:=hg;simp only[Set.mem_insert_iff,Set.mem_singleton_iff] at l;simp only at n;have hi:=hQ hN;have m:∀ r,j1<=r->c6.testBit r=false:=fun r hr=>by rw[B9];simp;omega
 have hmk':∀ r,r < j1->c6.testBit r=true:=fun r hr=>by rw[B9];simp;omega
 match inputs,n with
 | [],_ =>
  rcases l with rfl | rfl | rfl
  . refine ⟨c6,inl (inr (inl rfl)),A6 hl hN _ _ ?_⟩;intro r;exact ⟨fun hr=>by simp[hmk' r hr,GateOp.eval],m r⟩
  . refine ⟨0,inl (inl rfl),A6 hl hN _ _ ?_⟩;intro r;exact ⟨fun _=>by simp[GateOp.eval],fun _=>by simp⟩
  . refine ⟨c6,inl (inr (inl rfl)),A6 hl hN _ _ ?_⟩;intro r;exact ⟨fun hr=>by simp[hmk' r hr,GateOp.eval],m r⟩
 | [i],_ =>
  rcases l with rfl | rfl | rfl
  . refine ⟨g7 J i,inl (d i),A6 hl hN _ _ ?_⟩;intro r;exact ⟨fun _=>by simp[y0,GateOp.eval],hi i r⟩
  . refine ⟨g7 J i,inl (d i),A6 hl hN _ _ ?_⟩;intro r;exact ⟨fun _=>by simp[y0,GateOp.eval],hi i r⟩
  . refine ⟨c6^^^g7 J i,?_,A6 hl hN _ _ ?_⟩
    . rcases d i with h0 | h1 | k
      . left;right;left;simp[h0]
      . left;left;simp[h1]
      . by_cases f:c6^^^g7 J i=0
        . exact inl (inl f)
        . by_cases e:c6^^^g7 J i=c6
          . exact inl (inr (inl e))
          . exact inr (inr ⟨rfl,g7 J i,k,bi.mpr ⟨dd _,f,e⟩⟩)
    . intro r;exact ⟨fun hr=>by simp[hmk' r hr,y0,GateOp.eval],
       fun hr=>by simp[m r hr,hi i r hr]⟩
 | [i,j],_ =>
  rcases l with rfl | rfl | rfl
  . refine ⟨g7 J i&&&g7 J j,?_,A6 hl hN _ _ ?_⟩
    . by_cases f:g7 J i&&&g7 J j=0
      . exact inl (inl f)
      . by_cases e:g7 J i&&&g7 J j=c6
        . exact inl (inr (inl e))
        . rcases d i with hi0 | hi1 | p
          . simp[hi0] at f
          . left;rw[hi1,bo,Hq (hi j)];exact d j
          . rcases d j with hj0 | hj1 | o
            . simp[hj0] at f
            . left;rw[hj1,Hq (hi i)];exact d i
            . by_cases he:g7 J i=g7 J j
              . left;rw[he,cm];exact d j
              . exact inr (inl ⟨_,p,_,o,he,bi.mpr ⟨by simp,f,e⟩⟩)
    . intro r;exact ⟨fun _=>by simp[y0,GateOp.eval],fun hr=>by simp[hi i r hr]⟩
  . refine ⟨g7 J i|||g7 J j,?_,A6 hl hN _ _ ?_⟩
    . by_cases f:g7 J i|||g7 J j=0
      . exact inl (inl f)
      . by_cases e:g7 J i|||g7 J j=c6
        . exact inl (inr (inl e))
        . rcases d i with hi0 | hi1 | p
          . left;rw[hi0,BQ];exact d j
          . rw[hi1,bl,Ht (hi j)] at e;exact absurd rfl e
          . rcases d j with hj0 | hj1 | o
            . left;rw[hj0,cs];exact d i
            . rw[hj1,Ht (hi i)] at e;exact absurd rfl e
            . by_cases he:g7 J i=g7 J j
              . left;rw[he,Nat.or_self];exact d j
              . exact inr (inl ⟨_,p,_,o,he,bi.mpr ⟨by simp,f,e⟩⟩)
    . intro r;exact ⟨fun _=>by simp[y0,GateOp.eval],fun hr=>by simp[hi i r hr,hi j r hr]⟩
  . refine ⟨c6^^^g7 J i,?_,A6 hl hN _ _ ?_⟩
    . rcases d i with h0 | h1 | k
      . left;right;left;simp[h0]
      . left;left;simp[h1]
      . by_cases f:c6^^^g7 J i=0
        . exact inl (inl f)
        . by_cases e:c6^^^g7 J i=c6
          . exact inl (inr (inl e))
          . exact inr (inr ⟨rfl,g7 J i,k,bi.mpr ⟨dd _,f,e⟩⟩)
    . intro r;exact ⟨fun hr=>by simp[hmk' r hr,y0,GateOp.eval],
       fun hr=>by simp[m r hr,hi i r hr]⟩
 | _::_::_::_,h=>simp at h
def M8 (gs:W Gate) (J:W (W ac)):W (W ac):=gs.foldl (fun J g=>J.map (fun w=>step w g)) J
lemma gP (gs:W Gate) :
  ∀ J,M8 gs J=J.map (fun w=>gs.foldl step w):=by
 induction gs with
 | nil=>intro J;simp[M8]
 | cons g gs ih=>intro J;show M8 gs (J.map (fun w=>step w g))=_;rw[ih,CS];rfl
lemma gQ (gs:W Gate) (hg:∀ g ∈ gs,Bu g)
  (m:g6≠0) (l:g6≠c6) :
  ∀ (L:ℕ) (J:W (W ac)) (av:ad ℕ),(∀ w ∈ J,w.length=L)->J.length=j1 ->
   (∀ i,k6 c6 av (g7 J i))->∀ o,g7 (M8 gs J) o=g6 ->
   l5 (e8 c6) (g4 c6) g6 gs.length (y5 gs) av:=by
 induction gs with
 | nil =>
  intro L J av _ _ d o ho;rcases (ho ▸ d o) with h0 | h1 | hmem
  . exact absurd h0 m
  . exact absurd h1 l
  . exact hmem
 | cons g gs ih =>
  intro L J av hl hN d o ho;obtain ⟨z,hz,f⟩:=gG hl hN av d g (hg g (by simp))
  have hl':∀ w ∈ J.map (fun w=>step w g),w.length=L+1:=by
   intro w hw;obtain ⟨w0,k,rfl⟩:=az.mp hw;simp[step,hl w0 k]
  have hN':(J.map (fun w=>step w g)).length=j1:=by simp[hN]
  have e:y5 gs<=y5 (g::gs):=by
   unfold y5;rw[BD];split_ifs<;>simp
  rw[bg];rcases hz with hin | ⟨a,ha,b,hb,n,hz⟩ | ⟨j,a,ha,hz⟩
  . have hinv':∀ i,k6 c6 av (g7 (J.map (fun w=>step w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw[f];exact hin
     . rw[Br hl g hi];exact d i
    exact inl (E5 (ih (fun g hg'=>hg g (ch _ hg')) (L+1) _ av hl' hN' hinv' o ho) e)
  . have hinv':∀ i,k6 c6 (insert z av) (g7 (J.map (fun w=>step w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw[f];exact inr (inr (cg _ _))
     . rw[Br hl g hi];rcases d i with h0 | h1 | hm
       . exact inl h0
       . exact inr (inl h1)
       . exact inr (inr (cv hm))
    exact inr (inl ⟨a,ha,b,hb,n,z,hz,
     E5 (ih (fun g hg'=>hg g (ch _ hg')) (L+1) _ (insert z av) hl' hN' hinv' o ho) e⟩)
  . have hinv':∀ i,k6 c6 (insert z av) (g7 (J.map (fun w=>step w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw[f];exact inr (inr (cg _ _))
     . rw[Br hl g hi];rcases d i with h0 | h1 | hm
       . exact inl h0
       . exact inr (inl h1)
       . exact inr (inr (cv hm))
    have hnc_succ:y5 (g::gs)=y5 gs+1:=by
     unfold y5;rw[BD,ite_eq_left (by simp[Hv,j])];simp
    have h:y5 (g::gs) - 1=y5 gs:=by omega
    exact inr (inr ⟨by omega,a,ha,z,hz,
     h.symm ▸ ih (fun g hg'=>hg g (ch _ hg')) (L+1) _ (insert z av) hl' hN' hinv' o ho⟩)
lemma jB:A8.length=j1:=by decide +kernel
lemma Hu:∀ w ∈ A8,w.length=12:=by decide +kernel
lemma K8:g6≠0/\g6≠c6/\g6&&&c6=g6:=by decide +kernel
lemma hX:(AF 12).all (fun i =>
 let x:=g7 A8 i
 beq x 0||beq x c6||(a5.map (fun u=>land u c6)).contains x)=true:=by decide +kernel
lemma hW:y8 (Hs.map (fun p=>(13850747026:ℕ).testBit (6*p.1.val+p.2.val)))=g6:=by decide +kernel
def S2 (i j w:Nat):Nat:=Q0 (CH 2 i) fun pi=>Q0 (CH 2 j) fun pj=>AA (motive:=fun _=>Nat) (xor w (lor pi pj)) w (Bool.beq (beq (land w pi) 0) (beq (land w pj) 0))
lemma q5L (i j w:Nat):S2 i j w=if w.testBit i=w.testBit j then w else w^^^((2^i)|||(2^j)):=by
 unfold S2;rw[Bz,Bz,U0,U0];cases w.testBit i<;>cases w.testBit j<;>rfl
lemma dS (i j w k:Nat) :
  (S2 i j w).testBit k=w.testBit (Equiv.swap i j k):=by
 rw[q5L]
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
      BS,BZ]
     cases a:w.testBit i<;>cases b:w.testBit j<;>simp_all
 . rw[Equiv.swap_apply_of_ne_of_ne ki kj]
   split
   . rfl
   . simp[BN (Ne.symm ki),
      BN (Ne.symm kj)]
def n3:W (Nat×Nat)->Nat->Nat
 | [],w=>w
 | (i,j)::xs,w=>S2 i j (n3 xs w)
def Aw:W (Nat×Nat)->Equiv.Perm Nat
 | []=>Equiv.refl _
 | (i,j)::xs=>(Equiv.swap i j).trans (Aw xs)
lemma K6 (xs:W (Nat×Nat)) (w k:Nat) :
  (n3 xs w).testBit k=w.testBit (Aw xs k):=by
 induction xs generalizing k with
 | nil=>rfl
 | cons p tail ih =>
  rcases p with ⟨i,j⟩;exact (dS i j _ k).trans (ih _)
lemma dQ (xs:W (Nat×Nat)):CP (n3 xs):=by
 intro x y eq;apply aw;intro k;obtain ⟨j,rfl⟩:=(Aw xs).surjective k;simpa only[K6] using congrArg (fun z:Nat=>z.testBit j) eq
lemma dP (xs:W (Nat×Nat)) (a b:Nat) :
  n3 xs (a&&&b)=n3 xs a&&&n3 xs b:=by
 apply aw;intro j;simp only[K6,ar]
lemma dY (xs:W (Nat×Nat)) (a b:Nat) :
  n3 xs (a|||b)=n3 xs a|||n3 xs b:=by
 apply aw;intro j;simp only[K6,au]
lemma dR (xs:W (Nat×Nat)) (a b:Nat) :
  n3 xs (a^^^b)=n3 xs a^^^n3 xs b:=by
 apply aw;intro j;simp only[K6,ay]
lemma dG (xs:W (Nat×Nat)):n3 xs 0=0:=by
 apply aw;intro j;simp[K6]
lemma cS (xs:W (Nat×Nat)) (m g:Nat) (k nu:Nat) (s:ad Nat) :
  l5 (e8 m) (g4 m) g k nu s ->
  l5 (e8 (n3 xs m)) (g4 (n3 xs m))
   (n3 xs g) k nu (s.image (n3 xs)):=by
 let f:=n3 xs;have fi:CP f:=dQ xs;have z0:f 0=0:=dG xs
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
      . exact bh.mpr (inl (dP xs a b))
      . rcases bj.mp h with rfl;exact bh.mpr (inr (bj.mpr (dY xs a b)))
    . simpa only[CL] using ih nu _ d
  . obtain ⟨member,pr⟩:=bi.mp hz
    refine inr (inr ⟨j,f a,AM f ha,f z,bi.mpr
     ⟨?_,proper pr⟩,?_⟩)
    . rcases bj.mp member with rfl;exact bj.mpr (dR xs m a)
    . simpa only[CL] using ih (nu - 1) _ d
def m1 (M:ℕ) (A:W ℕ):ad ℕ:=(A.map (·&&&M)).toFinset.filter (fun w=>w≠0/\w≠M)
def V (M:ℕ) (A:W ℕ) (k:ℕ):Prop:=¬ l5 (e8 M) (g4 M) (g6&&&M) k 1 (m1 M A)
def C5:W ℕ->ℕ->W ℕ
 | [],_=>[]
 | x::xs,am=>if am % 2=1 then x::C5 xs (am/2) else C5 xs (am/2)
def B (am:ℕ):W ℕ:=C5 a5 am
lemma dI {M k:ℕ} (h:d0 M k):V M a5 k:=h
lemma Gu {M k:ℕ} (h:V M a5 k):d0 M k:=h
lemma gT {M:ℕ} {A A':W ℕ} (h:∀ a ∈ A,a ∈ A'):m1 M A ⊆ m1 M A':=by
 intro x hx;simp only[m1,bi,aF,az] at hx ⊢;obtain ⟨⟨a,ha,rfl⟩,h0,h1⟩:=hx;exact ⟨⟨a,h a ha,rfl⟩,h0,h1⟩
lemma Ge {M k:ℕ} {A A':W ℕ} (h:∀ a ∈ A,a ∈ A')
  (h':V M A' k):V M A k :=
 fun hb=>h' (H2 hb (gT h))
lemma cY {M k:ℕ} {A A':W ℕ} (h:A.all (fun a=>A'.contains a)=true)
  (h':V M A' k):V M A k :=
 Ge (fun a ha=>bu.mp (bt.mp h a ha)) h'
lemma S1 (L:W ℕ):∀ (am a:ℕ),a ∈ C5 L am->a ∈ L:=by
 induction L with
 | nil=>intro am a ha;simp[C5] at ha
 | cons x xs ih =>
  intro am a ha;simp only[C5] at ha;split_ifs at ha
  . rcases aN.mp ha with rfl | h'
    . exact aN.mpr (inl rfl)
    . exact aN.mpr (inr (ih _ _ h'))
  . exact aN.mpr (inr (ih _ _ ha))
lemma cJ (am:ℕ) {M k:ℕ} (h:d0 M k):V M (B am) k :=
 Ge (fun a ha=>S1 a5 am a ha) h
def U (M:ℕ) (A:W ℕ) (K:ℕ) (d:W ℕ):Prop:=∀ (zs:W ℕ) (S:ad ℕ),zs.length<=K->S ⊆ m1 M A->(∀ r ∈ d,r&&&M ∈ S)->¬ n9 (e8 M) (g4 M) (g6&&&M) 1 0 zs S
lemma Z8 {M K:ℕ} {A:W ℕ} (h:U M A K []) :
  V M A K:=by
 intro hb;obtain ⟨zs,e,S,hS,d⟩:=dX hb;exact h zs S e hS (fun _ hr=>nomatch hr) d
lemma eH (w:ℕ) {M K:ℕ} {A A' f:W ℕ}
  (hA:A.all (fun a=>a==w||A'.contains a)=true)
  (h1:U M A' K f) (h2:U M A K (w::f)):U M A K f:=by
 intro zs S h hS d e
 by_cases hw:w&&&M ∈ S
 . refine h2 zs S h hS ?_ e;intro r hr;rcases aN.mp hr with rfl | hr'
   . exact hw
   . exact d r hr'
 . refine h1 zs S h ?_ d e;intro x hx;have g:=hS hx;simp only[m1,bi,aF,az] at g ⊢;obtain ⟨⟨a,ha,rfl⟩,h0,h1'⟩:=g;refine ⟨⟨a,?_,rfl⟩,h0,h1'⟩;have hb:=bt.mp hA a ha;simp only[af,beq_iff_eq,bu] at hb;rcases hb with rfl | hmem
   . exact absurd hx hw
   . exact hmem
def N0 (M:ℕ) (d:W ℕ) (l:W J):ac:=d.all (fun r=>(l.map J.tt).contains (land r M))
def m4 (M d:ℕ) (f:W (ℕ×ℕ)) (A:W ℕ):W J :=
 let e:=v8 M d (AF j1)
 let raw:=(A.map (fun x=>land x M)).filter (fun y=>!beq y 0&&!beq y M)
 (w7 raw []).map (K0 e f)
def A3 (M d h k i j K:ℕ) (e:W (ℕ×ℕ)) (f:W J)
  (A:W ℕ):ac :=
 let g:=v8 M d (AF j1)
 beq (land M c6) M &&
 beq d (land g6 M)&&!beq d 0&&!beq d M &&
 beq h (xor M d) &&
 beq k (2^g.length - 1) &&
 beq i (f8 e.length) &&
 beq j (l9 K e) &&
 ble K 15 &&
 e.all (fun p=>beq (land p.1 M) p.1 &&
  !beq (land g6 p.1) 0&&!beq (land g6 p.1) p.1 &&
  ble 1 p.2&&ble p.2 (16+K)) &&
 decide (f.map J.tt).Nodup &&
 f.all (I1 M g e) &&
 A.all (fun x=>let y:=land x M;beq y 0||beq y M||(f.map J.tt).contains y) &&
 f.all (fun w=>(A.map (fun x=>land x M)).contains w.tt)
def d5 (M d g j h i K:ℕ) (e:W (ℕ×ℕ)):ac :=
 let f:=v8 M d (AF j1)
 beq (land M c6) M &&
 beq d (land g6 M)&&!beq d 0&&!beq d M &&
 beq g (xor M d) &&
 beq j (2^f.length - 1) &&
 beq h (f8 e.length) &&
 beq i (l9 K e) &&
 ble K 15 &&
 e.all (fun p=>beq (land p.1 M) p.1 &&
  !beq (land g6 p.1) 0&&!beq (land g6 p.1) p.1 &&
  ble 1 p.2&&ble p.2 (16+K))
def i6 (M d f g:ℕ):ac :=
 let e:=v8 M d (AF j1)
 beq (land M c6) M &&
 beq d (land g6 M)&&!beq d 0&&!beq d M &&
 beq f (xor M d) &&
 beq g (2^e.length - 1)
def a8 (M e f K:ℕ) (d:W (ℕ×ℕ)):ac :=
 beq e (f8 d.length) &&
 beq f (l9 K d) &&
 ble K 15 &&
 d.all (fun p=>beq (land p.1 M) p.1 &&
  !beq (land g6 p.1) 0&&!beq (land g6 p.1) p.1 &&
  ble 1 p.2&&ble p.2 (16+K))
lemma a9 {M d e i g h K:ℕ} {f:W (ℕ×ℕ)}
  (hb:i6 M d e i=true)
  (hl:a8 M g h K f=true) :
  d5 M d e i g h K f=true:=by
 unfold d5;unfold i6 at hb;unfold a8 at hl;simp only[ah] at hb hl ⊢;exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨hb.1.1.1.1.1,hb.1.1.1.1.2⟩,hb.1.1.1.2⟩,hb.1.1.2⟩,hb.1.2⟩,hb.2⟩,hl.1.1.1⟩,hl.1.1.2⟩,hl.1.2⟩,hl.2⟩
lemma eD (M d g j h i K:ℕ) (f:W (ℕ×ℕ)) (e:W J)
  (A:W ℕ) :
  A3 M d g j h i K f e A =
   (d5 M d g j h i K f &&
   decide (e.map J.tt).Nodup &&
   e.all (I1 M (v8 M d (AF j1)) f) &&
   A.all (fun x=>let y:=land x M;beq y 0||beq y M||(e.map J.tt).contains y) &&
   e.all (fun w=>(A.map (fun x=>land x M)).contains w.tt)):=rfl
lemma Hj:∀ (xs d:W ℕ) (y:ℕ),y ∈ w7 xs d<->y ∈ xs\/y ∈ d:=by
 intro xs
 induction xs with
 | nil=>intro d y;simp[w7]
 | cons x xs ih =>
  intro d y
  by_cases hc:d.contains x=true
  . have hx:x ∈ d:=bu.mp hc;rw[w7,ite_eq_left hc,ih,aN];constructor
    . rintro (h | h)
      . exact inl (inr h)
      . exact inr h
    . rintro ((rfl | h) | h)
      . exact inr hx
      . exact inl h
      . exact inr h
  . rw[w7,ite_eq_right hc,ih,aN,aN];tauto
lemma eE:∀ (xs d:W ℕ),d.Nodup->(w7 xs d).Nodup:=by
 intro xs
 induction xs with
 | nil=>intro d h;rw[w7];exact List.nodup_reverse.mpr h
 | cons x xs ih =>
  intro d h
  by_cases hc:d.contains x=true
  . rw[w7,ite_eq_left hc];exact ih d h
  . rw[w7,ite_eq_right hc];exact ih _ (bf.mpr ⟨fun hx=>hc (bu.mpr hx),h⟩)
lemma jE (d e:W (ℕ×ℕ)) (w:ℕ):(K0 d e w).tt=w:=rfl
lemma gN (d e:W (ℕ×ℕ)) :
  ∀ L:W ℕ,(L.map (K0 d e)).map J.tt=L:=by
 intro L
 induction L with
 | nil=>rfl
 | cons x L ih=>simp only[bL,ih,jE]
lemma Hn (M d:ℕ) (e:W (ℕ×ℕ)) (A:W ℕ) :
  (m4 M d e A).map J.tt =
   w7 ((A.map (fun x=>land x M)).filter (fun y=>!beq y 0&&!beq y M)) [] :=
 gN _ _ _
lemma gF {M:ℕ} {d e:W (ℕ×ℕ)} {y:ℕ} (hy:land y M=y)
  (h0:beq y 0=false) (h1:beq y M=false) :
  I1 M d e (K0 d e y)=true:=by
 unfold I1 K0;simp only[hy,h0,h1,aj,CT,ap]
lemma Hl {M d:ℕ} {e:W (ℕ×ℕ)} {A:W ℕ} {w:J}
  (hw:w ∈ m4 M d e A) :
  ∃ x ∈ A,w=K0 (v8 M d (AF j1)) e (land x M) /\
   beq (land x M) 0=false/\beq (land x M) M=false:=by
 simp only[m4,az] at hw;obtain ⟨y,hy,rfl⟩:=hw;have h:=(Hj _ [] y).mp hy
 simp only[List.not_mem_nil,or_false,ca,az,ah,
  cj] at h
 obtain ⟨⟨x,hx,rfl⟩,h0,h1⟩:=h;exact ⟨x,hx,rfl,h0,h1⟩
lemma R8 {M d f j g i K:ℕ} {e:W (ℕ×ℕ)} {A:W ℕ}
  (h:d5 M d f j g i K e=true) :
  A3 M d f j g i K e (m4 M d e A) A=true:=by
 rw[eD,h,ak];simp only[ah,decide_eq_true_eq,bt];refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩
 . rw[Hn];exact eE _ _ List.nodup_nil
 . intro w hw;obtain ⟨x,_,rfl,h0,h1⟩:=Hl hw;exact gF (by rw[i4,i4,bn,cm]) h0 h1
 . intro x hx
   show (beq (land x M) 0||beq (land x M) M ||
    ((m4 M d e A).map J.tt).contains (land x M))=true
   rw[Hn]
   cases h0:beq (land x M) 0
   . cases h1:beq (land x M) M
     . simp only[ao];apply bu.mpr;apply (Hj _ _ _).mpr;left;simp only[ca,az,ah,cj];exact ⟨⟨x,hx,rfl⟩,h0,h1⟩
     . simp
   . simp
 . intro w hw;obtain ⟨x,hx,rfl,_,_⟩:=Hl hw;exact bu.mpr (az.mpr ⟨x,hx,rfl⟩)
lemma I {α:Type} {P:α->Prop} {a:α} {l:W α} (ha:P a) (hl:∀ x ∈ l,P x) :
 ∀ x ∈ a::l,P x:=gU ha hl
lemma dH {M K:ℕ} {A d req':W ℕ}
  (e:req'.all (fun r=>d.contains r)=true) (h:U M A K req'):U M A K d :=
 fun zs S i hS f g =>
  h zs S i hS (fun r hr=>f r (bu.mp (bt.mp e r hr))) g
lemma cC {M K:ℕ} {A:W ℕ} (e:W ℕ) (h:V M A K) :
  U M A K e:=by
 intro zs S f hS _ d;exact h (H2 (S3 (Gb (o6 d)) f (le_refl 1)) hS)
lemma Hi {M d xe zv m o K:ℕ} {e:W (ℕ×ℕ)} {z:W J}
  {A zu:W ℕ}
  (zr:A3 M d xe zv m o K e z A=true)
  (hL:∀ p ∈ e,V p.1 A (p.2 - 1))
  (xb:∀ l ∈ z.sublists.filter (fun l=>N0 M zu l&&u5 zv m o K l),
   ∀ zs:W ℕ,zs.length<=K->¬ n9 (e8 M) (g4 M) d 1 0 zs (l.map J.tt).toFinset) :
  U M A K zu:=by
 unfold A3 at zr
 simp only[ah,cj,beq_eq,ble_eq,i4,u6,
  decide_eq_true_eq,bt,af,bu] at zr
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨zh,k⟩,xi⟩,xh⟩,hngoal⟩,xd⟩,x1⟩,x2⟩,hK15⟩,zi⟩,
  zk⟩,zj⟩,zf⟩,ze⟩:=zr
 have ya:d≠0:=fun he=>by simp[he] at xi
 have y2:d≠M:=fun he=>by simp[he] at xh
 let i:=v8 M d (AF j1)
 have v:∀ pq ∈ i,M.testBit pq.1=true/\d.testBit pq.1=true /\
   M.testBit pq.2=true/\d.testBit pq.2=false:=Ay M d (AF j1)
 have z1:∀ p ∈ e,p.1&&&M=p.1/\d&&&p.1≠0/\d&&&p.1≠p.1 /\
   1<=p.2/\¬ l5 (e8 p.1) (g4 p.1) (d&&&p.1) (p.2 - 1) 1 (m1 p.1 A):=by
  intro p hp;obtain ⟨⟨⟨⟨zg,xq⟩,xp⟩,xk⟩,_⟩:=zi p hp
  have z2:d&&&p.1=g6&&&p.1:=by
   rw[k,bn,bo M p.1,zg]
  refine ⟨zg,?_,?_,xk,?_⟩
  . rw[z2];intro he;simp[he] at xq
  . rw[z2];intro he;simp[he] at xp
  . rw[z2];exact hL p hp
 have y:∀ p ∈ e,1<=p.2/\p.2<=16+K:=by
  intro p hp;have hc:=zi p hp;exact ⟨hc.1.2,hc.2⟩
 intro zs S t xa xr xc;rw[<- k] at xc;let l:=z.filter (fun w=>decide (w.tt ∈ S));have zy:l ∈ z.sublists:=List.mem_sublists.mpr CM
 have za:(l.map J.tt).Nodup:=by
  have xj:(l.map J.tt).Sublist (z.map J.tt):=List.Sublist.map J.tt CM;exact zk.sublist xj
 have j:∀ w ∈ l,d9 M i e w:=fun w hw =>
  S7 (zj w (ca.mp hw).1)
 have zq:(l.map J.tt).toFinset=S:=by
  ext x;simp only[l,aF,az,ca,decide_eq_true_eq];constructor
  . rintro ⟨w,⟨_,xz⟩,rfl⟩;exact xz
  . intro xo;have zl:=xa xo;simp only[m1,bi,aF,az] at zl;rcases zl with ⟨⟨u,zd,rfl⟩,xx,xw⟩;rcases zf u zd with (h0 | h1) | s
    . exact absurd h0 xx
    . exact absurd h1 xw
    . obtain ⟨w,xf,zm⟩:=az.mp s;exact ⟨w,⟨xf,zm.symm ▸ xo⟩,zm⟩
 have hpor':n9 (e8 M) (g4 M) d 1 0 zs (l.map J.tt).toFinset:=zq ▸ xc;have htr':=o6 hpor'
 have zt:l.length<=K+1:=by
  have:=p4 htr';rw[bR za,cb] at this;omega
 have xn:=Q9 K e (by omega)
  (fun p hp=>⟨(y p hp).1,by have:=(y p hp).2;omega⟩)
 have zo:=M4 j (by omega)
 have zb:=m5 e.length (l9 K e) (g0 l) xn.1 zo.1 (fun g f=>by
  have s:e.getD g (0,0) ∈ e:=by
   rw[cw,cx f];exact cc f
  have:=y _ s;rw[xn.2 g f,(zo.2 g f).1];have:=(zo.2 g f).2;omega)
 have zz:t4 (fun M'=>m1 M' A) e K 1 (o - g0 l) l:=by
  rw[x2];refine ⟨zb.1,fun g f=>?_⟩
  have s:e.getD g (0,0) ∈ e:=by
   rw[cw,cx f];exact cc f
  have yi:=z1 _ s;have hlb:=y _ s;rw[zb.2 g f,xn.2 g f,(zo.2 g f).1];have hsl:=(zo.2 g f).2;refine ⟨by omega,0,0,m1 (e.getD g (0,0)).1 A,by omega,de _,?_,by omega⟩;intro w hw;have zn:w ∈ z:=(ca.mp hw).1;obtain ⟨u,zd,xg⟩:=az.mp (ze w zn)
  have xy:w.tt&&&(e.getD g (0,0)).1=u&&&(e.getD g (0,0)).1:=by
   rw[<- xg,bn,bo M _,yi.1]
  rw[xy]
  by_cases h0:u&&&(e.getD g (0,0)).1=0
  . exact inl h0
  . by_cases h1:u&&&(e.getD g (0,0)).1=(e.getD g (0,0)).1
    . exact inr (inl h1)
    . exact inr (inr (bi.mpr ⟨aF.mpr (az.mpr ⟨u,zd,rfl⟩),h0,h1⟩))
 have xm:(o - g0 l)&&&m=m:=by
  rw[x1];exact G9 (avM_fn:=fun M'=>m1 M' A) z1 za j zz htr' t
 have yh:l.isEmpty=false:=by
  cases hl:l
  . exfalso;have h1:=G7 v j htr';rw[hl,C3] at h1
    have zx:0 < i.length:=by
     have xt:∃ b < j1,M.testBit b=true/\d.testBit b=true:=by
      by_contra zc;push Not at zc;apply ya;apply aw;intro b;rw[cp]
      by_cases hb':b < j1
      . by_cases z0:M.testBit b=true
        . exact df.mpr (zc b hb' z0)
        . have xl:M.testBit b=false:=df.mpr z0;rw[k,ar,xl,br]
      . have z0:M.testBit b=false:=by
         have:=congrArg (fun n=>n.testBit b) zh;rw[ar,B9] at this;simp[hb'] at this;exact this
        rw[k,ar,z0,br]
     have xu:∃ b < j1,M.testBit b=true/\d.testBit b=false:=by
      by_contra zc;push Not at zc;apply y2;apply aw;intro b
      by_cases hb':b < j1
      . by_cases z0:M.testBit b=true
        . have y1:d.testBit b=true:=by
           cases h:d.testBit b
           . exact absurd h (zc b hb' z0)
           . rfl
          rw[y1,z0]
        . have xl:M.testBit b=false:=df.mpr z0;rw[k,ar,xl,br]
      . have z0:M.testBit b=false:=by
         have:=congrArg (fun n=>n.testBit b) zh;rw[ar,B9] at this;simp[hb'] at this;exact this
        rw[k,ar,z0,br]
     obtain ⟨p,xk,yf,ye⟩:=xt;obtain ⟨q,yd,yc,yb⟩:=xu
     have s:(p,q) ∈ i:=by
      simp only[i,Ao,M3,BC,az,ca,List.mem_range,
       ah,cj]
      exact ⟨p,⟨xk,yf,ye⟩,q,⟨yd,yc,yb⟩,rfl⟩
     exact CA s
    have hpow:1 < 2^i.length:=Nat.one_lt_pow (Nat.ne_of_gt zx) (by decide);omega
  . rfl
 have yg:u5 zv m o K l=true:=by
  unfold u5;simp only[yh,aj,ak,ah,ble_eq,beq_eq,i4];refine ⟨⟨⟨zt,xm⟩,?_⟩,?_⟩
  . rw[xd]
    cases xv:beq l.length (K+1)
    . simp only[aj];exact G7 v j htr'
    . simp only[ai];exact E4 v za j htr' t (beq_eq.mp xv)
  . split_ifs with h
    . rw[xd];exact Ah v za j htr' t h
    . rfl
 have zw:N0 M zu l=true:=by
  simp only[N0,bt,i4,bu];intro r hr;have xs:=xr r hr;rw[<- zq] at xs;exact aF.mp xs
 have zp:l ∈ z.sublists.filter (fun l=>N0 M zu l&&u5 zv m o K l) :=
  ca.mpr ⟨zy,by simp[zw,yg]⟩
 exact xb l zp zs t hpor'
lemma Gd {M d ze zn o j K:ℕ} {e:W (ℕ×ℕ)} {f:W J}
  {A:W ℕ}
  (zt:A3 M d ze zn o j K e f A=true)
  (hL:∀ p ∈ e,V p.1 A (p.2 - 1))
  (zv:u5 zn o j K f=true ->
   !k8 M d ze zn o K true 0 (sub j (g0 f)) f=true) :
  U M A K A:=by
 unfold A3 at zt
 simp only[ah,cj,beq_eq,ble_eq,i4,u6,
  decide_eq_true_eq,bt,af,bu] at zt
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨zk,t⟩,xb⟩,xa⟩,zx⟩,zr⟩,zj⟩,zy⟩,hK15⟩,zl⟩,
  g⟩,zm⟩,zg⟩,z2⟩:=zt
 have xm:d≠0:=fun he=>by simp[he] at xb
 have xl:d≠M:=fun he=>by simp[he] at xa
 let s:=v8 M d (AF j1)
 have r:∀ pq ∈ s,M.testBit pq.1=true/\d.testBit pq.1=true /\
   M.testBit pq.2=true/\d.testBit pq.2=false:=Ay M d (AF j1)
 have v:∀ p ∈ e,p.1&&&M=p.1/\d&&&p.1≠0/\d&&&p.1≠p.1 /\
   1<=p.2/\¬ l5 (e8 p.1) (g4 p.1) (d&&&p.1) (p.2 - 1) 1 (m1 p.1 A):=by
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
 have m:∀ w ∈ f,d9 M s e w:=fun w hw=>S7 (zm w hw)
 have xe:(f.map J.tt).toFinset=S:=by
  rw[<- xf];ext x;simp only[l,aF,az,ca,decide_eq_true_eq];constructor
  . rintro ⟨w,⟨_,xv⟩,rfl⟩;exact xv
  . intro xi;have zo:=zz xi;simp only[m1,bi,aF,az] at zo;rcases zo with ⟨⟨u,z1,rfl⟩,xt,xs⟩;rcases zg u z1 with (h0 | h1) | y
    . exact absurd h0 xt
    . exact absurd h1 xs
    . obtain ⟨w,x2,zp⟩:=az.mp y;exact ⟨w,⟨x2,zp.symm ▸ xi⟩,zp⟩
 have hpor':n9 (e8 M) (g4 M) d 1 0 zs (f.map J.tt).toFinset:=xe ▸ x1;have htr':=o6 hpor'
 have zu:f.length<=K+1:=by
  have:=p4 htr';rw[bR g,cb] at this;omega
 have xh:=Q9 K e (by omega)
  (fun p hp=>⟨(z0 p hp).1,by have:=(z0 p hp).2;omega⟩)
 have zq:=M4 m (by omega)
 have zc:=m5 e.length (l9 K e) (g0 f) xh.1 zq.1 (fun k i=>by
  have y:e.getD k (0,0) ∈ e:=by
   rw[cw,cx i];exact cc i
  have:=z0 _ y;rw[xh.2 k i,(zq.2 k i).1];have:=(zq.2 k i).2;omega)
 have zi:t4 (fun M'=>m1 M' A) e K 1 (j - g0 f) f:=by
  rw[zy];refine ⟨zc.1,fun k i=>?_⟩
  have y:e.getD k (0,0) ∈ e:=by
   rw[cw,cx i];exact cc i
  have yc:=v _ y;have hlb:=z0 _ y;rw[zc.2 k i,xh.2 k i,(zq.2 k i).1];have hsl:=(zq.2 k i).2;refine ⟨by omega,0,0,m1 (e.getD k (0,0)).1 A,by omega,de _,?_,by omega⟩;intro w hw;obtain ⟨u,z1,zf⟩:=az.mp (z2 w hw)
  have xu:w.tt&&&(e.getD k (0,0)).1=u&&&(e.getD k (0,0)).1:=by
   rw[<- zf,bn,bo M _,yc.1]
  rw[xu]
  by_cases h0:u&&&(e.getD k (0,0)).1=0
  . exact inl h0
  . by_cases h1:u&&&(e.getD k (0,0)).1=(e.getD k (0,0)).1
    . exact inr (inl h1)
    . exact inr (inr (bi.mpr ⟨aF.mpr (az.mpr ⟨u,z1,rfl⟩),h0,h1⟩))
 have xg:(j - g0 f)&&&o=o:=by
  rw[zj];exact G9 (avM_fn:=fun M'=>m1 M' A) v g m zi htr' z
 have yb:f.isEmpty=false:=by
  cases hl:f
  . exfalso;have h1:=G7 r m htr';rw[hl,C3] at h1
    have zw:0 < s.length:=by
     have xp:∃ b < j1,M.testBit b=true/\d.testBit b=true:=by
      by_contra zd;push Not at zd;apply xm;apply aw;intro b;rw[cp]
      by_cases hb':b < j1
      . by_cases za:M.testBit b=true
        . exact df.mpr (zd b hb' za)
        . have xd:M.testBit b=false:=df.mpr za;rw[t,ar,xd,br]
      . have za:M.testBit b=false:=by
         have:=congrArg (fun n=>n.testBit b) zk;rw[ar,B9] at this;simp[hb'] at this;exact this
        rw[t,ar,za,br]
     have xq:∃ b < j1,M.testBit b=true/\d.testBit b=false:=by
      by_contra zd;push Not at zd;apply xl;apply aw;intro b
      by_cases hb':b < j1
      . by_cases za:M.testBit b=true
        . have xw:d.testBit b=true:=by
           cases h:d.testBit b
           . exact absurd h (zd b hb' za)
           . rfl
          rw[xw,za]
        . have xd:M.testBit b=false:=df.mpr za;rw[t,ar,xd,br]
      . have za:M.testBit b=false:=by
         have:=congrArg (fun n=>n.testBit b) zk;rw[ar,B9] at this;simp[hb'] at this;exact this
        rw[t,ar,za,br]
     obtain ⟨p,xc,y2,y1⟩:=xp;obtain ⟨q,xz,xy,xx⟩:=xq
     have y:(p,q) ∈ s:=by
      simp only[s,Ao,M3,BC,az,ca,List.mem_range,
       ah,cj]
      exact ⟨p,⟨xc,y2,y1⟩,q,⟨xz,xy,xx⟩,rfl⟩
     exact CA y
    have hpow:1 < 2^s.length:=Nat.one_lt_pow (Nat.ne_of_gt zw) (by decide);omega
  . rfl
 have ya:u5 zn o j K f=true:=by
  unfold u5;simp only[yb,aj,ak,ah,ble_eq,beq_eq,i4];refine ⟨⟨⟨zu,xg⟩,?_⟩,?_⟩
  . rw[zr]
    cases xr:beq f.length (K+1)
    . simp only[aj];exact G7 r m htr'
    . simp only[ai];exact E4 r g m htr' z (beq_eq.mp xr)
  . split_ifs with h
    . rw[zr];exact Ah r g m htr' z h
    . rfl
 have h1:=Gw (avM_fn:=fun M'=>m1 M' A) xm xl r v K true 0
  (j - g0 f) zs f g m zi hpor' z
 rw[<- zx,<- zr,<- zj] at h1;have h2:=zv ya;change !k8 M d ze zn o K true 0 (j - g0 f) f=true at h2;rw[h1] at h2;exact BX h2
lemma Ae {M e j k g i K:ℕ} {d:W (ℕ×ℕ)} {A:W ℕ}
  (l:d5 M e j k g i K d=true)
  (hL:∀ p ∈ d,V p.1 A (p.2 - 1))
  (f:!u5 k g i K (m4 M e d A)=true) :
  U M A K A :=
 Gd (R8 l) hL (fun h=>by rw[h] at f;exact BX f)
lemma Ad {M d f j g h K:ℕ} {e:W (ℕ×ℕ)} {A:W ℕ}
  (k:d5 M d f j g h K e=true)
  (hL:∀ p ∈ e,V p.1 A (p.2 - 1))
  (i:([⟨0,sub h (g0 (m4 M d e A)),m4 M d e A⟩]:W i9).all
   (fun s=>!k8 M d f j g K true s.ls s.pz s.ws)=true) :
  U M A K A :=
 Gd (R8 k) hL (fun _=>by simpa using i)
lemma cU {K m:ℕ}
  (d:a5.all (fun x=>(land x c6==x)&&(x != 0)&&(x != c6))=true)
  (h:U c6 (B m) K (B m)) (zs:W ℕ) (hk:zs.length<=K) :
  ¬ n9 (e8 c6) (g4 c6) g6 1 0 zs (B m).toFinset:=by
 have valid {x:ℕ} (hx:x ∈ B m):x&&&c6=x/\x≠0/\x≠c6:=by
  have hp:=bt.mp d x (S1 a5 m x hx);simpa[ah,i4,and_assoc] using hp
 have ht:g6&&&c6=g6:=K8.2.2;rw[<- ht];apply h zs (B m).toFinset hk
 . intro x hx;have hm:=aF.mp hx;have hp:=valid hm;exact bi.mpr ⟨aF.mpr (az.mpr ⟨x,hm,hp.1⟩),hp.2⟩
 . intro x hx;rw[(valid hx).1];exact aF.mpr hx
lemma b5 {M k:ℕ} {A A':W ℕ} (h:A.all (fun a=>A'.contains a)=true) (h':V M A' k):V M A k:=cY h h'
lemma a7 (am:ℕ) {M k:ℕ} (h:d0 M k):V M (B am) k:=cJ am h
lemma b4 {M k:ℕ} (h:d0 M k):V M a5 k:=h
lemma d6 {M k:ℕ} (h:V M a5 k):d0 M k:=h
lemma c0 (w:ℕ) {M K:ℕ} {A A' d:W ℕ}
 (hA:A.all (fun a=>a==w||A'.contains a)=true) (h1:U M A' K d) (h2:U M A K (w::d)):U M A K d:=eH w hA h1 h2
lemma b9 {M K:ℕ} {A d req':W ℕ} (e:req'.all (fun r=>d.contains r)=true) (h:U M A K req'):U M A K d:=dH e h
lemma o9 {M K:ℕ} {A:W ℕ} (d:W ℕ) (h:V M A K):U M A K d:=cC d h
lemma g2 {M K:ℕ} {A:W ℕ} (h:U M A K []):V M A K:=Z8 h
lemma O {a b:ac} (h:(a&&b)=true):a=true:=(ah a b ▸ h).1
lemma N {a b:ac} (h:(a&&b)=true):b=true:=(ah a b ▸ h).2
lemma G {a b c d:ac} (h:(((a&&b)&&c)&&d)=true):a=true:=O (O (O h))
lemma F {a b c d:ac} (h:(((a&&b)&&c)&&d)=true):b=true:=N (O (O h))
lemma H {a b c d:ac} (h:(((a&&b)&&c)&&d)=true):c=true:=N (O h)
lemma E {a b c d:ac} (h:(((a&&b)&&c)&&d)=true):d=true:=N h
def T8 (M:ℕ) (A:W ℕ):W ℕ:=(A.map (fun a=>land a M)).filter (fun y=>!beq y 0&&!beq y M)
lemma Fy {M:ℕ} {A:W ℕ} {x:ℕ} :
  x ∈ T8 M A<->x ∈ m1 M A:=by
 simp only[T8,m1,ca,az,bi,aF,
  ah,cj,i4]
 constructor
 . rintro ⟨⟨a,ha,rfl⟩,h0,h1⟩;exact ⟨⟨a,ha,rfl⟩,fun h=>by simp[h] at h0,fun h=>by simp[h] at h1⟩
 . rintro ⟨⟨a,ha,rfl⟩,h0,h1⟩;exact ⟨⟨a,ha,rfl⟩,df.mpr (fun h=>h0 (beq_eq.mp h)),df.mpr (fun h=>h1 (beq_eq.mp h))⟩
def Y (n:ℕ):W (ℕ×ℕ):=if h:n=0 then [] else (n % 64,(n/64) % 64)::Y (n/4096)
def X (xs:W (ℕ×ℕ)) (M M':ℕ) (A A':W ℕ):ac:=beq (n3 xs M) M'&&beq (n3 xs (land g6 M)) (land g6 M')&&(T8 M A).all (fun x=>(T8 M' A').contains (n3 xs x))
lemma Z {xs:W (ℕ×ℕ)} {M M' k:ℕ} {A A':W ℕ}
  (d:X xs M M' A A'=true)
  (h:V M' A' k):V M A k:=by
 unfold X at d;simp only[ah,beq_eq,i4,bt,bu] at d;obtain ⟨⟨hM,hT⟩,e⟩:=d;intro hb;have hb':=cS xs M (g6&&&M) k 1 (m1 M A) hb;rw[hM,hT] at hb';apply h;apply H2 hb';intro y hy;obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hy;exact Fy.mp (e x (Fy.mpr hx))
lemma As:∀ (xs:W ℕ) (m:ℕ),xs.Nodup->(C5 xs m).Nodup
 | [],_,_=>List.nodup_nil
 | x::xs,m,d=>by
  rw[bf] at d
  unfold C5
  split_ifs
  . rw[bf]
    exact ⟨fun e=>d.1 (S1 xs (m/2) x e),As xs (m/2) d.2⟩
  . exact As xs (m/2) d.2
def h7 (M_sub K_sub K:ℕ) (A:W ℕ):ac:=beq (land M_sub c6) M_sub&&!beq (land g6 M_sub) 0&&!beq (land g6 M_sub) M_sub&&ble K ((A.filter (fun u=>g3 M_sub u)).length+K_sub)
lemma i0 {M_sub K_sub K m:ℕ}
  (p:a5.all (fun x=>(land x c6==x)&&(x != 0)&&(x != c6))=true)
  (z1:a5.Nodup)
  (d:h7 M_sub K_sub K (B m)=true)
  (hL:V M_sub (B m) K_sub) :
  U c6 (B m) K (B m):=by
 unfold h7 at d;simp only[ah,cj,beq_eq,ble_eq,i4] at d;obtain ⟨⟨⟨j,o⟩,n⟩,hlen_ge⟩:=d;have z0:g6&&&M_sub≠0:=fun h=>by simp[h] at o
 have z:g6&&&M_sub≠M_sub:=fun h=>by simp[h] at n
 have ht:g6&&&c6=g6:=K8.2.2
 have valid {x:ℕ} (hx:x ∈ B m):x&&&c6=x/\x≠0/\x≠c6:=by
  have hp:=bt.mp p x (S1 a5 m x hx);simpa[ah,i4,and_assoc] using hp
 intro zs S hzs_le i s k;rw[ht] at k
 have r:S=(B m).toFinset:=by
  ext x;constructor
  . intro hx;have v:=i hx;simp only[m1,bi,aF,az] at v;rcases v with ⟨⟨u,hu,rfl⟩,_,_⟩;rw[(valid hu).1];exact aF.mpr hu
  . intro hx;have hu:=aF.mp hx;have hr:=s x hu
    rwa [(valid hu).1] at hr
 subst r;have y:=o6 k
 have g:∀ t ∈ (B m).toFinset,k6 M_sub (m1 M_sub (B m)) (t&&&M_sub):=by
  intro t l;have hu:=aF.mp l
  by_cases h0:t&&&M_sub=0
  . exact inl h0
  . by_cases h1:t&&&M_sub=M_sub
    . exact inr (inl h1)
    . exact inr (inr (bi.mpr ⟨aF.mpr (az.mpr ⟨t,hu,rfl⟩),h0,h1⟩))
 obtain ⟨mc,hmc_le,z2⟩:=Fz j z0 z zs 1 (B m).toFinset (m1 M_sub (B m)) y g;have q:(B m).Nodup:=As a5 m z1
 have f:((B m).toFinset.filter (fun w=>g3 M_sub w=true)) =
   ((B m).filter (fun w=>g3 M_sub w)).toFinset:=by
  ext x;simp
 have hflt_card:((B m).toFinset.filter (fun w=>g3 M_sub w=true)).card =
   ((B m).filter (fun w=>g3 M_sub w)).length:=by
  rw[f,bR (q.filter _)]
 have e:mc<=K_sub:=by omega
 exact hL (S3 z2 e (le_refl 1))
def H4 (e d K:ℕ) (g:W ℕ) (M:ℕ) :
  W J->W ℕ->ℕ->ℕ->ℕ->W J->W i9
 | [],_,len,pz,cut1,f =>
   AA (motive:=fun _=>W i9) []
    (let l:=f.reverse
     AA (motive:=fun _=>W i9) [] [⟨0,pz,l⟩]
      (AA
       (AA true (m0 e l) (beq len K))
       (beq (d4 false l) e)
       (beq len (K+1))))
    (!f.isEmpty&&beq cut1 e)
 | w::ws,sufs,len,pz,cut1,f =>
   AC (motive:=fun _=>W i9) []
    (fun h sufsTl _ =>
     let om :=
      AA (motive:=fun _=>W i9)
       (AA (motive:=fun _=>W i9) []
        (H4 e d K g M ws sufsTl len pz cut1 f)
        (beq (lor cut1 h) e))
       []
       (g.any (fun r=>beq (land r M) w.tt))
     let incl :=
      AA (motive:=fun _=>W i9) []
       (Q0 (sub pz w.c) fun pz' =>
        AA (motive:=fun _=>W i9) []
         (Q0 (lor cut1 w.s1) fun cut1' =>
          AA (motive:=fun _=>W i9) []
           (H4 e d K g M ws sufsTl (succ len) pz' cut1' (w::f))
           (beq (lor cut1' h) e))
         (beq (land pz' d) d))
       (ble (succ len) (K+1))
     om++incl)
    sufs
def w8 (h e f K:ℕ) (g:W ℕ) (M:ℕ) (d:W J):W i9:=H4 h e K g M d (I2 true d) 0 f 0 []
lemma gD (l1 l2:W J):g0 (l1++l2)=g0 l1+g0 l2:=by
 induction l1 with
 | nil=>simp[g0]
 | cons w ws ih=>change w.c+g0 (ws++l2)=(w.c+g0 ws)+g0 l2;omega
lemma gR {M:ℕ} {d:W (ℕ×ℕ)} {e:W (ℕ×ℕ)} {w:J}
  (hw:d9 M d e w) (r:ℕ) (hr:d.length<=r):w.s1.testBit r=false:=by
 rw[hw.hs1,hw.hlo,hw.hhi,ay,v4,v3];have hn:¬ r < d.length:=by omega
 simp[hn]
lemma Aa {M:ℕ} {e:W (ℕ×ℕ)} {f:W (ℕ×ℕ)} {d:ac}
  {ws:W J} (g:∀ w ∈ ws,d9 M e f w) (r:ℕ) (hr:e.length<=r) :
  (d4 d ws).testBit r=false:=by
 rw[m6];simp only[AO];intro w hw;have h1:=gR (g w hw) r hr
 cases d
 . change ¬ (w.s0.testBit r=true);rw[(g w hw).hs0,ar,h1,br];decide
 . change ¬ (w.s1.testBit r=true);rw[h1];decide
lemma Gc {M:ℕ} {d:W (ℕ×ℕ)} {f:W (ℕ×ℕ)}
  {ws:W J} (g:∀ w ∈ ws,d9 M d f w) (h:d4 false ws=2^d.length - 1) :
  d4 true ws=2^d.length - 1:=by
 apply aw;intro r
 by_cases hr:r < d.length
 . have hm:(2^d.length - 1).testBit r=true:=by rw[ax];simpa using hr
   rw[hm];have hf:=congrArg (fun x=>x.testBit r) h;rw[hm,m6,bz] at hf;obtain ⟨w,hw,e⟩:=hf;rw[m6,bz];refine ⟨w,hw,?_⟩;change w.s0.testBit r=true at e;rw[(g w hw).hs0,ar,ah] at e;exact e.2
 . have i:d.length<=r:=by omega
   rw[Aa g r i,ax];simp[hr]
lemma Fw {M:ℕ} {d:W (ℕ×ℕ)} {e:W (ℕ×ℕ)}
  {l1 l2 ws:W J} (i:l2.Sublist ws)
  (h:∀ w ∈ l1,d9 M d e w) (g:∀ w ∈ ws,d9 M d e w)
  (f:d4 true (l1++l2)=2^d.length - 1) :
  lor (d4 true l1) (d4 true ws)=2^d.length - 1:=by
 apply aw;intro r;change ((d4 true l1)|||(d4 true ws)).testBit r=_;rw[au]
 by_cases hr:r < d.length
 . have hm:(2^d.length - 1).testBit r=true:=by rw[ax];simpa using hr
   rw[hm];have hf:=congrArg (fun x=>x.testBit r) f;rw[hm,B8,au,af] at hf;rcases hf with h1 | h2
   . rw[h1,an]
   . rw[m6,bz] at h2;obtain ⟨w,hw,l⟩:=h2
     have k:(d4 true ws).testBit r=true:=by
      rw[m6,bz];exact ⟨w,i.subset hw,l⟩
     rw[k,BZ]
 . have j:d.length<=r:=by omega
   rw[Aa h r j,Aa g r j,ax];simp[hr]
lemma dD {M K:ℕ} {l:W (ℕ×ℕ)} {d:W (ℕ×ℕ)}
  (hK15:K<=15) (h:∀ p ∈ d,1<=p.2/\p.2<=16+K)
  {p q:W J} (m:∀ w ∈ p,d9 M l d w) (o:∀ w ∈ q,d9 M l d w)
  (t:(p++q).length<=K+1)
  (hg:(l9 K d - g0 (p++q))&&&f8 d.length=f8 d.length) :
  (l9 K d - g0 p)&&&f8 d.length=f8 d.length:=by
 have u:=Q9 K d (by omega)
  (fun r hr=>⟨(h r hr).1,by have:=(h r hr).2;omega⟩)
 have n:∀ w ∈ p++q,d9 M l d w:=fun w hw=>by
  rcases bp.mp hw with hp | hq
  . exact m w hp
  . exact o w hq
 have g:=M4 n (by omega);have j:=M4 m (by simp at t;omega)
 have i:=m5 d.length (l9 K d) (g0 (p++q)) u.1 g.1 (fun f e=>by
  have s:d.getD f (0,0) ∈ d:=by
   rw[cw,cx e];exact cc e
  have:=h _ s;rw[u.2 f e,(g.2 f e).1];have:=(g.2 f e).2;omega)
 have k:=m5 d.length (l9 K d) (g0 p) u.1 j.1 (fun f e=>by
  have s:d.getD f (0,0) ∈ d:=by
   rw[cw,cx e];exact cc e
  have:=h _ s;rw[u.2 f e,(j.2 f e).1];have:=(j.2 f e).2;simp at t;omega)
 rw[w3 d.length _ i.1] at hg;rw[w3 d.length _ k.1];intro f e;have h1:=hg f e;rw[i.2 f e,(g.2 f e).1] at h1;rw[k.2 f e,(j.2 f e).1]
 have hle_sl:i2 p f<=i2 (p++q) f:=by
  clear h1 i k g j u hg n m o t
  induction p with
  | nil=>simp[i2]
  | cons w ws ih=>simp only[ci,i2];exact Nat.add_le_add_left ih _
 omega
lemma Fx {M K:ℕ} {e:W (ℕ×ℕ)} {lanes:W (ℕ×ℕ)} {zb:W ℕ}
  (zu:K<=15) (zj:∀ p ∈ lanes,1<=p.2/\p.2<=16+K) :
  ∀ (ws d l2:W J),
   l2.Sublist ws ->
   ((d.reverse++ws).map J.tt).Nodup ->
   (∀ w ∈ d.reverse++ws,d9 M e lanes w) ->
   N0 M zb (d.reverse++l2)=true ->
   u5 (2^e.length - 1) (f8 lanes.length) (l9 K lanes) K (d.reverse++l2)=true ->
   (⟨0,l9 K lanes - g0 (d.reverse++l2),d.reverse++l2⟩:i9) ∈
    H4 (2^e.length - 1) (f8 lanes.length) K zb M ws (I2 true ws)
     d.length (l9 K lanes - g0 d.reverse) (d4 true d.reverse) d:=by
 intro ws;induction ws with
 | nil =>
  intro d l2 t _ o _ q
  cases t
  simp only[List.append_nil] at o q ⊢;unfold u5 at q;simp only[ah,cj,ble_eq,beq_eq,i4] at q;obtain ⟨⟨⟨⟨zw,hlen⟩,hgd⟩,hnc⟩,zs⟩:=q
  have z2:(!d.isEmpty)=true:=by
   cases d with
   | nil=>simp at zw
   | cons _ _=>rfl
  have zq:d4 true d.reverse=2^e.length - 1:=by
   cases f:d.length.beq (K+1)
   . simp[f] at hnc;exact hnc
   . simp[f] at hnc;exact Gc o hnc
  unfold H4
  have zi:(!d.isEmpty&&beq (d4 true d.reverse) (2^e.length - 1))=true:=by
   simp[z2,zq]
  have zh:AA
    (AA true (m0 (2^e.length - 1) d.reverse) (beq d.length K))
    (beq (d4 false d.reverse) (2^e.length - 1))
    (beq d.length (K+1))=true:=by
   cases h1:d.length.beq (K+1)
   . simp only[g5]
     cases h2:d.length.beq K
     . rfl
     . simp only[↓reduceIte];have zt:d.length=K:=beq_eq.mp h2;simp[zt] at zs;exact zs
   . simp[h1] at hnc;exact beq_eq.mpr hnc
  rw[zi]
  change (⟨0,l9 K lanes - g0 d.reverse,d.reverse⟩:i9) ∈
   AA (motive:=fun _=>W i9) [] [⟨0,l9 K lanes - g0 d.reverse,d.reverse⟩]
    (AA
     (AA true (m0 (2^e.length - 1) d.reverse) (beq d.length K))
     (beq (d4 false d.reverse) (2^e.length - 1))
     (beq d.length (K+1)))
  rw[zh];exact List.mem_singleton_self _
 | cons w ws ih =>
  intro d l2 t zg o z1 q;have h:∀ x ∈ d.reverse,d9 M e lanes x:=fun x hx=>o x (List.mem_append_left _ hx);have zl:d9 M e lanes w:=o w (BB _ (List.mem_cons_self));have j:∀ x ∈ ws,d9 M e lanes x:=fun x hx=>o x (BB _ (ch _ hx))
  have zm:∀ x ∈ d.reverse++l2,d9 M e lanes x:=fun x hx=>by
   rcases bp.mp hx with ha | hl
   . exact h x ha
   . exact o x (BB _ (t.subset hl))
  have i:=q;unfold u5 at i;simp only[ah,cj,ble_eq,beq_eq,i4] at i
  have l:d4 true (d.reverse++l2)=2^e.length - 1:=by
   have hnc:=i.1.2
   cases f:(d.length+l2.length).beq (K+1)
   . simp[f] at hnc;exact hnc
   . simp[f] at hnc;exact Gc zm hnc
  rw[gB true (w::ws)];unfold H4;simp only[bp]
  cases t with
  | cons _ hsub' =>
   left
   have v:zb.any (fun r=>beq (land r M) w.tt)=false:=by
    cases ze:zb.any (fun r=>beq (land r M) w.tt)
    . rfl
    . exfalso;obtain ⟨r,zn,zo⟩:=bz.mp ze;have g:=bt.mp z1 r zn;rw[bu] at g;have zc:land r M=w.tt:=beq_eq.mp zo;rw[zc] at g;rw[AW,List.nodup_append] at zg;obtain ⟨hnd1,zk,zp⟩:=zg;rw[bL,bf] at zk;rw[AW,bp] at g;rcases g with z0 | za
      . exact zp w.tt z0 w.tt (List.mem_cons_self) rfl
      . exact zk.1 ((List.Sublist.map J.tt hsub').subset za)
   have k:lor (d4 true d.reverse) (d4 true ws)=2^e.length - 1 :=
    Fw hsub' h j l
   simp only[v,k,CT]
   have hnd':((d.reverse++ws).map J.tt).Nodup:=by
    have u:(d.reverse++ws).Sublist (d.reverse++(w::ws)) :=
     List.Sublist.append (List.Sublist.refl _) (List.sublist_cons_self w ws)
    exact zg.sublist (u.map J.tt)
   have hwf':∀ x ∈ d.reverse++ws,d9 M e lanes x:=fun x hx=>by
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
   have zd:g0 (w::d).reverse=g0 d.reverse+w.c:=by
    rw[be,gD];change g0 d.reverse+(w.c+0)=_;omega
   have zf:sub (l9 K lanes - g0 d.reverse) w.c =
     l9 K lanes - g0 (w::d).reverse:=by
    rw[zd];exact Nat.sub_sub _ _ _
   have m:∀ x ∈ (w::d).reverse,d9 M e lanes x:=fun x hx=>by
    rw[be,bp,BL] at hx;rcases hx with ha | rfl
    . exact h x ha
    . exact zl
   have hwf_l2':∀ x ∈ l2',d9 M e lanes x:=fun x hx=>j x (hsub'.subset hx)
   have y:(l9 K lanes - g0 (w::d).reverse)&&&f8 lanes.length =
     f8 lanes.length:=by
    apply dD zu zj m hwf_l2'
    . rw[n];exact i.1.1.1.2
    . rw[n];exact i.1.1.2
   have z:lor (d4 true d.reverse) w.s1=d4 true (w::d).reverse:=by
    rw[be,B8];change (d4 true d.reverse)|||w.s1=(d4 true d.reverse)|||(w.s1|||0);simp
   have k:lor (d4 true (w::d).reverse) (d4 true ws)=2^e.length - 1:=by
    apply Fw hsub' m j;rw[n];exact l
   simp only[s,g5,↓reduceIte,Bz,zf,i4,y,CT,z,k]
   have hnd':(((w::d).reverse++ws).map J.tt).Nodup:=by
    simpa[be,bd] using zg
   have hwf':∀ x ∈ (w::d).reverse++ws,d9 M e lanes x:=by
    simpa[be,bd] using o
   have zr:=ih (w::d) l2' hsub' hnd' hwf' (by rw[n];exact z1) (by rw[n];exact q);simpa[n] using zr
lemma dZ {M e z1 zf k g K:ℕ} {d:W (ℕ×ℕ)} {m:W J}
  {A zr:W ℕ}
  (zc:A3 M e z1 zf k g K d m A=true)
  (hL:∀ p ∈ d,V p.1 A (p.2 - 1))
  (zq:(w8 zf k g K zr M m).all
   (fun s=>!k8 M e z1 zf k K true s.ls s.pz s.ws)=true) :
  U M A K zr:=by
 have zz:=zc;unfold A3 at zc
 simp only[ah,cj,beq_eq,ble_eq,i4,u6,
  decide_eq_true_eq,bt,af,bu] at zc
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub,zv⟩,zx⟩,zw⟩,zo⟩,zi⟩,r⟩,t⟩,xb⟩,v⟩,
  n⟩,zd⟩,hcov_inpw⟩,z2⟩:=zc
 have xe:e≠0:=fun he=>by simp[he] at zx
 have xd:e≠M:=fun he=>by simp[he] at zw
 let z0:=v8 M e (AF j1)
 have zn:∀ pq ∈ z0,M.testBit pq.1=true/\e.testBit pq.1=true /\
   M.testBit pq.2=true/\e.testBit pq.2=false:=Ay M e (AF j1)
 have o:∀ p ∈ d,p.1&&&M=p.1/\e&&&p.1≠0/\e&&&p.1≠p.1 /\
   1<=p.2/\¬ l5 (e8 p.1) (g4 p.1) (e&&&p.1) (p.2 - 1) 1 (m1 p.1 A):=by
  intro p hp;obtain ⟨⟨⟨⟨za,xa⟩,x2⟩,xf⟩,_⟩:=v p hp
  have q:e&&&p.1=g6&&&p.1:=by
   rw[zv,bn,bo M p.1,za]
  refine ⟨za,?_,?_,xf,?_⟩
  . rw[q];intro he;simp[he] at xa
  . rw[q];intro he;simp[he] at x2
  . rw[q];exact hL p hp
 have i:∀ p ∈ d,1<=p.2/\p.2<=16+K:=fun p hp=>⟨(v p hp).1.2,(v p hp).2⟩;have x:∀ w ∈ m,d9 M z0 d w:=fun w hw=>S7 (zd w hw);apply Hi zz hL;intro l hl zs zl hpor';obtain ⟨z,zk⟩:=ca.mp hl;have j:l.Sublist m:=List.mem_sublists.mp z;obtain ⟨zm,zy⟩:=ah _ _ ▸ zk
 have ze:(⟨0,g - g0 l,l⟩:i9) ∈ w8 zf k g K zr M m:=by
  unfold w8;rw[zi,r,t]
  have h1:=Fx xb i m [] l j
   (by simpa using n) (by simpa using x)
   (by simpa using zm) (by simpa[zi,r,t] using zy)
  simpa[g0,d4] using h1
 have zg:∀ w ∈ l,d9 M z0 d w:=fun w hw=>x w (j.subset hw);have zj:(l.map J.tt).Nodup:=n.sublist (j.map J.tt);have htr':=o6 hpor'
 have hcard_l:l.length<=K+1:=by
  have:=p4 htr';rw[bR zj,cb] at this;omega
 have x1:=Q9 K d (by omega)
  (fun p hp=>⟨(i p hp).1,by have:=(i p hp).2;omega⟩)
 have zh:=M4 zg (by omega)
 have y:=m5 d.length (l9 K d) (g0 l) x1.1 zh.1 (fun h f=>by
  have zb:d.getD h (0,0) ∈ d:=by
   rw[cw,cx f];exact cc f
  have:=i _ zb;rw[x1.2 h f,(zh.2 h f).1];have:=(zh.2 h f).2;omega)
 have zp:t4 (fun M'=>m1 M' A) d K 1 (g - g0 l) l:=by
  rw[t];refine ⟨y.1,fun h f=>?_⟩
  have zb:d.getD h (0,0) ∈ d:=by
   rw[cw,cx f];exact cc f
  have xg:=o _ zb;have hlb:=i _ zb;rw[y.2 h f,x1.2 h f,(zh.2 h f).1];have hsl:=(zh.2 h f).2;refine ⟨by omega,0,0,m1 (d.getD h (0,0)).1 A,by omega,de _,?_,by omega⟩;intro w hw;obtain ⟨u,zt,zu⟩:=az.mp (z2 w (j.subset hw))
  have xc:w.tt&&&(d.getD h (0,0)).1=u&&&(d.getD h (0,0)).1:=by
   rw[<- zu,bn,bo M _,xg.1]
  rw[xc]
  by_cases h0:u&&&(d.getD h (0,0)).1=0
  . exact inl h0
  . by_cases h1:u&&&(d.getD h (0,0)).1=(d.getD h (0,0)).1
    . exact inr (inl h1)
    . exact inr (inr (bi.mpr ⟨aF.mpr (az.mpr ⟨u,zt,rfl⟩),h0,h1⟩))
 have h1:=Gw (avM_fn:=fun M'=>m1 M' A) xe xd zn o K true 0
  (g - g0 l) zs l zj zg zp hpor' zl
 rw[<- zo,<- zi,<- r] at h1;have h2:=bt.mp zq ⟨0,g - g0 l,l⟩ ze;change !k8 M e z1 zf k K true 0 (g - g0 l) l=true at h2;rw[h1] at h2;exact BX h2
lemma b3 {M d g j f h K:ℕ} {e:W (ℕ×ℕ)} {A k:W ℕ}
  (l:d5 M d g j f h K e=true)
  (hL:∀ p ∈ e,V p.1 A (p.2 - 1))
  (i:(w8 j f h K k M (m4 M d e A)).all
   (fun s=>!k8 M d g j f K true s.ls s.pz s.ws)=true) :
  U M A K k :=
 dZ (R8 l) hL i
lemma d8 {M d g j f h K:ℕ} {e:W (ℕ×ℕ)} {A:W ℕ}
  (k:d5 M d g j f h K e=true)
  (hL:∀ p ∈ e,V p.1 A (p.2 - 1))
  (i:(w8 j f h K [] M (m4 M d e A)).all
   (fun s=>!k8 M d g j f K true s.ls s.pz s.ws)=true) :
  V M A K :=
 Z8 (b3 k hL i)
lemma m2 {M d g j f h K:ℕ} {e:W (ℕ×ℕ)}
  (k:d5 M d g j f h K e=true)
  (hL:∀ p ∈ e,d0 p.1 (p.2 - 1))
  (i:(w8 j f h K [] M (m4 M d e a5)).all
   (fun s=>!k8 M d g j f K true s.ls s.pz s.ws)=true) :
  d0 M K :=
 Gu (d8 k (fun p hp=>dI (hL p hp)) i)
lemma cI {M d f k h i K:ℕ} {e:W (ℕ×ℕ)} {A:W ℕ} {g:W J}
  (hI:g=m4 M d e A)
  (l:d5 M d f k h i K e=true)
  (hL:∀ p ∈ e,V p.1 A (p.2 - 1))
  (j:([⟨0,sub i (g0 g),g⟩]:W i9).all
   (fun s=>!k8 M d f k h K true s.ls s.pz s.ws)=true) :
  U M A K A:=by
 subst hI;exact Ad l hL j
abbrev M9 (cell target ngoal m60 guard k:ℕ) (s:i9):ac :=
 !k8 cell target ngoal m60 guard k true s.ls s.pz s.ws
abbrev Bt (cell target ngoal m60 guard k:ℕ) (q:ac×i9):ac :=
 !k8 cell target ngoal m60 guard k q.1 q.2.ls q.2.pz q.2.ws
abbrev a4 (M T NG M60 GD BI K:ℕ) (req:W ℕ) (L:W (ℕ×ℕ)) (A:W ℕ):ac :=
 (w8 M60 GD BI K req M (m4 M T L A)).all (M9 M T NG M60 GD K)
lemma fI {K u t:ℕ} {masks:W ℕ}
  (z1:d5 c6 g6 t u 0 0 K []=true)
  (v:a5.all (fun x=>(land x c6==x)&&(x != 0)&&(x != c6))=true)
  (z0:(w8 u 0 0 K [] c6 (m4 c6 g6 [] a5)).all
   (fun s=>masks.any (fun m=>s.ws.map J.tt==B m))=true)
  (every:∀ m ∈ masks,U c6 (B m) K (B m)) :
  d0 c6 K:=by
 have d:=R8 (A:=a5) z1;have z:=d;unfold A3 at d
 simp only[ah,cj,beq_eq,ble_eq,i4,u6,
  decide_eq_true_eq,bt,af,bu] at d
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_,_⟩,_⟩,_⟩,_⟩,q⟩,hguard⟩,hbinit⟩,z2⟩,_⟩,
  i⟩,g⟩,_⟩,_⟩:=d
 let r:=v8 c6 g6 (AF j1)
 have k:∀ w ∈ m4 c6 g6 [] a5,d9 c6 r [] w :=
  fun w hw=>S7 (g w hw)
 apply Gu;apply Z8;apply Hi z a3;intro l hl zs hz hp;obtain ⟨f,n⟩:=ca.mp hl;have p:l.Sublist (m4 c6 g6 [] a5):=List.mem_sublists.mp f;obtain ⟨o,y⟩:=ah _ _ ▸ n
 have j:(⟨0,0 - g0 l,l⟩:i9) ∈
   w8 u 0 0 K [] c6 (m4 c6 g6 [] a5):=by
  unfold w8
  have h1:=Fx (lanes:=[]) z2 (fun _ h=>by cases h)
   (m4 c6 g6 [] a5) [] l p
   (by simpa using i) (by simpa using k)
   (by simpa using o) (by simpa[q,f8,l9] using y)
  rw[q];simpa[g0,d4,f8,l9] using h1
 have h:=bt.mp z0 ⟨0,0 - g0 l,l⟩ j;obtain ⟨m,hm,he⟩:=bz.mp h;have e:=beq_iff_eq.mp he;rw[e] at hp;exact cU v (every m hm) zs hz hp
abbrev dg:=[(32723437440,11)]
abbrev dh:=[(715825194,9)]
abbrev di:=[(119275527,8)]
abbrev dj:=[(63265308730,11)]
abbrev dk:=[(16357847040,9)]
abbrev dl:=[(32723435550,10),(32715573150,10)]
abbrev dm:=[(63265546240,11)]
abbrev dn:=[(47994552320,9)]
abbrev dp:=[(988520506,10)]
abbrev dq:=[(15445690,10)]
abbrev dr:=B 4094
abbrev ds:=B 4091
abbrev dt:=B 4087
abbrev du:=B 3967
abbrev dv:=B 4079
abbrev dw:=B 4063
abbrev dx:=B 2047
abbrev dy:=B 3071
abbrev dz:=B 4031
abbrev ea:=B 3583
abbrev eb:=B 3839
abbrev ec:=B 4093
abbrev ed:=B 3951
abbrev ee:=B 3067
abbrev ef:=B 3963
abbrev eg:=B 4030
abbrev eh:=B 3579
abbrev ei:=B 3567
abbrev ej:=B 4027
abbrev ek:=B 3965
abbrev el:=B 2031
abbrev em:=B 3999
abbrev en:=B 3070
abbrev eo:=B 3966
abbrev ep:=B 3835
abbrev er:=B 3055
abbrev es:=B 4015
abbrev et:=B 3063
abbrev eu:=B 2039
abbrev ev:=B 3575
abbrev ew:=B 3582
abbrev ex:=B 2046
abbrev ey:=B 4023
abbrev ez:=B 3551
abbrev fa:=B 3069
abbrev fb:=B 4029
abbrev fc:=B 3039
abbrev fd:=B 3959
abbrev fe:=B 3935
abbrev ff:=B 3838
abbrev fg:=B 2043
abbrev fh:=B 3831
abbrev fj:=B 3581
abbrev fk:=B 3823
abbrev fl:=B 3837
abbrev fm:=B 3807
abbrev fo:=B 2015
abbrev fp:=B 2045
abbrev fq:=17452565520
abbrev fr:=8726282760
abbrev fs:=34905131040
abbrev ft:=1056964608
abbrev fu:=2181570690
abbrev fv:=67645734912
abbrev fw:=4363141380
abbrev fx:=0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
abbrev fy:=0xfffffffffffffffffffffffff
abbrev fz:=16515072
abbrev ga:=0x7fffffffffffffff
abbrev gb:=0x3fffffffffffffffffffffffffffffffffffff
abbrev gc:=0x20820820820820820820820820820820820820820820820820820820
abbrev gf:=258048
abbrev gg:=0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffff
abbrev gh:=67628691390
abbrev gi:=0x7ffffffffffffffffffffffff
abbrev gj:=67628437438
abbrev gk:=0xffffffffffffffffffffffff
abbrev gl:=67628691328
abbrev gm:=988524218
abbrev gn:=1090785345
abbrev gp:=0xffffffffffffffff
abbrev gq:=0x3ffffffffffffffffffffffffffffffffffffff
abbrev gr:=65447116800
abbrev gu:=0x20820820
abbrev gv:=63265308730
abbrev gw:=32715696030
abbrev gx:=66588503998
abbrev gy:=66537902080
abbrev gz:=33806219200
abbrev ia:=32723437470
abbrev ib:=50176122880
abbrev ic:=0xffffffffffffffffffffffffffffffffffffffffffffffffffffff
abbrev ie:=0x820820820
abbrev ig:=0x820820
abbrev ii:=988520506
abbrev ij:=0x7ffffffff
abbrev ik:=16361779200
abbrev il:=0xfffffffffffffff
abbrev im:=0x20820
abbrev io:=65446871100
abbrev ip:=0x820820820820
abbrev iq:=67628433470
abbrev ir:=64356335355
abbrev it:=32723435550
abbrev iu:=0x820820820820820820820820820820820820820820820820820
abbrev iv:=29444126427
abbrev iw:=63265546298
abbrev ix:=50175934510
abbrev iy:=33814218719
abbrev iz:=32220243840
abbrev ja:=715825194
abbrev jb:=184594443
abbrev jc:=16357847055
abbrev jd:=0xfffffffff
abbrev je:=47994552320
abbrev jf:=0xffffffffffffffffffffffffffffffffffff
abbrev jg:=0xfffff
abbrev jh:=0x20820820820
abbrev ji:=64440483900
abbrev jj:=55848419328
abbrev jk:=15270936590
abbrev jl:=920128950
abbrev jm:=255651855
abbrev jn:=1022607420
abbrev jo:=60144451584
abbrev jp:=51266715695
abbrev jq:=49085153280
abbrev jr:=32220120990
abbrev js:=27917289114
abbrev jt:=852172800
abbrev ju:=596377635
abbrev jv:=65446871040
abbrev jw:=664535079
abbrev jx:=528349151
abbrev jy:=32715573150
abbrev jz:=30534533148
abbrev kc:=15270993934
abbrev kd:=13850747026
abbrev ke:=596520960
abbrev kf:=783999022
abbrev kg:=453097179
abbrev kh:=0x20820820820820
abbrev kk:=49085337600
abbrev kl:=53794574124
abbrev km:=47256354816
abbrev kn:=13833969810
abbrev ko:=13833863314
abbrev kp:=11995709451
abbrev kq:=0xffffffffffffff
abbrev kr:=53794721580
abbrev ks:=948019346
abbrev kt:=783998976
abbrev ku:=14909496
abbrev kv:=54868729709
abbrev kx:=48330362880
abbrev ky:=47994372140
abbrev kz:=47256174592
abbrev la:=32715694110
abbrev lc:=30064885760
abbrev ld:=184594432
abbrev lf:=16361717775
abbrev lg:=15036055566
abbrev lh:=0x820820820820820820
abbrev li:=851968050
abbrev lj:=749912064
abbrev lk:=715825152
abbrev ll:=715653162
abbrev lm:=187478027
abbrev ln:=53794721536
abbrev lp:=50176122926
abbrev lq:=30064885788
abbrev lr:=13833969792
abbrev lu:=12894445714
abbrev lv:=0x20820820820820820820820
abbrev lw:=40504872
abbrev lx:=64440483840
abbrev ly:=63265546240
abbrev lz:=47994372096
abbrev ma:=45108341376
abbrev mb:=45108338688
abbrev md:=41449840640
abbrev me:=15036112910
abbrev mf:=15036112896
abbrev mg:=374867350
abbrev mh:=119275527
abbrev mi:=0x820820820820820
abbrev mj:=64440238140
abbrev ml:=60144222264
abbrev mm:=56720834560
abbrev mo:=53694058284
abbrev mq:=52687163392
abbrev mr:=49404370990
abbrev ms:=45108338730
abbrev mt:=40812153216
abbrev mu:=32715573120
abbrev mv:=28353603200
abbrev mw:=28353495066
abbrev mx:=19428034316
abbrev my:=13850738688
abbrev mz:=13287661714
abbrev nd:=954433592
abbrev nf:=886259712
abbrev ng:=839068800
abbrev nh:=732868651
abbrev ni:=119304192
abbrev nj:=3727374
abbrev nl:=221564928
abbrev nm:=58888252800
abbrev nn:=30072111132
abbrev np:=28353603226
abbrev nq:=28353496704
abbrev nr:=23991510400
abbrev nt:=20501780288
abbrev nv:=16357847040
abbrev nx:=13304438912
abbrev ny:=11995754507
abbrev nz:=0x6433447c570f89109369539681785d
abbrev oa:=7633633287
abbrev ob:=0x20820820820820820
abbrev oc:=973319866
abbrev od:=852176000
abbrev oe:=318767123
abbrev og:=65447116860
abbrev oh:=58902408576
abbrev oi:=51613155328
abbrev oj:=50175934464
abbrev ol:=49404373888
abbrev oo:=49404185472
abbrev oq:=32723437440
abbrev os:=30541873180
abbrev ot:=30534533120
abbrev ou:=29444015835
abbrev ov:=28353496730
abbrev ow:=22900985856
abbrev ox:=19434833676
abbrev oy:=15032443776
abbrev oz:=15032442880
abbrev pa:=13833961472
abbrev pb:=13565427712
abbrev pc:=13288603794
abbrev pd:=749731840
abbrev pe:=477102108
abbrev pf:=67612438400
abbrev pg:=66588250046
abbrev ph:=60144451640
abbrev pk:=47982837760
abbrev pl:=46182346795
abbrev pm:=45812809770
abbrev pn:=23622321558
abbrev po:=22900899861
abbrev pp:=16357848000
abbrev pt:=13036986368
abbrev pu:=704815146
abbrev pv:=238608384
abbrev pw:=0x7fffffffffffff
abbrev px:=0x3fffffffffffff
abbrev py:=0x7ffffffffffffffffffffff
abbrev ra:=7633661952
abbrev rb:=3324792832
abbrev rc:=988286650
abbrev rd:=948019218
abbrev re:=851971250
abbrev rf:=63250345600
abbrev rg:=58888028214
abbrev rh:=56707203072
abbrev ri:=54801604201
abbrev rj:=41449687424
abbrev rk:=31625170973
abbrev rl:=27917395584
abbrev rm:=25082033600
abbrev rn:=21474919680
abbrev ro:=16106188815
abbrev rp:=5244180
abbrev rq:=13315200
abbrev rr:=11182122
abbrev rt:=0x20820820820820820820
abbrev ru:=9554731154
abbrev rv:=436209306
abbrev rx:=255651840
abbrev ry:=238608398
abbrev rz:=1022361660
abbrev sc:=0x28a259e79689e68e59e7a28a28a29a698a59659659659658628a28e3
abbrev sd:=0x1041001041041041040040040041041001040000000041000000001
abbrev se:=0x1041001000001041001001041001001001041000000000000000000
abbrev sf:=0x1040041041001001041040041041041001000001041040001040040
abbrev sg:=0x1001000000000040000001041040041000000000040040000040000
abbrev sh:=0x1000041001000001041000041041041000000001041000000000040
abbrev si:=0x1000040001040000000001001001040000041040041000040000000
abbrev sj:=61083746360
abbrev sk:=58902183990
abbrev sl:=53794570284
abbrev sn:=53727592488
abbrev so:=51613007916
abbrev sp:=51552387072
abbrev sq:=50176125824
abbrev sr:=50163878784
abbrev ss:=45801802368
abbrev su:=40501288
abbrev sv:=36610654208
abbrev sw:=31138631709
abbrev sx:=20508837709
abbrev sy:=20434654793
abbrev s2:=14176747520
abbrev s3:=13833863186
abbrev s4:=13833863184
abbrev s5:=13565468672
abbrev s6:=13305381010
abbrev s7:=13110450
abbrev s8:=0x40040040000000001041001001001000001041001001000001041
abbrev s9:=0x40000041040000040040000040001000000000000041000000001
abbrev ta:=0x40000000040000000041000001040001041040000000001000000
abbrev tb:=0x1000000000000000041040040040000000041000001000001000
abbrev tc:=0x8a38a28a49259e29e79e79249249259659659659659e19e28a7
abbrev td:=0xffffffffffffffffffffffffffffffffffffffffffffffffff
abbrev te:=0x41000001000041000000000000040000000000000000000000
abbrev tf:=784001920
abbrev tg:=783813504
abbrev th:=715827840
abbrev ti:=647495718
abbrev tj:=436315802
abbrev tk:=436207642
abbrev tm:=374865942
abbrev tn:=187478016
abbrev tp:=151035906
abbrev tq:=9537953810
abbrev tr:=9009471634
abbrev ts:=0x54c84d0ce6cf4d27d30546555d88d915a75b59e89f120721
abbrev tu:=59993193920
abbrev tv:=57996438912
abbrev tw:=5768598
abbrev tx:=53727461416
abbrev ty:=50164064302
abbrev tz:=46182349504
abbrev ua:=40812306432
abbrev ub:=37684510765
abbrev uc:=36610506796
abbrev ud:=31632773120
abbrev ue:=30072225792
abbrev uf:=29444126400
abbrev ug:=27917395610
abbrev uh:=27263078425
abbrev ui:=25769902104
abbrev uj:=23991508992
abbrev uk:=19334186752
abbrev ul:=19334170380
abbrev um:=16361718720
abbrev uo:=16110120960
abbrev uq:=15267266574
abbrev ur:=15036056448
abbrev ut:=13582204930
abbrev uu:=13582204928
abbrev uv:=13565427714
abbrev uw:=13035937794
abbrev ux:=12886057088
abbrev uy:=12885950610
abbrev uz:=0x3ffff
abbrev va:=920350080
abbrev vb:=704815104
abbrev vc:=579338274
abbrev vd:=420585618
abbrev ve:=374957440
abbrev vf:=117440519
abbrev vg:=107763533
abbrev vh:=102236166
abbrev vi:=9537847314
abbrev vj:=7989150
abbrev vk:=3321909261
abbrev vl:=1056440382
abbrev vm:=0xffffffff
abbrev vn:=0x8cc5cd14e74f7d20546558580da89e59f120721
abbrev vo:=0x5c15825435041538d989a85b81c45f4203e13a2
abbrev vp:=67662512127
abbrev vq:=67628433408
abbrev vr:=65514491904
abbrev vs:=63265549952
abbrev vt:=58902405120
abbrev vu:=57996217782
abbrev vv:=57811619840
abbrev vw:=46903767083
abbrev vx:=46903590955
abbrev vy:=45097159296
abbrev vz:=43631247360
abbrev wc:=32723560320
abbrev wd:=32723558400
abbrev we:=32715571230
abbrev wf:=31632654365
abbrev wg:=31625170944
abbrev wh:=28991141568
abbrev wi:=25081939415
abbrev wj:=23991420310
abbrev wk:=14180155392
abbrev wl:=14176800781
abbrev wm:=13020209154
abbrev wn:=11998593035
abbrev wo:=11995755200
abbrev wp:=11995710144
abbrev wq:=10737459840
abbrev wr:=0x58e70f89169581785d
abbrev wt:=0x48e60f79169581785d
abbrev wu:=0x1801c12432c5
abbrev wv:=949059600
abbrev ww:=886046772
abbrev wx:=869219520
abbrev wy:=838860850
abbrev wz:=814743698
abbrev xd:=7454748
abbrev xe:=704817792
abbrev xf:=680566786
abbrev xg:=5858688
abbrev xh:=511182750
abbrev xi:=419537042
abbrev xj:=167813130
abbrev xk:=152084482
abbrev xl:=105385252
abbrev xm:=103567373
abbrev xn:=103432236
abbrev xo:=0x228a38e4862
abbrev xp:=3271569408
abbrev xq:=2250784780
abbrev xr:=73547820
abbrev xt:=33558537
abbrev xu:=13045760
abbrev xv:=0x8a38e4
abbrev xw:=0x4c26433447c56953968173dc85d462
abbrev xx:=988282938
abbrev xy:=920125494
abbrev xz:=869007411
abbrev ya:=838864050
abbrev yc:=818085888
abbrev yd:=637689856
abbrev ye:=563085314
abbrev yf:=391905303
abbrev yg:=323826880
abbrev yh:=318844928
abbrev yi:=318768339
abbrev yj:=302064768
abbrev yk:=101449765
abbrev yl:=65431388220
abbrev ym:=65431388160
abbrev yn:=63265312442
abbrev yo:=62292471424
abbrev yp:=62292233914
abbrev yq:=61218463353
abbrev yr:=61083975736
abbrev yu:=60144455224
abbrev yv:=58902187392
abbrev yw:=56720837888
abbrev yx:=53693910828
abbrev yy:=51613155372
abbrev yz:=51546046508
abbrev zd:=50478379008
abbrev ze:=50175937408
abbrev zf:=49404370944
abbrev zg:=49404182574
abbrev zh:=49085153325
abbrev zi:=45812809728
abbrev zj:=42540625920
abbrev zk:=42540466215
abbrev zl:=41449684992
abbrev zm:=40358903808
abbrev zn:=37583982633
abbrev zo:=36610654252
abbrev zp:=35503099904
abbrev zq:=35502948352
abbrev zr:=34429091840
abbrev zt:=34428944428
abbrev zu:=34428944384
abbrev zv:=32212379550
abbrev zw:=29451204288
abbrev zx:=28991141595
abbrev zy:=27262976025
abbrev zz:=26843648025
abbrev L0:=25081937943
abbrev L1:=19360908808
abbrev L4:=18320740365
abbrev L8:=16357785615
abbrev St:=16106189760
abbrev aa0:=15270993920
abbrev aa1:=15270936576
abbrev aa2:=15267267456
abbrev aa3:=15036113792
abbrev aa4:=15032442894
abbrev aa5:=13833961488
abbrev aa6:=13582237696
abbrev aa7:=13565468674
abbrev aa8:=13565460480
abbrev aa9:=13304430608
abbrev ab0:=13035937792
abbrev ab1:=13020168194
abbrev ab2:=12894437392
abbrev ab3:=12894371840
abbrev ab4:=12894339218
abbrev ab5:=0x228e38e5965965965965965965
abbrev ab6:=0x20820820820820820820820820
abbrev ab7:=5324820
abbrev ab8:=0x23861
abbrev ab9:=0x228a3
abbrev ac0:=0x228a0
abbrev ac1:=0x218a2
abbrev ac2:=8992694418
abbrev ac3:=8740970498
abbrev ac4:=8598421520
abbrev ac5:=8598364162
abbrev ac6:=8590041234
abbrev ac7:=7633633728
abbrev ac8:=50343939
abbrev ac9:=3321909248
abbrev ad0:=3271557312
abbrev ad1:=3254784009
abbrev ad2:=2250768396
abbrev ad3:=0x8218a18628a48e59e59659a2
abbrev ad4:=0x820820820820820820820820
abbrev ad5:=0x1801c1202243
abbrev ad6:=0x1402c644c758
abbrev ad7:=0x269a18a28a28a39a68638a2
abbrev ad8:=0x218a18628a48e59e59659a2
abbrev ad9:=0x218628a2924924924924924
abbrev ae0:=937393600
abbrev ae1:=801042432
abbrev ae2:=732868608
abbrev ae3:=696295426
abbrev ae4:=681738240
abbrev ae5:=679518210
abbrev ae6:=562044928
abbrev ae7:=511180830
abbrev ae8:=460175067
abbrev ae9:=453095451
abbrev af0:=443025050
abbrev af1:=391906775
abbrev af2:=357912576
abbrev af3:=170394240
abbrev af4:=151035904
abbrev af5:=119275520
abbrev af6:=0x9a68a28a28a39a68638a2
abbrev af7:=0x820820820820820820820
abbrev af8:=0x3503914d65176e16626a3
abbrev af9:=0x2801c120224359271889e
abbrev ag0:=0x2001c124338c8187d985b
abbrev ag1:=0x238628a49238e59628a6
abbrev ag2:=0x228618e19a69a68e5862
abbrev ag3:=0x7ffffffffffffffffff
abbrev ag4:=(gr,10)
abbrev ag5:=(nl,6)
abbrev ag6:=(jb,6)
abbrev ag7:=(ja,8)
abbrev ag8:=(ld,5)
abbrev ag9:=(it,10)
abbrev ah0:=(pe,6)
abbrev ah1:=(pd,5)
abbrev ah2:=(ll,6)
abbrev ah3:=(ku,6)
abbrev ah4:=(kp,6)
abbrev ah5:=(jy,10)
abbrev ah6:=(s7,6)
abbrev ah7:=(oz,5)
abbrev ah8:=(mu,9)
abbrev ah9:=(jt,7)
abbrev ai0:=(js,6)
abbrev ai1:=(ji,10)
abbrev ai2:=(rr,6)
abbrev ai3:=(pn,6)
abbrev ai4:=(pk,5)
abbrev ai5:=(os,8)
abbrev ai6:=(ni,8)
abbrev ai7:=(nd,7)
abbrev ai8:=(mf,7)
abbrev ai9:=(li,7)
abbrev aj0:=(kz,5)
abbrev aj1:=(ku,7)
abbrev aj2:=(je,9)
lemma h8:a5.all (fun x=>(Nat.land x c6==x)&&(x != 0)&&(x != c6))=true:=by decide +kernel
lemma i1:a5.Nodup:=by decide +kernel
abbrev bY:List (ℕ×ℕ):=[]
abbrev bZ:=[(vc,5)]
abbrev cA:List (ℕ×ℕ):=[]
abbrev cB:List (ℕ×ℕ):=[]
abbrev Zy:List (ℕ×ℕ):=[]
abbrev Zz:=[ah9,(mb,8),(jo,8),(yc,5),(lk,6)]
abbrev aA:=dm
abbrev aB:=[(ac8,5)]
abbrev aC:List (ℕ×ℕ):=[]
abbrev aD:List (ℕ×ℕ):=[]
abbrev aE:List (ℕ×ℕ):=[]
abbrev aG:List (ℕ×ℕ):=[]
abbrev aH:=[(ng,8),(xe,8),(19629343872,5),(nq,7),(vb,5),(ss,6)]
abbrev aI:=dm
abbrev aJ:List (ℕ×ℕ):=[]
abbrev aK:=[(vf,5)]
abbrev aL:=[(ra,8),(mf,8),ai6]
abbrev aM:=dj
abbrev aO:List (ℕ×ℕ):=[]
abbrev aP:List (ℕ×ℕ):=[]
abbrev aQ:List (ℕ×ℕ):=[]
abbrev aR:=[(jb,7),(10737459210,5),(xp,5),ag8]
abbrev aS:=[(wq,5),(yj,5)]
abbrev aT:=[(jz,7),(ot,5),(lc,5),(ui,5),(60129542200,5),(lq,7),(65431142460,9),(ym,9)]
abbrev aU:=dm
abbrev aV:List (ℕ×ℕ):=[]
abbrev aW:List (ℕ×ℕ):=[]
abbrev aX:=[(km,7)]
abbrev aY:=[ai6,ag5,ag8,(xp,5),(ra,8),(uo,8)]
abbrev aZ:=dj
abbrev bA:List (ℕ×ℕ):=[]
abbrev bB:=[(lk,6),ah2,(pu,6),ai2]
abbrev bC:=[(sp,5)]
abbrev bD:=[(ju,7),(ti,7)]
abbrev bE:=di
abbrev bF:=di
abbrev bG:=[(ti,7),(ju,7),(vh,5)]
abbrev bH:=[ah7,ag8]
abbrev Jp:=dk
abbrev Jq:List (ℕ×ℕ):=[]
abbrev Jr:=[ag8,(ac8,5),ag6]
abbrev Js:=[(aa0,9)]
abbrev Jt:=[ai6]
abbrev Ju:List (ℕ×ℕ):=[]
abbrev Jv:=[ah7,(pv,6),ag5,ai8,ai6]
abbrev Jw:=[ah7,(pv,6),ag5,ai8]
abbrev Jx:=[(ow,7),(lc,5)]
abbrev Jy:=[(jz,7),(po,7),(wg,8),(sw,8),(ot,5),(ui,5)]
abbrev Jz:=[(jz,7),(lq,7),(ui,5),(aa4,7),(23991418902,7),(32715694080,8)]
abbrev Ka:List (ℕ×ℕ):=[]
abbrev Kb:=[ag7,aj1,ah9,(13107250,5),(ms,9),(ph,9),(gv,10),(ly,10),(ii,10),(li,6)]
abbrev Kc:List (ℕ×ℕ):=[]
abbrev Kd:=[(pv,6),(yd,5),(vb,5)]
abbrev Ke:=[(lx,9)]
abbrev Kf:=[ai4,ah1]
abbrev Kg:=[(zm,7),(wk,7),ai4,ah1,(lz,8)]
abbrev Kh:=[(zm,7),(wk,7),ai4,ah1]
abbrev Ki:=[(lx,8),(ot,5),(vz,5),(rh,7),aj2,(ym,9)]
abbrev Kj:=[(km,7),(lj,7),aj0]
abbrev Kk:=[(lx,8),(ot,5),(vz,5),(rh,7),(jv,9)]
abbrev Kl:=[(lx,8),(ot,5),(vz,5),(rh,7)]
abbrev Km:=[(wo,9)]
abbrev Kn:=[(ra,8)]
abbrev Ko:=dk
abbrev Kp:=dk
abbrev Kq:=[(ac7,8)]
abbrev Kr:List (ℕ×ℕ):=[]
abbrev Ks:List (ℕ×ℕ):=[]
abbrev Kt:List (ℕ×ℕ):=[]
abbrev Ku:=[ag6,(tn,5)]
abbrev Kv:List (ℕ×ℕ):=[]
abbrev Kw:=[(po,6),(wl,7),(sw,7),(jz,6)]
abbrev Kx:=[(rp,5),(vh,5)]
abbrev Ky:=[ag6,(nj,6),(rx,8)]
abbrev Kz:=[(kp,7)]
abbrev La:=[(3993615,8),(pv,6)]
abbrev Lb:=[ag8,(vf,5),ag5,(lm,7),(af5,5)]
abbrev Lc:=[(jb,7)]
abbrev Ld:=[(lm,8)]
abbrev Le:=[ag6,(lm,7),ag5,(pv,6),(nj,6)]
abbrev Lf:=[(aa4,7),ah4,ag6,(ro,7)]
abbrev Lg:=[ah4,(ro,7),(ac8,5),ag6]
abbrev Lh:=[ah4,ag6,(ro,7),(xp,5),ag8,ah7]
abbrev Li:=[ah4,ag6,(ro,7),(L8,9),(uq,7)]
abbrev Lj:=[ah4,ag6,(ro,7)]
abbrev Lk:=[(uf,9),(rm,9),(pp,9),(s2,5),ag8,(ow,6),(wp,6),(St,7)]
abbrev Ll:=[(kx,7),(zf,8)]
abbrev Lm:=[(pu,8)]
abbrev Ln:=[(re,9)]
abbrev Lo:=[(mg,9)]
abbrev Lp:List (ℕ×ℕ):=[]
abbrev Lq:=[(ti,7),(mg,8),(rp,5),(tm,6),ah6,ai9,(ya,7)]
abbrev Lr:=[(ti,7),(mg,8),(rp,5),(tm,6),ah6,ai9,(ww,7)]
abbrev Ls:=[(ti,7),(mg,8),(rp,5),(tm,6),ah6,ai9]
abbrev Lt:=[(lz,8)]
abbrev Lu:=[(ky,9)]
abbrev Lv:=[(oj,9)]
abbrev Lw:=[(pm,9)]
abbrev Lx:=[(45108166698,8)]
abbrev Ly:List (ℕ×ℕ):=[]
abbrev Lz:=[(zi,5),(aa1,5),(zl,5),(lz,6)]
abbrev Ma:=[aj0,(lg,6),ah2,(oj,7)]
abbrev Mb:=[(lk,7),(ae4,5),(pu,6)]
abbrev Mc:=dh
abbrev Md:=[(kt,9)]
abbrev Me:=[(lk,6),ag7,ah1,ah2,(kt,8),(ry,9)]
abbrev Mf:=[(lk,6),ag7,ah1,ah2,(kt,9)]
abbrev Mg:=[(lk,6),ag7,ah1,ah2,(kt,8)]
abbrev Mh:=[ai9,(ju,7)]
abbrev Mi:=[ai5,aj0,(rz,8),(ky,9)]
abbrev Mj:=[ai5,aj0,(rz,8),(ml,8)]
abbrev Mk:=[ai5,aj0,(rz,8),(ml,8),(ww,7)]
abbrev Ml:=[ai5,aj0,(rz,8),(jv,9)]
abbrev Mm:=[ai5,aj0,(rz,8)]
abbrev Mn:=[ai4,ah1,(ae4,5),(lj,7),(lz,8)]
abbrev Mo:=[(jv,10)]
abbrev Mp:=[ag4,(ly,10),(ma,9),(pf,11),(mt,6),(ua,6),(yw,9),(va,10),(tf,10),(ze,10),(vt,10),(ib,10),(vq,11),(jo,6),(rq,6)]
abbrev Mq:=[ag4,(ly,10),(ma,9),(pf,11),(mt,6),(ua,6),(yw,9),(va,10),(tf,10),(ze,10),(vt,10),(ib,10),(jo,6),(rq,6)]
abbrev Mr:=[(iw,12),(gl,13)]
abbrev Ms:=[(mm,9)]
abbrev Mt:=dn
abbrev Mu:=[(jj,8)]
abbrev Mv:=[(mm,9)]
abbrev Mw:List (ℕ×ℕ):=[]
abbrev Mx:=[(lj,6)]
abbrev My:List (ℕ×ℕ):=[]
abbrev Mz:=[(je,8),(nf,6),(jj,7),(lc,5),(ue,7)]
abbrev Na:=[(vh,5),(uq,7),(lg,8)]
abbrev Nb:=[(uq,7),(lg,7),(vh,5)]
abbrev Nc:=[(jk,9),(nn,7),(mw,7),ah0,(tm,6)]
abbrev Nd:List (ℕ×ℕ):=[]
abbrev Nf:=[(rl,6)]
abbrev Ng:=[ah3,(nf,6),ah0,(lj,6),(nd,8)]
abbrev Nh:=[ah3]
abbrev Ni:=[aj1,(nf,6),ah0,(lj,6),ai7]
abbrev Nj:=[ah3,(nf,6),ah0,(lj,7),ai7]
abbrev Nk:=[ah3,(nf,6),ah0,(lj,6),ai7]
abbrev Nl:=[(re,9)]
abbrev Nm:=[(od,9)]
abbrev Nn:=[(tk,5),ag6]
abbrev No:=[(rv,7),(yi,7),(184595136,7),(ae9,8)]
abbrev Np:=[(oc,10)]
abbrev Nq:=[(xx,9)]
abbrev Nr:=[(xd,7),(xg,7),(tw,7),(3728256,7),(ab7,5),(nj,6)]
abbrev Ns:=dq
abbrev Nt:=[ag7,(jt,6),ah3,ai7]
abbrev Nu:=[(rv,6)]
abbrev Nv:List (ℕ×ℕ):=[]
abbrev Nw:=[(yh,5),ag8,(tj,7),(jb,7)]
abbrev Nx:=[(yh,5),ag8,(tj,7)]
abbrev Ny:=[(od,8),(re,8),(ii,9),(oc,9)]
abbrev Nz:=dq
abbrev Oa:=dh
abbrev Ob:=dh
abbrev Oc:=[(th,9)]
abbrev Od:=[(xx,9)]
abbrev Oe:=[(ll,8)]
abbrev Of:=dh
abbrev Og:=[ai2,ai9,(ll,7)]
abbrev Oh:=dp
abbrev Oi:=[(ke,6),(ju,6),ag6,(lm,7),ag7]
abbrev Oj:=[(th,8),ag7,(rc,9),ah2,ai2,ai7,(af0,7)]
abbrev Ok:=[(oy,8)]
abbrev Ol:=[(wq,5),ai8,(xg,6)]
abbrev Om:=[(xg,7),(3728256,7),(32220120960,8)]
abbrev On:=[(ur,8)]
abbrev Oo:=[(xg,6),(wq,5),(oy,7)]
abbrev Op:=[(ii,10),(rc,10)]
abbrev Oq:=[(pu,7),(ke,7),(ju,7),(lm,8),ah2]
abbrev Os:=[(rc,10),(oc,10)]
abbrev Ot:List (ℕ×ℕ):=[]
abbrev Ou:=[(tk,5),ah9,(nd,8)]
abbrev Ov:=dh
abbrev Ow:=[(pu,8)]
abbrev Ox:=[(lk,6),(nd,8),ag7,(wy,5),(tk,5),ah2]
abbrev Oy:=dp
abbrev Oz:=dq
abbrev Pa:=[ah9,ah3,(rq,6),ai2,(lk,7),(oc,9)]
abbrev Pb:=dp
abbrev Pc:=[ai7,(re,8),(th,8),ag7,(od,8),(rv,6),ah3,(rq,6),(xe,6),(af0,7)]
abbrev Pd:=[(ov,8),(mv,8),(tj,7),(ug,8)]
abbrev Pe:=[(ov,8),(tj,7)]
abbrev Pf:=[ah5,(lq,7),(np,9),(uj,6),(nr,8),(rn,5),(lc,5)]
abbrev Pg:=[ah5,(lq,7),(np,9),(uj,6)]
abbrev Ph:=[(la,10),ah5]
abbrev Pi:=[(nr,9),(wj,9)]
abbrev Pj:=[ah8,(la,10)]
abbrev Pk:=[ah5]
abbrev Pl:=[(mv,8),(ug,8),(nr,8),(la,9),(lc,5),ah7,(tj,7)]
abbrev Pm:=[ah8]
abbrev Pn:=[ah5]
abbrev Po:=[(la,10)]
abbrev Pp:List (ℕ×ℕ):=[]
abbrev Pq:List (ℕ×ℕ):=[]
abbrev Pr:=[(ov,8),(np,9),(la,9),(zv,9),(lq,6),(nq,6),(mw,6),ai0,(aa2,6),(rv,6),(uj,6)]
abbrev Ps:=[(xd,7),(ml,8),(km,8)]
abbrev Pt:=[(jy,11)]
abbrev Pu:=[(jv,9),ah0,(sj,9),(ww,7),(jz,7),(ot,5)]
abbrev Pv:=[(io,11)]
abbrev Pw:=[(jl,11)]
abbrev Px:=[(oa,8),(mh,8),(kp,7),(lg,7)]
abbrev Py:=dg
abbrev Pz:=[(ng,7),(rn,5),(58888249344,8),(nr,8),(uj,6)]
abbrev Qa:=[(nn,8)]
abbrev Qb:=[(lg,7),(nn,7),(js,7)]
abbrev Qc:=[(lg,8)]
abbrev Qd:=[(nn,7),(lg,7),ai0,ai3,(tw,6)]
abbrev Qe:=[(mm,9),(od,9),(nm,10),(tv,10),ah9,(ve,8),(sp,5),(rn,5)]
abbrev Qf:=[(ia,12)]
abbrev Qg:=[(ur,7),ai0,ai3,(tw,6)]
abbrev Qh:=[(mf,8)]
abbrev Qi:=[(aa0,9)]
abbrev Qj:=[(me,9)]
abbrev Qk:=[ai8,ah7,(ry,8)]
abbrev Ql:=[(oa,8)]
abbrev Qm:=[(jq,9)]
abbrev Qn:=di
abbrev Qo:=di
abbrev Qp:=[(s2,5),(af5,5),ah4,(jq,8),(lf,9),(zk,9)]
abbrev Qq:=[(mw,6),ag9,ah5,(jz,7),(ww,7),(mj,9),(vu,9),(rg,8),(jv,8),(vl,10),(sk,10),(67628437376,11),(gv,9)]
abbrev Qr:=[ag4,ai1,(jj,7),(wd,9),(gm,11),(gw,11),(gj,13),(oh,12)]
abbrev Qs:=[ag4,ai1,(jj,7),(wd,9),(gm,11),(gw,11),(gj,13)]
abbrev Qt:=[(vq,11)]
abbrev Qu:=[(jv,10)]
abbrev Qv:=[(ke,7),(vb,5)]
abbrev Qw:=[(kt,9),ai6,(yd,5),(ae2,9),(vb,5)]
abbrev Qx:=[(vl,11)]
abbrev Qy:=[(io,11)]
abbrev Qz:=[(sj,9)]
abbrev Ra:=[(sj,9)]
abbrev Rb:=[(rx,9)]
abbrev Rc:=[(wy,5),(tk,5),(61083746304,6)]
abbrev Rd:=[(jv,9),ag9,ah0,(we,8),ai4,(tk,5),ah1,(wy,5),(sk,10),(xy,8),(ix,10),(gv,10),(rg,9)]
abbrev Re:=[(jv,9),ag9,ah0,(we,8),ai4,(tk,5),ah1,(wy,5),(sk,10),(xy,8),(ix,10),(gv,10)]
abbrev Rf:=[(lp,12),(sq,12)]
abbrev Rg:=[aj2,(jo,7),(nf,7)]
abbrev Rh:=[(ml,8),(jj,7),(xd,7),(ab7,5)]
abbrev Ri:=[(lj,7),aj1,(xd,7),(rz,8),(nf,7)]
abbrev Rj:=[(ph,9),aj2,ag4,(io,10),(ji,11),(jn,10),(nf,7),(lj,7),aj1,(xd,7),(yc,5),(ab7,5)]
abbrev Rk:=[(ph,9),aj2,ag4,(io,10),ai1,(jn,10),(nf,7),(lj,7),aj1,(xd,7),(yc,5),(ab7,5)]
abbrev Rl:=[(lz,6)]
abbrev Rm:=[(jq,9),(40358903845,8),(14180155405,8),(ky,7)]
abbrev Rn:=[(67628687360,12),(rg,9),(nr,9),(mg,9),(ry,9),(65446874880,10),ai1,(ol,10)]
abbrev Ro:=[(yv,11)]
abbrev Rp:=[(rf,11)]
abbrev Rq:=dg
abbrev Rr:=[(sp,5),(rl,6),(rq,6)]
abbrev Rs:=[(12782592,5),(jo,6),ah9,(mv,8),(45812984448,10),(yo,9)]
abbrev Rt:=[(ue,7),(mv,8),(ve,8),(15270994816,10)]
abbrev Ru:=[(rm,10)]
abbrev Rv:=dk
abbrev Rw:=[(ra,8)]
abbrev Rx:=[(pm,9),(mw,7),ai9,(xx,9)]
abbrev Ry:=[(pm,9),(mw,7),ai9]
abbrev Rz:=[(pp,10)]
abbrev Sa:=[(mv,8),(rm,9),(pp,9),ah7,(yh,5),(rl,6)]
abbrev Sb:=[ag4,(mb,6),(ue,7),ai8,(lk,7),(sp,5),ah9,(md,9),(ve,8),(ol,10),(tf,10),(vs,11),(wc,11),(tv,10),(pf,11),(oh,12)]
abbrev Sc:=[ag4,(mb,6),(ue,7),ai8,(lk,7),(sp,5),ah9,(md,9),(ve,8),(ol,10),(tf,10),(vs,11),(wc,11),(tv,10),(pf,11)]
abbrev Sd:=[(rf,11)]
abbrev Se:=[(vy,5),(rj,9),(tg,9),(iz,10),(mb,6),(yj,5),(ng,7),(45812812416,9),(sr,9),(md,9)]
abbrev Sf:=[(yv,11)]
abbrev Sg:=[(iq,12)]
abbrev Sh:=dg
abbrev Si:=[ai0,ah6,(vy,5)]
abbrev Sj:=[(vy,5),(715655808,8),(851971200,8),(nq,8),(af3,5),(yp,9),(ya,7),(ss,7),(rv,6)]
abbrev Sk:=[(yn,12)]
abbrev Sl:=[(ke,8),(647651328,8),(ng,7),(ve,8),(yj,5),(yd,5),(1863680,5),(318846144,7)]
abbrev Sm:=[(1056444350,12)]
abbrev Sn:=[(pm,9),(rj,9),ah8,(tg,9),(xh,9),(sr,9),(tm,6),(oo,9),(ya,7)]
abbrev So:=[(gl,13),(gj,13)]
abbrev Sp:=[(67612434494,12)]
abbrev Sq:=[(iq,12)]
abbrev Sr:=dg
abbrev Ss:=[(sq,12)]
abbrev Su:=[(ra,8),ai6,(md,9)]
abbrev Sv:=dg
abbrev Sw:=[(pm,9),(kp,7),(ju,7)]
abbrev Sx:=[(oo,9),ah8,(63265312384,10),(af3,5),(10740040320,5),(sr,9),(rj,9),(tg,9),(nm,9)]
abbrev Sy:=[(gl,13)]
abbrev Sz:=[(gl,13)]
abbrev Ta:=[(it,11)]
abbrev Tb:=dj
abbrev Tc:=dj
abbrev Td:=[(jk,9),(gv,10),ah5,(jl,10),ah0,(xh,9),(mj,9),(vh,5),(zg,9)]
abbrev Te:=[(gj,13)]
abbrev Tf:=[(og,12)]
abbrev Tg:=dl
abbrev Th:=dl
abbrev Ti:=[(wj,9),(mg,9)]
abbrev Tj:=[ah8,(jk,9)]
abbrev Tk:=[ag9]
abbrev Tl:=[(ae7,9)]
abbrev Tm:=[ah8]
abbrev Tn:=[ag9]
abbrev To:=[ai3,(lg,6),ai0,ah0,(tm,6),(nn,6),(jz,6),(nq,6),(mw,6),(aa2,6),ai5,(we,8),(ov,8),(xh,9),(oq,9)]
abbrev Tp:=[(ma,9),(ms,9)]
abbrev Tq:=[(mj,9),(vu,9),ai0,ai3,ah6,(tw,6),(oo,9),(jr,9)]
abbrev Tr:=[(mj,9),(vu,9),ai0,ai3,ah6,(tw,6)]
abbrev Ts:=[ai1,(pg,11)]
abbrev Tt:=[(ol,10),(mr,10)]
abbrev Tu:=[(vj,10),(iz,10)]
abbrev Tv:=[(oo,9),(mr,10)]
abbrev Tw:=[(ms,9)]
abbrev Tx:=[(tv,10)]
abbrev Ty:=[(oo,9)]
abbrev Tz:=[(mj,9)]
abbrev Ua:=[(mr,10)]
abbrev Ub:=[ai0,(tw,6),ah6,(11184768,6),(rq,6),ah3,(oy,6),(lg,6),ai3,(lq,6),(mt,6),(ua,6),(mb,6),(lx,8),(me,8),(aa3,8),(zv,9)]
abbrev Uc:=dn
abbrev Ud:=[(md,9)]
abbrev Ue:=[(kt,8),ah1,(oj,7),ai4,(vb,5)]
abbrev Uf:=[(md,9),ai8,(lk,7),(je,8),ah7]
abbrev Ug:=[(oj,7),aj2,(mb,7),(pv,7)]
abbrev Uh:=[(oj,7),(km,6),(mb,6),(lj,6),(lz,6),(zi,5),(zf,8),(zl,5),(pv,6),(aa1,5),(ua,6),(kt,8)]
abbrev Ui:=[(ky,7),(me,8),ag7,(ty,9),ah2,ai2,(nj,6),(ib,10),(zg,9),(ti,7),(uq,7)]
abbrev Uj:=[(ky,7),(me,8),ag7,(ty,9),ah2,ai2,(nj,6),(ib,10)]
abbrev Uk:=[(jt,6),(ia,11),(gm,11),ai2,(gx,12),ah3,(lx,8),(mm,8),(ov,8),(aa3,8),(me,8),(xy,8),(od,8),(th,8),ag7,(gv,9),(wd,9),(oq,9),(jn,9),(xh,9),(oy,6),(ss,6),(nf,6),(nj,6),(gw,11),(jz,6),ai5,(58888031670,9),(ty,9),(58902187446,11),(oh,11),(lp,11),(io,10),(sq,11)]
abbrev Ul:=[(ow,7),(vr,9),ag4,(kx,7),(jq,8),(s2,5)]
abbrev Um:=[(ow,7),(vr,9),ag4,(kx,7)]
abbrev Un:=[(jq,9),(jv,9)]
abbrev Uo:=[aj2,(kx,8),(jq,8),(630456320,5),ag5]
abbrev Up:=[aj2,(kx,8),ag5]
abbrev Uq:=[ag4,(kk,10)]
abbrev Ur:=[(je,8),ag5,(kx,7)]
abbrev Us:=[(ow,6),(kx,7),ag5,(jj,7),(31146233856,8),(kk,9),(vv,9),ag4]
abbrev Ut:=[ag4]
abbrev Uu:=[ag4]
abbrev Uv:=dn
abbrev Uw:=[(vv,9),(s2,5),(ow,6),ag5,(jq,8),(kx,7),(jo,6),(kk,9),(ud,9)]
abbrev Ux:=[(jq,9)]
abbrev Uy:=[(lj,6),(lx,8),ag5,(jo,6),(ud,9),(rh,6),(mm,8),(lz,6)]
abbrev Uz:=[(L0,9),ag9]
abbrev Va:=[(wk,7),(po,6),(ad0,5),(yi,7),ag9,(zy,6)]
abbrev Vb:=[(ae7,9),(yf,9)]
abbrev Vc:=[ah8,(16357786560,9)]
abbrev Vd:=[ag9,(L8,9)]
abbrev Ve:=[ah4,(lf,9),(po,6),(ou,9),(wp,6),(357826581,6),(af1,9),(um,9),(wi,9),(wf,9),(ia,11)]
abbrev Vf:=[(gy,11),(tu,12),aj1,(ma,9),(pf,11),(gh,14),ah6]
abbrev Vg:=[(wj,9),(mg,9),(iz,10),(tu,12),(rg,9),(ry,9),ai1]
abbrev Hy:=[(kg,10),(oo,9),ah8,(jk,9),(pp,10),(rj,9),(tg,9),(gh,14)]
abbrev Hz:=[(zz,5)]
abbrev Ia:=[(wo,9),(ny,9),(kg,10),(yi,7),(ad0,5),(oe,5),(zy,6),(uh,6)]
abbrev Ib:=[(kg,10)]
abbrev Ic:=[(ae8,11)]
abbrev Id:=[(yf,9)]
abbrev Ie:=[ai6]
abbrev If:=[(119275968,8)]
abbrev Ig:=di
abbrev Ih:=[(af2,6),(af1,9),(lm,7),ag8,(oe,5),(jm,9),(392000960,9)]
abbrev Ii:=[(ov,9)]
abbrev Ij:=[(ou,10),(kg,10)]
abbrev Ik:=[(js,7)]
abbrev Il:=[(uf,9),(ou,9),(zx,9),ah4]
abbrev Im:=[(js,8)]
abbrev In:=[ah4,(mw,6),(nq,6),(js,7),(ui,5),(29444124672,6)]
abbrev Io:=[(iv,11)]
abbrev Ip:=[(wo,9)]
abbrev Iq:=[(ph,9)]
abbrev Ir:=[(ms,9)]
abbrev Is:=[(yr,10),(tz,9),(869010675,9),(nh,9),aj1,(ke,6),(wx,9)]
abbrev It:=[(ms,8)]
abbrev Iu:=[(61218459705,9)]
abbrev Iv:=[(869216256,8),(tz,9),(kg,9),(yq,10)]
abbrev Iw:=[(vx,10)]
abbrev Ix:=[(46903769792,11)]
abbrev Iy:=[(vw,11)]
abbrev Iz:List (ℕ×ℕ):=[]
abbrev Ja:=[(uf,9),(wh,7),(yg,7),(187478720,7),(26850201600,4)]
abbrev Jb:=[ag6,(ju,6),ah3,(nh,9),(wx,9),(wh,7),(zz,5),(20719940800,7),(ou,9),(zw,10)]
abbrev Jc:=[(gx,12)]
abbrev Jd:List (ℕ×ℕ):=[]
abbrev Je:=[(gy,11),(gz,11),(tu,12),(iy,12),(jx,12),(ir,13),(vv,9),(wf,9),(uf,9),(ou,9),(rm,9),(wx,9),(732871360,9),(nh,9),(jm,9),(vp,12),(s2,5),(oe,5),ag8,(po,6),(wp,6),(oa,6),(596379840,6),(af2,6),(St,7),(sw,7),(jc,9),(jp,11),(me,8),ai7,(uh,6),(ud,9),(ro,7),(wh,7),(zk,9),ag5,ah4]
abbrev Jf:=[(L0,9),(mr,10),ag9,(iv,11),(gh,14),ai3]
abbrev Jg:=[(ph,9)]
abbrev Jh:=[(vj,10),(yu,10),(ia,11),(tu,12),ag4,(yf,9),(rx,9),(jn,10),(15445690,10)]
lemma b7:(((((((((((X (Y 0x341404445) jt li ds dr)&&(X (Y 0x5cd750656) jt jt dx ds))&&((X (Y 0x4cc5cd5517d28d38578585593dd) mb ke eu ef)&&(X (Y 0x44c40d3918d289381781859951d) jj ke ee ef)))&&((X (Y 0x54e5d05913d48608e2) jo jj eu ee)&&(X (Y 0x5c158374d70f45941b) yc xj dt dr)))&&((eu.all (fun a=>dx.contains a))&&(eu.all (fun a=>dt.contains a))))&&(((((X (Y 0x60164501361731935d) ac8 vc dv dr)&&(ed.all (fun a=>dv.contains a)))&&((X (Y 0x2c01c128344c40f75871b) ng jb ed ed)&&(X (Y 0x24a3d06dc) xe ng ed ed)))&&((X (Y 0x7c888a64e7101e0) 19629343872 rn dv ds)&&(X (Y 0x2408410c52928931171d87d985d) js ju ea dr)))&&((X (Y 0x6c16437048477c988a) nq js du ea)&&(X (Y 0x6d46557573e0361463) vb kz dv dt))))&&(((((X (Y 0x2486536d4757860) ss mt a5 a5)&&(ed.all (fun a=>du.contains a)))&&((X (Y 0x5c754958a4cb74d6cf7106518df) ly rf fg ed)&&(eg.all (fun a=>dz.contains a))))&&((X (Y 0x7808017c27927d3814699) oa mh em eg)&&(X (Y 0x6806016428187997da39e31f360) ra oa ep em)))&&((X (Y 0x4c05015437cc80d84f81839985b) mf jb ep ed)&&(X (Y 0x300341382) ni mh ej eg))))&&(((((X (Y 0x38c692653614) ni ni ep ej)&&(X (Y ts) gv ik ew ep))&&((X (Y 0x1437d38d589685775b) gv gv ex ew)&&(X (Y 0x8018448850930d68576996dc6dd) jz li dw dr)))&&((X (Y 0x88e84f8107206e16a2) ot lc dw ds)&&(X (Y 0x88e84f810) lc lc dw ds)))&&((X (Y 0x8418833cd40f89911b) ui xj dw dr)&&(X (Y 0xc01011428588998da) 60129542200 vf ea dz))))&&((((((((X (Y 0x80d8508910930d61176996dc6dd) jz jt dy dx)&&(X (Y 0x38380439a3db85c421) lq jz dw dy))&&((X (Y 0x204431a3db35c6203e1662) jb jz du dy)&&(X (Y 0x7c03448580d93dc) 10737459210 oe du dr)))&&((X (Y 0x3023447887ca614656) xp rp ds dr)&&(X (Y 0x3003413c46dc) ld oe ds dr)))&&((ef.all (fun a=>du.contains a))&&(ef.all (fun a=>ds.contains a))))&&(((((X (Y 0x8080168368c84d6cf11889971b15e8df761) 65431142460 ny ez ef)&&(X (Y 0x7ce34f1d0860361262) wq lc du ds))&&((X (Y 0x6401c134471829941c) yj oe du dr)&&(X (Y 0x80768938a84d6cf6d089971b8df761462) ym mv ez ef)))&&((ez.all (fun a=>dw.contains a))&&(ez.all (fun a=>ea.contains a))))&&((X (Y 0x4c26433447c558e70f89155a85d5e0) ly yl el ez)&&(X (Y 0x48c50d5513933d76996dd) nl ke a5 a5))))&&(((((X (Y 0x1801c12027927d3814) ac7 mh fb eg)&&(X (Y 0x306347388) ra ac7 ej fb))&&((X (Y 0x3d05566dc) lk jt ds ds)&&(X (Y 0x5cd50f5515533955178d981b85d) km lk dt ds)))&&((X (Y 0x48c54e50f4d13578607e3) uo kx ds dt)&&(ej.all (fun a=>dz.contains a))))&&((ej.all (fun a=>ds.contains a))&&(X (Y vn) gv ik fo ej))))&&(((((X (Y 0xcc04d1515526d8) ll ke a5 a5)&&(X (Y 0x74d6cf6511530d5057) pu lk a5 a5))&&((X (Y 0x8c888a44e5e05a2) sp rn ds ds)&&(X (Y 0x44e5d01515d41173e05620e3) ku jj dx ds)))&&((X (Y 0x5c159911d) 13107250 vc dx dr)&&(X (Y 0x80692653757518) ti ju dr dr)))&&((ex.all (fun a=>dr.contains a))&&(X (Y 0x80692653614) mh mh ff eg)))))&&((((((((X (Y 0x4468864a4d6) vh rp dr dr)&&(dr.all (fun a=>a==gn||eg.contains a)))&&(([gn,fw,fs].all (fun r=>(gn::[fw,fs]).contains r))&&(dr.all (fun a=>a==fw||ff.contains a))))&&(([fw,fs].all (fun r=>(fw::[fs]).contains r))&&(dr.all (fun a=>a==fs||ex.contains a))))&&(([fs].all (fun r=>(fs::[]).contains r))&&(X (Y 0x4805014c25453123933543d76996dd) rx jw dt dr)))&&(((((X (Y 0x24c84d54e2d28d35d44551d87d98da85b) ma rx dx dt)&&(X (Y 0x470c914b) ms ma dx dx))&&((X (Y 0x1070c914b40d59389f) ph ma dx dx)&&(X (Y 0x3507e2) oz lc ds ds)))&&((eh.all (fun a=>ds.contains a))&&(es.all (fun a=>dz.contains a))))&&((es.all (fun a=>dv.contains a))&&(X (Y 0x4c05015437cc80d84f81839985b39e69f) aa0 ny ef es))))&&(((((X (Y af8) pv jo a5 a5)&&(X (Y 0x54e50f4d13578607e3) mf km ds dt))&&((ep.all (fun a=>ds.contains a))&&(ds.all (fun a=>a==fw||ep.contains a))))&&(([gn,fu,fw,fr].all (fun r=>(fw::[gn,fu,fr]).contains r))&&(ds.all (fun a=>a==gn||ej.contains a))))&&(([gn,fu,fr].all (fun r=>(gn::[fu,fr]).contains r))&&(ds.all (fun a=>a==fu||ef.contains a)))))&&((((([fu,fr].all (fun r=>(fu::[fr]).contains r))&&(ds.all (fun a=>a==fr||eh.contains a)))&&(([fr].all (fun r=>(fr::[]).contains r))&&(X (Y ts) gv ik ea ds)))&&((X (Y 0x1437d38d589685775b) gv gv dx ea)&&(X (Y 0x78080188579209311769971d) po ju dw dr)))&&((X (Y 0x88e810791714696617323) ow jj dw ds)&&(X (Y 0x78c80d88e84f0120931140d589f420) sw uo dw ds)))))&&((((((((X (Y 0x7c04c264334488c58e70f85855a8de5e0761462) ly rk dx dw)&&(X (Y 0xce04f0918547d58170603610e3) aa4 km dw dt))&&((X (Y 0x7c080188565269371781809911d) 23991418902 ju dw dr)&&(X (Y 0x64c68e6cf7103587de) 32715694080 wg dw dw)))&&((X (Y 0x4c264334458e70f55a15f5e0761462) ii la dx dw)&&(X (Y 0x4d110151) li jt a5 a5)))&&((dx.all (fun a=>a==fv||fo.contains a))&&([63,gf,fz,ft,fv].all (fun r=>(fv::[63,gf,fz,ft]).contains r))))&&(((((dx.all (fun a=>a==ft||el.contains a))&&([63,gf,fz,ft].all (fun r=>(ft::[63,gf,fz]).contains r)))&&((dx.all (fun a=>a==63||ex.contains a))&&([63,gf,fz].all (fun r=>(63::[gf,fz]).contains r))))&&((dx.all (fun a=>a==gf||fg.contains a))&&([gf,fz].all (fun r=>(gf::[fz]).contains r))))&&((dx.all (fun a=>a==fz||eu.contains a))&&([fz].all (fun r=>(fz::[]).contains r)))))&&(((((X (Y 0x68c750651392656357) yd xu du dx)&&(X (Y 0x40d44e5935d48998da85b81d) lx kt fc ed))&&((X (Y 0x1c12832c540f59571b) od ja a5 a5)&&(X (Y 0x5c78ca44b50d81039159389681755985c3dd) lx od a5 a5)))&&((X (Y 0x8418c36cd74f5595db) vz xj dw dr)&&(X (Y 0x88e8108d1714696757) rh jj dw ds)))&&((X (Y 0x80d5106917934966178d961c) zm jt dv dx)&&(X (Y 0x54e50f4916d46956178607a3) wk km dv dt))))&&(((((X (Y 0x6d4695757860) pk kz dv dt)&&(X (Y 0x7546956d76e07616a3) pd kz dv dt))&&((ei.all (fun a=>dv.contains a))&&(dv.all (fun a=>a==fr||ei.contains a))))&&((X (Y 0x59271889e) jv jq dv dv)&&(X (Y 0x6953968173dc85d462) je jv ea dv)))&&((X (Y 0x44e5d47606e16a3) lj km dt dt)&&(X (Y wt) jq je eb dt)))))=true:=by decide +kernel
abbrev jY:=H b7
abbrev kB:=F b7
abbrev kL:=G b7
abbrev kM:=E b7
abbrev mF:=G jY
abbrev mI:=G kB
abbrev mS:=F jY
abbrev mT:=E kM
abbrev nB:=F kB
abbrev nC:=E jY
abbrev pH:=F kL
abbrev pI:=H jY
abbrev pL:=H kB
abbrev pS:=H kL
abbrev qE:=G kL
abbrev qM:=E kB
abbrev qN:=F kM
abbrev qT:=E kL
abbrev qU:=G kM
abbrev qV:=H kM
abbrev rY:=E mI
abbrev sA:=E mF
abbrev sB:=F mT
abbrev sF:=H nB
abbrev sJ:=G pH
abbrev sN:=E mS
abbrev sV:=E pL
abbrev sW:=H mF
abbrev sX:=H mS
abbrev tE:=G pS
abbrev tF:=F nC
abbrev tG:=G nC
abbrev tH:=F pI
lemma a6:(((((((((((X (Y 0x59271889e) jv jq eb eb)&&(fm.all (fun a=>dw.contains a)))&&((fm.all (fun a=>eb.contains a))&&(dw.all (fun a=>a==fw||fm.contains a))))&&(([fw,fr,fq].all (fun r=>(fw::[fr,fq]).contains r))&&(dw.all (fun a=>a==fr||ez.contains a))))&&(([fr,fq].all (fun r=>(fr::[fq]).contains r))&&(dw.all (fun a=>a==fq||fc.contains a))))&&((((([fq].all (fun r=>(fq::[]).contains r))&&(X (Y wr) gr gr dx dw))&&((X (Y 0x1801c1243) wo ny es es)&&(X (Y 0x78c80d7ce84f699) nv nv em ej)))&&((X (Y 0x10100370d68e60f893814795) po nj a5 a5)&&(X (Y 0x8080138338c84d09279339511889941b) sw lm a5 a5)))&&((X (Y 0x78018230360488c28e40f71085825a71b7de1e0361662) uf rk dz dr)&&(X (Y 0x6c15423c460748830a69339635c) rx mg ea dr))))&&(((((X (Y 0xc57927d38576dd) kp ju dr dr)&&(X (Y 0x8050138309209331551809935b39e31f3e1) 3993615 wn eb dr))&&((X (Y 0x4826044c864a696) af5 rp dz dr)&&(a5.all (fun a=>a==fu||du.contains a))))&&(([gn,fu,fw,fr].all (fun r=>(fu::[gn,fw,fr]).contains r))&&(a5.all (fun a=>a==gn||dz.contains a))))&&(([gn,fw,fr].all (fun r=>(gn::[fw,fr]).contains r))&&(a5.all (fun a=>a==fw||eb.contains a)))))&&((((([fw,fr].all (fun r=>(fw::[fr]).contains r))&&(a5.all (fun a=>a==fr||ea.contains a)))&&((X (Y 0x2c01c120228344c40f8d27d381489575871b) nm jm a5 a5)&&(X (Y 0x18b04d08e11001161d7a3) wi nm a5 a5)))&&((X (Y 0x300341382404) rm wi a5 a5)&&(X (Y 0xc04d0d17927d38576dd) kp ke a5 a5)))&&((X (Y 0x8080138338c84d0927933958187d985b) ro lm a5 a5)&&(X (Y 0xc57927d38148576dd) L8 jw dr dr))))&&((((((((X (Y 0x800c56926536d78187d985d) uq ju dr dr)&&(a5.all (fun a=>a==63||dr.contains a)))&&(([63,gf,ft,fv].all (fun r=>(63::[gf,ft,fv]).contains r))&&(a5.all (fun a=>a==gf||ds.contains a))))&&(([gf,ft,fv].all (fun r=>(gf::[ft,fv]).contains r))&&(a5.all (fun a=>a==ft||dv.contains a))))&&(([ft,fv].all (fun r=>(ft::[fv]).contains r))&&(a5.all (fun a=>a==fv||dw.contains a))))&&((((([fv].all (fun r=>(fv::[]).contains r))&&(X (Y ad5) pp jc a5 a5))&&((X (Y 0x78c80d84f699) s2 ld dz dz)&&(X (Y 0x80788878b69371461739f420323) ow mt a5 a5)))&&((X (Y 0x6cf6106512551961d77a27e3) wp jo a5 a5)&&(X (Y 0x20080138324c84d1927932551d87d985b) St lm a5 a5)))&&((dz.all (fun a=>a==4032||fb.contains a))&&([4032,gf,ft,fv].all (fun r=>(4032::[gf,ft,fv]).contains r)))))&&(((((dz.all (fun a=>a==gf||ej.contains a))&&(dz.all (fun a=>a==fv||em.contains a)))&&(([ft,fv].all (fun r=>(fv::[ft]).contains r))&&(dz.all (fun a=>a==ft||es.contains a))))&&(([ft].all (fun r=>(ft::[]).contains r))&&(X (Y 0x2c644c7588de) pf gz dx dz)))&&((X (Y 0x34738844b) ua mt a5 a5)&&(X (Y 0x1801c128340f59571b) yg lm a5 a5))))&&(((((X (Y 0x4465c78ca38c50d8103923937963d855985c) kx yg a5 a5)&&(X (Y 0x3504d67e2) zf lx a5 a5))&&((X (Y 0x40d59389f) vr zd dw dw)&&(X (Y 0x28c58e70f8912126958172de761) yw vr dx dw)))&&((X (Y 0x470ca14b3d06dc) pu ng ed ed)&&(X (Y 0x5c15834c574d70f6512d32951d72d911b1dd) re ja ex ed)))&&((X (Y 0x28920b04d10f09159551765f7216a3) mg ma eb dx)&&(ff.all (fun a=>eb.contains a))))))&&((((((((X (Y 0x70168264310d68e70f593595) tm nj a5 a5)&&(X (Y 0x4d110151) s7 rq a5 a5))&&((X (Y 0x74d7106512d32961d715911c05d) ya jt du dx)&&(eo.all (fun a=>dr.contains a))))&&((eo.all (fun a=>du.contains a))&&(X (Y 0x14375b5205e15a2) ww jz dy dy)))&&((en.all (fun a=>dr.contains a))&&(en.all (fun a=>dy.contains a))))&&(((((dr.all (fun a=>a==fq||en.contains a))&&([fu,fw,fq,fs].all (fun r=>(fq::[fu,fw,fs]).contains r)))&&((dr.all (fun a=>a==fu||eo.contains a))&&([fu,fw,fs].all (fun r=>(fu::[fw,fs]).contains r))))&&((X (Y 0x5c12c274444550768a38b65635741d) va jl dx dr)&&(X (Y 0x24a3d05566dc) tf va dx dx)))&&((X (Y 0xc21438548d58178da81b85d) ky ky eu ei)&&(X (Y 0x6424c37c56d485781d) oj ky fh ei))))&&(((((X (Y 0x6404c27c56928176d80d955a85d) jk jw du dr)&&(X (Y 0x1425d47d98da85b760) pm jk du du))&&((fd.all (fun a=>du.contains a))&&(X (Y 0x5405c14c20d21535d48588d97da) 45108166698 mh ev eg)))&&((X (Y 0x5014c254380d7ce84f) lg nj a5 a5)&&(X (Y 0x8cc5cd74f7d2655858) zi tn a5 a5)))&&((X (Y 0x68c50d80f6527d56d87d985b) aa1 tn a5 a5)&&(X (Y 0x68c80d50f6527d37d57588d95db) zl tn a5 a5))))&&(((((dt.all (fun a=>a==fr||ev.contains a))&&([fu,fw,fr,fs].all (fun r=>(fr::[fu,fw,fs]).contains r)))&&((dt.all (fun a=>a==fu||fd.contains a))&&(dt.all (fun a=>a==fw||fh.contains a))))&&((dt.all (fun a=>a==fs||eu.contains a))&&(X (Y 0x1c16427c34c52d37548d521981b25f) ze ix dx dt)))&&((X (Y 0x6d43d77603e1463) ae4 kz ea dt)&&(eh.all (fun a=>ea.contains a))))))&&((((((((X (Y 0x5c15434c574d6cf651) ja ja ei eh)&&(X (Y 0x5016833855cd74f655) kt ja el eh))&&((X (Y 0x50768a38b5cd7506565596dc3dd) kt od a5 a5)&&(X (Y 0x5014c254369939f3603e1) ry jk eb du)))&&((fk.all (fun a=>dv.contains a))&&(fk.all (fun a=>eb.contains a))))&&((dv.all (fun a=>a==fu||ed.contains a))&&([fu,fw,fr,fs].all (fun r=>(fu::[fw,fr,fs]).contains r))))&&(((((dv.all (fun a=>a==fw||fk.contains a))&&([fw,fr,fs].all (fun r=>(fw::[fr,fs]).contains r)))&&((dv.all (fun a=>a==fs||el.contains a))&&([fr,fs].all (fun r=>(fs::[fr]).contains r))))&&((X (Y 0x4c26437c510d58e70f89169581785d) it kf ea dv)&&(X (Y 0x3413824434047d38148d589675b5e1) vt it dx ea)))&&((X (Y 0x853915177d985b81d) me ja a5 a5)&&(X (Y 0x10170d68e6cf59389f) os me a5 a5))))&&(((((X (Y 0x5405015c45850d20936d869975c) rz xz dt dr)&&(X (Y 0x5405c15820d21531148588d989a) ml mh ev eg))&&((ev.all (fun a=>dt.contains a))&&(X (Y 0x8808418c21180d915a59e55f5e0) ml oa et em)))&&((et.all (fun a=>dt.contains a))&&(et.all (fun a=>dy.contains a))))&&((fh.all (fun a=>dt.contains a))&&(fh.all (fun a=>eb.contains a)))))&&((((([fw,fr,fq,fs].all (fun r=>(fw::[fr,fq,fs]).contains r))&&(dt.all (fun a=>a==fq||et.contains a)))&&(([fr,fq,fs].all (fun r=>(fq::[fr,fs]).contains r))&&([fr,fs].all (fun r=>(fr::[fs]).contains r))))&&((X (Y xw) ib io eb dt)&&(X (Y 0x44e5d47d98da85b81d) ib ib dx eb)))&&((X (Y 0x50d5d05513935563d769975c6dd) lj jt ea dx)&&(ei.all (fun a=>ea.contains a))))))=true:=by decide +kernel
abbrev jV:=F a6
abbrev jW:=E a6
abbrev jZ:=G a6
abbrev kC:=H a6
abbrev mC:=G jV
abbrev mE:=H jW
abbrev mJ:=G jW
abbrev mM:=H jZ
abbrev mN:=G kC
abbrev mP:=G jZ
abbrev mU:=F jV
abbrev mV:=H jV
abbrev mW:=E jW
abbrev mY:=F jZ
abbrev mZ:=F kC
abbrev pF:=E jZ
abbrev pQ:=F jW
abbrev pT:=E kC
abbrev qO:=H kC
abbrev qW:=E jV
abbrev rX:=H mE
abbrev rZ:=E mC
abbrev sC:=H mJ
abbrev sE:=G mY
abbrev sG:=G pF
abbrev sH:=G mU
abbrev sI:=H mC
abbrev sK:=G mC
abbrev sL:=F mC
abbrev sM:=E mN
abbrev sO:=E mP
abbrev sP:=F mM
abbrev sQ:=E mM
abbrev sY:=F mN
abbrev sZ:=F mZ
abbrev tI:=H mP
abbrev tJ:=G mV
abbrev tK:=G mZ
abbrev tL:=E mJ
abbrev tM:=F mW
abbrev tN:=G mW
abbrev tS:=F mV
abbrev tT:=H mV
abbrev tU:=F pQ
abbrev tV:=F mE
lemma b8:(((((((((((X (Y wr) jv je ei ei)&&(X (Y 0x8148d589685775b) jv jv el ei))&&((el.all (fun a=>dx.contains a))&&(X (Y 0x40d88e70f5918938146958175998da75b81d) mm kt fg ed)))&&((X (Y 0x44e5d47606e16a3) lj km a5 a5)&&(X (Y 0x54e50f5914178608a3) ue km ds dt)))&&((ds.all (fun a=>a==fq||ee.contains a))&&(ds.all (fun a=>a==fs||fg.contains a))))&&(((((X (Y wr) gr gr dy ds)&&(X (Y 0x8e0500d18147d68574e2563) lg jj eo ee))&&((X (Y 0x80108350484708954a8214e2) lg js dr ea)&&([fu].all (fun r=>(fu::[]).contains r))))&&((X (Y 0xc010108555259351785889981d) nn ju dr dr)&&(X (Y 0xc57d38968576dd) mw li dr dr)))&&((X (Y 0x10170d68e6cf593) pe nj a5 a5)&&(X (Y vo) ji it dt dr))))&&(((((X (Y 0x4428c35c480f510895) ji ji dy dt)&&(X (Y 0x58e891817) jj jj dy ds))&&((X (Y 0x10140d593) ku rr a5 a5)&&(X (Y 0x6c16437048477c988a3cd) mv ug ds ds)))&&((X (Y 0x5c758954a74d70f6d045915f1210e2) nd mv dv ds)&&([ft,fr,fs].all (fun r=>(fr::[ft,fs]).contains r))))&&((a5.all (fun a=>a==fs||dx.contains a))&&([ft,fs].all (fun r=>(fs::[ft]).contains r)))))&&(((((X (Y 0x48230360478558e40f71089159569681771b85d) ud jn a5 a5)&&(X (Y 0x64c68e6cf7104d23587de) wd ud a5 a5))&&((X (Y 0x1cd4ce04f6512d35d415575729959a11b71d) re kt fa ed)&&(X (Y 0x1c12832c540f59571b) od ja ee eh)))&&((X (Y 0x6c17046452532961d70d96dd) rv li dv dr)&&(X (Y 0x18200360429a61b1e0061662) yi jz dv dy)))&&((X (Y 0x6016c46451932561d73193dc35d) 184595136 li dv dr)&&(X (Y 0x6406c17046d80d9) tk oe dv dr))))&&((((((((X (Y ad6) oc kg dv dv)&&(er.all (fun a=>dv.contains a)))&&((X (Y 0x4c064358c10d70f5d815975b55e15f761) xx ny en ef)&&(X (Y 0x54e5d05913d48608e2) jo jj dt ds)))&&((X (Y 0x40f3915955171210e20a3) xd jo dt dt)&&(X (Y 0x34f3914d55171e12a2223) xg jo dt dt)))&&((X (Y 0x5805014c52922131d711809951d) tw ju dt dr)&&(X (Y 0x5405014c52522131d73d839935d) 3728256 ju dt dr)))&&(((((X (Y 0x50158509311739941d) ab7 vc dt dr)&&(X (Y 0x1422c844e5d4) 15445690 vj dt dt))&&((X (Y 0x4d110151) re od a5 a5)&&(X (Y 0x300341404) yh oe ds dr)))&&((X (Y 0x2401c128328c1cd10f6d871b) rv jb a5 a5)&&(X (Y ad6) oc kg ds ds)))&&((X (Y 0x6c13c424574744a70d) oc oc dy ds)&&(dy.all (fun a=>a==fz||et.contains a)))))&&((((([63,4032,gf,fz,ft].all (fun r=>(fz::[63,4032,gf,ft]).contains r))&&(dy.all (fun a=>a==63||en.contains a)))&&(([63,4032,gf,ft].all (fun r=>(63::[4032,gf,ft]).contains r))&&(dy.all (fun a=>a==ft||er.contains a))))&&(([4032,gf,ft].all (fun r=>(ft::[4032,gf]).contains r))&&(dy.all (fun a=>a==gf||ee.contains a))))&&(([4032,gf].all (fun r=>(gf::[4032]).contains r))&&(dy.all (fun a=>a==4032||fa.contains a)))))&&((((([4032].all (fun r=>(4032::[]).contains r))&&(X (Y 0x1cd4ce1cf6512d35d465575725925a1db1dd) th kt fj ed))&&((ex.all (fun a=>dx.contains a))&&(X (Y 0xcc04d1515526d8) ll ke eo ef)))&&((X (Y 0x4d4ce04f6511535d46557570d90da05b05d) ja kt ew ed)&&(X (Y 0xc05526d8) ll ju dr dr)))&&((dr.all (fun a=>a==fr||ew.contains a))&&([fu,fr,fq,fs].all (fun r=>(fr::[fu,fq,fs]).contains r))))))&&(((((((([fu,fq,fs].all (fun r=>(fu::[fq,fs]).contains r))&&([fq,fs].all (fun r=>(fq::[fs]).contains r)))&&((ew.all (fun a=>dr.contains a))&&(X (Y 0x1c12432c5) th ja a5 a5)))&&((X (Y 0xc04d151) ju ke a5 a5)&&(X (Y 0x1801c12832c540f59571b) wx nh a5 a5)))&&((X (Y 0x2460cc04d1101515526d8) rc wx a5 a5)&&(X (Y 0x2460cc04d1105526d8) af0 yg a5 a5)))&&(((((ea.all (fun a=>a==63||ew.contains a))&&([63,4032,gf,fz,ft,fq].all (fun r=>(63::[4032,gf,fz,ft,fq]).contains r)))&&((ea.all (fun a=>a==4032||fj.contains a))&&([4032,gf,fz,ft,fq].all (fun r=>(4032::[gf,fz,ft,fq]).contains r))))&&((ea.all (fun a=>a==gf||eh.contains a))&&([gf,fz,ft,fq].all (fun r=>(gf::[fz,ft,fq]).contains r))))&&((ea.all (fun a=>a==ft||ei.contains a))&&([fz,ft,fq].all (fun r=>(ft::[fz,fq]).contains r)))))&&(((((ea.all (fun a=>a==fz||ev.contains a))&&([fz,fq].all (fun r=>(fz::[fq]).contains r)))&&((X (Y ag0) oy jb fe ed)&&(X (Y 0x1c120228340f595) xg nj a5 a5)))&&((X (Y 0x4c01c17c359229389551821981b89e25f) 32220120960 wn du dr)&&(fd.all (fun a=>dt.contains a))))&&((X (Y 0x20e1d02518147d68574e2563) ur jj ek ee)&&(X (Y ag0) oy jb du du))))&&(((((du.all (fun a=>a==4032||ek.contains a))&&([4032,gf,fz,fv].all (fun r=>(4032::[gf,fz,fv]).contains r)))&&((du.all (fun a=>a==fz||fd.contains a))&&([gf,fz,fv].all (fun r=>(fz::[gf,fv]).contains r))))&&((du.all (fun a=>a==gf||ef.contains a))&&([gf,fv].all (fun r=>(gf::[fv]).contains r))))&&((du.all (fun a=>a==fv||fe.contains a))&&(X (Y 0x5c74c858954a74d64e70f6d02d35d415f0601210e2) rc iz dx du)))))&&((((((((X (Y 0x74d6d06511530d60573dc) pu jt du dx)&&(X (Y 0x4c0341645313617459) ke ju du dr))&&((X (Y 0x4c0645617) ju ju du dr)&&(X (Y 0x1801c128324518c1cd10f2917927d389585771b71d) ou nh du du)))&&((X (Y 0xc01432462c96d875b55e4df5e15a2) rc ou du du)&&(X (Y 0x2406c13c460730a70d) kg kg du dv)))&&((X (Y ad6) oc kg du du)&&(X (Y 0x5c758a4cb74d710651) jt ng er ee)))&&(((((X (Y 0x714655757120061163) wy kz dv dt)&&([fu,fr,fq,fs].all (fun r=>(fu::[fr,fq,fs]).contains r)))&&(([fr,fq,fs].all (fun r=>(fr::[fq,fs]).contains r))&&(dv.all (fun a=>a==fq||er.contains a))))&&((X (Y 0x2c01c124344c758) xe jb a5 a5)&&([63,gf,fz,ft,fu,fr,fq,fs].all (fun r=>(63::[gf,fz,ft,fu,fr,fq,fs]).contains r))))&&(([gf,fz,ft,fu,fr,fq,fs].all (fun r=>(gf::[fz,ft,fu,fr,fq,fs]).contains r))&&(a5.all (fun a=>a==fz||dt.contains a)))))&&((((([fz,ft,fu,fr,fq,fs].all (fun r=>(fz::[ft,fu,fr,fq,fs]).contains r))&&([ft,fu,fr,fq,fs].all (fun r=>(ft::[fu,fr,fq,fs]).contains r)))&&(([fr,fq,fs].all (fun r=>(fs::[fr,fq]).contains r))&&(a5.all (fun a=>a==fq||dy.contains a))))&&((X (Y 0x8017c28838442131d429525669971b) jy it dy ea)&&(X (Y 0x39a3db41c) lq jz dy dy)))&&((X (Y 0x24b04d1100d17d38968576dd) ov od a5 a5)&&([gf].all (fun r=>(gf::[]).contains r)))))&&(((((X (Y 0x70168264340d40f8938147d5) uj nj a5 a5)&&(X (Y 0x3413824047d3814896) nr mg ds dr))&&((ee.all (fun a=>dy.contains a))&&(ee.all (fun a=>ds.contains a))))&&((X (Y nz) la ii ea dv)&&(X (Y 0x24b04d08e1100d17d38148968576dd) jy va ea dx)))&&((X (Y 0x28920b40f3917d389581765f7216a3) nr ma eb dx)&&(X (Y 0x28c70d88e10f2126938140951d87da05b) wj rx eb dt)))))=true:=by decide +kernel
abbrev jX:=E b8
abbrev kF:=G b8
abbrev kG:=H b8
abbrev kI:=F b8
abbrev mD:=E jX
abbrev mK:=F jX
abbrev mQ:=G kF
abbrev pJ:=G kG
abbrev pK:=E kG
abbrev pM:=H jX
abbrev pN:=H kI
abbrev pR:=H kF
abbrev pV:=G kI
abbrev qC:=E kI
abbrev qP:=F kF
abbrev qQ:=F kI
abbrev qR:=H kG
abbrev qX:=E kF
abbrev qY:=G jX
abbrev qZ:=F kG
abbrev rW:=F mD
abbrev sD:=F mQ
abbrev sR:=F mK
abbrev sS:=E mK
abbrev tA:=E pR
abbrev tB:=G pJ
abbrev tC:=F pM
abbrev tO:=G pV
lemma c8:(((((((((((X (Y 0x1018825835938541598da5db89f) mj jk dy dr)&&(X (Y 0x2422031c42856d46956567178607e27e3) mu mj du dy))&&((X (Y nz) la ii du dr)&&(X (Y 0x8412426c480768a899) jy jy dv dy)))&&((X (Y nz) la ii a5 a5)&&(X (Y 0x1c16427c329371489521981b25f) mu jk ec du)))&&((X (Y 0xc524b7d38148968576dd) jy jl dr dr)&&(X (Y 0x2022831c424520e1cf0502918148957d685721a05b35c1dd) zv jn a5 a5)))&&(((((X (Y 0x24828b6536d47178608a3) nq mt a5 a5)&&(X (Y 0x1c12422831cd28e10f7d3854895) js nj a5 a5))&&((X (Y 0x24824b7d385481765f6e06a3) aa2 mt a5 a5)&&([63,4032,gf,ft,fv,fu,fw,fr,fq].all (fun r=>(fv::[63,4032,gf,ft,fu,fw,fr,fq]).contains r))))&&(([63,4032,gf,ft,fu,fw,fr,fq].all (fun r=>(63::[4032,gf,ft,fu,fw,fr,fq]).contains r))&&(a5.all (fun a=>a==4032||ec.contains a))))&&(([4032,gf,ft,fu,fw,fr,fq].all (fun r=>(4032::[gf,ft,fu,fw,fr,fq]).contains r))&&([gf,ft,fu,fw,fr,fq].all (fun r=>(gf::[ft,fu,fw,fr,fq]).contains r)))))&&((((([ft,fu,fw,fr,fq].all (fun r=>(ft::[fu,fw,fr,fq]).contains r))&&([fu,fw,fr,fq].all (fun r=>(fu::[fw,fr,fq]).contains r)))&&((X (Y 0x3c738a44b84d8108d155951c5dd) km ng ev ed)&&(X (Y 0x2422831c420528e1cf0502518548957d68176e07216626a3) jy ji fc ev)))&&((X (Y 0x88c10d58e70f8580d955a8de15f5e0761) sj nv er eh)&&(X (Y 0x68e6cf710) ot lc dv ds)))&&((er.all (fun a=>dy.contains a))&&(X (Y 0x1432c975b4df5205e15a2) jl jy et fc))))&&(((((X (Y 0x7927d3814) oa mh eg eg)&&(eg.all (fun a=>dr.contains a)))&&((X (Y af9) oq lf fa eg)&&(X (Y 0x7478c844a70d88e7da) 58888249344 nr dy ds)))&&((X (Y 0x8e1100d1814896857563) nn jj en ee)&&(ew.all (fun a=>ea.contains a))))&&((X (Y 0x20b04d1100917d3896817) pn rq a5 a5)&&(X (Y 0x1c12022831cd20e10f595) tw nj a5 a5))))&&(((((((([fu,fr,fq].all (fun r=>(fu::[fr,fq]).contains r))&&(X (Y 0x3413824434042c97d38148d58965e1) tv jr ds dr))&&((X (Y 0x341382404) ve mg ds dr)&&(X (Y 0x24b04d08e1100d17d38148968576dd563) ia oh en ee)))&&((X (Y 0x8017c28448855074c854a58b7d38140d68576996dc6dd) it jl dw dr)&&(X (Y 0x5016838046557d685c) it it dy dw)))&&((X (Y 0x2401c12055525178587d981d) ur ju ec dr)&&(X (Y 0x4c27c31c45888891535d48d52d615f5e05e12e2) vu jr dy ec)))&&(((((X (Y 0x7478c814a70d88e1107da05c0a2) rg nr dy ds)&&(X (Y wt) jq je dz ds))&&((X (Y 0x59271889e) jv jq dy dz)&&(X (Y 0x853915177d985b81d) me ja eh eh)))&&((X (Y 0x3413823c43473880ca5566dc) ry mg ds dr)&&([fu,fw,fr].all (fun r=>(fr::[fu,fw]).contains r))))&&(([fu,fw].all (fun r=>(fu::[fw]).contains r))&&([fw].all (fun r=>(fw::[]).contains r)))))&&(((((X (Y 0x4c264310d58e70f69515f5e0761) vl kc dy ds)&&(X (Y 0x1437d38148d589675b5e1) sk it dy dy))&&((X (Y 0x49e4df520) mh oa ey em)&&(X (Y 0x4805014c254378c80d7ce84f699) lf jm a5 a5)))&&((X (Y 0x7808017c28c348c50d4ce5cf7927d381415569975b) zk jm a5 a5)&&(dz.all (fun a=>a==63||eg.contains a))))&&(([63,fz,ft,fv].all (fun r=>(63::[fz,ft,fv]).contains r))&&(dz.all (fun a=>a==fz||ey.contains a)))))&&((((([fz,ft,fv].all (fun r=>(fz::[ft,fv]).contains r))&&(X (Y 0x2801c12022432c559271889e) 67628437376 jp dy dz))&&((X (Y 0x1460470880c944c7588de) ty pp a5 a5)&&(X (Y 0x4c26437c510d58e70f89155a85d5e0) gv ty a5 a5)))&&(([63,4032,fz,ft,fv].all (fun r=>(63::[4032,fz,ft,fv]).contains r))&&([4032,fz,ft,fv].all (fun r=>(4032::[fz,ft,fv]).contains r))))&&((dy.all (fun a=>a==fv||fc.contains a))&&([gf,fs].all (fun r=>(gf::[fs]).contains r))))))&&((((((((X (Y 0x64c60d68e4d2) ni ni ed ej)&&(X (Y 0xcc04d08e10f1515525956d871b) vl ae1 ed ed))&&((X (Y 0x5016838046557d685c) it it dv ea)&&(X (Y 0x6838040546557d685c) we os a5 a5)))&&((X (Y 0x80d08e5106918931147178d915a060) sk vt dv dx)&&(X (Y 0x5016835cd14e74f65559f120721) xy me a5 a5)))&&((X (Y 0xc26536d4695757860) ix ix dv dt)&&(X (Y 0x8cc5cd14e74f8585590da89e59f120721) sj nv el eh)))&&(((((X (Y vn) gv ik du dt)&&(X (Y 0x8478c988a6cd74f71055f5e15a2) 61083746304 rl dv ds))&&((X (Y 0x3413824437d38148d575b5e1) md jk ds dr)&&(X (Y 0x80d08e6918931147178d915a060) rg md eb ds)))&&(([fu,fw,fr,fq,fs].all (fun r=>(fw::[fu,fr,fq,fs]).contains r))&&([fu,fr,fq,fs].all (fun r=>(fq::[fu,fr,fs]).contains r))))&&(([fu,fr,fs].all (fun r=>(fu::[fr,fs]).contains r))&&(X (Y xw) lp iq ea dv))))&&(((((X (Y 0x1c14c26433447c52136953968172593dc85d2df462) sq iq ea dv)&&(X (Y 0x5cd54e4d13d41590da05d8df860) ms md dt ds))&&((X (Y 0x10140d59389f) ph ms dt dt)&&(X (Y 0x50d5d059139369975c) nf jt dt ds)))&&((X (Y 0x40f5951210e2163) ku jo dt dt)&&(X (Y 0x4c26433447c558e70f89169581785d) 67628687360 og eb dt)))&&((X (Y 0xc48e60f79109269581715e761) 40358903845 kx eb dt)&&(X (Y 0x8c50d68e80f0120136147950de0df6e0) 14180155405 uo eb ds))))&&(((((X (Y 0x2802022432c559271889e) 65446874880 zh eb eb)&&(X (Y vo) ji it eb dy))&&((X (Y 0x2c824a44e3d05d45567d98da85c81d) ol va eb dx)&&(X (Y 0x7c01c16424c389229371459581821971b8de2df7605e1) yv lf fe eg)))&&((X (Y 0x4c01c16427c359229371489571821981b89e25f) oq lf fd eg)&&(X (Y 0x3504d67e2) mb jo a5 a5)))&&((X (Y 0x3414423c43852c824a5d45567d98da85c81d) ol jl ds dr)&&(X (Y 0x3413823c444524a5566dc) tf jl ds dr)))))&&((((((((X (Y 0x2cc5d0292) 12782592 xu ds dx)&&(X (Y 0x1c12c224344e5d47d98da85b760) 45812984448 kc ds ds))&&((X (Y 0x1c1202243) 15270994816 kc ds ds)&&(X (Y 0x18b31161d7a3) rm nm ee ee)))&&((X (Y 0x4d0ce1516536d475755a860) pm md dr ds)&&(X (Y 0x1c17c334464519379531661725985b3dc85d21f8213a26a3) pp gv du dr)))&&(([gn,fu,fw,fr,fq].all (fun r=>(fu::[gn,fw,fr,fq]).contains r))&&([gn,fw,fr,fq].all (fun r=>(gn::[fw,fr,fq]).contains r))))&&(((((X (Y 0x2c644c7588de) pf gz ds ds)&&(X (Y 0x74d6cf7106512d32552961d78df) rf ly ek eu))&&((X (Y 0x7c21c48c82ca854256) vy rp du dr)&&(X (Y 0x1c12c22036537546957d98da81b5e0761) rj jk du du)))&&((X (Y 0x1c14c26432136952592df5e0761) tg jk du dr)&&(X (Y 0x74d7106512d32961d7) ng jt du dx)))&&((X (Y 0x5c75494cb74d6cf6518df) 45812812416 ma du dx)&&(X (Y 0x2422031c42c56d46956567578607e2) sr mj du dy))))&&(((((X (Y 0x8078c97cb50d5cf4d139339551769f761663) md ma du dx)&&([4032,gf,fz,ft,fv].all (fun r=>(4032::[gf,fz,ft,fv]).contains r)))&&(([gf,fz,ft,fv].all (fun r=>(gf::[fz,ft,fv]).contains r))&&(du.all (fun a=>a==ft||ed.contains a))))&&((X (Y 0x24c1cd2d15526d8) 715655808 ke ek ef)&&(X (Y 0x28c1cd2d1592718) 851971200 ke ek ef)))&&((X (Y 0x24e1d02916d46567178607e27e3) nq jj ek ee)&&(X (Y 0x2406c15421d84da) af3 vf ec dz))))&&(((((ek.all (fun a=>du.contains a))&&(X (Y 0x6c16437448477c98ca2e2) ss js du ea))&&((ek.all (fun a=>ec.contains a))&&(X (Y 0x38c692653757518) 647651328 ke ef ef)))&&((X (Y 0x4c234448830a396) 1863680 rp du dr)&&(X (Y 0x1801c128340f71b) 318846144 jb du du)))&&((X (Y 0x2460cc04d08e1101515526d8) 1056444350 ae0 eo ef)&&(X (Y 0x24b04d08e1100d16dd4df5205a2563) xh nm a5 a5)))))=true:=by decide +kernel
abbrev kJ:=F c8
abbrev kN:=G c8
abbrev kO:=E c8
abbrev kR:=H c8
abbrev mX:=E kJ
abbrev pW:=F kN
abbrev pX:=H kJ
abbrev pY:=H kO
abbrev pZ:=E kO
abbrev qH:=H kN
abbrev qI:=E kN
abbrev rA:=G kN
abbrev rB:=G kJ
abbrev rC:=F kJ
abbrev rD:=G kR
abbrev rE:=F kR
abbrev rF:=H kR
abbrev rG:=E kR
abbrev rH:=G kO
abbrev rI:=F kO
abbrev sT:=G mX
abbrev tP:=H pW
abbrev tQ:=H mX
abbrev tR:=G pZ
abbrev tW:=F pY
lemma c9:(((((((((((X (Y 0x2022431c42c54d67e2) oo mj du dy)&&(du.all (fun a=>a==63||eo.contains a)))&&((X (Y nz) 67612434494 iw dw dx)&&(fp.all (fun a=>dx.contains a))))&&((fj.all (fun a=>ea.contains a))&&(X (Y 0x28c1cd20e2518927d38148577186dd59e563) oq zj fl ep)))&&((X (Y 0x5c78c950d80f2117d5) oo ma ec dx)&&(X (Y 0x2801c12432c559271889e) 63265312384 vx ec dr)))&&(((((X (Y 0x2421c45484ca8547d6) 10740040320 rp ec dr)&&(X (Y 0x1c16427c32d37548d521981b25f) sr jk ec du))&&((X (Y 0x1c12022c37d38148d575b5e1) rj jk ec dr)&&(X (Y 0x2001c12422c56926536d47576d855a) tg jw ec dr)))&&((ec.all (fun a=>a==fu||ek.contains a))&&([fu,fw,fr,fq,fs].all (fun r=>(fu::[fw,fr,fq,fs]).contains r))))&&((ec.all (fun a=>a==fw||fl.contains a))&&(ec.all (fun a=>a==fr||fj.contains a)))))&&(((((ec.all (fun a=>a==fq||fa.contains a))&&(ec.all (fun a=>a==fs||fp.contains a)))&&((X (Y 0x5825435044c588e84f8107d10577206e16a2663) it ji ff et)&&(X (Y 0xc01011425525935d48588998da81d) mj jw dr dr)))&&((X (Y 0xc01425525d48587d98da81d) zg jw dr dr)&&([fu,fw,fr,fq,fs].all (fun r=>(fs::[fu,fw,fr,fq]).contains r))))&&(([fu,fw,fr,fq].all (fun r=>(fr::[fu,fw,fq]).contains r))&&([fu,fw,fq].all (fun r=>(fw::[fu,fq]).contains r)))))&&((((([fu,fq].all (fun r=>(fq::[fu]).contains r))&&(X (Y 0x50168365559f120721) ae7 jk dt du))&&((X (Y 0x50158254380d88e84f593114) nn nj a5 a5)&&(X (Y af9) oq lf a5 a5)))&&(([63,4032,fz,fv,fu,fw,fr,fq].all (fun r=>(63::[4032,fz,fv,fu,fw,fr,fq]).contains r))&&([4032,fz,fv,fu,fw,fr,fq].all (fun r=>(4032::[fz,fv,fu,fw,fr,fq]).contains r))))&&(([fz,fv,fu,fw,fr,fq].all (fun r=>(fz::[fv,fu,fw,fr,fq]).contains r))&&([fv,fu,fw,fr,fq].all (fun r=>(fv::[fu,fw,fr,fq]).contains r)))))&&((((((((fa.all (fun a=>dy.contains a))&&(fa.all (fun a=>ec.contains a)))&&((X (Y 0x14244e5d47d98da85b81d) mr kf dw dv)&&(X (Y 0x5c14428c32c550d80f2117d51d7263) ol mr ea dw)))&&((X (Y 0x5c14428c350d80f7d5) mr mr ea dw)&&(X (Y 0x4015822833c75484ce) vj vj eb dt)))&&((X (Y 0x5805015434c588c80d84f7d12922132551d741839985b81d) iz nh eb du)&&(X (Y 0x4428c35c480f5103547d54d60577e2) mr ji du dt)))&&(((((X (Y 0x1c12c224344e5d4) 11184768 nj a5 a5)&&(X (Y 0x2022431c43507e2) oy lq a5 a5))&&((X (Y 0x1c1202243) aa3 me a5 a5)&&([63,4032,gf,fz,fv,fu,fw,fr,fq,fs].all (fun r=>(fv::[63,4032,gf,fz,fu,fw,fr,fq,fs]).contains r))))&&(([63,4032,gf,fz,fu,fw,fr,fq,fs].all (fun r=>(63::[4032,gf,fz,fu,fw,fr,fq,fs]).contains r))&&([4032,gf,fz,fu,fw,fr,fq,fs].all (fun r=>(4032::[gf,fz,fu,fw,fr,fq,fs]).contains r))))&&(([gf,fz,fu,fw,fr,fq,fs].all (fun r=>(gf::[fz,fu,fw,fr,fq,fs]).contains r))&&([fz,fu,fw,fr,fq,fs].all (fun r=>(fz::[fu,fw,fr,fq,fs]).contains r)))))&&(((((X (Y 0x58e70f891695817761) mm lx a5 a5)&&(X (Y 0x4d08e110151) 58888031670 nm a5 a5))&&((X (Y 0x3413824434042c97d38148d589675b5e1) oh ia a5 a5)&&(X (Y 0x4d08e110151) 58902187446 oh a5 a5)))&&((X (Y 0x3504d67e2) mb jo dt dt)&&(X (Y af8) pv jo dt dt)))&&(([gf,fz,ft,fu,fw,fr,fs].all (fun r=>(fz::[gf,ft,fu,fw,fr,fs]).contains r))&&([gf,ft,fu,fw,fr,fs].all (fun r=>(gf::[ft,fu,fw,fr,fs]).contains r)))))&&((((([ft,fu,fw,fr,fs].all (fun r=>(ft::[fu,fw,fr,fs]).contains r))&&([63].all (fun r=>(63::[]).contains r)))&&((X (Y 0x10d58e70f8910936958170d985d15f) io ib a5 a5)&&(X (Y 0x1c12022432c5) sq lp a5 a5)))&&(([63,4032,gf,fz,ft,fv,fu,fw,fr,fq,fs].all (fun r=>(fz::[63,4032,gf,ft,fv,fu,fw,fr,fq,fs]).contains r))&&([63,4032,gf,ft,fv,fu,fw,fr,fq,fs].all (fun r=>(63::[4032,gf,ft,fv,fu,fw,fr,fq,fs]).contains r))))&&(([4032,gf,ft,fv,fu,fw,fr,fq,fs].all (fun r=>(gf::[4032,ft,fv,fu,fw,fr,fq,fs]).contains r))&&([4032,ft,fv,fu,fw,fr,fq,fs].all (fun r=>(4032::[ft,fv,fu,fw,fr,fq,fs]).contains r))))))&&(((((((([ft,fv,fu,fw,fr,fq,fs].all (fun r=>(ft::[fv,fu,fw,fr,fq,fs]).contains r))&&([fv,fu,fw,fr,fq,fs].all (fun r=>(fv::[fu,fw,fr,fq,fs]).contains r)))&&((h7 gh 13 14 fo)&&(h7 gh 13 14 el)))&&((h7 gh 13 14 eu)&&(h7 gh 13 14 fg)))&&((h7 gh 13 14 fp)&&(h7 gh 13 14 ex)))&&(((((em.all (fun a=>dw.contains a))&&(em.all (fun a=>dz.contains a)))&&((dw.all (fun a=>a==gn||em.contains a))&&([gn].all (fun r=>(gn::[]).contains r))))&&((X (Y 0x48c50d5cf69975b) 630456320 ld dz dz)&&(ey.all (fun a=>dt.contains a))))&&((ey.all (fun a=>dz.contains a))&&(dt.all (fun a=>a==gn||ey.contains a)))))&&(((((X (Y 0x40d59389f) 31146233856 uo ds ds)&&(X (Y 0x48050154358578c80d84f89109311769971d) wf nh a5 a5))&&((X (Y 0x3003824434047928148d589675b5e1) vv wf a5 a5)&&(X (Y wt) kk kk dz ds)))&&((X (Y 0x8078888cb69371475739f420463) rh mt a5 a5)&&([gf,fz,ft,fv,gn,fw,fr,fq,fs].all (fun r=>(fw::[gf,fz,ft,fv,gn,fr,fq,fs]).contains r))))&&(([gf,fz,ft,fv,gn,fr,fq,fs].all (fun r=>(gn::[gf,fz,ft,fv,fr,fq,fs]).contains r))&&([gf,fz,ft,fv,fr,fq,fs].all (fun r=>(fr::[gf,fz,ft,fv,fq,fs]).contains r)))))&&((((([gf,fz,ft,fv,fq,fs].all (fun r=>(fq::[gf,fz,ft,fv,fs]).contains r))&&([gf,fz,ft,fv,fs].all (fun r=>(fs::[gf,fz,ft,fv]).contains r)))&&((X (Y 0x7808017c28857927d381411769971d) L0 jw dw dr)&&(X (Y 0x7cc1d0651792196617) ad0 xu dv dx)))&&((X (Y 0x1070c900a70d6cf61089f7a2) zy rl dv ds)&&(X (Y 0x4805014c258511769971d) yf jw dt dr)))&&((X (Y 0x1801c12022457927d38148576dd) 16357786560 jw ec dr)&&(X (Y 0x300518918b7d379589685761b61d) ou rc a5 a5)))))&&((((((((X (Y 0x10100370d68e60f593495) 357826581 nj a5 a5)&&(X (Y 0x49e4df5205a2) af1 wi a5 a5))&&((X (Y ad5) um lf a5 a5)&&(X (Y 0x3003413824434042c97927d38148d589675b5e1) tu iy a5 a5)))&&((h7 gh 13 14 fc)&&(h7 gh 13 14 er)))&&((h7 gh 13 14 et)&&(h7 gh 13 14 ee)))&&(((((h7 gh 13 14 fa)&&(h7 gh 13 14 en))&&((h7 gj 12 14 dy)&&(h7 gh 13 14 ez)))&&((h7 gh 13 14 ei)&&(h7 ji 10 14 ev)))&&((h7 gh 13 14 eh)&&(h7 gh 13 14 fj))))&&(((((h7 gh 13 14 ew)&&(h7 lp 11 14 ea))&&((h7 gh 13 14 fm)&&(h7 gh 13 14 fk)))&&((h7 gh 13 14 fh)&&(h7 gh 13 14 ep)))&&((h7 gh 13 14 fl)&&(h7 gh 13 14 ff))))&&(((((h7 gh 13 14 fe)&&(h7 gh 13 14 ed))&&((h7 gh 13 14 fd)&&(h7 gh 13 14 ef)))&&((h7 gh 13 14 ek)&&(h7 gh 13 14 eo)))&&((X (Y 0x78c80d7ce84f0120930540d5699) jc ik em ej)&&(h7 jc 10 14 em)))))=true:=by decide +kernel
abbrev kK:=H c9
abbrev kP:=G c9
abbrev kQ:=F c9
abbrev kS:=E c9
abbrev mL:=F kK
abbrev qJ:=F kP
abbrev qK:=G kQ
abbrev rJ:=G kP
abbrev rK:=H kP
abbrev rL:=E kP
abbrev rM:=F kQ
abbrev rN:=H kQ
abbrev rO:=E kQ
abbrev rP:=G kK
abbrev rQ:=H kK
abbrev rR:=E kK
abbrev rS:=G kS
abbrev rT:=F kS
abbrev rU:=H kS
abbrev rV:=E kS
abbrev sU:=G mL
abbrev tD:=H mL
lemma g8:((((((((X (Y 0xc04d10f71b) oe ld dz dz)&&(X (Y 0xcc84d0127930d511889941b) zz tn a5 a5))&&((h7 iv 11 14 es)&&((X (Y 0x4805014c254369931e39f3603e1) jm lf ey eg)&&(h7 jm 10 14 ey))))&&((h7 ik 10 14 ej)&&((X (Y ad5) um lf fb eg)&&(h7 um 10 14 fb))))&&((h7 lf 10 14 eg)&&((X (Y 0x1801c1202) 119275968 mh fb eg)&&(X (Y 0x70f6106915954965176213223a3) af2 jo a5 a5))))&&(((((X (Y 0x1801c120228340f59571b) 392000960 jm a5 a5)&&(([63,4032,gf,fz,ft].all (fun r=>(63::[4032,gf,fz,ft]).contains r))&&([4032,gf,fz,ft].all (fun r=>(4032::[gf,fz,ft]).contains r))))&&(([gf,fz,ft].all (fun r=>(gf::[fz,ft]).contains r))&&(([fz,ft].all (fun r=>(fz::[ft]).contains r))&&(X (Y 0x84d24e6cf0d17d31d465505789929a71b11d) ov kt fc ed))))&&((fe.all (fun a=>du.contains a))&&((X (Y 0x8808417c52922531d71180d985d) js ju dw dr)&&(X (Y 0x7ce8508910540d61171e02622a3) js jj ez ee))))&&((X (Y 0x78030360488c40f71085871b7de361662) 29444124672 uh a5 a5)&&(([gn,fu,fr,fq].all (fun r=>(fr::[gn,fu,fq]).contains r))&&([gn,fu,fq].all (fun r=>(gn::[fu,fq]).contains r))))))&&(((((dw.all (fun a=>a==fu||fe.contains a))&&([fu,fq].all (fun r=>(fu::[fq]).contains r)))&&((X (Y wu) tz pl dt dt)&&((X (Y 0x1801c12832c518c1cd10f2d159571b) 869010675 nh a5 a5)&&(X (Y 0x300341404445) 869216256 xz ds dr))))&&((X (Y 0x14244e5d47d98da85b) ms ry ds ds)&&((X (Y wu) tz pl ds ds)&&(X (Y 0x7808418838c53cd40f55359589f121) 61218459705 pl ds ds))))&&((X (Y wu) 46903769792 vw ec dr)&&((fb.all (fun a=>ec.contains a))&&(X (Y 0x18078230328c88e40f1d87da35b25e860421) wh wl dz dr)))))&&(((((X (Y 0x1801c128340f7927d389571b) 20719940800 lm a5 a5)&&((X (Y 0x1801c1243) 187478720 lm a5 a5)&&(X (Y 0x7808418833cd40f553595) 26850201600 2928651 a5 a5)))&&(([63,4032,gf,fz,ft,fv].all (fun r=>(63::[4032,gf,fz,ft,fv]).contains r))&&((X (Y wu) 732871360 nh a5 a5)&&(X (Y 0x6836046450950160578217a27e3) oa ml dz dy))))&&((X (Y 0x18c1cd2d1) 596379840 ke a5 a5)&&((h7 iq 11 14 dv)&&(h7 gl 12 14 ds))))&&((h7 gl 12 14 ec)&&((h7 gj 12 14 dr)&&(h7 gh 13 14 (B 4095))))))=true:=by decide +kernel
abbrev lL:=F g8
abbrev lM:=E g8
abbrev lN:=G g8
abbrev lO:=H g8
lemma j8:((((((((d5 vc 545259522 34078752 511 0 0 4 bY)&&(d5 li 813694994 38273056 jg 32 33 6 bZ))&&((d5 ke ae6 34476032 jg 0 0 7 cA)&&(d5 xj 134258690 33554440 255 0 0 4 cB)))&&((d5 lk 679518208 36306944 jg 0 0 5 Zy)&&(d5 ly 9537953792 53727592448 gp gu 0x249628a3 10 Zz)))&&((d5 rn 4295032832 17179886848 255 0 0 4 aC)&&(d5 ju 562036738 34340897 jg 0 0 6 aD)))&&(((((d5 kz 12894339072 34361835520 255 0 0 4 aE)&&(d5 mt 4304404608 36507748608 jg 0 0 5 aG))&&((d5 rf 9529565312 53720780288 gp ie 0x9258e58a2 10 aH)&&(d5 vf 16777218 100663301 255 0 0 4 aJ)))&&((d5 mh 17825794 101449733 uz 32 34 7 aK)&&(d5 lc 12885000192 17179885568 255 0 0 4 aO)))&&((d5 oe 285212690 33554433 255 0 0 4 aP)&&(d5 rp 1048592 4195588 255 0 0 4 aQ))))&&(((((d5 ny ac3 ad1 jd ig 0x8e38e1 8 aR)&&(d5 mv 8992694400 19360908800 ij 2080 2275 8 aS))&&((d5 yl 13824524304 51606863916 gp ip 0x8618e5965963 10 aT)&&(d5 ke ae6 34476032 jg 0 0 5 aV)))&&((d5 ld af4 33558528 255 0 0 4 aW)&&(d5 kx ab3 35435991040 ij 32 32 7 aX)))&&((d5 rr 8429570 2752552 jg 0 0 5 bA)&&(d5 jj 4304470016 51543949312 jg 32 33 6 bC))))&&(((((d5 nv ab0 ac9 jd 2080 2275 8 bH)&&(d5 ny ac3 ad1 jd im 0x228e3 8 Jr))&&((d5 jo 8598421504 51546030080 jg 0 0 5 Ju)&&(d5 wg 13304430592 18320740352 ij 2080 2208 7 Jx)))&&((d5 rk aa9 L4 gp ie 0x9248618a2 9 Jy)&&(d5 la 13287661586 19428032524 ga ie 0x8628a48a2 9 Jz)))&&((d5 jt 813768704 38404096 jg 0 0 5 Ka)&&(d5 xu 8454144 4591616 255 0 0 4 Kc))))=true:=by decide +kernel
abbrev lP:=G j8
abbrev lQ:=F j8
abbrev lR:=H j8
abbrev lS:=E j8
lemma j9:((((((((d5 kt 680566784 103432192 jd im 0x238e2 8 Kd)&&(d5 lz pb zu uz 2080 2210 7 Kf))&&((d5 jq uu zq ij gu 0x208e3861 8 Kg)&&(d5 jq uu zq ij ig 0x8e3861 8 Kh)))&&((d5 nv ab0 ac9 jd 32 32 8 Kn)&&(d5 nj 1089538 2637836 jg 0 0 5 Kr)))&&((d5 wl 13035929600 1140871181 ij 0 0 6 Ks)&&(d5 tn af4 36442112 jg 0 0 4 Kt)))&&(((((d5 lm tp 36442121 ij 2080 2144 6 Ku)&&(d5 jz 13287555088 17246978060 jg 0 0 5 Kv))&&((d5 rk aa9 L4 gp ig 0x8a1862 8 Kw)&&(d5 mg 269484178 105383172 ij 2080 2210 7 Kx)))&&((d5 wn 8740929538 3257663497 vm 32 32 7 Kz)&&(d5 lm tp 36442121 ij 32 32 7 Lc)))&&((d5 zd 12894380032 37583998976 px 2080 2081 8 Ll)&&(d5 rq 8462464 4852736 jg 0 0 5 Lp))))&&(((((d5 ky pb zt jd 32 32 8 Lt)&&(d5 lz pb zu uz 0 0 5 Ly))&&((d5 oj pb 36610506752 jd ig 0x821861 6 Lz)&&(d5 xz 830472210 38535201 jd 2080 2080 7 Mh)))&&((d5 vq 13833863168 53794570240 kq 32 32 10 Mo)&&(d5 mm 5109776384 51611058176 jd 32 32 8 Mu)))&&((d5 km ab3 34361982976 jg 0 0 5 Mw)&&(d5 nf 814809088 71450624 jg 0 0 5 My))))&&(((((d5 jk ab1 ad2 ij im 0x20863 8 Na)&&(d5 jk ab1 ad2 ij im ab8 8 Nb))&&((d5 it 13288603666 19434831884 ga gu 0x238e28a0 9 Nc)&&(d5 rl 8590041216 19327354368 jg 0 0 5 Nd)))&&((d5 ug ac6 19327354376 ij 32 33 7 Nf)&&(d5 nd 948011024 6422568 ij 32 32 6 Nh)))&&((d5 ae9 419536914 xt vm 2080 2146 7 Nn)&&(d5 vj 1155218 6833932 ga ie 0x8e48a28a2 9 Nr))))=true:=by decide +kernel
abbrev lT:=G j9
abbrev lU:=F j9
abbrev lV:=H j9
abbrev lW:=E j9
lemma k4:((((((((d5 tj 402759826 33555976 vm 32 32 6 Nu)&&(d5 nh ae3 36573225 ga gu 0x208628a2 8 Oi))&&((d5 nh ae3 36573225 ga gu 0x238628a2 9 Oq)&&(d5 ng 805380224 33688576 jg 0 0 6 Ot)))&&((d5 np ac2 L1 px ig 0x821820 8 Pd)&&(d5 np ac2 L1 px 2080 2144 8 Pe)))&&((d5 lq 12885000208 17179885580 jg 0 0 5 Pp)&&(d5 mw 8992587794 19360907272 jg 0 0 5 Pq)))&&(((((d5 ji ab2 yz ga im ab9 10 Ps)&&(d5 lf 13036945410 3324772365 il ig 0x8e38a2 10 Px))&&((d5 nm 5100347520 53787905280 il gu 0x23861922 9 Pz)&&(d5 oh 5109784704 53792623872 gk ip 0x9a68e48618a2 11 Qe)))&&((d5 ae2 696295424 36573184 jd 2080 2273 8 Qv)&&(d5 ae1 697344000 103698432 kq gu 0x258658a1 10 Qw)))&&((d5 ji ab2 yz ga ig 0x9638e2 10 Rh)&&(d5 og aa5 yy fy lh 0x9a69249248608618a2 11 Rj))))&&(((((d5 og aa5 yy fy lh 0x9a69249248618618a2 11 Rk)&&(d5 ky pb zt jd 32 32 6 Rl))&&((d5 zh uu 35502948397 ga ig 0x8a1860 9 Rm)&&(d5 yo 8598429824 53694041600 il im ab9 8 Rr)))&&((d5 vs 9537953920 53727596032 gi ie 0x8608a3925 10 Rs)&&(d5 wc 13288710272 19434850048 gi ig 0x8228a3 10 Rt)))&&((d5 yp 8598323346 53693910568 pw im 0x238a2 8 Si)&&(d5 yn 9537847442 53727465000 gk kh 0x259248a68e38e6 11 Sj))))&&(((((d5 ae0 831594624 105798976 gk ip 0x9269a68e48e3 11 Sl)&&(d5 zj 4858060800 37682565120 il im ac1 10 Su))&&((d5 vx 9286189058 37617401897 il im ac0 9 Sw)&&(d5 pg ab4 yx py ip 0x861924924861 10 Tq)))&&((d5 pg ab4 yx py ie 0x924924861 10 Tr)&&(d5 lp aa7 zo gi ob 0x238e18249248628a3 10 Ui)))&&((d5 lp aa7 zo gi ip 0x8249248628a3 10 Uj)&&(d5 uh 9009463312 18253615113 ij 32 32 5 Hz))))=true:=by decide +kernel
abbrev lX:=G k4
abbrev lY:=F k4
abbrev lZ:=H k4
abbrev mA:=E k4
lemma x5:(((((d5 ae8 xi 40638025 gi 32 32 10 Ib)&&((d5 zx ac6 20401100361 ga 32 33 8 Ik)&&(d5 yr 9537945616 51546030120 kq 32 32 9 Iq)))&&((d5 pl ac5 zn pw 32 31 8 Ir)&&((d5 pl ac5 zn pw 32 32 8 It)&&(d5 yq ac4 52620041833 ag3 32 32 9 Iu))))&&((d5 vw 9286230018 37617537065 gk 32 32 10 Iw)&&((d5 2928651 40962 2887689 uz 0 0 3 Iz)&&(d5 zw 9009471616 20441732672 gk gu 0x258a28a0 9 Ja))))&&((d5 vp lu 54768066413 td 32 31 11 Jc)&&((d5 ml 8598323216 51545899048 uz 0 0 5 Jd)&&(d5 yu ac4 51546033704 0x3ffffffffffff 32 32 9 Jg))))=true:=by decide +kernel
lemma b6:((((((((i6 iw tq sn fy)&&(i6 jb tp xt jg))&&((i6 ik pt rb ga)&&(i6 ja ae5 36306984 jd)))&&((i6 jw ye yk ij)&&(i6 gr pa oi ga)))&&((i6 je aa8 zr ij)&&(i6 gz nx nt gi)))&&(((((i6 jm xk xm il)&&(i6 jc uw vk ga))&&((i6 jl wz xl ga)&&(i6 ix uv uc ga)))&&((i6 kf xf xn ga)&&(i6 io s4 so gp)))&&((i6 gl lr ln gq)&&(i6 gh kn kr gg))))&&(((((i6 jn wv xr gp)&&(i6 gm ks lw fy))&&((i6 kg xi 33560137 ga)&&(i6 ii rd su ga)))&&((i6 iz ux uk ga)&&(i6 gw mz mx fy)))&&((i6 gj ko kl gb)&&(i6 jr uy ul il))))&&(((((i6 kc wm xq kq)&&(i6 jp ut ub gk))&&((i6 iq s3 sl gi)&&(i6 gv vi tx ga)))&&((i6 ia pc ox gk)&&(i6 gx lu mo gb)))&&((i6 ib s5 sv gp)&&(i6 gy my mq fy))))=true:=by decide +kernel
abbrev kA:=H b6
abbrev kD:=F b6
abbrev kE:=E b6
abbrev kH:=G b6
abbrev mG:=E kD
abbrev mH:=G kA
abbrev mO:=E kA
abbrev mR:=H kE
abbrev nA:=E kE
abbrev pG:=H kA
abbrev pO:=H kH
abbrev pP:=E kH
abbrev pU:=F kA
abbrev qA:=F kH
abbrev qB:=H kD
abbrev qD:=F kE
abbrev qF:=G kD
abbrev qG:=F kD
abbrev qL:=G kH
abbrev qS:=G kE
lemma j5:((((i6 kk aa6 zp gp)&&((i6 iy s6 sx jf)&&(i6 c6 kd kv fx)))&&(i6 iv tr sy fy))&&((i6 jx vd vg gb)&&(i6 ir ru ri ic)))=true:=by decide +kernel
abbrev lJ:=E j5
abbrev lK:=F j5
abbrev mB:=H j5
lemma f0:((((((((((a8 iw 32 32 11 aA)&&(a8 jb 32 34 7 aB))&&(a8 iw 32 32 11 aI))&&(a8 ik im 0x228a2 10 aL))&&((((a8 iw 32 32 11 aM)&&(a8 iw 32 32 11 aU))&&(a8 ik ie 0x8a2965922 10 aY))&&(a8 iw 32 32 11 aZ)))&&((((a8 ja ig 0x861861 7 bB)&&(a8 jw 2080 2145 8 bD))&&(a8 jw 32 32 8 bE))&&(a8 jw 32 32 8 bF)))&&((((a8 jw im ab8 8 bG)&&(a8 ik 32 32 9 Jp))&&(a8 jb 0 0 5 Jq))&&(a8 ik 32 32 9 Js)))&&(((((((a8 ik 32 33 9 Jt)&&(a8 ik gu 0x218a38e4 9 Jv))&&(a8 ik ig xv 9 Jw))&&(a8 iw mi 0x9618618a29a4923 11 Kb))&&((((a8 gr 32 32 9 Ke)&&(a8 gr ie 0x8208a4921 9 Ki))&&(a8 je im ab8 8 Kj))&&(a8 gr gu 0x208a4921 9 Kk)))&&((((a8 gr ig 0x8a4921 9 Kl)&&(a8 gz 32 33 10 Km))&&(a8 gz 32 33 10 Ko))&&(a8 gz 32 33 10 Kp)))&&((((a8 gz 32 34 10 Kq)&&(a8 jm im 0x208a2 8 Ky))&&(a8 jm 2080 2208 8 La))&&(a8 jm gu 0x238628e3 8 Lb))))&&(((((((a8 jm 32 32 8 Ld)&&(a8 jm gu 0x228a2862 8 Le))&&(a8 jc ig 0x8628a1 8 Lf))&&(a8 jc ig 0x8a3862 8 Lg))&&((((a8 jc ie 0x8e38e18a2 8 Lh)&&(a8 jc gu 0x217e18a2 8 Li))&&(a8 jc im ac1 8 Lj))&&(a8 gz ip 0x8e4925961861 10 Lk)))&&((((a8 ja 32 32 8 Lm)&&(a8 jl 32 32 9 Ln))&&(a8 jl 32 32 9 Lo))&&(a8 jl jh xo 9 Lq)))&&((((a8 jl jh xo 9 Lr)&&(a8 jl ie 0x8a38e4862 9 Ls))&&(a8 ix 32 32 9 Lu))&&(a8 ix 32 32 9 Lv))))&&(((((((a8 ix 32 32 9 Lw)&&(a8 ix 32 33 9 Lx))&&(a8 ix ig xv 9 Ma))&&(a8 ja im 0x228e1 8 Mb))&&((((a8 kf 32 32 9 Mc)&&(a8 kf 32 32 9 Md))&&(a8 kf ie 0x8218e4863 9 Me))&&(a8 kf gu 0x208e4863 9 Mf)))&&((((a8 kf gu 0x218e4863 9 Mg)&&(a8 io ig 0x821921 9 Mi))&&(a8 io ig 0x861921 9 Mj))&&(a8 io gu 0x22861921 9 Mk)))&&((((a8 io ig 0x821921 9 Ml)&&(a8 io im 0x21921 9 Mm))&&(a8 je gu 0x218a4924 9 Mn))&&(a8 gl lv ad7 12 Mp))))=true:=by decide +kernel
abbrev kT:=G f0
abbrev kU:=F f0
abbrev kV:=H f0
abbrev kW:=E f0
lemma f1:((((((((((a8 gl af7 af6 12 Mq)&&(a8 gh 2080 2081 13 Mr))&&(a8 gr 32 32 9 Ms))&&(a8 gr 32 32 9 Mt))&&((((a8 gr 32 32 9 Mv)&&(a8 je 32 33 7 Mx))&&(a8 gr gu 0x229228e1 9 Mz))&&(a8 jn gu 0x208a28a2 8 Ng)))&&((((a8 jn gu 0x218a28a1 8 Ni)&&(a8 jn gu 0x218628a2 8 Nj))&&(a8 jn gu 0x218a28a2 8 Nk))&&(a8 gm 32 33 10 Nl)))&&((((a8 gm 32 33 10 Nm)&&(a8 kg ig 0x8628a2 9 No))&&(a8 gm 32 32 10 Np))&&(a8 gm 32 33 10 Nq)))&&(((((((a8 gm 32 32 10 Ns)&&(a8 ii ig 0x8628a0 8 Nt))&&(a8 jb 0 0 6 Nv))&&(a8 kg ig 0x8618e3 8 Nw))&&((((a8 kg im 0x218e3 8 Nx)&&(a8 gm ig 0x8618a2 10 Ny))&&(a8 gm 32 32 10 Nz))&&(a8 gm 32 33 10 Oa)))&&((((a8 gm 32 33 10 Ob)&&(a8 gm 32 33 10 Oc))&&(a8 ii 32 32 9 Od))&&(a8 ii 32 33 9 Oe)))&&((((a8 ii 32 32 9 Of)&&(a8 ii im ab9 9 Og))&&(a8 gm 32 32 10 Oh))&&(a8 gm jh 0x238e49218a2 10 Oj))))&&(((((((a8 iz 32 33 9 Ok)&&(a8 iz im 0x238a4 9 Ol))&&(a8 iz im ac1 9 Om))&&(a8 iz 32 33 9 On))&&((((a8 iz im 0x22923 9 Oo)&&(a8 gm 2080 2080 10 Op))&&(a8 gm 2080 2080 10 Os))&&(a8 ii im 0x218a4 9 Ou)))&&((((a8 ii 32 32 9 Ov)&&(a8 ii 32 33 9 Ow))&&(a8 ii ie 0x8e4921863 9 Ox))&&(a8 gm 32 32 10 Oy)))&&((((a8 gm 32 32 10 Oz)&&(a8 gm ie 0x863924923 10 Pa))&&(a8 gm 32 32 10 Pb))&&(a8 gm mi 0x8e49249228a28a3 10 Pc))))&&(((((((a8 gw jh 0x259629218e0 10 Pf)&&(a8 gw ig 0x9218e0 10 Pg))&&(a8 gw 2080 2080 10 Ph))&&(a8 gw 2080 2145 10 Pi))&&((((a8 gw 2080 2081 10 Pj)&&(a8 gw 32 32 10 Pk))&&(a8 gw jh 0x239658628a2 10 Pl))&&(a8 gw 32 33 10 Pm)))&&((((a8 gw 32 32 10 Pn)&&(a8 gw 32 32 10 Po))&&(a8 gw ob 0x24924924924861862 10 Pr))&&(a8 gj 32 33 12 Pt)))&&((((a8 io ie 0x9638e1921 10 Pu)&&(a8 gj 32 33 12 Pv))&&(a8 gj 32 33 12 Pw))&&(a8 gj 32 33 12 Py))))=true:=by decide +kernel
abbrev kX:=G f1
abbrev kY:=F f1
abbrev kZ:=H f1
abbrev lA:=E f1
lemma f2:((((((((((a8 jr 32 33 9 Qa)&&(a8 jr im 0x228a2 9 Qb))&&(a8 jr 32 33 9 Qc))&&(a8 jr gu 0x238e38a2 9 Qd))&&((((a8 gj 32 32 12 Qf)&&(a8 jr ig 0x8a28a1 8 Qg))&&(a8 kc 32 33 9 Qh))&&(a8 kc 32 32 9 Qi)))&&((((a8 kc 32 32 9 Qj)&&(a8 kc im 0x21922 9 Qk))&&(a8 jp 32 34 10 Ql))&&(a8 jp 32 33 10 Qm)))&&((((a8 jp 32 34 10 Qn)&&(a8 jp 32 34 10 Qo))&&(a8 jp ie 0x8618a4965 10 Qp))&&(a8 gj rt ag1 12 Qq)))&&(((((((a8 gh ip 0x8608a29268e3 13 Qr)&&(a8 gh jh 0x208a29268e3 13 Qs))&&(a8 iq 32 32 11 Qt))&&(a8 iq 32 33 11 Qu))&&((((a8 iq 32 32 11 Qx)&&(a8 iq 32 32 11 Qy))&&(a8 gv 32 32 9 Qz))&&(a8 gv 32 32 9 Ra)))&&((((a8 ik 32 32 9 Rb)&&(a8 gv im 0x23924 9 Rc))&&(a8 iq rt ag2 11 Rd))&&(a8 iq lh 0x8618e19a69a68e5862 11 Re)))&&((((a8 gh 2080 2145 13 Rf)&&(a8 gr im ac0 9 Rg))&&(a8 jn gu 0x228628a2 9 Ri))&&(a8 gh ip 0x8e38e4924921 13 Rn))))&&(((((((a8 gl 32 33 12 Ro)&&(a8 gl 32 33 12 Rp))&&(a8 gl 32 33 12 Rq))&&(a8 gz 32 32 10 Ru))&&((((a8 gz 32 33 10 Rv)&&(a8 gz 32 34 10 Rw))&&(a8 gv ig 0x8228a0 9 Rx))&&(a8 gv im ac0 9 Ry)))&&((((a8 gz 32 32 10 Rz)&&(a8 gz ie 0x925961862 10 Sa))&&(a8 gl ad4 ad3 12 Sb))&&(a8 gl lv ad8 12 Sc)))&&((((a8 gl 32 33 12 Sd)&&(a8 gl mi 0x8e38e59e68a38e7 12 Se))&&(a8 gj 32 33 12 Sf))&&(a8 gj 32 32 12 Sg))))&&(((((((a8 gj 32 33 12 Sh)&&(a8 gj 32 32 12 Sk))&&(a8 gj 32 32 12 Sm))&&(a8 gj kh 0x258e68e38e38e3 12 Sn))&&((((a8 gh 2080 2080 13 So)&&(a8 gh 32 33 13 Sp))&&(a8 gh 32 33 13 Sq))&&(a8 gl 32 33 12 Sr)))&&((((a8 gl 32 32 12 Ss)&&(a8 gl 32 33 12 Sv))&&(a8 gl kh 0x238e38e79e28e3 12 Sx))&&(a8 gh 32 32 13 Sy)))&&((((a8 gh 32 32 13 Sz)&&(a8 gj 32 33 12 Ta))&&(a8 gj 32 33 12 Tb))&&(a8 gj 32 33 12 Tc))))=true:=by decide +kernel
abbrev lB:=G f2
abbrev lC:=F f2
abbrev lD:=H f2
abbrev lE:=E f2
lemma f3:((((((((((a8 gj kh 0x239e38e68a28a3 12 Td)&&(a8 gh 32 32 13 Te))&&(a8 gh 32 33 13 Tf))&&(a8 ia 2080 2080 10 Tg))&&((((a8 ia 2080 2080 10 Th)&&(a8 ia 2080 2145 10 Ti))&&(a8 ia 2080 2145 10 Tj))&&(a8 ia 32 32 10 Tk)))&&((((a8 ia 32 33 10 Tl)&&(a8 ia 32 33 10 Tm))&&(a8 ia 32 32 10 Tn))&&(a8 ia lv ad9 10 To)))&&((((a8 gx 2080 2210 11 Tp)&&(a8 gx 2080 2081 11 Ts))&&(a8 gx 2080 2145 11 Tt))&&(a8 gx 2080 2145 11 Tu)))&&(((((((a8 gx 2080 2146 11 Tv)&&(a8 gx 32 34 11 Tw))&&(a8 gx 32 33 11 Tx))&&(a8 gx 32 34 11 Ty))&&((((a8 gx 32 34 11 Tz)&&(a8 gx 32 33 11 Ua))&&(a8 gx ab6 ab5 11 Ub))&&(a8 ib 32 32 9 Uc)))&&((((a8 ib 32 32 9 Ud)&&(a8 ib gu 0x24922921 9 Ue))&&(a8 ib gu 0x248628a0 9 Uf))&&(a8 ib ig 0x8a2822 9 Ug)))&&((((a8 ib lh 0x8639239219238e38e2 9 Uh)&&(a8 gh iu tc 13 Uk))&&(a8 gy ie 0x9628e0863 10 Ul))&&(a8 gy ig 0x8e0863 10 Um))))&&(((((((a8 gy 2080 2145 10 Un)&&(a8 kk gu 0x23921860 9 Uo))&&(a8 kk im 0x23860 9 Up))&&(a8 gy 2080 2080 10 Uq))&&((((a8 kk im 0x218a0 8 Ur)&&(a8 gy ip 0x8218628e48e4 10 Us))&&(a8 gy 32 32 10 Ut))&&(a8 gy 32 32 10 Uu)))&&((((a8 gy 32 33 10 Uv)&&(a8 gy kh 0x218648e2924961 10 Uw))&&(a8 gy 32 33 10 Ux))&&(a8 gy ip 0x9229219248a4 10 Uy)))&&((((a8 iy 2080 2146 11 Uz)&&(a8 iy ie 0x961926964 11 Va))&&(a8 iy 2080 2210 11 Vb))&&(a8 iy 2080 2210 11 Vc))))&&(((((((a8 iy 2080 2209 11 Vd)&&(a8 iy ob 0x208a28a29658a58a5 11 Ve))&&(a8 c6 jh 0x288239678a3 14 Vf))&&(a8 c6 jh 0x249658a4965 14 Vg))&&((((a8 c6 ip 0x825964965964 14 Hy)&&(a8 iv ip 0x9659a69218a2 11 Ia))&&(a8 jx 32 32 11 Ic))&&(a8 jx 32 34 11 Id)))&&((((a8 jx 32 35 11 Ie)&&(a8 jx 32 35 11 If))&&(a8 jx 32 35 11 Ig))&&(a8 jx jh 0x228a69a48a5 11 Ih)))&&((((a8 iv 32 33 10 Ii)&&(a8 iv 2080 2080 10 Ij))&&(a8 iv ig 0x921861 10 Il))&&(a8 iv 32 34 10 Im))))=true:=by decide +kernel
abbrev lF:=G f3
abbrev lG:=F f3
abbrev lH:=H f3
abbrev lI:=E f3
lemma y7:(((((a8 iv ie 0x9258e4924 10 In)&&(a8 ir 32 33 12 Io))&&((a8 ir 32 35 12 Ip)&&((a8 ir jh 0x239a58e38e2 12 Is)&&(a8 ir ig xv 12 Iv))))&&((a8 ir 32 33 12 Ix)&&((a8 ir 32 33 12 Iy)&&(a8 ir mi 0x8a39679638e69a6 12 Jb))))&&((a8 c6 gc sc 14 Je)&&((a8 c6 ie 0xa208e4925 14 Jf)&&(a8 c6 kh 0x249259648a3924 14 Jh))))=true:=by decide +kernel
lemma Fj:((!u5 fx jh 0x288239678a3 14 (m4 c6 kd Vf dx))&&((!u5 fx ip 0x825964965964 14 (m4 c6 kd Hy du))&&(!u5 fx ie 0xa208e4925 14 (m4 c6 kd Jf dw))))=true:=by decide +kernel
lemma r3:(((((((a4 vc 545259522 34078752 511 0 0 4 [] bY dr)&&(a4 li 813694994 38273056 jg 32 33 6 [] bZ dr))&&(a4 ke ae6 34476032 jg 0 0 7 [] cA ef))&&(a4 xj 134258690 33554440 255 0 0 4 [] cB dr))&&((((a4 lk 679518208 36306944 jg 0 0 5 [] Zy a5)&&(a4 iw tq sn fy 32 32 11 [] aA eu))&&(a4 jb tp xt jg 32 34 7 [] aB ed))&&(a4 rn 4295032832 17179886848 255 0 0 4 [] aC ds)))&&((((a4 ju 562036738 34340897 jg 0 0 6 [] aD dr)&&(a4 kz 12894339072 34361835520 255 0 0 4 [] aE dt))&&(a4 mt 4304404608 36507748608 jg 0 0 5 [] aG a5))&&(a4 iw tq sn fy 32 32 11 [fz] aI fg)))&&((((a4 vf 16777218 100663301 255 0 0 4 [] aJ dz)&&(a4 mh 17825794 101449733 uz 32 34 7 [] aK eg))&&(a4 ik pt rb ga im 0x228a2 10 [] aL ep))&&(a4 iw tq sn fy 32 32 11 [gf,fz] aM ex)))=true:=by decide +kernel
lemma r4:(((((((a4 lc 12885000192 17179885568 255 0 0 4 [] aO ds)&&(a4 oe 285212690 33554433 255 0 0 4 [] aP dr))&&(a4 rp 1048592 4195588 255 0 0 4 [] aQ dr))&&(a4 ny ac3 ad1 jd ig 0x8e38e1 8 [] aR ef))&&((((a4 mv 8992694400 19360908800 ij 2080 2275 8 [] aS ef)&&(a4 iw tq sn fy 32 32 11 [63,gf,fz] aU el))&&(a4 ke ae6 34476032 jg 0 0 5 [] aV a5))&&(a4 ld af4 33558528 255 0 0 4 [] aW dz)))&&((((a4 kx ab3 35435991040 ij 32 32 7 [] aX dt)&&(a4 iw tq sn fy 32 32 11 [63,gf,fz,ft] aZ fo))&&(a4 rr 8429570 2752552 jg 0 0 5 [] bA a5))&&(a4 ja ae5 36306984 jd ig 0x861861 7 [] bB a5)))&&((((a4 jj 4304470016 51543949312 jg 32 33 6 [] bC ds)&&(a4 jw ye yk ij 2080 2145 8 [] bD ex))&&(a4 jw ye yk ij 32 32 8 [fs] bE ff))&&(a4 jw ye yk ij 32 32 8 [fw,fs] bF eg)))=true:=by decide +kernel
lemma u8:(((((a4 jw ye yk ij im ab8 8 [gn,fw,fs] bG dr)&&((a4 nv ab0 ac9 jd 2080 2275 8 [] bH eh)&&(a4 ik pt rb ga 32 32 9 [] Jp eh)))&&((((a4 jb tp xt jg 0 0 5 [] Jq a5)&&(a4 ny ac3 ad1 jd im 0x228e3 8 [] Jr es))&&(a4 ik pt rb ga 32 32 9 [fr] Js ef))&&(a4 ik pt rb ga 32 33 9 [fu,fr] Jt ej)))&&((a4 jo 8598421504 51546030080 jg 0 0 5 [] Ju a5)&&((a4 ik pt rb ga gu 0x218a38e4 9 [gn,fu,fr] Jv ep)&&(a4 wg 13304430592 18320740352 ij 2080 2208 7 [] Jx dw))))&&((((a4 rk aa9 L4 gp ie 0x9248618a2 9 [] Jy dw)&&(a4 la 13287661586 19428032524 ga ie 0x8628a48a2 9 [] Jz dw))&&(a4 jt 813768704 38404096 jg 0 0 5 [] Ka a5))&&(a4 xu 8454144 4591616 255 0 0 4 [] Kc dx)))=true:=by decide +kernel
lemma r5:(((((((a4 kt 680566784 103432192 jd im 0x238e2 8 [] Kd ed)&&(a4 gr pa oi ga 32 32 9 [] Ke fc))&&(a4 lz pb zu uz 2080 2210 7 [] Kf ei))&&(a4 jq uu zq ij gu 0x208e3861 8 [] Kg ei))&&((((a4 gr pa oi ga ie 0x8208a4921 9 [fq] Ki ez)&&(a4 je aa8 zr ij im ab8 8 [] Kj dt))&&(a4 gr pa oi ga gu 0x208a4921 9 [fr,fq] Kk fm))&&(a4 gz nx nt gi 32 33 10 [] Km es)))&&((((a4 nv ab0 ac9 jd 32 32 8 [] Kn ej)&&(a4 gz nx nt gi 32 33 10 [ft] Ko em))&&(a4 gz nx nt gi 32 33 10 [ft,fv] Kp ej))&&(a4 gz nx nt gi 32 34 10 [gf,ft,fv] Kq fb)))&&((((a4 nj 1089538 2637836 jg 0 0 5 [] Kr a5)&&(a4 wl 13035929600 1140871181 ij 0 0 6 [] Ks dr))&&(a4 tn af4 36442112 jg 0 0 4 [] Kt a5))&&(a4 lm tp 36442121 ij 2080 2144 6 [] Ku a5)))=true:=by decide +kernel
lemma u9:(((((a4 jz 13287555088 17246978060 jg 0 0 5 [] Kv a5)&&((a4 rk aa9 L4 gp ig 0x8a1862 8 [] Kw dr)&&(a4 mg 269484178 105383172 ij 2080 2210 7 [] Kx dr)))&&((((a4 jm xk xm il im 0x208a2 8 [] Ky ea)&&(a4 wn 8740929538 3257663497 vm 32 32 7 [] Kz dr))&&(a4 jm xk xm il 2080 2208 8 [fr] La eb))&&(a4 jm xk xm il gu 0x238628e3 8 [fw,fr] Lb dz)))&&((a4 lm tp 36442121 ij 32 32 7 [] Lc du)&&((a4 jm xk xm il 32 32 8 [gn,fw,fr] Ld du)&&(a4 jm xk xm il gu 0x228a2862 8 [gn,fu,fw,fr] Le a5))))&&((((a4 jc uw vk ga ig 0x8628a1 8 [] Lf dw)&&(a4 jc uw vk ga ig 0x8a3862 8 [fv] Lg dv))&&(a4 jc uw vk ga ie 0x8e38e18a2 8 [ft,fv] Lh ds))&&(a4 jc uw vk ga gu 0x217e18a2 8 [gf,ft,fv] Li dr)))=true:=by decide +kernel
lemma r6:(((((((a4 jc uw vk ga im ac1 8 [63,gf,ft,fv] Lj a5)&&(a4 zd 12894380032 37583998976 px 2080 2081 8 [] Ll dw))&&(a4 ja ae5 36306984 jd 32 32 8 [] Lm ed))&&(a4 jl wz xl ga 32 32 9 [] Ln ex))&&((((a4 jl wz xl ga 32 32 9 [fs] Lo ff)&&(a4 rq 8462464 4852736 jg 0 0 5 [] Lp a5))&&(a4 jl wz xl ga jh xo 9 [fw,fs] Lq eo))&&(a4 jl wz xl ga jh xo 9 [fu,fw,fs] Lr en)))&&((((a4 jl wz xl ga ie 0x8a38e4862 9 [fu,fw,fq,fs] Ls dr)&&(a4 ky pb zt jd 32 32 8 [] Lt ei))&&(a4 ix uv uc ga 32 32 9 [] Lu eu))&&(a4 ix uv uc ga 32 32 9 [fs] Lv fh)))&&((((a4 ix uv uc ga 32 32 9 [fw,fs] Lw fd)&&(a4 ix uv uc ga 32 33 9 [fu,fw,fs] Lx ev))&&(a4 lz pb zu uz 0 0 5 [] Ly a5))&&(a4 oj pb 36610506752 jd ig 0x821861 6 [] Lz a5)))=true:=by decide +kernel
lemma r7:(((((((a4 ja ae5 36306984 jd im 0x228e1 8 [] Mb eh)&&(a4 kf xf xn ga 32 32 9 [] Mc ei))&&(a4 kf xf xn ga 32 32 9 [fr] Md el))&&(a4 kf xf xn ga ie 0x8218e4863 9 [fr,fs] Me fk))&&((((a4 kf xf xn ga gu 0x208e4863 9 [fw,fr,fs] Mf ed)&&(a4 xz 830472210 38535201 jd 2080 2080 7 [] Mh dr))&&(a4 io s4 so gp ig 0x821921 9 [] Mi eu))&&(a4 io s4 so gp ig 0x861921 9 [fs] Mj ev)))&&((((a4 io s4 so gp gu 0x22861921 9 [fr,fs] Mk et)&&(a4 io s4 so gp ig 0x821921 9 [fr,fq,fs] Ml fh))&&(a4 io s4 so gp im 0x21921 9 [fw,fr,fq,fs] Mm dt))&&(a4 vq 13833863168 53794570240 kq 32 32 10 [] Mo el)))&&((((a4 gl lr ln gq lv ad7 12 [] Mp el)&&(a4 gh kn kr gg 2080 2081 13 [] Mr dx))&&(a4 gr pa oi ga 32 32 9 [] Ms fg))&&(a4 gr pa oi ga 32 32 9 [fs] Mt eh)))=true:=by decide +kernel
lemma r8:(((((((a4 mm 5109776384 51611058176 jd 32 32 8 [] Mu ee)&&(a4 gr pa oi ga 32 32 9 [fr,fs] Mv ee))&&(a4 km ab3 34361982976 jg 0 0 5 [] Mw a5))&&(a4 je aa8 zr ij 32 33 7 [] Mx ds))&&((((a4 nf 814809088 71450624 jg 0 0 5 [] My a5)&&(a4 jk ab1 ad2 ij im 0x20863 8 [] Na eo))&&(a4 jk ab1 ad2 ij im ab8 8 [fu] Nb dr))&&(a4 it 13288603666 19434831884 ga gu 0x238e28a0 9 [] Nc dr)))&&((((a4 rl 8590041216 19327354368 jg 0 0 5 [] Nd ds)&&(a4 ug ac6 19327354376 ij 32 33 7 [] Nf ds))&&(a4 jn wv xr gp gu 0x208a28a2 8 [] Ng dv))&&(a4 nd 948011024 6422568 ij 32 32 6 [] Nh a5)))&&((((a4 jn wv xr gp gu 0x218a28a1 8 [ft] Ni dx)&&(a4 jn wv xr gp gu 0x218628a2 8 [ft,fs] Nj ea))&&(a4 gm ks lw fy 32 33 10 [] Nl fa))&&(a4 gm ks lw fy 32 33 10 [4032] Nm ee)))=true:=by decide +kernel
lemma r9:(((((((a4 ae9 419536914 xt vm 2080 2146 7 [] Nn dv)&&(a4 kg xi 33560137 ga ig 0x8628a2 9 [] No dv))&&(a4 gm ks lw fy 32 32 10 [4032,gf] Np er))&&(a4 gm ks lw fy 32 33 10 [4032,gf,ft] Nq en))&&((((a4 vj 1155218 6833932 ga ie 0x8e48a28a2 9 [] Nr dt)&&(a4 gm ks lw fy 32 32 10 [63,4032,gf,ft] Ns et))&&(a4 ii rd su ga ig 0x8628a0 8 [] Nt a5))&&(a4 tj 402759826 33555976 vm 32 32 6 [] Nu a5)))&&((((a4 jb tp xt jg 0 0 6 [] Nv eh)&&(a4 kg xi 33560137 ga ig 0x8618e3 8 [] Nw eh))&&(a4 kg xi 33560137 ga im 0x218e3 8 [fr] Nx ds))&&(a4 gm ks lw fy 32 32 10 [fq] Nz ev)))&&((((a4 gm ks lw fy 32 33 10 [fz,fq] Oa ei)&&(a4 gm ks lw fy 32 33 10 [fz,ft,fq] Ob eh))&&(a4 gm ks lw fy 32 33 10 [gf,fz,ft,fq] Oc fj))&&(a4 ii rd su ga 32 32 9 [fs] Od en)))=true:=by decide +kernel
lemma t0:(((((((a4 ii rd su ga 32 33 9 [fq,fs] Oe eo)&&(a4 ii rd su ga 32 32 9 [fu,fq,fs] Of ew))&&(a4 gm ks lw fy 32 32 10 [4032,gf,fz,ft,fq] Oh ew))&&(a4 nh ae3 36573225 ga gu 0x208628a2 8 [] Oi a5))&&((((a4 iz ux uk ga 32 33 9 [] Ok fe)&&(a4 iz ux uk ga im 0x238a4 9 [fv] Ol ef))&&(a4 iz ux uk ga im ac1 9 [gf,fv] Om fd))&&(a4 iz ux uk ga 32 33 9 [gf,fz,fv] On ek)))&&((((a4 gm ks lw fy 2080 2080 10 [fr,fq] Op dx)&&(a4 nh ae3 36573225 ga gu 0x238628a2 9 [] Oq du))&&(a4 gm ks lw fy 2080 2080 10 [fr,fq,fs] Os du))&&(a4 ng 805380224 33688576 jg 0 0 6 [] Ot ee)))&&((((a4 ii rd su ga im 0x218a4 9 [fs] Ou er)&&(a4 ii rd su ga 32 32 9 [fq,fs] Ov ei))&&(a4 ii rd su ga 32 33 9 [fr,fq,fs] Ow ed))&&(a4 gm ks lw fy 32 32 10 [fu,fr,fq,fs] Oy dv)))=true:=by decide +kernel
lemma q2:(((((((a4 gm ks lw fy 32 32 10 [ft,fu,fr,fq,fs] Oz dt)&&(a4 gm ks lw fy 32 32 10 [gf,fz,ft,fu,fr,fq,fs] Pb dr))&&(a4 np ac2 L1 px ig 0x821820 8 [] Pd ds))&&(a4 np ac2 L1 px 2080 2144 8 [gf] Pe a5))&&((((a4 gw mz mx fy jh 0x259629218e0 10 [] Pf ee)&&(a4 gw mz mx fy ig 0x9218e0 10 [gf] Pg dy))&&(a4 gw mz mx fy 2080 2080 10 [fq] Ph ea))&&(a4 gw mz mx fy 2080 2145 10 [fr,fq] Pi eb)))&&((((a4 gw mz mx fy 2080 2081 10 [fw,fr,fq] Pj du)&&(a4 gw mz mx fy 32 32 10 [fu,fw,fr,fq] Pk dv))&&(a4 gw mz mx fy 32 33 10 [gf,ft,fu,fw,fr,fq] Pm ec))&&(a4 gw mz mx fy 32 32 10 [4032,gf,ft,fu,fw,fr,fq] Pn dr)))&&((((a4 gw mz mx fy 32 32 10 [63,4032,gf,ft,fu,fw,fr,fq] Po dw)&&(a4 lq 12885000208 17179885580 jg 0 0 5 [] Pp a5))&&(a4 mw 8992587794 19360907272 jg 0 0 5 [] Pq a5))&&(a4 ji ab2 yz ga im ab9 10 [] Ps ev)))=true:=by decide +kernel
lemma q3:(((((((a4 gj ko kl gb 32 33 12 [] Pt fc)&&(a4 gj ko kl gb 32 33 12 [fv] Pv er))&&(a4 gj ko kl gb 32 33 12 [ft,fv] Pw et))&&(a4 gj ko kl gb 32 33 12 [fz,ft,fv] Py fa))&&((((a4 nm 5100347520 53787905280 il gu 0x23861922 9 [] Pz ee)&&(a4 jr uy ul il 32 33 9 [] Qa en))&&(a4 jr uy ul il im 0x228a2 9 [fq] Qb ew))&&(a4 jr uy ul il 32 33 9 [fr,fq] Qc eo)))&&((((a4 oh 5109784704 53792623872 gk ip 0x9a68e48618a2 11 [] Qe ee)&&(a4 gj ko kl gb 32 32 12 [4032,fz,ft,fv] Qf en))&&(a4 jr uy ul il ig 0x8a28a1 8 [] Qg ec))&&(a4 kc wm xq kq 32 33 9 [] Qh ep)))&&((((a4 kc wm xq kq 32 32 9 [fw] Qi ef)&&(a4 kc wm xq kq 32 32 9 [fu,fw] Qj eh))&&(a4 jp ut ub gk 32 34 10 [] Ql em))&&(a4 jp ut ub gk 32 33 10 [fv] Qm es)))=true:=by decide +kernel
lemma q4:(((((((a4 jp ut ub gk 32 34 10 [ft,fv] Qn ey)&&(a4 jp ut ub gk 32 34 10 [fz,ft,fv] Qo eg))&&(a4 gh kn kr gg ip 0x8608a29268e3 13 [fs] Qr ee))&&(a4 gh kn kr gg jh 0x208a29268e3 13 [gf,fs] Qs dy))&&((((a4 iq s3 sl gi 32 32 11 [] Qt el)&&(a4 iq s3 sl gi 32 33 11 [fs] Qu ei))&&(a4 ae2 696295424 36573184 jd 2080 2273 8 [] Qv ed))&&(a4 ae1 697344000 103698432 kq gu 0x258658a1 10 [] Qw ed)))&&((((a4 iq s3 sl gi 32 32 11 [fr,fs] Qx ed)&&(a4 iq s3 sl gi 32 32 11 [fu,fr,fs] Qy er))&&(a4 gv vi tx ga 32 32 9 [] Qz el))&&(a4 gv vi tx ga 32 32 9 [fs] Ra er)))&&((((a4 ik pt rb ga 32 32 9 [] Rb dt)&&(a4 iq s3 sl gi rt ag2 11 [fu,fr,fq,fs] Rd fk))&&(a4 gh kn kr gg 2080 2145 13 [fq,fs] Rf ea))&&(a4 gr pa oi ga im ac0 9 [] Rg dt)))=true:=by decide +kernel
lemma q5:(((((((a4 ji ab2 yz ga ig 0x9638e2 10 [] Rh et)&&(a4 jn wv xr gp gu 0x228628a2 9 [] Ri dt))&&(a4 og aa5 yy fy lh 0x9a69249248608618a2 11 [] Rj et))&&(a4 ky pb zt jd 32 32 6 [] Rl a5))&&((((a4 zh uu 35502948397 ga ig 0x8a1860 9 [] Rm eb)&&(a4 gh kn kr gg ip 0x8e38e4924921 13 [fr,fq,fs] Rn eb))&&(a4 gl lr ln gq 32 33 12 [] Ro fe))&&(a4 gl lr ln gq 32 33 12 [fv] Rp ed)))&&((((a4 gl lr ln gq 32 33 12 [ft,fv] Rq fd)&&(a4 yo 8598429824 53694041600 il im ab9 8 [] Rr ds))&&(a4 vs 9537953920 53727596032 gi ie 0x8608a3925 10 [] Rs ds))&&(a4 wc 13288710272 19434850048 gi ig 0x8228a3 10 [] Rt ds)))&&((((a4 gz nx nt gi 32 32 10 [] Ru ee)&&(a4 gz nx nt gi 32 33 10 [fq] Rv eh))&&(a4 gz nx nt gi 32 34 10 [fr,fq] Rw ep))&&(a4 gv vi tx ga ig 0x8228a0 9 [] Rx en)))=true:=by decide +kernel
lemma q6:(((((((a4 gv vi tx ga im ac0 9 [fq] Ry dr)&&(a4 gz nx nt gi 32 32 10 [gn,fw,fr,fq] Rz ef))&&(a4 gl lr ln gq ad4 ad3 12 [] Sb ee))&&(a4 gl lr ln gq 32 33 12 [gf,fz,ft,fv] Sd ek))&&((((a4 gl lr ln gq mi 0x8e38e59e68a38e7 12 [4032,gf,fz,ft,fv] Se du)&&(a4 gj ko kl gb 32 33 12 [] Sf fe))&&(a4 gj ko kl gb 32 32 12 [fv] Sg ed))&&(a4 gj ko kl gb 32 33 12 [ft,fv] Sh fd)))&&((((a4 yp 8598323346 53693910568 pw im 0x238a2 8 [] Si ek)&&(a4 gj ko kl gb 32 32 12 [fz,ft,fv] Sk ek))&&(a4 gj ko kl gb 32 32 12 [4032,fz,ft,fv] Sm eo))&&(a4 gh kn kr gg 2080 2080 13 [fw,fr,fq,fs] So du)))&&((((a4 gh kn kr gg 32 33 13 [fu,fw,fr,fq,fs] Sp dw)&&(a4 gh kn kr gg 32 33 13 [fv,fu,fw,fr,fq,fs] Sq dv))&&(a4 gl lr ln gq 32 33 12 [fs] Sr fa))&&(a4 gl lr ln gq 32 32 12 [fq,fs] Ss fj)))=true:=by decide +kernel
lemma q7:(((((((a4 zj 4858060800 37682565120 il im ac1 10 [] Su ep)&&(a4 gl lr ln gq 32 33 12 [fr,fq,fs] Sv fl))&&(a4 gh kn kr gg 32 32 13 [ft,fv,fu,fw,fr,fq,fs] Sy ec))&&(a4 gh kn kr gg 32 32 13 [4032,ft,fv,fu,fw,fr,fq,fs] Sz ds))&&((((a4 gj ko kl gb 32 33 12 [fu,fq] Ta ff)&&(a4 gj ko kl gb 32 33 12 [fu,fw,fq] Tb ew))&&(a4 gj ko kl gb 32 33 12 [fu,fw,fr,fq] Tc ex))&&(a4 gh kn kr gg 32 32 13 [4032,gf,ft,fv,fu,fw,fr,fq,fs] Te dr)))&&((((a4 gh kn kr gg 32 33 13 [63,4032,gf,ft,fv,fu,fw,fr,fq,fs] Tf dt)&&(a4 ia pc ox gk 2080 2080 10 [] Tg dy))&&(a4 ia pc ox gk 2080 2080 10 [fq] Th ea))&&(a4 ia pc ox gk 2080 2145 10 [fr,fq] Ti eb)))&&((((a4 ia pc ox gk 2080 2145 10 [fw,fr,fq] Tj du)&&(a4 ia pc ox gk 32 32 10 [fu,fw,fr,fq] Tk dw))&&(a4 ia pc ox gk 32 33 10 [fv,fu,fw,fr,fq] Tl dt))&&(a4 ia pc ox gk 32 33 10 [fz,fv,fu,fw,fr,fq] Tm ec)))=true:=by decide +kernel
lemma q8:(((((((a4 ia pc ox gk 32 32 10 [4032,fz,fv,fu,fw,fr,fq] Tn dr)&&(a4 gx lu mo gb 2080 2210 11 [] Tp dx))&&(a4 pg ab4 yx py ie 0x924924861 10 [4032] Tr dy))&&(a4 gx lu mo gb 2080 2081 11 [fs] Ts dy))&&((((a4 gx lu mo gb 2080 2145 11 [fq,fs] Tt ea)&&(a4 gx lu mo gb 2080 2145 11 [fr,fq,fs] Tu eb))&&(a4 gx lu mo gb 2080 2146 11 [fw,fr,fq,fs] Tv du))&&(a4 gx lu mo gb 32 34 11 [fu,fw,fr,fq,fs] Tw dt)))&&((((a4 gx lu mo gb 32 33 11 [fz,fu,fw,fr,fq,fs] Tx ds)&&(a4 gx lu mo gb 32 34 11 [gf,fz,fu,fw,fr,fq,fs] Ty ec))&&(a4 gx lu mo gb 32 34 11 [4032,gf,fz,fu,fw,fr,fq,fs] Tz dr))&&(a4 gx lu mo gb 32 33 11 [63,4032,gf,fz,fu,fw,fr,fq,fs] Ua dw)))&&((((a4 ib s5 sv gp 32 32 9 [] Uc ea)&&(a4 ib s5 sv gp 32 32 9 [] Ud du))&&(a4 ib s5 sv gp gu 0x248628a0 9 [] Uf ds))&&(a4 ib s5 sv gp ig 0x8a2822 9 [] Ug dt)))=true:=by decide +kernel
lemma q9:(((((((a4 lp aa7 zo gi ob 0x238e18249248628a3 10 [] Ui dr)&&(a4 lp aa7 zo gi ip 0x8249248628a3 10 [63] Uj a5))&&(a4 gy my mq fy ie 0x9628e0863 10 [] Ul em))&&(a4 gy my mq fy ig 0x8e0863 10 [gn] Um dw))&&((((a4 gy my mq fy 2080 2145 10 [fv] Un dv)&&(a4 kk aa6 zp gp gu 0x23921860 9 [] Uo ey))&&(a4 kk aa6 zp gp im 0x23860 9 [gn] Up dt))&&(a4 gy my mq fy 2080 2080 10 [ft,fv] Uq dt)))&&((((a4 kk aa6 zp gp im 0x218a0 8 [] Ur ds)&&(a4 gy my mq fy 32 32 10 [gf,fz,ft,fv] Ut dx))&&(a4 gy my mq fy 32 32 10 [gf,fz,ft,fv,fs] Uu dy))&&(a4 gy my mq fy 32 33 10 [gf,fz,ft,fv,fq,fs] Uv ea)))&&((((a4 gy my mq fy 32 33 10 [gf,fz,ft,fv,gn,fr,fq,fs] Ux eb)&&(a4 iy s6 sx jf 2080 2146 11 [] Uz dw))&&(a4 iy s6 sx jf ie 0x961926964 11 [fv] Va dv))&&(a4 iy s6 sx jf 2080 2210 11 [ft,fv] Vb dt)))=true:=by decide +kernel
lemma r0:(((((((a4 iy s6 sx jf 2080 2210 11 [fz,ft,fv] Vc ec)&&(a4 iy s6 sx jf 2080 2209 11 [4032,fz,ft,fv] Vd dr))&&(a4 uh 9009463312 18253615113 ij 32 32 5 [] Hz a5))&&(a4 ae8 xi 40638025 gi 32 32 10 [] Ib dv))&&((((a4 jx vd vg gb 32 32 11 [] Ic es)&&(a4 jx vd vg gb 32 34 11 [ft] Id ey))&&(a4 jx vd vg gb 32 35 11 [fz,ft] Ie ej))&&(a4 jx vd vg gb 32 35 11 [gf,fz,ft] If fb)))&&((((a4 jx vd vg gb 32 35 11 [4032,gf,fz,ft] Ig eg)&&(a4 iv tr sy fy 32 33 10 [] Ii fc))&&(a4 iv tr sy fy 2080 2080 10 [] Ij du))&&(a4 zx ac6 20401100361 ga 32 33 8 [] Ik dw)))&&((((a4 iv tr sy fy 32 34 10 [gn,fu,fq] Im ez)&&(a4 ir ru ri ic 32 33 12 [] Io em))&&(a4 ir ru ri ic 32 35 12 [fv] Ip es))&&(a4 yr 9537945616 51546030120 kq 32 32 9 [] Iq dt)))=true:=by decide +kernel
lemma x4:(((((a4 pl ac5 zn pw 32 31 8 [] Ir dt)&&((a4 ir ru ri ic jh 0x239a58e38e2 12 [ft,fv] Is ey)&&(a4 pl ac5 zn pw 32 32 8 [] It ds)))&&((a4 yq ac4 52620041833 ag3 32 32 9 [] Iu ds)&&((a4 ir ru ri ic ig xv 12 [fz,ft,fv] Iv ej)&&(a4 vw 9286230018 37617537065 gk 32 32 10 [] Iw dr))))&&((a4 ir ru ri ic 32 33 12 [gf,fz,ft,fv] Ix fb)&&((a4 ir ru ri ic 32 33 12 [4032,gf,fz,ft,fv] Iy eg)&&(a4 2928651 40962 2887689 uz 0 0 3 [] Iz a5))))&&((a4 vp lu 54768066413 td 32 31 11 [] Jc a5)&&((a4 ml 8598323216 51545899048 uz 0 0 5 [] Jd dy)&&(a4 yu ac4 51546033704 0x3ffffffffffff 32 32 9 [] Jg dt))))=true:=by decide +kernel
lemma s0:V vc dr 4:=d8 (O (G lP)) a3 (G (G r3))
lemma s1:V li dr 6:=d8 (N (G lP)) (I s0 a3) (F (G r3))
lemma g9:V jt ds 6:=Z (O (G qE)) s1
lemma E1:V jt dx 6:=Z (N (G qE)) g9
lemma G4:V ke ef 7:=d8 (O (F lP)) a3 (H (G r3))
lemma G5:V jj ee 7:=Z (N (F qE)) G4
lemma Fu:V xj dr 4:=d8 (N (F lP)) a3 (E (G r3))
lemma Fv:V yc dt 4:=Z (N (H qE)) Fu
lemma F9:d0 lk 5:=m2 (O (H lP)) a3 (G (F r3))
lemma q5M:a4 ly 9537953792 53727592448 gp gu 0x249628a3 10 [] Zz eu=true:=by decide +kernel
lemma bI:V ly eu 10:=d8 (N (H lP)) (I (b5 (O (E qE)) E1) (I (Z (O (F qE)) G4) (I (Z (O (H qE)) G5) (I (b5 (N (E qE)) Fv) (I (a7 2039 F9) a3))))) q5M
lemma Fk:V ac8 dv 4:=Z (O sJ) s0
lemma Fl:V jb ed 7:=d8 (a9 (N qL) (F (G kT))) (I (b5 (N sJ) Fk) a3) (H (F r3))
lemma Y8:V ng ed 7:=Z (O (F pH)) Fl
lemma P2:V rn ds 4:=d8 (O (E lP)) a3 (E (F r3))
lemma p0:V ju dr 6:=d8 (N (E lP)) a3 (G (H r3))
lemma Y9:V js ea 6:=Z (N (H pH)) p0
lemma x6:V kz dt 4:=d8 (O (G lQ)) a3 (F (H r3))
lemma P3:V vb dv 4:=Z (N (E pH)) x6
lemma B0:d0 mt 5:=m2 (N (G lQ)) a3 (H (H r3))
lemma bJ:d0 ss 5:=d6 (Z (O tE) (b4 B0))
lemma q5N:a4 rf 9529565312 53720780288 gp ie 0x9258e58a2 10 [] aH ed=true:=by decide +kernel
lemma bK:V rf ed 10:=d8 (O (F lQ)) (I Y8 (I (Z (N (F pH)) Y8) (I (b5 (N sJ) (Z (O (H pH)) P2)) (I (b5 (N tE) (Z (O (E pH)) Y9)) (I (b5 (N sJ) P3) (I (a7 3951 bJ) a3)))))) q5N
lemma Z0:V vf dz 4:=d8 (N (F lQ)) a3 (G (E r3))
lemma x7:V mh eg 7:=d8 (O (H lQ)) (I (b5 (N (F pS)) Z0) a3) (F (E r3))
lemma Z1:V oa em 7:=Z (O (H pS)) x7
lemma Fm:V ra ep 7:=Z (N (H pS)) Z1
lemma bM:V mf ep 7:=Z (O (E pS)) Fl
lemma P4:V ni ej 7:=Z (N (E pS)) x7
lemma Fn:V ni ep 7:=Z (O (G qT)) P4
lemma bN:V gv ew 10:=Z (N (G qT)) (d8 (a9 (O qA) (E (G kT))) (I Fm (I bM (I Fn a3))) (H (E r3)))
lemma bO:V gv ex 10:=Z (O (F qT)) bN
lemma Fo:V jz dw 6:=Z (N (F qT)) s1
lemma D8:V lc ds 4:=d8 (N (H lQ)) a3 (G (G r4))
lemma P5:V ot dw 4:=Z (O (H qT)) D8
lemma bP:V lc dw 4:=Z (N (H qT)) D8
lemma Z2:V ui dw 4:=Z (O (E qT)) Fu
lemma G0:V jz dy 6:=Z (O (G mI)) E1
lemma bQ:V lq dw 6:=Z (N (G mI)) G0
lemma Z3:V jb du 6:=Z (O (F mI)) G0
lemma P6:V oe dr 4:=d8 (O (E lQ)) a3 (F (G r4))
lemma z9:V rp dr 4:=d8 (N (E lQ)) a3 (H (G r4))
lemma Fp:V xp ds 4:=Z (O (H mI)) z9
lemma P7:V ld ds 4:=Z (N (H mI)) P6
lemma bS:V ny ef 8:=d8 (O (G lR)) (I (b5 (O rY) Z3) (I (b5 (O rY) (Z (N (F mI)) P6)) (I (b5 (N rY) Fp) (I (b5 (N rY) P7) a3)))) (E (G r4))
lemma Fq:V wq du 4:=Z (N (G nB)) D8
lemma Fr:V yj du 4:=Z (O (F nB)) P6
lemma bT:V ym ez 8:=Z (N (F nB)) (d8 (N (G lR)) (I (b5 (O rY) Fq) (I (b5 (O rY) Fr) a3)) (G (F r4)))
lemma q5O:a4 yl 13824524304 51606863916 gp ip 0x8618e5965963 10 [] aT ez=true:=by decide +kernel
lemma G1:d0 ke 5:=m2 (N (F lR)) a3 (H (F r4))
lemma x8:d0 nl 5:=d6 (Z (N (E nB)) (b4 G1))
lemma B1:V ld dz 4:=d8 (O (H lR)) a3 (E (F r4))
lemma bU:V ac7 fb 7:=Z (O (G pL)) x7
lemma bV:V ra ej 7:=Z (N (G pL)) bU
lemma K2:V lk ds 6:=Z (O (F pL)) g9
lemma G2:V km dt 6:=Z (N (F pL)) K2
lemma Z4:V kx dt 7:=d8 (N (H lR)) (I G2 a3) (G (H r4))
lemma Z5:V uo ds 7:=Z (O (H pL)) Z4
lemma q5P:a4 ik pt rb ga ie 0x8a2965922 10 [] aY ej=true:=by decide +kernel
lemma Fs:V ik ej 10:=d8 (a9 (O qA) (H (F kT))) (I P4 (I (a7 4027 x8) (I (b5 (N (H pL)) B1) (I (b5 (O sV) Fp) (I bV (I (b5 (O sV) Z5) a3)))))) q5P
lemma A0:d0 ll 5:=d6 (Z (O (G qM)) (b4 G1))
lemma bW:d0 pu 5:=d6 (Z (N (G qM)) (b4 F9))
lemma D9:d0 rr 5:=m2 (O (E lR)) a3 (H (H r4))
lemma t8:d0 ja 7:=m2 (a9 (N qA) (G (H kT))) (I F9 (I A0 (I bW (I D9 a3)))) (E (H r4))
lemma P8:V sp ds 4:=Z (O (F qM)) P2
lemma G3:V jj ds 6:=d8 (N (E lR)) (I P8 a3) (G (E r4))
lemma Ft:V ku dx 6:=Z (N (F qM)) G3
lemma K3:V ti dr 6:=Z (N (H qM)) p0
lemma P9:V vh dr 4:=Z (O (G mF)) z9
lemma B2:V jw dr 8:=g2 (c0 fs (N sW) (b3 (a9 (O pO) (F (H kT))) (I (b5 (O (E qM)) p0) (I (b5 (O (E qM)) K3) a3)) (F (E r4))) (b9 (O sA) (c0 fw (N (F mF)) (b3 (a9 (O pO) (H (H kT))) (I (Z (N (E qM)) x7) a3) (H (E r4))) (b9 (O sW) (c0 gn (N (G mF)) (b3 (a9 (O pO) (E (H kT))) (I x7 a3) (E (E r4))) (b9 (O (F mF)) (b3 (a9 (O pO) (G (E kT))) (I K3 (I p0 (I P9 a3))) (O (G u8)))))))))
lemma Z6:V rx dt 8:=Z (N sA) B2
lemma y9:V ma dx 8:=Z (O (G mS)) Z6
lemma bX:V ms dx 8:=Z (N (G mS)) y9
lemma E0:V oz ds 4:=Z (N (F mS)) D8
lemma Z7:V nv eh 8:=d8 (O (G lS)) (I (b5 (O sX) E0) (I (b5 (O sX) P7) a3)) (O (N (G u8)))
lemma u7:d0 jb 5:=m2 (a9 (N qL) (H (E kT))) a3 (G (F u8))
lemma Ci:V ny es 8:=d8 (N (G lS)) (I (b5 (N sX) B1) (I (b5 (O sN) Fk) (I (a7 4015 u7) a3))) (F (F u8))
lemma Vh:V aa0 ef 8:=Z (N sN) Ci
lemma A9:d0 jo 5:=m2 (O (F lS)) a3 (O (H u8))
lemma I4:d0 pv 5:=d6 (Z (O (G pI)) (b4 A9))
lemma F0:V mf ds 6:=Z (N (G pI)) G2
lemma nI:a4 ik pt rb ga ig xv 9 [gn,fu,fw,fr] Jw ds=true:=by decide +kernel
lemma Vi:V gv ea 9:=Z (N tF) (g2 (c0 fr (N tG) (b3 (a9 (O qA) (F (E kT))) (I Z7 a3) (N (N (G u8)))) (b9 (O tF) (c0 fu (N (E pI)) (b3 (a9 (O qA) (E (E kT))) (I Vh a3) (H (F u8))) (b9 (O tG) (c0 gn (N (H pI)) (b3 (a9 (O qA) (G (G kU))) (I P4 a3) (E (F u8))) (b9 (O (E pI)) (c0 fw (N tH) (b3 (a9 (O qA) (F (G kU))) (I (b5 (O tH) E0) (I (a7 3835 I4) (I (a7 3835 x8) (I (b5 (O tH) F0) (I Fn a3))))) (O (N (H u8)))) (b9 (O (H pI)) (b3 (a9 (O qA) (H (G kU))) (I E0 (I (a7 4091 I4) (I (a7 4091 x8) (I F0 a3)))) nI))))))))))
lemma Cj:V ow dw 6:=Z (O (E nC)) G3
lemma Vj:V wg dw 7:=d8 (N (F lS)) (I Cj (I bP a3)) (N (N (H u8)))
lemma Ck:V ly dx 9:=Z (O (G qU)) (d8 (O (H lS)) (I Fo (I (Z (N (H nC)) p0) (I Vj (I (Z (N (E nC)) Z5) (I P5 (I Z2 a3)))))) (G (E u8)))
lemma Vk:V aa4 dw 6:=Z (N (G qU)) G2
lemma Vl:V la dw 9:=d8 (N (H lS)) (I Fo (I bQ (I Z2 (I Vk (I (Z (O (F qU)) p0) (I (Z (N (F qU)) Vj) a3)))))) (F (E u8))
lemma U4:V ii dx 9:=Z (O (H qU)) Vl
lemma Cl:d0 jt 5:=m2 (O (E lS)) a3 (H (E u8))
lemma nJ:a4 iw tq sn fy mi 0x9618618a29a4923 11 [63,gf,fz,ft,fv] Kb dx=true:=by decide +kernel
lemma Vm:V iw dx 11:=g2 (c0 fz (O (E qN)) (b3 (a9 (O qL) (G (G kT))) (I bI a3) (F (F r3))) (b9 (N (E qN)) (c0 gf (O (H qN)) (b3 (a9 (O qL) (H (G kT))) (I (Z (O (F pS)) bK) a3) (E (H r3))) (b9 (N (H qN)) (c0 63 (O (F qN)) (b3 (a9 (O qL) (G (F kT))) (I bO a3) (E (E r3))) (b9 (N (F qN)) (c0 ft (O (G qN)) (b3 (a9 (O qL) (F (F kT))) (I (Z (O (E nB)) (d8 (O (F lR)) (I (b5 (O sF) Fo) (I (b5 (O sF) P5) (I (b5 (O sF) bP) (I (b5 (O sF) Z2) (I (b5 (N sF) (Z (N (E qT)) Z0)) (I (b5 (O sF) bQ) (I (Z (O (G nB)) bS) (I bT a3)))))))) q5O)) a3) (F (F r4))) (b9 (N (G qN)) (c0 fv (O (E qU)) (b3 (a9 (O qL) (E (F kT))) (I (Z (N sV) Fs) a3) (F (H r4))) (b9 (N (E qU)) (b3 (a9 (O qL) (E (G kU))) (I (a7 2047 t8) (I Ft (I E1 (I (Z (O (H qM)) s0) (I bX (I (Z (O (F mS)) y9) (I (Z (O (H nC)) Vi) (I Ck (I U4 (I (a7 2047 (d6 (Z (N (H qU)) (b4 Cl)))) a3)))))))))) nJ)))))))))))
lemma Cm:V xu dx 4:=d8 (N (E lS)) a3 (E (E u8))
lemma Cn:V yd du 4:=Z (O (G qV)) Cm
lemma D0:V kt ed 8:=d8 (O (G lT)) (I (a7 3951 I4) (I (b5 (N tE) Cn) (I (b5 (N sJ) P3) a3))) (G (G r5))
lemma F1:d0 od 7:=d6 (Z (O (F qV)) (b4 t8))
lemma D1:d0 lx 7:=d6 (Z (N (F qV)) (b4 F1))
lemma Co:V vz dw 4:=Z (O (H qV)) Fu
lemma Cp:V rh dw 6:=Z (N (H qV)) G3
lemma Vn:V zm dv 6:=Z (O (E qV)) E1
lemma Cq:V wk dv 6:=Z (N (E qV)) G2
lemma F2:V pk dv 4:=Z (O (G mT)) x6
lemma z4:V pd dv 4:=Z (N (G mT)) x6
lemma Cr:V lz ei 7:=d8 (N (G lT)) (I (b5 (O sB) F2) (I (b5 (O sB) z4) a3)) (H (G r5))
lemma nK:a4 jq uu zq ij ig 0x8e3861 8 [fr] Kh dv=true:=by decide +kernel
lemma Cs:V jq dv 8:=g2 (c0 fr (N sB) (b3 (O (F lT)) (I (b5 (O sB) Vn) (I (b5 (O sB) Cq) (I (b5 (O sB) F2) (I (b5 (O sB) z4) (I Cr a3))))) (E (G r5))) (b9 (O tF) (b3 (N (F lT)) (I Vn (I Cq (I F2 (I z4 a3)))) nK)))
lemma N5:V jv dv 8:=Z (O (H mT)) Cs
lemma U5:V je ea 8:=Z (N (H mT)) N5
lemma U6:V lj dt 6:=Z (O (E mT)) G2
lemma F3:V je dt 8:=d8 (a9 (O pP) (H (F kU))) (I G2 (I U6 (I x6 a3))) (F (F r5))
lemma Ct:V jq eb 8:=Z (N (E mT)) F3
lemma Vo:V jv eb 8:=Z (O (G mP)) Ct
lemma nL:a4 gr pa oi ga ig 0x8a4921 9 [fw,fr,fq] Kl dw=true:=by decide +kernel
lemma Cu:V gr dw 9:=g2 (c0 fq (N sO) (b3 (a9 (N pO) (G (F kU))) (I (Z (N (G qV)) D0) a3) (F (G r5))) (b9 (O sE) (c0 fr (N tI) (b3 (a9 (N pO) (F (F kU))) (I (a7 3551 D1) (I (b5 (O sF) P5) (I (b5 (O sF) Co) (I (b5 (O sF) Cp) (I (b5 (N sF) U5) (I bT a3)))))) (G (F r5))) (b9 (O sO) (c0 fw (N (F mP)) (b3 (a9 (N pO) (E (F kU))) (I (a7 3807 D1) (I (b5 (N (G mP)) P5) (I (b5 (N (G mP)) Co) (I (b5 (N (G mP)) Cp) (I (b5 (O (F mP)) Vo) a3))))) (H (F r5))) (b9 (O tI) (b3 (a9 (N pO) (G (H kU))) (I (a7 4063 D1) (I P5 (I Co (I Cp a3)))) nL)))))))
lemma Cv:V gr dx 9:=Z (N sE) Cu
lemma Cw:V wo es 8:=Z (O (F mY)) Ci
lemma Vp:V nv ej 8:=d8 (O (H lT)) (I bV a3) (G (H r5))
lemma p6:d0 nj 5:=m2 (N (H lT)) a3 (G (E r5))
lemma U7:d0 po 5:=d6 (Z (O (H mY)) (b4 p6))
lemma Vq:V wl dr 6:=d8 (O (E lT)) a3 (F (E r5))
lemma N6:d0 tn 4:=m2 (N (E lT)) a3 (H (E r5))
lemma z5:d0 lm 6:=m2 (O (G lU)) (I u7 (I N6 a3)) (E (E r5))
lemma Vr:d0 sw 6:=d6 (Z (N (H mY)) (b4 z5))
lemma Cx:d0 jz 5:=m2 (N (G lU)) a3 (O (G u9))
lemma U8:V uf dz 8:=Z (O (E mY)) (d8 (O (F lU)) (I (a7 4094 U7) (I Vq (I (a7 4094 Vr) (I (a7 4094 Cx) a3)))) (O (N (G u9))))
lemma F4:V mg dr 7:=d8 (N (F lU)) (I z9 (I P9 a3)) (N (N (G u9)))
lemma Cy:V kp dr 6:=Z (O (G mM)) p0
lemma Vs:V wn dr 7:=d8 (O (H lU)) (I Cy a3) (F (F u9))
lemma Vt:V af5 dz 4:=Z (O sP) z9
lemma Vu:V lm du 7:=d8 (N (H lU)) (I Z3 a3) (O (H u9))
lemma I5:d0 jm 8:=d6 (g2 (c0 fr (N sG) (b3 (a9 (O qF) (F (E kU))) (I (a7 3583 u7) (I (a7 3583 p6) (I (Z (N (E mY)) F4) a3))) (G (F u9))) (b9 (O tF) (c0 fw (N sQ) (b3 (a9 (O qF) (H (E kU))) (I (Z (N (G mM)) Vs) (I (a7 3839 I4) a3)) (H (F u9))) (b9 (O sG) (c0 gn (N (H mM)) (b3 (a9 (O qF) (E (E kU))) (I B1 (I Z0 (I (a7 4031 x8) (I (a7 4031 z5) (I Vt a3))))) (E (F u9))) (b9 (O sQ) (c0 fu (N sP) (b3 (a9 (O qF) (G (G kV))) (I Vu a3) (O (N (H u9)))) (b9 (O (H mM)) (b3 (a9 (O qF) (F (G kV))) (I (b4 u7) (I (b4 z5) (I (b4 x8) (I (b4 I4) (I (b4 p6) a3))))) (N (N (H u9)))))))))))))
lemma U9:d0 nm 8:=d6 (Z (O (F pF)) (b4 I5))
lemma Cz:d0 wi 8:=d6 (Z (N (F pF)) (b4 U9))
lemma Da:d0 rm 8:=d6 (Z (O (H pF)) (b4 Cz))
lemma z6:d0 kp 5:=d6 (Z (N (H pF)) (b4 G1))
lemma I6:d0 ro 6:=d6 (Z (O (E pF)) (b4 z5))
lemma Vv:V L8 dr 8:=Z (N (E pF)) B2
lemma V0:V uq dr 6:=Z (O sK) p0
lemma Vw:d0 jc 8:=d6 (g2 (c0 fv (N rZ) (b3 (a9 (N qF) (H (G kV))) (I Vk (I (a7 4063 z6) (I (a7 4063 u7) (I (a7 4063 I6) a3)))) (G (E u9))) (b9 (O sH) (c0 ft (N sI) (b3 (a9 (N qF) (E (G kV))) (I (a7 4079 z6) (I (a7 4079 I6) (I Fk (I (a7 4079 u7) a3)))) (F (E u9))) (b9 (O rZ) (c0 gf (N sL) (b3 (a9 (N qF) (G (F kV))) (I (a7 4091 z6) (I (a7 4091 u7) (I (a7 4091 I6) (I Fp (I P7 (I E0 a3)))))) (H (E u9))) (b9 (O sI) (c0 63 (N sK) (b3 (a9 (N qF) (F (F kV))) (I (a7 4094 z6) (I (a7 4094 u7) (I (a7 4094 I6) (I Vv (I V0 a3))))) (E (E u9))) (b9 (O sL) (b3 (a9 (N qF) (H (F kV))) (I (b4 z6) (I (b4 u7) (I (b4 I6) a3))) (G (G r6))))))))))))
lemma Db:d0 pp 8:=d6 (Z (N sH) (b4 Vw))
lemma N7:V s2 dz 4:=Z (O (F mU)) B1
lemma Dc:d0 ow 5:=d6 (Z (N (F mU)) (b4 B0))
lemma Dd:d0 wp 5:=d6 (Z (O (H mU)) (b4 A9))
lemma Vx:d0 St 6:=d6 (Z (N (H mU)) (b4 z5))
lemma nM:a4 gz nx nt gi ip 0x8e4925961861 10 [4032,gf,ft,fv] Lk dz=true:=by decide +kernel
lemma De:V gz dz 10:=g2 (c0 ft (N tS) (b3 (a9 (N pP) (F (H kU))) (I Cw a3) (E (F r5))) (b9 (O tT) (c0 fv (N tJ) (b3 (a9 (N pP) (H (H kU))) (I (Z (N (F mY)) Vp) a3) (F (H r5))) (b9 (O tS) (c0 gf (O tJ) (b3 (a9 (N pP) (E (H kU))) (I Vp a3) (H (H r5))) (b9 (O sI) (c0 4032 (O (E mU)) (b3 (a9 (N pP) (G (E kU))) (I bU a3) (E (H r5))) (b9 (N (E mU)) (b3 (a9 (N pP) (E (F kV))) (I U8 (I (a7 4031 Da) (I (a7 4031 Db) (I N7 (I B1 (I (a7 4031 Dc) (I (a7 4031 Dd) (I (a7 4031 Vx) a3)))))))) nM)))))))))
lemma Df:V pf dx 10:=Z (N tT) De
lemma V1:d0 ua 5:=d6 (Z (O (E mV)) (b4 B0))
lemma Dg:d0 yg 6:=d6 (Z (N (E mV)) (b4 z5))
lemma I7:d0 kx 6:=d6 (Z (O (G qW)) (b4 Dg))
lemma Vy:d0 zf 7:=d6 (Z (N (G qW)) (b4 D1))
lemma Dh:V vr dw 8:=Z (O (F qW)) (d8 (O (E lU)) (I (a7 4063 I7) (I (a7 4063 Vy) a3)) (F (G r6)))
lemma Vz:V yw dx 8:=Z (N (F qW)) Dh
lemma Wa:V pu ed 7:=Z (O (H qW)) Y8
lemma V2:V mg eb 8:=Z (O (E qW)) y9
lemma I8:d0 tm 5:=d6 (Z (O (G mN)) (b4 p6))
lemma D2:d0 rq 5:=m2 (N (E lU)) a3 (F (F r6))
lemma D3:d0 s7 5:=d6 (Z (N (G mN)) (b4 D2))
lemma Di:V ya du 6:=Z (O sY) E1
lemma V3:V ww dy 6:=Z (N (H mN)) G0
lemma I9:V jl dr 9:=g2 (c0 fs (N sW) (b3 (a9 (O qG) (F (H kV))) (I (Z (N (H qW)) (d8 (a9 (N qA) (G (H kV))) (I Wa a3) (H (G r6)))) a3) (E (G r6))) (b9 (O sA) (c0 fw (N (F mF)) (b3 (a9 (O qG) (H (H kV))) (I (b5 (N (E qW)) V2) a3) (G (F r6))) (b9 (O sW) (c0 fu (O sZ) (b3 (a9 (O qG) (E (H kV))) (I (b5 (N sY) K3) (I (b5 (N sY) F4) (I (b5 (N sY) z9) (I (a7 3966 I8) (I (a7 3966 D3) (I (b5 (N sY) s1) (I (b5 (O (H mN)) Di) a3))))))) (H (F r6))) (b9 (N sZ) (c0 fq (O tK) (b3 (a9 (O qG) (G (E kV))) (I (b5 (O sM) K3) (I (b5 (O sM) F4) (I (b5 (O sM) z9) (I (a7 3070 I8) (I (a7 3070 D3) (I (b5 (O sM) s1) (I (b5 (N sM) V3) a3))))))) (E (F r6))) (b9 (N tK) (b3 (a9 (O qG) (F (E kV))) (I K3 (I F4 (I z9 (I (a7 4094 I8) (I (a7 4094 D3) (I s1 a3)))))) (G (H r6)))))))))))
lemma N8:V va dx 9:=Z (O (H mZ)) I9
lemma Wb:V tf dx 9:=Z (N (H mZ)) N8
lemma Wc:V ky ei 8:=d8 (O (G lV)) (I Cr a3) (F (H r6))
lemma Wd:V ky eu 8:=Z (O (E mZ)) Wc
lemma D4:V jk du 8:=Z (O (G qO)) B2
lemma We:V pm du 8:=Z (N (G qO)) D4
lemma Dj:d0 lg 5:=d6 (Z (O (H qO)) (b4 p6))
lemma Wf:d0 zi 4:=d6 (Z (N (H qO)) (b4 N6))
lemma Wg:d0 aa1 4:=d6 (Z (O (E qO)) (b4 N6))
lemma Wh:d0 zl 4:=d6 (Z (N (E qO)) (b4 N6))
lemma V4:d0 lz 5:=m2 (N (G lV)) a3 (H (E r6))
lemma V5:d0 oj 6:=m2 (O (F lV)) (I Wf (I Wg (I Wh (I V4 a3)))) (E (E r6))
lemma nN:a4 ix uv uc ga ig xv 9 [fu,fw,fr,fs] Ma dt=true:=by decide +kernel
lemma Wi:V ix dt 9:=g2 (c0 fs (O (H pT)) (b3 (a9 (N qG) (H (E kV))) (I Wd a3) (H (H r6))) (b9 (O sA) (c0 fw (N (F pT)) (b3 (a9 (N qG) (E (E kV))) (I (Z (N (E mZ)) Wc) a3) (E (H r6))) (b9 (O sW) (c0 fu (O (F pT)) (b3 (a9 (N qG) (G (G kW))) (I (b5 (O (F qO)) We) a3) (G (E r6))) (b9 (N sZ) (c0 fr (O (G pT)) (b3 (a9 (N qG) (F (G kW))) (I (Z (N (F qO)) x7) a3) (F (E r6))) (b9 (N (G pT)) (b3 (a9 (N qG) (H (G kW))) (I x6 (I (a7 4087 Dj) (I (a7 4087 A0) (I (a7 4087 V5) a3)))) nN)))))))))
lemma Wj:V ze dx 9:=Z (N (H pT)) Wi
lemma Wk:V ae4 ea 4:=Z (O (E pT)) x6
lemma N9:V ja eh 8:=d8 (a9 (N qA) (E (G kW))) (I (b5 (O sX) K2) (I (b5 (N (E pT)) Wk) (I (a7 3579 bW) a3))) (G (G r7))
lemma Dk:V ja ei 8:=Z (O (G mJ)) N9
lemma V6:d0 kt 7:=d6 (Z (O (F mJ)) (b4 F1))
lemma Dl:V ry eb 8:=Z (N (F mJ)) D4
lemma nO:a4 kf xf xn ga gu 0x218e4863 9 [fu,fw,fr,fs] Mg dv=true:=by decide +kernel
lemma Wl:V kf dv 9:=g2 (c0 fr (N sB) (b3 (a9 (O qB) (G (F kW))) (I Dk a3) (F (G r7))) (b9 (O tF) (c0 fs (O tU) (b3 (a9 (O qB) (F (F kW))) (I (Z (N (G mJ)) N9) a3) (H (G r7))) (b9 (N tU) (c0 fw (O (G pQ)) (b3 (a9 (O qB) (H (F kW))) (I (a7 3823 F9) (I (a7 3823 t8) (I (b5 (O sC) z4) (I (a7 3823 A0) (I (a7 3823 V6) (I (b5 (N sC) Dl) a3)))))) (E (G r7))) (b9 (N (G pQ)) (c0 fu (O tL) (b3 (a9 (O qB) (E (F kW))) (I (a7 3951 F9) (I (a7 3951 t8) (I (b5 (N sJ) z4) (I (a7 3951 A0) (I D0 a3))))) (G (F r7))) (b9 (N tL) (b3 (a9 (O qB) (G (H kW))) (I (a7 4079 F9) (I (a7 4079 t8) (I z4 (I (a7 4079 A0) (I (a7 4079 V6) a3))))) nO)))))))))
lemma V7:V it ea 9:=Z (O (H pQ)) Wl
lemma Dm:V vt dx 9:=Z (N (H pQ)) V7
lemma D5:d0 me 7:=d6 (Z (O (E pQ)) (b4 t8))
lemma D6:d0 os 7:=d6 (Z (N (E pQ)) (b4 D5))
lemma Wm:V xz dr 7:=d8 (N (F lV)) (I s1 (I p0 a3)) (F (F r7))
lemma J0:V rz dt 7:=Z (O (G mE)) Wm
lemma Wn:V ml ev 7:=Z (N (G mE)) x7
lemma Wo:V ml et 7:=Z (N tV) Z1
lemma Dn:V io dt 9:=g2 (c0 fs (O (H pT)) (b3 (a9 (N qB) (F (H kW))) (I (a7 2039 D6) (I (b5 (N (E qE)) x6) (I (b5 (N (E qE)) J0) (I Wd a3)))) (H (F r7))) (b9 (O sA) (c0 fr (O (G pT)) (b3 (a9 (N qB) (H (H kW))) (I (a7 3575 D6) (I (b5 (O tV) x6) (I (b5 (O tV) J0) (I Wn a3)))) (E (F r7))) (b9 (N tM) (c0 fq (N tN) (b3 (a9 (N qB) (E (H kW))) (I (a7 3063 D6) (I (b5 (O rX) x6) (I (b5 (O rX) J0) (I Wo (I (b5 (N rX) V3) a3))))) (G (H r7))) (b9 (O tM) (c0 fw (N (F pT)) (b3 (a9 (N qB) (G (E kW))) (I (a7 3831 D6) (I (b5 (O (E mE)) x6) (I (b5 (O (E mE)) J0) (I (b5 (N (E mE)) Vo) a3)))) (F (H r7))) (b9 (O tN) (b3 (a9 (N qB) (F (E kW))) (I (a7 4087 D6) (I x6 (I J0 a3))) (H (H r7)))))))))))
lemma Wp:V ib eb 9:=Z (O (H mW)) Dn
lemma Do:V ib dx 9:=Z (N (H mW)) Wp
lemma Wq:V lj ea 6:=Z (O (E mW)) E1
lemma nP:a4 je aa8 zr ij gu 0x218a4924 9 [] Mn ei=true:=by decide +kernel
lemma Wr:V jv ei 9:=Z (O (G mQ)) (d8 (a9 (O pP) (H (E kW))) (I (b5 (O sB) F2) (I (b5 (O sB) z4) (I (b5 (N (E mW)) Wk) (I (b5 (N (E mW)) Wq) (I Cr a3))))) nP)
lemma Ws:V vq el 10:=d8 (O (H lV)) (I (Z (N (G mQ)) Wr) a3) (E (H r7))
lemma nQ:a4 gl lr ln gq af7 af6 12 [ft] Mq dx=true:=by decide +kernel
lemma Wt:V gl dx 12:=g2 (c0 ft (O (G qN)) (b3 (a9 (O mG) (E (E kW))) (I (b5 (O sD) Cv) (I (b5 (O sD) Ck) (I (b5 (O sD) y9) (I (b5 (O sD) Df) (I (a7 2031 B0) (I (a7 2031 V1) (I (b5 (O sD) Vz) (I (b5 (O sD) N8) (I (b5 (O sD) Wb) (I (b5 (O sD) Wj) (I (b5 (O sD) Dm) (I (b5 (O sD) Do) (I Ws (I (a7 2031 A9) (I (a7 2031 D2) a3))))))))))))))) (G (E r7))) (b9 (O tT) (b3 (a9 (O mG) (G (G kX))) (I Cv (I Ck (I y9 (I Df (I (a7 2047 B0) (I (a7 2047 V1) (I Vz (I N8 (I Wb (I Wj (I Dm (I Do (I (a7 2047 A9) (I (a7 2047 D2) a3)))))))))))))) nQ)))
lemma Wu:V mm ee 8:=d8 (N (H lV)) (I G5 a3) (G (G r8))
lemma Wv:d0 km 5:=m2 (O (E lV)) a3 (H (G r8))
lemma J1:d0 lj 5:=d6 (Z (O (H mQ)) (b4 Wv))
lemma V8:V je ds 7:=d8 (a9 (O pP) (F (F kX))) (I (a7 4091 J1) a3) (E (G r8))
lemma J2:d0 nf 5:=m2 (N (E lV)) a3 (G (F r8))
lemma V9:V ue ds 6:=Z (N (H mQ)) G2
lemma nR:a4 gr pa oi ga gu 0x229228e1 9 [fr,fq,fs] Mz ds=true:=by decide +kernel
lemma W0:V gr ds 9:=g2 (c0 fs (N (E mQ)) (b3 (a9 (N pO) (H (G kX))) (I (Z (N sD) D0) a3) (H (E r7))) (b9 (O sA) (c0 fr (N tG) (b3 (a9 (N pO) (E (G kX))) (I (b5 (N (E pT)) U5) a3) (E (E r7))) (b9 (N tM) (c0 fq (O (E mQ)) (b3 (a9 (N pO) (G (F kX))) (I Wu a3) (F (G r8))) (b9 (O tM) (b3 (a9 (N pO) (H (F kX))) (I V8 (I (a7 4091 J2) (I G3 (I D8 (I V9 a3))))) nR)))))))
lemma Dp:V gr dy 9:=Z (O (G qP)) W0
lemma Ww:V lg eo 7:=Z (N (G qP)) G5
lemma W1:V lg dr 6:=Z (O (F qP)) Y9
lemma J3:V jk dr 8:=g2 (c0 fu (O sZ) (b3 (O (G lW)) (I (b5 (N sY) P9) (I (b5 (N sY) V0) (I Ww a3))) (F (F r8))) (b9 (N (F qP)) (b3 (N (G lW)) (I V0 (I W1 (I P9 a3))) (H (F r8)))))
lemma Dq:V nn dr 6:=Z (O (H qP)) p0
lemma Dr:V mw dr 6:=Z (N (H qP)) s1
lemma z7:d0 pe 5:=d6 (Z (O (E qP)) (b4 p6))
lemma Ds:V it dr 9:=d8 (O (F lW)) (I J3 (I Dq (I Dr (I (a7 4094 z7) (I (a7 4094 I8) a3))))) (E (F r8))
lemma Dt:V ji dt 9:=Z (N (E qP)) Ds
lemma Du:V ji dy 9:=Z (O (G pR)) Dt
lemma Dv:V jj dy 6:=Z (N (G pR)) G3
lemma z8:d0 ku 5:=d6 (Z (O (F pR)) (b4 D9))
lemma O0:V rl ds 5:=d8 (N (F lW)) a3 (G (H r8))
lemma Dw:V ug ds 7:=d8 (O (H lW)) (I O0 a3) (F (H r8))
lemma J4:V mv ds 7:=Z (N (F pR)) Dw
lemma Dx:V nd dv 7:=Z (O (H pR)) J4
lemma F5:d0 nd 6:=m2 (N (H lW)) (I z8 a3) (E (H r8))
lemma nS:a4 jn wv xr gp gu 0x218a28a2 8 [ft,fr,fs] Nk a5=true:=by decide +kernel
lemma Dy:d0 jn 8:=d6 (g2 (c0 ft (N sI) (b3 (a9 (O mH) (E (F kX))) (I (a7 4079 z8) (I (a7 4079 J2) (I (a7 4079 z7) (I (a7 4079 J1) (I Dx a3))))) (H (H r8))) (b9 (O tT) (c0 fs (O tA) (b3 (a9 (O mH) (G (H kX))) (I Ft (I (a7 2047 J2) (I (a7 2047 z7) (I (a7 2047 J1) (I (a7 2047 F5) a3))))) (G (E r8))) (b9 (N tA) (c0 fr (N sG) (b3 (a9 (O mH) (F (H kX))) (I (a7 3583 z8) (I (a7 3583 J2) (I (a7 3583 z7) (I Wq (I (a7 3583 F5) a3))))) (F (E r8))) (b9 (N (H pR)) (b3 (a9 (O mH) (H (H kX))) (I (b4 z8) (I (b4 J2) (I (b4 z7) (I (b4 J1) (I (b4 F5) a3))))) nS))))))))
lemma W2:d0 ud 8:=d6 (Z (O (G qX)) (b4 Dy))
lemma Dz:d0 wd 8:=d6 (Z (N (G qX)) (b4 W2))
lemma Wx:V od ee 8:=Z (N (F qX)) N9
lemma Ea:V yi dv 6:=Z (N (H qX)) G0
lemma J5:V tk dv 4:=Z (N (E qX)) P6
lemma W3:V kg dv 9:=d8 (a9 (O pU) (F (E kX))) (I (Z (O (H qX)) s1) (I Ea (I (Z (O (E qX)) s1) (I (d8 (O (E lW)) (I J5 (I (a7 4079 u7) a3)) (G (G r9))) a3)))) (F (G r9))
lemma Eb:V xx en 8:=Z (O (F pV)) bS
lemma J6:V jo dt 6:=Z (N (F pV)) G3
lemma J7:V xd dt 6:=Z (O (H pV)) J6
lemma Wy:V xg dt 6:=Z (N (H pV)) J6
lemma Wz:V 3728256 dt 6:=Z (N (E pV)) p0
lemma W4:V ab7 dt 4:=Z (O (G qQ)) s0
lemma Ec:V vj dt 9:=d8 (N (E lW)) (I J7 (I Wy (I (Z (O (E pV)) p0) (I Wz (I W4 (I (a7 4087 p6) a3)))))) (G (F r9))
lemma W5:V 15445690 dt 9:=Z (N (G qQ)) Ec
lemma Xa:d0 re 7:=d6 (Z (O (F qQ)) (b4 F1))
lemma Xb:d0 ii 8:=m2 (a9 (N pU) (F (G kY))) (I t8 (I Cl (I z8 (I F5 a3)))) (H (F r9))
lemma Ed:V yh ds 4:=Z (N (F qQ)) P6
lemma W6:d0 rv 5:=d6 (Z (O (H qQ)) (b4 u7))
lemma O1:d0 tj 6:=m2 (O (G lX)) (I W6 a3) (E (F r9))
lemma Xc:V kg ds 8:=g2 (c0 fr (N tG) (b3 (a9 (O pU) (E (G kY))) (I (b5 (O sX) Ed) (I (b5 (O sX) P7) (I (a7 3579 O1) (I (d8 (a9 (N qL) (H (G kY))) a3 (G (H r9))) a3)))) (F (H r9))) (b9 (O tF) (b3 (a9 (O pU) (G (F kY))) (I Ed (I P7 (I (a7 4091 O1) a3))) (H (H r9)))))
lemma Xd:V oc ds 8:=Z (N (H qQ)) Xc
lemma nT:a4 gm ks lw fy ig 0x8618a2 10 [63,4032,gf,fz,ft] Ny dy=true:=by decide +kernel
lemma nU:a4 ii rd su ga im ab9 9 [fu,fr,fq,fs] Og dr=true:=by decide +kernel
lemma Ee:V ii dr 9:=g2 (c0 fs (N sW) (o9 [] (b5 (O (F qC)) U4)) (b9 (O sA) (c0 fq (O tK) (b3 (a9 (N pU) (H (H kY))) (I Eb a3) (E (E r9))) (b9 (N tB) (c0 fu (O sZ) (b3 (a9 (N pU) (E (H kY))) (I (Z (N (F qC)) G4) a3) (G (G t0))) (b9 (O tB) (c0 fr (O (E qC)) (b3 (a9 (N pU) (G (E kY))) (I (Z (O (H qC)) D0) a3) (F (G t0))) (b9 (N (E qC)) (b3 (a9 (N pU) (F (E kY))) (I (a7 4094 D9) (I s1 (I (Z (N (H qC)) p0) a3))) nU)))))))))
lemma Ef:d0 th 7:=d6 (Z (N (F pJ)) (b4 t8))
lemma Xe:d0 ju 5:=d6 (Z (O (H pJ)) (b4 G1))
lemma F6:d0 nh 8:=m2 (N (G lX)) (I G1 (I Xe (I u7 (I z5 (I t8 a3))))) (E (G t0))
lemma W7:d0 wx 8:=d6 (Z (N (H pJ)) (b4 F6))
lemma Xf:d0 rc 8:=d6 (Z (O (E pJ)) (b4 W7))
lemma Xg:d0 af0 6:=d6 (Z (N (E pJ)) (b4 Dg))
lemma nV:a4 gm ks lw fy jh 0x238e49218a2 10 [63,4032,gf,fz,ft,fq] Oj ea=true:=by decide +kernel
lemma Xh:d0 xg 5:=d6 (Z (N (F qR)) (b4 p6))
lemma nW:a4 iz ux uk ga im 0x22923 9 [4032,gf,fz,fv] Oo du=true:=by decide +kernel
lemma Xi:V iz du 9:=g2 (c0 fv (O (E pK)) (b3 (a9 (O pG) (G (G kZ))) (I (Z (O (F qR)) Fl) a3) (G (F t0))) (b9 (O sH) (c0 gf (O (H pK)) (b3 (a9 (O pG) (F (G kZ))) (I (b5 (O rY) Fq) (I (b5 (N rY) F0) (I (a7 3963 Xh) a3))) (F (F t0))) (b9 (N (H pK)) (c0 fz (O (F pK)) (b3 (a9 (O pG) (H (G kZ))) (I (b5 (N (H qR)) Wy) (I (b5 (N (H qR)) Wz) (I (b5 (O (F qO)) (Z (O (H qR)) Vs)) a3))) (H (F t0))) (b9 (N (F pK)) (c0 4032 (O (G pK)) (b3 (a9 (O pG) (E (G kZ))) (I (Z (O (E qR)) G5) a3) (E (F t0))) (b9 (N (G pK)) (b3 (a9 (O pG) (G (F kZ))) (I (a7 3967 Xh) (I Fq (I (Z (N (E qR)) Z3) a3))) nW)))))))))
lemma Xj:V ke du 6:=Z (N (G qY)) p0
lemma Xk:V nh du 9:=d8 (O (F lX)) (I (Z (O (G qY)) E1) (I Xj (I (Z (O (F qY)) p0) (I Vu (I (a7 3967 A0) a3))))) (F (H t0))
lemma Xl:V ou du 9:=Z (N (F qY)) Xk
lemma Eg:V kg du 9:=Z (N (H qY)) W3
lemma Xm:V ng ee 6:=d8 (N (F lX)) a3 (E (H t0))
lemma W8:V wy dv 4:=Z (O (G mK)) x6
lemma nX:a4 ii rd su ga ie 0x8e4921863 9 [fu,fr,fq,fs] Ox dv=true:=by decide +kernel
lemma Xn:V ii dv 9:=g2 (c0 fs (O tU) (o9 [] (b5 (O sD) U4)) (b9 (O sA) (c0 fq (N sR) (b3 (a9 (N pU) (E (F kZ))) (I (b5 (N tO) J5) (I (Z (N (E qY)) Xm) (I (b5 (N tO) Dx) a3))) (G (E t0))) (b9 (N tB) (c0 fr (N sB) (b3 (a9 (N pU) (G (H kZ))) (I Dk a3) (F (E t0))) (b9 (O sR) (c0 fu (O tL) (b3 (a9 (N pU) (F (H kZ))) (I Wa a3) (H (E t0))) (b9 (N (G mK)) (b3 (a9 (N pU) (H (H kZ))) (I (a7 4079 F9) (I Dx (I (a7 4079 t8) (I W8 (I J5 (I (a7 4079 A0) a3)))))) nX)))))))))
lemma nY:a4 gm ks lw fy ie 0x863924923 10 [fz,ft,fu,fr,fq,fs] Pa ds=true:=by decide +kernel
lemma nZ:a4 gm ks lw fy mi 0x8e49249228a28a3 10 [63,gf,fz,ft,fu,fr,fq,fs] Pc a5=true:=by decide +kernel
lemma Eh:d0 gm 10:=d6 (g2 (c0 fq (N tC) (c0 4032 (N (E pN)) (b3 (a9 (N mH) (E (H kX))) (I (Z (O (F qX)) D0) a3) (H (E r8))) (b9 (O (G qC)) (c0 gf (N (H pN)) (b3 (a9 (N mH) (G (E kX))) (I Wx a3) (E (E r8))) (b9 (O (E pN)) (c0 ft (N (F pN)) (b3 (a9 (N mH) (H (E kX))) (I (b5 (N tO) (Z (O tO) W3)) a3) (H (G r9))) (b9 (O (H pN)) (c0 63 (N (G pN)) (b3 (a9 (N mH) (E (E kX))) (I Eb a3) (E (G r9))) (b9 (O (F pN)) (c0 fz (N (E qQ)) (b3 (a9 (N mH) (G (G kY))) (I (b5 (O rX) W5) a3) (F (F r9))) (b9 (O (G pN)) (b3 (a9 (N mH) (F (F kY))) (I (a7 3071 F1) (I (a7 3071 Xa) (I (a7 3071 Xb) (I (Z (O (E qQ)) Xd) a3)))) nT))))))))))) (b9 (O sE) (c0 fr (N sG) (c0 fz (O (G qR)) (b3 (a9 (N mH) (H (F kY))) (I (b5 (O tV) W5) a3) (E (H r9))) (b9 (N (G qR)) (c0 ft (O (E qZ)) (b3 (a9 (N mH) (E (F kY))) (I Dk a3) (G (E r9))) (b9 (N (E qZ)) (c0 gf (O (H qZ)) (b3 (a9 (N mH) (G (H kY))) (I N9 a3) (F (E r9))) (b9 (N (H qZ)) (c0 4032 (O (F qZ)) (b3 (a9 (N mH) (F (H kY))) (I (Z (N (G qC)) D0) a3) (H (E r9))) (b9 (N (F qZ)) (c0 63 (O (G qZ)) (b3 (a9 (N mH) (H (E kY))) (I (b5 (O (F pJ)) Ee) a3) (H (G t0))) (b9 (N (G qZ)) (b3 (a9 (N mH) (E (E kY))) (I (a7 3583 Ef) (I (a7 3583 t8) (I (a7 3583 Xf) (I (a7 3583 A0) (I (a7 3583 D9) (I (a7 3583 F5) (I (a7 3583 Xg) a3))))))) nV))))))))))) (b9 (O sO) (c0 fs (O tA) (b3 (a9 (N mH) (F (F kZ))) (I U4 (I (Z (N (E pK)) Xi) a3)) (G (H t0))) (b9 (O tC) (c0 fu (N sP) (b3 (a9 (N mH) (H (F kZ))) (I (Z (O (H qY)) Xl) (I (Z (O (E qY)) Eg) a3)) (H (H t0))) (b9 (N (G mK)) (c0 ft (N sI) (b3 (a9 (N mH) (E (H kZ))) (I Xn a3) (E (E t0))) (b9 (N (G pM)) (c0 fz (N sS) (b3 (a9 (N mH) (G (E kZ))) (I W5 a3) (G (G q2))) (b9 (O (G pM)) (c0 gf (N sL) (b3 (a9 (N mH) (F (E kZ))) (I g9 (I (a7 4091 z8) (I (a7 4091 D2) (I (a7 4091 D9) (I K2 (I Xd a3)))))) nY) (b9 (O sS) (c0 63 (N sK) (b3 (a9 (N mH) (H (E kZ))) (I Ee a3) (F (G q2))) (b9 (N (H mK)) (b3 (a9 (N mH) (E (E kZ))) (I (b4 F5) (I (b4 Xa) (I (b4 Ef) (I (b4 t8) (I (b4 F1) (I (b4 W6) (I (b4 z8) (I (b4 D2) (I (b4 (d6 (Z (O (H mK)) (b4 u7)))) (I (b4 Xg) a3)))))))))) nZ))))))))))))))))))
lemma O2:V jy dy 9:=Z (O (H pM)) V7
lemma Xo:V lq dy 6:=Z (N (H pM)) G0
lemma O3:d0 ov 7:=d6 (Z (O (E pM)) (b4 F1))
lemma Ei:d0 np 8:=d6 (g2 (c0 gf (N sL) (b3 (O (H lX)) (I (a7 4091 O3) (I J4 (I (a7 4091 O1) (I Dw a3)))) (H (G q2))) (b9 (N (E pM)) (b3 (N (H lX)) (I (b4 O3) (I (b4 O1) a3)) (E (G q2))))))
lemma W9:d0 uj 5:=d6 (Z (O (G mD)) (b4 p6))
lemma O4:V nr ds 7:=Z (N (G mD)) F4
lemma Xp:V jy ea 9:=Z (N (H mD)) N8
lemma Xq:V nr eb 8:=Z (O (E mD)) y9
lemma Ej:V wj eb 8:=Z (N (E mD)) Z6
lemma J8:V mj dy 8:=Z (O (G rA)) J3
lemma X0:V mu du 8:=Z (N (G rA)) J8
lemma Xr:d0 la 8:=d6 (Z (O (H rA)) (b4 Xb))
lemma oA:a4 gw mz mx fy jh 0x239658628a2 10 [ft,fu,fw,fr,fq] Pl ds=true:=by decide +kernel
lemma X1:V mu ec 8:=Z (N (H rA)) D4
lemma Xs:V jy dr 9:=Z (O (E rA)) I9
lemma Xt:d0 zv 8:=d6 (Z (N (E rA)) (b4 Dy))
lemma Ek:d0 lq 5:=m2 (O (E lX)) a3 (F (E q2))
lemma El:d0 nq 5:=d6 (Z (O (G pW)) (b4 B0))
lemma X2:d0 mw 5:=m2 (N (E lX)) a3 (H (E q2))
lemma D7:d0 js 5:=d6 (Z (N (G pW)) (b4 p6))
lemma Xu:d0 aa2 5:=d6 (Z (O (F pW)) (b4 B0))
lemma oB:a4 gw mz mx fy ob 0x24924924924861862 10 [63,4032,gf,ft,fv,fu,fw,fr,fq] Pr a5=true:=by decide +kernel
lemma Em:d0 gw 10:=d6 (g2 (c0 fq (N tC) (c0 gf (N (H pN)) (b3 (a9 (N pG) (G (G lA))) (I (b5 (O rW) O2) (I (b5 (O rW) Xo) (I (a7 3067 Ei) (I (a7 3067 W9) (I (b5 (N rW) O4) (I (b5 (N rW) P2) (I (b5 (N rW) D8) a3))))))) (G (F q2))) (b9 (N (E pM)) (b3 (a9 (N pG) (F (G lA))) (I O2 (I Xo (I (a7 3071 Ei) (I (a7 3071 W9) a3)))) (F (F q2))))) (b9 (O sE) (c0 fr (N sG) (b3 (a9 (N pG) (H (G lA))) (I (Z (O (H mD)) Xn) (I Xp a3)) (H (F q2))) (b9 (O sO) (c0 fw (N sQ) (b3 (a9 (N pG) (E (G lA))) (I Xq (I Ej a3)) (E (F q2))) (b9 (O tI) (c0 fu (N sP) (b3 (a9 (N pG) (G (F lA))) (I X0 (I (Z (O (F rA)) Ee) a3)) (G (H q2))) (b9 (N (G qH)) (c0 ft (N sI) (b3 (a9 (N pG) (F (F lA))) (I (Z (N (F rA)) O2) a3) (F (H q2))) (b9 (O (G qH)) (c0 gf (N sL) (b3 (a9 (N pG) (H (F lA))) (I J4 (I Dw (I O4 (I (a7 4091 Xr) (I D8 (I E0 (I (a7 4091 O1) a3))))))) oA) (b9 (N (E pW)) (c0 4032 (N tP) (b3 (a9 (N pG) (E (F lA))) (I X1 a3) (H (H q2))) (b9 (O (E pW)) (c0 63 (N sK) (b3 (a9 (N pG) (G (H lA))) (I Xs a3) (E (H q2))) (b9 (O tP) (c0 fv (N rZ) (b3 (a9 (N pG) (F (H lA))) (I Vl a3) (G (E q2))) (b9 (N (F pW)) (b3 (a9 (N pG) (H (H lA))) (I (b4 O3) (I (b4 Ei) (I (b4 Xr) (I (b4 Xt) (I (b4 Ek) (I (b4 El) (I (b4 X2) (I (b4 D7) (I (b4 Xu) (I (b4 W6) (I (b4 W9) a3))))))))))) oB))))))))))))))))))))
lemma Xv:V ji ev 10:=d8 (O (G lY)) (I (b5 (O tV) J7) (I Wn (I (Z (O (F qH)) Y8) a3))) (E (E q2))
lemma Xw:V jy fc 10:=Z (N (F qH)) Xv
lemma Xx:V sj er 8:=Z (O (H qH)) Z7
lemma oC:a4 io s4 so gp ie 0x9638e1921 10 [] Pu er=true:=by decide +kernel
lemma Xy:V io er 10:=d8 (a9 (N qB) (G (E lA))) (I (b5 (N tO) N5) (I (a7 3055 z7) (I Xx (I (b5 (O (E qH)) V3) (I (b5 (O (E qH)) G0) (I (b5 (N tO) (Z (N (H qH)) D8)) a3)))))) oC
lemma oD:a4 lf 13036945410 3324772365 il ig 0x8e38a2 10 [] Px eg=true:=by decide +kernel
lemma J9:V lf eg 10:=d8 (N (G lY)) (I (Z (O (G qI)) x7) (I x7 (I (b5 (N (G qI)) Cy) (I (b5 (N (G qI)) W1) a3)))) oD
lemma Xz:V oq fa 10:=Z (O (F qI)) J9
lemma Ya:V nm ee 9:=d8 (O (F lY)) (I Xm (I (b5 (N rW) P2) (I (b5 (O rW) (Z (N (F qI)) O4)) (I (b5 (N rW) O4) (I (a7 3067 W9) a3))))) (G (F q3))
lemma F7:d0 pn 5:=d6 (Z (O (E qI)) (b4 D2))
lemma O5:d0 tw 5:=d6 (Z (N (E qI)) (b4 p6))
lemma oE:a4 jr uy ul il gu 0x238e38a2 9 [fu,fr,fq] Qd dr=true:=by decide +kernel
lemma X3:V tv ds 9:=Z (N (G rB)) (g2 (c0 fq (O tK) (b3 (a9 (N mO) (G (G lB))) (I (Z (O (H qI)) G5) a3) (F (F q3))) (b9 (O sE) (c0 fr (O (E qC)) (b3 (a9 (N mO) (F (G lB))) (I (b5 (O (F pJ)) W1) (I (b5 (O (F pJ)) Dq) (I (b5 (N (H qI)) Y9) a3))) (H (F q3))) (b9 (O sO) (c0 fu (O sZ) (b3 (a9 (N mO) (H (G lB))) (I Ww a3) (E (F q3))) (b9 (O (G rB)) (b3 (a9 (N mO) (E (G lB))) (I Dq (I W1 (I (a7 4094 D7) (I (a7 4094 F7) (I (a7 4094 O5) a3))))) oE))))))))
lemma O6:V ve ds 7:=Z (O (F rB)) F4
lemma En:V oh ee 11:=d8 (N (F lY)) (I Wu (I Wx (I Ya (I (b5 (N rW) X3) (I (b5 (N rW) g9) (I (b5 (N rW) O6) (I (b5 (N rW) P8) (I (b5 (N rW) P2) a3)))))))) (G (H q3))
lemma X4:V it dw 9:=Z (O (H rB)) I9
lemma X5:V it dy 9:=Z (N (H rB)) X4
lemma Yb:V jr ec 8:=d8 (a9 (N mO) (F (F lB))) (I (Z (O (E rB)) p0) (I (a7 4093 D7) (I (a7 4093 F7) (I (a7 4093 O5) a3)))) (H (H q3))
lemma Eo:V vu dy 8:=Z (N (E rB)) Yb
lemma O7:V jq dz 7:=Z (N (G rC)) V8
lemma Yc:V ry ds 7:=Z (O (H rC)) F4
lemma oF:a4 kc wm xq kq im 0x21922 9 [fu,fw,fr] Qk ds=true:=by decide +kernel
lemma Ep:V kc ds 9:=g2 (c0 fw (N tH) (b3 (a9 (O qS) (H (F lB))) (I bM a3) (E (H q3))) (b9 (N (E rC)) (c0 fu (N (E pI)) (b3 (a9 (O qS) (E (F lB))) (I Vh a3) (G (E q3))) (b9 (O (E rC)) (c0 fr (N tG) (b3 (a9 (O qS) (G (H lB))) (I (Z (N (F rC)) N9) a3) (F (E q3))) (b9 (N (H rC)) (b3 (a9 (O qS) (F (H lB))) (I F0 (I E0 (I Yc a3))) oF)))))))
lemma X6:d0 lf 8:=d6 (Z (N (F pX)) (b4 I5))
lemma Yd:d0 zk 8:=d6 (Z (O (H pX)) (b4 I5))
lemma oG:a4 jp ut ub gk ie 0x8618a4965 10 [63,fz,ft,fv] Qp dz=true:=by decide +kernel
lemma Ye:V jp dz 10:=g2 (c0 fv (N tJ) (b3 (a9 (N qS) (H (H lB))) (I Z1 a3) (H (E q3))) (b9 (O sH) (c0 ft (N tS) (b3 (a9 (N qS) (E (H lB))) (I (b5 (O sN) Cs) a3) (E (E q3))) (b9 (O rZ) (c0 fz (N (E pX)) (b3 (a9 (N qS) (G (E lB))) (I (Z (O (F pX)) Z1) a3) (G (G q4))) (b9 (O sT) (c0 63 (N (H pX)) (b3 (a9 (N qS) (F (E lB))) (I x7 a3) (F (G q4))) (b9 (O (E pX)) (b3 (a9 (N qS) (H (E lB))) (I N7 (I Vt (I (a7 4031 z6) (I O7 (I (a7 4031 X6) (I (a7 4031 Yd) a3)))))) oG)))))))))
lemma X7:d0 ty 8:=d6 (Z (O (F mX)) (b4 Db))
lemma Yf:d0 gv 8:=d6 (Z (N (F mX)) (b4 X7))
lemma oH:a4 gj ko kl gb rt ag1 12 [63,4032,fz,ft,fv] Qq dy=true:=by decide +kernel
lemma X8:V gj dy 12:=g2 (c0 fv (O (E mX)) (b3 (a9 (O mO) (E (H lA))) (I Xw a3) (G (G q3))) (b9 (O sH) (c0 ft (N (F pN)) (b3 (a9 (O mO) (F (E lA))) (I Xy a3) (F (G q3))) (b9 (O rZ) (c0 fz (N (E qQ)) (b3 (a9 (O mO) (H (E lA))) (I (Z (N (E qH)) Xw) a3) (H (G q3))) (b9 (O sT) (c0 4032 (N (E pN)) (b3 (a9 (O mO) (E (E lA))) (I Xz a3) (E (G q3))) (b9 (N tQ) (c0 63 (N (G pN)) (b3 (a9 (O mO) (G (F lB))) (I (Z (N (F rB)) En) a3) (F (H q3))) (b9 (O tQ) (b3 (a9 (O mO) (E (E lB))) (I (a7 3071 X2) (I X5 (I O2 (I G0 (I V3 (I J8 (I Eo (I (Z (O (G rC)) O4) (I (Z (O (F rC)) O7) (I (Z (O (G pX)) Ep) (I (Z (N (G pX)) X5) (I (Z (N sT) Ye) (I (a7 3071 Yf) a3))))))))))))) oH)))))))))))
lemma Eq:V it dv 9:=Z (O (F rD)) V7
lemma Er:d0 we 7:=d6 (Z (N (F rD)) (b4 D6))
lemma Yg:V sk dv 9:=Z (O (H rD)) Dm
lemma Es:d0 xy 7:=d6 (Z (N (H rD)) (b4 D5))
lemma Yh:V ix dv 9:=Z (O (E rD)) Wi
lemma oI:a4 gv vi tx ga im 0x23924 9 [fu,fr,fq,fs] Rc dv=true:=by decide +kernel
lemma Yi:V gv dv 9:=g2 (c0 fs (O tU) (b3 (a9 (N qD) (H (F lC))) (I (Z (N (E rD)) Z7) a3) (H (H q4))) (b9 (O sA) (c0 fq (N sR) (b3 (a9 (N qD) (E (F lC))) (I Xx a3) (E (H q4))) (b9 (N tB) (c0 fr (N sB) (o9 [fq,fs] (b5 (N (E mW)) Vi)) (b9 (O sR) (c0 fu (O tL) (o9 [fr,fq,fs] (b5 (N tE) (Z (O (G rE)) (d8 (a9 (O qA) (G (H lC))) (I Z6 a3) (G (E q4)))))) (b9 (N (G mK)) (b3 (a9 (N qD) (F (H lC))) (I W8 (I J5 (I (Z (N (G rE)) O0) a3))) oI)))))))))
lemma F8:V md ds 8:=Z (O (F rE)) J3
lemma Et:V rg eb 8:=Z (N (F rE)) F8
lemma oJ:a4 iq s3 sl gi lh 0x8618e19a69a68e5862 11 [fu,fw,fr,fq,fs] Re dv=true:=by decide +kernel
lemma O8:V iq dv 11:=g2 (c0 fs (O tU) (o9 [] (d8 (a9 (O qD) (H (G lC))) (I Ws a3) (G (F q4)))) (b9 (O sA) (c0 fr (N sB) (b3 (a9 (O qD) (E (G lC))) (I Wr a3) (F (F q4))) (b9 (N tM) (c0 fu (O tL) (b3 (a9 (O qD) (G (F lC))) (I (Z (N (G rD)) (d8 (N (H lY)) (I D0 (I (Z (O (G rD)) P4) (I (b5 (N tE) Cn) (I (d8 (O (H lY)) (I (b5 (N tE) Xj) (I (b5 (N sJ) P3) a3)) (H (F q4))) (I (b5 (N sJ) P3) a3))))) (E (F q4)))) a3) (G (H q4))) (b9 (O (E rE)) (c0 fq (N sR) (b3 (a9 (O qD) (F (F lC))) (I Xy a3) (F (H q4))) (b9 (N (H rE)) (c0 fw (O (G pQ)) (b3 (a9 (O qD) (H (H lC))) (I (b5 (O sC) N5) (I (b5 (O sC) Eq) (I (a7 3823 z7) (I (a7 3823 Er) (I (b5 (O sC) F2) (I (b5 (O sC) J5) (I (b5 (O sC) z4) (I (b5 (O sC) W8) (I (b5 (O sC) Yg) (I (a7 3823 Es) (I (b5 (O sC) Yh) (I (b5 (O sC) Yi) (I (b5 (N sC) Et) a3))))))))))))) (F (E q4))) (b9 (O (H rE)) (b3 (a9 (O qD) (E (H lC))) (I N5 (I Eq (I (a7 4079 z7) (I (a7 4079 Er) (I F2 (I J5 (I z4 (I W8 (I Yg (I (a7 4079 Es) (I Yh (I Yi a3)))))))))))) oJ)))))))))))
lemma Yj:V lp ea 11:=Z (N (E rE)) O8
lemma Yk:V sq ea 11:=Z (O (G rF)) O8
lemma Eu:V ms dt 8:=Z (N (G rF)) F8
lemma X9:V ph dt 8:=Z (O (F rF)) Eu
lemma Y0:V nf dt 6:=Z (N (F rF)) g9
lemma Y1:V gr dt 9:=d8 (a9 (N pO) (F (E lC))) (I F3 (I J6 (I Y0 a3))) (E (E q4))
lemma Yl:V ji et 10:=d8 (O (E lY)) (I Wo (I (b5 (N rX) Dv) (I (b5 (O rX) J7) (I (b5 (O rX) W4) a3)))) (G (G q5))
lemma Y2:V ku dt 6:=Z (O (H rF)) J6
lemma Ev:V jn dt 9:=d8 (a9 (O mH) (H (E lC))) (I U6 (I Y2 (I J7 (I J0 (I Y0 a3))))) (F (G q5))
lemma oK:a4 og aa5 yy fy lh 0x9a69249248618618a2 11 [fq] Rk dt=true:=by decide +kernel
lemma Ym:V og dt 11:=g2 (c0 fq (N tN) (b3 (N (E lY)) (I (b5 (O rX) X9) (I (b5 (O rX) F3) (I (b5 (O rX) Y1) (I (b5 (O rX) Dn) (I Yl (I (b5 (O rX) Ev) (I (b5 (O rX) Y0) (I (b5 (O rX) U6) (I (b5 (O rX) Y2) (I (b5 (O rX) J7) (I (b5 (O rX) Fv) (I (b5 (O rX) W4) a3)))))))))))) (H (G q5))) (b9 (O sE) (b3 (O (G lZ)) (I X9 (I F3 (I Y1 (I Dn (I Dt (I Ev (I Y0 (I U6 (I Y2 (I J7 (I Fv (I W4 a3)))))))))))) oK)))
lemma Ew:d0 ky 6:=m2 (N (G lZ)) (I V4 a3) (E (G q5))
lemma Yn:V ji eb 9:=Z (N (G rG)) X5
lemma Yo:V yv fe 10:=Z (N (F rG)) J9
lemma Yp:V oq fd 10:=Z (O (H rG)) J9
lemma O9:d0 mb 5:=d6 (Z (N (H rG)) (b4 A9))
lemma Yq:V ol ds 9:=Z (O (E rG)) I9
lemma Yr:V tf ds 9:=Z (N (E rG)) I9
lemma Ys:V vs ds 10:=d8 (O (H lZ)) (I (Z (O (G rH)) Cm) (I (a7 4091 A9) (I g9 (I J4 (I (Z (N (G rH)) Ep) (I (d8 (N (F lZ)) (I P8 (I O0 (I (a7 4091 D2) a3))) (F (H q5))) a3)))))) (H (H q5))
lemma Yt:V wc ds 10:=d8 (N (H lZ)) (I V9 (I J4 (I O6 (I (Z (O (F rH)) Ep) a3)))) (E (H q5))
lemma Ex:V pm dr 8:=Z (O (H rH)) F8
lemma Yu:V gv dr 9:=g2 (c0 fq (O tK) (b3 (a9 (N qD) (H (F lD))) (I (b5 (O sM) Ex) (I (b5 (O sM) Dr) (I (b5 (O sM) s1) (I Eb a3)))) (E (E q5))) (b9 (O sE) (b3 (a9 (N qD) (E (F lD))) (I Ex (I Dr (I s1 a3))) (G (G q6)))))
lemma Yv:V pp du 9:=Z (N (H rH)) Yu
lemma oL:a4 gz nx nt gi ie 0x925961862 10 [gn,fu,fw,fr,fq] Sa ds=true:=by decide +kernel
lemma Yw:V pf ds 10:=Z (O (G rI)) (g2 (c0 fq (O (E mQ)) (b3 (a9 (N pP) (E (G lD))) (I (Z (N (F rH)) Ya) a3) (G (E q5))) (b9 (O sE) (c0 fr (N tG) (b3 (a9 (N pP) (G (F lD))) (I Z7 a3) (F (E q5))) (b9 (O sO) (c0 fw (N tH) (b3 (a9 (N pP) (F (F lD))) (I Fm a3) (H (E q5))) (b9 (O tI) (c0 gn (N (H pI)) (o9 [fw,fr,fq] (b5 (N (H pL)) De)) (b9 (N (E rH)) (c0 fu (N (E pI)) (b3 (a9 (N pP) (G (H lD))) (I (b5 (O rY) Yv) a3) (F (G q6))) (b9 (O (E rH)) (b3 (a9 (N pP) (F (H lD))) (I J4 (I (a7 4091 Da) (I (a7 4091 Db) (I E0 (I Ed (I O0 a3)))))) oL))))))))))))
lemma oM:a4 gl lr ln gq lv ad8 12 [fq] Sc ds=true:=by decide +kernel
lemma Ey:V gl ds 12:=g2 (c0 fq (O (E mQ)) (b3 (a9 (O mG) (H (H lD))) (I (b5 (N rW) W0) (I (a7 3067 O9) (I (b5 (N rW) V9) (I (b5 (N rW) F0) (I (b5 (N rW) K2) (I (b5 (N rW) P8) (I (b5 (N rW) g9) (I (b5 (N rW) F8) (I (b5 (N rW) O6) (I (b5 (N rW) Yq) (I (b5 (N rW) Yr) (I (b5 (N rW) Ys) (I (b5 (N rW) Yt) (I (b5 (N rW) X3) (I (b5 (N rW) Yw) (I En a3)))))))))))))))) (H (G q6))) (b9 (O sE) (b3 (a9 (O mG) (E (H lD))) (I W0 (I (a7 4091 O9) (I V9 (I F0 (I K2 (I P8 (I g9 (I F8 (I O6 (I Yq (I Yr (I Ys (I Yt (I X3 (I Yw a3))))))))))))))) oM)))
lemma Ez:V vy du 4:=Z (O (F rI)) z9
lemma Fa:V rj du 8:=Z (N (F rI)) D4
lemma Fb:V tg du 8:=Z (O (H rI)) J3
lemma Yx:V ng du 6:=Z (N (H rI)) E1
lemma Yy:V sr du 8:=Z (N (E rI)) J8
lemma Yz:V md du 8:=Z (O (G pY)) y9
lemma Za:V gl du 12:=g2 (c0 fv (O (E pK)) (b3 (a9 (O mG) (G (G lD))) (I Yo a3) (H (F q5))) (b9 (O sH) (c0 ft (N tW) (b3 (a9 (O mG) (F (G lD))) (I bK a3) (E (F q5))) (b9 (O rZ) (c0 fz (O (F pK)) (b3 (a9 (O mG) (H (G lD))) (I Yp a3) (G (H q5))) (b9 (O sT) (c0 gf (O (H pK)) (o9 [fz,ft,fv] (b5 (N rY) Ey)) (b9 (O tW) (c0 4032 (O (G pK)) (b3 (a9 (O mG) (G (E lD))) (I (Z (N (G rI)) bI) a3) (E (G q6))) (b9 (N (G pY)) (b3 (a9 (O mG) (F (E lD))) (I Ez (I Fa (I Fb (I Xi (I (a7 3967 O9) (I Fr (I Yx (I (Z (O (E rI)) y9) (I Yy (I Yz a3)))))))))) (G (F q6)))))))))))))
lemma Zb:V af3 ec 4:=Z (N (E pY)) Z0
lemma oN:a4 yn 9537847442 53727465000 gk kh 0x259248a68e38e6 11 [] Sj ek=true:=by decide +kernel
lemma oO:a4 ae0 831594624 105798976 gk ip 0x9269a68e48e3 11 [] Sl ef=true:=by decide +kernel
lemma Y3:d0 xh 8:=d6 (Z (N (E pZ)) (b4 U9))
lemma Fc:V oo du 8:=Z (O (G rJ)) J8
lemma oP:a4 gj ko kl gb kh 0x258e68e38e38e3 12 [63,4032,fz,ft,fv] Sn du=true:=by decide +kernel
lemma Zc:V gj du 12:=g2 (c0 fv (O (E pK)) (b3 (a9 (O mO) (H (E lD))) (I Yo a3) (F (F q6))) (b9 (O sH) (c0 ft (N tW) (b3 (a9 (O mO) (E (E lD))) (I (b5 (N sJ) O8) a3) (H (F q6))) (b9 (O rZ) (c0 fz (O (F pK)) (b3 (a9 (O mO) (G (G lE))) (I Yp a3) (E (F q6))) (b9 (O sT) (c0 4032 (O (G pK)) (b3 (a9 (O mO) (F (G lE))) (I (d8 (N (E lZ)) (I (b5 (O tR) Ez) (I (Z (O (H pY)) G4) (I (Z (N (H pY)) G4) (I (Z (O (E pY)) G5) (I (b5 (O (F pZ)) Zb) (I (d8 (O (E lZ)) (I (a7 3965 D7) (I (a7 3965 D3) (I (b5 (O tR) Ez) a3))) (G (H q6))) (I (b5 (O tR) Di) (I (b5 (O tR) (Z (N tR) Y9)) (I (a7 3965 W6) a3))))))))) oN) a3) (F (H q6))) (b9 (N tQ) (c0 63 (N (G rJ)) (b3 (a9 (O mO) (H (G lE))) (I (Z (O (E pZ)) (d8 (O (G mA)) (I G4 (I (Z (N (F pZ)) G4) (I (b5 (O rY) Yx) (I (b5 (N rY) O6) (I (b5 (O rY) Fr) (I (b5 (O rY) Cn) (I (b5 (O rY) (Z (O (H pZ)) z9)) (I (b5 (O rY) (Z (N (H pZ)) Z3)) a3)))))))) oO)) a3) (H (H q6))) (b9 (O tQ) (b3 (a9 (O mO) (E (G lE))) (I We (I Fa (I X0 (I Fb (I (a7 3967 Y3) (I Yy (I (a7 3967 I8) (I Fc (I Di a3))))))))) oP)))))))))))
lemma Fd:V oo ec 8:=Z (O (E rJ)) y9
lemma oQ:a4 vx 9286189058 37617401897 il im ac0 9 [] Sw dr=true:=by decide +kernel
lemma Zd:V vx dr 9:=d8 (O (F mA)) (I Ex (I Cy (I p0 a3))) oQ
lemma oR:a4 gl lr ln gq kh 0x238e38e79e28e3 12 [fu,fw,fr,fq,fs] Sx ec=true:=by decide +kernel
lemma Ze:V gl ec 12:=g2 (c0 fs (N (G rK)) (o9 [] (b5 (N (F rJ)) Wt)) (b9 (O sA) (c0 fq (O (G rK)) (b3 (a9 (O mG) (E (F lE))) (I Xz a3) (H (E q6))) (b9 (N tB) (c0 fr (N (E qJ)) (b3 (a9 (O mG) (G (H lE))) (I (b5 (O (H rJ)) Yk) a3) (E (E q6))) (b9 (O sR) (c0 fw (O (E qJ)) (b3 (a9 (O mG) (F (H lE))) (I (Z (N (H rJ)) (d8 (N (G mA)) (I Fm (I Fn (I (b5 (O tH) F8) a3))) (G (G q7)))) a3) (F (G q7))) (b9 (O tN) (c0 fu (O (H qJ)) (o9 [fw,fr,fq,fs] (b5 (O tR) Za)) (b9 (N (H qJ)) (b3 (a9 (O mG) (H (H lE))) (I Fd (I X1 (I (Z (N (E rJ)) Zd) (I Zb (I (Z (O (G qJ)) z9) (I (Z (N (G qJ)) D4) (I (Z (O (F qJ)) J3) (I (Z (N (F qJ)) B2) (I (a7 4093 U9) a3))))))))) oR)))))))))))
lemma Zf:V mj dr 8:=Z (N (F rK)) B2
lemma Zg:V zg dr 8:=Z (O (H rK)) B2
lemma oS:a4 gj ko kl gb kh 0x239e38e68a28a3 12 [fu,fw,fr,fq,fs] Td dr=true:=by decide +kernel
lemma Zh:V gj dr 12:=g2 (c0 fu (O sZ) (o9 [] (b5 (O (H mN)) Zc)) (b9 (N (F qP)) (c0 fq (O tK) (o9 [fu] (b5 (N sM) X8)) (b9 (O (G rL)) (c0 fw (N (F mF)) (b3 (a9 (O mO) (F (E lE))) (I (Z (O (F rK)) Yl) a3) (G (F q7))) (b9 (N (E rK)) (c0 fr (O (E qC)) (b3 (a9 (O mO) (H (E lE))) (I bN a3) (F (F q7))) (b9 (O (E rK)) (c0 fs (N sW) (b3 (a9 (O mO) (E (E lE))) (I bO a3) (H (F q7))) (b9 (N (H rK)) (b3 (a9 (O mO) (G (G lF))) (I J3 (I Yu (I Xs (I I9 (I (a7 4094 z7) (I (a7 4094 Y3) (I Zf (I P9 (I Zg a3))))))))) oS)))))))))))
lemma Zi:V ae7 dt 8:=Z (N (G rL)) D4
lemma Zj:d0 oq 8:=d6 (Z (N (F rL)) (b4 X6))
lemma oT:a4 ia pc ox gk lv ad9 10 [63,4032,fz,fv,fu,fw,fr,fq] To a5=true:=by decide +kernel
lemma Y4:d0 ia 10:=d6 (g2 (c0 fq (N tC) (b3 (a9 (O mR) (E (G lF))) (I X5 (I O2 a3)) (F (H q7))) (b9 (O sE) (c0 fr (N sG) (b3 (a9 (O mR) (G (F lF))) (I V7 (I Xp a3)) (H (H q7))) (b9 (O sO) (c0 fw (N sQ) (b3 (a9 (O mR) (F (F lF))) (I Ej (I V2 a3)) (E (H q7))) (b9 (O tI) (c0 fu (N sP) (b3 (a9 (O mR) (H (F lF))) (I X0 (I D4 a3)) (G (E q7))) (b9 (N (G qH)) (c0 fv (N rZ) (b3 (a9 (O mR) (E (F lF))) (I X4 a3) (F (E q7))) (b9 (N (E rL)) (c0 fz (N sS) (b3 (a9 (O mR) (G (H lF))) (I Zi a3) (H (E q7))) (b9 (O (E rL)) (c0 4032 (N tP) (b3 (a9 (O mR) (F (H lF))) (I X1 a3) (E (E q7))) (b9 (N (H rL)) (c0 63 (N sK) (b3 (a9 (O mR) (H (H lF))) (I Ds a3) (G (G q8))) (b9 (O (H rL)) (b3 (a9 (O mR) (E (H lF))) (I (b4 F7) (I (b4 Dj) (I (b4 D7) (I (b4 z7) (I (b4 I8) (I (b4 (d6 (Z (O (F rL)) (b4 p6)))) (I (b4 Cx) (I (b4 El) (I (b4 X2) (I (b4 Xu) (I (b4 D6) (I (b4 Er) (I (b4 O3) (I (b4 Y3) (I (b4 Zj) a3))))))))))))))) oT))))))))))))))))))
lemma oU:a4 pg ab4 yx py ip 0x861924924861 10 [] Tq fa=true:=by decide +kernel
lemma Y5:V mr dw 9:=Z (O (F qK)) Wl
lemma Zk:V iz eb 9:=Z (O (E qK)) Xk
lemma Zl:d0 oy 5:=d6 (Z (N (G rM)) (b4 Ek))
lemma Zm:d0 aa3 7:=d6 (Z (O (F rM)) (b4 D5))
lemma oV:a4 gx lu mo gb ab6 ab5 11 [63,4032,gf,fz,fv,fu,fw,fr,fq,fs] Ub a5=true:=by decide +kernel
lemma Zn:d0 gx 11:=d6 (g2 (c0 fs (O tA) (b3 (a9 (N mR) (G (E lF))) (I y9 (I bX a3)) (F (G q8))) (b9 (O sA) (c0 fq (N tC) (b3 (a9 (N mR) (F (E lF))) (I Du (I (g2 (c0 4032 (N (E pN)) (b3 (N (F mA)) (I (b5 (O (G qK)) J8) (I (b5 (O (G qK)) Eo) (I (a7 3069 D7) (I (a7 3069 F7) (I (a7 3069 D3) (I (a7 3069 O5) (I (b5 (N (G qK)) Fd) (I (b5 (N (G qK)) Yb) a3)))))))) oU) (b9 (O (G qC)) (b3 (O (H mA)) (I J8 (I Eo (I (a7 3071 D7) (I (a7 3071 F7) (I (a7 3071 D3) (I (a7 3071 O5) a3)))))) (H (G q8)))))) a3)) (E (G q8))) (b9 (N tB) (c0 fr (N sG) (b3 (a9 (N mR) (H (E lF))) (I (Z (N (F qK)) Y5) (I (Z (O (H qK)) Y5) a3)) (G (F q8))) (b9 (O sR) (c0 fw (N sQ) (b3 (a9 (N mR) (E (E lF))) (I (Z (N (H qK)) Ec) (I Zk a3)) (F (F q8))) (b9 (O tN) (c0 fu (N sP) (b3 (a9 (N mR) (G (G lG))) (I Fc (I (Z (N (E qK)) Dt) a3)) (H (F q8))) (b9 (N (H qJ)) (c0 fz (N sS) (b3 (a9 (N mR) (F (G lG))) (I Eu a3) (E (F q8))) (b9 (N (E rM)) (c0 gf (N sL) (b3 (a9 (N mR) (H (G lG))) (I X3 a3) (G (H q8))) (b9 (O (E rM)) (c0 4032 (N tP) (b3 (a9 (N mR) (E (G lG))) (I Fd a3) (F (H q8))) (b9 (N (H rM)) (c0 63 (N sK) (b3 (a9 (N mR) (G (F lG))) (I Zf a3) (H (H q8))) (b9 (O (H rM)) (c0 fv (N rZ) (b3 (a9 (N mR) (F (F lG))) (I Y5 a3) (E (H q8))) (b9 (N (F rM)) (b3 (a9 (N mR) (H (F lG))) (I (b4 D7) (I (b4 O5) (I (b4 D3) (I (b4 (d6 (Z (O (G rM)) (b4 p6)))) (I (b4 D2) (I (b4 z8) (I (b4 Zl) (I (b4 Dj) (I (b4 F7) (I (b4 Ek) (I (b4 B0) (I (b4 V1) (I (b4 O9) (I (b4 D1) (I (b4 D5) (I (b4 Zm) (I (b4 Xt) a3))))))))))))))))) oV))))))))))))))))))))))
lemma Zo:d0 mm 7:=d6 (Z (O (G rN)) (b4 D1))
lemma Zp:d0 oh 10:=d6 (Z (O (F rN)) (b4 Y4))
lemma oW:a4 ib s5 sv gp gu 0x24922921 9 [fu,fw,fr,fs] Ue dv=true:=by decide +kernel
lemma oX:a4 ib s5 sv gp lh 0x8639239219238e38e2 9 [gf,fz,ft,fu,fw,fr,fs] Uh a5=true:=by decide +kernel
lemma Fe:d0 ib 9:=d6 (g2 (c0 fs (O tA) (o9 [] Do) (b9 (O sA) (c0 fr (N sG) (o9 [fs] (d8 (a9 (O nA) (E (F lG))) (I U5 a3) (G (E q8)))) (b9 (N tM) (c0 fw (N sQ) (o9 [fr,fs] Wp) (b9 (N (G pQ)) (c0 fu (N sP) (o9 [fw,fr,fs] (d8 (a9 (O nA) (G (H lG))) (I Yz a3) (F (E q8)))) (b9 (N tL) (c0 ft (N sI) (b3 (a9 (O nA) (F (H lG))) (I (a7 4079 V6) (I z4 (I (a7 4079 V5) (I F2 (I P3 a3))))) oW) (b9 (O (G rO)) (c0 gf (N sL) (o9 [ft,fu,fw,fr,fs] (d8 (a9 (O nA) (H (H lG))) (I F8 (I F0 (I K2 (I V8 (I E0 a3))))) (H (E q8)))) (b9 (N (E rN)) (c0 fz (N sS) (o9 [gf,ft,fu,fw,fr,fs] (d8 (a9 (O nA) (E (H lG))) (I (a7 4087 V5) (I F3 (I (Z (O (H rN)) J6) (I (Z (N (H rN)) J6) a3)))) (E (E q8)))) (b9 (O (E rN)) (b3 (a9 (O nA) (G (E lG))) (I (b4 V5) (I (b4 Wv) (I (b4 O9) (I (b4 J1) (I (b4 V4) (I (b4 Wf) (I (b4 Vy) (I (b4 Wh) (I (b4 I4) (I (b4 Wg) (I (b4 V1) (I (b4 V6) a3)))))))))))) oX))))))))))))))))
lemma Zq:d0 lp 10:=d6 (g2 (c0 63 (N sK) (b3 (N (H mA)) (I (a7 4094 Ew) (I (a7 4094 D5) (I (a7 4094 t8) (I (a7 4094 X7) (I (a7 4094 A0) (I (a7 4094 D9) (I (a7 4094 p6) (I (a7 4094 Fe) (I Zg (I K3 (I V0 a3))))))))))) (G (G q9))) (b9 (N (G rO)) (b3 (O (E mA)) (I (b4 Ew) (I (b4 D5) (I (b4 t8) (I (b4 X7) (I (b4 A0) (I (b4 D9) (I (b4 p6) (I (b4 Fe) a3)))))))) (F (G q9))))))
abbrev nD:=m4 gh kn Uk a5
abbrev nE:=M9 gh kn kr gg iu
abbrev Ch:=w8 gg iu tc 13 [63,4032,gf,fz,ft,fv,fu,fw,fr,fq,fs] gh nD
abbrev Cg:=Ch.flatMap (fun s=>o4 gh gg iu 12 (true,s))
abbrev Cb:=Bt gh kn kr gg iu 12
lemma jC:(Cg.take 21).all (Cb)=true:=by decide +kernel
lemma jD:(Cg.drop 21).all (Cb)=true:=by decide +kernel
lemma jT:Cg.all (Cb)=true:=B3 jC jD
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oY:Ch.all (nE 13)=true:=Gi gh kn kr gg iu 10 Ch (by decide +kernel) jT
lemma j6:d0 gh 13:=d6 (g2 (c0 fs (O tA) (b3 (a9 (N mG) (F (G kX))) (I Vm (I Wt a3)) (F (E r7))) (b9 (O sA) (c0 fq (N tC) (c0 gf (N (H pN)) (b3 (a9 (N mG) (G (G lC))) (I (b5 (O rW) Dp) (I (b5 (O rW) Du) (I (b5 (O rW) Dv) (I (a7 3067 Dz) (I (a7 3067 Eh) (I (a7 3067 Em) (I (b5 (O rW) X8) (I En a3)))))))) (H (G q4))) (b9 (N (E mX)) (b3 (a9 (N mG) (F (G lC))) (I Dp (I Du (I Dv (I (a7 3071 Dz) (I (a7 3071 Eh) (I (a7 3071 Em) (I X8 a3))))))) (E (G q4))))) (b9 (N tB) (c0 fr (N sG) (b3 (a9 (N mG) (G (E lC))) (I Yj (I Yk a3)) (H (E q4))) (b9 (O sR) (c0 fw (N sQ) (b3 (a9 (N mG) (E (E lC))) (I (Z (N (H rF)) Ym) (I Et (I Xq (I V2 (I Dl (I (Z (O (G rG)) (d8 (O (F lZ)) (I Ct (I (Z (O (E rF)) Z4) (I (Z (N (E rF)) Z5) (I (a7 3839 Ew) a3)))) (G (F q5)))) (I Yn (I (Z (O (F rG)) N8) a3)))))))) (F (F q5))) (b9 (O tN) (c0 fu (N sP) (b3 (a9 (N mG) (G (F lE))) (I Za (I Zc a3)) (E (H q6))) (b9 (N (H qJ)) (c0 fv (N rZ) (b3 (a9 (N mG) (F (F lE))) (I (Z (O (F rJ)) Vm) a3) (G (E q6))) (b9 (N (G rP)) (c0 ft (N sI) (b3 (a9 (N mG) (H (F lE))) (I O8 a3) (F (E q6))) (b9 (O (G rP)) (c0 4032 (N tP) (b3 (a9 (N mG) (E (H lE))) (I Ze a3) (H (G q7))) (b9 (N (E rO)) (c0 gf (N sL) (b3 (a9 (N mG) (G (E lE))) (I Ey a3) (E (G q7))) (b9 (O (E rO)) (c0 63 (N sK) (b3 (a9 (N mG) (F (G lF))) (I Zh a3) (E (F q7))) (b9 (N (H rO)) (c0 fz (N sS) (b3 (a9 (N mG) (H (G lF))) (I Ym a3) (G (H q7))) (b9 (O (H rO)) (b3 (a9 (N mG) (F (E lG))) (I (b4 Cl) (I (b4 Y4) (I (b4 Eh) (I (b4 D9) (I (b4 Zn) (I (b4 z8) (I (b4 D1) (I (b4 Zo) (I (b4 O3) (I (b4 Zm) (I (b4 D5) (I (b4 Es) (I (b4 F1) (I (b4 Ef) (I (b4 t8) (I (b4 Yf) (I (b4 Dz) (I (b4 Zj) (I (b4 Dy) (I (b4 Y3) (I (b4 Zl) (I (b4 bJ) (I (b4 J2) (I (b4 p6) (I (b4 Em) (I (b4 Cx) (I (b4 D6) (I (b4 (d6 (Z (N (G rN)) (b4 U9)))) (I (b4 X7) (I (b4 (d6 (Z (N (F rN)) (b4 Zp)))) (I (b4 Zp) (I (b4 Zq) (I (b4 (d6 (Z (O (F rO)) (b4 Fe)))) (I (b4 (d6 (Z (N (F rO)) (b4 Zq)))) a3)))))))))))))))))))))))))))))))))) oY))))))))))))))))))))))))
lemma Zr:V kk ds 8:=d8 (a9 (G j5) (G (F lH))) (I V8 (I (a7 4091 x8) (I (a7 4091 I7) a3))) (G (H q9))
lemma Ff:d0 wf 8:=d6 (Z (N (G rQ)) (b4 F6))
lemma Fg:d0 vv 8:=d6 (Z (O (F rQ)) (b4 Ff))
lemma oZ:a4 gy my mq fy ip 0x8218628e48e4 10 [fz,ft,fv] Us ds=true:=by decide +kernel
lemma pA:a4 gy my mq fy kh 0x218648e2924961 10 [gf,fz,ft,fv,fr,fq,fs] Uw dz=true:=by decide +kernel
lemma pB:a4 gy my mq fy ip 0x9229219248a4 10 [gf,fz,ft,fv,gn,fw,fr,fq,fs] Uy a5=true:=by decide +kernel
lemma Zs:d0 gy 10:=d6 (g2 (c0 fv (N rZ) (c0 gn (O (F mL)) (b3 (a9 (N nA) (H (E lG))) (I (b5 (O sU) Cj) (I (b5 (O sU) Dh) (I (b5 (O sU) Cu) (I (a7 3999 I7) (I (b5 (N sU) O7) (I (b5 (N sU) N7) a3)))))) (H (G q9))) (b9 (N (F mL)) (b3 (a9 (N nA) (E (E lG))) (I Cj (I Dh (I Cu (I (a7 4063 I7) a3)))) (E (G q9))))) (b9 (O sH) (c0 ft (N sI) (b3 (a9 (N nA) (G (G lH))) (I Cs (I N5 a3)) (G (F q9))) (b9 (O rZ) (c0 fz (N sS) (b3 (a9 (N nA) (E (G lH))) (I Y1 (I (g2 (c0 gn (N (E mL)) (b3 (a9 (G j5) (F (G lH))) (I (b5 (N tD) F3) (I (b5 (N tD) Z4) (I (b5 (O (E mL)) O7) (I (b5 (O (E mL)) (Z (O tD) B1)) (I (a7 4023 x8) a3))))) (F (F q9))) (b9 (N (F mL)) (b3 (a9 (G j5) (H (G lH))) (I F3 (I Z4 (I (a7 4087 x8) a3))) (H (F q9)))))) a3)) (E (F q9))) (b9 (O sT) (c0 gf (N sL) (b3 (a9 (N nA) (F (F lH))) (I (a7 4091 Dc) (I (a7 4091 I7) (I (a7 4091 x8) (I G3 (I (Z (O (G rQ)) Z5) (I Zr (I (a7 4091 Fg) (I W0 a3)))))))) oZ) (b9 (O tW) (c0 fs (O tA) (b3 (a9 (N nA) (H (F lH))) (I Cv a3) (F (H q9))) (b9 (N (G rR)) (c0 fq (N tC) (b3 (a9 (N nA) (E (F lH))) (I Dp a3) (H (H q9))) (b9 (O (G rR)) (c0 fr (N sG) (b3 (a9 (N nA) (G (H lH))) (I U5 a3) (E (H q9))) (b9 (N (E rQ)) (c0 gn (N (H mM)) (b3 (a9 (N nA) (F (H lH))) (I (a7 4031 Fg) (I N7 (I (a7 4031 Dc) (I (a7 4031 x8) (I O7 (I (a7 4031 I7) (I (a7 4031 A9) (I (Z (N (F rQ)) Zr) (I (a7 4031 W2) a3))))))))) pA) (b9 (O (E rQ)) (c0 fw (N sQ) (b3 (a9 (N nA) (H (H lH))) (I Ct a3) (G (E q9))) (b9 (N (H rQ)) (b3 (a9 (N nA) (E (H lH))) (I (b4 J1) (I (b4 D1) (I (b4 x8) (I (b4 A9) (I (b4 W2) (I (b4 (d6 (Z (O (H rQ)) (b4 B0)))) (I (b4 Zo) (I (b4 V4) a3)))))))) pB))))))))))))))))))))
lemma Zt:V L0 dw 8:=Z (O (F rR)) B2
lemma Zu:V ad0 dv 4:=Z (N (F rR)) Cm
lemma Zv:V zy dv 5:=Z (O (H rR)) O0
lemma Fh:V yf dt 8:=Z (N (H rR)) B2
lemma Y6:d0 ou 8:=d6 (Z (N (E rR)) (b4 Xf))
lemma Zw:d0 af1 8:=d6 (Z (N (G rS)) (b4 Cz))
lemma pC:a4 iy s6 sx jf ob 0x208a28a29658a58a5 11 [63,4032,fz,ft,fv] Ve a5=true:=by decide +kernel
lemma Zx:d0 iy 11:=d6 (g2 (c0 fv (N rZ) (b3 (a9 (O lK) (G (E lH))) (I Zt (I X4 a3)) (F (E q9))) (b9 (O sH) (c0 ft (N sI) (b3 (a9 (O lK) (F (E lH))) (I Cq (I (a7 4079 U7) (I Zu (I Ea (I Eq (I Zv a3)))))) (H (E q9))) (b9 (O rZ) (c0 fz (N sS) (b3 (a9 (O lK) (H (E lH))) (I Zi (I Fh a3)) (E (E q9))) (b9 (O sT) (c0 4032 (N tP) (b3 (a9 (O lK) (E (E lH))) (I X1 (I (Z (O (E rR)) B2) a3)) (G (G r0))) (b9 (N tQ) (c0 63 (N sK) (b3 (a9 (O lK) (G (G lI))) (I Ds (I Vv a3)) (F (G r0))) (b9 (O tQ) (b3 (a9 (O lK) (F (G lI))) (I (b4 z6) (I (b4 X6) (I (b4 U7) (I (b4 Y6) (I (b4 Dd) (I (b4 (d6 (Z (O (G rS)) (b4 p6)))) (I (b4 Zw) (I (b4 (d6 (Z (O (F rS)) (b4 X6)))) (I (b4 Cz) (I (b4 Ff) (I (b4 Y4) a3))))))))))) pC))))))))))))
lemma Y7:d0 tu 11:=d6 (Z (N (F rS)) (b4 Zx))
abbrev Jo:=m4 c6 kd Vg eb
abbrev nF:=M9 c6 kd kv fx jh
abbrev pE:List i9:=[⟨0,Nat.sub 0x249658a4965 (g0 Jo),Jo⟩]
lemma pD:pE.all (nF 14)=true:=by decide +kernel
lemma Cd:V oe dz 4:=Z (O (G lN)) B1
lemma Ji:d0 zz 4:=d6 (Z (N (G lN)) (b4 N6))
lemma Ce:d0 uh 5:=m2 (N (E mA)) (I Ji a3) (H (G r0))
lemma jL:a4 iv tr sy fy ip 0x9659a69218a2 11 [] Ia es=true:=by decide +kernel
lemma Jj:d0 af2 5:=d6 (Z (N (N (E lN))) (b4 A9))
lemma jM:a4 jx vd vg gb jh 0x228a69a48a5 11 [63,4032,gf,fz,ft] Ih dz=true:=by decide +kernel
lemma Jk:V js dw 6:=Z (O (N (H lL))) p0
lemma jN:a4 iv tr sy fy ig 0x921861 10 [fu,fq] Il em=true:=by decide +kernel
lemma jO:a4 iv tr sy fy ie 0x9258e4924 10 [gn,fu,fr,fq] In dw=true:=by decide +kernel
lemma Jl:V iv dw 10:=g2 (c0 fq (N sO) (b3 (a9 mB (G (E lI))) (I (Z (N (N (F lL))) D0) a3) (F (H r0))) (b9 (O sE) (c0 fu (O (G lO)) (o9 [fq] (b5 (O (H lL)) (d8 (a9 mB (F (E lI))) (I Xl (I Eg a3)) (H (H r0))))) (b9 (N (G lO)) (c0 gn (O (F mL)) (b3 (a9 mB (H (E lI))) (I (b5 (N sU) U8) (I (a7 3999 Y6) (I (b5 (O sU) (d8 (O (N (G x5))) (I Jk a3) (E (H r0)))) (I (a7 3999 z6) a3)))) jN) (b9 (N (N (E lL))) (c0 fr (N tI) (b3 (a9 mB (E (E lI))) (I (Z (N (N (H lL))) G5) a3) (G (E r0))) (b9 (O (N (E lL))) (b3 (a9 mB (O (G y7))) (I (a7 4063 z6) (I (a7 4063 X2) (I (a7 4063 El) (I Jk (I Z2 (I (a7 4063 (d6 (Z (O (E lL)) (b4 Ce)))) a3)))))) jO)))))))))
lemma Jm:V pl ds 8:=d8 (O (N (F x5))) (I (Z (O (H lO)) Yc) a3) (N (N (G x4)))
lemma Jn:V vw dr 10:=d8 (O (H x5)) (I Zd a3) (N (N (F x4)))
lemma Cf:V wh dz 6:=Z (N (N (E lO))) Vq
lemma jP:a4 zw 9009471616 20441732672 gk gu 0x258a28a0 9 [] Ja dz=true:=by decide +kernel
lemma jQ:a4 ir ru ri ic mi 0x8a39679638e69a6 12 [63,4032,gf,fz,ft,fv] Jb dz=true:=by decide +kernel
def Ca:List J:=[⟨63,0xfffffffc00000000000000000003fff,0xe00380038003c000e001c007001c003c001c003c00f000000000808200810101001000078f,0xfffffffc00000000000000000003870,0xe00380038003c000e001c007001c003c001c003c00ffffffffc08082008101010010003870,0xe00380038003c000e001c007001c003c001c003c00f0000000008082008101010010000000,s8,0,s8,0x1001001001041041040000040040040041040000040040041040000⟩,⟨4032,0x3fff00000000000000000000000003fc000,0xf003c003c003c000f001e007801e003c001e007c0000001e007c1010411020202042007c800,0x3fff0000000000000000000000000380000,0xf003c003c003c000f001e007801e003c001e007c3fff001e007c10104110202020420380800,0xf003c003c003c000f001e007801e003c001e007c0000001e007c10104110202020420000800,sd,0,sd,0x40000000000001001001000000040001041041000041041040⟩,⟨0x3f000,0x3fffffffffffc000000000000000000000000ffffc00000,0x7000c000c001c0007000600180060000000000000007000e00380002080004040439c1c00000,0x3fffffffffffc000000000000000000000000c63e000000,0x7000c000c001c00070006001800603fffffffffffc07000e003800020800040404c63e000000,0x7000c000c001c0007000600180060000000000000007000e0038000208000404040000000000,sg,0,sg,0x40041041041001041040000001000041041041001001041001041⟩,⟨0xfc0000,0x3ffffffc00000000000000000000000000000000ffff0000000000,0x3800f000f000e0003800380000000001c000e00380038007001c0020000220878784202081010,0x3ffffffc0000000000000000000000000000000087870000000000,0x3800f000f000e00038003803ffffffc1c000e00380038007001c0020000220887874202081010,0x3800f000f000e0003800380000000001c000e00380038007001c0020000220800004202081010,sh,0,sh,0x41000040041040000041000000000041041040000041041041001⟩,⟨0x3f000000,0x7fffffffffffffffc0000000000000000000000000000000007fffff00000000000000,0xc0010000000000000000000060008006000300040004001800200000430cc3000800004100020,0x7fffffffffffffffc0000000000000000000000000000000004f33cf00000000000000,0xc0010007fffffffffffffffc6000800600030004000400180020000044f33cf00800004100020,0xc0010000000000000000000060008006000300040004001800200000400000000800004100020,te,0,te,0x1041000041040041000041041041041001041041041041041041041⟩,⟨0xfc0000000,0xfffffff80000000000000000000000000000000000000000000003fff80000000000000000000,0x700070003c001c003800f0038003c0038003800e001c003c7841004080008008202040,0xfffffff8000000000000000000000000000000000000000000000038780000000000000000000,0xffffffff00070003c001c003800f0038003c0038003800e001c000387c1004080008008202040,0x700070003c001c003800f0038003c0038003800e001c00000041004080008008202040,ta,0,ta,0x1001041041001041041000041040001040000001041041040041041⟩,⟨0x82082082,0x3fffffff0001fffc0000000000000000fffc07f,0x50012002200240009000480120028012800940000000004a0000008101044101010000e380070,0x3fffffff0001fffc00000000000000001c7c00f,0x500120022002400090004801200280128009403fffffff4a01fffc81010441010100001c7c00f,0x50012002200240009000480120028012800940000000004a00000081010441010100000000000,s9,0,s9,0x1001041000001041001001041001040041041041041000041041040⟩,⟨0x104104104,0x1fff80000000000000000000fffc0000000000000000000000007f80000000ff0000000000,0x822400000890088802240224512000040882048408842210442108007a0882000871080808102,0x1fff80000000000000000000fffc0000000000000000000000007800000000780000000000,0x8225fff80890088802240224512fffc4088204840884221044210807820882000781080808102,0x82240000089008880224022451200004088204840884221044210800020882000001080808102,si,0,si,0x41001040001041041040040040001041000001000041001041041⟩,⟨0x208208208,0xfffe000000000003fffe000000000000003fffc000000000000003f80000f80000003f0000000,0x4090412081100000104802400481110000011101040408081038000038020200230010204,0xfffe000000000003fffe000000000000003fffc000000000000003c00000c00000001c0000000,0xfffe409041208113fffe104802400481113fffc111010404080813c00000c00202001c0010204,0x4090412081100000104802400481110000011101040408081000000000020200000010204,tb,0,tb,0x1040041041041041041000001001001041041000041040041040041⟩,⟨0x410410410,0x7fffc000000000000003fffc00000000000fffe000000001f0000000fc00003f80,0x20408104820000012040a0820404080000108812201200000090210200130004040c400023800,0x7fffc000000000000003fffc00000000000fffe000000000c00000003800000780,0x204081048207fffd2040a0820404083fffd08812201200fffe902102000c00040403800020780,0x20408104820000012040a08204040800001088122012000000902102000000040400000020000,se,0,se,0x40041040000040040000040040040000041041041041041041⟩,⟨ie,0x7fff8000000000003fff0000000000000000000000000000007e0000ff000000000000,0x4880a2000041222048905100008512022201120422048809102420404e000087002101040408,0x7fff8000000000003fff00000000000000000000000000000030000078000000000000,0x4880a27fffc122204890513fff85120222011204220488091024204030000078002101040408,0x4880a20000412220489051000085120222011204220488091024204000000000002101040408,sf,0,sf,0x1000000040040000001000000000040041040000001040001001⟩]
lemma jA:Ca=m4 c6 kd Je dz:=by decide +kernel
abbrev jI:=M9 c6 kd kv fx gc
abbrev Cc:List i9:=[⟨0,Nat.sub sc (g0 Ca),Ca⟩]
abbrev l8:=Cc.flatMap (fun s=>o4 c6 fx gc 13 (true,s))
abbrev u4:=Bt c6 kd kv fx gc 13
abbrev l7:=Bt c6 kd kv fx gc 12
abbrev Bh:=(l8.take 1).flatMap (o4 c6 fx gc 12)
lemma fJ:(Bh.take 10).all (l7)=true:=by decide +kernel
lemma fK:(Bh.drop 10).all (l7)=true:=by decide +kernel
lemma gH:Bh.all (l7)=true:=B3 fJ fK
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma iN:(l8.take 1).all (u4)=true:=B5 c6 kd kv fx gc 10 (l8.take 1) (by decide +kernel) gH
abbrev T3:=((l8.drop 1).take 1).flatMap (o4 c6 fx gc 12)
lemma fM:(T3.take 4).all (l7)=true:=by decide +kernel
lemma fN:((T3.drop 4).take 5).all (l7)=true:=by decide +kernel
lemma fP:(T3.drop 9).all (l7)=true:=by decide +kernel
lemma gI:T3.all (l7)=true:=B3 fM (p3 fN fP)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma iO:((l8.drop 1).take 1).all (u4)=true:=B5 c6 kd kv fx gc 10 ((l8.drop 1).take 1) (by decide +kernel) gI
lemma iP:((l8.drop 2).take 2).all (u4)=true:=by decide +kernel
abbrev Bi:=((l8.drop 4).take 1).flatMap (o4 c6 fx gc 12)
lemma fQ:(Bi.take 12).all (l7)=true:=by decide +kernel
lemma fR:(Bi.drop 12).all (l7)=true:=by decide +kernel
lemma gJ:Bi.all (l7)=true:=B3 fQ fR
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma iQ:((l8.drop 4).take 1).all (u4)=true:=B5 c6 kd kv fx gc 10 ((l8.drop 4).take 1) (by decide +kernel) gJ
abbrev Bj:=((l8.drop 5).take 1).flatMap (o4 c6 fx gc 12)
lemma fS:(Bj.take 9).all (l7)=true:=by decide +kernel
lemma fT:(Bj.drop 9).all (l7)=true:=by decide +kernel
lemma gK:Bj.all (l7)=true:=B3 fS fT
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma iR:((l8.drop 5).take 1).all (u4)=true:=B5 c6 kd kv fx gc 10 ((l8.drop 5).take 1) (by decide +kernel) gK
lemma iS:((l8.drop 6).take 3).all (u4)=true:=by decide +kernel
abbrev T4:=((l8.drop 9).take 1).flatMap (o4 c6 fx gc 12)
lemma fU:(T4.take 8).all (l7)=true:=by decide +kernel
lemma fV:((T4.drop 8).take 11).all (l7)=true:=by decide +kernel
lemma fW:(T4.drop 19).all (l7)=true:=by decide +kernel
lemma gL:T4.all (l7)=true:=B3 fU (p3 fV fW)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma iT:((l8.drop 9).take 1).all (u4)=true:=B5 c6 kd kv fx gc 10 ((l8.drop 9).take 1) (by decide +kernel) gL
abbrev Bk:=((l8.drop 10).take 1).flatMap (o4 c6 fx gc 12)
lemma fX:(Bk.take 7).all (l7)=true:=by decide +kernel
lemma fY:(Bk.drop 7).all (l7)=true:=by decide +kernel
lemma gM:Bk.all (l7)=true:=B3 fX fY
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma iU:((l8.drop 10).take 1).all (u4)=true:=B5 c6 kd kv fx gc 10 ((l8.drop 10).take 1) (by decide +kernel) gM
lemma iV:((l8.drop 11).take 1).all (u4)=true:=by decide +kernel
lemma iW:((l8.drop 12).take 1).all (u4)=true:=by decide +kernel
abbrev C2:=((l8.drop 13).take 1).flatMap (o4 c6 fx gc 12)
lemma eY:(C2.take 1).all (l7)=true:=by decide +kernel
lemma eZ:((C2.drop 1).take 1).all (l7)=true:=by decide +kernel
lemma fB:((C2.drop 2).take 1).all (l7)=true:=by decide +kernel
lemma fC:((C2.drop 3).take 1).all (l7)=true:=by decide +kernel
lemma fD:((C2.drop 4).take 1).all (l7)=true:=by decide +kernel
lemma fE:((C2.drop 5).take 8).all (l7)=true:=by decide +kernel
lemma fF:(C2.drop 13).all (l7)=true:=by decide +kernel
lemma fL:C2.all (l7)=true:=B3 eY (p3 eZ (p3 fB (p3 fC (p3 fD (p3 fE fF)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma iA:((l8.drop 13).take 1).all (u4)=true:=B5 c6 kd kv fx gc 10 ((l8.drop 13).take 1) (by decide +kernel) fL
lemma iB:((l8.drop 14).take 4).all (u4)=true:=by decide +kernel
lemma iC:(l8.drop 18).all (u4)=true:=by decide +kernel
lemma jF:l8.all (u4)=true:=B3 iN (p3 iO (p3 iP (p3 iQ (p3 iR (p3 iS (p3 iT (p3 iU (p3 iV (p3 iW (p3 iA (p3 iB iC)))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jR:Cc.all (jI 14)=true:=Gi c6 kd kv fx gc 11 Cc (by decide +kernel) jF
abbrev Hx:=m4 c6 kd Jh dt
abbrev jJ:=M9 c6 kd kv fx kh
abbrev jU:List i9:=[⟨0,Nat.sub 0x249259648a3924 (g0 Hx),Hx⟩]
abbrev sliceKids:=jU.flatMap (fun s=>o4 c6 fx kh 13 (true,s))
abbrev sliceP:=Bt c6 kd kv fx kh 13
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sk0:(sliceKids.take 4).all sliceP=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sk1:((sliceKids.drop 4).take 4).all sliceP=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sk2:((sliceKids.drop 8).take 4).all sliceP=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sk3:((sliceKids.drop 12).take 4).all sliceP=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sk4:((sliceKids.drop 16).take 4).all sliceP=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sk5:((sliceKids.drop 20).take 4).all sliceP=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sk6:((sliceKids.drop 24).take 4).all sliceP=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sk7:((sliceKids.drop 28).take 4).all sliceP=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sk8:((sliceKids.drop 32).take 4).all sliceP=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sk9:((sliceKids.drop 36).take 4).all sliceP=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sk10:((sliceKids.drop 40).take 4).all sliceP=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sk11:((sliceKids.drop 44).take 4).all sliceP=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sk12:((sliceKids.drop 48).take 4).all sliceP=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sk13:((sliceKids.drop 52).take 4).all sliceP=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sk14:((sliceKids.drop 56).take 4).all sliceP=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sk15:((sliceKids.drop 60).take 4).all sliceP=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma skTail:(sliceKids.drop 64).all sliceP=true:=by decide +kernel
lemma skAll:sliceKids.all sliceP=true:=(B3 sk0 (p3 sk1 (p3 sk2 (p3 sk3 (p3 sk4 (p3 sk5 (p3 sk6 (p3 sk7 (p3 sk8 (p3 sk9 (p3 sk10 (p3 sk11 (p3 sk12 (p3 sk13 (p3 sk14 (p3 sk15 skTail))))))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jS:jU.all (jJ 14)=true:=Gi c6 kd kv fx kh 11 jU (by decide +kernel) skAll
abbrev hH:List ℕ:=[2015,2031,2039,2043,2045,2046,2047,3039,3055,3063,3067,3069,3070,3071,3551,3567,3575,3579,3581,3582,3583,3807,3823,3831,3835,3837,3838,3839,3935,3951,3959,3963,3965,3966,3967,3999,4015,4023,4027,4029,4030,4031,4063,4079,4087,4091,4093,4094,4095]
lemma hV:d5 c6 g6 kv fx 0 0 14 []=true:=by decide +kernel
lemma fG:(w8 fx 0 0 14 [] c6 (m4 c6 g6 [] a5)).all (fun s=>hH.any (fun m=>s.ws.map J.tt==B m))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gA:d0 c6 14:=fI hV h8 fG (I (i0 h8 i1 (O (F rP)) (a7 2015 j6)) (I (i0 h8 i1 (N (F rP)) (a7 2031 j6)) (I (i0 h8 i1 (O (H rP)) (a7 2039 j6)) (I (i0 h8 i1 (N (H rP)) (a7 2043 j6)) (I (i0 h8 i1 (O (E rP)) (a7 2045 j6)) (I (i0 h8 i1 (N (E rP)) (a7 2046 j6)) (I (Ae (a9 (N lK) (H (G lI))) (I (a7 2047 Zs) (I (a7 2047 Y7) (I Ft (I y9 (I Df (I (a7 2047 j6) (I (a7 2047 D3) a3))))))) (O Fj)) (I (i0 h8 i1 (O (H rS)) (a7 3039 j6)) (I (i0 h8 i1 (N (H rS)) (a7 3055 j6)) (I (i0 h8 i1 (O (E rS)) (a7 3063 j6)) (I (i0 h8 i1 (N (E rS)) (a7 3067 j6)) (I (i0 h8 i1 (O (G rT)) (a7 3069 j6)) (I (i0 h8 i1 (N (G rT)) (a7 3070 j6)) (I (i0 h8 i1 (O (F rT)) X8) (I (i0 h8 i1 (N (F rT)) (a7 3551 j6)) (I (i0 h8 i1 (O (H rT)) (a7 3567 j6)) (I (i0 h8 i1 (N (H rT)) Xv) (I (i0 h8 i1 (O (E rT)) (a7 3579 j6)) (I (i0 h8 i1 (N (E rT)) (a7 3581 j6)) (I (i0 h8 i1 (O (G rU)) (a7 3582 j6)) (I (i0 h8 i1 (N (G rU)) Yj) (I (i0 h8 i1 (O (F rU)) (a7 3807 j6)) (I (i0 h8 i1 (N (F rU)) (a7 3823 j6)) (I (i0 h8 i1 (O (H rU)) (a7 3831 j6)) (I (i0 h8 i1 (N (H rU)) (a7 3835 j6)) (I (i0 h8 i1 (O (E rU)) (a7 3837 j6)) (I (i0 h8 i1 (N (E rU)) (a7 3838 j6)) (I (Ad (a9 (N lK) (E (G lI))) (I Ej (I V2 (I Zk (I (a7 3839 Y7) (I Et (I Dl (I Yn a3))))))) pD) (I (i0 h8 i1 (O (G rV)) (a7 3935 j6)) (I (i0 h8 i1 (N (G rV)) (a7 3951 j6)) (I (i0 h8 i1 (O (F rV)) (a7 3959 j6)) (I (i0 h8 i1 (N (F rV)) (a7 3963 j6)) (I (i0 h8 i1 (O (H rV)) (a7 3965 j6)) (I (i0 h8 i1 (N (H rV)) (a7 3966 j6)) (I (Ae (a9 (N lK) (G (F lI))) (I Eg (I Fc (I X0 (I D4 (I Yv (I Fa (I Fb (I (a7 3967 j6) a3)))))))) (O (N Fj))) (I (i0 h8 i1 (N (E rV)) (Z (O (E rV)) Fs)) (I (i0 h8 i1 (O (F lN)) (d8 (a9 mB (F (F lI))) (I Cw (I Ci (I (b5 (O sN) W3) (I (b5 (O sN) Ea) (I (b5 (O sN) Zu) (I (b5 (N sX) Cd) (I (b5 (O sN) Zv) (I (a7 4015 Ce) a3)))))))) jL)) (I (i0 h8 i1 (N (N (F lN))) (Z (O (N (F lN))) J9)) (I (i0 h8 i1 (O (H lN)) Fs) (I (i0 h8 i1 (N (N (H lN))) (Z (O (N (H lN))) J9)) (I (i0 h8 i1 (O (E lN)) J9) (I (cI jA (a9 (N lK) (O (E y7))) (I (a7 4031 Zs) (I De (I (a7 4031 Y7) (I (a7 4031 Zx) (I (g2 (c0 ft (N tS) (b3 (a9 (O lJ) (H (F lI))) (I (b5 (O sN) (d8 (O (G x5)) (I W3 a3) (E (G r0)))) a3) (G (F r0))) (b9 (O tT) (c0 fz (N (E pX)) (b3 (a9 (O lJ) (E (F lI))) (I (b5 (N tD) Fh) a3) (F (F r0))) (b9 (O (N (F lL))) (c0 gf (O tJ) (b3 (a9 (O lJ) (G (H lI))) (I P4 a3) (H (F r0))) (b9 (O (F lL)) (c0 4032 (O (E mU)) (b3 (a9 (O lJ) (F (H lI))) (I (Z (O (N (E lN))) x7) a3) (E (F r0))) (b9 (N (N (G lL))) (c0 63 (N (H pX)) (b3 (a9 (O lJ) (H (H lI))) (I x7 a3) (G (H r0))) (b9 (O (N (G lL))) (b3 (a9 (O lJ) (E (H lI))) (I (a7 4031 Jj) (I (a7 4031 Zw) (I (a7 4031 z5) (I B1 (I Cd (I (a7 4031 I5) (I (a7 4031 (d6 (Z (O (G lL)) (b4 I5)))) a3))))))) jM)))))))))))) (I (g2 (c0 fv (N tJ) (b3 (a9 (N lJ) (N (G y7))) (I (b5 (O sU) Jl) a3) (F (E r0))) (b9 (O sH) (c0 ft (N tS) (b3 (a9 (N lJ) (O (F y7))) (I Cw a3) (H (E r0))) (b9 (O rZ) (c0 fz (N (E pX)) (b3 (a9 (N lJ) (O (N (F y7)))) (I (b5 (N tD) (d8 (N (N (G x5))) (I X9 a3) (E (E r0)))) (I (b5 (N tD) (Z (O (F lO)) (d8 (O (F x5)) (I Eu a3) (O (G x4))))) (I (a7 4023 (d6 (Z (O (N (F lO))) (b4 F6)))) (I (a7 4023 F6) (I (b5 (N tD) Y2) (I (a7 4023 G1) (I (a7 4023 W7) a3))))))) (O (N (G x4)))) (b9 (O sT) (c0 gf (O tJ) (b3 (a9 (N lJ) (N (N (F y7)))) (I (b5 (O sV) (Z (N (N (F lO))) Wm)) (I (b5 (O sV) (Z (O (N (H lO))) Jm)) (I (b5 (O sV) Xc) (I (b5 (O sV) (d8 (N (N (F x5))) (I (Z (N (N (H lO))) Jm) a3) (O (F x4)))) a3)))) (O (N (F x4)))) (b9 (O tW) (c0 4032 (O (E mU)) (b3 (a9 (N lJ) (O (H y7))) (I (b5 (O (N (E lO))) (Z (O (E lO)) Jn)) a3) (O (H x4))) (b9 (N (G pY)) (c0 63 (N (H pX)) (b3 (a9 (N lJ) (O (N (H y7)))) (I (b5 (N (G qI)) Jn) a3) (O (N (H x4)))) (b9 (O (F lM)) (b3 (a9 (N lJ) (N (N (H y7)))) (I (a7 4031 u7) (I (a7 4031 Xe) (I (a7 4031 z8) (I (a7 4031 F6) (I (a7 4031 W7) (I Cf (I (a7 4031 Ji) (I (a7 4031 (d6 (Z (O (G lM)) (b4 z5)))) (I (a7 4031 Y6) (I (d8 (N (N (H x5))) (I U8 (I Cf (I (a7 4031 Dg) (I (a7 4031 (d6 (Z (O (N (G lM))) (b4 z5)))) (I (a7 4031 (d6 (Z (N (N (G lM))) (b4 (m2 (O (N (H x5))) a3 (N (N (H x4)))))))) a3))))) jP) a3)))))))))) jQ)))))))))))))) (I (a7 4031 Fg) (I (a7 4031 Ff) (I U8 (I (a7 4031 Y6) (I (a7 4031 Da) (I (a7 4031 W7) (I (a7 4031 (d6 (Z (O (N (F lM))) (b4 F6)))) (I (a7 4031 F6) (I (a7 4031 I5) (I (a7 4031 (d6 (g2 (b3 (O (E x5)) (I (b4 Zn) a3) (O (E x4)))))) (I N7 (I Cd (I B1 (I (a7 4031 U7) (I (a7 4031 Dd) (I (Z (N (N (F lM))) (d8 (O (N (E x5))) a3 (O (N (E x4))))) (I (a7 4031 (d6 (Z (O (H lM)) (b4 G1)))) (I (a7 4031 Jj) (I (a7 4031 Vx) (I (a7 4031 Vr) (I (a7 4031 Vw) (I Ye (I (a7 4031 D5) (I (a7 4031 F5) (I (a7 4031 Ce) (I (a7 4031 W2) (I (a7 4031 I6) (I Cf (I (a7 4031 Yd) (I (a7 4031 x8) (I (a7 4031 z6) a3))))))))))))))))))))))))))))))))))))) jR) (I (Ae (a9 (N lK) (O (N (E y7)))) (I Zt (I Y5 (I X4 (I Jl (I (a7 4063 j6) (I (a7 4063 F7) a3)))))) (N (N Fj))) (I (i0 h8 i1 (O (N (H lM))) O8) (I (Ad (a9 (N lK) (N (N (E y7)))) (I Ec (I (d8 (N (N (E x5))) (I X9 a3) (N (N (E x4)))) (I (a7 4087 Y4) (I (a7 4087 Y7) (I Y1 (I Fh (I Z6 (I Ev (I W5 a3))))))))) jS) (I (i0 h8 i1 (N (N (H lM))) Ey) (I (i0 h8 i1 (O (E lM)) Ze) (I (i0 h8 i1 (O (N (E lM))) Zh) (I (i0 h8 i1 (N (N (E lM))) (a7 4095 j6)) a3)))))))))))))))))))))))))))))))))))))))))))))))))
theorem refute_core (C:Circuit) (hF:∀ g ∈ C.gates,Bu g)
  (hN:PEqualNP.NotBracket.notCount C ≤ 1) (hs:C.size ≤ 14)
  (hrep:PEqualNP.Represents.Represents (fun (u:Fin 6) (v:Fin 6)=>(13850747026:ℕ).testBit (6*u.val+v.val)) C):False:=by
 have hinv:∀ i,k6 c6 (Fi c6) (g7 A8 i):=by
  intro i;by_cases h:i < 12
  . have hm:=List.all_eq_true.mp hX i (List.mem_range.mpr h)
    simp only [Bool.or_eq_true,Nat.beq_eq,CC] at hm
    rcases hm with (h0 | h1) | hmem
    . exact Or.inl h0
    . exact Or.inr (Or.inl h1)
    . by_cases hx0:g7 A8 i=0
      . exact Or.inl hx0
      . by_cases hx1:g7 A8 i=c6
        . exact Or.inr (Or.inl hx1)
        . obtain ⟨u,hu,heq⟩:=List.mem_map.mp hmem
          exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u,hu,heq⟩),hx0,hx1⟩))
  . exact Or.inl (gE Hu (Nat.le_of_not_lt h))
 have hfin:g7 (M8 C.gates A8) C.output=g6:=by
  rw [← hW,g7,gP,CS]
  congr 1;unfold A8;rw [CS]
  apply List.map_congr_left;intro p _;exact hrep p.1 p.2
 have hb:=S3 (nu2:=1) (gQ C.gates hF K8.1 K8.2.1 12 A8 (Fi c6) Hu jB hinv C.output hfin) hs (by rw [cH];exact hN)
 rw [← K8.2.2] at hb
 exact gA hb
end CircP
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity in
theorem jK (C:Circuit) (hf:FanInTwo C)
  (_:NestedCover.ReadsBack 12 C)
  (hn:PEqualNP.NotBracket.notCount C ≤ 1)
  (hr:PEqualNP.Represents.Represents (fun (u v:Fin 6) =>
   (13850747026:ℕ).testBit (6*u.val+v.val)) C):15 ≤ C.size:=by
 by_contra h
 exact PEqualNP.Outside.V_meta_125036__k15_aux.refute_core C
  (fun g hg=>⟨(hf g hg).1,(hf g hg).2⟩) hn (by omega) hr
def Bw:PEqualNP.CircuitLowerBounds.Circuit:=⟨[⟨.or,[4,9]⟩,⟨.or,[0,8]⟩,⟨.or,[2,13]⟩,⟨.or,[3,7]⟩,⟨.or,[1,13]⟩,⟨.or,[14,16]⟩,⟨.or,[15,16]⟩,⟨.not,[18]⟩,⟨.and,[12,19]⟩,⟨.or,[11,17]⟩,⟨.and,[15,21]⟩,⟨.or,[20,22]⟩,⟨.or,[5,10]⟩,⟨.and,[14,24]⟩,⟨.or,[23,25]⟩],26⟩
theorem jH:PEqualNP.MetaComplexity.FanInTwo Bw:=by
 intro g hg
 simp only [Bw,List.mem_cons,List.not_mem_nil,or_false] at hg
 rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
end
end PEqualNP.Outside.V_meta_125036__k15_aux
open PEqualNP.Outside.V_meta_125036__k15_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_125036__k15 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 13850747026 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.NotBracket.notCount C ≤ 1 →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 13850747026 (6 * i.val + j.val)) C →
  15 ≤ C.size) := by
  refine ⟨⟨Bw, jH, ?_, ?_, ?_, ?_⟩, fun C hb hrb hn hr => jK C hb hrb hn hr⟩
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · unfold PEqualNP.NotBracket.notCount
    decide +kernel
  · decide +kernel
  · unfold PEqualNP.Represents.Represents
    decide +kernel
