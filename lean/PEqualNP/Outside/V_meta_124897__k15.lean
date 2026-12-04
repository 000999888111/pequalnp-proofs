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
namespace PEqualNP.Outside.V_meta_124897__k15_aux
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
def k7:ℕ->ℕ->ad α->Prop
 | 0,_,av=>goal ∈ av
 | k+1,nu,av=>k7 k nu av \/
   (∃ a ∈ av,∃ b ∈ av,a≠b/\∃ z ∈ bop a b,k7 k nu (insert z av)) \/
   (0 < nu/\∃ a ∈ av,∃ z ∈ uop a,k7 k (nu - 1) (insert z av))
def m9:ℕ->ℕ->ad α->ad α->Prop
 | 0,_,d,av=>av ⊆ d
 | u+1,un,d,av=>m9 u un d av \/
   (∃ a ∈ d,∃ b ∈ d,a≠b/\∃ z ∈ bop a b,m9 u un (insert z d) av) \/
   (0 < un/\∃ a ∈ d,∃ z ∈ uop a,m9 u (un - 1) (insert z d) av)
def Ex (isU:ac) (A:ad α) (z:α):Prop :=
 match isU with
 | false=>∃ a b,a≠b/\A={a,b}/\z ∈ bop a b
 | true=>∃ a,A={a}/\z ∈ uop a
def q4 (isU:ac) (s:ad α) (z:α) (s':ad α):Prop:=∃ A d:ad α,Ex bop uop isU A z/\z ∉ s/\s=A ∪ d/\s'=insert z d
def i8:ℕ->W α->ad α->Prop
 | _,[],s=>s={goal}
 | nu,z::zs,s=>∃ s',
   (q4 bop uop AC s z s'/\i8 nu zs s') \/
   (0 < nu/\q4 bop uop AB s z s'/\i8 (nu - 1) zs s')
variable {bop uop goal}
lemma B0 {k d nu2:ℕ} {av:ad α} (h:k7 bop uop goal k d av) (f:d<=nu2) :
  k7 bop uop goal k nu2 av:=by
 induction k generalizing d nu2 av with
 | zero=>exact h
 | succ k ih =>
  rcases h with e | ⟨a,ha,b,hb,g,z,hz,tail⟩ | ⟨hpos,a,ha,z,hz,tail⟩
  . exact inl (ih e f)
  . exact inr (inl ⟨a,ha,b,hb,g,z,hz,ih tail f⟩)
  . exact inr (inr ⟨by omega,a,ha,z,hz,ih tail (by omega)⟩)
lemma N1 {k n d nu2:ℕ} {av:ad α} (h:k7 bop uop goal k d av)
  (f:k<=n) (e:d<=nu2):k7 bop uop goal n nu2 av:=by
 have h1:k7 bop uop goal k nu2 av:=B0 h e
 induction f with
 | refl=>exact h1
 | step _ ih=>exact inl ih
lemma D0 {k nu:ℕ} {av1 av2:ad α} (h:k7 bop uop goal k nu av1) (d:av1 ⊆ av2) :
  k7 bop uop goal k nu av2:=by
 induction k generalizing nu av1 av2 with
 | zero=>exact d h
 | succ k ih =>
  rcases h with e | ⟨a,ha,b,hb,g,z,hz,tail⟩ | ⟨f,a,ha,z,hz,tail⟩
  . exact inl (ih e d)
  . exact inr (inl ⟨a,d ha,b,d hb,g,z,hz,ih tail (ce z d)⟩)
  . exact inr (inr ⟨f,a,d ha,z,hz,ih tail (ce z d)⟩)
lemma U1 {u un:ℕ} {d av1 av2:ad α}
  (h:m9 bop uop u un d av1) (f:av2 ⊆ av1):m9 bop uop u un d av2:=by
 induction u generalizing un d with
 | zero=>exact f.trans h
 | succ u ih =>
  rcases h with e | ⟨a,ha,b,hb,i,z,hz,tail⟩ | ⟨g,a,ha,z,hz,tail⟩
  . exact inl (ih e)
  . exact inr (inl ⟨a,ha,b,hb,i,z,hz,ih tail⟩)
  . exact inr (inr ⟨g,a,ha,z,hz,ih tail⟩)
lemma Dy {u un m mn:ℕ} {d av:ad α}
  (hr:m9 bop uop u un d av) (hb:k7 bop uop goal m mn av) :
  k7 bop uop goal (u+m) (un+mn) d:=by
 induction u generalizing un d with
 | zero=>simpa using B0 (D0 hb hr) (Nat.le_add_left mn un)
 | succ u ih =>
  rw[Nat.succ_add];rcases hr with e | ⟨a,ha,b,hb',g,z,hz,tail⟩ | ⟨hpos,a,ha,z,hz,tail⟩
  . exact inl (ih e)
  . exact inr (inl ⟨a,ha,b,hb',g,z,hz,ih tail⟩)
  . have f:un - 1+mn=un+mn - 1:=by omega
    exact inr (inr ⟨by omega,a,ha,z,hz,f ▸ ih tail⟩)
lemma Dk {u un:ℕ} {d av:ad α} (h:m9 bop uop u un d av) :
 m9 bop uop (u+1) un d av:=inl h
lemma Dm {u un:ℕ} {d av:ad α} (h:m9 bop uop u un d av)
  {a b z:α} (ha:a ∈ av) (hb:b ∈ av) (i:a≠b) (hz:z ∈ bop a b) :
  m9 bop uop (u+1) un d (insert z av):=by
 induction u generalizing un d with
 | zero =>
  exact inr (inl ⟨a,h ha,b,h hb,i,z,hz,ce z h⟩)
 | succ u ih =>
  rcases h with e | ⟨x,hx,y,hy,g,w,hw,tail⟩ | ⟨f,x,hx,w,hw,tail⟩
  . exact inl (ih e)
  . exact inr (inl ⟨x,hx,y,hy,g,w,hw,ih tail⟩)
  . exact inr (inr ⟨f,x,hx,w,hw,ih tail⟩)
lemma Dn {u un:ℕ} {d av:ad α} (h:m9 bop uop u un d av)
  {a z:α} (ha:a ∈ av) (hz:z ∈ uop a) :
  m9 bop uop (u+1) (un+1) d (insert z av):=by
 induction u generalizing un d with
 | zero =>
  exact inr (inr ⟨AF un,a,h ha,z,hz,ce z h⟩)
 | succ u ih =>
  rcases h with e | ⟨x,hx,y,hy,f,w,hw,tail⟩ | ⟨hpos,x,hx,w,hw,tail⟩
  . exact inl (ih e)
  . exact inr (inl ⟨x,hx,y,hy,f,w,hw,ih tail⟩)
  . have g:(un - 1)+1=un:=by omega
    exact inr (inr ⟨AF un,x,hx,w,hw,by simpa[g] using ih tail⟩)
lemma Di {u un:ℕ} {h s s':ad α} {z:α} {isU:ac}
  (hr:m9 bop uop u un h s) (hs:q4 bop uop isU s z s') :
  m9 bop uop (u+1) (un+isU.toNat) h s':=by
 rcases hs with ⟨A,f,g,_,d,rfl⟩;have e:f ⊆ s:=d ▸ cr
 cases isU with
 | false =>
  rcases g with ⟨a,b,i,rfl,hz⟩;have ha:a ∈ s:=d ▸ bx _ (by simp);have hb:b ∈ s:=d ▸ bx _ (by simp);simpa using U1 (Dm hr ha hb i hz) (ce z e)
 | true =>
  rcases g with ⟨a,rfl,hz⟩;have ha:a ∈ s:=d ▸ bx _ (by simp);simpa using U1 (Dn hr ha hz) (ce z e)
lemma Dj {d nu2:ℕ} {zs:W α} {s:ad α}
  (h:i8 bop uop goal d zs s) (g:d<=nu2) :
  i8 bop uop goal nu2 zs s:=by
 induction zs generalizing d nu2 s with
 | nil=>exact h
 | cons z zs ih =>
  rcases h with ⟨s',⟨f,e⟩ | ⟨hpos,f,e⟩⟩
  . exact ⟨s',inl ⟨f,ih e g⟩⟩
  . exact ⟨s',inr ⟨by omega,f,ih e (by omega)⟩⟩
lemma Dw {k nu:ℕ} {av:ad α} (h:k7 bop uop goal k nu av) :
  ∃ zs:W α,zs.length<=k/\∃ s ⊆ av,i8 bop uop goal nu zs s:=by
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
    . exact ⟨zs,BP e,t,sub,Dj i (by omega)⟩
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
lemma De {nu:ℕ} {zs:W α} {s:ad α} (h:i8 bop uop goal nu zs s) :
  k7 bop uop goal zs.length nu s:=by
 induction zs generalizing nu s with
 | nil=>change s={goal} at h;rw[h];exact dd goal
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,e,i,_,d,rfl⟩,g⟩ | ⟨j,⟨A,e,i,_,d,rfl⟩,g⟩⟩
  . have hb:=ih g;have f:insert z e ⊆ insert z s:=ce z (d ▸ cr);rcases i with ⟨a,b,k,rfl,hz⟩
    exact inr (inl ⟨a,d ▸ bx _ (by simp),
     b,d ▸ bx _ (by simp),k,z,hz,D0 hb f⟩)
  . have hb:=ih g;have f:insert z e ⊆ insert z s:=ce z (d ▸ cr);rcases i with ⟨a,rfl,hz⟩;exact inr (inr ⟨j,a,d ▸ bx _ (by simp),z,hz,D0 hb f⟩)
lemma o4 {nu:ℕ} {zs:W α} {s:ad α} (h:i8 bop uop goal nu zs s) :
  s.card<=zs.length+1:=by
 induction zs generalizing nu s with
 | nil=>change s={goal} at h;simp[h]
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,d,⟨a,b,_,rfl,_⟩,e,rfl,rfl⟩,g⟩ |
            ⟨_,⟨A,d,⟨a,rfl,_⟩,e,rfl,rfl⟩,g⟩⟩
  . have f:z ∉ d:=fun hm=>e (bw _ hm);have ht:=ih g;rw[bv f] at ht;have hu:=cf ({a,b}:ad α) d;have h1:=ct a {b};simp only[cd] at h1;simp only[bg];omega
  . have f:z ∉ d:=fun hm=>e (bw _ hm);have ht:=ih g;rw[bv f] at ht;have hu:=cf ({a}:ad α) d;simp only[cd,bg] at hu ⊢;omega
lemma Xf (D:α->Prop) (hd:D goal)
  (g:∀ a b,∀ z ∈ bop a b,D z->D a\/D b)
  (f:∀ a,∀ z ∈ uop a,D z->D a)
  {nu:ℕ} {zs:W α} {s:ad α} (h:i8 bop uop goal nu zs s):∃ w ∈ s,D w:=by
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
lemma Xg (D:α->Prop) (hd:D goal)
  (e:∀ a b,∀ z ∈ bop a b,D z->D a\/D b)
  {zs:W α} {s:ad α} (h:i8 bop uop goal 0 zs s):∃ w ∈ s,D w:=by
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
lemma U8 (D:α->Prop) (hd:D goal)
  (i:∀ a b,∀ z ∈ bop a b,D z->D a\/D b)
  {nu:ℕ} {zs:W α} {s:ad α} (h:i8 bop uop goal nu zs s) (hc:s.card=zs.length+1) :
  ∃ w ∈ s,D w:=by
 induction zs generalizing nu s with
 | nil=>change s={goal} at h;exact ⟨goal,by simp[h],hd⟩
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,d,⟨a,b,_,rfl,hz⟩,e,rfl,rfl⟩,g⟩ |
            ⟨_,⟨A,d,⟨a,rfl,_⟩,e,rfl,rfl⟩,g⟩⟩
  . have f:z ∉ d:=fun hm=>e (bw _ hm);have ht:=o4 g;rw[bv f] at ht;have hu:=cf ({a,b}:ad α) d;have h1:=ct a {b};simp only[cd] at h1
    have hcard':(insert z d).card=zs.length+1:=by
     rw[bv f];simp only[bg] at hc;omega
    obtain ⟨w,hw,hD⟩:=ih g hcard';rcases bh.mp hw with rfl | hw
    . rcases i a b w hz hD with ha | hb
      . exact ⟨a,bx _ (by simp),ha⟩
      . exact ⟨b,bx _ (by simp),hb⟩
    . exact ⟨w,bw _ hw,hD⟩
  . have f:z ∉ d:=fun hm=>e (bw _ hm);have ht:=o4 g;rw[bv f] at ht;have hu:=cf ({a}:ad α) d;simp only[cd,bg] at hu hc;omega
end Live
section Por
variable (bop:ℕ->ℕ->ad ℕ) (uop:ℕ->ad ℕ) (goal:ℕ)
def G2 (isU:ac) (ls:ℕ) (s:ad ℕ) (z:ℕ) (s':ad ℕ):Prop:=∃ A d:ad ℕ,Ex bop uop isU A z/\(ls=0\/ls ∈ A\/ls < z)/\z ∉ s/\s=A ∪ d/\s'=insert z d
def n4:ℕ->ℕ->W ℕ->ad ℕ->Prop
 | _,_,[],s=>s={goal}
 | nu,ls,z::zs,s=>∃ s',
   (G2 bop uop AC ls s z s'/\n4 nu z zs s') \/
   (0 < nu/\G2 bop uop AB ls s z s'/\n4 (nu - 1) z zs s')
variable {bop uop goal}
lemma n9 {nu ls:ℕ} {zs:W ℕ} {s:ad ℕ} (h:n4 bop uop goal nu ls zs s) :
  i8 bop uop goal nu zs s:=by
 induction zs generalizing nu ls s with
 | nil=>exact h
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,d,f,_,hz,hs,hs'⟩,e⟩ | ⟨g,⟨A,d,f,_,hz,hs,hs'⟩,e⟩⟩
  . exact ⟨s',inl ⟨⟨A,d,f,hz,hs,hs'⟩,ih e⟩⟩
  . exact ⟨s',inr ⟨g,⟨A,d,f,hz,hs,hs'⟩,ih e⟩⟩
lemma Xl {nu ls:ℕ} {zs:W ℕ} {s:ad ℕ}
  (h:n4 bop uop goal nu ls zs s) (hc:s.card=zs.length+1) :
  n4 bop uop goal 0 ls zs s:=by
 induction zs generalizing nu ls s with
 | nil=>exact h
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,d,i,j,e,hs,rfl⟩,g⟩ | ⟨_,⟨A,d,i,_,e,hs,rfl⟩,g⟩⟩
  . have f:z ∉ d:=fun hm=>e (hs ▸ bw _ hm);have ht:=o4 (n9 g);rw[bv f] at ht;rcases i with ⟨a,b,k,rfl,hz⟩;have hu:=cf ({a,b}:ad ℕ) d;have h1:=ct a {b};simp only[cd] at h1
    have hcard':(insert z d).card=zs.length+1:=by
     rw[bv f];rw[hs] at hc;simp only[bg] at hc;omega
    exact ⟨insert z d,inl ⟨⟨{a,b},d,⟨a,b,k,rfl,hz⟩,j,e,hs,rfl⟩,ih g hcard'⟩⟩
  . have f:z ∉ d:=fun hm=>e (hs ▸ bw _ hm);have ht:=o4 (n9 g);rw[bv f] at ht;rcases i with ⟨a,rfl,_⟩;have hu:=cf ({a}:ad ℕ) d;rw[hs] at hc;simp only[cd,bg] at hu hc;omega
lemma Yn {k j:ac} {s0 s1 i0:ad ℕ} {z1 z2:ℕ}
  (h1:q4 bop uop k s0 z1 s1) (h2:q4 bop uop j s1 z2 i0)
  (v:¬ G2 bop uop j z1 s1 z2 i0) :
  (∃ s' ⊆ s0,q4 bop uop k s' z1 i0) \/
  (z2 < z1/\∃ sm,q4 bop uop j s0 z2 sm/\q4 bop uop k sm z1 i0):=by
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
def D8:W ℕ->W ℕ->Prop
 | [],[]=>False
 | a::xs,b::ys=>a < b\/(a=b/\D8 xs ys)
 | _,_=>False
lemma Xk (d:W ℕ) {xs ys:W ℕ} (h:D8 xs ys) :
  D8 (d++xs) (d++ys):=by
 induction d with
 | nil=>exact h
 | cons a d ih=>exact inr ⟨rfl,ih⟩
lemma Yz:∀ (t:ℕ) (P:W ℕ->Prop),
  (∃ xs,xs.length=t/\P xs) ->
  ∃ xs,xs.length=t/\P xs/\∀ ys,ys.length=t->P ys->¬ D8 ys xs:=by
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
def r0 (bop:ℕ->ℕ->ad ℕ) (uop:ℕ->ad ℕ):ℕ->W ℕ->ad ℕ->ad ℕ->Prop
 | un,[],s0,s=>un=0/\s=s0
 | un,z::zs,s0,s=>∃ sm,
   (q4 bop uop AC s0 z sm/\r0 bop uop un zs sm s) \/
   (0 < un/\q4 bop uop AB s0 z sm/\r0 bop uop (un - 1) zs sm s)
lemma Xx {u1 u2:ℕ} {p q:W ℕ} {s0 s1 i0:ad ℕ}
  (h1:r0 bop uop u1 p s0 s1) (h2:r0 bop uop u2 q s1 i0) :
  r0 bop uop (u1+u2) (p++q) s0 i0:=by
 induction p generalizing u1 s0 with
 | nil=>rcases h1 with ⟨rfl,rfl⟩;simpa using h2
 | cons z p ih =>
  rcases h1 with ⟨sm,⟨hs,d⟩ | ⟨hpos,hs,d⟩⟩
  . exact ⟨sm,inl ⟨hs,ih d⟩⟩
  . have e:(u1 - 1)+u2=(u1+u2) - 1:=by omega
    exact ⟨sm,inr ⟨by omega,hs,e ▸ ih d⟩⟩
lemma Yo {un:ℕ} {isU:ac} {p:W ℕ} {s0 s1 i0:ad ℕ} {z:ℕ}
  (h1:r0 bop uop un p s0 s1) (h2:q4 bop uop isU s1 z i0) :
  r0 bop uop (un+isU.toNat) (p++[z]) s0 i0:=by
 apply Xx h1
 cases isU with
 | false=>exact ⟨i0,inl ⟨h2,rfl,rfl⟩⟩
 | true=>exact ⟨i0,inr ⟨Nat.zero_lt_one,h2,rfl,rfl⟩⟩
lemma Wy {u1 u2:ℕ} {p q:W ℕ} {s0 s1:ad ℕ}
  (h1:r0 bop uop u1 p s0 s1) (h2:i8 bop uop goal u2 q s1) :
  i8 bop uop goal (u1+u2) (p++q) s0:=by
 induction p generalizing u1 s0 with
 | nil=>rcases h1 with ⟨rfl,rfl⟩;simpa using h2
 | cons z p ih =>
  rcases h1 with ⟨sm,⟨hs,d⟩ | ⟨hpos,hs,d⟩⟩
  . exact ⟨sm,inl ⟨hs,ih d⟩⟩
  . have e:(u1 - 1)+u2=(u1+u2) - 1:=by omega
    exact ⟨sm,inr ⟨by omega,hs,e ▸ ih d⟩⟩
lemma Xh {un:ℕ} {p:W ℕ} {e s0 s:ad ℕ}
  (j:s0 ⊆ e) (h:r0 bop uop un p s0 s) :
  m9 bop uop p.length un e s:=by
 have go:∀ (p:W ℕ) (u un0 un1:ℕ) (s1 i0:ad ℕ),
   m9 bop uop u un0 e s1->r0 bop uop un1 p s1 i0 ->
   m9 bop uop (u+p.length) (un0+un1) e i0:=by
  intro p;induction p with
  | nil =>
   intro u un0 un1 s1 i0 hr f;rcases f with ⟨rfl,rfl⟩;simpa using hr
  | cons z p ih =>
   intro u un0 un1 s1 i0 hr f;rcases f with ⟨sm,⟨i,g⟩ | ⟨hpos,i,g⟩⟩
   . have hr':=Di hr i;have d:=ih (u+1) un0 un1 sm i0 (by simpa using hr') g;simpa[bg,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using d
   . have hr':=Di hr i;have d:=ih (u+1) (un0+1) (un1 - 1) sm i0 (by simpa using hr') g;have k:(un0+1)+(un1 - 1)=un0+un1:=by omega
     rw[k] at d;simpa[bg,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using d
 simpa using go p 0 0 un s0 s j h
lemma Xb:∀ (L:W ℕ) (un:ℕ) (z1:ℕ) (f s:ad ℕ),
  r0 bop uop un (L++[z1]) f s ->
  ∃ (g:ac) (d:ℕ) (e:ad ℕ),
   d+g.toNat=un/\r0 bop uop d L f e/\q4 bop uop g e z1 s:=by
 intro L;induction L with
 | nil =>
  intro un z1 f s hr;simp only[cq] at hr;rcases hr with ⟨sm,⟨hs1,rfl,rfl⟩ | ⟨m,hs1,h0,rfl⟩⟩
  . exact ⟨AC,0,f,rfl,⟨rfl,rfl⟩,hs1⟩
  . exact ⟨AB,0,f,by simp only[BK];omega,⟨rfl,rfl⟩,hs1⟩
 | cons u us ihp =>
  intro un z1 f s hr;rcases hr with ⟨sm,⟨l,h⟩ | ⟨m,l,h⟩⟩
  . obtain ⟨g,d,e,j,i,k⟩:=ihp un z1 sm s h;exact ⟨g,d,e,j,⟨sm,inl ⟨l,i⟩⟩,k⟩
  . obtain ⟨g,d,e,j,i,k⟩:=ihp (un - 1) z1 sm s h;exact ⟨g,d+1,e,by omega,⟨sm,inr ⟨AF _,l,by simpa using i⟩⟩,k⟩
lemma Xv {m t:ℕ} {ze s0:ad ℕ} {g:W ℕ} (hs0:s0 ⊆ ze)
  (z0:∀ zs,zs.length < t->∀ s ⊆ ze,¬ i8 bop uop goal m zs s)
  (z:∀ ys,ys.length=t->(∃ s' ⊆ ze,i8 bop uop goal m ys s')->¬ D8 ys g) :
  ∀ (k:W ℕ) (l:W ℕ) (h f:ℕ) (s:ad ℕ),
   h+f<=m ->
   l++k=g ->
   g.length=t ->
   r0 bop uop h l s0 s ->
   i8 bop uop goal f k s ->
   n4 bop uop goal f (l.getLastD 0) k s:=by
 intro k;induction k with
 | nil=>intro l h f s _ _ _ _ zl;exact zl
 | cons z2 k ih =>
  intro l h f s hsum j v x zl
  have mk_step:∀ (n:ac) (i:ℕ) (d:ad ℕ),
    n.toNat+i<=f ->
    q4 bop uop n s z2 d ->
    i8 bop uop goal i k d ->
    G2 bop uop n (l.getLastD 0) s z2 d /\
    n4 bop uop goal i z2 k d:=by
   intro n i d hnu2 p e
   have zn:G2 bop uop n (l.getLastD 0) s z2 d:=by
    cases zj:l.reverse with
    | nil =>
     have hp:l=[]:=List.reverse_eq_nil_iff.mp zj;subst hp;rcases p with ⟨A,zt,zz,hz,hs,hs'⟩;exact ⟨A,zt,zz,inl rfl,hz,hs,hs'⟩
    | cons z1 prev_rev =>
     have hp:l=prev_rev.reverse++[z1]:=by
      have:=congrArg List.reverse zj;simpa using this
     have zq:l.getLastD 0=z1:=by rw[hp];simp
     rw[zq];by_contra zx
     obtain ⟨q,zf,zg,hu_eq,u,zu⟩ :=
      Xb prev_rev.reverse h z1 s0 s (hp ▸ x)
     rcases Yn zu p zx with ⟨s',hs'sub,o⟩ | ⟨x1,sm,zc,zb⟩
     . have zm:m9 bop uop prev_rev.reverse.length zf ze s' :=
        U1 (Xh hs0 u) hs'sub
       have w:i8 bop uop goal (q.toNat+i) (z1::k) s':=by
        cases q with
        | false=>exact ⟨d,inl ⟨o,by simpa using e⟩⟩
        | true=>exact ⟨d,inr ⟨by simp only[BK];omega,o,by simpa using e⟩⟩
       have zr:k7 bop uop goal (1+k.length) (q.toNat+i) s':=by
        simpa[Nat.add_comm] using De w
       have zi:k7 bop uop goal (prev_rev.reverse.length+(1+k.length)) m ze :=
        B0 (Dy zm zr) (by omega)
       obtain ⟨zs',hzs'_le,s_w,zv,zk⟩:=Dw zi
       have zp:zs'.length < t:=by
        rw[<- j,hp] at v;simp only[length_append,bg,length_nil] at v;omega
       exact z0 zs' zp s_w zv zk
     . let ys:=prev_rev.reverse++(z2::z1::k)
       have y:i8 bop uop goal (n.toNat+(q.toNat+i)) (z2::z1::k) zg:=by
        have h1:i8 bop uop goal (q.toNat+i) (z1::k) sm:=by
         cases q with
         | false=>exact ⟨d,inl ⟨zb,by simpa using e⟩⟩
         | true=>exact ⟨d,inr ⟨by simp only[BK];omega,zb,by simpa using e⟩⟩
        cases n with
        | false=>exact ⟨sm,inl ⟨zc,by simpa using h1⟩⟩
        | true=>exact ⟨sm,inr ⟨by simp only[BK];omega,zc,by simpa using h1⟩⟩
       have zh:i8 bop uop goal m ys s0 :=
        Dj (Wy u y) (by omega)
       have zd:ys.length=t:=by
        rw[<- j,hp] at v;simp only[ys,length_append,bg,length_nil] at v ⊢;omega
       have zy:D8 ys g:=by
        have x2:g=prev_rev.reverse++(z1::z2::k):=by rw[<- j,hp];simp
        rw[x2];exact Xk prev_rev.reverse (inl x1)
       exact z ys zd ⟨s0,hs0,zh⟩ zy
   have hreach':r0 bop uop (h+n.toNat) (l++[z2]) s0 d:=Yo x p;have heq':(l++[z2])++k=g:=by simpa[bd] using j
   have hlast':(l++[z2]).getLastD 0=z2:=by simp
   have r:=ih (l++[z2]) (h+n.toNat) i d (by omega) heq' v hreach' e;rw[hlast'] at r;exact ⟨zn,r⟩
  rcases zl with ⟨d,⟨p,e⟩ | ⟨zw,p,e⟩⟩
  . obtain ⟨zo,za⟩:=mk_step AC f d (by simp) p e;exact ⟨d,inl ⟨zo,za⟩⟩
  . obtain ⟨zo,za⟩:=mk_step AB (f - 1) d (by simp;omega) p e;exact ⟨d,inr ⟨zw,zo,za⟩⟩
lemma Yr {k nu:ℕ} {g:ad ℕ} (h:k7 bop uop goal k nu g) :
  ∃ zs:W ℕ,zs.length<=k/\∃ s ⊆ g,n4 bop uop goal nu 0 zs s:=by
 classical
 obtain ⟨m,q,s0,hs0,l⟩:=Dw h
 have j:∃ t:ℕ,∃ zs:W ℕ,zs.length=t/\∃ s ⊆ g,i8 bop uop goal nu zs s :=
  ⟨m.length,m,rfl,s0,hs0,l⟩
 let t:=Nat.find j;have o:t<=k:=le_trans (Nat.find_min' j ⟨m,rfl,s0,hs0,l⟩) q;have i:∃ zs:W ℕ,zs.length=t/\∃ s ⊆ g,i8 bop uop goal nu zs s:=Nat.find_spec j
 have e:∀ zs,zs.length < t->∀ s ⊆ g,¬ i8 bop uop goal nu zs s:=by
  intro zs r s hs n;exact Nat.find_min j r ⟨zs,rfl,s,hs,n⟩
 obtain ⟨zs,d,⟨s,hs,n⟩,f⟩ :=
  Yz t (fun xs=>∃ s ⊆ g,i8 bop uop goal nu xs s) i
 refine ⟨zs,d ▸ o,s,hs,?_⟩;have p:=Xv hs e f zs [] 0 nu s (by omega) rfl d ⟨rfl,rfl⟩ n;simpa using p
end Por
section Lists
lemma aJ {β:Type} (L:W β) (f:β->ac) (c:ℕ)
  (h1:(L.take c).all f=AB) (h2:(L.drop c).all f=AB):L.all f=AB:=by
 rw[<- List.take_append_drop c L,all_append,h1,h2];rfl
lemma aU {β:Type} (L:W β) (f:β->ac) (s c:ℕ)
  (h1:((L.drop s).take c).all f=AB) (h2:(L.drop (s+c)).all f=AB) :
  (L.drop s).all f=AB:=by
 have h2':((L.drop s).drop c).all f=AB:=by rwa [List.drop_drop]
 rw[<- List.take_append_drop c (L.drop s),all_append,h1,h2'];rfl
lemma Cx {β:Type} {L:W β} {f:β->ac} {c:ℕ}
  (h1:(L.take c).all f=AB) (h2:(L.drop c).all f=AB):L.all f=AB :=
 aJ L f c h1 h2
lemma n5 {β:Type} {L:W β} {f:β->ac} {s c:ℕ}
  (h1:((L.drop s).take c).all f=AB) (h2:(L.drop (s+c)).all f=AB) :
  (L.drop s).all f=AB :=
 aU L f s c h1 h2
lemma a4 {α:Type} {P:α->Prop}:∀ x ∈ ([]:W α),P x:=fun _ h=>nomatch h
lemma aL {α:Type} {P:α->Prop} {a:α} {l:W α} (ha:P a) (hl:∀ x ∈ l,P x) :
 ∀ x ∈ a::l,P x:=fun _ h=>(aN.mp h).elim (fun e=>e ▸ ha) (hl _)
lemma L5 {α:Type} {f:α->ℕ} {goal:ℕ} {ws:W α}
  (hn:(ws.map f).Nodup) (hs:(ws.map f).toFinset={goal}) :
  ∃ a,ws=[a]/\f a=goal:=by
 have hc:=bR hn;rw[hs] at hc
 cases ws with
 | nil=>simp at hc
 | cons w ws =>
  cases ws with
  | nil=>exact ⟨w,rfl,by simpa using hs⟩
  | cons=>simp at hc
lemma Es {α:Type} {a b:α} {ws:W α} (ha:a ∈ ws) (hb:b ∈ ws) (e:a≠b) :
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
lemma i1 (a b:ℕ):land a b=a&&&b:=rfl
lemma i6 (a b:ℕ):lor a b=a|||b:=rfl
lemma r3 (a b:ℕ):xor a b=a^^^b:=rfl
lemma g3 {α:Type} (f t:α) (c:ac) :
  (AA (motive:=fun _=>α) f t c)=if c=AB then t else f:=by
 cases c<;>rfl
def c5 (x l:ℕ):ℕ:=(x>>>(6*l))&&&63
lemma N6 (x l:ℕ):c5 x l=(x/64^l) % 64:=by
 unfold c5;have e:(63:ℕ)=2^6 - 1:=by decide
 have d:(64:ℕ)^l=2^(6*l):=by
  have:(64:ℕ)=2^6:=by decide
  rw[this,<- BQ]
 rw[Nat.shiftRight_eq_div_pow,e,Nat.and_two_pow_sub_one_eq_mod,d]
lemma o9 (x:ℕ):c5 x 0=x % 64:=by rw[N6];simp
lemma o8 (x l:ℕ):c5 x (l+1)=c5 (x/64) l:=by
 rw[N6,N6,Nat.div_div_eq_div_mul,cn,co]
lemma u7 (x y l:ℕ):c5 (x&&&y) l=c5 x l&&&c5 y l:=by
 unfold c5;apply aw;intro r;simp only[ar,BB]
 cases x.testBit (6*l+r)<;>cases y.testBit (6*l+r)<;>cases (63:ℕ).testBit r<;>rfl
lemma p0 (x y l:ℕ):c5 (x|||y) l=c5 x l|||c5 y l:=by
 unfold c5;apply aw;intro r;simp only[ar,au,BB]
 cases x.testBit (6*l+r)<;>cases y.testBit (6*l+r)<;>cases (63:ℕ).testBit r<;>rfl
lemma U4:∀ (L x y:ℕ),x < 64^L->y < 64^L ->
  (∀ l < L,c5 x l+c5 y l < 64) ->
  x+y < 64^L/\∀ l < L,c5 (x+y) l=c5 x l+c5 y l:=by
 intro L;induction L with
 | zero =>
  intro x y hx hy _;have j:x=0:=by simp at hx;omega
  have i:y=0:=by simp at hy;omega
  subst j i;exact ⟨by decide,fun l hl=>by omega⟩
 | succ L ih =>
  intro x y hx hy d;have hx':x/64 < 64^L:=cl (by simpa[cn,co] using hx);have hy':y/64 < 64^L:=cl (by simpa[cn,co] using hy);have h0:x % 64+y % 64 < 64:=by simpa[o9] using d 0 (AF L)
  have e:∀ l < L,c5 (x/64) l+c5 (y/64) l < 64:=fun l hl=>by
   simpa[o8] using d (l+1) (AU hl)
  obtain ⟨hlt',f⟩:=ih (x/64) (y/64) hx' hy' e;have h:(x+y)/64=x/64+y/64:=by omega
  have g:(x+y) % 64=x % 64+y % 64:=by omega
  refine ⟨?_,fun l hl=>?_⟩
  . have:64^(L+1)=64*64^L:=by rw[cn,co]
    omega
  . cases l with
    | zero=>rw[o9,o9,o9,g]
    | succ l=>rw[o8,o8,o8,h];exact f l (dc hl)
lemma m0:∀ (L x y:ℕ),x < 64^L->y < 64^L ->
  (∀ l < L,c5 y l<=c5 x l) ->
  x - y < 64^L/\∀ l < L,c5 (x - y) l=c5 x l - c5 y l:=by
 intro L;induction L with
 | zero =>
  intro x y hx hy _;have m:x=0:=by simp at hx;omega
  have j:y=0:=by simp at hy;omega
  subst m j;exact ⟨by decide,fun l hl=>by omega⟩
 | succ L ih =>
  intro x y hx hy g;have hx':x/64 < 64^L:=cl (by simpa[cn,co] using hx);have hy':y/64 < 64^L:=cl (by simpa[cn,co] using hy);have h0:y % 64<=x % 64:=by simpa[o9] using g 0 (AF L)
  have d:∀ l < L,c5 (y/64) l<=c5 (x/64) l:=fun l hl=>by
   simpa[o8] using g (l+1) (AU hl)
  obtain ⟨hlt',e⟩:=ih (x/64) (y/64) hx' hy' d
  have hge_div:y/64<=x/64:=by
   by_contra n;have o:x/64 < y/64:=Nat.lt_of_not_le n
   have:∀ (k a b:ℕ),a < 64^k->b < 64^k->(∀ l < k,c5 b l<=c5 a l)->b<=a:=by
    intro k;induction k with
    | zero=>intro a b ha hb _;simp at ha hb;omega
    | succ k ihk =>
     intro a b ha hb h;have ha':a/64 < 64^k:=cl (by simpa[cn,co] using ha);have hb':b/64 < 64^k:=cl (by simpa[cn,co] using hb);have hhd:b % 64<=a % 64:=by simpa[o9] using h 0 (AF k)
     have htl:=ihk (a/64) (b/64) ha' hb' (fun l hl=>by simpa[o8] using h (l+1) (AU hl))
     omega
   exact absurd (this L (x/64) (y/64) hx' hy' d) (Nat.not_le_of_gt o)
  have i:(x - y)/64=x/64 - y/64:=by omega
  have f:(x - y) % 64=x % 64 - y % 64:=by omega
  refine ⟨lt_of_le_of_lt (Nat.sub_le x y) hx,fun l hl=>?_⟩
  cases l with
  | zero=>rw[o9,o9,o9,f]
  | succ l=>rw[o8,o8,o8,i];exact e l (dc hl)
def f7:ℕ->ℕ
 | 0=>0
 | L+1=>32+64*f7 L
def l4 (K:ℕ):W (ℕ×ℕ)->ℕ
 | []=>0
 | (_,lb)::rest=>(32+K - lb)+64*l4 K rest
lemma u5:∀ (L x:ℕ),x < 64^L ->
  (x&&&f7 L=f7 L<->∀ l < L,32<=c5 x l):=by
 intro L;induction L with
 | zero =>
  intro x hx;have g:x=0:=by simp at hx;omega
  subst g;simp[f7]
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
  rw[e];unfold f7;have hm:(32+64*f7 L) % 64=32:=by omega
  have hd:(32+64*f7 L)/64=f7 L:=by omega
  rw[hm,hd,ih (x/64) hx'];have f:∀ v < 64,(v&&&32=32<->32<=v):=by decide
  rw[f (x % 64) (Nat.mod_lt x (by decide))];constructor
  . rintro ⟨h0,i⟩ l hl
    cases l with
    | zero=>rw[o9];exact h0
    | succ l=>rw[o8];exact i l (dc hl)
  . intro h;exact ⟨by simpa[o9] using h 0 (AF L),
     fun l hl=>by simpa[o8] using h (l+1) (AU hl)⟩
lemma L8 (K:ℕ) (d:W (ℕ×ℕ))
  (hK:K<=30) (h:∀ p ∈ d,1<=p.2/\p.2<=19+K) :
  l4 K d < 64^d.length /\
  ∀ l < d.length,c5 (l4 K d) l=32+K - (d.getD l (0,0)).2:=by
 induction d with
 | nil=>exact ⟨by simp[l4],fun l hl=>by simp at hl⟩
 | cons p e ih =>
  have hp:=h p (by simp);obtain ⟨hlt,f⟩:=ih (fun q hq=>h q (ch _ hq));have hval:32+K - p.2 < 64:=by omega
  unfold l4;refine ⟨?_,fun l hl=>?_⟩
  . simp only[bg,cn,co];omega
  . cases l with
    | zero=>rw[o9];simp only[AV];omega
    | succ l =>
     rw[o8];have g:((32+K - p.2)+64*l4 K e)/64=l4 K e:=by omega
     rw[g];simpa[AW] using f l (dc hl)
lemma u4 {x y L:ℕ} (hx:x < 64^L):x&&&y < 64^L :=
 lt_of_le_of_lt Nat.and_le_left hx
lemma X6 {u v:ℕ} (hu:u<=1) (hv:v<=1):(u|||v)<=1/\((u|||v)=1->u=1\/v=1):=by
 rcases (by omega:u=0\/u=1) with rfl | rfl<;>rcases (by omega:v=0\/v=1) with rfl | rfl<;>decide
lemma O0 {u v:ℕ} (hu:u<=1) (hv:v<=1):(u&&&v)<=1/\((u&&&v)=1->u=1/\v=1):=by
 rcases (by omega:u=0\/u=1) with rfl | rfl<;>rcases (by omega:v=0\/v=1) with rfl | rfl<;>decide
lemma Zf {x y:ℕ} (hx:x<=1) (hy:y<=1) :
  (x=0/\y=0->(x&&&y)=0/\x+y=0) /\
  (x=1\/y=1->x+y=(x&&&y)+1):=by
 rcases (by omega:x=0\/x=1) with rfl | rfl<;>rcases (by omega:y=0\/y=1) with rfl | rfl<;>decide
lemma Ye {aa ab ba bb:ℕ} (h1:aa<=1) (h2:ab<=1) (h3:ba<=1) (h4:bb<=1) :
  ((aa|||ab)&&&(ba|||bb))<=((aa|||ba)|||(ab&&&bb)):=by
 rcases (by omega:aa=0\/aa=1) with rfl | rfl<;>rcases (by omega:ab=0\/ab=1) with rfl | rfl <;>
 rcases (by omega:ba=0\/ba=1) with rfl | rfl<;>rcases (by omega:bb=0\/bb=1) with rfl | rfl<;>decide
lemma Yq {aa ab ba bb:ℕ} (h1:aa<=1) (h2:ab<=1) (h3:ba<=1) (h4:bb<=1) :
  ((aa|||ab)&&&(ba|||bb))<=((aa&&&ba)|||(ab|||bb)):=by
 rcases (by omega:aa=0\/aa=1) with rfl | rfl<;>rcases (by omega:ab=0\/ab=1) with rfl | rfl <;>
 rcases (by omega:ba=0\/ba=1) with rfl | rfl<;>rcases (by omega:bb=0\/bb=1) with rfl | rfl<;>decide
lemma Zg {u v x y:ℕ} (h1:u<=1) (h2:v<=1) (h3:x<=1) (h4:y<=1) :
  ((u|||x)|||(v&&&y))<=1:=by
 rcases (by omega:u=0\/u=1) with rfl | rfl<;>rcases (by omega:v=0\/v=1) with rfl | rfl <;>
 rcases (by omega:x=0\/x=1) with rfl | rfl<;>rcases (by omega:y=0\/y=1) with rfl | rfl<;>decide
lemma Zl {u v x y:ℕ} (h1:u<=1) (h2:v<=1) (h3:x<=1) (h4:y<=1) :
  ((u&&&x)|||(v|||y))<=1:=by
 rcases (by omega:u=0\/u=1) with rfl | rfl<;>rcases (by omega:v=0\/v=1) with rfl | rfl <;>
 rcases (by omega:x=0\/x=1) with rfl | rfl<;>rcases (by omega:y=0\/y=1) with rfl | rfl<;>decide
lemma r5 {x y L:ℕ} (hx:x < 64^L) (hy:y < 64^L):x|||y < 64^L:=by
 have d:(64:ℕ)^L=2^(6*L):=by
  have:(64:ℕ)=2^6:=by decide
  rw[this,<- BQ]
 rw[d] at hx hy ⊢;exact Nat.or_lt_two_pow hx hy
def n6:ℕ->ℕ
 | 0=>0
 | n+1=>1+64*n6 n
lemma V5 (L:ℕ):n6 L < 64^L:=by
 induction L with
 | zero=>decide
 | succ L ih =>
  unfold n6;rw[cn,co];omega
lemma F5 (L l:ℕ) (hl:l < L):c5 (n6 L) l=1:=by
 induction L generalizing l with
 | zero=>omega
 | succ L ih =>
  unfold n6
  cases l with
  | zero=>rw[o9];omega
  | succ l =>
   rw[o8];have d:(1+64*n6 L)/64=n6 L:=by omega
   rw[d];exact ih l (dc hl)
lemma Xa (L:ℕ):f7 L=32*n6 L:=by
 induction L with
 | zero=>rfl
 | succ L ih =>
  unfold f7 n6;rw[ih];omega
lemma Yi (L:ℕ):shiftRight (f7 L) 5=n6 L:=by
 change (f7 L)>>>5=n6 L;rw[Nat.shiftRight_eq_div_pow,Xa];have d:(2:ℕ)^5=32:=by decide
 rw[d,Nat.mul_div_cancel_left _ (by decide)]
lemma G8 (x y l:ℕ):c5 (x^^^y) l=c5 x l^^^c5 y l:=by
 unfold c5;apply aw;intro r;simp only[ar,ay,BB]
 cases x.testBit (6*l+r)<;>cases y.testBit (6*l+r)<;>cases (63:ℕ).testBit r<;>rfl
lemma Ef {x y L:ℕ} (hx:x < 64^L) (hy:y < 64^L):x^^^y < 64^L:=by
 have d:64^L=2^(6*L):=by
  have:(64:ℕ)=2^6:=by decide
  rw[this,<- BQ]
 rw[d] at hx hy ⊢;exact Nat.xor_lt_two_pow hx hy
lemma Ds:∀ (L x y:ℕ),x < 64^L->y < 64^L ->
  (∀ l < L,c5 x l=c5 y l)->x=y:=by
 intro L;induction L with
 | zero =>
  intro x y hx hy _;simp at hx hy;omega
 | succ L ih =>
  intro x y hx hy d;have hx':x/64 < 64^L:=cl (by simpa[cn,co] using hx);have hy':y/64 < 64^L:=cl (by simpa[cn,co] using hy);have h0:x % 64=y % 64:=by simpa[o9] using d 0 (AF L)
  have hdiv:x/64=y/64:=ih (x/64) (y/64) hx' hy' (fun l hl=>by
   simpa[o8] using d (l+1) (AU hl))
  omega
lemma Zm {aa ab ba bb:ℕ} (h1:aa<=1) (h2:ab<=1) (h3:ba<=1) (h4:bb<=1)
  (ha:¬(aa=1/\ab=1)) (hb:¬(ba=1/\bb=1)) :
  let d:=(aa&&&(1^^^(ba|||bb)))|||(ba&&&(1^^^(aa|||ab)))
  d<=1/\d+((aa|||ab)&&&(ba|||bb))=(aa|||ba)|||(ab&&&bb):=by
 rcases db.mp h1 with rfl | rfl <;>
 rcases db.mp h2 with rfl | rfl <;>
 rcases db.mp h3 with rfl | rfl <;>
 rcases db.mp h4 with rfl | rfl <;>
 first | exact False.elim (ha ⟨rfl,rfl⟩) | exact False.elim (hb ⟨rfl,rfl⟩) | decide
lemma Zt {aa ab ba bb:ℕ} (h1:aa<=1) (h2:ab<=1) (h3:ba<=1) (h4:bb<=1)
  (ha:¬(aa=1/\ab=1)) (hb:¬(ba=1/\bb=1)) :
  let d:=(ab&&&(1^^^(ba|||bb)))|||(bb&&&(1^^^(aa|||ab)))
  d<=1/\d+((aa|||ab)&&&(ba|||bb))=(aa&&&ba)|||(ab|||bb):=by
 rcases db.mp h1 with rfl | rfl <;>
 rcases db.mp h2 with rfl | rfl <;>
 rcases db.mp h3 with rfl | rfl <;>
 rcases db.mp h4 with rfl | rfl <;>
 first | exact False.elim (ha ⟨rfl,rfl⟩) | exact False.elim (hb ⟨rfl,rfl⟩) | decide
lemma V8 (a b:ℕ):a<=a|||b:=by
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
lemma V4 (a b:ℕ):a&&&b<=a:=by
 have h:a=(a&&&b)|||a:=by
  apply aw;intro r;simp only[au,ar]
  cases a.testBit r<;>cases b.testBit r<;>rfl
 conv_rhs=>rw[h]
 exact V8 (a&&&b) a
lemma Dt (a b:ℕ):a&&&b<=b:=by
 rw[bo];exact V4 b a
end BitPacked
section MaskOps
def e8 (M a b:ℕ):ad ℕ:=({a&&&b,a|||b}:ad ℕ).filter (fun z=>z≠0/\z≠M)
def g2 (M a:ℕ):ad ℕ:=({M^^^a}:ad ℕ).filter (fun z=>z≠0/\z≠M)
def j9 (M:ℕ) (av:ad ℕ) (x:ℕ):Prop:=x=0\/x=M\/x ∈ av
lemma Ep (M a b:ℕ):e8 M a b=e8 M b a:=by
 simp[e8,bo,bl,Finset.pair_comm]
lemma q9 (M a b:ℕ):(a&&&b)&&&M=(a&&&M)&&&(b&&&M):=by
 apply aw;intro r;simp only[ar]
 cases a.testBit r<;>cases b.testBit r<;>cases M.testBit r<;>rfl
lemma r8 (M a b:ℕ):(a|||b)&&&M=(a&&&M)|||(b&&&M):=by
 apply aw;intro r;simp only[ar,au]
 cases a.testBit r<;>cases b.testBit r<;>cases M.testBit r<;>rfl
lemma G3 {M M':ℕ} (d:M'&&&M=M') (a:ℕ):(M^^^a)&&&M'=M'^^^(a&&&M'):=by
 apply aw;intro r;have hm:=congrArg (fun n=>n.testBit r) d;simp only[ar,ay] at hm ⊢;revert hm;cases M'.testBit r<;>cases M.testBit r<;>cases a.testBit r<;>simp
lemma y7 {M x:ℕ} (h:x&&&M=x):x|||M=M:=by
 apply aw;intro r;have hm:=congrArg (fun n=>n.testBit r) h;simp only[ar,au] at hm ⊢;revert hm;cases x.testBit r<;>cases M.testBit r<;>simp
lemma Do {M M':ℕ} (av:ad ℕ) {a b z:ℕ}
  (ha:j9 M' av (a&&&M')) (hb:j9 M' av (b&&&M'))
  (hz:z ∈ e8 M a b) :
  j9 M' av (z&&&M') \/
  (∃ a' ∈ av,∃ b' ∈ av,a'≠b'/\(z&&&M') ∈ e8 M' a' b'):=by
 simp only[e8,bi,bh,bj] at hz
 by_cases h0:z&&&M'=0
 . exact inl (inl h0)
 . by_cases h1:z&&&M'=M'
   . exact inl (inr (inl h1))
   . rcases hz.1 with rfl | rfl
     . rw[q9] at h0 h1 ⊢;rcases ha with ha0 | ha1 | e
       . simp[ha0] at h0
       . left;rw[ha1,bo,q9];simpa[cm] using hb
       . rcases hb with hb0 | hb1 | d
         . simp[hb0] at h0
         . left;rw[hb1,bn,cm];exact inr (inr e)
         . by_cases he:a&&&M'=b&&&M'
           . left;rw[he,cm];exact inr (inr d)
           . exact inr ⟨a&&&M',e,b&&&M',d,he,
              bi.mpr ⟨by simp,h0,h1⟩⟩
     . rw[r8] at h0 h1 ⊢;rcases ha with ha0 | ha1 | e
       . left;rw[ha0,BR];exact hb
       . rw[ha1,bl,y7 (by rw[bn,cm])] at h1;exact absurd rfl h1
       . rcases hb with hb0 | hb1 | d
         . left;rw[hb0,cs];exact inr (inr e)
         . rw[hb1,y7 (by rw[bn,cm])] at h1;exact absurd rfl h1
         . by_cases he:a&&&M'=b&&&M'
           . left;rw[he,Nat.or_self];exact inr (inr d)
           . exact inr ⟨a&&&M',e,b&&&M',d,he,
              bi.mpr ⟨by simp,h0,h1⟩⟩
lemma Dp {M M':ℕ} (d:M'&&&M=M') (av:ad ℕ) {a z:ℕ}
  (ha:j9 M' av (a&&&M')) (hz:z ∈ g2 M a) :
  j9 M' av (z&&&M')\/(∃ a' ∈ av,(z&&&M') ∈ g2 M' a'):=by
 simp only[g2,bi,bj] at hz;rcases hz with ⟨rfl,_⟩;rw[G3 d];rcases ha with ha0 | ha1 | e
 . left;right;left;simp[ha0]
 . left;left;simp[ha1]
 . by_cases h0:M'^^^(a&&&M')=0
   . exact inl (inl h0)
   . by_cases h1:M'^^^(a&&&M')=M'
     . exact inl (inr (inl h1))
     . exact inr ⟨a&&&M',e,bi.mpr ⟨dd _,h0,h1⟩⟩
def g1 (M' w:ℕ):ac:=decide (w&&&M'=0\/w&&&M'=M')
lemma u6 (M' w:ℕ):g1 M' w=AB<->(w&&&M'=0\/w&&&M'=M'):=by
 unfold g1;simp
lemma Dc {M M' f:ℕ} (z2:M'&&&M=M')
  (zd:f&&&M'≠0) (zc:f&&&M'≠M') :
  ∀ (zs:W ℕ) (nu:ℕ) (s:ad ℕ) (av:ad ℕ),
   i8 (e8 M) (g2 M) f nu zs s ->
   (∀ w ∈ s,j9 M' av (w&&&M')) ->
   ∃ m,m+(s.filter (fun w=>g1 M' w=AB)).card<=zs.length /\
    k7 (e8 M') (g2 M') (f&&&M') m nu av:=by
 intro zs;induction zs with
 | nil =>
  intro nu s av z0 n;change s={f} at z0;subst z0
  have zf:g1 M' f=AC:=by
   cases h:g1 M' f
   . rfl
   . rcases (u6 M' f).mp h with h0 | h1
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
    have e:∀ w ∈ d,j9 M' av (w&&&M'):=fun w hw =>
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
     intro j l;rw[u6] at j l ⊢;simp only[e8,bi,bh,bj] at hz;rcases hz.1 with rfl | rfl
     . rw[q9];rcases j with h1 | h1<;>rcases l with h2 | h2<;>simp[h1,h2]
     . rw[r8];rcases j with h1 | h1<;>rcases l with h2 | h2<;>simp[h1,h2]
    by_cases t:g1 M' a=AB\/g1 M' b=AB\/g1 M' z=AB
    . have i:j9 M' av (z&&&M'):=by
       rcases t with j | l | y
       . rcases (u6 M' a).mp j with h0 | h1
         . simp only[e8,bi,bh,bj] at hz;rcases hz.1 with rfl | rfl
           . rw[q9,h0];left;simp
           . rw[r8,h0,BR];exact p
         . simp only[e8,bi,bh,bj] at hz;rcases hz.1 with rfl | rfl
           . rw[q9,h1,bo,bn,cm];exact p
           . rw[r8,h1,bl,y7 (by rw[bn,cm])];right;left;rfl
       . rcases (u6 M' b).mp l with h0 | h1
         . simp only[e8,bi,bh,bj] at hz;rcases hz.1 with rfl | rfl
           . rw[q9,h0];left;simp
           . rw[r8,h0,cs];exact k
         . simp only[e8,bi,bh,bj] at hz;rcases hz.1 with rfl | rfl
           . rw[q9,h1,bn,cm];exact k
           . rw[r8,h1,y7 (by rw[bn,cm])];right;left;rfl
       . rcases (u6 M' z).mp y with h0 | h1
         . exact inl h0
         . exact inr (inl h1)
      have hinv':∀ w ∈ insert z d,j9 M' av (w&&&M'):=fun w hw =>
       (bh.mp hw).elim (fun he=>he ▸ i) (e w)
      obtain ⟨m',hm',hb'⟩:=ih nu (insert z d) av u hinv';refine ⟨m',?_,hb'⟩;simp only[bg]
      cases j:g1 M' a<;>cases l:g1 M' b
      . simp only[j,l,ae,↓reduceIte] at g hcard_s';omega
      . simp only[j,l,ae,↓reduceIte] at g hcard_s';omega
      . simp only[j,l,ae,↓reduceIte] at g hcard_s';omega
      . have y:=r j l;simp only[j,l,y,↓reduceIte] at g hcard_s';omega
    . push Not at t
      obtain ⟨j,l,y⟩:=t;have hfa':g1 M' a=AC:=df.mpr j;have hfb':g1 M' b=AC:=df.mpr l;have hfz':g1 M' z=AC:=df.mpr y;simp only[hfa',hfb',hfz',ae,↓reduceIte,Nat.add_zero] at g hcard_s';rcases Do av k p hz with i | ⟨a',ha',b',hb',hab',hz'⟩
      . have hinv':∀ w ∈ insert z d,j9 M' av (w&&&M'):=fun w hw =>
         (bh.mp hw).elim (fun he=>he ▸ i) (e w)
        obtain ⟨m',hm',hbm'⟩:=ih nu (insert z d) av u hinv';exact ⟨m',by simp only[bg];omega,hbm'⟩
      . have hinv':∀ w ∈ insert z d,j9 M' (insert (z&&&M') av) (w&&&M'):=by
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
    have e:∀ w ∈ d,j9 M' av (w&&&M'):=fun w hw =>
     n w (hs ▸ bw _ hw)
    have q:a ∈ s:=hs ▸ bx _ (by simp);have k:=n a q;have zb:z=M^^^a:=(bj.mp (bi.mp hz).1)
    have o:g1 M' z=g1 M' a:=by
     rw[zb,Bool.eq_iff_iff,u6,u6,G3 z2];constructor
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
    . have i:j9 M' av (z&&&M'):=by
       rcases (u6 M' z).mp (o ▸ j) with h0 | h1
       . exact inl h0
       . exact inr (inl h1)
      have hinv':∀ w ∈ insert z d,j9 M' av (w&&&M'):=fun w hw =>
       (bh.mp hw).elim (fun he=>he ▸ i) (e w)
      obtain ⟨m',hm',hb'⟩:=ih (nu - 1) (insert z d) av u hinv';exact ⟨m',by simp only[bg];omega,B0 hb' (by omega)⟩
    . rcases Dp z2 av k hz with i | ⟨a',ha',hz'⟩
      . have hinv':∀ w ∈ insert z d,j9 M' av (w&&&M'):=fun w hw =>
         (bh.mp hw).elim (fun he=>he ▸ i) (e w)
        obtain ⟨m',hm',hb'⟩:=ih (nu - 1) (insert z d) av u hinv';exact ⟨m',by simp only[bg];omega,B0 hb' (by omega)⟩
      . have hinv':∀ w ∈ insert z d,j9 M' (insert (z&&&M') av) (w&&&M'):=by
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
def w8:W ac->ℕ
 | []=>0
 | b::l=>b.toNat+2*w8 l
lemma W9 (l:W ac) (i:ℕ):(w8 l).testBit i=l.getD i AC:=by
 induction l generalizing i with
 | nil=>simp[w8]
 | cons b l ih =>
  cases i with
  | zero=>simp only[w8,Nat.testBit_zero,AV];cases b<;>simp
  | succ i =>
   rw[Nat.testBit_add_one,AW,<- ih i];congr 1;simp only[w8];cases b
   . simp
   . simp;omega
lemma O6 (w p:ℕ):beq (land w (BX 2 p)) 0=!w.testBit p:=by
 change (w&&&2^p==0)=!w.testBit p;cases hb:w.testBit p
 . simp only[aj,beq_iff_eq];apply aw;intro k;rw[Nat.testBit_and,Nat.testBit_two_pow];by_cases hk:p=k
   . subst hk;simp[hb]
   . simp[hk]
 . simp only[ai,beq_eq_false_iff_ne];intro h0;have:=congrArg (·.testBit p) h0;rw[Nat.testBit_and,Nat.testBit_two_pow] at this;simp[hb] at this
def q8 (d:W (ℕ×ℕ)) (w:ℕ):ℕ:=AE (motive:=fun _=>ℕ) 0 (fun pq _ ih=>AA (motive:=fun _=>ℕ) (add 1 (BU 2 ih)) (BU 2 ih) (beq (land w (BX 2 pq.1)) 0)) d
def q7 (d:W (ℕ×ℕ)) (w:ℕ):ℕ:=AE (motive:=fun _=>ℕ) 0 (fun pq _ ih=>AA (motive:=fun _=>ℕ) (add 1 (BU 2 ih)) (BU 2 ih) (beq (land w (BX 2 pq.2)) 0)) d
lemma nE (d:W (ℕ×ℕ)) (w:ℕ):q8 d w=w8 (d.map fun pq=>w.testBit pq.1):=by
 induction d with
 | nil=>rfl
 | cons pq tl ih =>
  change AA (motive:=fun _=>ℕ) (add 1 (BU 2 (q8 tl w))) (BU 2 (q8 tl w)) (beq (land w (BX 2 pq.1)) 0)=_;rw[O6,ih,bL,w8];cases w.testBit pq.1<;>simp
lemma nD (d:W (ℕ×ℕ)) (w:ℕ):q7 d w=w8 (d.map fun pq=>w.testBit pq.2):=by
 induction d with
 | nil=>rfl
 | cons pq tl ih =>
  change AA (motive:=fun _=>ℕ) (add 1 (BU 2 (q7 tl w))) (BU 2 (q7 tl w)) (beq (land w (BX 2 pq.2)) 0)=_;rw[O6,ih,bL,w8];cases w.testBit pq.2<;>simp
lemma Ed {α:Type} (l:W α) (f:α->ac) (r:ℕ) :
  (l.map f).getD r AC=if h:r < l.length then f l[r] else AC:=by
 simp only[cw,BS];by_cases h:r < l.length<;>simp[h]
lemma r7 (d:W (ℕ×ℕ)) (w r:ℕ) :
  (q8 d w).testBit r=if h:r < d.length then w.testBit d[r].1 else AC:=by
 rw[nE,W9,Ed]
lemma r6 (d:W (ℕ×ℕ)) (w r:ℕ) :
  (q7 d w).testBit r=if h:r < d.length then w.testBit d[r].2 else AC:=by
 rw[nD,W9,Ed]
lemma bG (d:W (ℕ×ℕ)) (a b:ℕ):q8 d (a&&&b)=q8 d a&&&q8 d b:=by
 apply aw;intro r;rw[ar,r7,r7,r7];split_ifs<;>simp
lemma cL (d:W (ℕ×ℕ)) (a b:ℕ):q8 d (a|||b)=q8 d a|||q8 d b:=by
 apply aw;intro r;rw[au,r7,r7,r7];split_ifs<;>simp
lemma bA (d:W (ℕ×ℕ)) (a b:ℕ):q7 d (a&&&b)=q7 d a&&&q7 d b:=by
 apply aw;intro r;rw[ar,r6,r6,r6];split_ifs<;>simp
lemma bN (d:W (ℕ×ℕ)) (a b:ℕ):q7 d (a|||b)=q7 d a|||q7 d b:=by
 apply aw;intro r;rw[au,r6,r6,r6];split_ifs<;>simp
lemma bH {M:ℕ} {d:W (ℕ×ℕ)} (hM:∀ pq ∈ d,M.testBit pq.1=AB) (a:ℕ) :
  q8 d (M^^^a)=(2^d.length - 1)^^^q8 d a:=by
 apply aw;intro r;rw[ay,ax,r7,r7]
 by_cases hr:r < d.length
 . simp[hr,hM _ (cc hr)]
 . simp[hr]
lemma bB {M:ℕ} {d:W (ℕ×ℕ)} (hM:∀ pq ∈ d,M.testBit pq.2=AB) (a:ℕ) :
  q7 d (M^^^a)=(2^d.length - 1)^^^q7 d a:=by
 apply aw;intro r;rw[ay,ax,r6,r6]
 by_cases hr:r < d.length
 . simp[hr,hM _ (cc hr)]
 . simp[hr]
def H0 (M d:ℕ) (cells:W ℕ):W (ℕ×ℕ):=(cells.filter fun b=>M.testBit b&&d.testBit b).flatMap fun p=>(cells.filter fun b=>M.testBit b&&!d.testBit b).map fun q=>(p,q)
def X2 (pq:ℕ×ℕ):ac:=beq (pq.1/6) (pq.2/6)||beq (pq.1 % 6) (pq.2 % 6)
def t4 (M d:ℕ) (cells:W ℕ):W (ℕ×ℕ) :=
 let pos:=cells.filter fun b=>M.testBit b&&d.testBit b
 let neg:=cells.filter fun b=>M.testBit b&&!d.testBit b
 (pos.flatMap fun p=>(neg.filter fun q=>X2 (p,q)).map fun q=>(p,q)) ++
 (pos.flatMap fun p=>(neg.filter fun q=>!X2 (p,q)).map fun q=>(p,q))
lemma V3 (M d:ℕ) (cells:W ℕ) (pq:ℕ×ℕ) :
  pq ∈ t4 M d cells<->pq ∈ H0 M d cells:=by
 simp only[t4,H0,bp,BF,az,ca];constructor
 . rintro (⟨p,hp,q,⟨hq,_⟩,rfl⟩ | ⟨p,hp,q,⟨hq,_⟩,rfl⟩)
   . exact ⟨p,hp,q,hq,rfl⟩
   . exact ⟨p,hp,q,hq,rfl⟩
 . rintro ⟨p,hp,q,hq,rfl⟩
   cases ha:X2 (p,q)
   . right;exact ⟨p,hp,q,⟨hq,by simp[ha]⟩,rfl⟩
   . left;exact ⟨p,hp,q,⟨hq,ha⟩,rfl⟩
lemma W4 (M d:ℕ) (cells:W ℕ) :
  ∀ pq ∈ t4 M d cells,
   M.testBit pq.1=AB/\d.testBit pq.1=AB /\
   M.testBit pq.2=AB/\d.testBit pq.2=AC:=by
 intro pq e;rw[V3] at e;simp only[H0,BF,az,ca,ah,cj] at e;rcases e with ⟨p,⟨_,i,g⟩,q,⟨_,h,f⟩,rfl⟩;exact ⟨i,g,h,f⟩
end Encoding
structure I where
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
structure i2 where
 ls:ℕ
 pz:ℕ
 ws:W I
 deriving DecidableEq
inductive n8 where
 | nil:n8
 | cons:I->ℕ->n8->n8
inductive e6 where
 | nil:e6
 | cons:I->ℕ->ℕ->e6->e6
inductive d7 where
 | nil:d7
 | cons:I->ac->ℕ->d7->d7
section FastEval
def h9 (n:ℕ) (f:ℕ->ac):ac:=f n
def K7 {α:Type} (n:ℕ) (f:ℕ->α):α:=f n
lemma f3 (n:ℕ) (f:ℕ->ac):h9 n f=f n:=rfl
lemma Y8 {α:Type} (n:ℕ) (f:ℕ->α):K7 n f=f n:=rfl
lemma e9 (x y:ac):AA y AB x=(x||y):=by cases x<;>rfl
lemma z8 (x y:ac):(if x=AB then AB else y)=(x||y):=by cases x<;>rfl
lemma f9 {c t:ac} (h:AA AC t c=AB) :
 c=AB/\t=AB:=by cases c<;>simp_all
lemma g0 {c t:ac} (hc:c=AB) (ht:t=AB) :
 AA AC t c=AB:=by rw[hc];exact ht
def i3 (ls a b s:ℕ):ac:=AA (AA (AA (AA AB AC (ble s ls)) AB (beq b ls)) AB (beq a ls)) AB (beq ls 0)
def A0 (ls a s:ℕ):ac:=AA (AA (AA AB AC (ble s ls)) AB (beq a ls)) AB (beq ls 0)
lemma bI (ls a b s:ℕ) (h:ls=0\/ls=a\/ls=b\/ls < s):i3 ls a b s=AB:=by
 unfold i3;simp only[g3];rcases h with rfl | h | h | hlt
 . simp
 . subst h;simp[beq_eq]
 . subst h;simp[beq_eq]
 . have hble:ble s ls=AC:=by
    cases hb:ble s ls
    . rfl
    . have:=ble_eq.mp hb;omega
   split_ifs<;>simp_all
lemma aP (ls a s:ℕ) (h:ls=0\/ls=a\/ls < s):A0 ls a s=AB:=by
 unfold A0;simp only[g3];rcases h with rfl | h | hlt
 . simp
 . subst h;simp[beq_eq]
 . have hble:ble s ls=AC:=by
    cases hb:ble s ls
    . rfl
    . have:=ble_eq.mp hb;omega
   split_ifs<;>simp_all
lemma o5 (ls a b s:ℕ):i3 ls a b s=AB<->ls=0\/a=ls\/b=ls\/ls < s:=by
 unfold i3;simp only[g3]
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
def e7 (d:ac) (w:I):ℕ:=AA (motive:=fun _=>ℕ) w.s0 w.s1 d
def c8 (d:ac) (ws:W I):ℕ:=AE (motive:=fun _=>ℕ) 0 (fun w _ ih=>lor (e7 d w) ih) ws
lemma z5 (d:ac):c8 d []=0:=rfl
lemma o2 (d:ac) (w:I) (ws:W I):c8 d (w::ws)=(e7 d w)|||c8 d ws:=rfl
lemma y8 (d:ac) (l1 l2:W I):c8 d (l1++l2)=c8 d l1|||c8 d l2:=by
 induction l1 with
 | nil=>simp[z5]
 | cons x xs ih=>simp[o2,ih,bk]
lemma W1 (d:ac) (l:W I):c8 d l.reverse=c8 d l:=by
 induction l with
 | nil=>rfl
 | cons x xs ih=>rw[be,y8,ih,o2,o2,z5,cs,bl]
lemma m1 (d:ac) (ws:W I) (r:ℕ) :
  (c8 d ws).testBit r=ws.any (fun w=>(e7 d w).testBit r):=by
 induction ws with
 | nil=>simp[z5]
 | cons w ws ih=>simp[o2,ih]
def a6 (ws:W I):ℕ:=AE (motive:=fun _=>ℕ) 0 (fun w _ ih=>lor w.s0 ih) ws
def b5 (ws:W I):ℕ:=AE (motive:=fun _=>ℕ) 0 (fun w _ ih=>lor w.s1 ih) ws
def E0 (d:ac):W I->W ℕ
 | []=>[]
 | _::tl =>
  let e:=E0 d tl
  match tl,e with
  | [],_=>[0]
  | w2::_,i0::_=>lor (e7 d w2) i0::e
  | _,[]=>[0]
lemma Zx (d:ac):∀ ws:W I,
  E0 d ws=match ws with | []=>[] | _::tl=>c8 d tl::E0 d tl:=by
 intro ws;induction ws with
 | nil=>rfl
 | cons _ tl ih =>
  cases tl with
  | nil=>rfl
  | cons w2 tl2 =>
   conv_lhs=>unfold E0
   simp only[ih];rfl
lemma m4 (ws:W I):a6 ws=c8 AC ws:=by
 induction ws with
 | nil=>rfl
 | cons w ws ih=>change lor w.s0 (a6 ws)=lor w.s0 (c8 AC ws);rw[ih]
lemma j7 (ws:W I):b5 ws=c8 AB ws:=by
 induction ws with
 | nil=>rfl
 | cons w ws ih=>change lor w.s1 (b5 ws)=lor w.s1 (c8 AB ws);rw[ih]
def q6:W I->n8
 | []=>.nil
 | w::tl=>.cons w (a6 tl) (q6 tl)
def f4:W I->e6
 | []=>.nil
 | w::tl=>.cons w (b5 tl) (a6 tl) (f4 tl)
def D7 (l:n8):W I:=n8.rec (motive:=fun _=>W I) [] (fun w _ _ ih=>w::ih) l
def l7 (l:e6):W I:=e6.rec (motive:=fun _=>W I) [] (fun w _ _ _ ih=>w::ih) l
lemma V2 (ws:W I):D7 (q6 ws)=ws:=by
 induction ws with
 | nil=>rfl
 | cons w tl ih=>change w::D7 (q6 tl)=w::tl;rw[ih]
lemma j2 (ws:W I):l7 (f4 ws)=ws:=by
 induction ws with
 | nil=>rfl
 | cons w tl ih=>change w::l7 (f4 tl)=w::tl;rw[ih]
def Y7 (ws:W I) (k:ℕ->e6->ac):ac:=AE (motive:=fun _=>(ℕ->ℕ->e6->ac)->ac) (fun k=>k 0 0 .nil) (fun w _ ih k=>ih fun d e tl=>let g:=lor w.s0 d;let f:=lor w.s1 e;k g f (.cons w e d tl)) ws (fun d _ l2=>k d l2)
lemma O2 (ws:W I) (k:ℕ->e6->ac) :
  Y7 ws k=k (a6 ws) (f4 ws):=by
 have go:∀ (l:W I) (k2:ℕ->ℕ->e6->ac),
   AE (motive:=fun _=>(ℕ->ℕ->e6->ac)->ac)
    (fun k=>k 0 0 .nil)
    (fun w _ ih k =>
     ih fun d e tl =>
      let g:=lor w.s0 d;
      let f:=lor w.s1 e;
       k g f (.cons w e d tl))
    l k2=k2 (a6 l) (b5 l) (f4 l):=by
  intro l;induction l with
  | nil=>intro _;rfl
  | cons w tl ih =>
   intro k2;rw[ih];rfl
 exact go ws (fun d _ l2=>k d l2)
def f5 (ck:I->ac):W I->d7
 | []=>.nil
 | w::tl=>.cons w (ck w) (b5 tl) (f5 ck tl)
def k9 (l:d7):W I:=d7.rec (motive:=fun _=>W I) [] (fun w _ _ _ ih=>w::ih) l
lemma m5 (ck:I->ac) (ws:W I):k9 (f5 ck ws)=ws:=by
 induction ws with
 | nil=>rfl
 | cons w tl ih=>change w::k9 (f5 ck tl)=w::tl;rw[ih]
def Y3 (pz h:ℕ) (ws:W I) (k:ℕ->d7->ac):ac:=AE (motive:=fun _=>(ℕ->ℕ->d7->ac)->ac) (fun k=>k 0 0 .nil) (fun w _ ih k=>ih fun e d tl=>let g:=lor w.s0 e;let f:=lor w.s1 d;AA (k g f (.cons w AC d tl)) (k g f (.cons w AB d tl)) (beq (land (sub pz w.c) h) h)) ws (fun e _ i=>k e i)
lemma N7 (pz d:ℕ) (ws:W I) (k:ℕ->d7->ac) :
  Y3 pz d ws k=k (a6 ws) (f5 (fun w=>beq (land (sub pz w.c) d) d) ws):=by
 have go:∀ (l:W I) (k2:ℕ->ℕ->d7->ac),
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
    l k2=k2 (a6 l) (b5 l) (f5 (fun w=>beq (land (sub pz w.c) d) d) l):=by
  intro l;induction l with
  | nil=>intro _;rfl
  | cons w tl ih =>
   intro k2;rw[ih];simp only[f5]
   cases beq (land (sub pz w.c) d) d<;>rfl
 exact go ws (fun f _ i=>k f i)
def X1 (ws:W I) (k:ℕ->d7->ac):ac:=AE (motive:=fun _=>(ℕ->ℕ->d7->ac)->ac) (fun k=>k 0 0 .nil) (fun w _ ih k=>ih fun d e tl=>k (lor w.s0 d) (lor w.s1 e) (.cons w AC e tl)) ws (fun d _ f=>k d f)
lemma Eg (ws:W I) (k:ℕ->d7->ac) :
  X1 ws k=k (a6 ws) (f5 (fun _=>AC) ws):=by
 have go:∀ (l:W I) (k2:ℕ->ℕ->d7->ac),
   AE (motive:=fun _=>(ℕ->ℕ->d7->ac)->ac)
    (fun k=>k 0 0 .nil)
    (fun w _ ih k=>ih fun d e tl=>k (lor w.s0 d) (lor w.s1 e) (.cons w AC e tl))
    l k2=k2 (a6 l) (b5 l) (f5 (fun _=>AC) l):=by
  intro l;induction l with
  | nil=>intro _;rfl
  | cons w tl ih=>intro k2;rw[ih];rfl
 exact go ws (fun d _ f=>k d f)
def O5 (ws:W I) (k:ℕ->n8->ac):ac :=
 AE (motive:=fun _=>(ℕ->n8->ac)->ac)
  (fun k=>k 0 .nil)
  (fun w _ ih k=>ih fun d tl=>let ns:=lor w.s0 d;k ns (.cons w d tl))
  ws k
lemma O1 (ws:W I):∀ k,O5 ws k=k (a6 ws) (q6 ws):=by
 induction ws with
 | nil=>intro _;rfl
 | cons w tl ih=>intro k;change O5 tl _=_;rw[ih];rfl
def f6:W I->ℕ
 | []=>0
 | w::tl=>w.s1|||f6 tl
def e4:W I->ℕ
 | []=>0
 | w::tl=>(w.s1&&&f6 tl)|||e4 tl
lemma G7 (l1 l2:W I):f6 (l1++l2)=f6 l1|||f6 l2:=by
 induction l1 with
 | nil=>simp[f6]
 | cons w tl ih=>simp[f6,ih,bk]
lemma N3 (l1 l2:W I):e4 (l1++l2)=(f6 l1&&&f6 l2)|||e4 l1|||e4 l2:=by
 induction l1 with
 | nil=>simp[f6,e4]
 | cons w tl ih =>
  simp only[ci,e4,f6,G7,ih];apply aw;intro r;simp only[au,ar]
  cases w.s1.testBit r<;>cases (f6 tl).testBit r<;>cases (f6 l2).testBit r<;>cases (e4 tl).testBit r<;>cases (e4 l2).testBit r<;>rfl
lemma M8 (l:W I):f6 l.reverse=f6 l:=by
 induction l with
 | nil=>rfl
 | cons w tl ih=>rw[be,G7,ih];simp[f6,bl]
lemma W6 (l:W I):e4 l.reverse=e4 l:=by
 induction l with
 | nil=>rfl
 | cons w tl ih =>
  rw[be,N3,M8,ih];simp only[f6,e4,cs,Nat.and_zero];rw[bo,bl]
lemma W7 (ws:W I) (r:ℕ) :
  (f6 ws).testBit r=ws.any (fun w=>w.s1.testBit r):=by
 induction ws with
 | nil=>simp[f6]
 | cons w tl ih=>simp[f6,ih]
lemma F6 (ws:W I) (r:ℕ) :
  (e4 ws).testBit r=AC ->
   ∀ w1 ∈ ws,∀ w2 ∈ ws,w1.s1.testBit r=AB->w2.s1.testBit r=AB->w1=w2:=by
 induction ws with
 | nil=>intro _ _ h;cases h
 | cons w tl ih =>
  intro h w1 e w2 d h1 h2;simp only[e4,au,ar,Bool.or_eq_false_iff,Bool.and_eq_false_iff] at h;rcases aN.mp e with rfl | hw1'<;>rcases aN.mp d with rfl | hw2'
  . rfl
  . exfalso
    have hs:(f6 tl).testBit r=AB:=by
     rw[W7,bz];exact ⟨w2,hw2',h2⟩
    rcases h.1 with ha | hb
    . rw[h1] at ha;cases ha
    . rw[hs] at hb;cases hb
  . exfalso
    have hs:(f6 tl).testBit r=AB:=by
     rw[W7,bz];exact ⟨w1,hw1',h1⟩
    rcases h.1 with ha | hb
    . rw[h2] at ha;cases ha
    . rw[hs] at hb;cases hb
  . exact ih h.2 w1 hw1' w2 hw2' h1 h2
def r9 (ws:W I) (s d:ℕ) (k:ℕ->ℕ->ac):ac:=AE (motive:=fun _=>ℕ->ℕ->ac) (fun s d=>k s d) (fun w _ ih s d=>ih (lor s w.s1) (lor d (land s w.s1))) ws s d
lemma u8 (ws:W I):∀ s d k,
  r9 ws s d k=k (s|||f6 ws) (d|||(s&&&f6 ws)|||e4 ws):=by
 induction ws with
 | nil=>intro s d k;simp[r9,f6,e4]
 | cons w tl ih =>
  intro s d k;change r9 tl (lor s w.s1) (lor d (land s w.s1)) k=_;rw[ih];congr 1
  . simp only[f6,i6,bk]
  . simp only[f6,e4,i6,i1];apply aw;intro r;simp only[au,ar]
    cases s.testBit r<;>cases w.s1.testBit r<;>cases d.testBit r<;>cases (f6 tl).testBit r<;>cases (e4 tl).testBit r<;>rfl
def Eq (ws:e6) (s d:ℕ) (k:ℕ->ℕ->ac):ac:=e6.rec (motive:=fun _=>ℕ->ℕ->ac) (fun s d=>k s d) (fun w _ _ _ ih s d=>ih (lor s w.s1) (lor d (land s w.s1))) ws s d
lemma Zo (ws:e6):∀ s d k,Eq ws s d k=r9 (l7 ws) s d k:=by
 induction ws with
 | nil=>intro _ _ _;rfl
 | cons w _ _ tl ih=>intro s d k;exact ih _ _ k
def m6 (d:ℕ) (w:I):ac:=beq (land d w.s0) 0||beq (land d w.a0) 0
def x3 (d:ℕ) (w:I):ℕ:=if beq (land d w.s0) 0 then (if beq (land d w.a0) 0 then w.s1 else w.a0) else w.s0
def n7 (d:ℕ):W I->ℕ
 | []=>0
 | w::tl=>x3 d w|||n7 d tl
lemma M5 (d:ℕ) (l1 l2:W I) :
  n7 d (l1++l2)=n7 d l1|||n7 d l2:=by
 induction l1 with
 | nil=>simp[n7]
 | cons w tl ih=>simp[n7,ih,bk]
lemma V1 (d:ℕ) (l:W I):n7 d l.reverse=n7 d l:=by
 induction l with
 | nil=>rfl
 | cons w tl ih=>rw[be,M5,ih];simp[n7,bl]
lemma Yu (d:ℕ) (ws:W I) (r:ℕ) :
  (n7 d ws).testBit r=ws.any (fun w=>(x3 d w).testBit r):=by
 induction ws with
 | nil=>simp[n7]
 | cons w tl ih=>simp[n7,ih]
def o3 (d:ℕ) (ws:W I) (e:ℕ) (k:ℕ->ac):ac:=AE (motive:=fun _=>ℕ->ac) k (fun w _ ih e=>AA (AA AC (ih (lor e w.s0)) (beq (land d w.a0) 0)) (AA (ih (lor e w.a0)) (ih (lor e w.s1)) (beq (land d w.a0) 0)) (beq (land d w.s0) 0)) ws e
lemma N2 (d:ℕ) (ws:W I):∀ e k,
  o3 d ws e k=(ws.all (m6 d)&&k (e|||n7 d ws)):=by
 induction ws with
 | nil=>intro e k;simp[o3,n7]
 | cons w tl ih =>
  intro e k
  change AA (motive:=fun _=>ac)
   (AA AC (o3 d tl (lor e w.s0) k) (beq (land d w.a0) 0))
   (AA (o3 d tl (lor e w.a0) k) (o3 d tl (lor e w.s1) k) (beq (land d w.a0) 0))
   (beq (land d w.s0) 0)=_
  simp only[g3,ih,all_cons,m6,x3,n7,i6,bk]
  cases beq (land d w.s0) 0<;>cases beq (land d w.a0) 0<;>simp
def H3 (d:ℕ) (ws:e6) (e:ℕ) (k:ℕ->ac):ac:=e6.rec (motive:=fun _=>ℕ->ac) k (fun w _ _ _ ih e=>AA (AA AC (ih (lor e w.s0)) (beq (land d w.a0) 0)) (AA (ih (lor e w.a0)) (ih (lor e w.s1)) (beq (land d w.a0) 0)) (beq (land d w.s0) 0)) ws e
lemma Zn (d:ℕ) (ws:e6):∀ e k,H3 d ws e k=o3 d (l7 ws) e k:=by
 induction ws with
 | nil=>intro _ _;rfl
 | cons w _ _ tl ih =>
  intro e k
  change AA (motive:=fun _=>ac)
   (AA AC (H3 d tl (lor e w.s0) k) (beq (land d w.a0) 0))
   (AA (H3 d tl (lor e w.a0) k) (H3 d tl (lor e w.s1) k) (beq (land d w.a0) 0))
   (beq (land d w.s0) 0)=_
  simp only[ih];rfl
def l5 (f:ℕ) (ws:W I):ac:=r9 ws 0 0 fun _ d=>let e:=xor f d;o3 e ws 0 fun g=>beq g f
lemma G6 (d:ℕ) (ws:W I) :
  l5 d ws=(ws.all (m6 (d^^^e4 ws))&&beq (n7 (d^^^e4 ws) ws) d):=by
 unfold l5;rw[u8,N2];simp
def V6 (k h g f:ℕ) (i j:W I) (e:e6):ac :=
 r9 i g 0 fun s1 d1 =>
 r9 j s1 d1 fun i0 d2 =>
 Eq e i0 d2 fun _ d3 =>
  let d:=xor k d3;
   let go (l:ℕ):ac :=
    o3 d i l fun c1 =>
    o3 d j c1 fun c2 =>
    H3 d e c2 fun c3=>beq c3 k
   AA
    (AA AC (go h) (beq (land d f) 0))
    (AA (go f) (go g) (beq (land d f) 0))
    (beq (land d h) 0)
def A3 (e d f g ks0 ka0:ℕ):ac:=let o0:=lor d f;AA (AA (let o1:=lor d g;AA (beq (lor o1 ka0) e) AB (beq (lor o1 ks0) e)) AB (beq (lor o0 ka0) e)) AB (beq (lor o0 ks0) e)
def e5 (e f d:W I):W I:=e.reverse++(f.reverse++d)
lemma L6 (g:ℕ) (nw:I) (e f:W I) (d:e6) :
  V6 g nw.s0 nw.s1 nw.a0 e f d =
   l5 g (nw::e5 e f (l7 d)):=by
 unfold V6;rw[u8,u8,Zo,u8,G6]
 have i :
   ((((0|||(nw.s1&&&f6 e)|||e4 e) |||
    ((nw.s1|||f6 e)&&&f6 f)|||e4 f) |||
    (((nw.s1|||f6 e)|||f6 f)&&&f6 (l7 d))|||e4 (l7 d))) =
   e4 (nw::e5 e f (l7 d)):=by
  simp only[e5,e4,N3,G7,W6,M8];apply aw;intro r;simp only[au,ar,cp]
  cases nw.s1.testBit r<;>cases (f6 e).testBit r<;>cases (e4 e).testBit r <;>
  cases (f6 f).testBit r<;>cases (e4 f).testBit r <;>
  cases (f6 (l7 d)).testBit r<;>cases (e4 (l7 d)).testBit r<;>rfl
 rw[show xor g _=g^^^e4 (nw::e5 e f (l7 d)) from congrArg (g^^^·) i]
 set h:=g^^^e4 (nw::e5 e f (l7 d))
 simp only[g3,Zn,N2,e5,all_cons,all_append,all_reverse,
  m6,x3,n7,M5,V1,bk,BC]
 cases beq (land h nw.s0) 0<;>cases beq (land h nw.a0) 0 <;>
 simp
def X0 (ws:d7) (s d:ℕ) (k:ℕ->ℕ->ac):ac:=d7.rec (motive:=fun _=>ℕ->ℕ->ac) (fun s d=>k s d) (fun w _ _ _ ih s d=>ih (lor s w.s1) (lor d (land s w.s1))) ws s d
lemma Ec (ws:d7):∀ s d k,X0 ws s d k=r9 (k9 ws) s d k:=by
 induction ws with
 | nil=>intro _ _ _;rfl
 | cons w _ _ tl ih=>intro s d k;exact ih _ _ k
def z4 (d:ℕ) (ws:d7) (e:ℕ) (k:ℕ->ac):ac:=d7.rec (motive:=fun _=>ℕ->ac) k (fun w _ _ _ ih e=>AA (AA AC (ih (lor e w.s0)) (beq (land d w.a0) 0)) (AA (ih (lor e w.a0)) (ih (lor e w.s1)) (beq (land d w.a0) 0)) (beq (land d w.s0) 0)) ws e
lemma Eb (d:ℕ) (ws:d7):∀ e k,z4 d ws e k=o3 d (k9 ws) e k:=by
 induction ws with
 | nil=>intro _ _;rfl
 | cons w _ _ tl ih =>
  intro e k
  change AA (motive:=fun _=>ac)
   (AA AC (z4 d tl (lor e w.s0) k) (beq (land d w.a0) 0))
   (AA (z4 d tl (lor e w.a0) k) (z4 d tl (lor e w.s1) k) (beq (land d w.a0) 0))
   (beq (land d w.s0) 0)=_
  simp only[ih];rfl
def L2 (j m k l:ℕ) (e:I) (h i:W I) (f:d7):ac :=
 r9 h (lor k e.s1) (land k e.s1) fun s1 d1 =>
 r9 i s1 d1 fun i0 d2 =>
 X0 f i0 d2 fun _ d3 =>
 let d:=xor j d3;
  let go (g:ℕ):ac :=
   AA
    (AA AC
     (o3 d h (lor g e.s0) fun c1 =>
      o3 d i c1 fun c2 =>
      z4 d f c2 fun c3=>beq c3 j)
     (beq (land d e.a0) 0))
    (AA
     (o3 d h (lor g e.a0) fun c1 =>
      o3 d i c1 fun c2 =>
      z4 d f c2 fun c3=>beq c3 j)
     (o3 d h (lor g e.s1) fun c1 =>
      o3 d i c1 fun c2 =>
      z4 d f c2 fun c3=>beq c3 j)
     (beq (land d e.a0) 0))
    (beq (land d e.s0) 0)
  AA
   (AA AC (go m) (beq (land d l) 0))
   (AA (go l) (go k) (beq (land d l) 0))
   (beq (land d m) 0)
lemma y5 (i:ℕ) (nw d:I) (f g:W I) (e:d7) :
  L2 i nw.s0 nw.s1 nw.a0 d f g e =
   l5 i (nw::d::e5 f g (k9 e)):=by
 unfold L2;rw[u8,u8,Ec,u8,G6]
 have j :
   ((((land nw.s1 d.s1|||(lor nw.s1 d.s1&&&f6 f)|||e4 f) |||
    ((lor nw.s1 d.s1|||f6 f)&&&f6 g)|||e4 g) |||
    (((lor nw.s1 d.s1|||f6 f)|||f6 g)&&&f6 (k9 e))|||e4 (k9 e))) =
   e4 (nw::d::e5 f g (k9 e)):=by
  simp only[e5,e4,f6,N3,G7,W6,M8,i1,i6];apply aw;intro r;simp only[au,ar]
  cases nw.s1.testBit r<;>cases d.s1.testBit r<;>cases (f6 f).testBit r <;>
  cases (e4 f).testBit r<;>cases (f6 g).testBit r<;>cases (e4 g).testBit r <;>
  cases (f6 (k9 e)).testBit r<;>cases (e4 (k9 e)).testBit r<;>rfl
 rw[show xor i _=i^^^e4 (nw::d::e5 f g (k9 e)) from congrArg (i^^^·) j]
 set h:=i^^^e4 (nw::d::e5 f g (k9 e))
 simp only[g3,Eb,N2,e5,all_cons,all_append,all_reverse,
  m6,x3,n7,M5,V1,i6,bk,BC]
 cases beq (land h nw.s0) 0<;>cases beq (land h nw.a0) 0 <;>
 cases beq (land h d.s0) 0<;>cases beq (land h d.a0) 0 <;>
 simp
def L1 (k h g f:ℕ) (i j:W I) (e:d7):ac :=
 r9 i g 0 fun s1 d1 =>
 r9 j s1 d1 fun i0 d2 =>
 X0 e i0 d2 fun _ d3 =>
 let d:=xor k d3;
  let go (l:ℕ):ac :=
   o3 d i l fun c1 =>
   o3 d j c1 fun c2 =>
   z4 d e c2 fun c3=>beq c3 k
  AA
   (AA AC (go h) (beq (land d f) 0))
   (AA (go f) (go g) (beq (land d f) 0))
   (beq (land d h) 0)
lemma K8 (g:ℕ) (nw:I) (e f:W I) (d:d7) :
  L1 g nw.s0 nw.s1 nw.a0 e f d =
   l5 g (nw::e5 e f (k9 d)):=by
 unfold L1;rw[u8,u8,Ec,u8,G6]
 have i :
   ((((0|||(nw.s1&&&f6 e)|||e4 e) |||
    ((nw.s1|||f6 e)&&&f6 f)|||e4 f) |||
    (((nw.s1|||f6 e)|||f6 f)&&&f6 (k9 d))|||e4 (k9 d))) =
   e4 (nw::e5 e f (k9 d)):=by
  simp only[e5,e4,N3,G7,W6,M8];apply aw;intro r;simp only[au,ar,cp]
  cases nw.s1.testBit r<;>cases (f6 e).testBit r<;>cases (e4 e).testBit r <;>
  cases (f6 f).testBit r<;>cases (e4 f).testBit r <;>
  cases (f6 (k9 d)).testBit r<;>cases (e4 (k9 d)).testBit r<;>rfl
 rw[show xor g _=g^^^e4 (nw::e5 e f (k9 d)) from congrArg (g^^^·) i]
 set h:=g^^^e4 (nw::e5 e f (k9 d))
 simp only[g3,Eb,N2,e5,all_cons,all_append,all_reverse,
  m6,x3,n7,M5,V1,bk,BC]
 cases beq (land h nw.s0) 0<;>cases beq (land h nw.a0) 0<;>simp
def X7 (d:ℕ) (ws:W I)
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
lemma Eh (d:ℕ) (ws:W I) (k0:ac) (k1:ℕ->ac) (k2:ℕ->ℕ->ac) (k3:ac) :
  X7 d ws k0 k1 k2 k3 =
   match ws.filter (fun w=>!m6 d w) with
   | []=>k0
   | [u1]=>k1 u1.tt
   | [u1,u2]=>k2 u1.tt u2.tt
   | _::_::_::_=>k3:=by
 have go:∀ (l:W I) (f:W I) (v1 v2:ℕ),
   (f=[]/\v1=0/\v2=0 \/
    (∃ u1,f=[u1]/\v1=succ u1.tt/\v2=0) \/
    (∃ u1 u2,f=[u1,u2]/\v1=succ u1.tt/\v2=succ u2.tt)) ->
   AE (motive:=fun _=>ℕ->ℕ->ac)
    (fun v1 v2=>AA (AA (k2 (BW v1) (BW v2)) (k1 (BW v1)) (beq v2 0)) k0 (beq v1 0))
    (fun w _ ih v1 v2=>AA (AA (AA (AA k3 (ih v1 (succ w.tt)) (beq v2 0)) (ih (succ w.tt) 0) (beq v1 0)) (ih v1 v2) (beq (land d w.a0) 0)) (ih v1 v2) (beq (land d w.s0) 0))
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
   intro f v1 v2 e;dsimp only;rw[BG];have g:(!m6 d w)=!((beq (land d w.s0) 0)||(beq (land d w.a0) 0)):=rfl;rw[g]
   cases hs:beq (land d w.s0) 0
   . cases ha:beq (land d w.a0) 0
     . simp only[ao,aj,↓reduceIte];rcases e with ⟨rfl,rfl,rfl⟩ | ⟨u1,rfl,rfl,rfl⟩ | ⟨u1,u2,rfl,rfl,rfl⟩
       . exact ih [w] (succ w.tt) 0 (inr (inl ⟨w,rfl,rfl,rfl⟩))
       . have:=ih [u1,w] (succ u1.tt) (succ w.tt) (inr (inr ⟨u1,w,rfl,rfl,rfl⟩));simpa only[ci,cq,Nat.beq,g3,↓reduceIte] using this
       . simp only[ci,Nat.beq,g3];rfl
     . simp only[ao,ai,ae,↓reduceIte];exact ih f v1 v2 e
   . simp only[an,ai,ae,↓reduceIte];exact ih f v1 v2 e
 unfold X7;exact go ws [] 0 0 (inl ⟨rfl,rfl,rfl⟩)
def B4 (z:ℕ) (ws:W I):ac:=AE (motive:=fun _=>ac) AC (fun x _ ih=>AA ih AB (beq z x.tt)) ws
lemma cM (z:ℕ) (ws:W I):B4 z ws=(ws.map I.tt).contains z:=by
 induction ws with
 | nil=>rfl
 | cons x xs ih =>
  change AA (motive:=fun _=>ac) (B4 z xs) AB (beq z x.tt)=_;rw[g3,ih,bL,List.contains_cons];have hq:beq z x.tt=(z==x.tt):=rfl;rw[hq];cases z==x.tt<;>simp
def t0 (d z:ℕ) (ws:W I):ac:=AA (AA (AA AB AC (B4 z ws)) AC (beq z d)) AC (beq z 0)
def n2 (z:ℕ) (ws:W I):ac:=AA (AA AB AC (B4 z ws)) AC (beq z 0)
def n3 (d z:ℕ) (ws:W I):ac:=AA (AA AB AC (B4 z ws)) AC (beq z d)
lemma Ee {d z:ℕ} {ws:W I} (h0:z≠0) (h1:z≠d) (hm:z ∉ ws.map I.tt) :
  t0 d z ws=AB:=by
 unfold t0;simp only[g3,cM]
 have b0:beq z 0=AC:=by
  cases h:beq z 0
  . rfl
  . exact absurd (beq_eq.mp h) h0
 have b1:beq z d=AC:=by
  cases h:beq z d
  . rfl
  . exact absurd (beq_eq.mp h) h1
 have bm:(ws.map I.tt).contains z=AC:=by
  cases h:(ws.map I.tt).contains z
  . rfl
  . exact absurd (bu.mp h) hm
 simp only[b0,b1,bm,ae,↓reduceIte]
lemma Xi {d z:ℕ} {ws:W I} (h:t0 d z ws=AB) :
  n2 z ws=AB:=by
 unfold t0 at h;unfold n2;simp only[g3] at h ⊢
 cases h0:beq z 0<;>cases h1:beq z d<;>cases hm:B4 z ws<;>simp_all
lemma Xr {d z:ℕ} {ws:W I} (h:t0 d z ws=AB) :
  n3 d z ws=AB:=by
 unfold t0 at h;unfold n3;simp only[g3] at h ⊢
 cases h0:beq z 0<;>cases h1:beq z d<;>cases hm:B4 z ws<;>simp_all
def i5 (xs d:W I) (k:W I->ac):ac:=AE (motive:=fun _=>W I->ac) (fun d=>k d) (fun x _ ih d=>ih (x::d)) xs d
lemma k6 (xs:W I):∀ d k,i5 xs d k=k (xs.reverse++d):=by
 induction xs with
 | nil=>intro _ _;rfl
 | cons x xs ih=>intro d k;change i5 xs (x::d) k=_;rw[ih];simp
def v0 (d:ℕ) (ws:W I):ac:=AE (motive:=fun _=>ac) AC (fun a t _=>AE (motive:=fun _=>ac) (beq a.tt d) (fun _ _ _=>AC) t) ws
lemma En (d:ℕ) (ws:W I):v0 d ws=(ws.map I.tt==[d]):=by
 cases ws with
 | nil=>rfl
 | cons a t =>
  cases t with
  | nil=>simp[v0];rfl
  | cons _ _=>simp[v0]
def v3 (nb:ac) (d e:ℕ) (ws:W I):ac:=AE (motive:=fun _=>ac) AC (fun a t _=>AE (motive:=fun _=>ac) (AA (AA AC (beq a.tt e) nb) AB (beq a.tt d)) (fun b t2 _=>AE (motive:=fun _=>ac) (AA (beq (lor a.tt b.tt) d) AB (beq (land a.tt b.tt) d)) (fun _ _ _=>AC) t2) t) ws
def y0 (nb:ac) (f d e:ℕ) (ws:W I):ac:=AE (motive:=fun _=>ac) AC (fun a t _=>AE (motive:=fun _=>ac) (AA (AA AC (beq a.tt e) nb) AB (beq a.tt d)) (fun b t2 _=>AE (motive:=fun _=>ac) (let ab:=land a.tt b.tt;let aob:=lor a.tt b.tt;AA (AA (AA (AA (AA AC (AA (AA (let na:=xor f a.tt;let nbw:=xor f b.tt;AA (AA (AA (beq (lor a.tt nbw) d) AB (beq (land a.tt nbw) d)) AB (beq (lor na b.tt) d)) AB (beq (land na b.tt) d)) AB (beq aob e)) AB (beq ab e)) nb) AB (beq aob d)) AB (beq ab d)) AB (beq b.tt d)) AB (beq a.tt d)) (fun c t3 _=>AE (motive:=fun _=>ac) (let ab:=land a.tt b.tt;let aob:=lor a.tt b.tt;AA (AA (AA (AA (AA (AA (AA (AA (AA (AA (beq (land (lor b.tt c.tt) a.tt) d) AB (beq (lor (land b.tt c.tt) a.tt) d)) AB (beq (land (lor a.tt c.tt) b.tt) d)) AB (beq (lor (land a.tt c.tt) b.tt) d)) AB (beq (land aob c.tt) d)) AB (beq (lor ab c.tt) d)) AB (beq (lor aob c.tt) d)) AB (beq (land ab c.tt) d)) AB (beq c.tt d)) AB (beq b.tt d)) AB (beq a.tt d)) (fun _ _ _=>AC) t3) t2) t) ws
def g8 (ws:W I):ℕ:=AE (motive:=fun _=>ℕ) 0 (fun _ _ ih=>succ ih) ws
lemma w7 (ws:W I):g8 ws=ws.length:=by
 induction ws with
 | nil=>rfl
 | cons _ _ ih=>change g8 _+1=_+1;rw[ih]
def j0 (d tt g h f e i:ℕ) (a b:I) (k:I->ac):ac:=AD (motive:=fun _=>ac) AC (fun tt _=>AD (motive:=fun _=>ac) AC (fun g _=>AD (motive:=fun _=>ac) AC (fun h _=>AD (motive:=fun _=>ac) AC (fun f _=>AD (motive:=fun _=>ac) AC (fun e _=>AD (motive:=fun _=>ac) AC (fun i _=>AD (motive:=fun _=>ac) AC (fun x _=>AD (motive:=fun _=>ac) AC (fun y _=>AD (motive:=fun _=>ac) AC (fun zc _=>AD (motive:=fun _=>ac) AC (fun znc _=>k ⟨tt,g,h,f,e,i,x,y,zc,znc⟩) (add (xor d zc) 1)) (add (lor x y) 1)) (add (land a.b b.b) 1)) (add (lor a.a b.a) 1)) (add i 1)) (add e 1)) (add f 1)) (add h 1)) (add g 1)) (add tt 1)
def j1 (d tt g h f e i:ℕ) (a b:I) (k:I->ac):ac:=AD (motive:=fun _=>ac) AC (fun tt _=>AD (motive:=fun _=>ac) AC (fun g _=>AD (motive:=fun _=>ac) AC (fun h _=>AD (motive:=fun _=>ac) AC (fun f _=>AD (motive:=fun _=>ac) AC (fun e _=>AD (motive:=fun _=>ac) AC (fun i _=>AD (motive:=fun _=>ac) AC (fun x _=>AD (motive:=fun _=>ac) AC (fun y _=>AD (motive:=fun _=>ac) AC (fun zc _=>AD (motive:=fun _=>ac) AC (fun znc _=>k ⟨tt,g,h,f,e,i,x,y,zc,znc⟩) (add (xor d zc) 1)) (add (lor x y) 1)) (add (lor a.b b.b) 1)) (add (land a.a b.a) 1)) (add i 1)) (add e 1)) (add f 1)) (add h 1)) (add g 1)) (add tt 1)
def X8 (k i d ls pz:ℕ) (e:ac) (g:ℕ->ℕ->W I->ac) (ws:W I)
  (a:I) (l j:W I):ac :=
 let tt:=xor k a.tt;
 AA AC
  (let f:=sub pz a.c;
   AA AC
    (AA AC
     (let baseZ0:=lor (lor (a6 l) (a6 j)) a.a0;
      AD (motive:=fun _=>ac) AC (fun tt _ =>
      AD (motive:=fun _=>ac) AC (fun m _ =>
      AD (motive:=fun _=>ac) AC (fun n _ =>
       i5 l j fun r =>
        let nw:I:=⟨tt,m,n,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩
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
     (t0 k tt ws))
    (beq (land f d) d))
  (A0 ls a.tt tt)
def B3 (k j h e ls pz:ℕ) (d:ac) (g:ℕ->ℕ->W I->ac) (ws:W I):W I->W I->ac:=fun l f=>AE (motive:=fun _=>W I->ac) (fun _=>AC) (fun a i ih f=>AA (ih (a::f)) AB (AA AC (X8 k j h ls pz d g ws a f i) (beq (lor e a.s1) j))) l f
def G1 (t e d pz:ℕ) (n:ℕ->ℕ->W I->ac) (ws:W I) (a b:I) (q k:ℕ) (p s:W I) (l:n8) (tt:ℕ):ac:=let i:=land a.lo b.lo;let j:=land a.hi b.hi;let g:=xor i j;let h:=land i g;AA AC (let f:=sub pz (lor (land a.a b.nc) (land b.a a.nc));AA AC (AA AC (let o:=xor g h;j0 d tt i j h g o a b fun nw=>i5 s (D7 l) fun m=>i5 p m fun r=>AD (motive:=fun _=>ac) AC (fun f _=>n nw.tt f (nw::r)) (add f 1)) (n2 tt ws)) (beq (land f e) e)) (beq (lor (lor q k) h) t)
def G4 (o u e d pz:ℕ) (n:ℕ->ℕ->W I->ac) (ws:W I) (a b:I) (s k:ℕ) (q t:W I) (l:n8) (tt:ℕ):ac:=let i:=lor a.lo b.lo;let j:=lor a.hi b.hi;let g:=xor i j;let h:=land i g;AA AC (let f:=sub pz (lor (land a.b b.nc) (land b.b a.nc));AA AC (AA AC (let p:=xor g h;j1 d tt i j h g p a b fun nw=>i5 t (D7 l) fun m=>i5 q m fun r=>AD (motive:=fun _=>ac) AC (fun f _=>n nw.tt f (nw::r)) (add f 1)) (n3 o tt ws)) (beq (land f e) e)) (beq (lor (lor s k) h) u)
def G5 (o n g d ls pz:ℕ) (j:ℕ->ℕ->W I->ac) (ws:W I)
  (p:n8) (f:W I) (e:ℕ):ac :=
 n8.rec (motive:=fun _=>W I->ℕ->ac) (fun _ _=>AC)
  (fun a _ m ih f e =>
   AA (ih (a::f) (lor e a.s0)) AB (n8.rec (motive:=fun _=>W I->ℕ->ac) (fun _ _=>AC)
     (fun b h i ih2 l k =>
      AA (AA (ih2 (b::l) (lor k b.s0)) AB (let tt:=lor a.tt b.tt;AA AC (G4 o n g d pz j ws a b k h f l i tt) (i3 ls a.tt b.tt tt))) AB (let tt:=land a.tt b.tt;AA AC (G1 n g d pz j ws a b k h f l i tt) (i3 ls a.tt b.tt tt)))
     m [] e))
  p f e
def D5 (z1 w d e j sz _pz:ℕ) (h:ℕ->ℕ->W I->ac) (ws:W I)
  (u:ac) (a b:I) (z2 y:ℕ) (z z0:W I) (t:n8) (tt i o v:ℕ):ac :=
 let l:=xor o v;
 let n:=land o l;
 let f:=lor (lor z2 y) n;
  let s (k:I->W I->ac):ac :=
   AA AC
    (let x:=xor l n;
     AA
      (j0 e tt o v n l x a b fun nw =>
       i5 z0 (D7 t) fun m=>i5 z m fun r=>k nw r)
      (j1 e tt o v n l x a b fun nw =>
       i5 z0 (D7 t) fun m=>i5 z m fun r=>k nw r)
      u)
    (AA (n2 tt ws) (n3 z1 tt ws) u)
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
def N4 (m s d e f sz ls pz:ℕ) (l:ℕ->ℕ->W I->ac) (ws:W I) (t:n8) (i:W I) (g:ℕ):ac:=n8.rec (motive:=fun _=>W I->ℕ->ac) (fun _ _=>AC) (fun a _ r ih i g=>AA (ih (a::i) (lor g a.s0)) AB (n8.rec (motive:=fun _=>W I->ℕ->ac) (fun _ _=>AC) (fun b j k ih2 q p=>AA (AA (ih2 (b::q) (lor p b.s0)) AB (let tt:=lor a.tt b.tt;AA AC (let h:=sub pz (lor (land a.b b.nc) (land b.b a.nc));AA AC (let n:=lor a.lo b.lo;let o:=lor a.hi b.hi;D5 m s d e f sz pz l ws AB a b p j i q k tt h n o) (beq (land h d) d)) (i3 ls a.tt b.tt tt))) AB (let tt:=land a.tt b.tt;AA AC (let h:=sub pz (lor (land a.a b.nc) (land b.a a.nc));AA AC (let n:=land a.lo b.lo;let o:=land a.hi b.hi;D5 m s d e f sz pz l ws AC a b p j i q k tt h n o) (beq (land h d) d)) (i3 ls a.tt b.tt tt))) r [] g)) t i g
def z6 (ls:ℕ)
  (n o:I->I->ℕ->ℕ->ℕ->ℕ->W I->W I->e6->ℕ->ac)
  (l2:e6):ac :=
 let q (a:I) (f:W I) (p:e6) (d e:ℕ):ac :=
  e6.rec (motive:=fun _=>W I->ℕ->ℕ->ac) (fun _ _ _=>AC)
   (fun b g h i ih l j k =>
    AA (AA (ih (b::l) (lor j b.s1) (lor k b.s0)) AB (o a b j g k h f l i (lor a.tt b.tt))) AB (n a b j g k h f l i (land a.tt b.tt)))
   p [] d e
 let u (a:I) (f:W I) (p:e6) (d e:ℕ):ac :=
  e6.rec (motive:=fun _=>W I->ℕ->ℕ->ac) (fun _ _ _=>AC)
   (fun b g h i ih l j k =>
    AA (ih (b::l) (lor j b.s1) (lor k b.s0)) AB (AA
      (let tt:=lor a.tt b.tt;
       AA (o a b j g k h f l i tt) AC (ble tt ls))
      (AA (o a b j g k h f l i (lor a.tt b.tt)) AB (n a b j g k h f l i (land a.tt b.tt)))
      (beq b.tt ls)))
   p [] d e
 let v (a:I) (f:W I) (p:e6) (d e:ℕ):ac :=
  e6.rec (motive:=fun _=>W I->ℕ->ℕ->ac) (fun _ _ _=>AC)
   (fun b g h i ih l j k =>
    AA (AA (ih (b::l) (lor j b.s1) (lor k b.s0)) AB (o a b j g k h f l i (lor a.tt b.tt))) AB (AA
      (AA
       (let tt:=land a.tt b.tt;
        AA (n a b j g k h f l i tt) AC (ble tt ls))
       AC (ble b.tt ls))
      (n a b j g k h f l i (land a.tt b.tt))
      (beq b.tt ls)))
   p [] d e
 let s (a:I) (f:W I) (p:e6) (d e:ℕ):ac :=
  e6.rec (motive:=fun _=>W I->ℕ->ℕ->ac) (fun _ _ _=>AC)
   (fun b g h i ih l j k =>
    AA (ih (b::l) (lor j b.s1) (lor k b.s0)) AB (let tt:=lor a.tt b.tt;
      AA (o a b j g k h f l i tt) AC (ble tt ls)))
   p [] d e
 let t (a:I) (f:W I) (p:e6) (d e:ℕ):ac :=
  e6.rec (motive:=fun _=>W I->ℕ->ℕ->ac) (fun _ _ _=>AC)
   (fun b g h i ih l j k =>
    AA (AA (ih (b::l) (lor j b.s1) (lor k b.s0)) AB (o a b j g k h f l i (lor a.tt b.tt))) AB (AA
      (let tt:=land a.tt b.tt;
       AA (n a b j g k h f l i tt) AC (ble tt ls))
      AC (ble b.tt ls)))
   p [] d e
 AA
  (e6.rec (motive:=fun _=>ac) AC
   (fun a _ _ m _ =>
    AA
     (e6.rec (motive:=fun _=>W I->ℕ->ℕ->ac) (fun _ _ _=>AC)
      (fun a _ _ m ih f d e =>
       AA (ih (a::f) (lor d a.s1) (lor e a.s0)) AB (AA
         (AA
          (v a f m d e) (u a f m d e) (ble a.tt ls))
         (q a f m d e)
         (beq a.tt ls)))
      l2 [] 0 0)
     (AA (e6.rec (motive:=fun _=>W I->ℕ->ℕ->ac) (fun _ _ _=>AC)
       (fun a2 _ _ r ih f d e =>
        AA (ih (a2::f) (lor d a2.s1) (lor e a2.s0)) AB (AA
          (t a2 f r d e) (s a2 f r d e) (ble a2.tt ls)))
       m [a] a.s1 a.s0) AB (q a [] m 0 0))
     (beq a.tt ls))
   l2)
  (e6.rec (motive:=fun _=>W I->ℕ->ℕ->ac) (fun _ _ _=>AC)
   (fun a _ _ m ih f d e =>
    AA (ih (a::f) (lor d a.s1) (lor e a.s0)) AB (q a f m d e))
   l2 [] 0 0)
  (beq ls 0)
def w5 (ls:ℕ)
  (k l:I->ac->I->ac->ℕ->ℕ->W I->W I->d7->ℕ->ac)
  (l1:d7):ac :=
 let n (a:I) (ka:ac) (e:W I) (m:d7) (d:ℕ):ac :=
  d7.rec (motive:=fun _=>W I->ℕ->ac) (fun _ _=>AC)
   (fun b kb f g ih i h =>
    AA (AA (ih (b::i) (lor h b.s1)) AB (l a ka b kb h f e i g (lor a.tt b.tt))) AB (k a ka b kb h f e i g (land a.tt b.tt)))
   m [] d
 let r (a:I) (ka:ac) (e:W I) (m:d7) (d:ℕ):ac :=
  d7.rec (motive:=fun _=>W I->ℕ->ac) (fun _ _=>AC)
   (fun b kb f g ih i h =>
    AA (ih (b::i) (lor h b.s1)) AB (AA
      (let tt:=lor a.tt b.tt;
       AA (l a ka b kb h f e i g tt) AC (ble tt ls))
      (AA (l a ka b kb h f e i g (lor a.tt b.tt)) AB (k a ka b kb h f e i g (land a.tt b.tt)))
      (beq b.tt ls)))
   m [] d
 let s (a:I) (ka:ac) (e:W I) (m:d7) (d:ℕ):ac :=
  d7.rec (motive:=fun _=>W I->ℕ->ac) (fun _ _=>AC)
   (fun b kb f g ih i h =>
    AA (AA (ih (b::i) (lor h b.s1)) AB (l a ka b kb h f e i g (lor a.tt b.tt))) AB (AA
      (AA
       (let tt:=land a.tt b.tt;
        AA (k a ka b kb h f e i g tt) AC (ble tt ls))
       AC (ble b.tt ls))
      (k a ka b kb h f e i g (land a.tt b.tt))
      (beq b.tt ls)))
   m [] d
 let p (a:I) (ka:ac) (e:W I) (m:d7) (d:ℕ):ac :=
  d7.rec (motive:=fun _=>W I->ℕ->ac) (fun _ _=>AC)
   (fun b kb f g ih i h =>
    AA (ih (b::i) (lor h b.s1)) AB (let tt:=lor a.tt b.tt;
      AA (l a ka b kb h f e i g tt) AC (ble tt ls)))
   m [] d
 let q (a:I) (ka:ac) (e:W I) (m:d7) (d:ℕ):ac :=
  d7.rec (motive:=fun _=>W I->ℕ->ac) (fun _ _=>AC)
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
     (d7.rec (motive:=fun _=>W I->ℕ->ac) (fun _ _=>AC)
      (fun a ka _ j ih e d =>
       AA (ih (a::e) (lor d a.s1)) AB (AA
         (AA
          (s a ka e j d) (r a ka e j d) (ble a.tt ls))
         (n a ka e j d)
         (beq a.tt ls)))
      l1 [] 0)
     (AA (d7.rec (motive:=fun _=>W I->ℕ->ac) (fun _ _=>AC)
       (fun a2 ka2 _ o ih e d =>
        AA (ih (a2::e) (lor d a2.s1)) AB (AA
          (q a2 ka2 e o d) (p a2 ka2 e o d) (ble a2.tt ls)))
       j [a] a.s1) AB (n a ka [] j 0))
     (beq a.tt ls))
   l1)
  (d7.rec (motive:=fun _=>W I->ℕ->ac) (fun _ _=>AC)
   (fun a ka _ j ih e d =>
    AA (ih (a::e) (lor d a.s1)) AB (n a ka e j d))
   l1 [] 0)
  (beq ls 0)
def G9 (d:ℕ) (k:ℕ->ℕ->W I->ac) (ws:W I) (a b:I) (n o:W I) (j:d7) (tt g:ℕ):ac:=AA AC (let f:=land a.lo b.lo;let i:=land a.hi b.hi;let e:=xor f i;let h:=land f e;let l:=xor e h;j0 d tt f i h e l a b fun nw=>i5 o (k9 j) fun m=>i5 n m fun r=>AD (motive:=fun _=>ac) AC (fun g _=>k nw.tt g (nw::r)) (add g 1)) (n2 tt ws)
def H2 (l d:ℕ) (k:ℕ->ℕ->W I->ac) (ws:W I) (a b:I) (o p:W I) (j:d7) (tt g:ℕ):ac:=AA AC (let f:=lor a.lo b.lo;let i:=lor a.hi b.hi;let e:=xor f i;let h:=land f e;let n:=xor e h;j1 d tt f i h e n a b fun nw=>i5 p (k9 j) fun m=>i5 o m fun r=>AD (motive:=fun _=>ac) AC (fun g _=>k nw.tt g (nw::r)) (add g 1)) (n3 l tt ws)
def B1 (s f e:ℕ) (p:ℕ->ℕ->W I->ac) (ws:W I) (a b d:I) (j:ℕ) (o q:W I) (k:d7) (tt u n t g:ℕ):ac:=let i:=sub u d.c;AA AC (let h:=land n g;let l:=xor g h;AA AC (AA AC (AA AC (j0 e tt n t h g l a b fun nw=>i5 q (k9 k) fun m=>i5 o m fun r=>AD (motive:=fun _=>ac) AC (fun i _=>p nw.tt i (nw::d::r)) (add i 1)) (n2 tt ws)) (L2 s h g l d o q k)) (A3 s j h l d.s0 d.a0)) (beq (land i f) f)
def B2 (t s f e:ℕ) (p:ℕ->ℕ->W I->ac) (ws:W I) (a b d:I) (j:ℕ) (o q:W I) (k:d7) (tt v n u g:ℕ):ac:=let i:=sub v d.c;AA AC (let h:=land n g;let l:=xor g h;AA AC (AA AC (AA AC (j1 e tt n u h g l a b fun nw=>i5 q (k9 k) fun m=>i5 o m fun r=>AD (motive:=fun _=>ac) AC (fun i _=>p nw.tt i (nw::d::r)) (add i 1)) (n3 t tt ws)) (L2 s h g l d o q k)) (A3 s j h l d.s0 d.a0)) (beq (land i f) f)
def W5 (l f e:ℕ) (k:ℕ->ℕ->W I->ac) (ws:W I) (a b:I) (q s:W I) (j:d7) (tt p i n g:ℕ):ac:=let d:=sub (sub p a.c) b.c;AA AC (let h:=land i g;AA AC (AA AC (let o:=xor g h;j0 e tt i n h g o a b fun nw=>i5 s (k9 j) fun m=>i5 q m fun r=>AD (motive:=fun _=>ac) AC (fun d _=>k nw.tt d (nw::a::b::r)) (add d 1)) (n2 tt ws)) (beq (lor l h) l)) (beq (land d f) f)
def W8 (n l f e:ℕ) (k:ℕ->ℕ->W I->ac) (ws:W I) (a b:I) (s t:W I) (j:d7) (tt q i o g:ℕ):ac:=let d:=sub (sub q a.c) b.c;AA AC (let h:=land i g;AA AC (AA AC (let p:=xor g h;j1 e tt i o h g p a b fun nw=>i5 t (k9 j) fun m=>i5 s m fun r=>AD (motive:=fun _=>ac) AC (fun d _=>k nw.tt d (nw::a::b::r)) (add d 1)) (n3 n tt ws)) (beq (lor l h) l)) (beq (land d f) f)
def C6 (m e d pz:ℕ) (i:ℕ->ℕ->W I->ac) (ws:W I) (a b:I) (k f:ℕ) (j l:W I) (h:d7) (tt:ℕ):ac:=AA AC (let g:=sub pz (lor (land a.a b.nc) (land b.a a.nc));AA AC (G9 d i ws a b j l h tt g) (beq (land g e) e)) (beq (lor (lor k f) (xor (land a.lo b.lo) (land a.hi b.hi))) m)
def C9 (j n e d pz:ℕ) (i:ℕ->ℕ->W I->ac) (ws:W I) (a b:I) (l f:ℕ) (k m:W I) (h:d7) (tt:ℕ):ac:=AA AC (let g:=sub pz (lor (land a.b b.nc) (land b.b a.nc));AA AC (H2 j d i ws a b k m h tt g) (beq (land g e) e)) (beq (lor (lor l f) (xor (lor a.lo b.lo) (lor a.hi b.hi))) n)
def M2 (l e d pz:ℕ) (j:ℕ->ℕ->W I->ac) (ws:W I) (a b g:I) (s p:ℕ) (q r:W I) (i:d7) (tt:ℕ):ac:=let k:=sub pz (lor (land a.a b.nc) (land b.a a.nc));AA AC (let n:=land a.lo b.lo;let o:=land a.hi b.hi;let m:=xor n o;let f:=lor s p;let h:=lor f m;AA (AA AC (B1 l e d j ws a b g f q r i tt k n o m) (beq (lor h g.s1) l)) AB (AA AC (G9 d j ws a b q r i tt k) (beq h l))) (beq (land k e) e)
def M3 (k m e d pz:ℕ) (j:ℕ->ℕ->W I->ac) (ws:W I) (a b g:I) (t q:ℕ) (r s:W I) (i:d7) (tt:ℕ):ac:=let l:=sub pz (lor (land a.b b.nc) (land b.b a.nc));AA AC (let o:=lor a.lo b.lo;let p:=lor a.hi b.hi;let n:=xor o p;let f:=lor t q;let h:=lor f n;AA (AA AC (B2 k m e d j ws a b g f r s i tt l o p n) (beq (lor h g.s1) m)) AB (AA AC (H2 k d j ws a b r s i tt l) (beq h m))) (beq (land l e) e)
def o6 (j e d pz:ℕ) (k:ac) (i:ℕ->ℕ->W I->ac) (ws:W I) (a:I) (ka:ac) (b:I) (kb:ac) (s r:ℕ) (p q:W I) (h:d7) (tt:ℕ):ac:=let l:=sub pz (lor (land a.a b.nc) (land b.a a.nc));AA AC (let n:=land a.lo b.lo;let o:=land a.hi b.hi;let m:=xor n o;let f:=lor s r;let g:=lor f m;AA (AA (AA (AA AC (W5 j e d i ws a b p q h tt l n o m) k) AB (AA AC (AA AC (B1 j e d i ws a b b f p q h tt l n o m) (beq (lor g b.s1) j)) kb)) AB (AA AC (AA AC (B1 j e d i ws a b a f p q h tt l n o m) (beq (lor g a.s1) j)) ka)) AB (AA AC (G9 d i ws a b p q h tt l) (beq g j))) (beq (land l e) e)
def o7 (j k e d pz:ℕ) (l:ac) (i:ℕ->ℕ->W I->ac) (ws:W I) (a:I) (ka:ac) (b:I) (kb:ac) (t s:ℕ) (q r:W I) (h:d7) (tt:ℕ):ac:=let m:=sub pz (lor (land a.b b.nc) (land b.b a.nc));AA AC (let o:=lor a.lo b.lo;let p:=lor a.hi b.hi;let n:=xor o p;let f:=lor t s;let g:=lor f n;AA (AA (AA (AA AC (W8 j k e d i ws a b q r h tt m o p n) l) AB (AA AC (AA AC (B2 j k e d i ws a b b f q r h tt m o p n) (beq (lor g b.s1) k)) kb)) AB (AA AC (AA AC (B2 j k e d i ws a b a f q r h tt m o p n) (beq (lor g a.s1) k)) ka)) AB (AA AC (H2 j d i ws a b q r h tt m) (beq g k))) (beq (land m e) e)
def Y0 (l e d pz:ℕ) (h:ℕ->ℕ->W I->ac) (ws:W I)
  (a:I) (ka:ac) (b:I) (kb:ac) (j f:ℕ) (i k:W I) (g:d7) (tt:ℕ):ac :=
 AA
  (AA (C6 l e d pz h ws a b j f i k g tt)
       (M2 l e d pz h ws a b b j f i k g tt) kb)
  (AA (M2 l e d pz h ws a b a j f i k g tt)
       (o6 l e d pz AC h ws a AB b AB j f i k g tt) kb) ka
def Y5 (i m e d pz:ℕ) (h:ℕ->ℕ->W I->ac) (ws:W I)
  (a:I) (ka:ac) (b:I) (kb:ac) (k f:ℕ) (j l:W I) (g:d7) (tt:ℕ):ac :=
 AA
  (AA (C9 i m e d pz h ws a b k f j l g tt)
       (M3 i m e d pz h ws a b b k f j l g tt) kb)
  (AA (M3 i m e d pz h ws a b a k f j l g tt)
       (o7 i m e d pz AC h ws a AB b AB k f j l g tt) kb) ka
def V9 (v s o k ls pz:ℕ) (r:ℕ->ℕ->W I->ac) (ws:W I) (l1:d7):ac :=
 let dA:=C6 s o k pz r ws
 let dO:=C9 v s o k pz r ws
 let m (a:I) (e:W I) (l:d7) (d:ℕ):ac :=
  d7.rec (motive:=fun _=>W I->ℕ->ac) (fun _ _=>AC)
   (fun b _ f g ih i h =>
    AA (AA (ih (b::i) (lor h b.s1)) AB (dO a b h f e i g (lor a.tt b.tt))) AB (dA a b h f e i g (land a.tt b.tt)))
   l [] d
 let t (a:I) (e:W I) (l:d7) (d:ℕ):ac :=
  d7.rec (motive:=fun _=>W I->ℕ->ac) (fun _ _=>AC)
   (fun b _ f g ih i h =>
    AA (ih (b::i) (lor h b.s1)) AB (AA
      (let tt:=lor a.tt b.tt;
       AA (dO a b h f e i g tt) AC (ble tt ls))
      (AA (dO a b h f e i g (lor a.tt b.tt)) AB (dA a b h f e i g (land a.tt b.tt)))
      (beq b.tt ls)))
   l [] d
 let u (a:I) (e:W I) (l:d7) (d:ℕ):ac :=
  d7.rec (motive:=fun _=>W I->ℕ->ac) (fun _ _=>AC)
   (fun b _ f g ih i h =>
    AA (AA (ih (b::i) (lor h b.s1)) AB (dO a b h f e i g (lor a.tt b.tt))) AB (AA
      (AA
       (let tt:=land a.tt b.tt;
        AA (dA a b h f e i g tt) AC (ble tt ls))
       AC (ble b.tt ls))
      (dA a b h f e i g (land a.tt b.tt))
      (beq b.tt ls)))
   l [] d
 let p (a:I) (e:W I) (l:d7) (d:ℕ):ac :=
  d7.rec (motive:=fun _=>W I->ℕ->ac) (fun _ _=>AC)
   (fun b _ f g ih i h =>
    AA (ih (b::i) (lor h b.s1)) AB (let tt:=lor a.tt b.tt;
      AA (dO a b h f e i g tt) AC (ble tt ls)))
   l [] d
 let q (a:I) (e:W I) (l:d7) (d:ℕ):ac :=
  d7.rec (motive:=fun _=>W I->ℕ->ac) (fun _ _=>AC)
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
     (d7.rec (motive:=fun _=>W I->ℕ->ac) (fun _ _=>AC)
      (fun a _ _ j ih e d =>
       AA (ih (a::e) (lor d a.s1)) AB (AA
         (AA
          (u a e j d) (t a e j d) (ble a.tt ls))
         (m a e j d)
         (beq a.tt ls)))
      l1 [] 0)
     (AA (d7.rec (motive:=fun _=>W I->ℕ->ac) (fun _ _=>AC)
       (fun a2 _ _ n ih e d =>
        AA (ih (a2::e) (lor d a2.s1)) AB (AA
          (q a2 e n d) (p a2 e n d) (ble a2.tt ls)))
       j [a] a.s1) AB (m a [] j 0))
     (beq a.tt ls))
   l1)
  (d7.rec (motive:=fun _=>W I->ℕ->ac) (fun _ _=>AC)
   (fun a _ _ j ih e d =>
    AA (ih (a::e) (lor d a.s1)) AB (m a e j d))
   l1 [] 0)
  (beq ls 0)
def E1 (n m h e o ls pz:ℕ) (l:ℕ->ℕ->W I->ac) (ws:W I) (l1d:d7):ac :=
 AA
  (let ck (w:I):=beq (land (sub pz w.c) h) h
   let drA:=C6 m h e pz l ws
   let drO:=C9 n m h e pz l ws
   let doA:=Y0 m h e pz l ws
   let doO:=Y5 n m h e pz l ws
   r9 ws 0 0 fun _ d =>
   X7 (xor m d) ws
    (Y3 pz h ws fun _ p=>w5 ls doA doO p)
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
    (V9 n m h e ls pz l ws l1d))
  (Y3 pz h ws fun _ p =>
   w5 ls (o6 m h e pz AB l ws) (o7 n m h e pz AB l ws) p)
  (beq o m)
def F8 (j g e pz:ℕ) (s:ℕ->ℕ->W I->ac) (ws:W I)
  (a b:I) (u p:ℕ) (q t:W I) (k:d7) (tt:ℕ):ac :=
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
        i5 t (k9 k) fun m=>i5 q m fun r =>
         AD (motive:=fun _=>ac) AC (fun i _=>s nw.tt i (nw::r)) (add i 1))
       (n2 tt ws))
      (L1 j h f n q t k))
     (AA (beq (lor d n) j) AB (beq (lor d h) j)))
    (beq (land i g) g))
  (beq (lor d f) j)
def G0 (u j g e pz:ℕ) (s:ℕ->ℕ->W I->ac) (ws:W I)
  (a b:I) (v p:ℕ) (q t:W I) (k:d7) (tt:ℕ):ac :=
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
        i5 t (k9 k) fun m=>i5 q m fun r =>
         AD (motive:=fun _=>ac) AC (fun i _=>s nw.tt i (nw::r)) (add i 1))
       (n3 u tt ws))
      (L1 j h f n q t k))
     (AA (beq (lor d n) j) AB (beq (lor d h) j)))
    (beq (land i g) g))
  (beq (lor d f) j)
def X5 (zc s d g ls pz:ℕ) (v:ℕ->ℕ->W I->ac) (ws:W I) (l2:e6):ac :=
 let bOneG (z0:ac) (a b:I) (t l u n:ℕ) (o p:W I) (f:e6) (tt e x z1:ℕ):ac :=
  let i:=xor x z1
  let j:=land x i
  let w:=lor (lor u n) j
  let z2 (q:ℕ) (k:I->W I->ac):ac :=
   AA AC
    (AA
     (j0 g tt x z1 j i q a b fun nw=>i5 p (l7 f) fun m=>i5 o m fun r=>k nw r)
     (j1 g tt x z1 j i q a b fun nw=>i5 p (l7 f) fun m=>i5 o m fun r=>k nw r)
     z0)
    (AA (n2 tt ws) (n3 zc tt ws) z0)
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
       (V6 s j i q o p f))
      (AA (beq (lor h q) s) AB (beq (lor h j) s)))
     (beq (lor h i) s))
 let za (a b:I) (t l u n:ℕ) (o p:W I) (f:e6) (tt:ℕ):ac :=
  let e:=sub pz (lor (land a.a b.nc) (land b.a a.nc))
  AA AC (bOneG AC a b t l u n o p f tt e (land a.lo b.lo) (land a.hi b.hi)) (beq (land e d) d)
 let zb (a b:I) (t l u n:ℕ) (o p:W I) (f:e6) (tt:ℕ):ac :=
  let e:=sub pz (lor (land a.b b.nc) (land b.b a.nc))
  AA AC (bOneG AB a b t l u n o p f tt e (lor a.lo b.lo) (lor a.hi b.hi)) (beq (land e d) d)
 z6 ls za zb l2
def H7 (i h e d g ls pz:ℕ) (f:ℕ->ℕ->W I->ac) (ws:W I) (j:d7):ac :=
 AA
  (w5 ls (fun a _ b _=>F8 h e d pz f ws a b)
          (fun a _ b _=>G0 i h e d pz f ws a b) j)
  (Y7 ws fun _ l2=>X5 i h e d ls pz f ws l2)
  (beq g h)
def H8 (zb v d g ls pz:ℕ) (z:ac) (j:ℕ->ℕ->W I->ac) (ws:W I) (l2:e6):ac :=
 let bOneG (w:ac) (a b:I) (t i:ℕ) (o p:W I) (f:e6) (tt e h l:ℕ):ac :=
  let q:=xor h l;
  let n:=lor (lor t i) q;
   let u (k:I->W I->ac):ac :=
    AA AC
     (let x:=land h q;
      let z0:=xor q x;
       AA
        (j0 g tt h l x q z0 a b fun nw =>
         i5 p (l7 f) fun m=>i5 o m fun r=>k nw r)
        (j1 g tt h l x q z0 a b fun nw =>
         i5 p (l7 f) fun m=>i5 o m fun r=>k nw r)
        w)
     (AA (n2 tt ws) (n3 zb tt ws) w)
   AA (AA (AA (let s:=sub (sub e a.c) b.c;
     AA AC
      (u fun nw r =>
       AA
        (j tt s (nw::a::b::r))
        (AA AC (j tt s (nw::a::b::r)) (l5 v (nw::a::b::r)))
        z)
      (beq (land s d) d)) AB (AA AC
     (let z1:=sub e b.c;
      AA AC (u fun nw r=>j tt z1 (nw::b::r)) (beq (land z1 d) d))
     (beq (lor n b.s1) v))) AB (AA AC
     (let z2:=sub e a.c;
      AA AC (u fun nw r=>j tt z2 (nw::a::r)) (beq (land z2 d) d))
     (beq (lor n a.s1) v))) AB (AA AC (u fun nw r=>j tt e (nw::r)) (beq n v))
 let y (a b:I) (t i _ _:ℕ) (o p:W I) (f:e6) (tt:ℕ):ac :=
  let e:=sub pz (lor (land a.a b.nc) (land b.a a.nc));
   AA AC
    (let h:=land a.lo b.lo;let l:=land a.hi b.hi;
     bOneG AC a b t i o p f tt e h l)
    (beq (land e d) d)
 let za (a b:I) (t i _ _:ℕ) (o p:W I) (f:e6) (tt:ℕ):ac :=
  let e:=sub pz (lor (land a.b b.nc) (land b.b a.nc));
   AA AC
    (let h:=lor a.lo b.lo;let l:=lor a.hi b.hi;
     bOneG AB a b t i o p f tt e h l)
    (beq (land e d) d)
 z6 ls y za l2
def N8 (j i k g e nk:ℕ) (f:ℕ->ℕ->W I->ac) (ls pz:ℕ) (ws:W I):ac:=let sz:=g8 ws;let d:=succ nk;AA (AA AC (O5 ws fun h l0=>AA AC (AA (N4 j k g e d sz ls pz f ws l0 [] 0) (G5 j k g e ls pz f ws l0 [] 0) (beq sz (succ d))) (beq h k)) (ble sz (succ d))) AB (v0 i ws)
def O3 (h l j g f nk:ℕ) (i k:ℕ->ℕ->W I->ac) (ls pz:ℕ) (ws:W I):ac:=let sz:=g8 ws;let e:=succ nk;AA (AA AC (AA (AA (AA (Y7 ws fun d l2=>AA (B3 h j g d ls pz AB i ws ws []) AB (H8 h j g f ls pz (beq (succ (succ sz)) e) k ws l2)) (X1 ws fun d l1d=>AA (B3 h j g d ls pz AB i ws ws []) AB (E1 h j g f d ls pz k ws l1d)) (beq (succ sz) e)) (X1 ws fun d m=>AA (B3 h j g d ls pz AC i ws ws []) AB (H7 h j g f d ls pz k ws m)) (beq sz e)) (O5 ws fun d l0=>AA AC (G5 h j g f ls pz i ws l0 [] 0) (beq d j)) (beq sz (succ e))) (ble sz (succ e))) AB (v0 l ws)
def w4 (h d f i g:ℕ):ℕ->(ℕ->ℕ->W I->ac)×(ℕ->ℕ->W I->ac):=let e:=shiftRight g 5;AD (motive:=fun _=>(ℕ->ℕ->W I->ac)×(ℕ->ℕ->W I->ac)) (fun _ _ ws=>v0 d ws,fun _ _ ws=>v0 d ws) (fun k ih=>AD (motive:=fun _=>(ℕ->ℕ->W I->ac)×(ℕ->ℕ->W I->ac)) (fun _ _ ws=>v3 AC d f ws,fun _ _ ws=>v3 AB d f ws) (fun k1 _=>AD (motive:=fun _=>(ℕ->ℕ->W I->ac)×(ℕ->ℕ->W I->ac)) (fun _ _ ws=>y0 AC h d f ws,fun _ _ ws=>y0 AB h d f ws) (fun k2 _=>Prod.rec (motive:=fun _=>(ℕ->ℕ->W I->ac)×(ℕ->ℕ->W I->ac)) (fun ih0 ih1=>(N8 h d i g e (succ (succ k2)) ih0,O3 h d i g e (succ (succ k2)) ih0 ih1)) ih) k1) k)
def k8 (g d e h f:ℕ) (k:ℕ) (nb:ac) (ls pz:ℕ) (ws:W I):ac:=if nb then (w4 g d e h f k).2 ls pz ws else (w4 g d e h f k).1 ls pz ws
lemma M0 (f e g h d k:ℕ) :
  w4 f e g h d (k+3) =
   (N8 f e h d (shiftRight d 5) (k+2)
    (w4 f e g h d (k+2)).1,
    O3 f e h d (shiftRight d 5) (k+2)
    (w4 f e g h d (k+2)).1
    (w4 f e g h d (k+2)).2):=by
 rfl
def z9 (d:ℕ) (chkT chkS:ac) (ls pz:ℕ) (c:W I):W i2:=if chkT then (if beq (c8 AC c) d then [⟨ls,pz,c⟩] else []) else if chkS then (if l5 d c then [⟨ls,pz,c⟩] else []) else [⟨ls,pz,c⟩]
def k4 (v g f:ℕ) (d:ac) (e sz ls pz:ℕ) (ws:W I)
  (a b:I) (sa sb pmCut:ℕ) (r u:W I) (h:ac):W i2 :=
 let tt:=if h then lor a.tt b.tt else land a.tt b.tt
 if !i3 ls a.tt b.tt tt then [] else
 let l:=if h then sub pz (lor (land a.b b.nc) (land b.b a.nc))
       else sub pz (lor (land a.a b.nc) (land b.a a.nc))
 if !beq (land l f) f then [] else
 if !(if h then n3 v tt ws else n2 tt ws) then [] else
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
 let nw:I:=⟨tt,p,q,j,m,n,x,y,zc,znc⟩
 let other:=lor pmCut (c8 d u)
 let i:=lor other (if d then m else j)
 (if ble (sub sz 1) e&&beq i g &&
   (!(d&&beq sz e)||(beq (lor other j) g||beq (lor other n) g))
  then z9 g AC (d&&beq sz e) tt l (nw::r) else []) ++
 (let t:=sub l a.c
  if ble sz e&&beq (land t f) f &&
   ((d&&beq sz e)||beq (lor i sa) g) &&
   (!(d&&beq (succ sz) e)||A3 g other j n a.s0 a.a0)
  then z9 g (d&&beq sz e) (d&&beq (succ sz) e) tt t (nw::a::r) else []) ++
 (let s:=sub l b.c
  if ble sz e&&beq (land s f) f &&
   ((d&&beq sz e)||beq (lor i sb) g) &&
   (!(d&&beq (succ sz) e)||A3 g other j n b.s0 b.a0)
  then z9 g (d&&beq sz e) (d&&beq (succ sz) e) tt s (nw::b::r) else []) ++
 (let o:=sub (sub l a.c) b.c
  if ble (succ sz) e&&beq (land o f) f
  then z9 g (d&&beq (succ sz) e) (d&&beq (succ (succ sz)) e) tt o (nw::a::b::r) else [])
def k5 (h i f:ℕ) (d:ac) (e sz ls pz:ℕ) (ws:W I) (a:I) (sa:ℕ) (j:W I) :
  W I->W I->ℕ->W i2
 | [],_,_=>[]
 | b::g,k,pmCut =>
  let sb:=e7 d b
  let r:=e5 j k g
  k4 h i f d e sz ls pz ws a b sa sb pmCut r g AC ++
  k4 h i f d e sz ls pz ws a b sa sb pmCut r g AB ++
  k5 h i f d e sz ls pz ws a sa j g (b::k) (lor pmCut sb)
def i4 (g i f:ℕ) (d:ac) (e sz ls pz:ℕ) (ws:W I):W I->W I->ℕ->W i2
 | [],_,_=>[]
 | a::rest,h,preCut =>
  let sa:=e7 d a
  k5 g i f d e sz ls pz ws a sa h rest [] preCut ++
  i4 g i f d e sz ls pz ws rest (a::h) (lor preCut sa)
def D4 (h g d:ℕ) (e sz ls pz:ℕ) (ws:W I) (a:I) (f:ℕ) (r k:W I):W i2 :=
 let tt:=xor h a.tt
 if !A0 ls a.tt tt then [] else
 let i:=sub pz a.c
 if !beq (land i d) d then [] else
 if !t0 h tt ws then [] else
 let l:=xor g a.lo
 let m:=xor g a.hi
 let nw:I:=⟨tt,l,m,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩
 let baseZ0:=lor (lor f (c8 AC k)) a.a0
 (if ble sz e&&beq baseZ0 g then [⟨tt,i,nw::r⟩] else []) ++
 (let j:=sub i a.c
  if ble (succ sz) e&&beq (land j d) d&&beq (lor baseZ0 a.s0) g
  then [⟨tt,j,nw::a::r⟩] else [])
def v4 (g i f:ℕ) (e sz ls pz:ℕ) (ws:W I):W I->W I->ℕ->W i2
 | [],_,_=>[]
 | a::post,h,d =>
  D4 g i f e sz ls pz ws a d (h.reverse++post) post ++
  v4 g i f e sz ls pz ws post (a::h) (lor d a.s0)
def t1 (f g e nk:ℕ) (p:ac×i2):W (ac×i2) :=
 let sz:=g8 p.2.ws
 let d:=succ nk
 if !p.1||beq sz (succ d) then
  if beq (c8 AC p.2.ws) g then
   (i4 f g e AC d sz p.2.ls p.2.pz p.2.ws p.2.ws [] 0).map (fun s=>(AC,s))
  else []
 else
  (i4 f g e AB d sz p.2.ls p.2.pz p.2.ws p.2.ws [] 0).map (fun s=>(AB,s)) ++
  (v4 f g e d sz p.2.ls p.2.pz p.2.ws p.2.ws [] 0).map (fun s=>(AC,s))
lemma m2 {α:Type} (c:ac) (l:W α) (f:α->ac) :
  (if c=AB then l else []).any f=(c&&l.any f):=by
 cases c<;>simp
lemma m3 (d:ℕ) (chkT chkS:ac) (ls pz:ℕ) (c:W I) (f:i2->ac) :
  (z9 d chkT chkS ls pz c).any f =
   if chkT then (beq (c8 AC c) d&&f ⟨ls,pz,c⟩)
   else if chkS then (l5 d c&&f ⟨ls,pz,c⟩)
   else f ⟨ls,pz,c⟩:=by
 unfold z9;cases chkT<;>cases chkS<;>cases beq (c8 AC c) d<;>cases l5 d c<;>simp
lemma L3 (nw a b:I) (e f d:W I) :
  c8 AC (nw::a::b::e5 e f d) =
   lor (a6 (e.reverse++a::(f.reverse++b::d))) nw.s0:=by
 simp only[e5,m4,o2,y8,W1,e7,i6];apply aw;intro r;simp only[au]
 cases nw.s0.testBit r<;>cases a.s0.testBit r<;>cases b.s0.testBit r <;>
 cases (c8 AC e).testBit r<;>cases (c8 AC f).testBit r<;>cases (c8 AC d).testBit r<;>rfl
lemma y6 (nw a:I) (e f d:W I) :
  c8 AC (nw::a::e5 e f d) =
   lor (lor (lor (lor (a6 e) (a6 f)) (a6 d)) nw.s0) a.s0:=by
 simp only[e5,m4,o2,y8,W1,e7,i6];apply aw;intro r;simp only[au]
 cases nw.s0.testBit r<;>cases a.s0.testBit r <;>
 cases (c8 AC e).testBit r<;>cases (c8 AC f).testBit r<;>cases (c8 AC d).testBit r<;>rfl
lemma Yp (o l e d ls pz:ℕ) (j:ℕ->ℕ->W I->ac)
  (ws:W I) (a b:I) (k:ℕ) (m n f:W I) :
  (AA AC
   (G1 l e (shiftRight e 5) pz j ws a b k (a6 f) m n (q6 f) (land a.tt b.tt))
   (i3 ls a.tt b.tt (land a.tt b.tt))) =
  (k4 o l e AC d (succ d) ls pz ws a b a.s0 b.s0 k (e5 m n f) f AC).any
   (fun s=>j s.ls s.pz s.ws):=by
 unfold G1 j0 k4 e5;simp only[g3,k6,V2,m4,al,ae,↓reduceIte];have hble0:ble (sub (succ d) 1) d=AB:=ble_eq.mpr (by change d.succ - 1<=d;omega)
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
   cases beq (lor (lor k (c8 AC f)) (land (land a.lo b.lo) (xor (land a.lo b.lo) (land a.hi b.hi)))) l
   . cases beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) e) e <;>
     cases n2 (land a.tt b.tt) ws<;>simp[i,g]
   . simp only[↓reduceIte]
     cases beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) e) e
     . simp
     . simp only[↓reduceIte,ai,ae]
       cases n2 (land a.tt b.tt) ws<;>simp[i,g,m3]
lemma Yw (g m e d ls pz:ℕ) (k:ℕ->ℕ->W I->ac)
  (ws:W I) (a b:I) (l:ℕ) (n o f:W I) :
  (AA AC
   (G4 g m e (shiftRight e 5) pz k ws a b l (a6 f) n o (q6 f) (lor a.tt b.tt))
   (i3 ls a.tt b.tt (lor a.tt b.tt))) =
  (k4 g m e AC d (succ d) ls pz ws a b a.s0 b.s0 l (e5 n o f) f AB).any
   (fun s=>k s.ls s.pz s.ws):=by
 unfold G4 j1 k4 e5;simp only[g3,k6,V2,m4,al,ae,↓reduceIte];have hble0:ble (sub (succ d) 1) d=AB:=ble_eq.mpr (by change d.succ - 1<=d;omega)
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
   cases beq (lor (lor l (c8 AC f)) (land (lor a.lo b.lo) (xor (lor a.lo b.lo) (lor a.hi b.hi)))) m
   . cases beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) e) e <;>
     cases n3 g (lor a.tt b.tt) ws<;>simp[j,i]
   . simp only[↓reduceIte]
     cases beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) e) e
     . simp
     . simp only[↓reduceIte,ai,ae]
       cases n3 g (lor a.tt b.tt) ws<;>simp[j,i,m3]
lemma M4 (i l d e ls pz:ℕ) (f:ℕ->ℕ->W I->ac) (ws:W I) :
  ∀ m g n,
   G5 i l d (shiftRight d 5) ls pz f ws (q6 m) g n =
    (i4 i l d AC e (succ e) ls pz ws m g n).any (fun s=>f s.ls s.pz s.ws):=by
 have o:∀ a g m k j,
   n8.rec (motive:=fun _=>W I->ℕ->ac) (fun _ _=>AC)
    (fun b p h ih2 k j =>
     AA (AA (ih2 (b::k) (lor j b.s0)) AB (h9 (lor a.tt b.tt) fun tt=>AA AC (G4 i l d (shiftRight d 5) pz f ws a b j p g k h tt) (i3 ls a.tt b.tt tt))) AB (h9 (land a.tt b.tt) fun tt=>AA AC (G1 l d (shiftRight d 5) pz f ws a b j p g k h tt) (i3 ls a.tt b.tt tt)))
    (q6 m) k j =
   (k5 i l d AC e (succ e) ls pz ws a a.s0 g m k j).any (fun s=>f s.ls s.pz s.ws):=by
  intro a g m;induction m with
  | nil=>intro _ _;rfl
  | cons b h ih =>
   intro k j;change AA (motive:=fun _=>ac) (AA (motive:=fun _=>ac) _ AB (h9 (lor a.tt b.tt) fun tt=>AA AC (G4 i l d (shiftRight d 5) pz f ws a b j (a6 h) g k (q6 h) tt) (i3 ls a.tt b.tt tt))) AB (h9 (land a.tt b.tt) fun tt=>AA AC (G1 l d (shiftRight d 5) pz f ws a b j (a6 h) g k (q6 h) tt) (i3 ls a.tt b.tt tt))=_;rw[e9,e9,ih];simp only[k5,e7,aq];rw[Bool.or_assoc];congr 1
   . rw[f3];simpa only[e5,bd] using Yp i l d e ls pz f ws a b j g k h
   . congr 1;rw[f3];simpa only[e5,bd] using Yw i l d e ls pz f ws a b j g k h
 intro m;induction m with
 | nil=>intro _ _;rfl
 | cons a q ih =>
  intro g n
  conv_lhs=>unfold G5
  change AA (motive:=fun _=>ac) (G5 i l d (shiftRight d 5) ls pz f ws (q6 q) (a::g) (lor n a.s0)) AB _=_;rw[e9,ih];simp only[i4,e7,aq];congr 1;exact o a g q [] n
lemma Ea (h o d e sz ls pz:ℕ) (l:ℕ->ℕ->W I->ac) (ws:W I)
  (y:sz<=e) :
  ∀ r i n,
   N4 h o d (shiftRight d 5) e sz ls pz l ws (q6 r) i n =
    (i4 h o d AC e sz ls pz ws r i n).any (fun s=>l s.ls s.pz s.ws):=by
 have x:ble (sub sz 1) e=AB:=ble_eq.mpr (by change sz - 1<=e;omega);have w:ble sz e=AB:=ble_eq.mpr y
 have v:∀ (g:ac) (a b:I) (j:ℕ) (i k f:W I),
   (AA AC
    (h9 (sub pz (if g then lor (land a.b b.nc) (land b.b a.nc) else lor (land a.a b.nc) (land b.a a.nc))) fun m =>
     AA AC
      (h9 (if g then lor a.lo b.lo else land a.lo b.lo) fun p =>
       h9 (if g then lor a.hi b.hi else land a.hi b.hi) fun q =>
        D5 h o d (shiftRight d 5) e sz pz l ws g a b j (a6 f) i k (q6 f)
         (if g then lor a.tt b.tt else land a.tt b.tt) m p q)
      (beq (land m d) d))
    (i3 ls a.tt b.tt (if g then lor a.tt b.tt else land a.tt b.tt))) =
   (k4 h o d AC e sz ls pz ws a b a.s0 b.s0 j (e5 i k f) f g).any (fun s=>l s.ls s.pz s.ws):=by
  intro g a b j i k f;unfold D5 j0 j1 k4 e5
  simp only[f3,g3,z8,k6,V2,m4,x,w,
   al,ak,aj,an,ao,ap]
  cases g<;>simp only[↓reduceIte,ae]
  . cases i3 ls a.tt b.tt (land a.tt b.tt)
    . simp
    . simp only[↓reduceIte,ai,ae]
      cases beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) d) d
      . simp
      . simp only[↓reduceIte,ai,ae]
        cases n2 (land a.tt b.tt) ws
        . simp
        . simp only[↓reduceIte,ai,ae,aq,m2,m3,Bool.or_assoc];have hd:∀ (b1 c:ac),(if b1=AB then c else AC)=(b1&&c):=by intro b1 c;cases b1<;>simp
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
        cases n3 h (lor a.tt b.tt) ws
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
  conv_lhs=>unfold N4
  change AA (motive:=fun _=>ac) (N4 h o d (shiftRight d 5) e sz ls pz l ws (q6 u) (a::i) (lor n a.s0)) AB _=_;rw[e9,ih];simp only[i4,e7,aq];congr 1;clear ih
  have z:∀ rem2 k j,
    n8.rec (motive:=fun _=>W I->ℕ->ac) (fun _ _=>AC)
     (fun b t f ih2 k j =>
      AA (AA (ih2 (b::k) (lor j b.s0)) AB (h9 (lor a.tt b.tt) fun tt =>
        AA AC
         (h9 (sub pz (lor (land a.b b.nc) (land b.b a.nc))) fun m =>
          AA AC
           (h9 (lor a.lo b.lo) fun p=>h9 (lor a.hi b.hi) fun q =>
            D5 h o d (shiftRight d 5) e sz pz l ws AB a b j t i k f tt m p q)
           (beq (land m d) d))
         (i3 ls a.tt b.tt tt))) AB (h9 (land a.tt b.tt) fun tt =>
        AA AC
         (h9 (sub pz (lor (land a.a b.nc) (land b.a a.nc))) fun m =>
          AA AC
           (h9 (land a.lo b.lo) fun p=>h9 (land a.hi b.hi) fun q =>
            D5 h o d (shiftRight d 5) e sz pz l ws AC a b j t i k f tt m p q)
           (beq (land m d) d))
         (i3 ls a.tt b.tt tt)))
     (q6 rem2) k j =
    (k5 h o d AC e sz ls pz ws a a.s0 i rem2 k j).any (fun s=>l s.ls s.pz s.ws):=by
   intro rem2;induction rem2 with
   | nil=>intro _ _;rfl
   | cons b f ih2 =>
    intro k j;change AA (motive:=fun _=>ac) (AA (motive:=fun _=>ac) _ AB (h9 (lor a.tt b.tt) _)) AB (h9 (land a.tt b.tt) _)=_;rw[e9,e9,ih2];simp only[k5,e7,aq,bd];congr 1
    . rw[f3];have hF:=v AC a b j i k f;simp only[ae,↓reduceIte,e5] at hF;exact hF
    . congr 1;rw[f3];have hT:=v AB a b j i k f;simp only[↓reduceIte,e5] at hT;exact hT
  exact z u [] n
lemma W3 (i l e j f sz ls pz:ℕ) (d:ac)
  (k:ℕ->ℕ->W I->ac) (ws:W I)
  (t:sz<=f) (u:d=ble (succ sz) f) :
  ∀ o g,
   B3 i l e j ls pz d k ws o g=AB ->
    (v4 i l e f sz ls pz ws o g (a6 g)).any (fun s=>k s.ls s.pz s.ws)=AB:=by
 have p:ble sz f=AB:=ble_eq.mpr t;intro o;induction o with
 | nil=>intro _ h;cases h
 | cons a m ih =>
  intro g h;change AA (motive:=fun _=>ac) (B3 i l e j ls pz d k ws m (a::g)) AB _=AB at h;rw[e9,af] at h;simp only[v4,aq,af];rcases h with h1 | h2
  . left;unfold D4;simp only[X8,g3,k6,m4] at h1
    by_cases hw:beq (lor j a.s1) l=AB
    . simp only[hw,↓reduceIte] at h1
      by_cases hp:A0 ls a.tt (xor i a.tt)=AB
      . simp only[hp,↓reduceIte] at h1
        by_cases hg:beq (land (sub pz a.c) e) e=AB
        . simp only[hg,↓reduceIte] at h1
          by_cases hf:t0 i (xor i a.tt) ws=AB
          . simp only[hf,↓reduceIte,z8,af] at h1
            simp only[hp,hg,hf,ai,ae,↓reduceIte,aq,
             m2,List.any_cons,bc,bq,p,ak,
             <- u,m4,af]
            rcases h1 with hd | hk
            . left
              by_cases hb:beq (lor (lor (c8 AC g) (c8 AC m)) a.a0) l=AB
              . simp only[hb,↓reduceIte] at hd;exact ag.mpr ⟨hb,hd⟩
              . simp only[hb] at hd;cases hd
            . right
              by_cases ha:d=AB
              . simp only[ha,↓reduceIte] at hk
                by_cases n:beq (land (sub (sub pz a.c) a.c) e) e=AB
                . simp only[n,↓reduceIte] at hk
                  by_cases q:beq (lor (lor (lor (c8 AC g) (c8 AC m)) a.a0) a.s0) l=AB
                  . simp only[q,↓reduceIte] at hk;exact ag.mpr ⟨ag.mpr ⟨ag.mpr ⟨ha,n⟩,q⟩,hk⟩
                  . simp only[q] at hk;cases hk
                . simp only[n] at hk;cases hk
              . simp only[ha] at hk;cases hk
          . simp only[hf] at h1;cases h1
        . simp only[hg] at h1;cases h1
      . simp only[hp] at h1;cases h1
    . simp only[hw] at h1;cases h1
  . right
    have r:a6 (a::g)=lor (a6 g) a.s0:=by
     change a.s0|||a6 g=a6 g|||a.s0;exact bl _ _
    rw[<- r];exact ih (a::g) h2
abbrev E9 (doAnd doOr:I->I->ℕ->ℕ->ℕ->ℕ->W I->W I->e6->ℕ->ac) (a:I) (pre:W I) (l:e6) (mid:W I) (pm1 pm0:ℕ):ac :=
 e6.rec (motive:=fun _=>W I->ℕ->ℕ->ac) (fun _ _ _=>AC)
  (fun b suf1 suf0 post ih mid pm1 pm0 =>
   AA (AA (ih (b::mid) (lor pm1 b.s1) (lor pm0 b.s0)) AB (h9 (lor a.tt b.tt) fun tt=>doOr a b pm1 suf1 pm0 suf0 pre mid post tt)) AB (h9 (land a.tt b.tt) fun tt=>doAnd a b pm1 suf1 pm0 suf0 pre mid post tt)) l mid pm1 pm0
abbrev K0 (ls:ℕ) (doAnd doOr:I->I->ℕ->ℕ->ℕ->ℕ->W I->W I->e6->ℕ->ac) (a:I) (pre:W I) (l:e6) (mid:W I) (pm1 pm0:ℕ):ac :=
 e6.rec (motive:=fun _=>W I->ℕ->ℕ->ac) (fun _ _ _=>AC)
  (fun b suf1 suf0 post ih mid pm1 pm0 =>
   AA (ih (b::mid) (lor pm1 b.s1) (lor pm0 b.s0)) AB (AA
    (h9 (lor a.tt b.tt) fun tt=>AA (doOr a b pm1 suf1 pm0 suf0 pre mid post tt) AC (ble tt ls))
    (AA (h9 (lor a.tt b.tt) fun tt=>doOr a b pm1 suf1 pm0 suf0 pre mid post tt) AB (h9 (land a.tt b.tt) fun tt=>doAnd a b pm1 suf1 pm0 suf0 pre mid post tt))
    (beq b.tt ls))) l mid pm1 pm0
abbrev J9 (ls:ℕ) (doAnd doOr:I->I->ℕ->ℕ->ℕ->ℕ->W I->W I->e6->ℕ->ac) (a:I) (pre:W I) (l:e6) (mid:W I) (pm1 pm0:ℕ):ac :=
 e6.rec (motive:=fun _=>W I->ℕ->ℕ->ac) (fun _ _ _=>AC)
  (fun b suf1 suf0 post ih mid pm1 pm0 =>
   AA (AA (ih (b::mid) (lor pm1 b.s1) (lor pm0 b.s0)) AB (h9 (lor a.tt b.tt) fun tt=>doOr a b pm1 suf1 pm0 suf0 pre mid post tt)) AB (AA
    (AA (h9 (land a.tt b.tt) fun tt=>AA (doAnd a b pm1 suf1 pm0 suf0 pre mid post tt) AC (ble tt ls)) AC (ble b.tt ls))
    (h9 (land a.tt b.tt) fun tt=>doAnd a b pm1 suf1 pm0 suf0 pre mid post tt) (beq b.tt ls))) l mid pm1 pm0
abbrev I0 (ls:ℕ) (doOr:I->I->ℕ->ℕ->ℕ->ℕ->W I->W I->e6->ℕ->ac) (a:I) (pre:W I) (l:e6) (mid:W I) (pm1 pm0:ℕ):ac :=
 e6.rec (motive:=fun _=>W I->ℕ->ℕ->ac) (fun _ _ _=>AC)
  (fun b suf1 suf0 post ih mid pm1 pm0 =>
   AA (ih (b::mid) (lor pm1 b.s1) (lor pm0 b.s0)) AB (h9 (lor a.tt b.tt) fun tt=>AA (doOr a b pm1 suf1 pm0 suf0 pre mid post tt) AC (ble tt ls))) l mid pm1 pm0
abbrev H9 (ls:ℕ) (doAnd doOr:I->I->ℕ->ℕ->ℕ->ℕ->W I->W I->e6->ℕ->ac) (a:I) (pre:W I) (l:e6) (mid:W I) (pm1 pm0:ℕ):ac :=
 e6.rec (motive:=fun _=>W I->ℕ->ℕ->ac) (fun _ _ _=>AC)
  (fun b suf1 suf0 post ih mid pm1 pm0 =>
   AA (AA (ih (b::mid) (lor pm1 b.s1) (lor pm0 b.s0)) AB (h9 (lor a.tt b.tt) fun tt=>doOr a b pm1 suf1 pm0 suf0 pre mid post tt)) AB (AA (h9 (land a.tt b.tt) fun tt=>AA (doAnd a b pm1 suf1 pm0 suf0 pre mid post tt) AC (ble tt ls)) AC (ble b.tt ls))) l mid pm1 pm0
abbrev O7 (doAnd doOr:I->I->ℕ->ℕ->ℕ->ℕ->W I->W I->e6->ℕ->ac) (l:e6) (pre:W I) (pre1 pre0:ℕ):ac :=
 e6.rec (motive:=fun _=>W I->ℕ->ℕ->ac) (fun _ _ _=>AC)
  (fun a _ _ rest ih pre pre1 pre0=>AA (ih (a::pre) (lor pre1 a.s1) (lor pre0 a.s0)) AB (E9 doAnd doOr a pre rest [] pre1 pre0)) l pre pre1 pre0
abbrev O8 (ls:ℕ) (doAnd doOr:I->I->ℕ->ℕ->ℕ->ℕ->W I->W I->e6->ℕ->ac) (l:e6) (pre:W I) (pre1 pre0:ℕ):ac :=
 e6.rec (motive:=fun _=>W I->ℕ->ℕ->ac) (fun _ _ _=>AC)
  (fun a _ _ rest ih pre pre1 pre0 =>
   AA (ih (a::pre) (lor pre1 a.s1) (lor pre0 a.s0)) AB (AA
    (AA (J9 ls doAnd doOr a pre rest [] pre1 pre0) (K0 ls doAnd doOr a pre rest [] pre1 pre0) (ble a.tt ls))
    (E9 doAnd doOr a pre rest [] pre1 pre0) (beq a.tt ls))) l pre pre1 pre0
abbrev O9 (ls:ℕ) (doAnd doOr:I->I->ℕ->ℕ->ℕ->ℕ->W I->W I->e6->ℕ->ac) (l:e6) (pre:W I) (pre1 pre0:ℕ):ac :=
 e6.rec (motive:=fun _=>W I->ℕ->ℕ->ac) (fun _ _ _=>AC)
  (fun a2 _ _ rest2 ih pre pre1 pre0 =>
   AA (ih (a2::pre) (lor pre1 a2.s1) (lor pre0 a2.s0)) AB (AA (H9 ls doAnd doOr a2 pre rest2 [] pre1 pre0) (I0 ls doOr a2 pre rest2 [] pre1 pre0) (ble a2.tt ls))) l pre pre1 pre0
lemma M7 (v z o k sz ls pz:ℕ) (r:ℕ->ℕ->W I->ac) (ws:W I)
  (p u:I->I->ℕ->ℕ->ℕ->ℕ->W I->W I->e6->ℕ->ac)
  (z1:∀ a b d e f,
   ws=d.reverse++a::(e.reverse++b::f) ->
   i3 ls a.tt b.tt (land a.tt b.tt)=AB ->
   p a b (lor (b5 d) (b5 e)) (b5 f) (lor (a6 d) (a6 e)) (a6 f) d e (f4 f) (land a.tt b.tt)=AB ->
   (k4 v z o AB k sz ls pz ws a b a.s1 b.s1 (lor (b5 d) (b5 e)) (e5 d e f) f AC).any (fun s=>r s.ls s.pz s.ws)=AB)
  (zf:∀ a b d e f,
   ws=d.reverse++a::(e.reverse++b::f) ->
   i3 ls a.tt b.tt (lor a.tt b.tt)=AB ->
   u a b (lor (b5 d) (b5 e)) (b5 f) (lor (a6 d) (a6 e)) (a6 f) d e (f4 f) (lor a.tt b.tt)=AB ->
   (k4 v z o AB k sz ls pz ws a b a.s1 b.s1 (lor (b5 d) (b5 e)) (e5 d e f) f AB).any (fun s=>r s.ls s.pz s.ws)=AB) :
  z6 ls p u (f4 ws)=AB ->
   (i4 v z o AB k sz ls pz ws ws [] 0).any (fun s=>r s.ls s.pz s.ws)=AB:=by
 have m:∀ (x:I) (xs:W I),lor (b5 xs) x.s1=b5 (x::xs):=fun x xs=>by
  change b5 xs|||x.s1=x.s1|||b5 xs;exact bl _ _
 have t:∀ (x:I) (xs:W I),lor (a6 xs) x.s0=a6 (x::xs):=fun x xs=>by
  change a6 xs|||x.s0=x.s0|||a6 xs;exact bl _ _
 have j:∀ (d e:W I) (b:I),lor (lor (b5 d) (b5 e)) b.s1=lor (b5 d) (b5 (b::e)):=fun d e b=>by
  change (b5 d|||b5 e)|||b.s1=b5 d|||(b.s1|||b5 e);rw[bk,bl (b5 e) b.s1]
 have q:∀ (d e:W I) (b:I),lor (lor (a6 d) (a6 e)) b.s0=lor (a6 d) (a6 (b::e)):=fun d e b=>by
  change (a6 d|||a6 e)|||b.s0=a6 d|||(b.s0|||a6 e);rw[bk,bl (a6 e) b.s0]
 have i:∀ x y:ℕ,ble x y=AC->y < x:=by
  intro x y h;by_contra zr;have:=ble_eq.mpr (cy zr);rw[this] at h;cases h
 unfold z6;dsimp only
 have zd:∀ a d g e,
   ws=d.reverse++a::(e.reverse++g) ->
   (ls=0\/a.tt=ls) ->
   E9 p u a d (f4 g) e (lor (b5 d) (b5 e)) (lor (a6 d) (a6 e))=AB ->
   (k5 v z o AB k sz ls pz ws a a.s1 d g e (lor (b5 d) (b5 e))).any (fun s=>r s.ls s.pz s.ws)=AB:=by
  intro a d g;induction g with
  | nil=>intro _ _ _ h;cases h
  | cons b f ih =>
   intro e l zl h;change AA (motive:=fun _=>ac) (AA (motive:=fun _=>ac) _ AB (h9 (lor a.tt b.tt) fun tt=>u a b (lor (b5 d) (b5 e)) (b5 f) (lor (a6 d) (a6 e)) (a6 f) d e (f4 f) tt)) AB (h9 (land a.tt b.tt) fun tt=>p a b (lor (b5 d) (b5 e)) (b5 f) (lor (a6 d) (a6 e)) (a6 f) d e (f4 f) tt)=AB at h;rw[e9,e9,f3,f3,af,af] at h;simp only[k5,e7,aq,af];rcases h with h1 | h2 | h3
   . left;left;exact z1 a b d e f l (o5 _ _ _ _ |>.mpr (by tauto)) h1
   . left;right;exact zf a b d e f l (o5 _ _ _ _ |>.mpr (by tauto)) h2
   . right;rw[j,q] at h3;rw[j];exact ih (b::e) (by simpa[be,bd] using l) zl h3
 have zs:∀ a d g e,
   ws=d.reverse++a::(e.reverse++g) ->
   K0 ls p u a d (f4 g) e (lor (b5 d) (b5 e)) (lor (a6 d) (a6 e))=AB ->
   (k5 v z o AB k sz ls pz ws a a.s1 d g e (lor (b5 d) (b5 e))).any (fun s=>r s.ls s.pz s.ws)=AB:=by
  intro a d g;induction g with
  | nil=>intro _ _ h;cases h
  | cons b f ih =>
   intro e l h;change AA (motive:=fun _=>ac) _ AB _=AB at h;rw[e9,af] at h;simp only[k5,e7,aq,af];rcases h with h1 | h2
   . simp only[f3,g3,z8] at h1
     by_cases za:beq b.tt ls=AB
     . simp only[za,↓reduceIte,af] at h1;have zp:b.tt=ls:=beq_eq.mp za;rcases h1 with ha1 | ho1
       . left;left;exact z1 a b d e f l (o5 _ _ _ _ |>.mpr (inr (inr (inl zp)))) ha1
       . left;right;exact zf a b d e f l (o5 _ _ _ _ |>.mpr (inr (inr (inl zp)))) ho1
     . simp only[za,ae,↓reduceIte] at h1
       cases n:ble (lor a.tt b.tt) ls
       . simp only[n,ae,↓reduceIte] at h1;left;right;exact zf a b d e f l (o5 _ _ _ _ |>.mpr (inr (inr (inr (i _ _ n))))) h1
       . simp only[n,↓reduceIte] at h1;cases h1
   . right;rw[j,q] at h2;rw[j];exact ih (b::e) (by simpa[be,bd] using l) h2
 have zt:∀ a d g e,
   ws=d.reverse++a::(e.reverse++g) ->
   ls < a.tt ->
   J9 ls p u a d (f4 g) e (lor (b5 d) (b5 e)) (lor (a6 d) (a6 e))=AB ->
   (k5 v z o AB k sz ls pz ws a a.s1 d g e (lor (b5 d) (b5 e))).any (fun s=>r s.ls s.pz s.ws)=AB:=by
  intro a d g;induction g with
  | nil=>intro _ _ _ h;cases h
  | cons b f ih =>
   intro e l zh h;change AA (motive:=fun _=>ac) (AA (motive:=fun _=>ac) _ AB _) AB _=AB at h;rw[e9,e9,af,af] at h;simp only[k5,e7,aq,af];rcases h with h1 | h2 | h3
   . left;left;simp only[f3,g3] at h1
     by_cases za:beq b.tt ls=AB
     . simp only[za,↓reduceIte] at h1;exact z1 a b d e f l (o5 _ _ _ _ |>.mpr (inr (inr (inl (beq_eq.mp za))))) h1
     . simp only[za,ae,↓reduceIte] at h1
       cases zi:ble b.tt ls
       . simp only[zi,ae,↓reduceIte] at h1
         cases zb:ble (land a.tt b.tt) ls
         . simp only[zb,ae,↓reduceIte] at h1;exact z1 a b d e f l (o5 _ _ _ _ |>.mpr (inr (inr (inr (i _ _ zb))))) h1
         . simp only[zb,↓reduceIte] at h1;cases h1
       . simp only[zi,↓reduceIte] at h1;cases h1
   . left;right;rw[f3] at h2;have z0:ls < lor a.tt b.tt:=lt_of_lt_of_le zh (V8 a.tt b.tt);exact zf a b d e f l (o5 _ _ _ _ |>.mpr (inr (inr (inr z0)))) h2
   . right;rw[j,q] at h3;rw[j];exact ih (b::e) (by simpa[be,bd] using l) zh h3
 have zn:∀ a d g e,
   ws=d.reverse++a::(e.reverse++g) ->
   I0 ls u a d (f4 g) e (lor (b5 d) (b5 e)) (lor (a6 d) (a6 e))=AB ->
   (k5 v z o AB k sz ls pz ws a a.s1 d g e (lor (b5 d) (b5 e))).any (fun s=>r s.ls s.pz s.ws)=AB:=by
  intro a d g;induction g with
  | nil=>intro _ _ h;cases h
  | cons b f ih =>
   intro e l h;change AA (motive:=fun _=>ac) _ AB _=AB at h;rw[e9,af] at h;simp only[k5,e7,aq,af];rcases h with h1 | h2
   . simp only[f3,g3] at h1
     cases n:ble (lor a.tt b.tt) ls
     . simp only[n,ae,↓reduceIte] at h1;left;right;exact zf a b d e f l (o5 _ _ _ _ |>.mpr (inr (inr (inr (i _ _ n))))) h1
     . simp only[n,↓reduceIte] at h1;cases h1
   . right;rw[j,q] at h2;rw[j];exact ih (b::e) (by simpa[be,bd] using l) h2
 have zo:∀ a d g e,
   ws=d.reverse++a::(e.reverse++g) ->
   ls < a.tt ->
   H9 ls p u a d (f4 g) e (lor (b5 d) (b5 e)) (lor (a6 d) (a6 e))=AB ->
   (k5 v z o AB k sz ls pz ws a a.s1 d g e (lor (b5 d) (b5 e))).any (fun s=>r s.ls s.pz s.ws)=AB:=by
  intro a d g;induction g with
  | nil=>intro _ _ _ h;cases h
  | cons b f ih =>
   intro e l zh h;change AA (motive:=fun _=>ac) (AA (motive:=fun _=>ac) _ AB _) AB _=AB at h;rw[e9,e9,af,af] at h;simp only[k5,e7,aq,af];rcases h with h1 | h2 | h3
   . left;left;simp only[f3,g3] at h1
     cases zi:ble b.tt ls
     . simp only[zi,ae,↓reduceIte] at h1
       cases zb:ble (land a.tt b.tt) ls
       . simp only[zb,ae,↓reduceIte] at h1;exact z1 a b d e f l (o5 _ _ _ _ |>.mpr (inr (inr (inr (i _ _ zb))))) h1
       . simp only[zb,↓reduceIte] at h1;cases h1
     . simp only[zi,↓reduceIte] at h1;cases h1
   . left;right;rw[f3] at h2;have z0:ls < lor a.tt b.tt:=lt_of_lt_of_le zh (V8 a.tt b.tt);exact zf a b d e f l (o5 _ _ _ _ |>.mpr (inr (inr (inr z0)))) h2
   . right;rw[j,q] at h3;rw[j];exact ih (b::e) (by simpa[be,bd] using l) zh h3
 have ze:∀ g d,
   ws=d.reverse++g ->
   ls=0 ->
   O7 p u (f4 g) d (b5 d) (a6 d)=AB ->
   (i4 v z o AB k sz ls pz ws g d (b5 d)).any (fun s=>r s.ls s.pz s.ws)=AB:=by
  intro g;induction g with
  | nil=>intro _ _ _ h;cases h
  | cons a w ih =>
   intro d l zl h;change AA (motive:=fun _=>ac) _ AB _=AB at h;rw[e9,af] at h;simp only[i4,e7,aq,af];rcases h with h1 | h2
   . left;have z2:b5 d=lor (b5 d) (b5 []):=by change b5 d=b5 d|||0;simp
     have zk:a6 d=lor (a6 d) (a6 []):=by change a6 d=a6 d|||0;simp
     rw[z2,zk] at h1;rw[z2];exact zd a d w [] (by simpa using l) (inl zl) h1
   . right;rw[m,t] at h2;rw[m];exact ih (a::d) (by simpa[be,bd] using l) zl h2
 have zj:∀ g d,
   ws=d.reverse++g ->
   O8 ls p u (f4 g) d (b5 d) (a6 d)=AB ->
   (i4 v z o AB k sz ls pz ws g d (b5 d)).any (fun s=>r s.ls s.pz s.ws)=AB:=by
  intro g;induction g with
  | nil=>intro _ _ h;cases h
  | cons a w ih =>
   intro d l h;change AA (motive:=fun _=>ac) _ AB _=AB at h;rw[e9,af] at h;simp only[i4,e7,aq,af];rcases h with h1 | h2
   . left;have z2:b5 d=lor (b5 d) (b5 []):=by change b5 d=b5 d|||0;simp
     have zk:a6 d=lor (a6 d) (a6 []):=by change a6 d=a6 d|||0;simp
     rw[z2,zk] at h1;rw[z2];rw[g3] at h1
     by_cases zc:beq a.tt ls=AB
     . simp only[zc,↓reduceIte] at h1;exact zd a d w [] (by simpa using l) (inr (beq_eq.mp zc)) h1
     . simp only[zc,ae,↓reduceIte] at h1;rw[g3] at h1
       cases n:ble a.tt ls
       . simp only[n,ae,↓reduceIte] at h1;exact zt a d w [] (by simpa using l) (i _ _ n) h1
       . simp only[n,↓reduceIte] at h1;exact zs a d w [] (by simpa using l) h1
   . right;rw[m,t] at h2;rw[m];exact ih (a::d) (by simpa[be,bd] using l) h2
 have zm:∀ g d,
   ws=d.reverse++g ->
   O9 ls p u (f4 g) d (b5 d) (a6 d)=AB ->
   (i4 v z o AB k sz ls pz ws g d (b5 d)).any (fun s=>r s.ls s.pz s.ws)=AB:=by
  intro g;induction g with
  | nil=>intro _ _ h;cases h
  | cons a2 zg ih =>
   intro d l h;change AA (motive:=fun _=>ac) _ AB _=AB at h;rw[e9,af] at h;simp only[i4,e7,aq,af];rcases h with h1 | h2
   . left;have z2:b5 d=lor (b5 d) (b5 []):=by change b5 d=b5 d|||0;simp
     have zk:a6 d=lor (a6 d) (a6 []):=by change a6 d=a6 d|||0;simp
     rw[z2,zk] at h1;rw[z2];rw[g3] at h1
     cases n:ble a2.tt ls
     . simp only[n,ae,↓reduceIte] at h1;exact zo a2 d zg [] (by simpa using l) (i _ _ n) h1
     . simp only[n,↓reduceIte] at h1;exact zn a2 d zg [] (by simpa using l) h1
   . right;rw[m,t] at h2;rw[m];exact ih (a2::d) (by simpa[be,bd] using l) h2
 intro h;rw[g3] at h
 by_cases h0:beq ls 0=AB
 . simp only[h0,↓reduceIte] at h;exact ze ws [] rfl (beq_eq.mp h0) h
 . simp only[h0,ae,↓reduceIte] at h
   cases ws with
   | nil=>cases h
   | cons a w =>
    change AA (motive:=fun _=>ac) _ _ (beq a.tt ls)=AB at h;rw[g3] at h
    by_cases zc:beq a.tt ls=AB
    . simp only[zc,↓reduceIte] at h;rw[e9,af] at h;simp only[i4,e7,aq,af];rcases h with h1 | h2
      . left;exact zd a [] w [] rfl (inr (beq_eq.mp zc)) h1
      . right;have zu:b5 [a]=a.s1:=by change a.s1|||0=a.s1;simp
        have zv:a6 [a]=a.s0:=by change a.s0|||0=a.s0;simp
        have zq:lor 0 a.s1=b5 [a]:=by change 0|||a.s1=a.s1|||0;simp
        rw[<- zu,<- zv] at h2;rw[zq];exact zm w [a] rfl h2
    . simp only[zc,ae,↓reduceIte] at h;exact zj (a::w) [] rfl h
lemma L9 (z z2 p l sz ls pz:ℕ) (u:ℕ->ℕ->W I->ac) (ws:W I)
  (zy:(ws.map I.tt).Nodup)
  (q w:I->I->ℕ->ℕ->ℕ->ℕ->W I->W I->e6->ℕ->ac)
  (zf:∀ a b d e f,
   ws=d.reverse++a::(e.reverse++b::f) ->
   (k4 z z2 p AB l sz ls pz ws a b a.s1 b.s1 (lor (b5 d) (b5 e)) (e5 d e f) f AC).any (fun s=>u s.ls s.pz s.ws)=AB ->
   i3 ls a.tt b.tt (land a.tt b.tt)=AB /\
   q a b (lor (b5 d) (b5 e)) (b5 f) (lor (a6 d) (a6 e)) (a6 f) d e (f4 f) (land a.tt b.tt)=AB)
  (zr:∀ a b d e f,
   ws=d.reverse++a::(e.reverse++b::f) ->
   (k4 z z2 p AB l sz ls pz ws a b a.s1 b.s1 (lor (b5 d) (b5 e)) (e5 d e f) f AB).any (fun s=>u s.ls s.pz s.ws)=AB ->
   i3 ls a.tt b.tt (lor a.tt b.tt)=AB /\
   w a b (lor (b5 d) (b5 e)) (b5 f) (lor (a6 d) (a6 e)) (a6 f) d e (f4 f) (lor a.tt b.tt)=AB) :
  (i4 z z2 p AB l sz ls pz ws ws [] 0).any (fun s=>u s.ls s.pz s.ws)=AB ->
   z6 ls q w (f4 ws)=AB:=by
 have n:∀ (x:I) (xs:W I),lor (b5 xs) x.s1=b5 (x::xs):=fun x xs=>by
  change b5 xs|||x.s1=x.s1|||b5 xs;exact bl _ _
 have v:∀ (x:I) (xs:W I),lor (a6 xs) x.s0=a6 (x::xs):=fun x xs=>by
  change a6 xs|||x.s0=x.s0|||a6 xs;exact bl _ _
 have j:∀ (d e:W I) (b:I),lor (lor (b5 d) (b5 e)) b.s1=lor (b5 d) (b5 (b::e)):=fun d e b=>by
  change (b5 d|||b5 e)|||b.s1=b5 d|||(b.s1|||b5 e);rw[bk,bl (b5 e) b.s1]
 have r:∀ (d e:W I) (b:I),lor (lor (a6 d) (a6 e)) b.s0=lor (a6 d) (a6 (b::e)):=fun d e b=>by
  change (a6 d|||a6 e)|||b.s0=a6 d|||(b.s0|||a6 e);rw[bk,bl (a6 e) b.s0]
 have i:∀ x y:ℕ,y < x->ble x y=AC:=by
  intro x y h;cases hb:ble x y
  . rfl
  . have:=ble_eq.mp hb;omega
 unfold z6;dsimp only
 have zk:∀ a d g e,
   ws=d.reverse++a::(e.reverse++g) ->
   (k5 z z2 p AB l sz ls pz ws a a.s1 d g e (lor (b5 d) (b5 e))).any (fun s=>u s.ls s.pz s.ws)=AB ->
   E9 q w a d (f4 g) e (lor (b5 d) (b5 e)) (lor (a6 d) (a6 e))=AB:=by
  intro a d g;induction g with
  | nil=>intro _ _ h;cases h
  | cons b f ih =>
   intro e m h;simp only[k5,e7,aq,af] at h;change AA (motive:=fun _=>ac) (AA (motive:=fun _=>ac) _ AB (h9 (lor a.tt b.tt) fun tt=>w a b (lor (b5 d) (b5 e)) (b5 f) (lor (a6 d) (a6 e)) (a6 f) d e (f4 f) tt)) AB (h9 (land a.tt b.tt) fun tt=>q a b (lor (b5 d) (b5 e)) (b5 f) (lor (a6 d) (a6 e)) (a6 f) d e (f4 f) tt)=AB;rw[e9,e9,f3,f3,af,af];rcases h with (h1 | h2) | h3
   . left;exact (zf a b d e f m h1).2
   . right;left;simpa only[f3] using (zr a b d e f m h2).2
   . right;right;rw[j] at h3;rw[j,r];exact ih (b::e) (by simpa[be,bd] using m) h3
 have x1:∀ a d g e,
   ws=d.reverse++a::(e.reverse++g) ->
   ls≠0->a.tt≠ls->a.tt<=ls ->
   (k5 z z2 p AB l sz ls pz ws a a.s1 d g e (lor (b5 d) (b5 e))).any (fun s=>u s.ls s.pz s.ws)=AB ->
   K0 ls q w a d (f4 g) e (lor (b5 d) (b5 e)) (lor (a6 d) (a6 e))=AB:=by
  intro a d g;induction g with
  | nil=>intro _ _ _ _ _ h;cases h
  | cons b f ih =>
   intro e m k o ze h;simp only[k5,e7,aq,af] at h;change AA (motive:=fun _=>ac) _ AB _=AB;rw[e9,af];rcases h with (h1 | h2) | h3
   . left;simp only[f3,g3,z8];have ⟨z0,za⟩:=zf a b d e f m h1;have hpor':=(o5 _ _ _ _).mp z0;have zm:land a.tt b.tt<=ls:=le_trans (V4 a.tt b.tt) ze;have zz:b.tt=ls:=by rcases hpor' with h | h | h | h<;>first | exact absurd h k | exact absurd h o | exact h | omega
     simp only[beq_eq.mpr zz,↓reduceIte,af,za,true_or]
   . left;simp only[f3,g3,z8];have ⟨z0,za⟩:=zr a b d e f m h2
     by_cases zi:beq b.tt ls=AB
     . simp only[zi,↓reduceIte,af,za,or_true]
     . have z1:b.tt≠ls:=fun he=>zi (beq_eq.mpr he);have hpor':=(o5 _ _ _ _).mp z0;have zb:ls < lor a.tt b.tt:=by rcases hpor' with h | h | h | h<;>first | exact absurd h k | exact absurd h o | exact absurd h z1 | exact h
       simp only[zi,i _ _ zb,↓reduceIte,ae,za]
   . right;rw[j] at h3;rw[j,r];exact ih (b::e) (by simpa[be,bd] using m) k o ze h3
 have x2:∀ a d g e,
   ws=d.reverse++a::(e.reverse++g) ->
   ls≠0->a.tt≠ls ->
   (k5 z z2 p AB l sz ls pz ws a a.s1 d g e (lor (b5 d) (b5 e))).any (fun s=>u s.ls s.pz s.ws)=AB ->
   J9 ls q w a d (f4 g) e (lor (b5 d) (b5 e)) (lor (a6 d) (a6 e))=AB:=by
  intro a d g;induction g with
  | nil=>intro _ _ _ _ h;cases h
  | cons b f ih =>
   intro e m k o h;simp only[k5,e7,aq,af] at h;change AA (motive:=fun _=>ac) (AA (motive:=fun _=>ac) _ AB _) AB _=AB;rw[e9,e9,af,af];rcases h with (h1 | h2) | h3
   . left;simp only[f3,g3];have ⟨z0,za⟩:=zf a b d e f m h1
     by_cases zi:beq b.tt ls=AB
     . simp only[zi,↓reduceIte,za]
     . have z1:b.tt≠ls:=fun he=>zi (beq_eq.mpr he);have hpor':=(o5 _ _ _ _).mp z0;have zb:ls < land a.tt b.tt:=by rcases hpor' with h | h | h | h<;>first | exact absurd h k | exact absurd h o | exact absurd h z1 | exact h
       have zn:ls < b.tt:=lt_of_lt_of_le zb (Dt a.tt b.tt);simp only[zi,i _ _ zn,i _ _ zb,↓reduceIte,ae,za]
   . right;left;simpa only[f3] using (zr a b d e f m h2).2
   . right;right;rw[j] at h3;rw[j,r];exact ih (b::e) (by simpa[be,bd] using m) k o h3
 have zv:∀ a d g e,
   ws=d.reverse++a::(e.reverse++g) ->
   ls≠0->a.tt≠ls->a.tt<=ls->(∀ b ∈ g,b.tt≠ls) ->
   (k5 z z2 p AB l sz ls pz ws a a.s1 d g e (lor (b5 d) (b5 e))).any (fun s=>u s.ls s.pz s.ws)=AB ->
   I0 ls w a d (f4 g) e (lor (b5 d) (b5 e)) (lor (a6 d) (a6 e))=AB:=by
  intro a d g;induction g with
  | nil=>intro _ _ _ _ _ _ h;cases h
  | cons b f ih =>
   intro e m k o ze zd h;have z1:b.tt≠ls:=zd b (by simp);simp only[k5,e7,aq,af] at h;change AA (motive:=fun _=>ac) _ AB _=AB;rw[e9,af];rcases h with (h1 | h2) | h3
   . exfalso;have hpor':=(o5 _ _ _ _).mp (zf a b d e f m h1).1;have zm:land a.tt b.tt<=ls:=le_trans (V4 a.tt b.tt) ze;rcases hpor' with h | h | h | h<;>first | exact k h | exact o h | exact z1 h | omega
   . left;simp only[f3,g3];have ⟨z0,za⟩:=zr a b d e f m h2;have hpor':=(o5 _ _ _ _).mp z0;have zb:ls < lor a.tt b.tt:=by rcases hpor' with h | h | h | h<;>first | exact absurd h k | exact absurd h o | exact absurd h z1 | exact h
     simp only[i _ _ zb,↓reduceIte,ae,za]
   . right;rw[j] at h3;rw[j,r];exact ih (b::e) (by simpa[be,bd] using m) k o ze (fun x hx=>zd x (by simp[hx])) h3
 have zw:∀ a d g e,
   ws=d.reverse++a::(e.reverse++g) ->
   ls≠0->a.tt≠ls->(∀ b ∈ g,b.tt≠ls) ->
   (k5 z z2 p AB l sz ls pz ws a a.s1 d g e (lor (b5 d) (b5 e))).any (fun s=>u s.ls s.pz s.ws)=AB ->
   H9 ls q w a d (f4 g) e (lor (b5 d) (b5 e)) (lor (a6 d) (a6 e))=AB:=by
  intro a d g;induction g with
  | nil=>intro _ _ _ _ _ h;cases h
  | cons b f ih =>
   intro e m k o zd h;have z1:b.tt≠ls:=zd b (by simp);simp only[k5,e7,aq,af] at h;change AA (motive:=fun _=>ac) (AA (motive:=fun _=>ac) _ AB _) AB _=AB;rw[e9,e9,af,af];rcases h with (h1 | h2) | h3
   . left;simp only[f3,g3];have ⟨z0,za⟩:=zf a b d e f m h1;have hpor':=(o5 _ _ _ _).mp z0;have zb:ls < land a.tt b.tt:=by rcases hpor' with h | h | h | h<;>first | exact absurd h k | exact absurd h o | exact absurd h z1 | exact h
     have zn:ls < b.tt:=lt_of_lt_of_le zb (Dt a.tt b.tt);simp only[i _ _ zn,i _ _ zb,↓reduceIte,ae,za]
   . right;left;simpa only[f3] using (zr a b d e f m h2).2
   . right;right;rw[j] at h3;rw[j,r];exact ih (b::e) (by simpa[be,bd] using m) k o (fun x hx=>zd x (by simp[hx])) h3
 have zl:∀ g d,
   ws=d.reverse++g ->
   (i4 z z2 p AB l sz ls pz ws g d (b5 d)).any (fun s=>u s.ls s.pz s.ws)=AB ->
   O7 q w (f4 g) d (b5 d) (a6 d)=AB:=by
  intro g;induction g with
  | nil=>intro _ _ h;cases h
  | cons a t ih =>
   intro d m h;simp only[i4,e7,aq,af] at h;change AA (motive:=fun _=>ac) _ AB _=AB;rw[e9,af];rcases h with h1 | h2
   . left;have zg:b5 d=lor (b5 d) (b5 []):=by change b5 d=b5 d|||0;simp
     have zs:a6 d=lor (a6 d) (a6 []):=by change a6 d=a6 d|||0;simp
     rw[zg] at h1;rw[zg,zs];exact zk a d t [] (by simpa using m) h1
   . right;rw[n] at h2;rw[n,v];exact ih (a::d) (by simpa[be,bd] using m) h2
 have zq:∀ g d,
   ws=d.reverse++g ->
   ls≠0 ->
   (i4 z z2 p AB l sz ls pz ws g d (b5 d)).any (fun s=>u s.ls s.pz s.ws)=AB ->
   O8 ls q w (f4 g) d (b5 d) (a6 d)=AB:=by
  intro g;induction g with
  | nil=>intro _ _ _ h;cases h
  | cons a t ih =>
   intro d m k h;simp only[i4,e7,aq,af] at h;change AA (motive:=fun _=>ac) _ AB _=AB;rw[e9,af];rcases h with h1 | h2
   . left;have zg:b5 d=lor (b5 d) (b5 []):=by change b5 d=b5 d|||0;simp
     have zs:a6 d=lor (a6 d) (a6 []):=by change a6 d=a6 d|||0;simp
     rw[zg] at h1;rw[zg,zs];rw[g3]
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
   O9 ls q w (f4 g) d (b5 d) (a6 d)=AB:=by
  intro g;induction g with
  | nil=>intro _ _ _ _ h;cases h
  | cons a2 zh ih =>
   intro d m k zd h;have zp:a2.tt≠ls:=zd a2 (by simp);have zc:∀ x ∈ zh,x.tt≠ls:=fun x hx=>zd x (by simp[hx]);simp only[i4,e7,aq,af] at h;change AA (motive:=fun _=>ac) _ AB _=AB;rw[e9,af];rcases h with h1 | h2
   . left;have zg:b5 d=lor (b5 d) (b5 []):=by change b5 d=b5 d|||0;simp
     have zs:a6 d=lor (a6 d) (a6 []):=by change a6 d=a6 d|||0;simp
     rw[zg] at h1;rw[zg,zs]
     cases zo:ble a2.tt ls
     .
      exact zw a2 d zh [] (by simpa using m) k zp zc h1
     .
      exact zv a2 d zh [] (by simpa using m) k zp (ble_eq.mp zo) zc h1
   . right;rw[n] at h2;rw[n,v];exact ih (a2::d) (by simpa[be,bd] using m) k zc h2
 intro h;rw[g3]
 by_cases h0:beq ls 0=AB
 . simp only[h0,↓reduceIte];exact zl ws [] rfl h
 . simp only[h0,ae,↓reduceIte];have k:ls≠0:=fun he=>h0 (beq_eq.mpr he)
   cases ws with
   | nil=>cases h
   | cons a t =>
    change AA (motive:=fun _=>ac) _ _ (beq a.tt ls)=AB;rw[g3]
    by_cases zj:beq a.tt ls=AB
    . simp only[zj,↓reduceIte];rw[e9,af];simp only[i4,e7,aq,af] at h;rcases h with h1 | h2
      . left;exact zk a [] t [] rfl h1
      . right;have xa:b5 [a]=a.s1:=by change a.s1|||0=a.s1;simp
        have xb:a6 [a]=a.s0:=by change a.s0|||0=a.s0;simp
        have zx:lor 0 a.s1=b5 [a]:=by change 0|||a.s1=a.s1|||0;simp
        have zu:a.tt ∉ t.map I.tt:=(bf.mp zy).1
        have zc:∀ x ∈ t,x.tt≠ls:=fun x hx he =>
         zu (az.mpr ⟨x,hx,he.trans (beq_eq.mp zj).symm⟩)
        rw[zx] at h2;rw[<- xa,<- xb];exact zt t [a] rfl k zc h2
    . simp only[zj,ae,↓reduceIte];exact zq (a::t) [] rfl k h
lemma M1 (ck:I->ac) (ls:ℕ)
  (n o:I->ac->I->ac->ℕ->ℕ->W I->W I->d7->ℕ->ac)
  (fAnd fOr:I->I->ℕ->ℕ->ℕ->ℕ->W I->W I->e6->ℕ->ac)
  (hA:∀ a b f d e h tt,
   n a (ck a) b (ck b) f (b5 h) d e (f5 ck h) tt =
   fAnd a b f (b5 h) (lor (a6 d) (a6 e)) (a6 h) d e (f4 h) tt)
  (hO:∀ a b f d e h tt,
   o a (ck a) b (ck b) f (b5 h) d e (f5 ck h) tt =
   fOr a b f (b5 h) (lor (a6 d) (a6 e)) (a6 h) d e (f4 h) tt)
  (ws:W I) :
  w5 ls n o (f5 ck ws)=z6 ls fAnd fOr (f4 ws):=by
 have m:∀ (x:I) (xs:W I),lor (a6 xs) x.s0=a6 (x::xs):=fun x xs=>by
  change a6 xs|||x.s0=x.s0|||a6 xs;exact bl _ _
 have k:∀ (d e:W I) (b:I),lor (lor (a6 d) (a6 e)) b.s0=lor (a6 d) (a6 (b::e)):=fun d e b=>by
  change (a6 d|||a6 e)|||b.s0=a6 d|||(b.s0|||a6 e);rw[bk,bl (a6 e) b.s0]
 have w:∀ d:W I,a6 d=lor (a6 d) (a6 []):=fun d=>by change a6 d=a6 d|||0;simp
 have z0:∀ a:I,a.s0=a6 [a]:=fun a=>by change a.s0=a.s0|||0;simp
 let iF (a:I) (ka:ac) (d:W I) (g:d7):=d7.rec (motive:=fun _=>W I->ℕ->ac) (fun _ _=>AC)
  (fun b kb j h ih e f=>AA (AA (ih (b::e) (lor f b.s1)) AB (o a ka b kb f j d e h (lor a.tt b.tt))) AB (n a ka b kb f j d e h (land a.tt b.tt))) g
 let iL (a:I) (ka:ac) (d:W I) (g:d7):=d7.rec (motive:=fun _=>W I->ℕ->ac) (fun _ _=>AC)
  (fun b kb j h ih e f=>AA (ih (b::e) (lor f b.s1)) AB (AA (let tt:=lor a.tt b.tt;AA (o a ka b kb f j d e h tt) AC (ble tt ls)) (AA (o a ka b kb f j d e h (lor a.tt b.tt)) AB (n a ka b kb f j d e h (land a.tt b.tt))) (beq b.tt ls))) g
 let iG (a:I) (ka:ac) (d:W I) (g:d7):=d7.rec (motive:=fun _=>W I->ℕ->ac) (fun _ _=>AC)
  (fun b kb j h ih e f=>AA (AA (ih (b::e) (lor f b.s1)) AB (o a ka b kb f j d e h (lor a.tt b.tt))) AB (AA (AA (let tt:=land a.tt b.tt;AA (n a ka b kb f j d e h tt) AC (ble tt ls)) AC (ble b.tt ls)) (n a ka b kb f j d e h (land a.tt b.tt)) (beq b.tt ls))) g
 let iLN (a:I) (ka:ac) (d:W I) (g:d7):=d7.rec (motive:=fun _=>W I->ℕ->ac) (fun _ _=>AC)
  (fun b kb j h ih e f=>AA (ih (b::e) (lor f b.s1)) AB (let tt:=lor a.tt b.tt;AA (o a ka b kb f j d e h tt) AC (ble tt ls))) g
 let iGN (a:I) (ka:ac) (d:W I) (g:d7):=d7.rec (motive:=fun _=>W I->ℕ->ac) (fun _ _=>AC)
  (fun b kb j h ih e f=>AA (AA (ih (b::e) (lor f b.s1)) AB (o a ka b kb f j d e h (lor a.tt b.tt))) AB (AA (let tt:=land a.tt b.tt;AA (n a ka b kb f j d e h tt) AC (ble tt ls)) AC (ble b.tt ls))) g
 have q:∀ a d g e f,iF a (ck a) d (f5 ck g) e f=E9 fAnd fOr a d (f4 g) e f (lor (a6 d) (a6 e)):=by
  intro a d g;induction g with | nil=>intro _ _;rfl | cons b h ih=>intro e f;dsimp only[iF,f5,f4,E9] at ih ⊢;rw[hA,hO,k,ih (b::e) (lor f b.s1)];rfl
 have y:∀ a d g e f,iL a (ck a) d (f5 ck g) e f=K0 ls fAnd fOr a d (f4 g) e f (lor (a6 d) (a6 e)):=by
  intro a d g;induction g with | nil=>intro _ _;rfl | cons b h ih=>intro e f;dsimp only[iL,f5,f4,K0] at ih ⊢;rw[hA,hO,k,ih (b::e) (lor f b.s1)];rfl
 have z:∀ a d g e f,iG a (ck a) d (f5 ck g) e f=J9 ls fAnd fOr a d (f4 g) e f (lor (a6 d) (a6 e)):=by
  intro a d g;induction g with | nil=>intro _ _;rfl | cons b h ih=>intro e f;dsimp only[iG,f5,f4,J9] at ih ⊢;rw[hA,hO,k,ih (b::e) (lor f b.s1)];rfl
 have u:∀ a d g e f,iLN a (ck a) d (f5 ck g) e f=I0 ls fOr a d (f4 g) e f (lor (a6 d) (a6 e)):=by
  intro a d g;induction g with | nil=>intro _ _;rfl | cons b h ih=>intro e f;dsimp only[iLN,f5,f4,I0] at ih ⊢;rw[hO,k,ih (b::e) (lor f b.s1)];rfl
 have v:∀ a d g e f,iGN a (ck a) d (f5 ck g) e f=H9 ls fAnd fOr a d (f4 g) e f (lor (a6 d) (a6 e)):=by
  intro a d g;induction g with | nil=>intro _ _;rfl | cons b h ih=>intro e f;dsimp only[iGN,f5,f4,H9] at ih ⊢;rw[hA,hO,k,ih (b::e) (lor f b.s1)];rfl
 have t:∀ g d i,d7.rec (motive:=fun _=>W I->ℕ->ac) (fun _ _=>AC) (fun a ka _ l ih d i=>AA (ih (a::d) (lor i a.s1)) AB (iF a ka d l [] i)) (f5 ck g) d i=O7 fAnd fOr (f4 g) d i (a6 d):=by
  intro g;induction g with | nil=>intro _ _;rfl | cons a l ih=>intro d i;dsimp only[f5,f4,O7];rw[q,m,<- w d,ih (a::d) (lor i a.s1)]
 have s:∀ g d i,d7.rec (motive:=fun _=>W I->ℕ->ac) (fun _ _=>AC) (fun a ka _ l ih d i=>AA (ih (a::d) (lor i a.s1)) AB (AA (AA (iG a ka d l [] i) (iL a ka d l [] i) (ble a.tt ls)) (iF a ka d l [] i) (beq a.tt ls))) (f5 ck g) d i=O8 ls fAnd fOr (f4 g) d i (a6 d):=by
  intro g;induction g with | nil=>intro _ _;rfl | cons a l ih=>intro d i;dsimp only[f5,f4,O8];rw[z,y,q,m,<- w d,ih (a::d) (lor i a.s1)]
 have r:∀ g d i,d7.rec (motive:=fun _=>W I->ℕ->ac) (fun _ _=>AC) (fun a2 ka2 _ p ih d i=>AA (ih (a2::d) (lor i a2.s1)) AB (AA (iGN a2 ka2 d p [] i) (iLN a2 ka2 d p [] i) (ble a2.tt ls))) (f5 ck g) d i=O9 ls fAnd fOr (f4 g) d i (a6 d):=by
  intro g;induction g with | nil=>intro _ _;rfl | cons a2 p ih=>intro d i;dsimp only[f5,f4,O9];rw[v,u,m,<- w d,ih (a2::d) (lor i a2.s1)]
 unfold w5 z6;dsimp only
 cases beq ls 0
 . cases ws with
   | nil=>rfl
   | cons a l=>change AA (motive:=fun _=>ac) _ _ (beq a.tt ls)=_;have hF:=q a [] l [] 0;dsimp only[iF] at hF;rw[s (a::l) [] 0,r l [a] a.s1,hF,<- z0 a];rfl
 . exact t ws [] 0
lemma A7 (j e d pz:ℕ) (h:ℕ->ℕ->W I->ac) (ws:W I)
  (a b:I) (i f:ℕ) (k l:W I) (g:d7) (tt:ℕ) :
  C6 j e d pz h ws a b i f k l g tt =
  o6 j e d pz AC h ws a AC b AC i f k l g tt:=by
 unfold C6 o6;dsimp only
 cases beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) e) e <;>
 cases beq (lor (lor i f) (xor (land a.lo b.lo) (land a.hi b.hi))) j<;>simp[g3]
lemma A8 (i k e d pz:ℕ) (h:ℕ->ℕ->W I->ac) (ws:W I)
  (a b:I) (j f:ℕ) (l m:W I) (g:d7) (tt:ℕ) :
  C9 i k e d pz h ws a b j f l m g tt =
  o7 i k e d pz AC h ws a AC b AC j f l m g tt:=by
 unfold C9 o7;dsimp only
 cases beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) e) e <;>
 cases beq (lor (lor j f) (xor (lor a.lo b.lo) (lor a.hi b.hi))) k<;>simp[g3]
lemma D1 (l e d pz:ℕ) (h:ℕ->ℕ->W I->ac) (ws:W I)
  (a:I) (ka:ac) (b:I) (kb:ac) (j f:ℕ) (i k:W I) (g:d7) (tt:ℕ) :
  Y0 l e d pz h ws a ka b kb j f i k g tt =
  o6 l e d pz AC h ws a ka b kb j f i k g tt:=by
 unfold Y0
 cases ka<;>cases kb
 . exact A7 ..
 . simp[M2,o6,g3]
 . simp[M2,o6,g3]
 . rfl
lemma D3 (i m e d pz:ℕ) (h:ℕ->ℕ->W I->ac) (ws:W I)
  (a:I) (ka:ac) (b:I) (kb:ac) (k f:ℕ) (j l:W I) (g:d7) (tt:ℕ) :
  Y5 i m e d pz h ws a ka b kb k f j l g tt =
  o7 i m e d pz AC h ws a ka b kb k f j l g tt:=by
 unfold Y5
 cases ka<;>cases kb
 . exact A8 ..
 . simp[M3,o7,g3]
 . simp[M3,o7,g3]
 . rfl
lemma Dq (g h e d ls pz:ℕ) (f:ℕ->ℕ->W I->ac) (ws:W I) (l1:d7) :
  V9 g h e d ls pz f ws l1 =
  w5 ls (fun a _ b _=>C6 h e d pz f ws a b)
         (fun a _ b _=>C9 g h e d pz f ws a b) l1:=by
 unfold V9 w5;rfl
lemma U2 {m e d pz:ℕ} {w0:ac} {i:ℕ->ℕ->W I->ac} {ws:W I}
  {a:I} {ka:ac} {b:I} {kb:ac} {k f:ℕ} {j l:W I} {g:d7} {tt:ℕ} :
  o6 m e d pz w0 i ws a AC b AC k f j l g tt=AB ->
  o6 m e d pz w0 i ws a ka b kb k f j l g tt=AB:=by
 unfold o6;dsimp only
 cases beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) e) e
 . intro h;cases h
 . cases ka<;>cases kb<;>cases w0<;>simp[g3]<;>tauto
lemma U3 {j n e d pz:ℕ} {w0:ac} {i:ℕ->ℕ->W I->ac} {ws:W I}
  {a:I} {ka:ac} {b:I} {kb:ac} {l f:ℕ} {k m:W I} {g:d7} {tt:ℕ} :
  o7 j n e d pz w0 i ws a AC b AC l f k m g tt=AB ->
  o7 j n e d pz w0 i ws a ka b kb l f k m g tt=AB:=by
 unfold o7;dsimp only
 cases beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) e) e
 . intro h;cases h
 . cases ka<;>cases kb<;>cases w0<;>simp[g3]<;>tauto
abbrev e0 (guard:ℕ) (isOr:ac) (a b:I):I :=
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
abbrev z3 (cell m60 guard maxNext sz pz:ℕ) (next:ℕ->ℕ->W I->ac) (ws:W I) (isOr:ac) (a b:I) (pre mid post:W I):ac :=
 h9 (sub pz (if isOr then lor (land a.b b.nc) (land b.b a.nc) else lor (land a.a b.nc) (land b.a a.nc))) fun pz0 =>
  AA AC
   (h9 (if isOr then lor a.lo b.lo else land a.lo b.lo) fun zlo =>
    h9 (if isOr then lor a.hi b.hi else land a.hi b.hi) fun zhi =>
    h9 (xor zlo zhi) fun zs1 =>
    h9 (lor (lor (lor (b5 pre) (b5 mid)) (b5 post)) zs1) fun baseZ =>
     let tt:=if isOr then lor a.tt b.tt else land a.tt b.tt
     let mkC (k:I->W I->ac):ac :=
      AA AC (h9 (land zlo zs1) fun zs0=>h9 (xor zs1 zs0) fun za0=>AA (j0 (shiftRight guard 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>i5 mid (l7 (f4 post)) fun m=>i5 pre m fun r=>k nw r) (j1 (shiftRight guard 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>i5 mid (l7 (f4 post)) fun m=>i5 pre m fun r=>k nw r) isOr) (AA (n2 tt ws) (n3 cell tt ws) isOr)
     AA (AA (AA (h9 (sub (sub pz0 a.c) b.c) fun pzab=>AA AC (mkC fun nw r=>AA (next tt pzab (nw::a::b::r)) (AA AC (next tt pzab (nw::a::b::r)) (l5 m60 (nw::a::b::r))) (beq (succ (succ sz)) maxNext)) (beq (land pzab guard) guard)) AB (AA AC (h9 (sub pz0 b.c) fun pzb=>AA AC (mkC fun nw r=>next tt pzb (nw::b::r)) (beq (land pzb guard) guard)) (beq (lor baseZ b.s1) m60))) AB (AA AC (h9 (sub pz0 a.c) fun pza=>AA AC (mkC fun nw r=>next tt pza (nw::a::r)) (beq (land pza guard) guard)) (beq (lor baseZ a.s1) m60))) AB (AA AC (mkC fun nw r=>next tt pz0 (nw::r)) (beq baseZ m60)))
   (beq (land pz0 guard) guard)
lemma aR (m j d e sz ls pz:ℕ) (l:ℕ->ℕ->W I->ac) (ws:W I)
  (zk:succ sz=e) :
  E1 m j d (shiftRight d 5) (a6 ws) ls pz l ws (f5 (fun _=>AC) ws)=AB ->
   (i4 m j d AB e sz ls pz ws ws [] 0).any (fun s=>l s.ls s.pz s.ws)=AB:=by
 have zb:ble (sub sz 1) e=AB:=ble_eq.mpr (by change sz - 1<=e;omega);have za:ble sz e=AB:=ble_eq.mpr (by omega);have z2:ble (succ sz) e=AB:=ble_eq.mpr (by omega);have ze:beq sz e=AC:=by cases h:beq sz e with | false=>rfl | true=>have:=beq_eq.mp h;omega
 have zd:beq (succ sz) e=AB:=beq_eq.mpr zk;have zc:beq (succ (succ sz)) e=AC:=by cases h:beq (succ (succ sz)) e with | false=>rfl | true=>have:=beq_eq.mp h;omega
 have v:∀ (ck':I->ac) (q:ac) a b g i f,
   ws=g.reverse++a::(i.reverse++b::f) ->
   i3 ls a.tt b.tt (if q then lor a.tt b.tt else land a.tt b.tt)=AB ->
   (if q then o7 m j d (shiftRight d 5) pz (beq (a6 ws) j) l ws
    a (beq (land (sub pz a.c) d) d) b (beq (land (sub pz b.c) d) d)
    (lor (b5 g) (b5 i)) (b5 f) g i (f5 ck' f) (lor a.tt b.tt)
    else o6 j d (shiftRight d 5) pz (beq (a6 ws) j) l ws
    a (beq (land (sub pz a.c) d) d) b (beq (land (sub pz b.c) d) d)
    (lor (b5 g) (b5 i)) (b5 f) g i (f5 ck' f) (land a.tt b.tt))=AB ->
   (k4 m j d AB e sz ls pz ws a b a.s1 b.s1 (lor (b5 g) (b5 i)) (e5 g i f) f q).any (fun s=>l s.ls s.pz s.ws)=AB:=by
  intro ck' q a b g i f t o h
  cases q<;>(
   simp only[o6,o7,ae,↓reduceIte] at o h;obtain ⟨zl,h⟩:=f9 h;rw[e9,e9,e9,af,af,af] at h;unfold k4
   simp only[ae,↓reduceIte,o,zl,ai,zb,za,z2,ze,zd,zc,
    aj,ak,an,ao,ap,
    j7]
   rcases h with h1 | h2 | h3 | h4
   . obtain ⟨hb,h1⟩:=f9 h1
     first | unfold G9 at h1 | unfold H2 at h1
     obtain ⟨hf,h1⟩:=f9 h1;simp only[j7] at hb
     (first | unfold j0 at h1 | unfold j1 at h1)
     simp only[k6,m5] at h1;simp only[hf,ai,ae,↓reduceIte,aq,m2,m3,af];left;left;left;exact ag.mpr ⟨hb,h1⟩
   . obtain ⟨_,h2⟩:=f9 h2;obtain ⟨hb,h2⟩:=f9 h2;simp only[j7] at hb
     first | unfold B1 at h2 | unfold B2 at h2
     obtain ⟨zh,h2⟩:=f9 h2;obtain ⟨u,h2⟩:=f9 h2;simp only[j7] at u;obtain ⟨r,h2⟩:=f9 h2;obtain ⟨hf,h2⟩:=f9 h2
     (first | unfold j0 at h2 | unfold j1 at h2);simp only[k6,m5] at h2
     simp only[hf,ai,ae,↓reduceIte,aq,m2,m3,af]
     first
     | (have hd:=y5 j (e0 d AC a b) a g i (f5 ck' f);simp only[e0,ae,↓reduceIte,m5] at hd;rw[hd] at r)
     | (have hd:=y5 j (e0 d AB a b) a g i (f5 ck' f);simp only[e0,↓reduceIte,m5] at hd;rw[hd] at r)
     left;left;right;exact ag.mpr ⟨ag.mpr ⟨ag.mpr ⟨zh,hb⟩,u⟩,ag.mpr ⟨r,h2⟩⟩
   . obtain ⟨_,h3⟩:=f9 h3;obtain ⟨hb,h3⟩:=f9 h3;simp only[j7] at hb
     first | unfold B1 at h3 | unfold B2 at h3
     obtain ⟨zg,h3⟩:=f9 h3;obtain ⟨u,h3⟩:=f9 h3;simp only[j7] at u;obtain ⟨r,h3⟩:=f9 h3;obtain ⟨hf,h3⟩:=f9 h3
     (first | unfold j0 at h3 | unfold j1 at h3);simp only[k6,m5] at h3
     simp only[hf,ai,ae,↓reduceIte,aq,m2,m3,af]
     first
     | (have hd:=y5 j (e0 d AC a b) b g i (f5 ck' f);simp only[e0,ae,↓reduceIte,m5] at hd;rw[hd] at r)
     | (have hd:=y5 j (e0 d AB a b) b g i (f5 ck' f);simp only[e0,↓reduceIte,m5] at hd;rw[hd] at r)
     left;right;exact ag.mpr ⟨ag.mpr ⟨ag.mpr ⟨zg,hb⟩,u⟩,ag.mpr ⟨r,h3⟩⟩
   . obtain ⟨zf,h4⟩:=f9 h4;have z1:a6 ws=j:=beq_eq.mp zf
     first | unfold W5 at h4 | unfold W8 at h4
     obtain ⟨z0,h4⟩:=f9 h4;obtain ⟨y,h4⟩:=f9 h4;obtain ⟨hf,h4⟩:=f9 h4
     conv at y=>arg 1;arg 1;rw[<- z1]
     (first | unfold j0 at h4 | unfold j1 at h4);simp only[k6,m5] at h4
     simp only[hf,ai,ae,↓reduceIte,aq,m2,m3,af]
     first
     | (have hc:=(L3 (e0 d AC a b) a b g i f).symm;simp only[e0,ae,↓reduceIte] at hc;rw[<- t] at hc;rw[hc] at y)
     | (have hc:=(L3 (e0 d AB a b) a b g i f).symm;simp only[e0,↓reduceIte] at hc;rw[<- t] at hc;rw[hc] at y)
     right;exact ag.mpr ⟨z0,ag.mpr ⟨y,h4⟩⟩)
 let ck (w:I):=beq (land (sub pz w.c) d) d
 have x:∀ (ck':I->ac) (fA fO:I->ac->I->ac->ℕ->ℕ->W I->W I->d7->ℕ->ac),
   (∀ a b p k g i f tt,fA a (ck' a) b (ck' b) p k g i f tt=AB->o6 j d (shiftRight d 5) pz (beq (a6 ws) j) l ws a (ck a) b (ck b) p k g i f tt=AB) ->
   (∀ a b p k g i f tt,fO a (ck' a) b (ck' b) p k g i f tt=AB->o7 m j d (shiftRight d 5) pz (beq (a6 ws) j) l ws a (ck a) b (ck b) p k g i f tt=AB) ->
   w5 ls fA fO (f5 ck' ws)=AB ->
    (i4 m j d AB e sz ls pz ws ws [] 0).any (fun s=>l s.ls s.pz s.ws)=AB:=by
  intro ck' fA fO zn zm z
  rw[M1 ck' ls fA fO
   (fun a b p k _ _ g i f tt=>fA a (ck' a) b (ck' b) p k g i (f5 ck' (l7 f)) tt)
   (fun a b p k _ _ g i f tt=>fO a (ck' a) b (ck' b) p k g i (f5 ck' (l7 f)) tt)
   (fun _ _ _ _ _ _ _=>by simp only[j2])
   (fun _ _ _ _ _ _ _=>by simp only[j2]) ws] at z
  exact M7 m j d e sz ls pz l ws _ _
   (fun a b g i f t o h=>v ck' AC a b g i f t o (by simpa only[j2,ae,↓reduceIte] using zn a b _ _ g i _ _ h))
   (fun a b g i f t o h=>v ck' AB a b g i f t o (by simpa only[j2,↓reduceIte] using zm a b _ _ g i _ _ h)) z
 unfold E1
 cases n:beq (a6 ws) j
 . rw[u8];dsimp only;rw[Eh]
   cases ws.filter (fun w=>!m6 (xor j (0|||(0&&&f6 ws)|||e4 ws)) w) with
   | nil =>
    rw[N7];exact x ck _ _ (fun _ _ _ _ _ _ _ _=>by rw[n,D1];exact id) (fun _ _ _ _ _ _ _ _=>by rw[n,D3];exact id)
   | cons u1 zj =>
    cases zj with
    | nil =>
     exact x (fun _=>AC) _ _
      (fun a b _ _ _ _ _ _ h=>by rw[n];cases ha:beq a.tt u1.tt<;>cases hb:beq b.tt u1.tt<;>simp only[ha,hb] at h<;>first | (rw[D1] at h;exact h) | (rw[A7] at h;exact U2 h))
      (fun a b _ _ _ _ _ _ h=>by rw[n];cases ha:beq a.tt u1.tt<;>cases hb:beq b.tt u1.tt<;>simp only[ha,hb] at h<;>first | (rw[D3] at h;exact h) | (rw[A8] at h;exact U3 h))
    | cons u2 zi =>
     cases zi with
     | nil =>
      exact x (fun _=>AC) _ _
       (fun a b _ _ _ _ _ _ h=>by rw[n];cases ha:beq a.tt u1.tt<;>cases hb:beq b.tt u2.tt<;>simp only[ha,hb] at h<;>first | (rw[D1] at h;exact h) | (rw[A7] at h;exact U2 h))
       (fun a b _ _ _ _ _ _ h=>by rw[n];cases ha:beq a.tt u1.tt<;>cases hb:beq b.tt u2.tt<;>simp only[ha,hb] at h<;>first | (rw[D3] at h;exact h) | (rw[A8] at h;exact U3 h))
     | cons u3 tl3 =>
      rw[Dq];exact x (fun _=>AC) _ _ (fun _ _ _ _ _ _ _ _ h=>by rw[n];rw[A7] at h;exact U2 h) (fun _ _ _ _ _ _ _ _ h=>by rw[n];rw[A8] at h;exact U3 h)
 . rw[N7];exact x ck _ _ (fun _ _ _ _ _ _ _ _=>by rw[n];exact id) (fun _ _ _ _ _ _ _ _=>by rw[n];exact id)
lemma aQ (l j e d ls pz:ℕ) (k:ℕ->ℕ->W I->ac) (ws:W I) :
  H7 l j e (shiftRight e 5) (a6 ws) ls pz k ws (f5 (fun _=>AC) ws)=AB ->
   (i4 l j e AB d d ls pz ws ws [] 0).any (fun s=>k s.ls s.pz s.ws)=AB:=by
 have u:ble (sub d 1) d=AB:=ble_eq.mpr (by change d - 1<=d;omega);have t:ble d d=AB:=ble_eq.mpr (le_refl _);have r:ble (succ d) d=AC:=by cases h:ble (succ d) d with | false=>rfl | true=>have:=ble_eq.mp h;omega
 have w:beq d d=AB:=beq_eq.mpr rfl;have v:beq (succ d) d=AC:=by cases h:beq (succ d) d with | false=>rfl | true=>have:=beq_eq.mp h;omega
 unfold H7
 cases beq (a6 ws) j
 . intro x
   rw[M1 (fun _=>AC) ls _ _
    (fun a b y p _ _ g i f tt=>F8 j e (shiftRight e 5) pz k ws a b y p g i (f5 (fun _=>AC) (l7 f)) tt)
    (fun a b y p _ _ g i f tt=>G0 l j e (shiftRight e 5) pz k ws a b y p g i (f5 (fun _=>AC) (l7 f)) tt)
    (fun _ _ _ _ _ _ _=>by simp only[j2])
    (fun _ _ _ _ _ _ _=>by simp only[j2]) ws] at x
   refine M7 l j e d d ls pz k ws _ _ ?_ ?_ x
   all_goals (
    intro a b g i f _ q h;dsimp only[F8,G0] at h;simp only[j2] at h;obtain ⟨hb,h⟩:=f9 h;obtain ⟨z,h⟩:=f9 h;obtain ⟨m,h⟩:=f9 h;obtain ⟨n,h⟩:=f9 h;obtain ⟨hf,h⟩:=f9 h;simp only[j7] at hb m;rw[e9] at m
    (first | unfold j0 at h | unfold j1 at h);simp only[k6,m5] at h
    unfold k4
    simp only[ae,↓reduceIte,q,z,hf,ai,u,t,r,w,v,
     aj,ak,al,an,ao,ap,
     j7,aq,bc,m2,m3,af,bq]
    first
    | (have hd:=K8 j (e0 e AC a b) g i (f5 (fun _=>AC) f);simp only[e0,ae,↓reduceIte,m5] at hd;rw[hd] at n)
    | (have hd:=K8 j (e0 e AB a b) g i (f5 (fun _=>AC) f);simp only[e0,↓reduceIte,m5] at hd;rw[hd] at n)
    left;left;exact ag.mpr ⟨ag.mpr ⟨hb,m⟩,ag.mpr ⟨n,h⟩⟩)
 . rw[O2];unfold X5;refine M7 l j e d d ls pz k ws _ _ ?_ ?_
   all_goals (
    intro a b g i f _ q h;dsimp only at h;obtain ⟨z,h⟩:=f9 h;rw[e9,af] at h;unfold k4
    simp only[ae,↓reduceIte,q,z,ai,u,t,r,w,v,
     aj,ak,al,an,ao,ap,
     j7]
    rcases h with h1 | z2
    . obtain ⟨hb,h1⟩:=f9 h1;simp only[j7] at hb;obtain ⟨m,h1⟩:=f9 h1;simp only[j7] at m;obtain ⟨n,h1⟩:=f9 h1;obtain ⟨hf,h1⟩:=f9 h1
      (first | unfold j0 at h1 | unfold j1 at h1);simp only[k6,j2] at h1
      simp only[hf,ai,ae,↓reduceIte,aq,bc,m2,m3,af,bq]
      first
      | (have hd:=L6 j (e0 e AC a b) g i (f4 f);simp only[e0,ae,↓reduceIte,j2] at hd;rw[hd] at n)
      | (have hd:=L6 j (e0 e AB a b) g i (f4 f);simp only[e0,↓reduceIte,j2] at hd;rw[hd] at n)
      rw[e9] at m;left;left;exact ag.mpr ⟨ag.mpr ⟨hb,m⟩,ag.mpr ⟨n,h1⟩⟩
    . rw[e9,af] at z2;rcases z2 with h2 | h3
      . obtain ⟨o,h2⟩:=f9 h2;obtain ⟨z1,h2⟩:=f9 h2;obtain ⟨hf,h2⟩:=f9 h2
        (first | unfold j0 at h2 | unfold j1 at h2);simp only[k6,j2] at h2
        simp only[hf,ai,ae,↓reduceIte,aq,bc,m2,m3,af,bq]
        first
        | (have hc:=(y6 (e0 e AC a b) a g i f).symm;simp only[e0,ae,↓reduceIte] at hc;rw[hc] at o)
        | (have hc:=(y6 (e0 e AB a b) a g i f).symm;simp only[e0,↓reduceIte] at hc;rw[hc] at o)
        left;right;exact ag.mpr ⟨z1,ag.mpr ⟨o,h2⟩⟩
      . obtain ⟨o,h3⟩:=f9 h3;obtain ⟨z0,h3⟩:=f9 h3;obtain ⟨hf,h3⟩:=f9 h3
        (first | unfold j0 at h3 | unfold j1 at h3);simp only[k6,j2] at h3
        simp only[hf,ai,ae,↓reduceIte,aq,bc,m2,m3,af,bq]
        first
        | (have hc:=(y6 (e0 e AC a b) b g i f).symm;simp only[e0,ae,↓reduceIte] at hc;rw[hc] at o)
        | (have hc:=(y6 (e0 e AB a b) b g i f).symm;simp only[e0,↓reduceIte] at hc;rw[hc] at o)
        right;exact ag.mpr ⟨z0,ag.mpr ⟨o,h3⟩⟩)
lemma aS (m n f d sz ls pz:ℕ) (k:ℕ->ℕ->W I->ac) (ws:W I)
  (hsz:succ sz < d) :
  H8 m n f (shiftRight f 5) ls pz (beq (succ (succ sz)) d) k ws (f4 ws)=AB ->
   (i4 m n f AB d sz ls pz ws ws [] 0).any (fun s=>k s.ls s.pz s.ws)=AB:=by
 have u:ble (sub sz 1) d=AB:=ble_eq.mpr (by change sz - 1<=d;omega);have t:ble sz d=AB:=ble_eq.mpr (by omega);have r:ble (succ sz) d=AB:=ble_eq.mpr (by omega);have w:beq sz d=AC:=by cases h:beq sz d with | false=>rfl | true=>have:=beq_eq.mp h;omega
 have v:beq (succ sz) d=AC:=by cases h:beq (succ sz) d with | false=>rfl | true=>have:=beq_eq.mp h;omega
 have o:∀ (l:ac) a b i j e,
   ws=i.reverse++a::(j.reverse++b::e) ->
   i3 ls a.tt b.tt (if l then lor a.tt b.tt else land a.tt b.tt)=AB ->
   z3 m n f d sz pz k ws l a b i j e=AB ->
   (k4 m n f AB d sz ls pz ws a b a.s1 b.s1 (lor (b5 i) (b5 j)) (e5 i j e) e l).any (fun s=>k s.ls s.pz s.ws)=AB:=by
  intro l a b i j e _ g h
  cases l<;>(
   simp only[z3,ae,↓reduceIte] at g h;rw[f3] at h;obtain ⟨z,h⟩:=f9 h;rw[f3,f3,f3,f3,e9,e9,e9,af,af,af] at h;unfold k4
   simp only[ae,↓reduceIte,g,z,ai,u,t,r,w,v,
    aj,ak,an,ao,ap,
    j7]
   rcases h with h1 | h2 | h3 | h4
   . obtain ⟨hb,h1⟩:=f9 h1;obtain ⟨hf,h1⟩:=f9 h1;simp only[j7] at hb;rw[f3,f3] at h1;(first | unfold j0 at h1 | unfold j1 at h1);simp only[k6,j2] at h1;simp only[hf,ai,ae,↓reduceIte,aq,m2,m3,af];left;left;left;exact ag.mpr ⟨hb,h1⟩
   . obtain ⟨hb,h2⟩:=f9 h2;simp only[j7] at hb;rw[f3] at h2;obtain ⟨y,h2⟩:=f9 h2;obtain ⟨hf,h2⟩:=f9 h2;rw[f3,f3] at h2;(first | unfold j0 at h2 | unfold j1 at h2);simp only[k6,j2] at h2;simp only[hf,ai,ae,↓reduceIte,aq,m2,m3,af];left;left;right;exact ag.mpr ⟨ag.mpr ⟨y,hb⟩,h2⟩
   . obtain ⟨hb,h3⟩:=f9 h3;simp only[j7] at hb;rw[f3] at h3;obtain ⟨x,h3⟩:=f9 h3;obtain ⟨hf,h3⟩:=f9 h3;rw[f3,f3] at h3;(first | unfold j0 at h3 | unfold j1 at h3);simp only[k6,j2] at h3;simp only[hf,ai,ae,↓reduceIte,aq,m2,m3,af];left;right;exact ag.mpr ⟨ag.mpr ⟨x,hb⟩,h3⟩
   . rw[f3] at h4;obtain ⟨q,h4⟩:=f9 h4;obtain ⟨hf,h4⟩:=f9 h4;rw[f3,f3] at h4;(first | unfold j0 at h4 | unfold j1 at h4);simp only[k6,j2] at h4;simp only[hf,ai,ae,↓reduceIte,aq,m2,m3,af];right;rw[ah];refine ⟨q,?_⟩
     cases hc:beq (succ (succ sz)) d
     . simp only[hc,ae,↓reduceIte] at h4 ⊢;exact h4
     . simp only[hc,↓reduceIte] at h4 ⊢;obtain ⟨z0,h4⟩:=f9 h4;exact ag.mpr ⟨z0,h4⟩)
 unfold H8
 exact M7 m n f d sz ls pz k ws _ _
  (fun a b i j e p g h=>o AC a b i j e p g (by simpa only[z3,f3,ae,↓reduceIte] using h))
  (fun a b i j e p g h=>o AB a b i j e p g (by simpa only[z3,f3,↓reduceIte] using h))
lemma aE (f i m g e k2:ℕ) (p:ac×i2) :
  k8 f i m g e (succ (succ (succ k2))) p.1 p.2.ls p.2.pz p.2.ws=AB ->
   (v0 i p.2.ws||(t1 f g e (succ (succ k2)) p).any
    (fun q=>k8 f i m g e (succ (succ k2)) q.1 q.2.ls q.2.pz q.2.ws))=AB:=by
 cases s:p.1
 . unfold k8 t1;simp only[s,ae,↓reduceIte,aj,an,M0];unfold N8;simp only[e9,O1,m4,af];intro h;rcases h with hg | d
   . exact inl hg
   . right;obtain ⟨r,d⟩:=f9 d;obtain ⟨o,d⟩:=f9 d;simp only[o,↓reduceIte,AP,bs]
     cases n:beq (g8 p.2.ws) (succ (succ (succ (succ k2))))
     . rw[n] at d
       have w:g8 p.2.ws<=succ (succ (succ k2)):=by
        have h1:=ble_eq.mp r
        have hne:g8 p.2.ws≠succ (succ (succ (succ k2))):=fun he=>by
         rw[beq_eq.mpr he] at n;cases n
        omega
       rw[Ea f g e (succ (succ (succ k2))) (g8 p.2.ws) p.2.ls p.2.pz _ p.2.ws w] at d;exact d
     . rw[n] at d;rw[beq_eq.mp n];rw[M4 f g e (succ (succ (succ k2))) p.2.ls p.2.pz _ p.2.ws] at d;exact d
 . unfold k8 t1;simp only[s,↓reduceIte,ai,ao,M0];unfold O3;simp only[e9,O1,O2,Eg,m4,af];intro h;rcases h with hg | d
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
           . left;exact aS f g e (succ (succ (succ k2))) (g8 p.2.ws) p.2.ls p.2.pz _ p.2.ws v hb
           . right;exact W3 f g e (c8 AC p.2.ws) (succ (succ (succ k2))) (g8 p.2.ws) p.2.ls p.2.pz AB _ p.2.ws (by omega) (ble_eq.mpr (by omega)).symm p.2.ws [] hu
         . rw[k] at d;rw[af] at d;have t:succ (g8 p.2.ws)=succ (succ (succ k2)):=beq_eq.mp k;rcases d with hb | hu
           . left;exact aR f g e (succ (succ (succ k2))) (g8 p.2.ws) p.2.ls p.2.pz _ p.2.ws t (by simpa[m4] using hb)
           . right;exact W3 f g e (c8 AC p.2.ws) (succ (succ (succ k2))) (g8 p.2.ws) p.2.ls p.2.pz AB _ p.2.ws (by omega) (ble_eq.mpr (by omega)).symm p.2.ws [] hu
       . rw[l] at d;rw[af] at d;have u:g8 p.2.ws=succ (succ (succ k2)):=beq_eq.mp l;rcases d with hb | hu
         . left;rw[u];exact aQ f g e (succ (succ (succ k2))) p.2.ls p.2.pz _ p.2.ws (by simpa[m4] using hb)
         . right
           have y:AC=ble (succ (g8 p.2.ws)) (succ (succ (succ k2))):=by
            cases x:ble (succ (g8 p.2.ws)) (succ (succ (succ k2))) with
            | false=>rfl
            | true=>have:=ble_eq.mp x;omega
           exact W3 f g e (c8 AC p.2.ws) (succ (succ (succ k2))) (g8 p.2.ws) p.2.ls p.2.pz AC _ p.2.ws (by omega) y p.2.ws [] hu
     . rw[j] at d;obtain ⟨o,d⟩:=f9 d;simp only[o,↓reduceIte,AP,bs];rw[beq_eq.mp j];rw[M4 f g e (succ (succ (succ k2))) p.2.ls p.2.pz _ p.2.ws] at d;exact d
lemma Xm (f d g i e k2:ℕ) (ps:W (ac×i2))
  (k:ps.all (fun p=>!v0 d p.2.ws)=AB)
  (j:(ps.flatMap (t1 f i e (succ (succ k2)))).all
   (fun q=>!k8 f d g i e (succ (succ k2)) q.1 q.2.ls q.2.pz q.2.ws)=AB) :
  ps.all (fun p=>!k8 f d g i e (succ (succ (succ k2))) p.1 p.2.ls p.2.pz p.2.ws)=AB:=by
 rw[bt] at k j ⊢;intro p hp;have hg:v0 d p.2.ws=AC:=by simpa using k p hp
 rw[cj]
 cases h:k8 f d g i e (succ (succ (succ k2))) p.1 p.2.ls p.2.pz p.2.ws
 . rfl
 . exfalso;have l:=aE f d g i e k2 p h;rw[hg,ao,bz] at l;obtain ⟨q,hq,m⟩:=l;have hm:q ∈ ps.flatMap (t1 f i e (succ (succ k2))):=List.mem_flatMap.mpr ⟨p,hp,hq⟩;have:=j q hm;simp[m] at this
lemma U5 (g d f h e k2:ℕ) (rs:W i2)
  (j:rs.all (fun s=>!v0 d s.ws)=AB)
  (i:(rs.flatMap (fun s=>t1 g h e (succ (succ k2)) (AB,s))).all
   (fun q=>!k8 g d f h e (succ (succ k2)) q.1 q.2.ls q.2.pz q.2.ws)=AB) :
  rs.all (fun s=>!k8 g d f h e (succ (succ (succ k2))) AB s.ls s.pz s.ws)=AB:=by
 have h1:=Xm g d f h e k2 (rs.map (fun s=>(AB,s)))
  (by simpa[List.all_map,Function.comp] using j)
  (by simpa[List.flatMap_map,Function.comp] using i)
 simpa[List.all_map,Function.comp] using h1
def f8 (ws:W I):ℕ:=AE (motive:=fun _=>ℕ) 0 (fun x _ ih=>add x.c ih) ws
def x4 (f d e k:ℕ) (l:W I):ac:=!l.isEmpty&&ble l.length (k+1)&&beq (land (sub e (f8 l)) d) d&&beq (c8 (!beq l.length (k+1)) l) f&&(if beq l.length k then l5 f l else AB)
end FastEval
section Soundness
def H4 (x L:ℕ) (P:ℕ->Prop):Prop:=x < 64^L/\∀ l < L,c5 x l<=1/\(c5 x l=1->P l)
structure d9 (M:ℕ) (pairs:W (ℕ×ℕ)) (lanes:W (ℕ×ℕ)) (w:I):Prop where
 sub:w.tt&&&M=w.tt
 hlo:w.lo=q8 pairs w.tt
 hhi:w.hi=q7 pairs w.tt
 hs1:w.s1=w.lo^^^w.hi
 hs0:w.s0=w.lo&&&w.s1
 ha0:w.a0=w.s1^^^w.s0
 ha:H4 w.a lanes.length (fun l=>w.tt&&&(lanes.getD l (0,0)).1=0)
 hb:H4 w.b lanes.length (fun l=>w.tt&&&(lanes.getD l (0,0)).1=(lanes.getD l (0,0)).1)
 hc:w.c=w.a|||w.b
 hnc:w.nc=n6 lanes.length^^^w.c
lemma n1 {M:ℕ} {e:W (ℕ×ℕ)} {d:W (ℕ×ℕ)} {w:I}
  (hw:d9 M e d w) :
  H4 w.c d.length (fun l=>g1 (d.getD l (0,0)).1 w.tt=AB):=by
 refine ⟨hw.hc ▸ r5 hw.ha.1 hw.hb.1,fun l hl=>?_⟩;rw[hw.hc,p0];have ⟨i,h⟩:=hw.ha.2 l hl;have ⟨g,f⟩:=hw.hb.2 l hl;obtain ⟨h1,h2⟩:=X6 i g;refine ⟨h1,fun he=>(u6 _ _).mpr ?_⟩;rcases h2 he with ha | hb
 . exact inl (h ha)
 . exact inr (f hb)
lemma n0 {M:ℕ} {d:W (ℕ×ℕ)} {e:W (ℕ×ℕ)} {w:I}
  (hw:d9 M d e w) (r:ℕ) :
  w.s0.testBit r=if h:r < d.length then (w.tt.testBit d[r].1&&!w.tt.testBit d[r].2) else AC:=by
 rw[hw.hs0,hw.hs1,hw.hlo,hw.hhi,ar,ay,r7,r6];split_ifs with hr
 . cases w.tt.testBit d[r].1<;>cases w.tt.testBit d[r].2<;>rfl
 . rfl
lemma m7 {M:ℕ} {d:W (ℕ×ℕ)} {e:W (ℕ×ℕ)} {w:I}
  (hw:d9 M d e w) (r:ℕ) :
  w.s1.testBit r=if h:r < d.length then (w.tt.testBit d[r].1 != w.tt.testBit d[r].2) else AC:=by
 rw[hw.hs1,hw.hlo,hw.hhi,ay,r7,r6];split_ifs with hr
 . cases w.tt.testBit d[r].1<;>cases w.tt.testBit d[r].2<;>rfl
 . rfl
lemma v9 {M:ℕ} {d:W (ℕ×ℕ)} {e:W (ℕ×ℕ)} {w:I}
  (hw:d9 M d e w) (r:ℕ) :
  w.a0.testBit r=if h:r < d.length then (!w.tt.testBit d[r].1&&w.tt.testBit d[r].2) else AC:=by
 rw[hw.ha0,hw.hs0,hw.hs1,hw.hlo,hw.hhi,ay,ar,ay,r7,r6];split_ifs with hr
 . cases w.tt.testBit d[r].1<;>cases w.tt.testBit d[r].2<;>rfl
 . rfl
lemma Zk {M:ℕ} {d:W (ℕ×ℕ)} {e:W (ℕ×ℕ)} {w:I}
  (hw:d9 M d e w):w.s0|||w.a0=w.s1:=by
 rw[hw.ha0,hw.hs0];apply aw;intro r;simp only[au,ay,ar]
 cases w.lo.testBit r<;>cases w.s1.testBit r<;>rfl
lemma bK {M:ℕ} {e:W (ℕ×ℕ)} {d:W (ℕ×ℕ)} {a b:I}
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
  d9 M e d ⟨tt,lo,hi,s0,s1,a0,xa,xb,xc,n6 d.length^^^xc⟩:=by
 refine ⟨?_,?_,?_,rfl,rfl,rfl,?_,?_,rfl,rfl⟩
 . rw[q9,ha.sub,hb.sub]
 . rw[ha.hlo,hb.hlo,bG]
 . rw[ha.hhi,hb.hhi,bA]
 . refine ⟨r5 ha.ha.1 hb.ha.1,fun l hl=>?_⟩;rw[p0];have ⟨u1,uP⟩:=ha.ha.2 l hl;have ⟨v1,vP⟩:=hb.ha.2 l hl;obtain ⟨h1,h2⟩:=X6 u1 v1;refine ⟨h1,fun he=>?_⟩;dsimp only;rw[q9];rcases h2 he with h | h
   . rw[uP h,Nat.zero_and]
   . rw[vP h,Nat.and_zero]
 . refine ⟨u4 ha.hb.1,fun l hl=>?_⟩;rw[u7];have ⟨u1,uP⟩:=ha.hb.2 l hl;have ⟨v1,vP⟩:=hb.hb.2 l hl;obtain ⟨h1,h2⟩:=O0 u1 v1;refine ⟨h1,fun he=>?_⟩;dsimp only;rw[q9,uP (h2 he).1,vP (h2 he).2,cm]
lemma cN {M:ℕ} {e:W (ℕ×ℕ)} {d:W (ℕ×ℕ)} {a b:I}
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
  d9 M e d ⟨tt,lo,hi,s0,s1,a0,xa,xb,xc,n6 d.length^^^xc⟩:=by
 refine ⟨?_,?_,?_,rfl,rfl,rfl,?_,?_,rfl,rfl⟩
 . rw[r8,ha.sub,hb.sub]
 . rw[ha.hlo,hb.hlo,cL]
 . rw[ha.hhi,hb.hhi,bN]
 . refine ⟨u4 ha.ha.1,fun l hl=>?_⟩;rw[u7];have ⟨u1,uP⟩:=ha.ha.2 l hl;have ⟨v1,vP⟩:=hb.ha.2 l hl;obtain ⟨h1,h2⟩:=O0 u1 v1;refine ⟨h1,fun he=>?_⟩;dsimp only;rw[r8,uP (h2 he).1,vP (h2 he).2];rfl
 . refine ⟨r5 ha.hb.1 hb.hb.1,fun l hl=>?_⟩;rw[p0];have ⟨u1,uP⟩:=ha.hb.2 l hl;have ⟨v1,vP⟩:=hb.hb.2 l hl;obtain ⟨h1,h2⟩:=X6 u1 v1;refine ⟨h1,fun he=>?_⟩;dsimp only;rw[r8];rcases h2 he with h | h
   . rw[uP h,bl,y7 (by rw[bn,cm])]
   . rw[vP h,y7 (by rw[bn,cm])]
lemma bM {M:ℕ} {d:W (ℕ×ℕ)} {e:W (ℕ×ℕ)} {a:I}
  (j:∀ pq ∈ d,M.testBit pq.1=AB/\M.testBit pq.2=AB)
  (f:∀ p ∈ e,p.1&&&M=p.1)
  (ha:d9 M d e a) :
  let k:=2^d.length - 1
  let lo:=k^^^a.lo
  let hi:=k^^^a.hi
  d9 M d e ⟨M^^^a.tt,lo,hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 . apply aw;intro r;have i:=congrArg (fun n=>n.testBit r) ha.sub;simp only[ar,ay] at i ⊢;revert i;cases M.testBit r<;>cases a.tt.testBit r<;>simp
 . rw[ha.hlo,bH (fun pq h=>(j pq h).1)]
 . rw[ha.hhi,bB (fun pq h=>(j pq h).2)]
 . rw[ha.hs1];apply aw;intro r;simp only[ay]
   cases (2^d.length - 1).testBit r<;>cases a.lo.testBit r<;>cases a.hi.testBit r<;>rfl
 . rw[ha.ha0,ha.hs0,ha.hs1,ha.hlo,ha.hhi];apply aw;intro r;simp only[ar,ay,ax,r7,r6]
   by_cases hr:r < d.length
   . simp only[hr,↓reduceDIte,decide_true]
     cases a.tt.testBit d[r].1<;>cases a.tt.testBit d[r].2<;>rfl
   . simp[hr]
 . rw[ha.ha0];apply aw;intro r;simp only[ay]
   cases a.s1.testBit r<;>cases a.s0.testBit r<;>rfl
 . refine ⟨ha.hb.1,fun l hl=>?_⟩;obtain ⟨h1,hP⟩:=ha.hb.2 l hl;refine ⟨h1,fun he=>?_⟩
   have g:e.getD l (0,0) ∈ e:=by
    rw[cw,cx hl];exact cc hl
   dsimp only;rw[G3 (f _ g),hP he,Nat.xor_self]
 . refine ⟨ha.ha.1,fun l hl=>?_⟩;obtain ⟨h1,hP⟩:=ha.ha.2 l hl;refine ⟨h1,fun he=>?_⟩
   have g:e.getD l (0,0) ∈ e:=by
    rw[cw,cx hl];exact cc hl
   dsimp only;rw[G3 (f _ g),hP he,Nat.xor_zero]
 . rw[ha.hc,bl]
 . exact ha.hnc
lemma Zv {M:ℕ} {o:W (ℕ×ℕ)} {e:W (ℕ×ℕ)} {a b:I} {pz:ℕ}
  (z0:∀ p ∈ e,p.1≠0)
  (ha:d9 M o e a) (hb:d9 M o e b)
  (m:pz < 64^e.length)
  (g:∀ l < e.length,32<=c5 pz l)
  (v:∀ l < e.length,c5 pz l<=62)
  (r:ac) :
  (if r then sub pz (lor (land a.b b.nc) (land b.b a.nc))
   else sub pz (lor (land a.a b.nc) (land b.a a.nc))) =
  (pz+(a.c&&&b.c)) - ((if r then a.a&&&b.a else a.a|||b.a)|||(if r then a.b|||b.b else a.b&&&b.b)):=by
 have n:∀ (w:I),d9 M o e w->∀ l < e.length,¬(c5 w.a l=1/\c5 w.b l=1):=by
  intro w hw l hl ⟨h1,h2⟩
  have z1:e.getD l (0,0) ∈ e:=by
   rw[cw,cx hl];exact cc hl
  have h0:=(hw.ha.2 l hl).2 h1;have hM:=(hw.hb.2 l hl).2 h2;exact z0 _ z1 (hM.symm.trans h0)
 have hnc_lt_a:a.nc < 64^e.length:=ha.hnc ▸ Ef (V5 _) (n1 ha).1;have hnc_lt_b:b.nc < 64^e.length:=hb.hnc ▸ Ef (V5 _) (n1 hb).1;have x:a.c < 64^e.length:=(n1 ha).1;have hbc_lt:b.c < 64^e.length:=(n1 hb).1
 have j:=U4 e.length pz (a.c&&&b.c) m (u4 x) (fun l hl=>by
  rw[u7];have:=v l hl;have:=((n1 ha).2 l hl).1;have:=((n1 hb).2 l hl).1;have:=(O0 (by omega:c5 a.c l<=1) (by omega:c5 b.c l<=1)).1;omega)
 cases r<;>simp only[↓reduceIte,ae,i1,i6]
 . set d:=(a.a&&&b.nc)|||(b.a&&&a.nc)
   set zc:=(a.a|||b.a)|||(a.b&&&b.b)
   have q:d < 64^e.length:=r5 (u4 ha.ha.1) (u4 hb.ha.1);have k:zc < 64^e.length:=r5 (r5 ha.ha.1 hb.ha.1) (u4 ha.hb.1)
   have f:∀ l < e.length,c5 d l<=1/\c5 d l+c5 (a.c&&&b.c) l=c5 zc l:=by
    intro l hl;have h1:=(ha.ha.2 l hl).1;have h2:=(ha.hb.2 l hl).1;have h3:=(hb.ha.2 l hl).1;have h4:=(hb.hb.2 l hl).1;have h5:=n a ha l hl;have h6:=n b hb l hl;have u:=Zm h1 h2 h3 h4 h5 h6
    have t:c5 a.nc l=1^^^(c5 a.a l|||c5 a.b l):=by
     rw[ha.hnc,ha.hc,G8,F5 _ _ hl,p0]
    have s:c5 b.nc l=1^^^(c5 b.a l|||c5 b.b l):=by
     rw[hb.hnc,hb.hc,G8,F5 _ _ hl,p0]
    have z:c5 a.c l=c5 a.a l|||c5 a.b l:=by rw[ha.hc,p0]
    have y:c5 b.c l=c5 b.a l|||c5 b.b l:=by rw[hb.hc,p0]
    simpa[d,zc,p0,u7,t,s,z,y] using u
   have i:=m0 e.length pz d m q (fun l hl=>by
    have:=g l hl;have:=(f l hl).1;omega)
   have h:=m0 e.length (pz+(a.c&&&b.c)) zc j.1 k (fun l hl=>by
    rw[j.2 l hl];have:=g l hl;have:=(f l hl).1;have:=(f l hl).2;omega)
   exact Ds e.length _ _ i.1 h.1 (fun l hl=>by
    change c5 (pz - d) l=c5 (pz+(a.c&&&b.c) - zc) l;rw[i.2 l hl,h.2 l hl,j.2 l hl];have:=g l hl;have:=(f l hl).1;have:=(f l hl).2;omega)
 . set d:=(a.b&&&b.nc)|||(b.b&&&a.nc)
   set zc:=(a.a&&&b.a)|||(a.b|||b.b)
   have q:d < 64^e.length:=r5 (u4 ha.hb.1) (u4 hb.hb.1);have k:zc < 64^e.length:=r5 (u4 ha.ha.1) (r5 ha.hb.1 hb.hb.1)
   have f:∀ l < e.length,c5 d l<=1/\c5 d l+c5 (a.c&&&b.c) l=c5 zc l:=by
    intro l hl;have h1:=(ha.ha.2 l hl).1;have h2:=(ha.hb.2 l hl).1;have h3:=(hb.ha.2 l hl).1;have h4:=(hb.hb.2 l hl).1;have h5:=n a ha l hl;have h6:=n b hb l hl;have u:=Zt h1 h2 h3 h4 h5 h6
    have t:c5 a.nc l=1^^^(c5 a.a l|||c5 a.b l):=by
     rw[ha.hnc,ha.hc,G8,F5 _ _ hl,p0]
    have s:c5 b.nc l=1^^^(c5 b.a l|||c5 b.b l):=by
     rw[hb.hnc,hb.hc,G8,F5 _ _ hl,p0]
    have z:c5 a.c l=c5 a.a l|||c5 a.b l:=by rw[ha.hc,p0]
    have y:c5 b.c l=c5 b.a l|||c5 b.b l:=by rw[hb.hc,p0]
    simpa[d,zc,p0,u7,t,s,z,y] using u
   have i:=m0 e.length pz d m q (fun l hl=>by
    have:=g l hl;have:=(f l hl).1;omega)
   have h:=m0 e.length (pz+(a.c&&&b.c)) zc j.1 k (fun l hl=>by
    rw[j.2 l hl];have:=g l hl;have:=(f l hl).1;have:=(f l hl).2;omega)
   exact Ds e.length _ _ i.1 h.1 (fun l hl=>by
    change c5 (pz - d) l=c5 (pz+(a.c&&&b.c) - zc) l;rw[i.2 l hl,h.2 l hl,j.2 l hl];have:=g l hl;have:=(f l hl).1;have:=(f l hl).2;omega)
lemma Xp {M:ℕ} {e:W (ℕ×ℕ)} {d:W (ℕ×ℕ)} {a b:I}
  (ha:d9 M e d a) (hb:d9 M e d b) (f:ac) :
  ∀ l < d.length,
   let za:=if f then a.a&&&b.a else a.a|||b.a
   let zb:=if f then a.b|||b.b else a.b&&&b.b
   let zc:=za|||zb
   c5 (a.c&&&b.c) l<=c5 zc l:=by
 intro l hl;have h1:=(ha.ha.2 l hl).1;have h2:=(ha.hb.2 l hl).1;have h3:=(hb.ha.2 l hl).1;have h4:=(hb.hb.2 l hl).1;rw[ha.hc,hb.hc]
 cases f<;>simp only[↓reduceIte,ae,u7,p0]
 . exact Ye h1 h2 h3 h4
 . exact Yq h1 h2 h3 h4
lemma aW (M p q a b z:ℕ) (hz:z ∈ e8 M a b)
  (hd:z.testBit p≠z.testBit q) :
  a.testBit p≠a.testBit q\/b.testBit p≠b.testBit q:=by
 simp only[e8,bi,bh,bj] at hz
 rcases hz.1 with rfl | rfl<;>revert hd <;>
  simp only[ar,au] <;>
  cases a.testBit p<;>cases a.testBit q<;>cases b.testBit p<;>cases b.testBit q<;>simp
lemma bJ (M p q:ℕ) (hp:M.testBit p=AB) (hq:M.testBit q=AB)
  (a z:ℕ) (hz:z ∈ g2 M a) (hd:z.testBit p≠z.testBit q) :
  a.testBit p≠a.testBit q:=by
 simp only[g2,bi,bj] at hz;rcases hz with ⟨rfl,_⟩;revert hd;simp only[ay,hp,hq]
 cases a.testBit p<;>cases a.testBit q<;>simp
lemma D6 (M p q a b z:ℕ) (hz:z ∈ e8 M a b)
  (hd:z.testBit p=AB/\z.testBit q=AC) :
  (a.testBit p=AB/\a.testBit q=AC)\/(b.testBit p=AB/\b.testBit q=AC):=by
 simp only[e8,bi,bh,bj] at hz
 rcases hz.1 with rfl | rfl<;>revert hd <;>
  simp only[ar,au] <;>
  cases a.testBit p<;>cases a.testBit q<;>cases b.testBit p<;>cases b.testBit q<;>simp
lemma aM (M p q a b z:ℕ) (hz:z ∈ e8 M a b)
  (hd:z.testBit p=AC/\z.testBit q=AB) :
  (a.testBit p=AC/\a.testBit q=AB)\/(b.testBit p=AC/\b.testBit q=AB):=by
 simp only[e8,bi,bh,bj] at hz
 rcases hz.1 with rfl | rfl<;>revert hd <;>
  simp only[ar,au] <;>
  cases a.testBit p<;>cases a.testBit q<;>cases b.testBit p<;>cases b.testBit q<;>simp
lemma C5 {M f:ℕ} {e:W (ℕ×ℕ)} {i:W (ℕ×ℕ)}
  (hp:∀ pq ∈ e,M.testBit pq.1=AB/\f.testBit pq.1=AB /\
            M.testBit pq.2=AB/\f.testBit pq.2=AC)
  {nu:ℕ} {zs:W ℕ} {ws:W I} (k:∀ w ∈ ws,d9 M e i w)
  (h:i8 (e8 M) (g2 M) f nu zs (ws.map I.tt).toFinset) :
  c8 AB ws=2^e.length - 1:=by
 apply aw;intro r;rw[m1,ax]
 by_cases hr:r < e.length
 . simp only[hr,decide_true,bz];have g:=hp _ (cc hr);have l:f.testBit e[r].1≠f.testBit e[r].2:=by simp[g.2.1,g.2.2.2]
   obtain ⟨t,ht,hd⟩:=Xf (fun w=>w.testBit e[r].1≠w.testBit e[r].2)
    l (aW M e[r].1 e[r].2) (bJ M e[r].1 e[r].2 g.1 g.2.2.1) h
   obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp ht);refine ⟨w,hw,?_⟩;change w.s1.testBit r=AB;rw[m7 (k w hw)];simp[hr,hd]
 . simp only[hr,decide_false]
   cases h1:ws.any (fun w=>(e7 AB w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,hw,j⟩:=bz.mp h1;change w.s1.testBit r=AB at j;rw[m7 (k w hw)] at j;simp[hr] at j
lemma U9 {M e:ℕ} {d:W (ℕ×ℕ)} {f:W (ℕ×ℕ)}
  (hp:∀ pq ∈ d,M.testBit pq.1=AB/\e.testBit pq.1=AB /\
            M.testBit pq.2=AB/\e.testBit pq.2=AC)
  {zs:W ℕ} {ws:W I} (i:∀ w ∈ ws,d9 M d f w)
  (h:i8 (e8 M) (g2 M) e 0 zs (ws.map I.tt).toFinset) :
  c8 AC ws=2^d.length - 1:=by
 apply aw;intro r;rw[m1,ax]
 by_cases hr:r < d.length
 . simp only[hr,decide_true,bz];have j:=hp _ (cc hr);have k:e.testBit d[r].1=AB/\e.testBit d[r].2=AC:=⟨j.2.1,j.2.2.2⟩
   obtain ⟨t,ht,hd⟩:=Xg (fun w=>w.testBit d[r].1=AB/\w.testBit d[r].2=AC)
    k (D6 M d[r].1 d[r].2) h
   obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp ht);refine ⟨w,hw,?_⟩;change w.s0.testBit r=AB;rw[n0 (i w hw)];simp[hr,hd.1,hd.2]
 . simp only[hr,decide_false]
   cases h1:ws.any (fun w=>(e7 AC w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,hw,g⟩:=bz.mp h1;change w.s0.testBit r=AB at g;rw[n0 (i w hw)] at g;simp[hr] at g
lemma A9 {M e:ℕ} {d:W (ℕ×ℕ)} {g:W (ℕ×ℕ)}
  (hp:∀ pq ∈ d,M.testBit pq.1=AB/\e.testBit pq.1=AB /\
            M.testBit pq.2=AB/\e.testBit pq.2=AC)
  {k nu:ℕ} {zs:W ℕ} {ws:W I} (n:(ws.map I.tt).Nodup)
  (l:∀ w ∈ ws,d9 M d g w)
  (h:i8 (e8 M) (g2 M) e nu zs (ws.map I.tt).toFinset)
  (hle:zs.length<=k) (hc:ws.length=k+1) :
  c8 AC ws=2^d.length - 1:=by
 have f:=o4 h;rw[bR n,cb,hc] at f;have j:zs.length=k:=by omega
 apply aw;intro r;rw[m1,ax]
 by_cases hr:r < d.length
 . simp only[hr,decide_true,bz];have m:=hp _ (cc hr);have o:e.testBit d[r].1=AB/\e.testBit d[r].2=AC:=⟨m.2.1,m.2.2.2⟩
   obtain ⟨t,ht,hd⟩:=U8 (fun w=>w.testBit d[r].1=AB/\w.testBit d[r].2=AC)
    o (D6 M d[r].1 d[r].2) h (by rw[bR n,cb,hc,j])
   obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp ht);refine ⟨w,hw,?_⟩;change w.s0.testBit r=AB;rw[n0 (l w hw)];simp[hr,hd.1,hd.2]
 . simp only[hr,decide_false]
   cases h1:ws.any (fun w=>(e7 AC w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,hw,i⟩:=bz.mp h1;change w.s0.testBit r=AB at i;rw[n0 (l w hw)] at i;simp[hr] at i
lemma T9 {M j:ℕ} {d:W (ℕ×ℕ)}
  (hp:∀ pq ∈ d,M.testBit pq.1=AB/\j.testBit pq.1=AB /\
            M.testBit pq.2=AB/\j.testBit pq.2=AC) :
  ∀ (zs:W ℕ) (nu:ℕ) (s:ad ℕ),i8 (e8 M) (g2 M) j nu zs s->s.card=zs.length ->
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
  . have q:z ∉ e:=fun hm=>y (hs ▸ bw _ hm);have l:=o4 t;rw[bv q] at l;have hs':s=insert a (insert b e):=by rw[hs];ext x;simp
    by_cases m:a ∈ e\/b ∈ e
    . have hrc:e.card >= zs.length:=by
       rw[hs'] at hc;simp only[bg] at hc;rcases m with ha' | hb'
       . rw[BN,AJ ha'] at hc;have:=ct b e;omega
       . rw[AJ hb'] at hc;have:=ct a e;omega
      have k:(insert z e).card=zs.length+1:=by
       rw[bv q];omega
      refine ⟨s,∅,de _,AX _,AK _,fun r hr=>?_⟩;have o:=hp _ (cc hr)
      obtain ⟨w,hw,hd⟩:=U8 (fun w=>w.testBit d[r].1=AB/\w.testBit d[r].2=AC)
       ⟨o.2.1,o.2.2.2⟩ (D6 M d[r].1 d[r].2) t k
      rcases bh.mp hw with rfl | hw'
      . rcases D6 M d[r].1 d[r].2 a b w hz hd with h1 | h2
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
            . subst v;rcases D6 M d[r].1 d[r].2 a b w hz z2 with h1 | h2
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
              . subst v;rcases aM M d[r].1 d[r].2 a b w hz z1 with h1 | h2
                . exact inr ⟨a,by simp,h1⟩
                . exact inr ⟨b,by simp,h2⟩
              . exact inr ⟨w,by simp[v,hw],z1⟩
        . have g:R' ⊆ e:=fun u hu=>(bh.mp (hR' hu)).resolve_left (fun he=>zb (he ▸ hu));have f:S' ⊆ e:=fun u hu=>(bh.mp (hS' hu)).resolve_left (fun he=>za (he ▸ hu));exact ⟨R',S',g.trans (fun u hu=>hs' ▸ by simp[hu]),f.trans (fun u hu=>hs' ▸ by simp[hu]),n,z0⟩
  . have q:z ∉ e:=fun hm=>y (hs ▸ bw _ hm);have l:=o4 t;rw[bv q] at l;have hs':s=insert a e:=by rw[hs];ext x;simp
    have i:a ∉ e:=by
     intro hm;rw[hs',AJ hm] at hc;simp only[bg] at hc;omega
    have zk:s.card=e.card+1:=by rw[hs',bv i]
    have k:(insert z e).card=zs.length+1:=by
     rw[bv q];simp only[bg] at hc;omega
    have zi:z=M^^^a:=bj.mp (bi.mp hz).1
    refine ⟨e,{a},fun u hu=>hs' ▸ by simp[hu],Finset.singleton_subset_iff.mpr (hs' ▸ by simp),
     Finset.disjoint_singleton_right.mpr i,fun r hr=>?_⟩
    have o:=hp _ (cc hr)
    obtain ⟨w,hw,hd⟩:=U8 (fun w=>w.testBit d[r].1=AB/\w.testBit d[r].2=AC)
     ⟨o.2.1,o.2.2.2⟩ (D6 M d[r].1 d[r].2) t k
    rcases bh.mp hw with rfl | hw'
    . right;refine ⟨a,dd _,?_⟩;rw[zi,ay,ay,o.1,o.2.2.1] at hd
      cases ha1:a.testBit d[r].1<;>cases ha2:a.testBit d[r].2<;>simp_all
    . exact inl ⟨w,hw',hd⟩
lemma Dl {M:ℕ} {e:W (ℕ×ℕ)} {z1:W (ℕ×ℕ)}
  (ws:W I) (h:∀ w ∈ ws,d9 M e z1 w)
  (R S:ad ℕ)
  (hR:R ⊆ (ws.map I.tt).toFinset) (hS:S ⊆ (ws.map I.tt).toFinset) (q:Disjoint R S)
  (z:∀ r (hr:r < e.length),
   (∃ u ∈ R,u.testBit e[r].1=AB/\u.testBit e[r].2=AC) \/
   (∃ u ∈ S,u.testBit e[r].1=AC/\u.testBit e[r].2=AB)) :
  l5 (2^e.length - 1) ws=AB:=by
 rw[G6,ah]
 set z0:=2^e.length - 1
 set d:=z0^^^e4 ws
 have y:∀ w ∈ ws,land d w.s0≠0->w.tt ∈ R:=by
  intro w hw o
  have z2:∃ r,(d&&&w.s0).testBit r=AB:=by
   by_contra v;push Not at v;apply o;apply aw;intro r;have h0:(d&&&w.s0).testBit r=AC:=by cases hb:(d&&&w.s0).testBit r with | false=>rfl | true=>exact absurd hb (v r)
   rw[i1,cp,h0]
  obtain ⟨r,f⟩:=z2;rw[ar,ah] at f;have l:=f.2;rw[n0 (h w hw)] at l;split_ifs at l with hr;rw[ah,cj] at l;have j:w.s1.testBit r=AB:=by rw[m7 (h w hw)];simp[hr,l.1,l.2]
  have k:(e4 ws).testBit r=AC:=by
   have ho:=f.1;simp only[d,z0,ay,ax,hr,decide_true] at ho
   cases hd:(e4 ws).testBit r<;>simp[hd] at ho ⊢
  rcases z r hr with ⟨u,hu,g,i⟩ | ⟨u,hu,g,i⟩
  . obtain ⟨w',hw',rfl⟩:=az.mp (aF.mp (hR hu));have hw'_s1:w'.s1.testBit r=AB:=by rw[m7 (h w' hw')];simp[hr,g,i]
    have p:=F6 ws r k w hw w' hw' j hw'_s1;exact p ▸ hu
  . exfalso;obtain ⟨w',hw',rfl⟩:=az.mp (aF.mp (hS hu));have hw'_s1:w'.s1.testBit r=AB:=by rw[m7 (h w' hw')];simp[hr,g,i]
    have p:=F6 ws r k w hw w' hw' j hw'_s1;rw[<- p,l.1] at g;cases g
 have x:∀ w ∈ ws,land d w.a0≠0->w.tt ∈ S:=by
  intro w hw o
  have z2:∃ r,(d&&&w.a0).testBit r=AB:=by
   by_contra v;push Not at v;apply o;apply aw;intro r;have h0:(d&&&w.a0).testBit r=AC:=by cases hb:(d&&&w.a0).testBit r with | false=>rfl | true=>exact absurd hb (v r)
   rw[i1,cp,h0]
  obtain ⟨r,f⟩:=z2;rw[ar,ah] at f;have m:=f.2;rw[v9 (h w hw)] at m;split_ifs at m with hr;rw[ah,cj] at m;have j:w.s1.testBit r=AB:=by rw[m7 (h w hw)];simp[hr,m.1,m.2]
  have k:(e4 ws).testBit r=AC:=by
   have ho:=f.1;simp only[d,z0,ay,ax,hr,decide_true] at ho
   cases hd:(e4 ws).testBit r<;>simp[hd] at ho ⊢
  rcases z r hr with ⟨u,hu,g,i⟩ | ⟨u,hu,g,i⟩
  . exfalso;obtain ⟨w',hw',rfl⟩:=az.mp (aF.mp (hR hu));have hw'_s1:w'.s1.testBit r=AB:=by rw[m7 (h w' hw')];simp[hr,g,i]
    have p:=F6 ws r k w hw w' hw' j hw'_s1;rw[<- p,m.1] at g;cases g
  . obtain ⟨w',hw',rfl⟩:=az.mp (aF.mp (hS hu));have hw'_s1:w'.s1.testBit r=AB:=by rw[m7 (h w' hw')];simp[hr,g,i]
    have p:=F6 ws r k w hw w' hw' j hw'_s1;exact p ▸ hu
 constructor
 . rw[bt];intro w hw;unfold m6;rw[af]
   by_cases h1:land d w.s0=0
   . exact inl (beq_eq.mpr h1)
   . right;apply beq_eq.mpr;by_contra h2;exact cz.mp q (y w hw h1) (x w hw h2)
 . rw[beq_eq];apply aw;intro r;rw[Yu,ax]
   by_cases hr:r < e.length
   . simp only[hr,decide_true,bz];rcases z r hr with ⟨u,hu,g,i⟩ | ⟨u,hu,g,i⟩
     . obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp (hR hu));refine ⟨w,hw,?_⟩
       have s:beq (land d w.a0) 0=AB:=beq_eq.mpr (by
        by_contra o;exact cz.mp q hu (x w hw o))
       unfold x3;simp only[s,↓reduceIte]
       by_cases t:beq (land d w.s0) 0=AB
       . simp only[t,↓reduceIte];rw[m7 (h w hw)];simp[hr,g,i]
       . simp only[t,ae,↓reduceIte];rw[n0 (h w hw)];simp[hr,g,i]
     . obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp (hS hu));refine ⟨w,hw,?_⟩
       have t:beq (land d w.s0) 0=AB:=beq_eq.mpr (by
        by_contra o;exact Finset.disjoint_right.mp q hu (y w hw o))
       unfold x3;simp only[t,↓reduceIte]
       by_cases s:beq (land d w.a0) 0=AB
       . simp only[s,↓reduceIte];rw[m7 (h w hw)];simp[hr,g,i]
       . simp only[s,ae,↓reduceIte];rw[v9 (h w hw)];simp[hr,g,i]
   . simp only[hr,decide_false]
     cases ha:ws.any (fun w=>(x3 d w).testBit r)
     . rfl
     . exfalso;obtain ⟨w,hw,n⟩:=bz.mp ha;unfold x3 at n;split_ifs at n
       . rw[m7 (h w hw)] at n;simp[hr] at n
       . rw[v9 (h w hw)] at n;simp[hr] at n
       . rw[n0 (h w hw)] at n;simp[hr] at n
lemma U6 {M d:ℕ} {f:W (ℕ×ℕ)} {l:W (ℕ×ℕ)}
  (hp:∀ pq ∈ f,M.testBit pq.1=AB/\d.testBit pq.1=AB /\
            M.testBit pq.2=AB/\d.testBit pq.2=AC)
  {k nu:ℕ} {zs:W ℕ} {ws:W I} (m:(ws.map I.tt).Nodup)
  (j:∀ w ∈ ws,d9 M f l w)
  (h:i8 (e8 M) (g2 M) d nu zs (ws.map I.tt).toFinset)
  (hle:zs.length<=k) (hc:ws.length=k) :
  l5 (2^f.length - 1) ws=AB:=by
 have g:=o4 h;rw[bR m,cb,hc] at g
 by_cases htight:zs.length+1=k
 . have o:=A9 hp m j h (Nat.le_refl _) (by omega);refine Dl ws j (ws.map I.tt).toFinset ∅ (de _) (AX _) (AK _) (fun r hr=>?_);left;have i:=congrArg (fun x=>x.testBit r) o;rw[m1,ax] at i;simp only[hr,decide_true,bz] at i;obtain ⟨w,hw,e⟩:=i;change w.s0.testBit r=AB at e;rw[n0 (j w hw)] at e;simp only[hr,↓reduceDIte,ah,cj] at e;exact ⟨w.tt,aF.mpr (az.mpr ⟨w,hw,rfl⟩),e.1,e.2⟩
 . have p:zs.length=k:=by omega
   obtain ⟨R,S,hR,hS,n,q⟩ :=
    T9 hp zs nu (ws.map I.tt).toFinset h (by rw[bR m,cb,hc,p])
   exact Dl ws j R S hR hS n q
lemma Yv {M j:ℕ} {d:W (ℕ×ℕ)} {p:W (ℕ×ℕ)}
  (hp:∀ pq ∈ d,M.testBit pq.1=AB/\j.testBit pq.1=AB /\
            M.testBit pq.2=AB/\j.testBit pq.2=AC)
  {k nu:ℕ} {zs:W ℕ} {nw:I} {r:W I} (z0:((nw::r).map I.tt).Nodup)
  (s:∀ w ∈ nw::r,d9 M d p w)
  (h:i8 (e8 M) (g2 M) j nu zs ((nw::r).map I.tt).toFinset)
  (hle:zs.length<=k) (hc:(nw::r).length=k) :
  (beq (lor (c8 AB r) nw.s0) (2^d.length - 1) ||
   beq (lor (c8 AB r) nw.a0) (2^d.length - 1))=AB:=by
 have o:=o4 h;rw[bR z0,cb,hc] at o
 have t:∃ R S:ad ℕ,R ⊆ ((nw::r).map I.tt).toFinset/\S ⊆ ((nw::r).map I.tt).toFinset/\Disjoint R S /\
   ∀ i (hi:i < d.length),
    (∃ u ∈ R,u.testBit d[i].1=AB/\u.testBit d[i].2=AC) \/
    (∃ u ∈ S,u.testBit d[i].1=AC/\u.testBit d[i].2=AB):=by
  by_cases htight:zs.length+1=k
  . have z2:=A9 hp z0 s h (Nat.le_refl _) (by omega);refine ⟨((nw::r).map I.tt).toFinset,∅,de _,AX _,AK _,fun i hi=>?_⟩;left;have q:=congrArg (fun x=>x.testBit i) z2;rw[m1,ax] at q;simp only[hi,decide_true,bz] at q;obtain ⟨w,hw,n⟩:=q;change w.s0.testBit i=AB at n;rw[n0 (s w hw)] at n;simp only[hi,↓reduceDIte,ah,cj] at n;exact ⟨w.tt,aF.mpr (az.mpr ⟨w,hw,rfl⟩),n.1,n.2⟩
  . exact T9 hp zs nu _ h (by rw[bR z0,cb,hc];omega)
 obtain ⟨R,S,hR,hS,z1,z⟩:=t;have e:=s nw (by simp);have g:∀ w ∈ r,d9 M d p w:=fun w hw=>s w (by simp[hw])
 have y:∀ i,d.length<=i->(c8 AB r).testBit i=AC:=fun i hi=>by
  rw[m1];simp only[AQ];intro w hw;change ¬ w.s1.testBit i=AB;rw[m7 (g w hw)];simp[show ¬ i < d.length by omega]
 rw[af,beq_eq,beq_eq]
 by_cases v:nw.tt ∈ R
 . left;apply aw;intro i;rw[i6,au,ax]
   by_cases hi:i < d.length
   . simp only[hi,decide_true,af];rcases z i hi with ⟨u,hu,m,l⟩ | ⟨u,hu,m,l⟩
     . obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp (hR hu));rcases aN.mp hw with rfl | f
       . right;rw[n0 e];simp[hi,m,l]
       . left;rw[m1,bz];refine ⟨w,f,?_⟩;change w.s1.testBit i=AB;rw[m7 (g w f)];simp[hi,m,l]
     . obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp (hS hu));rcases aN.mp hw with rfl | f
       . exact absurd hu (cz.mp z1 v)
       . left;rw[m1,bz];refine ⟨w,f,?_⟩;change w.s1.testBit i=AB;rw[m7 (g w f)];simp[hi,m,l]
   . simp only[hi,decide_false,y i (cy hi),ao];rw[n0 e];simp[hi]
 . right;apply aw;intro i;rw[i6,au,ax]
   by_cases hi:i < d.length
   . simp only[hi,decide_true,af];rcases z i hi with ⟨u,hu,m,l⟩ | ⟨u,hu,m,l⟩
     . obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp (hR hu));rcases aN.mp hw with rfl | f
       . exact absurd hu v
       . left;rw[m1,bz];refine ⟨w,f,?_⟩;change w.s1.testBit i=AB;rw[m7 (g w f)];simp[hi,m,l]
     . obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp (hS hu));rcases aN.mp hw with rfl | f
       . right;rw[v9 e];simp[hi,m,l]
       . left;rw[m1,bz];refine ⟨w,f,?_⟩;change w.s1.testBit i=AB;rw[m7 (g w f)];simp[hi,m,l]
   . simp only[hi,decide_false,y i (cy hi),ao];rw[v9 e];simp[hi]
lemma Dz {M j:ℕ} {d:W (ℕ×ℕ)} {s:W (ℕ×ℕ)}
  (hp:∀ pq ∈ d,M.testBit pq.1=AB/\j.testBit pq.1=AB /\
            M.testBit pq.2=AB/\j.testBit pq.2=AC)
  {k nu:ℕ} {zs:W ℕ} {nw kw:I} {r:W I} (z2:((nw::kw::r).map I.tt).Nodup)
  (v:∀ w ∈ nw::kw::r,d9 M d s w)
  (h:i8 (e8 M) (g2 M) j nu zs ((nw::kw::r).map I.tt).toFinset)
  (hle:zs.length<=k) (hc:(nw::kw::r).length=k) :
  A3 (2^d.length - 1) (c8 AB r) nw.s0 nw.a0 kw.s0 kw.a0=AB:=by
 have q:=o4 h;rw[bR z2,cb,hc] at q
 have z:∃ R S:ad ℕ,R ⊆ ((nw::kw::r).map I.tt).toFinset/\S ⊆ ((nw::kw::r).map I.tt).toFinset/\Disjoint R S /\
   ∀ i (hi:i < d.length),
    (∃ u ∈ R,u.testBit d[i].1=AB/\u.testBit d[i].2=AC) \/
    (∃ u ∈ S,u.testBit d[i].1=AC/\u.testBit d[i].2=AB):=by
  by_cases htight:zs.length+1=k
  . have za:=A9 hp z2 v h (Nat.le_refl _) (by omega);refine ⟨((nw::kw::r).map I.tt).toFinset,∅,de _,AX _,AK _,fun i hi=>?_⟩;left;have y:=congrArg (fun x=>x.testBit i) za;rw[m1,ax] at y;simp only[hi,decide_true,bz] at y;obtain ⟨w,hw,m⟩:=y;change w.s0.testBit i=AB at m;rw[n0 (v w hw)] at m;simp only[hi,↓reduceDIte,ah,cj] at m;exact ⟨w.tt,aF.mpr (az.mpr ⟨w,hw,rfl⟩),m.1,m.2⟩
  . exact T9 hp zs nu _ h (by rw[bR z2,cb,hc];omega)
 obtain ⟨R,S,hR,hS,l,zc⟩:=z;have e:=v nw (by simp);have f:=v kw (by simp);have n:∀ w ∈ r,d9 M d s w:=fun w hw=>v w (by simp[hw])
 have zb:∀ i,d.length<=i->(c8 AB r).testBit i=AC:=fun i hi=>by
  rw[m1];simp only[AQ];intro w hw;change ¬ w.s1.testBit i=AB;rw[m7 (n w hw)];simp[show ¬ i < d.length by omega]
 have g:∀ (b1 b2:ac),
   (b1=AB->nw.tt ∉ S)->(b1=AC->nw.tt ∉ R) ->
   (b2=AB->kw.tt ∉ S)->(b2=AC->kw.tt ∉ R) ->
   lor (lor (c8 AB r) (if b1 then nw.s0 else nw.a0)) (if b2 then kw.s0 else kw.a0)=2^d.length - 1:=by
  intro b1 b2 zd ze zf zg;apply aw;intro i;rw[i6,i6,au,au,ax]
  by_cases hi:i < d.length
  . simp only[hi,decide_true,af];rcases zc i hi with ⟨u,hu,p,o⟩ | ⟨u,hu,p,o⟩
    . obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp (hR hu));rcases aN.mp hw with rfl | hw'
      . cases b1;· exact absurd hu (ze rfl)
        . left;right;simp only[↓reduceIte];rw[n0 e];simp[hi,p,o]
      . rcases aN.mp hw' with rfl | t
        . cases b2;· exact absurd hu (zg rfl)
          . right;simp only[↓reduceIte];rw[n0 f];simp[hi,p,o]
        . left;left;rw[m1,bz];refine ⟨w,t,?_⟩;change w.s1.testBit i=AB;rw[m7 (n w t)];simp[hi,p,o]
    . obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp (hS hu));rcases aN.mp hw with rfl | hw'
      . cases b1;· left;right;simp only[↓reduceIte,ae];rw[v9 e];simp[hi,p,o]
        . exact absurd hu (zd rfl)
      . rcases aN.mp hw' with rfl | t
        . cases b2;· right;simp only[↓reduceIte,ae];rw[v9 f];simp[hi,p,o]
          . exact absurd hu (zf rfl)
        . left;left;rw[m1,bz];refine ⟨w,t,?_⟩;change w.s1.testBit i=AB;rw[m7 (n w t)];simp[hi,p,o]
  . simp only[hi,decide_false,zb i (cy hi),ao]
    cases b1<;>cases b2<;>simp only[↓reduceIte,ae]
    . rw[v9 e,v9 f];simp[hi]
    . rw[v9 e,n0 f];simp[hi]
    . rw[n0 e,v9 f];simp[hi]
    . rw[n0 e,n0 f];simp[hi]
 unfold A3;simp only[e9,af,beq_eq]
 by_cases z0:nw.tt ∈ R<;>by_cases z1:kw.tt ∈ R
 . left;exact g AB AB (fun _=>cz.mp l z0) (by simp) (fun _=>cz.mp l z1) (by simp)
 . right;left;exact g AB AC (fun _=>cz.mp l z0) (by simp) (by simp) (fun _=>z1)
 . right;right;left;exact g AC AB (by simp) (fun _=>z0) (fun _=>cz.mp l z1) (by simp)
 . right;right;right;exact g AC AC (by simp) (fun _=>z0) (by simp) (fun _=>z1)
lemma V0 {M d:ℕ} {nb:ac} {zs:W ℕ} {ws:W I}
  (j:(ws.map I.tt).Nodup)
  (h:i8 (e8 M) (g2 M) d nb.toNat zs (ws.map I.tt).toFinset) (s:zs.length<=1) :
  v3 nb d (M^^^d) ws=AB:=by
 cases zs with
 | nil =>
  obtain ⟨a,rfl,ha⟩:=L5 j h;simp[v3,ha]
 | cons z zs =>
  have p:zs=[]:=AI (by simp only[bg] at s;omega);subst p
  rcases h with ⟨s',⟨⟨A,e,⟨a,b,u,rfl,hz⟩,i,hs,rfl⟩,f⟩ |
            ⟨n,⟨A,e,⟨a,rfl,hz⟩,i,hs,rfl⟩,f⟩⟩
  . change insert z e={d} at f;have k:z ∉ e:=fun hm=>i (hs ▸ bw _ hm)
    have m:e=∅:=by
     have hc:=congrArg Finset.card f;rw[bv k,cd] at hc;exact Finset.card_eq_zero.mp (by omega)
    subst m;have l:z=d:=AS (by simpa using f);subst l;have hs':(ws.map I.tt).toFinset={a,b}:=by simpa using hs
    have o:ws.length=2:=by
     rw[<- cb I.tt,<- bR j,hs',Finset.card_pair u]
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
     . rcases hz.1 with he | he<;>simp[v3,e9,h1,h2,<- he]
     . rcases hz.1 with he | he
       . simp only[v3,e9,af,beq_eq,i1];left;rw[h1,h2,bo,<- he]
       . simp only[v3,e9,af,beq_eq,i6];right;rw[h1,h2,bl,<- he]
  . cases nb with
    | false=>simp at n
    | true =>
     change insert z e={d} at f;have k:z ∉ e:=fun hm=>i (hs ▸ bw _ hm)
     have m:e=∅:=by
      have hc:=congrArg Finset.card f;rw[bv k,cd] at hc;exact Finset.card_eq_zero.mp (by omega)
     subst m;have l:z=d:=AS (by simpa using f);subst l;have hs':(ws.map I.tt).toFinset={a}:=by simpa using hs
     obtain ⟨x,rfl,hx⟩:=L5 j hs';simp only[g2,bi,bj] at hz
     have t:a=M^^^z:=by
      have:=congrArg (M^^^·) hz.1;simpa[<- BT] using this.symm
     simp[v3,e9,hx,t]
lemma Du {M e:ℕ} {nb:ac} {zs:W ℕ} {ws:W I}
  (xd:(ws.map I.tt).Nodup) (zu:∀ w ∈ ws,w.tt&&&M=w.tt) (xb:e≠0) (xa:e≠M)
  (h:i8 (e8 M) (g2 M) e nb.toNat zs (ws.map I.tt).toFinset) (hle:zs.length<=2) :
  y0 nb M e (M^^^e) ws=AB:=by
 have j:∀ a:ℕ,a&&&M=a->(M^^^a)&&&a=0/\(M^^^a)|||a=M:=by
  intro a ha;constructor
  . apply aw;intro r;have hr:=congrArg (fun n=>n.testBit r) ha;simp only[ar,ay,cp] at hr ⊢;revert hr;cases M.testBit r<;>cases a.testBit r<;>simp
  . apply aw;intro r;have hr:=congrArg (fun n=>n.testBit r) ha;simp only[ar,au,ay] at hr ⊢;revert hr;cases M.testBit r<;>cases a.testBit r<;>simp
 by_cases h1:zs.length<=1
 . have zw:=V0 xd h h1
   cases ws with
   | nil=>simp[v3] at zw
   | cons a t =>
    cases t with
    | nil=>simpa[y0,v3] using zw
    | cons b t2 =>
     cases t2 with
     | nil =>
      simp only[v3,e9,af,beq_eq] at zw;simp only[y0,e9,af,beq_eq];rcases zw with h | h
      . right;right;left;exact h
      . right;right;right;left;exact h
     | cons _ _=>simp[v3] at zw
 . have zy:zs.length=2:=by omega
   have ze:=o4 h;rw[bR xd,cb,zy] at ze
   match zs,zy with
   | [z1,z2],_ =>
    have xv:∃ za o s1 i0,
      za.toNat+o.toNat<=nb.toNat /\
      q4 (e8 M) (g2 M) za (ws.map I.tt).toFinset z1 s1 /\
      q4 (e8 M) (g2 M) o s1 z2 i0/\i0={e}:=by
     rcases h with ⟨s1,⟨hs1,⟨i0,⟨zj,zd⟩ | ⟨xu,zj,zd⟩⟩⟩ | ⟨xw,hs1,⟨i0,⟨zj,zd⟩ | ⟨xu,zj,zd⟩⟩⟩⟩
     . exact ⟨AC,AC,s1,i0,by simp,hs1,zj,zd⟩
     . exact ⟨AC,AB,s1,i0,by simp;omega,hs1,zj,zd⟩
     . exact ⟨AB,AC,s1,i0,by simp;omega,hs1,zj,zd⟩
     . exact ⟨AB,AB,s1,i0,by cases nb<;>simp at xw xu,hs1,zj,zd⟩
    obtain ⟨za,o,s1,i0,zh,⟨A1,d,z,xk,hs0,rfl⟩,⟨A2,zr,s,xj,hs1,rfl⟩,zd⟩:=xv;have xr:z2 ∉ zr:=fun hm=>xj (hs1 ▸ bw _ hm)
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
       simp only[y0,e9,af,beq_eq,i1,i6];rcases zn with rfl | rfl<;>rcases hw with rfl | rfl<;>rcases zi with h | h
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
        simp only[y0,e9,af,beq_eq,i1,i6,r3];rcases zn with he | he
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
        simp only[y0,e9,af,beq_eq,i1,i6,r3];rcases xp with rfl | rfl<;>rcases hw with rfl | rfl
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
       simp only[y0,e9,af,beq_eq,i1,i6]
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
def h8 (ws:W I) (l:ℕ):ℕ:=(ws.map fun w=>c5 w.c l).sum
lemma Xw {M:ℕ} {e:W (ℕ×ℕ)} {d:W (ℕ×ℕ)}
  {ws:W I} (k:(ws.map I.tt).Nodup) (i:∀ w ∈ ws,d9 M e d w)
  {l:ℕ} (hl:l < d.length) :
  h8 ws l<=((ws.map I.tt).toFinset.filter (fun t=>g1 (d.getD l (0,0)).1 t=AB)).card:=by
 induction ws with
 | nil=>simp[h8]
 | cons w f ih =>
  have hnd':=bf.mp k;have g:=i w (by simp);have h:∀ x ∈ f,d9 M e d x:=fun x hx=>i x (ch _ hx);have iht:=ih hnd'.2 h;have ⟨hc1,m⟩:=(n1 g).2 l hl;simp only[h8,bL,da,AG,AR]
  have j:w.tt ∉ (f.map I.tt).toFinset.filter (fun t=>g1 (d.getD l (0,0)).1 t=AB) :=
   fun hm=>hnd'.1 (aF.mp (bi.mp hm).1)
  by_cases hf:g1 (d.getD l (0,0)).1 w.tt=AB
  . simp only[hf,↓reduceIte,bv j];unfold h8 at iht;omega
  . have n:c5 w.c l=0:=by
     by_contra hne;exact hf (m (by omega))
    simp only[hf,n,Nat.zero_add];exact iht
def q5 (f:ℕ->ad ℕ) (d:W (ℕ×ℕ)) (k nu pz:ℕ) (ws:W I):Prop :=
 pz < 64^d.length /\
 ∀ l < d.length,
  let e:=(d.getD l (0,0)).1
  let lb_l:=(d.getD l (0,0)).2
  c5 pz l<=62 /\
  ∃ u un:ℕ,∃ av:ad ℕ,
   un+nu<=1 /\
   m9 (e8 e) (g2 e) u un (f e) av /\
   (∀ w ∈ ws,j9 e av (w.tt&&&e)) /\
   c5 pz l+lb_l+h8 ws l=32+u+k
lemma Yh {d:ℕ->ad ℕ} {e:W (ℕ×ℕ)} {k f nu2 pz:ℕ} {ws:W I}
  (h:q5 d e k nu2 pz ws) (hle:f<=nu2) :
  q5 d e k f pz ws:=by
 refine ⟨h.1,fun l hl=>?_⟩;obtain ⟨j,u,un,av,hun,hr,i,g⟩:=h.2 l hl;exact ⟨j,u,un,av,by omega,hr,i,g⟩
lemma C7 {M e:ℕ} {avM_fn:ℕ->ad ℕ} {n:W (ℕ×ℕ)} {d:W (ℕ×ℕ)}
  (s:∀ p ∈ d,p.1&&&M=p.1/\e&&&p.1≠0/\e&&&p.1≠p.1 /\
   1<=p.2/\¬ k7 (e8 p.1) (g2 p.1) (e&&&p.1) (p.2 - 1) 1 (avM_fn p.1))
  {k nu pz:ℕ} {zs:W ℕ} {ws:W I}
  (z2:(ws.map I.tt).Nodup) (y:∀ w ∈ ws,d9 M n d w)
  (j:q5 avM_fn d k nu pz ws)
  (z0:i8 (e8 M) (g2 M) e nu zs (ws.map I.tt).toFinset) (hle:zs.length<=k) :
  pz&&&f7 d.length=f7 d.length:=by
 rw[u5 d.length pz j.1];intro l hl
 have v:d.getD l (0,0) ∈ d:=by
  rw[cw,cx hl];exact cc hl
 obtain ⟨f,q,o,hlb1,z1⟩:=s _ v;obtain ⟨_,u,un,av,z,r,h,heq⟩:=j.2 l hl
 have i:∀ t ∈ (ws.map I.tt).toFinset,j9 (d.getD l (0,0)).1 av (t&&&(d.getD l (0,0)).1):=by
  intro t ht;obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp ht);exact h w hw
 obtain ⟨m,hm_le,x⟩:=Dc f q o zs nu (ws.map I.tt).toFinset av z0 i;have g:=Dy r x
 have hge_lb:(d.getD l (0,0)).2<=u+m:=by
  by_contra hlt;exact z1 (N1 g (by omega) z)
 have hfc:=Xw z2 y hl;omega
lemma Xs {k m i:ℕ} {d:ac} {g sz ls pz:ℕ} {ws l:W I} {a b:I} :
  ∀ (l1 j:W I) (e:ℕ) (f:W I) (c:i2),
   (c ∈ k4 k m i d g sz ls pz ws a b (e7 d a) (e7 d b)
      (lor e (c8 d l1)) (e5 l (l1.reverse++j) f) f AC \/
    c ∈ k4 k m i d g sz ls pz ws a b (e7 d a) (e7 d b)
      (lor e (c8 d l1)) (e5 l (l1.reverse++j) f) f AB) ->
   c ∈ k5 k m i d g sz ls pz ws a (e7 d a) l (l1++(b::f)) j e:=by
 intro l1;induction l1 with
 | nil =>
  intro j e f c hc;simp only[cq,k5,bp,List.reverse_nil,z5,i6,cs] at hc ⊢;rcases hc with h | h
  . exact inl (inl h)
  . exact inl (inr h)
 | cons y ys ih =>
  intro j e f c hc;simp only[ci,k5,bp];right;apply ih (y::j) (lor e (e7 d y)) f c;simpa[be,bd,o2,i6,bk] using hc
lemma Xt {j k h:ℕ} {d:ac} {g sz ls pz:ℕ} {ws:W I} {a b:I} :
  ∀ (l0 i:W I) (e:ℕ) (l1 f:W I) (c:i2),
   (c ∈ k4 j k h d g sz ls pz ws a b (e7 d a) (e7 d b)
      (lor (lor e (c8 d l0)) (c8 d l1)) (e5 (l0.reverse++i) l1.reverse f) f AC \/
    c ∈ k4 j k h d g sz ls pz ws a b (e7 d a) (e7 d b)
      (lor (lor e (c8 d l0)) (c8 d l1)) (e5 (l0.reverse++i) l1.reverse f) f AB) ->
   c ∈ i4 j k h d g sz ls pz ws (l0++(a::(l1++(b::f)))) i e:=by
 intro l0;induction l0 with
 | nil =>
  intro i e l1 f c hc;simp only[cq,i4,bp,List.reverse_nil,z5,i6,cs] at hc ⊢;left;exact Xs l1 [] e f c (by simpa using hc)
 | cons y ys ih =>
  intro i e l1 f c hc;simp only[ci,i4,bp];right;apply ih (y::i) (lor e (e7 d y)) l1 f c;simpa[be,bd,o2,i6,bk] using hc
lemma Za {i j g:ℕ} {f sz ls pz:ℕ} {ws:W I} {a:I} :
  ∀ (l0 h:W I) (d:ℕ) (e:W I) (c:i2),
   c ∈ D4 i j g f sz ls pz ws a (lor d (c8 AC l0)) ((l0.reverse++h).reverse++e) e ->
   c ∈ v4 i j g f sz ls pz ws (l0++(a::e)) h d:=by
 intro l0;induction l0 with
 | nil =>
  intro h d e c hc;simp only[cq,v4,bp,List.reverse_nil,z5,i6,cs] at hc ⊢;left;exact hc
 | cons y ys ih =>
  intro h d e c hc;simp only[ci,v4,bp];right;apply ih (y::h) (lor d y.s0) e c;simpa[be,bd,o2,e7,i6,bk] using hc
lemma Ei {l1 l2:W I} (hp:l1.Perm l2) (l:ℕ):h8 l1 l=h8 l2 l :=
 (hp.map _).sum_eq
lemma Xe {M:ℕ} {y:ℕ->ad ℕ} {zh:W (ℕ×ℕ)} {e:W (ℕ×ℕ)}
  {k nu pz:ℕ} {ws r:W I} {a b nw:I} (m:ac)
  (j:d9 M zh e a) (n:d9 M zh e b)
  (s:nw.tt=if m then a.tt|||b.tt else a.tt&&&b.tt)
  (zd:nw.c=(if m then a.a&&&b.a else a.a|||b.a)|||(if m then a.b|||b.b else a.b&&&b.b))
  (zq:nw.tt ∈ e8 M a.tt b.tt)
  (v:ws.Perm (a::b::r))
  (ze:q5 y e (k+1) nu pz ws)
  (zl:∀ l < e.length,32<=c5 pz l)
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
  q5 y e k nu pz' xb /\
  (z0 < 64^e.length/\∀ l < e.length,c5 z0 l<=62 /\
   c5 z0 l+c5 nw.c l=c5 pz l+c5 (a.c&&&b.c) l):=by
 have g:=n1 j;have h:=n1 n;have zn:a.c&&&b.c < 64^e.length:=u4 g.1
 have zp:nw.c < 64^e.length:=by
  rw[zd];cases m<;>simp only[↓reduceIte,ae]
  . exact r5 (r5 j.ha.1 n.ha.1) (u4 j.hb.1)
  . exact r5 (u4 j.ha.1) (r5 j.hb.1 n.hb.1)
 have z:∀ l < e.length,c5 nw.c l<=1:=by
  intro l hl;rw[zd];have h1:=(j.ha.2 l hl).1;have h2:=(j.hb.2 l hl).1;have h3:=(n.ha.2 l hl).1;have h4:=(n.hb.2 l hl).1
  cases m<;>simp only[↓reduceIte,ae,u7,p0]
  . exact Zg h1 h2 h3 h4
  . exact Zl h1 h2 h3 h4
 have zg:∀ l < e.length,c5 (a.c&&&b.c) l<=1:=by
  intro l hl;rw[u7];have h1:=(g.2 l hl).1;have h2:=(h.2 l hl).1;exact (O0 h1 h2).1
 have zm:=U4 e.length pz (a.c&&&b.c) ze.1 zn (fun l hl=>by
  have:=(ze.2 l hl).1;have:=zg l hl;omega)
 have o:=m0 e.length (pz+(a.c&&&b.c)) nw.c zm.1 zp (fun l hl=>by
  rw[zm.2 l hl];have:=zl l hl;have:=z l hl;omega)
 have xa:=Xp j n m
 have d:∀ l < e.length,c5 ((pz+(a.c&&&b.c)) - nw.c) l<=62 /\
   31<=c5 ((pz+(a.c&&&b.c)) - nw.c) l /\
   c5 ((pz+(a.c&&&b.c)) - nw.c) l+c5 nw.c l=c5 pz l+c5 (a.c&&&b.c) l:=by
  intro l hl;rw[o.2 l hl,zm.2 l hl];have zw:=(ze.2 l hl).1;have h32:=zl l hl;have hcz:=z l hl;have hle_cz:c5 (a.c&&&b.c) l<=c5 nw.c l:=by rw[zd];exact xa l hl
  omega
 have i:∀ l (hl:l < e.length),
   let zo:=(e.getD l (0,0)).1;let lb_l:=(e.getD l (0,0)).2
   ∃ u' un':ℕ,∃ av':ad ℕ,
    un'+nu<=1 /\
    m9 (e8 zo) (g2 zo) u' un' (y zo) av' /\
    (∀ w ∈ (nw::a::b::r),j9 zo av' (w.tt&&&zo)) /\
    c5 ((pz+(a.c&&&b.c)) - nw.c) l+lb_l+h8 (nw::r) l=32+u'+k:=by
  intro l hl;obtain ⟨_,u,un,av,zt,zc,f,heq⟩:=ze.2 l hl;have q:a ∈ ws:=v.mem_iff.mpr (by simp);have p:b ∈ ws:=v.mem_iff.mpr (by simp);have zb:∀ x ∈ r,x ∈ ws:=fun x hx=>v.mem_iff.mpr (by simp[hx])
  have hsum_ws:h8 ws l=c5 a.c l+c5 b.c l+h8 r l:=by
   rw[Ei v l];simp only[h8,bL,da];omega
  have hsum_nwr:h8 (nw::r) l=c5 nw.c l+h8 r l:=by
   simp only[h8,bL,da]
  have ⟨_,_,zk⟩:=d l hl;have zz:=(g.2 l hl).1;have zy:=(h.2 l hl).1
  by_cases t:c5 a.c l=0/\c5 b.c l=0
  . rcases Do av (f a q) (f b p) zq with za | ⟨a',ha',b',hb',hab',hz'⟩
    . refine ⟨u+1,un,av,zt,Dk zc,?_,?_⟩
      . intro w hw;simp only[aN] at hw;rcases hw with rfl | hwa | hwb | zj
        . exact za
        . rw[hwa];exact f a q
        . rw[hwb];exact f b p
        . exact f w (zb w zj)
      . have x1:c5 (a.c&&&b.c) l=0:=by rw[u7,t.1,t.2];rfl
        omega
    . refine ⟨u+1,un,insert (nw.tt&&&(e.getD l (0,0)).1) av,zt,Dm zc ha' hb' hab' hz',?_,?_⟩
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
      . have x1:c5 (a.c&&&b.c) l=0:=by rw[u7,t.1,t.2];rfl
        omega
  . have zs:c5 a.c l=1\/c5 b.c l=1:=by omega
    have za:j9 (e.getD l (0,0)).1 av (nw.tt&&&(e.getD l (0,0)).1):=by
     rcases zs with zv | zu
     . rcases (u6 _ _).mp ((g.2 l hl).2 zv) with h0 | h1
       . rw[s];cases m<;>simp only[↓reduceIte,ae]
         . rw[q9,h0];left;simp
         . rw[r8,h0,BR];exact f b p
       . rw[s];cases m<;>simp only[↓reduceIte,ae]
         . rw[q9,h1,bo,bn,cm];exact f b p
         . rw[r8,h1,bl,y7 (by rw[bn,cm])];right;left;rfl
     . rcases (u6 _ _).mp ((h.2 l hl).2 zu) with h0 | h1
       . rw[s];cases m<;>simp only[↓reduceIte,ae]
         . rw[q9,h0];left;simp
         . rw[r8,h0,cs];exact f a q
       . rw[s];cases m<;>simp only[↓reduceIte,ae]
         . rw[q9,h1,bn,cm];exact f a q
         . rw[r8,h1,y7 (by rw[bn,cm])];right;left;rfl
    refine ⟨u,un,av,zt,zc,?_,?_⟩
    . intro w hw;simp only[aN] at hw;rcases hw with rfl | hwa | hwb | zj
      . exact za
      . rw[hwa];exact f a q
      . rw[hwb];exact f b p
      . exact f w (zb w zj)
    . have hrel:=(Zf zz zy).2 zs;rw[u7] at zk;omega
 refine ⟨?_,o.1,fun l hl=>⟨(d l hl).1,(d l hl).2.2⟩⟩
 cases z2<;>cases z1
 . refine ⟨o.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=i l hl;exact ⟨(d l hl).1,u',un',av',hun',hr',fun w hw=>hav' w (by simp only[aN] at hw ⊢;tauto),heq'⟩
 . have zx:=m0 e.length ((pz+(a.c&&&b.c)) - nw.c) b.c o.1 h.1
    (fun l hl=>by have:=(d l hl).2.1;have:=(h.2 l hl).1;omega)
   refine ⟨zx.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=i l hl;have zw:=(d l hl).1;have x2:=(d l hl).2.1;have zu:=(h.2 l hl).1;rw[zx.2 l hl];refine ⟨by omega,u',un',av',hun',hr',fun w hw=>hav' w (by simp only[aN] at hw ⊢;tauto),?_⟩
   have zi:h8 (nw::b::r) l=c5 b.c l+h8 (nw::r) l:=by
    simp only[h8,bL,da];omega
   dsimp only at heq' ⊢;rw[zi];omega
 . have zf:=m0 e.length ((pz+(a.c&&&b.c)) - nw.c) a.c o.1 g.1
    (fun l hl=>by have:=(d l hl).2.1;have:=(g.2 l hl).1;omega)
   refine ⟨zf.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=i l hl;have zw:=(d l hl).1;have x2:=(d l hl).2.1;have zv:=(g.2 l hl).1;rw[zf.2 l hl];refine ⟨by omega,u',un',av',hun',hr',fun w hw=>hav' w (by simp only[aN] at hw ⊢;tauto),?_⟩
   have zi:h8 (nw::a::r) l=c5 a.c l+h8 (nw::r) l:=by
    simp only[h8,bL,da];omega
   dsimp only at heq' ⊢;rw[zi];omega
 . have zf:=m0 e.length ((pz+(a.c&&&b.c)) - nw.c) a.c o.1 g.1
    (fun l hl=>by have:=(d l hl).2.1;have:=(g.2 l hl).1;omega)
   have zr:=m0 e.length (((pz+(a.c&&&b.c)) - nw.c) - a.c) b.c zf.1 h.1
    (fun l hl=>by rw[zf.2 l hl];have:=(d l hl).2.1;have:=(g.2 l hl).1;have:=(h.2 l hl).1;omega)
   refine ⟨zr.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=i l hl;have zw:=(d l hl).1;have x2:=(d l hl).2.1;have zv:=(g.2 l hl).1;have zu:=(h.2 l hl).1;rw[zr.2 l hl,zf.2 l hl];refine ⟨by omega,u',un',av',hun',hr',hav',?_⟩
   have zi:h8 (nw::a::b::r) l=c5 a.c l+c5 b.c l+h8 (nw::r) l:=by
    simp only[h8,bL,da];omega
   dsimp only at heq' ⊢;rw[zi];omega
lemma Xj {M:ℕ} {m:ℕ->ad ℕ} {zc:W (ℕ×ℕ)} {d:W (ℕ×ℕ)}
  (y:∀ p ∈ d,p.1&&&M=p.1)
  {k pz:ℕ} {ws r:W I} {a nw:I}
  (zd:d9 M zc d a)
  (za:nw.tt=M^^^a.tt) (ze:nw.c=a.c)
  (z2:nw.tt ∈ g2 M a.tt)
  (v:ws.Perm (a::r))
  (n:q5 m d (k+1) 1 pz ws)
  (i:∀ l < d.length,32<=c5 pz l)
  (o:ac) :
  let z:=pz - a.c
  let pz':=if o then z - a.c else z
  let zh:=if o then nw::a::r else nw::r
  q5 m d k 0 pz' zh /\
  (z < 64^d.length/\∀ l < d.length,c5 z l<=62/\c5 z l=c5 pz l - c5 a.c l):=by
 have g:=n1 zd
 have e:=m0 d.length pz a.c n.1 g.1 (fun l hl=>by
  have:=i l hl;have:=(g.2 l hl).1;omega)
 have h:∀ l (hl:l < d.length),
   let z1:=(d.getD l (0,0)).1;let lb_l:=(d.getD l (0,0)).2
   ∃ u' un':ℕ,∃ av':ad ℕ,
    un'+0<=1 /\
    m9 (e8 z1) (g2 z1) u' un' (m z1) av' /\
    (∀ w ∈ (nw::a::r),j9 z1 av' (w.tt&&&z1)) /\
    c5 (pz - a.c) l+lb_l+h8 (nw::r) l=32+u'+k:=by
  intro l hl
  have zb:d.getD l (0,0) ∈ d:=by
   rw[cw,cx hl];exact cc hl
  obtain ⟨_,u,un,av,hun,t,f,heq⟩:=n.2 l hl;have j:a ∈ ws:=v.mem_iff.mpr (by simp);have s:∀ x ∈ r,x ∈ ws:=fun x hx=>v.mem_iff.mpr (by simp[hx])
  have hsum_ws:h8 ws l=c5 a.c l+h8 r l:=by
   rw[Ei v l];simp only[h8,bL,da]
  have hsum_nwr:h8 (nw::r) l=c5 a.c l+h8 r l:=by
   simp only[h8,bL,da,ze]
  have hca1:=(g.2 l hl).1;have zg:=i l hl;rw[e.2 l hl]
  by_cases hca0:c5 a.c l=0
  . rcases Dp (y _ zb) av (f a j) z2 with q | ⟨a',ha',hz'⟩
    . refine ⟨u+1,un,av,by omega,Dk t,?_,by omega⟩;intro w hw;simp only[aN] at hw;rcases hw with rfl | hwa | z0
      . exact q
      . rw[hwa];exact f a j
      . exact f w (s w z0)
    . refine ⟨u+1,un+1,insert (nw.tt&&&(d.getD l (0,0)).1) av,by omega,Dn t ha' hz',?_,by omega⟩;intro w hw;simp only[aN] at hw;rcases hw with rfl | hwa | z0
      . exact inr (inr (cg _ _))
      . rw[hwa];rcases f a j with h0 | h1 | hm
        . exact inl h0
        . exact inr (inl h1)
        . exact inr (inr (cv hm))
      . rcases f w (s w z0) with h0 | h1 | hm
        . exact inl h0
        . exact inr (inl h1)
        . exact inr (inr (cv hm))
  . have hca1':c5 a.c l=1:=by omega
    have q:j9 (d.getD l (0,0)).1 av (nw.tt&&&(d.getD l (0,0)).1):=by
     rw[za,G3 (y _ zb)];rcases (u6 _ _).mp ((g.2 l hl).2 hca1') with h0 | h1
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
   have hsc:h8 (nw::a::r) l=c5 a.c l+h8 (nw::r) l:=by
    simp only[h8,bL,da];omega
   rw[e.2 l hl] at heq';omega
lemma U7 {M:ℕ} {d u:W (ℕ×ℕ)}
  (i g sz ls pz:ℕ) (e:ac) (l:ℕ->ℕ->W I->ac) (ws:W I)
  (z1:∀ w ∈ ws,d9 M d u w)
  (zb:sz<=g) (ze:e=ble (succ sz) g) :
  ∀ n f,
   ws=f.reverse++n ->
   (v4 M (2^d.length - 1) i g sz ls pz ws n f (a6 f)).any (fun s=>l s.ls s.pz s.ws)=AB ->
    B3 M (2^d.length - 1) i (a6 ws) ls pz e l ws n f=AB:=by
 have z:ble sz g=AB:=ble_eq.mpr zb;intro n;induction n with
 | nil=>intro _ _ h;cases h
 | cons a m ih =>
  intro f y h;simp only[v4,aq,af] at h;change AA (motive:=fun _=>ac) (B3 M (2^d.length - 1) i (a6 ws) ls pz e l ws m (a::f)) AB _=AB;rw[e9,af];rcases h with h1 | h2
  . left;unfold D4 at h1
    cases hp':A0 ls a.tt (xor M a.tt)
    . simp only[hp',aj,↓reduceIte,bc,ae] at h1
    cases hg':beq (land (sub pz a.c) i) i
    . simp only[hp',hg',ai,aj,ae,↓reduceIte,bc] at h1
    cases hf':t0 M (xor M a.tt) ws
    . simp only[hp',hg',hf',ai,aj,ae,↓reduceIte,bc] at h1
    simp only[hp',hg',hf',ai,ae,↓reduceIte,aq,m2,List.any_cons,bc,bq,z,ak,<- ze,m4,af] at h1;simp only[X8,g3,z8,k6,m4]
    have p:beq (lor (c8 AC ws) a.s1) (2^d.length - 1)=AB:=by
     have z0:a ∈ ws:=y ▸ by simp
     have o:=z1 a z0
     have zc:∀ r,d.length<=r->(c8 AC ws|||a.s1).testBit r=AC:=fun r hr=>by
      rw[au,m1,m7 o]
      have h1:ws.any (fun w=>(e7 AC w).testBit r)=AC:=by
       simp only[AQ];intro w hw;change ¬ w.s0.testBit r=AB;rw[n0 (z1 w hw)];simp[show ¬ r < d.length by omega]
      simp[h1,show ¬ r < d.length by omega]
     have k:∀ (x:ℕ),lor (lor (c8 AC f) (c8 AC m)) a.a0=x ->
       (x=2^d.length - 1\/lor x a.s0=2^d.length - 1) ->
       lor (c8 AC ws) a.s1=2^d.length - 1:=by
      intro x hx v;apply aw;intro r;rw[i6,ax]
      by_cases hr:r < d.length
      . simp only[hr,decide_true]
        have t:(x|||a.s0).testBit r=AB:=by
         rcases v with rfl | v
         . rw[au,ax];simp[hr]
         . rw[<- i6,v,ax];simp[hr]
        rw[<- hx] at t
        have q:c8 AC ws|||a.s1=((c8 AC f|||c8 AC m)|||a.a0)|||a.s0:=by
         rw[y,y8,W1,o2,<- Zk o];apply aw;intro j;simp only[au,e7]
         cases (c8 AC f).testBit j<;>cases (c8 AC m).testBit j<;>cases a.s0.testBit j<;>cases a.a0.testBit j<;>rfl
        rw[q];exact t
      . simp only[hr,decide_false];exact zc r (cy hr)
     apply beq_eq.mpr;rcases h1 with hd | hk
     . have hb:=(ag.mp hd).1;exact k _ rfl (inl (beq_eq.mp hb))
     . have hb:=(ag.mp (ag.mp hk).1).2;exact k _ rfl (inr (beq_eq.mp hb))
    simp only[p,hp',hg',hf',↓reduceIte];rw[af];rcases h1 with hd | hk
    . left;obtain ⟨hb,hn⟩:=ag.mp hd;simp only[hb,hn,↓reduceIte]
    . right;obtain ⟨h1',hn⟩:=ag.mp hk;obtain ⟨h2',zd⟩:=ag.mp h1';obtain ⟨ha,z2⟩:=ag.mp h2';simp only[ha,z2,zd,hn,↓reduceIte]
  . right
    have za:a6 (a::f)=lor (a6 f) a.s0:=by
     change a.s0|||a6 f=a6 f|||a.s0;exact bl _ _
    rw[<- za] at h2;exact ih (a::f) (by simpa[be,bd] using y) h2
lemma K9 {L pz δ c:ℕ}
  (n:pz < 64^L) (j:∀ l < L,32<=c5 pz l)
  (hδ_lt:δ < 64^L) (hδ_le:∀ l < L,c5 δ l<=1)
  (k:c < 64^L) (m:∀ l < L,c5 c l<=1)
  (h1:beq (land (sub pz δ) (f7 L)) (f7 L)=AB)
  (h2:beq (land (sub (sub pz δ) c) (f7 L)) (f7 L)=AB) :
  beq (land (sub pz c) (f7 L)) (f7 L)=AB:=by
 have d:=m0 L pz δ n hδ_lt (fun l hl=>by have:=j l hl;have:=hδ_le l hl;omega)
 have i:∀ l < L,32<=c5 (pz - δ) l :=
  (u5 L (pz - δ) d.1).mp (by simpa[i1,beq_eq] using h1)
 have f:=m0 L (pz - δ) c d.1 k (fun l hl=>by have:=i l hl;have:=m l hl;omega)
 have g:∀ l < L,32<=c5 (pz - δ - c) l :=
  (u5 L (pz - δ - c) f.1).mp (by simpa[i1,beq_eq] using h2)
 have e:=m0 L pz c n k (fun l hl=>by have:=j l hl;have:=m l hl;omega)
 exact beq_eq.mpr ((u5 L (pz - c) e.1).mpr fun l hl=>by
  have hA:=d.2 l hl;have hB:=f.2 l hl;have hC:=e.2 l hl;have hG:=g l hl;omega)
lemma Dr {L x1 y1 x2 y2:ℕ}
  (h:x1 < 64^L/\∀ l < L,c5 x1 l<=1)
  (f:y1 < 64^L/\∀ l < L,c5 y1 l<=1)
  (g:x2 < 64^L/\∀ l < L,c5 x2 l<=1)
  (e:y2 < 64^L/\∀ l < L,c5 y2 l<=1) :
  lor (land x1 y1) (land x2 y2) < 64^L /\
  ∀ l < L,c5 (lor (land x1 y1) (land x2 y2)) l<=1:=by
 have d:∀ a b:ℕ,a < 64^L->b < 64^L->(a&&&b) < 64^L/\(a|||b) < 64^L:=by
  intro a b ha hb;have i:(64:ℕ)^L=2^(6*L):=by rw[BQ]
  rw[i] at ha hb ⊢;constructor
  . exact Nat.and_lt_two_pow a hb
  . exact Nat.or_lt_two_pow ha hb
 have h1:=(d x1 y1 h.1 f.1).1;have h2:=(d x2 y2 g.1 e.1).1;refine ⟨(d _ _ h1 h2).2,fun l hl=>?_⟩;simp only[i6,i1,p0,u7];have a1:=h.2 l hl;have b1:=f.2 l hl;have a2:=g.2 l hl;have b2:=e.2 l hl
 have:∀ p q r s:ℕ,p<=1->q<=1->r<=1->s<=1->((p&&&q)|||(r&&&s))<=1:=by
  intro p q r s hp hq hr hs
  interval_cases p<;>interval_cases q<;>interval_cases r<;>interval_cases s<;>decide
 exact this _ _ _ _ a1 b1 a2 b2
lemma N9 {M:ℕ} {e d:W (ℕ×ℕ)} {w:I} (hw:d9 M e d w) :
  w.nc < 64^d.length/\∀ l < d.length,c5 w.nc l<=1:=by
 have hc:=n1 hw;have h1:n6 d.length < 64^d.length:=V5 d.length;have f:(64:ℕ)^d.length=2^(6*d.length):=by rw[BQ]
 rw[hw.hnc];refine ⟨by rw[f];exact Nat.xor_lt_two_pow (f ▸ h1) (f ▸ hc.1),fun l hl=>?_⟩;rw[G8,F5 d.length l hl];have hcl:=(hc.2 l hl).1
 interval_cases c5 w.c l<;>decide
lemma Dh {M:ℕ} {e j:W (ℕ×ℕ)} {ws:W I} {a b:I} (f:ac)
  (k:∀ w ∈ ws,d9 M e j w) (ha:a ∈ ws) (hb:b ∈ ws)
  (h:lor (a6 ws) (land (if f then lor a.lo b.lo else land a.lo b.lo)
   (xor (if f then lor a.lo b.lo else land a.lo b.lo)
        (if f then lor a.hi b.hi else land a.hi b.hi)))=2^e.length - 1) :
  a6 ws=2^e.length - 1:=by
 apply aw;intro r;have ha':=k a ha;have hb':=k b hb;have g:=congrArg (fun x=>x.testBit r) h;rw[i6,i1,r3,au,ar,ay] at g;rw[<- g]
 cases d:(a6 ws).testBit r
 . simp only[ao]
   have m:a.s0.testBit r=AC:=by
    by_contra h1;have ht:a.s0.testBit r=AB:=by cases h2:a.s0.testBit r<;>simp_all
    have i:(a6 ws).testBit r=AB:=by
     rw[m4,m1,bz];exact ⟨a,ha,ht⟩
    rw[i] at d;cases d
   have l:b.s0.testBit r=AC:=by
    by_contra h1;have ht:b.s0.testBit r=AB:=by cases h2:b.s0.testBit r<;>simp_all
    have i:(a6 ws).testBit r=AB:=by
     rw[m4,m1,bz];exact ⟨b,hb,ht⟩
    rw[i] at d;cases d
   rw[ha'.hs0,ha'.hs1,ar,ay] at m;rw[hb'.hs0,hb'.hs1,ar,ay] at l
   cases f<;>simp only[ae,↓reduceIte,i1,i6,ar,au] <;>
   cases hal:a.lo.testBit r<;>cases hah:a.hi.testBit r<;>cases hbl:b.lo.testBit r<;>cases hbh:b.hi.testBit r<;>simp_all
 . simp
lemma Zd {M:ℕ} {d e:W (ℕ×ℕ)} {a b:I}
  (ha:d9 M d e a) (hb:d9 M d e b) (f:ac) (r:ℕ) :
  (let g:=if f then lor a.lo b.lo else land a.lo b.lo
   let h:=if f then lor a.hi b.hi else land a.hi b.hi
   land g (xor g h)).testBit r=AB->a.s0.testBit r=AB\/b.s0.testBit r=AB:=by
 cases f <;>
  simp only[ae,↓reduceIte,ha.hs0,ha.hs1,hb.hs0,hb.hs1,
   i1,i6,r3,ar,au,ay] <;>
  cases a.lo.testBit r<;>cases a.hi.testBit r<;>cases b.lo.testBit r<;>cases b.hi.testBit r<;>simp
lemma Ze {M:ℕ} {d e:W (ℕ×ℕ)} {a b:I}
  (ha:d9 M d e a) (hb:d9 M d e b) (f:ac) (r:ℕ) :
  (let g:=if f then lor a.lo b.lo else land a.lo b.lo
   let h:=if f then lor a.hi b.hi else land a.hi b.hi
   xor g h).testBit r=AB->a.s1.testBit r=AB\/b.s1.testBit r=AB:=by
 cases f <;>
  simp only[ae,↓reduceIte,ha.hs1,hb.hs1,
   i1,i6,r3,ar,au,ay] <;>
  cases a.lo.testBit r<;>cases a.hi.testBit r<;>cases b.lo.testBit r<;>cases b.hi.testBit r<;>simp
lemma M6 {ws e f d:W I} {a b w:I}
  (g:ws=e.reverse++a::(f.reverse++b::d)) (h:w ∈ e5 e f d):w ∈ ws:=by
 rw[g];unfold e5 at h;simp only[bp,List.mem_reverse] at h ⊢;rcases h with h | h | h<;>simp[h]
lemma L4 {M:ℕ} {d f:W (ℕ×ℕ)} {guard:ℕ} {ws i j h:W I} {a b k:I} {isOr:ac}
  (l:∀ w ∈ ws,d9 M d f w) (g:ws=i.reverse++a::(j.reverse++b::h))
  (hk:k=a\/k=b)
  (o:c8 AC (e0 guard isOr a b::k::e5 i j h)=2^d.length - 1) :
  a6 ws=2^d.length - 1:=by
 rw[m4];have ha:d9 M d f a:=l a (g ▸ by simp)
 have hb:d9 M d f b:=l b (g ▸ by simp)
 apply aw;intro r;rw[ax,m1]
 by_cases hr:r < d.length
 . simp only[hr,decide_true,bz]
   have n:(c8 AC (e0 guard isOr a b::k::e5 i j h)).testBit r=AB:=by
    rw[o,ax];simp[hr]
   rw[m1,bz] at n;rcases n with ⟨w,m,e⟩;simp only[aN] at m;rcases m with rfl | rfl | p
   . rcases Zd ha hb isOr r e with ha' | hb'
     . exact ⟨a,g ▸ by simp,ha'⟩
     . exact ⟨b,g ▸ by simp,hb'⟩
   . rcases hk with rfl | rfl
     . exact ⟨w,g ▸ by simp,e⟩
     . exact ⟨w,g ▸ by simp,e⟩
   . exact ⟨w,M6 g p,e⟩
 . simp only[hr,decide_false,AQ];intro w hw;change ¬ w.s0.testBit r=AB;rw[n0 (l w hw)];simp[hr]
lemma Wz (ws:W I) (r:ℕ) :
  (e4 ws).testBit r=AB <->
   ∃ l1 w1 l2 w2 l3,ws=l1++w1::l2++w2::l3/\w1.s1.testBit r=AB/\w2.s1.testBit r=AB:=by
 induction ws with
 | nil =>
  simp only[e4,cp,ae,false_iff,not_exists];intro l1 w1 l2 w2 l3 ⟨h,_⟩;cases l1<;>cases h
 | cons w tl ih =>
  simp only[e4,au,ar,af,ah,W7,bz,ih];constructor
  . rintro (⟨hw,⟨w2,f,e⟩⟩ | ⟨l1,w1,l2,w2,l3,g,h1,h2⟩)
    . obtain ⟨l2,l3,rfl⟩:=AZ f;exact ⟨[],w,l2,w2,l3,by simp,hw,e⟩
    . exact ⟨w::l1,w1,l2,w2,l3,by simp[g],h1,h2⟩
  . rintro ⟨l1,w1,l2,w2,l3,d,h1,h2⟩
    cases l1 with
    | nil =>
     simp only[cq] at d;rcases d with ⟨rfl,rfl⟩;left;exact ⟨h1,⟨w2,by simp,h2⟩⟩
    | cons x l1' =>
     simp only[ci,List.cons.injEq] at d;rcases d with ⟨rfl,rfl⟩;right;exact ⟨l1',w1,l2,w2,l3,rfl,h1,h2⟩
lemma C3 {M:ℕ} {e q:W (ℕ×ℕ)} {n:ℕ}
  {ws k l d:W I} {a b i w:I} {p:ac}
  (zt:(ws.map I.tt).Nodup) (zh:∀ u ∈ ws,d9 M e q u)
  (z:ws=k.reverse++a::(l.reverse++b::d))
  (zj:i=a\/i=b) (t:w ∈ e5 k l d)
  (v:m6 ((2^e.length - 1)^^^e4 ws) w=AC) :
  l5 (2^e.length - 1) (e0 n p a b::i::e5 k l d)=AC:=by
 set o:=2^e.length - 1
 have ha:d9 M e q a:=zh a (z ▸ by simp)
 have hb:d9 M e q b:=zh b (z ▸ by simp)
 have zc:w ∈ ws:=M6 z t;have s:d9 M e q w:=zh w zc
 have j:(a::b::e5 k l d).map I.tt |>.Nodup:=by
  have hp:List.Perm (a::b::e5 k l d) ws:=by
   rw[z];unfold e5;have h1:List.Perm (k.reverse++a::(l.reverse++b::d)) (a::(k.reverse++(l.reverse++b::d))):=BH
   have h2:List.Perm (k.reverse++(l.reverse++b::d)) (b::(k.reverse++(l.reverse++d))):=by
    rw[<- bd];exact List.perm_middle.trans (by simp)
   exact (h1.trans (List.Perm.cons a h2)).symm
  exact (hp.map I.tt).nodup_iff.mpr zt
 have zo:w.tt≠a.tt:=fun zk=>(bf.mp j).1 (zk ▸ az.mpr ⟨w,ch _ t,rfl⟩);have zn:w.tt≠b.tt:=fun zk=>(bf.mp (bf.mp j).2).1 (zk ▸ az.mpr ⟨w,t,rfl⟩);have z1:(e5 k l d).map I.tt |>.Nodup:=(bf.mp (bf.mp j).2).2
 set g:=e0 n p a b::i::e5 k l d
 have za:∀ r,w.s1.testBit r=AB->(e4 ws).testBit r=AC->(e4 g).testBit r=AC:=by
  intro r z2 zi;by_contra htrue;have ht:(e4 g).testBit r=AB:=by cases h:(e4 g).testBit r<;>simp_all
  rw[Wz] at ht;have x:∀ u ∈ ws,u.s1.testBit r=AB->u=w:=fun u hu zq=>F6 ws r zi u hu w zc zq z2;have ha0:a.s1.testBit r=AC:=by cases h:a.s1.testBit r with | false=>rfl | true=>exact absurd (congrArg I.tt (x a (z ▸ by simp) h)).symm zo
  have hb0:b.s1.testBit r=AC:=by cases h:b.s1.testBit r with | false=>rfl | true=>exact absurd (congrArg I.tt (x b (z ▸ by simp) h)).symm zn
  have zl:(e0 n p a b).s1.testBit r=AC:=by
   cases h:(e0 n p a b).s1.testBit r with
   | false=>rfl
   | true=>rcases Ze ha hb p r h with ha' | hb'<;>simp_all
  have zw:i.s1.testBit r=AC:=by rcases zj with rfl | rfl<;>assumption
  rcases ht with ⟨l1,u1,l2,u2,l3,y,zd,zr⟩
  have ze:∃ l1',l1=e0 n p a b::i::l1':=by
   cases l1 with
   | nil=>simp only[g,cq] at y;rw[<- (List.cons.inj y).1,zl] at zd;cases zd
   | cons x1 l1a =>
    cases l1a with
    | nil=>simp only[g,ci,cq] at y;rw[<- (List.cons.inj (List.cons.inj y).2).1,zw] at zd;cases zd
    | cons x2 l1'=>simp only[g,ci] at y;exact ⟨l1',by rw[(List.cons.inj y).1,(List.cons.inj (List.cons.inj y).2).1]⟩
  rcases ze with ⟨l1',rfl⟩;simp only[g,ci,List.cons.injEq] at y;have z0:e5 k l d=l1'++u1::l2++u2::l3:=y.2.2;have zy:u1=w:=x u1 (M6 z (z0 ▸ by simp)) zd
  have zx:u2=w:=x u2 (M6 z (z0 ▸ by simp)) zr
  subst zy;subst zx;rw[z0] at z1;simp only[bd,AY,bL,List.nodup_append,bf,bp,aN] at z1;exact z1.2.1.2.2 _ (inl rfl) _ (inl rfl) rfl
 have zb:m6 (o^^^e4 g) w=AC:=by
  unfold m6 at v ⊢;simp only[Bool.or_eq_false_iff] at v ⊢
  have m:∀ f:ℕ,(∀ r,f.testBit r=AB->w.s1.testBit r=AB) ->
    beq (land (o^^^e4 ws) f) 0=AC->beq (land (o^^^e4 g) f) 0=AC:=by
   intro f zu zm;have zs:land (o^^^e4 ws) f≠0:=fun hz=>by rw[beq_eq.mpr hz] at zm;cases zm
   by_contra htr;have hz':land (o^^^e4 g) f=0:=beq_eq.mp (by cases h:beq (land (o^^^e4 g) f) 0<;>simp_all);apply zs;apply aw;intro r;rw[cp,i1,ar]
   cases hm:f.testBit r
   . simp
   . simp only[ap];have z2:=zu r hm;have zv:r < e.length:=by have hs:=m7 s r;rw[z2] at hs;by_contra hge;simp[hge] at hs
     have zg:o.testBit r=AB:=by simp[o,zv]
     have h0':((o^^^e4 g)&&&f).testBit r=AC:=by rw[<- i1,hz',cp]
     rw[ar,hm,ap,ay,zg] at h0'
     cases hd:(e4 ws).testBit r
     . rw[za r z2 hd] at h0';cases h0'
     . rw[ay,zg,hd];rfl
  refine ⟨m w.s0 (fun r hr=>?_) v.1,m w.a0 (fun r hr=>?_) v.2⟩
  . rw[s.hs0,ar,ah] at hr;exact hr.2
  . rw[s.ha0,s.hs0,ay,ar] at hr
    cases zp:w.s1.testBit r<;>simp[zp] at hr;rfl
 rw[G6]
 have zf:g.all (m6 (o^^^e4 g))=AC:=by
  rw[List.all_eq_false];exact ⟨w,ch _ (ch _ t),by simp[zb]⟩
 simp[zf]
lemma C8 {ws e f d:W I} {a b w:I}
  (g:ws=e.reverse++a::(f.reverse++b::d))
  (hw:w ∈ ws) (j:w.tt≠a.tt) (i:w.tt≠b.tt):w ∈ e5 e f d:=by
 rw[g] at hw;unfold e5;simp only[bp,aN] at hw ⊢;rcases hw with h | rfl | h | rfl | h
 . exact inl h
 . exact absurd rfl j
 . exact inr (inl h)
 . exact absurd rfl i
 . exact inr (inr h)
lemma Dd {ws:W I} (d:(ws.map I.tt).Nodup)
  {x y:I} (hx:x ∈ ws) (hy:y ∈ ws) (e:x.tt=y.tt):x=y:=by
 induction ws with
 | nil=>cases hx
 | cons z zs ih =>
  simp only[bL,bf,az] at d;rcases aN.mp hx with rfl | hx'<;>rcases aN.mp hy with rfl | hy'
  . rfl
  . exact absurd ⟨y,hy',e.symm⟩ d.1
  . exact absurd ⟨x,hx',e⟩ d.1
  . exact ih d.2 hx' hy'
lemma Yg {ws l n j:W I} {a b u1 u2:I}
  (g:(ws.map I.tt).Nodup) (h:ws=l.reverse++a::(n.reverse++b::j))
  (P:I->ac) (hf:ws.filter P=[u1,u2]) (o:¬ (a.tt=u1.tt/\b.tt=u2.tt)) :
  ∃ w ∈ e5 l n j,P w=AB:=by
 have e:u1 ∈ ws.filter P:=by rw[hf];simp
 have d:u2 ∈ ws.filter P:=by rw[hf];simp
 by_cases h1:u1.tt≠a.tt/\u1.tt≠b.tt
 . exact ⟨u1,C8 h (ca.mp e).1 h1.1 h1.2,(ca.mp e).2⟩
 by_cases h2:u2.tt≠a.tt/\u2.tt≠b.tt
 . exact ⟨u2,C8 h (ca.mp d).1 h2.1 h2.2,(ca.mp d).2⟩
 exfalso;have f:((ws.filter P).map I.tt).Nodup:=g.sublist (List.filter_sublist.map I.tt);rw[hf] at f;have k:u1.tt≠u2.tt:=by simp only[bL,List.map_nil,bf,BO] at f;exact f.1
 have h1':u1.tt=a.tt\/u1.tt=b.tt:=by by_cases ha:u1.tt=a.tt;exact inl ha;right;by_contra hb;exact h1 ⟨ha,hb⟩
 have h2':u2.tt=a.tt\/u2.tt=b.tt:=by by_cases ha:u2.tt=a.tt;exact inl ha;right;by_contra hb;exact h2 ⟨ha,hb⟩
 rcases h1' with h1a | m<;>rcases h2' with q | h2b
 . exact k (h1a.trans q.symm)
 . exact o ⟨h1a.symm,h2b.symm⟩
 . rw[h] at hf g
   have i:a.tt≠b.tt:=by
    rw[AY,bL,AY,bL] at g;exact fun he=>(bf.mp (List.nodup_append.mp g).2.1).1 (by simp[he])
   have s:P a=AB:=by rw[<- Dd g (h ▸ (ca.mp d).1) (by simp) q];exact (ca.mp d).2
   have r:P b=AB:=by rw[<- Dd g (h ▸ (ca.mp e).1) (by simp) m];exact (ca.mp e).2
   simp only[List.filter_append,BG,s,r,↓reduceIte] at hf
   cases hp:l.reverse.filter P with
   | nil=>rw[hp,cq] at hf;exact i ((List.cons.inj hf).1 ▸ m)
   | cons x xs=>rw[hp,ci] at hf;have p:=congrArg List.length hf;simp at p;omega
 . exact k (m.trans h2b.symm)
lemma Yf {ws k l i:W I} {a b u1 u2 u3:I} {us:W I}
  (m:(ws.map I.tt).Nodup) (j:ws=k.reverse++a::(l.reverse++b::i))
  (P:I->ac) (hf:ws.filter P=u1::u2::u3::us) :
  ∃ w ∈ e5 k l i,P w=AB:=by
 have d:((ws.filter P).map I.tt).Nodup:=m.sublist (List.filter_sublist.map I.tt);rw[hf] at d;simp only[bL,bf,aN,not_or] at d;have g:u1 ∈ ws.filter P:=by rw[hf];simp
 have f:u2 ∈ ws.filter P:=by rw[hf];simp
 have e:u3 ∈ ws.filter P:=by rw[hf];simp
 by_cases c1:u1.tt≠a.tt/\u1.tt≠b.tt
 . exact ⟨u1,C8 j (ca.mp g).1 c1.1 c1.2,(ca.mp g).2⟩
 by_cases c2:u2.tt≠a.tt/\u2.tt≠b.tt
 . exact ⟨u2,C8 j (ca.mp f).1 c2.1 c2.2,(ca.mp f).2⟩
 by_cases c3:u3.tt≠a.tt/\u3.tt≠b.tt
 . exact ⟨u3,C8 j (ca.mp e).1 c3.1 c3.2,(ca.mp e).2⟩
 exfalso;have e1:u1.tt=a.tt\/u1.tt=b.tt:=by by_cases h:u1.tt=a.tt;exact inl h;right;by_contra h';exact c1 ⟨h,h'⟩
 have e2:u2.tt=a.tt\/u2.tt=b.tt:=by by_cases h:u2.tt=a.tt;exact inl h;right;by_contra h';exact c2 ⟨h,h'⟩
 have e3:u3.tt=a.tt\/u3.tt=b.tt:=by by_cases h:u3.tt=a.tt;exact inl h;right;by_contra h';exact c3 ⟨h,h'⟩
 rcases e1 with h1 | h1<;>rcases e2 with h2 | h2<;>rcases e3 with h3 | h3 <;>
  first | exact d.1.1 (h1.trans h2.symm) | exact d.1.2.1 (h1.trans h3.symm) | exact d.2.1.1 (h2.trans h3.symm)
lemma Zi {M:ℕ} {zd n:W (ℕ×ℕ)} (j sz ls pz:ℕ)
  (t:ℕ->ℕ->W I->ac) (ws:W I)
  (ze:(ws.map I.tt).Nodup) (za:∀ w ∈ ws,d9 M zd n w)
  (z0:pz < 64^n.length) (zf:∀ l < n.length,32<=c5 pz l)
  (xk:succ sz=j) :
  (i4 M (2^zd.length - 1) (f7 n.length) AB j sz ls pz ws ws [] 0).any (fun s=>t s.ls s.pz s.ws)=AB ->
   E1 M (2^zd.length - 1) (f7 n.length) (shiftRight (f7 n.length) 5) (a6 ws) ls pz t ws (f5 (fun _=>AC) ws)=AB:=by
 let e:=f7 n.length;let k:=2^zd.length - 1;let ck (w:I):=beq (land (sub pz w.c) e) e;have x2:ble (sub sz 1) j=AB:=ble_eq.mpr (by change sz - 1<=j;omega);have x1:ble sz j=AB:=ble_eq.mpr (by omega);have zz:ble (succ sz) j=AB:=ble_eq.mpr (by omega);have xc:beq sz j=AC:=by cases h:beq sz j with | false=>rfl | true=>have:=beq_eq.mp h;omega
 have xb:beq (succ sz) j=AB:=beq_eq.mpr xk;have xa:beq (succ (succ sz)) j=AC:=by cases h:beq (succ (succ sz)) j with | false=>rfl | true=>have:=beq_eq.mp h;omega
 have zu:∀ (ck':I->ac) (m:ac) (f:I->I->ac) a b g i d,
   ws=g.reverse++a::(i.reverse++b::d) ->
   ((l5 k (e0 e m a b::a::e5 g i d)=AB \/
    l5 k (e0 e m a b::b::e5 g i d)=AB)->f a b=AB) ->
   (k4 M k e AB j sz ls pz ws a b a.s1 b.s1 (lor (b5 g) (b5 i)) (e5 g i d) d m).any (fun s=>t s.ls s.pz s.ws)=AB ->
   i3 ls a.tt b.tt (if m then lor a.tt b.tt else land a.tt b.tt)=AB /\
   (if m then o7 M k e (shiftRight e 5) pz (beq (a6 ws) k) t ws
    a (f a b&&ck a) b (f a b&&ck b)
    (lor (b5 g) (b5 i)) (b5 d) g i (f5 ck' d) (lor a.tt b.tt)
    else o6 k e (shiftRight e 5) pz (beq (a6 ws) k) t ws
    a (f a b&&ck a) b (f a b&&ck b)
    (lor (b5 g) (b5 i)) (b5 d) g i (f5 ck' d) (land a.tt b.tt))=AB:=by
  intro ck' m f a b g i d o zk h;have zn:a ∈ ws:=o ▸ by simp
  have zm:b ∈ ws:=o ▸ by simp
  have q:=za a zn;have p:=za b zm;have z2:a.c < 64^n.length/\∀ l < n.length,c5 a.c l<=1:=⟨(n1 q).1,fun l hl=>((n1 q).2 l hl).1⟩;have z1:b.c < 64^n.length/\∀ l < n.length,c5 b.c l<=1:=⟨(n1 p).1,fun l hl=>((n1 p).2 l hl).1⟩;have hδ_and:=Dr ⟨q.ha.1,fun l hl=>(q.ha.2 l hl).1⟩ (N9 p) ⟨p.ha.1,fun l hl=>(p.ha.2 l hl).1⟩ (N9 q);have hδ_or:=Dr ⟨q.hb.1,fun l hl=>(q.hb.2 l hl).1⟩ (N9 p) ⟨p.hb.1,fun l hl=>(p.hb.2 l hl).1⟩ (N9 q)
  cases m<;>(
   unfold k4 at h
   simp only[ae,↓reduceIte,x2,x1,zz,xc,xb,xa,
    aj,ak,an,ao,ap,j7] at h
   first
   | (
    cases u:i3 ls a.tt b.tt (land a.tt b.tt)
    . rw[u] at h;simp at h
    cases z:beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) e) e
    . rw[u,z] at h;simp at h
    cases hf:n2 (land a.tt b.tt) ws
    . rw[u,z,hf] at h;simp at h
    simp only[u,z,hf,ai,ae,↓reduceIte,aq,m2,m3,af] at h)
   | (
    cases u:i3 ls a.tt b.tt (lor a.tt b.tt)
    . rw[u] at h;simp at h
    cases z:beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) e) e
    . rw[u,z] at h;simp at h
    cases hf:n3 M (lor a.tt b.tt) ws
    . rw[u,z,hf] at h;simp at h
    simp only[u,z,hf,ai,ae,↓reduceIte,aq,m2,m3,af] at h)
   refine ⟨u,?_⟩;simp only[o6,o7,ae,↓reduceIte];apply g0 z;rw[e9,e9,e9,af,af,af];rcases h with ((h1 | h2) | h3) | h4
   . left;obtain ⟨hb,hn⟩:=ag.mp h1;simp only[<- j7] at hb;apply g0 hb
     first | unfold G9 | unfold H2
     apply g0 hf;(first | unfold j0 | unfold j1);simp only[k6,m5];exact hn
   . right;left;obtain ⟨h1',h2'⟩:=ag.mp h2;obtain ⟨h1'',zq⟩:=ag.mp h1';obtain ⟨zx,hb⟩:=ag.mp h1'';obtain ⟨zg,hn⟩:=ag.mp h2';have xg:f a b=AB:=zk (inl (by simpa[e0] using zg))
     have xm:ck a=AB:=by
      first
      | exact K9 z0 zf hδ_and.1 hδ_and.2 z2.1 z2.2 z zx
      | exact K9 z0 zf hδ_or.1 hδ_or.2 z2.1 z2.2 z zx
     apply g0 (by simp[xg,xm]);simp only[<- j7] at hb;apply g0 hb
     first | unfold B1 | unfold B2
     apply g0 zx;simp only[<- j7] at zq;apply g0 zq
     first
     | (have hd:=y5 k (e0 e AC a b) a g i (f5 ck' d);simp only[e0,ae,↓reduceIte,m5] at hd;rw[<- hd] at zg)
     | (have hd:=y5 k (e0 e AB a b) a g i (f5 ck' d);simp only[e0,↓reduceIte,m5] at hd;rw[<- hd] at zg)
     apply g0 zg;apply g0 hf;(first | unfold j0 | unfold j1);simp only[k6,m5];exact hn
   . right;right;left;obtain ⟨h1',h2'⟩:=ag.mp h3;obtain ⟨h1'',zq⟩:=ag.mp h1';obtain ⟨zv,hb⟩:=ag.mp h1'';obtain ⟨zg,hn⟩:=ag.mp h2';have xg:f a b=AB:=zk (inr (by simpa[e0] using zg))
     have xl:ck b=AB:=by
      first
      | exact K9 z0 zf hδ_and.1 hδ_and.2 z1.1 z1.2 z zv
      | exact K9 z0 zf hδ_or.1 hδ_or.2 z1.1 z1.2 z zv
     apply g0 (by simp[xg,xl]);simp only[<- j7] at hb;apply g0 hb
     first | unfold B1 | unfold B2
     apply g0 zv;simp only[<- j7] at zq;apply g0 zq
     first
     | (have hd:=y5 k (e0 e AC a b) b g i (f5 ck' d);simp only[e0,ae,↓reduceIte,m5] at hd;rw[<- hd] at zg)
     | (have hd:=y5 k (e0 e AB a b) b g i (f5 ck' d);simp only[e0,↓reduceIte,m5] at hd;rw[<- hd] at zg)
     apply g0 zg;apply g0 hf;(first | unfold j0 | unfold j1);simp only[k6,m5];exact hn
   . right;right;right;obtain ⟨zw,h2'⟩:=ag.mp h4;obtain ⟨zl,hn⟩:=ag.mp h2'
     first
     | (have hc:=(L3 (e0 e AC a b) a b g i d).symm;simp only[e0,ae,↓reduceIte] at hc;rw[<- o] at hc;rw[<- hc] at zl;have y:=Dh AC za zn zm (beq_eq.mp zl);have zo:beq (a6 ws) k=AB:=beq_eq.mpr y;apply g0 zo;unfold W5;apply g0 zw;rw[y] at zl;apply g0 zl)
     | (have hc:=(L3 (e0 e AB a b) a b g i d).symm;simp only[e0,↓reduceIte] at hc;rw[<- o] at hc;rw[<- hc] at zl;have y:=Dh AB za zn zm (beq_eq.mp zl);have zo:beq (a6 ws) k=AB:=beq_eq.mpr y;apply g0 zo;unfold W8;apply g0 zw;rw[y] at zl;apply g0 zl)
     apply g0 hf;(first | unfold j0 | unfold j1);simp only[k6,m5];exact hn)
 have r:∀ (ck':I->ac) (f:I->I->ac)
   (fA fO:I->ac->I->ac->ℕ->ℕ->W I->W I->d7->ℕ->ac),
   (∀ m a b g i d,ws=g.reverse++a::(i.reverse++b::d) ->
    (l5 k (e0 e m a b::a::e5 g i d)=AB \/
     l5 k (e0 e m a b::b::e5 g i d)=AB)->f a b=AB) ->
   (∀ a b zc x g i d tt,o6 k e (shiftRight e 5) pz (beq (a6 ws) k) t ws a (f a b&&ck a) b (f a b&&ck b) zc x g i d tt=AB->fA a (ck' a) b (ck' b) zc x g i d tt=AB) ->
   (∀ a b zc x g i d tt,o7 M k e (shiftRight e 5) pz (beq (a6 ws) k) t ws a (f a b&&ck a) b (f a b&&ck b) zc x g i d tt=AB->fO a (ck' a) b (ck' b) zc x g i d tt=AB) ->
   (i4 M k e AB j sz ls pz ws ws [] 0).any (fun s=>t s.ls s.pz s.ws)=AB ->
   w5 ls fA fO (f5 ck' ws)=AB:=by
  intro ck' f fA fO zk xo xn v
  rw[M1 ck' ls fA fO
   (fun a b zc x _ _ g i d tt=>fA a (ck' a) b (ck' b) zc x g i (f5 ck' (l7 d)) tt)
   (fun a b zc x _ _ g i d tt=>fO a (ck' a) b (ck' b) zc x g i (f5 ck' (l7 d)) tt)
   (fun _ _ _ _ _ _ _=>by simp only[j2])
   (fun _ _ _ _ _ _ _=>by simp only[j2]) ws]
  exact L9 M k e j sz ls pz t ws ze _ _
   (fun a b g i d o h=>by have ⟨hp,hd⟩:=zu ck' AC f a b g i d o (zk AC a b g i d o) h;exact ⟨hp,by simpa only[j2,ae,↓reduceIte] using xo a b _ _ g i _ _ (by simpa only[ae,↓reduceIte] using hd)⟩)
   (fun a b g i d o h=>by have ⟨hp,hd⟩:=zu ck' AB f a b g i d o (zk AB a b g i d o) h;exact ⟨hp,by simpa only[j2,↓reduceIte] using xn a b _ _ g i _ _ (by simpa only[↓reduceIte] using hd)⟩) v
 intro v;change E1 M k e (shiftRight e 5) (a6 ws) ls pz t ws (f5 (fun _=>AC) ws)=AB;unfold E1
 cases zb:beq (a6 ws) k
 . rw[u8];simp only[BR,Nat.zero_and,r3];rw[Eh]
   cases hf:ws.filter (fun w=>!m6 (k^^^e4 ws) w) with
   | nil =>
    rw[N7];exact r ck (fun _ _=>AB) _ _ (fun _ _ _ _ _ _ _ _=>rfl) (fun _ _ _ _ _ _ _ _=>by rw[zb];simp only[ak,D1];exact id) (fun _ _ _ _ _ _ _ _=>by rw[zb];simp only[ak,D3];exact id) v
   | cons u1 xj =>
    cases xj with
    | nil =>
     have xf:∀ m a b g i d,ws=g.reverse++a::(i.reverse++b::d) ->
       (l5 k (e0 e m a b::a::e5 g i d)=AB \/
        l5 k (e0 e m a b::b::e5 g i d)=AB)->(beq a.tt u1.tt||beq b.tt u1.tt)=AB:=by
      intro m a b g i d o hd;rw[af,beq_eq,beq_eq];by_contra zy;push Not at zy;have zt:u1 ∈ ws.filter (fun w=>!m6 (k^^^e4 ws) w):=by rw[hf];simp
      have zs:=C8 o (ca.mp zt).1 zy.1.symm zy.2.symm;have zr:m6 (k^^^e4 ws) u1=AC:=by simpa using (ca.mp zt).2
      rcases hd with hda | zj
      . rw[C3 ze za o (inl rfl) zs zr] at hda;cases hda
      . rw[C3 ze za o (inr rfl) zs zr] at zj;cases zj
     exact r (fun _=>AC) (fun a b=>beq a.tt u1.tt||beq b.tt u1.tt) _ _ xf
      (fun a b _ _ _ _ _ _=>by rw[zb];cases beq a.tt u1.tt<;>cases beq b.tt u1.tt<;>simp only[ao,an,al,ak,D1,A7];all_goals exact id)
      (fun a b _ _ _ _ _ _=>by rw[zb];cases beq a.tt u1.tt<;>cases beq b.tt u1.tt<;>simp only[ao,an,al,ak,D3,A8];all_goals exact id) v
    | cons u2 xi =>
     cases xi with
     | nil =>
      have xe:∀ m a b g i d,ws=g.reverse++a::(i.reverse++b::d) ->
        (l5 k (e0 e m a b::a::e5 g i d)=AB \/
         l5 k (e0 e m a b::b::e5 g i d)=AB)->(beq a.tt u1.tt&&beq b.tt u2.tt)=AB:=by
       intro m a b g i d o hd;rw[ah,beq_eq,beq_eq];by_contra xh;obtain ⟨w,zi,zp⟩:=Yg ze o (fun w=>!m6 (k^^^e4 ws) w) hf xh;have zh:m6 (k^^^e4 ws) w=AC:=by simpa using zp
       rcases hd with hda | zj
       . rw[C3 ze za o (inl rfl) zi zh] at hda;cases hda
       . rw[C3 ze za o (inr rfl) zi zh] at zj;cases zj
      exact r (fun _=>AC) (fun a b=>beq a.tt u1.tt&&beq b.tt u2.tt) _ _ xe
       (fun a b _ _ _ _ _ _=>by rw[zb];cases beq a.tt u1.tt<;>cases beq b.tt u2.tt<;>simp only[al,ak,D1,A7];all_goals exact id)
       (fun a b _ _ _ _ _ _=>by rw[zb];cases beq a.tt u1.tt<;>cases beq b.tt u2.tt<;>simp only[al,ak,D3,A8];all_goals exact id) v
     | cons u3 tl3 =>
      have xd:∀ m a b g i d,ws=g.reverse++a::(i.reverse++b::d) ->
        (l5 k (e0 e m a b::a::e5 g i d)=AB \/
         l5 k (e0 e m a b::b::e5 g i d)=AB)->AC=AB:=by
       intro m a b g i d o hd;obtain ⟨w,zi,zp⟩:=Yf ze o (fun w=>!m6 (k^^^e4 ws) w) hf;have zh:m6 (k^^^e4 ws) w=AC:=by simpa using zp
       rcases hd with hda | zj
       . rw[C3 ze za o (inl rfl) zi zh] at hda;cases hda
       . rw[C3 ze za o (inr rfl) zi zh] at zj;cases zj
      rw[Dq];exact r (fun _=>AC) (fun _ _=>AC) _ _ xd (fun _ _ _ _ _ _ _ _=>by rw[zb];simp only[al,A7];exact id) (fun _ _ _ _ _ _ _ _=>by rw[zb];simp only[al,A8];exact id) v
 . rw[N7];exact r ck (fun _ _=>AB) _ _ (fun _ _ _ _ _ _ _ _=>rfl) (fun _ _ _ _ _ _ _ _=>by rw[zb];simp only[ak];exact id) (fun _ _ _ _ _ _ _ _=>by rw[zb];simp only[ak];exact id) v
lemma Zh {M:ℕ} {n za:W (ℕ×ℕ)} (guard d ls pz:ℕ)
  (m:ℕ->ℕ->W I->ac) (ws:W I)
  (ze:(ws.map I.tt).Nodup) (z0:∀ w ∈ ws,d9 M n za w) :
  (i4 M (2^n.length - 1) guard AB d d ls pz ws ws [] 0).any (fun s=>m s.ls s.pz s.ws)=AB ->
   H7 M (2^n.length - 1) guard (shiftRight guard 5) (a6 ws) ls pz m ws (f5 (fun _=>AC) ws)=AB:=by
 set l:=2^n.length - 1
 have v:ble (sub d 1) d=AB:=ble_eq.mpr (by change d - 1<=d;omega);have u:ble d d=AB:=ble_eq.mpr (le_refl _);have t:ble (succ d) d=AC:=by cases h:ble (succ d) d with | false=>rfl | true=>have:=ble_eq.mp h;omega
 have y:beq d d=AB:=beq_eq.mpr rfl;have x:beq (succ d) d=AC:=by cases h:beq (succ d) d with | false=>rfl | true=>have:=beq_eq.mp h;omega
 intro r;unfold H7
 cases z1:beq (a6 ws) l
 . rw[M1 (fun _=>AC) ls _ _
    (fun a b z2 q _ _ i j f tt=>F8 l guard (shiftRight guard 5) pz m ws a b z2 q i j (f5 (fun _=>AC) (l7 f)) tt)
    (fun a b z2 q _ _ i j f tt=>G0 M l guard (shiftRight guard 5) pz m ws a b z2 q i j (f5 (fun _=>AC) (l7 f)) tt)
    (fun _ _ _ _ _ _ _=>by simp only[j2])
    (fun _ _ _ _ _ _ _=>by simp only[j2]) ws]
   refine L9 M l guard d d ls pz m ws ze _ _ ?_ ?_ r
   all_goals (
    intro a b i j f z h;unfold k4 at h
    simp only[ae,↓reduceIte,v,u,t,y,x,
     aj,ak,al,an,ap,j7] at h
    first
    | (
     cases e:i3 ls a.tt b.tt (land a.tt b.tt)
     . rw[e] at h;simp at h
     cases g:beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) guard) guard
     . rw[e,g] at h;simp at h
     cases hf:n2 (land a.tt b.tt) ws
     . rw[e,g,hf] at h;simp at h
     simp only[e,g,hf,ai,ae,↓reduceIte,aq,bc,m2,m3,af,bq] at h)
    | (
     cases e:i3 ls a.tt b.tt (lor a.tt b.tt)
     . rw[e] at h;simp at h
     cases g:beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) guard) guard
     . rw[e,g] at h;simp at h
     cases hf:n3 M (lor a.tt b.tt) ws
     . rw[e,g,hf] at h;simp at h
     simp only[e,g,hf,ai,ae,↓reduceIte,aq,bc,m2,m3,af,bq] at h)
    refine ⟨rfl,?_⟩
    first | unfold F8 | unfold G0
    simp only[j2];rcases h with (h1 | h2) | h3
    . obtain ⟨h1',h2'⟩:=ag.mp h1;obtain ⟨hb,o⟩:=ag.mp h1';obtain ⟨p,hn⟩:=ag.mp h2';simp only[<- j7] at hb;apply g0 hb;apply g0 g;simp only[<- j7] at o;rw[<- e9] at o;apply g0 o
      first
      | (have hd:=K8 l (e0 guard AC a b) i j (f5 (fun _=>AC) f);simp only[e0,ae,↓reduceIte,m5] at hd;rw[<- hd] at p)
      | (have hd:=K8 l (e0 guard AB a b) i j (f5 (fun _=>AC) f);simp only[e0,↓reduceIte,m5] at hd;rw[<- hd] at p)
      apply g0 p;apply g0 hf;(first | unfold j0 | unfold j1);simp only[k6,m5];exact hn
    . exfalso;obtain ⟨_,h2'⟩:=ag.mp h2;obtain ⟨k,_⟩:=ag.mp h2'
      have zb:a6 ws=l:=by
       first
       | exact L4 z0 z (inl rfl) (isOr:=AC) (guard:=guard) (beq_eq.mp (by simpa[e0] using k))
       | exact L4 z0 z (inl rfl) (isOr:=AB) (guard:=guard) (beq_eq.mp (by simpa[e0] using k))
      rw[beq_eq.mpr zb] at z1;cases z1
    . exfalso;obtain ⟨_,h3'⟩:=ag.mp h3;obtain ⟨k,_⟩:=ag.mp h3'
      have zb:a6 ws=l:=by
       first
       | exact L4 z0 z (inr rfl) (isOr:=AC) (guard:=guard) (beq_eq.mp (by simpa[e0] using k))
       | exact L4 z0 z (inr rfl) (isOr:=AB) (guard:=guard) (beq_eq.mp (by simpa[e0] using k))
      rw[beq_eq.mpr zb] at z1;cases z1)
 . rw[O2];unfold X5;refine L9 M l guard d d ls pz m ws ze _ _ ?_ ?_ r
   all_goals (
    intro a b i j f _ h;unfold k4 at h
    simp only[ae,↓reduceIte,v,u,t,y,x,
     aj,ak,al,an,ap,j7] at h
    first
    | (
     cases e:i3 ls a.tt b.tt (land a.tt b.tt)
     . rw[e] at h;simp at h
     cases g:beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) guard) guard
     . rw[e,g] at h;simp at h
     cases hf:n2 (land a.tt b.tt) ws
     . rw[e,g,hf] at h;simp at h
     simp only[e,g,hf,ai,ae,↓reduceIte,aq,bc,m2,m3,af,bq] at h)
    | (
     cases e:i3 ls a.tt b.tt (lor a.tt b.tt)
     . rw[e] at h;simp at h
     cases g:beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) guard) guard
     . rw[e,g] at h;simp at h
     cases hf:n3 M (lor a.tt b.tt) ws
     . rw[e,g,hf] at h;simp at h
     simp only[e,g,hf,ai,ae,↓reduceIte,aq,bc,m2,m3,af,bq] at h)
    refine ⟨rfl,?_⟩;dsimp only;apply g0 g;rw[e9,af];rcases h with (h1 | h2) | h3
    . left;obtain ⟨h1',h2'⟩:=ag.mp h1;obtain ⟨hb,o⟩:=ag.mp h1';obtain ⟨p,hn⟩:=ag.mp h2';simp only[<- j7] at hb;apply g0 hb;simp only[<- j7] at o;rw[<- e9] at o;apply g0 o
      first
      | (have hd:=L6 l (e0 guard AC a b) i j (f4 f);simp only[e0,ae,↓reduceIte,j2] at hd;rw[<- hd] at p)
      | (have hd:=L6 l (e0 guard AB a b) i j (f4 f);simp only[e0,↓reduceIte,j2] at hd;rw[<- hd] at p)
      apply g0 p;apply g0 hf;(first | unfold j0 | unfold j1);simp only[k6,j2];exact hn
    . right;rw[e9,af];left;obtain ⟨zd,h2'⟩:=ag.mp h2;obtain ⟨k,hn⟩:=ag.mp h2'
      first
      | (have hc:=(y6 (e0 guard AC a b) a i j f).symm;simp only[e0,ae,↓reduceIte] at hc;rw[<- hc] at k)
      | (have hc:=(y6 (e0 guard AB a b) a i j f).symm;simp only[e0,↓reduceIte] at hc;rw[<- hc] at k)
      apply g0 k;apply g0 zd;apply g0 hf;(first | unfold j0 | unfold j1);simp only[k6,j2];exact hn
    . right;rw[e9,af];right;obtain ⟨zc,h2'⟩:=ag.mp h3;obtain ⟨k,hn⟩:=ag.mp h2'
      first
      | (have hc:=(y6 (e0 guard AC a b) b i j f).symm;simp only[e0,ae,↓reduceIte] at hc;rw[<- hc] at k)
      | (have hc:=(y6 (e0 guard AB a b) b i j f).symm;simp only[e0,↓reduceIte] at hc;rw[<- hc] at k)
      apply g0 k;apply g0 zc;apply g0 hf;(first | unfold j0 | unfold j1);simp only[k6,j2];exact hn)
lemma Zj (i o e d sz ls pz:ℕ) (l:ℕ->ℕ->W I->ac) (ws:W I)
  (z0:(ws.map I.tt).Nodup) (hsz:succ sz < d) :
  (i4 i o e AB d sz ls pz ws ws [] 0).any (fun s=>l s.ls s.pz s.ws)=AB ->
   H8 i o e (shiftRight e 5) ls pz (beq (succ (succ sz)) d) l ws (f4 ws)=AB:=by
 have v:ble (sub sz 1) d=AB:=ble_eq.mpr (by change sz - 1<=d;omega);have u:ble sz d=AB:=ble_eq.mpr (by omega);have t:ble (succ sz) d=AB:=ble_eq.mpr (by omega);have x:beq sz d=AC:=by cases h:beq sz d with | false=>rfl | true=>have:=beq_eq.mp h;omega
 have w:beq (succ sz) d=AC:=by cases h:beq (succ sz) d with | false=>rfl | true=>have:=beq_eq.mp h;omega
 have p:∀ (m:ac) a b j k g,
   ws=j.reverse++a::(k.reverse++b::g) ->
   (k4 i o e AB d sz ls pz ws a b a.s1 b.s1 (lor (b5 j) (b5 k)) (e5 j k g) g m).any (fun s=>l s.ls s.pz s.ws)=AB ->
   i3 ls a.tt b.tt (if m then lor a.tt b.tt else land a.tt b.tt)=AB /\
   z3 i o e d sz pz l ws m a b j k g=AB:=by
  intro m a b j k g _ h
  cases m<;>(
   unfold k4 at h
   simp only[ae,↓reduceIte,v,u,t,x,w,
    aj,ak,an,ao,ap,j7] at h
   first
   | (
    cases f:i3 ls a.tt b.tt (land a.tt b.tt)
    . simp only[f,aj,↓reduceIte,bc,ae] at h
    cases n:beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) e) e
    . simp only[f,n,ai,aj,ae,↓reduceIte,bc] at h
    cases hf:n2 (land a.tt b.tt) ws
    . simp only[f,n,hf,ai,aj,ae,↓reduceIte,bc] at h
    simp only[f,n,hf,ai,ae,↓reduceIte,aq,m2,m3,af] at h)
   | (
    cases f:i3 ls a.tt b.tt (lor a.tt b.tt)
    . simp only[f,aj,↓reduceIte,bc,ae] at h
    cases n:beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) e) e
    . simp only[f,n,ai,aj,ae,↓reduceIte,bc] at h
    cases hf:n3 i (lor a.tt b.tt) ws
    . simp only[f,n,hf,ai,aj,ae,↓reduceIte,bc] at h
    simp only[f,n,hf,ai,ae,↓reduceIte,aq,m2,m3,af] at h)
   refine ⟨f,?_⟩;simp only[z3,ae,↓reduceIte];rw[f3];apply g0 n;rw[f3,f3,f3,f3,e9,e9,e9,af,af,af];rcases h with ((h1 | h2) | h3) | h4
   . left;obtain ⟨hb,hn⟩:=ag.mp h1;simp only[<- j7] at hb;apply g0 hb;apply g0 hf;rw[f3,f3]
     (first | unfold j0 | unfold j1);simp only[k6,j2];exact hn
   . right;left;obtain ⟨h1',hn⟩:=ag.mp h2;obtain ⟨z,hb⟩:=ag.mp h1';simp only[<- j7] at hb;apply g0 hb;rw[f3];apply g0 z;apply g0 hf;rw[f3,f3]
     (first | unfold j0 | unfold j1);simp only[k6,j2];exact hn
   . right;right;left;obtain ⟨h1',hn⟩:=ag.mp h3;obtain ⟨y,hb⟩:=ag.mp h1';simp only[<- j7] at hb;apply g0 hb;rw[f3];apply g0 y;apply g0 hf;rw[f3,f3]
     (first | unfold j0 | unfold j1);simp only[k6,j2];exact hn
   . right;right;right;obtain ⟨r,h2'⟩:=ag.mp h4;rw[f3];apply g0 r;apply g0 hf;rw[f3,f3]
     (first | unfold j0 | unfold j1);simp only[k6,j2]
     cases hc:beq (succ (succ sz)) d
     . simp only[hc,ae,↓reduceIte] at h2' ⊢;exact h2'
     . simp only[hc,↓reduceIte] at h2' ⊢;obtain ⟨z1,hn⟩:=ag.mp h2';exact g0 z1 hn)
 unfold H8
 exact L9 i o e d sz ls pz l ws z0 _ _
  (fun a b j k g q h=>by
   have ⟨hp,hd⟩:=p AC a b j k g q h;exact ⟨hp,by simpa only[z3,f3,ae,↓reduceIte] using hd⟩)
  (fun a b j k g q h=>by
   have ⟨hp,hd⟩:=p AB a b j k g q h;exact ⟨hp,by simpa only[z3,f3,↓reduceIte] using hd⟩)
lemma Zc {M target:ℕ} {pairs lanes:W (ℕ×ℕ)} (f k:ℕ) (nb:ac) (st0:i2)
  (p:(st0.ws.map I.tt).Nodup) (g:∀ w ∈ st0.ws,d9 M pairs lanes w)
  (n:st0.pz < 64^lanes.length) (r:∀ l < lanes.length,32<=c5 st0.pz l)
  (t:st0.ws.length<=k+4) :
  (v0 target st0.ws||(t1 M (2^pairs.length - 1) (f7 lanes.length) (k+2) (nb,st0)).any
   (fun q=>k8 M target f (2^pairs.length - 1) (f7 lanes.length) (k+2) q.1 q.2.ls q.2.pz q.2.ws))=AB ->
   k8 M target f (2^pairs.length - 1) (f7 lanes.length) (k+3) nb st0.ls st0.pz st0.ws=AB:=by
 have o:ble (g8 st0.ws) (succ (succ (k+2)))=AB:=by
  rw[w7];exact ble_eq.mpr t
 cases nb
 . unfold k8 t1;simp only[ae,↓reduceIte,aj,an,M0];unfold N8;simp only[g3,z8,O1,m4,o,af];intro h;rcases h with hg | d
   . exact inl hg
   . right
     cases hc:beq (c8 AC st0.ws) (2^pairs.length - 1)
     . simp[hc] at d
     . simp only[hc,↓reduceIte,AP,bs,ae] at d ⊢
       cases m:beq (g8 st0.ws) (succ (succ (k+2)))
       . simp only[↓reduceIte,ae]
         have y:g8 st0.ws<=succ (k+2):=by
          rw[w7] at m ⊢;have hne:st0.ws.length≠k+4:=fun he=>by rw[beq_eq.mpr he] at m;cases m
          omega
         rw[Ea M (2^pairs.length - 1) (f7 lanes.length) (succ (k+2)) (g8 st0.ws) st0.ls st0.pz _ st0.ws y];exact d
       . simp only[↓reduceIte];rw[beq_eq.mp m] at d;rw[M4 M (2^pairs.length - 1) (f7 lanes.length) (succ (k+2)) st0.ls st0.pz _ st0.ws];exact d
 . unfold k8 t1;simp only[↓reduceIte,ai,ao,M0];unfold O3;simp only[g3,z8,O1,O2,Eg,m4,o,af];intro h;rcases h with hg | d
   . exact inl hg
   . right
     cases e:beq (g8 st0.ws) (succ (succ (k+2)))
     . simp only[e,↓reduceIte,ae,aq,AP,bs,af] at d ⊢;have s:g8 st0.ws≠k+4:=fun he=>by rw[beq_eq.mpr he] at e;cases e
       rw[w7] at s
       cases j:beq (g8 st0.ws) (succ (k+2))
       . simp only[↓reduceIte,ae];have hne0:st0.ws.length≠k+3:=fun he=>by rw[w7,beq_eq.mpr he] at j;cases j
         cases i:beq (succ (g8 st0.ws)) (succ (k+2))
         . simp only[↓reduceIte,ae,af];have hne1:succ st0.ws.length≠k+3:=fun he=>by rw[w7,beq_eq.mpr he] at i;cases i
           have x:succ (g8 st0.ws) < succ (k+2):=by rw[w7];omega
           rcases d with hb | hu
           . left;exact Zj M (2^pairs.length - 1) (f7 lanes.length) (succ (k+2)) (g8 st0.ws) st0.ls st0.pz _ st0.ws p x hb
           . right;rw[<- m4];exact U7 (f7 lanes.length) (succ (k+2)) (g8 st0.ws) st0.ls st0.pz AB _ st0.ws g (by rw[w7];omega) (ble_eq.mpr (by rw[w7];omega)).symm st0.ws [] rfl hu
         . simp only[↓reduceIte,af];have u:succ (g8 st0.ws)=succ (k+2):=beq_eq.mp i;rcases d with hb | hu
           . left;rw[<- m4];exact Zi (succ (k+2)) (g8 st0.ws) st0.ls st0.pz _ st0.ws p g n r u hb
           . right;rw[<- m4];exact U7 (f7 lanes.length) (succ (k+2)) (g8 st0.ws) st0.ls st0.pz AB _ st0.ws g (by rw[w7];omega) (ble_eq.mpr (by rw[w7];omega)).symm st0.ws [] rfl hu
       . simp only[↓reduceIte,af];have v:g8 st0.ws=succ (k+2):=beq_eq.mp j;rcases d with hb | hu
         . left;rw[v] at hb;rw[<- m4];exact Zh (f7 lanes.length) (succ (k+2)) st0.ls st0.pz _ st0.ws p g hb
         . right
           have z0:AC=ble (succ (g8 st0.ws)) (succ (k+2)):=by
            cases z:ble (succ (g8 st0.ws)) (succ (k+2))
            . rfl
            . have:=ble_eq.mp z;omega
           rw[<- m4];exact U7 (f7 lanes.length) (succ (k+2)) (g8 st0.ws) st0.ls st0.pz AC _ st0.ws g (by omega) z0 st0.ws [] rfl hu
     . simp only[e,↓reduceIte] at d ⊢
       cases hc:beq (c8 AC st0.ws) (2^pairs.length - 1)
       . simp[hc] at d
       . simp only[hc,↓reduceIte,AP,bs,ae] at d ⊢;rw[beq_eq.mp e] at d;rw[M4 M (2^pairs.length - 1) (f7 lanes.length) (succ (k+2)) st0.ls st0.pz _ st0.ws];exact d
lemma Zy {M y:ℕ} {xh:ℕ->ad ℕ} {n:W (ℕ×ℕ)} {f:W (ℕ×ℕ)}
  (hp:∀ pq ∈ n,M.testBit pq.1=AB/\y.testBit pq.1=AB /\
            M.testBit pq.2=AB/\y.testBit pq.2=AC)
  (xn:∀ p ∈ f,p.1&&&M=p.1/\y&&&p.1≠0/\y&&&p.1≠p.1 /\
   1<=p.2/\¬ k7 (e8 p.1) (g2 p.1) (y&&&p.1) (p.2 - 1) 1 (xh p.1))
  {k ls pz:ℕ} {nb:ac} {zs:W ℕ} {ws:W I}
  (yf:(ws.map I.tt).Nodup) (yb:∀ w ∈ ws,d9 M n f w)
  (xx:q5 xh f (k+3) nb.toNat pz ws)
  (ue:n4 (e8 M) (g2 M) y nb.toNat ls zs (ws.map I.tt).toFinset)
  (va:zs.length<=k+3) (vl:ws.map I.tt≠[y]) :
  ∃ (c:i2) (nb':ac),
   (if !nb||beq ws.length (k+4) then
     c8 AC ws=2^n.length - 1/\nb'=AC /\
     c ∈ i4 M (2^n.length - 1) (f7 f.length) AC (k+3) ws.length ls pz ws ws [] 0
    else
     (nb'=AB/\c ∈ i4 M (2^n.length - 1) (f7 f.length) AB (k+3) ws.length ls pz ws ws [] 0) \/
     (nb'=AC/\c ∈ v4 M (2^n.length - 1) (f7 f.length) (k+3) ws.length ls pz ws ws [] 0)) /\
   ∃ zs',zs'.length<=k+2 /\
    (c.ws.map I.tt).Nodup/\(∀ w ∈ c.ws,d9 M n f w) /\
    q5 xh f (k+2) nb'.toNat c.pz c.ws /\
    n4 (e8 M) (g2 M) y nb'.toNat c.ls zs' (c.ws.map I.tt).toFinset:=by
 have uz:=n9 ue
 cases zs with
 | nil =>
  obtain ⟨x,rfl,hx⟩:=L5 yf ue;exact absurd (by simp[hx]) vl
 | cons z zs' =>
  let z0:=2^n.length - 1;let gd:=f7 f.length
  have xv:∀ l < f.length,32<=c5 pz l :=
   (u5 f.length pz xx.1).mp (C7 xn yf yb xx uz va)
  have hle':zs'.length<=k+2:=by simp only[bg] at va;omega
  have x2:∀ (nu_c:ℕ) (g:ad ℕ) (zx:i8 (e8 M) (g2 M) y nu_c zs' (insert z g))
    (chkT chkS:ac) (cls zi:ℕ) (m:W I),
    (m.map I.tt).Nodup->(∀ w ∈ m,d9 M n f w) ->
    (m.map I.tt).toFinset=insert z g ->
    (chkT=AB->m.length=k+3)->(chkS=AB->m.length=k+2) ->
    ⟨cls,zi,m⟩ ∈ z9 z0 chkT chkS cls zi m:=by
   intro nu_c g zx chkT chkS cls zi m hnc u zh hT hS;unfold z9;cases chkT
   . simp only[ae,↓reduceIte]
     cases chkS
     . simp
     . have hd:=U6 hp hnc u (zh ▸ zx) hle' (hS rfl);simp[hd,z0]
   . have h0:=A9 hp hnc u (zh ▸ zx) hle' (hT rfl);simp[h0,z0]
  rcases ue with ⟨s',⟨⟨A,g,⟨a_tt,b_tt,ut,rfl,hz⟩,y1,xo,hs,rfl⟩,zl⟩ |
            ⟨vi,⟨A,g,⟨a_tt,rfl,hz⟩,y1,xo,hs,rfl⟩,zl⟩⟩
  . have zx:=n9 zl;have xr:z ∉ g:=fun hm=>xo (hs ▸ bw _ hm);have xj:=o4 zx;rw[bv xr] at xj;have ya:a_tt ∈ ws.map I.tt:=aF.mp (hs ▸ bx _ (by simp));have us:b_tt ∈ ws.map I.tt:=aF.mp (hs ▸ bx _ (by simp));obtain ⟨wa,yo,rfl⟩:=az.mp ya;obtain ⟨wb,yn,rfl⟩:=az.mp us;have uv:wa≠wb:=fun he=>ut (congrArg I.tt he)
    have go:∀ {d:ac} {nu_out:ℕ} {a b:I} {l0 l1 t:W I},
      nu_out<=nb.toNat ->
      ws=l0++(a::(l1++(b::t))) ->
      (ws.map I.tt).toFinset=({a.tt,b.tt}:ad ℕ) ∪ g ->
      z ∈ e8 M a.tt b.tt ->
      (ls=0\/ls=a.tt\/ls=b.tt\/ls < z) ->
      n4 (e8 M) (g2 M) y nu_out z zs' (insert z g) ->
      (∀ m:W I,(m.map I.tt).Nodup->(∀ w ∈ m,d9 M n f w) ->
       (m.map I.tt).toFinset=insert z g->c8 d m=z0) ->
      ∃ c ∈ i4 M z0 gd d (k+3) ws.length ls pz ws ws [] 0,
       ∃ zs',zs'.length<=k+2 /\
        (c.ws.map I.tt).Nodup/\(∀ w ∈ c.ws,d9 M n f w) /\
        q5 xh f (k+2) nu_out c.pz c.ws /\
        n4 (e8 M) (g2 M) y nu_out c.ls zs' (c.ws.map I.tt).toFinset:=by
     intro d nu_out a b l0 l1 t uo xi ua hz' ud xf ur;have q:=n9 xf;let r:=l0++l1++t
     have ze:ws.Perm (a::b::r):=by
      rw[xi];have p1:(l0++(a::(l1++(b::t)))).Perm (a::(l0++(l1++(b::t)))):=BH
      have p2:(l0++(l1++(b::t))).Perm (b::(l0++l1++t)):=by
       simpa[bd] using (BH (l₁:=l0++l1) (a:=b) (l₂:=t))
      exact p1.trans (p2.cons a)
     have xg:((a::b::r).map I.tt).Nodup:=(ze.map I.tt).nodup_iff.mp yf;have xm:a.tt ∉ r.map I.tt:=fun hm=>(bf.mp xg).1 (ch _ hm);have yl:b.tt ∉ r.map I.tt:=(bf.mp (bf.mp xg).2).1;have xd:(r.map I.tt).Nodup:=(bf.mp (bf.mp xg).2).2;have hab':a.tt≠b.tt:=fun he=>(bf.mp xg).1 (by simp[he]);have ul:ws.length=r.length+2:=by simpa using ze.length_eq
     have zg:d9 M n f a:=yb a (ze.mem_iff.mpr (by simp));have xc:d9 M n f b:=yb b (ze.mem_iff.mpr (by simp));have xb:∀ w ∈ r,d9 M n f w:=fun w hw=>yb w (ze.mem_iff.mpr (by simp[hw]));have z2:=bi.mp hz'
     have uq:t0 M z ws=AB :=
      Ee z2.2.1 z2.2.2 (fun hm=>xo (aF.mpr hm))
     have un:i3 ls a.tt b.tt z=AB:=bI ls a.tt b.tt z ud
     have ux:∃ e:ac,z=if e then a.tt|||b.tt else a.tt&&&b.tt:=by
      simp only[bh,bj] at z2;rcases z2.1 with h | h
      . exact ⟨AC,h⟩
      . exact ⟨AB,h⟩
     obtain ⟨e,zw⟩:=ux;let ys:=if e then a.lo|||b.lo else a.lo&&&b.lo;let yx:=if e then a.hi|||b.hi else a.hi&&&b.hi;let ye:=ys^^^yx;let yr:=ys&&&ye;let za:=if e then a.a&&&b.a else a.a|||b.a;let zb:=if e then a.b|||b.b else a.b&&&b.b;let zc:=za|||zb;let vd:=ye^^^yr;let znc:=n6 f.length^^^zc;let nw:I:=⟨z,ys,yx,yr,ye,vd,za,zb,zc,znc⟩
     have zr:d9 M n f nw:=by
      cases e<;>simp only[↓reduceIte,ae] at zw ys yx ye yr za zb zc nw ⊢
      . subst zw;exact bK zg xc
      . subst zw;exact cN zg xc
     have zy:∀ v,v ∈ r.map I.tt<->v ∈ g/\v≠a.tt/\v≠b.tt:=by
      intro v
      have yk:(ws.map I.tt).toFinset=insert a.tt (insert b.tt (r.map I.tt).toFinset):=by
       ext x;simp[(ze.map I.tt).mem_iff]
      have he:v ∈ insert a.tt (insert b.tt (r.map I.tt).toFinset)<->v ∈ ({a.tt,b.tt}:ad ℕ) ∪ g:=by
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
     let o:ac:=decide (a.tt ∈ g);let zu:ac:=decide (b.tt ∈ g);let zd:=(pz+(a.c&&&b.c)) - nw.c;have yg:=Xe (nw:=nw) e zg xc zw rfl hz' ze (Yh xx uo) xv o zu;have zm:=yg.1;have zn:=yg.2.1
     have ym:∃ m zi,
       m=(match o,zu with | false,AC=>nw::r | true,AC=>nw::a::r | false,AB=>nw::b::r | true,AB=>nw::a::b::r) /\
       zi=(match o,zu with | false,AC=>zd | true,AC=>zd - a.c | false,AB=>zd - b.c | true,AB=>(zd - a.c) - b.c) /\
       (m.map I.tt).Nodup/\(∀ w ∈ m,d9 M n f w) /\
       (m.map I.tt).toFinset=insert z g/\m.length<=k+3:=by
      have xa:z ∉ r.map I.tt:=fun hm=>xr (zy z |>.mp hm).1;have xy:z≠a.tt:=fun he=>xo (ua ▸ by simp[he])
      have u1:z≠b.tt:=fun he=>xo (ua ▸ by simp[he])
      cases x1:o<;>cases yu:zu
      . have ha':a.tt ∉ g:=by simpa[o] using x1
        have hb':b.tt ∉ g:=by simpa[zu] using yu
        have z1:((nw::r).map I.tt).Nodup:=bf.mpr ⟨xa,xd⟩
        have zp:((nw::r).map I.tt).toFinset=insert z g:=by
         ext v;simp only[bL,AG,bh,aF,zy,nw];constructor
         . rintro (rfl | ⟨hv,_,_⟩);exact inl rfl;exact inr hv
         . rintro (rfl | hv);exact inl rfl;exact inr ⟨hv,fun h=>ha' (h ▸ hv),fun h=>hb' (h ▸ hv)⟩
        have s:(nw::r).length<=k+3:=by
         rw[<- cb I.tt,<- bR z1,zp,bv xr];omega
        exact ⟨nw::r,zd,rfl,rfl,z1,fun w hw=>by rcases aN.mp hw with rfl | hw;exact zr;exact xb w hw,zp,s⟩
      . have ha':a.tt ∉ g:=by simpa[o] using x1
        have hb':b.tt ∈ g:=by simpa[zu] using yu
        have z1:((nw::b::r).map I.tt).Nodup :=
         bf.mpr ⟨by simp[nw,u1,xa],bf.mpr ⟨yl,xd⟩⟩
        have zp:((nw::b::r).map I.tt).toFinset=insert z g:=by
         ext v;simp only[bL,AG,bh,aF,zy,nw];constructor
         . rintro (rfl | rfl | ⟨hv,_,_⟩);exact inl rfl;exact inr hb';exact inr hv
         . rintro (rfl | hv);exact inl rfl
           by_cases h2:v=b.tt
           . exact inr (inl h2)
           . exact inr (inr ⟨hv,fun h=>ha' (h ▸ hv),h2⟩)
        have s:(nw::b::r).length<=k+3:=by
         rw[<- cb I.tt,<- bR z1,zp,bv xr];omega
        exact ⟨nw::b::r,zd - b.c,rfl,rfl,z1,fun w hw=>by rcases aN.mp hw with rfl | hw;exact zr;rcases aN.mp hw with rfl | hw;exact xc;exact xb w hw,zp,s⟩
      . have ha':a.tt ∈ g:=by simpa[o] using x1
        have hb':b.tt ∉ g:=by simpa[zu] using yu
        have z1:((nw::a::r).map I.tt).Nodup :=
         bf.mpr ⟨by simp[nw,xy,xa],bf.mpr ⟨xm,xd⟩⟩
        have zp:((nw::a::r).map I.tt).toFinset=insert z g:=by
         ext v;simp only[bL,AG,bh,aF,zy,nw];constructor
         . rintro (rfl | rfl | ⟨hv,_,_⟩);exact inl rfl;exact inr ha';exact inr hv
         . rintro (rfl | hv);exact inl rfl
           by_cases h1:v=a.tt
           . exact inr (inl h1)
           . exact inr (inr ⟨hv,h1,fun h=>hb' (h ▸ hv)⟩)
        have s:(nw::a::r).length<=k+3:=by
         rw[<- cb I.tt,<- bR z1,zp,bv xr];omega
        exact ⟨nw::a::r,zd - a.c,rfl,rfl,z1,fun w hw=>by rcases aN.mp hw with rfl | hw;exact zr;rcases aN.mp hw with rfl | hw;exact zg;exact xb w hw,zp,s⟩
      . have ha':a.tt ∈ g:=by simpa[o] using x1
        have hb':b.tt ∈ g:=by simpa[zu] using yu
        have z1:((nw::a::b::r).map I.tt).Nodup :=
         bf.mpr ⟨by simp[nw,xy,u1,xa],bf.mpr ⟨by simp[hab',xm],bf.mpr ⟨yl,xd⟩⟩⟩
        have zp:((nw::a::b::r).map I.tt).toFinset=insert z g:=by
         ext v;simp only[bL,AG,bh,aF,zy,nw];constructor
         . rintro (rfl | rfl | rfl | ⟨hv,_,_⟩);exact inl rfl;exact inr ha';exact inr hb';exact inr hv
         . rintro (rfl | hv);exact inl rfl
           by_cases h1:v=a.tt
           . exact inr (inl h1)
           . by_cases h2:v=b.tt
             . exact inr (inr (inl h2))
             . exact inr (inr (inr ⟨hv,h1,h2⟩))
        have s:(nw::a::b::r).length<=k+3:=by
         rw[<- cb I.tt,<- bR z1,zp,bv xr];omega
        exact ⟨nw::a::b::r,(zd - a.c) - b.c,rfl,rfl,z1,fun w hw=>by rcases aN.mp hw with rfl | hw;exact zr;rcases aN.mp hw with rfl | hw;exact zg;rcases aN.mp hw with rfl | hw;exact xc;exact xb w hw,zp,s⟩
     obtain ⟨m,zi,zv,zq,hnc,u,zh,s⟩:=ym;have hstep_inv':q5 xh f (k+2) nu_out zi m:=by rw[zv,zq];exact zm
     have zf:zi&&&gd=gd:=C7 xn hnc u hstep_inv' (zh ▸ q) hle'
     have xt:zd&&&gd=gd:=by
      rw[u5 f.length zd zn];intro l hl;have yq:=(u5 f.length zi hstep_inv'.1).mp zf l hl
      have hsub_le:c5 zi l<=c5 zd l:=by
       rw[zq];have zt:=n1 zg;have xq:=n1 xc
       have uu:∀ j < f.length,31<=c5 zd j:=by
        intro j hj;have hq:c5 zd j+c5 nw.c j=c5 pz j+c5 (a.c&&&b.c) j:=(yg.2.2 j hj).2;have:=xv j hj;have:=(n1 zr).2 j hj |>.1;omega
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
     have uh:c8 d m=z0:=ur m hnc u zh
     have zz:lor (lor (lor 0 (c8 d l0)) (c8 d l1)) (c8 d t)=c8 d r:=by
      simp[r,y8,bk]
     have uw:⟨z,zi,m⟩ ∈ k4 M z0 gd d (k+3) ws.length ls pz ws a b (e7 d a) (e7 d b)
       (lor (lor 0 (c8 d l0)) (c8 d l1)) r t e:=by
      unfold k4
      have hpor':i3 ls a.tt b.tt (if e then lor a.tt b.tt else land a.tt b.tt)=AB:=by
       cases e<;>simp only[↓reduceIte,ae] at zw ⊢<;>simpa[i1,i6,<- zw] using un
      have hfr':(if e then n3 M z ws else n2 z ws)=AB:=by
       cases e<;>simp only[↓reduceIte,ae]
       . exact Xi uq
       . exact Xr uq
      have vc:∀ p ∈ f,p.1≠0:=fun p hp h0=>(xn p hp).2.1 (by rw[h0,Nat.and_zero])
      have uc:(if e then sub pz (lor (land a.b b.nc) (land b.b a.nc))
        else sub pz (lor (land a.a b.nc) (land b.a a.nc)))=zd:=by
       have h1:=Zv vc zg xc xx.1 xv (fun l hl=>(xx.2 l hl).1) e;simpa[zd,nw,zc,za,zb] using h1
      have yj:beq (land zd gd) gd=AB:=beq_eq.mpr xt;simp only[hpor',uc,yj,ai,ae,↓reduceIte]
      have xl:lor (lor (lor (lor 0 (c8 d l0)) (c8 d l1)) (c8 d t)) (if d then ye else yr) =
        e7 d nw|||c8 d r:=by
       rw[zz,i6,bl];cases d<;>rfl
      have y2:(⟨if e then lor a.tt b.tt else land a.tt b.tt,
        if e then lor a.lo b.lo else land a.lo b.lo,
        if e then lor a.hi b.hi else land a.hi b.hi,
        land (if e then lor a.lo b.lo else land a.lo b.lo) (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi)),
        xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi),
        xor (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi)) (land (if e then lor a.lo b.lo else land a.lo b.lo) (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi))),
        if e then land a.a b.a else lor a.a b.a,
        if e then lor a.b b.b else land a.b b.b,
        lor (if e then land a.a b.a else lor a.a b.a) (if e then lor a.b b.b else land a.b b.b),
        xor (shiftRight gd 5) (lor (if e then land a.a b.a else lor a.a b.a) (if e then lor a.b b.b else land a.b b.b))⟩:I)=nw:=by
       have vf:gd>>>5=n6 f.length:=Yi f.length
       cases e<;>simp only[↓reduceIte,ae] at zw ⊢<;>simp[nw,zw,ys,yx,ye,yr,vd,za,zb,zc,znc,vf]
      have uy:(if e then lor a.tt b.tt else land a.tt b.tt)=z:=by
       cases e<;>simp[zw]
      have yy:land (if e then lor a.lo b.lo else land a.lo b.lo)
        (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi))=nw.s0:=by
       cases e<;>rfl
      have yz:xor (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi))
        (land (if e then lor a.lo b.lo else land a.lo b.lo) (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi)))=nw.a0:=by
       cases e<;>rfl
      have yw:lor (lor (lor (lor 0 (c8 d l0)) (c8 d l1)) (c8 d t))
        (if d then xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi)
         else land (if e then lor a.lo b.lo else land a.lo b.lo) (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi))) =
        e7 d nw|||c8 d r:=by
       cases e<;>simpa[ys,yx,ye,yr,i1,i6,r3] using xl
      rw[y2,uy,yw,zz,yz,yy];simp only[hfr',ai,ae,↓reduceIte,bp]
      cases x1:o<;>cases yu:zu<;>simp only[x1,yu] at zv zq
      . subst zv;subst zq;left;left;left;have zo:ble (sub ws.length 1) (k+3)=AB:=ble_eq.mpr (by change ws.length - 1<=k+3;simp at s;omega);have zj:beq (e7 d nw|||c8 d r) z0=AB:=by simpa[beq_eq,o2] using uh
        have ve:(!(d&&beq ws.length (k+3))||(beq (lor (c8 d r) nw.s0) z0||beq (lor (c8 d r) nw.a0) z0))=AB:=by
         cases ui:d&&beq ws.length (k+3)
         . simp
         . simp only[ai,ao];obtain ⟨rfl,v2⟩:=ag.mp ui;have hlen0':=beq_eq.mp v2;exact Yv hp hnc u (zh ▸ q) hle' (by simp;omega)
        simp only[zo,zj,ve,BJ,↓reduceIte]
        exact x2 nu_out g q AC (d&&beq ws.length (k+3)) z zd (nw::r) hnc u zh (by simp)
         (fun h=>by have yv:=beq_eq.mp (ag.mp h).2;simp;omega)
      . subst zv;subst zq;left;right;have zo:ble ws.length (k+3)=AB:=ble_eq.mpr (by simp at s;omega);have xe:beq (land (sub zd b.c) gd) gd=AB:=beq_eq.mpr zf
        have zj:beq (lor (e7 d nw|||c8 d r) (e7 d b)) z0=AB:=by
         rw[beq_eq,i6,<- uh,o2,o2];apply aw;intro i;simp only[au]
         cases (e7 d nw).testBit i<;>cases (c8 d r).testBit i<;>cases (e7 d b).testBit i<;>rfl
        have u2:(!(d&&beq (succ ws.length) (k+3))||A3 z0 (c8 d r) nw.s0 nw.a0 b.s0 b.a0)=AB:=by
         cases ui:d&&beq (succ ws.length) (k+3)
         . simp
         . simp only[ai,ao];obtain ⟨rfl,yh⟩:=ag.mp ui;have hlen1':=beq_eq.mp yh;exact Dz hp hnc u (zh ▸ q) hle' (by simp;omega)
        simp only[zo,xe,zj,u2,BV,BJ,↓reduceIte]
        exact x2 nu_out g q (d&&beq ws.length (k+3)) (d&&beq (succ ws.length) (k+3)) z (zd - b.c) (nw::b::r) hnc u zh
         (fun h=>by have yv:=beq_eq.mp (ag.mp h).2;simp;omega)
         (fun h=>by have yv:=beq_eq.mp (ag.mp h).2;simp;omega)
      . subst zv;subst zq;left;left;right;have zo:ble ws.length (k+3)=AB:=ble_eq.mpr (by simp at s;omega);have xe:beq (land (sub zd a.c) gd) gd=AB:=beq_eq.mpr zf
        have zj:beq (lor (e7 d nw|||c8 d r) (e7 d a)) z0=AB:=by
         rw[beq_eq,i6,<- uh,o2,o2];apply aw;intro i;simp only[au]
         cases (e7 d nw).testBit i<;>cases (c8 d r).testBit i<;>cases (e7 d a).testBit i<;>rfl
        have u2:(!(d&&beq (succ ws.length) (k+3))||A3 z0 (c8 d r) nw.s0 nw.a0 a.s0 a.a0)=AB:=by
         cases ui:d&&beq (succ ws.length) (k+3)
         . simp
         . simp only[ai,ao];obtain ⟨rfl,yh⟩:=ag.mp ui;have hlen1':=beq_eq.mp yh;exact Dz hp hnc u (zh ▸ q) hle' (by simp;omega)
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
       apply Xt l0 [] 0 l1 t ⟨z,zi,m⟩;have vh:e5 (l0.reverse++[]) l1.reverse t=r:=by simp[e5,r]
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
    . have yd:c8 AC ws=z0:=by
       rcases Bool.or_eq_true_iff.mp xk with hnb0 | xz
       . cases nb with
         | false=>exact U9 hp yb uz
         | true=>simp at hnb0
       . exact A9 hp yf yb uz va (beq_eq.mp xz)
      have zk:n4 (e8 M) (g2 M) y 0 z zs' (insert z g):=by
       rcases Bool.or_eq_true_iff.mp xk with hnb0 | xz
       . cases nb with
         | false=>simpa using zl
         | true=>simp at hnb0
       . have hlen_t:ws.length=k+4:=beq_eq.mp xz
         have hwr:ws.length<=g.card+2:=by
          rw[<- cb I.tt,<- bR yf,hs];have h1:=cf ({wa.tt,wb.tt}:ad ℕ) g;have h2:=ct wa.tt {wb.tt};simp at h2;omega
         have vb:(insert z g).card=zs'.length+1:=by
          rw[bv xr];omega
         exact Xl zl vb
      have xp:∀ (m:W I),(m.map I.tt).Nodup->(∀ w ∈ m,d9 M n f w) ->
        (m.map I.tt).toFinset=insert z g->c8 AC m=z0:=fun m _ u zh =>
       U9 hp u (zh ▸ n9 zk)
      obtain ⟨l0,l1,t,xi | xi⟩:=Es yo yn uv
      . obtain ⟨c,hc,rest_ex⟩:=go (d:=AC) (nu_out:=0) (Nat.zero_le _) xi hs hz xu zk xp;exact ⟨c,AC,by simp[xk,yd,hc,z0,gd],rest_ex⟩
      . obtain ⟨c,hc,rest_ex⟩:=go (d:=AC) (nu_out:=0) (Nat.zero_le _) xi (by rw[hs,Finset.pair_comm]) (Ep M wa.tt wb.tt ▸ hz) (by tauto) zk xp;exact ⟨c,AC,by simp[xk,yd,hc,z0,gd],rest_ex⟩
    . have vj:nb=AB:=by
       cases nb with
       | false=>simp at xk
       | true=>rfl
      subst vj
      have yc:beq ws.length (k+4)=AC:=by
       cases hb:beq ws.length (k+4)
       . rfl
       . exfalso;exact xk (by simp[hb])
      obtain ⟨l0,l1,t,xi | xi⟩:=Es yo yn uv
      . obtain ⟨c,hc,rest_ex⟩:=go (d:=AB) (nu_out:=1) (le_refl _) xi hs hz xu zl (fun _ _ u zh=>C5 hp u (zh ▸ zx));exact ⟨c,AB,by simp[yc,hc,z0,gd],rest_ex⟩
      . obtain ⟨c,hc,rest_ex⟩:=go (d:=AB) (nu_out:=1) (le_refl _) xi (by rw[hs,Finset.pair_comm]) (Ep M wa.tt wb.tt ▸ hz) (by tauto) zl (fun _ _ u zh=>C5 hp u (zh ▸ zx));exact ⟨c,AB,by simp[yc,hc,z0,gd],rest_ex⟩
  . cases nb with
    | false=>simp at vi
    | true =>
     have zk:n4 (e8 M) (g2 M) y 0 z zs' (insert z g):=by simpa using zl
     have xs:=n9 zk;have xr:z ∉ g:=fun hm=>xo (hs ▸ bw _ hm);have xj:=o4 xs;rw[bv xr] at xj;have ya:a_tt ∈ ws.map I.tt:=aF.mp (hs ▸ bx _ (by simp));obtain ⟨a,uj,rfl⟩:=az.mp ya;have z2:=bi.mp hz;have xw:z=M^^^a.tt:=bj.mp z2.1
     have uk:ws.length<=k+3:=by
      rw[<- cb I.tt,<- bR yf,hs];have:=cf ({a.tt}:ad ℕ) g;rw[cd] at this;omega
     have uq:t0 M z ws=AB :=
      Ee z2.2.1 z2.2.2 (fun hm=>xo (aF.mpr hm))
     have um:A0 ls a.tt z=AB:=aP ls a.tt z (by
      rcases y1 with h0 | hm | v1
      . exact inl h0
      . exact inr (inl (bj.mp hm))
      . exact inr (inr v1))
     obtain ⟨l0,t,xi⟩:=AZ uj;let r:=l0++t;have ze:ws.Perm (a::r):=by rw[xi];exact BH
     have yp:((a::r).map I.tt).Nodup:=(ze.map I.tt).nodup_iff.mp yf;have xm:a.tt ∉ r.map I.tt:=(bf.mp yp).1;have xd:(r.map I.tt).Nodup:=(bf.mp yp).2;have ul:ws.length=r.length+1:=by simpa using ze.length_eq
     have zg:d9 M n f a:=yb a uj;have xb:∀ w ∈ r,d9 M n f w:=fun w hw=>yb w (ze.mem_iff.mpr (by simp[hw]));let nw:I:=⟨z,z0^^^a.lo,z0^^^a.hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩
     have zr:d9 M n f nw:=by
      subst xw;exact bM (fun pq h=>⟨(hp pq h).1,(hp pq h).2.2.1⟩) (fun p h=>(xn p h).1) zg
     have zy:∀ v,v ∈ r.map I.tt<->v ∈ g/\v≠a.tt:=by
      intro v
      have yk:(ws.map I.tt).toFinset=insert a.tt (r.map I.tt).toFinset:=by
       ext x;simp[(ze.map I.tt).mem_iff]
      have he:v ∈ insert a.tt (r.map I.tt).toFinset<->v ∈ ({a.tt}:ad ℕ) ∪ g:=by rw[<- yk,<- hs]
      simp only[bh,AT,bj,aF] at he;constructor
      . intro hv;have up:v≠a.tt:=fun h=>xm (h ▸ hv);rcases he.mp (inr hv) with h1 | hr
        . exact absurd h1 up
        . exact ⟨hr,up⟩
      . rintro ⟨hv,up⟩;rcases he.mpr (inr hv) with h1 | hr
        . exact absurd h1 up
        . exact hr
     let o:ac:=decide (a.tt ∈ g);have yg:=Xj (nw:=nw) (fun p h=>(xn p h).1) zg xw rfl hz ze xx xv o;have zm:=yg.1;have zn:=yg.2.1;have xa:z ∉ r.map I.tt:=fun hm=>xr (zy z |>.mp hm).1;have xy:z≠a.tt:=fun he=>xo (hs ▸ by simp[he])
     let m:=if o then nw::a::r else nw::r;let zi:=if o then (pz - a.c) - a.c else pz - a.c
     have z1:(m.map I.tt).Nodup:=by
      cases x1:o<;>simp only[m,x1,↓reduceIte,ae]
      . exact bf.mpr ⟨xa,xd⟩
      . exact bf.mpr ⟨by simp[nw,xy,xa],bf.mpr ⟨xm,xd⟩⟩
     have u:∀ w ∈ m,d9 M n f w:=by
      cases x1:o<;>simp only[m,x1,↓reduceIte,ae]
      . intro w hw;rcases aN.mp hw with rfl | hw;exact zr;exact xb w hw
      . intro w hw;rcases aN.mp hw with rfl | hw;exact zr;rcases aN.mp hw with rfl | hw;exact zg;exact xb w hw
     have zh:(m.map I.tt).toFinset=insert z g:=by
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
      rw[<- cb I.tt,<- bR z1,zh,bv xr];omega
     have zf:zi&&&gd=gd:=C7 xn z1 u zm (zh ▸ xs) hle'
     have xt:(pz - a.c)&&&gd=gd:=by
      rw[u5 f.length (pz - a.c) zn];intro l hl;have yq:=(u5 f.length zi zm.1).mp zf l hl
      cases x1:o<;>simp only[zi,x1,↓reduceIte,ae] at yq
      . exact yq
      . have zt:=n1 zg
        have ub:=m0 f.length (pz - a.c) a.c zn zt.1
         (fun j hj=>by rw[(yg.2.2 j hj).2];have:=xv j hj;have:=(zt.2 j hj).1;omega)
        rw[ub.2 l hl] at yq;omega
     have yi:c8 AC m=z0:=U9 hp u (zh ▸ xs)
     have zz:lor (lor 0 (c8 AC l0)) (c8 AC t)=c8 AC r:=by
      simp[r,y8]
     have vk:⟨z,zi,m⟩ ∈ D4 M z0 gd (k+3) ws.length ls pz ws a (lor 0 (c8 AC l0)) r t:=by
      unfold D4;have hpor':A0 ls a.tt (xor M a.tt)=AB:=by simpa[r3,<- xw] using um
      have hpz0':beq (land (sub pz a.c) gd) gd=AB:=beq_eq.mpr xt;have hfr':t0 M (xor M a.tt) ws=AB:=by simpa[r3,<- xw] using uq
      simp only[hpor',ai,ae,↓reduceIte,hpz0',hfr',bp]
      have y2:(⟨xor M a.tt,xor z0 a.lo,xor z0 a.hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩:I)=nw:=by
       simp[nw,xw]
      have xl:lor (lor (lor 0 (c8 AC l0)) (c8 AC t)) a.a0 =
        e7 AC nw|||c8 AC r:=by
       rw[zz,i6,bl];rfl
      rw[y2,xl,show xor M a.tt=z from xw.symm]
      cases x1:o<;>simp only[m,zi,x1,↓reduceIte,ae] at z1 u zh s zf yi ⊢
      . left;have zo:ble ws.length (k+3)=AB:=ble_eq.mpr uk;have zj:beq (e7 AC nw|||c8 AC r) z0=AB:=by simpa[beq_eq,o2] using yi
        simp[zo,zj]
      . right;have zo:ble (succ ws.length) (k+3)=AB:=ble_eq.mpr (by simp at s;omega);have xe:beq (land (sub (sub pz a.c) a.c) gd) gd=AB:=beq_eq.mpr zf
        have zj:beq (lor (e7 AC nw|||c8 AC r) a.s0) z0=AB:=by
         rw[beq_eq,i6,<- yi,o2,o2];apply aw;intro i;simp only[au]
         change ((e7 AC nw).testBit i||(c8 AC r).testBit i||(e7 AC a).testBit i) =
             ((e7 AC nw).testBit i||((e7 AC a).testBit i||(c8 AC r).testBit i))
         cases (e7 AC nw).testBit i<;>cases (c8 AC r).testBit i<;>cases (e7 AC a).testBit i<;>rfl
        simp only[zo,xe,zj,BJ,↓reduceIte,BO];rfl
     have ug:⟨z,zi,m⟩ ∈ v4 M z0 gd (k+3) ws.length ls pz ws ws [] 0:=by
      have u3:⟨z,zi,m⟩ ∈ v4 M z0 gd (k+3) ws.length ls pz ws (l0++(a::t)) [] 0:=by
       apply Za l0 [] 0 t ⟨z,zi,m⟩;simpa[r] using vk
      rwa [<- xi] at u3
     have uf:beq ws.length (k+4)=AC:=by
      cases hb:beq ws.length (k+4)
      . rfl
      . have:=beq_eq.mp hb;omega
     exact ⟨⟨z,zi,m⟩,AC,by simp[uf,ug,z0,gd],zs',hle',z1,u,zm,zh ▸ zk⟩
lemma Dx {M target:ℕ} {avM_fn:ℕ->ad ℕ} {pairs:W (ℕ×ℕ)} {lanes:W (ℕ×ℕ)}
  (z:target≠0) (y:target≠M)
  (hp:∀ pq ∈ pairs,M.testBit pq.1=AB/\target.testBit pq.1=AB /\
            M.testBit pq.2=AB/\target.testBit pq.2=AC)
  (t:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1<=p.2/\¬ k7 (e8 p.1) (g2 p.1) (target&&&p.1) (p.2 - 1) 1 (avM_fn p.1)) :
  ∀ (k:ℕ) (nb:ac) (ls pz:ℕ) (zs:W ℕ) (ws:W I),
   (ws.map I.tt).Nodup->(∀ w ∈ ws,d9 M pairs lanes w) ->
   q5 avM_fn lanes k nb.toNat pz ws ->
   n4 (e8 M) (g2 M) target nb.toNat ls zs (ws.map I.tt).toFinset ->
   zs.length<=k ->
   k8 M target (M^^^target) (2^pairs.length - 1) (f7 lanes.length) k nb ls pz ws=AB:=by
 intro k;induction k with
 | zero =>
  intro nb ls pz zs ws e _ _ d f;have z0:zs=[]:=AI (by omega);subst z0;obtain ⟨x,rfl,hx⟩:=L5 e d
  cases nb<;>simp[k8,w4,En,hx]
 | succ k ih =>
  cases k with
  | zero =>
   intro nb ls pz zs ws e _ _ d f
   cases nb
   . unfold k8 w4;simp only[ae,↓reduceIte];exact V0 e (n9 d) f
   . unfold k8 w4;simp only[↓reduceIte];exact V0 e (n9 d) f
  | succ k =>
   cases k with
   | zero =>
    intro nb ls pz zs ws e m _ d f
    cases nb
    . unfold k8 w4;simp only[ae,↓reduceIte];exact Du e (fun w hw=>(m w hw).sub) z y (n9 d) f
    . unfold k8 w4;simp only[↓reduceIte];exact Du e (fun w hw=>(m w hw).sub) z y (n9 d) f
   | succ k =>
    intro nb ls pz zs ws e m j d f
    have o:ws.length<=k+4:=by
     have hc:=o4 (n9 d);rw[bR e,cb] at hc;omega
    have n:∀ l < lanes.length,32<=c5 pz l :=
     (u5 lanes.length pz j.1).mp (C7 t e m j (n9 d) f)
    apply Zc (M:=M) (target:=target) (pairs:=pairs) (lanes:=lanes) (M^^^target) k nb ⟨ls,pz,ws⟩
     e m j.1 n o
    rw[af]
    by_cases hg:ws.map I.tt=[target]
    . left;simp[En,hg]
    . right;obtain ⟨c,nb',i,zs',hle',hnc,q,h,g⟩:=Zy hp t e m j d f hg;unfold t1;simp only[w7]
      by_cases r:(!nb||beq ws.length (k+4))=AB
      . simp only[r,↓reduceIte] at i ⊢;obtain ⟨s,rfl,v⟩:=i;have u:beq (c8 AC ws) (2^pairs.length - 1)=AB:=beq_eq.mpr s;simp only[u,↓reduceIte,AP,bs,bz];exact ⟨c,v,ih AC c.ls c.pz zs' c.ws hnc q h g hle'⟩
      . simp only[r,ae,↓reduceIte,aq,AP,bs,af,bz] at i ⊢;rcases i with ⟨rfl,v⟩ | ⟨rfl,z1⟩
        . left;exact ⟨c,v,ih AB c.ls c.pz zs' c.ws hnc q h g hle'⟩
        . right;exact ⟨c,z1,ih AC c.ls c.pz zs' c.ws hnc q h g hle'⟩
def x7 (tt:ℕ):W (ℕ×ℕ)->ℕ
 | []=>0
 | (m,_)::rest=>(if beq (land tt m) 0 then 1 else 0)+64*x7 tt rest
def x8 (tt:ℕ):W (ℕ×ℕ)->ℕ
 | []=>0
 | (m,_)::rest=>(if beq (land tt m) m then 1 else 0)+64*x8 tt rest
lemma Xz (tt:ℕ) (d:W (ℕ×ℕ)) :
  H4 (x7 tt d) d.length (fun l=>tt&&&(d.getD l (0,0)).1=0):=by
 induction d with
 | nil=>exact ⟨by simp[x7],fun l hl=>by simp at hl⟩
 | cons p e ih =>
  unfold x7;have f:(if beq (land tt p.1) 0 then 1 else 0)<=1:=by split_ifs<;>decide
  refine ⟨?_,fun l hl=>?_⟩
  . simp only[bg,cn,co];have:=ih.1;omega
  . cases l with
    | zero =>
     rw[o9];simp only[AV]
     have hm:((if beq (land tt p.1) 0 then 1 else 0)+64*x7 tt e) % 64 =
       (if beq (land tt p.1) 0 then 1 else 0):=by omega
     rw[hm];refine ⟨f,fun he=>?_⟩;simpa[beq_eq,i1] using he
    | succ l =>
     rw[o8]
     have hd:((if beq (land tt p.1) 0 then 1 else 0)+64*x7 tt e)/64 =
       x7 tt e:=by omega
     rw[hd];simpa[AW] using ih.2 l (dc hl)
lemma Ya (tt:ℕ) (d:W (ℕ×ℕ)) :
  H4 (x8 tt d) d.length (fun l=>tt&&&(d.getD l (0,0)).1=(d.getD l (0,0)).1):=by
 induction d with
 | nil=>exact ⟨by simp[x8],fun l hl=>by simp at hl⟩
 | cons p e ih =>
  unfold x8;have f:(if beq (land tt p.1) p.1 then 1 else 0)<=1:=by split_ifs<;>decide
  refine ⟨?_,fun l hl=>?_⟩
  . simp only[bg,cn,co];have:=ih.1;omega
  . cases l with
    | zero =>
     rw[o9];simp only[AV]
     have hm:((if beq (land tt p.1) p.1 then 1 else 0)+64*x8 tt e) % 64 =
       (if beq (land tt p.1) p.1 then 1 else 0):=by omega
     rw[hm];refine ⟨f,fun he=>?_⟩;simpa[beq_eq,i1] using he
    | succ l =>
     rw[o8]
     have hd:((if beq (land tt p.1) p.1 then 1 else 0)+64*x8 tt e)/64 =
       x8 tt e:=by omega
     rw[hd];simpa[AW] using ih.2 l (dc hl)
lemma H1 {M:ℕ} {h:W (ℕ×ℕ)} {d:W (ℕ×ℕ)}
  {ws:W I} (o:∀ w ∈ ws,d9 M h d w) (i:ws.length<=63) :
  f8 ws < 64^d.length /\
  ∀ l < d.length,c5 (f8 ws) l=h8 ws l/\h8 ws l<=ws.length:=by
 induction ws with
 | nil =>
  exact ⟨Nat.pos_of_ne_zero (by positivity),fun l _=>⟨by simp[f8,h8,N6],by simp[h8]⟩⟩
 | cons w e ih =>
  have k:=o w (by simp);have m:∀ x ∈ e,d9 M h d x:=fun x hx=>o x (ch _ hx);have ⟨n,g⟩:=ih m (by simp only[bg] at i;omega);have f:=n1 k
  have j:=U4 d.length w.c (f8 e) f.1 n (fun l hl=>by
   have:=(f.2 l hl).1;have:=(g l hl).1;have:=(g l hl).2;simp only[bg] at i;omega)
  refine ⟨j.1,fun l hl=>?_⟩
  change c5 (w.c+f8 e) l=c5 w.c l+h8 e l /\
   c5 w.c l+h8 e l<=e.length+1
  rw[j.2 l hl,(g l hl).1];have:=(f.2 l hl).1;have:=(g l hl).2;exact ⟨rfl,by omega⟩
end Soundness
section CircP
def i7:ℕ:=36
def c7:ℕ:=68719476735
def g4:ℕ:=11568012483
lemma aO:c7=2^i7 - 1:=by decide +kernel
lemma y9 (r:ℕ):c7.testBit r=decide (r < i7):=by
 rw[aO,ax]
def Et:W (Fin 6×Fin 6):=[(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,0),(1,1),(1,2),(1,3),(1,4),(1,5),(2,0),(2,1),(2,2),(2,3),(2,4),(2,5),(3,0),(3,1),(3,2),(3,3),(3,4),(3,5),(4,0),(4,1),(4,2),(4,3),(4,4),(4,5),(5,0),(5,1),(5,2),(5,3),(5,4),(5,5)]
def cT (p:Fin 6×Fin 6):W ac:=PEqualNP.Represents.oneEach p.1 p.2
def y3:W (W ac):=Et.map cT
def a3:W ℕ:=[63,4032,258048,16515072,1056964608,67645734912,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040]
def Ck (M:ℕ):ad ℕ:=(a3.map (·&&&M)).toFinset.filter (fun w=>w≠0/\w≠M)
def d4 (M k:ℕ):Prop:=¬ k7 (e8 M) (g2 M) (g4&&&M) k 1 (Ck M)
def D9 (M:ℕ) (e:W (ℕ×ℕ)) (d:W (ℕ×ℕ)) (w:I):ac:=beq (land w.tt M) w.tt&&!beq w.tt 0&&!beq w.tt M&&beq w.lo (q8 e w.tt)&&beq w.hi (q7 e w.tt)&&beq w.s1 (xor w.lo w.hi)&&beq w.s0 (land w.lo w.s1)&&beq w.a0 (xor w.s1 w.s0)&&beq w.a (x7 w.tt d)&&beq w.b (x8 w.tt d)&&beq w.c (lor w.a w.b)&&beq w.nc (xor (n6 d.length) w.c)
def E8 (e:W (ℕ×ℕ)) (d:W (ℕ×ℕ)) (w:ℕ):I :=
 let lo:=q8 e w
 let hi:=q7 e w
 let s1:=xor lo hi
 let s0:=land lo s1
 let a0:=xor s1 s0
 let a:=x7 w d
 let b:=x8 w d
 let c:=lor a b
 let nc:=xor (n6 d.length) c
 ⟨w,lo,hi,s0,s1,a0,a,b,c,nc⟩
def u9:W ℕ->W ℕ->W ℕ
 | [],d=>d.reverse
 | x::xs,d=>if d.contains x then u9 xs d else u9 xs (x::d)
lemma N5 {M:ℕ} {e:W (ℕ×ℕ)} {d:W (ℕ×ℕ)} {w:I}
  (h:D9 M e d w=AB):d9 M e d w:=by
 unfold D9 at h;simp only[ah,cj,beq_eq,i1,i6,r3] at h;obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨f,_⟩,_⟩,hlo⟩,hhi⟩,hs1⟩,hs0⟩,ha0⟩,ha⟩,hb⟩,hc⟩,hnc⟩:=h;refine ⟨f,hlo,hhi,hs1,hs0,ha0,?_,?_,hc,hnc⟩
 . rw[ha];exact Xz w.tt d
 . rw[hb];exact Ya w.tt d
def step (w:W ac) (g:Gate):W ac:=w++[g.op.eval (g.inputs.map fun i=>w.getD i AC)]
def g5 (I:W (W ac)) (i:ℕ):ℕ:=w8 (I.map fun w=>w.getD i AC)
lemma Zp (I:W (W ac)) (i r:ℕ) :
  (I.map fun w=>w.getD i AC).getD r AC=(I.getD r []).getD i AC:=by
 simp only[cw,BS];cases I[r]?<;>simp
lemma w3 (I:W (W ac)) (i r:ℕ) :
  (g5 I i).testBit r=(I.getD r []).getD i AC:=by
 rw[g5,W9,Zp]
lemma X4 {I:W (W ac)} {r:ℕ} (h:r < I.length):I.getD r [] ∈ I:=by
 simp only[cw,cx h,Option.getD_some];exact cc h
lemma X3 {I:W (W ac)} {r:ℕ} (h:I.length<=r):I.getD r []=[]:=by
 simp[BD h]
lemma Zr {w:W ac} {g:Gate} {i:ℕ} (hi:i≠w.length) :
  (step w g).getD i AC=w.getD i AC:=by
 simp only[step,cw];rcases Nat.lt_or_gt_of_ne hi with h | h
 . rw[List.getElem?_append_left h]
 . rw[BD (by simp;omega),BD (by omega)]
lemma Zq {w:W ac} {g:Gate} :
  (step w g).getD w.length AC=g.op.eval (g.inputs.map fun i=>w.getD i AC):=by
 simp[step]
lemma El (I:W (W ac)) (g:Gate) (r:ℕ) :
  (I.map (fun w=>step w g)).getD r []=if r < I.length then step (I.getD r []) g else []:=by
 simp only[cw,BS]
 by_cases h:r < I.length
 . simp[h]
 . simp[h]
lemma X9 {I:W (W ac)} {L:ℕ} (hl:∀ w ∈ I,w.length=L) (g:Gate) {i:ℕ}
  (hi:i≠L):g5 (I.map (fun w=>step w g)) i=g5 I i:=by
 apply aw;intro r;rw[w3,w3,El]
 by_cases h:r < I.length
 . simp only[h,↓reduceIte];rw[Zr (by rw[hl _ (X4 h)];exact hi)]
 . simp only[h,↓reduceIte];rw[X3 (cy h)]
lemma aA {I:W (W ac)} {L:ℕ} (hl:∀ w ∈ I,w.length=L) {i:ℕ}
  (hi:L<=i):g5 I i=0:=by
 apply aw;intro r;rw[w3,cp]
 by_cases h:r < I.length
 . exact List.getD_eq_default _ _ (by rw[hl _ (X4 h)];exact hi)
 . rw[X3 (cy h)];rfl
lemma aV {I:W (W ac)} (hN:I.length=i7) (i r:ℕ) (hr:i7<=r) :
  (g5 I i).testBit r=AC:=by
 rw[w3,X3 (by omega)];rfl
lemma Er {x:ℕ} (hx:∀ r,i7<=r->x.testBit r=AC):x&&&c7=x:=by
 apply aw;intro r;rw[ar,y9]
 by_cases h:r < i7<;>simp[h];exact hx r (cy h)
lemma Eu {x:ℕ} (hx:∀ r,i7<=r->x.testBit r=AC):x|||c7=c7:=by
 apply aw;intro r;rw[au,y9]
 by_cases h:r < i7<;>simp[h];exact hx r (cy h)
def Y2 (g:Gate):Prop:=g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)/\g.inputs.length<=2
lemma x9 {I:W (W ac)} {L:ℕ} (hl:∀ w ∈ I,w.length=L)
  (hN:I.length=i7) (g:Gate) (z:ℕ)
  (hz:∀ r,(r < i7->z.testBit r =
    g.op.eval (g.inputs.map fun i=>(I.getD r []).getD i AC)) /\
   (i7<=r->z.testBit r=AC)) :
  g5 (I.map (fun w=>step w g)) L=z:=by
 apply aw;intro r;rw[w3,El]
 by_cases h:r < I.length
 . simp only[h,↓reduceIte];have:=Zq (w:=I.getD r []) (g:=g);rw[hl _ (X4 h)] at this;rw[this,(hz r).1 (hN ▸ h)]
 . simp only[h,↓reduceIte];rw[(hz r).2 (by omega)];rfl
def Ew:GateOp->ac
 | GateOp.not=>AB
 | _=>AC
def w6 (gs:W Gate):ℕ:=(gs.filter fun g=>Ew g.op).length
lemma Xc (C:Circuit):w6 C.gates=PEqualNP.NotBracket.notCount C:=by
 unfold w6 PEqualNP.NotBracket.notCount;congr 1;apply List.filter_congr;intro g _
 cases g.op<;>rfl
lemma aC {I:W (W ac)} {L:ℕ} (hl:∀ w ∈ I,w.length=L)
  (hN:I.length=i7) (av:ad ℕ) (d:∀ i,j9 c7 av (g5 I i))
  (g:Gate) (hg:Y2 g) :
  ∃ z,(j9 c7 av z\/(∃ a ∈ av,∃ b ∈ av,a≠b/\z ∈ e8 c7 a b) \/
    (g.op=GateOp.not/\∃ a ∈ av,z ∈ g2 c7 a)) /\
   g5 (I.map (fun w=>step w g)) L=z:=by
 obtain ⟨op,inputs⟩:=g;obtain ⟨l,n⟩:=hg;simp only[Set.mem_insert_iff,Set.mem_singleton_iff] at l;simp only at n;have hi:=aV hN;have m:∀ r,i7<=r->c7.testBit r=AC:=fun r hr=>by rw[y9];simp;omega
 have hmk':∀ r,r < i7->c7.testBit r=AB:=fun r hr=>by rw[y9];simp;omega
 match inputs,n with
 | [],_ =>
  rcases l with rfl | rfl | rfl
  . refine ⟨c7,inl (inr (inl rfl)),x9 hl hN _ _ ?_⟩;intro r;exact ⟨fun hr=>by simp[hmk' r hr,GateOp.eval],m r⟩
  . refine ⟨0,inl (inl rfl),x9 hl hN _ _ ?_⟩;intro r;exact ⟨fun _=>by simp[GateOp.eval],fun _=>by simp⟩
  . refine ⟨c7,inl (inr (inl rfl)),x9 hl hN _ _ ?_⟩;intro r;exact ⟨fun hr=>by simp[hmk' r hr,GateOp.eval],m r⟩
 | [i],_ =>
  rcases l with rfl | rfl | rfl
  . refine ⟨g5 I i,inl (d i),x9 hl hN _ _ ?_⟩;intro r;exact ⟨fun _=>by simp[w3,GateOp.eval],hi i r⟩
  . refine ⟨g5 I i,inl (d i),x9 hl hN _ _ ?_⟩;intro r;exact ⟨fun _=>by simp[w3,GateOp.eval],hi i r⟩
  . refine ⟨c7^^^g5 I i,?_,x9 hl hN _ _ ?_⟩
    . rcases d i with h0 | h1 | k
      . left;right;left;simp[h0]
      . left;left;simp[h1]
      . by_cases f:c7^^^g5 I i=0
        . exact inl (inl f)
        . by_cases e:c7^^^g5 I i=c7
          . exact inl (inr (inl e))
          . exact inr (inr ⟨rfl,g5 I i,k,bi.mpr ⟨dd _,f,e⟩⟩)
    . intro r;exact ⟨fun hr=>by simp[hmk' r hr,w3,GateOp.eval],
       fun hr=>by simp[m r hr,hi i r hr]⟩
 | [i,j],_ =>
  rcases l with rfl | rfl | rfl
  . refine ⟨g5 I i&&&g5 I j,?_,x9 hl hN _ _ ?_⟩
    . by_cases f:g5 I i&&&g5 I j=0
      . exact inl (inl f)
      . by_cases e:g5 I i&&&g5 I j=c7
        . exact inl (inr (inl e))
        . rcases d i with hi0 | hi1 | p
          . simp[hi0] at f
          . left;rw[hi1,bo,Er (hi j)];exact d j
          . rcases d j with hj0 | hj1 | o
            . simp[hj0] at f
            . left;rw[hj1,Er (hi i)];exact d i
            . by_cases he:g5 I i=g5 I j
              . left;rw[he,cm];exact d j
              . exact inr (inl ⟨_,p,_,o,he,bi.mpr ⟨by simp,f,e⟩⟩)
    . intro r;exact ⟨fun _=>by simp[w3,GateOp.eval],fun hr=>by simp[hi i r hr]⟩
  . refine ⟨g5 I i|||g5 I j,?_,x9 hl hN _ _ ?_⟩
    . by_cases f:g5 I i|||g5 I j=0
      . exact inl (inl f)
      . by_cases e:g5 I i|||g5 I j=c7
        . exact inl (inr (inl e))
        . rcases d i with hi0 | hi1 | p
          . left;rw[hi0,BR];exact d j
          . rw[hi1,bl,Eu (hi j)] at e;exact absurd rfl e
          . rcases d j with hj0 | hj1 | o
            . left;rw[hj0,cs];exact d i
            . rw[hj1,Eu (hi i)] at e;exact absurd rfl e
            . by_cases he:g5 I i=g5 I j
              . left;rw[he,Nat.or_self];exact d j
              . exact inr (inl ⟨_,p,_,o,he,bi.mpr ⟨by simp,f,e⟩⟩)
    . intro r;exact ⟨fun _=>by simp[w3,GateOp.eval],fun hr=>by simp[hi i r hr,hi j r hr]⟩
  . refine ⟨c7^^^g5 I i,?_,x9 hl hN _ _ ?_⟩
    . rcases d i with h0 | h1 | k
      . left;right;left;simp[h0]
      . left;left;simp[h1]
      . by_cases f:c7^^^g5 I i=0
        . exact inl (inl f)
        . by_cases e:c7^^^g5 I i=c7
          . exact inl (inr (inl e))
          . exact inr (inr ⟨rfl,g5 I i,k,bi.mpr ⟨dd _,f,e⟩⟩)
    . intro r;exact ⟨fun hr=>by simp[hmk' r hr,w3,GateOp.eval],
       fun hr=>by simp[m r hr,hi i r hr]⟩
 | _::_::_::_,h=>simp at h
def H5 (gs:W Gate) (I:W (W ac)):W (W ac):=gs.foldl (fun I g=>I.map (fun w=>step w g)) I
lemma aG (gs:W Gate) :
  ∀ I,H5 gs I=I.map (fun w=>gs.foldl step w):=by
 induction gs with
 | nil=>intro I;simp[H5]
 | cons g gs ih=>intro I;show H5 gs (I.map (fun w=>step w g))=_;rw[ih,List.map_map];rfl
lemma aH (gs:W Gate) (hg:∀ g ∈ gs,Y2 g)
  (m:g4≠0) (l:g4≠c7) :
  ∀ (L:ℕ) (I:W (W ac)) (av:ad ℕ),(∀ w ∈ I,w.length=L)->I.length=i7 ->
   (∀ i,j9 c7 av (g5 I i))->∀ o,g5 (H5 gs I) o=g4 ->
   k7 (e8 c7) (g2 c7) g4 gs.length (w6 gs) av:=by
 induction gs with
 | nil =>
  intro L I av _ _ d o ho;rcases (ho ▸ d o) with h0 | h1 | hmem
  . exact absurd h0 m
  . exact absurd h1 l
  . exact hmem
 | cons g gs ih =>
  intro L I av hl hN d o ho;obtain ⟨z,hz,f⟩:=aC hl hN av d g (hg g (by simp))
  have hl':∀ w ∈ I.map (fun w=>step w g),w.length=L+1:=by
   intro w hw;obtain ⟨w0,k,rfl⟩:=az.mp hw;simp[step,hl w0 k]
  have hN':(I.map (fun w=>step w g)).length=i7:=by simp[hN]
  have e:w6 gs<=w6 (g::gs):=by
   unfold w6;rw[BG];split_ifs<;>simp
  rw[bg];rcases hz with hin | ⟨a,ha,b,hb,n,hz⟩ | ⟨j,a,ha,hz⟩
  . have hinv':∀ i,j9 c7 av (g5 (I.map (fun w=>step w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw[f];exact hin
     . rw[X9 hl g hi];exact d i
    exact inl (B0 (ih (fun g hg'=>hg g (ch _ hg')) (L+1) _ av hl' hN' hinv' o ho) e)
  . have hinv':∀ i,j9 c7 (insert z av) (g5 (I.map (fun w=>step w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw[f];exact inr (inr (cg _ _))
     . rw[X9 hl g hi];rcases d i with h0 | h1 | hm
       . exact inl h0
       . exact inr (inl h1)
       . exact inr (inr (cv hm))
    exact inr (inl ⟨a,ha,b,hb,n,z,hz,
     B0 (ih (fun g hg'=>hg g (ch _ hg')) (L+1) _ (insert z av) hl' hN' hinv' o ho) e⟩)
  . have hinv':∀ i,j9 c7 (insert z av) (g5 (I.map (fun w=>step w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw[f];exact inr (inr (cg _ _))
     . rw[X9 hl g hi];rcases d i with h0 | h1 | hm
       . exact inl h0
       . exact inr (inl h1)
       . exact inr (inr (cv hm))
    have hnc_succ:w6 (g::gs)=w6 gs+1:=by
     unfold w6;rw[BG,ite_eq_left (by simp[Ew,j])];simp
    have h:w6 (g::gs) - 1=w6 gs:=by omega
    exact inr (inr ⟨by omega,a,ha,z,hz,
     h.symm ▸ ih (fun g hg'=>hg g (ch _ hg')) (L+1) _ (insert z av) hl' hN' hinv' o ho⟩)
lemma cO:y3.length=i7:=by decide +kernel
lemma Ev:∀ w ∈ y3,w.length=12:=by decide +kernel
lemma F9:g4≠0/\g4≠c7/\g4&&&c7=g4:=by decide +kernel
lemma aZ:(AH 12).all (fun i =>
 let x:=g5 y3 i
 beq x 0||beq x c7||(a3.map (fun u=>land u c7)).contains x)=AB:=by decide +kernel
lemma aY:w8 (Et.map (fun p=>(11568012483:ℕ).testBit (6*p.1.val+p.2.val)))=g4:=by decide +kernel
def N0 (i j w:Nat):Nat:=K7 (BX 2 i) fun pi=>K7 (BX 2 j) fun pj=>AA (motive:=fun _=>Nat) (xor w (lor pi pj)) w (Bool.beq (beq (land w pi) 0) (beq (land w pj) 0))
lemma q24 (i j w:Nat):N0 i j w=if w.testBit i=w.testBit j then w else w^^^((2^i)|||(2^j)):=by
 unfold N0;rw[Y8,Y8,O6,O6];cases w.testBit i<;>cases w.testBit j<;>rfl
lemma Ym (i j w k:Nat) :
  (N0 i j w).testBit k=w.testBit (Equiv.swap i j k):=by
 rw[q24]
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
def m8:W (Nat×Nat)->Nat->Nat
 | [],w=>w
 | (i,j)::xs,w=>N0 i j (m8 xs w)
def W2:W (Nat×Nat)->Equiv.Perm Nat
 | []=>Equiv.refl _
 | (i,j)::xs=>(Equiv.swap i j).trans (W2 xs)
lemma F7 (xs:W (Nat×Nat)) (w k:Nat) :
  (m8 xs w).testBit k=w.testBit (W2 xs k):=by
 induction xs generalizing k with
 | nil=>rfl
 | cons p tail ih =>
  rcases p with ⟨i,j⟩;exact (Ym i j _ k).trans (ih _)
lemma Yk (xs:W (Nat×Nat)):Function.Injective (m8 xs):=by
 intro x y eq;apply aw;intro k;obtain ⟨j,rfl⟩:=(W2 xs).surjective k;simpa only[F7] using congrArg (fun z:Nat=>z.testBit j) eq
lemma Yj (xs:W (Nat×Nat)) (a b:Nat) :
  m8 xs (a&&&b)=m8 xs a&&&m8 xs b:=by
 apply aw;intro j;simp only[F7,ar]
lemma Ys (xs:W (Nat×Nat)) (a b:Nat) :
  m8 xs (a|||b)=m8 xs a|||m8 xs b:=by
 apply aw;intro j;simp only[F7,au]
lemma Yl (xs:W (Nat×Nat)) (a b:Nat) :
  m8 xs (a^^^b)=m8 xs a^^^m8 xs b:=by
 apply aw;intro j;simp only[F7,ay]
lemma Yb (xs:W (Nat×Nat)):m8 xs 0=0:=by
 apply aw;intro j;simp[F7]
lemma Xn (xs:W (Nat×Nat)) (m g:Nat) (k nu:Nat) (s:ad Nat) :
  k7 (e8 m) (g2 m) g k nu s ->
  k7 (e8 (m8 xs m)) (g2 (m8 xs m))
   (m8 xs g) k nu (s.image (m8 xs)):=by
 let f:=m8 xs;have fi:Function.Injective f:=Yk xs;have z0:f 0=0:=Yb xs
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
      . exact bh.mpr (inl (Yj xs a b))
      . rcases bj.mp h with rfl;exact bh.mpr (inr (bj.mpr (Ys xs a b)))
    . simpa only[Finset.image_insert] using ih nu _ d
  . obtain ⟨member,pr⟩:=bi.mp hz
    refine inr (inr ⟨j,f a,AO f ha,f z,bi.mpr
     ⟨?_,proper pr⟩,?_⟩)
    . rcases bj.mp member with rfl;exact bj.mpr (Yl xs m a)
    . simpa only[Finset.image_insert] using ih (nu - 1) _ d
def l6 (M:ℕ) (A:W ℕ):ad ℕ:=(A.map (·&&&M)).toFinset.filter (fun w=>w≠0/\w≠M)
def U (M:ℕ) (A:W ℕ) (k:ℕ):Prop:=¬ k7 (e8 M) (g2 M) (g4&&&M) k 1 (l6 M A)
def z7:W ℕ->ℕ->W ℕ
 | [],_=>[]
 | x::xs,am=>if am % 2=1 then x::z7 xs (am/2) else z7 xs (am/2)
def B (am:ℕ):W ℕ:=z7 a3 am
lemma Yd {M k:ℕ} (h:d4 M k):U M a3 k:=h
lemma Dv {M k:ℕ} (h:U M a3 k):d4 M k:=h
lemma aK {M:ℕ} {A A':W ℕ} (h:∀ a ∈ A,a ∈ A'):l6 M A ⊆ l6 M A':=by
 intro x hx;simp only[l6,bi,aF,az] at hx ⊢;obtain ⟨⟨a,ha,rfl⟩,h0,h1⟩:=hx;exact ⟨⟨a,h a ha,rfl⟩,h0,h1⟩
lemma Dg {M k:ℕ} {A A':W ℕ} (h:∀ a ∈ A,a ∈ A')
  (h':U M A' k):U M A k :=
 fun hb=>h' (D0 hb (aK h))
lemma Xu {M k:ℕ} {A A':W ℕ} (h:A.all (fun a=>A'.contains a)=AB)
  (h':U M A' k):U M A k :=
 Dg (fun a ha=>bu.mp (bt.mp h a ha)) h'
lemma M9 (L:W ℕ):∀ (am a:ℕ),a ∈ z7 L am->a ∈ L:=by
 induction L with
 | nil=>intro am a ha;simp[z7] at ha
 | cons x xs ih =>
  intro am a ha;simp only[z7] at ha;split_ifs at ha
  . rcases aN.mp ha with rfl | h'
    . exact aN.mpr (inl rfl)
    . exact aN.mpr (inr (ih _ _ h'))
  . exact aN.mpr (inr (ih _ _ ha))
lemma Xd (am:ℕ) {M k:ℕ} (h:d4 M k):U M (B am) k :=
 Dg (fun a ha=>M9 a3 am a ha) h
def V (M:ℕ) (A:W ℕ) (K:ℕ) (d:W ℕ):Prop:=∀ (zs:W ℕ) (S:ad ℕ),zs.length<=K->S ⊆ l6 M A->(∀ r ∈ d,r&&&M ∈ S)->¬ n4 (e8 M) (g2 M) (g4&&&M) 1 0 zs S
lemma T8 {M K:ℕ} {A:W ℕ} (h:V M A K []) :
  U M A K:=by
 intro hb;obtain ⟨zs,e,S,hS,d⟩:=Yr hb;exact h zs S e hS (fun _ hr=>nomatch hr) d
lemma Zb (w:ℕ) {M K:ℕ} {A A' f:W ℕ}
  (hA:A.all (fun a=>a==w||A'.contains a)=AB)
  (h1:V M A' K f) (h2:V M A K (w::f)):V M A K f:=by
 intro zs S h hS d e
 by_cases hw:w&&&M ∈ S
 . refine h2 zs S h hS ?_ e;intro r hr;rcases aN.mp hr with rfl | hr'
   . exact hw
   . exact d r hr'
 . refine h1 zs S h ?_ d e;intro x hx;have g:=hS hx;simp only[l6,bi,aF,az] at g ⊢;obtain ⟨⟨a,ha,rfl⟩,h0,h1'⟩:=g;refine ⟨⟨a,?_,rfl⟩,h0,h1'⟩;have hb:=bt.mp hA a ha;simp only[af,beq_iff_eq,bu] at hb;rcases hb with rfl | hmem
   . exact absurd hx hw
   . exact hmem
def H6 (M:ℕ) (d:W ℕ) (l:W I):ac:=d.all (fun r=>(l.map I.tt).contains (land r M))
def l8 (M d:ℕ) (f:W (ℕ×ℕ)) (A:W ℕ):W I :=
 let e:=t4 M d (AH i7)
 let raw:=(A.map (fun x=>land x M)).filter (fun y=>!beq y 0&&!beq y M)
 (u9 raw []).map (E8 e f)
def x6 (M d h k i j K:ℕ) (e:W (ℕ×ℕ)) (f:W I)
  (A:W ℕ):ac :=
 let g:=t4 M d (AH i7)
 beq (land M c7) M &&
 beq d (land g4 M)&&!beq d 0&&!beq d M &&
 beq h (xor M d) &&
 beq k (2^g.length - 1) &&
 beq i (f7 e.length) &&
 beq j (l4 K e) &&
 ble K 15 &&
 e.all (fun p=>beq (land p.1 M) p.1 &&
  !beq (land g4 p.1) 0&&!beq (land g4 p.1) p.1 &&
  ble 1 p.2&&ble p.2 (16+K)) &&
 decide (f.map I.tt).Nodup &&
 f.all (D9 M g e) &&
 A.all (fun x=>let y:=land x M;beq y 0||beq y M||(f.map I.tt).contains y) &&
 f.all (fun w=>(A.map (fun x=>land x M)).contains w.tt)
def d5 (M d g j h i K:ℕ) (e:W (ℕ×ℕ)):ac :=
 let f:=t4 M d (AH i7)
 beq (land M c7) M &&
 beq d (land g4 M)&&!beq d 0&&!beq d M &&
 beq g (xor M d) &&
 beq j (2^f.length - 1) &&
 beq h (f7 e.length) &&
 beq i (l4 K e) &&
 ble K 15 &&
 e.all (fun p=>beq (land p.1 M) p.1 &&
  !beq (land g4 p.1) 0&&!beq (land g4 p.1) p.1 &&
  ble 1 p.2&&ble p.2 (16+K))
def j3 (M d f g:ℕ):ac :=
 let e:=t4 M d (AH i7)
 beq (land M c7) M &&
 beq d (land g4 M)&&!beq d 0&&!beq d M &&
 beq f (xor M d) &&
 beq g (2^e.length - 1)
def a8 (M e f K:ℕ) (d:W (ℕ×ℕ)):ac :=
 beq e (f7 d.length) &&
 beq f (l4 K d) &&
 ble K 15 &&
 d.all (fun p=>beq (land p.1 M) p.1 &&
  !beq (land g4 p.1) 0&&!beq (land g4 p.1) p.1 &&
  ble 1 p.2&&ble p.2 (16+K))
lemma b3 {M d e i g h K:ℕ} {f:W (ℕ×ℕ)}
  (hb:j3 M d e i=AB)
  (hl:a8 M g h K f=AB) :
  d5 M d e i g h K f=AB:=by
 unfold d5;unfold j3 at hb;unfold a8 at hl;simp only[ah] at hb hl ⊢;exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨hb.1.1.1.1.1,hb.1.1.1.1.2⟩,hb.1.1.1.2⟩,hb.1.1.2⟩,hb.1.2⟩,hb.2⟩,hl.1.1.1⟩,hl.1.1.2⟩,hl.1.2⟩,hl.2⟩
lemma Yx (M d g j h i K:ℕ) (f:W (ℕ×ℕ)) (e:W I)
  (A:W ℕ) :
  x6 M d g j h i K f e A =
   (d5 M d g j h i K f &&
   decide (e.map I.tt).Nodup &&
   e.all (D9 M (t4 M d (AH i7)) f) &&
   A.all (fun x=>let y:=land x M;beq y 0||beq y M||(e.map I.tt).contains y) &&
   e.all (fun w=>(A.map (fun x=>land x M)).contains w.tt)):=rfl
lemma Ek:∀ (xs d:W ℕ) (y:ℕ),y ∈ u9 xs d<->y ∈ xs\/y ∈ d:=by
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
lemma Yy:∀ (xs d:W ℕ),d.Nodup->(u9 xs d).Nodup:=by
 intro xs
 induction xs with
 | nil=>intro d h;rw[u9];exact List.nodup_reverse.mpr h
 | cons x xs ih =>
  intro d h
  by_cases hc:d.contains x=AB
  . rw[u9,ite_eq_left hc];exact ih d h
  . rw[u9,ite_eq_right hc];exact ih _ (bf.mpr ⟨fun hx=>hc (bu.mpr hx),h⟩)
lemma cP (d e:W (ℕ×ℕ)) (w:ℕ):(E8 d e w).tt=w:=rfl
lemma aD (d e:W (ℕ×ℕ)) :
  ∀ L:W ℕ,(L.map (E8 d e)).map I.tt=L:=by
 intro L
 induction L with
 | nil=>rfl
 | cons x L ih=>simp only[bL,ih,cP]
lemma Eo (M d:ℕ) (e:W (ℕ×ℕ)) (A:W ℕ) :
  (l8 M d e A).map I.tt =
   u9 ((A.map (fun x=>land x M)).filter (fun y=>!beq y 0&&!beq y M)) [] :=
 aD _ _ _
lemma aB {M:ℕ} {d e:W (ℕ×ℕ)} {y:ℕ} (hy:land y M=y)
  (h0:beq y 0=AC) (h1:beq y M=AC) :
  D9 M d e (E8 d e y)=AB:=by
 unfold D9 E8;simp only[hy,h0,h1,aj,Nat.beq_refl,ap]
lemma Em {M d:ℕ} {e:W (ℕ×ℕ)} {A:W ℕ} {w:I}
  (hw:w ∈ l8 M d e A) :
  ∃ x ∈ A,w=E8 (t4 M d (AH i7)) e (land x M) /\
   beq (land x M) 0=AC/\beq (land x M) M=AC:=by
 simp only[l8,az] at hw;obtain ⟨y,hy,rfl⟩:=hw;have h:=(Ek _ [] y).mp hy
 simp only[List.not_mem_nil,or_false,ca,az,ah,
  cj] at h
 obtain ⟨⟨x,hx,rfl⟩,h0,h1⟩:=h;exact ⟨x,hx,rfl,h0,h1⟩
lemma W0 {M d f j g i K:ℕ} {e:W (ℕ×ℕ)} {A:W ℕ}
  (h:d5 M d f j g i K e=AB) :
  x6 M d f j g i K e (l8 M d e A) A=AB:=by
 rw[Yx,h,ak];simp only[ah,decide_eq_true_eq,bt];refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩
 . rw[Eo];exact Yy _ _ List.nodup_nil
 . intro w hw;obtain ⟨x,_,rfl,h0,h1⟩:=Em hw;exact aB (by rw[i1,i1,bn,cm]) h0 h1
 . intro x hx
   show (beq (land x M) 0||beq (land x M) M ||
    ((l8 M d e A).map I.tt).contains (land x M))=AB
   rw[Eo]
   cases h0:beq (land x M) 0
   . cases h1:beq (land x M) M
     . simp only[ao];apply bu.mpr;apply (Ek _ _ _).mpr;left;simp only[ca,az,ah,cj];exact ⟨⟨x,hx,rfl⟩,h0,h1⟩
     . simp
   . simp
 . intro w hw;obtain ⟨x,hx,rfl,_,_⟩:=Em hw;exact bu.mpr (az.mpr ⟨x,hx,rfl⟩)
lemma J {α:Type} {P:α->Prop} {a:α} {l:W α} (ha:P a) (hl:∀ x ∈ l,P x) :
 ∀ x ∈ a::l,P x:=aL ha hl
lemma Yc {M K:ℕ} {A d req':W ℕ}
  (e:req'.all (fun r=>d.contains r)=AB) (h:V M A K req'):V M A K d :=
 fun zs S i hS f g =>
  h zs S i hS (fun r hr=>f r (bu.mp (bt.mp e r hr))) g
lemma Wx {M K:ℕ} {A:W ℕ} (e:W ℕ) (h:U M A K) :
  V M A K e:=by
 intro zs S f hS _ d;exact h (D0 (N1 (De (n9 d)) f (le_refl 1)) hS)
lemma Ej {M d xe zv m o K:ℕ} {e:W (ℕ×ℕ)} {z:W I}
  {A zu:W ℕ}
  (zr:x6 M d xe zv m o K e z A=AB)
  (hL:∀ p ∈ e,U p.1 A (p.2 - 1))
  (xb:∀ l ∈ z.sublists.filter (fun l=>H6 M zu l&&x4 zv m o K l),
   ∀ zs:W ℕ,zs.length<=K->¬ n4 (e8 M) (g2 M) d 1 0 zs (l.map I.tt).toFinset) :
  V M A K zu:=by
 unfold x6 at zr
 simp only[ah,cj,beq_eq,ble_eq,i1,r3,
  decide_eq_true_eq,bt,af,bu] at zr
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨zh,k⟩,xi⟩,xh⟩,hngoal⟩,xd⟩,x1⟩,x2⟩,hK15⟩,zi⟩,
  zk⟩,zj⟩,zf⟩,ze⟩:=zr
 have ya:d≠0:=fun he=>by simp[he] at xi
 have y2:d≠M:=fun he=>by simp[he] at xh
 let i:=t4 M d (AH i7)
 have v:∀ pq ∈ i,M.testBit pq.1=AB/\d.testBit pq.1=AB /\
   M.testBit pq.2=AB/\d.testBit pq.2=AC:=W4 M d (AH i7)
 have z1:∀ p ∈ e,p.1&&&M=p.1/\d&&&p.1≠0/\d&&&p.1≠p.1 /\
   1<=p.2/\¬ k7 (e8 p.1) (g2 p.1) (d&&&p.1) (p.2 - 1) 1 (l6 p.1 A):=by
  intro p hp;obtain ⟨⟨⟨⟨zg,xq⟩,xp⟩,xk⟩,_⟩:=zi p hp
  have z2:d&&&p.1=g4&&&p.1:=by
   rw[k,bn,bo M p.1,zg]
  refine ⟨zg,?_,?_,xk,?_⟩
  . rw[z2];intro he;simp[he] at xq
  . rw[z2];intro he;simp[he] at xp
  . rw[z2];exact hL p hp
 have y:∀ p ∈ e,1<=p.2/\p.2<=16+K:=by
  intro p hp;have hc:=zi p hp;exact ⟨hc.1.2,hc.2⟩
 intro zs S t xa xr xc;rw[<- k] at xc;let l:=z.filter (fun w=>decide (w.tt ∈ S));have zy:l ∈ z.sublists:=List.mem_sublists.mpr List.filter_sublist
 have za:(l.map I.tt).Nodup:=by
  have xj:(l.map I.tt).Sublist (z.map I.tt):=List.Sublist.map I.tt List.filter_sublist;exact zk.sublist xj
 have j:∀ w ∈ l,d9 M i e w:=fun w hw =>
  N5 (zj w (ca.mp hw).1)
 have zq:(l.map I.tt).toFinset=S:=by
  ext x;simp only[l,aF,az,ca,decide_eq_true_eq];constructor
  . rintro ⟨w,⟨_,xz⟩,rfl⟩;exact xz
  . intro xo;have zl:=xa xo;simp only[l6,bi,aF,az] at zl;rcases zl with ⟨⟨u,zd,rfl⟩,xx,xw⟩;rcases zf u zd with (h0 | h1) | s
    . exact absurd h0 xx
    . exact absurd h1 xw
    . obtain ⟨w,xf,zm⟩:=az.mp s;exact ⟨w,⟨xf,zm.symm ▸ xo⟩,zm⟩
 have hpor':n4 (e8 M) (g2 M) d 1 0 zs (l.map I.tt).toFinset:=zq ▸ xc;have htr':=n9 hpor'
 have zt:l.length<=K+1:=by
  have:=o4 htr';rw[bR za,cb] at this;omega
 have xn:=L8 K e (by omega)
  (fun p hp=>⟨(y p hp).1,by have:=(y p hp).2;omega⟩)
 have zo:=H1 j (by omega)
 have zb:=m0 e.length (l4 K e) (f8 l) xn.1 zo.1 (fun g f=>by
  have s:e.getD g (0,0) ∈ e:=by
   rw[cw,cx f];exact cc f
  have:=y _ s;rw[xn.2 g f,(zo.2 g f).1];have:=(zo.2 g f).2;omega)
 have zz:q5 (fun M'=>l6 M' A) e K 1 (o - f8 l) l:=by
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
  rw[x1];exact C7 (avM_fn:=fun M'=>l6 M' A) z1 za j zz htr' t
 have yh:l.isEmpty=AC:=by
  cases hl:l
  . exfalso;have h1:=C5 v j htr';rw[hl,z5] at h1
    have zx:0 < i.length:=by
     have xt:∃ b < i7,M.testBit b=AB/\d.testBit b=AB:=by
      by_contra zc;push Not at zc;apply ya;apply aw;intro b;rw[cp]
      by_cases hb':b < i7
      . by_cases z0:M.testBit b=AB
        . exact df.mpr (zc b hb' z0)
        . have xl:M.testBit b=AC:=df.mpr z0;rw[k,ar,xl,br]
      . have z0:M.testBit b=AC:=by
         have:=congrArg (fun n=>n.testBit b) zh;rw[ar,y9] at this;simp[hb'] at this;exact this
        rw[k,ar,z0,br]
     have xu:∃ b < i7,M.testBit b=AB/\d.testBit b=AC:=by
      by_contra zc;push Not at zc;apply y2;apply aw;intro b
      by_cases hb':b < i7
      . by_cases z0:M.testBit b=AB
        . have y1:d.testBit b=AB:=by
           cases h:d.testBit b
           . exact absurd h (zc b hb' z0)
           . rfl
          rw[y1,z0]
        . have xl:M.testBit b=AC:=df.mpr z0;rw[k,ar,xl,br]
      . have z0:M.testBit b=AC:=by
         have:=congrArg (fun n=>n.testBit b) zh;rw[ar,y9] at this;simp[hb'] at this;exact this
        rw[k,ar,z0,br]
     obtain ⟨p,xk,yf,ye⟩:=xt;obtain ⟨q,yd,yc,yb⟩:=xu
     have s:(p,q) ∈ i:=by
      simp only[i,V3,H0,BF,az,ca,List.mem_range,
       ah,cj]
      exact ⟨p,⟨xk,yf,ye⟩,q,⟨yd,yc,yb⟩,rfl⟩
     exact List.length_pos_of_mem s
    have hpow:1 < 2^i.length:=Nat.one_lt_pow (Nat.ne_of_gt zx) (by decide);omega
  . rfl
 have yg:x4 zv m o K l=AB:=by
  unfold x4;simp only[yh,aj,ak,ah,ble_eq,beq_eq,i1];refine ⟨⟨⟨zt,xm⟩,?_⟩,?_⟩
  . rw[xd]
    cases xv:beq l.length (K+1)
    . simp only[aj];exact C5 v j htr'
    . simp only[ai];exact A9 v za j htr' t (beq_eq.mp xv)
  . split_ifs with h
    . rw[xd];exact U6 v za j htr' t h
    . rfl
 have zw:H6 M zu l=AB:=by
  simp only[H6,bt,i1,bu];intro r hr;have xs:=xr r hr;rw[<- zq] at xs;exact aF.mp xs
 have zp:l ∈ z.sublists.filter (fun l=>H6 M zu l&&x4 zv m o K l) :=
  ca.mpr ⟨zy,by simp[zw,yg]⟩
 exact xb l zp zs t hpor'
lemma Xo {M d ze zn o j K:ℕ} {e:W (ℕ×ℕ)} {f:W I}
  {A:W ℕ}
  (zt:x6 M d ze zn o j K e f A=AB)
  (hL:∀ p ∈ e,U p.1 A (p.2 - 1))
  (zv:x4 zn o j K f=AB ->
   !k8 M d ze zn o K AB 0 (sub j (f8 f)) f=AB) :
  V M A K A:=by
 unfold x6 at zt
 simp only[ah,cj,beq_eq,ble_eq,i1,r3,
  decide_eq_true_eq,bt,af,bu] at zt
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨zk,t⟩,xb⟩,xa⟩,zx⟩,zr⟩,zj⟩,zy⟩,hK15⟩,zl⟩,
  g⟩,zm⟩,zg⟩,z2⟩:=zt
 have xm:d≠0:=fun he=>by simp[he] at xb
 have xl:d≠M:=fun he=>by simp[he] at xa
 let s:=t4 M d (AH i7)
 have r:∀ pq ∈ s,M.testBit pq.1=AB/\d.testBit pq.1=AB /\
   M.testBit pq.2=AB/\d.testBit pq.2=AC:=W4 M d (AH i7)
 have v:∀ p ∈ e,p.1&&&M=p.1/\d&&&p.1≠0/\d&&&p.1≠p.1 /\
   1<=p.2/\¬ k7 (e8 p.1) (g2 p.1) (d&&&p.1) (p.2 - 1) 1 (l6 p.1 A):=by
  intro p hp;obtain ⟨⟨⟨⟨zh,xk⟩,xj⟩,xc⟩,_⟩:=zl p hp
  have zb:d&&&p.1=g4&&&p.1:=by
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
 have m:∀ w ∈ f,d9 M s e w:=fun w hw=>N5 (zm w hw)
 have xe:(f.map I.tt).toFinset=S:=by
  rw[<- xf];ext x;simp only[l,aF,az,ca,decide_eq_true_eq];constructor
  . rintro ⟨w,⟨_,xv⟩,rfl⟩;exact xv
  . intro xi;have zo:=zz xi;simp only[l6,bi,aF,az] at zo;rcases zo with ⟨⟨u,z1,rfl⟩,xt,xs⟩;rcases zg u z1 with (h0 | h1) | y
    . exact absurd h0 xt
    . exact absurd h1 xs
    . obtain ⟨w,x2,zp⟩:=az.mp y;exact ⟨w,⟨x2,zp.symm ▸ xi⟩,zp⟩
 have hpor':n4 (e8 M) (g2 M) d 1 0 zs (f.map I.tt).toFinset:=xe ▸ x1;have htr':=n9 hpor'
 have zu:f.length<=K+1:=by
  have:=o4 htr';rw[bR g,cb] at this;omega
 have xh:=L8 K e (by omega)
  (fun p hp=>⟨(z0 p hp).1,by have:=(z0 p hp).2;omega⟩)
 have zq:=H1 m (by omega)
 have zc:=m0 e.length (l4 K e) (f8 f) xh.1 zq.1 (fun k i=>by
  have y:e.getD k (0,0) ∈ e:=by
   rw[cw,cx i];exact cc i
  have:=z0 _ y;rw[xh.2 k i,(zq.2 k i).1];have:=(zq.2 k i).2;omega)
 have zi:q5 (fun M'=>l6 M' A) e K 1 (j - f8 f) f:=by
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
  rw[zj];exact C7 (avM_fn:=fun M'=>l6 M' A) v g m zi htr' z
 have yb:f.isEmpty=AC:=by
  cases hl:f
  . exfalso;have h1:=C5 r m htr';rw[hl,z5] at h1
    have zw:0 < s.length:=by
     have xp:∃ b < i7,M.testBit b=AB/\d.testBit b=AB:=by
      by_contra zd;push Not at zd;apply xm;apply aw;intro b;rw[cp]
      by_cases hb':b < i7
      . by_cases za:M.testBit b=AB
        . exact df.mpr (zd b hb' za)
        . have xd:M.testBit b=AC:=df.mpr za;rw[t,ar,xd,br]
      . have za:M.testBit b=AC:=by
         have:=congrArg (fun n=>n.testBit b) zk;rw[ar,y9] at this;simp[hb'] at this;exact this
        rw[t,ar,za,br]
     have xq:∃ b < i7,M.testBit b=AB/\d.testBit b=AC:=by
      by_contra zd;push Not at zd;apply xl;apply aw;intro b
      by_cases hb':b < i7
      . by_cases za:M.testBit b=AB
        . have xw:d.testBit b=AB:=by
           cases h:d.testBit b
           . exact absurd h (zd b hb' za)
           . rfl
          rw[xw,za]
        . have xd:M.testBit b=AC:=df.mpr za;rw[t,ar,xd,br]
      . have za:M.testBit b=AC:=by
         have:=congrArg (fun n=>n.testBit b) zk;rw[ar,y9] at this;simp[hb'] at this;exact this
        rw[t,ar,za,br]
     obtain ⟨p,xc,y2,y1⟩:=xp;obtain ⟨q,xz,xy,xx⟩:=xq
     have y:(p,q) ∈ s:=by
      simp only[s,V3,H0,BF,az,ca,List.mem_range,
       ah,cj]
      exact ⟨p,⟨xc,y2,y1⟩,q,⟨xz,xy,xx⟩,rfl⟩
     exact List.length_pos_of_mem y
    have hpow:1 < 2^s.length:=Nat.one_lt_pow (Nat.ne_of_gt zw) (by decide);omega
  . rfl
 have ya:x4 zn o j K f=AB:=by
  unfold x4;simp only[yb,aj,ak,ah,ble_eq,beq_eq,i1];refine ⟨⟨⟨zu,xg⟩,?_⟩,?_⟩
  . rw[zr]
    cases xr:beq f.length (K+1)
    . simp only[aj];exact C5 r m htr'
    . simp only[ai];exact A9 r g m htr' z (beq_eq.mp xr)
  . split_ifs with h
    . rw[zr];exact U6 r g m htr' z h
    . rfl
 have h1:=Dx (avM_fn:=fun M'=>l6 M' A) xm xl r v K AB 0
  (j - f8 f) zs f g m zi hpor' z
 rw[<- zx,<- zr,<- zj] at h1;have h2:=zv ya;change !k8 M d ze zn o K AB 0 (j - f8 f) f=AB at h2;rw[h1] at h2;exact Bool.noConfusion h2
lemma C4 {M d f j g h K:ℕ} {e:W (ℕ×ℕ)} {A:W ℕ}
  (k:d5 M d f j g h K e=AB)
  (hL:∀ p ∈ e,U p.1 A (p.2 - 1))
  (i:([⟨0,sub h (f8 (l8 M d e A)),l8 M d e A⟩]:W i2).all
   (fun s=>!k8 M d f j g K AB s.ls s.pz s.ws)=AB) :
  V M A K A :=
 Xo (W0 k) hL (fun _=>by simpa using i)
lemma Xq {K m:ℕ}
  (d:a3.all (fun x=>(land x c7==x)&&(x != 0)&&(x != c7))=AB)
  (h:V c7 (B m) K (B m)) (zs:W ℕ) (hk:zs.length<=K) :
  ¬ n4 (e8 c7) (g2 c7) g4 1 0 zs (B m).toFinset:=by
 have valid {x:ℕ} (hx:x ∈ B m):x&&&c7=x/\x≠0/\x≠c7:=by
  have hp:=bt.mp d x (M9 a3 m x hx);simpa[ah,i1,and_assoc] using hp
 have ht:g4&&&c7=g4:=F9.2.2;rw[<- ht];apply h zs (B m).toFinset hk
 . intro x hx;have hm:=aF.mp hx;have hp:=valid hm;exact bi.mpr ⟨aF.mpr (az.mpr ⟨x,hm,hp.1⟩),hp.2⟩
 . intro x hx;rw[(valid hx).1];exact aF.mpr hx
lemma d0 {M k:ℕ} {A A':W ℕ} (h:A.all (fun a=>A'.contains a)=AB) (h':U M A' k):U M A k:=Xu h h'
lemma b8 (am:ℕ) {M k:ℕ} (h:d4 M k):U M (B am) k:=Xd am h
lemma c6 {M k:ℕ} (h:d4 M k):U M a3 k:=h
lemma d6 {M k:ℕ} (h:U M a3 k):d4 M k:=h
lemma c4 (w:ℕ) {M K:ℕ} {A A' d:W ℕ}
 (hA:A.all (fun a=>a==w||A'.contains a)=AB) (h1:V M A' K d) (h2:V M A K (w::d)):V M A K d:=Zb w hA h1 h2
lemma c0 {M K:ℕ} {A d req':W ℕ} (e:req'.all (fun r=>d.contains r)=AB) (h:V M A K req'):V M A K d:=Yc e h
lemma l9 {M K:ℕ} {A:W ℕ} (d:W ℕ) (h:U M A K):V M A K d:=Wx d h
lemma i9 {M K:ℕ} {A:W ℕ} (h:V M A K []):U M A K:=T8 h
lemma O {a b:ac} (h:(a&&b)=AB):a=AB:=(ah a b ▸ h).1
lemma N {a b:ac} (h:(a&&b)=AB):b=AB:=(ah a b ▸ h).2
lemma G {a b c d:ac} (h:(((a&&b)&&c)&&d)=AB):a=AB:=O (O (O h))
lemma F {a b c d:ac} (h:(((a&&b)&&c)&&d)=AB):b=AB:=N (O (O h))
lemma E {a b c d:ac} (h:(((a&&b)&&c)&&d)=AB):c=AB:=N (O h)
lemma H {a b c d:ac} (h:(((a&&b)&&c)&&d)=AB):d=AB:=N h
def O4 (M:ℕ) (A:W ℕ):W ℕ:=(A.map (fun a=>land a M)).filter (fun y=>!beq y 0&&!beq y M)
lemma Db {M:ℕ} {A:W ℕ} {x:ℕ} :
  x ∈ O4 M A<->x ∈ l6 M A:=by
 simp only[O4,l6,ca,az,bi,aF,
  ah,cj,i1]
 constructor
 . rintro ⟨⟨a,ha,rfl⟩,h0,h1⟩;exact ⟨⟨a,ha,rfl⟩,fun h=>by simp[h] at h0,fun h=>by simp[h] at h1⟩
 . rintro ⟨⟨a,ha,rfl⟩,h0,h1⟩;exact ⟨⟨a,ha,rfl⟩,df.mpr (fun h=>h0 (beq_eq.mp h)),df.mpr (fun h=>h1 (beq_eq.mp h))⟩
def Y (n:ℕ):W (ℕ×ℕ):=if h:n=0 then [] else (n % 64,(n/64) % 64)::Y (n/4096)
def X (xs:W (ℕ×ℕ)) (M M':ℕ) (A A':W ℕ):ac:=beq (m8 xs M) M'&&beq (m8 xs (land g4 M)) (land g4 M')&&(O4 M A).all (fun x=>(O4 M' A').contains (m8 xs x))
lemma Z {xs:W (ℕ×ℕ)} {M M' k:ℕ} {A A':W ℕ}
  (d:X xs M M' A A'=AB)
  (h:U M' A' k):U M A k:=by
 unfold X at d;simp only[ah,beq_eq,i1,bt,bu] at d;obtain ⟨⟨hM,hT⟩,e⟩:=d;intro hb;have hb':=Xn xs M (g4&&&M) k 1 (l6 M A) hb;rw[hM,hT] at hb';apply h;apply D0 hb';intro y hy;obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hy;exact Db.mp (e x (Db.mpr hx))
lemma V7:∀ (xs:W ℕ) (m:ℕ),xs.Nodup->(z7 xs m).Nodup
 | [],_,_=>List.nodup_nil
 | x::xs,m,d=>by
  rw[bf] at d
  unfold z7
  split_ifs
  . rw[bf]
    exact ⟨fun e=>d.1 (M9 xs (m/2) x e),V7 xs (m/2) d.2⟩
  . exact V7 xs (m/2) d.2
def g6 (M_sub K_sub K:ℕ) (A:W ℕ):ac:=beq (land M_sub c7) M_sub&&!beq (land g4 M_sub) 0&&!beq (land g4 M_sub) M_sub&&ble K ((A.filter (fun u=>g1 M_sub u)).length+K_sub)
lemma g9 {M_sub K_sub K m:ℕ}
  (p:a3.all (fun x=>(land x c7==x)&&(x != 0)&&(x != c7))=AB)
  (z1:a3.Nodup)
  (d:g6 M_sub K_sub K (B m)=AB)
  (hL:U M_sub (B m) K_sub) :
  V c7 (B m) K (B m):=by
 unfold g6 at d;simp only[ah,cj,beq_eq,ble_eq,i1] at d;obtain ⟨⟨⟨j,o⟩,n⟩,hlen_ge⟩:=d;have z0:g4&&&M_sub≠0:=fun h=>by simp[h] at o
 have z:g4&&&M_sub≠M_sub:=fun h=>by simp[h] at n
 have ht:g4&&&c7=g4:=F9.2.2
 have valid {x:ℕ} (hx:x ∈ B m):x&&&c7=x/\x≠0/\x≠c7:=by
  have hp:=bt.mp p x (M9 a3 m x hx);simpa[ah,i1,and_assoc] using hp
 intro zs S hzs_le i s k;rw[ht] at k
 have r:S=(B m).toFinset:=by
  ext x;constructor
  . intro hx;have v:=i hx;simp only[l6,bi,aF,az] at v;rcases v with ⟨⟨u,hu,rfl⟩,_,_⟩;rw[(valid hu).1];exact aF.mpr hu
  . intro hx;have hu:=aF.mp hx;have hr:=s x hu
    rwa [(valid hu).1] at hr
 subst r;have y:=n9 k
 have g:∀ t ∈ (B m).toFinset,j9 M_sub (l6 M_sub (B m)) (t&&&M_sub):=by
  intro t l;have hu:=aF.mp l
  by_cases h0:t&&&M_sub=0
  . exact inl h0
  . by_cases h1:t&&&M_sub=M_sub
    . exact inr (inl h1)
    . exact inr (inr (bi.mpr ⟨aF.mpr (az.mpr ⟨t,hu,rfl⟩),h0,h1⟩))
 obtain ⟨mc,hmc_le,z2⟩:=Dc j z0 z zs 1 (B m).toFinset (l6 M_sub (B m)) y g;have q:(B m).Nodup:=V7 a3 m z1
 have f:((B m).toFinset.filter (fun w=>g1 M_sub w=AB)) =
   ((B m).filter (fun w=>g1 M_sub w)).toFinset:=by
  ext x;simp
 have hflt_card:((B m).toFinset.filter (fun w=>g1 M_sub w=AB)).card =
   ((B m).filter (fun w=>g1 M_sub w)).length:=by
  rw[f,bR (q.filter _)]
 have e:mc<=K_sub:=by omega
 exact hL (N1 z2 e (le_refl 1))
def D2 (e d K:ℕ) (g:W ℕ) (M:ℕ) :
  W I->W ℕ->ℕ->ℕ->ℕ->W I->W i2
 | [],_,len,pz,cut1,f =>
   AA (motive:=fun _=>W i2) []
    (let l:=f.reverse
     AA (motive:=fun _=>W i2) [] [⟨0,pz,l⟩]
      (AA
       (AA AB (l5 e l) (beq len K))
       (beq (c8 AC l) e)
       (beq len (K+1))))
    (!f.isEmpty&&beq cut1 e)
 | w::ws,sufs,len,pz,cut1,f =>
   AE (motive:=fun _=>W i2) []
    (fun h sufsTl _ =>
     let om :=
      AA (motive:=fun _=>W i2)
       (AA (motive:=fun _=>W i2) []
        (D2 e d K g M ws sufsTl len pz cut1 f)
        (beq (lor cut1 h) e))
       []
       (g.any (fun r=>beq (land r M) w.tt))
     let incl :=
      AA (motive:=fun _=>W i2) []
       (K7 (sub pz w.c) fun pz' =>
        AA (motive:=fun _=>W i2) []
         (K7 (lor cut1 w.s1) fun cut1' =>
          AA (motive:=fun _=>W i2) []
           (D2 e d K g M ws sufsTl (succ len) pz' cut1' (w::f))
           (beq (lor cut1' h) e))
         (beq (land pz' d) d))
       (ble (succ len) (K+1))
     om++incl)
    sufs
def s9 (h e f K:ℕ) (g:W ℕ) (M:ℕ) (d:W I):W i2:=D2 h e K g M d (E0 AB d) 0 f 0 []
lemma Zz (l1 l2:W I):f8 (l1++l2)=f8 l1+f8 l2:=by
 induction l1 with
 | nil=>simp[f8]
 | cons w ws ih=>change w.c+f8 (ws++l2)=(w.c+f8 ws)+f8 l2;omega
lemma aI {M:ℕ} {d:W (ℕ×ℕ)} {e:W (ℕ×ℕ)} {w:I}
  (hw:d9 M d e w) (r:ℕ) (hr:d.length<=r):w.s1.testBit r=AC:=by
 rw[hw.hs1,hw.hlo,hw.hhi,ay,r7,r6];have hn:¬ r < d.length:=by omega
 simp[hn]
lemma U0 {M:ℕ} {e:W (ℕ×ℕ)} {f:W (ℕ×ℕ)} {d:ac}
  {ws:W I} (g:∀ w ∈ ws,d9 M e f w) (r:ℕ) (hr:e.length<=r) :
  (c8 d ws).testBit r=AC:=by
 rw[m1];simp only[AQ];intro w hw;have h1:=aI (g w hw) r hr
 cases d
 . change ¬ (w.s0.testBit r=AB);rw[(g w hw).hs0,ar,h1,br];decide
 . change ¬ (w.s1.testBit r=AB);rw[h1];decide
lemma Df {M:ℕ} {d:W (ℕ×ℕ)} {f:W (ℕ×ℕ)}
  {ws:W I} (g:∀ w ∈ ws,d9 M d f w) (h:c8 AC ws=2^d.length - 1) :
  c8 AB ws=2^d.length - 1:=by
 apply aw;intro r
 by_cases hr:r < d.length
 . have hm:(2^d.length - 1).testBit r=AB:=by rw[ax];simpa using hr
   rw[hm];have hf:=congrArg (fun x=>x.testBit r) h;rw[hm,m1,bz] at hf;obtain ⟨w,hw,e⟩:=hf;rw[m1,bz];refine ⟨w,hw,?_⟩;change w.s0.testBit r=AB at e;rw[(g w hw).hs0,ar,ah] at e;exact e.2
 . have i:d.length<=r:=by omega
   rw[U0 g r i,ax];simp[hr]
lemma Cz {M:ℕ} {d:W (ℕ×ℕ)} {e:W (ℕ×ℕ)}
  {l1 l2 ws:W I} (i:l2.Sublist ws)
  (h:∀ w ∈ l1,d9 M d e w) (g:∀ w ∈ ws,d9 M d e w)
  (f:c8 AB (l1++l2)=2^d.length - 1) :
  lor (c8 AB l1) (c8 AB ws)=2^d.length - 1:=by
 apply aw;intro r;change ((c8 AB l1)|||(c8 AB ws)).testBit r=_;rw[au]
 by_cases hr:r < d.length
 . have hm:(2^d.length - 1).testBit r=AB:=by rw[ax];simpa using hr
   rw[hm];have hf:=congrArg (fun x=>x.testBit r) f;rw[hm,y8,au,af] at hf;rcases hf with h1 | h2
   . rw[h1,an]
   . rw[m1,bz] at h2;obtain ⟨w,hw,l⟩:=h2
     have k:(c8 AB ws).testBit r=AB:=by
      rw[m1,bz];exact ⟨w,i.subset hw,l⟩
     rw[k,BV]
 . have j:d.length<=r:=by omega
   rw[U0 h r j,U0 g r j,ax];simp[hr]
lemma Xy {M K:ℕ} {l:W (ℕ×ℕ)} {d:W (ℕ×ℕ)}
  (hK15:K<=15) (h:∀ p ∈ d,1<=p.2/\p.2<=16+K)
  {p q:W I} (m:∀ w ∈ p,d9 M l d w) (o:∀ w ∈ q,d9 M l d w)
  (t:(p++q).length<=K+1)
  (hg:(l4 K d - f8 (p++q))&&&f7 d.length=f7 d.length) :
  (l4 K d - f8 p)&&&f7 d.length=f7 d.length:=by
 have u:=L8 K d (by omega)
  (fun r hr=>⟨(h r hr).1,by have:=(h r hr).2;omega⟩)
 have n:∀ w ∈ p++q,d9 M l d w:=fun w hw=>by
  rcases bp.mp hw with hp | hq
  . exact m w hp
  . exact o w hq
 have g:=H1 n (by omega);have j:=H1 m (by simp at t;omega)
 have i:=m0 d.length (l4 K d) (f8 (p++q)) u.1 g.1 (fun f e=>by
  have s:d.getD f (0,0) ∈ d:=by
   rw[cw,cx e];exact cc e
  have:=h _ s;rw[u.2 f e,(g.2 f e).1];have:=(g.2 f e).2;omega)
 have k:=m0 d.length (l4 K d) (f8 p) u.1 j.1 (fun f e=>by
  have s:d.getD f (0,0) ∈ d:=by
   rw[cw,cx e];exact cc e
  have:=h _ s;rw[u.2 f e,(j.2 f e).1];have:=(j.2 f e).2;simp at t;omega)
 rw[u5 d.length _ i.1] at hg;rw[u5 d.length _ k.1];intro f e;have h1:=hg f e;rw[i.2 f e,(g.2 f e).1] at h1;rw[k.2 f e,(j.2 f e).1]
 have hle_sl:h8 p f<=h8 (p++q) f:=by
  clear h1 i k g j u hg n m o t
  induction p with
  | nil=>simp[h8]
  | cons w ws ih=>simp only[ci,h8];exact Nat.add_le_add_left ih _
 omega
lemma Da {M K:ℕ} {e:W (ℕ×ℕ)} {lanes:W (ℕ×ℕ)} {zb:W ℕ}
  (zu:K<=15) (zj:∀ p ∈ lanes,1<=p.2/\p.2<=16+K) :
  ∀ (ws d l2:W I),
   l2.Sublist ws ->
   ((d.reverse++ws).map I.tt).Nodup ->
   (∀ w ∈ d.reverse++ws,d9 M e lanes w) ->
   H6 M zb (d.reverse++l2)=AB ->
   x4 (2^e.length - 1) (f7 lanes.length) (l4 K lanes) K (d.reverse++l2)=AB ->
   (⟨0,l4 K lanes - f8 (d.reverse++l2),d.reverse++l2⟩:i2) ∈
    D2 (2^e.length - 1) (f7 lanes.length) K zb M ws (E0 AB ws)
     d.length (l4 K lanes - f8 d.reverse) (c8 AB d.reverse) d:=by
 intro ws;induction ws with
 | nil =>
  intro d l2 t _ o _ q
  cases t
  simp only[List.append_nil] at o q ⊢;unfold x4 at q;simp only[ah,cj,ble_eq,beq_eq,i1] at q;obtain ⟨⟨⟨⟨zw,hlen⟩,hgd⟩,hnc⟩,zs⟩:=q
  have z2:(!d.isEmpty)=AB:=by
   cases d with
   | nil=>simp at zw
   | cons _ _=>rfl
  have zq:c8 AB d.reverse=2^e.length - 1:=by
   cases f:d.length.beq (K+1)
   . simp[f] at hnc;exact hnc
   . simp[f] at hnc;exact Df o hnc
  unfold D2
  have zi:(!d.isEmpty&&beq (c8 AB d.reverse) (2^e.length - 1))=AB:=by
   simp[z2,zq]
  have zh:AA
    (AA AB (l5 (2^e.length - 1) d.reverse) (beq d.length K))
    (beq (c8 AC d.reverse) (2^e.length - 1))
    (beq d.length (K+1))=AB:=by
   cases h1:d.length.beq (K+1)
   . simp only[g3]
     cases h2:d.length.beq K
     . rfl
     . simp only[↓reduceIte];have zt:d.length=K:=beq_eq.mp h2;simp[zt] at zs;exact zs
   . simp[h1] at hnc;exact beq_eq.mpr hnc
  rw[zi]
  change (⟨0,l4 K lanes - f8 d.reverse,d.reverse⟩:i2) ∈
   AA (motive:=fun _=>W i2) [] [⟨0,l4 K lanes - f8 d.reverse,d.reverse⟩]
    (AA
     (AA AB (l5 (2^e.length - 1) d.reverse) (beq d.length K))
     (beq (c8 AC d.reverse) (2^e.length - 1))
     (beq d.length (K+1)))
  rw[zh];exact List.mem_singleton_self _
 | cons w ws ih =>
  intro d l2 t zg o z1 q;have h:∀ x ∈ d.reverse,d9 M e lanes x:=fun x hx=>o x (List.mem_append_left _ hx);have zl:d9 M e lanes w:=o w (BE _ (List.mem_cons_self));have j:∀ x ∈ ws,d9 M e lanes x:=fun x hx=>o x (BE _ (ch _ hx))
  have zm:∀ x ∈ d.reverse++l2,d9 M e lanes x:=fun x hx=>by
   rcases bp.mp hx with ha | hl
   . exact h x ha
   . exact o x (BE _ (t.subset hl))
  have i:=q;unfold x4 at i;simp only[ah,cj,ble_eq,beq_eq,i1] at i
  have l:c8 AB (d.reverse++l2)=2^e.length - 1:=by
   have hnc:=i.1.2
   cases f:(d.length+l2.length).beq (K+1)
   . simp[f] at hnc;exact hnc
   . simp[f] at hnc;exact Df zm hnc
  rw[Zx AB (w::ws)];unfold D2;simp only[bp]
  cases t with
  | cons _ hsub' =>
   left
   have v:zb.any (fun r=>beq (land r M) w.tt)=AC:=by
    cases ze:zb.any (fun r=>beq (land r M) w.tt)
    . rfl
    . exfalso;obtain ⟨r,zn,zo⟩:=bz.mp ze;have g:=bt.mp z1 r zn;rw[bu] at g;have zc:land r M=w.tt:=beq_eq.mp zo;rw[zc] at g;rw[AY,List.nodup_append] at zg;obtain ⟨hnd1,zk,zp⟩:=zg;rw[bL,bf] at zk;rw[AY,bp] at g;rcases g with z0 | za
      . exact zp w.tt z0 w.tt (List.mem_cons_self) rfl
      . exact zk.1 ((List.Sublist.map I.tt hsub').subset za)
   have k:lor (c8 AB d.reverse) (c8 AB ws)=2^e.length - 1 :=
    Cz hsub' h j l
   simp only[v,k,Nat.beq_refl]
   have hnd':((d.reverse++ws).map I.tt).Nodup:=by
    have u:(d.reverse++ws).Sublist (d.reverse++(w::ws)) :=
     List.Sublist.append (List.Sublist.refl _) (List.sublist_cons_self w ws)
    exact zg.sublist (u.map I.tt)
   have hwf':∀ x ∈ d.reverse++ws,d9 M e lanes x:=fun x hx=>by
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
   have zd:f8 (w::d).reverse=f8 d.reverse+w.c:=by
    rw[be,Zz];change f8 d.reverse+(w.c+0)=_;omega
   have zf:sub (l4 K lanes - f8 d.reverse) w.c =
     l4 K lanes - f8 (w::d).reverse:=by
    rw[zd];exact Nat.sub_sub _ _ _
   have m:∀ x ∈ (w::d).reverse,d9 M e lanes x:=fun x hx=>by
    rw[be,bp,BO] at hx;rcases hx with ha | rfl
    . exact h x ha
    . exact zl
   have hwf_l2':∀ x ∈ l2',d9 M e lanes x:=fun x hx=>j x (hsub'.subset hx)
   have y:(l4 K lanes - f8 (w::d).reverse)&&&f7 lanes.length =
     f7 lanes.length:=by
    apply Xy zu zj m hwf_l2'
    . rw[n];exact i.1.1.1.2
    . rw[n];exact i.1.1.2
   have z:lor (c8 AB d.reverse) w.s1=c8 AB (w::d).reverse:=by
    rw[be,y8];change (c8 AB d.reverse)|||w.s1=(c8 AB d.reverse)|||(w.s1|||0);simp
   have k:lor (c8 AB (w::d).reverse) (c8 AB ws)=2^e.length - 1:=by
    apply Cz hsub' m j;rw[n];exact l
   simp only[s,g3,↓reduceIte,Y8,zf,i1,y,Nat.beq_refl,z,k]
   have hnd':(((w::d).reverse++ws).map I.tt).Nodup:=by
    simpa[be,bd] using zg
   have hwf':∀ x ∈ (w::d).reverse++ws,d9 M e lanes x:=by
    simpa[be,bd] using o
   have zr:=ih (w::d) l2' hsub' hnd' hwf' (by rw[n];exact z1) (by rw[n];exact q);simpa[n] using zr
lemma Yt {M e z1 zf k g K:ℕ} {d:W (ℕ×ℕ)} {m:W I}
  {A zr:W ℕ}
  (zc:x6 M e z1 zf k g K d m A=AB)
  (hL:∀ p ∈ d,U p.1 A (p.2 - 1))
  (zq:(s9 zf k g K zr M m).all
   (fun s=>!k8 M e z1 zf k K AB s.ls s.pz s.ws)=AB) :
  V M A K zr:=by
 have zz:=zc;unfold x6 at zc
 simp only[ah,cj,beq_eq,ble_eq,i1,r3,
  decide_eq_true_eq,bt,af,bu] at zc
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub,zv⟩,zx⟩,zw⟩,zo⟩,zi⟩,r⟩,t⟩,xb⟩,v⟩,
  n⟩,zd⟩,hcov_inpw⟩,z2⟩:=zc
 have xe:e≠0:=fun he=>by simp[he] at zx
 have xd:e≠M:=fun he=>by simp[he] at zw
 let z0:=t4 M e (AH i7)
 have zn:∀ pq ∈ z0,M.testBit pq.1=AB/\e.testBit pq.1=AB /\
   M.testBit pq.2=AB/\e.testBit pq.2=AC:=W4 M e (AH i7)
 have o:∀ p ∈ d,p.1&&&M=p.1/\e&&&p.1≠0/\e&&&p.1≠p.1 /\
   1<=p.2/\¬ k7 (e8 p.1) (g2 p.1) (e&&&p.1) (p.2 - 1) 1 (l6 p.1 A):=by
  intro p hp;obtain ⟨⟨⟨⟨za,xa⟩,x2⟩,xf⟩,_⟩:=v p hp
  have q:e&&&p.1=g4&&&p.1:=by
   rw[zv,bn,bo M p.1,za]
  refine ⟨za,?_,?_,xf,?_⟩
  . rw[q];intro he;simp[he] at xa
  . rw[q];intro he;simp[he] at x2
  . rw[q];exact hL p hp
 have i:∀ p ∈ d,1<=p.2/\p.2<=16+K:=fun p hp=>⟨(v p hp).1.2,(v p hp).2⟩;have x:∀ w ∈ m,d9 M z0 d w:=fun w hw=>N5 (zd w hw);apply Ej zz hL;intro l hl zs zl hpor';obtain ⟨z,zk⟩:=ca.mp hl;have j:l.Sublist m:=List.mem_sublists.mp z;obtain ⟨zm,zy⟩:=ah _ _ ▸ zk
 have ze:(⟨0,g - f8 l,l⟩:i2) ∈ s9 zf k g K zr M m:=by
  unfold s9;rw[zi,r,t]
  have h1:=Da xb i m [] l j
   (by simpa using n) (by simpa using x)
   (by simpa using zm) (by simpa[zi,r,t] using zy)
  simpa[f8,c8] using h1
 have zg:∀ w ∈ l,d9 M z0 d w:=fun w hw=>x w (j.subset hw);have zj:(l.map I.tt).Nodup:=n.sublist (j.map I.tt);have htr':=n9 hpor'
 have hcard_l:l.length<=K+1:=by
  have:=o4 htr';rw[bR zj,cb] at this;omega
 have x1:=L8 K d (by omega)
  (fun p hp=>⟨(i p hp).1,by have:=(i p hp).2;omega⟩)
 have zh:=H1 zg (by omega)
 have y:=m0 d.length (l4 K d) (f8 l) x1.1 zh.1 (fun h f=>by
  have zb:d.getD h (0,0) ∈ d:=by
   rw[cw,cx f];exact cc f
  have:=i _ zb;rw[x1.2 h f,(zh.2 h f).1];have:=(zh.2 h f).2;omega)
 have zp:q5 (fun M'=>l6 M' A) d K 1 (g - f8 l) l:=by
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
 have h1:=Dx (avM_fn:=fun M'=>l6 M' A) xe xd zn o K AB 0
  (g - f8 l) zs l zj zg zp hpor' zl
 rw[<- zo,<- zi,<- r] at h1;have h2:=bt.mp zq ⟨0,g - f8 l,l⟩ ze;change !k8 M e z1 zf k K AB 0 (g - f8 l) l=AB at h2;rw[h1] at h2;exact Bool.noConfusion h2
lemma b6 {M d g j f h K:ℕ} {e:W (ℕ×ℕ)} {A k:W ℕ}
  (l:d5 M d g j f h K e=AB)
  (hL:∀ p ∈ e,U p.1 A (p.2 - 1))
  (i:(s9 j f h K k M (l8 M d e A)).all
   (fun s=>!k8 M d g j f K AB s.ls s.pz s.ws)=AB) :
  V M A K k :=
 Yt (W0 l) hL i
lemma d8 {M d g j f h K:ℕ} {e:W (ℕ×ℕ)} {A:W ℕ}
  (k:d5 M d g j f h K e=AB)
  (hL:∀ p ∈ e,U p.1 A (p.2 - 1))
  (i:(s9 j f h K [] M (l8 M d e A)).all
   (fun s=>!k8 M d g j f K AB s.ls s.pz s.ws)=AB) :
  U M A K :=
 T8 (b6 k hL i)
lemma q3 {M d g j f h K:ℕ} {e:W (ℕ×ℕ)}
  (k:d5 M d g j f h K e=AB)
  (hL:∀ p ∈ e,d4 p.1 (p.2 - 1))
  (i:(s9 j f h K [] M (l8 M d e a3)).all
   (fun s=>!k8 M d g j f K AB s.ls s.pz s.ws)=AB) :
  d4 M K :=
 Dv (d8 k (fun p hp=>Yd (hL p hp)) i)
abbrev y4 (cell target ngoal m60 guard k:ℕ) (s:i2):ac :=
 !k8 cell target ngoal m60 guard k AB s.ls s.pz s.ws
abbrev Y1 (cell target ngoal m60 guard k:ℕ) (q:ac×i2):ac :=
 !k8 cell target ngoal m60 guard k q.1 q.2.ls q.2.pz q.2.ws
abbrev a5 (M T NG M60 GD BI K:ℕ) (req:W ℕ) (L:W (ℕ×ℕ)) (A:W ℕ):ac :=
 (s9 M60 GD BI K req M (l8 M T L A)).all (y4 M T NG M60 GD K)
lemma Zu {K u t:ℕ} {masks:W ℕ}
  (z1:d5 c7 g4 t u 0 0 K []=AB)
  (v:a3.all (fun x=>(land x c7==x)&&(x != 0)&&(x != c7))=AB)
  (z0:(s9 u 0 0 K [] c7 (l8 c7 g4 [] a3)).all
   (fun s=>masks.any (fun m=>s.ws.map I.tt==B m))=AB)
  (every:∀ m ∈ masks,V c7 (B m) K (B m)) :
  d4 c7 K:=by
 have d:=W0 (A:=a3) z1;have z:=d;unfold x6 at d
 simp only[ah,cj,beq_eq,ble_eq,i1,r3,
  decide_eq_true_eq,bt,af,bu] at d
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_,_⟩,_⟩,_⟩,_⟩,q⟩,hguard⟩,hbinit⟩,z2⟩,_⟩,
  i⟩,g⟩,_⟩,_⟩:=d
 let r:=t4 c7 g4 (AH i7)
 have k:∀ w ∈ l8 c7 g4 [] a3,d9 c7 r [] w :=
  fun w hw=>N5 (g w hw)
 apply Dv;apply T8;apply Ej z a4;intro l hl zs hz hp;obtain ⟨f,n⟩:=ca.mp hl;have p:l.Sublist (l8 c7 g4 [] a3):=List.mem_sublists.mp f;obtain ⟨o,y⟩:=ah _ _ ▸ n
 have j:(⟨0,0 - f8 l,l⟩:i2) ∈
   s9 u 0 0 K [] c7 (l8 c7 g4 [] a3):=by
  unfold s9
  have h1:=Da (lanes:=[]) z2 (fun _ h=>by cases h)
   (l8 c7 g4 [] a3) [] l p
   (by simpa using i) (by simpa using k)
   (by simpa using o) (by simpa[q,f7,l4] using y)
  rw[q];simpa[f8,c8,f7,l4] using h1
 have h:=bt.mp z0 ⟨0,0 - f8 l,l⟩ j;obtain ⟨m,hm,he⟩:=bz.mp h;have e:=beq_iff_eq.mp he;rw[e] at hp;exact Xq v (every m hm) zs hz hp
abbrev dg:=[(704815146,8)]
abbrev dh:=[(29444124699,10)]
abbrev di:=[(28353601562,9)]
abbrev dj:=[(13312050,8)]
abbrev dk:=[(62159818809,10)]
abbrev dl:=[(46903590955,10)]
abbrev dm:=[(45801971754,9)]
abbrev dn:=B 3583
abbrev dp:=B 3967
abbrev dq:=B 2047
abbrev dr:=B 4093
abbrev ds:=B 4079
abbrev dt:=B 4094
abbrev du:=B 4031
abbrev dv:=B 3071
abbrev dw:=B 4091
abbrev dx:=B 4087
abbrev dy:=B 3839
abbrev dz:=B 4063
abbrev ea:=B 3567
abbrev eb:=B 4015
abbrev ec:=B 2031
abbrev ed:=B 3582
abbrev ee:=B 4027
abbrev ef:=B 3965
abbrev eg:=B 3835
abbrev eh:=B 3838
abbrev ei:=B 3579
abbrev ej:=B 3070
abbrev ek:=B 2045
abbrev el:=B 4030
abbrev em:=B 3999
abbrev en:=B 3837
abbrev eo:=B 3966
abbrev ep:=B 3551
abbrev er:=B 3823
abbrev es:=B 4029
abbrev et:=B 3935
abbrev eu:=B 3055
abbrev ev:=B 3581
abbrev ew:=B 3069
abbrev ex:=B 3959
abbrev ey:=B 3063
abbrev ez:=B 2046
abbrev fa:=B 2039
abbrev fb:=B 3951
abbrev fc:=B 3831
abbrev fd:=B 3067
abbrev fe:=B 4023
abbrev ff:=B 3807
abbrev fg:=B 3575
abbrev fh:=B 3963
abbrev fj:=B 3039
abbrev fk:=B 2015
abbrev fl:=B 2043
abbrev fm:=67645734912
abbrev fo:=34905131040
abbrev fp:=1056964608
abbrev fq:=1090785345
abbrev fr:=8726282760
abbrev fs:=2181570690
abbrev ft:=258048
abbrev fu:=0xfffffffffffffffffffffffff
abbrev fv:=16515072
abbrev fw:=17452565520
abbrev fx:=0x7fffffffffffffff
abbrev fy:=0x7ffffffffffffffffffffffff
abbrev fz:=0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
abbrev ga:=0x3ffffffffffffffffffffffffffffffffffffff
abbrev gb:=0xffffffffffffffff
abbrev gc:=0xffffffffffffffffffffffffffffffffffffffffffffffffffffffff
abbrev gf:=0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffff
abbrev gg:=62292471424
abbrev gh:=15445690
abbrev gi:=33806217247
abbrev gj:=29444124699
abbrev gk:=0x820820820820820820
abbrev gl:=46903593707
abbrev gm:=46892321515
abbrev gn:=4363141380
abbrev gp:=59070447095
abbrev gq:=0x7ffffffff
abbrev gr:=46892494891
abbrev gu:=42530402343
abbrev gv:=0xfffffffffffffff
abbrev gw:=0x20820820
abbrev gx:=45801799722
abbrev gy:=63250341946
abbrev gz:=62174761017
abbrev ia:=59993193975
abbrev ib:=0x820820
abbrev ic:=50164064302
abbrev ie:=63265549952
abbrev ig:=64356335355
abbrev ii:=63265312384
abbrev ij:=46892497643
abbrev ik:=66521911357
abbrev il:=64356331579
abbrev im:=0xfffffffff
abbrev io:=0x8038db8897957cf15a10801404e45940731370b617196
abbrev ip:=63265308730
abbrev iq:=46182346795
abbrev ir:=63366479611
abbrev it:=0x820820820
abbrev iu:=50164067200
abbrev iv:=0xfffffffffffffffffffffffffffffffffffffff
abbrev iw:=1005563963
abbrev ix:=0x20820
abbrev iy:=851968050
abbrev iz:=45801802368
abbrev ja:=15032442894
abbrev jb:=16106188815
abbrev jc:=15711995
abbrev jd:=45097331328
abbrev je:=28353601562
abbrev jf:=704817834
abbrev jg:=67612434432
abbrev jh:=61069295616
abbrev ji:=0x20820820820820820820820820820820820820
abbrev jj:=732871360
abbrev jk:=0x8369b82120951538f
abbrev jl:=46903590955
abbrev jm:=38177341475
abbrev jn:=38168168675
abbrev jo:=38168166435
abbrev jp:=33286125535
abbrev jq:=28991139867
abbrev jr:=11568012483
abbrev js:=0xffffffffffffff
abbrev jt:=7516221447
abbrev ju:=0xffffffffffffffffffffffff
abbrev jv:=62277267072
abbrev jw:=32212379520
abbrev jx:=27262976025
abbrev jy:=60144225792
abbrev jz:=57996438912
abbrev kc:=45108166698
abbrev kd:=28353495066
abbrev ke:=22783467548
abbrev kf:=11022749699
abbrev kg:=0x820820820820
abbrev kh:=973316154
abbrev kk:=654471207
abbrev kl:=64340865083
abbrev km:=62159818809
abbrev kn:=56914485556
abbrev ko:=55616679987
abbrev kp:=54539059200
abbrev kq:=45801971754
abbrev kr:=44711448617
abbrev ks:=41886314535
abbrev kt:=35604136488
abbrev ku:=28991141595
abbrev kv:=25082032151
abbrev kx:=11299457219
abbrev ky:=0x3fffffffffffff
abbrev kz:=174762
abbrev la:=732868651
abbrev lc:=50164064256
abbrev ld:=46892318763
abbrev lf:=41886316992
abbrev lg:=35601252904
abbrev lh:=11995754507
abbrev li:=11291068611
abbrev lj:=9663713289
abbrev lk:=7633661952
abbrev ll:=7516221888
abbrev lm:=2155961539
abbrev ln:=0xfffff
abbrev lp:=732692523
abbrev lq:=721596459
abbrev lr:=637689894
abbrev lu:=0x58311b2a170989540f88259a72010829440e5c11592df7478d344d28589d12358b71741148049819e486
abbrev lv:=61083975680
abbrev lw:=57151464252
abbrev lx:=57015148852
abbrev ly:=49392315264
abbrev lz:=46170901227
abbrev ma:=45801971712
abbrev mb:=45108169344
abbrev md:=11995710144
abbrev me:=11567996099
abbrev mf:=3221237763
abbrev mg:=2978045123
abbrev mh:=704817792
abbrev mi:=688033792
abbrev mj:=0x20820820820
abbrev ml:=0x14315b0a110901504f8c28da8887947ce7411598df70761314d44540b31740441c196300318
abbrev mm:=63265546298
abbrev mo:=63250341888
abbrev mq:=62292467770
abbrev mr:=54774411315
abbrev ms:=54539264000
abbrev mt:=52788339256
abbrev mu:=46903767083
abbrev mv:=46171074603
abbrev mw:=45801974442
abbrev mx:=44722196521
abbrev my:=44711448576
abbrev mz:=38889725996
abbrev nd:=37590141155
abbrev nf:=28353603200
abbrev ng:=28353496704
abbrev nh:=27924211328
abbrev ni:=27917395610
abbrev nj:=24696157655
abbrev nl:=20401173715
abbrev nm:=11995755200
abbrev nn:=11274338306
abbrev np:=11184768
abbrev nq:=10737459210
abbrev nr:=988520506
abbrev nt:=8490114
abbrev nv:=6955576
abbrev nx:=570427554
abbrev ny:=704643114
abbrev nz:=62292233914
abbrev oa:=62277267130
abbrev ob:=61083975736
abbrev oc:=61069295672
abbrev od:=60144451584
abbrev oe:=60129775160
abbrev og:=51707519032
abbrev oh:=51546563072
abbrev oi:=46903593664
abbrev oj:=45801802410
abbrev ol:=44722196480
abbrev oo:=44034165353
abbrev oq:=27917395584
abbrev os:=26843547225
abbrev ot:=26172555264
abbrev ou:=20401172499
abbrev ov:=18421391384
abbrev ow:=11542822914
abbrev ox:=11022733315
abbrev oy:=10745908352
abbrev oz:=0x84f1ca0444d67d036265c8d178c80e
abbrev pa:=920346678
abbrev pb:=596379875
abbrev pc:=369188886
abbrev pd:=0xffffffff
abbrev pe:=63265546240
abbrev pf:=61083746304
abbrev pg:=60144455168
abbrev ph:=57109774396
abbrev pk:=54539062400
abbrev pl:=53700406400
abbrev pm:=52788338744
abbrev pn:=51714335232
abbrev po:=51714195968
abbrev pp:=49392312366
abbrev pt:=45097159338
abbrev pu:=44711280681
abbrev pv:=44034333289
abbrev pw:=44034165312
abbrev px:=42530402304
abbrev py:=41886317031
abbrev ra:=39829250084
abbrev rb:=35601392168
abbrev rc:=35601391656
abbrev rd:=29444014107
abbrev re:=15267323918
abbrev rf:=14913080
abbrev rg:=14380470
abbrev rh:=11567992835
abbrev ri:=11551214720
abbrev rj:=11551116416
abbrev rk:=11291105475
abbrev rl:=11291103235
abbrev rm:=10383399
abbrev rn:=0x71889e59240c286100
abbrev ro:=0x7176537556d661269410510341d35945b3dc31839a8a38a128b289
abbrev rp:=0x10571d8a328b597411
abbrev rq:=6923930
abbrev rr:=971477049
abbrev rt:=839065650
abbrev ru:=704815146
abbrev rv:=698781737
abbrev rx:=436314138
abbrev ry:=9412136961
abbrev rz:=2701152259
abbrev sc:=13045809
abbrev sd:=0x461c7a218a496310
abbrev se:=62292471482
abbrev sf:=54525952000
abbrev sg:=52754251832
abbrev sh:=52620567096
abbrev si:=51714195512
abbrev sj:=49073541165
abbrev sk:=47982837760
abbrev sl:=44722028585
abbrev sn:=37590282275
abbrev so:=37581109475
abbrev sp:=37077649536
abbrev sq:=36516137088
abbrev sr:=35436503080
abbrev ss:=27263078425
abbrev su:=25769903616
abbrev sv:=20719862995
abbrev sw:=16357847055
abbrev sx:=11551113218
abbrev sy:=10745912515
abbrev s2:=10745843715
abbrev s3:=10737538243
abbrev s4:=10737521859
abbrev s5:=0x820820820820820
abbrev s6:=851971250
abbrev s7:=596377635
abbrev s8:=14913024
abbrev ta:=10915881
abbrev tb:=0x5534964453c13433044003826d961c85f7a224718a
abbrev tc:=0x25b3e121a3a010129941f70759388d2dd46319831e
abbrev td:=0x20820820820820
abbrev te:=0x1c93434d504f7e165b18a3044960107a261c445382
abbrev tf:=0x14345b5e12c98d574f39a5203594df41c5a231849e
abbrev tg:=9420509185
abbrev th:=8915106
abbrev ti:=7633661959
abbrev tj:=0x3fffffffffffffffffffffffffffffffffffff
abbrev tk:=0x279e79249e79e28e38e39659659659659a69a6
abbrev tm:=65446871040
abbrev tn:=63250345600
abbrev tp:=60129775104
abbrev tq:=54774414579
abbrev tr:=54774205683
abbrev ts:=46182170667
abbrev tu:=44034330665
abbrev tv:=42540625920
abbrev tw:=40349356069
abbrev tx:=38889726720
abbrev ty:=38177341440
abbrev tz:=28360417306
abbrev ua:=27917393920
abbrev ub:=26172456984
abbrev uc:=20719861779
abbrev ud:=20406153235
abbrev ue:=158118
abbrev uf:=14646775
abbrev ug:=13847808
abbrev uh:=13312050
abbrev ui:=11998593728
abbrev uj:=11811205131
abbrev uk:=11811160768
abbrev ul:=11448363
abbrev um:=11274340480
abbrev uo:=0x8e28e02ca2c875c75a1441425d65d445044e
abbrev uq:=0x7c18028c5843884780
abbrev ur:=939753472
abbrev ut:=835129393
abbrev uu:=830574595
abbrev uv:=596523200
abbrev uw:=562075840
abbrev ux:=174989368
abbrev uy:=170795520
abbrev uz:=0x3ffff
abbrev va:=0x4708800614b0c910a
abbrev vb:=28679
abbrev vc:=0x8a38a28e49679a69a79268e69a28a2964
abbrev vd:=0x820820820820820820820820820820820
abbrev ve:=7518056896
abbrev vf:=3271557312
abbrev vg:=8494275
abbrev vh:=7217720
abbrev vi:=13578291
abbrev vj:=13315250
abbrev vk:=10119590
abbrev vl:=0x84f8908d118700149378d31f61980e
abbrev vm:=0x64d60c8e05d474e45a1422c86cf710
abbrev vn:=0x5435841cb4c50573517e365d480502
abbrev vo:=920350080
abbrev vp:=818085888
abbrev vq:=698613801
abbrev vr:=536905858
abbrev vs:=224694
abbrev vt:=167911976
abbrev vu:=108186
abbrev vv:=66537902141
abbrev vw:=63265312442
abbrev vx:=62292233856
abbrev vy:=62174527545
abbrev vz:=61218459705
abbrev wc:=59056029175
abbrev wd:=58902405120
abbrev we:=56069595136
abbrev wf:=54761045235
abbrev wg:=53700201600
abbrev wh:=53687299200
abbrev wi:=52781260856
abbrev wj:=51714334776
abbrev wk:=51546423864
abbrev wl:=51539747384
abbrev wm:=49392315310
abbrev wn:=47983018028
abbrev wo:=47244823296
abbrev wp:=46903769792
abbrev wq:=46182346752
abbrev wr:=46182173419
abbrev wt:=45812809770
abbrev wu:=45801974400
abbrev wv:=45108341376
abbrev ww:=45108338730
abbrev wx:=45097159296
abbrev wy:=44034333248
abbrev wz:=44023417449
abbrev xd:=42540625959
abbrev xe:=41439879168
abbrev xf:=39738149184
abbrev xg:=38177343715
abbrev xh:=38177343680
abbrev xi:=38168312035
abbrev xj:=38168312000
abbrev xk:=37590138915
abbrev xl:=35604275240
abbrev xm:=35467821088
abbrev xn:=35467034656
abbrev xo:=34527650344
abbrev xp:=33294251999
abbrev xq:=28998219483
abbrev xr:=28360417280
abbrev xt:=27917393946
abbrev xu:=26843649625
abbrev xv:=25081937943
abbrev xw:=22548587292
abbrev xx:=22548579669
abbrev xy:=19327427712
abbrev xz:=18253619736
abbrev ya:=15032443776
abbrev yc:=11811205824
abbrev yd:=11559604227
abbrev ye:=11551211522
abbrev yf:=11542839296
abbrev yg:=11299491843
abbrev yh:=11274324098
abbrev yi:=11005952002
abbrev yj:=10745810050
abbrev yk:=10737519746
abbrev yl:=10737517696
abbrev ym:=10737467394
abbrev yn:=10737459840
abbrev yo:=10737455107
abbrev yp:=9584676
abbrev yq:=9666036288
abbrev yr:=9395339264
abbrev yu:=7633633728
abbrev yv:=3272343552
abbrev yw:=2701134019
abbrev yx:=172074
abbrev yy:=170560
abbrev yz:=12782592
abbrev zd:=11451115
abbrev ze:=0x22924921
abbrev zf:=988524160
abbrev zg:=973319866
abbrev zh:=971243577
abbrev zi:=956534841
abbrev zj:=903303221
abbrev zk:=852176000
abbrev zl:=852172850
abbrev zm:=721599168
abbrev zn:=698781696
abbrev zo:=671252520
abbrev zp:=664694823
abbrev zq:=664535079
abbrev zr:=562036739
abbrev zt:=553684995
abbrev zu:=443129882
abbrev zv:=306708498
abbrev zw:=187433664
abbrev zx:=167911464
abbrev zy:=100802596
abbrev zz:=100687878
abbrev L0:=9699365
abbrev L7:=9318435
abbrev St:=9052194
abbrev aa0:=4792338
lemma g7:a3.all (fun x=>(Nat.land x c7==x)&&(x != 0)&&(x != c7))=AB:=by decide +kernel
lemma h7:a3.Nodup:=by decide +kernel
abbrev Wt:List (ℕ×ℕ):=[]
abbrev Wu:=[(zz,5)]
abbrev Vo:List (ℕ×ℕ):=[]
abbrev Vp:List (ℕ×ℕ):=[]
abbrev Vq:=[(yx,5)]
abbrev Vr:=[(ny,5),(rx,7),(rt,7)]
abbrev Vs:List (ℕ×ℕ):=[]
abbrev Vt:=[(ma,6),(gx,6),(kh,9),(xt,7),(54526156800,7)]
abbrev Vu:List (ℕ×ℕ):=[]
abbrev Vv:=[(ot,5),(ur,5)]
abbrev Vw:=[(jd,8)]
abbrev Vx:List (ℕ×ℕ):=[]
abbrev Jp:List (ℕ×ℕ):=[]
abbrev Vy:=[(yv,5),(s7,7),(jo,6)]
abbrev Vz:=[(ly,9)]
abbrev Wa:=[(kz,7),(mh,7)]
abbrev Wb:=dg
abbrev Wc:=dg
abbrev Wd:=[(kz,7),(yx,5),(mh,7)]
abbrev We:=[(lc,9)]
abbrev Wf:=[(L0,5)]
abbrev Wg:=[(mh,7),(wo,6),(lc,8),(jd,7)]
abbrev Jk:List (ℕ×ℕ):=[]
abbrev Jl:=[(vq,6)]
abbrev Jm:=[(954433592,8),(oc,8)]
abbrev Jn:=[(pf,7)]
abbrev Jo:=[(uh,8),(gy,10),(iy,7),(ob,10),(kd,7),(zu,8),(rt,7)]
abbrev Jq:=[(ja,6)]
abbrev Jr:=[(lr,8),(re,7),(gx,7),(47983017984,7),(xe,8)]
abbrev Js:=[(ny,5)]
abbrev Jt:List (ℕ×ℕ):=[]
abbrev Ju:=[(zn,7),(zo,5),(562298913,5),(mi,5)]
abbrev Jv:=[(kp,8),(sf,5),(vx,9),(iz,7),(ng,7)]
abbrev Jw:=[(mf,5),(lj,5)]
abbrev Jx:=[(uj,8),(mf,5),(lj,5),(vb,5),(jt,7)]
abbrev Jy:=[(lh,10)]
abbrev Jz:=[(mm,12)]
abbrev Ka:=[(mq,11)]
abbrev Kb:=[(ko,11)]
abbrev Kc:=[(nr,11)]
abbrev Kd:=[(jd,6),(ya,6),(wo,6)]
abbrev Ke:=[(ue,8)]
abbrev Kf:=[(kr,9)]
abbrev Kg:=[(uj,8)]
abbrev Kh:=[(mv,9)]
abbrev Ki:=dg
abbrev Kj:=[(lq,9)]
abbrev Ic:=dm
abbrev Id:=[(gx,6),(pu,7),(my,7),(mi,5)]
abbrev Kk:=dm
abbrev Kl:List (ℕ×ℕ):=[]
abbrev Km:=[(xy,5),(yn,5),(xt,7),(vu,7)]
abbrev Kn:=[(jv,9)]
abbrev Ko:List (ℕ×ℕ):=[]
abbrev Kp:=[(oq,6)]
abbrev Kq:=[(nh,7),(xy,5),(yn,5),(wv,8)]
abbrev Kr:=[(sq,5),(s8,7),(mb,7),(62292467712,9)]
abbrev Ks:=[(jd,7),(wx,5),(su,5),(tp,7)]
abbrev Kt:=[(nh,7),(jy,7),(np,7),(jv,9)]
abbrev Hm:=[(pg,8),(nh,7),(od,6),(yz,5)]
abbrev Hn:=[(pg,8),(wv,8),(nh,7),(od,6),(jy,6),(oq,6),(np,6),(jd,6)]
abbrev Ku:=di
abbrev Kv:=[(iz,6),(ng,6),(ot,5),(mh,7),(jv,9),(jh,7)]
abbrev Kw:=[(ot,5),(rx,6),(kd,7),(ub,5)]
abbrev Kx:=di
abbrev Ky:=di
abbrev Kz:=[(lj,5),(je,8),(jx,7)]
abbrev La:=[(mo,9)]
abbrev Lb:=dg
abbrev Lc:=di
abbrev Ld:=[(jh,7)]
abbrev Ie:=[(kh,9)]
abbrev If:=[(ma,6),(gx,6),(nq,5),(je,8),(ot,5),(jh,7)]
abbrev Le:=[(ja,6),(kq,8)]
abbrev Lf:=[(wn,8),(gx,7)]
abbrev Lg:=[(gx,6),(zz,5),(pp,7)]
abbrev Lh:List (ℕ×ℕ):=[]
abbrev Li:=[(pp,7)]
abbrev Lj:=[(ja,7)]
abbrev Lk:=[(gx,6),(ja,6),(re,7),(ma,6)]
abbrev Ll:=[(jt,7),(jo,7),(mf,5),(vb,5),(637534246,5),(px,9)]
abbrev Lm:=dj
abbrev Ln:=[(mi,5)]
abbrev Lo:=[(vj,9)]
abbrev Lp:=[(my,7),(zo,5),(mi,5)]
abbrev Lq:=[(241338,9)]
abbrev Lr:=[(vu,7),(kz,6),(np,6)]
abbrev Ls:=[(lv,8),(ol,8),(jx,6),(ta,6),(sc,6)]
abbrev Lt:=[(mv,9)]
abbrev Lu:=[(ww,9)]
abbrev Lv:=[(11814088715,9)]
abbrev Lw:=[(11182122,8)]
abbrev Lx:=[(ta,6),(kc,6),(nq,5),(yx,5),(lj,5)]
abbrev Ly:=[(rd,8),(rt,7),(gr,10),(gj,10),(jl,10),(jx,6),(kc,6),(mr,9),(ta,6),(zu,8),(77843,5),(sc,6),(jo,6),(uc,6),(2662410,5),(iy,7),(lv,8),(zl,9),(la,10),(gz,10),(mq,9),(iq,10)]
abbrev Lz:=[(mf,5),(lk,6)]
abbrev Ma:=[(lj,5),(44034162729,8),(kr,9),(ol,9),(9817030656,5)]
abbrev Mb:=[(pv,11)]
abbrev Mc:=[(mr,11)]
abbrev Md:=[(sl,9),(pf,7),(jx,7)]
abbrev Me:=[(rf,8)]
abbrev Mf:=[(np,7),(kz,7)]
abbrev Mg:=[(rq,7),(74898,5),(rf,7),(yz,5)]
abbrev Mh:List (ℕ×ℕ):=[]
abbrev Mi:=[(rq,8)]
abbrev Mj:=[(s8,6),(rq,7),(kz,6),(np,6)]
abbrev Mk:=[(jo,6)]
abbrev Nr:=[(ya,6)]
abbrev Ii:=[(os,6),(oq,6),(nl,7),(112347,7),(jq,8)]
abbrev Ij:=[(ou,6),(os,6),(yc,6),(oq,6),(nl,7),(112347,7)]
abbrev Ml:=[(iy,6)]
abbrev Mm:List (ℕ×ℕ):=[]
abbrev Mn:=[(rq,7),(nh,7),(os,6),(ku,9),(ud,7),(11814089408,7)]
abbrev Mo:=[(np,6),(kc,8),(gh,10),(sq,5),(od,8),(St,5)]
abbrev Ho:=[(se,12)]
abbrev Ik:=[(gg,10),(ud,7),(vi,9),(ts,9),(rq,8),(jq,9)]
abbrev Il:=[(np,6),(rq,7),(gg,10),(vz,10),(ud,7),(vi,9),(ts,9),(gh,9),(35442266112,5),(wq,9),(ul,9),(xq,10)]
abbrev Mp:List (ℕ×ℕ):=[]
abbrev Mq:=[(216320,5),(10119552,8),(637692288,8),(374957440,8),(10117120,5),(886259712,7),(ug,7)]
abbrev Mr:=[(jb,10)]
abbrev Ms:=[(jw,10)]
abbrev Mt:=[(nx,5),(jo,7)]
abbrev Mu:=[(ll,7),(jt,7),(91542,7),(nl,8),(23622411648,6)]
abbrev Mv:=[(pt,6)]
abbrev Mw:=[(wg,6),(nd,8),(12848241,6)]
abbrev Mx:=[(vb,5),(jq,9),(jb,9),(nj,10),(ja,7),(ua,5),(108160,5),(vu,7),(91542,7),(xu,8),(jw,9),(31138633565,9)]
abbrev My:=[(jt,7),(ou,7),(lk,7),(pc,7),(uc,6)]
abbrev Hw:=[(mo,8),(sf,5),(kh,9),(gj,10),(jo,8)]
abbrev Hx:=[(mo,8),(sf,5),(kh,9),(rt,7),(rd,8),(ou,7),(gy,10),(gr,10),(jq,9),(ko,10)]
abbrev Mz:=[(jp,12)]
abbrev Na:=[(kh,8),(zv,5),(vp,5),(ur,5),(954433536,7)]
abbrev Nb:=[(vp,5),(zv,5),(kd,8),(jh,7),(ms,8),(ub,5),(lv,9),(nr,10)]
abbrev Nc:=[(xe,8),(lk,6),(lr,8),(42530242599,8)]
abbrev Nd:=[(ru,8),(je,9),(jh,8),(gx,7)]
abbrev Nf:=[(jv,9),(np,6),(jy,6),(s8,7),(mb,7),(pl,9)]
abbrev Ng:=[(lh,9),(nm,9)]
abbrev Ig:=[(oj,9)]
abbrev Ih:=dm
abbrev Nh:=[(mw,10)]
abbrev Ni:=[(gr,10),(46892497600,10)]
abbrev Nj:=[(jf,9),(gr,10)]
abbrev Nk:=[(iz,6),(jn,7),(md,6),(wz,6),(ld,8)]
abbrev Pz:=[(9320640,6)]
abbrev Hs:=[(iz,6),(kz,6),(jd,6),(wu,8),(yc,6),(gm,9),(xj,8),(so,8),(yy,5)]
abbrev Ht:=[(gr,10)]
abbrev Nl:=[(jb,9),(jq,9)]
abbrev Nm:=[(nq,5),(yx,5),(jv,9),(kz,7),(oe,8)]
abbrev Nn:=[(gj,10),(sw,10)]
abbrev No:=[(je,8),(xr,7)]
abbrev Hp:=[(pc,7),(33806090271,9),(jb,8),(vb,5)]
abbrev Hq:=dh
abbrev Np:=[(ty,6),(pw,6),(ui,8)]
abbrev Nq:=[(kv,10)]
abbrev Ns:=[(kc,6),(gx,6)]
abbrev Nt:=[(ly,8),(ja,6),(kz,6),(ue,6),(pp,7),(191406,7)]
abbrev Nu:=[(kz,6),(jv,8),(oe,7)]
abbrev Nv:=[(mb,7),(iz,7)]
abbrev Nw:=[(jx,7),(lj,5),(ot,5)]
abbrev Nx:=[(pk,8)]
abbrev Ib:=[(pf,7),(jy,7)]
abbrev Io:=[(pk,8)]
abbrev Ip:=[(jy,6),(kp,6),(ng,6),(iz,6)]
abbrev Ny:=[(jt,6),(lk,6),(pc,6),(vb,5),(jx,6),(jb,8),(32715694110,9),(sw,9),(kv,9),(xv,7)]
abbrev Nz:=[(jq,9)]
abbrev Oa:=[(kd,8)]
abbrev Ob:=[(kd,7),(uc,6),(jq,8)]
abbrev Oc:=dh
abbrev Od:=[(lh,9)]
abbrev Oe:=dh
abbrev Of:=dh
abbrev Og:=[(jb,9)]
abbrev Oh:=[(je,8),(rx,6),(kv,9),(jx,6),(rd,8),(lk,6),(jt,6)]
abbrev Oi:=[(vu,7),(kh,9),(kz,6),(mh,6),(nx,5)]
abbrev Oj:=[(jl,10),(wr,10)]
abbrev Ok:=[(nx,5),(md,7),(jn,8),(lz,8),(iz,6)]
abbrev Ol:=[(ld,8),(iz,7),(md,7),(pu,7),(lz,8)]
abbrev Om:=[(ld,9)]
abbrev On:=[(jo,8)]
abbrev Oo:=[(gx,6),(jo,7),(nx,5),(lz,8)]
abbrev Op:=[(jl,10),(gm,10)]
abbrev Oq:=[(sl,9),(oo,9)]
abbrev Os:=[(ts,9)]
abbrev Ot:=[(vf,5),(8652897,5),(nd,8),(xh,8)]
abbrev Ou:=[(xg,10)]
abbrev Ov:=[(jn,7),(nd,8),(mb,6),(gm,9),(xh,8),(uk,5),(oo,8),(pb,7),(pw,6)]
abbrev Ow:=dl
abbrev Ox:=dl
abbrev Oy:=dl
abbrev Oz:=[(gm,10)]
abbrev Pa:=[(md,6),(jm,8),(xk,6),(wz,6),(kc,6),(ld,8),(oi,9),(iz,6),(ty,6),(pb,7),(jo,6),(zw,4)]
abbrev Pb:=[(gg,10),(pe,10)]
abbrev Pc:=[(gg,10),(tn,10)]
abbrev Pd:=[(ms,9),(gg,10)]
abbrev Pe:=[(gg,10),(nf,9)]
abbrev Hu:=[(ma,6),(iz,6),(wu,8),(ii,9),(ms,8),(jh,7)]
abbrev Hv:=[(gg,10)]
abbrev Pf:=dj
abbrev Pg:=[(vj,9)]
abbrev Ph:=dj
abbrev Pi:=[(rf,7),(rq,7),(yz,5),(74898,5)]
abbrev Pj:=[(kp,8)]
abbrev Pk:=[(kd,7),(sf,5),(iy,7),(gx,7)]
abbrev Pl:=[(iy,7),(kp,7),(kc,7)]
abbrev Pm:=[(iy,8)]
abbrev Pn:=[(iy,7),(ny,5),(kp,7)]
abbrev Po:=[(ip,10)]
abbrev Hr:=[(mo,9)]
abbrev Im:=[(lc,9)]
abbrev In:=[(jh,7),(lc,8),(sk,5),(ot,5)]
abbrev Pp:=[(ub,5),(jh,7),(ut,8),(mx,10)]
abbrev Pq:=[(ij,11),(gi,11),(gl,11),(ie,11),(wn,8),(tv,9),(my,7),(ms,8),(gu,10),(la,10),(vw,11),(gz,11)]
abbrev Pr:=[(vq,6)]
abbrev Ps:=[(vk,9),(vs,9),(14380416,9),(216320,5),(9963942,6),(14159286,8)]
abbrev Pt:=[(nf,10)]
abbrev Pu:=[(gh,11)]
abbrev Pv:=[(ni,10)]
abbrev Pw:=[(nm,10)]
abbrev Px:=[(gg,11)]
abbrev Py:List (ℕ×ℕ):=[]
abbrev Qa:=[(nl,7),(wh,6),(so,8)]
abbrev Qb:=[(nl,7),(wg,6),(tr,9),(13048945,8),(37590284480,8),(pl,8),(nd,8),(wf,9)]
abbrev Qc:=[(kk,9)]
abbrev Qd:=[(kk,9)]
abbrev Qe:=[(ti,9)]
abbrev Qf:=[(kk,8),(mf,5),(px,8)]
abbrev Qg:=[(pt,6),(kc,6),(th,5)]
abbrev Qh:List (ℕ×ℕ):=[]
abbrev Fd:=[(iz,6),(gx,6)]
abbrev Fe:=[(13048945,8),(tq,11),(ij,11),(gl,11),(gg,10),(ku,9),(pg,8),(so,8),(2663040,5),(54526160000,8),(pv,10),(gh,10)]
abbrev Ia:=[(zm,8)]
abbrev Iq:=[(zn,7)]
abbrev Ir:=[(mh,7)]
abbrev Is:=[(mi,5),(mh,6)]
abbrev Ff:=[(oj,9)]
abbrev Fg:=[(gx,8)]
abbrev Fh:=[(ld,9)]
abbrev Fi:=[(iz,7),(gx,7),(sp,5),(nx,5)]
abbrev Fj:=[(vz,10)]
abbrev Fk:=[(ob,10)]
abbrev Fl:=[(lv,8),(od,6),(km,9),(vp,5),(ob,9),(rr,9)]
abbrev Fm:=[(gz,11)]
abbrev Fn:=[(kd,7),(ko,9),(gi,11),(ii,9),(gh,10),(jz,10),(jq,8),(nf,9),(58888249344,8),(61203521145,9),(29444015835,10),(vv,12)]
abbrev Fo:=[(41876093415,11)]
abbrev Fp:=[(wc,12)]
abbrev Fq:=[(ks,11)]
abbrev Fr:=[(xd,12)]
abbrev Fs:=[(rg,11)]
abbrev Ft:=[(uf,12)]
abbrev Fu:=[(wd,11)]
abbrev Fv:=[(gu,11)]
abbrev Fw:=[(pa,11)]
abbrev Fx:=[(mi,5),(ta,6)]
abbrev Fy:=[(rv,9)]
abbrev Fz:=[(vi,9),(ul,9)]
abbrev Ga:=dg
abbrev Gb:=[(kh,9),(la,10)]
abbrev Gc:=[(lp,7),(ta,6),(rx,6),(nr,9),(la,9),(mi,5),(yx,5),(rr,9)]
abbrev Gd:=[(nx,5),(th,5)]
abbrev Ge:=[(zj,9),(vk,9),(41439881600,9),(937390135,11),(13897077,7),(216320,5),(29120,5),(xv,7),(14114165,9),(kv,9),(5506389,4),(xx,4)]
abbrev Gf:=[(lj,5),(oc,8),(my,7),(ss,8),(pu,7)]
abbrev Gg:=dk
abbrev Gh:=[(jf,9),(gj,10),(wp,11),(oo,9),(ik,11)]
abbrev Gi:=[(kq,9),(zd,10),(wr,10),(wp,11),(tu,9),(gh,10),(jz,10),(pw,6)]
abbrev Gj:=[(uv,8),(45760,5),(10918464,7),(zm,8)]
abbrev Gk:=dk
abbrev Gl:=[(mh,6),(np,6),(443131520,8),(zk,8)]
abbrev Gm:=dk
abbrev Gn:=[(vx,9)]
abbrev Go:=[(sj,10)]
abbrev Gp:=[(kr,9)]
abbrev Gq:=[(jx,6),(889409589,8),(lj,5),(zi,8),(sj,9)]
abbrev Gr:=[(gi,11),(gl,11),(ol,8),(nm,9),(jm,8),(gu,10),(lf,10),(ku,9),(la,10),(453095451,8),(ik,11),(ll,6)]
abbrev Hy:=[(wq,9)]
abbrev Hz:=[(gr,10)]
abbrev Gs:=[(11184810,9)]
abbrev Gt:=[(zd,10)]
abbrev Gu:=[(so,8),(nx,5),(jn,8),(xj,8),(sp,5)]
abbrev Gv:=[(245499,10)]
abbrev Gw:=[(gh,10)]
abbrev Gx:=dj
abbrev Gy:=[(gh,9),(sc,6),(ta,6),(kz,6),(aa0,5),(77843,5),(2662410,5)]
abbrev Gz:=[(uf,11)]
abbrev Ha:=[(lf,10)]
abbrev Hb:=[(tq,11),(py,11)]
abbrev Hc:=[(40812308864,9),(nj,10)]
abbrev Hd:=[(vi,9),(rm,9)]
abbrev He:=[(lf,10)]
abbrev Hf:=[(jz,10)]
abbrev Hg:=[(py,11)]
abbrev Hh:=[(vk,9)]
abbrev Hi:=[(sn,9)]
abbrev Hj:=[(nj,10)]
abbrev Hk:=[(xk,6),(ou,6),(ll,6),(mr,9),(ue,6),(sc,6),(ve,7),(5858710,7),(rg,9),(lf,9),(jz,9),(ks,9)]
abbrev Hl:=[(lv,8),(rd,8),(wy,8),(mo,8),(ku,9),(ii,9),(ko,9),(mr,9),(pa,9),(tv,9),(la,9),(zp,9),(mu,11),(ij,11),(gl,11),(gi,11),(gp,12),(385970199,7),(oe,7),(630607909,7),(gg,10),(46182349504,10),(191406,7),(rf,7),(32715573120,7)]
lemma b4:(((((((((((X (Y 0x80c21e5120863806988d12e314b7ce1e04d404834265a04d05f0478902a210a84f2610c9) 10117120 L0 dy du)&&(X (Y 0x4885ce4da5825602cc1d828025e28714d5930591010df15d4053e311c6e20db) yp 10117120 dx dy))&&((X (Y 0x2541972122d52961d384e79180c8cf8907cd8da81d85879b89c7d92c22052401832841c17a086385e18824b246) yq yp dr dx)&&(X (Y 0x1497465c88c744a01b49a79931c0834805c55028013845158533d682136238f) ny yq dq dr)))&&((X (Y 0x2630cb85d6c53d15570df6c72598413cd55322108981b68338f51581e20669808038c51222008809a2a210a11c) sk ny dn dq)&&(X (Y 0x9b06114911500f66074871460e8c789378d00561d7a344b41731100461c7a230a316190312) zz sk dt dn)))&&((eh.all (fun a=>dt.contains a))&&(X (Y 0x55b56154910259a72088829440e4d94df4c75dd5e35cb29c5a249849e486) uh lr ej eh)))&&(((((X (Y 0x74b6064d56491db7e104334f68870a) ty pw a3 a3)&&(X (Y rn) kp ty a3 a3))&&((X (Y 0x12205f01e0e10a016311004d00c0cf08e15110a0470060c908814b) iy kp a3 a3)&&(X (Y 0x1892061cb28879b8187dd89a8d985c8038808c58427c17848958527d77948d381630f38c35140e) gx iy a3 a3)))&&((X (Y 0x44585f2476d93c10cd553300382404) ma gx a3 a3)&&(X (Y 0x7e31cb05d6453514d70db01809a11c) ny ny dp dq)))&&((X (Y 0x86324b3dd0c56d155735931839a41c) yx ny dn dq)&&(X (Y 0x1432db5e18c945574f21a5205083941d94df4c73538dd4635cb45729c5a258a41619849e486312) gx kz dq dn))))&&(((((X (Y 0x3631cb7dd6450514d731f18779960100d4933a120981b68308f51561e0183000a039a42241c404) lk gx dp dq)&&(X (Y 0x35364d7c141470e28888259a12045274c2c68c05d815e71759128b10541d8a341570f28910359b8a1716710884) iy lk dp dp))&&((X (Y 0x65364d69468e1058a371759128b41d1038a141570f28959b61260c) rx iy dp dp)&&(X (Y 0x3533941058a341759128b71d3d5312) rt iy dp dp)))&&((X (Y 0x3e13a010171941f28759388d46331e) tp jd dn dn)&&(X (Y 0x3490434d51cf7e165b30a0044961907a261c38b08551721182369d) ll tp dp dn)))&&((X (Y va) jt ll dp dp)&&(X (Y 0x5f0de5523cc6d88402460a08635573d16dd0c524b0e1122) ja jt dp dp))))&&(((((X (Y 0x1028a059440e28871a1058a359741128b71d) xt ja dp dp)&&(X (Y 0x7c135380239488512341759128b71d8433d5780312) 54526156800 iy dp dp))&&((X (Y io) iu gy dw dp)&&(ei.all (fun a=>dw.contains a))))&&((X (Y 0x24325b3e120221a3a028111941f70759388d70529d8a310b59741142218019831e) su nq dn dn)&&(X (Y 0x6c96c36d570a70471674b745757647641653606600612688682694) ot su dn dn)))&&((X (Y 0x4482ce5d475a1428e03063c724d5536d90c185f24a3d05566dc0c48623c9) yy 29120 dq dy)&&(X (Y 0x55784b6dd0e33c52514d27c665805e3401cc0c93e104735f8080a038288a122404) wx yy dn dq))))&&((((((((X (Y 0x34944331542139b7ca8c479681c1cb1c51973517e321d047013099006518088) ua su dw dn)&&(X (Y 0x19029124d2cc20e1cf7a27a385f2d61971d32922142552470040050c161c61d6d9) uk ua dr dw))&&((X (Y 0x6c974660b68870764a1401015d25933e145e3233a041f362) ur uk ds dr)&&(ea.all (fun a=>dn.contains a))))&&((ea.all (fun a=>ds.contains a))&&(X (Y tc) jd jh ev ea)))&&((X (Y 0x6496066cb74868770a69b65d0430450424d54d74d47e17e37e034f35134e) yv yq ds dr)&&(X (Y vm) jo jt dp dp)))&&(((((X (Y 0x61c6197a279f49649331030d18a187004001) mi ur ds ds)&&(X (Y 0x7c17c78028088c58cb49530f61b7830091a118078688488a) ll ja a3 a3))&&((X (Y va) jt ll a3 a3)&&(X (Y vm) jo jt a3 a3)))&&((eb.all (fun a=>ds.contains a))&&(X (Y 0x18728d2131812df25978688c8122c08de85888b4113972854233dd80858e8025a055a88a1100dc8490cf843) ly jm ep eb)))&&((X (Y 0x6c36827411598df2c75d344d704600) mh kz dn dn)&&(ev.all (fun a=>dn.contains a)))))&&(((((X (Y 0x68309b82120951538f7411598df2c75d344d704600) ru lr ea eh)&&(X (Y jk) ru lr ed eh))&&((dn.all (fun a=>a==63||ed.contains a))&&([63,4032,fp].all (fun r=>(63::[4032,fp]).contains r))))&&((dn.all (fun a=>a==fp||ea.contains a))&&([4032,fp].all (fun r=>(fp::[4032]).contains r))))&&((dn.all (fun a=>a==4032||ev.contains a))&&([4032].all (fun r=>(4032::[]).contains r)))))&&(((((X (Y 0x4c351b5614895955cf64252060871474e4df00711314d5e330b4175a278a49e) rm jf dx dn)&&(X (Y 0x6947576d26157166533cc8028c58407838847c1246) lc rm ds dx))&&((X (Y 0x22380b39d0856915171df35982120969b08338f51521e80639808068c5122a241c) ue gx a3 a3)&&(X (Y 0x8410df55324d3c76d98c21605d42ce44875a88429078018c) wo ue a3 a3)))&&((X (Y 0xc09e1521060400d815152358b4c555d04e0604d44083423da05f88785911012225c0cf0e1) sn rm dt du)&&(X (Y 0x7d78d38557968928146457416c36047006823513101cb18a) ms sn ds dt)))&&((X (Y 0x19c2592981db21a2dd7a285f4965530100cd10c04f08e151) oo ms dr ds)&&(X (Y 0x6c93c684b6c80c754a61b31879d3da01949c3c33808053023015043953527d73d43133167a145e46045f46234f40c) lc oo dn dr)))))&&(((((((([4032,ft,fp,fm].all (fun r=>(fp::[4032,ft,fm]).contains r))&&(dn.all (fun a=>a==fm||ep.contains a)))&&(([4032,ft,fm].all (fun r=>(fm::[4032,ft]).contains r))&&([4032,ft].all (fun r=>(4032::[ft]).contains r))))&&((dn.all (fun a=>a==ft||ei.contains a))&&([ft].all (fun r=>(ft::[]).contains r))))&&((X (Y 0x28311b42188959570f2c215a4608c85d474e88129971f40759310d40589d12370b59729118019831e306) gy iu dv dn)&&(X (Y 0x4d44d24d54d604e15108c00f0d010d65a65865b65c1020401030447e07de7e17e21c81c61c91ca) St yp dx dx)))&&(((((X (Y 0x571131550d60120943454014433c430038265d71971b3d13cd40f7e389f8a11cb287289) aa0 St dt dx)&&(X (Y 0x9f1130cd00715989484e7888da7176d160b41530948a) iy iy dt dp))&&((X (Y va) 7633633287 yu eh en)&&(X (Y 0x68309b52180921538f2205087411595df8c72d344d2e35cb7045a258a60049e486) vq 7633633287 ea eh)))&&((X (Y 0x3d75530d58566d22544453c14438c47402c241d8598db89c89829a3517d084c1ce86385f7a21a01cb24718a) 954433592 lp ej ea)&&(X (Y 0x7578d31557564522d46c58416c43c024271d89941829a8917cd84f8d07cc1ce79f1a028b187) oc lp ej ea)))&&((X (Y 0x8a328b71d10541159789e28671810040c5928a028871a10240e594) kd gx dv dq)&&(X (Y 0x8410df5533cd2476d90c28605543ce2486da8c5843884780) pf iy dn dp))))&&(((((X (Y 0x8311b06114909500f50259a4e05c848e4c18998c778d48541d7a344b01731158440a610306) zu tm dt dn)&&(X (Y ml) rt kz dt dn))&&((ej.all (fun a=>dv.contains a))&&(ej.all (fun a=>dt.contains a))))&&((g6 mm 11 14 ej)&&(X (Y 0x69b82151538f209083) lr ru er ea)))&&((X (Y 0x66360b6c569171778784180d89300908f11520c292414) gx gx ds dq)&&(X (Y 0x6e364b6856117173df34761938130d4133c980378f89530620029238811440a) 47983017984 gx ds dq))))&&(((((X (Y 0x6c385b68281a7418d915f2c75d344d8c58dd70489c600798) xe lr er eh)&&(er.all (fun a=>ds.contains a)))&&((X (Y 0x1635dd05f4d902118949b78330f6150a051a12259c) ks ic fc er)&&(X (Y 0x9481a80228640c11289870059e2c744d1538d97415df7578c57168840d585b843) pa ks eh fc)))&&((g6 pa 10 14 eh)&&(X (Y jk) nr pa ed eh)))&&((g6 nr 10 14 ed)&&(X (Y 0x1d04d17cc04e64f2a25a31df29e1207212d62d215475518a0086096047456417000c26c36da) mq ks ez fc)))))&&((((((((g6 mq 10 14 ez)&&(ec.all (fun a=>dq.contains a)))&&((X (Y 0x24a1cb4805444c55c158350261e6e266375f7216a03d0351) kp gx et ec)&&(X (Y 0x5d98db45a2d815c55f3e025e0e25133d539421209645738d1cc05020700a081) sp mi dq ds)))&&((X (Y 0x7c164d6478c21605d474e4482da2d174b88312159570f40929b29070a78060c606) sf 57358 dp dp)&&(X (Y 0x1438db7614492d55cf81a38839400179961f30719348d5cb45700461c7a248a316190798) zn jd dq dn)))&&((X (Y 0x6d47576926157166533ce3cc61a6d80c20c086085e248246) zo yp ds dx)&&(X (Y 0x7a318b61d0053114977a118961b00330f495) vf sp du dq)))&&(((((X (Y 0x2c68de5d874c4521404d94cd45d5d155b54f51a50e59c590) sq vf dq du)&&(X (Y 0x574e37dd1cb6453510940a009a65305f01201e0180d50e10db11612211c) th sq dp dq))&&((X (Y 0x3537c17c739480280831749161d78500b1a349530f61b18378902131241688488a) mf th dp dp)&&(X (Y 0x16315d14b0a009a08849301f79960718130d19e0180e10db0c912211c10a) 562298913 sq dq dq)))&&((ec.all (fun a=>ds.contains a))&&(X (Y 0x5834db5214895cf10205a12000859414e70171f60774d88571d12378b59711140430a30031e) vx rv et ec)))&&((X (Y 0x38141f35344d3c73195025a04545ce54849a4451230cb01d5432a13d519b58441679c480312) ug ja dw dp)&&(X (Y 0x7d08918cd78c84e80f8e27e36567177536126d46951ca1cb2487446457016006826c36da) ng ug dz dw))))&&(((((X (Y uo) iz ng dz dz)&&(et.all (fun a=>dp.contains a)))&&((et.all (fun a=>dz.contains a))&&(X (Y 0x84389b7e17898d580f78229a1e01882d418e7c111900715378d88571d12360b71729100441c7a230a316190318486) ko ii eo et)))&&((g6 ko 10 14 eo)&&(X (Y 0x31f49378d6190011873a04633e1422) mf mf du dp)))&&((X (Y 0x3060180123c785f0d924d6d354124b86355d3d10d76c53c938809a09440a11c116) lj vf du du)&&(ee.all (fun a=>du.contains a)))))&&(((((X (Y 0x39f4533d930140709e1520d81068d485a88855d58b709) vb mf dw dp)&&(X (Y 0x31035130d4a24e359f5de5205615d649300a04b1071460880c914400161c65d619) jt ug dw dw))&&((X (Y 0x9f11314d0070d98948ce78885a41730b3dd1038a159540f48959b0047a229631018a49c606) 77843 th dt dp)&&(ee.all (fun a=>dw.contains a))))&&((X (Y 0x34339b3e144941530f6423a074871460e7c161931f8c789378d8c5463297191884422490300) lh jb el ee)&&(g6 lh 9 14 el)))&&((X (Y lu) s8 ja a3 a3)&&(X (Y oz) mb s8 a3 a3)))))=AB:=by decide +kernel
abbrev q26:=E (G (E b4))
abbrev q27:=F b4
abbrev q2f:=H b4
abbrev q2l:=E b4
abbrev oI:=G b4
abbrev oM:=E q27
abbrev oS:=O (E (G q27))
abbrev pE:=N q26
abbrev pF:=E q2f
abbrev pT:=E q2l
abbrev pU:=F q2f
abbrev qD:=N (G (G q2l))
abbrev qE:=F q27
abbrev qF:=G q2f
abbrev qI:=O (E oM)
abbrev qJ:=H q2l
abbrev qV:=G q27
abbrev qW:=O (F oM)
abbrev qX:=H q2f
abbrev rG:=G oI
abbrev rM:=H q27
abbrev rN:=F q2l
abbrev sH:=H oI
abbrev sI:=O (E pU)
abbrev sP:=O q26
abbrev sS:=F oI
abbrev sT:=E oI
abbrev mP:=N (H oM)
abbrev mQ:=N (F pT)
abbrev mR:=N (G qF)
abbrev tY:=N (H pF)
abbrev uF:=G q2l
abbrev uT:=O (H rG)
abbrev uU:=N (F qV)
abbrev uV:=O (E qE)
abbrev uW:=N (G qJ)
abbrev xC:=O (F pF)
lemma a7:(((((((((((X (Y 0x6127167576536d5694) iz mb a3 a3)&&(X (Y 0x26384b3dd6c50d15571df3593410db3c319e31830022039a3822a241c404) jd iz a3 a3))&&((X (Y 0x1c12022c5243180284) ya ja a3 a3)&&(X (Y 0x9314d0d910110701f5ce55a5825884a04978d185d88500b7a384f70370962178c400886284) jm ly a3 a3)))&&((X (Y 0x2ce2541da1822a014c0d205811e74d6d371f28b8d185771d1058a38903d684f) rd jm a3 a3)&&(X (Y 0x78688a80b7c78c984808508386382151751531841c39d35945b3da3d138f) ue gx eg ec)))&&((X (Y 0x1892c329518f1e121b30a44441619036239c00b45701106309d60708139320d65f69948639e5183883946a0) kr vs ep eg)&&(X (Y 0x78361b02118949530f8027c18c5884) mv mv ei ee)))&&(((((X (Y 0x1cb6007046457416c36827e34d7351) lq lq ed ea)&&(X (Y 0x25b5613d521a52039400119949f60731378d2dd5e345700461c32218a796490198) pu kz dn dn))&&((X (Y 0x25b3e121a3a000119931f60749378d2dd46300461c7a218a49631019831e) my jd dn dn)&&(X (Y 0x5573cb25d8630c56d13063186c93db34735938839a40a41c) mi yy dn dq)))&&((X (Y 0x80369b0a120951538f7c18c578461c02218a496310) px kh dp dp)&&(X (Y 0x6936cd60170775f3943ce6da3024084603170d161d00510b0233d5483589321780886416884) kq px ds dp)))&&(([63,ft,fp,fm].all (fun r=>(fp::[63,ft,fm]).contains r))&&([63,ft,fm].all (fun r=>(63::[ft,fm]).contains r)))))&&((((([ft,fm].all (fun r=>(ft::[fm]).contains r))&&([fm].all (fun r=>(fm::[]).contains r)))&&((X (Y 0x7898838157cf8db00a09605015c48b0855174d182351d307393399212218694) gg gr dz dn)&&(X (Y 0x41f4633623e13a031e287593101719) gg gg dw dz)))&&((X (Y 0x14345b2e18c95d574f39a2203591df41c2a231819e) kq jf dq dn)&&(X (Y 0x8838db8097957cf10215a8a010801404e4014594073135855dd7a300b49731170449c7a258a616310600486) gg gr dx dq)))&&((X (Y 0x7c135380239488512341759128b71d1038a159540f28971b884416780312) xy th dp dp)&&(X (Y 0x6437db0613491d54cf7c205a6604c83541ce60179901f30719348d60579d02330b19749178401c62248a316190) vb wx dp dn))))&&(((((X (Y 0x34305b7e16494d51cf38239a3881c135944545d44b40441c40a300318306) yn nq dp dn)&&(X (Y 0x1df1d30c22608543ce5486da0c55632573d184b6dd1032a189540f58971b2a229619e192) vu ja dp dp))&&((X (Y io) jw ni dw dp)&&(X (Y 0x6d975a85f8e05535d429024d18c1cf2ce2110c1142) jv jw dr dw)))&&((X (Y 0x3174533d53564123944053013c344434038235d4193db31c45839a7a379f7a218b18718a) L7 iy a3 a3)&&(X (Y 0x28710d59340189f71900c15128840e5941028a071a1100cf) sc L7 a3 a3)))&&((X (Y 0x8847c17838408c580230f49588a7c78497868cb8087a161b) od sc a3 a3)&&(X (Y 0x60600c6c785f2590cd5533c174b15168808e70a110) wy jm a3 a3))))&&((((((((X (Y 0x74b6066c964768870a) ol wy a3 a3)&&(X (Y rn) lv ol a3 a3))&&((X (Y 0x2dd1d925b29c19821a) pg lv a3 a3)&&(X (Y 0x7d08d188d78c80e84f4d61ca04465c) wv pg a3 a3)))&&((X (Y 0x4491438d52cf5e175b40a8963477d3306792388814) s8 tp dq dn)&&(X (Y 0x14375b2e18c94555cf2203941df3532a241619e312) mb jd dq dn)))&&((X (Y 0x55b4985dd51a4d959c) ww kq dx ds)&&(X (Y 0x571531150d60120947dd8d989b85c79881a35140f1cb289) zl ww dt dx)))&&(((((X (Y 0x4445c11432c08c574258d44f28c89170e5d51d27d76542c978b60872265f76161e8236a069b) 62292467712 zl dq dt)&&(X (Y 0x8410df5533cd6c72590c28605543ce2486da8c574b8436c988470a780606) jy iy dn dp))&&((X (Y oz) np jy dn dn)&&(X (Y 0x1432901cd2cf18c25120e8967d38d579285781475b) os sc a3 a3)))&&((X (Y 0x2c65c05844854c15435028de75844c) jy os a3 a3)&&(X (Y oz) np jy a3 a3)))&&((X (Y 0x58910389528f42171b5ca1448d62d046275c44b4578d14c77d37cd48679278c50881480e) yz su dv dn)&&(a3.all (fun a=>a==fw||dv.contains a)))))&&((((([4032,ft,fv,fm,fs,fr,fw,fo].all (fun r=>(fw::[4032,ft,fv,fm,fs,fr,fo]).contains r))&&(a3.all (fun a=>a==fr||dn.contains a)))&&(([4032,ft,fv,fm,fs,fr,fo].all (fun r=>(fr::[4032,ft,fv,fm,fs,fo]).contains r))&&(a3.all (fun a=>a==fo||dq.contains a))))&&(([4032,ft,fv,fm,fs,fo].all (fun r=>(fo::[4032,ft,fv,fm,fs]).contains r))&&(a3.all (fun a=>a==fs||dp.contains a))))&&(([4032,ft,fv,fm,fs].all (fun r=>(fs::[4032,ft,fv,fm]).contains r))&&(a3.all (fun a=>a==fm||dz.contains a)))))&&((((([4032,ft,fv,fm].all (fun r=>(fm::[4032,ft,fv]).contains r))&&(a3.all (fun a=>a==4032||dr.contains a)))&&(([4032,ft,fv].all (fun r=>(4032::[ft,fv]).contains r))&&(a3.all (fun a=>a==fv||dx.contains a))))&&(([ft,fv].all (fun r=>(fv::[ft]).contains r))&&(a3.all (fun a=>a==ft||dw.contains a))))&&((X (Y 0x7898838d57cf81b00a15605009c60b08575765182369d307653399612218694) gr gg a3 a3)&&(X (Y 0x80339b0a120969550f8c245a1602c87545ce7c135935388541d12328b71759178431c02218a616490780498312) je jm ei eb)))))&&((((((((X (Y 0x2ca1448e26127567176536d5694450) ng mb a3 a3)&&(X (Y tc) jh jd dn dn))&&((X (Y 0x1c365b7e13494d504f20238834134728571d8a340b59711118461c7a230a496010) gj tn dp dn)&&(X (Y 0x44635e4183923c08c789981384129d21724511b09559a) gj gj dz dp)))&&((ep.all (fun a=>dz.contains a))&&(X (Y ro) rx iy a3 a3)))&&((X (Y 0x70169f6d374d6075825205545ce4886da88556385755178b6dd4033d53095a241600a49e312) kd iy ds dp)&&(X (Y 0x68372164975560f12004815400e29f2d318d10571d8a328b8977915a249049e) ub sk ds dn)))&&(((((X (Y 0x6c33e16823a070111941f28759388d74546360031e) je je ed ea)&&(X (Y 0x3e13a000161931f18749378d00561d7a318b49731100461c32218a496790) lj nq dn dn))&&((X (Y io) je ly a3 a3)&&(X (Y 0x25b5613d521a52039400119949f60731378d10529d5a370b41789100461c32218a79649049e312) jx kz dn dn)))&&(([ft,fm].all (fun r=>(fm::[ft]).contains r))&&(X (Y 0x11b06108915500f29a1e02d418e8998d378d59d491610) gj gj dt dn)))&&((X (Y 0x10311b16108905500f28229a2e01d418e70111975f28711360d88589d897791584490480498) mo jm ei eb)&&(X (Y 0x5d04d158d54c48e50f76266371f6de6206a11560571130d20140952ca1cb24624865c65d6986da) je jm ep eb))))&&(((((X (Y ml) kh jf dt dn)&&(ed.all (fun a=>dt.contains a)))&&(([63,ft,fp,fm].all (fun r=>(63::[ft,fp,fm]).contains r))&&([ft,fp,fm].all (fun r=>(fm::[ft,fp]).contains r))))&&(([ft,fp].all (fun r=>(fp::[ft]).contains r))&&(X (Y 0x48379b62118931500f50281a3945c18d975f2c745314d30561d7a318b01749148461c7a218a316010300798312) jl gy du dn)))&&((X (Y 0x85780b7dd7858910d208605810c5094db58f68770d28e) jl jl dt du)&&(X (Y 0x60670a74b6476c96886127167576536d5694) jx os a3 a3))))&&(((((X (Y 0x55b54951a5084d94c75dd5cb59c58a498486) kc gx a3 a3)&&(X (Y io) kq lc dz dn))&&((X (Y 0x64376170969560f04265a16010805400e1c17192df28711318d18561d46340b01731140461c32230a196790780312) wn tm ds dn)&&(X (Y io) pp re a3 a3)))&&((X (Y 0x4533193814073df15401a1080e049d58b56379b889706) ja ja dw dp)&&(X (Y 0x20768d81338151f09960c79260020b09151768582339d8147108967046cf8556c3) lk L7 a3 a3)))&&(([63,ft,fp,fm,fs,fo].all (fun r=>(ft::[63,fp,fm,fs,fo]).contains r))&&([63,fp,fm,fs,fo].all (fun r=>(fs::[63,fp,fm,fo]).contains r))))))&&(((((((([63,fp,fm,fo].all (fun r=>(fo::[63,fp,fm]).contains r))&&(a3.all (fun a=>a==63||dt.contains a)))&&(([63,fp,fm].all (fun r=>(63::[fp,fm]).contains r))&&(a3.all (fun a=>a==fp||ds.contains a))))&&(([fp,fm].all (fun r=>(fp::[fm]).contains r))&&(X (Y 0x5dd4d955b4988a028859a10240e714) mq ic a3 a3)))&&((X (Y 0x5f1630a20211200de20a18939030f51649569c61b) ks mq a3 a3)&&(X (Y 0x28840e5941028a071a) mr ks a3 a3)))&&(((((X (Y 0xc40c13d03cd55655324a24786285f6dc6d9) ta sc a3 a3)&&(X (Y 0x10870e29441a5828a000660c01204764d05358b41111771d2858a37100c96cf0d5) uc ll a3 a3))&&((X (Y 0xc43d055624a8626dc) 2662410 aa0 dt dt)&&(X (Y 0x7c365b0611c94d534f8028c5884780) 637534246 sk dp dn)))&&((X (Y 0x70375b76168961564f10215a72010801404e40145945f4073135855dd62300b49731188461c4a260a796310600486) gh gu dw dp)&&(fh.all (fun a=>dw.contains a))))&&((X (Y 0x5433db3e13c93d54c235a6607c81d404e5c145975f8c72d314d58541d72388b29711170429c5a241648031831e306312) uh lr ex eh)&&(X (Y 0x8844015832808857028d044d5cf2cc89174e8565d32528576d478a2c778b60882275f6e161e7236a075c699) vj lq ef eb))))&&(((((X (Y 0x1435db2e18c945574f51a2203944d91df35345d45759c2a241649819e312) iz jd dq dn)&&(X (Y 0x6e360b6456917173df30769934138d4137893c380f89530020c292382114404) my iz ds dq))&&((X (Y 0x44335b3e138931540f74265a36064861470e8c17d941f34779388d8dd46344b01711100479c32260a496490318486) 241338 kr eo ec)&&(X (Y 0xc28605543ce2486da) kz ue a3 a3)))&&((dp.all (fun a=>a==63||eo.contains a))&&([63,4032,ft,fv].all (fun r=>(63::[4032,ft,fv]).contains r))))&&((dp.all (fun a=>a==4032||ef.contains a))&&(dp.all (fun a=>a==fv||ex.contains a)))))&&(((((dp.all (fun a=>a==ft||fh.contains a))&&(X (Y 0x5435025c17598df2c715344d584480) gh gh dq dp))&&((X (Y 0x7898038d57cf89b00a08415605082209c60b68575765182309d307381653399200612218502) gu gh ds dq)&&(X (Y 0x2091cb09b01805d0da15911c8157927d78548d389638f351) la gu dt ds)))&&((fg.all (fun a=>dx.contains a))&&(X (Y 0x34339b32144941564262074871401f14711310571d4a35cb5974111a258a486) 11814088715 mv ep ee)))&&((X (Y 0x6577536d57166126947456416c370460068265d3517e31cb) 11182122 ru ed ea)&&(X (Y sd) 11814089408 nh a3 a3)))))=AB:=by decide +kernel
abbrev q25:=F a7
abbrev q2d:=H a7
abbrev q2g:=E q25
abbrev q2h:=G a7
abbrev q2o:=H q25
abbrev q2r:=E a7
abbrev oU:=N (E q2g)
abbrev oW:=G q2d
abbrev oZ:=F q2h
abbrev pB:=N (H (F q25))
abbrev pC:=N (F q2g)
abbrev pI:=E q2d
abbrev pW:=E q2h
abbrev qB:=O (E q2o)
abbrev qC:=N (G q2g)
abbrev qK:=N (G q2o)
abbrev qL:=E q2r
abbrev qN:=H q2d
abbrev qY:=G q2r
abbrev qZ:=F q2r
abbrev rH:=N (H q2g)
abbrev rO:=G q2h
abbrev rP:=H q2h
abbrev rQ:=G q25
abbrev rR:=F q2o
abbrev rS:=H q2r
abbrev rT:=F q2d
abbrev sQ:=F q25
abbrev sZ:=H oZ
abbrev tV:=N (E q2o)
abbrev tZ:=N (G pW)
abbrev uG:=N (F oW)
abbrev uH:=N (G oW)
abbrev uX:=O (E pI)
abbrev vB:=O (E qN)
lemma b9:((((((((((([63,ft,fv,fm].all (fun r=>(63::[ft,fv,fm]).contains r))&&([ft,fv,fm].all (fun r=>(fm::[ft,fv]).contains r)))&&((dn.all (fun a=>a==fv||fg.contains a))&&(X (Y 0x9b06110915500f66070875460e8878d378d58b491190) iq iq dt dn)))&&((dt.all (fun a=>a==fr||ed.contains a))&&([fq,fs,fr,fw,fo].all (fun r=>(fr::[fq,fs,fw,fo]).contains r))))&&((dt.all (fun a=>a==fs||eo.contains a))&&([fq,fs,fw,fo].all (fun r=>(fs::[fq,fw,fo]).contains r))))&&(((((dt.all (fun a=>a==fo||ez.contains a))&&([fq,fw,fo].all (fun r=>(fo::[fq,fw]).contains r)))&&((dt.all (fun a=>a==fw||ej.contains a))&&([fq,fw].all (fun r=>(fw::[fq]).contains r))))&&((dt.all (fun a=>a==fq||el.contains a))&&([fq].all (fun r=>(fq::[]).contains r))))&&((g6 il 12 14 dt)&&(X (Y 0x2888a071a40e594102) mr ks ey fc))))&&(((((g6 mr 10 14 ey)&&(g6 ks 10 14 fc))&&((X (Y 0x80351b6a120939508f78249a62018831400e48101931f18779360d8c55dd5e345730479c02218a616490) 44034162729 lr em eh)&&(em.all (fun a=>du.contains a))))&&((X (Y 0x38309b82120951568f44215a8e02c85d474e1417598df2c75d344d44545d40441c300318) kr ti em em)&&(X (Y 0x48379b62100919530f50281a5085c18d975f1472d344d2c55cb18461c7a248a016310798) ol je em ea)))&&((X (Y 0x7997db81a85889c8dd85f7a149349530d30f187189001003) 9817030656 yv dz ds)&&(em.all (fun a=>dz.contains a)))))&&(((((X (Y 0x14345b5e17498d52cf39a5203883594df3472dd44b41c5a240a31849e306) pv mx fe em)&&(X (Y lu) rf re a3 a3))&&((X (Y vn) rq rf a3 a3)&&(X (Y 0x89c7997d88db81a85d4163133524553943d71872c9001143) sl kq dz ds)))&&((X (Y 0x85f8538cd8997818076de89274c7187006865608545ce59a8828483e33d741d4053cb0e16d540f11b70388911629c) pf lk dz dp)&&(X (Y 0x88381b7e17898d57cf28221a1e01882d478e70119919f60775360d10529d72300b11789158401c2a248a010798306) jx kz dz dn)))&&((X (Y 0x41c35931845b39a3dd5a24df49e5e15205632c9143) vz vy dx dz)&&(X (Y 0x20980351538f0a169b8848c520708151338d81f69920680051238c09e698) 55848422656 rf a3 a3))))&&((((((((X (Y 0x31035130d4a24e359f5de5205615d649318a1cb18700404500161c65d619) ve 55848422656 a3 a3)&&(X (Y 0x4700614b10840e5942828a071a0c9) ud ve a3 a3))&&((X (Y 0x5543ce6da0c2860248) ul rm dx dx)&&(X (Y 0x59510371b40f8a1289) vi ul dx dx)))&&((X (Y 0x5534958c58417838847c08026d961b8d178d7cf89084c80e247189) ts ul dx dx)&&(X (Y 0x25b21a1d92dd29c198) oe oc dn dn)))&&((X (Y 0x78948301518f62131b7ca4c40561d066235c60b00549779132319d6477cd30648060c61e80850280e6a0) ui oe du dn)&&(X (Y 0x2c645e5d88cc15274028741f59988d11370115d1573e155b0d52888a011a40e714582422) rf ui dq du)))&&(((((X (Y 0x4015832808857024cf1cc7d164e2528576d478b608760) 74898 77843 dv dt)&&(X (Y 0x615e05808c0d210004775f68d6d370110b12371d2112572850c90e150f58328812071a10e59488288a110) lp ui dt du))&&((X (Y 0x7c44c31c03456427901cd48f18c19160e8562522576d48ca2c674882265f6e175e6236a069c) rq lp dp dt)&&([4032,fs,fr,fw,fo].all (fun r=>(fs::[4032,fr,fw,fo]).contains r))))&&(([4032,fr,fw,fo].all (fun r=>(4032::[fr,fw,fo]).contains r))&&([fr,fw,fo].all (fun r=>(fw::[fr,fo]).contains r))))&&(([fr,fo].all (fun r=>(fr::[fo]).contains r))&&([fo].all (fun r=>(fo::[]).contains r)))))&&(((((X (Y 0x49430e61a7828c58008438847c1188) 35442266112 yp dx dx)&&(X (Y 0x59c4d951855b49a5dd81e38c206080) wq lc dx ds))&&((X (Y 0x8a08a340e41159459710800604708b14a0c914210571a71d) ou ll a3 a3)&&(X (Y sd) yc oq a3 a3)))&&((X (Y rp) sv jn a3 a3)&&(X (Y 0x31841c45d3593db39a) nl sv a3 a3)))&&((X (Y 0x6c35616825207411595df2c78d344d7045a260049e) pb jn a3 a3)&&(X (Y 0x3d70d36d62528543456441c07c241d29889a2cc8ce21e) 112347 pb a3 a3))))&&(((((X (Y 0x60319b02178949530f70229a12088859440e6411d91df28589d72310b59741118479c62200a49631060019819e) jq jw dv dy)&&([fw].all (fun r=>(fw::[]).contains r)))&&((X (Y 0x45314d2d95c18c775f1545ce8da4427482e031500f19b48378962101200c79878641611029c88a) zq pp a3 a3)&&(X (Y 0x49e3514e37d71cb04565d5205a2561) 7518028224 xf a3 a3)))&&((X (Y 0x6e065e61f6a376272170e60c64d6d169074f5544d25575562481c624b24a7426406017056c4683) zw 7518028224 a3 a3)&&(X (Y 0x7576946536126d5716) kc gx fa ec)))&&((X (Y 0x28928759b4985dd51a5594dc8837808c58028417c44d559342131e4633a03df362) od gx fa ec)&&(fa.all (fun a=>dq.contains a))))))&&((((((((fa.all (fun a=>dx.contains a))&&(X (Y 0x6431db0613494d57cf7422da1604485d48ce60119901f30749378d2c545d46344b30479c1a200a49661078079831e306) jb jv dp dn))&&((X (Y 0x59440e71a1022888a059741171d10528b8a3) jq jb dp dp)&&(ex.all (fun a=>dx.contains a))))&&((ex.all (fun a=>dp.contains a))&&(dx.all (fun a=>a==fs||ex.contains a))))&&((dx.all (fun a=>a==fo||fa.contains a))&&(dx.all (fun a=>a==fw||ey.contains a))))&&(((((dx.all (fun a=>a==fq||fe.contains a))&&(g6 ir 12 14 fg))&&((X (Y 0x4043c134330044538255324785f6d9) ma gx ec ec)&&(g6 se 11 14 fa)))&&((g6 ir 12 14 ex)&&(g6 pv 10 14 fe)))&&((g6 ir 12 14 dx)&&(X (Y 0x24325b20221a1c11d92c52dd18401c7a260a496310600198) jw jb fd ee))))&&(((((g6 jw 9 14 fd)&&(X (Y 0x28640c59271810089e2c744d5d37591418df28b41159771d1058a3) 216320 29120 dy dy))&&((X (Y 0x5c115f8d344d2c77595025208c55e35435615845a248049e) 10119552 ue eg eg)&&(X (Y 0x7863187c735980b22339d69151708520982169b38f51508380839a88a41c) 637692288 ma eg ec)))&&((X (Y 0x31c3d941845b35a39d4a255f59e5e14e05235d351519024d28c2cf1ce21100a0c710614904808b) 374957440 tw eg ec)&&(X (Y rn) jh my ds ds)))&&((X (Y 0x41c35931845b3da39d5a24df49e5e15605235155d438f44e2c92c8143142) 886259712 jh dw ds)&&(eg.all (fun a=>dy.contains a)))))&&(((((eg.all (fun a=>dw.contains a))&&(g6 vo 10 14 eg))&&((X (Y 0x61c7a249631000a0471060c908814b) jb jw dw dw)&&(X (Y 0x59459740e41171a71d1021058a08a328828b) jq jb dw dw)))&&((X (Y 0x7c78088cb59540f71b1038892a159240c71810028689e88a) 91542 ja dp dp)&&(X (Y 0x65364d69468e7577516d56cf61260c716710) nx th dp dp)))&&((X (Y 0x3db3d539a39435935310541d8a328b71759159c416318312) nl jn dp dp)&&(X (Y 0x28640c59271810089e28b41159771d1058a3) 23622411648 ll a3 a3)))))&&((((((((X (Y 0x7036a160975564f8827888d47ce40130745358548b00a) nj nj dw dp)&&(X (Y 0x3d02622e31df19e2202a12962d71d319221425524a0c46dc) 108160 ua dw dw))&&((X (Y 0x3513ce7e38601160571530120d40951cb24865d6da) vu ug dw dw)&&(X (Y 0x5174a34dd50b5855518147a07da48888284e7d361f6077016cd19e28024c8952a171b58910310f2962a2404) 834928689 pt ds dp)))&&((X (Y 0x2dd1d925b29c19821a2d11cd24f29018c20e2e31df2612a219e220) 12848241 834928689 dr ds)&&(X (Y 0x3517e31160571530120940d51cb65d) 91542 ug dw dw)))&&((X (Y 0x48355b5e14c951558f60251a76064870e1814d92df28d7855dd89130459c498) nd lz dr dp)&&(X (Y 0x1f1630620e10a011e60774b64a6c968870610d1510100cf08e04c49349671961c) ut nd ds dr)))&&(((((X (Y 0x8578d37d58967928140c50c13dd45935b41c31839a2512cd1cf29018c20e7e385f) xu ut dw ds)&&(X (Y 0x8178a379d7cb8858515a049a4c858254e29f19928124d71e7006cc421403122) wh pt dr dp))&&((X (Y 0x8a328b4cd5915d054f50e48c10571d) wg wh dr dr)&&(X (Y 0x3484ce7d465a1c206040658c89271828011e58788d11371940129f3cb5518576dd2450e310a11011688454984f0d5843) 31138633565 tr dw dr)))&&((dw.all (fun a=>a==fw||fd.contains a))&&(dw.all (fun a=>a==fq||ee.contains a))))&&((g6 jp 11 14 ei)&&(X (Y 0x68376160965570f16000805410e0016192df18719328d78b79789100461c7a248a196190306) jg mx fl em))))&&(((((g6 jg 10 14 fl)&&(X (Y 0x25b3e10421da3606484d47ce10129941f70759388d2dd46329c42219831e) mo ly a3 a3))&&((X (Y 0x8a059440e71a1022888a359741171d10528b8a159540f71b103289) ou jt dp dp)&&(X (Y 0x65364d1428e07545ce2c845a1058a371759128b41d6d56cf61260c) pc iy dp dp)))&&((X (Y 0x3db14245a8e02c85d474e35941c318) ko kv dp dp)&&(X (Y tb) jo jh fb ea)))&&((fb.all (fun a=>dp.contains a))&&(dp.all (fun a=>a==fp||fb.contains a)))))&&((((([fp].all (fun r=>(fp::[]).contains r))&&(g6 kl 11 14 fh))&&((fh.all (fun a=>dp.contains a))&&(g6 jb 9 14 ee)))&&((g6 xp 12 14 dw)&&(X (Y 0x89929859b11a41d1de4e10603632961d31921950143172cc2cf14e2460c80c0) vp ur dv ds)))&&((X (Y ro) zv St ds dx)&&(X (Y rp) kd gx eu ec)))))=AB:=by decide +kernel
abbrev q2c:=G b9
abbrev q2j:=E b9
abbrev q2m:=H b9
abbrev q2p:=F b9
abbrev oQ:=F q2c
abbrev oV:=H (E q2m)
abbrev oX:=G q2j
abbrev mJ:=G q2c
abbrev lL:=F q2p
abbrev qP:=H q2p
abbrev rA:=E q2c
abbrev rB:=E q2j
abbrev rC:=H q2j
abbrev rU:=H q2c
abbrev rV:=G q2p
abbrev rW:=E q2p
abbrev rX:=F q2j
abbrev rY:=G q2m
abbrev rZ:=F q2m
abbrev sA:=H q2m
abbrev sJ:=N (E oQ)
abbrev sK:=N (F oX)
abbrev tW:=E q2m
abbrev lN:=N (H lL)
abbrev mS:=O (E oX)
abbrev uL:=O oV
abbrev uY:=F oQ
lemma b7:(((((((((((X (Y 0x8e28610c59271840089e2470cd5536d93c185f151) lv jm eu eb)&&(X (Y 0x71f2a012342159e68708b38950605d35b4d84435c0315) kh kq dv dz))&&((X (Y tb) 954433536 s7 eu eb)&&(eu.all (fun a=>dv.contains a))))&&((eu.all (fun a=>ds.contains a))&&(g6 mm 11 14 eu)))&&((X (Y 0x7d78d38158567928946457416836c460070271b69c8d17cd88f81078c84e7e31cb20920a) 42530242599 lp ds dt)&&(g6 gu 10 14 er)))&&(((((g6 gy 10 14 ea)&&(X (Y 0x3074533813df4192d220025e29828b4117576856e371d28840e71470256059a7040e26d56c3) 51254587439 se ec fa))&&((g6 51254587439 11 14 ec)&&(g6 kl 11 14 fb)))&&((X (Y 0x3df5630e26e025e38750b08a6c96886864d105064e64c6534970166d561469200570270069d) pl lq ek eb)&&(ek.all (fun a=>dr.contains a))))&&((ek.all (fun a=>dq.contains a))&&(X (Y 0x80389b7e17898d57cf20229a1e01882d478e18111919f00715300d28571d12360b71789178441c02230a01619060031e486) gr gg eb ek))))&&(((((g6 gr 10 14 eb)&&(X (Y 0x28788d59370141f11978c6008d174580e68284f6c3) nf ni dv dp))&&((X (Y 0x18a0044963107a261c18b0054973117a361d) nm nf du dv)&&(X (Y 0x14b0060c904708810a) lh nm du du)))&&((X (Y 0x6d56cf6e11ca0446564d03627dc7577517637d364d61260c61e69468e6a0) mh jy a3 a3)&&(X (Y 0x447d088d84f78c8d180e6567136d56127576941ca) wu pg a3 a3)))&&((X (Y 0x16305f0e101e0a0122) nx sp dq dq)&&(X (Y 0x75774b4636524c61d835e0407cc6d56c93e11d36476946883a071670a422) oj rv ek ec))))&&(((((dq.all (fun a=>a==4032||ek.contains a))&&(X (Y 0x34365b7e10494d51cf3823881c134740571d8a310b59729128440a300306) 46892497600 gj dp dn))&&((X (Y 0x7a318b61d005311497) md iz a3 a3)&&(X (Y 0x2ca1448e25d675c450) wz os a3 a3)))&&((X (Y uo) ld rd a3 a3)&&(X (Y 0x2dc29919825b21a1dd5e259f49e5615204e34d65d31d02cd18c24f20e29114a1070060c908804b144141) xj ut dr ds)))&&((X (Y 0x2877193c33004453824013445933e131e4633a035f42240d) 9320640 12848241 dr dr)&&(X (Y 0x1cb0db01805d09a15911c8557927d78148d3896351) so uv dr dr))))&&((((((((X (Y 0x2442c12831801c52023d044d2961d32551922d721424a2c78628df6dc759) yy 77843 dr dt)&&([4032,fq,fs,fr,fo].all (fun r=>(4032::[fq,fs,fr,fo]).contains r)))&&(([fq,fs,fr,fo].all (fun r=>(fr::[fq,fs,fo]).contains r))&&([fq,fs,fo].all (fun r=>(fs::[fq,fo]).contains r))))&&(([fq,fo].all (fun r=>(fo::[fq]).contains r))&&(a3.all (fun a=>a==fq||du.contains a))))&&((X (Y 0x7898038957cf8db00a08409605082215c60b685697651307381393200212502) sw oa dz dn)&&(X (Y 0x8309b16110901504f80215a8e08887947ce7c17d945f4073138dd70b61788489c196780798) pc kz dt dn)))&&(((((X (Y 0x5548606da2480c23ce) lp zq a3 a3)&&(X (Y 0x7d76536550563521d488570170340028285d6d93d825a8d184d7cf8908cc2ce7a31a018b247) xr lp a3 a3))&&((X (Y 0x1e329d24519121789984178d81311b00f09541839259a) 33806090271 tz dt dn)&&(X (Y 0x20a08451639082269c20b08551739182369d) jb jq dy dv)))&&((X (Y 0x81f51308d69938120700c1510cf110) vb vb dy dp)&&(eh.all (fun a=>dy.contains a))))&&((dt.all (fun a=>a==gn||eh.contains a))&&([ft,fm,gn].all (fun r=>(gn::[ft,fm]).contains r)))))&&(((((fe.all (fun a=>du.contains a))&&(X (Y 0x7898438158cf7e189b18a7842162d01e219c30b8c539736331d0077c1093799606692688802) kv oi er fe))&&((X (Y 0x80228640c59271888011e7c128b41159771d1058a3884843) pc lk a3 a3)&&(X (Y 0x14315b06110909500f74215a66070815460e2c11191df28771318d44501d1a340b61731118441c2a2196790600312) 191406 wt a3 a3)))&&((X (Y io) 32715694110 wm a3 a3)&&(X (Y 0x4365b7e13494d51cf14275a8e04485d42ce40a306) jv jw dq dy)))&&((X (Y 0x4482ce1545da7428e040628c11259870089e3c724d0d35596c185f75715d71611c6d50db) oe ve a3 a3)&&(X (Y 0x30778d19360101f4994468cc2d274015e5d838b8112176850a351d40888e29470212059a3ca8502566c40e255c) sw oa dy dq))))&&(((((X (Y 0x4c365b0617c93551cf34265a4e00481d47ce1c135f4c735348561d02378b3171915845a258a41630049e306312) s6 ss dp dn)&&(X (Y uq) pk s6 dp dp))&&((X (Y 0x2861cb7006046457416c368259e4a24e35df56152040c351) pk nd dr dr)&&([4032,fs,fr,fo].all (fun r=>(4032::[fs,fr,fo]).contains r))))&&(([fs,fr,fo].all (fun r=>(fr::[fs,fo]).contains r))&&([fs,fo].all (fun r=>(fs::[fo]).contains r))))&&((X (Y sd) oi ii a3 a3)&&(X (Y 0x66360b71d6c569171705f0071190c108d6d30e178989b80f11509e30641880038c69238829a41459c) ko oi a3 a3)))))&&((((((((X (Y 0x71069164d60c74e6cf82351720b085) kv ko a3 a3)&&(X (Y 0x7d74e305d1cb64535181409a89359f11928770140d7920188955a111b28970340f) xv zq a3 a3))&&((dy.all (fun a=>a==fp||er.contains a))&&(fj.all (fun a=>dz.contains a))))&&((fd.all (fun a=>dw.contains a))&&(dv.all (fun a=>a==fp||eu.contains a))))&&((dv.all (fun a=>a==63||ej.contains a))&&(dv.all (fun a=>a==ft||fd.contains a))))&&(((((dv.all (fun a=>a==fm||fj.contains a))&&(X (Y 0x14909500f06111b74a6966106622171911e381378d392) gj gj ds dv))&&(([63,ft,fp,fm,fq,fs,gn,fr,fw].all (fun r=>(fs::[63,ft,fp,fm,fq,gn,fr,fw]).contains r))&&([63,ft,fp,fm,fq,gn,fr,fw].all (fun r=>(fw::[63,ft,fp,fm,fq,gn,fr]).contains r))))&&(([63,ft,fp,fm,fq,gn,fr].all (fun r=>(fr::[63,ft,fp,fm,fq,gn]).contains r))&&([63,ft,fp,fm,fq,gn].all (fun r=>(fq::[63,ft,fp,fm,gn]).contains r))))&&(([63,ft,fp,fm,gn].all (fun r=>(fp::[63,ft,fm,gn]).contains r))&&(a3.all (fun a=>a==gn||dy.contains a)))))&&((((([63,ft,fm,gn].all (fun r=>(gn::[63,ft,fm]).contains r))&&(X (Y 0x5c175f15344d2c78d95026a058372111540f28989b48061e) pe gy dq dp))&&((X (Y te) jl pe dq dq)&&(X (Y 0x54355b56150251a5205c115975f2c78d344d8c55dd48401c62218a796310780498) zd zg dq dp)))&&((X (Y vl) wr zd dq dq)&&(X (Y 0x55b3e15490424da3606481d47ce10159941f70729388d5dd4635cb42249831e486) pe iu dn dn)))&&((X (Y te) jl pe dp dn)&&(X (Y 0x6176d37557166526947858418c38847c080219d2592db29c1d821a25118d1cf2902cc20e7e37a1) md s7 ef eb))))&&(((((ef.all (fun a=>dp.contains a))&&(X (Y 0x7a27a07a318a18818b61c61a61d00400200549649449731030e311) md ng dz dz))&&((X (Y 0x8c381b7e17898957cf2c221a1e018829478e74119919f60771360d2dd2e300b11701129c2a248a490798306) pu kz dz dn)&&(X (Y 0x8c379b8098957cf74261a7a060871464e5c149989f70759358d44531d8a348b41759158401c30a480198312) lz ss dz dn)))&&((X (Y 0x28e2541da1822e010c0d205815e70d6d375f8918573d6) ld jm eo eb)&&([63,4032,fp,fm].all (fun r=>(fp::[63,4032,fm]).contains r))))&&(([63,4032,fm].all (fun r=>(63::[4032,fm]).contains r))&&(dp.all (fun a=>a==fm||et.contains a))))))&&(((((((([4032,fm].all (fun r=>(fm::[4032]).contains r))&&(X (Y 0x8d31557564522d48416c43c02428dd7d985b7dc3581da78d79018e89f2a0287) tu ul dq dx))&&((X (Y 0x85724b3dd5630c56d17923187d335981439a89641c) sl tu dn dq)&&(X (Y 0x55b56151a5204d94df5dd5e359c5a249849e) 11184810 jf dn dn)))&&((X (Y vl) oo 11184810 dn dn)&&(X (Y 0x49330d61900118779f49430e61a0021887a049530f61b0031897a1) 8652897 th du dp)))&&((X (Y 0x5df4e35a256152049e2c744d7416457046c3682600) xh nd dr dr)&&(es.all (fun a=>du.contains a))))&&(((((es.all (fun a=>dr.contains a))&&(dr.all (fun a=>a==fq||es.contains a)))&&(([fv,fq,fs,fr,fo].all (fun r=>(fq::[fv,fs,fr,fo]).contains r))&&(X (Y 0x8615e05810c0d268775f70d6d380b89185750958f28e) jl jl ds dp)))&&((X (Y 0x18778d49300131f6198d180e89084f) xk L7 a3 a3)&&([63,4032,fv,fp,fm,fq,fs,fr,fo].all (fun r=>(fm::[63,4032,fv,fp,fq,fs,fr,fo]).contains r))))&&(([63,4032,fv,fp,fq,fs,fr,fo].all (fun r=>(63::[4032,fv,fp,fq,fs,fr,fo]).contains r))&&([4032,fv,fp,fq,fs,fr,fo].all (fun r=>(fp::[4032,fv,fq,fs,fr,fo]).contains r)))))&&((((([4032,fv,fq,fs,fr,fo].all (fun r=>(fq::[4032,fv,fs,fr,fo]).contains r))&&([4032,fv,fs,fr,fo].all (fun r=>(4032::[fv,fs,fr,fo]).contains r)))&&(([fv,fs,fr,fo].all (fun r=>(fv::[fs,fr,fo]).contains r))&&(X (Y 0x6447c13437c04c51c271088d70f64c59128e6d685371589271725460a7876497c688b7c86a281f62166375c) ms kh dp dt)))&&(([fp,fs,fr,fw,fo].all (fun r=>(fp::[fs,fr,fw,fo]).contains r))&&([fs,fr,fw,fo].all (fun r=>(fw::[fs,fr,fo]).contains r))))&&(([fs,fr,fo].all (fun r=>(fs::[fr,fo]).contains r))&&(X (Y 0x5445c15834804c55023d044d24a2c76e275f72161e6636a0) nr mq a3 a3))))&&(((((X (Y 0x2c744d8d37415df1597926008146828967048556c3) tv ks a3 a3)&&(X (Y 0x24a0c48626126d67576537156943d0) uh ru ey ea))&&((X (Y jk) kk lq eb eb)&&(X (Y 0x5085ce49459a4c25604862cc2981c025e4c714d1190df5cb41d3e358a6e2549) vj kk ew eb)))&&((dv.all (fun a=>a==4032||ew.contains a))&&(dv.all (fun a=>a==fv||ey.contains a))))&&((X (Y 0x4c351b5a14895cf7c281a8a07885948ce7d911f00714d8dd42330b89c60a798) la gh ds dv)&&(fb.all (fun a=>ds.contains a))))))=AB:=by decide +kernel
abbrev q2b:=E b7
abbrev q2e:=G b7
abbrev q2k:=H b7
abbrev q2n:=F b7
abbrev oR:=G q2b
abbrev oT:=O (E (G q2e))
abbrev pK:=F q2e
abbrev pN:=H q2b
abbrev lM:=G q2n
abbrev pX:=F q2k
abbrev qG:=G q2k
abbrev qQ:=H q2n
abbrev qR:=F q2b
abbrev qT:=H q2k
abbrev rD:=G q2e
abbrev rE:=H q2e
abbrev rF:=F q2n
abbrev sB:=E q2e
abbrev sC:=E q2n
abbrev sD:=E q2b
abbrev sE:=E q2k
abbrev sL:=O (G pN)
abbrev mT:=O (H pK)
abbrev lO:=N (E lM)
abbrev uD:=O (G pX)
abbrev uM:=H oR
abbrev vC:=N (E pK)
abbrev vD:=N (F oR)
abbrev vE:=O (E oR)
abbrev vF:=N (H qG)
abbrev vI:=N (F rD)
lemma c9:(((((((((((X (Y uq) kp iy dp dp)&&(X (Y 0x4c958348f5e151b04a01016209c7cb79181d18d219398) kc jy dx dn))&&((X (Y 0x61e01848c01228771f11958d89340128b12341d89171758528942159b70f1158832885a089a10e414702) iy ma eo ec)&&([63,fv,fp,fm].all (fun r=>(63::[fv,fp,fm]).contains r))))&&(([fv,fp,fm].all (fun r=>(fv::[fp,fm]).contains r))&&(X (Y 0x5834db5e150948f2821da2e018e70175f60d885791010) ip ip ds dp)))&&((X (Y 0x68376164971560f16004811400e1017195df4c759348d5cb89779100461c7a248a416310306) mx jg ds dn)&&(X (Y 0x30934339540f42145b60a64469671046275c48b4c55176913a351d7877c181368d51f39978021260c61e2185026a0) ie kl dz dp)))&&(((((g6 ie 11 14 fj)&&(X (Y 0x8438027c18c5884780) wd pa ff eh))&&((g6 wd 10 14 ff)&&(g6 ie 11 14 ep)))&&((g6 ie 11 14 fk)&&(fk.all (fun a=>dz.contains a))))&&((g6 ii 10 14 et)&&(g6 mx 10 14 em))))&&(((((g6 ie 11 14 dz)&&(X (Y 0x4503118e27a35d649714a00b0471060880c900400575c61d) nf lh ew el))&&((g6 nf 9 14 ew)&&(X (Y 0x8351b6a120981538f81a5204d94df5dd5e359c5a249849e) vk jf dy dn)))&&((X (Y 0x70375b6a174961564f10215a12070801404e40145941f4473138858dd12388b79741158479c02260a496310600486) vs ti en em)&&(X (Y vn) 14380416 vs en en)))&&((X (Y 0x5535155120c10830802dd25921b29c1d819a2d120d18f29024c1ce2e319f1e12a221e260) 9963942 vq en ea)&&(X (Y 0x8321b6a180951538f81a22000119961f78749330d2dd2e329c2a279819e) 14159286 zh en ea))))&&(((((en.all (fun a=>dy.contains a))&&(g6 rg 10 14 en))&&((X (Y jk) gh rg ev en)&&(g6 gh 10 14 ev)))&&((g6 gg 10 14 ek)&&(X (Y 0x8d079188d7cc80e84f7a27e35d649749374a60b7076466886c96046457417006826c365c65d619) ni lh ef el)))&&((g6 ni 9 14 ef)&&(X (Y 0x10a14b0470060880c9) nm lh es el))))&&((((((((g6 nm 9 14 es)&&(X (Y 0x2dd1d925b29c19821a2e31df2612a219e220) 13048945 ut dr ds))&&((X (Y 0x3073934013df45921228025e2d820b39151758556351d2483ce81488286055a8960e20dc6e1) pl kk dr du)&&(X (Y 0x65c61936231f41e3e13a04634d649331030d1ca187044001) 37590284480 pl dr dr)))&&((X (Y 0x2441c12831802c52023d05568626dc) 2663040 aa0 dr dt)&&(X (Y 0x8e22ca75c1443534563944173d5312) 54526160000 pk dr dr)))&&((X (Y 0x20325b2e11c929518f21a16004811400e1012995df4c759348d2dd5cb89779100419c7a248a416310318486) pv jg dr dn)&&(X (Y 0x9a0182c744d5d31597418df11c0db) kk kk el eb)))&&(((((X (Y 0x2c874e5d445a1428e060c64d7106cf) kk kk ee eb)&&(X (Y 0x49e6003514e37d71cb64505d5206825a27045616c3) px rm du du))&&((du.all (fun a=>a==fm||em.contains a))&&([63,ft,fp,fm].all (fun r=>(fm::[63,ft,fp]).contains r))))&&((du.all (fun a=>a==ft||ee.contains a))&&([63,ft,fp].all (fun r=>(ft::[63,fp]).contains r))))&&((du.all (fun a=>a==fp||eb.contains a))&&([63,fp].all (fun r=>(fp::[63]).contains r)))))&&(((((du.all (fun a=>a==63||el.contains a))&&([63].all (fun r=>(63::[]).contains r)))&&((X (Y 0x39f3d345930140721e25240c2d81802868548da2028888635573d155d24558b6d5583709284) lf gu dr du)&&(X (Y 0x69b71805f0a10e011e02216351559238f40c209286) gh lf dr dr)))&&((dr.all (fun a=>a==fo||ek.contains a))&&([fq,fs,fr,fw,fo].all (fun r=>(fo::[fq,fs,fr,fw]).contains r))))&&(([fq,fs,fr,fw].all (fun r=>(fq::[fs,fr,fw]).contains r))&&(dr.all (fun a=>a==fs||ef.contains a)))))&&((((([fs,fr,fw].all (fun r=>(fs::[fr,fw]).contains r))&&(dr.all (fun a=>a==fr||ev.contains a)))&&(([fr,fw].all (fun r=>(fr::[fw]).contains r))&&(dr.all (fun a=>a==fw||ew.contains a))))&&((g6 ig 13 14 dr)&&(X (Y 0x80309b6a120951538f68281a7c17d98c58dd88489c780798) jz gh dv dv)))&&((X (Y 0x10389b72128959540f81a1418d975f2c75d344d798) 58888249344 lc dv dn)&&(X (Y 0x4d73637dd1cb6450513a039a38249331f79918760100d61e0183003e13db3c342241c404) zm lz du dp)))))&&((((((((eb.all (fun a=>du.contains a))&&(ds.all (fun a=>a==fr||ea.contains a)))&&(([fq,fr,fo].all (fun r=>(fr::[fq,fo]).contains r))&&(ds.all (fun a=>a==fo||ec.contains a))))&&((ds.all (fun a=>a==fq||eb.contains a))&&(X (Y 0x11989b59a41829c29d05f0614e035e1e21231531155d44522d62970cd04f10e04c2501d10070c900804604a0cb081143100) km jj dv ds)))&&((X (Y 0x25b21a1d92dd29c198) 61203521145 km dv dv)&&(X (Y 0x15b06108911500f2da1e029418e8d989378d1055dd8a328b59749159c610498) ld je ez ea)))&&(((((dq.all (fun a=>a==63||ez.contains a))&&([63,4032,fp,fm].all (fun r=>(63::[4032,fp,fm]).contains r)))&&((dq.all (fun a=>a==fp||ec.contains a))&&([4032,fp,fm].all (fun r=>(fp::[4032,fm]).contains r))))&&((dq.all (fun a=>a==fm||fk.contains a))&&(X (Y rp) 29444015835 gm dv dq)))&&((X (Y tf) gz gz dw ds)&&(ey.all (fun a=>dx.contains a)))))&&(((((X (Y tf) gz gz dz dx)&&(X (Y 0x58389b72128911540f50281a5c18d975f2c715344d480798) ob tz dv dn))&&((X (Y 0x4df64d49e60c52068e5638576d13dd0c524b5a2710) rr km dv dv)&&([63,ft,fv,fp,fm].all (fun r=>(63::[ft,fv,fp,fm]).contains r))))&&(([ft,fv,fp,fm].all (fun r=>(fp::[ft,fv,fm]).contains r))&&(X (Y 0x6c35616825207411595df2c78d344d60401c4a218a796310) 41876093415 vo eg eg)))&&((X (Y jk) zj rr dy dn)&&(X (Y 0x6948026127806537c17578c57168846d5843) 41439881600 vk dy dy))))&&(((((X (Y 0x14345b5e18c92d574f39a5205083594df4c72e35cb41c5a258a31849e486) rv kr ei ec)&&(X (Y jk) rg gh a3 a3))&&((X (Y uq) jz rg a3 a3)&&(X (Y 0x39f0a26a322151e30700a50860b18948641911c09a11d01b5983c10c45020054835404535564973d03d130f) gu jz a3 a3)))&&((X (Y 0x5df8d344d1597412c749e01852009a5610db5a211c) zp gu a3 a3)&&(X (Y 0x5543ce2480c26da860) la zp a3 a3)))&&(([63,ft,fv,fp].all (fun r=>(63::[ft,fv,fp]).contains r))&&([ft,fv,fp].all (fun r=>(fp::[ft,fv]).contains r))))))&&((((((((X (Y jk) 937390135 iw dy dn)&&(X (Y 0x8369b82120951538f00161979f18749330d) 13897077 15208122 dy dn))&&((X (Y 0x1d921a2dd25b19829c) 14114165 zj dy dy)&&(X (Y 0x8d715d79201881520909b52168338f89328711959f70140d) xx zw a3 a3)))&&((X (Y 0x49e5a25e34df561520) 5506389 xx a3 a3)&&(X (Y 0x8147d77928d585689380e89178c7cf8d084d09a05d01815b0dc1191050438638a17e21cb1c91ca) sv pb ew ef)))&&((dy.all (fun a=>a==63||eh.contains a))&&([63,4032,ft,fv,fp,fm].all (fun r=>(63::[4032,ft,fv,fp,fm]).contains r))))&&((((([4032,ft,fv,fp,fm].all (fun r=>(fp::[4032,ft,fv,fm]).contains r))&&(dy.all (fun a=>a==fm||ff.contains a)))&&((dy.all (fun a=>a==4032||en.contains a))&&(dy.all (fun a=>a==fv||fc.contains a))))&&((dy.all (fun a=>a==ft||eg.contains a))&&(g6 ia 13 14 dy)))&&((X (Y sd) wp ie a3 a3)&&(X (Y 0x20980351538f0a169b8848c57c120608051238c81e698802) jz gh dq dq))))&&(((((g6 kl 11 14 dp)&&(X (Y 0x89e28671810040c592) lf jz du dv))&&((X (Y 0x5df8d344d1597412c749e0185608543ce0da6c22485a211c) la gu du du)&&(X (Y 0x61079148d18e00f6627e34df49e1e00617564d72d415570a64b7476067081096c40456c269c) 453095451 xu du dw)))&&((X (Y 0x1c66580404d23e135e4633a031f422) 45760 uk dr dr)&&(X (Y 0x2dd44521a38255385f2596c73c10cd19830029c404) 10918464 s7 es eb)))&&((X (Y 0x7576a371d60b6456d171472059a4884c254e65365f1190070cd6d255e4183060c03cc59572189b58910370f41629c) km jj ee es)&&(X (Y 0x68321b52108981538f20221a7412d95df1478d344d2c52dd60419c4a200a796310180198) 443131520 tw ef ec))))&&(((((X (Y rn) zk uv dr dr)&&(ef.all (fun a=>dr.contains a)))&&((X (Y 0x7571538d54567522d46457c33446401c271d35989b41c45829a8917cd84f8508cc24e2a31df8212622de22024b206) km zf el ef)&&(X (Y 0x1432db7614498d55cf0421da6603487d44ce00119961f30779348d45d2e35cb45700449c32278a19661079849e486312) sj nz eb et)))&&((X (Y 0x11989859b29a41d12205f05e4e11e03630d30d22543d714d14c2ce10a0070460c904814b081) zi zk du dr)&&(X (Y jk) 889409589 zi du du)))&&((X (Y 0x8576e355d3cb0c52517d46604da3480421ce79361f49930700118d89271e59840610028c6d56e1896722) sj nz du dp)&&([63,ft,fp].all (fun r=>(fp::[63,ft]).contains r))))))=AB:=by decide +kernel
abbrev q2q:=F c9
abbrev oJ:=G c9
abbrev oK:=E c9
abbrev oL:=H c9
abbrev pY:=F q2q
abbrev mK:=E q2q
abbrev sF:=G q2q
abbrev sG:=H q2q
abbrev sM:=F oJ
abbrev sN:=H oJ
abbrev tF:=G oJ
abbrev tG:=E oJ
abbrev tH:=G oK
abbrev tJ:=E oK
abbrev tK:=H oK
abbrev tL:=G oL
abbrev tM:=F oL
abbrev tN:=E oL
abbrev tO:=H oL
abbrev tU:=F oK
lemma j4:(((((((([63,ft].all (fun r=>(63::[ft]).contains r))&&(X (Y 0x80228640c59271888011e7c18c5843) pa tv a3 a3))&&(([fv].all (fun r=>(fv::[]).contains r))&&(ed.all (fun a=>dn.contains a))))&&((ez.all (fun a=>dq.contains a))&&(X (Y rp) jn sv ek ew)))&&((X (Y 0x65c3591d87db4da05d7e23df25e5600e34d639321209705044d2cc0cf08e1511ca2c700b144) 245499 xi el ek)&&(eo.all (fun a=>dp.contains a))))&&((((([fq,fs,fr,fw,fo].all (fun r=>(fw::[fq,fs,fr,fo]).contains r))&&([fq,fs,fr,fo].all (fun r=>(fs::[fq,fr,fo]).contains r)))&&(([fq,fr,fo].all (fun r=>(fq::[fr,fo]).contains r))&&([fr,fo].all (fun r=>(fo::[fr]).contains r))))&&(([fr].all (fun r=>(fr::[]).contains r))&&(X (Y jk) uf jc dt dt)))&&((X (Y 0x41c35931845b3da39d2a21df19e2e12602234163533123954543d710a0470061490c808b) 40812308864 kq dw ds)&&(X (Y 0x8c379b8898157cf74261a7a070861464e5c149979f58761360d44531d7a340b49761160401c7a260a316490480198) py iw dz dn))))&&(((((X (Y 0x4453004d51c965b7e134304f382404) sn tu dq dq)&&(X (Y 0x38141f4533c73191201540c801a5a354b49d2a119b79c) 5858710 pp a3 a3))&&((X (Y 0x3107a249618a00461c) lf jz a3 a3)&&([63,4032,ft,fv,fm,fq,fs,gn,fw,fo].all (fun r=>(fs::[63,4032,ft,fv,fm,fq,gn,fw,fo]).contains r))))&&(([63,4032,ft,fv,fm,fq,gn,fw,fo].all (fun r=>(fo::[63,4032,ft,fv,fm,fq,gn,fw]).contains r))&&([63,4032,ft,fv,fm,fq,gn,fw].all (fun r=>(gn::[63,4032,ft,fv,fm,fq,fw]).contains r))))&&(([63,4032,ft,fv,fm,fq,fw].all (fun r=>(fm::[63,4032,ft,fv,fq,fw]).contains r))&&([63,4032,ft,fv,fq,fw].all (fun r=>(fw::[63,4032,ft,fv,fq]).contains r)))))&&((((([63,4032,ft,fv,fq].all (fun r=>(fq::[63,4032,ft,fv]).contains r))&&([63,4032,ft,fv].all (fun r=>(fv::[63,4032,ft]).contains r)))&&(([63,4032,ft].all (fun r=>(ft::[63,4032]).contains r))&&([63,4032].all (fun r=>(4032::[63]).contains r))))&&((X (Y 0x7c389b7898158cf1c229a7a01881942ce11900701314d41d30b31760a616486) 385970199 s6 a3 a3)&&(X (Y 0x46374b5dd31f60749900178d1933a168951b08380f21548649850851a42270a59c) 630607909 oj a3 a3)))&&((X (Y 0x56350b5dd4c549159785f80755984178d8933e138949b78330f41539e20651880020c2922a068859a40250e71472240a584) 46182349504 gr a3 a3)&&(X (Y 0x85c6d955825b3da0dd85f59e2a14201234163d351221539409729024d3cc1cf24e05120724600b0c1080083) 32715573120 xr a3 a3))))=AB:=by decide +kernel
abbrev tP:=F j4
abbrev tQ:=G j4
abbrev tS:=H j4
abbrev tT:=E j4
lemma j5:((((((((d5 L0 8388609 1310756 255 0 0 4 Wt)&&(d5 lr 536887298 zy uz 32 34 7 Wu))&&((d5 nq 10737451010 8200 255 0 0 4 Vo)&&(d5 pw 8598325312 35435840000 ln 0 0 5 Vp)))&&((d5 kz 34946 139816 ln 32 33 6 Vq)&&(d5 kh 805404674 167911480 gq ix 0x21863 8 Vr)))&&((d5 jd 10737453184 34359878144 ln 0 0 6 Vs)&&(d5 29120 20672 8448 255 0 0 4 Vu)))&&(((((d5 jh yr 51673956352 ln 2080 2210 7 Vv)&&(d5 s7 zr 34340896 ln 0 0 6 Vx))&&((d5 ja ym 4294975500 ln 0 0 5 Jp)&&(d5 jm 2709520387 xm im ix 0x22863 8 Vy)))&&((d5 rm 8409091 1974308 gq 32 34 7 Wf)&&(d5 yu 2164261056 5469372672 ln 0 0 5 Jk)))&&((d5 lp zr 170655784 gq 32 33 7 Jl)&&(d5 ob 9403727872 51680247864 ky 2080 2145 9 Jm))))&&(((((d5 tm 9403629568 56043241472 pd 32 32 7 Jn)&&(d5 mm ye wj ju mj 0x248e4864863 11 Jo))&&((d5 re ym 4529856524 gq 32 32 6 Jq)&&(d5 gx 11274289154 34527510568 ln 32 34 7 Js)))&&((d5 57358 49154 8204 511 0 0 4 Jt)&&(d5 rv 562073601 136708136 im ib 0x8e38e1 8 Ju)))&&((d5 uj yo 1073750024 uz 2080 2210 7 Jw)&&(d5 jb 10737471491 5368717324 gq gw ze 9 Jx))))&&(((((d5 ly 10737469568 38654845696 im ix 0x21861 7 Kd)&&(d5 vs 85122 139572 im 32 32 8 Ke))&&((d5 mv yo 35433619496 im 32 32 8 Kg)&&(d5 lq zt zx im 32 32 8 Ki)))&&((d5 pt 10737420418 34359738920 ln 0 0 5 Kl)&&(d5 ni 10737517698 17179877912 gq ib 0x8618e3 8 Km)))&&((d5 oq yl 17179877888 uz 0 0 5 Ko)&&(d5 nh yl 17186693632 im 32 32 6 Kp))))=AB:=by decide +kernel
abbrev sR:=G j5
abbrev sV:=F j5
abbrev sW:=E j5
abbrev sY:=H j5
lemma j6:((((((((d5 jv 10737519744 51539747328 gq ib 0x8638e1 8 Ks)&&(d5 tn 11542826112 51707519488 fx it 0x8a08a48e3 9 Kv))&&((d5 je yi 17347649560 im ib 0x8e18a3 8 Kw)&&(d5 oc yr 51673956408 gq 32 32 7 Ld)))&&((d5 lq zt zx im 32 35 8 Ln)&&(d5 kr 9143619585 35567829032 im ix 0x238e1 8 Lp)))&&((d5 ti 2164281347 5469380612 im 2080 2211 8 Lz)&&(d5 mx 9152008193 35570188328 js gw 0x258618a5 10 Ma)))&&(((((d5 vy 9420406785 52754120760 gv ix 0x228a0 9 Md)&&(d5 jn yw xn pd 32 32 6 Mk))&&((d5 jw 10737534080 21474845440 gq 32 33 7 Nr)&&(d5 ku s4 xz gv gw 0x208618a2 8 Ii)))&&((d5 ku s4 xz gv it 0x8618a28a2 8 Ij)&&(d5 s6 813698178 38273072 gq 32 32 6 Ml)))&&((d5 xf 8390720 39729758464 uz 0 0 3 Mm)&&(d5 xq s4 18260697624 fu it 0x8a28238a2 9 Mn))))&&(((((d5 se 10745908354 51546563128 fy it 0x9a39a18e5 11 Mo)&&(d5 tw 553668609 39795687460 gq 0 0 7 Mp))&&((d5 vo 813780096 106569984 gb mj 0x238e58a28a5 10 Mq)&&(d5 jn yw xn pd 2080 2082 7 Mt)))&&((d5 nj 2147570883 22548586772 fx gw 0x238628a2 9 Mu)&&(d5 lz 10737420483 35433480744 gq 32 33 7 Mv)))&&((d5 tr 2155875523 52618330160 gb ix 0x22822 8 Mw)&&(d5 kv 2432782339 22649249812 gb gw 0x238a28a2 9 My))))&&(((((d5 kl yd wi fu gw 0x238629a3 11 Hw)&&(d5 kl yd wi fu s5 0x8628619239229a3 11 Hx))&&((d5 xp s3 22556713756 ga 32 32 12 Mz)&&(d5 nr 813793282 174727224 gv gw ze 9 Na)))&&((d5 mm ye wj ju kg 0x8629a39239a6 11 Nb)&&(d5 mw yh xo js 32 32 9 Ig)))&&((d5 mw yh xo js 32 32 9 Ih)&&(d5 uv 562043072 34480128 gq 32 33 7 Pz))))=AB:=by decide +kernel
abbrev tA:=G j6
abbrev tB:=F j6
abbrev tC:=E j6
abbrev tD:=H j6
lemma j8:(((((((d5 oa yk wl gb gw 0x218a0924 9 Nm)&&((d5 tz yi 17354465304 ky 2080 2144 8 No)&&(d5 oi 11299457216 35604136448 gb ix 0x218e3 9 Np)))&&((d5 wt 11282677762 34530132008 gq 2080 2080 6 Ns)&&(d5 wm 10737469570 38654845740 fx it 0x8618a28a0 8 Nt)))&&((d5 oa yk wl gb ix 0x21822 8 Nu)&&(d5 ss 8875249665 18387828760 gq ix 0x228a0 7 Nw)))&&(((((d5 zg 805407874 167911992 gb gw 0x248e3822 9 Oi)&&(d5 xg 2709522627 xm ky ib 0x861924 9 Ot))&&((d5 vw 11551116418 51714196024 fy 32 32 10 Po)&&(d5 zh 830472193 140771384 gq 32 33 7 Pr)))&&((d5 rg 8473730 5906740 fx it 0x8a4961861 10 Ps)&&(d5 kk 553668611 zy im 0 0 7 Py)))&&((d5 wf 2147556547 52613488688 fx ix 0x208a1 8 Qa)&&(d5 tq 2155945155 52618469424 fu kg 0x8628a28a1923 10 Qb))))&&(((((d5 nz yj wk fx ix 0x238a2 8 Qg)&&(d5 15208122 8391810 6816312 gq 0 0 6 Qh))&&((d5 oj 11274291330 34527511080 im 2080 2080 6 Fd)&&(d5 vv 9420525569 57117376572 tj 32 32 11 Fm)))&&((d5 wc 2147572931 56908456244 fu 32 32 11 Fo)&&(d5 xd 2709540867 39831085092 ju 32 32 11 Fq)))&&((d5 uf 8477891 6168884 fu 32 32 11 Fs)&&(d5 rr 830574593 140902456 gb 2080 2211 8 Fx))))&&(((((d5 pb 562038979 34340896 pd 2080 2210 7 Gd)&&(d5 km 9412120577 52747698232 gb gw 0x22862864 9 Gf))&&((d5 zf 813796480 174727680 gb ib 0x8618e3 9 Gl)&&(d5 nz yj wk fx 32 32 9 Gn)))&&((d5 mu yg xl fy 32 33 10 Hy)&&(d5 mu yg xl fy 32 32 10 Hz)))&&((d5 xi 2701138115 35467173920 ky gw 0x24861921 9 Gu)&&(d5 py 2155894979 39730422052 fy 32 32 10 Ha))))=AB:=by decide +kernel
abbrev tE:=F j8
abbrev tI:=E j8
abbrev tR:=H j8
abbrev uC:=G j8
lemma a9:(((((((j3 gy ow og fx)&&((j3 iu um tx fx)&&(j3 jf vr vt gq)))&&((j3 ic nn mz gv)&&(j3 ii rj po gb)))&&((j3 il rh pm ga)&&(j3 gr rl rc gb)))&&(((((j3 gg oy oh gb)&&(j3 gj ox ov fx))&&((j3 gu rz ra fx)&&(j3 gh nt nv fx)))&&((j3 gz tg sg fy)&&(j3 iq s2 sr fx)))&&((j3 ir sy sh iv)&&(j3 jp s3 xw fy))))&&((((j3 ij rk rb fy)&&((j3 gm li lg fx)&&(j3 gi kf ke fu)))&&((j3 gl kx kt fu)&&(j3 ie ri pn fu)))&&((j3 ip sx si gv)&&(j3 jg yf we js))))&&(((((j3 c7 jr lw fz)&&(j3 ig me mt gf))&&((j3 jj uw uy gb)&&(j3 ia mg lx gc)))&&((j3 iw uu ux fy)&&(j3 ik ry ph fy)))&&((j3 jc vg vh fu)&&(j3 gp lm kn ga))))=AB:=by decide +kernel
abbrev q28:=E a9
abbrev q29:=F a9
abbrev q2a:=H a9
abbrev q2i:=G a9
abbrev q2s:=N (F q29)
abbrev oN:=F q28
abbrev oO:=O (E q28)
abbrev oP:=N (H q2a)
abbrev oY:=E q2i
abbrev pA:=G q29
abbrev pV:=H q2i
abbrev pZ:=F q2a
abbrev qA:=G q2a
abbrev qH:=E q2a
abbrev qM:=O (F q29)
abbrev qO:=E q29
abbrev qS:=N (E q28)
abbrev mL:=O (H q2a)
abbrev qU:=N oN
abbrev rI:=O (H q29)
abbrev rJ:=O oN
abbrev rK:=O (H q28)
abbrev rL:=F q2i
abbrev sO:=G q2i
abbrev sX:=O oY
abbrev tX:=G q28
abbrev uA:=O pA
abbrev uB:=N pA
abbrev uE:=N pZ
abbrev uI:=N oY
abbrev uJ:=N pV
abbrev uK:=O pV
abbrev uN:=O qA
abbrev uO:=N qA
abbrev uQ:=N qH
abbrev uR:=N (H q29)
abbrev uS:=N (H q28)
abbrev uZ:=O qO
abbrev vA:=N qO
abbrev vG:=O pZ
abbrev vH:=O qH
lemma f0:((((((((((a8 gy gw 0x228a08e3 9 Vt)&&(a8 iu 32 33 9 Vw))&&(a8 iu 32 32 9 Vz))&&(a8 jf 2080 2145 8 Wa))&&((((a8 jf 32 32 8 Wb)&&(a8 jf 32 32 8 Wc))&&(a8 jf ix 0x218e1 8 Wd))&&(a8 iu 32 32 9 We)))&&((((a8 iu ib 0x8a18e2 9 Wg)&&(a8 ic gw 0x228e38e2 10 Jr))&&(a8 ii gw 0x238e1962 10 Jv))&&(a8 il 32 34 12 Jy)))&&((((a8 il 32 32 12 Jz)&&(a8 il 32 33 12 Ka))&&(a8 il 32 33 12 Kb))&&(a8 il 32 33 12 Kc)))&&(((((((a8 gr 32 32 9 Kf)&&(a8 gr 32 32 9 Kh))&&(a8 gr 32 32 9 Kj))&&(a8 gr 32 32 9 Ic))&&((((a8 gr ib 0x9228a3 9 Id)&&(a8 gr 32 32 9 Kk))&&(a8 gg 32 32 9 Kn))&&(a8 gg ib 0x864922 9 Kq)))&&((((a8 gg ib 0x8228a4 9 Kr)&&(a8 gg ib 0x8228a2 9 Kt))&&(a8 gg ib 0x9238a1 9 Hm))&&(a8 gg kg 0x8e38e38e2861 9 Hn)))&&((((a8 gj 32 32 9 Ku)&&(a8 gj 32 32 9 Kx))&&(a8 gj 32 32 9 Ky))&&(a8 gj ix 0x22864 9 Kz))))&&(((((((a8 gy 32 32 9 La)&&(a8 gy 32 33 9 Lb))&&(a8 gy 32 32 9 Lc))&&(a8 gy 32 32 9 Ie))&&((((a8 gy it 0x8a48648e3 9 If)&&(a8 ic 2080 2082 8 Le))&&(a8 ic 2080 2144 8 Lf))&&(a8 ic ix 0x218e2 8 Lg)))&&((((a8 ic 0 0 8 Lh)&&(a8 ic 32 33 8 Li))&&(a8 ic 32 33 8 Lj))&&(a8 ic ib 0x8a18a2 8 Lk)))&&((((a8 gu it 0x8249248a2 9 Ll)&&(a8 gh 32 33 9 Lm))&&(a8 gh 32 32 9 Lo))&&(a8 gh 32 32 9 Lq))))&&(((((((a8 gh ix 0x238e2 9 Lr)&&(a8 gz gw 0x238e3861 9 Ls))&&(a8 iq 32 32 9 Lt))&&(a8 iq 32 32 9 Lu))&&((((a8 iq 32 32 9 Lv)&&(a8 iq 32 33 9 Lw))&&(a8 iq gw 0x249248e3 9 Lx))&&(a8 il vd vc 12 Ly)))&&((((a8 ir 32 33 12 Mb)&&(a8 ir 32 33 12 Mc))&&(a8 gh 32 32 8 Me))&&(a8 gh 2080 2145 8 Mf)))&&((((a8 gh ib 0x8e18e1 8 Mg)&&(a8 gh 0 0 8 Mh))&&(a8 gh 32 32 8 Mi))&&(a8 gh ib 0x8a2862 8 Mj))))=AB:=by decide +kernel
abbrev pD:=G f0
abbrev pG:=F f0
abbrev pH:=E f0
abbrev mI:=H f0
lemma f1:((((((((((a8 ir 32 32 12 Ho)&&(a8 ir it 0x8e48e3962 12 Ik))&&(a8 ir gk 0x8a38e78e38e58a2966 12 Il))&&(a8 jp 32 33 11 Mr))&&((((a8 jp 32 33 11 Ms)&&(a8 jp gk 0x8a28e49269a48628a6 11 Mx))&&(a8 gu ib 0x8a2922 10 Nc))&&(a8 gy ib 0x8e2862 10 Nd)))&&((((a8 gg it 0x8638e4921 10 Nf)&&(a8 ij 2080 2145 10 Ng))&&(a8 ij 32 32 10 Nh))&&(a8 ij 2080 2080 10 Ni)))&&((((a8 ij 2080 2081 10 Nj)&&(a8 gm gw 0x208a2862 8 Nk))&&(a8 ij td 0x258a28648a4924 10 Hs))&&(a8 ij 32 32 10 Ht)))&&(((((((a8 gi 2080 2145 10 Nl)&&(a8 gi 2080 2080 10 Nn))&&(a8 gi ib 0x962863 10 Hp))&&(a8 gi 32 32 10 Hq))&&((((a8 gi 32 32 10 Nq)&&(a8 ii 2080 2145 8 Nv))&&(a8 ii 32 32 8 Nx))&&(a8 ii 2080 2145 8 Ib)))&&((((a8 ii 32 32 8 Io)&&(a8 ii ib 0x8a28a2 8 Ip))&&(a8 gi s5 0x8e18618a4964924 10 Ny))&&(a8 gj 32 32 9 Nz)))&&((((a8 gj 32 33 9 Oa)&&(a8 gj ix 0x218e2 9 Ob))&&(a8 gi 32 32 10 Oc))&&(a8 gi 32 33 10 Od))))&&(((((((a8 gi 32 32 10 Oe)&&(a8 gi 32 32 10 Of))&&(a8 gi 32 33 10 Og))&&(a8 gi mj 0x24922921922 10 Oh))&&((((a8 gl 2080 2080 10 Oj)&&(a8 gm gw 0x238618a4 9 Ok))&&(a8 gm gw 0x218a28a1 9 Ol))&&(a8 gm 32 32 9 Om)))&&((((a8 gm 32 33 9 On)&&(a8 gm ib 0x8648a3 9 Oo))&&(a8 gl 2080 2080 10 Op))&&(a8 gl 2080 2145 10 Oq)))&&((((a8 gl 32 33 10 Os)&&(a8 gl 32 32 10 Ou))&&(a8 gl td 0x248e29628648a3 10 Ov))&&(a8 gl 32 32 10 Ow))))&&(((((((a8 gl 32 32 10 Ox)&&(a8 gl 32 32 10 Oy))&&(a8 gl 32 32 10 Oz))&&(a8 gl gk 0x9a48e49218a49248a4 10 Pa))&&((((a8 ie 2080 2080 10 Pb)&&(a8 ie 2080 2080 10 Pc))&&(a8 ie 2080 2081 10 Pd))&&(a8 ie 2080 2144 10 Pe)))&&((((a8 ie it 0x8e2862924 10 Hu)&&(a8 ie 32 32 10 Hv))&&(a8 gh 32 33 9 Pf))&&(a8 gh 32 32 9 Pg)))&&((((a8 gh 32 33 9 Ph)&&(a8 gh ib 0x9248a2 9 Pi))&&(a8 ip 32 33 9 Pj))&&(a8 ip ib 0x8a2922 9 Pk))))=AB:=by decide +kernel
abbrev pJ:=G f1
abbrev pL:=F f1
abbrev pM:=E f1
abbrev pO:=H f1
lemma f2:((((((((((a8 ip ix 0x228a2 9 Pl)&&(a8 ip 32 33 9 Pm))&&(a8 ip ix 0x22922 9 Pn))&&(a8 jg 32 32 9 Hr))&&((((a8 jg 32 32 9 Im)&&(a8 jg ib 0x924862 9 In))&&(a8 gz ib 0x8228e5 10 Pp))&&(a8 c7 gk 0x8e39249a79668e38e3 14 Pq)))&&((((a8 ig 32 35 13 Pt)&&(a8 ig 32 34 13 Pu))&&(a8 ig 32 35 13 Pv))&&(a8 ig 32 35 13 Pw)))&&((((a8 ig 32 34 13 Px)&&(a8 gu 32 32 9 Qc))&&(a8 gu 32 32 9 Qd))&&(a8 gu 32 32 9 Qe)))&&(((((((a8 gu ix 0x21921 9 Qf)&&(a8 ig gk 0x8e39689659238a28a5 13 Fe))&&(a8 jj 32 32 8 Ia))&&(a8 jj 32 33 8 Iq))&&((((a8 jj 32 33 8 Ir)&&(a8 jj 2080 2211 8 Is))&&(a8 gm 32 32 9 Ff))&&(a8 gm 32 33 9 Fg)))&&((((a8 gm 32 32 9 Fh)&&(a8 gm ib 0x9248a2 9 Fi))&&(a8 gz 32 32 10 Fj))&&(a8 gz 32 32 10 Fk)))&&((((a8 gz it 0x861961922 10 Fl)&&(a8 c7 gk 0x8a4966966924963967 14 Fn))&&(a8 ia 32 33 13 Fp))&&(a8 ia 32 33 13 Fr))))&&(((((((a8 ia 32 33 13 Ft)&&(a8 ia 32 34 13 Fu))&&(a8 ia 32 34 13 Fv))&&(a8 ia 32 34 13 Fw))&&((((a8 iw 32 33 10 Fy)&&(a8 iw 2080 2145 10 Fz))&&(a8 iw 32 34 10 Ga))&&(a8 iw 2080 2081 10 Gb)))&&((((a8 iw kg 0x865961864923 10 Gc)&&(a8 ia gk 0xa699249a8a268a4924 13 Ge))&&(a8 ik 32 32 10 Gg))&&(a8 c7 gw 0x23963925 14 Gh)))&&((((a8 c7 kg 0xa249258e4925 14 Gi)&&(a8 jj ib 0x862921 9 Gj))&&(a8 ik 32 32 10 Gk))&&(a8 ik 32 32 10 Gm))))&&(((((((a8 ik 32 32 10 Go)&&(a8 ik 32 33 10 Gp))&&(a8 ik gw 0x218a58a4 10 Gq))&&(a8 c7 gk 0xa239a49649269668e3 14 Gr))&&((((a8 jc 32 33 10 Gs)&&(a8 jc 32 32 10 Gt))&&(a8 jc 32 32 10 Gv))&&(a8 jc 32 32 10 Gw)))&&((((a8 jc 32 34 10 Gx)&&(a8 jc mj 0x25965924921 10 Gy))&&(a8 gp 32 32 11 Gz))&&(a8 gp 2080 2080 11 Hb)))&&((((a8 gp 2080 2146 11 Hc)&&(a8 gp 2080 2210 11 Hd))&&(a8 gp 32 33 11 He))&&(a8 gp 32 33 11 Hf))))=AB:=by decide +kernel
abbrev pP:=G f2
abbrev pQ:=F f2
abbrev pR:=E f2
abbrev pS:=H f2
lemma E2:((((a8 gp 32 32 11 Hg)&&((a8 gp 32 34 11 Hh)&&(a8 gp 32 34 11 Hi)))&&(a8 gp 32 33 11 Hj))&&((a8 gp gk 0x8a28a29249658a5965 11 Hk)&&(a8 c7 ji tk 14 Hl)))=AB:=by decide +kernel
set_option maxHeartbeats 0 in
lemma p9:(((((((a5 L0 8388609 1310756 255 0 0 4 [] Wt du)&&(a5 lr 536887298 zy uz 32 34 7 [] Wu eh))&&(a5 nq 10737451010 8200 255 0 0 4 [] Vo dn))&&(a5 pw 8598325312 35435840000 ln 0 0 5 [] Vp a3))&&((((a5 kz 34946 139816 ln 32 33 6 [] Vq dn)&&(a5 kh 805404674 167911480 gq ix 0x21863 8 [] Vr dp))&&(a5 jd 10737453184 34359878144 ln 0 0 6 [] Vs dn))&&(a5 gy ow og fx gw 0x228a08e3 9 [] Vt dp)))&&((((a5 29120 20672 8448 255 0 0 4 [] Vu dy)&&(a5 jh yr 51673956352 ln 2080 2210 7 [] Vv ea))&&(a5 iu um tx fx 32 33 9 [ft] Vw ev))&&(a5 s7 zr 34340896 ln 0 0 6 [] Vx eb)))&&((((a5 ja ym 4294975500 ln 0 0 5 [] Jp a3)&&(a5 jm 2709520387 xm im ix 0x22863 8 [] Vy eb))&&(a5 iu um tx fx 32 32 9 [4032,ft] Vz ep))&&(a5 jf vr vt gq 2080 2145 8 [] Wa ev)))=AB:=by decide +kernel
set_option maxHeartbeats 0 in
lemma w9:(((((a5 jf vr vt gq 32 32 8 [4032] Wb ea)&&(a5 jf vr vt gq 32 32 8 [4032,fp] Wc ed))&&((a5 jf vr vt gq ix 0x218e1 8 [63,4032,fp] Wd dn)&&((a5 iu um tx fx 32 32 9 [4032,ft,fm] We ea)&&(a5 rm 8409091 1974308 gq 32 34 7 [] Wf du))))&&((a5 iu um tx fx ib 0x8a18e2 9 [4032,ft,fp,fm] Wg dn)&&((a5 yu 2164261056 5469372672 ln 0 0 5 [] Jk en)&&(a5 lp zr 170655784 gq 32 33 7 [] Jl ea))))&&((a5 tm 9403629568 56043241472 pd 32 32 7 [] Jn dn)&&((a5 mm ye wj ju mj 0x248e4864863 11 [] Jo ej)&&(a5 re ym 4529856524 gq 32 32 6 [] Jq a3))))=AB:=by decide +kernel
set_option maxHeartbeats 0 in
lemma q0:(((((((a5 gx 11274289154 34527510568 ln 32 34 7 [] Js ec)&&(a5 57358 49154 8204 511 0 0 4 [] Jt dp))&&(a5 rv 562073601 136708136 im ib 0x8e38e1 8 [] Ju ec))&&(a5 ii rj po gb gw 0x238e1962 10 [] Jv et))&&((((a5 uj yo 1073750024 uz 2080 2210 7 [] Jw ee)&&(a5 il rh pm ga 32 34 12 [] Jy el))&&(a5 il rh pm ga 32 32 12 [fq] Jz ej))&&(a5 il rh pm ga 32 33 12 [fq,fw] Ka ez)))&&((((a5 il rh pm ga 32 33 12 [fq,fw,fo] Kb eo)&&(a5 il rh pm ga 32 33 12 [fq,fs,fw,fo] Kc ed))&&(a5 ly 10737469568 38654845696 im ix 0x21861 7 [] Kd a3))&&(a5 vs 85122 139572 im 32 32 8 [] Ke eg)))&&((((a5 gr rl rc gb 32 32 9 [] Kf ep)&&(a5 mv yo 35433619496 im 32 32 8 [] Kg ee))&&(a5 gr rl rc gb 32 32 9 [fm] Kh ei))&&(a5 lq zt zx im 32 32 8 [] Ki ea)))=AB:=by decide +kernel
set_option maxHeartbeats 0 in
lemma q1:(((((((a5 gr rl rc gb 32 32 9 [ft,fm] Kj ed)&&(a5 gr rl rc gb 32 32 9 [63,ft,fm] Ic ea))&&(a5 gr rl rc gb ib 0x9228a3 9 [63,ft,fp,fm] Id dn))&&(a5 gr rl rc gb 32 32 9 [] Kk dq))&&((((a5 pt 10737420418 34359738920 ln 0 0 5 [] Kl dp)&&(a5 gg oy oh gb 32 32 9 [] Kn dr))&&(a5 oq yl 17179877888 uz 0 0 5 [] Ko a3))&&(a5 nh yl 17186693632 im 32 32 6 [] Kp a3)))&&((((a5 gg oy oh gb ib 0x8228a4 9 [] Kr dq)&&(a5 jv 10737519744 51539747328 gq ib 0x8638e1 8 [] Ks dn))&&(a5 gg oy oh gb ib 0x8228a2 9 [] Kt dn))&&(a5 gj ox ov fx 32 32 9 [] Ku ei)))&&((((a5 tn 11542826112 51707519488 fx it 0x8a08a48e3 9 [] Kv dn)&&(a5 je yi 17347649560 im ib 0x8e18a3 8 [] Kw ea))&&(a5 gj ox ov fx 32 32 9 [ft,fm] Kx ed))&&(a5 gj ox ov fx 32 32 9 [63,ft,fm] Ky ea)))=AB:=by decide +kernel
set_option maxHeartbeats 0 in
lemma t9:(((((a5 gj ox ov fx ix 0x22864 9 [63,ft,fp,fm] Kz dn)&&((a5 gy ow og fx 32 32 9 [] La ei)&&(a5 gy ow og fx 32 33 9 [ft] Lb ea)))&&((a5 gy ow og fx 32 32 9 [ft,fp] Lc ep)&&((a5 oc yr 51673956408 gq 32 32 7 [] Ld dn)&&(a5 gy ow og fx 32 32 9 [ft,fp,fm] Ie ed))))&&((a5 gy ow og fx it 0x8a48648e3 9 [63,ft,fp,fm] If dn)&&((a5 ic nn mz gv 2080 2082 8 [] Le dz)&&(a5 ic nn mz gv 2080 2144 8 [fm] Lf ds))))&&((((a5 ic nn mz gv ix 0x218e2 8 [fp,fm] Lg dt)&&(a5 ic nn mz gv 0 0 8 [63,fp,fm] Lh dq))&&(a5 ic nn mz gv 32 33 8 [63,fp,fm,fo] Li dp))&&(a5 ic nn mz gv 32 33 8 [63,fp,fm,fs,fo] Lj dw)))=AB:=by decide +kernel
set_option maxHeartbeats 0 in
lemma v5:(((((a5 ic nn mz gv ib 0x8a18a2 8 [63,ft,fp,fm,fs,fo] Lk a3)&&((a5 gu rz ra fx it 0x8249248a2 9 [] Ll dp)&&(a5 gh nt nv fx 32 33 9 [ft] Lm ex)))&&((a5 lq zt zx im 32 35 8 [] Ln eb)&&((a5 gh nt nv fx 32 32 9 [ft,fv] Lo ef)&&(a5 kr 9143619585 35567829032 im ix 0x238e1 8 [] Lp ec))))&&((a5 gh nt nv fx 32 32 9 [4032,ft,fv] Lq eo)&&((a5 gz tg sg fy gw 0x238e3861 9 [] Ls a3)&&(a5 iq s2 sr fx 32 32 9 [] Lt ei))))&&((a5 iq s2 sr fx 32 32 9 [ft] Lu fg)&&((a5 iq s2 sr fx 32 32 9 [ft,fv] Lv ep)&&(a5 iq s2 sr fx 32 33 9 [ft,fv,fm] Lw ed))))=AB:=by decide +kernel
set_option maxHeartbeats 0 in
lemma u0:(((((a5 ti 2164281347 5469380612 im 2080 2211 8 [] Lz em)&&((a5 mx 9152008193 35570188328 js gw 0x258618a5 10 [] Ma em)&&(a5 ir sy sh iv 32 33 12 [] Mb fe)))&&((a5 ir sy sh iv 32 33 12 [fq] Mc ey)&&((a5 gh nt nv fx 32 32 8 [] Me dq)&&(a5 gh nt nv fx 2080 2145 8 [fo] Mf dn))))&&((a5 gh nt nv fx ib 0x8e18e1 8 [fr,fo] Mg dv)&&((a5 gh nt nv fx 0 0 8 [fr,fw,fo] Mh dr)&&(a5 gh nt nv fx 32 32 8 [4032,fr,fw,fo] Mi dp))))&&((((a5 gh nt nv fx ib 0x8a2862 8 [4032,fs,fr,fw,fo] Mj a3)&&(a5 jn yw xn pd 32 32 6 [] Mk a3))&&(a5 jw 10737534080 21474845440 gq 32 33 7 [] Nr dy))&&(a5 ku s4 xz gv gw 0x208618a2 8 [] Ii dv)))=AB:=by decide +kernel
set_option maxHeartbeats 0 in
lemma v6:(((((a5 ku s4 xz gv it 0x8618a28a2 8 [fw] Ij a3)&&((a5 s6 813698178 38273072 gq 32 32 6 [] Ml a3)&&(a5 xf 8390720 39729758464 uz 0 0 3 [] Mm a3)))&&((a5 xq s4 18260697624 fu it 0x8a28238a2 9 [] Mn a3)&&((a5 ir sy sh iv 32 32 12 [fq,fw] Ho fa)&&(a5 ir sy sh iv it 0x8e48e3962 12 [fq,fw,fo] Ik ex))))&&((a5 tw 553668609 39795687460 gq 0 0 7 [] Mp ec)&&((a5 jp s3 xw fy 32 33 11 [] Mr ee)&&(a5 jp s3 xw fy 32 33 11 [fq] Ms fd))))&&((a5 jn yw xn pd 2080 2082 7 [] Mt dp)&&((a5 nj 2147570883 22548586772 fx gw 0x238628a2 9 [] Mu dp)&&(a5 lz 10737420483 35433480744 gq 32 33 7 [] Mv dp))))=AB:=by decide +kernel
set_option maxHeartbeats 0 in
lemma q2:(((((((a5 tr 2155875523 52618330160 gb ix 0x22822 8 [] Mw dr)&&(a5 kv 2432782339 22649249812 gb gw 0x238a28a2 9 [] My dp))&&(a5 kl yd wi fu gw 0x238629a3 11 [] Hw fb))&&(a5 xp s3 22556713756 ga 32 32 12 [] Mz dw))&&((((a5 nr 813793282 174727224 gv gw ze 9 [] Na eu)&&(a5 mm ye wj ju kg 0x8629a39239a6 11 [] Nb eu))&&(a5 gy ow og fx ib 0x8e2862 10 [] Nd ea))&&(a5 ij rk rb fy 2080 2145 10 [] Ng du)))&&((((a5 mw yh xo js 32 32 9 [] Ig ek)&&(a5 mw yh xo js 32 32 9 [4032] Ih dq))&&(a5 ij rk rb fy 32 32 10 [fq] Nh dq))&&(a5 ij rk rb fy 2080 2080 10 [fq,fo] Ni dp)))&&((((a5 ij rk rb fy 2080 2081 10 [fq,fs,fo] Nj dn)&&(a5 gm li lg fx gw 0x208a2862 8 [] Nk a3))&&(a5 ij rk rb fy 32 32 10 [4032,fq,fs,fr,fo] Ht a3))&&(a5 gi kf ke fu 2080 2145 10 [] Nl dw)))=AB:=by decide +kernel
set_option maxHeartbeats 0 in
lemma r4:(((((a5 oa yk wl gb gw 0x218a0924 9 [] Nm dn)&&((a5 gi kf ke fu 2080 2080 10 [ft] Nn dz)&&(a5 tz yi 17354465304 ky 2080 2144 8 [] No dn)))&&((((a5 gi kf ke fu ib 0x962863 10 [ft,fm] Hp eh)&&(a5 gi kf ke fu 32 32 10 [ft,fm,gn] Hq dt))&&(a5 gi kf ke fu 32 32 10 [63,ft,fm] Nq er))&&(a5 wt 11282677762 34530132008 gq 2080 2080 6 [] Ns a3)))&&((a5 wm 10737469570 38654845740 fx it 0x8618a28a0 8 [] Nt a3)&&((a5 oa yk wl gb ix 0x21822 8 [] Nu dq)&&(a5 ii rj po gb 2080 2145 8 [] Nv dq))))&&((((a5 ss 8875249665 18387828760 gq ix 0x228a0 7 [] Nw dn)&&(a5 ii rj po gb 32 32 8 [fo] Nx dp))&&(a5 ii rj po gb 2080 2145 8 [fs,fo] Ib dn))&&(a5 ii rj po gb 32 32 8 [fs,fr,fo] Io dr)))=AB:=by decide +kernel
set_option maxHeartbeats 0 in
lemma p3:(((((((a5 ii rj po gb ib 0x8a28a2 8 [4032,fs,fr,fo] Ip a3)&&(a5 gj ox ov fx 32 32 9 [] Nz dw))&&(a5 gj ox ov fx 32 33 9 [63,ft,fm] Oa eu))&&(a5 gi kf ke fu 32 32 10 [63,ft,fm,gn] Oc ds))&&((((a5 gi kf ke fu 32 33 10 [63,ft,fp,fm,gn] Od du)&&(a5 gi kf ke fu 32 32 10 [63,ft,fp,fm,fq,gn] Oe dn))&&(a5 gi kf ke fu 32 32 10 [63,ft,fp,fm,fq,gn,fr] Of dv))&&(a5 gi kf ke fu 32 33 10 [63,ft,fp,fm,fq,gn,fr,fw] Og dp)))&&((((a5 zg 805407874 167911992 gb gw 0x248e3822 9 [] Oi dp)&&(a5 gl kx kt fu 2080 2080 10 [] Oj dq))&&(a5 gm li lg fx gw 0x238618a4 9 [] Ok ef))&&(a5 gm li lg fx gw 0x218a28a1 9 [] Ol dz)))&&((((a5 gm li lg fx 32 32 9 [4032,fm] Om eo)&&(a5 gm li lg fx 32 33 9 [63,4032,fm] On fb))&&(a5 gl kx kt fu 2080 2080 10 [fo] Op dp))&&(a5 gl kx kt fu 2080 2145 10 [fs,fo] Oq dn)))=AB:=by decide +kernel
set_option maxHeartbeats 0 in
lemma p4:(((((((a5 gl kx kt fu 32 33 10 [fs,fr,fo] Os dx)&&(a5 gl kx kt fu 32 32 10 [fv,fs,fr,fo] Ou es))&&(a5 gl kx kt fu 32 32 10 [4032,fv,fs,fr,fo] Ow du))&&(a5 gl kx kt fu 32 32 10 [4032,fv,fq,fs,fr,fo] Ox ds))&&((((a5 gl kx kt fu 32 32 10 [4032,fv,fp,fq,fs,fr,fo] Oy dt)&&(a5 gl kx kt fu 32 32 10 [63,4032,fv,fp,fq,fs,fr,fo] Oz dz))&&(a5 ie ri pn fu 2080 2080 10 [] Pb dq))&&(a5 ie ri pn fu 2080 2080 10 [fo] Pc dn)))&&((((a5 ie ri pn fu 2080 2081 10 [fr,fo] Pd dp)&&(a5 ie ri pn fu 2080 2144 10 [fs,fr,fo] Pe dv))&&(a5 ie ri pn fu 32 32 10 [fp,fs,fr,fw,fo] Hv a3))&&(a5 gh nt nv fx 32 33 9 [ft] Pf ey)))&&((((a5 gh nt nv fx 32 32 9 [ft,fv] Pg ew)&&(a5 gh nt nv fx 32 33 9 [4032,ft,fv] Ph ej))&&(a5 ip sx si gv 32 33 9 [] Pj et))&&(a5 ip sx si gv ib 0x8a2922 9 [fm] Pk fb)))=AB:=by decide +kernel
set_option maxHeartbeats 0 in
lemma p5:(((((((a5 ip sx si gv ix 0x228a2 9 [fp,fm] Pl ex)&&(a5 ip sx si gv 32 33 9 [fv,fp,fm] Pm eo))&&(a5 vw 11551116418 51714196024 fy 32 32 10 [] Po ds))&&(a5 jg yf we js 32 32 9 [] Hr ei))&&((((a5 jg yf we js 32 32 9 [ft] Im ea)&&(a5 gz tg sg fy ib 0x8228e5 10 [] Pp ds))&&(a5 zh 830472193 140771384 gq 32 33 7 [] Pr ea))&&(a5 ig me mt gf 32 35 13 [] Pt ew)))&&((((a5 ig me mt gf 32 34 13 [fw] Pu ev)&&(a5 ig me mt gf 32 35 13 [fr,fw] Pv ef))&&(a5 ig me mt gf 32 35 13 [fs,fr,fw] Pw es))&&(a5 ig me mt gf 32 34 13 [fq,fs,fr,fw] Px ek)))&&((((a5 kk 553668611 zy im 0 0 7 [] Py du)&&(a5 wf 2147556547 52613488688 fx ix 0x208a1 8 [] Qa dr))&&(a5 tq 2155945155 52618469424 fu kg 0x8628a28a1923 10 [] Qb dr))&&(a5 gu rz ra fx 32 32 9 [] Qc el)))=AB:=by decide +kernel
set_option maxHeartbeats 0 in
lemma p6:(((((((a5 gu rz ra fx 32 32 9 [63,fp] Qd ee)&&(a5 gu rz ra fx 32 32 9 [63,ft,fp] Qe em))&&(a5 nz yj wk fx ix 0x238a2 8 [] Qg dp))&&(a5 15208122 8391810 6816312 gq 0 0 6 [] Qh dn))&&((((a5 oj 11274291330 34527511080 im 2080 2080 6 [] Fd a3)&&(a5 jj uw uy gb 32 32 8 [] Ia eb))&&(a5 jj uw uy gb 32 33 8 [fq] Iq ec))&&(a5 jj uw uy gb 32 33 8 [fq,fo] Ir ea)))&&((((a5 jj uw uy gb 2080 2211 8 [fq,fr,fo] Is ds)&&(a5 gm li lg fx 32 32 9 [] Ff ek))&&(a5 gm li lg fx 32 33 9 [4032,fm] Fg ec))&&(a5 gm li lg fx 32 32 9 [4032,fp,fm] Fh ez)))&&((((a5 gz tg sg fy 32 32 10 [] Fj dx)&&(a5 gz tg sg fy 32 32 10 [ft,fv,fp,fm] Fk ej))&&(a5 vv 9420525569 57117376572 tj 32 32 11 [] Fm dv))&&(a5 wc 2147572931 56908456244 fu 32 32 11 [] Fo eg)))=AB:=by decide +kernel
set_option maxHeartbeats 0 in
lemma p7:(((((((a5 ia mg lx gc 32 33 13 [] Fp eg)&&(a5 xd 2709540867 39831085092 ju 32 32 11 [] Fq fc))&&(a5 ia mg lx gc 32 33 13 [ft] Fr fc))&&(a5 uf 8477891 6168884 fu 32 32 11 [] Fs en))&&((((a5 ia mg lx gc 32 33 13 [ft,fv] Ft en)&&(a5 ia mg lx gc 32 34 13 [4032,ft,fv] Fu ff))&&(a5 ia mg lx gc 32 34 13 [4032,ft,fv,fm] Fv er))&&(a5 ia mg lx gc 32 34 13 [4032,ft,fv,fp,fm] Fw eh)))&&((((a5 rr 830574593 140902456 gb 2080 2211 8 [] Fx dn)&&(a5 iw uu ux fy 32 33 10 [] Fy ei))&&(a5 iw uu ux fy 2080 2145 10 [] Fz dx))&&(a5 iw uu ux fy 32 34 10 [ft,fv] Ga ea)))&&((((a5 iw uu ux fy 2080 2081 10 [] Gb dt)&&(a5 pb 562038979 34340896 pd 2080 2210 7 [] Gd ef))&&(a5 km 9412120577 52747698232 gb gw 0x22862864 9 [] Gf dn))&&(a5 ik ry ph fy 32 32 10 [] Gg dn)))=AB:=by decide +kernel
set_option maxHeartbeats 0 in
lemma p8:(((((((a5 jj uw uy gb ib 0x862921 9 [] Gj es)&&(a5 ik ry ph fy 32 32 10 [] Gk ee))&&(a5 ik ry ph fy 32 32 10 [ft] Gm el))&&(a5 nz yj wk fx 32 32 9 [] Gn et))&&((((a5 ik ry ph fy 32 32 10 [63,ft] Go eb)&&(a5 ik ry ph fy 32 33 10 [63,ft,fp] Gp em))&&(a5 mu yg xl fy 32 33 10 [] Hy dx))&&(a5 mu yg xl fy 32 32 10 [fv] Hz a3)))&&((((a5 jc vg vh fu 32 33 10 [] Gs dn)&&(a5 jc vg vh fu 32 32 10 [] Gt dq))&&(a5 jc vg vh fu 32 32 10 [fr,fo] Gv el))&&(a5 jc vg vh fu 32 32 10 [] Gw dp)))&&((((a5 jc vg vh fu 32 34 10 [fq,fs,fr,fo] Gx ej)&&(a5 gp lm kn ga 32 32 11 [] Gz dt))&&(a5 py 2155894979 39730422052 fy 32 32 10 [] Ha dr))&&(a5 gp lm kn ga 2080 2080 11 [63] Hb dr)))=AB:=by decide +kernel
set_option maxHeartbeats 0 in
lemma A4:(((((a5 gp lm kn ga 2080 2146 11 [63,4032] Hc dw)&&(a5 gp lm kn ga 2080 2210 11 [63,4032,ft] Hd dx))&&((a5 gp lm kn ga 32 33 11 [63,4032,ft,fv] He du)&&(a5 gp lm kn ga 32 33 11 [63,4032,ft,fv,fq] Hf dv)))&&((a5 gp lm kn ga 32 32 11 [63,4032,ft,fv,fq,fw] Hg dz)&&(a5 gp lm kn ga 32 34 11 [63,4032,ft,fv,fm,fq,fw] Hh dy)))&&((a5 gp lm kn ga 32 34 11 [63,4032,ft,fv,fm,fq,gn,fw] Hi dq)&&(a5 gp lm kn ga 32 33 11 [63,4032,ft,fv,fm,fq,gn,fw,fo] Hj dp)))=AB:=by decide +kernel
lemma s0:U L0 du 4:=d8 (O (G sR)) a4 (G (G p9))
lemma s1:U 10117120 dy 4:=Z (O (G rG)) s0
lemma i0:U yp dx 4:=Z (N (G rG)) s1
lemma Wv:U yq dr 4:=Z (O (F rG)) i0
lemma T6:U ny dq 4:=Z (N (F rG)) Wv
lemma T7:U sk dn 4:=Z (O (E rG)) T6
lemma Ww:U zz dt 4:=Z (N (E rG)) T7
lemma F4:U lr eh 7:=d8 (N (G sR)) (J (d0 uT Ww) a4) (F (G p9))
lemma Cy:U uh ej 7:=Z (N (H rG)) F4
lemma F0:U nq dn 4:=d8 (O (F sR)) a4 (E (G p9))
lemma S7:d4 pw 5:=q3 (N (F sR)) a4 (H (G p9))
lemma Cl:d4 ty 5:=d6 (Z (O (G sS)) (c6 S7))
lemma Wh:d4 kp 5:=d6 (Z (N (G sS)) (c6 Cl))
lemma S8:d4 iy 5:=d6 (Z (O (F sS)) (c6 Wh))
lemma x0:d4 gx 5:=d6 (Z (N (F sS)) (c6 S8))
lemma S9:d4 ma 5:=d6 (Z (O (E sS)) (c6 x0))
lemma Wi:U ny dp 4:=Z (N (E sS)) T6
lemma K1:U yx dn 4:=Z (O (H sS)) T6
lemma v7:U kz dn 6:=d8 (O (E sR)) (J K1 a4) (G (F p9))
lemma K2:U gx dq 6:=Z (N (H sS)) v7
lemma Cm:U lk dp 6:=Z (O (G sT)) K2
lemma v8:U iy dp 6:=Z (N (G sT)) Cm
lemma Wj:U rt dp 6:=Z (N (F sT)) v8
lemma K3:U kh dp 8:=d8 (N (E sR)) (J Wi (J (Z (O (F sT)) v8) (J Wj a4))) (F (F p9))
lemma A5:U jd dn 6:=d8 (O (H sR)) a4 (E (F p9))
lemma Cn:U tp dn 6:=Z (O (E sT)) A5
lemma Wk:U ll dp 6:=Z (N (E sT)) Cn
lemma F1:U jt dp 6:=Z (O (H sT)) Wk
lemma K4:U ja dp 6:=Z (N (H sT)) F1
lemma Wl:U xt dp 6:=Z (O (G sH)) K4
lemma Co:U gy dp 9:=d8 (b3 sO (G (G pD))) (J (b8 3967 S9) (J (b8 3967 x0) (J K3 (J Wl (J (Z (N (G sH)) v8) a4))))) (H (F p9))
lemma T0:U su dn 4:=Z (O (E sH)) F0
lemma F2:U ot dn 4:=Z (N (E sH)) T0
lemma Cp:U 29120 dy 4:=d8 (N (H sR)) a4 (G (E p9))
lemma Wm:U yy dq 4:=Z (O (H sH)) Cp
lemma Wn:U wx dn 4:=Z (N (H sH)) Wm
lemma Cs:U ua dw 4:=Z (O (G qV)) T0
lemma Ct:U uk dr 4:=Z (N (G qV)) Cs
lemma T1:U ur ds 4:=Z (O (F qV)) Ct
lemma Cq:U jh ea 7:=d8 (O (G sV)) (J (d0 uU F2) (J (d0 oS T1) a4)) (F (E p9))
lemma Wo:U yv ds 4:=Z (O (H qV)) Wv
lemma Cr:U jo dp 6:=Z (N (H qV)) F1
lemma K5:U mi ds 4:=Z (O (G qE)) T1
lemma T2:U s7 eb 6:=d8 (N (G sV)) a4 (H (E p9))
lemma B5:d4 ja 5:=q3 (O (F sV)) a4 (G (H p9))
lemma E7:d4 ll 5:=d6 (Z (N (G qE)) (c6 B5))
lemma At:d4 jt 5:=d6 (Z (O (F qE)) (c6 E7))
lemma R0:d4 jo 5:=d6 (Z (N (F qE)) (c6 At))
lemma F3:U jm eb 8:=d8 (N (F sV)) (J (d0 uV Wo) (J T2 (J (b8 4015 R0) a4))) (F (H p9))
lemma K6:U mh dn 6:=Z (O (H qE)) v7
lemma A6:U ru ea 7:=Z (O (G oM)) F4
lemma C2:U jf dn 8:=i9 (c4 4032 (O (H oM)) (b6 (b3 (N rL) (H (G pD))) (J (d0 (N (H qE)) v7) (J (d0 (N (H qE)) K6) a4)) (H (H p9))) (c0 mP (c4 fp qI (b6 (b3 (N rL) (G (F pD))) (J A6 a4) (O (G w9))) (c0 (N (E oM)) (c4 63 qW (b6 (b3 (N rL) (F (F pD))) (J (Z (N (G oM)) F4) a4) (N (G w9))) (c0 (N (F oM)) (b6 (b3 (N rL) (E (F pD))) (J v7 (J K1 (J K6 a4))) (O (F w9)))))))))
lemma Cu:U rm dx 8:=Z (O (G rM)) C2
lemma Cv:U lc ds 8:=Z (N (G rM)) Cu
lemma T3:d4 ue 5:=d6 (Z (O (F rM)) (c6 x0))
lemma Wp:d4 wo 5:=d6 (Z (N (F rM)) (c6 T3))
lemma Wq:U rm du 7:=d8 (O (E sV)) (J s0 a4) (N (N (F w9)))
lemma T4:U ms ds 7:=Z (N (E rM)) (Z (O (E rM)) Wq)
lemma Wr:U oo dr 7:=Z (O (H rM)) T4
lemma T5:U lc dn 7:=Z (N (H rM)) Wr
lemma Ws:U iu dn 9:=i9 (c4 ft sP (l9 [] (d0 (N (F sH)) (Z (O (F sH)) Co))) (c0 pE (c4 4032 (O (H oM)) (b6 (b3 (O rL) (F (G pD))) (J (Z (N (E qV)) Cq) a4) (E (E p9))) (c0 (N (F uF)) (c4 fm qD (b6 (b3 (O rL) (E (G pD))) (J (Z (N (E qE)) F3) a4) (E (H p9))) (c0 (O (F uF)) (c4 fp qI (b6 (b3 (O rL) (H (F pD))) (J (d0 oS Cv) a4) (O (N (F w9)))) (c0 (O (G uF)) (b6 (b3 (O rL) (G (E pD))) (J K6 (J (b8 3583 Wp) (J T5 (J A5 a4)))) (O (E w9)))))))))))
lemma Cw:U St dx 4:=Z (N (H uF)) i0
lemma Z6:U aa0 dt 4:=Z (O (G rN)) Cw
lemma Qi:U iy dt 6:=Z (N (G rN)) v8
lemma Z7:U vq ea 5:=Z (N (F rN)) (Z (O (F rN)) (d8 (N (E sV)) a4 (O (N (E w9)))))
lemma Qj:U lp ea 7:=d8 (O (H sV)) (J Z7 a4) (N (N (E w9)))
set_option maxHeartbeats 0 in
lemma nF:a5 ob 9403727872 51680247864 ky 2080 2145 9 [] Jm ej=AB:=by decide +kernel
lemma Qk:U ob ej 9:=d8 (N (H sV)) (J (Z (O (E rN)) Qj) (J (Z (N (E rN)) Qj) a4)) nF
lemma Z8:U kd dv 6:=Z (O (H rN)) K2
lemma Ql:U pf dn 6:=Z (N (H rN)) v8
lemma Qm:U tm dn 7:=d8 (O (G sW)) (J Ql a4) (O (H w9))
lemma Qn:U zu dt 7:=Z (O (G pT)) Qm
lemma Qo:U rt dt 6:=Z (N (G pT)) v7
lemma Qp:U mm ej 11:=d8 (N (G sW)) (J Cy (J (d0 (O (F pT)) (Z (O (H uF)) Ws)) (J (d0 mQ Qi) (J Qk (J (d0 (O (F pT)) Z8) (J (d0 mQ Qn) (J (d0 mQ Qo) a4))))))) (O (N (H w9)))
lemma Qq:U lr er 7:=Z (N (E pT)) A6
lemma P0:d4 re 6:=q3 (O (F sW)) (J B5 a4) (N (N (H w9)))
lemma P1:U gx ds 6:=Z (O (H pT)) K2
lemma Qr:U xe er 7:=Z (O (G qJ)) F4
set_option maxHeartbeats 0 in
lemma nG:a5 ic nn mz gv gw 0x228e38e2 10 [] Jr er=AB:=by decide +kernel
lemma I1:U ks fc 10:=Z (O (F qJ)) (d8 (b3 sX (F (E pD))) (J Qq (J (b8 3823 P0) (J (d0 uW P1) (J (d0 uW (Z (N (H pT)) K2)) (J Qr a4))))) nG)
lemma P2:U pa eh 10:=Z (N (F qJ)) I1
lemma Qs:U nr ed 10:=Z (N (E qJ)) P2
lemma Qt:U mq ez 10:=Z (N (H qJ)) I1
lemma B6:U gx ec 7:=d8 (N (F sW)) (J (d0 mR T6) a4) (G (G q0))
lemma Qu:U kp et 7:=Z (O (F qF)) B6
lemma P3:U sp dq 4:=Z (N (F qF)) K5
lemma P4:U sf dp 4:=Z (O (E qF)) (d8 (O (E sW)) a4 (F (G q0)))
lemma Qv:U zn dq 6:=Z (N (E qF)) A5
lemma Qw:U zo ds 4:=Z (O (H qF)) i0
lemma Z9:U vf du 4:=Z (N (H qF)) P3
lemma P5:U sq dq 4:=Z (O (G pU)) Z9
lemma B7:U th dp 4:=Z (N (G pU)) P5
lemma Aa:U mf dp 4:=Z (O (F pU)) B7
lemma Qx:U rv ec 8:=d8 (N (E sW)) (J (d0 mR Qv) (J (d0 sI Qw) (J (d0 mR (Z (N (F pU)) P5)) (J (d0 sI K5) a4)))) (E (G q0))
lemma Qy:U vx et 8:=Z (N (E pU)) Qx
lemma I2:U ug dw 6:=Z (O (H pU)) K4
lemma Ab:U ng dz 6:=Z (N (H pU)) I2
lemma Qz:U iz dz 6:=Z (O (G pF)) Ab
lemma Ra:U ii et 10:=d8 (b3 uI (E (E pD))) (J Qu (J (d0 (N (G pF)) P4) (J Qy (J (d0 xC Qz) (J (d0 xC Ab) a4))))) (H (G q0))
lemma Rb:U ko eo 10:=Z (N (F pF)) Ra
lemma P6:U mf du 4:=Z (N (E pF)) Aa
lemma P7:U lj du 4:=Z (O (H pF)) Z9
lemma Rc:U uj ee 7:=d8 (O (H sW)) (J (d0 tY P6) (J (d0 tY P7) a4)) (G (F q0))
lemma Rd:U vb dw 4:=Z (O (G qX)) Aa
lemma P8:U 77843 dt 4:=Z (O (F qX)) B7
set_option maxHeartbeats 0 in
lemma nH:a5 jb 10737471491 5368717324 gq gw ze 9 [] Jx ee=AB:=by decide +kernel
lemma P9:U jb ee 9:=d8 (N (H sW)) (J Rc (J (d0 tY P6) (J (d0 tY P7) (J (d0 (N (F qX)) Rd) (J (d0 (N (F qX)) (Z (N (G qX)) I2)) a4))))) nH
lemma I3:U lh el 9:=Z (O (E qX)) P9
lemma Re:d4 s8 5:=d6 (Z (O (H qX)) (c6 B5))
lemma Ac:d4 mb 5:=d6 (Z (N (H qX)) (c6 Re))
lemma x5:d4 iz 5:=d6 (Z (O (G rO)) (c6 Ac))
lemma Ad:d4 jd 5:=d6 (Z (N (G rO)) (c6 x5))
lemma Rf:d4 ya 5:=d6 (Z (O (F rO)) (c6 B5))
lemma Q0:d4 ly 7:=q3 (O (G sY)) (J Ad (J Rf (J Wp a4))) (E (E q0))
lemma Q1:d4 jm 7:=d6 (Z (N (F rO)) (c6 Q0))
lemma I4:d4 rd 7:=d6 (Z (O (E rO)) (c6 Q1))
lemma Rg:U ue eg 7:=Z (N (E rO)) B6
lemma Rh:U mv ee 8:=d8 (O (F sY)) (J Rc a4) (F (H q0))
lemma Ri:U mv ei 8:=Z (N (H rO)) Rh
lemma Rj:U pu dn 6:=Z (N (G oZ)) v7
lemma Rk:U my dn 6:=Z (O (F oZ)) A5
lemma Ae:U mi dn 4:=Z (N (F oZ)) Wm
lemma Rw:U px dp 8:=Z (O (E oZ)) K3
lemma Q3:U kq ds 8:=Z (N (E oZ)) Rw
lemma Rl:U gr dn 9:=i9 (c4 fm qD (b6 (b3 uJ (G (G pG))) (J (Z (O (H rO)) (d8 (N (G sY)) (J Rg a4) (H (E q0)))) a4) (G (H q0))) (c0 tZ (c4 ft sP (b6 (b3 uJ (F (G pG))) (J Ri a4) (E (H q0))) (c0 (O (G pW)) (c4 63 qW (b6 (b3 uJ (E (G pG))) (J (Z (O (G oZ)) (d8 (N (F sY)) (J A6 a4) (H (H q0)))) a4) (G (G q1))) (c0 (N sZ) (c4 fp qI (b6 (b3 uJ (H (G pG))) (J (d0 oS Q3) a4) (F (G q1))) (c0 (O sZ) (b6 (b3 uJ (G (F pG))) (J (b8 3583 x0) (J Rj (J Rk (J Ae a4)))) (E (G q1)))))))))))
lemma Rm:U gg dz 9:=Z (O (F pW)) Rl
lemma Af:U kq dq 8:=Z (O (E pW)) C2
lemma Ag:U gg dx 9:=Z (N (E pW)) (d8 (b3 uJ (F (F pG))) (J Af a4) (H (G q1)))
lemma Rn:U xy dp 4:=Z (O (H pW)) B7
lemma Ro:U vb dp 4:=Z (N (H pW)) Wn
lemma Rp:U yn dp 4:=Z (O (G rP)) F0
lemma Q2:U pt dp 5:=d8 (O (E sY)) a4 (G (F q1))
lemma Ah:U vu dp 6:=Z (N (G rP)) K4
set_option maxHeartbeats 0 in
lemma nI:a5 ni 10737517698 17179877912 gq ib 0x8618e3 8 [] Km dp=AB:=by decide +kernel
lemma Rq:U ni dp 8:=d8 (N (E sY)) (J Rn (J Rp (J Wl (J Ah a4)))) nI
lemma Ai:U jw dw 8:=Z (O (F rP)) Rq
lemma Rr:U jv dr 8:=Z (N (F rP)) Ai
lemma Rs:U gg dr 9:=d8 (b3 uA (E (F pG))) (J Rr a4) (F (F q1))
lemma I5:d4 oq 5:=q3 (O (H sY)) a4 (E (F q1))
lemma E3:d4 nh 6:=q3 (N (H sY)) (J I5 a4) (H (F q1))
lemma Aj:d4 L7 5:=d6 (Z (O (E rP)) (c6 S8))
lemma B8:d4 sc 5:=d6 (Z (N (E rP)) (c6 Aj))
lemma Ak:d4 od 5:=d6 (Z (O (H rP)) (c6 B8))
lemma Rt:d4 wy 7:=d6 (Z (N (H rP)) (c6 Q1))
lemma Al:d4 ol 7:=d6 (Z (O (G rQ)) (c6 Rt))
lemma I6:d4 lv 7:=d6 (Z (N (G rQ)) (c6 Al))
lemma I7:d4 pg 7:=d6 (Z (O (F rQ)) (c6 I6))
lemma Ru:d4 wv 7:=d6 (Z (N (F rQ)) (c6 I7))
set_option maxHeartbeats 0 in
lemma nJ:a5 gg oy oh gb ib 0x864922 9 [4032,ft,fv,fm] Kq dp=AB:=by decide +kernel
lemma Rv:U s8 dq 6:=Z (O (E rQ)) Cn
lemma Am:U mb dq 6:=Z (N (E rQ)) A5
lemma Rx:U ww dx 8:=Z (O (H rQ)) Q3
lemma Ry:U zl dt 8:=Z (N (H rQ)) Rx
lemma Rz:U gg dq 9:=d8 (b3 uA (G (E pG))) (J P5 (J Rv (J Am (J (Z (O (G sQ)) Ry) a4)))) (G (E q1))
lemma Q4:U jy dn 6:=Z (N (G sQ)) v8
lemma Sa:U np dn 6:=Z (O (F sQ)) Q4
lemma Q5:U jv dn 8:=d8 (O (G tA)) (J A5 (J Wn (J T0 (J Cn a4)))) (F (E q1))
lemma Sb:U gg dn 9:=d8 (b3 uA (F (E pG))) (J (b8 3583 E3) (J Q4 (J Sa (J Q5 a4)))) (E (E q1))
lemma E4:d4 os 5:=d6 (Z (N (F sQ)) (c6 B8))
lemma I8:d4 jy 5:=d6 (Z (O (E sQ)) (c6 E4))
lemma B9:d4 np 5:=d6 (Z (N (E sQ)) (c6 I8))
lemma Ce:U yz dv 4:=Z (O (H sQ)) T0
set_option maxHeartbeats 0 in
lemma dW:a5 gg oy oh gb ib 0x9238a1 9 [4032,ft,fv,fm,fs,fr,fo] Hm dv=AB:=by decide +kernel
set_option maxHeartbeats 0 in
lemma dX:a5 gg oy oh gb kg 0x8e38e38e2861 9 [4032,ft,fv,fm,fs,fr,fw,fo] Hn a3=AB:=by decide +kernel
lemma I9:d4 gg 9:=d6 (i9 (c4 ft tV (l9 [] (Z (N (F pW)) Rm)) (c0 pE (c4 fv (N rR) (l9 [ft] Ag) (c0 qB (c4 4032 qK (l9 [ft,fv] Rs) (c0 (O rR) (c4 fm rH (l9 [4032,ft,fv] Rm) (c0 (O (G q2o)) (c4 fs oU (b6 (b3 uA (H (F pG))) (J (b8 3967 E3) (J Rn (J Rp (J (b8 3967 Ru) a4)))) nJ) (c0 (O (H q2g)) (c4 fo pC (l9 [4032,ft,fv,fm,fs] Rz) (c0 (O (E q2g)) (c4 fr qC (l9 [4032,ft,fv,fm,fs,fo] Sb) (c0 (O (F q2g)) (c4 fw pB (b6 (b3 uA (E (E pG))) (J (b8 3071 I7) (J (b8 3071 E3) (J (b8 3071 Ak) (J Ce a4)))) dW) (c0 (O (G q2g)) (b6 (b3 uA (H (E pG))) (J (c6 I7) (J (c6 Ru) (J (c6 E3) (J (c6 Ak) (J (c6 I8) (J (c6 I5) (J (c6 B9) (J (c6 Ad) a4)))))))) dX))))))))))))))))))
lemma E5:d4 gr 9:=d6 (Z (O (H q2o)) (c6 I9))
lemma Sc:d4 ng 5:=d6 (Z (O (G qY)) (c6 Ac))
lemma Q6:U jh dn 6:=Z (N (G qY)) A5
lemma Sd:U tn dn 9:=d8 (N (G tA)) (J (b8 3583 x5) (J (b8 3583 Sc) (J F2 (J K6 (J Q5 (J Q6 a4)))))) (G (H q1))
lemma Se:U gj dp 9:=Z (O (F qY)) Sd
lemma An:U gj dz 9:=Z (N (F qY)) Se
lemma Ao:d4 rx 5:=d6 (Z (N (E qY)) (c6 S8))
lemma Sf:U kd ds 6:=Z (O (H qY)) v8
lemma Bo:U ub ds 4:=Z (N (H qY)) T7
lemma J0:U je ea 8:=d8 (O (F tA)) (J (d0 uU F2) (J (b8 3567 Ao) (J (d0 oS Sf) (J (d0 oS Bo) a4)))) (F (H q1))
lemma Q7:U lj dn 4:=Z (N (G qZ)) F0
lemma Q8:d4 je 7:=d6 (Z (O (F qZ)) (c6 Q0))
lemma Sg:U jx dn 6:=Z (N (F qZ)) v7
lemma Q9:U gj dn 9:=i9 (c4 ft sP (b6 (b3 uB (G (H pG))) (J (Z (N (H q2o)) F3) a4) (H (E q1))) (c0 pE (c4 fm qD (l9 [ft] (d0 (O (E qY)) An)) (c0 (O (E qZ)) (c4 63 qW (b6 (b3 uB (F (H pG))) (J (Z (O (G qZ)) J0) a4) (E (H q1))) (c0 (N sZ) (c4 fp qI (b6 (b3 uB (E (H pG))) (J J0 a4) (H (H q1))) (c0 (O sZ) (b6 (b3 uB (H (H pG))) (J Q7 (J (b8 3583 Q8) (J Sg a4))) (O (G t9)))))))))))
lemma Ap:U gj dt 9:=Z (N (E qZ)) Q9
lemma Sh:U mo ei 8:=Z (O (H qZ)) F3
lemma Si:U oc dn 7:=d8 (N (F tA)) (J Q6 a4) (O (N (F t9)))
lemma Cb:U kh dt 8:=Z (O (G qL)) C2
lemma Sj:U jl du 9:=Z (N (E qL)) (i9 (c4 ft sP (b6 (b3 sO (G (G pH))) (J Sh a4) (O (N (G t9)))) (c0 pE (c4 fp qI (b6 (b3 sO (F (G pH))) (J A6 a4) (N (N (G t9)))) (c0 (O (E qL)) (c4 fm qD (b6 (b3 sO (E (G pH))) (J (Z (N (H qZ)) F3) a4) (O (F t9))) (c0 (N (F qL)) (c4 63 qW (b6 (b3 sO (H (G pH))) (J (d0 (N (G qL)) Cb) a4) (N (N (F t9)))) (c0 (O (F qL)) (b6 (b3 sO (G (F pH))) (J (b8 3583 S9) (J (b8 3583 x0) (J F0 (J (b8 3583 Q8) (J F2 (J Q6 a4)))))) (O (E t9))))))))))))
lemma Sk:U jl dt 9:=Z (O (H qL)) Sj
lemma J1:d4 jx 5:=d6 (Z (N (H qL)) (c6 E4))
lemma J2:d4 kc 5:=d6 (Z (O (G rS)) (c6 x0))
lemma Sl:U kq dz 7:=Z (N (G rS)) T5
lemma Sm:U wn ds 7:=Z (O (F rS)) Qm
lemma J7:d4 pp 6:=d6 (Z (N (F rS)) (c6 P0))
lemma Sn:U ja dw 6:=Z (O (E rS)) K4
lemma J3:d4 lk 5:=d6 (Z (N (E rS)) (c6 Aj))
lemma Aq:d4 mq 8:=d6 (Z (N (E oW)) (c6 (d6 (i9 (c4 fm rH (b6 (b3 sX (F (F pH))) (J (b8 4063 B5) (J Sl a4)) (O (N (E t9)))) (c0 tZ (c4 fp uG (b6 (b3 sX (E (F pH))) (J Sm (J P1 a4)) (N (N (E t9)))) (c0 (O (E oW)) (c4 63 uH (b6 (b3 sX (H (F pH))) (J (b8 4094 x0) (J Ww (J (b8 4094 J7) a4))) (G (H t9))) (c0 (O (F oW)) (c4 fo pC (b6 (b3 sX (G (E pH))) a4 (F (H t9))) (c0 (O (G oW)) (c4 fs oU (b6 (b3 sX (F (E pH))) (J (b8 3967 J7) a4) (E (H t9))) (c0 (N (H rS)) (c4 ft tV (b6 (b3 sX (E (E pH))) (J Sn a4) (H (H t9))) (c0 (O (H rS)) (b6 (b3 sX (H (E pH))) (J (c6 x0) (J (c6 B5) (J (c6 P0) (J (c6 S9) a4)))) (O (G v5)))))))))))))))))))
lemma Ar:d4 ks 8:=d6 (Z (O (H oW)) (c6 Aq))
lemma As:d4 mr 8:=d6 (Z (N (H oW)) (c6 Ar))
lemma E6:d4 ta 5:=d6 (Z (O (G rT)) (c6 B8))
lemma Au:d4 uc 5:=d6 (Z (N (G rT)) (c6 E7))
lemma So:U 2662410 dt 4:=Z (O (F rT)) Z6
lemma Sp:U gh dw 9:=Z (O (E rT)) (d8 (b3 qM (G (H pH))) (J F1 (J Cr (J Aa (J Ro (J (Z (N (F rT)) T7) (J Rw a4)))))) (O (N (G v5))))
lemma Av:U lq eb 8:=d8 (O (E tA)) (J (d0 uV K5) a4) (O (F v5))
lemma Aw:U iz dq 6:=Z (O (G pI)) A5
lemma Ax:U my ds 6:=Z (N (G pI)) Aw
lemma Sq:U kr ec 8:=d8 (N (E tA)) (J (d0 sI Ax) (J (d0 sI Qw) (J (d0 sI K5) a4))) (N (N (F v5)))
lemma C0:d4 kz 5:=d6 (Z (N (F pI)) (c6 T3))
set_option maxHeartbeats 0 in
lemma nK:a5 gh nt nv fx ix 0x238e2 9 [63,4032,ft,fv] Lr dp=AB:=by decide +kernel
lemma Sr:U gh dp 9:=i9 (c4 ft (O (G qN)) (l9 [] (d0 (N (E rT)) Sp)) (c0 pE (c4 fv (N (H pI)) (b6 (b3 q2s (F (H pH))) (J (Z (O (H rT)) F4) a4) (N (N (G v5)))) (c0 qB (c4 4032 (O (H pI)) (b6 (b3 q2s (E (H pH))) (J (Z (N (H rT)) Av) a4) (O (N (F v5)))) (c0 (O rR) (c4 63 uX (b6 (b3 q2s (H (H pH))) (J (Z (O (F pI)) Sq) a4) (O (E v5))) (c0 (N (E pI)) (b6 (b3 q2s (G (G mI))) (J Ah (J (b8 3967 C0) (J (b8 3967 B9) a4))) nK)))))))))
lemma R1:U gh dq 9:=Z (N (G qN)) Sr
lemma Ay:U gu ds 9:=Z (O (F qN)) R1
lemma Ss:U la dt 9:=Z (N (F qN)) Ay
set_option maxHeartbeats 0 in
lemma nL:a5 iq s2 sr fx gw 0x249248e3 9 [63,ft,fv,fm] Lx dn=AB:=by decide +kernel
set_option maxHeartbeats 0 in
lemma nM:a5 il rh pm ga vd vc 12 [fq,fs,fr,fw,fo] Ly dt=AB:=by decide +kernel
lemma sU:V il dt 12 [fq]:=c4 fw (O uY) (b6 (b3 uK (G (H pD))) (J Qp a4) (E (F q0))) (c0 (N uY) (c4 fo (O (G oQ)) (b6 (b3 uK (F (H pD))) (J Qt a4) (H (F q0))) (c0 (N (G oQ)) (c4 fs (O (H mJ)) (b6 (b3 uK (E (H pD))) (J Rb a4) (G (E q0))) (c0 (N (H mJ)) (c4 fr (O (E mJ)) (b6 (b3 uK (H (H pD))) (J Qs a4) (F (E q0))) (c0 (N (E mJ)) (b6 (b3 uK (H (F mI))) (J (b8 4094 I4) (J Qo (J (b8 4094 E5) (J Ap (J Sk (J (b8 4094 J1) (J (b8 4094 J2) (J (b8 4094 As) (J (b8 4094 E6) (J Qn (J P8 (J (b8 4094 B8) (J (b8 4094 R0) (J (b8 4094 Au) (J So (J Qi (J (b8 4094 I6) (J Ry (J Ss (J (b8 4094 (q3 (b3 uZ (F (G mI))) (J I6 (J Al (J J1 (J E6 (J B8 a4))))) (O (N (E v5))))) (J (b8 4094 Aq) (J (Z (N (F mJ)) (i9 (c4 ft sP (b6 (b3 vA (E (G mI))) (J Ri a4) (N (N (E v5)))) (c0 pE (c4 fv (O (F mJ)) (b6 (b3 vA (H (G mI))) (J (d0 vB Rx) a4) (O (H v5))) (c0 qB (c4 fm qD (b6 (b3 vA (G (F mI))) (J (Z (N (E qN)) Rh) a4) (O (N (H v5)))) (c0 (N (G mJ)) (c4 63 qW (b6 (b3 vA (F (F mI))) (J (Z (O (H qN)) A6) a4) (N (N (H v5)))) (c0 (O (G mJ)) (b6 (b3 vA (E (F mI))) (J (b8 3583 E6) (J (b8 3583 J2) (J F0 (J K1 (J Q7 a4))))) nL))))))))))) a4)))))))))))))))))))))) nM))))))))
lemma Su:U mr ey 10:=Z (N (H oQ)) I1
lemma Az:U ti em 8:=d8 (O (H tA)) (J (d0 (N (F rA)) P6) (J (b8 3999 J3) a4)) (O (G u0))
lemma Sv:U kr em 8:=Z (O (E rA)) Az
lemma Ba:U mx em 10:=d8 (N (H tA)) (J (d0 (N (F rA)) P7) (J (Z (O (F rA)) F4) (J Sv (J (Z (N (E rA)) J0) (J (d0 (N (H rA)) (Z (O (H rA)) Wo)) a4))))) (O (N (G u0)))
lemma Sw:U pv fe 10:=Z (O (G rU)) Ba
lemma J4:d4 rf 6:=d6 (Z (N (G rU)) (c6 P0))
lemma J5:d4 rq 6:=d6 (Z (O (F rU)) (c6 J4))
set_option maxHeartbeats 0 in
lemma nN:a5 vy 9420406785 52754120760 gv ix 0x228a0 9 [] Md dz=AB:=by decide +kernel
lemma Sx:U vz dx 9:=Z (O (H rU)) (d8 (O (G tB)) (J (Z (N (F rU)) Q3) (J (Z (O (E rU)) Cm) (J (Z (N (E rU)) v7) a4))) nN)
lemma Bb:d4 ve 6:=d6 (Z (O (G rV)) (c6 (d6 (Z (N (H rU)) (c6 J4)))))
lemma Bc:d4 ud 6:=d6 (Z (N (G rV)) (c6 Bb))
lemma J6:U ul dx 8:=Z (O (F rV)) Cu
lemma R2:U vi dx 8:=Z (N (F rV)) J6
lemma Bd:U ts dx 8:=Z (O (E rV)) J6
lemma Sy:U oe dn 7:=Z (N (E rV)) Si
lemma Be:U ui du 7:=Z (O (H rV)) Sy
lemma Sz:U 74898 dv 4:=Z (O (G lL)) P8
lemma Ta:U lp dt 7:=Z (N (G lL)) Be
lemma Tb:U rq dp 7:=Z (O (F lL)) Ta
lemma Bf:d4 gh 8:=d6 (i9 (c4 fo pC (b6 (b3 q2s (E (E mI))) (J (Z (N (H rV)) Be) a4) (O (N (F u0)))) (c0 lN (c4 fr qC (b6 (b3 q2s (H (E mI))) (J Sa (J v7 a4)) (N (N (F u0)))) (c0 (O (H lL)) (c4 fw pB (b6 (b3 q2s (G (H mI))) (J (b8 3071 J5) (J Sz (J (b8 3071 J4) (J Ce a4)))) (O (E u0))) (c0 (N (E lL)) (c4 4032 qK (b6 (b3 q2s (F (H mI))) a4 (O (N (E u0)))) (c0 (O (E lL)) (c4 fs oU (b6 (b3 q2s (E (H mI))) (J Tb a4) (N (N (E u0)))) (c0 (N (F lL)) (b6 (b3 q2s (H (H mI))) (J (c6 Re) (J (c6 J5) (J (c6 C0) (J (c6 B9) a4)))) (G (H u0))))))))))))))
lemma Tc:U wq dx 8:=Z (N (G rW)) Cv
lemma Td:d4 ou 5:=d6 (Z (O (F rW)) (c6 E7))
lemma Te:d4 yc 5:=d6 (Z (N (F rW)) (c6 I5))
lemma R3:d4 jn 6:=q3 (N (G tB)) (J R0 a4) (F (H u0))
lemma R4:d4 nl 6:=d6 (Z (N (E rW)) (c6 (d6 (Z (O (E rW)) (c6 R3)))))
lemma Bg:d4 pb 6:=d6 (Z (O (H rW)) (c6 R3))
lemma Tf:d4 112347 6:=d6 (Z (N (H rW)) (c6 Bg))
lemma Uj:U jw dy 7:=d8 (O (F tB)) (J (b8 3839 Rf) a4) (E (H u0))
lemma S0:U jq dv 7:=Z (O (G qP)) Uj
lemma R5:d4 ku 8:=d6 (i9 (c4 fw pB (b6 (N (F tB)) (J (b8 3071 E4) (J (b8 3071 I5) (J (b8 3071 R4) (J (b8 3071 Tf) (J S0 a4))))) (H (H u0))) (c0 (N (G qP)) (b6 (O (E tB)) (J (c6 Td) (J (c6 E4) (J (c6 Te) (J (c6 I5) (J (c6 R4) (J (c6 Tf) a4)))))) (O (G v6))))))
lemma Tg:d4 zq 6:=d6 (Z (O (F qP)) (c6 J7))
lemma Th:d4 zw 3:=d6 (Z (O (E qP)) (c6 (d6 (Z (N (F qP)) (c6 (q3 (O (H tB)) a4 (N (N (G v6)))))))))
set_option maxHeartbeats 0 in
lemma nO:a5 se 10745908354 51546563128 fy it 0x9a39a18e5 11 [] Mo fa=AB:=by decide +kernel
lemma Bi:U se fa 11:=d8 (O (G tC)) (J (b8 2039 B9) (J (Z (N (E qP)) B6) (J (d0 (N (H qP)) R1) (J (d0 (N (H qP)) P5) (J (Z (O (H qP)) B6) (J (d0 (O (G oX)) Cw) a4)))))) nO
lemma Tw:U jb dp 8:=Z (N (G oX)) Q5
lemma Tx:U jq dp 8:=Z (O (F oX)) Tw
set_option maxHeartbeats 0 in
lemma eB:a5 ir sy sh iv gk 0x8a38e78e38e58a2966 12 [fq,fs,fw,fo] Il dx=AB:=by decide +kernel
lemma Bh:U ir dx 12:=i9 (c4 fq (O (G rX)) (b6 (b3 rI (G (E mI))) (J Sw a4) (N (N (G u0)))) (c0 sJ (c4 fw (N (H oX)) (b6 (b3 rI (F (E mI))) (J Su a4) (O (F u0))) (c0 (N uY) (c4 fo (O (H oX)) (b6 (b3 rI (G (G pJ))) (J Bi a4) (O (N (F v6)))) (c0 (N (G oQ)) (c4 fs (N (E oX)) (b6 (b3 rI (F (G pJ))) (J (d0 sK Ag) (J (b8 3959 Bc) (J (d0 sK R2) (J (d0 sK Bd) (J (d0 mS Tb) (J (d0 mS Tx) a4)))))) (N (N (F v6)))) (c0 (N (H mJ)) (b6 (b3 rI (E (G pJ))) (J (b8 4087 B9) (J (b8 4087 J5) (J Ag (J Sx (J (b8 4087 Bc) (J R2 (J Bd (J (b8 4087 Bf) (J (Z (O (G rW)) i0) (J Tc (J J6 (J (b8 4087 (q3 (N (H tB)) (J J5 (J E3 (J E4 (J R5 (J Bc (J (d6 (Z (N (H qN)) (c6 E3))) a4)))))) (O (F v6)))) a4)))))))))))) eB)))))))))
lemma Ti:U ma ec 7:=Z (O (F rX)) B6
lemma Tj:U jw fd 9:=Z (N (H rX)) P9
lemma Bj:U 216320 dy 4:=Z (N (G rB)) Cp
lemma Tk:U tw ec 7:=d8 (N (G tC)) a4 (O (E v6))
lemma R6:U jh ds 6:=Z (N (E rB)) Ax
set_option maxHeartbeats 0 in
lemma nP:a5 vo 813780096 106569984 gb mj 0x238e58a28a5 10 [] Mq eg=AB:=by decide +kernel
lemma Tl:U vo eg 10:=d8 (O (F tC)) (J (d0 (N (H rB)) Bj) (J (Z (O (F rB)) Rg) (J (Z (N (F rB)) Ti) (J (Z (O (E rB)) Tk) (J (d0 (N (H rB)) s1) (J (d0 (O (G rC)) (Z (O (H rB)) R6)) (J (d0 (O (G rC)) I2) a4))))))) nP
lemma Bk:U jb dw 8:=Z (O (F rC)) Ai
lemma Bl:U jq dw 8:=Z (N (F rC)) Bk
lemma J8:U nx dp 4:=Z (N (E rC)) B7
lemma Tm:U jn dp 7:=d8 (N (F tC)) (J J8 (J Cr a4)) (O (H v6))
lemma Tn:U nj dp 9:=d8 (O (E tC)) (J Wk (J F1 (J (Z (O (E rC)) K4) (J (Z (O (H rC)) Tm) (J (b8 3967 (d6 (Z (N (H rC)) (c6 E7)))) a4))))) (O (N (H v6)))
lemma To:U nj dw 9:=Z (O (G rY)) Tn
lemma Tp:U 12848241 dr 5:=Z (O (E rY)) (Z (N (F rY)) Q2)
lemma R7:U lz dp 7:=d8 (N (E tC)) (J Q2 a4) (N (N (H v6)))
lemma C1:U nd dr 7:=Z (O (H rY)) R7
lemma R8:U ut ds 7:=Z (N (H rY)) C1
lemma Tq:U xu dw 7:=Z (O (G rZ)) R8
lemma Tr:U wh dr 5:=Z (N (G rZ)) Q2
lemma Ts:U wg dr 5:=Z (O (F rZ)) Tr
lemma Tt:U tr dr 8:=d8 (O (H tC)) (J Ts (J C1 (J Tp a4))) (G (G q2))
set_option maxHeartbeats 0 in
lemma nQ:a5 jp s3 xw fy gk 0x8a28e49269a48628a6 11 [fq,fw] Mx dw=AB:=by decide +kernel
lemma Tu:U jp dw 11:=i9 (c4 fq (N (E rZ)) (b6 (b3 uR (H (G pJ))) (J P9 a4) (O (N (E v6)))) (c0 sJ (c4 fw (O (E rZ)) (b6 (b3 uR (G (F pJ))) (J Tj a4) (N (N (E v6)))) (c0 (N uY) (b6 (b3 uR (F (F pJ))) (J Rd (J Bl (J Bk (J To (J Sn (J Cs (J (Z (N (G rY)) Cs) (J (Z (O (F rY)) I2) (J (Z (N (E rY)) I2) (J Tq (J Ai (J (Z (N (F rZ)) Tt) a4)))))))))))) nQ)))))
lemma Bm:d4 mo 7:=d6 (Z (N (G tW)) (c6 Q0))
lemma Tv:U ou dp 6:=Z (O (F tW)) F1
lemma Us:U jo fb 7:=Z (N (E tW)) Cq
set_option maxHeartbeats 0 in
lemma eA:a5 kl yd wi fu s5 0x8628619239229a3 11 [fp] Hx dp=AB:=by decide +kernel
lemma R9:U kl dp 11:=i9 (c4 fp (N oV) (b6 (O (G tD)) (J (b8 3951 Bm) (J (d0 uL P4) (J (d0 uL K3) (J (d0 uL Se) (J Us a4))))) (E (G q2))) (c0 (O (G sA)) (b6 (N (G tD)) (J (b8 3967 Bm) (J P4 (J K3 (J Wj (J (b8 3967 I4) (J Tv (J Co (J (b8 3967 E5) (J Tx (J (Z (O (E tW)) (d8 (N (H tC)) (J F1 (J Tv (J Cm (J (Z (N (F tW)) v8) (J (b8 3967 Au) a4))))) (F (G q2)))) a4)))))))))) eA)))
lemma Bn:U vp dv 4:=Z (N (E sA)) T1
lemma Ty:U zv ds 4:=Z (O (H sA)) Cw
lemma Tz:U kd eu 7:=Z (N (H sA)) B6
set_option maxHeartbeats 0 in
lemma nR:a5 gu rz ra fx ib 0x8a2922 10 [] Nc er=AB:=by decide +kernel
lemma Ua:U gu er 10:=d8 (b3 qM (E (F pJ))) (J Qr (J (b8 3823 J3) (J Qq (J (d0 uW (Z (O (H rD)) Ta)) a4)))) nR
lemma nS:a5 gg oy oh gb it 0x8638e4921 10 [] Nf ek=AB:=by decide +kernel
lemma Bp:U gg ek 10:=d8 (b3 uA (G (E pJ))) (J (d0 vC Rr) (J (b8 2045 B9) (J (b8 2045 I8) (J (d0 mT Rv) (J (d0 mT Am) (J (Z (O (E pK)) Av) a4)))))) nS
lemma Bq:U nf dv 8:=Z (N (G sB)) Rq
lemma Br:U nm du 8:=Z (O (F sB)) Bq
lemma Ub:U lh du 8:=Z (N (F sB)) Br
lemma Bs:d4 mh 5:=d6 (Z (O (E sB)) (c6 I8))
lemma Uc:d4 wu 7:=d6 (Z (N (E sB)) (c6 I7))
lemma Ud:U nx dq 4:=Z (O (H sB)) P3
lemma Vn:U oj ek 8:=Z (N (H sB)) Qx
lemma Ue:d4 md 5:=d6 (Z (O (F rE)) (c6 x5))
lemma Uf:d4 wz 5:=d6 (Z (N (F rE)) (c6 E4))
lemma Bt:d4 ld 7:=d6 (Z (O (E rE)) (c6 I4))
lemma Ug:d4 gm 8:=q3 (b3 rJ (F (H pJ))) (J x5 (J R3 (J Ue (J Uf (J Bt a4))))) (F (H q2))
lemma Jh:U xj dr 7:=Z (N (E rE)) R8
set_option maxHeartbeats 0 in
lemma oF:a5 uv 562043072 34480128 gq 32 33 7 [] Pz dr=AB:=by decide +kernel
lemma Ci:U uv dr 7:=d8 (N (H tD)) (J (Z (O (H rE)) Tp) a4) oF
lemma S6:U so dr 7:=Z (N (H rE)) Ci
set_option maxHeartbeats 0 in
lemma dY:a5 ij rk rb fy td 0x258a28648a4924 10 [fq,fs,fr,fo] Hs dr=AB:=by decide +kernel
lemma Bu:d4 ij 10:=d6 (i9 (c4 fq lO (b6 (b3 tX (F (E pJ))) (J Ub (J Br a4)) (H (F q2))) (c0 sJ (c4 fo pC (b6 (b3 tX (E (E pJ))) (J (i9 (c4 4032 (O (G rE)) (b6 (N (E tD)) (J Vn a4) (G (E q2))) (c0 mP (b6 (O (H tD)) (J Af a4) (F (E q2)))))) a4) (E (E q2))) (c0 (O (E lM)) (c4 fs oU (b6 (b3 tX (H (E pJ))) (J (b8 3967 E5) (J (Z (N (G rE)) Q9) a4)) (H (E q2))) (c0 (N (F lM)) (c4 fr qC (b6 (b3 tX (G (H pJ))) (J C2 (J Rl a4)) (G (H q2))) (c0 (O (F lM)) (c4 4032 qK (b6 (b3 tX (E (H pJ))) (J (b8 4093 x5) (J (b8 4093 C0) (J (b8 4093 Ad) (J (b8 4093 Uc) (J (b8 4093 Te) (J (b8 4093 Ug) (J Jh (J S6 (J (Z (O (G lM)) P8) a4))))))))) dY) (c0 (N (G lM)) (b6 (b3 tX (H (H pJ))) (J (c6 E5) a4) (E (H q2))))))))))))))
lemma Ux:d4 lp 6:=d6 (Z (O (G rF)) (c6 Tg))
lemma Ji:d4 xr 6:=d6 (Z (N (G rF)) (c6 Ux))
lemma Uh:U tz dn 8:=d8 (O (F uC)) (J (b8 3583 Q8) (J (b8 3583 Ji) a4)) (N (N (G r4)))
lemma Uk:U jb dy 7:=Z (N (F rF)) S0
lemma Ui:U vb dy 4:=Z (O (E rF)) Ro
set_option maxHeartbeats 0 in
lemma nT:a5 oi 11299457216 35604136448 gb ix 0x218e3 9 [] Np fe=AB:=by decide +kernel
lemma Ul:d4 191406 6:=d6 (Z (N (F sC)) (c6 (q3 (O (E uC)) (J J2 (J x0 a4)) (H (F r4)))))
lemma Um:d4 oe 6:=d6 (Z (O (H sC)) (c6 Bb))
lemma Bv:U ss dn 7:=d8 (N (H uC)) (J Sg (J Q7 (J F2 a4))) (G (H r4))
lemma Vl:U pk dr 7:=Z (O (F qQ)) C1
lemma S1:d4 ii 8:=d6 (i9 (c4 fo pC (b6 (b3 uI (F (F pL))) (J Am (J Aw a4)) (N (N (E r4)))) (c0 lN (c4 fs oU (b6 (b3 uI (E (F pL))) (J (Z (N (G qQ)) (Z (O (G qQ)) Bv)) a4) (F (H r4))) (c0 (N (E qQ)) (c4 fr qC (b6 (b3 uI (H (F pL))) (J Ql (J Q4 a4)) (E (H r4))) (c0 (O (E qQ)) (c4 4032 qK (b6 (b3 uI (G (E pL))) (J Vl a4) (H (H r4))) (c0 (N (F qQ)) (b6 (b3 uI (F (E pL))) (J (c6 I8) (J (c6 Wh) (J (c6 Sc) (J (c6 x5) a4)))) (G (G p3))))))))))))
lemma Un:d4 oi 8:=d6 (Z (O (H qQ)) (c6 S1))
lemma Bw:d4 ko 8:=d6 (Z (N (H qQ)) (c6 Un))
lemma Bx:d4 kv 8:=d6 (Z (O (G oR)) (c6 Bw))
lemma Ja:d4 xv 6:=d6 (Z (N (G oR)) (c6 Tg))
set_option maxHeartbeats 0 in
lemma nU:a5 gi kf ke fu s5 0x8e18618a4964924 10 [63,ft,fp,fm] Ny dy=AB:=by decide +kernel
set_option maxHeartbeats 0 in
lemma nV:a5 gj ox ov fx ix 0x218e2 9 [63,ft,fp,fm] Ob dv=AB:=by decide +kernel
lemma Uo:U gj dv 9:=i9 (c4 fm (O (G qR)) (l9 [] (d0 vD An)) (c0 tZ (c4 ft (N uM) (l9 [fm] (d0 vE (d8 (b3 uB (H (E pL))) (J Bl a4) (F (G p3))))) (c0 (O (G pW)) (c4 63 (O uM) (l9 [ft,fm] (d0 mQ Ap)) (c0 (N sZ) (c4 fp (N (E oR)) (b6 (b3 uB (G (H pL))) (J Tz a4) (E (G p3))) (c0 (O sZ) (b6 (b3 uB (F (H pL))) (J Z8 (J (b8 3071 Au) (J S0 a4))) nV)))))))))
set_option maxHeartbeats 0 in
lemma nW:a5 gi kf ke fu mj 0x24922921922 10 [63,ft,fp,fm,fq,fs,gn,fr,fw] Oh a3=AB:=by decide +kernel
lemma S2:d4 gi 10:=d6 (i9 (c4 ft tV (b6 (b3 qU (G (G pL))) (J Bk (J Bl a4)) (H (H q2))) (c0 pE (c4 fm rH (b6 (b3 qU (F (G pL))) (J An (J (Z (O (H lM)) (d8 (G uC) (J F0 (J K1 (J Q5 (J v7 (J Sy a4))))) (O (G r4)))) a4)) (O (N (G r4)))) (c0 (O (E qZ)) (c4 63 uH (c4 gn (O (H rF)) (b6 (b3 qU (E (G pL))) (J (d0 uT (Z (N (H lM)) v7)) (J (d0 uT (Z (O (F rF)) Uh)) (J (d0 (N (E rF)) Uk) (J (d0 (N (E rF)) Ui) a4)))) (G (F r4))) (c0 (N (H rF)) (b6 (b3 qU (H (G pL))) (J Ap a4) (F (F r4))))) (c0 (N sZ) (c4 gn (N (H qR)) (c4 fp (O (F oR)) (b6 (b3 qU (G (F pL))) (J (Z (N (G sC)) (d8 (N (F uC)) (J (b8 4023 Cl) (J (b8 4023 S7) (J (d0 (O (G sC)) Be) a4))) nT)) a4) (E (F r4))) (c0 (O sZ) (b6 (b3 qU (E (E pL))) (J (b8 3839 At) (J (b8 3839 J3) (J (b8 3839 (d6 (Z (O (F sC)) (c6 J3)))) (J Ui (J (b8 3839 J1) (J Uk (J (b8 3839 (d6 (Z (O (E sC)) (c6 (q3 (N (E uC)) (J Q0 (J B5 (J C0 (J T3 (J J7 (J Ul a4)))))) (O (E r4))))))) (J (Z (N (H sC)) (d8 (O (H uC)) (J (b8 2047 C0) (J (Z (N (E sC)) Uj) (J (b8 2047 Um) a4))) (O (N (E r4))))) (J (b8 3839 Bx) (J (b8 3839 Ja) a4)))))))))) nU))) (c0 (O (G sD)) (c4 fp uG (b6 (b3 qU (E (H pL))) (J (Z (N (G qR)) Uo) a4) (H (G p3))) (c0 (O (H qR)) (c4 fq lO (b6 (b3 qU (H (H pL))) (J Ub a4) (G (F p3))) (c0 (N (E qR)) (c4 fr qC (b6 (b3 qU (G (G pM))) (J Q9 a4) (F (F p3))) (c0 (O (E qR)) (c4 fw pB (b6 (b3 qU (F (G pM))) (J Uo a4) (E (F p3))) (c0 (N (F qR)) (c4 fs oU (b6 (b3 qU (E (G pM))) (J Tw a4) (H (F p3))) (c0 (O (F qR)) (b6 (b3 qU (H (G pM))) (J (c6 Q8) (J (c6 Ao) (J (c6 Bx) (J (c6 J1) (J (c6 I4) (J (c6 J3) (J (c6 At) a4))))))) nW))))))))))))))))))))
lemma Up:U pe dq 9:=Z (N (G sD)) Co
lemma By:U zd dq 9:=Z (N (F sD)) (d8 (O (G tE)) (J Ah (J K3 (J (b8 3967 C0) (J (b8 3967 Bs) (J J8 a4))))) (G (E p3)))
lemma Uq:U wr dq 9:=Z (O (E sD)) By
lemma Ur:U jl dp 9:=Z (O (H sD)) (Z (N (E sD)) Ws)
lemma Bz:U gm dz 9:=d8 (b3 rJ (E (F pM))) (J (b8 4063 Bt) (J Qz (J (Z (N (G pN)) Ab) (J (Z (O (F pN)) v7) (J (Z (N (F pN)) Bv) a4))))) (H (E p3))
set_option maxHeartbeats 0 in
lemma nX:a5 gm li lg fx ib 0x8648a3 9 [63,4032,fp,fm] Oo dp=AB:=by decide +kernel
lemma Ca:U tu dq 8:=Z (N (G qG)) J6
lemma Ut:U 11184810 dn 8:=Z (N (F qG)) C2
lemma Uu:U oo dn 8:=Z (O (E qG)) Ut
lemma Uv:U xh dr 7:=Z (O (H qG)) C1
set_option maxHeartbeats 0 in
lemma nY:a5 xg 2709522627 xm ky ib 0x861924 9 [] Ot es=AB:=by decide +kernel
set_option maxHeartbeats 0 in
lemma nZ:a5 gl kx kt fu td 0x248e29628648a3 10 [fv,fq,fs,fr,fo] Ov dr=AB:=by decide +kernel
lemma Uw:d4 xk 5:=d6 (Z (O (E pX)) (c6 Aj))
set_option maxHeartbeats 0 in
lemma oA:a5 gl kx kt fu gk 0x9a48e49218a49248a4 10 [63,4032,fv,fp,fm,fq,fs,fr,fo] Pa a3=AB:=by decide +kernel
lemma S3:d4 gl 10:=d6 (i9 (c4 fo pC (b6 (b3 oO (G (F pM))) (J (Z (O (F sD)) Up) (J Uq a4)) (F (E p3))) (c0 lN (c4 fs oU (b6 (b3 oO (E (E pM))) (J Ur (J (i9 (c4 4032 (O (H pI)) (b6 (b3 rJ (F (F pM))) (J (d0 sL J8) (J (Z (N (H sD)) T2) (J (d0 sL Tm) (J (d0 sL R7) (J (b8 3965 x5) a4))))) (E (E p3))) (c0 mP (c4 fm (N (H pN)) (l9 [4032] (d0 xC Bz)) (c0 (O (G qG)) (c4 63 uX (b6 (b3 rJ (H (F pM))) (J (Z (O (E pN)) F3) a4) (G (H p3))) (c0 (O (H pN)) (c4 fp (N oV) (b6 (b3 rJ (G (E pM))) (J Us a4) (F (H p3))) (c0 (N (E pN)) (b6 (b3 rJ (F (E pM))) (J (b8 3967 x0) (J Cr (J J8 (J R7 a4)))) nX)))))))))) a4)) (E (H p3))) (c0 (N (E qQ)) (c4 fr qC (b6 (b3 oO (H (E pM))) (J (Z (O (F qG)) Ca) (J Uu a4)) (H (H p3))) (c0 (O (E qQ)) (c4 fv (N rR) (b6 (b3 oO (G (H pM))) (J Bd a4) (G (G p4))) (c0 (O (F sE)) (c4 4032 qK (c4 fq (N (G pX)) (b6 (b3 oO (F (H pM))) (J (d8 (N (G tE)) (J (d0 vF Z9) (J (d0 vF (Z (N (E qG)) B7)) (J (d0 uD C1) (J (d0 uD Uv) a4)))) nY) a4) (F (G p4))) (c0 (O (F pX)) (b6 (b3 oO (E (H pM))) (J (b8 4093 R3) (J C1 (J (b8 4093 Ac) (J (b8 4093 Ug) (J Uv (J Ct (J Wr (J (b8 4093 Bg) (J (b8 4093 S7) a4))))))))) nZ))) (c0 (N (G sE)) (c4 fq lO (b6 (b3 oO (H (H pM))) (J Sj a4) (E (G p4))) (c0 (O (G sE)) (c4 fp uG (b6 (b3 oO (G (G pO))) (J (Z (N (F pX)) Ur) a4) (H (G p4))) (c0 (N (H pX)) (c4 63 uH (b6 (b3 oO (F (G pO))) (J Sk a4) (G (F p4))) (c0 (O (H pX)) (c4 fm rH (b6 (b3 oO (E (G pO))) (J Bz a4) (F (F p4))) (c0 (N (E pX)) (b6 (b3 oO (H (G pO))) (J (c6 Ue) (J (c6 Q1) (J (c6 Uw) (J (c6 Uf) (J (c6 J2) (J (c6 Bt) (J (c6 Un) (J (c6 x5) (J (c6 Cl) (J (c6 Bg) (J (c6 R0) (J (c6 Th) a4)))))))))))) oA))))))))))))))))))))
set_option maxHeartbeats 0 in
lemma dZ:a5 ie ri pn fu it 0x8e2862924 10 [fs,fr,fw,fo] Hu ds=AB:=by decide +kernel
lemma Uy:d4 ie 10:=d6 (i9 (c4 fo pC (b6 (b3 qS (G (F pO))) (J Rz (J Up a4)) (E (F p4))) (c0 lN (c4 fr qC (b6 (b3 qS (F (F pO))) (J Sb (J Sd a4)) (H (F p4))) (c0 (O (H lL)) (c4 fs oU (b6 (b3 qS (E (F pO))) (J (Z (N (F sE)) Cb) (J (b8 3967 I9) a4)) (G (E p4))) (c0 (O (H sE)) (c4 fw pB (b6 (b3 qS (H (F pO))) (J (b8 3071 I9) (J Bq a4)) (F (E p4))) (c0 (N (E sE)) (c4 fp uG (b6 (b3 qS (G (E pO))) (J (b8 4079 S9) (J (b8 4079 x5) (J (b8 4079 Uc) (J (b8 4079 S1) (J T4 (J R6 a4)))))) dZ) (c0 (O (E sE)) (b6 (b3 qS (F (E pO))) (J (c6 I9) a4) (E (E p4))))))))))))))
lemma Cc:d4 tv 8:=d6 (Z (O (G qT)) (c6 Ar))
lemma Cd:U kk eb 8:=Z (O (F qT)) Av
set_option maxHeartbeats 0 in
lemma oB:a5 gh nt nv fx ib 0x9248a2 9 [63,4032,ft,fv] Pi dv=AB:=by decide +kernel
lemma Cf:U gh dv 9:=i9 (c4 ft (N uM) (l9 [] (d0 vE Sp)) (c0 pE (c4 fv (N (E qT)) (b6 (b3 q2s (E (E pO))) (J (Z (N (G qT)) A6) a4) (H (E p4))) (c0 qB (c4 4032 (O (E qT)) (b6 (b3 q2s (H (E pO))) (J (Z (N (F qT)) Cd) a4) (G (H p4))) (c0 (O rR) (c4 63 (O uM) (b6 (b3 q2s (G (H pO))) (J Cy a4) (F (H p4))) (c0 (N (E pI)) (b6 (b3 q2s (F (H pO))) (J (b8 3071 J4) (J (b8 3071 J5) (J Ce (J Sz a4)))) oB)))))))))
lemma Uz:U kp dp 6:=Z (O (G tF)) v8
lemma oC:a5 ip sx si gv ix 0x22922 9 [63,fv,fp,fm] Pn dp=AB:=by decide +kernel
set_option maxHeartbeats 0 in
lemma eC:a5 jg yf we js ib 0x924862 9 [ft,fp] In dn=AB:=by decide +kernel
lemma Va:U jg dn 9:=i9 (c4 ft sP (b6 (b3 uS (H (G pP))) (J Sh a4) (H (G p5))) (c0 pE (c4 fp qI (b6 (b3 uS (G (F pP))) (J (d0 oS Cv) a4) (G (F p5))) (c0 (O (E qL)) (b6 (b3 uS (F (F pP))) (J Q6 (J T5 (J T7 (J F2 a4)))) eC)))))
lemma Cg:U gz ds 10:=d8 (b3 uZ (E (F pP))) (J Bo (J R6 (J R8 (J (Z (O (H tF)) Va) a4)))) (F (F p5))
abbrev Jj:=l8 c7 jr Pq ds
abbrev nC:=y4 c7 jr lw fz gk
abbrev oH:List i2:=[⟨0,Nat.sub 0x8e39249a79668e38e3 (f8 Jj),Jj⟩]
set_option maxHeartbeats 0 in
lemma oD:oH.all (nC 14)=AB:=by decide +kernel
lemma S4:U ie dz 11:=Z (N (H tF)) R9
lemma Vb:U wd ff 10:=Z (N (G sM)) P2
lemma Vc:U nf ew 9:=Z (N (G tG)) I3
lemma S5:U vk dy 8:=Z (N (F tG)) C2
lemma Vd:U vs en 8:=Z (O (E tG)) Az
set_option maxHeartbeats 0 in
lemma oE:a5 rg 8473730 5906740 fx it 0x8a4961861 10 [] Ps en=AB:=by decide +kernel
lemma Ch:U rg en 10:=d8 (O (E tE)) (J (d0 (O (G sN)) S5) (J Vd (J (Z (N (E tG)) Vd) (J (d0 (O (G sN)) Bj) (J (Z (O (H tG)) Z7) (J (Z (N (H tG)) (d8 (N (F tE)) (J Z7 a4) (E (F p5)))) a4)))))) oE
lemma Ve:U gh ev 10:=Z (O (F sN)) Ch
lemma Vf:U ni ef 9:=Z (N (E sN)) I3
lemma Vg:U nm es 9:=Z (N (H sN)) I3
lemma Vh:U 13048945 dr 7:=Z (N (G sF)) R8
lemma Vi:U kk du 7:=d8 (N (E tE)) a4 (G (H p5))
lemma Vj:U pl dr 7:=Z (O (F sF)) Vi
lemma Vk:U tq dr 10:=d8 (N (H tE)) (J (b8 4093 R4) (J Ts (J Tt (J Vh (J (Z (N (F sF)) Vj) (J Vj (J C1 (J (d8 (O (H tE)) (J (b8 4093 R4) (J Tr (J S6 a4))) (F (H p5))) a4)))))))) (E (H p5))
set_option maxHeartbeats 0 in
lemma oG:a5 gu rz ra fx ix 0x21921 9 [63,ft,fp,fm] Qf du=AB:=by decide +kernel
lemma Cj:U gu du 9:=i9 (c4 63 (O (G mK)) (b6 (b3 qM (F (H pP))) (J (Z (N (H sF)) Cd) a4) (H (H p5))) (c0 (N (G mK)) (c4 fp (O (H pY)) (l9 [63] (d0 uV Ay)) (c0 (N (H pY)) (c4 ft (O (E pY)) (b6 (b3 qM (E (H pP))) (J (Z (O (G pY)) Cd) a4) (G (G p6))) (c0 (N (E pY)) (c4 fm (O (F pY)) (b6 (b3 qM (H (H pP))) (J Az a4) (F (G p6))) (c0 (N (F pY)) (b6 (b3 qM (G (G pQ))) (J Vi (J P6 (J (Z (N (G pY)) Wq) a4))) oG)))))))))
lemma Vm:U lf dr 9:=Z (O (F mK)) Cj
abbrev cU:=l8 ig me Fe dr
abbrev cX:=y4 ig me mt gf gk
abbrev Z0:=s9 gf gk 0x8e39689659238a28a5 13 [fq,fs,fr,fw,fo] ig cU
abbrev Y9:=Z0.flatMap (fun s=>t1 ig gf gk 12 (AB,s))
abbrev Y6:=Y1 ig me mt gf gk 12
set_option maxHeartbeats 0 in
lemma bO:(Y9.take 10).all (Y6)=AB:=by decide +kernel
set_option maxHeartbeats 0 in
lemma bP:(Y9.drop 10).all (Y6)=AB:=by decide +kernel
lemma cQ:Y9.all (Y6)=AB:=Cx bO bP
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma dG:Z0.all (cX 13)=AB:=U5 ig me mt gf gk 10 Z0 (by decide +kernel) cQ
lemma Z3:U jz dv 9:=Z (N (E sG)) Cf
lemma Je:U zm du 7:=Z (N (H sG)) R7
lemma Z4:U km dv 8:=Z (N (E tH)) (i9 (c4 fq (O (E tH)) (b6 (b3 vG (E (G pQ))) (J (d0 (O (G tH)) Je) a4) (F (F p6))) (c0 sJ (c4 fo (N (F tH)) (b6 (b3 vG (H (G pQ))) (J (d0 mR Qv) a4) (E (F p6))) (c0 (O (E lM)) (c4 fr (N (G tH)) (b6 (b3 vG (G (F pQ))) (J (d0 uU K6) a4) (H (F p6))) (c0 (O (F tH)) (b6 (b3 vG (F (F pQ))) (J K5 (J (b8 4079 Bs) a4)) (G (E p6))))))))))
set_option maxHeartbeats 0 in
lemma dH:a5 gm li lg fx ib 0x9248a2 9 [63,4032,fp,fm] Fi dq=AB:=by decide +kernel
lemma It:U gz dx 10:=d8 (b3 uZ (E (E pQ))) (J Sx a4) (G (H p6))
set_option maxHeartbeats 0 in
lemma dI:a5 gz tg sg fy it 0x861961922 10 [63,ft,fv,fp,fm] Fl dv=AB:=by decide +kernel
abbrev Ey:=l8 c7 jr Fn dv
abbrev cY:=y4 c7 jr lw fz gk
abbrev eD:List i2:=[⟨0,Nat.sub 0x8a4966966924963967 (f8 Ey),Ey⟩]
set_option maxHeartbeats 0 in
lemma dJ:eD.all (cY 14)=AB:=by decide +kernel
lemma Iu:U rr dn 8:=d8 (N (H tI)) (J Ae (J (b8 3583 E6) a4)) (G (E p7))
lemma Iv:U zj dy 8:=Z (O (H tJ)) Iu
lemma Iw:d4 rg 8:=d6 (Z (N (G tK)) (c6 Bf))
lemma Z5:d4 jz 8:=d6 (Z (O (F tK)) (c6 Iw))
lemma Ix:d4 zp 8:=d6 (Z (O (E tK)) (c6 (d6 (Z (N (F tK)) (c6 Z5)))))
lemma Iy:d4 la 8:=d6 (Z (N (E tK)) (c6 Ix))
set_option maxHeartbeats 0 in
lemma dK:a5 iw uu ux fy kg 0x865961864923 10 [63,ft,fv,fp] Gc dn=AB:=by decide +kernel
lemma Iz:U iw dn 10:=i9 (c4 ft sP (b6 (b3 vH (G (F pR))) (J (Z (O (G tK)) Sq) a4) (F (E p7))) (c0 pE (c4 fv (O (F mJ)) (l9 [ft] (d0 vB (d8 (b3 vH (F (F pR))) (J R2 (J J6 a4)) (E (E p7))))) (c0 qB (c4 fp qI (b6 (b3 vH (E (F pR))) (J A6 a4) (H (E p7))) (c0 (N (H tK)) (c4 63 qW (l9 [ft,fv,fp] (d0 (N (G qL)) (d8 (b3 vH (H (F pR))) (J Cb (J Ss a4)) (G (H p7))))) (c0 (O (H tK)) (b6 (b3 vH (G (E pR))) (J (b8 3583 Ux) (J (b8 3583 E6) (J (b8 3583 Ao) (J (b8 3583 (d6 (Z (N (H sE)) (c6 Aq)))) (J (b8 3583 Iy) (J Ae (J K1 (J Iu a4)))))))) dK)))))))))
lemma Jb:d4 xx 3:=d6 (Z (N (F tL)) (c6 Th))
abbrev cV:=l8 ia mg Ge dy
abbrev cZ:=y4 ia mg lx gc gk
abbrev Z1:=s9 gc gk 0xa699249a8a268a4924 13 [63,4032,ft,fv,fp,fm] ia cV
abbrev t7:=Z1.flatMap (fun s=>t1 ia gc gk 12 (AB,s))
abbrev t5:=Y1 ia mg lx gc gk 12
set_option maxHeartbeats 0 in
lemma bQ:(t7.take 2).all (t5)=AB:=by decide +kernel
set_option maxHeartbeats 0 in
lemma bS:((t7.drop 2).take 3).all (t5)=AB:=by decide +kernel
set_option maxHeartbeats 0 in
lemma bT:((t7.drop 5).take 1).all (t5)=AB:=by decide +kernel
set_option maxHeartbeats 0 in
lemma bU:((t7.drop 6).take 3).all (t5)=AB:=by decide +kernel
set_option maxHeartbeats 0 in
lemma bV:((t7.drop 9).take 2).all (t5)=AB:=by decide +kernel
set_option maxHeartbeats 0 in
lemma bW:((t7.drop 11).take 1).all (t5)=AB:=by decide +kernel
set_option maxHeartbeats 0 in
lemma bX:((t7.drop 12).take 4).all (t5)=AB:=by decide +kernel
set_option maxHeartbeats 0 in
lemma bY:((t7.drop 16).take 4).all (t5)=AB:=by decide +kernel
set_option maxHeartbeats 0 in
lemma bZ:((t7.drop 20).take 1).all (t5)=AB:=by decide +kernel
set_option maxHeartbeats 0 in
lemma cA:((t7.drop 21).take 3).all (t5)=AB:=by decide +kernel
set_option maxHeartbeats 0 in
lemma bC:((t7.drop 24).take 6).all (t5)=AB:=by decide +kernel
set_option maxHeartbeats 0 in
lemma bD:(t7.drop 30).all (t5)=AB:=by decide +kernel
lemma cR:t7.all (t5)=AB:=Cx bQ (n5 bS (n5 bT (n5 bU (n5 bV (n5 bW (n5 bX (n5 bY (n5 bZ (n5 cA (n5 bC bD))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma dL:Z1.all (cZ 13)=AB:=U5 ia mg lx gc gk 10 Z1 (by decide +kernel) cR
lemma Jc:d4 wp 10:=d6 (Z (O (H tM)) (c6 Uy))
abbrev Ez:=l8 c7 jr Gh dn
abbrev dB:=y4 c7 jr lw fz gw
abbrev eE:List i2:=[⟨0,Nat.sub 0x23963925 (f8 Ez),Ez⟩]
set_option maxHeartbeats 0 in
lemma dM:eE.all (dB 14)=AB:=by decide +kernel
abbrev Fa:=l8 c7 jr Gi dq
abbrev dC:=y4 c7 jr lw fz kg
abbrev eF:List i2:=[⟨0,Nat.sub 0xa249258e4925 (f8 Fa),Fa⟩]
lemma dN:eF.all (dC 14)=AB:=by decide +kernel
lemma Jd:U lf du 9:=Z (N (G tN)) Z3
lemma Jf:U zk dr 7:=Z (O (G tO)) Ci
set_option maxHeartbeats 0 in
lemma dP:a5 zf 813796480 174727680 gb ib 0x8618e3 9 [] Gl ef=AB:=by decide +kernel
lemma Jg:U zi du 7:=Z (O (E tO)) Jf
set_option maxHeartbeats 0 in
lemma dQ:a5 ik ry ph fy gw 0x218a58a4 10 [63,ft,fp,fm] Gq du=AB:=by decide +kernel
abbrev Fb:=l8 c7 jr Gr du
abbrev dD:=y4 c7 jr lw fz gk
abbrev eG:List i2:=[⟨0,Nat.sub 0xa239a49649269668e3 (f8 Fb),Fb⟩]
set_option maxHeartbeats 0 in
lemma dR:eG.all (dD 14)=AB:=by decide +kernel
set_option maxHeartbeats 0 in
lemma dS:a5 xi 2701138115 35467173920 ky gw 0x24861921 9 [] Gu ek=AB:=by decide +kernel
set_option maxHeartbeats 0 in
lemma dT:a5 jc vg vh fu mj 0x25965924921 10 [fq,fs,fr,fw,fo] Gy dt=AB:=by decide +kernel
set_option maxHeartbeats 0 in
lemma dU:a5 gp lm kn ga gk 0x8a28a29249658a5965 11 [63,4032,ft,fv,fm,fq,fs,gn,fw,fo] Hk a3=AB:=by decide +kernel
lemma lE:V gp a3 11 []:=c4 63 uH (b6 (b3 oP (E (E pS))) (J (Z (N (E tP)) (i9 (c4 fr (O (E mJ)) (l9 [] (d0 (N (F tQ)) (d8 (b3 mL (G (F pS))) (J Ut a4) (G (E p8))))) (c0 (O (E tP)) (c4 fo (O (G oQ)) (l9 [fr] (d0 (O (E tQ)) (d8 (b3 mL (F (F pS))) (J By a4) (F (E p8))))) (c0 (N (F tP)) (c4 fq (O (E oQ)) (b6 (b3 mL (E (F pS))) (J (Z (O (H tQ)) (d8 (O (H tR)) (J (d0 vC S6) (J (d0 mT Ud) (J (Z (N (E tQ)) (Z (N (E tL)) (d8 (O (G tR)) (J (d0 sL J8) (J (d0 sL B7) a4)) (F (H p7))))) (J (d0 vC Jh) (J (d0 mT P3) a4))))) dS)) a4) (E (E p8))) (c0 (O (F tP)) (c4 fs (O (H mJ)) (l9 [fq,fr,fo] (d0 (N (H tQ)) (d8 (b3 mL (H (F pS))) (J Sr a4) (H (E p8))))) (c0 (N (G tP)) (c4 fw (O uY) (b6 (b3 mL (G (E pS))) (J Cy a4) (G (H p8))) (c0 (O (G tP)) (b6 (b3 mL (F (E pS))) (J (b8 4094 Bf) (J (b8 4094 B8) (J (b8 4094 E6) (J (b8 4094 C0) (J Z6 (J P8 (J So a4))))))) dT))))))))))))) a4) (F (H p8))) (c0 (N (G mK)) (c4 4032 qK (b6 (b3 oP (H (E pS))) (J Vk (J (d8 (N (H tR)) (J Vm a4) (E (H p8))) a4)) (H (H p8))) (c0 (N (F tS)) (c4 ft tV (b6 (b3 oP (G (H pS))) (J (Z (O (H tP)) Q3) (J To a4)) (O (G A4))) (c0 (O (F tS)) (c4 fv (N rR) (b6 (b3 oP (F (H pS))) (J R2 (J Cu a4)) (N (G A4))) (c0 (N (G tS)) (c4 fq lO (b6 (b3 oP (E (H pS))) (J Jd a4) (O (F A4))) (c0 (O (G tS)) (c4 fw pB (b6 (b3 oP (H (H pS))) (J Z3 a4) (N (F A4))) (c0 (N (H tT)) (c4 fm rH (b6 (b3 oP (G E2)) (J (Z (N (H tP)) Iz) a4) (O (E A4))) (c0 (O (H tT)) (c4 gn (N (H qR)) (b6 (b3 oP (O (F E2))) (J S5 a4) (N (E A4))) (c0 (N (E tT)) (c4 fo pC (b6 (b3 oP (N (F E2))) (J (Z (O (G tT)) Ca) a4) (O (H A4))) (c0 (O (E tT)) (c4 fs oU (b6 (b3 oP (E E2)) (J Tn a4) (N (H A4))) (c0 (N (F tT)) (b6 (b3 oP (O (H E2))) (J (c6 Uw) (J (c6 Td) (J (c6 E7) (J (c6 As) (J (c6 T3) (J (c6 B8) (J (c6 Bb) (J (c6 (d6 (Z (N (G tT)) (c6 J7)))) (J (c6 Iw) (J (c6 (d6 (Z (O (F tT)) (c6 Z5)))) (J (c6 Z5) (J (c6 Ar) a4)))))))))))) dU))))))))))))))))))))
abbrev Fc:=l8 c7 jr Hl (B 4095)
abbrev dE:=y4 c7 jr lw fz ji
abbrev Z2:List i2:=[⟨0,Nat.sub tk (f8 Fc),Fc⟩]
abbrev t8:=Z2.flatMap (fun s=>t1 c7 fz ji 13 (AB,s))
abbrev t6:=Y1 c7 jr lw fz ji 13
set_option maxHeartbeats 0 in
lemma cB:(t8.take 5).all (t6)=AB:=by decide +kernel
set_option maxHeartbeats 0 in
lemma cC:((t8.drop 5).take 4).all (t6)=AB:=by decide +kernel
set_option maxHeartbeats 0 in
lemma cD:((t8.drop 9).take 2).all (t6)=AB:=by decide +kernel
set_option maxHeartbeats 0 in
lemma cE:((t8.drop 11).take 6).all (t6)=AB:=by decide +kernel
set_option maxHeartbeats 0 in
lemma cF:((t8.drop 17).take 1).all (t6)=AB:=by decide +kernel
set_option maxHeartbeats 0 in
lemma cG:((t8.drop 18).take 1).all (t6)=AB:=by decide +kernel
set_option maxHeartbeats 0 in
lemma cH:((t8.drop 19).take 6).all (t6)=AB:=by decide +kernel
set_option maxHeartbeats 0 in
lemma cI:((t8.drop 25).take 2).all (t6)=AB:=by decide +kernel
set_option maxHeartbeats 0 in
lemma cJ:((t8.drop 27).take 3).all (t6)=AB:=by decide +kernel
set_option maxHeartbeats 0 in
lemma cK:((t8.drop 30).take 5).all (t6)=AB:=by decide +kernel
set_option maxHeartbeats 0 in
lemma bE:((t8.drop 35).take 22).all (t6)=AB:=by decide +kernel
set_option maxHeartbeats 0 in
lemma bF:(t8.drop 57).all (t6)=AB:=by decide +kernel
lemma cS:t8.all (t6)=AB:=Cx cB (n5 cC (n5 cD (n5 cE (n5 cF (n5 cG (n5 cH (n5 cI (n5 cJ (n5 cK (n5 bE bF))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma dV:Z2.all (dE 14)=AB:=U5 c7 jr lw fz ji 11 Z2 (by decide +kernel) cS
abbrev aT:List ℕ:=[3070,3838,3582,2046,3966,4030,4094,3063,3831,3575,2039,3959,4023,4087,3067,3835,3579,2043,3963,4027,4091,3055,3823,3567,2031,3951,4015,4079,3039,3807,3551,2015,3935,3999,4063,3069,3837,3581,2045,3965,4029,4093,3071,3839,3583,2047,3967,4031,4095]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma aX:d5 c7 g4 lw fz 0 0 14 []=AB:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Zs:(s9 fz 0 0 14 [] c7 (l8 c7 g4 [] a3)).all (fun s=>aT.any (fun m=>s.ws.map I.tt==B m))=AB:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Zw:d4 c7 14:=Zu aX g7 Zs (J (g9 g7 h7 (O (E pT)) Qp) (J (g9 g7 h7 (O (E qJ)) P2) (J (g9 g7 h7 (O (H qJ)) Qs) (J (g9 g7 h7 (O (G qF)) Qt) (J (g9 g7 h7 (O (E pF)) Rb) (J (g9 g7 h7 (N (E qX)) I3) (J (g9 g7 h7 (O (H oQ)) (i9 (c4 fq (O (E oQ)) (b6 (b3 uK (H (E pD))) (J I3 a4) (F (F q0))) (c0 sJ sU)))) (J (g9 g7 h7 (O (G rA)) Su) (J (g9 g7 h7 (N (G rA)) I1) (J (g9 g7 h7 (N (G rX)) (d0 vB Bh)) (J (g9 g7 h7 (N (F rX)) Bi) (J (g9 g7 h7 (O (E rX)) (d0 sK Bh)) (J (g9 g7 h7 (N (E rX)) Sw) (J (g9 g7 h7 (O (H rX)) Bh) (J (g9 g7 h7 (O (G rB)) Tj) (J (g9 g7 h7 (N (G rC)) Tl) (J (g9 g7 h7 (O (H rZ)) (d0 (N (F sH)) Tu)) (J (g9 g7 h7 (O (G tW)) (Z (N (H rZ)) Ba)) (J (g9 g7 h7 (N (G sA)) (d0 (O (F sA)) R9)) (J (g9 g7 h7 (N (F sA)) P9) (J (g9 g7 h7 (O (E sA)) (d8 (O (F tD)) (J Tu a4) (H (G q2)))) (J (g9 g7 h7 (N (E rD)) (d8 (O (E tD)) (J (d0 vI Bn) (J (d0 oT Ty) (J Tz (J (d0 oT R6) (J (d0 oT T4) (J (d0 oT Bo) (J (Z (O (G rD)) F3) (J (d8 (N (F tD)) (J (d0 vI (Z (N (G rD)) Sl)) (J (d0 oT Ty) (J (d0 vI Bn) (J (d0 oT T1) (J (Z (O (F rD)) T2) a4))))) (G (F q2))) a4)))))))) (F (F q2)))) (J (g9 g7 h7 (N (H rD)) Ua) (J (g9 g7 h7 (O (G pK)) (d8 (b3 sO (H (F pJ))) (J A6 (J J0 (J Cq (J (d0 oS P1) a4)))) (E (F q2)))) (J (g9 g7 h7 (O (F pK)) (Z (N (G pK)) Bi)) (J (g9 g7 h7 (N (F pK)) (d0 uL R9)) (J (g9 g7 h7 (O (G sB)) (Z (N (H pK)) Bp)) (J (C4 (b3 uN (H (F pP))) (J (b8 4079 Bu) (J (b8 4079 S2) (J (b8 4079 S3) (J (b8 4079 Uy) (J Sm (J (b8 4079 Cc) (J Ax (J T4 (J Ay (J (Z (O (H qT)) Cf) (J (d8 (O (F tE)) (J (Z (N (E tF)) (i9 (c4 fm (N (H pN)) (b6 (b3 rK (E (H pO))) (J Qu a4) (E (H p4))) (c0 tZ (c4 fp (N oV) (b6 (b3 rK (H (H pO))) (J (d0 (N (H qT)) Sf) (J (d0 uL P4) (J (d0 uL v8) (J (d0 (N (H qT)) P1) a4)))) (H (H p4))) (c0 (O (E oW)) (c4 fv (N (H pI)) (b6 (b3 rK (G (G pP))) (J (d0 mS v8) (J (d0 mS Uz) (J (d0 sK (Z (N (G tF)) Q4)) a4))) (G (G p5))) (c0 (O (E tF)) (c4 63 uX (b6 (b3 rK (F (G pP))) (J (Z (O (F tF)) Ti) a4) (F (G p5))) (c0 (N (F tF)) (b6 (b3 rK (E (G pP))) (J v8 (J Wi (J Uz a4))) oC))))))))))) a4) (E (G p5))) (J Cg a4)))))))))))) oD) (J (g9 g7 h7 (O (G sM)) (d0 vD S4)) (J (g9 g7 h7 (O (F sM)) Vb) (J (g9 g7 h7 (N (F sM)) (d0 (O (E qY)) S4)) (J (g9 g7 h7 (O (E sM)) (d0 (N (E sM)) S4)) (J (g9 g7 h7 (O (H sM)) Ra) (J (g9 g7 h7 (N (H sM)) Ba) (J (g9 g7 h7 (O (G tG)) S4) (J (g9 g7 h7 (O (F tG)) Vc) (J (g9 g7 h7 (N (G sN)) Ch) (J (g9 g7 h7 (N (F sN)) Ve) (J (g9 g7 h7 (O (E sN)) Bp) (J (g9 g7 h7 (O (H sN)) Vf) (J (g9 g7 h7 (O (G sF)) Vg) (J (g9 g7 h7 (O (E sG)) (i9 (c4 fw (N (F sG)) (b6 (b3 uO (G (E pP))) (J Vc a4) (H (F p5))) (c0 (N (G qP)) (c4 fr (N (G sG)) (b6 (b3 uO (F (E pP))) (J Ve a4) (G (E p5))) (c0 (O (F sG)) (c4 fs (N (H mK)) (b6 (b3 uO (E (E pP))) (J Vf a4) (F (E p5))) (c0 (O (G sG)) (c4 fq (N (G pX)) (b6 (b3 uO (H (E pP))) (J Vg a4) (E (E p5))) (c0 (O (H mK)) (c4 fo (O (E mK)) (b6 (b3 uO (G (H pP))) (J Bp a4) (H (E p5))) (c0 (N (E mK)) (b6 (b3 uO (F (G pQ))) (J Vh (J Vk (J (b8 4093 Bu) (J (b8 4093 S3) (J Rs (J (b8 4093 R5) (J (b8 4093 I7) (J S6 (J (Z (O (E sF)) Z6) (J (Z (N (E sF)) Vl) (J (Z (O (H sF)) Va) (J (Z (N (F mK)) Vm) a4)))))))))))) dG))))))))))))) (J (C4 (b3 uN (F (H pQ))) (J Z8 (J (b8 3071 Bw) (J (b8 3071 S2) (J (b8 3071 S1) (J Cf (J Z3 (J S0 (J Bq (J (Z (O (H sG)) T5) (J (Z (O (H tH)) Z4) (J (Z (N (E tU)) (i9 (c4 4032 (O (G rE)) (b6 (b3 rJ (E (F pQ))) (J Vn a4) (F (E p6))) (c0 mP (c4 fm (O (E tU)) (l9 [4032] (d0 (N (E sM)) Bz)) (c0 (O (G qG)) (c4 fp (O (F tU)) (b6 (b3 rJ (H (F pQ))) (J B6 a4) (E (E p6))) (c0 (N (F tU)) (c4 63 (O (G tU)) (b6 (b3 rJ (G (E pQ))) (J (Z (N (H tH)) J0) a4) (H (E p6))) (c0 (N (G tU)) (b6 (b3 rJ (F (E pQ))) (J Aw (J K2 (J P3 (J Ud a4)))) dH))))))))))) (J (d8 (N (F tI)) (J (i9 (c4 ft (N uM) (l9 [] (d0 vE (Z (O (H tU)) Cg))) (c0 pE (c4 fv (N (E qT)) (l9 [ft] (d0 (N (H tU)) It)) (c0 qB (c4 fm (O (G qR)) (l9 [ft,fv] (d0 vD (Z (O (G tJ)) It))) (c0 (N (G mJ)) (c4 fp (N (E oR)) (l9 [ft,fv,fm] (d0 oT Cg)) (c0 (O (E tJ)) (c4 63 (O uM) (b6 (b3 uZ (H (E pQ))) (J Qk a4) (F (H p6))) (c0 (N (F tJ)) (b6 (b3 uZ (G (H pQ))) (J (b8 3071 I6) (J (b8 3071 Ak) (J Z4 (J Bn (J (Z (N (G tJ)) Uh) (J (Z (O (F tJ)) Z4) a4)))))) dI)))))))))))) a4) (E (H p6))) a4)))))))))))) dJ) (J (g9 g7 h7 (N (E tM)) (i9 (c4 ft (O (E tM)) (b6 (b3 uE (E (H pQ))) (J (d8 (O (E tI)) (J (Z (N (E tJ)) Tl) a4) (H (H p6))) a4) (G (G p7))) (c0 pE (c4 fv (N (F tM)) (b6 (b3 uE (H (H pQ))) (J (d8 (N (E tI)) (J I1 a4) (F (G p7))) a4) (E (G p7))) (c0 qB (c4 4032 (O (F tM)) (b6 (b3 uE (G (G pR))) (J (d8 (O (H tI)) (J Ch a4) (H (G p7))) a4) (G (F p7))) (c0 (O rR) (c4 fm (N (G tM)) (b6 (b3 uE (F (G pR))) (J Vb a4) (F (F p7))) (c0 (O (G q2o)) (c4 fp (O (F oR)) (b6 (b3 uE (E (G pR))) (J Ua a4) (E (F p7))) (c0 (O (G tM)) (c4 63 (O (H tL)) (b6 (b3 uE (H (G pR))) (J P2 a4) (H (F p7))) (c0 (N (H tL)) (b6 (b3 uE (F (E pR))) (J Iv (J S5 (J (Z (N (H tJ)) S5) (J (Z (O (G tL)) Iz) (J (Z (N (G tL)) (d8 (N (G tI)) a4 (H (G p6)))) (J Bj (J Cp (J (b8 3839 Ja) (J (Z (O (F tL)) Iv) (J (b8 3839 Bx) (J (b8 3839 (d6 (Z (O (E tL)) (c6 Jb)))) (J (b8 3839 Jb) a4)))))))))))) dL))))))))))))))) (J (C4 (b3 uN (H (E pR))) (J C2 (J Q9 (J (b8 3583 Jc) (J Uu (J (d8 (b3 uQ (E (E pR))) (J (d8 (N (G tR)) (J Q7 (J Si (J Rk (J Bv (J Rj a4))))) (E (H p7))) a4) (H (H p7))) a4))))) dM) (J (C4 (b3 uN (G (H pR))) (J Af (J By (J Uq (J (b8 2047 Jc) (J Ca (J R1 (J (Z (N (H tM)) R1) (J (b8 2047 S7) a4)))))))) dN) (J (g9 g7 h7 (O (G tN)) R9) (J (C4 (b3 uN (H (G pS))) (J (b8 4031 S2) (J (b8 4031 S3) (J (b8 4031 Al) (J Br (J (b8 4031 Q1) (J Cj (J Jd (J (b8 4031 R5) (J (Z (O (F tN)) Cj) (J (Z (N (F tN)) Tq) (J (i9 (c4 ft (O (E pY)) (b6 (b3 uQ (E (H pR))) (J (Z (O (H tN)) (d8 (b3 vG (F (H pR))) (J (d0 uD Ci) (J (d0 uD (Z (O (E tN)) Ct)) (J (Z (N (E tN)) T2) (J (d0 vF Je) a4)))) (G (G p8)))) a4) (F (G p8))) (c0 pE (c4 63 (O (G mK)) (b6 (b3 uQ (H (H pR))) (J (Z (O (F tO)) (d8 (O (F tR)) (J (b8 3965 Bs) (J (b8 3965 B9) (J (Z (N (H tN)) Tk) (J (d0 (N (G tO)) Jf) a4)))) dP)) a4) (E (G p8))) (c0 (O (G tQ)) (c4 fp (O (H pY)) (b6 (b3 uQ (G (G pS))) (J (Z (N (F tO)) (d8 (N (F tR)) (J Qy a4) (H (G p8)))) a4) (G (F p8))) (c0 (N (H tO)) (c4 fm (O (F pY)) (b6 (b3 uQ (F (G pS))) (J Sv a4) (F (F p8))) (c0 (N (F pY)) (b6 (b3 uQ (E (G pS))) (J (b8 4031 J1) (J (Z (N (E tO)) Jg) (J P7 (J Jg (J (Z (O (H tO)) (d8 (O (G tI)) (J Q2 (J (b8 3967 J2) (J B7 a4))) (E (G p6)))) a4))))) dQ)))))))))) (J (b8 4031 E7) a4)))))))))))) dR) (J (C4 (b3 uN (N (H E2))) (J (b8 4095 I6) (J (b8 4095 I4) (J (b8 4095 Rt) (J (b8 4095 Bm) (J (b8 4095 R5) (J (b8 4095 S1) (J (b8 4095 Bw) (J (b8 4095 As) (J (b8 4095 (d6 (Z (N (G tQ)) (c6 Cc)))) (J (b8 4095 Cc) (J (b8 4095 Iy) (J (b8 4095 Ix) (J (b8 4095 (d6 (i9 (c4 fv (N rR) (b6 (O (E tR)) (J Tc a4) (E (F p8))) (c0 (O (F tQ)) (b6 (N (E tR)) (J (c6 E5) a4) (H (F p8)))))))) (J (b8 4095 Bu) (J (b8 4095 S3) (J (b8 4095 S2) (J (b8 4095 (d6 (i9 lE))) (J (b8 4095 (d6 (Z (O (E tS)) (c6 (q3 (N (E tB)) (J S8 a4) (O (N (G v6)))))))) (J (b8 4095 Um) (J (b8 4095 (d6 (Z (N (E tS)) (c6 (q3 (O (F tI)) (J x5 (J x0 a4)) (G (F p6))))))) (J (b8 4095 I9) (J (b8 4095 (d6 (Z (O (H tS)) (c6 E5)))) (J (b8 4095 Ul) (J (b8 4095 J4) (J (b8 4095 (d6 (Z (N (H tS)) (c6 Ji)))) a4))))))))))))))))))))))))) dV) a4)))))))))))))))))))))))))))))))))))))))))))))))))
theorem refute_core (C:Circuit) (hF:∀ g ∈ C.gates,Y2 g)
  (hN:PEqualNP.NotBracket.notCount C ≤ 1) (hs:C.size ≤ 14)
  (hrep:PEqualNP.Represents.Represents (fun (u:Fin 6) (v:Fin 6)=>(11568012483:ℕ).testBit (6*u.val+v.val)) C):False:=by
 have hinv:∀ i,j9 c7 (Ck c7) (g5 y3 i):=by
  intro i;by_cases h:i < 12
  . have hm:=List.all_eq_true.mp aZ i (List.mem_range.mpr h)
    simp only [Bool.or_eq_true,Nat.beq_eq,List.contains_iff_mem] at hm
    rcases hm with (h0 | h1) | hmem
    . exact Or.inl h0
    . exact Or.inr (Or.inl h1)
    . by_cases hx0:g5 y3 i=0
      . exact Or.inl hx0
      . by_cases hx1:g5 y3 i=c7
        . exact Or.inr (Or.inl hx1)
        . obtain ⟨u,hu,heq⟩:=List.mem_map.mp hmem
          exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u,hu,heq⟩),hx0,hx1⟩))
  . exact Or.inl (aA Ev (Nat.le_of_not_lt h))
 have hfin:g5 (H5 C.gates y3) C.output=g4:=by
  rw [← aY,g5,aG,List.map_map]
  congr 1;unfold y3;rw [List.map_map]
  apply List.map_congr_left;intro p _;exact hrep p.1 p.2
 have hb:=N1 (nu2:=1) (aH C.gates hF F9.1 F9.2.1 12 y3 (Ck c7) Ev cO hinv C.output hfin) hs (by rw [Xc];exact hN)
 rw [← F9.2.2] at hb
 exact Zw hb
end CircP
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity in
theorem dF (C:Circuit) (hf:FanInTwo C)
  (_:NestedCover.ReadsBack 12 C)
  (hn:PEqualNP.NotBracket.notCount C ≤ 1)
  (hr:PEqualNP.Represents.Represents (fun (u v:Fin 6) =>
   (11568012483:ℕ).testBit (6*u.val+v.val)) C):15 ≤ C.size:=by
 by_contra h
 exact PEqualNP.Outside.V_meta_124897__k15_aux.refute_core C
  (fun g hg=>⟨(hf g hg).1,(hf g hg).2⟩) hn (by omega) hr
def Y4:PEqualNP.CircuitLowerBounds.Circuit:=⟨[⟨.or,[1,9]⟩,⟨.or,[5,10]⟩,⟨.or,[2,7]⟩,⟨.or,[8,12]⟩,⟨.or,[6,14]⟩,⟨.or,[0,15]⟩,⟨.or,[4,12]⟩,⟨.or,[6,13]⟩,⟨.or,[14,18]⟩,⟨.and,[19,20]⟩,⟨.and,[16,17]⟩,⟨.or,[21,22]⟩,⟨.or,[3,18]⟩,⟨.and,[11,24]⟩,⟨.or,[23,25]⟩],26⟩
theorem cW:PEqualNP.MetaComplexity.FanInTwo Y4:=by
 intro g hg
 simp only [Y4,List.mem_cons,List.not_mem_nil,or_false] at hg
 rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
end
end PEqualNP.Outside.V_meta_124897__k15_aux
open PEqualNP.Outside.V_meta_124897__k15_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_124897__k15 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 11568012483 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.NotBracket.notCount C ≤ 1 →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 11568012483 (6 * i.val + j.val)) C →
  15 ≤ C.size) := by
  refine ⟨⟨Y4, cW, ?_, ?_, ?_, ?_⟩, fun C hb hrb hn hr => dF C hb hrb hn hr⟩
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · unfold PEqualNP.NotBracket.notCount
    decide +kernel
  · decide +kernel
  · unfold PEqualNP.Represents.Represents
    decide +kernel
