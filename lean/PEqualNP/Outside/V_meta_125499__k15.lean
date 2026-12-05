import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexityLgpMono
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents
/-
SPDX-License-Identifier: Apache-2.0
Adapted from PEqualNP PRs #141645 (Demi Plessas),#142044 (Junko Tambo),#142075 (Uwe Schwarz),#179279 (Sheep12358),and V_meta_125261_k14 (davidmacro),Apache-2.0.
-/
namespace PEqualNP.Outside.V_meta_125499__k15_aux
open Bool renaming rec → AA, noConfusion → BW, or_true → CD, and_true → CK
open Nat renaming land → AD, beq → AE, lor → AF, rec → AG, xor → AI, sub → AJ, succ → AK, ble → AP, shiftRight → AU, testBit_mod_two_pow → AY, testBit_div_two_pow → AZ, zero_lt_succ → BG, succ_lt_succ → BH, shiftRight_eq_div_pow → BJ, xor_assoc → BO, testBit_shiftRight → BR, and_zero → CA, xor_self → CB, le_succ_of_le → CF, add → CI
open List renaming append_nil → AH, length_append → AL, contains_cons → AM, rec → AN, length_reverse → AO, toFinset_cons → AQ, eq_nil_of_length_eq_zero → AR, range → AV, map_append → AW, reverse_nil → BA, contains_reverse → BC, contains_append → BE, mem_flatMap → BI, getD_cons_zero → BK, getD_cons_succ → BL, filter_sublist → BN, append_of_mem → BP, length → BQ, getElem?_eq_none → BS, map_reverse → BT, filter_cons → BU, perm_middle → BV, mem_append_left → BX, mem_map_of_mem → BZ, map_nil → CC, getElem?_map → CG, contains_nil → CH, any_eq_false → CJ
open Finset renaming insert_eq_of_mem → AS, disjoint_empty_right → AT, union_subset_union_right → AX, mem_image_of_mem → BB, filter_insert → BD, mem_union → BF, empty_subset → BM, insert_erase → BY, insert_comm → CE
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
lemma ap(x y i:ℕ):(x&&&y).testBit i=(x.testBit i&&y.testBit i):=Nat.testBit_and x y i
lemma ar(x y i:ℕ):(x|||y).testBit i=(x.testBit i||y.testBit i):=Nat.testBit_or x y i
lemma aw{x y:ℕ}(h:∀i,x.testBit i=y.testBit i):x=y:=Nat.eq_of_testBit_eq h
lemma ax(n i:ℕ):(2^n-1).testBit i=decide (i<n):=Nat.testBit_two_pow_sub_one n i
lemma ay(x y i:ℕ):(x^^^y).testBit i=xor (x.testBit i) (y.testBit i):=Nat.testBit_xor x y i
lemma az{α β:Type*}{f:α->β}{l:List α}{b:β}:b∈l.map f↔∃a∈l,f a=b:=List.mem_map
lemma bc{α:Type*}[DecidableEq α]{s:List α}{a:α}:a∈s.toFinset↔a∈s:=List.mem_toFinset
lemma bd{α:Type*}{a b:α}{l:List α}:a∈b::l↔a=b\/a∈l:=List.mem_cons
lemma be{α:Type*}(s t u:List α):s++t++u=s++(t++u):=List.append_assoc s t u
lemma bf{α:Type*}{a:α}{as:List α}:(a::as).reverse=as.reverse++[a]:=List.reverse_cons
lemma bg{α:Type*}{a:α}{l:List α}:(a::l).Nodup↔a∉l/\l.Nodup:=List.nodup_cons
lemma bh{α:Type*}{a:α}{as:List α}:(a::as).length=as.length+1:=rfl
lemma bj{α:Type*}[DecidableEq α]{a b:α}{s:Finset α}:a∈insert b s↔a=b\/a∈s:=Finset.mem_insert
lemma bk{α:Type*}{s:Finset α}{p:α->Prop}[DecidablePred p]{a:α}:a∈s.filter p↔a∈s/\p a:=Finset.mem_filter
lemma bl{α:Type*}{a b:α}:a∈({b}:Finset α)↔a=b:=Finset.mem_singleton
lemma bm(a b c:ℕ):a|||b|||c=a|||(b|||c):=Nat.or_assoc a b c
lemma bn(a b:ℕ):a|||b=b|||a:=Nat.or_comm a b
lemma bo(a b c:ℕ):a&&&b&&&c=a&&&(b&&&c):=Nat.and_assoc a b c
lemma bp(a b:ℕ):a&&&b=b&&&a:=Nat.and_comm a b
lemma br{α:Type*}{a:α}{s t:List α}:a∈s++t↔a∈s\/a∈t:=List.mem_append
lemma bs(b:Bool):(b||false)=b:=Bool.or_false b
lemma bt(b:Bool):(b&&false)=false:=Bool.and_false b
lemma bu{α:Type*}{l:List α}{p:α->Bool}:(l.all p=true)↔∀x∈l,p x=true:=List.all_eq_true
lemma bv{α:Type*}[BEq α][LawfulBEq α]{a:α}{l:List α}:l.contains a=true↔a∈l:=List.contains_iff_mem
lemma bw{α:Type*}[DecidableEq α]{a:α}{s:Finset α}(h:a∉s):(insert a s).card=s.card+1:=Finset.card_insert_of_notMem h
lemma bx{α:Type*}[DecidableEq α](s:Finset α){t:Finset α}{a:α}(h:a∈t):a∈s∪t:=Finset.mem_union_right s h
lemma bz{α:Type*}[DecidableEq α]{s:Finset α}(t:Finset α){a:α}(h:a∈s):a∈s∪t:=Finset.mem_union_left t h
lemma ca{α:Type*}{l:List α}{p:α->Bool}:l.any p=true↔∃x∈l,p x=true:=List.any_eq_true
lemma cb{α β:Type*}{f:α->β}{a:α}{l:List α}:(a::l).map f=f a::l.map f:=rfl
lemma cc{α:Type*}[DecidableEq α]{l:List α}(h:l.Nodup):l.toFinset.card=l.length:=List.toFinset_card_of_nodup h
lemma cd{α:Type*}{p:α->Bool}{l:List α}{a:α}:a∈l.filter p↔a∈l/\p a=true:=List.mem_filter
lemma ce{α β:Type*}(f:α->β){l:List α}:(l.map f).length=l.length:=List.length_map f
lemma cf{α:Type*}{l:List α}{n:ℕ}(h:n<l.length):l[n]∈l:=List.getElem_mem h
lemma cg{α:Type*}(a:α):({a}:Finset α).card=1:=Finset.card_singleton a
lemma ch{α:Type*}[DecidableEq α](a:α){s t:Finset α}(h:s⊆t):insert a s⊆insert a t:=Finset.insert_subset_insert a h
lemma ci{α:Type*}[DecidableEq α](s t:Finset α):(s∪t).card<=s.card+t.card:=Finset.card_union_le s t
lemma cj{α:Type*}[DecidableEq α](a:α)(s:Finset α):a∈insert a s:=Finset.mem_insert_self a s
lemma ck{α:Type*}{a:α}(y:α){l:List α}(h:a∈l):a∈y::l:=List.mem_cons_of_mem y h
lemma cl{α:Type*}{a:α}{as bs:List α}:(a::as)++bs=a::(as++bs):=rfl
lemma cm(b:Bool):((!b)=true)=(b=false):=Bool.not_eq_true' b
lemma cn{m n k:ℕ}(h:m<k*n):m/k<n:=Nat.div_lt_of_lt_mul h
lemma co(x:ℕ):x&&&x=x:=Nat.and_self x
lemma cp(n m:ℕ):n^(m+1)=n^m*n:=Nat.pow_succ n m
lemma cq(n m:ℕ):n*m=m*n:=Nat.mul_comm n m
lemma cr(i:ℕ):(0:ℕ).testBit i=false:=Nat.zero_testBit i
lemma ct{α:Type*}(l:List α):[]++l=l:=rfl
lemma cu{α:Type*}[DecidableEq α]{s1 s2:Finset α}:s2⊆s1∪s2:=Finset.subset_union_right
lemma cv{α:Type*}(a:α)(as:List α)(b:α)(bs:List α):(a::as=b::bs)=(a=b/\as=bs):=List.cons.injEq a as b bs
lemma cw(x:ℕ):x|||0=x:=Nat.or_zero x
lemma cx(x:ℕ):0|||x=x:=Nat.zero_or x
lemma cy{α:Type*}[DecidableEq α](a:α)(s:Finset α):(insert a s).card<=s.card+1:=Finset.card_insert_le a s
lemma cz{α:Type*}[DecidableEq α]{a b:α}{s:Finset α}:a∈s.erase b↔a≠b/\a∈s:=Finset.mem_erase
lemma c0{α:Type*}[DecidableEq α]{a b:α}{s:Finset α}(h:a∈s):a∈insert b s:=Finset.mem_insert_of_mem h
lemma c2{α:Type*}{l:List α}{n:ℕ}{d:α}:l.getD n d=(l[n]?).getD d:=List.getD_eq_getElem?_getD
lemma da{α:Type*}{l:List α}{i:ℕ}(h:i<l.length):l[i]?=some l[i]:=List.getElem?_eq_getElem h
lemma db{a b:ℕ}(h:¬a<b):b<=a:=Nat.le_of_not_lt h
lemma dc{α:Type*}[DecidableEq α]{s t:Finset α}:Disjoint s t↔∀{a},a∈s->a∉t:=Finset.disjoint_left
lemma dd{a:ℕ}{l:List ℕ}:(a::l).sum=a+l.sum:=List.sum_cons
lemma de{n:ℕ}:n<=1↔n=0\/n=1:=Nat.le_one_iff_eq_zero_or_eq_one
lemma df{n m:ℕ}(h:n+1<m+1):n<m:=Nat.lt_of_succ_lt_succ h
lemma dg{α:Type*}(a:α):a∈({a}:Finset α):=Finset.mem_singleton_self a
lemma dh{α:Type*}(s:Finset α):s⊆s:=Finset.Subset.refl s
lemma di(b:Bool):(b&&b)=b:=Bool.and_self b
lemma dj{b:Bool}:b=false↔b≠true:=Bool.eq_false_iff
open Nat (xor beq ble sub add succ)
open Nat renaming lor->oQ, land->aQ, shiftRight->rQ
open Bool (false_eq_true or_eq_true and_eq_true and_eq_true_iff)
open List (mem_map mem_cons mem_append mem_reverse any_append any_nil all_cons all_append all_reverse length_append length_cons length_nil)
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
section Live
variable {α:Type} [DecidableEq α] (bop:α->α->ad α) (uop:α->ad α) (goal:α)
def k9:ℕ->ad α->Prop
 | 0,av=>goal ∈ av
 | k+1,av=>k9 k av \/
   (∃ a ∈ av,∃ b ∈ av,a≠b/\∃ z ∈ bop a b,k9 k (insert z av)) \/
   (∃ a ∈ av,∃ z ∈ uop a,k9 k (insert z av))
def m5:ℕ->ad α->ad α->Prop
 | 0,d,av=>av ⊆ d
 | u+1,d,av=>m5 u d av \/
   (∃ a ∈ d,∃ b ∈ d,a≠b/\∃ z ∈ bop a b,m5 u (insert z d) av) \/
   (∃ a ∈ d,∃ z ∈ uop a,m5 u (insert z d) av)
def Is (A:ad α) (z:α):Prop :=
 (∃ a b,a≠b/\A={a,b}/\z ∈ bop a b)\/(∃ a,A={a}/\z ∈ uop a)
def v8 (s:ad α) (z:α) (s':ad α):Prop :=
 ∃ A d:ad α,Is bop uop A z/\z ∉ s/\s=A ∪ d/\s'=insert z d
def j8:W α->ad α->Prop
 | [],s=>s={goal}
 | z::zs,s=>∃ s',v8 bop uop s z s'/\j8 zs s'
variable {bop uop goal}
lemma V0 {k n:ℕ} {av:ad α} (h:k9 bop uop goal k av) (d:k <= n) :
  k9 bop uop goal n av:=by
 induction d with
 | refl=>exact h
 | step _ ih=>exact inl ih
lemma r9 {k:ℕ} {av1 av2:ad α} (h:k9 bop uop goal k av1) (d:av1 ⊆ av2) :
  k9 bop uop goal k av2:=by
 induction k generalizing av1 av2 with
 | zero=>exact d h
 | succ k ih =>
  rcases h with e | ⟨a,ha,b,hb,f,z,hz,tail⟩ | ⟨a,ha,z,hz,tail⟩
  . exact inl (ih e d)
  . exact inr (inl ⟨a,d ha,b,d hb,f,z,hz,ih tail (ch z d)⟩)
  . exact inr (inr ⟨a,d ha,z,hz,ih tail (ch z d)⟩)
lemma Ak {u:ℕ} {d av1 av2:ad α}
  (h:m5 bop uop u d av1) (f:av2 ⊆ av1):m5 bop uop u d av2:=by
 induction u generalizing d with
 | zero=>exact f.trans h
 | succ u ih =>
  rcases h with e | ⟨a,ha,b,hb,g,z,hz,tail⟩ | ⟨a,ha,z,hz,tail⟩
  . exact inl (ih e)
  . exact inr (inl ⟨a,ha,b,hb,g,z,hz,ih tail⟩)
  . exact inr (inr ⟨a,ha,z,hz,ih tail⟩)
lemma Gy {u m:ℕ} {d av:ad α}
  (hr:m5 bop uop u d av) (hb:k9 bop uop goal m av) :
  k9 bop uop goal (u+m) d:=by
 induction u generalizing d with
 | zero=>simpa using r9 hb hr
 | succ u ih =>
  rw[Nat.succ_add];rcases hr with e | ⟨a,ha,b,hb',f,z,hz,tail⟩ | ⟨a,ha,z,hz,tail⟩
  . exact inl (ih e)
  . exact inr (inl ⟨a,ha,b,hb',f,z,hz,ih tail⟩)
  . exact inr (inr ⟨a,ha,z,hz,ih tail⟩)
lemma Ft {u:ℕ} {d av:ad α} (h:m5 bop uop u d av) :
 m5 bop uop (u+1) d av:=inl h
lemma Ga {u:ℕ} {d av:ad α} (h:m5 bop uop u d av)
  {a b z:α} (ha:a ∈ av) (hb:b ∈ av) (g:a≠b) (hz:z ∈ bop a b) :
  m5 bop uop (u+1) d (insert z av):=by
 induction u generalizing d with
 | zero =>
  exact inr (inl ⟨a,h ha,b,h hb,g,z,hz,ch z h⟩)
 | succ u ih =>
  rcases h with e | ⟨x,hx,y,hy,f,w,hw,tail⟩ | ⟨x,hx,w,hw,tail⟩
  . exact inl (ih e)
  . exact inr (inl ⟨x,hx,y,hy,f,w,hw,ih tail⟩)
  . exact inr (inr ⟨x,hx,w,hw,ih tail⟩)
lemma Gb {u:ℕ} {d av:ad α} (h:m5 bop uop u d av)
  {a z:α} (ha:a ∈ av) (hz:z ∈ uop a) :
  m5 bop uop (u+1) d (insert z av):=by
 induction u generalizing d with
 | zero =>
  exact inr (inr ⟨a,h ha,z,hz,ch z h⟩)
 | succ u ih =>
  rcases h with e | ⟨x,hx,y,hy,f,w,hw,tail⟩ | ⟨x,hx,w,hw,tail⟩
  . exact inl (ih e)
  . exact inr (inl ⟨x,hx,y,hy,f,w,hw,ih tail⟩)
  . exact inr (inr ⟨x,hx,w,hw,ih tail⟩)
lemma Pm {u:ℕ} {g s s':ad α} {z:α}
  (hr:m5 bop uop u g s) (hs:v8 bop uop s z s') :
  m5 bop uop (u+1) g s':=by
 rcases hs with ⟨A,f,h,_,d,rfl⟩;have e:f ⊆ s:=d ▸ cu;rcases h with ⟨a,b,i,rfl,hz⟩ | ⟨a,rfl,hz⟩
 . have ha:a ∈ s:=d ▸ bz _ (by simp);have hb:b ∈ s:=d ▸ bz _ (by simp);exact Ak (Ga hr ha hb i hz) (ch z e)
 . have ha:a ∈ s:=d ▸ bz _ (by simp);exact Ak (Gb hr ha hz) (ch z e)
lemma Gl {k:ℕ} {av:ad α} (h:k9 bop uop goal k av) :
  ∃ zs:W α,zs.length <= k/\∃ s ⊆ av,j8 bop uop goal zs s:=by
 induction k generalizing av with
 | zero=>exact ⟨[],Nat.le_refl 0,{goal},Finset.singleton_subset_iff.mpr h,rfl⟩
 | succ k ih =>
  rcases h with m | ⟨a,ha,b,hb,n,z,hz,tail⟩ | ⟨a,ha,z,hz,tail⟩
  . obtain ⟨zs,f,s,hs,j⟩:=ih m;exact ⟨zs,CF f,s,hs,j⟩
  . obtain ⟨zs,f,t,ht,j⟩:=ih tail
    by_cases e:t ⊆ av
    . exact ⟨zs,CF f,t,e,j⟩
    . have i:z ∈ t:=by
       by_contra hn;apply e;intro u hu;rcases bj.mp (ht hu) with rfl | ok
       . exact False.elim (hn hu)
       . exact ok
      have g:z ∉ av:=fun hh=>e ((AS hh) ▸ ht);let d:=t.erase z
      have l:d ⊆ av:=by
       intro u hu;have hu':=cz.mp hu;exact (bj.mp (ht hu'.2)).resolve_left hu'.1
      let s:ad α:=({a,b}:ad α) ∪ d;have hs:s ⊆ av:=Finset.union_subset (Finset.insert_subset ha (Finset.singleton_subset_iff.mpr hb)) l
      refine ⟨z::zs,Nat.succ_le_succ f,s,hs,insert z d,
       ⟨{a,b},d,inl ⟨a,b,n,rfl,hz⟩,fun hm=>g (hs hm),rfl,rfl⟩,?_⟩
      simpa[d,BY i] using j
  . obtain ⟨zs,f,t,ht,j⟩:=ih tail
    by_cases e:t ⊆ av
    . exact ⟨zs,CF f,t,e,j⟩
    . have i:z ∈ t:=by
       by_contra hn;apply e;intro u hu;rcases bj.mp (ht hu) with rfl | ok
       . exact False.elim (hn hu)
       . exact ok
      have g:z ∉ av:=fun hh=>e ((AS hh) ▸ ht);let d:=t.erase z
      have l:d ⊆ av:=by
       intro u hu;have hu':=cz.mp hu;exact (bj.mp (ht hu'.2)).resolve_left hu'.1
      let s:ad α:={a} ∪ d;have hs:s ⊆ av:=Finset.union_subset (Finset.singleton_subset_iff.mpr ha) l
      refine ⟨z::zs,Nat.succ_le_succ f,s,hs,insert z d,
       ⟨{a},d,inr ⟨a,rfl,hz⟩,fun hm=>g (hs hm),rfl,rfl⟩,?_⟩
      simpa[d,BY i] using j
lemma Fp {zs:W α} {s:ad α} (h:j8 bop uop goal zs s) :
  k9 bop uop goal zs.length s:=by
 induction zs generalizing s with
 | nil=>change s={goal} at h;rw[h];exact dg goal
 | cons z zs ih =>
  rcases h with ⟨s',⟨A,f,i,_,d,rfl⟩,g⟩;have hb:=ih g;have e:insert z f ⊆ insert z s:=ch z (d ▸ cu);rcases i with ⟨a,b,j,rfl,hz⟩ | ⟨a,rfl,hz⟩
  . exact inr (inl ⟨a,d ▸ bz _ (by simp),
     b,d ▸ bz _ (by simp),j,z,hz,r9 hb e⟩)
  . exact inr (inr ⟨a,d ▸ bz _ (by simp),z,hz,r9 hb e⟩)
lemma x6 {zs:W α} {s:ad α} (h:j8 bop uop goal zs s) :
  s.card <= zs.length+1:=by
 induction zs generalizing s with
 | nil=>change s={goal} at h;simp[h]
 | cons z zs ih =>
  rcases h with ⟨s',⟨A,d,i,e,rfl,rfl⟩,g⟩;have f:z ∉ d:=fun hm=>e (bx _ hm);have ht:=ih g;rw[bw f] at ht;have hu:=ci A d;rcases i with ⟨a,b,_,rfl,_⟩ | ⟨a,rfl,_⟩
  . have h1:=cy a {b};simp only[cg] at h1;simp only[bh];omega
  . simp only[cg,bh] at hu ⊢;omega
lemma Ol (D:α->Prop) (hd:D goal)
  (e:∀ a b,∀ z ∈ bop a b,D z->D a\/D b)
  (d:∀ a,∀ z ∈ uop a,D z->D a)
  {zs:W α} {s:ad α} (h:j8 bop uop goal zs s):∃ w ∈ s,D w:=by
 induction zs generalizing s with
 | nil=>change s={goal} at h;exact ⟨goal,by simp[h],hd⟩
 | cons z zs ih =>
  rcases h with ⟨s',⟨A,rest,g,_,rfl,rfl⟩,f⟩;obtain ⟨w,hw,hD⟩:=ih f;rcases bj.mp hw with rfl | hw
  . rcases g with ⟨a,b,_,rfl,hz⟩ | ⟨a,rfl,hz⟩
    . rcases e a b w hz hD with ha | hb
      . exact ⟨a,bz _ (by simp),ha⟩
      . exact ⟨b,bz _ (by simp),hb⟩
    . exact ⟨a,bz _ (by simp),d a w hz hD⟩
  . exact ⟨w,bx _ hw,hD⟩
lemma Aw (D:α->Prop) (hd:D goal)
  (i:∀ a b,∀ z ∈ bop a b,D z->D a\/D b)
  {zs:W α} {s:ad α} (h:j8 bop uop goal zs s) (hc:s.card=zs.length+1) :
  ∃ w ∈ s,D w:=by
 induction zs generalizing s with
 | nil=>change s={goal} at h;exact ⟨goal,by simp[h],hd⟩
 | cons z zs ih =>
  rcases h with ⟨s',⟨A,d,j,g,rfl,rfl⟩,f⟩;have e:z ∉ d:=fun hm=>g (bx _ hm);have ht:=x6 f;rw[bw e] at ht;have hu:=ci A d;rcases j with ⟨a,b,_,rfl,hz⟩ | ⟨a,rfl,_⟩
  . have h1:=cy a {b};simp only[cg] at h1
    have hcard':(insert z d).card=zs.length+1:=by
     rw[bw e];simp only[bh] at hc;omega
    obtain ⟨w,hw,hD⟩:=ih f hcard';rcases bj.mp hw with rfl | hw
    . rcases i a b w hz hD with ha | hb
      . exact ⟨a,bz _ (by simp),ha⟩
      . exact ⟨b,bz _ (by simp),hb⟩
    . exact ⟨w,bx _ hw,hD⟩
  . simp only[cg,bh] at hu hc;omega
end Live
section Por
variable (bop:ℕ->ℕ->ad ℕ) (uop:ℕ->ad ℕ) (goal:ℕ)
def Bm (ls:ℕ) (s:ad ℕ) (z:ℕ) (s':ad ℕ):Prop :=
 ∃ A d:ad ℕ,Is bop uop A z/\(ls=0\/ls ∈ A\/ls < z) /\
  z ∉ s/\s=A ∪ d/\s'=insert z d
def t9:ℕ->W ℕ->ad ℕ->Prop
 | _,[],s=>s={goal}
 | ls,z::zs,s=>∃ s',Bm bop uop ls s z s'/\t9 z zs s'
variable {bop uop goal}
lemma D0 {ls:ℕ} {zs:W ℕ} {s:ad ℕ} (h:t9 bop uop goal ls zs s) :
  j8 bop uop goal zs s:=by
 induction zs generalizing ls s with
 | nil=>exact h
 | cons z zs ih =>
  rcases h with ⟨s',⟨A,d,f,_,hz,hs,hs'⟩,e⟩;exact ⟨s',⟨A,d,f,hz,hs,hs'⟩,ih e⟩
lemma Qb {s0 s1 s2:ad ℕ} {z1 z2:ℕ}
  (h1:v8 bop uop s0 z1 s1) (h2:v8 bop uop s1 z2 s2)
  (t:¬ Bm bop uop z1 s1 z2 s2) :
  (∃ s' ⊆ s0,v8 bop uop s' z1 s2) \/
  (z2 < z1/\∃ sm,v8 bop uop s0 z2 sm/\v8 bop uop sm z1 s2):=by
 rcases h1 with ⟨A1,r1,r,i,hs0,hs1⟩;rcases h2 with ⟨A2,r2,q,g,hs1',s⟩;have v:z1≠z2:=fun he=>g (hs1 ▸ he ▸ cj _ _)
 have m:¬ (z1=0\/z1 ∈ A2\/z1 < z2):=fun hc =>
  t ⟨A2,r2,q,hc,g,hs1',s⟩
 have f:z1 ∉ A2:=fun hm=>m (inr (inl hm))
 have w:z2 < z1:=by
  have hle:z2 <= z1:=db (fun h=>m (inr (inr h)));omega
 have o:z1 ∈ r2:=by
  have hm:z1 ∈ A2 ∪ r2:=hs1' ▸ hs1 ▸ cj _ _;exact (Finset.mem_union.mp hm).resolve_left f
 let Q:=r2.erase z1;have p:z1 ∉ Q:=Finset.notMem_erase z1 r2;have e:r2=insert z1 Q:=(BY o).symm;have l:z1 ∉ r1:=fun hm=>i (hs0 ▸ bx _ hm)
 have d:r1=A2 ∪ Q:=by
  ext x
  have u:x ∈ insert z1 r1<->x ∈ insert z1 (A2 ∪ Q):=by
   have:insert z1 r1=A2 ∪ insert z1 Q:=by rw[<- hs1,hs1',<- e]
   rw[this,Finset.union_insert]
  by_cases hx:x=z1
  . subst hx;simp[l,f,p]
  . simpa[bj,hx] using u
 by_cases k:z2 ∈ s0
 . left;have j:z2 ∉ r1:=fun hm=>g (hs1 ▸ c0 hm);have n:z2 ∈ A1:=(Finset.mem_union.mp (hs0 ▸ k)).resolve_right j;refine ⟨A1 ∪ Q,?_,A1,insert z2 Q,r,?_,?_,?_⟩
   . rw[hs0,d];exact AX cu
   . intro hm;exact i (hs0 ▸ (AX (d ▸ cu)) hm)
   . ext x;simp only[BF,bj];constructor
     . rintro (h | h)
       . exact inl h
       . exact inr (inr h)
     . rintro (h | rfl | h)
       . exact inl h
       . exact inl n
       . exact inr h
   . rw[s,e,CE]
 . right
   refine ⟨w,insert z2 (A1 ∪ Q),
    ⟨A2,A1 ∪ Q,q,k,?_,rfl⟩,
    ⟨A1,insert z2 Q,r,?_,?_,?_⟩⟩
   . rw[hs0,d];ext x;simp only[BF];tauto
   . intro hm;rcases bj.mp hm with he | hm'
     . exact v he
     . exact i (hs0 ▸ (AX (d ▸ cu)) hm')
   . rw[Finset.union_insert]
   . rw[s,e,CE]
def M4:W ℕ->W ℕ->Prop
 | [],[]=>False
 | a::xs,b::ys=>a < b\/(a=b/\M4 xs ys)
 | _,_=>False
lemma Ok (d:W ℕ) {xs ys:W ℕ} (h:M4 xs ys) :
  M4 (d++xs) (d++ys):=by
 induction d with
 | nil=>exact h
 | cons a d ih=>exact inr ⟨rfl,ih⟩
lemma Qh:∀ (t:ℕ) (P:W ℕ->Prop),
  (∃ xs,xs.length=t/\P xs) ->
  ∃ xs,xs.length=t/\P xs/\∀ ys,ys.length=t->P ys->¬ M4 ys xs:=by
 intro t;induction t with
 | zero =>
  intro P ⟨xs,e,hP⟩;have hx:xs=[]:=AR e;subst hx;exact ⟨[],rfl,hP,fun ys h _=>by rw[AR h];exact id⟩
 | succ t ih =>
  intro P l
  classical
  have d:∃ a:ℕ,∃ tl:W ℕ,tl.length=t/\P (a::tl):=by
   rcases l with ⟨xs,e,hP⟩
   cases xs with
   | nil=>simp at e
   | cons a tl=>exact ⟨a,tl,Nat.succ.inj e,hP⟩
  let a0:=Nat.find d;have ha0:∃ tl:W ℕ,tl.length=t/\P (a0::tl):=Nat.find_spec d;obtain ⟨tl0,g,i,f⟩:=ih (fun tl=>P (a0::tl)) ha0;refine ⟨a0::tl0,by simp[g],i,fun ys h k j=>?_⟩
  cases ys with
  | nil=>simp at h
  | cons b yt =>
   rcases j with hlt | ⟨rfl,hlex'⟩
   . exact Nat.find_min d hlt ⟨yt,Nat.succ.inj h,k⟩
   . exact f yt (Nat.succ.inj h) k hlex'
def q0 (bop:ℕ->ℕ->ad ℕ) (uop:ℕ->ad ℕ):W ℕ->ad ℕ->ad ℕ->Prop
 | [],s0,s=>s=s0
 | z::zs,s0,s=>∃ sm,v8 bop uop s0 z sm/\q0 bop uop zs sm s
lemma Pe {p q:W ℕ} {s0 s1 s2:ad ℕ}
  (h1:q0 bop uop p s0 s1) (h2:q0 bop uop q s1 s2) :
  q0 bop uop (p++q) s0 s2:=by
 induction p generalizing s0 with
 | nil=>subst h1;exact h2
 | cons z p ih =>
  rcases h1 with ⟨sm,hs,d⟩;exact ⟨sm,hs,ih d⟩
lemma Qd {p:W ℕ} {s0 s1 s2:ad ℕ} {z:ℕ}
  (h1:q0 bop uop p s0 s1) (h2:v8 bop uop s1 z s2) :
  q0 bop uop (p++[z]) s0 s2 :=
 Pe h1 ⟨s2,h2,rfl⟩
lemma Od {p q:W ℕ} {s0 s1:ad ℕ}
  (h1:q0 bop uop p s0 s1) (h2:j8 bop uop goal q s1) :
  j8 bop uop goal (p++q) s0:=by
 induction p generalizing s0 with
 | nil=>subst h1;exact h2
 | cons z p ih =>
  rcases h1 with ⟨sm,hs,d⟩;exact ⟨sm,hs,ih d⟩
lemma Oz {p:W ℕ} {d s0 s:ad ℕ}
  (e:s0 ⊆ d) (h:q0 bop uop p s0 s) :
  m5 bop uop p.length d s:=by
 have h0:m5 bop uop 0 d s0:=e
 have go:∀ (p:W ℕ) (u:ℕ) (s1 s2:ad ℕ),
   m5 bop uop u d s1->q0 bop uop p s1 s2->m5 bop uop (u+p.length) d s2:=by
  intro p;induction p with
  | nil=>intro u s1 s2 hr heq;subst heq;simpa using hr
  | cons z p ih =>
   intro u s1 s2 hr ⟨sm,i,g⟩;have hr':=Pm hr i;have f:=ih (u+1) sm s2 hr' g;simpa[bh,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using f
 simpa using go p 0 s0 s h0 h
lemma Pd {t:ℕ} {z s0:ad ℕ} {e:W ℕ} (hs0:s0 ⊆ z)
  (v:∀ zs,zs.length < t->∀ s ⊆ z,¬ j8 bop uop goal zs s)
  (r:∀ ys,ys.length=t->(∃ s' ⊆ z,j8 bop uop goal ys s')->¬ M4 ys e) :
  ∀ (j:W ℕ) (h:W ℕ) (s:ad ℕ),
   h++j=e ->
   e.length=t ->
   q0 bop uop h s0 s ->
   j8 bop uop goal j s ->
   t9 bop uop goal (h.getLastD 0) j s:=by
 intro j;induction j with
 | nil=>intro h s _ _ _ zg;exact zg
 | cons z2 j ih =>
  intro h s g o l zg;rcases zg with ⟨f,w,k⟩
  have zk:Bm bop uop (h.getLastD 0) s z2 f:=by
   cases zc:h.reverse with
   | nil =>
    have hp:h=[]:=List.reverse_eq_nil_iff.mp zc;subst hp;rcases w with ⟨A,zo,zv,hz,hs,hs'⟩;exact ⟨A,zo,zv,inl rfl,hz,hs,hs'⟩
   | cons z1 prev_rev =>
    have hp:h=prev_rev.reverse++[z1]:=by
     have:=congrArg List.reverse zc;simpa using this
    have zm:h.getLastD 0=z1:=by rw[hp];simp
    rw[zm];by_contra zr
    have za:∃ d,q0 bop uop prev_rev.reverse s0 d/\v8 bop uop d z1 s:=by
     rw[hp] at l
     have go:∀ L i,q0 bop uop (L++[z1]) i s ->
       ∃ d,q0 bop uop L i d/\v8 bop uop d z1 s:=by
      intro L;induction L with
      | nil =>
       intro i hr;simp only[ct] at hr;unfold q0 at hr;rcases hr with ⟨sm,hs1,zp⟩;unfold q0 at zp;subst zp;exact ⟨i,rfl,hs1⟩
      | cons u us ihp =>
       intro i hr;change ∃ sm,v8 bop uop i u sm/\q0 bop uop (us++[z1]) sm s at hr;rcases hr with ⟨sm,zu,ze⟩;obtain ⟨d,zf,x⟩:=ihp sm ze;exact ⟨d,⟨sm,zu,zf⟩,x⟩
     exact go prev_rev.reverse s0 l
    obtain ⟨d,n,x⟩:=za;rcases Qb x w zr with ⟨s',hs'sub,q⟩ | ⟨zw,sm,zi,zh⟩
    . have zj:m5 bop uop prev_rev.reverse.length z s' :=
       Ak (Oz hs0 n) hs'sub
      have p:j8 bop uop goal (z1::j) s':=⟨f,q,k⟩
      have zn:k9 bop uop goal (1+j.length) s':=by
       simpa[Nat.add_comm] using Fp p
      have zb:k9 bop uop goal (prev_rev.reverse.length+(1+j.length)) z :=
       Gy zj zn
      obtain ⟨zs',hzs'_le,s_w,zq,zd⟩:=Gl zb
      have zl:zs'.length < t:=by
       rw[<- g,hp] at o;simp only[AL,bh,List.length_nil] at o;omega
      exact v zs' zl s_w zq zd
    . let ys:=prev_rev.reverse++(z2::z1::j)
      have z0:j8 bop uop goal ys s0 :=
       Od n ⟨sm,zi,⟨f,zh,k⟩⟩
      have y:ys.length=t:=by
       rw[<- g,hp] at o;simp only[ys,AL,bh,List.length_nil] at o ⊢;omega
      have zt:M4 ys e:=by
       have zx:e=prev_rev.reverse++(z1::z2::j):=by rw[<- g,hp];simp
       rw[zx];exact Ok prev_rev.reverse (inl zw)
      exact r ys y ⟨s0,hs0,z0⟩ zt
  have hreach':q0 bop uop (h++[z2]) s0 f:=Qd l w;have heq':(h++[z2])++j=e:=by simpa[be] using g
  have hlast':(h++[z2]).getLastD 0=z2:=by simp
  have m:=ih (h++[z2]) f heq' o hreach' k;rw[hlast'] at m;exact ⟨f,zk,m⟩
lemma Qi {k:ℕ} {g:ad ℕ} (h:k9 bop uop goal k g) :
  ∃ zs:W ℕ,zs.length <= k/\∃ s ⊆ g,t9 bop uop goal 0 zs s:=by
 classical
 obtain ⟨m,q,s0,hs0,l⟩:=Gl h
 have j:∃ t:ℕ,∃ zs:W ℕ,zs.length=t/\∃ s ⊆ g,j8 bop uop goal zs s :=
  ⟨m.length,m,rfl,s0,hs0,l⟩
 let t:=Nat.find j;have o:t <= k:=le_trans (Nat.find_min' j ⟨m,rfl,s0,hs0,l⟩) q;have i:∃ zs:W ℕ,zs.length=t/\∃ s ⊆ g,j8 bop uop goal zs s:=Nat.find_spec j
 have e:∀ zs,zs.length < t->∀ s ⊆ g,¬ j8 bop uop goal zs s:=by
  intro zs r s hs n;exact Nat.find_min j r ⟨zs,rfl,s,hs,n⟩
 obtain ⟨zs,d,⟨s,hs,n⟩,f⟩ :=
  Qh t (fun xs=>∃ s ⊆ g,j8 bop uop goal xs s) i
 refine ⟨zs,d ▸ o,s,hs,?_⟩;have p:=Pd hs e f zs [] s rfl d rfl n;simpa using p
end Por
section Lists
lemma Bs {β:Type} (L:W β) (f:β->ac) (c:ℕ)
  (h1:(L.take c).all f=true) (h2:(L.drop c).all f=true):L.all f=true:=by
 rw[<- List.take_append_drop c L,List.all_append,h1,h2];rfl
lemma B8 {β:Type} (L:W β) (f:β->ac) (s c:ℕ)
  (h1:((L.drop s).take c).all f=true) (h2:(L.drop (s+c)).all f=true) :
  (L.drop s).all f=true:=by
 have h2':((L.drop s).drop c).all f=true:=by rwa [List.drop_drop]
 rw[<- List.take_append_drop c (L.drop s),List.all_append,h1,h2'];rfl
lemma a5 {α:Type} {P:α->Prop}:∀ x ∈ ([]:W α),P x:=fun _ h=>nomatch h
lemma Ho {α:Type} {P:α->Prop} {a:α} {l:W α} (ha:P a) (hl:∀ x ∈ l,P x) :
 ∀ x ∈ a::l,P x:=fun _ h=>(bd.mp h).elim (fun e=>e ▸ ha) (hl _)
lemma T4 {α:Type} {f:α->ℕ} {goal:ℕ} {ws:W α}
  (hn:(ws.map f).Nodup) (hs:(ws.map f).toFinset={goal}) :
  ∃ a,ws=[a]/\f a=goal:=by
 have hc:=cc hn;rw[hs] at hc
 cases ws with
 | nil=>simp at hc
 | cons w ws =>
  cases ws with
  | nil=>exact ⟨w,rfl,by simpa using hs⟩
  | cons=>simp at hc
lemma Ia {α:Type} {a b:α} {ws:W α} (ha:a ∈ ws) (hb:b ∈ ws) (e:a≠b) :
  ∃ l0 l1 d,ws=l0++(a::(l1++(b::d)))\/ws=l0++(b::(l1++(a::d))):=by
 induction ws with
 | nil=>simp at ha
 | cons x xs ih =>
  simp only[bd] at ha hb;rcases ha with rfl | ha'
  . rcases hb with rfl | hb'
    . exact absurd rfl e
    . obtain ⟨l1,d,rfl⟩:=BP hb';exact ⟨[],l1,d,inl rfl⟩
  . rcases hb with rfl | hb'
    . obtain ⟨l1,d,rfl⟩:=BP ha';exact ⟨[],l1,d,inr rfl⟩
    . obtain ⟨l0,l1,d,h | h⟩:=ih ha' hb'
      . exact ⟨x::l0,l1,d,inl (by simp[h])⟩
      . exact ⟨x::l0,l1,d,inr (by simp[h])⟩
end Lists
section BitPacked
lemma i7 (a b:ℕ):AD a b=a&&&b:=rfl
lemma f5 (a b:ℕ):AF a b=a|||b:=rfl
lemma w5 (a b:ℕ):AI a b=a^^^b:=rfl
lemma n7 {α:Type} (f t:α) (c:ac) :
  (AA (motive:=fun _=>α) f t c)=if c=true then t else f:=by
 cases c<;>rfl
def c4 (x l:ℕ):ℕ:=(x>>>(6*l))&&&63
lemma V4 (x l:ℕ):c4 x l=(x/64^l) % 64:=by
 unfold c4;have e:(63:ℕ)=2^6 - 1:=by decide
 have d:(64:ℕ)^l=2^(6*l):=by
  have:(64:ℕ)=2^6:=by decide
  rw[this,<- Nat.pow_mul]
 rw[BJ,e,Nat.and_two_pow_sub_one_eq_mod,d]
lemma q7 (x:ℕ):c4 x 0=x % 64:=by rw[V4];simp
lemma q6 (x l:ℕ):c4 x (l+1)=c4 (x/64) l:=by
 rw[V4,V4,Nat.div_div_eq_div_mul,cp,cq]
lemma x7 (x y l:ℕ):c4 (x&&&y) l=c4 x l&&&c4 y l:=by
 unfold c4;apply aw;intro r;simp only[ap,BR]
 cases x.testBit (6*l+r)<;>cases y.testBit (6*l+r)<;>cases (63:ℕ).testBit r<;>rfl
lemma r3 (x y l:ℕ):c4 (x|||y) l=c4 x l|||c4 y l:=by
 unfold c4;apply aw;intro r;simp only[ap,ar,BR]
 cases x.testBit (6*l+r)<;>cases y.testBit (6*l+r)<;>cases (63:ℕ).testBit r<;>rfl
lemma An:∀ (L x y:ℕ),x < 64^L->y < 64^L ->
  (∀ l < L,c4 x l+c4 y l < 64) ->
  x+y < 64^L/\∀ l < L,c4 (x+y) l=c4 x l+c4 y l:=by
 intro L;induction L with
 | zero =>
  intro x y hx hy _;have j:x=0:=by simp at hx;omega
  have i:y=0:=by simp at hy;omega
  subst j i;exact ⟨by decide,fun l hl=>by omega⟩
 | succ L ih =>
  intro x y hx hy d;have hx':x/64 < 64^L:=cn (by simpa[cp,cq] using hx);have hy':y/64 < 64^L:=cn (by simpa[cp,cq] using hy);have h0:x % 64+y % 64 < 64:=by simpa[q7] using d 0 (BG L)
  have e:∀ l < L,c4 (x/64) l+c4 (y/64) l < 64:=fun l hl=>by
   simpa[q6] using d (l+1) (BH hl)
  obtain ⟨hlt',f⟩:=ih (x/64) (y/64) hx' hy' e;have h:(x+y)/64=x/64+y/64:=by omega
  have g:(x+y) % 64=x % 64+y % 64:=by omega
  refine ⟨?_,fun l hl=>?_⟩
  . have:64^(L+1)=64*64^L:=by rw[cp,cq]
    omega
  . cases l with
    | zero=>rw[q7,q7,q7,g]
    | succ l=>rw[q6,q6,q6,h];exact f l (df hl)
lemma o4:∀ (L x y:ℕ),x < 64^L->y < 64^L ->
  (∀ l < L,c4 y l <= c4 x l) ->
  x - y < 64^L/\∀ l < L,c4 (x - y) l=c4 x l - c4 y l:=by
 intro L;induction L with
 | zero =>
  intro x y hx hy _;have m:x=0:=by simp at hx;omega
  have j:y=0:=by simp at hy;omega
  subst m j;exact ⟨by decide,fun l hl=>by omega⟩
 | succ L ih =>
  intro x y hx hy g;have hx':x/64 < 64^L:=cn (by simpa[cp,cq] using hx);have hy':y/64 < 64^L:=cn (by simpa[cp,cq] using hy);have h0:y % 64 <= x % 64:=by simpa[q7] using g 0 (BG L)
  have d:∀ l < L,c4 (y/64) l <= c4 (x/64) l:=fun l hl=>by
   simpa[q6] using g (l+1) (BH hl)
  obtain ⟨hlt',e⟩:=ih (x/64) (y/64) hx' hy' d
  have hge_div:y/64 <= x/64:=by
   by_contra n;have o:x/64 < y/64:=Nat.lt_of_not_le n
   have:∀ (k a b:ℕ),a < 64^k->b < 64^k->(∀ l < k,c4 b l <= c4 a l)->b <= a:=by
    intro k;induction k with
    | zero=>intro a b ha hb _;simp at ha hb;omega
    | succ k ihk =>
     intro a b ha hb h;have ha':a/64 < 64^k:=cn (by simpa[cp,cq] using ha);have hb':b/64 < 64^k:=cn (by simpa[cp,cq] using hb);have hhd:b % 64 <= a % 64:=by simpa[q7] using h 0 (BG k)
     have htl:=ihk (a/64) (b/64) ha' hb' (fun l hl=>by simpa[q6] using h (l+1) (BH hl))
     omega
   exact absurd (this L (x/64) (y/64) hx' hy' d) (Nat.not_le_of_gt o)
  have i:(x - y)/64=x/64 - y/64:=by omega
  have f:(x - y) % 64=x % 64 - y % 64:=by omega
  refine ⟨lt_of_le_of_lt (Nat.sub_le x y) hx,fun l hl=>?_⟩
  cases l with
  | zero=>rw[q7,q7,q7,f]
  | succ l=>rw[q6,q6,q6,i];exact e l (df hl)
def i0:ℕ->ℕ
 | 0=>0
 | L+1=>32+64*i0 L
def l6 (K:ℕ):W (ℕ×ℕ)->ℕ
 | []=>0
 | (_,lb)::rest=>(32+K - lb)+64*l6 K rest
lemma H3:∀ (L x:ℕ),x < 64^L ->
  (x&&&i0 L=i0 L<->∀ l < L,32 <= c4 x l):=by
 intro L;induction L with
 | zero =>
  intro x hx;have g:x=0:=by simp at hx;omega
  subst g;simp[i0]
 | succ L ih =>
  intro x hx;have hx':x/64 < 64^L:=cn (by simpa[cp,cq] using hx)
  have e:∀ a b:ℕ,(a&&&b=b)<->(a % 64&&&b % 64=b % 64/\(a/64)&&&(b/64)=b/64):=by
   intro a b;constructor
   . intro h;constructor
     . apply aw;intro r;have d:(64:ℕ)=2^6:=by decide
       rw[ap,d,AY,AY]
       by_cases hr:r < 6
       . simp only[hr,decide_true,ak];rw[<- ap,h]
       . simp[hr]
     . apply aw;intro r;have d:(64:ℕ)=2^6:=by decide
       rw[ap,d,AZ,AZ,<- ap,h]
   . rintro ⟨hlo,hhi⟩;apply aw;intro r
     by_cases hr:r < 6
     . have d:(64:ℕ)=2^6:=by decide
       have h1:=congrArg (fun n=>n.testBit r) hlo;rw[ap,d,AY,AY] at h1;simp only[hr,decide_true,ak] at h1;rw[ap];exact h1
     . have d:(64:ℕ)=2^6:=by decide
       have hr':r=(r - 6)+6:=by omega
       have h1:=congrArg (fun n=>n.testBit (r - 6)) hhi;rw[ap,d,AZ,AZ] at h1;rw[hr',ap];exact h1
  rw[e];unfold i0;have hm:(32+64*i0 L) % 64=32:=by omega
  have hd:(32+64*i0 L)/64=i0 L:=by omega
  rw[hm,hd,ih (x/64) hx'];have f:∀ v < 64,(v&&&32=32<->32 <= v):=by decide
  rw[f (x % 64) (Nat.mod_lt x (by decide))];constructor
  . rintro ⟨h0,i⟩ l hl
    cases l with
    | zero=>rw[q7];exact h0
    | succ l=>rw[q6];exact i l (df hl)
  . intro h;exact ⟨by simpa[q7] using h 0 (BG L),
     fun l hl=>by simpa[q6] using h (l+1) (BH hl)⟩
lemma Fs (K:ℕ) (d:W (ℕ×ℕ))
  (hK:K <= 30) (h:∀ p ∈ d,1 <= p.2/\p.2 <= 19+K) :
  l6 K d < 64^d.length /\
  ∀ l < d.length,c4 (l6 K d) l=32+K - (d.getD l (0,0)).2:=by
 induction d with
 | nil=>exact ⟨by simp[l6],fun l hl=>by simp at hl⟩
 | cons p e ih =>
  have hp:=h p (by simp);obtain ⟨hlt,f⟩:=ih (fun q hq=>h q (ck _ hq));have hval:32+K - p.2 < 64:=by omega
  unfold l6;refine ⟨?_,fun l hl=>?_⟩
  . simp only[bh,cp,cq];omega
  . cases l with
    | zero=>rw[q7];simp only[BK];omega
    | succ l =>
     rw[q6];have g:((32+K - p.2)+64*l6 K e)/64=l6 K e:=by omega
     rw[g];simpa[BL] using f l (df hl)
lemma u7 {x y L:ℕ} (hx:x < 64^L):x&&&y < 64^L :=
 lt_of_le_of_lt Nat.and_le_left hx
lemma Cf {u v:ℕ} (hu:u <= 1) (hv:v <= 1):(u|||v) <= 1/\((u|||v)=1->u=1\/v=1):=by
 rcases (by omega:u=0\/u=1) with rfl | rfl<;>rcases (by omega:v=0\/v=1) with rfl | rfl<;>decide
lemma V5 {u v:ℕ} (hu:u <= 1) (hv:v <= 1):(u&&&v) <= 1/\((u&&&v)=1->u=1/\v=1):=by
 rcases (by omega:u=0\/u=1) with rfl | rfl<;>rcases (by omega:v=0\/v=1) with rfl | rfl<;>decide
lemma Qo {x y:ℕ} (hx:x <= 1) (hy:y <= 1) :
  (x=0/\y=0->(x&&&y)=0/\x+y=0) /\
  (x=1\/y=1->x+y=(x&&&y)+1):=by
 rcases (by omega:x=0\/x=1) with rfl | rfl<;>rcases (by omega:y=0\/y=1) with rfl | rfl<;>decide
lemma Pi {aa ab ba bb:ℕ} (h1:aa <= 1) (h2:ab <= 1) (h3:ba <= 1) (h4:bb <= 1) :
  ((aa|||ab)&&&(ba|||bb)) <= ((aa|||ba)|||(ab&&&bb)):=by
 rcases (by omega:aa=0\/aa=1) with rfl | rfl<;>rcases (by omega:ab=0\/ab=1) with rfl | rfl <;>
 rcases (by omega:ba=0\/ba=1) with rfl | rfl<;>rcases (by omega:bb=0\/bb=1) with rfl | rfl<;>decide
lemma Pv {aa ab ba bb:ℕ} (h1:aa <= 1) (h2:ab <= 1) (h3:ba <= 1) (h4:bb <= 1) :
  ((aa|||ab)&&&(ba|||bb)) <= ((aa&&&ba)|||(ab|||bb)):=by
 rcases (by omega:aa=0\/aa=1) with rfl | rfl<;>rcases (by omega:ab=0\/ab=1) with rfl | rfl <;>
 rcases (by omega:ba=0\/ba=1) with rfl | rfl<;>rcases (by omega:bb=0\/bb=1) with rfl | rfl<;>decide
lemma Qp {u v x y:ℕ} (h1:u <= 1) (h2:v <= 1) (h3:x <= 1) (h4:y <= 1) :
  ((u|||x)|||(v&&&y)) <= 1:=by
 rcases (by omega:u=0\/u=1) with rfl | rfl<;>rcases (by omega:v=0\/v=1) with rfl | rfl <;>
 rcases (by omega:x=0\/x=1) with rfl | rfl<;>rcases (by omega:y=0\/y=1) with rfl | rfl<;>decide
lemma Qx {u v x y:ℕ} (h1:u <= 1) (h2:v <= 1) (h3:x <= 1) (h4:y <= 1) :
  ((u&&&x)|||(v|||y)) <= 1:=by
 rcases (by omega:u=0\/u=1) with rfl | rfl<;>rcases (by omega:v=0\/v=1) with rfl | rfl <;>
 rcases (by omega:x=0\/x=1) with rfl | rfl<;>rcases (by omega:y=0\/y=1) with rfl | rfl<;>decide
lemma t1 {x y L:ℕ} (hx:x < 64^L) (hy:y < 64^L):x|||y < 64^L:=by
 have d:(64:ℕ)^L=2^(6*L):=by
  have:(64:ℕ)=2^6:=by decide
  rw[this,<- Nat.pow_mul]
 rw[d] at hx hy ⊢;exact Nat.or_lt_two_pow hx hy
def o6:ℕ->ℕ
 | 0=>0
 | n+1=>1+64*o6 n
lemma Gf (L:ℕ):o6 L < 64^L:=by
 induction L with
 | zero=>decide
 | succ L ih =>
  unfold o6;rw[cp,cq];omega
lemma T3 (L l:ℕ) (hl:l < L):c4 (o6 L) l=1:=by
 induction L generalizing l with
 | zero=>omega
 | succ L ih =>
  unfold o6
  cases l with
  | zero=>rw[q7];omega
  | succ l =>
   rw[q6];have d:(1+64*o6 L)/64=o6 L:=by omega
   rw[d];exact ih l (df hl)
lemma Oc (L:ℕ):i0 L=32*o6 L:=by
 induction L with
 | zero=>rfl
 | succ L ih =>
  unfold i0 o6;rw[ih];omega
lemma Po (L:ℕ):AU (i0 L) 5=o6 L:=by
 change (i0 L)>>>5=o6 L;rw[BJ,Oc];have d:(2:ℕ)^5=32:=by decide
 rw[d,Nat.mul_div_cancel_left _ (by decide)]
lemma U9 (x y l:ℕ):c4 (x^^^y) l=c4 x l^^^c4 y l:=by
 unfold c4;apply aw;intro r;simp only[ap,ay,BR]
 cases x.testBit (6*l+r)<;>cases y.testBit (6*l+r)<;>cases (63:ℕ).testBit r<;>rfl
lemma Gx {x y L:ℕ} (hx:x < 64^L) (hy:y < 64^L):x^^^y < 64^L:=by
 have d:64^L=2^(6*L):=by
  have:(64:ℕ)=2^6:=by decide
  rw[this,<- Nat.pow_mul]
 rw[d] at hx hy ⊢;exact Nat.xor_lt_two_pow hx hy
lemma Fw:∀ (L x y:ℕ),x < 64^L->y < 64^L ->
  (∀ l < L,c4 x l=c4 y l)->x=y:=by
 intro L;induction L with
 | zero =>
  intro x y hx hy _;simp at hx hy;omega
 | succ L ih =>
  intro x y hx hy d;have hx':x/64 < 64^L:=cn (by simpa[cp,cq] using hx);have hy':y/64 < 64^L:=cn (by simpa[cp,cq] using hy);have h0:x % 64=y % 64:=by simpa[q7] using d 0 (BG L)
  have hdiv:x/64=y/64:=ih (x/64) (y/64) hx' hy' (fun l hl=>by
   simpa[q6] using d (l+1) (BH hl))
  omega
lemma Qy {aa ab ba bb:ℕ} (h1:aa <= 1) (h2:ab <= 1) (h3:ba <= 1) (h4:bb <= 1)
  (ha:¬(aa=1/\ab=1)) (hb:¬(ba=1/\bb=1)) :
  let d:=(aa&&&(1^^^(ba|||bb)))|||(ba&&&(1^^^(aa|||ab)))
  d <= 1/\d+((aa|||ab)&&&(ba|||bb))=(aa|||ba)|||(ab&&&bb):=by
 rcases de.mp h1 with rfl | rfl <;>
 rcases de.mp h2 with rfl | rfl <;>
 rcases de.mp h3 with rfl | rfl <;>
 rcases de.mp h4 with rfl | rfl <;>
 first | exact False.elim (ha ⟨rfl,rfl⟩) | exact False.elim (hb ⟨rfl,rfl⟩) | decide
lemma Sa {aa ab ba bb:ℕ} (h1:aa <= 1) (h2:ab <= 1) (h3:ba <= 1) (h4:bb <= 1)
  (ha:¬(aa=1/\ab=1)) (hb:¬(ba=1/\bb=1)) :
  let d:=(ab&&&(1^^^(ba|||bb)))|||(bb&&&(1^^^(aa|||ab)))
  d <= 1/\d+((aa|||ab)&&&(ba|||bb))=(aa&&&ba)|||(ab|||bb):=by
 rcases de.mp h1 with rfl | rfl <;>
 rcases de.mp h2 with rfl | rfl <;>
 rcases de.mp h3 with rfl | rfl <;>
 rcases de.mp h4 with rfl | rfl <;>
 first | exact False.elim (ha ⟨rfl,rfl⟩) | exact False.elim (hb ⟨rfl,rfl⟩) | decide
lemma T7 (a b:ℕ):a <= a|||b:=by
 have go:∀ k x y:ℕ,x < 2^k->y < 2^k->(x|||y)=x+(y&&&(x^^^(x|||y))):=by
  intro k;induction k with
  | zero=>intro x y hx hy;simp at hx hy;subst hx hy;rfl
  | succ k ih =>
   intro x y hx hy;have hx':x/2 < 2^k:=cn (by simpa[cp,cq] using hx);have hy':y/2 < 2^k:=cn (by simpa[cp,cq] using hy);have hih:=ih (x/2) (y/2) hx' hy'
   have hd1:(x|||y)/2=(x/2)|||(y/2):=by
    apply aw;intro r;simp only[Nat.testBit_div_two,ar]
   have hd2:(y&&&(x^^^(x|||y)))/2=(y/2)&&&((x/2)^^^((x/2)|||(y/2))):=by
    apply aw;intro r;simp only[Nat.testBit_div_two,ap,ay,ar]
   have h1:∀ n:ℕ,n % 2=(n.testBit 0).toNat:=by
    intro n;rw[Nat.testBit_zero];rcases Nat.mod_two_eq_zero_or_one n with h | h<;>simp[h]
   have hm:(x|||y) % 2=x % 2+(y&&&(x^^^(x|||y))) % 2:=by
    rw[h1,h1,h1,ar,ap,ay,ar]
    cases x.testBit 0<;>cases y.testBit 0<;>decide
   omega
 have d:max a b < 2^(max a b+1) :=
  Nat.lt_trans (Nat.lt_succ_self (max a b)) (Nat.lt_two_pow_self)
 have h:=go (max a b+1) a b
  (lt_of_le_of_lt (le_max_left a b) d)
  (lt_of_le_of_lt (le_max_right a b) d)
 omega
lemma K2 (a b:ℕ):a&&&b <= a:=by
 have h:a=(a&&&b)|||a:=by
  apply aw;intro r;simp only[ar,ap]
  cases a.testBit r<;>cases b.testBit r<;>rfl
 conv_rhs=>rw[h]
 exact T7 (a&&&b) a
lemma At (a b:ℕ):a&&&b <= b:=by
 rw[bp];exact K2 b a
end BitPacked
section MaskOps
def f1 (M a b:ℕ):ad ℕ:=({a&&&b,a|||b}:ad ℕ).filter (fun z=>z≠0/\z≠M)
def g5 (M a:ℕ):ad ℕ:=({M^^^a}:ad ℕ).filter (fun z=>z≠0/\z≠M)
def j0 (M:ℕ) (av:ad ℕ) (x:ℕ):Prop:=x=0\/x=M\/x ∈ av
lemma Hq (M a b:ℕ):f1 M a b=f1 M b a:=by
 simp[f1,bp,bn,Finset.pair_comm]
lemma s4 (M a b:ℕ):(a&&&b)&&&M=(a&&&M)&&&(b&&&M):=by
 apply aw;intro r;simp only[ap]
 cases a.testBit r<;>cases b.testBit r<;>cases M.testBit r<;>rfl
lemma t5 (M a b:ℕ):(a|||b)&&&M=(a&&&M)|||(b&&&M):=by
 apply aw;intro r;simp only[ap,ar]
 cases a.testBit r<;>cases b.testBit r<;>cases M.testBit r<;>rfl
lemma P0 {M M':ℕ} (d:M'&&&M=M') (a:ℕ):(M^^^a)&&&M'=M'^^^(a&&&M'):=by
 apply aw;intro r;have hm:=congrArg (fun n=>n.testBit r) d;simp only[ap,ay] at hm ⊢;revert hm;cases M'.testBit r<;>cases M.testBit r<;>cases a.testBit r<;>simp
lemma F2 {M x:ℕ} (h:x&&&M=x):x|||M=M:=by
 apply aw;intro r;have hm:=congrArg (fun n=>n.testBit r) h;simp only[ap,ar] at hm ⊢;revert hm;cases x.testBit r<;>cases M.testBit r<;>simp
lemma Aq {M M':ℕ} (av:ad ℕ) {a b z:ℕ}
  (ha:j0 M' av (a&&&M')) (hb:j0 M' av (b&&&M'))
  (hz:z ∈ f1 M a b) :
  j0 M' av (z&&&M') \/
  (∃ a' ∈ av,∃ b' ∈ av,a'≠b'/\(z&&&M') ∈ f1 M' a' b'):=by
 simp only[f1,bk,bj,bl] at hz
 by_cases h0:z&&&M'=0
 . exact inl (inl h0)
 . by_cases h1:z&&&M'=M'
   . exact inl (inr (inl h1))
   . rcases hz.1 with rfl | rfl
     . rw[s4] at h0 h1 ⊢;rcases ha with ha0 | ha1 | e
       . simp[ha0] at h0
       . left;rw[ha1,bp,s4];simpa[co] using hb
       . rcases hb with hb0 | hb1 | d
         . simp[hb0] at h0
         . left;rw[hb1,bo,co];exact inr (inr e)
         . by_cases he:a&&&M'=b&&&M'
           . left;rw[he,co];exact inr (inr d)
           . exact inr ⟨a&&&M',e,b&&&M',d,he,
              bk.mpr ⟨by simp,h0,h1⟩⟩
     . rw[t5] at h0 h1 ⊢;rcases ha with ha0 | ha1 | e
       . left;rw[ha0,cx];exact hb
       . rw[ha1,bn,F2 (by rw[bo,co])] at h1;exact absurd rfl h1
       . rcases hb with hb0 | hb1 | d
         . left;rw[hb0,cw];exact inr (inr e)
         . rw[hb1,F2 (by rw[bo,co])] at h1;exact absurd rfl h1
         . by_cases he:a&&&M'=b&&&M'
           . left;rw[he,Nat.or_self];exact inr (inr d)
           . exact inr ⟨a&&&M',e,b&&&M',d,he,
              bk.mpr ⟨by simp,h0,h1⟩⟩
lemma Ar {M M':ℕ} (d:M'&&&M=M') (av:ad ℕ) {a z:ℕ}
  (ha:j0 M' av (a&&&M')) (hz:z ∈ g5 M a) :
  j0 M' av (z&&&M')\/(∃ a' ∈ av,(z&&&M') ∈ g5 M' a'):=by
 simp only[g5,bk,bl] at hz;rcases hz with ⟨rfl,_⟩;rw[P0 d];rcases ha with ha0 | ha1 | e
 . left;right;left;simp[ha0]
 . left;left;simp[ha1]
 . by_cases h0:M'^^^(a&&&M')=0
   . exact inl (inl h0)
   . by_cases h1:M'^^^(a&&&M')=M'
     . exact inl (inr (inl h1))
     . exact inr ⟨a&&&M',e,bk.mpr ⟨dg _,h0,h1⟩⟩
def g1 (M' w:ℕ):ac:=decide (w&&&M'=0\/w&&&M'=M')
lemma v0 (M' w:ℕ):g1 M' w=true<->(w&&&M'=0\/w&&&M'=M'):=by
 unfold g1;simp
lemma Oe {M M' f:ℕ} (z1:M'&&&M=M')
  (zc:f&&&M'≠0) (zb:f&&&M'≠M') :
  ∀ (zs:W ℕ) (s:ad ℕ) (av:ad ℕ),
   j8 (f1 M) (g5 M) f zs s ->
   (∀ w ∈ s,j0 M' av (w&&&M')) ->
   ∃ m,m+(s.filter (fun w=>g1 M' w=true)).card <= zs.length /\
    k9 (f1 M') (g5 M') (f&&&M') m av:=by
 intro zs;induction zs with
 | nil =>
  intro s av y n;change s={f} at y;subst y
  have zf:g1 M' f=false:=by
   cases h:g1 M' f
   . rfl
   . rcases (v0 M' f).mp h with h0 | h1
     . exact absurd h0 zc
     . exact absurd h1 zb
  have zg:({f}:ad ℕ).filter (fun w=>g1 M' w=true)=∅:=by
   ext x;simp only[bk,bl,Finset.notMem_empty,iff_false,not_and];rintro rfl;simp[zf]
  refine ⟨0,by simp[zg],?_⟩;rcases n f (dg _) with h0 | h1 | hm
  . exact absurd h0 zc
  . exact absurd h1 zb
  . exact hm
 | cons z zs ih =>
  intro s av y n;rcases y with ⟨s',⟨A,d,ze,zd,hs,rfl⟩,u⟩;have z2:z ∉ d:=fun hm=>zd (hs ▸ bx _ hm)
  have e:∀ w ∈ d,j0 M' av (w&&&M'):=fun w hw =>
   n w (hs ▸ bx _ hw)
  rcases ze with ⟨a,b,hab,rfl,hz⟩ | ⟨a,rfl,hz⟩
  . have q:a ∈ s:=hs ▸ bz _ (by simp);have z0:b ∈ s:=hs ▸ bz _ (by simp);have k:=n a q;have p:=n b z0
    have g:(s.filter (fun w=>g1 M' w=true)).card <=
      (d.filter (fun w=>g1 M' w=true)).card +
      (if g1 M' a=true then 1 else 0)+(if g1 M' b=true then 1 else 0):=by
     rw[hs,Finset.filter_union]
     have hu:=ci (({a,b}:ad ℕ).filter (fun w=>g1 M' w=true))
      (d.filter (fun w=>g1 M' w=true))
     have hpair:(({a,b}:ad ℕ).filter (fun w=>g1 M' w=true)).card <=
       (if g1 M' a=true then 1 else 0)+(if g1 M' b=true then 1 else 0):=by
      rw[BD,Finset.filter_singleton];split_ifs
      . exact le_trans (cy _ _) (by simp)
      . simp
      . simp
      . simp
     omega
    have hcard_s':((insert z d).filter (fun w=>g1 M' w=true)).card =
      (d.filter (fun w=>g1 M' w=true)).card+(if g1 M' z=true then 1 else 0):=by
     rw[BD];split_ifs with hf
     . rw[bw (fun hm=>z2 (bk.mp hm).1)]
     . simp
    have r:g1 M' a=true->g1 M' b=true->g1 M' z=true:=by
     intro j l;rw[v0] at j l ⊢;simp only[f1,bk,bj,bl] at hz;rcases hz.1 with rfl | rfl
     . rw[s4];rcases j with h1 | h1<;>rcases l with h2 | h2<;>simp[h1,h2]
     . rw[t5];rcases j with h1 | h1<;>rcases l with h2 | h2<;>simp[h1,h2]
    by_cases t:g1 M' a=true\/g1 M' b=true\/g1 M' z=true
    . have i:j0 M' av (z&&&M'):=by
       rcases t with j | l | v
       . rcases (v0 M' a).mp j with h0 | h1
         . simp only[f1,bk,bj,bl] at hz;rcases hz.1 with rfl | rfl
           . rw[s4,h0];left;simp
           . rw[t5,h0,cx];exact p
         . simp only[f1,bk,bj,bl] at hz;rcases hz.1 with rfl | rfl
           . rw[s4,h1,bp,bo,co];exact p
           . rw[t5,h1,bn,F2 (by rw[bo,co])];right;left;rfl
       . rcases (v0 M' b).mp l with h0 | h1
         . simp only[f1,bk,bj,bl] at hz;rcases hz.1 with rfl | rfl
           . rw[s4,h0];left;simp
           . rw[t5,h0,cw];exact k
         . simp only[f1,bk,bj,bl] at hz;rcases hz.1 with rfl | rfl
           . rw[s4,h1,bo,co];exact k
           . rw[t5,h1,F2 (by rw[bo,co])];right;left;rfl
       . rcases (v0 M' z).mp v with h0 | h1
         . exact inl h0
         . exact inr (inl h1)
      have hinv':∀ w ∈ insert z d,j0 M' av (w&&&M'):=fun w hw =>
       (bj.mp hw).elim (fun he=>he ▸ i) (e w)
      obtain ⟨m',hm',hb'⟩:=ih (insert z d) av u hinv';refine ⟨m',?_,hb'⟩;simp only[bh]
      cases j:g1 M' a<;>cases l:g1 M' b
      . simp only[j,l,ae,↓reduceIte] at g hcard_s';omega
      . simp only[j,l,ae,↓reduceIte] at g hcard_s';omega
      . simp only[j,l,ae,↓reduceIte] at g hcard_s';omega
      . have v:=r j l;simp only[j,l,v,↓reduceIte] at g hcard_s';omega
    . push Not at t
      obtain ⟨j,l,v⟩:=t;have hfa':g1 M' a=false:=dj.mpr j;have hfb':g1 M' b=false:=dj.mpr l;have hfz':g1 M' z=false:=dj.mpr v;simp only[hfa',hfb',hfz',ae,↓reduceIte,Nat.add_zero] at g hcard_s';rcases Aq av k p hz with i | ⟨a',ha',b',hb',hab',hz'⟩
      . have hinv':∀ w ∈ insert z d,j0 M' av (w&&&M'):=fun w hw =>
         (bj.mp hw).elim (fun he=>he ▸ i) (e w)
        obtain ⟨m',hm',hbm'⟩:=ih (insert z d) av u hinv';exact ⟨m',by simp only[bh];omega,hbm'⟩
      . have hinv':∀ w ∈ insert z d,j0 M' (insert (z&&&M') av) (w&&&M'):=by
         intro w hw;rcases bj.mp hw with rfl | hw'
         . exact inr (inr (cj _ _))
         . rcases e w hw' with h0 | h1 | hm
           . exact inl h0
           . exact inr (inl h1)
           . exact inr (inr (c0 hm))
        obtain ⟨m',hm',hbm'⟩:=ih (insert z d) (insert (z&&&M') av) u hinv'
        exact ⟨m'+1,by simp only[bh];omega,
         inr (inl ⟨a',ha',b',hb',hab',z&&&M',hz',hbm'⟩)⟩
  . have q:a ∈ s:=hs ▸ bz _ (by simp);have k:=n a q;have za:z=M^^^a:=(bl.mp (bk.mp hz).1)
    have o:g1 M' z=g1 M' a:=by
     rw[za,Bool.eq_iff_iff,v0,v0,P0 z1];constructor
     . rintro (h0 | h1)
       . right;have:=congrArg (M'^^^·) h0;simpa[<- BO] using this
       . left;have:=congrArg (M'^^^·) h1;simpa[<- BO] using this
     . rintro (h0 | h1)
       . right;simp[h0]
       . left;simp[h1]
    have g:(s.filter (fun w=>g1 M' w=true)).card <=
      (d.filter (fun w=>g1 M' w=true)).card+(if g1 M' a=true then 1 else 0):=by
     rw[hs,Finset.filter_union,Finset.filter_singleton]
     have hu:=ci (if g1 M' a=true then {a} else ∅)
      (d.filter (fun w=>g1 M' w=true))
     split_ifs at hu ⊢<;>simp only[cg,Finset.card_empty] at hu<;>omega
    have hcard_s':((insert z d).filter (fun w=>g1 M' w=true)).card =
      (d.filter (fun w=>g1 M' w=true)).card+(if g1 M' a=true then 1 else 0):=by
     rw[BD,o];split_ifs with hf
     . rw[bw (fun hm=>z2 (bk.mp hm).1)]
     . simp
    by_cases j:g1 M' a=true
    . have i:j0 M' av (z&&&M'):=by
       rcases (v0 M' z).mp (o ▸ j) with h0 | h1
       . exact inl h0
       . exact inr (inl h1)
      have hinv':∀ w ∈ insert z d,j0 M' av (w&&&M'):=fun w hw =>
       (bj.mp hw).elim (fun he=>he ▸ i) (e w)
      obtain ⟨m',hm',hb'⟩:=ih (insert z d) av u hinv';exact ⟨m',by simp only[bh];omega,hb'⟩
    . rcases Ar z1 av k hz with i | ⟨a',ha',hz'⟩
      . have hinv':∀ w ∈ insert z d,j0 M' av (w&&&M'):=fun w hw =>
         (bj.mp hw).elim (fun he=>he ▸ i) (e w)
        obtain ⟨m',hm',hb'⟩:=ih (insert z d) av u hinv';exact ⟨m',by simp only[bh];omega,hb'⟩
      . have hinv':∀ w ∈ insert z d,j0 M' (insert (z&&&M') av) (w&&&M'):=by
         intro w hw;rcases bj.mp hw with rfl | hw'
         . exact inr (inr (cj _ _))
         . rcases e w hw' with h0 | h1 | hm
           . exact inl h0
           . exact inr (inl h1)
           . exact inr (inr (c0 hm))
        obtain ⟨m',hm',hb'⟩:=ih (insert z d) (insert (z&&&M') av) u hinv'
        exact ⟨m'+1,by simp only[bh];omega,
         inr (inr ⟨a',ha',z&&&M',hz',hb'⟩)⟩
end MaskOps
section Encoding
def E4:W ac->ℕ
 | []=>0
 | b::l=>b.toNat+2*E4 l
lemma Bn (l:W ac) (i:ℕ):(E4 l).testBit i=l.getD i false:=by
 induction l generalizing i with
 | nil=>simp[E4]
 | cons b l ih =>
  cases i with
  | zero=>simp only[E4,Nat.testBit_zero,BK];cases b<;>simp
  | succ i =>
   rw[Nat.testBit_add_one,BL,<- ih i];congr 1;simp only[E4];cases b
   . simp
   . simp;omega
def u6 (d:W (ℕ×ℕ)) (w:ℕ):ℕ:=E4 (d.map fun pq=>w.testBit pq.1)
def u5 (d:W (ℕ×ℕ)) (w:ℕ):ℕ:=E4 (d.map fun pq=>w.testBit pq.2)
lemma Gv {α:Type} (l:W α) (f:α->ac) (r:ℕ) :
  (l.map f).getD r false=if h:r < l.length then f l[r] else false:=by
 simp only[c2,CG]
 by_cases h:r < l.length
 . simp[h]
 . simp[h]
lemma s5 (d:W (ℕ×ℕ)) (w r:ℕ) :
  (u6 d w).testBit r=if h:r < d.length then w.testBit d[r].1 else false:=by
 rw[u6,Bn,Gv]
lemma v3 (d:W (ℕ×ℕ)) (w r:ℕ) :
  (u5 d w).testBit r=if h:r < d.length then w.testBit d[r].2 else false:=by
 rw[u5,Bn,Gv]
lemma Tj (d:W (ℕ×ℕ)) (a b:ℕ):u6 d (a&&&b)=u6 d a&&&u6 d b:=by
 apply aw;intro r;rw[ap,s5,s5,s5];split_ifs<;>simp
lemma Tu (d:W (ℕ×ℕ)) (a b:ℕ):u6 d (a|||b)=u6 d a|||u6 d b:=by
 apply aw;intro r;rw[ar,s5,s5,s5];split_ifs<;>simp
lemma Th (d:W (ℕ×ℕ)) (a b:ℕ):u5 d (a&&&b)=u5 d a&&&u5 d b:=by
 apply aw;intro r;rw[ap,v3,v3,v3];split_ifs<;>simp
lemma Ts (d:W (ℕ×ℕ)) (a b:ℕ):u5 d (a|||b)=u5 d a|||u5 d b:=by
 apply aw;intro r;rw[ar,v3,v3,v3];split_ifs<;>simp
lemma Tk {M:ℕ} {d:W (ℕ×ℕ)} (hM:∀ pq ∈ d,M.testBit pq.1=true) (a:ℕ) :
  u6 d (M^^^a)=(2^d.length - 1)^^^u6 d a:=by
 apply aw;intro r;rw[ay,ax,s5,s5]
 by_cases hr:r < d.length
 . simp[hr,hM _ (cf hr)]
 . simp[hr]
lemma Ti {M:ℕ} {d:W (ℕ×ℕ)} (hM:∀ pq ∈ d,M.testBit pq.2=true) (a:ℕ) :
  u5 d (M^^^a)=(2^d.length - 1)^^^u5 d a:=by
 apply aw;intro r;rw[ay,ax,v3,v3]
 by_cases hr:r < d.length
 . simp[hr,hM _ (cf hr)]
 . simp[hr]
def P5 (M d:ℕ) (cells:W ℕ):W (ℕ×ℕ) :=
 (cells.filter fun b=>M.testBit b&&d.testBit b).flatMap fun p =>
  (cells.filter fun b=>M.testBit b&&!d.testBit b).map fun q=>(p,q)
def Bz (pq:ℕ×ℕ):ac :=
 AE (pq.1/6) (pq.2/6)||AE (pq.1 % 6) (pq.2 % 6)
def w3 (M d:ℕ) (cells:W ℕ):W (ℕ×ℕ) :=
 let pos:=cells.filter fun b=>M.testBit b&&d.testBit b
 let neg:=cells.filter fun b=>M.testBit b&&!d.testBit b
 (pos.flatMap fun p=>(neg.filter fun q=>Bz (p,q)).map fun q=>(p,q)) ++
 (pos.flatMap fun p=>(neg.filter fun q=>!Bz (p,q)).map fun q=>(p,q))
lemma Ax (M d:ℕ) (cells:W ℕ) (pq:ℕ×ℕ) :
  pq ∈ w3 M d cells<->pq ∈ P5 M d cells:=by
 simp only[w3,P5,br,BI,az,cd];constructor
 . rintro (⟨p,hp,q,⟨hq,_⟩,rfl⟩ | ⟨p,hp,q,⟨hq,_⟩,rfl⟩)
   . exact ⟨p,hp,q,hq,rfl⟩
   . exact ⟨p,hp,q,hq,rfl⟩
 . rintro ⟨p,hp,q,hq,rfl⟩
   cases ha:Bz (p,q)
   . right;exact ⟨p,hp,q,⟨hq,by simp[ha]⟩,rfl⟩
   . left;exact ⟨p,hp,q,⟨hq,ha⟩,rfl⟩
lemma Ha (M d:ℕ) (cells:W ℕ) :
  ∀ pq ∈ w3 M d cells,
   M.testBit pq.1=true/\d.testBit pq.1=true /\
   M.testBit pq.2=true/\d.testBit pq.2=false:=by
 intro pq e;rw[Ax] at e;simp only[P5,BI,az,cd,ah,cm] at e;rcases e with ⟨p,⟨_,i,g⟩,q,⟨_,h,f⟩,rfl⟩;exact ⟨i,g,h,f⟩
end Encoding
structure G where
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
 ws:W G
 deriving DecidableEq
inductive a8 where
 | nil:a8
 | cons:G->ℕ->ℕ->ℕ->ℕ->a8->a8
section FastEval
def E6 (n:ℕ) (f:ℕ->ac):ac:=f n
lemma Db (n:ℕ) (f:ℕ->ac):E6 n f=f n:=rfl
def l4 (x y:ac):ac:=AA (motive:=fun _=>ac) y true x
lemma C6 (x y:ac):l4 x y=(x||y):=by cases x<;>rfl
lemma h8 (x y:ac):AA (motive:=fun _=>ac) y true x=(x||y):=by cases x<;>rfl
lemma Bt {a b:ℕ} (h:∀ r,a.testBit r=true->b.testBit r=true):a<=b:=by
 have c:a|||b=b:=by
  apply aw;intro r;rw[ar];cases d:a.testBit r
  . simp
  . simp[h r d]
 rw[<- c];exact T7 a b
lemma X4 {α}(a b:α):(if false=true then a else b)=b:=rfl
lemma Tr (x y:ac):(if x=true then true else y)=(x||y):=by cases x<;>rfl
lemma Qz {c t:ac}(h:AA false t c=true):c=true/\t=true:=by cases c<;>simp_all
lemma Ra {c t:ac}(e:c=true)(d:t=true):AA false t c=true:=by rw[e];exact d
def l8 (a b c d:ℕ):ac:=AA (AA (AA (AA true false (ble d a)) true (beq c a)) true (beq b a)) true (beq a 0)
def q2 (a b c:ℕ):ac:=AA (AA (AA true false (ble c a)) true (beq b a)) true (beq a 0)
lemma Tl (c a b s:ℕ)(h:c=0\/c=a\/c=b\/c < s):l8 c a b s=true:=by unfold l8;simp only[n7];rcases h with rfl | h | h | hlt;{simp};{subst h;simp[beq_eq]};{subst h;simp[beq_eq]};{have d:ble s c=false:=by{cases e:ble s c;{rfl};{have:=ble_eq.mp e;omega}};split_ifs<;>simp_all}
lemma Ta (c a s:ℕ)(h:c=0\/c=a\/c < s):q2 c a s=true:=by unfold q2;simp only[n7];rcases h with rfl | h | hlt;{simp};{subst h;simp[beq_eq]};{have d:ble s c=false:=by{cases e:ble s c;{rfl};{have:=ble_eq.mp e;omega}};split_ifs<;>simp_all}
lemma W0 (c a b s:ℕ):l8 c a b s=true<->c=0\/a=c\/b=c\/c < s:=by unfold l8;simp only[n7];by_cases i:beq c 0=true;{simp[beq_eq.mp i]};{simp only[i,X4];have h0':c≠0:=fun e=>i (beq_eq.mpr e);by_cases h:beq a c=true;{simp[beq_eq.mp h]};{simp only[h,X4];have ha':a≠c:=fun e=>h (beq_eq.mpr e);by_cases g:beq b c=true;{simp[beq_eq.mp g]};{simp only[g,X4];have hb':b≠c:=fun e=>g (beq_eq.mpr e);cases d:ble s c;{have f:c < s:=by{by_contra hge;have:ble s c=true:=ble_eq.mpr (by omega);rw[this] at d;cases d};simp[h0',ha',hb',f]};{have hle:s<=c:=ble_eq.mp d;simp[h0',ha',hb',show ¬ c < s by omega]}}}}
def d7 (b:ac)(a:G):ℕ:=AA a.s0 a.s1 b
def c6 (c:ac)(b:W G):ℕ:=AN 0 (fun d _ a=>oQ (d7 c d) a) b
lemma F7 (d:ac):c6 d []=0:=rfl
lemma j2 (d:ac)(w:G)(c:W G):c6 d (w::c)=(d7 d w)|||c6 d c:=rfl
lemma m4 (d:ac)(c e:W G):c6 d (c++e)=c6 d c|||c6 d e:=by induction c with | nil=>simp[F7] | cons x xs f=>simp[j2,f,bm]
lemma n3 (d:ac)(l:W G):c6 d l.reverse=c6 d l:=by induction l with | nil=>rfl | cons x xs c=>rw[bf,m4,c,j2,j2,F7,cw,bn]
lemma o5 (d:ac)(c:W G)(r:ℕ):(c6 d c).testBit r=c.any (fun w=>(d7 d w).testBit r):=by induction c with | nil=>simp[F7] | cons w c e=>simp[j2,e]
def b6 (b:W G):ℕ:=AN 0 (fun c _ a=>oQ c.s0 a) b
def b7 (b:W G):ℕ:=AN 0 (fun c _ a=>oQ c.s1 a) b
lemma j1 (c:W G):b6 c=c6 false c:=by induction c with | nil=>rfl | cons w c d=>change oQ w.s0 (b6 c)=oQ w.s0 (c6 false c);rw[d]
lemma L8 (c:W G):b7 c=c6 true c:=by induction c with | nil=>rfl | cons w c d=>change oQ w.s1 (b7 c)=oQ w.s1 (c6 true c);rw[d]
def g4:W G->ℕ | []=>0 | w::tl=>oQ w.tt (g4 tl)
lemma O4 {w:G}{c:W G}(e:w ∈ c){r:ℕ}(g:w.tt.testBit r=true):(g4 c).testBit r=true:=by induction c with | nil=>cases e | cons x tl f =>{simp only[g4,f5,ar,af];rcases bd.mp e with rfl | d;{exact inl g};{exact inr (f d)}}
lemma Gm {w:G}{e:W G}(d:w ∈ e):w.tt<=g4 e :=
 Bt (fun _ c=>O4 d c)
lemma Py {x:ℕ}{w:G}{f:W G}(e:w ∈ f):oQ x w.tt<=oQ x (g4 f) :=
 Bt fun r h=>by
  simp only[f5,ar,af] at h ⊢
  rcases h with c | d
  . exact inl c
  . exact inr (O4 e d)
lemma Pz {a b:G}{g:W G}(d:a ∈ g)(c:b ∈ g):oQ a.tt b.tt<=g4 g :=
 Bt fun r h=>by
  simp only[f5,ar,af] at h
  rcases h with f | e
  . exact O4 d f
  . exact O4 c e
def d8:W G->ℕ | []=>0 | w::tl=>w.s1|||d8 tl
def c5:W G->ℕ | []=>0 | w::tl=>(w.s1&&&d8 tl)|||c5 tl
lemma U7 (c d:W G):d8 (c++d)=d8 c|||d8 d:=by induction c with | nil=>simp[d8] | cons w tl e=>simp[d8,e,bm]
lemma Bl (d c:W G):c5 (d++c)=(d8 d&&&d8 c)|||c5 d|||c5 c:=by induction d with | nil=>simp[d8,c5] | cons w e f=>simp only[cl,c5,d8,U7,f];apply aw;intro r;simp only[ar,ap];cases w.s1.testBit r<;>cases (d8 e).testBit r<;>cases (d8 c).testBit r<;>cases (c5 e).testBit r<;>cases (c5 c).testBit r<;>rfl
lemma Bi (l:W G):d8 l.reverse=d8 l:=by induction l with | nil=>rfl | cons w tl c=>rw[bf,U7,c];simp[d8,bn]
lemma u8 (c:W G):d8 c=b7 c:=by induction c with | nil=>rfl | cons w d e=>change w.s1|||d8 d=oQ w.s1 (b7 d);rw[e];rfl
lemma He (l:W G):c5 l.reverse=c5 l:=by induction l with | nil=>rfl | cons w tl c=>rw[bf,Bl,Bi,c];simp only[d8,c5,cw,CA];rw[bp,bn]
lemma Bj (c:W G)(r:ℕ):(d8 c).testBit r=c.any (fun w=>w.s1.testBit r):=by induction c with | nil=>simp[d8] | cons w tl d=>simp[d8,d]
lemma O6 (i:W G)(r:ℕ):(c5 i).testBit r=false->∀ e ∈ i,∀ t ∈ i,e.s1.testBit r=true->t.s1.testBit r=true->e=t:=by induction i with | nil=>intro _ _ h;cases h | cons w q s =>{intro h e l t j p o;simp only[c5,ar,ap,Bool.or_eq_false_iff,Bool.and_eq_false_iff] at h;rcases bd.mp l with rfl | d<;>rcases bd.mp j with rfl | c;{rfl};{exfalso;have m:(d8 q).testBit r=true:=by{rw[Bj,ca];exact⟨t,c,o⟩};rcases h.1 with g | f;{rw[p] at g;cases g};{rw[m] at f;cases f}};{exfalso;have m:(d8 q).testBit r=true:=by{rw[Bj,ca];exact⟨e,d,p⟩};rcases h.1 with g | f;{rw[o] at g;cases g};{rw[m] at f;cases f}};{exact s h.2 e d t c p o}}
def v7 (d:W G)(a b:ℕ)(f:ℕ->ℕ->ac):ac:=AN (fun a b=>f a b) (fun e _ c a b=>c (oQ a e.s1) (oQ b (aQ a e.s1))) d a b
lemma D2 (c:W G):∀ s d k,v7 c s d k=k (s|||d8 c) (d|||(s&&&d8 c)|||c5 c):=by induction c with | nil=>intro s d k;simp[v7,d8,c5] | cons w e f =>{intro s d k;change v7 e (oQ s w.s1) (oQ d (aQ s w.s1)) k=_;rw[f];congr 1;{simp only[d8,f5,bm]};{simp only[d8,c5,f5,i7];apply aw;intro r;simp only[ar,ap];cases s.testBit r<;>cases w.s1.testBit r<;>cases d.testBit r<;>cases (d8 e).testBit r<;>cases (c5 e).testBit r<;>rfl}}
def j5 (a:ℕ)(b:G):ac:=beq (aQ a b.s0) 0||beq (aQ a b.a0) 0
def C1 (a:ℕ)(b:G):ℕ:=if beq (aQ a b.s0) 0 then (if beq (aQ a b.a0) 0 then b.s1 else b.a0) else b.s0
def k7 (d:ℕ):W G->ℕ | []=>0 | w::tl=>C1 d w|||k7 d tl
lemma Gk (c:ℕ)(d e:W G):k7 c (d++e)=k7 c d|||k7 c e:=by induction d with | nil=>simp[k7] | cons w tl f=>simp[k7,f,bm]
lemma Pw (c:ℕ)(l:W G):k7 c l.reverse=k7 c l:=by induction l with | nil=>rfl | cons w tl d=>rw[bf,Gk,d];simp[k7,bn]
lemma Qc (c:ℕ)(d:W G)(r:ℕ):(k7 c d).testBit r=d.any (fun w=>(C1 c w).testBit r):=by induction d with | nil=>simp[k7] | cons w tl e=>simp[k7,e]
def k6 (b:ℕ)(e:W G)(a:ℕ)(f:ℕ->ac):ac:=AN f (fun d _ c a=>AA (AA false (c (oQ a d.s0)) (beq (aQ b d.a0) 0)) (AA (c (oQ a d.a0)) (c (oQ a d.s1)) (beq (aQ b d.a0) 0)) (beq (aQ b d.s0) 0)) e a
lemma Bk (c:ℕ)(e:W G):∀ d k,k6 c e d k=(e.all (j5 c)&&k (d|||k7 c e)):=by induction e with | nil=>intro d k;simp[k6,k7] | cons w f g =>{intro d k;change AA (motive:=fun _=>ac) (AA false (k6 c f (oQ d w.s0) k) (beq (aQ c w.a0) 0)) (AA (k6 c f (oQ d w.a0) k) (k6 c f (oQ d w.s1) k) (beq (aQ c w.a0) 0)) (beq (aQ c w.s0) 0)=_;simp only[n7,g,all_cons,j5,C1,k7,f5,bm];cases beq (aQ c w.s0) 0<;>cases beq (aQ c w.a0) 0<;>simp}
def i6 (a:ℕ)(c:W G):ac:=v7 c 0 0 fun _ e=>let b:=xor a e;k6 b c 0 fun d=>beq d a
lemma L0 (c:ℕ)(d:W G):i6 c d=(d.all (j5 (c^^^c5 d))&&beq (k7 (c^^^c5 d) d) c):=by unfold i6;rw[D2,Bk];simp
def w4 (b a h g d c:ℕ):ac:=let e:=oQ a h;AA (AA (let f:=oQ a g;AA (beq (oQ f c) b) true (beq (oQ f d) b)) true (beq (oQ e c) b)) true (beq (oQ e d) b)
def b8 (c b a:W G):W G:=c.reverse++(b.reverse++a)
def J1 (d:ℕ)(b:W G):ac:=AN false (fun c _ a=>AA a true (beq d c.tt)) b
lemma M5 (z:ℕ)(c:W G):J1 z c=(c.map G.tt).contains z:=by induction c with | nil=>rfl | cons x d e=>change AA (motive:=fun _=>ac) (J1 z d) true (beq z x.tt)=_;rw[n7,e,cb,AM];have f:beq z x.tt=(z==x.tt):=rfl;rw[f];cases z==x.tt<;>simp
def n5 (a b:ℕ)(c:W G):ac:=AA (AA (AA true false (J1 b c)) false (beq b a)) false (beq b 0)
def I2 (b:ℕ)(a:W G):ac:=AA (AA true false (J1 b a)) false (beq b 0)
def I5 (a c:ℕ)(b:W G):ac:=AA (AA true false (J1 c b)) false (beq c a)
lemma Gw {c z:ℕ}{d:W G}(g:z≠0)(f:z≠c)(e:z ∉ d.map G.tt):n5 c z d=true:=by unfold n5;simp only[n7,M5];have l:beq z 0=false:=by{cases h:beq z 0;{rfl};{exact absurd (beq_eq.mp h) g}};have j:beq z c=false:=by{cases h:beq z c;{rfl};{exact absurd (beq_eq.mp h) f}};have i:(d.map G.tt).contains z=false:=by{cases h:(d.map G.tt).contains z;{rfl};{exact absurd (bv.mp h) e}};simp only[l,j,i,X4]
lemma Oi {c z:ℕ}{d:W G}(h:n5 c z d=true):I2 z d=true:=by unfold n5 at h;unfold I2;simp only[n7] at h ⊢;cases h0:beq z 0<;>cases h1:beq z c<;>cases hm:J1 z d<;>simp_all
lemma Oq {c z:ℕ}{d:W G}(h:n5 c z d=true):I5 c z d=true:=by unfold n5 at h;unfold I5;simp only[n7] at h ⊢;cases h0:beq z 0<;>cases h1:beq z c<;>cases hm:J1 z d<;>simp_all
def El (c a:W G)(d:W G->ac):ac:=AN (fun a=>d a) (fun e _ b a=>b (e::a)) c a
lemma Uk (d:W G):∀ c k,El d c k=k (d.reverse++c):=by induction d with | nil=>intro _ _;rfl | cons x d e=>intro c k;change El d (x::c) k=_;rw[e];simp
def l7 (a:ℕ)(b:W G):ac:=AN false (fun c d _=>AN (beq c.tt a) (fun _ _ _=>false) d) b
lemma L3 (c:ℕ)(d:W G):l7 c d=(d.map G.tt==[c]):=by cases d with | nil=>rfl | cons a t =>{cases t with | nil=>simp[l7];rfl | cons _ _=>simp[l7]}
def X8 (b:W G):ℕ:=AN 0 (fun _ _ a=>succ a) b
lemma C2 (c:W G):X8 c=c.length:=by induction c with | nil=>rfl | cons _ _ d=>change X8 _+1=_+1;rw[d]
def s6 (a g d c e f b:ℕ)(j k:G)(n:G->ac):ac:=AG false (fun g _=>AG false (fun d _=>AG false (fun c _=>AG false (fun e _=>AG false (fun f _=>AG false (fun b _=>AG false (fun l _=>AG false (fun m _=>AG false (fun h _=>AG false (fun i _=>n ⟨g,d,c,e,f,b,l,m,h,i⟩) (add (xor a h) 1)) (add (oQ l m) 1)) (add (aQ j.b k.b) 1)) (add (oQ j.a k.a) 1)) (add b 1)) (add f 1)) (add e 1)) (add c 1)) (add d 1)) (add g 1)
def s8 (a g d c e f b:ℕ)(j k:G)(n:G->ac):ac:=AG false (fun g _=>AG false (fun d _=>AG false (fun c _=>AG false (fun e _=>AG false (fun f _=>AG false (fun b _=>AG false (fun l _=>AG false (fun m _=>AG false (fun h _=>AG false (fun i _=>n ⟨g,d,c,e,f,b,l,m,h,i⟩) (add (xor a h) 1)) (add (oQ l m) 1)) (add (oQ j.b k.b) 1)) (add (aQ j.a k.a) 1)) (add b 1)) (add f 1)) (add e 1)) (add c 1)) (add d 1)) (add g 1)
def A0 (d e:ℕ) (ws:W G):ac :=
 AN (motive:=fun _=>ac) false
  (fun a t _=>AN (motive:=fun _=>ac)
   (l4 (AE a.tt d) (AE a.tt e))
   (fun b t2 _=>AN (motive:=fun _=>ac)
    (l4 (AE (AD a.tt b.tt) d) (AE (AF a.tt b.tt) d))
    (fun _ _ _=>false) t2)
   t)
  ws
def C3 (f d e:ℕ) (ws:W G):ac :=
 AN (motive:=fun _=>ac) false
  (fun a t _=>AN (motive:=fun _=>ac)
   (l4 (AE a.tt d) (AE a.tt e))
   (fun b t2 _=>AN (motive:=fun _=>ac)
    (E6 (AD a.tt b.tt) fun ab =>
     E6 (AF a.tt b.tt) fun aob =>
      l4 (AE a.tt d)
      (l4 (AE b.tt d)
      (l4 (AE ab d)
      (l4 (AE aob d)
      (l4 (AE ab e)
      (l4 (AE aob e)
       (E6 (AI f a.tt) fun na =>
       E6 (AI f b.tt) fun nb =>
        l4 (AE (AD na b.tt) d)
        (l4 (AE (AF na b.tt) d)
        (l4 (AE (AD a.tt nb) d)
           (AE (AF a.tt nb) d))))))))))
    (fun c t3 _=>AN (motive:=fun _=>ac)
     (E6 (AD a.tt b.tt) fun ab =>
      E6 (AF a.tt b.tt) fun aob =>
       l4 (AE a.tt d)
       (l4 (AE b.tt d)
       (l4 (AE c.tt d)
       (l4 (AE (AD ab c.tt) d)
       (l4 (AE (AF aob c.tt) d)
       (l4 (AE (AF ab c.tt) d)
       (l4 (AE (AD aob c.tt) d)
       (l4 (AE (AF (AD a.tt c.tt) b.tt) d)
       (l4 (AE (AD (AF a.tt c.tt) b.tt) d)
       (l4 (AE (AF (AD b.tt c.tt) a.tt) d)
         (AE (AD (AF b.tt c.tt) a.tt) d)))))))))))
     (fun _ _ _=>false) t3)
    t2)
   t)
  ws
def Z:W G->a8
 | []=>.nil
 | w::tl=>.cons w (b7 tl) (b6 tl) (c5 tl) (oQ w.tt (g4 tl)) (Z tl)
def Cc (l:a8):W G:=a8.rec (motive:=fun _=>W G) [] (fun w _ _ _ _ _ ih=>w::ih) l
lemma Gg (c:W G):Cc (Z c)=c:=by
 induction c with
 | nil=>rfl
 | cons w d e=>change w::Cc (Z d)=w::d;rw[e]
def W8 (ws:W G) (s1 s0 dup q:ℕ) (sl:a8) (k:ℕ->ℕ->ℕ->ℕ->a8->ac):ac :=
 AN (motive:=fun _=>ℕ->ℕ->ℕ->ℕ->a8->ac) k
  (fun w _ ih s1 s0 dup q sl =>
   ih (oQ w.s1 s1) (oQ w.s0 s0) (oQ dup (aQ w.s1 s1)) (oQ w.tt q)
    (.cons w s1 s0 dup (oQ w.tt q) sl))
  ws s1 s0 dup q sl
def Cq (ws:W G) (k:ℕ->ℕ->ℕ->ℕ->a8->ac):ac :=
 El ws [] fun rws=>W8 rws 0 0 0 0 .nil k
def D4 (z:ℕ) (ws:W G) (s1 s0 dup q:ℕ) (sl:a8) (k:ℕ->ℕ->ℕ->ℕ->a8->ac):ac :=
 AN (motive:=fun _=>ℕ->ℕ->ℕ->ℕ->a8->ac) k
  (fun w _ ih s1 s0 dup q sl =>
   AA
    (ih (oQ w.s1 s1) (oQ w.s0 s0) (oQ dup (aQ w.s1 s1)) (oQ w.tt q)
     (.cons w s1 s0 dup (oQ w.tt q) sl))
    false (beq z w.tt))
  ws s1 s0 dup q sl
def J0 (z:ℕ) (sl:a8):ac :=
 a8.rec (motive:=fun _=>ac) false
  (fun x _ _ _ q _ ih =>
   AA false (AA ih true (beq z x.tt)) (beq (aQ z q) z))
  sl
def H4 (z:ℕ) (g h:W G) (e:a8) (k:ℕ->ℕ->ℕ->ℕ->a8->ac):ac :=
 a8.rec (motive:=fun _=>ac)
  (D4 z h 0 0 0 0 .nil fun s1 s0 dup q sl1 =>
   D4 z g s1 s0 dup q sl1 k)
  (fun w d f dup q _ _ =>
   D4 z h (oQ w.s1 d) (oQ w.s0 f) (oQ dup (aQ w.s1 d)) q e fun s1 s0 dup' q' sl1 =>
    D4 z g s1 s0 dup' q' sl1 k)
  e
def x3 (z:ℕ) (a b:G) (e f:W G) (d:a8) (k:ℕ->ℕ->ℕ->ℕ->a8->ac):ac :=
 AA
  (AA
   (AA
    (AA (H4 z e f d k) false (J0 z d))
    false (beq z b.tt))
   false (beq z a.tt))
  false (beq z 0)
def x5 (e z:ℕ) (a b:G) (f g:W G) (d:a8) (k:ℕ->ℕ->ℕ->ℕ->a8->ac):ac :=
 AA
  (AA
   (AA
    (AA (H4 z f g d k) false (J0 z d))
    false (beq z b.tt))
   false (beq z a.tt))
  false (beq z e)
lemma Si (d:W G):∀ c k,
  W8 d (b7 c) (b6 c) (c5 c) (g4 c) (Z c) k =
  k (b7 (d.reverse++c)) (b6 (d.reverse++c)) (c5 (d.reverse++c)) (g4 (d.reverse++c)) (Z (d.reverse++c)):=by
 induction d with
 | nil=>intro _ _;rfl
 | cons w e f =>
  intro c k
  have g:oQ (c5 c) (aQ w.s1 (b7 c))=c5 (w::c):=by
   rw[<- u8];change c5 c|||(w.s1&&&d8 c)=(w.s1&&&d8 c)|||c5 c;exact bn _ _
  change W8 e (b7 (w::c)) (b6 (w::c)) (oQ (c5 c) (aQ w.s1 (b7 c))) (g4 (w::c)) (Z (w::c)) k=_;rw[g,f];simp only[bf,be,List.singleton_append]
lemma L4 (ws:W G) (k:ℕ->ℕ->ℕ->ℕ->a8->ac) :
  Cq ws k=k (b7 ws) (b6 ws) (c5 ws) (g4 ws) (Z ws):=by
 unfold Cq;rw[Uk];simp only[AH];change W8 ws.reverse (b7 []) (b6 []) (c5 []) (g4 []) (Z []) k=_;rw[Si];simp only[List.reverse_reverse,AH]
lemma Gq (z:ℕ) (d:W G):∀ c k,
  D4 z d (b7 c) (b6 c) (c5 c) (g4 c) (Z c) k =
  (!(d.map G.tt).contains z&&k (b7 (d.reverse++c)) (b6 (d.reverse++c)) (c5 (d.reverse++c)) (g4 (d.reverse++c)) (Z (d.reverse++c))):=by
 induction d with
 | nil=>intro _ _;simp[D4]
 | cons w e f =>
  intro c k
  have g:oQ (c5 c) (aQ w.s1 (b7 c))=c5 (w::c):=by
   rw[<- u8];change c5 c|||(w.s1&&&d8 c)=(w.s1&&&d8 c)|||c5 c;exact bn _ _
  change AA (motive:=fun _=>ac)
   (D4 z e (b7 (w::c)) (b6 (w::c)) (oQ (c5 c) (aQ w.s1 (b7 c))) (g4 (w::c)) (Z (w::c)) k)
   false (beq z w.tt)=_
  rw[g,f];simp only[bf,be,List.singleton_append,cb,AM];have hq:beq z w.tt=(z==w.tt):=rfl;rw[hq];cases z==w.tt<;>simp
lemma Q4 (z:ℕ) (c:W G):J0 z (Z c)=(c.map G.tt).contains z:=by
 induction c with
 | nil=>rfl
 | cons x d ih =>
  change AA (motive:=fun _=>ac) false (AA (J0 z (Z d)) true (beq z x.tt)) (beq (aQ z (oQ x.tt (g4 d))) z)=_;rw[ih,cb,AM]
  cases hq:beq (aQ z (oQ x.tt (g4 d))) z
  . dsimp only;cases hm:(List.map G.tt (x::d)).contains z
    . simp only[cb,AM] at hm;exact hm.symm
    . exfalso;obtain ⟨w,hw,rfl⟩:=az.mp (bv.mp hm)
      have hb:aQ w.tt (oQ x.tt (g4 d))=w.tt:=aw fun r=>by
       rw[i7,ap];cases e:w.tt.testBit r
       . simp
       . have h1:=O4 (c:=x::d) hw e;simp only[g4,f5] at h1 ⊢;rw[ak];exact h1
      rw[beq_eq.mpr hb] at hq;cases hq
  . have f:beq z x.tt=(z==x.tt):=rfl;simp only[f];cases z==x.tt<;>simp
lemma O3 (z:ℕ) (f g e:W G) (k:ℕ->ℕ->ℕ->ℕ->a8->ac) :
  H4 z f g (Z e) k =
  (!((f.map G.tt).contains z||(g.map G.tt).contains z) &&
   k (b7 (b8 f g e)) (b6 (b8 f g e)) (c5 (b8 f g e)) (g4 (b8 f g e)) (Z (b8 f g e))):=by
 have h1:∀ s1 s0 d q sl,
   s1=b7 e->s0=b6 e->d=c5 e->q=g4 e->sl=Z e ->
   (D4 z g s1 s0 d q sl fun s1' s0' d' q' sl1=>D4 z f s1' s0' d' q' sl1 k) =
   (!((f.map G.tt).contains z||(g.map G.tt).contains z) &&
    k (b7 (b8 f g e)) (b6 (b8 f g e)) (c5 (b8 f g e)) (g4 (b8 f g e)) (Z (b8 f g e))):=by
  rintro _ _ _ _ _ rfl rfl rfl rfl rfl;rw[Gq];simp only[Gq,b8]
  cases (f.map G.tt).contains z<;>cases (g.map G.tt).contains z<;>simp
 unfold H4;cases e with
 | nil=>exact h1 0 0 0 0 .nil rfl rfl rfl rfl rfl
 | cons w tl =>
  dsimp only[Z]
  have gd:oQ (c5 tl) (aQ w.s1 (b7 tl))=c5 (w::tl):=by
   rw[<- u8];change c5 tl|||(w.s1&&&d8 tl)=(w.s1&&&d8 tl)|||c5 tl;exact bn _ _
  exact h1 (oQ w.s1 (b7 tl)) (oQ w.s0 (b6 tl)) (oQ (c5 tl) (aQ w.s1 (b7 tl))) (oQ w.tt (g4 tl)) (Z (w::tl)) rfl rfl gd rfl rfl
lemma Fn (z:ℕ) {ws e f d:W G} {a b:G}
  (h:ws=e.reverse++a::(f.reverse++b::d)) :
  (ws.map G.tt).contains z =
  (beq z a.tt||beq z b.tt||(e.map G.tt).contains z||(f.map G.tt).contains z||(d.map G.tt).contains z):=by
 have g:∀ x y:ℕ,beq x y=(x==y):=fun _ _=>rfl;simp only[g];rw[h];simp only[AW,BT,cb,BE,AM,BC]
 cases z==a.tt<;>cases z==b.tt<;>cases (e.map G.tt).contains z<;>cases (f.map G.tt).contains z<;>cases (d.map G.tt).contains z<;>rfl
lemma O5 (z:ℕ) {ws e f d:W G} {a b:G}
  (h:ws=e.reverse++a::(f.reverse++b::d)) (k:ℕ->ℕ->ℕ->ℕ->a8->ac) :
  x3 z a b e f (Z d) k =
  (I2 z ws&&k (b7 (b8 e f d)) (b6 (b8 e f d)) (c5 (b8 e f d)) (g4 (b8 e f d)) (Z (b8 e f d))):=by
 unfold x3 I2;rw[Q4,O3,M5,Fn z h]
 cases beq z 0<;>cases beq z a.tt<;>cases beq z b.tt<;>cases (e.map G.tt).contains z<;>cases (f.map G.tt).contains z<;>cases (d.map G.tt).contains z<;>simp
lemma O7 (g z:ℕ) {ws e f d:W G} {a b:G}
  (h:ws=e.reverse++a::(f.reverse++b::d)) (k:ℕ->ℕ->ℕ->ℕ->a8->ac) :
  x5 g z a b e f (Z d) k =
  (I5 g z ws&&k (b7 (b8 e f d)) (b6 (b8 e f d)) (c5 (b8 e f d)) (g4 (b8 e f d)) (Z (b8 e f d))):=by
 unfold x5 I5;rw[Q4,O3,M5,Fn z h]
 cases beq z g<;>cases beq z a.tt<;>cases beq z b.tt<;>cases (e.map G.tt).contains z<;>cases (f.map G.tt).contains z<;>cases (d.map G.tt).contains z<;>simp
def r6 (d:ℕ) (ws:a8) (e:ℕ) (k:ℕ->ac):ac :=
 a8.rec (motive:=fun _=>ℕ->ac) k
  (fun w _ _ _ _ _ ih e =>
   AA
    (AA false (ih (oQ e w.s0)) (beq (aQ d w.a0) 0))
    (AA (ih (oQ e w.a0)) (ih (oQ e w.s1)) (beq (aQ d w.a0) 0))
    (beq (aQ d w.s0) 0))
  ws e
lemma Gt (c:ℕ) (e:a8):∀ d k,r6 c e d k=k6 c (Cc e) d k:=by
 induction e with
 | nil=>intro _ _;rfl
 | cons w _ _ _ _ f g =>
  intro d k
  change AA (motive:=fun _=>ac)
   (AA false (r6 c f (oQ d w.s0) k) (beq (aQ c w.a0) 0))
   (AA (r6 c f (oQ d w.a0) k) (r6 c f (oQ d w.s1) k) (beq (aQ c w.a0) 0))
   (beq (aQ c w.s0) 0)=_
  simp only[g];rfl
def P1 (e:ℕ) (sl:a8):ac :=
 a8.rec (motive:=fun _=>ac) (beq 0 e)
  (fun w s1 _ d _ _ _ =>
   let d':=oQ d (aQ w.s1 s1)
   AA (r6 (xor e d') sl 0 fun f=>beq f e) (beq (oQ w.s1 s1) e) (beq d' e)) sl
lemma Fo (d:ℕ) (ws:W G) (h:c5 ws=d):i6 d ws=beq (b7 ws) d:=by
 rw[L0,h,CB];have ha:ws.all (j5 0)=true:=bu.mpr fun w _=>by simp[j5]
 have hv:∀ l:W G,k7 0 l=b7 l:=fun l=>by
  induction l with
  | nil=>rfl
  | cons w tl ih=>simp only[k7,C1,i7,Nat.zero_and,Nat.beq_refl,↓reduceIte,ih];rfl
 rw[ha,hv ws];simp
lemma Qg (d:ℕ) (ws:W G) :
  P1 d (Z ws)=i6 d ws:=by
 cases ws with
 | nil=>unfold P1 Z;rw[L0];simp[k7]
 | cons w tl =>
  unfold P1;dsimp only[Z]
  have hd:oQ (c5 tl) (aQ w.s1 (b7 tl))=c5 (w::tl):=by
   rw[<- u8];change c5 tl|||(w.s1&&&d8 tl)=(w.s1&&&d8 tl)|||c5 tl;exact bn _ _
  rw[hd];cases hq:beq (c5 (w::tl)) d
  . change r6 (xor d (c5 (w::tl))) (Z (w::tl)) 0 (fun e=>beq e d)=_;rw[Gt,Gg,Bk,L0];simp
  . exact (Fo d (w::tl) (beq_eq.mp hq)).symm
def H1 (g l f i:ℕ) (j k:W G) (h:a8):ac :=
 let finish (s3 d3:ℕ):ac :=
  AA
   (let d:=xor g d3
    let go (m:ℕ):ac :=
     k6 d j m fun c1 =>
     k6 d k c1 fun U =>
     r6 d h U fun c3=>beq c3 g
    AA
     (AA false (go l) (beq (aQ d i) 0))
     (AA (go i) (go f) (beq (aQ d i) 0))
     (beq (aQ d l) 0))
   (beq s3 g) (beq d3 g)
 a8.rec (motive:=fun _=>ac)
  (v7 j f 0 fun s1 d1=>v7 k s1 d1 fun s2 d2=>finish s2 d2)
  (fun w e _ pdup _ _ _ =>
   v7 j (oQ f (oQ w.s1 e)) (oQ (oQ pdup (aQ w.s1 e)) (aQ f (oQ w.s1 e))) fun s1 d1 =>
    v7 k s1 d1 fun s2 d2=>finish s2 d2)
  h
lemma Hp (h x:ℕ):beq (aQ h x) 0=decide (h&&&x=0):=by
 by_cases hx:h&&&x=0
 . simp[hx]
 . simp only[hx,decide_false,i7];cases hb:(h&&&x).beq 0 with | false=>rfl | true=>exact absurd (beq_eq.mp hb) hx
lemma u9 (w:G) (tl:W G):oQ (c5 tl) (aQ w.s1 (b7 tl))=c5 (w::tl):=by
 rw[<- u8];change c5 tl|||(w.s1&&&d8 tl)=(w.s1&&&d8 tl)|||c5 tl;exact bn _ _
lemma Hd (h g:ℕ) (e f d:W G) (n1:ℕ) :
  (k6 h e n1 fun c1=>k6 h f c1 fun U=>r6 h (Z d) U fun c3=>beq c3 g) =
  ((b8 e f d).all (j5 h)&&beq (n1|||k7 h (b8 e f d)) g):=by
 simp only[b8,Gt,Gg,Bk,all_append,all_reverse,Gk,Pw,bm,Bool.and_assoc]
lemma T5 (d s3 d3:ℕ) (ws:W G) (go:ℕ->ac) (hs:s3=b7 ws) (hd:d3=c5 ws)
  (hg:∀ h,h=d^^^c5 ws->go h=(ws.all (j5 h)&&beq (k7 h ws) d)) :
  AA (go (xor d d3)) (beq s3 d) (beq d3 d)=i6 d ws:=by
 subst hs hd;cases hq:beq (c5 ws) d
 . rw[L0,w5,hg _ rfl]
 . exact (Fo d ws (beq_eq.mp hq)).symm
lemma Ai (i:ℕ) (f:G) (e g d:W G) :
  H1 i f.s0 f.s1 f.a0 e g (Z d)=i6 i (f::b8 e g d):=by
 let goF (h:ℕ):ac :=
  let go n1:=k6 h e n1 fun c1=>k6 h g c1 fun U=>r6 h (Z d) U fun c3=>beq c3 i
  AA (AA false (go f.s0) (beq (aQ h f.a0) 0)) (AA (go f.a0) (go f.s1) (beq (aQ h f.a0) 0)) (beq (aQ h f.s0) 0)
 have k:∀ h,h=i^^^c5 (f::b8 e g d)->goF h=((f::b8 e g d).all (j5 h)&&beq (k7 h (f::b8 e g d)) i):=fun h _=>by
  dsimp only[goF];simp only[Hd,Hp,j5,C1,all_cons,k7]
  by_cases hs0:h&&&f.s0=0<;>by_cases ha0:h&&&f.a0=0<;>simp[hs0,ha0]
 have j:∀ ps pd,ps=d8 d->pd=c5 d ->
   (((f.s1|||ps)|||d8 e)|||d8 g)=b7 (f::b8 e g d) /\
   (((pd|||(f.s1&&&ps))|||((f.s1|||ps)&&&d8 e)|||c5 e)|||(((f.s1|||ps)|||d8 e)&&&d8 g)|||c5 g)=c5 (f::b8 e g d):=by
  rintro _ _ rfl rfl;rw[<- u8];simp only[b8,c5,d8,Bl,U7,He,Bi];constructor
  . apply aw;intro r;simp only[ar];cases f.s1.testBit r<;>cases (d8 e).testBit r<;>cases (d8 g).testBit r<;>cases (d8 d).testBit r<;>rfl
  . apply aw;intro r;simp only[ar,ap];cases f.s1.testBit r<;>cases (d8 e).testBit r<;>cases (c5 e).testBit r<;>cases (d8 g).testBit r<;>cases (c5 g).testBit r<;>cases (d8 d).testBit r<;>cases (c5 d).testBit r<;>rfl
 unfold H1;cases d with
 | nil=>dsimp only[Z];rw[D2,D2];have ⟨a,b⟩:=j 0 0 rfl rfl;exact T5 i _ _ (f::b8 e g []) goF (by simpa[cw] using a) (by simpa[cw,CA,cx] using b) k
 | cons w tl=>dsimp only[Z];rw[D2,D2];have hp:oQ w.s1 (b7 tl)=d8 (w::tl):=(u8 (w::tl)).symm;have ⟨a,b⟩:=j _ _ hp (u9 w tl);exact T5 i _ _ (f::b8 e g (w::tl)) goF a b k
def J9 (h n g m:ℕ) (e:G) (j k:W G) (f:a8):ac :=
 let finish (s3 d3:ℕ):ac :=
  AA
   (let d:=xor h d3
    let go (l:ℕ):ac :=
     AA
      (AA false
       (k6 d j (oQ l e.s0) fun c1 =>
       k6 d k c1 fun U =>
       r6 d f U fun c3=>beq c3 h)
       (beq (aQ d e.a0) 0))
      (AA
       (k6 d j (oQ l e.a0) fun c1 =>
       k6 d k c1 fun U =>
       r6 d f U fun c3=>beq c3 h)
       (k6 d j (oQ l e.s1) fun c1 =>
       k6 d k c1 fun U =>
       r6 d f U fun c3=>beq c3 h)
       (beq (aQ d e.a0) 0))
      (beq (aQ d e.s0) 0)
    AA
     (AA false (go n) (beq (aQ d m) 0))
     (AA (go m) (go g) (beq (aQ d m) 0))
     (beq (aQ d n) 0))
   (beq s3 h) (beq d3 h)
 a8.rec (motive:=fun _=>ac)
  (v7 j (oQ g e.s1) (aQ g e.s1) fun s1 d1=>v7 k s1 d1 fun s2 d2=>finish s2 d2)
  (fun w i _ pdup _ _ _ =>
   v7 j (oQ (oQ g e.s1) (oQ w.s1 i)) (oQ (oQ (aQ g e.s1) (oQ pdup (aQ w.s1 i))) (aQ (oQ g e.s1) (oQ w.s1 i))) fun s1 d1 =>
    v7 k s1 d1 fun s2 d2=>finish s2 d2)
  f
lemma Aj (i:ℕ) (f c:G) (e g d:W G) :
  J9 i f.s0 f.s1 f.a0 c e g (Z d)=i6 i (f::c::b8 e g d):=by
 let goF (h:ℕ):ac :=
  let go n1:=AA
   (AA false (k6 h e (oQ n1 c.s0) fun c1=>k6 h g c1 fun U=>r6 h (Z d) U fun c3=>beq c3 i) (beq (aQ h c.a0) 0))
   (AA (k6 h e (oQ n1 c.a0) fun c1=>k6 h g c1 fun U=>r6 h (Z d) U fun c3=>beq c3 i)
    (k6 h e (oQ n1 c.s1) fun c1=>k6 h g c1 fun U=>r6 h (Z d) U fun c3=>beq c3 i) (beq (aQ h c.a0) 0))
   (beq (aQ h c.s0) 0)
  AA (AA false (go f.s0) (beq (aQ h f.a0) 0)) (AA (go f.a0) (go f.s1) (beq (aQ h f.a0) 0)) (beq (aQ h f.s0) 0)
 have k:∀ h,h=i^^^c5 (f::c::b8 e g d)->goF h=((f::c::b8 e g d).all (j5 h)&&beq (k7 h (f::c::b8 e g d)) i):=fun h _=>by
  dsimp only[goF];simp only[Hd,Hp,j5,C1,all_cons,k7]
  by_cases hs0:h&&&f.s0=0<;>by_cases ha0:h&&&f.a0=0<;>by_cases cs0:h&&&c.s0=0<;>by_cases ca0:h&&&c.a0=0<;>simp[hs0,ha0,cs0,ca0,bm]
 have j:∀ ps pd,ps=d8 d->pd=c5 d ->
   ((((f.s1|||c.s1)|||ps)|||d8 e)|||d8 g)=b7 (f::c::b8 e g d) /\
   (((((f.s1&&&c.s1)|||pd)|||((f.s1|||c.s1)&&&ps))|||(((f.s1|||c.s1)|||ps)&&&d8 e)|||c5 e)|||((((f.s1|||c.s1)|||ps)|||d8 e)&&&d8 g)|||c5 g)=c5 (f::c::b8 e g d):=by
  rintro _ _ rfl rfl;rw[<- u8];simp only[b8,c5,d8,Bl,U7,He,Bi];constructor
  . apply aw;intro r;simp only[ar];cases f.s1.testBit r<;>cases c.s1.testBit r<;>cases (d8 e).testBit r<;>cases (d8 g).testBit r<;>cases (d8 d).testBit r<;>rfl
  . apply aw;intro r;simp only[ar,ap];cases f.s1.testBit r<;>cases c.s1.testBit r<;>cases (d8 e).testBit r<;>cases (c5 e).testBit r<;>cases (d8 g).testBit r<;>cases (c5 g).testBit r<;>cases (d8 d).testBit r<;>cases (c5 d).testBit r<;>rfl
 unfold J9;cases d with
 | nil=>dsimp only[Z];rw[D2,D2];have ⟨a,b⟩:=j 0 0 rfl rfl;exact T5 i _ _ (f::c::b8 e g []) goF (by simpa[f5,cw] using a) (by simpa[f5,i7,cw,CA,cx] using b) k
 | cons w tl=>dsimp only[Z];rw[D2,D2];have hp:oQ w.s1 (b7 tl)=d8 (w::tl):=(u8 (w::tl)).symm;have ⟨a,b⟩:=j _ _ hp (u9 w tl);exact T5 i _ _ (f::c::b8 e g (w::tl)) goF a b k
def S9 (d:ℕ) (k2:ℕ->ℕ->ac) (k3:ac) (v1 v2:ℕ) (sl:a8):ac :=
 a8.rec (motive:=fun _=>ac) (k2 v1 v2)
  (fun w _ _ _ _ _ ih =>
   AA (AA k3 ih (beq (aQ d w.a0) 0)) ih (beq (aQ d w.s0) 0)) sl
def S8 (d:ℕ) (k1:ℕ->ac) (k2:ℕ->ℕ->ac) (k3:ac) (v1:ℕ) (sl:a8):ac :=
 a8.rec (motive:=fun _=>ac) (k1 v1)
  (fun w _ _ _ _ tl ih =>
   AA (AA (S9 d k2 k3 v1 w.tt tl) ih (beq (aQ d w.a0) 0)) ih (beq (aQ d w.s0) 0)) sl
def Z7 (d:ℕ) (k0:ac) (k1:ℕ->ac) (k2:ℕ->ℕ->ac) (k3:ac) (sl:a8):ac :=
 a8.rec (motive:=fun _=>ac) k0
  (fun w _ _ _ _ tl ih =>
   AA (AA (S8 d k1 k2 k3 w.tt tl) ih (beq (aQ d w.a0) 0)) ih (beq (aQ d w.s0) 0)) sl
lemma Tn (d:ℕ) (k2:ℕ->ℕ->ac) (k3:ac) (v1 v2:ℕ) (ws:W G) :
  S9 d k2 k3 v1 v2 (Z ws)=match ws.filter (fun w=>!j5 d w) with | []=>k2 v1 v2 | _::_=>k3:=by
 induction ws with
 | nil=>rfl
 | cons w tl ih =>
  change AA (motive:=fun _=>ac) (AA k3 (S9 d k2 k3 v1 v2 (Z tl)) (beq (aQ d w.a0) 0)) (S9 d k2 k3 v1 v2 (Z tl)) (beq (aQ d w.s0) 0)=_;have hc:(!j5 d w)=!(beq (aQ d w.s0) 0||beq (aQ d w.a0) 0):=rfl;rw[BU,ih,hc];cases beq (aQ d w.s0) 0<;>cases beq (aQ d w.a0) 0<;>simp
lemma Tm (e:ℕ) (k1:ℕ->ac) (k2:ℕ->ℕ->ac) (k3:ac) (v1:ℕ) (ws:W G) :
  S8 e k1 k2 k3 v1 (Z ws)=match ws.filter (fun w=>!j5 e w) with | []=>k1 v1 | [d]=>k2 v1 d.tt | _::_::_=>k3:=by
 induction ws with
 | nil=>rfl
 | cons w tl ih =>
  change AA (motive:=fun _=>ac) (AA (S9 e k2 k3 v1 w.tt (Z tl)) (S8 e k1 k2 k3 v1 (Z tl)) (beq (aQ e w.a0) 0)) (S8 e k1 k2 k3 v1 (Z tl)) (beq (aQ e w.s0) 0)=_;have hc:(!j5 e w)=!(beq (aQ e w.s0) 0||beq (aQ e w.a0) 0):=rfl;rw[BU,ih,Tn,hc];cases beq (aQ e w.s0) 0<;>cases beq (aQ e w.a0) 0<;>simp
  cases tl.filter (fun w=>!j5 e w)<;>rfl
lemma Im (e:ℕ) (k0:ac) (k1:ℕ->ac) (k2:ℕ->ℕ->ac) (k3:ac) (ws:W G) :
  Z7 e k0 k1 k2 k3 (Z ws)=match ws.filter (fun w=>!j5 e w) with | []=>k0 | [d]=>k1 d.tt | [d,j]=>k2 d.tt j.tt | _::_::_::_=>k3:=by
 induction ws with
 | nil=>rfl
 | cons w tl ih =>
  change AA (motive:=fun _=>ac) (AA (S8 e k1 k2 k3 w.tt (Z tl)) (Z7 e k0 k1 k2 k3 (Z tl)) (beq (aQ e w.a0) 0)) (Z7 e k0 k1 k2 k3 (Z tl)) (beq (aQ e w.s0) 0)=_;have hc:(!j5 e w)=!(beq (aQ e w.s0) 0||beq (aQ e w.a0) 0):=rfl;rw[BU,ih,Tm,hc];cases beq (aQ e w.s0) 0<;>cases beq (aQ e w.a0) 0<;>simp
  cases tl.filter (fun w=>!j5 e w) with
  | nil=>rfl
  | cons a l1=>cases l1<;>rfl
def P4 (d:ℕ) (sl:a8):ac :=
 a8.rec (motive:=fun _=>ac) false (fun a _ _ _ _ _ _=>beq a.tt d) sl
lemma Be (d:ℕ) {ws:W G} (h:ws.length=1):P4 d (Z ws)=l7 d ws:=by
 cases ws with
 | nil=>simp at h
 | cons a tl=>cases tl with | nil=>rfl | cons _ _=>simp at h
def I6 (f d e:ℕ) (sl:a8):ac :=
 a8.rec (motive:=fun _=>ac) false
  (fun a _ _ _ _ t _ =>
   a8.rec (motive:=fun _=>ac)
    (AA (beq a.tt e) true (beq a.tt d))
    (fun b _ _ _ _ t2 _ =>
     a8.rec (motive:=fun _=>ac)
      (let ab:=aQ a.tt b.tt;let aob:=oQ a.tt b.tt
       AA (AA (AA (AA (AA (AA
        (let na:=xor f a.tt;let nbw:=xor f b.tt
        AA (AA (AA (beq (oQ a.tt nbw) d) true (beq (aQ a.tt nbw) d))
         true (beq (oQ na b.tt) d)) true (beq (aQ na b.tt) d))
        true (beq aob e)) true (beq ab e))
        true (beq aob d)) true (beq ab d)) true (beq b.tt d)) true (beq a.tt d))
      (fun c _ _ _ _ t3 _ =>
       a8.rec (motive:=fun _=>ac)
        (let ab:=aQ a.tt b.tt;let aob:=oQ a.tt b.tt
         AA (AA (AA (AA (AA (AA (AA (AA (AA (AA
          (beq (aQ (oQ b.tt c.tt) a.tt) d) true (beq (oQ (aQ b.tt c.tt) a.tt) d))
          true (beq (aQ (oQ a.tt c.tt) b.tt) d)) true (beq (oQ (aQ a.tt c.tt) b.tt) d))
          true (beq (aQ aob c.tt) d)) true (beq (oQ ab c.tt) d))
          true (beq (oQ aob c.tt) d)) true (beq (aQ ab c.tt) d))
          true (beq c.tt d)) true (beq b.tt d)) true (beq a.tt d))
        (fun _ _ _ _ _ _ _=>false) t3)
      t2)
    t) sl
lemma T9 (f d e:ℕ) (ws:W G) :
  I6 f d e (Z ws)=C3 f d e ws:=by
 cases ws with
 | nil=>rfl
 | cons a t =>
  cases t with
  | nil=>rfl
  | cons b t2 =>
   cases t2 with
   | nil =>
    simp only[I6,C3,Z,E6,l4,h8,i7,f5,w5]
   | cons c t3 =>
    cases t3 with
    | nil =>
     simp only[I6,C3,Z,E6,l4,h8,i7,f5,w5]
    | cons _ _=>rfl
def U1 (g h d ls pz:ℕ)
  (kX:ℕ->ℕ->ℕ->a8->ac)
  (a:G) (m:W G) (j i:ℕ) (f:a8):ac :=
 let tt:=xor g a.tt
 AA false
  (let e:=sub pz a.c
   AA false
    (AA false
     (AA false
      (AA false
       (AA false
        (AA false
         (H4 tt m [] f fun s1 s0 dup q slr =>
          AG (motive:=fun _=>ac) false (fun tt _ =>
          AG (motive:=fun _=>ac) false (fun k _ =>
          AG (motive:=fun _=>ac) false (fun l _ =>
           let nw:G:=⟨tt,k,l,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩
           AG (motive:=fun _=>ac) false
            (fun e _=>kX tt e (oQ a.a0 s0) (.cons nw s1 s0 dup (oQ tt q) slr))
            (add e 1))
          (add (xor h a.hi) 1)) (add (xor h a.lo) 1)) (add tt 1))
         (AA true false (J0 tt f)))
        (AA true false (beq tt a.tt)))
       (AA true false (beq tt g)))
      (AA true false (beq tt 0)))
     (beq (aQ e d) d))
    (q2 ls a.tt tt))
  (beq (oQ (oQ j i) a.a0) h)
def U2 (j i f kQ ls pz:ℕ)
  (kX:ℕ->ℕ->ℕ->a8->ac) (sl:a8) (d:W G) (c9:ℕ):ac :=
 a8.rec (motive:=fun _=>W G->ℕ->ac) (fun _ _=>false)
  (fun a _ g _ _ h ih e d =>
   AA (ih (a::e) (oQ d a.s0))
    (AA (ih (a::e) (oQ d a.s0)) true (U1 j i f ls pz kX a e d g h))
    (beq (oQ kQ a.s1) i))
  sl d c9
def W1 (e f d kQ ls pz:ℕ)
  (kX:ℕ->ℕ->ℕ->a8->ac) (sl:a8):ac :=
 U2 e f d kQ ls pz kX sl [] 0
def U3 (i e d kQ ls pz:ℕ)
  (kX kY:ℕ->ℕ->ℕ->a8->ac)
  (a:G) (m:W G) (l j:ℕ) (g:a8):ac :=
 let tt:=xor i a.tt
 AA false
  (let f:=sub pz a.c
   AA false
    (let mkU (k:G->ℕ->ℕ->ℕ->ℕ->a8->ac):ac :=
     AA false
      (AA false
       (AA false
        (AA false
         (H4 tt m [] g fun s1 s0 dup q slr =>
          AG (motive:=fun _=>ac) false (fun tt _ =>
          AG (motive:=fun _=>ac) false (fun n _ =>
          AG (motive:=fun _=>ac) false (fun o _ =>
           k ⟨tt,n,o,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩ s1 s0 dup q slr)
          (add (xor e a.hi) 1)) (add (xor e a.lo) 1)) (add tt 1))
         (AA true false (J0 tt g)))
        (AA true false (beq tt a.tt)))
       (AA true false (beq tt i)))
      (AA true false (beq tt 0))
    AA
     (AA false
      (let h:=sub f a.c
       AA false
        (mkU fun nw s1 s0 dup q slr =>
         let as1:=oQ a.s1 s1;let as0:=oQ a.s0 s0;let adup:=oQ dup (aQ a.s1 s1);let aq:=oQ a.tt q
         AG (motive:=fun _=>ac) false
          (fun h _=>kX nw.tt h e (.cons nw as1 as0 adup (oQ nw.tt aq) (.cons a s1 s0 dup aq slr)))
          (add h 1))
        (beq (aQ h d) d))
      (beq (oQ kQ a.a0) e))
     true
     (let lY:=oQ l j
      AA false
       (AA false
        (AA false
         (mkU fun nw s1 s0 dup q slr =>
          AG (motive:=fun _=>ac) false
           (fun f _=>kY nw.tt f (oQ nw.s0 s0) (.cons nw s1 s0 dup (oQ nw.tt q) slr))
           (add f 1))
         (H1 e a.a0 a.s1 a.s0 m [] g))
        (AA (beq (oQ lY a.s0) e) true (beq (oQ lY a.a0) e)))
       (beq (oQ lY a.s1) e)))
    (beq (aQ f d) d))
  (q2 ls a.tt tt)
def U4 (j k e kQ ls pz:ℕ)
  (kX kY:ℕ->ℕ->ℕ->a8->ac) (sl:a8) (g:W G) (a7:ℕ):ac :=
 a8.rec (motive:=fun _=>W G->ℕ->ac) (fun _ _=>false)
  (fun a f _ _ _ i ih h d =>
   AA (ih (a::h) (oQ d a.s1)) true
    (U3 j k e kQ ls pz kX kY a h d f i))
  sl g a7
def W2 (e f d kQ ls pz:ℕ)
  (kX kY:ℕ->ℕ->ℕ->a8->ac) (sl:a8):ac :=
 U4 e f d kQ ls pz kX kY sl [] 0
def U5 (i h d sz:ℕ) (kU lX:ac) (ls pz:ℕ)
  (kY:ℕ->ℕ->ℕ->a8->ac)
  (kZ:ℕ->ℕ->ℕ->ℕ->a8->ac)
  (kP:ℕ->ℕ->ℕ->ℕ->a8->ac)
  (a:G) (l:W G) (k j:ℕ) (g:a8):ac :=
 let tt:=xor i a.tt
 AA false
  (let f:=sub pz a.c
   AA false
    (AA false
     (AA false
      (AA false
       (AA false
        (H4 tt l [] g fun s1 s0 dup q slr =>
         AG (motive:=fun _=>ac) false (fun tt _ =>
         AG (motive:=fun _=>ac) false (fun m _ =>
         AG (motive:=fun _=>ac) false (fun n _ =>
          let nw:G:=⟨tt,m,n,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩
          AA
           (let e:=sub f a.c
           AA false
            (let as1:=oQ a.s1 s1;let as0:=oQ a.s0 s0;let adup:=oQ dup (aQ a.s1 s1);let aq:=oQ a.tt q
             let ndup:=oQ adup (aQ nw.s1 as1)
             let nsl:=a8.cons nw as1 as0 adup (oQ nw.tt aq) (.cons a s1 s0 dup aq slr)
             AG (motive:=fun _=>ac) false (fun e _ =>
              AA
               (AA (kP tt e (succ sz) (oQ nw.s0 as0) nsl) (kZ tt e (oQ nw.s0 as0) ndup nsl) lX)
               (AA false (kY tt e (oQ nw.s0 as0) nsl) (J9 h a.a0 a.s1 a.s0 a l [] g))
               kU) (add e 1))
            (beq (aQ e d) d))
           true
           (AA false
            (let ndup:=oQ dup (aQ nw.s1 s1)
            let nsl:=a8.cons nw s1 s0 dup (oQ nw.tt q) slr
            AG (motive:=fun _=>ac) false (fun f _ =>
             AA (kP tt f sz (oQ nw.s0 s0) nsl) (kZ tt f (oQ nw.s0 s0) ndup nsl) kU) (add f 1))
            (beq (oQ (oQ k j) a.s1) h)))
         (add (xor h a.hi) 1)) (add (xor h a.lo) 1)) (add tt 1))
        (AA true false (J0 tt g)))
       (AA true false (beq tt a.tt)))
      (AA true false (beq tt i)))
     (AA true false (beq tt 0)))
    (beq (aQ f d) d))
  (q2 ls a.tt tt)
def U6 (j k e sz:ℕ) (kU lX:ac) (ls pz:ℕ)
  (kY:ℕ->ℕ->ℕ->a8->ac)
  (kZ:ℕ->ℕ->ℕ->ℕ->a8->ac)
  (kP:ℕ->ℕ->ℕ->ℕ->a8->ac)
  (sl:a8) (g:W G) (a7:ℕ):ac :=
 a8.rec (motive:=fun _=>W G->ℕ->ac) (fun _ _=>false)
  (fun a f _ _ _ i ih h d =>
   AA (ih (a::h) (oQ d a.s1)) true
    (U5 j k e sz kU lX ls pz kY kZ kP a h d f i))
  sl g a7
def W3 (e f d sz:ℕ) (kU lX:ac) (ls pz:ℕ)
  (kY:ℕ->ℕ->ℕ->a8->ac)
  (kZ:ℕ->ℕ->ℕ->ℕ->a8->ac)
  (kP:ℕ->ℕ->ℕ->ℕ->a8->ac)
  (sl:a8):ac :=
 U6 e f d sz kU lX ls pz kY kZ kP sl [] 0
abbrev f4:=G->G->ℕ->ℕ->W G->W G->a8->ℕ->ac
abbrev q3:=G->G->ℕ->ℕ->ℕ->ℕ->W G->W G->a8->ℕ->ac
abbrev G1:=G->G->W G->W G->a8->ℕ->ac
def E3 (i:ℕ) (hA hO:f4) (a:G) (att alo ahi:ℕ) (h:W G) (j:a8) (m0:W G) (a7:ℕ):ac :=
 a8.rec (motive:=fun _=>W G->ℕ->ac) (fun _ _=>false)
  (fun b d _ _ _ g ih f e =>
   AA
    (AA (ih (b::f) (oQ e b.s1))
     (AA (ih (b::f) (oQ e b.s1)) true (hO a b e d h f g (oQ att b.tt)))
     (beq (oQ (oQ e d) (xor (oQ alo b.lo) (oQ ahi b.hi))) i))
    true
    (AA false (hA a b e d h f g (aQ att b.tt))
     (beq (oQ (oQ e d) (xor (aQ alo b.lo) (aQ ahi b.hi))) i)))
  j m0 a7
def M9 (j ls:ℕ) (hO:f4) (a:G) (att alo ahi:ℕ) (i:W G) (h:a8) (m0:W G) (a7:ℕ):ac :=
 a8.rec (motive:=fun _=>W G->ℕ->ac) (fun _ _=>false)
  (fun b f _ _ q g ih e d =>
   AA
    (AA
     (AA (ih (b::e) (oQ d b.s1))
      (AA (ih (b::e) (oQ d b.s1)) true (hO a b d f i e g (oQ att b.tt)))
      (beq (oQ (oQ d f) (xor (oQ alo b.lo) (oQ ahi b.hi))) j))
     (ih (b::e) (oQ d b.s1)) (ble (oQ att b.tt) ls))
    false (ble (oQ att q) ls))
  h m0 a7
def W9 (j:ℕ) (hO:f4) (a:G) (att alo ahi:ℕ) (i:W G) (h:a8) (m0:W G) (a7:ℕ):ac :=
 a8.rec (motive:=fun _=>W G->ℕ->ac) (fun _ _=>false)
  (fun b e _ _ _ g ih f d =>
   AA (ih (b::f) (oQ d b.s1))
    (AA (ih (b::f) (oQ d b.s1)) true (hO a b d e i f g (oQ att b.tt)))
    (beq (oQ (oQ d e) (xor (oQ alo b.lo) (oQ ahi b.hi))) j))
  h m0 a7
def M8 (i ls:ℕ) (hA hO:f4) (a:G) (att alo ahi:ℕ) (h:W G) (j:a8) (m0:W G) (a7:ℕ):ac :=
 a8.rec (motive:=fun _=>W G->ℕ->ac) (fun _ _=>false)
  (fun b e _ _ q f ih g d =>
   AA
    (AA
     (AA (ih (b::g) (oQ d b.s1))
      (AA (ih (b::g) (oQ d b.s1)) true (hO a b d e h g f (oQ att b.tt)))
      (beq (oQ (oQ d e) (xor (oQ alo b.lo) (oQ ahi b.hi))) i))
     true
     (AA
      (AA
       (AA false (hA a b d e h g f (aQ att b.tt))
        (beq (oQ (oQ d e) (xor (aQ alo b.lo) (aQ ahi b.hi))) i))
       false (ble (aQ att b.tt) ls))
      false (ble b.tt ls)))
    (AA (W9 i hO a att alo ahi h f (b::g) (oQ d b.s1))
     (AA (W9 i hO a att alo ahi h f (b::g) (oQ d b.s1)) true (hO a b d e h g f (oQ att b.tt)))
     (beq (oQ (oQ d e) (xor (oQ alo b.lo) (oQ ahi b.hi))) i))
    (ble q ls))
  j m0 a7
def vB (i ls:ℕ) (hA hO:f4) (a:G) (att alo ahi:ℕ) (h:W G) (j:a8) (m0:W G) (a7:ℕ):ac :=
 a8.rec (motive:=fun _=>W G->ℕ->ac) (fun _ _=>false)
  (fun b d _ _ _ f ih g e =>
   AA (ih (b::g) (oQ e b.s1)) true
    (AA
     (AA
      (AA false (hO a b e d h g f (oQ att b.tt))
       (beq (oQ (oQ e d) (xor (oQ alo b.lo) (oQ ahi b.hi))) i))
      false (ble (oQ att b.tt) ls))
     (AA
      (AA false (hO a b e d h g f (oQ att b.tt))
       (beq (oQ (oQ e d) (xor (oQ alo b.lo) (oQ ahi b.hi))) i))
      true
      (AA false (hA a b e d h g f (aQ att b.tt))
       (beq (oQ (oQ e d) (xor (aQ alo b.lo) (aQ ahi b.hi))) i)))
     (beq b.tt ls)))
  j m0 a7
def vA (i ls:ℕ) (hA hO:f4) (a:G) (att alo ahi:ℕ) (h:W G) (j:a8) (m0:W G) (a7:ℕ):ac :=
 a8.rec (motive:=fun _=>W G->ℕ->ac) (fun _ _=>false)
  (fun b d _ _ _ f ih g e =>
   AA
    (AA (ih (b::g) (oQ e b.s1)) true
     (AA false (hO a b e d h g f (oQ att b.tt))
      (beq (oQ (oQ e d) (xor (oQ alo b.lo) (oQ ahi b.hi))) i)))
    true
    (AA
     (AA
      (AA
       (AA false (hA a b e d h g f (aQ att b.tt))
        (beq (oQ (oQ e d) (xor (aQ alo b.lo) (aQ ahi b.hi))) i))
       false (ble (aQ att b.tt) ls))
      false (ble b.tt ls))
     (AA false (hA a b e d h g f (aQ att b.tt))
      (beq (oQ (oQ e d) (xor (aQ alo b.lo) (aQ ahi b.hi))) i))
     (beq b.tt ls)))
  j m0 a7
def Dc (h:ℕ) (hA hO:f4) (sl:a8) (f:W G) (a7:ℕ):ac :=
 a8.rec (motive:=fun _=>W G->ℕ->ac) (fun _ _=>false)
  (fun a _ _ _ _ e ih g d =>
   AA (ih (a::g) (oQ d a.s1)) true (E3 h hA hO a a.tt a.lo a.hi g e [] d))
  sl f a7
def Dd (g ls:ℕ) (hA hO:f4) (sl:a8) (h:W G) (a7:ℕ):ac :=
 a8.rec (motive:=fun _=>W G->ℕ->ac) (fun _ _=>false)
  (fun a _ _ _ _ e ih f d =>
   AA (ih (a::f) (oQ d a.s1)) true
    (AA
     (AA (vA g ls hA hO a a.tt a.lo a.hi f e [] d)
      (vB g ls hA hO a a.tt a.lo a.hi f e [] d) (ble a.tt ls))
     (E3 g hA hO a a.tt a.lo a.hi f e [] d) (beq a.tt ls)))
  sl h a7
def De (h ls:ℕ) (hA hO:f4) (sl:a8) (g:W G) (a7:ℕ):ac :=
 a8.rec (motive:=fun _=>W G->ℕ->ac) (fun _ _=>false)
  (fun a2 _ _ _ q d ih f e =>
   AA
    (AA (ih (a2::f) (oQ e a2.s1)) true
     (AA (M8 h ls hA hO a2 a2.tt a2.lo a2.hi f d [] e)
      (M9 h ls hO a2 a2.tt a2.lo a2.hi f d [] e) (ble a2.tt ls)))
    false (ble q ls))
  sl g a7
def X3 (d ls:ℕ) (hA hO:f4) (sl:a8):ac :=
 AA
  (a8.rec (motive:=fun _=>ac) false
   (fun a _ _ _ _ e _ =>
    AA (Dd d ls hA hO sl [] 0)
     (AA (De d ls hA hO e [a] a.s1) true (E3 d hA hO a a.tt a.lo a.hi [] e [] 0))
     (beq a.tt ls))
   sl)
  (Dc d hA hO sl [] 0) (beq ls 0)
def m3 (h j:f4) (a:G) (i:W G) (l:a8) (m0:W G) (a7:ℕ):ac :=
 a8.rec (motive:=fun _=>W G->ℕ->ac) (fun _ _=>false)
  (fun b d _ _ _ e ih g f =>
   AA (AA (ih (b::g) (oQ f b.s1)) true (j a b f d i g e (oQ a.tt b.tt))) true
    (h a b f d i g e (aQ a.tt b.tt)))
  l m0 a7
def Eo (ls:ℕ) (j h:f4) (a:G) (i:W G) (l:a8) (m0:W G) (a7:ℕ):ac :=
 a8.rec (motive:=fun _=>W G->ℕ->ac) (fun _ _=>false)
  (fun b d _ _ _ e ih g f =>
   AA (ih (b::g) (oQ f b.s1)) true
    (AA
     (AA (h a b f d i g e (oQ a.tt b.tt)) false (ble (oQ a.tt b.tt) ls))
     (AA (h a b f d i g e (oQ a.tt b.tt)) true (j a b f d i g e (aQ a.tt b.tt)))
     (beq b.tt ls)))
  l m0 a7
def En (ls:ℕ) (f j:f4) (a:G) (i:W G) (l:a8) (m0:W G) (a7:ℕ):ac :=
 a8.rec (motive:=fun _=>W G->ℕ->ac) (fun _ _=>false)
  (fun b d _ _ _ e ih h g =>
   AA (AA (ih (b::h) (oQ g b.s1)) true (j a b g d i h e (oQ a.tt b.tt))) true
    (AA
     (AA (AA (f a b g d i h e (aQ a.tt b.tt)) false (ble (aQ a.tt b.tt) ls)) false (ble b.tt ls))
     (f a b g d i h e (aQ a.tt b.tt))
     (beq b.tt ls)))
  l m0 a7
def o2 (ls:ℕ) (h:f4) (a:G) (i:W G) (l:a8) (m0:W G) (a7:ℕ):ac :=
 a8.rec (motive:=fun _=>W G->ℕ->ac) (fun _ _=>false)
  (fun b d _ _ q e ih g f =>
   AA
    (AA (ih (b::g) (oQ f b.s1)) true
     (AA (h a b f d i g e (oQ a.tt b.tt)) false (ble (oQ a.tt b.tt) ls)))
    false (ble (oQ a.tt q) ls))
  l m0 a7
def F9 (h:f4) (a:G) (i:W G) (l:a8) (m0:W G) (a7:ℕ):ac :=
 a8.rec (motive:=fun _=>W G->ℕ->ac) (fun _ _=>false)
  (fun b d _ _ _ e ih g f =>
   AA (ih (b::g) (oQ f b.s1)) true (h a b f d i g e (oQ a.tt b.tt)))
  l m0 a7
def m9 (ls:ℕ) (j h:f4) (a:G) (i:W G) (l:a8) (m0:W G) (a7:ℕ):ac :=
 a8.rec (motive:=fun _=>W G->ℕ->ac) (fun _ _=>false)
  (fun b e _ _ q d ih g f =>
   AA
    (AA (AA (ih (b::g) (oQ f b.s1)) true (h a b f e i g d (oQ a.tt b.tt))) true
     (AA (AA (j a b f e i g d (aQ a.tt b.tt)) false (ble (aQ a.tt b.tt) ls)) false (ble b.tt ls)))
    (AA (F9 h a i d (b::g) (oQ f b.s1)) true (h a b f e i g d (oQ a.tt b.tt)))
    (ble q ls))
  l m0 a7
def E0 (e i:f4) (l:a8) (g:W G) (a7:ℕ):ac :=
 a8.rec (motive:=fun _=>W G->ℕ->ac) (fun _ _=>false)
  (fun a _ _ _ _ f ih h d=>AA (ih (a::h) (oQ d a.s1)) true (m3 e i a h f [] d))
  l g a7
def R5 (ls:ℕ) (d g:f4) (l:a8) (i:W G) (a7:ℕ):ac :=
 a8.rec (motive:=fun _=>W G->ℕ->ac) (fun _ _=>false)
  (fun a _ _ _ _ f ih h e =>
   AA (ih (a::h) (oQ e a.s1)) true
    (AA (AA (En ls d g a h f [] e) (Eo ls d g a h f [] e) (ble a.tt ls))
     (m3 d g a h f [] e) (beq a.tt ls)))
  l i a7
def E1 (ls:ℕ) (h f:f4) (l:a8) (i:W G) (a7:ℕ):ac :=
 a8.rec (motive:=fun _=>W G->ℕ->ac) (fun _ _=>false)
  (fun a2 _ _ _ q d ih g e =>
   AA
    (AA (ih (a2::g) (oQ e a2.s1)) true
     (AA (m9 ls h f a2 g d [] e) (o2 ls f a2 g d [] e) (ble a2.tt ls)))
    false (ble q ls))
  l i a7
def t4 (ls:ℕ) (d e:f4) (l:a8):ac :=
 AA
  (a8.rec (motive:=fun _=>ac) false
   (fun a _ _ _ _ f _ =>
    AA (R5 ls d e l [] 0)
     (AA (E1 ls d e f [a] a.s1) true (m3 d e a [] f [] 0))
     (beq a.tt ls))
   l)
  (E0 d e l [] 0) (beq ls 0)
def C9 (j m:q3) (a:G) (k:W G) (l:a8) (m0:W G) (a7 c9:ℕ):ac :=
 a8.rec (motive:=fun _=>W G->ℕ->ℕ->ac) (fun _ _ _=>false)
  (fun b d e _ _ f ih i g h =>
   AA (AA (ih (b::i) (oQ g b.s1) (oQ h b.s0)) true (m a b g d h e k i f (oQ a.tt b.tt))) true
    (j a b g d h e k i f (aQ a.tt b.tt)))
  l m0 a7 c9
def O2 (ls:ℕ) (m j:q3) (a:G) (k:W G) (l:a8) (m0:W G) (a7 c9:ℕ):ac :=
 a8.rec (motive:=fun _=>W G->ℕ->ℕ->ac) (fun _ _ _=>false)
  (fun b d e _ _ f ih i g h =>
   AA (ih (b::i) (oQ g b.s1) (oQ h b.s0)) true
    (AA
     (AA (j a b g d h e k i f (oQ a.tt b.tt)) false (ble (oQ a.tt b.tt) ls))
     (AA (j a b g d h e k i f (oQ a.tt b.tt)) true (m a b g d h e k i f (aQ a.tt b.tt)))
     (beq b.tt ls)))
  l m0 a7 c9
def O1 (ls:ℕ) (g m:q3) (a:G) (k:W G) (l:a8) (m0:W G) (a7 c9:ℕ):ac :=
 a8.rec (motive:=fun _=>W G->ℕ->ℕ->ac) (fun _ _ _=>false)
  (fun b d e _ _ f ih j h i =>
   AA (AA (ih (b::j) (oQ h b.s1) (oQ i b.s0)) true (m a b h d i e k j f (oQ a.tt b.tt))) true
    (AA
     (AA (AA (g a b h d i e k j f (aQ a.tt b.tt)) false (ble (aQ a.tt b.tt) ls)) false (ble b.tt ls))
     (g a b h d i e k j f (aQ a.tt b.tt))
     (beq b.tt ls)))
  l m0 a7 c9
def G5 (ls:ℕ) (j:q3) (a:G) (k:W G) (l:a8) (m0:W G) (a7 c9:ℕ):ac :=
 a8.rec (motive:=fun _=>W G->ℕ->ℕ->ac) (fun _ _ _=>false)
  (fun b d e _ q f ih i g h =>
   AA
    (AA (ih (b::i) (oQ g b.s1) (oQ h b.s0)) true
     (AA (j a b g d h e k i f (oQ a.tt b.tt)) false (ble (oQ a.tt b.tt) ls)))
    false (ble (oQ a.tt q) ls))
  l m0 a7 c9
def G0 (j:q3) (a:G) (k:W G) (l:a8) (m0:W G) (a7 c9:ℕ):ac :=
 a8.rec (motive:=fun _=>W G->ℕ->ℕ->ac) (fun _ _ _=>false)
  (fun b d e _ _ f ih i g h =>
   AA (ih (b::i) (oQ g b.s1) (oQ h b.s0)) true (j a b g d h e k i f (oQ a.tt b.tt)))
  l m0 a7 c9
def G4 (ls:ℕ) (m j:q3) (a:G) (k:W G) (l:a8) (m0:W G) (a7 c9:ℕ):ac :=
 a8.rec (motive:=fun _=>W G->ℕ->ℕ->ac) (fun _ _ _=>false)
  (fun b e f _ q d ih i g h =>
   AA
    (AA (AA (ih (b::i) (oQ g b.s1) (oQ h b.s0)) true (j a b g e h f k i d (oQ a.tt b.tt))) true
     (AA (AA (m a b g e h f k i d (aQ a.tt b.tt)) false (ble (aQ a.tt b.tt) ls)) false (ble b.tt ls)))
    (AA (G0 j a k d (b::i) (oQ g b.s1) (oQ h b.s0)) true (j a b g e h f k i d (oQ a.tt b.tt)))
    (ble q ls))
  l m0 a7 c9
def G6 (f i:q3) (l2:a8) (d:W G) (a7 c9:ℕ):ac :=
 a8.rec (motive:=fun _=>W G->ℕ->ℕ->ac) (fun _ _ _=>false)
  (fun a _ _ _ _ g ih h e d=>AA (ih (a::h) (oQ e a.s1) (oQ d a.s0)) true (C9 f i a h g [] e d))
  l2 d a7 c9
def N5 (ls:ℕ) (e h:q3) (l2:a8) (d:W G) (a7 c9:ℕ):ac :=
 a8.rec (motive:=fun _=>W G->ℕ->ℕ->ac) (fun _ _ _=>false)
  (fun a _ _ _ _ g ih i f d =>
   AA (ih (a::i) (oQ f a.s1) (oQ d a.s0)) true
    (AA (AA (O1 ls e h a i g [] f d) (O2 ls e h a i g [] f d) (ble a.tt ls))
     (C9 e h a i g [] f d) (beq a.tt ls)))
  l2 d a7 c9
def G7 (ls:ℕ) (i g:q3) (l2:a8) (d:W G) (a7 c9:ℕ):ac :=
 a8.rec (motive:=fun _=>W G->ℕ->ℕ->ac) (fun _ _ _=>false)
  (fun a2 _ _ _ q e ih h f d =>
   AA
    (AA (ih (a2::h) (oQ f a2.s1) (oQ d a2.s0)) true
     (AA (G4 ls i g a2 h e [] f d) (G5 ls g a2 h e [] f d) (ble a2.tt ls)))
    false (ble q ls))
  l2 d a7 c9
def v6 (ls:ℕ) (d e:q3) (l2:a8):ac :=
 AA
  (a8.rec (motive:=fun _=>ac) false
   (fun a _ _ _ _ f _ =>
    AA (N5 ls d e l2 [] 0 0)
     (AA (G7 ls d e f [a] a.s1 a.s0) true (C9 d e a [] f [] 0 0))
     (beq a.tt ls))
   l2)
  (G6 d e l2 [] 0 0) (beq ls 0)
def w6 (i v2:ℕ) (hA hO kA kO:f4) (a:G) (att alo ahi:ℕ) (h:W G) (j:a8) (m0:W G) (a7:ℕ):ac :=
 a8.rec (motive:=fun _=>W G->ℕ->ac) (fun _ _=>false)
  (fun b d _ _ _ f ih g e =>
   AA (ih (b::g) (oQ e b.s1)) true
    (AA
     (AA
      (AA false (hO a b e d h g f (oQ att b.tt))
       (beq (oQ (oQ e d) (xor (oQ alo b.lo) (oQ ahi b.hi))) i))
      true
      (AA false (hA a b e d h g f (aQ att b.tt))
       (beq (oQ (oQ e d) (xor (aQ alo b.lo) (aQ ahi b.hi))) i)))
     (AA (kO a b e d h g f (oQ att b.tt)) true (kA a b e d h g f (aQ att b.tt)))
     (beq b.tt v2)))
  j m0 a7
def I9 (j ls v2:ℕ) (hO kO:f4) (a:G) (att alo ahi:ℕ) (h:W G) (i:a8) (m0:W G) (a7:ℕ):ac :=
 a8.rec (motive:=fun _=>W G->ℕ->ac) (fun _ _=>false)
  (fun b d _ _ q f ih g e =>
   AA
    (AA (ih (b::g) (oQ e b.s1)) true
     (AA
      (AA
       (AA false (hO a b e d h g f (oQ att b.tt))
        (beq (oQ (oQ e d) (xor (oQ alo b.lo) (oQ ahi b.hi))) j))
       (kO a b e d h g f (oQ att b.tt))
       (beq b.tt v2))
      false (ble (oQ att b.tt) ls)))
    false (ble (oQ att q) ls))
  i m0 a7
def Sy (j v2:ℕ) (hO kO:f4) (a:G) (att alo ahi:ℕ) (h:W G) (i:a8) (m0:W G) (a7:ℕ):ac :=
 a8.rec (motive:=fun _=>W G->ℕ->ac) (fun _ _=>false)
  (fun b d _ _ _ f ih g e =>
   AA (ih (b::g) (oQ e b.s1)) true
    (AA
     (AA false (hO a b e d h g f (oQ att b.tt))
      (beq (oQ (oQ e d) (xor (oQ alo b.lo) (oQ ahi b.hi))) j))
     (kO a b e d h g f (oQ att b.tt))
     (beq b.tt v2)))
  i m0 a7
def D8 (i ls v2:ℕ) (hA hO kA kO:f4) (a:G) (att alo ahi:ℕ) (h:W G) (j:a8) (m0:W G) (a7:ℕ):ac :=
 a8.rec (motive:=fun _=>W G->ℕ->ac) (fun _ _=>false)
  (fun b d _ _ q e ih g f =>
   AA
    (AA (ih (b::g) (oQ f b.s1)) true
     (AA
      (AA
       (AA false (hO a b f d h g e (oQ att b.tt))
        (beq (oQ (oQ f d) (xor (oQ alo b.lo) (oQ ahi b.hi))) i))
       true
       (AA
        (AA
         (AA false (hA a b f d h g e (aQ att b.tt))
          (beq (oQ (oQ f d) (xor (aQ alo b.lo) (aQ ahi b.hi))) i))
         false (ble (aQ att b.tt) ls))
        false (ble b.tt ls)))
      (AA (kO a b f d h g e (oQ att b.tt)) true
       (AA (AA (kA a b f d h g e (aQ att b.tt)) false (ble (aQ att b.tt) ls)) false (ble b.tt ls)))
      (beq b.tt v2)))
    (AA (Sy i v2 hO kO a att alo ahi h e (b::g) (oQ f b.s1)) true
     (AA
      (AA false (hO a b f d h g e (oQ att b.tt))
       (beq (oQ (oQ f d) (xor (oQ alo b.lo) (oQ ahi b.hi))) i))
      (kO a b f d h g e (oQ att b.tt))
      (beq b.tt v2)))
    (ble q ls))
  j m0 a7
def Cv (g ls v1 v2:ℕ) (hA hO kA kO:f4) (sl:a8) (h:W G) (a7:ℕ):ac :=
 a8.rec (motive:=fun _=>W G->ℕ->ac) (fun _ _=>false)
  (fun a2 _ _ _ q d ih f e =>
   AA
    (AA (ih (a2::f) (oQ e a2.s1)) true
     (AA
      (AA
       (AA (M8 g ls hA hO a2 a2.tt a2.lo a2.hi f d [] e)
        (M9 g ls hO a2 a2.tt a2.lo a2.hi f d [] e) (ble a2.tt ls))
       (AA (D8 g ls v1 hA hO kA kO a2 a2.tt a2.lo a2.hi f d [] e)
        (I9 g ls v1 hO kO a2 a2.tt a2.lo a2.hi f d [] e) (ble a2.tt ls))
       (beq a2.tt v2))
      (AA (D8 g ls v2 hA hO kA kO a2 a2.tt a2.lo a2.hi f d [] e)
       (I9 g ls v2 hO kO a2 a2.tt a2.lo a2.hi f d [] e) (ble a2.tt ls))
      (beq a2.tt v1)))
    false (ble q ls))
  sl h a7
def Cu (g v1 v2:ℕ) (hA hO kA kO:f4) (sl:a8) (h:W G) (a7:ℕ):ac :=
 a8.rec (motive:=fun _=>W G->ℕ->ac) (fun _ _=>false)
  (fun a _ _ _ _ e ih f d =>
   AA (ih (a::f) (oQ d a.s1)) true
    (AA
     (AA (E3 g hA hO a a.tt a.lo a.hi f e [] d)
      (w6 g v1 hA hO kA kO a a.tt a.lo a.hi f e [] d) (beq a.tt v2))
     (w6 g v2 hA hO kA kO a a.tt a.lo a.hi f e [] d) (beq a.tt v1)))
  sl h a7
def Ci (i ls v1 v2:ℕ) (hA hO kA kO:f4) (sl:a8):ac :=
 AA
  (a8.rec (motive:=fun _=>ac) false
   (fun a _ _ _ _ j _ =>
    AA
     (t4 ls
      (fun a b f d g h e tt =>
       AA
        (AA
         (AA false (hA a b f d g h e tt) (beq (oQ (oQ f d) (xor (aQ a.lo b.lo) (aQ a.hi b.hi))) i))
         (AA (AA false (hA a b f d g h e tt) (beq (oQ (oQ f d) (xor (aQ a.lo b.lo) (aQ a.hi b.hi))) i)) (kA a b f d g h e tt) (beq b.tt v1))
         (beq a.tt v2))
        (AA (AA false (hA a b f d g h e tt) (beq (oQ (oQ f d) (xor (aQ a.lo b.lo) (aQ a.hi b.hi))) i)) (kA a b f d g h e tt) (beq b.tt v2))
        (beq a.tt v1))
      (fun a b f d g h e tt =>
       AA
        (AA
         (AA false (hO a b f d g h e tt) (beq (oQ (oQ f d) (xor (oQ a.lo b.lo) (oQ a.hi b.hi))) i))
         (AA (AA false (hO a b f d g h e tt) (beq (oQ (oQ f d) (xor (oQ a.lo b.lo) (oQ a.hi b.hi))) i)) (kO a b f d g h e tt) (beq b.tt v1))
         (beq a.tt v2))
        (AA (AA false (hO a b f d g h e tt) (beq (oQ (oQ f d) (xor (oQ a.lo b.lo) (oQ a.hi b.hi))) i)) (kO a b f d g h e tt) (beq b.tt v2))
        (beq a.tt v1))
      sl)
     (AA (Cv i ls v1 v2 hA hO kA kO j [a] a.s1) true
      (AA
       (AA (E3 i hA hO a a.tt a.lo a.hi [] j [] 0)
        (w6 i v1 hA hO kA kO a a.tt a.lo a.hi [] j [] 0) (beq a.tt v2))
       (w6 i v2 hA hO kA kO a a.tt a.lo a.hi [] j [] 0) (beq a.tt v1)))
     (beq a.tt ls))
   sl)
  (Cu i v1 v2 hA hO kA kO sl [] 0) (beq ls 0)
def Ct (h ls v1:ℕ) (hA hO kA kO:f4) (sl:a8) (g:W G) (a7:ℕ):ac :=
 a8.rec (motive:=fun _=>W G->ℕ->ac) (fun _ _=>false)
  (fun a2 _ _ _ q d ih f e =>
   AA
    (AA (ih (a2::f) (oQ e a2.s1)) true
     (AA
      (AA (D8 h ls v1 hA hO kA kO a2 a2.tt a2.lo a2.hi f d [] e)
       (I9 h ls v1 hO kO a2 a2.tt a2.lo a2.hi f d [] e) (ble a2.tt ls))
      (AA (m9 ls kA kO a2 f d [] e)
       (o2 ls kO a2 f d [] e) (ble a2.tt ls))
      (beq a2.tt v1)))
    false (ble q ls))
  sl g a7
def Cs (h v1:ℕ) (hA hO kA kO:f4) (sl:a8) (g:W G) (a7:ℕ):ac :=
 a8.rec (motive:=fun _=>W G->ℕ->ac) (fun _ _=>false)
  (fun a _ _ _ _ e ih f d =>
   AA (ih (a::f) (oQ d a.s1)) true
    (AA (w6 h v1 hA hO kA kO a a.tt a.lo a.hi f e [] d)
     (m3 kA kO a f e [] d) (beq a.tt v1)))
  sl g a7
def Ch (j ls v1:ℕ) (hA hO kA kO:f4) (sl:a8):ac :=
 AA
  (a8.rec (motive:=fun _=>ac) false
   (fun a _ _ _ _ i _ =>
    AA
     (t4 ls
      (fun a b f d g h e tt =>
       AA (AA (AA false (hA a b f d g h e tt) (beq (oQ (oQ f d) (xor (aQ a.lo b.lo) (aQ a.hi b.hi))) j)) (kA a b f d g h e tt) (beq b.tt v1))
        (kA a b f d g h e tt) (beq a.tt v1))
      (fun a b f d g h e tt =>
       AA (AA (AA false (hO a b f d g h e tt) (beq (oQ (oQ f d) (xor (oQ a.lo b.lo) (oQ a.hi b.hi))) j)) (kO a b f d g h e tt) (beq b.tt v1))
        (kO a b f d g h e tt) (beq a.tt v1))
      sl)
     (AA (Ct j ls v1 hA hO kA kO i [a] a.s1) true
      (AA (w6 j v1 hA hO kA kO a a.tt a.lo a.hi [] i [] 0)
       (m3 kA kO a [] i [] 0) (beq a.tt v1)))
     (beq a.tt ls))
   sl)
  (Cs j v1 hA hO kA kO sl [] 0) (beq ls 0)
def X7 (i:ℕ) (dA dO:G1) (a:G) (zt zl zh:ℕ) (h:W G) (j:a8) (m0:W G) (c9:ℕ):ac :=
 a8.rec (motive:=fun _=>W G->ℕ->ac) (fun _ _=>false)
  (fun b _ d _ _ e ih g f =>
   AA
    (AA (ih (b::g) (oQ f b.s0)) true
     (AA false (dO a b h g e (oQ zt b.tt))
      (beq (oQ (oQ f d) (aQ (oQ zl b.lo) (xor (oQ zl b.lo) (oQ zh b.hi)))) i)))
    true
    (AA false (dA a b h g e (aQ zt b.tt))
     (beq (oQ (oQ f d) (aQ (aQ zl b.lo) (xor (aQ zl b.lo) (aQ zh b.hi)))) i)))
  j m0 c9
def Cy (j ls:ℕ) (dO:G1) (a:G) (zt zl zh:ℕ) (i:W G) (h:a8) (m0:W G) (c9:ℕ):ac :=
 a8.rec (motive:=fun _=>W G->ℕ->ac) (fun _ _=>false)
  (fun b _ f _ q g ih e d =>
   AA
    (AA
     (AA (ih (b::e) (oQ d b.s0))
      (AA (ih (b::e) (oQ d b.s0)) true (dO a b i e g (oQ zt b.tt)))
      (beq (oQ (oQ d f) (aQ (oQ zl b.lo) (xor (oQ zl b.lo) (oQ zh b.hi)))) j))
     (ih (b::e) (oQ d b.s0)) (ble (oQ zt b.tt) ls))
    false (ble (oQ zt q) ls))
  h m0 c9
def Cg (j:ℕ) (dO:G1) (a:G) (zt zl zh:ℕ) (i:W G) (h:a8) (m0:W G) (c9:ℕ):ac :=
 a8.rec (motive:=fun _=>W G->ℕ->ac) (fun _ _=>false)
  (fun b _ f _ _ g ih e d =>
   AA (ih (b::e) (oQ d b.s0))
    (AA (ih (b::e) (oQ d b.s0)) true (dO a b i e g (oQ zt b.tt)))
    (beq (oQ (oQ d f) (aQ (oQ zl b.lo) (xor (oQ zl b.lo) (oQ zh b.hi)))) j))
  h m0 c9
def Cx (i ls:ℕ) (dA dO:G1) (a:G) (zt zl zh:ℕ) (h:W G) (j:a8) (m0:W G) (c9:ℕ):ac :=
 a8.rec (motive:=fun _=>W G->ℕ->ac) (fun _ _=>false)
  (fun b _ e _ q d ih g f =>
   AA
    (AA
     (AA (ih (b::g) (oQ f b.s0)) true
      (AA false (dO a b h g d (oQ zt b.tt))
       (beq (oQ (oQ f e) (aQ (oQ zl b.lo) (xor (oQ zl b.lo) (oQ zh b.hi)))) i)))
     true
     (AA
      (AA
       (AA false (dA a b h g d (aQ zt b.tt))
        (beq (oQ (oQ f e) (aQ (aQ zl b.lo) (xor (aQ zl b.lo) (aQ zh b.hi)))) i))
       false (ble (aQ zt b.tt) ls))
      false (ble b.tt ls)))
    (AA (Cg i dO a zt zl zh h d (b::g) (oQ f b.s0)) true
     (AA false (dO a b h g d (oQ zt b.tt))
      (beq (oQ (oQ f e) (aQ (oQ zl b.lo) (xor (oQ zl b.lo) (oQ zh b.hi)))) i)))
    (ble q ls))
  j m0 c9
def Da (g ls:ℕ) (dA dO:G1) (l1:a8) (d:W G) (c9:ℕ):ac :=
 a8.rec (motive:=fun _=>W G->ℕ->ac) (fun _ _=>false)
  (fun a2 _ _ _ q e ih f d =>
   AA
    (AA (ih (a2::f) (oQ d a2.s0)) true
     (AA (Cx g ls dA dO a2 a2.tt a2.lo a2.hi f e [] d)
      (Cy g ls dO a2 a2.tt a2.lo a2.hi f e [] d) (ble a2.tt ls)))
    false (ble q ls))
  l1 d c9
def Cz (g:ℕ) (dA dO:G1) (l1:a8) (d:W G) (c9:ℕ):ac :=
 a8.rec (motive:=fun _=>W G->ℕ->ac) (fun _ _=>false)
  (fun a _ _ _ _ e ih f d =>
   AA (ih (a::f) (oQ d a.s0)) true (X7 g dA dO a a.tt a.lo a.hi f e [] d))
  l1 d c9
def P2 (m d kR pz:ℕ) (kX:ℕ->ℕ->ℕ->a8->ac):G1 :=
 fun a b k l j tt =>
  let e:=sub pz (oQ (aQ a.a b.nc) (aQ b.a a.nc))
  AA false
   (x3 tt a b k l j fun s1 s0 dup q slr =>
    let g:=aQ a.lo b.lo;let i:=aQ a.hi b.hi;let f:=xor g i;let h:=aQ g f
    s6 kR tt g i h f (xor f h) a b fun nw =>
     AG (motive:=fun _=>ac) false
      (fun e _=>kX nw.tt e m (.cons nw s1 s0 dup (oQ nw.tt q) slr))
      (add e 1))
   (beq (aQ e d) d)
def P3 (k n d kR pz:ℕ) (kX:ℕ->ℕ->ℕ->a8->ac):G1 :=
 fun a b l m j tt =>
  let e:=sub pz (oQ (aQ a.b b.nc) (aQ b.b a.nc))
  AA false
   (x5 k tt a b l m j fun s1 s0 dup q slr =>
    let g:=oQ a.lo b.lo;let i:=oQ a.hi b.hi;let f:=xor g i;let h:=aQ g f
    s8 kR tt g i h f (xor f h) a b fun nw =>
     AG (motive:=fun _=>ac) false
      (fun e _=>kX nw.tt e n (.cons nw s1 s0 dup (oQ nw.tt q) slr))
      (add e 1))
   (beq (aQ e d) d)
def T6 (l d g kR ls pz:ℕ) (kX:ℕ->ℕ->ℕ->a8->ac) (sl:a8):ac :=
 let dA:=P2 d g kR pz kX
 let dO:=P3 l d g kR pz kX
 AA
  (a8.rec (motive:=fun _=>ac) false
   (fun a _ _ _ _ h _ =>
    AA
     (v6 ls
      (fun a b _ _ j e i k f tt =>
       AA false (dA a b i k f tt) (beq (oQ (oQ j e) (aQ (aQ a.lo b.lo) (xor (aQ a.lo b.lo) (aQ a.hi b.hi)))) d))
      (fun a b _ _ j e i k f tt =>
       AA false (dO a b i k f tt) (beq (oQ (oQ j e) (aQ (oQ a.lo b.lo) (xor (oQ a.lo b.lo) (oQ a.hi b.hi)))) d))
      sl)
     (AA (Da d ls dA dO h [a] a.s0) true (X7 d dA dO a a.tt a.lo a.hi [] h [] 0))
     (beq a.tt ls))
   sl)
  (Cz d dA dO sl [] 0) (beq ls 0)
def Q7 (d kR pz:ℕ) (kZ:ℕ->ℕ->ℕ->ℕ->a8->ac):f4 :=
 fun a b _ _ k l j tt =>
  let e:=sub pz (oQ (aQ a.a b.nc) (aQ b.a a.nc))
  AA false
   (x3 tt a b k l j fun s1 s0 dup q slr =>
    let g:=aQ a.lo b.lo;let i:=aQ a.hi b.hi;let f:=xor g i;let h:=aQ g f
    s6 kR tt g i h f (xor f h) a b fun nw =>
     AG (motive:=fun _=>ac) false
      (fun e _=>kZ nw.tt e (oQ nw.s0 s0) (oQ dup (aQ nw.s1 s1)) (.cons nw s1 s0 dup (oQ nw.tt q) slr))
      (add e 1))
   (beq (aQ e d) d)
def Q9 (k d kR pz:ℕ) (kZ:ℕ->ℕ->ℕ->ℕ->a8->ac):f4 :=
 fun a b _ _ l m j tt =>
  let e:=sub pz (oQ (aQ a.b b.nc) (aQ b.b a.nc))
  AA false
   (x5 k tt a b l m j fun s1 s0 dup q slr =>
    let g:=oQ a.lo b.lo;let i:=oQ a.hi b.hi;let f:=xor g i;let h:=aQ g f
    s8 kR tt g i h f (xor f h) a b fun nw =>
     AG (motive:=fun _=>ac) false
      (fun e _=>kZ nw.tt e (oQ nw.s0 s0) (oQ dup (aQ nw.s1 s1)) (.cons nw s1 s0 dup (oQ nw.tt q) slr))
      (add e 1))
   (beq (aQ e d) d)
def Bo (n e kR:ℕ) (kY:ℕ->ℕ->ℕ->a8->ac)
  (a b d:G) (lY:ℕ) (l m:W G) (i:a8) (tt p k o f:ℕ):ac :=
 let h:=sub p d.c
 AA false
  (let g:=aQ k f;let j:=xor f g
   AA false
    (AA false
     (x3 tt a b l m i fun s1 s0 dup q slr =>
      s6 kR tt k o g f j a b fun nw =>
       let ks1:=oQ d.s1 s1;let ks0:=oQ d.s0 s0
       let kdup:=oQ dup (aQ d.s1 s1);let kq:=oQ d.tt q
       AG (motive:=fun _=>ac) false
        (fun h _=>kY nw.tt h (oQ nw.s0 ks0) (.cons nw ks1 ks0 kdup (oQ nw.tt kq) (.cons d s1 s0 dup kq slr)))
        (add h 1))
     (J9 n g f j d l m i))
    (w4 n lY g j d.s0 d.a0))
  (beq (aQ h e) e)
def Bu (o n e kR:ℕ) (kY:ℕ->ℕ->ℕ->a8->ac)
  (a b d:G) (lY:ℕ) (l m:W G) (i:a8) (tt r k p f:ℕ):ac :=
 let h:=sub r d.c
 AA false
  (let g:=aQ k f;let j:=xor f g
   AA false
    (AA false
     (x5 o tt a b l m i fun s1 s0 dup q slr =>
      s8 kR tt k p g f j a b fun nw =>
       let ks1:=oQ d.s1 s1;let ks0:=oQ d.s0 s0
       let kdup:=oQ dup (aQ d.s1 s1);let kq:=oQ d.tt q
       AG (motive:=fun _=>ac) false
        (fun h _=>kY nw.tt h (oQ nw.s0 ks0) (.cons nw ks1 ks0 kdup (oQ nw.tt kq) (.cons d s1 s0 dup kq slr)))
        (add h 1))
     (J9 n g f j d l m i))
    (w4 n lY g j d.s0 d.a0))
  (beq (aQ h e) e)
def Hb (h e kR:ℕ) (kX:ℕ->ℕ->ℕ->a8->ac)
  (a b:G) (m n:W G) (j:a8) (tt l i k f:ℕ):ac :=
 let d:=sub (sub l a.c) b.c
 AA false
  (let g:=aQ i f
   AA false
    (x3 tt a b m n j fun s1 s0 dup q slr =>
     s6 kR tt i k g f (xor f g) a b fun nw =>
      let bs1:=oQ b.s1 s1;let bs0:=oQ b.s0 s0;let bdup:=oQ dup (aQ b.s1 s1);let bq:=oQ b.tt q
      let abs1:=oQ a.s1 bs1;let abs0:=oQ a.s0 bs0;let abdup:=oQ bdup (aQ a.s1 bs1);let abq:=oQ a.tt bq
      AG (motive:=fun _=>ac) false
       (fun d _=>kX nw.tt d h (.cons nw abs1 abs0 abdup (oQ nw.tt abq) (.cons a bs1 bs0 bdup abq (.cons b s1 s0 dup bq slr))))
       (add d 1))
    (beq (oQ h g) h))
  (beq (aQ d e) e)
def Hf (k h e kR:ℕ) (kX:ℕ->ℕ->ℕ->a8->ac)
  (a b:G) (n o:W G) (j:a8) (tt m i l f:ℕ):ac :=
 let d:=sub (sub m a.c) b.c
 AA false
  (let g:=aQ i f
   AA false
    (x5 k tt a b n o j fun s1 s0 dup q slr =>
     s8 kR tt i l g f (xor f g) a b fun nw =>
      let bs1:=oQ b.s1 s1;let bs0:=oQ b.s0 s0;let bdup:=oQ dup (aQ b.s1 s1);let bq:=oQ b.tt q
      let abs1:=oQ a.s1 bs1;let abs0:=oQ a.s0 bs0;let abdup:=oQ bdup (aQ a.s1 bs1);let abq:=oQ a.tt bq
      AG (motive:=fun _=>ac) false
       (fun d _=>kX nw.tt d h (.cons nw abs1 abs0 abdup (oQ nw.tt abq) (.cons a bs1 bs0 bdup abq (.cons b s1 s0 dup bq slr))))
       (add d 1))
    (beq (oQ h g) h))
  (beq (aQ d e) e)
def K5 (j d kR pz:ℕ) (l:ac)
  (kX:ℕ->ℕ->ℕ->a8->ac) (kY:ℕ->ℕ->ℕ->a8->ac) (kZ:ℕ->ℕ->ℕ->ℕ->a8->ac):f4 :=
 fun a b r p m n h tt =>
  let f:=sub pz (oQ (aQ a.a b.nc) (aQ b.a a.nc))
  AA false
   (let i:=aQ a.lo b.lo;let k:=aQ a.hi b.hi;let e:=xor i k
    let lY:=oQ r p;let g:=oQ lY e
    AA
     (AA
      (AA
       (AA false (Hb j d kR kX a b m n h tt f i k e) l)
       true
       (AA false (Bo j d kR kY a b b lY m n h tt f i k e) (beq (oQ g b.s1) j)))
      true
      (AA false (Bo j d kR kY a b a lY m n h tt f i k e) (beq (oQ g a.s1) j)))
     true
     (AA false
      (x3 tt a b m n h fun s1 s0 dup q slr =>
       let o:=aQ i e
       s6 kR tt i k o e (xor e o) a b fun nw =>
        AG (motive:=fun _=>ac) false
         (fun f _=>kZ nw.tt f (oQ nw.s0 s0) (oQ dup (aQ nw.s1 s1)) (.cons nw s1 s0 dup (oQ nw.tt q) slr))
         (add f 1))
      (beq g j)))
   (beq (aQ f d) d)
def K7 (i k d kR pz:ℕ) (m:ac)
  (kX:ℕ->ℕ->ℕ->a8->ac) (kY:ℕ->ℕ->ℕ->a8->ac) (kZ:ℕ->ℕ->ℕ->ℕ->a8->ac):f4 :=
 fun a b s r n o h tt =>
  let f:=sub pz (oQ (aQ a.b b.nc) (aQ b.b a.nc))
  AA false
   (let j:=oQ a.lo b.lo;let l:=oQ a.hi b.hi;let e:=xor j l
    let lY:=oQ s r;let g:=oQ lY e
    AA
     (AA
      (AA
       (AA false (Hf i k d kR kX a b n o h tt f j l e) m)
       true
       (AA false (Bu i k d kR kY a b b lY n o h tt f j l e) (beq (oQ g b.s1) k)))
      true
      (AA false (Bu i k d kR kY a b a lY n o h tt f j l e) (beq (oQ g a.s1) k)))
     true
     (AA false
      (x5 i tt a b n o h fun s1 s0 dup q slr =>
       let p:=aQ j e
       s8 kR tt j l p e (xor e p) a b fun nw =>
        AG (motive:=fun _=>ac) false
         (fun f _=>kZ nw.tt f (oQ nw.s0 s0) (oQ dup (aQ nw.s1 s1)) (.cons nw s1 s0 dup (oQ nw.tt q) slr))
         (add f 1))
      (beq g k)))
   (beq (aQ f d) d)
def Ck (k d kR pz:ℕ) (kY:ℕ->ℕ->ℕ->a8->ac):f4 :=
 fun a b p m n o h tt =>
  let g:=sub pz (oQ (aQ a.a b.nc) (aQ b.a a.nc))
  AA false
   (let i:=aQ a.lo b.lo;let l:=aQ a.hi b.hi;let e:=xor i l
    let f:=aQ i e;let j:=xor e f;let lY:=oQ p m
    AA false
     (AA false
      (x3 tt a b n o h fun s1 s0 dup q slr =>
       s6 kR tt i l f e j a b fun nw =>
        AG (motive:=fun _=>ac) false
         (fun g _=>kY nw.tt g (oQ nw.s0 s0) (.cons nw s1 s0 dup (oQ nw.tt q) slr))
         (add g 1))
      (H1 k f e j n o h))
     (AA (beq (oQ lY j) k) true (beq (oQ lY f) k)))
   (beq (aQ g d) d)
def Cn (p k d kR pz:ℕ) (kY:ℕ->ℕ->ℕ->a8->ac):f4 :=
 fun a b r m n o h tt =>
  let g:=sub pz (oQ (aQ a.b b.nc) (aQ b.b a.nc))
  AA false
   (let i:=oQ a.lo b.lo;let l:=oQ a.hi b.hi;let e:=xor i l
    let f:=aQ i e;let j:=xor e f;let lY:=oQ r m
    AA false
     (AA false
      (x5 p tt a b n o h fun s1 s0 dup q slr =>
       s8 kR tt i l f e j a b fun nw =>
        AG (motive:=fun _=>ac) false
         (fun g _=>kY nw.tt g (oQ nw.s0 s0) (.cons nw s1 s0 dup (oQ nw.tt q) slr))
         (add g 1))
      (H1 k f e j n o h))
     (AA (beq (oQ lY j) k) true (beq (oQ lY f) k)))
   (beq (aQ g d) d)
def U0 (z l d kR ls pz:ℕ)
  (kX:ℕ->ℕ->ℕ->a8->ac) (kY:ℕ->ℕ->ℕ->a8->ac) (sl:a8):ac :=
 let bOneG (y:ac) (a b:G) (p i r j:ℕ) (m n:W G) (f:a8) (tt e t w:ℕ):ac :=
  let g:=xor t w;let h:=aQ t g;let s:=oQ (oQ r j) h
  let x (o:ℕ) (k:G->ℕ->ℕ->ℕ->ℕ->a8->ac):ac :=
   AA
    (x3 tt a b m n f fun s1 s0 dup q slr =>
     s6 kR tt t w h g o a b fun nw=>k nw s1 s0 dup q slr)
    (x5 z tt a b m n f fun s1 s0 dup q slr =>
     s8 kR tt t w h g o a b fun nw=>k nw s1 s0 dup q slr)
    y
  AA
   (AA
    (AA false
     (let u:=sub e b.c
      AA false (x (xor g h) fun nw s1 s0 dup q slr =>
       let bs1:=oQ b.s1 s1;let bs0:=oQ b.s0 s0;let bdup:=oQ dup (aQ b.s1 s1);let bq:=oQ b.tt q
       AG (motive:=fun _=>ac) false (fun u _=>kX nw.tt u l (.cons nw bs1 bs0 bdup (oQ nw.tt bq) (.cons b s1 s0 dup bq slr))) (add u 1))
       (beq (aQ u d) d))
     (beq (oQ s b.s0) l))
    true
    (AA false
     (let v:=sub e a.c
      AA false (x (xor g h) fun nw s1 s0 dup q slr =>
       let as1:=oQ a.s1 s1;let as0:=oQ a.s0 s0;let adup:=oQ dup (aQ a.s1 s1);let aq:=oQ a.tt q
       AG (motive:=fun _=>ac) false (fun v _=>kX nw.tt v l (.cons nw as1 as0 adup (oQ nw.tt aq) (.cons a s1 s0 dup aq slr))) (add v 1))
       (beq (aQ v d) d))
     (beq (oQ s a.s0) l)))
   true
   (let lY:=oQ p i
    AA false
     (let o:=xor g h
     AA false
      (AA false
       (x o fun nw s1 s0 dup q slr =>
        AG (motive:=fun _=>ac) false (fun e _=>kY nw.tt e (oQ nw.s0 s0) (.cons nw s1 s0 dup (oQ nw.tt q) slr)) (add e 1))
       (H1 l h g o m n f))
      (AA (beq (oQ lY o) l) true (beq (oQ lY h) l)))
     (beq (oQ lY g) l))
 v6 ls
  (fun a b p i r j m n f tt =>
   let e:=sub pz (oQ (aQ a.a b.nc) (aQ b.a a.nc))
   AA false (bOneG false a b p i r j m n f tt e (aQ a.lo b.lo) (aQ a.hi b.hi)) (beq (aQ e d) d))
  (fun a b p i r j m n f tt =>
   let e:=sub pz (oQ (aQ a.b b.nc) (aQ b.b a.nc))
   AA false (bOneG true a b p i r j m n f tt e (oQ a.lo b.lo) (oQ a.hi b.hi)) (beq (aQ e d) d))
  sl
def X2 (x n d kR sz:ℕ) (kU lX:ac)
  (kY:ℕ->ℕ->ℕ->a8->ac)
  (kZ:ℕ->ℕ->ℕ->ℕ->a8->ac)
  (kP:ℕ->ℕ->ℕ->ℕ->a8->ac)
  (w:ac) (a b:G) (y t:ℕ) (u v:W G) (o:a8) (tt g l r:ℕ):ac :=
 let h:=xor l r;let f:=oQ (oQ y t) h
 let m (k:G->ℕ->ℕ->ℕ->ℕ->a8->ac):ac :=
  let p:=aQ l h;let s:=xor h p
  AA
   (x3 tt a b u v o fun s1 s0 dup q slr =>
    s6 kR tt l r p h s a b fun nw=>k nw s1 s0 dup q slr)
   (x5 x tt a b u v o fun s1 s0 dup q slr =>
    s8 kR tt l r p h s a b fun nw=>k nw s1 s0 dup q slr)
   w
 AA
  (AA
   (AA
    (let e:=sub (sub g a.c) b.c
     AA false
      (m fun nw s1 s0 dup q slr =>
       let bs1:=oQ b.s1 s1;let bs0:=oQ b.s0 s0;let bdup:=oQ dup (aQ b.s1 s1);let bq:=oQ b.tt q
       let abs1:=oQ a.s1 bs1;let abs0:=oQ a.s0 bs0;let abdup:=oQ bdup (aQ a.s1 bs1);let abq:=oQ a.tt bq
       let ndup:=oQ abdup (aQ nw.s1 abs1)
       let nsl:=a8.cons nw abs1 abs0 abdup (oQ nw.tt abq) (.cons a bs1 bs0 bdup abq (.cons b s1 s0 dup bq slr))
       AG (motive:=fun _=>ac) false (fun e _ =>
        AA (AA (kP nw.tt e (succ sz) (oQ nw.s0 abs0) nsl) (kZ nw.tt e (oQ nw.s0 abs0) ndup nsl) lX)
         (AA false (kY nw.tt e (oQ nw.s0 abs0) nsl) (P1 n nsl)) kU) (add e 1))
      (beq (aQ e d) d))
    true
    (AA false
     (let i:=sub g b.c
      AA false
       (m fun nw s1 s0 dup q slr =>
        let bs1:=oQ b.s1 s1;let bs0:=oQ b.s0 s0;let bdup:=oQ dup (aQ b.s1 s1);let bq:=oQ b.tt q
        let ndup:=oQ bdup (aQ nw.s1 bs1)
        let nsl:=a8.cons nw bs1 bs0 bdup (oQ nw.tt bq) (.cons b s1 s0 dup bq slr)
        AG (motive:=fun _=>ac) false (fun i _ =>
         AA (kP nw.tt i sz (oQ nw.s0 bs0) nsl) (kZ nw.tt i (oQ nw.s0 bs0) ndup nsl) kU) (add i 1))
       (beq (aQ i d) d))
     (beq (oQ f b.s1) n)))
   true
   (AA false
    (let j:=sub g a.c
     AA false
      (m fun nw s1 s0 dup q slr =>
       let as1:=oQ a.s1 s1;let as0:=oQ a.s0 s0;let adup:=oQ dup (aQ a.s1 s1);let aq:=oQ a.tt q
       let ndup:=oQ adup (aQ nw.s1 as1)
       let nsl:=a8.cons nw as1 as0 adup (oQ nw.tt aq) (.cons a s1 s0 dup aq slr)
       AG (motive:=fun _=>ac) false (fun j _ =>
        AA (kP nw.tt j sz (oQ nw.s0 as0) nsl) (kZ nw.tt j (oQ nw.s0 as0) ndup nsl) kU) (add j 1))
      (beq (aQ j d) d))
    (beq (oQ f a.s1) n)))
  true
  (AA false
   (m fun nw s1 s0 dup q slr =>
    AG (motive:=fun _=>ac) false (fun g _ =>
     kP nw.tt g (sub sz 1) (oQ nw.s0 s0) (.cons nw s1 s0 dup (oQ nw.tt q) slr)) (add g 1))
   (beq f n))
def W6 (f e d kR kQ ls pz:ℕ)
  (kX:ℕ->ℕ->ℕ->a8->ac) (kY:ℕ->ℕ->ℕ->a8->ac) (sl:a8):ac :=
 AA
  (W1 f e d kQ ls pz kX sl)
  true
  (AA
   (X3 e ls (Ck e d kR pz kY) (Cn f e d kR pz kY) sl)
   (U0 f e d kR ls pz kX kY sl)
   (beq kQ e))
def W7 (f e d kR kQ dup ls pz:ℕ)
  (kX:ℕ->ℕ->ℕ->a8->ac)
  (kY:ℕ->ℕ->ℕ->a8->ac)
  (kZ:ℕ->ℕ->ℕ->ℕ->a8->ac)
  (sl:a8):ac :=
 let hA:=Q7 d kR pz kZ
 let hO:=Q9 f d kR pz kZ
 AA
  (W2 f e d kQ ls pz kX kY sl)
  true
  (AA
   (let kA:=K5 e d kR pz false kX kY kZ
    let kO:=K7 f e d kR pz false kX kY kZ
    AG (motive:=fun _=>ac) false (fun g _=>Z7 g
     (t4 ls kA kO sl)
     (fun v1=>Ch e ls v1 hA hO kA kO sl)
     (fun v1 v2=>Ci e ls v1 v2 hA hO kA kO sl)
     (X3 e ls hA hO sl)
     sl) (add (xor e dup) 1))
   (t4 ls
    (K5 e d kR pz true kX kY kZ)
    (K7 f e d kR pz true kX kY kZ) sl)
   (beq kQ e))
def M3 (h l d kR kT sz ls pz:ℕ)
  (kY:ℕ->ℕ->ℕ->a8->ac)
  (kZ:ℕ->ℕ->ℕ->ℕ->a8->ac)
  (kP:ℕ->ℕ->ℕ->ℕ->a8->ac)
  (sl:a8):ac :=
 let kU:=beq (succ (succ sz)) kT
 let lX:=beq (succ (succ (succ sz))) kT
 AA
  (W3 h l d sz kU lX ls pz kY kZ kP sl)
  true
  (t4 ls
   (fun a b j e i k g tt =>
    let f:=sub pz (oQ (aQ a.a b.nc) (aQ b.a a.nc))
    AA false (X2 h l d kR sz kU lX kY kZ kP false a b j e i k g tt f (aQ a.lo b.lo) (aQ a.hi b.hi)) (beq (aQ f d) d))
   (fun a b j e i k g tt =>
    let f:=sub pz (oQ (aQ a.b b.nc) (aQ b.b a.nc))
    AA false (X2 h l d kR sz kU lX kY kZ kP true a b j e i k g tt f (oQ a.lo b.lo) (oQ a.hi b.hi)) (beq (aQ f d) d))
   sl)
structure Iu where
 fTight:ℕ->ℕ->ℕ->a8->ac
 fD0   :ℕ->ℕ->ℕ->a8->ac
 fD1   :ℕ->ℕ->ℕ->ℕ->a8->ac
 fD2   :ℕ->ℕ->ℕ->ℕ->a8->ac
def g2 (e d g h f:ℕ):ℕ->Iu :=
 let kR:=rQ f 5
 AG (motive:=fun _=>Iu)
  ⟨fun _ _ _ sl=>I6 e d g sl,
   fun _ _ _ sl=>I6 e d g sl,
   fun _ _ _ _ sl=>I6 e d g sl,
   fun _ _ _ _ sl=>I6 e d g sl⟩
  (fun m ih =>
   let nk:=succ (succ m)
   let kT:=succ nk
   ⟨fun ls pz kQ sl=>AA false (T6 e h f kR ls pz ih.fTight sl) (beq kQ h),
    fun ls pz kQ sl=>W6 e h f kR kQ ls pz ih.fTight ih.fD0 sl,
    fun ls pz kQ dup sl=>W7 e h f kR kQ dup ls pz ih.fTight ih.fD0 ih.fD1 sl,
    fun ls pz sz _ sl =>
     AA (M3 e h f kR kT sz ls pz ih.fD0 ih.fD1 ih.fD2 sl)
      true (AA false (P4 d sl) (beq sz 1))⟩)
def e7 (f d e h g:ℕ) (k ls pz:ℕ) (ws:W G):ac :=
 AG (motive:=fun _=>ac) (l7 d ws)
  (fun k0 _=>AG (motive:=fun _=>ac) (A0 d e ws)
   (fun k1 _=>AG (motive:=fun _=>ac) (C3 f d e ws)
    (fun m _ =>
     let r4:=g2 f d e h g (succ m)
     let sz:=X8 ws
     let kT:=succ (succ (succ m))
     AA
      (AA false
       (Cq ws fun _ kQ dup _ sl =>
        AA
         (AA
          (AA (r4.fD2 ls pz sz kQ sl) (r4.fD1 ls pz kQ dup sl) (beq (succ sz) kT))
          (r4.fD0 ls pz kQ sl) (beq sz kT))
         (r4.fTight ls pz kQ sl) (beq sz (succ kT)))
       (ble sz (succ kT)))
      true (l7 d ws))
    k1) k0) k
def z9 (d:ℕ) (chkT chkS:ac) (ls pz:ℕ) (c:W G):W i3 :=
 if chkT then (if AE (c6 false c) d then [⟨ls,pz,c⟩] else [])
 else if chkS then (if i6 d c then [⟨ls,pz,c⟩] else [])
 else [⟨ls,pz,c⟩]
def q1 (t f e:ℕ) (d:ac) (kT sz ls pz:ℕ) (ws:W G)
  (a b:G) (sa sb pmCut:ℕ) (r s:W G) (g:ac):W i3 :=
 let tt:=if g then AF a.tt b.tt else AD a.tt b.tt
 if !l8 ls a.tt b.tt tt then [] else
 let j:=if g then AJ pz (AF (AD a.b b.nc) (AD b.b a.nc))
       else AJ pz (AF (AD a.a b.nc) (AD b.a a.nc))
 if !AE (AD j e) e then [] else
 if !(if g then I5 t tt ws else I2 tt ws) then [] else
 let x:=if g then AD a.a b.a else AF a.a b.a
 let y:=if g then AF a.b b.b else AD a.b b.b
 let zc:=AF x y
 let kR:=AU e 5
 let znc:=AI kR zc
 let n:=if g then AF a.lo b.lo else AD a.lo b.lo
 let o:=if g then AF a.hi b.hi else AD a.hi b.hi
 let k:=AI n o
 let i:=AD n k
 let l:=AI k i
 let nw:G:=⟨tt,n,o,i,k,l,x,y,zc,znc⟩
 let other:=AF pmCut (c6 d s)
 let h:=AF other (if d then k else i)
 (if AP (AJ sz 1) kT&&AE h f &&
   (!(d&&AE sz kT)||(AE (AF other i) f||AE (AF other l) f))
  then z9 f false (d&&AE sz kT) tt j (nw::r) else []) ++
 (let q:=AJ j a.c
  if AP sz kT&&AE (AD q e) e &&
   ((d&&AE sz kT)||AE (AF h sa) f) &&
   (!(d&&AE (AK sz) kT)||w4 f other i l a.s0 a.a0)
  then z9 f (d&&AE sz kT) (d&&AE (AK sz) kT) tt q (nw::a::r) else []) ++
 (let p:=AJ j b.c
  if AP sz kT&&AE (AD p e) e &&
   ((d&&AE sz kT)||AE (AF h sb) f) &&
   (!(d&&AE (AK sz) kT)||w4 f other i l b.s0 b.a0)
  then z9 f (d&&AE sz kT) (d&&AE (AK sz) kT) tt p (nw::b::r) else []) ++
 (let m:=AJ (AJ j a.c) b.c
  if AP (AK sz) kT&&AE (AD m e) e
  then z9 f (d&&AE (AK sz) kT) (d&&AE (AK (AK sz)) kT) tt m (nw::a::b::r) else [])
def F5 (g h e:ℕ) (d:ac) (kT sz ls pz:ℕ) (ws:W G) (a:G) (sa:ℕ) (i:W G) :
  W G->W G->ℕ->W i3
 | [],_,_=>[]
 | b::f,j,pmCut =>
  let sb:=d7 d b
  let r:=b8 i j f
  q1 g h e d kT sz ls pz ws a b sa sb pmCut r f false ++
  q1 g h e d kT sz ls pz ws a b sa sb pmCut r f true ++
  F5 g h e d kT sz ls pz ws a sa i f (b::j) (AF pmCut sb)
def t6 (f h e:ℕ) (d:ac) (kT sz ls pz:ℕ) (ws:W G):W G->W G->ℕ->W i3
 | [],_,_=>[]
 | a::rest,g,preCut =>
  let sa:=d7 d a
  F5 f h e d kT sz ls pz ws a sa g rest [] preCut ++
  t6 f h e d kT sz ls pz ws rest (a::g) (AF preCut sa)
def z8 (g f e:ℕ) (d:ac) (kT sz ls pz:ℕ) (ws:W G) (a:G) (preCut:ℕ) (r k:W G):W i3 :=
 let tt:=AI g a.tt
 if !q2 ls a.tt tt then [] else
 let h:=AJ pz a.c
 if !AE (AD h e) e then [] else
 if !n5 g tt ws then [] else
 let l:=AI f a.lo
 let m:=AI f a.hi
 let nw:G:=⟨tt,l,m,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩
 let other:=AF preCut (c6 d k)
 let i:=AF other (if d then a.s1 else a.a0)
 (if AP sz kT &&
   ((d&&AE sz kT)||AE i f) &&
   (!(d&&AE (AK sz) kT)||(AE (AF other a.a0) f||AE (AF other a.s0) f))
  then z9 f (d&&AE sz kT) (d&&AE (AK sz) kT) tt h (nw::r) else []) ++
 (let j:=AJ h a.c
  if AP (AK sz) kT&&AE (AD j e) e
  then z9 f (d&&AE (AK sz) kT) (d&&AE (AK (AK sz)) kT) tt j (nw::a::r) else [])
def u4 (f h e:ℕ) (d:ac) (kT sz ls pz:ℕ) (ws:W G):W G->W G->ℕ->W i3
 | [],_,_=>[]
 | a::post,g,preCut =>
  z8 f h e d kT sz ls pz ws a preCut (g.reverse++post) post ++
  u4 f h e d kT sz ls pz ws post (a::g) (AF preCut (d7 d a))
def s7 (e f d:ℕ) (nk:ℕ) (st0:i3):W i3 :=
 let sz:=X8 st0.ws
 let kT:=AK nk
 if AE sz (AK kT) then
  if AE (c6 false st0.ws) f then t6 e f d false kT sz st0.ls st0.pz st0.ws st0.ws [] 0 else []
 else
  t6 e f d true kT sz st0.ls st0.pz st0.ws st0.ws [] 0 ++
  u4 e f d true kT sz st0.ls st0.pz st0.ws st0.ws [] 0
lemma U8 {α:Type} (c:ac) (l:W α) (f:α->ac) :
  (if c=true then l else []).any f=(c&&l.any f):=by
 cases c<;>simp
lemma H9 (d:ℕ) (chkT chkS:ac) (ls pz:ℕ) (c:W G) (f:i3->ac) :
  (z9 d chkT chkS ls pz c).any f =
   if chkT then (AE (c6 false c) d&&f ⟨ls,pz,c⟩)
   else if chkS then (i6 d c&&f ⟨ls,pz,c⟩)
   else f ⟨ls,pz,c⟩:=by
 unfold z9;cases chkT<;>cases chkS<;>cases AE (c6 false c) d<;>cases i6 d c<;>simp
lemma Ao (f a b:G)(d e c:W G):c6 false (f::a::b::b8 d e c)=oQ (b6 (d.reverse++a::(e.reverse++b::c))) f.s0:=by
 simp only[b8,j1,j2,m4,n3,d7,f5];apply aw;intro r;simp only[ar];cases f.s0.testBit r<;>cases a.s0.testBit r<;>cases b.s0.testBit r <;>
 cases (c6 false d).testBit r<;>cases (c6 false e).testBit r<;>cases (c6 false c).testBit r<;>rfl
lemma K0 (f a:G)(d e c:W G):c6 false (f::a::b8 d e c)=oQ (oQ (oQ (oQ (b6 d) (b6 e)) (b6 c)) f.s0) a.s0:=by
 simp only[b8,j1,j2,m4,n3,d7,f5];apply aw;intro r;simp only[ar];cases f.s0.testBit r<;>cases a.s0.testBit r <;>
 cases (c6 false d).testBit r<;>cases (c6 false e).testBit r<;>cases (c6 false c).testBit r<;>rfl
lemma B3 {x:G}{c m r:W G}(h:x::c=m.reverse++r):(m=[]/\x::c=r)\/∃ e,m=e++[x]/\c=e.reverse++r:=by cases d:m.reverse with | nil=>left;have f:m=[]:=(by simpa using congrArg List.reverse d);exact⟨f,by simpa[f] using h⟩ | cons y g=>rw[d] at h;simp only[cl,cv] at h;exact inr ⟨g.reverse,by have:=congrArg List.reverse d;simpa[bf,h.1] using this,by simpa using h.2⟩
lemma t0 {c a b z:ℕ}(h:l8 c a b z=true)(g:c≠0)(f:a≠c)(e:b≠c):c < z:=by rcases (W0 ..).mp h with rfl | rfl | rfl | d;{exact absurd rfl g};{exact absurd rfl f};{exact absurd rfl e};{exact d}
lemma M2 {c a b z:ℕ}(h:c < z):l8 c a b z=true:=(W0 ..).mpr (inr (inr (inr h)))
lemma Hz {c a b z:ℕ}(h:b=c):l8 c a b z=true:=(W0 ..).mpr (inr (inr (inl h)))
lemma Ny (q v i:ℕ)(d:ac)(e sz ls pz:ℕ)(ws:W G)(a:G)(l:W G)(P:i3->ac):∀ j g,(F5 q v i d e sz ls pz ws a (d7 d a) l j g (oQ (c6 d l) (c6 d g))).any P=true<->∃ o b c,j=o.reverse++b::c/\∃ t:ac,(q1 q v i d e sz ls pz ws a b (d7 d a) (d7 d b) (oQ (c6 d l) (c6 d (o++g))) (b8 l (o++g) c) c t).any P=true:=by have z:∀ (p m:W G) (b:G),oQ (oQ (c6 d p) (c6 d m)) (d7 d b)=oQ (c6 d p) (c6 d (b::m)):=fun p m b=>by{change (c6 d p|||c6 d m)|||d7 d b=c6 d p|||(d7 d b|||c6 d m);rw[bm,bn (c6 d m) (d7 d b)]};intro j;induction j with | nil=>intro _;simp only[F5,any_nil,ae,false_iff,not_exists,not_and];intro o _ _ h;cases o.reverse<;>simp at h | cons b c ih =>{intro g;simp only[F5,any_append,af,z,ih (b::g)];constructor;{rintro ((h1 | h2) | ⟨o,a0,f,s,t,y⟩);{exact⟨[],b,c,rfl,false,by simpa using h1⟩};{exact⟨[],b,c,rfl,true,by simpa using h2⟩};{exact⟨o++[b],a0,f,by simpa[List.reverse_append,be] using s,t,by simpa[be] using y⟩}};{rintro⟨o,a0,f,s,t,y⟩;rcases B3 s with ⟨rfl,h0⟩ | ⟨a1,rfl,r⟩;{simp only[cv] at h0;rcases h0 with ⟨rfl,rfl⟩;cases t;{exact inl (inl (by simpa using y))};{exact inl (inr (by simpa using y))}};{exact inr ⟨a1,a0,f,r,t,by simpa[be] using y⟩}}}
lemma J7 (p r j:ℕ)(d:ac)(i sz ls pz:ℕ)(ws:W G)(P:i3->ac):∀ l f,(t6 p r j d i sz ls pz ws l f (c6 d f)).any P=true<->∃ m a g b c,l=m.reverse++a::(g.reverse++b::c)/\∃ o:ac,(q1 p r j d i sz ls pz ws a b (d7 d a) (d7 d b) (oQ (c6 d (m++f)) (c6 d g)) (b8 (m++f) g c) c o).any P=true:=by have q:∀ (x:G) (v:W G),oQ (c6 d v) (d7 d x)=c6 d (x::v):=fun x v=>bn _ _;have h0:∀ f:W G,c6 d f=oQ (c6 d f) (c6 d []):=fun f=>by{change c6 d f=c6 d f|||0;simp};intro l;induction l with | nil=>intro _;simp only[t6,any_nil,ae,false_iff,not_exists,not_and];intro m _ _ _ _ h;cases m.reverse<;>simp at h | cons a a0 ih =>{intro f;simp only[t6,any_append,af,q,ih (a::f)];rw[h0 f,Ny];constructor;{rintro (⟨g,b,c,e,o,t⟩ | ⟨m,z,g,b,c,e,o,h2⟩);{exact⟨[],a,g,b,c,by simpa using congrArg (a::·) e,o,by simpa using t⟩};{exact⟨m++[a],z,g,b,c,by simpa[List.reverse_append,be] using congrArg (a::·) e,o,by simpa[be] using h2⟩}};{rintro⟨m,z,g,b,c,y,o,t⟩;rcases B3 y with ⟨rfl,s⟩ | ⟨a1,rfl,e⟩;{simp only[cv] at s;rcases s with ⟨rfl,e⟩;exact inl ⟨g,b,c,e,o,by simpa using t⟩};{exact inr ⟨a1,z,g,b,c,e,o,by simpa[be] using t⟩}}}
lemma M7 (x:G)(c:W G):oQ (b7 c) x.s1=b7 (x::c):=bn _ _
lemma R2 (x:G)(c:W G):oQ (b6 c) x.s0=b6 (x::c):=bn _ _
lemma C5 (p m:W G)(x:G):oQ (oQ (b7 p) (b7 m)) x.s1=oQ (b7 p) (b7 (x::m)):=by change (b7 p|||b7 m)|||x.s1=b7 p|||(x.s1|||b7 m);rw[bm,bn (b7 m) x.s1]
lemma C4 (p m:W G)(x:G):oQ (oQ (b6 p) (b6 m)) x.s0=oQ (b6 p) (b6 (x::m)):=by change (b6 p|||b6 m)|||x.s0=b6 p|||(x.s0|||b6 m);rw[bm,bn (b6 m) x.s0]
lemma X6 (p:W G):b7 p=oQ (b7 p) (b7 []):=by change b7 p=b7 p|||0;simp
lemma X5 (p:W G):b6 p=oQ (b6 p) (b6 []):=by change b6 p=b6 p|||0;simp
lemma dX (a:G):a.s1=b7 [a]:=by change a.s1=a.s1|||0;simp
lemma dW (a:G):a.s0=b6 [a]:=by change a.s0=a.s0|||0;simp
lemma I7 {x y:ℕ}(h:ble x y=false):y < x:=by by_contra d;rw[ble_eq.mpr (db d)] at h;cases h
lemma C0 {x y:ℕ}(h:y < x):ble x y=false:=by cases c:ble x y with | false=>rfl | true=>have:=ble_eq.mp c;omega
lemma j3 {x y:ℕ}(h:x≠y):beq x y=false:=by cases c:beq x y with | false=>rfl | true=>exact absurd (beq_eq.mp c) h
lemma W4 {x y:ℕ}(h:x<=y):ble (sub x 1) y=true:=ble_eq.mpr (by change x - 1<=y;omega)
lemma B9 (c t:ac):AA false t c=(c&&t):=by cases c<;>rfl
abbrev e5 (guard:ℕ) (isOr:ac) (a b:G):G :=
 let tt:=if isOr then oQ a.tt b.tt else aQ a.tt b.tt
 let lo:=if isOr then oQ a.lo b.lo else aQ a.lo b.lo
 let hi:=if isOr then oQ a.hi b.hi else aQ a.hi b.hi
 let s1:=xor lo hi
 let s0:=aQ lo s1
 let a0:=xor s1 s0
 let xa:=if isOr then aQ a.a b.a else oQ a.a b.a
 let yb:=if isOr then oQ a.b b.b else aQ a.b b.b
 let zc:=oQ xa yb
 ⟨tt,lo,hi,s0,s1,a0,xa,yb,zc,xor (rQ guard 5) zc⟩
lemma H6 (g d e i f m ls pz:ℕ) (ws:W G) (h:ws.length=m+3) :
  (g2 g d e i f m).fTight ls pz (b6 ws) (Z ws)=e7 g d e i f (m+2) ls pz ws:=by
 cases m with
 | zero=>exact T9 g d e ws
 | succ m =>
  have hg:l7 d ws=false:=by
   rw[L3];cases ws with
   | nil=>simp at h
   | cons _ tl=>cases tl with | nil=>simp at h | cons _ _=>simp
  have j:ble ws.length (succ (succ (succ (succ m))))=true:=ble_eq.mpr (by omega);have k:beq ws.length (succ (succ (succ (succ m))))=true:=beq_eq.mpr (by omega);unfold e7;dsimp only;rw[L4,C2,hg,j,k]
lemma D1 (g d e i f m ls pz:ℕ) (ws:W G) (h:ws.length=m+2) :
  (g2 g d e i f m).fD0 ls pz (b6 ws) (Z ws)=e7 g d e i f (m+2) ls pz ws:=by
 cases m with
 | zero=>exact T9 g d e ws
 | succ m =>
  have hg:l7 d ws=false:=by
   rw[L3];cases ws with | nil=>simp at h | cons _ tl=>cases tl with | nil=>simp at h | cons _ _=>simp
  have k:ble ws.length (succ (succ (succ (succ m))))=true:=ble_eq.mpr (by omega);have j:beq ws.length (succ (succ (succ (succ m))))=false:=j3 (by omega);have l:beq ws.length (succ (succ (succ m)))=true:=beq_eq.mpr (by omega);unfold e7;dsimp only;rw[L4,C2,hg,k,j,l]
lemma H8 (g d e i f m ls pz:ℕ) (ws:W G) (h:ws.length=m+1) :
  (g2 g d e i f m).fD1 ls pz (b6 ws) (c5 ws) (Z ws)=e7 g d e i f (m+2) ls pz ws:=by
 cases m with
 | zero=>exact T9 g d e ws
 | succ m =>
  have hg:l7 d ws=false:=by
   rw[L3];cases ws with | nil=>simp at h | cons _ tl=>cases tl with | nil=>simp at h | cons _ _=>simp
  have l:ble ws.length (succ (succ (succ (succ m))))=true:=ble_eq.mpr (by omega);have k:beq ws.length (succ (succ (succ (succ m))))=false:=j3 (by omega);have j:beq ws.length (succ (succ (succ m)))=false:=j3 (by omega);have n:beq (succ ws.length) (succ (succ (succ m)))=true:=beq_eq.mpr (by omega);unfold e7;dsimp only;rw[L4,C2,hg,l,k,j,n]
lemma K8 (g d e i f m ls pz:ℕ) (ws:W G) (h:ws.length<=m) :
  (g2 g d e i f m).fD2 ls pz ws.length (b6 ws) (Z ws)=e7 g d e i f (m+2) ls pz ws:=by
 cases m with
 | zero=>exact T9 g d e ws
 | succ m =>
  have o:ble ws.length (succ (succ (succ (succ m))))=true:=ble_eq.mpr (by omega);have l:beq ws.length (succ (succ (succ (succ m))))=false:=j3 (by omega);have k:beq ws.length (succ (succ (succ m)))=false:=j3 (by omega);have j:beq (succ ws.length) (succ (succ (succ m)))=false:=j3 (by omega);unfold e7;dsimp only;rw[L4,C2,o,l,k,j];dsimp only
  by_cases h1:ws.length=1
  . have n:beq ws.length 1=true:=beq_eq.mpr h1
    change AA (motive:=fun _=>ac) _ true (AA (motive:=fun _=>ac) false (P4 d (Z ws)) (beq ws.length 1)) =
        AA (motive:=fun _=>ac) (AA (motive:=fun _=>ac) _ true (AA (motive:=fun _=>ac) false (P4 d (Z ws)) (beq ws.length 1))) true (l7 d ws)
    rw[n];dsimp only;rw[Be d h1]
    cases l7 d ws<;>rfl
  . have n:beq ws.length 1=false:=j3 h1
    have hg:l7 d ws=false:=by
     rw[L3];cases ws with
     | nil=>rfl
     | cons _ tl=>cases tl with | nil=>exact absurd rfl h1 | cons _ _=>simp
    rw[hg]
lemma B2 (o:ℕ) (k2:W G) (y v:q3) :
  let S1 p m:=oQ (b7 p) (b7 m)
  let S0 p m:=oQ (b6 p) (b6 m)
  let Hit a b e c d :=
   (l8 o a.tt b.tt (aQ a.tt b.tt)=true /\
    y a b (S1 e c) (b7 d) (S0 e c) (b6 d) e c (Z d) (aQ a.tt b.tt)=true) \/
   (l8 o a.tt b.tt (oQ a.tt b.tt)=true /\
    v a b (S1 e c) (b7 d) (S0 e c) (b6 d) e c (Z d) (oQ a.tt b.tt)=true)
  let Ex:=∃ e a c b d,k2=e.reverse++a::(c.reverse++b::d)/\Hit a b e c d
  (v6 o y v (Z k2)=true->Ex) /\
  ((k2.map G.tt).Nodup->Ex->v6 o y v (Z k2)=true):=by
 intro S1 S0 Hit Ex;let InEx a e f c:=∃ m1 b d,f=m1.reverse++b::d/\Hit a b e (m1++c) d;let OutEx f r:=∃ a7 a c b d,f=a7.reverse++a::(c.reverse++b::d)/\Hit a b (a7++r) c d;have d2:∀ a e c,¬ InEx a e [] c:=fun _ _ _ h=>by rcases h with ⟨m1,_,_,hr,_⟩;cases m1<;>simp at hr
 have d1:∀ r,¬ OutEx [] r:=fun _ h=>by rcases h with ⟨a7,_,_,_,_,hr,_⟩;cases a7<;>simp at hr
 have s:∀ a e b d c,InEx a e (b::d) c<->Hit a b e c d\/InEx a e d (b::c):=by
  intro a e b d c;constructor
  . rintro ⟨m1,U,j,hr,hh⟩;rcases B3 hr with ⟨rfl,h0⟩ | ⟨l3,rfl,c1⟩
    . simp only[cv] at h0;rcases h0 with ⟨rfl,rfl⟩;exact inl hh
    . exact inr ⟨l3,U,j,c1,by simpa[be] using hh⟩
  . rintro (hh | ⟨l3,U,j,c1,hh⟩)
    . exact ⟨[],b,d,rfl,hh⟩
    . exact ⟨l3++[b],U,j,by simpa[bf,be] using c1,by simpa[be] using hh⟩
 have b0:∀ a a1 r,OutEx (a::a1) r<->InEx a r a1 []\/OutEx a1 (a::r):=by
  intro a a1 r;constructor
  . rintro ⟨a7,r1,c,b,d,hr,hh⟩;rcases B3 hr with ⟨rfl,h0⟩ | ⟨u1,rfl,c1⟩
    . simp only[cv] at h0;rcases h0 with ⟨rfl,rfl⟩;exact inl ⟨c,b,d,rfl,by simpa using hh⟩
    . exact inr ⟨u1,r1,c,b,d,c1,by simpa[be] using hh⟩
  . rintro (⟨c,b,d,c1,hh⟩ | ⟨u1,r1,c,b,d,c1,hh⟩)
    . exact ⟨[],a,c,b,d,by simpa using congrArg (a::·) c1,by simpa using hh⟩
    . exact ⟨u1++[a],r1,c,b,d,by simpa[bf,be] using c1,by simpa[be] using hh⟩
 have hF:∀ a e f c,(o=0\/a.tt=o)->(C9 y v a e (Z f) c (S1 e c) (S0 e c)=true<->InEx a e f c):=by
  intro a e f;induction f with
  | nil=>intro c _;simp[C9,Z,d2]
  | cons b d ih =>
   intro c o0;unfold C9 at ih ⊢;dsimp only[Z];rw[h8,h8,af,af,s];dsimp only[S1,S0];rw[C5,C4,ih (b::c) o0];have hp:∀ t,l8 o a.tt b.tt t=true:=fun t=>(W0 ..).mpr (by tauto);simp only[Hit,S1,S0,hp,true_and,or_assoc]
 have hL:∀ a e f c,o≠0->a.tt≠o->a.tt<=o->(O2 o y v a e (Z f) c (S1 e c) (S0 e c)=true<->InEx a e f c):=by
  intro a e f;induction f with
  | nil=>intro c _ _ _;simp[O2,Z,d2]
  | cons b d ih =>
   intro c g l e1;unfold O2 at ih ⊢;dsimp only[Z];rw[h8,af,s];dsimp only[S1,S0];rw[C5,C4,ih (b::c) g l e1];apply or_congr_left;simp only[n7,Tr,Hit,S1,S0];by_cases e4:beq b.tt o=true
   . simp only[e4,↓reduceIte,af,Hz (beq_eq.mp e4),true_and]
   . simp only[e4,ae,↓reduceIte];have e2:b.tt≠o:=fun he=>e4 (beq_eq.mpr he);cases q:ble (oQ a.tt b.tt) o
     . simp only[ae,↓reduceIte,M2 (I7 q),true_and];constructor
       . exact inr
       . rintro (⟨i,_⟩ | h2);exact absurd (t0 i g l e2) (Nat.not_lt.mpr (le_trans (K2 a.tt b.tt) e1));exact h2
     . simp only[↓reduceIte,ae,false_iff];rintro (⟨i,_⟩ | ⟨i,_⟩)
       . exact absurd (t0 i g l e2) (Nat.not_lt.mpr (le_trans (K2 a.tt b.tt) e1))
       . exact absurd (t0 i g l e2) (Nat.not_lt.mpr (ble_eq.mp q))
 have hG:∀ a e f c,o≠0->a.tt≠o->o < a.tt->(O1 o y v a e (Z f) c (S1 e c) (S0 e c)=true<->InEx a e f c):=by
  intro a e f;induction f with
  | nil=>intro c _ _ _;simp[O1,Z,d2]
  | cons b d ih =>
   intro c g l e3;unfold O1 at ih ⊢;dsimp only[Z];rw[h8,h8,af,af,s];dsimp only[S1,S0];rw[C5,C4,ih (b::c) g l e3];rw[<- or_assoc];apply or_congr_left;have d3:l8 o a.tt b.tt (oQ a.tt b.tt)=true:=M2 (lt_of_lt_of_le e3 (T7 a.tt b.tt));simp only[Hit,S1,S0,d3,true_and];apply or_congr_left;simp only[n7];by_cases e4:beq b.tt o=true
   . simp only[e4,↓reduceIte,Hz (beq_eq.mp e4),true_and]
   . simp only[e4,ae,↓reduceIte];have e2:b.tt≠o:=fun he=>e4 (beq_eq.mpr he);cases o3:ble b.tt o
     . simp only[ae,↓reduceIte];cases l1:ble (aQ a.tt b.tt) o
       . simp only[ae,↓reduceIte,M2 (I7 l1),true_and]
       . simp only[↓reduceIte,ae,false_iff];rintro ⟨i,_⟩;exact absurd (t0 i g l e2) (Nat.not_lt.mpr (ble_eq.mp l1))
     . simp only[↓reduceIte,ae,false_iff];rintro ⟨i,_⟩;exact absurd (t0 i g l e2) (Nat.not_lt.mpr (le_trans (At a.tt b.tt) (ble_eq.mp o3)))
 have t2:∀ a e f c,
   (G5 o v a e (Z f) c (S1 e c) (S0 e c)=true->InEx a e f c) /\
   (o≠0->a.tt≠o->a.tt<=o->(∀ x ∈ f,x.tt≠o)->InEx a e f c->G5 o v a e (Z f) c (S1 e c) (S0 e c)=true):=by
  intro a e f;induction f with
  | nil=>intro c;exact ⟨fun h=>(by cases h),fun _ _ _ _ h=>(d2 a e c h).elim⟩
  | cons b d ih =>
   intro c;have ⟨ih1,ih2⟩:=ih (b::c);unfold G5;simp only[Z];constructor
   . intro h;cases c3:ble (oQ a.tt (oQ b.tt (g4 d))) o
     . simp only[c3,h8,af,s] at h ⊢;rcases h with h1 | h2
       . left;simp only[n7] at h1;cases q:ble (oQ a.tt b.tt) o
         . simp only[q,ae,↓reduceIte] at h1;exact inr ⟨M2 (I7 q),h1⟩
         . simp only[q,↓reduceIte,ae] at h1
       . dsimp only[S1,S0] at h2 ⊢;rw[C5,C4] at h2;exact inr (ih1 h2)
     . simp only[c3,n7,ae] at h
   . intro g l e1 b1 l0;obtain ⟨m1,U,j,hr,hh⟩:=l0;have b2:U ∈ b::d:=by rw[hr];simp
     have m0:o < oQ a.tt U.tt:=by
      rcases hh with ⟨i,_⟩ | ⟨i,_⟩
      . exact absurd (t0 i g l (b1 U b2)) (Nat.not_lt.mpr (le_trans (K2 a.tt U.tt) e1))
      . exact t0 i g l (b1 U b2)
     have c3:ble (oQ a.tt (oQ b.tt (g4 d))) o=false:=C0 (lt_of_lt_of_le m0 (Py b2));simp only[c3,h8,af];rcases (s a e b d c).mp ⟨m1,U,j,hr,hh⟩ with u3 | l2
     . left;simp only[n7];rcases u3 with ⟨i,_⟩ | ⟨i,h2⟩
       . exact absurd (t0 i g l (b1 b (by simp))) (Nat.not_lt.mpr (le_trans (K2 a.tt b.tt) e1))
       . simp only[C0 (t0 i g l (b1 b (by simp))),ae,↓reduceIte];exact h2
     . right;dsimp only[S1,S0];rw[C5,C4];exact ih2 g l e1 (fun z hz=>b1 z (by simp[hz])) l2
 have r2:∀ a e f c,o < a.tt ->
   (G0 v a e (Z f) c (S1 e c) (S0 e c)=true <->
    ∃ m1 b d,f=m1.reverse++b::d/\v a b (S1 e (m1++c)) (b7 d) (S0 e (m1++c)) (b6 d) e (m1++c) (Z d) (oQ a.tt b.tt)=true):=by
  intro a e f;induction f with
  | nil=>intro c _;simp only[G0,Z,ae,false_iff];rintro ⟨m1,_,_,h,_⟩;cases m1.reverse<;>simp at h
  | cons b d ih =>
   intro c e3;unfold G0 at ih ⊢;dsimp only[Z];rw[h8,af];dsimp only[S1,S0];rw[C5,C4,ih (b::c) e3];constructor
   . rintro (h1 | ⟨l3,U,j,c1,h2⟩)
     . exact ⟨[],b,d,rfl,h1⟩
     . exact ⟨l3++[b],U,j,by simpa[bf,be] using c1,by simpa[S1,S0,be] using h2⟩
   . rintro ⟨m1,U,j,hr,h2⟩;rcases B3 hr with ⟨rfl,h0⟩ | ⟨l3,rfl,c1⟩
     . simp only[cv] at h0;rcases h0 with ⟨rfl,rfl⟩;exact inl h2
     . exact inr ⟨l3,U,j,c1,by simpa[S1,S0,be] using h2⟩
 have t3:∀ a e f c,o≠0->a.tt≠o->o < a.tt ->
   (G4 o y v a e (Z f) c (S1 e c) (S0 e c)=true->InEx a e f c) /\
   ((∀ x ∈ f,x.tt≠o)->InEx a e f c->G4 o y v a e (Z f) c (S1 e c) (S0 e c)=true):=by
  intro a e f;induction f with
  | nil=>intro c _ _ _;exact ⟨fun h=>(by cases h),fun _ h=>(d2 a e c h).elim⟩
  | cons b d ih =>
   intro c g l e3;have ⟨ih1,ih2⟩:=ih (b::c) g l e3;have d3:∀ x:G,l8 o a.tt x.tt (oQ a.tt x.tt)=true:=fun x=>M2 (lt_of_lt_of_le e3 (T7 a.tt x.tt));unfold G4;simp only[Z];constructor
   . intro h;cases c3:ble (oQ b.tt (g4 d)) o
     . simp only[c3,h8,af,s] at h ⊢;rcases h with h1 | h2 | h3
       . left;simp only[n7] at h1;cases o3:ble b.tt o
         . simp only[o3,ae,↓reduceIte] at h1;cases l1:ble (aQ a.tt b.tt) o
           . simp only[l1,ae,↓reduceIte] at h1;exact inl ⟨M2 (I7 l1),h1⟩
           . simp only[l1,↓reduceIte,ae] at h1
         . simp only[o3,↓reduceIte,ae] at h1
       . exact inl (inr ⟨d3 b,h2⟩)
       . dsimp only[S1,S0] at h3 ⊢;rw[C5,C4] at h3;exact inr (ih1 h3)
     . simp only[c3,h8,af,s] at h ⊢;rcases h with h1 | h2
       . exact inl (inr ⟨d3 b,h1⟩)
       . dsimp only[S1,S0] at h2 ⊢;rw[C5,C4] at h2;obtain ⟨m1,U,j,hr,o1⟩:=(r2 a e d (b::c) e3).mp h2;exact inr ⟨m1,U,j,hr,inr ⟨d3 U,o1⟩⟩
   . intro b1 l0;cases c3:ble (oQ b.tt (g4 d)) o
     . simp only[h8,af];rcases (s a e b d c).mp l0 with hh | l2
       . rcases hh with ⟨i,h1⟩ | ⟨_,h2⟩
         . left;simp only[n7];have s1:=t0 i g l (b1 b (by simp));simp only[C0 (lt_of_lt_of_le s1 (At a.tt b.tt)),C0 s1,ae,↓reduceIte];exact h1
         . exact inr (inl h2)
       . right;right;dsimp only[S1,S0];rw[C5,C4];exact ih2 (fun z hz=>b1 z (by simp[hz])) l2
     . obtain ⟨m1,U,j,hr,hh⟩:=l0;have b2:U ∈ b::d:=by rw[hr];simp
       have hble_b':U.tt<=o:=le_trans (Gm b2) (ble_eq.mp c3)
       have o1:v a U (S1 e (m1++c)) (b7 j) (S0 e (m1++c)) (b6 j) e (m1++c) (Z j) (oQ a.tt U.tt)=true:=by
        rcases hh with ⟨i,_⟩ | ⟨_,h2⟩
        . exact absurd (t0 i g l (b1 U b2)) (Nat.not_lt.mpr (le_trans (At a.tt U.tt) hble_b'))
        . exact h2
       simp only[h8,af];rcases B3 hr with ⟨rfl,h0⟩ | ⟨l3,rfl,c1⟩
       . simp only[cv] at h0;rcases h0 with ⟨rfl,rfl⟩;exact inl o1
       . right;dsimp only[S1,S0];rw[C5,C4];exact (r2 a e d (b::c) e3).mpr ⟨l3,U,j,c1,by simpa[be] using o1⟩
 have w0:∀ f r,o=0->(G6 y v (Z f) r (b7 r) (b6 r)=true<->OutEx f r):=by
  intro f;induction f with
  | nil=>intro r _;simp[G6,Z,d1]
  | cons a a1 ih=>intro r o0;unfold G6 at ih ⊢;dsimp only[Z];rw[h8,af,b0,M7,R2,ih (a::r) o0,X6 r,X5 r,hF a r a1 [] (inl o0)]
 have v2:∀ f r,o≠0->(N5 o y v (Z f) r (b7 r) (b6 r)=true<->OutEx f r):=by
  intro f;induction f with
  | nil=>intro r _;simp[N5,Z,d1]
  | cons a a1 ih =>
   intro r g;unfold N5 at ih ⊢;dsimp only[Z];rw[h8,af,b0,M7,R2,ih (a::r) g,X6 r,X5 r,n7];apply or_congr_left;by_cases h4:beq a.tt o=true
   . simp only[h4,↓reduceIte];exact hF a r a1 [] (inr (beq_eq.mp h4))
   . simp only[h4,ae,↓reduceIte];have l:a.tt≠o:=fun he=>h4 (beq_eq.mpr he);cases q:ble a.tt o
     . exact hG a r a1 [] g l (I7 q)
     . exact hL a r a1 [] g l (ble_eq.mp q)
 have v1:∀ f r,o≠0 ->
   (G7 o y v (Z f) r (b7 r) (b6 r)=true->OutEx f r) /\
   ((∀ z ∈ f,z.tt≠o)->OutEx f r->G7 o y v (Z f) r (b7 r) (b6 r)=true):=by
  intro f;induction f with
  | nil=>intro r _;exact ⟨fun h=>(by cases h),fun _ h=>(d1 r h).elim⟩
  | cons a2 a0 ih =>
   intro r g;have ⟨ih1,ih2⟩:=ih (a2::r) g;unfold G7;simp only[Z];constructor
   . intro h;cases c3:ble (oQ a2.tt (g4 a0)) o
     . simp only[c3,h8,af,b0] at h ⊢;rcases h with h1 | h2
       . left;rw[X6 r,X5 r] at h1;cases q:ble a2.tt o
         . rw[q] at h1;exact (t3 a2 r a0 [] g (fun he=>by rw[he,ble_eq.mpr (le_refl _)] at q;cases q) (I7 q)).1 h1
         . rw[q] at h1;exact (t2 a2 r a0 []).1 h1
       . rw[M7,R2] at h2;exact inr (ih1 h2)
     . simp only[c3,n7,ae] at h
   . intro b1 l0;obtain ⟨a7,r1,c,U,j,hr,hh⟩:=l0;have k0:r1 ∈ a2::a0:=by rw[hr];simp
     have k3:U ∈ a2::a0:=by rw[hr];simp
     have c3:ble (oQ a2.tt (g4 a0)) o=false:=by
      apply C0;rcases hh with ⟨i,_⟩ | ⟨i,_⟩
      . exact lt_of_lt_of_le (t0 i g (b1 r1 k0) (b1 U k3)) (le_trans (K2 r1.tt U.tt) (Gm k0))
      . exact lt_of_lt_of_le (t0 i g (b1 r1 k0) (b1 U k3)) (Pz k0 k3)
     simp only[c3,h8,af];rcases (b0 a2 a0 r).mp ⟨a7,r1,c,U,j,hr,hh⟩ with s2 | s0
     . left;rw[X6 r,X5 r];cases q:ble a2.tt o
       . exact (t3 a2 r a0 [] g (b1 a2 (by simp)) (I7 q)).2 (fun z hz=>b1 z (by simp[hz])) s2
       . exact (t2 a2 r a0 []).2 g (b1 a2 (by simp)) (ble_eq.mp q) (fun z hz=>b1 z (by simp[hz])) s2
     . right;rw[M7,R2];exact ih2 (fun z hz=>b1 z (by simp[hz])) s0
 have r0:OutEx k2 []<->Ex:=by simp only[OutEx,Ex,AH]
 unfold v6;rw[n7];by_cases h0:beq o 0=true
 . simp only[h0,↓reduceIte];have k1:=(w0 k2 [] (beq_eq.mp h0)).trans r0;exact ⟨k1.mp,fun _=>k1.mpr⟩
 . simp only[h0,ae,↓reduceIte];have g:o≠0:=fun he=>h0 (beq_eq.mpr he);cases k2 with
   | nil=>exact ⟨fun h=>(by cases h),fun _ h=>(d1 [] (r0.mpr h)).elim⟩
   | cons a a1 =>
    dsimp only[Z];rw[n7];by_cases h4:beq a.tt o=true
    . simp only[h4,↓reduceIte];rw[h8,af,<- r0,b0,dX,dW];have hF':=hF a [] a1 [] (inr (beq_eq.mp h4));have ⟨u,n⟩:=v1 a1 [a] g;refine ⟨fun h=>h.elim (inl ∘ hF'.mp) (inr ∘ u),fun u2 h=>h.elim (inl ∘ hF'.mpr) (fun h2=>inr (n (fun z hz k=>(bg.mp u2).1 (az.mpr ⟨z,hz,k.trans (beq_eq.mp h4).symm⟩)) h2))⟩
    . simp only[h4,ae,↓reduceIte];have k1:=(v2 (a::a1) [] g).trans r0;exact ⟨k1.mp,fun _=>k1.mpr⟩
lemma r8 (ls:ℕ) (hA hO:f4) (ws:W G) :
  t4 ls hA hO (Z ws) =
  v6 ls (fun a b a7 s1 _ _ e h f tt=>hA a b a7 s1 e h f tt)
         (fun a b a7 s1 _ _ e h f tt=>hO a b a7 s1 e h f tt) (Z ws):=by
 let fA:q3:=fun a b a7 s1 _ _ e h f tt=>hA a b a7 s1 e h f tt;let fO:q3:=fun a b a7 s1 _ _ e h f tt=>hO a b a7 s1 e h f tt
 have hF:∀ a e d m a7 c9,m3 hA hO a e (Z d) m a7=C9 fA fO a e (Z d) m a7 c9:=fun a e d=>by
  induction d with | nil=>intros;rfl | cons b g ih=>intros;dsimp only[m3,C9,Z] at ih ⊢;rw[ih]
 have hL:∀ a e d m a7 c9,Eo ls hA hO a e (Z d) m a7=O2 ls fA fO a e (Z d) m a7 c9:=fun a e d=>by
  induction d with | nil=>intros;rfl | cons b g ih=>intros;dsimp only[Eo,O2,Z] at ih ⊢;rw[ih]
 have hG:∀ a e d m a7 c9,En ls hA hO a e (Z d) m a7=O1 ls fA fO a e (Z d) m a7 c9:=fun a e d=>by
  induction d with | nil=>intros;rfl | cons b g ih=>intros;dsimp only[En,O1,Z] at ih ⊢;rw[ih]
 have n:∀ a e d m a7 c9,o2 ls hO a e (Z d) m a7=G5 ls fO a e (Z d) m a7 c9:=fun a e d=>by
  induction d with | nil=>intros;rfl | cons b g ih=>intros;dsimp only[o2,G5,Z] at ih ⊢;rw[ih]
 have i:∀ a e d m a7 c9,F9 hO a e (Z d) m a7=G0 fO a e (Z d) m a7 c9:=fun a e d=>by
  induction d with | nil=>intros;rfl | cons b g ih=>intros;dsimp only[F9,G0,Z] at ih ⊢;rw[ih]
 have o:∀ a e d m a7 c9,m9 ls hA hO a e (Z d) m a7=G4 ls fA fO a e (Z d) m a7 c9:=fun a e d=>by
  induction d with | nil=>intros;rfl | cons b g ih=>intros;dsimp only[m9,G4,Z] at ih ⊢;rw[ih,i]
 have l:∀ d e a7 c9,E0 hA hO (Z d) e a7=G6 fA fO (Z d) e a7 c9:=fun d=>by
  induction d with | nil=>intros;rfl | cons a g ih=>intros;dsimp only[E0,G6,Z] at ih ⊢;rw[ih,hF]
 have k:∀ d e a7 c9,R5 ls hA hO (Z d) e a7=N5 ls fA fO (Z d) e a7 c9:=fun d=>by
  induction d with | nil=>intros;rfl | cons a g ih=>intros;dsimp only[R5,N5,Z] at ih ⊢;rw[ih,hG,hL,hF]
 have j:∀ d e a7 c9,E1 ls hA hO (Z d) e a7=G7 ls fA fO (Z d) e a7 c9:=fun d=>by
  induction d with | nil=>intros;rfl | cons a g ih=>intros;dsimp only[E1,G7,Z] at ih ⊢;rw[ih,o,n]
 unfold t4 v6;cases beq ls 0
 . cases ws with | nil=>rfl | cons a q=>dsimp only[Z];cases beq a.tt ls;exact k (a::q) [] 0 0;dsimp only;rw[j q [a] a.s1 a.s0,hF a [] q [] 0 0]
 . exact l ws [] 0 0
lemma E7 (nx cond d:ac):AA (motive:=fun _=>ac) nx (AA nx true d) cond=AA (motive:=fun _=>ac) nx true (AA false d cond):=by
 cases cond<;>cases d<;>cases nx<;>rfl
lemma Fv (nx b c:ac):AA (motive:=fun _=>ac) (AA nx true c) nx b=AA (motive:=fun _=>ac) nx true (AA c false b):=by
 cases b<;>cases c<;>cases nx<;>rfl
abbrev i4 (m60:ℕ) (isOr:ac) (h:f4):f4 :=
 fun a b a7 s1 pre mid post tt=>AA false (h a b a7 s1 pre mid post tt) (beq (oQ (oQ a7 s1) (xor (AA (aQ a.lo b.lo) (oQ a.lo b.lo) isOr) (AA (aQ a.hi b.hi) (oQ a.hi b.hi) isOr))) m60)
abbrev A3 (m60 v1:ℕ) (isOr:ac) (h k:f4):f4 :=
 fun a b a7 s1 pre mid post tt=>AA (AA (i4 m60 isOr h a b a7 s1 pre mid post tt) (k a b a7 s1 pre mid post tt) (beq b.tt v1)) (k a b a7 s1 pre mid post tt) (beq a.tt v1)
abbrev u0 (m60 v1 v2:ℕ) (isOr:ac) (h k:f4):f4 :=
 fun a b a7 s1 pre mid post tt=>AA (AA (i4 m60 isOr h a b a7 s1 pre mid post tt) (AA (i4 m60 isOr h a b a7 s1 pre mid post tt) (k a b a7 s1 pre mid post tt) (beq b.tt v1)) (beq a.tt v2)) (AA (i4 m60 isOr h a b a7 s1 pre mid post tt) (k a b a7 s1 pre mid post tt) (beq b.tt v2)) (beq a.tt v1)
lemma R0 (ls:ℕ) (a:G) (gA1 gO1 gA2 gO2:f4) (f d m:W G) (a7:ℕ)
  (h1:∀ b p s e c q t,gA1 a b p s e c q t=gA2 a b p s e c q t)
  (h2:∀ b p s e c q t,gO1 a b p s e c q t=gO2 a b p s e c q t) :
  (m3 gA1 gO1 a f (Z d) m a7=m3 gA2 gO2 a f (Z d) m a7) /\
  (o2 ls gO1 a f (Z d) m a7=o2 ls gO2 a f (Z d) m a7) /\
  (m9 ls gA1 gO1 a f (Z d) m a7=m9 ls gA2 gO2 a f (Z d) m a7):=by
 have cF:∀ d m a7,m3 gA1 gO1 a f (Z d) m a7=m3 gA2 gO2 a f (Z d) m a7:=fun d=>by
  induction d with | nil=>intros;rfl | cons b g ih=>intros;dsimp only[m3,Z] at ih ⊢;rw[ih,h1,h2]
 have cLN:∀ d m a7,o2 ls gO1 a f (Z d) m a7=o2 ls gO2 a f (Z d) m a7:=fun d=>by
  induction d with | nil=>intros;rfl | cons b g ih=>intros;dsimp only[o2,Z] at ih ⊢;rw[ih,h2]
 have cGNo:∀ d m a7,F9 gO1 a f (Z d) m a7=F9 gO2 a f (Z d) m a7:=fun d=>by
  induction d with | nil=>intros;rfl | cons b g ih=>intros;dsimp only[F9,Z] at ih ⊢;rw[ih,h2]
 have cGN:∀ d m a7,m9 ls gA1 gO1 a f (Z d) m a7=m9 ls gA2 gO2 a f (Z d) m a7:=fun d=>by
  induction d with | nil=>intros;rfl | cons b g ih=>intros;dsimp only[m9,Z] at ih ⊢;rw[ih,cGNo,h1,h2]
 exact ⟨cF d m a7,cLN d m a7,cGN d m a7⟩
lemma K9 (e ls:ℕ) (hA hO:f4) (a:G) (f d m:W G) (a7:ℕ) :
  (E3 e hA hO a a.tt a.lo a.hi f (Z d) m a7=m3 (i4 e false hA) (i4 e true hO) a f (Z d) m a7) /\
  (M9 e ls hO a a.tt a.lo a.hi f (Z d) m a7=o2 ls (i4 e true hO) a f (Z d) m a7) /\
  (M8 e ls hA hO a a.tt a.lo a.hi f (Z d) m a7=m9 ls (i4 e false hA) (i4 e true hO) a f (Z d) m a7):=by
 have cF:∀ d m a7,E3 e hA hO a a.tt a.lo a.hi f (Z d) m a7=m3 (i4 e false hA) (i4 e true hO) a f (Z d) m a7:=fun d=>by
  induction d with | nil=>intros;rfl | cons b g ih=>intros;dsimp only[E3,m3,Z,i4] at ih ⊢;rw[ih,E7]
 have cLN:∀ d m a7,M9 e ls hO a a.tt a.lo a.hi f (Z d) m a7=o2 ls (i4 e true hO) a f (Z d) m a7:=fun d=>by
  induction d with | nil=>intros;rfl | cons b g ih=>intros;dsimp only[M9,o2,Z,i4] at ih ⊢;rw[ih,E7,Fv]
 have cGNo:∀ d m a7,W9 e hO a a.tt a.lo a.hi f (Z d) m a7=F9 (i4 e true hO) a f (Z d) m a7:=fun d=>by
  induction d with | nil=>intros;rfl | cons b g ih=>intros;dsimp only[W9,F9,Z,i4] at ih ⊢;rw[ih,E7]
 have cGN:∀ d m a7,M8 e ls hA hO a a.tt a.lo a.hi f (Z d) m a7=m9 ls (i4 e false hA) (i4 e true hO) a f (Z d) m a7:=fun d=>by
  induction d with | nil=>intros;rfl | cons b g ih=>intros;dsimp only[M8,m9,Z,i4] at ih ⊢;rw[ih,cGNo,E7,E7]
 exact ⟨cF d m a7,cLN d m a7,cGN d m a7⟩
lemma V6 (e ls:ℕ) (hA hO:f4) (ws:W G) :
  X3 e ls hA hO (Z ws)=t4 ls (i4 e false hA) (i4 e true hO) (Z ws):=by
 have j:∀ d f a7,Dc e hA hO (Z d) f a7=E0 (i4 e false hA) (i4 e true hO) (Z d) f a7:=fun d=>by
  induction d with | nil=>intros;rfl | cons a g ih=>intros;dsimp only[Dc,E0,Z] at ih ⊢;rw[ih,(K9 e ls hA hO a _ g [] _).1]
 have i:∀ d f a7,Dd e ls hA hO (Z d) f a7=R5 ls (i4 e false hA) (i4 e true hO) (Z d) f a7:=fun d=>by
  induction d with | nil=>intros;rfl | cons a g ih=>intros;dsimp only[Dd,R5,Z] at ih ⊢;rw[ih,(K9 e ls hA hO a _ g [] _).1];rfl
 have h:∀ d f a7,De e ls hA hO (Z d) f a7=E1 ls (i4 e false hA) (i4 e true hO) (Z d) f a7:=fun d=>by
  induction d with | nil=>intros;rfl | cons a g ih=>intros;dsimp only[De,E1,Z] at ih ⊢;rw[ih,(K9 e ls hA hO a _ g [] _).2.1,(K9 e ls hA hO a _ g [] _).2.2]
 unfold X3 t4;cases beq ls 0
 . cases ws with | nil=>rfl | cons a q=>dsimp only[Z];cases beq a.tt ls;exact i (a::q) [] 0;dsimp only;rw[h q [a] a.s1,(K9 e ls hA hO a [] q [] 0).1]
 . exact j ws [] 0
lemma Bb (h ls v:ℕ) (hA hO kA kO:f4) (a:G) (f d m:W G) (a7:ℕ) :
  let gA:f4:=fun x b pm s e c q t=>AA (i4 h false hA x b pm s e c q t) (kA x b pm s e c q t) (beq b.tt v)
  let gO:f4:=fun x b pm s e c q t=>AA (i4 h true hO x b pm s e c q t) (kO x b pm s e c q t) (beq b.tt v)
  (w6 h v hA hO kA kO a a.tt a.lo a.hi f (Z d) m a7=m3 gA gO a f (Z d) m a7) /\
  (I9 h ls v hO kO a a.tt a.lo a.hi f (Z d) m a7=o2 ls gO a f (Z d) m a7) /\
  (D8 h ls v hA hO kA kO a a.tt a.lo a.hi f (Z d) m a7=m9 ls gA gO a f (Z d) m a7):=by
 intro gA gO
 have hF:∀ d m a7,w6 h v hA hO kA kO a a.tt a.lo a.hi f (Z d) m a7=m3 gA gO a f (Z d) m a7:=fun d=>by
  induction d with | nil=>intros;rfl | cons b g ih=>intros;dsimp only[w6,m3,Z,gA,gO,i4] at ih ⊢;rw[ih];cases beq b.tt v<;>simp only[h8,Bool.or_assoc]
 have i:∀ d m a7,D8 h ls v hA hO kA kO a a.tt a.lo a.hi f (Z d) m a7=m9 ls gA gO a f (Z d) m a7:=fun d=>by
  induction d with | nil=>intros;rfl | cons b g ih =>
   intros;dsimp only[D8,m9,Z,gA,gO,i4] at ih ⊢;rw[ih]
   cases ble (oQ b.tt (g4 g)) ls;cases beq b.tt v<;>cases ble b.tt ls<;>cases ble (aQ a.tt b.tt) ls<;>simp only[h8,Bool.or_assoc];rfl
 exact ⟨hF d m a7,rfl,i d m a7⟩
lemma Hh (f ls v1 v2:ℕ) (hA hO kA kO:f4) (ws:W G) :
  Ci f ls v1 v2 hA hO kA kO (Z ws)=t4 ls (u0 f v1 v2 false hA kA) (u0 f v1 v2 true hO kO) (Z ws):=by
 set fA:=u0 f v1 v2 false hA kA;set fO:=u0 f v1 v2 true hO kO
 have hC:∀ a e d a7,
   (beq a.tt v1=false->beq a.tt v2=false->E3 f hA hO a a.tt a.lo a.hi e (Z d) [] a7=m3 fA fO a e (Z d) [] a7/\M9 f ls hO a a.tt a.lo a.hi e (Z d) [] a7=o2 ls fO a e (Z d) [] a7/\M8 f ls hA hO a a.tt a.lo a.hi e (Z d) [] a7=m9 ls fA fO a e (Z d) [] a7) /\
   (beq a.tt v1=false->beq a.tt v2=true->w6 f v1 hA hO kA kO a a.tt a.lo a.hi e (Z d) [] a7=m3 fA fO a e (Z d) [] a7/\I9 f ls v1 hO kO a a.tt a.lo a.hi e (Z d) [] a7=o2 ls fO a e (Z d) [] a7/\D8 f ls v1 hA hO kA kO a a.tt a.lo a.hi e (Z d) [] a7=m9 ls fA fO a e (Z d) [] a7) /\
   (beq a.tt v1=true->w6 f v2 hA hO kA kO a a.tt a.lo a.hi e (Z d) [] a7=m3 fA fO a e (Z d) [] a7/\I9 f ls v2 hO kO a a.tt a.lo a.hi e (Z d) [] a7=o2 ls fO a e (Z d) [] a7/\D8 f ls v2 hA hO kA kO a a.tt a.lo a.hi e (Z d) [] a7=m9 ls fA fO a e (Z d) [] a7):=fun a e d a7 =>
  ⟨fun h1 h2=>let hd:=K9 f ls hA hO a e d [] a7;let hc:=R0 ls a _ _ fA fO e d [] a7 (fun _ _ _ _ _ _ _=>by dsimp only[fA,u0];rw[h1,h2]) (fun _ _ _ _ _ _ _=>by dsimp only[fO,u0];rw[h1,h2]);⟨hd.1.trans hc.1,hd.2.1.trans hc.2.1,hd.2.2.trans hc.2.2⟩,
   fun h1 h2=>let hd:=Bb f ls v1 hA hO kA kO a e d [] a7;let hc:=R0 ls a _ _ fA fO e d [] a7 (fun _ _ _ _ _ _ _=>by dsimp only[fA,u0];rw[h1,h2]) (fun _ _ _ _ _ _ _=>by dsimp only[fO,u0];rw[h1,h2]);⟨hd.1.trans hc.1,hd.2.1.trans hc.2.1,hd.2.2.trans hc.2.2⟩,
   fun h1=>let hd:=Bb f ls v2 hA hO kA kO a e d [] a7;let hc:=R0 ls a _ _ fA fO e d [] a7 (fun _ _ _ _ _ _ _=>by dsimp only[fA,u0];rw[h1]) (fun _ _ _ _ _ _ _=>by dsimp only[fO,u0];rw[h1]);⟨hd.1.trans hc.1,hd.2.1.trans hc.2.1,hd.2.2.trans hc.2.2⟩⟩
 have i:∀ d e a7,Cu f v1 v2 hA hO kA kO (Z d) e a7=E0 fA fO (Z d) e a7:=fun d=>by
  induction d with | nil=>intros;rfl | cons a g ih=>intros;dsimp only[Cu,E0,Z] at ih ⊢;rw[ih];cases h1:beq a.tt v1;cases h2:beq a.tt v2;rw[(hC a _ g _).1 h1 h2 |>.1];rw[(hC a _ g _).2.1 h1 h2 |>.1];rw[(hC a _ g _).2.2 h1 |>.1]
 have h:∀ d e a7,Cv f ls v1 v2 hA hO kA kO (Z d) e a7=E1 ls fA fO (Z d) e a7:=fun d=>by
  induction d with | nil=>intros;rfl | cons a g ih=>intros;dsimp only[Cv,E1,Z] at ih ⊢;rw[ih];cases h1:beq a.tt v1;cases h2:beq a.tt v2;rw[((hC a _ g _).1 h1 h2).2.1,((hC a _ g _).1 h1 h2).2.2];rw[((hC a _ g _).2.1 h1 h2).2.1,((hC a _ g _).2.1 h1 h2).2.2];rw[((hC a _ g _).2.2 h1).2.1,((hC a _ g _).2.2 h1).2.2]
 unfold Ci t4;cases beq ls 0
 . cases ws with | nil=>rfl | cons a q=>dsimp only[Z];cases beq a.tt ls;rfl;dsimp only;rw[h q [a] a.s1];cases h1:beq a.tt v1;cases h2:beq a.tt v2;rw[(hC a [] q 0).1 h1 h2 |>.1];rw[(hC a [] q 0).2.1 h1 h2 |>.1];rw[(hC a [] q 0).2.2 h1 |>.1]
 . exact i ws [] 0
lemma Hg (f ls v1:ℕ) (hA hO kA kO:f4) (ws:W G) :
  Ch f ls v1 hA hO kA kO (Z ws)=t4 ls (A3 f v1 false hA kA) (A3 f v1 true hO kO) (Z ws):=by
 set fA:=A3 f v1 false hA kA;set fO:=A3 f v1 true hO kO
 have hC:∀ a e d a7,
   (beq a.tt v1=false->w6 f v1 hA hO kA kO a a.tt a.lo a.hi e (Z d) [] a7=m3 fA fO a e (Z d) [] a7/\I9 f ls v1 hO kO a a.tt a.lo a.hi e (Z d) [] a7=o2 ls fO a e (Z d) [] a7/\D8 f ls v1 hA hO kA kO a a.tt a.lo a.hi e (Z d) [] a7=m9 ls fA fO a e (Z d) [] a7) /\
   (beq a.tt v1=true->m3 kA kO a e (Z d) [] a7=m3 fA fO a e (Z d) [] a7/\o2 ls kO a e (Z d) [] a7=o2 ls fO a e (Z d) [] a7/\m9 ls kA kO a e (Z d) [] a7=m9 ls fA fO a e (Z d) [] a7):=fun a e d a7 =>
  ⟨fun h1=>let hd:=Bb f ls v1 hA hO kA kO a e d [] a7;let hc:=R0 ls a _ _ fA fO e d [] a7 (fun _ _ _ _ _ _ _=>by dsimp only[fA,A3];rw[h1]) (fun _ _ _ _ _ _ _=>by dsimp only[fO,A3];rw[h1]);⟨hd.1.trans hc.1,hd.2.1.trans hc.2.1,hd.2.2.trans hc.2.2⟩,
   fun h1=>R0 ls a kA kO fA fO e d [] a7 (fun _ _ _ _ _ _ _=>by dsimp only[fA,A3];rw[h1]) (fun _ _ _ _ _ _ _=>by dsimp only[fO,A3];rw[h1])⟩
 have i:∀ d e a7,Cs f v1 hA hO kA kO (Z d) e a7=E0 fA fO (Z d) e a7:=fun d=>by
  induction d with | nil=>intros;rfl | cons a g ih=>intros;dsimp only[Cs,E0,Z] at ih ⊢;rw[ih];cases h1:beq a.tt v1;rw[(hC a _ g _).1 h1 |>.1];rw[(hC a _ g _).2 h1 |>.1]
 have h:∀ d e a7,Ct f ls v1 hA hO kA kO (Z d) e a7=E1 ls fA fO (Z d) e a7:=fun d=>by
  induction d with | nil=>intros;rfl | cons a g ih=>intros;dsimp only[Ct,E1,Z] at ih ⊢;rw[ih];cases h1:beq a.tt v1;rw[((hC a _ g _).1 h1).2.1,((hC a _ g _).1 h1).2.2];rw[((hC a _ g _).2 h1).2.1,((hC a _ g _).2 h1).2.2]
 unfold Ch t4;cases beq ls 0
 . cases ws with | nil=>rfl | cons a q=>dsimp only[Z];cases beq a.tt ls;rfl;dsimp only;rw[h q [a] a.s1];cases h1:beq a.tt v1;rw[(hC a [] q 0).1 h1 |>.1];rw[(hC a [] q 0).2 h1 |>.1]
 . exact i ws [] 0
lemma Fq (n f j kR ls pz:ℕ) (kX:ℕ->ℕ->ℕ->a8->ac) (ws:W G) :
  T6 n f j kR ls pz kX (Z ws) =
  v6 ls
   (fun a b _ _ k h e l i tt=>AA false (P2 f j kR pz kX a b e l i tt) (beq (oQ (oQ k h) (aQ (aQ a.lo b.lo) (xor (aQ a.lo b.lo) (aQ a.hi b.hi)))) f))
   (fun a b _ _ k h e l i tt=>AA false (P3 n f j kR pz kX a b e l i tt) (beq (oQ (oQ k h) (aQ (oQ a.lo b.lo) (xor (oQ a.lo b.lo) (oQ a.hi b.hi)))) f))
   (Z ws):=by
 let dA:=P2 f j kR pz kX;let dO:=P3 n f j kR pz kX;let fA:q3:=fun a b _ _ k h e l i tt=>AA false (dA a b e l i tt) (beq (oQ (oQ k h) (aQ (aQ a.lo b.lo) (xor (aQ a.lo b.lo) (aQ a.hi b.hi)))) f);let fO:q3:=fun a b _ _ k h e l i tt=>AA false (dO a b e l i tt) (beq (oQ (oQ k h) (aQ (oQ a.lo b.lo) (xor (oQ a.lo b.lo) (oQ a.hi b.hi)))) f)
 have hF:∀ a e d m a7 c9,X7 f dA dO a a.tt a.lo a.hi e (Z d) m c9=C9 fA fO a e (Z d) m a7 c9:=fun a e d=>by
  induction d with | nil=>intros;rfl | cons b g ih=>intros;dsimp only[X7,C9,Z] at ih ⊢;rw[ih]
 have s:∀ a e d m a7 c9,Cy f ls dO a a.tt a.lo a.hi e (Z d) m c9=G5 ls fO a e (Z d) m a7 c9:=fun a e d=>by
  induction d with | nil=>intros;rfl | cons b g ih=>intros;dsimp only[Cy,G5,Z] at ih ⊢;rw[ih,E7,Fv]
 have o:∀ a e d m a7 c9,Cg f dO a a.tt a.lo a.hi e (Z d) m c9=G0 fO a e (Z d) m a7 c9:=fun a e d=>by
  induction d with | nil=>intros;rfl | cons b g ih=>intros;dsimp only[Cg,G0,Z] at ih ⊢;rw[ih,E7]
 have t:∀ a e d m a7 c9,Cx f ls dA dO a a.tt a.lo a.hi e (Z d) m c9=G4 ls fA fO a e (Z d) m a7 c9:=fun a e d=>by
  induction d with | nil=>intros;rfl | cons b g ih=>intros;dsimp only[Cx,G4,Z] at ih ⊢;rw[ih,o]
 have r:∀ d e a7 c9,Cz f dA dO (Z d) e c9=G6 fA fO (Z d) e a7 c9:=fun d=>by
  induction d with | nil=>intros;rfl | cons a g ih=>intros;dsimp only[Cz,G6,Z] at ih ⊢;rw[ih,hF]
 have p:∀ d e a7 c9,Da f ls dA dO (Z d) e c9=G7 ls fA fO (Z d) e a7 c9:=fun d=>by
  induction d with | nil=>intros;rfl | cons a g ih=>intros;dsimp only[Da,G7,Z] at ih ⊢;rw[ih,t,s]
 unfold T6 v6;cases beq ls 0
 . cases ws with | nil=>rfl | cons a q=>dsimp only[Z];cases beq a.tt ls;rfl;dsimp only;rw[p q [a] a.s1 a.s0,hF a [] q [] 0 0]
 . exact r ws [] 0 0
lemma Gc (i j g kQ ls pz:ℕ)
  (kX:ℕ->ℕ->ℕ->a8->ac):∀ f e,
  U2 i j g kQ ls pz kX (Z f) e (b6 e)=true <->
  ∃ d a post1,f=d.reverse++a::post1 /\
   beq (oQ kQ a.s1) j=true /\
   U1 i j g ls pz kX a (d++e) (b6 (d++e)) (b6 post1) (Z post1)=true:=by
 intro f;induction f with
 | nil=>intro e;simp only[U2,Z,ae,false_iff];rintro ⟨d,_,_,h,_⟩;cases d.reverse<;>simp at h
 | cons a tl ih =>
  intro e;unfold U2 at ih ⊢;dsimp only[Z];rw[E7,h8,af,R2,ih (a::e)];constructor
  . rintro (h1 | ⟨d,a',post1,hr,hc,hh⟩)
    . obtain ⟨hc,hh⟩:=Qz h1;exact ⟨[],a,tl,rfl,hc,hh⟩
    . exact ⟨d++[a],a',post1,by simpa[bf,be] using hr,hc,by simpa[be] using hh⟩
  . rintro ⟨d,a',post1,hr,hc,hh⟩;rcases B3 hr with ⟨rfl,h0⟩ | ⟨l3,rfl,c1⟩
    . simp only[cv] at h0;rcases h0 with ⟨rfl,rfl⟩;exact inl (Ra hc hh)
    . exact inr ⟨l3,a',post1,c1,hc,by simpa[be] using hh⟩
lemma Gh (d i f ls pz:ℕ)
  (kX:ℕ->ℕ->ℕ->a8->ac) {ws g e:W G} {a:G}
  (h:ws=g.reverse++a::e) :
  U1 d i f ls pz kX a g (b6 g) (b6 e) (Z e) =
  (let tt:=xor d a.tt;let j:=sub pz a.c;let baseZ0:=oQ (oQ (b6 g) (b6 e)) a.a0
   let r:=g.reverse++e
   let nw:G:=⟨tt,xor i a.lo,xor i a.hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩
   beq baseZ0 i&&q2 ls a.tt tt&&beq (aQ j f) f&&n5 d tt ws &&
   kX tt j (b6 (nw::r)) (Z (nw::r))):=by
 have hc:(ws.map G.tt).contains (xor d a.tt)=(beq (xor d a.tt) a.tt||(g.map G.tt).contains (xor d a.tt)||(e.map G.tt).contains (xor d a.tt)):=by
  have k:∀ x y:ℕ,beq x y=(x==y):=fun _ _=>rfl;simp only[k];rw[h];simp only[AW,BT,cb,BE,AM,BC]
  cases (xor d a.tt)==a.tt<;>cases (g.map G.tt).contains (xor d a.tt)<;>cases (e.map G.tt).contains (xor d a.tt)<;>rfl
 unfold U1 n5;dsimp only;rw[Q4,O3,M5,hc];simp only[b8,BA,ct,CC,CH,bs]
 cases beq (oQ (oQ (b6 g) (b6 e)) a.a0) i <;>
 cases q2 ls a.tt (xor d a.tt)<;>cases beq (aQ (sub pz a.c) f) f <;>
 cases beq (xor d a.tt) 0<;>cases beq (xor d a.tt) d<;>cases beq (xor d a.tt) a.tt <;>
 cases (g.map G.tt).contains (xor d a.tt)<;>cases (e.map G.tt).contains (xor d a.tt) <;>
 simp only[al,ak,ao,an,ai,aj]
 . rfl
lemma Gd (i j g kQ ls pz:ℕ)
  (kX kY:ℕ->ℕ->ℕ->a8->ac):∀ f e,
  U4 i j g kQ ls pz kX kY (Z f) e (b7 e)=true <->
  ∃ d a post1,f=d.reverse++a::post1 /\
   U3 i j g kQ ls pz kX kY a (d++e) (b7 (d++e)) (b7 post1) (Z post1)=true:=by
 intro f;induction f with
 | nil=>intro e;simp only[U4,Z,ae,false_iff];rintro ⟨d,_,_,h,_⟩;cases d.reverse<;>simp at h
 | cons a tl ih =>
  intro e;unfold U4 at ih ⊢;dsimp only[Z];rw[h8,af,M7,ih (a::e)];constructor
  . rintro (hh | ⟨d,a',post1,hr,hh⟩)
    . exact ⟨[],a,tl,rfl,hh⟩
    . exact ⟨d++[a],a',post1,by simpa[bf,be] using hr,by simpa[be] using hh⟩
  . rintro ⟨d,a',post1,hr,hh⟩;rcases B3 hr with ⟨rfl,h0⟩ | ⟨l3,rfl,c1⟩
    . simp only[cv] at h0;rcases h0 with ⟨rfl,rfl⟩;exact inl hh
    . exact inr ⟨l3,a',post1,c1,by simpa[be] using hh⟩
lemma Gi (e g i kQ ls pz:ℕ)
  (kX kY:ℕ->ℕ->ℕ->a8->ac) {ws f d:W G} {a:G}
  (h:ws=f.reverse++a::d) :
  U3 e g i kQ ls pz kX kY a f (b7 f) (b7 d) (Z d) =
  (let tt:=xor e a.tt;let j:=sub pz a.c;let lY:=oQ (b7 f) (b7 d)
   let r:=f.reverse++d
   let nw:G:=⟨tt,xor g a.lo,xor g a.hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩
   q2 ls a.tt tt&&beq (aQ j i) i&&n5 e tt ws &&
   ((beq (oQ lY a.s1) g&&(beq (oQ lY a.a0) g||beq (oQ lY a.s0) g) &&
    i6 g (nw::r)&&kY tt j (b6 (nw::r)) (Z (nw::r))) ||
   (beq (oQ kQ a.a0) g&&beq (aQ (sub j a.c) i) i &&
    kX tt (sub j a.c) g (Z (nw::a::r))))):=by
 have hc:(ws.map G.tt).contains (xor e a.tt)=(beq (xor e a.tt) a.tt||(f.map G.tt).contains (xor e a.tt)||(d.map G.tt).contains (xor e a.tt)):=by
  have l:∀ x y:ℕ,beq x y=(x==y):=fun _ _=>rfl;simp only[l];rw[h];simp only[AW,BT,cb,BE,AM,BC]
  cases (xor e a.tt)==a.tt<;>cases (f.map G.tt).contains (xor e a.tt)<;>cases (d.map G.tt).contains (xor e a.tt)<;>rfl
 let nw0:G:=⟨xor e a.tt,xor g a.lo,xor g a.hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩
 have m:H1 g a.a0 a.s1 a.s0 f [] (Z d)=i6 g (nw0::(f.reverse++d)):=by
  simpa[b8,nw0] using Ai g nw0 f [] d
 unfold U3 n5;dsimp only;simp only[Q4,O3,M5,hc,m];simp only[b8,BA,ct,CC,CH,bs]
 cases q2 ls a.tt (xor e a.tt)<;>cases beq (aQ (sub pz a.c) i) i <;>
 cases beq (xor e a.tt) 0<;>cases beq (xor e a.tt) e<;>cases beq (xor e a.tt) a.tt <;>
 cases (f.map G.tt).contains (xor e a.tt)<;>cases (d.map G.tt).contains (xor e a.tt) <;>
 simp only[al,ak,ao,an,ai,aj,h8,B9,bt,bs]
 . have hs1:oQ a.s1 (b7 (f.reverse++d))=b7 (a::(f.reverse++d)):=rfl;have hs0:oQ a.s0 (b6 (f.reverse++d))=b6 (a::(f.reverse++d)):=rfl
   have k:oQ (c5 (f.reverse++d)) (aQ a.s1 (b7 (f.reverse++d)))=c5 (a::(f.reverse++d)):=by
    rw[<- u8];change c5 _|||(a.s1&&&d8 _)=(a.s1&&&d8 _)|||c5 _;exact bn _ _
   have hq:oQ a.tt (g4 (f.reverse++d))=g4 (a::(f.reverse++d)):=rfl;simp only[hs1,hs0,k,hq,nw0]
   cases beq (oQ (oQ (b7 f) (b7 d)) a.s1) g <;>
   cases beq (oQ (oQ (b7 f) (b7 d)) a.a0) g <;>
   cases beq (oQ (oQ (b7 f) (b7 d)) a.s0) g <;>
   cases i6 g (⟨xor e a.tt,xor g a.lo,xor g a.hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩::(f.reverse++d)) <;>
   cases beq (oQ kQ a.a0) g <;>
   cases beq (aQ (sub (sub pz a.c) a.c) i) i <;>
   simp only[bt,al,bs,ao,CK,ak,CD]<;>rfl
lemma Ge (i j g sz:ℕ) (kU lX:ac) (ls pz:ℕ)
  (kY:ℕ->ℕ->ℕ->a8->ac) (kZ kP:ℕ->ℕ->ℕ->ℕ->a8->ac):∀ f e,
  U6 i j g sz kU lX ls pz kY kZ kP (Z f) e (b7 e)=true <->
  ∃ d a post1,f=d.reverse++a::post1 /\
   U5 i j g sz kU lX ls pz kY kZ kP a (d++e) (b7 (d++e)) (b7 post1) (Z post1)=true:=by
 intro f;induction f with
 | nil=>intro e;simp only[U6,Z,ae,false_iff];rintro ⟨d,_,_,h,_⟩;cases d.reverse<;>simp at h
 | cons a tl ih =>
  intro e;unfold U6 at ih ⊢;dsimp only[Z];rw[h8,af,M7,ih (a::e)];constructor
  . rintro (hh | ⟨d,a',post1,hr,hh⟩)
    . exact ⟨[],a,tl,rfl,hh⟩
    . exact ⟨d++[a],a',post1,by simpa[bf,be] using hr,by simpa[be] using hh⟩
  . rintro ⟨d,a',post1,hr,hh⟩;rcases B3 hr with ⟨rfl,h0⟩ | ⟨l3,rfl,c1⟩
    . simp only[cv] at h0;rcases h0 with ⟨rfl,rfl⟩;exact inl hh
    . exact inr ⟨l3,a',post1,c1,by simpa[be] using hh⟩
lemma Gj (e i g sz:ℕ) (kU lX:ac) (ls pz:ℕ)
  (kY:ℕ->ℕ->ℕ->a8->ac) (kZ kP:ℕ->ℕ->ℕ->ℕ->a8->ac)
  {ws f d:W G} {a:G} (h:ws=f.reverse++a::d) :
  U5 e i g sz kU lX ls pz kY kZ kP a f (b7 f) (b7 d) (Z d) =
  (let tt:=xor e a.tt;let j:=sub pz a.c;let lY:=oQ (b7 f) (b7 d)
   let r:=f.reverse++d
   let nw:G:=⟨tt,xor i a.lo,xor i a.hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩
   q2 ls a.tt tt&&beq (aQ j g) g&&n5 e tt ws &&
   ((beq (oQ lY a.s1) i &&
    (if kU then kZ tt j (b6 (nw::r)) (c5 (nw::r)) (Z (nw::r))
    else kP tt j sz (b6 (nw::r)) (Z (nw::r)))) ||
   (beq (aQ (sub j a.c) g) g &&
    (if kU then i6 i (nw::a::r)&&kY tt (sub j a.c) (b6 (nw::a::r)) (Z (nw::a::r))
    else if lX then kZ tt (sub j a.c) (b6 (nw::a::r)) (c5 (nw::a::r)) (Z (nw::a::r))
    else kP tt (sub j a.c) (succ sz) (b6 (nw::a::r)) (Z (nw::a::r)))))):=by
 have hc:(ws.map G.tt).contains (xor e a.tt)=(beq (xor e a.tt) a.tt||(f.map G.tt).contains (xor e a.tt)||(d.map G.tt).contains (xor e a.tt)):=by
  have m:∀ x y:ℕ,beq x y=(x==y):=fun _ _=>rfl;simp only[m];rw[h];simp only[AW,BT,cb,BE,AM,BC]
  cases (xor e a.tt)==a.tt<;>cases (f.map G.tt).contains (xor e a.tt)<;>cases (d.map G.tt).contains (xor e a.tt)<;>rfl
 let nw0:G:=⟨xor e a.tt,xor i a.lo,xor i a.hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩
 have n:J9 i a.a0 a.s1 a.s0 a f [] (Z d)=i6 i (nw0::a::(f.reverse++d)):=by
  simpa[b8,nw0] using Aj i nw0 a f [] d
 unfold U5 n5;dsimp only;rw[Q4,O3,M5,hc,n];simp only[b8,BA,ct,CC,CH,bs]
 cases q2 ls a.tt (xor e a.tt)<;>cases beq (aQ (sub pz a.c) g) g <;>
 cases beq (xor e a.tt) 0<;>cases beq (xor e a.tt) e<;>cases beq (xor e a.tt) a.tt <;>
 cases (f.map G.tt).contains (xor e a.tt)<;>cases (d.map G.tt).contains (xor e a.tt) <;>
 simp only[al,ak,ao,an,ai,aj]
 . have hs1:oQ a.s1 (b7 (f.reverse++d))=b7 (a::(f.reverse++d)):=rfl;have hs0:oQ a.s0 (b6 (f.reverse++d))=b6 (a::(f.reverse++d)):=rfl
   have l:oQ (c5 (f.reverse++d)) (aQ a.s1 (b7 (f.reverse++d)))=c5 (a::(f.reverse++d)):=by
    rw[<- u8];change c5 _|||(a.s1&&&d8 _)=(a.s1&&&d8 _)|||c5 _;exact bn _ _
   have k:oQ (c5 (a::(f.reverse++d))) (aQ a.s1 (b7 (a::(f.reverse++d))))=c5 (nw0::a::(f.reverse++d)):=by
    rw[<- u8];change c5 _|||(a.s1&&&d8 _)=(a.s1&&&d8 _)|||c5 _;exact bn _ _
   have hq:oQ a.tt (g4 (f.reverse++d))=g4 (a::(f.reverse++d)):=rfl;simp only[hs1,hs0,l,k,hq,h8,B9]
   cases kU<;>cases lX<;>cases beq (oQ (oQ (b7 f) (b7 d)) a.s1) i <;>
   cases beq (aQ (sub (sub pz a.c) a.c) g) g<;>simp only[al,ak,ao,↓reduceIte,ae]<;>rfl
lemma B4 {e f d:W G}:oQ (oQ (b7 e) (b7 f)) (b7 d)=b7 (b8 e f d):=by
 simp only[b8,L8,m4,n3,f5,bm]
lemma x8 {e f d:W G}:oQ (oQ (b6 e) (b6 f)) (b6 d)=b6 (b8 e f d):=by
 simp only[b8,j1,m4,n3,f5,bm]
def k8 (pz:ℕ) (d:ac) (a b:G):ℕ :=
 if d then sub pz (oQ (aQ a.b b.nc) (aQ b.b a.nc)) else sub pz (oQ (aQ a.a b.nc) (aQ b.a a.nc))
def k5 (f e:ℕ) (d:ac) (a b:G) (ws:W G):ac :=
 if d then I5 f (e5 e d a b).tt ws else I2 (e5 e d a b).tt ws
lemma Iw (a1 a2 a3 a4 b1 b2 b3 b4:ac) (h1:a1=b1) (h2:a2=b2) (h3:a3=b3) (h4:a4=b4) :
 (a1||(a2||(a3||a4)))=(((b1||b2)||b3)||b4):=by subst h1 h2 h3 h4;ac_rfl
lemma F1 (w:G) (r:W G):a8.cons w (b7 r) (b6 r) (c5 r) (oQ w.tt (g4 r)) (Z r)=Z (w::r):=rfl
lemma Gu (w x:G) (r:W G):oQ (oQ (c5 r) (aQ x.s1 (b7 r))) (aQ w.s1 (oQ x.s1 (b7 r)))=c5 (w::x::r):=by
 change oQ (oQ (c5 r) (aQ x.s1 (b7 r))) (aQ w.s1 (b7 (x::r)))=_;rw[u9,u9]
lemma Qq (w a b:G) (r:W G) :
  oQ (oQ (oQ (c5 r) (aQ b.s1 (b7 r))) (aQ a.s1 (oQ b.s1 (b7 r)))) (aQ w.s1 (oQ a.s1 (oQ b.s1 (b7 r))))=c5 (w::a::b::r):=by
 change oQ (oQ (oQ (c5 r) (aQ b.s1 (b7 r))) (aQ a.s1 (b7 (b::r)))) (aQ w.s1 (b7 (a::b::r)))=_;rw[u9,u9,u9]
lemma M0 {ws e f d:W G} {a b:G} (h:ws=e.reverse++a::(f.reverse++b::d)) :
 (b8 e f d).length+2=ws.length:=by rw[h];unfold b8;simp only[length_append,AO,bh];omega
lemma K4 (nw x:G) (r:W G) :
  a8.cons nw (oQ x.s1 (b7 r)) (oQ x.s0 (b6 r)) (oQ (c5 r) (aQ x.s1 (b7 r))) (oQ nw.tt (oQ x.tt (g4 r)))
   (a8.cons x (b7 r) (b6 r) (c5 r) (oQ x.tt (g4 r)) (Z r))=Z (nw::x::r):=by simp only[Z,u9];rfl
lemma Gp (nw a b:G) (r:W G) :
  a8.cons nw (oQ a.s1 (oQ b.s1 (b7 r))) (oQ a.s0 (oQ b.s0 (b6 r)))
   (oQ (oQ (c5 r) (aQ b.s1 (b7 r))) (aQ a.s1 (oQ b.s1 (b7 r)))) (oQ nw.tt (oQ a.tt (oQ b.tt (g4 r))))
   (a8.cons a (oQ b.s1 (b7 r)) (oQ b.s0 (b6 r)) (oQ (c5 r) (aQ b.s1 (b7 r))) (oQ a.tt (oQ b.tt (g4 r)))
    (a8.cons b (b7 r) (b6 r) (c5 r) (oQ b.tt (g4 r)) (Z r)))=Z (nw::a::b::r):=by
 have h1:oQ (c5 r) (aQ b.s1 (b7 r))=c5 (b::r):=u9 b r;have h2:oQ (c5 (b::r)) (aQ a.s1 (oQ b.s1 (b7 r)))=c5 (a::b::r):=u9 a (b::r);simp only[h1,h2];rfl
lemma Ov {d:ℕ} {w x:G} {r:W G} (h:beq (oQ (oQ (b6 r) w.s0) x.s0) d=true):b6 (w::x::r)=d:=by
 rw[<- beq_eq.mp h];change _|||(x.s0|||b6 _)=(b6 _|||_)|||x.s0;rw[bn x.s0 (b6 _),<- bm,bn _ (b6 _)]
lemma Bq {g d e i f m ls pz sz:ℕ} {r:W G} (hl:r.length=sz) (hle:sz<=m+1) :
  AA ((g2 g d e i f m).fD2 ls pz sz (b6 r) (Z r))
       ((g2 g d e i f m).fD1 ls pz (b6 r) (c5 r) (Z r)) (beq (succ (succ sz)) (succ (succ (succ m)))) =
  e7 g d e i f (m+2) ls pz r:=by
 cases hk:beq (succ (succ sz)) (succ (succ (succ m)))
 . have:succ (succ sz)≠m+3:=fun h=>by rw[beq_eq.mpr h] at hk;cases hk
   rw[<- hl];exact K8 g d e i f m ls pz r (by omega)
 . have:=beq_eq.mp hk;exact H8 g d e i f m ls pz r (by omega)
lemma Ip (l f:ℕ) (e:ac) {ws g h d:W G} {a b:G}
  (p:ws=g.reverse++a::(h.reverse++b::d)) (k:G->ℕ->ℕ->ℕ->ℕ->a8->ac) :
  (let j:=if e then oQ a.lo b.lo else aQ a.lo b.lo
   let n:=if e then oQ a.hi b.hi else aQ a.hi b.hi
   let i:=xor j n;let m:=aQ j i;let o:=xor i m
   let tt:=if e then oQ a.tt b.tt else aQ a.tt b.tt
   AA (x3 tt a b g h (Z d) fun s1 s0 dup q slr=>s6 (rQ f 5) tt j n m i o a b fun nw=>k nw s1 s0 dup q slr)
    (x5 l tt a b g h (Z d) fun s1 s0 dup q slr=>s8 (rQ f 5) tt j n m i o a b fun nw=>k nw s1 s0 dup q slr) e) =
  (k5 l f e a b ws &&
   k (e5 f e a b) (b7 (b8 g h d)) (b6 (b8 g h d)) (c5 (b8 g h d)) (g4 (b8 g h d)) (Z (b8 g h d))):=by
 cases e
 . simp only[k5,e5,s6,ae,↓reduceIte];rw[O5 _ p]
 . simp only[k5,e5,s8,↓reduceIte];rw[O7 _ _ p]
lemma Ow (ls:ℕ) (ws:W G) (y v:q3) (P:ac->G->G->W G->ac)
  (h:∀ g e a f b d,ws=e.reverse++a::(f.reverse++b::d) ->
   (if g then v else y) a b (oQ (b7 e) (b7 f)) (b7 d) (oQ (b6 e) (b6 f)) (b6 d) e f (Z d) (if g then oQ a.tt b.tt else aQ a.tt b.tt)=P g a b (b8 e f d)) :
  let Ex:=∃ e a f b d,ws=e.reverse++a::(f.reverse++b::d)/\∃ g:ac,l8 ls a.tt b.tt (if g then oQ a.tt b.tt else aQ a.tt b.tt)=true/\P g a b (b8 e f d)=true
  (v6 ls y v (Z ws)=true->Ex)/\((ws.map G.tt).Nodup->Ex->v6 ls y v (Z ws)=true):=by
 intro Ex;have ⟨h1,h2⟩:=B2 ls ws y v;constructor
 . intro hr;obtain ⟨e,a,f,b,d,hs,hh⟩:=h1 hr;refine ⟨e,a,f,b,d,hs,?_⟩;rcases hh with ⟨hp,hy⟩ | ⟨hp,hv⟩
   . exact ⟨false,hp,(h false e a f b d hs).symm.trans hy⟩
   . exact ⟨true,hp,(h true e a f b d hs).symm.trans hv⟩
 . intro hnd ⟨e,a,f,b,d,hs,g,hp,hr⟩;apply h2 hnd;refine ⟨e,a,f,b,d,hs,?_⟩
   cases g
   . exact inl ⟨hp,(h false e a f b d hs).trans hr⟩
   . exact inr ⟨hp,(h true e a f b d hs).trans hr⟩
def P6 (g f h j d m pz:ℕ) (e:ac) (a b:G) (ws r:W G):ac :=
 let nw:=e5 d e a b;let i:=k8 pz e a b
 beq (oQ (b6 r) nw.s0) j&&beq (aQ i d) d&&k5 g d e a b ws &&
 e7 g f h j d (m+2) nw.tt i (nw::r)
def I0 (h g i e d m pz:ℕ) (f:ac) (a b:G) (ws r:W G):ac :=
 let nw:=e5 d f a b;let j:=k8 pz f a b;let o1:=b7 r
 beq (oQ o1 nw.s1) e&&beq (aQ j d) d&&(beq (oQ o1 nw.s0) e||beq (oQ o1 nw.a0) e) &&
 i6 e (nw::r)&&k5 h d f a b ws&&e7 h g i e d (m+2) nw.tt j (nw::r)
def D3 (h e g f d m pz:ℕ) (j:ac) (a b:G) (ws r:W G):ac :=
 let nw:=e5 d j a b;let i:=k8 pz j a b;let o1:=b7 r;let b0:=oQ (b6 r) nw.s0;let fr:=k5 h d j a b ws
 beq (aQ i d) d &&
 ((beq (oQ o1 nw.s1) f&&(beq (oQ o1 nw.s0) f||beq (oQ o1 nw.a0) f)&&i6 f (nw::r)&&fr&&e7 h e g f d (m+2) nw.tt i (nw::r)) ||
  (beq (oQ b0 a.s0) f&&beq (aQ (sub i a.c) d) d&&fr&&e7 h e g f d (m+2) nw.tt (sub i a.c) (nw::a::r)) ||
  (beq (oQ b0 b.s0) f&&beq (aQ (sub i b.c) d) d&&fr&&e7 h e g f d (m+2) nw.tt (sub i b.c) (nw::b::r)))
def q8 (g f h j d m pz:ℕ) (e:ac) (a b:G) (ws r:W G):ac :=
 let nw:=e5 d e a b;let i:=k8 pz e a b
 beq (oQ (b7 r) nw.s1) j&&beq (aQ i d) d&&k5 g d e a b ws &&
 e7 g f h j d (m+2) nw.tt i (nw::r)
def n4 (i f g e d m pz:ℕ) (j k:ac) (a b:G) (ws r:W G):ac :=
 let nw:=e5 d k a b;let h:=k8 pz k a b;let o1:=b7 r;let b1:=oQ o1 nw.s1;let fr:=k5 i d k a b ws
 beq (aQ h d) d &&
 ((beq b1 e&&fr&&e7 i f g e d (m+2) nw.tt h (nw::r)) ||
  (beq (oQ b1 a.s1) e&&beq (aQ (sub h a.c) d) d&&w4 e o1 nw.s0 nw.a0 a.s0 a.a0&&i6 e (nw::a::r)&&fr&&e7 i f g e d (m+2) nw.tt (sub h a.c) (nw::a::r)) ||
  (beq (oQ b1 b.s1) e&&beq (aQ (sub h b.c) d) d&&w4 e o1 nw.s0 nw.a0 b.s0 b.a0&&i6 e (nw::b::r)&&fr&&e7 i f g e d (m+2) nw.tt (sub h b.c) (nw::b::r)) ||
  (j&&beq (aQ (sub (sub h a.c) b.c) d) d&&beq (oQ e nw.s0) e&&fr&&e7 i f g e d (m+2) nw.tt (sub (sub h a.c) b.c) (nw::a::b::r)))
def X0 (g e f i d m sz pz:ℕ) (j:ac) (a b:G) (ws r:W G):ac :=
 let nw:=e5 d j a b;let h:=k8 pz j a b;let b1:=oQ (b7 r) nw.s1;let fr:=k5 g d j a b ws
 beq (aQ h d) d &&
 ((beq b1 i&&fr&&e7 g e f i d (m+2) nw.tt h (nw::r)) ||
  (beq (oQ b1 a.s1) i&&beq (aQ (sub h a.c) d) d&&fr&&e7 g e f i d (m+2) nw.tt (sub h a.c) (nw::a::r)) ||
  (beq (oQ b1 b.s1) i&&beq (aQ (sub h b.c) d) d&&fr&&e7 g e f i d (m+2) nw.tt (sub h b.c) (nw::b::r)) ||
  (beq (aQ (sub (sub h a.c) b.c) d) d&&fr &&
   (if beq (succ (succ sz)) (succ (succ (succ m))) then i6 i (nw::a::b::r)&&e7 g e f i d (m+2) nw.tt (sub (sub h a.c) b.c) (nw::a::b::r)
   else e7 g e f i d (m+2) nw.tt (sub (sub h a.c) b.c) (nw::a::b::r))))
lemma Bc {l g j h d m pz:ℕ} (e:ac) {ws i k f:W G} {a b:G}
  (hsz:ws.length=m+4) (n:ws=i.reverse++a::(k.reverse++b::f)) :
  AA false ((if e then P3 l h d (rQ d 5) pz (g2 l g j h d m).fTight else P2 h d (rQ d 5) pz (g2 l g j h d m).fTight) a b i k (Z f) (if e then oQ a.tt b.tt else aQ a.tt b.tt))
   (beq (oQ (oQ (oQ (b6 i) (b6 k)) (b6 f)) (aQ (if e then oQ a.lo b.lo else aQ a.lo b.lo) (xor (if e then oQ a.lo b.lo else aQ a.lo b.lo) (if e then oQ a.hi b.hi else aQ a.hi b.hi)))) h) =
  P6 l g j h d m pz e a b ws (b8 i k f):=by
 have hr:=M0 n;have hf:=H6 l g j h d m (e5 d e a b).tt (k8 pz e a b) (e5 d e a b::b8 i k f) (by simp;omega)
 cases e
 . simp only[P6,k5,k8,e5,P2,ae,↓reduceIte] at hf ⊢;rw[x8]
   cases h1:beq (oQ (b6 (b8 i k f)) _) h;simp;cases beq (aQ _ d) d;simp
   rw[O5 _ n];dsimp only[s6,CI];have hm:b6 (e5 d false a b::b8 i k f)=h:=(bn _ _).trans (beq_eq.mp h1);simp only[e5,ae,↓reduceIte] at hm;rw[hm] at hf;rw[F1,hf];simp
 . simp only[P6,k5,k8,e5,P3,↓reduceIte] at hf ⊢;rw[x8]
   cases h1:beq (oQ (b6 (b8 i k f)) _) h;simp;cases beq (aQ _ d) d;simp
   rw[O7 _ _ n];dsimp only[s8,CI];have hm:b6 (e5 d true a b::b8 i k f)=h:=(bn _ _).trans (beq_eq.mp h1);simp only[e5,↓reduceIte] at hm;rw[hm] at hf;rw[F1,hf];simp
lemma O9 {k g j l d m pz:ℕ} (e:ac) {ws h i f:W G} {a b:G}
  (hsz:ws.length=m+2) (n:ws=h.reverse++a::(i.reverse++b::f)) :
  AA false ((if e then Q9 k d (rQ d 5) pz (g2 k g j l d m).fD1 else Q7 d (rQ d 5) pz (g2 k g j l d m).fD1) a b (oQ (b7 h) (b7 i)) (b7 f) h i (Z f) (if e then oQ a.tt b.tt else aQ a.tt b.tt))
   (beq (oQ (oQ (oQ (b7 h) (b7 i)) (b7 f)) (xor (if e then oQ a.lo b.lo else aQ a.lo b.lo) (if e then oQ a.hi b.hi else aQ a.hi b.hi))) l) =
  q8 k g j l d m pz e a b ws (b8 h i f):=by
 have hr:=M0 n;have hd:=u9 (e5 d e a b) (b8 h i f);have h0:oQ (e5 d e a b).s0 (b6 (b8 h i f))=b6 (e5 d e a b::b8 h i f):=rfl;have hf:=H8 k g j l d m (e5 d e a b).tt (k8 pz e a b) (e5 d e a b::b8 h i f) (by simp;omega)
 cases e
 . simp only[q8,k5,k8,e5,Q7,ae,↓reduceIte] at hd h0 hf ⊢;rw[B4]
   cases beq (oQ (b7 (b8 h i f)) _) l;simp;cases beq (aQ _ d) d;simp
   rw[O5 _ n];dsimp only[s6,CI];rw[hd,h0,F1,hf];simp
 . simp only[q8,k5,k8,e5,Q9,↓reduceIte] at hd h0 hf ⊢;rw[B4]
   cases beq (oQ (b7 (b8 h i f)) _) l;simp;cases beq (aQ _ d) d;simp
   rw[O7 _ _ n];dsimp only[s8,CI];rw[hd,h0,F1,hf];simp
lemma E8 {h e f g d m pz:ℕ} (i j:ac) {ws n o k:W G} {a b:G}
  (hsz:ws.length=m+2) (z0:ws=n.reverse++a::(o.reverse++b::k)) (zd:i=true->b6 ws=g) :
  (if j then K7 h g d (rQ d 5) pz i (g2 h e f g d m).fTight (g2 h e f g d m).fD0 (g2 h e f g d m).fD1
   else K5 g d (rQ d 5) pz i (g2 h e f g d m).fTight (g2 h e f g d m).fD0 (g2 h e f g d m).fD1)
   a b (oQ (b7 n) (b7 o)) (b7 k) n o (Z k) (if j then oQ a.tt b.tt else aQ a.tt b.tt) =
  n4 h e f g d m pz i j a b ws (b8 n o k):=by
 have hrl:=M0 z0;set w:=e5 d j a b;set r:=b8 n o k;set l:=k8 pz j a b;have y:=Aj g w a n o k;have x:=Aj g w b n o k;have z1:=u9 w r;have za:oQ w.s0 (b6 r)=b6 (w::r):=rfl;have zc:oQ w.s0 (oQ a.s0 (b6 r))=b6 (w::a::r):=rfl;have zb:oQ w.s0 (oQ b.s0 (b6 r))=b6 (w::b::r):=rfl;have v:=H8 h e f g d m w.tt l (w::r) (by simp;omega);have u:=D1 h e f g d m w.tt (sub l a.c) (w::a::r) (by simp;omega);have t:=D1 h e f g d m w.tt (sub l b.c) (w::b::r) (by simp;omega);have z:=F1 w r;have q:=K4 w a r;have p:=K4 w b r;have s:=Gp w a b r
 have z2:(i&&(beq (aQ (sub (sub l a.c) b.c) d) d&&(beq (oQ g w.s0) g&&(k5 h d j a b ws&&(g2 h e f g d m).fTight w.tt (sub (sub l a.c) b.c) g (Z (w::a::b::r)))))) =
   (i&&beq (aQ (sub (sub l a.c) b.c) d) d&&beq (oQ g w.s0) g&&k5 h d j a b ws&&e7 h e f g d (m+2) w.tt (sub (sub l a.c) b.c) (w::a::b::r)):=by
  cases zf:i;simp;cases ze:beq (oQ g w.s0) g;simp
  have hm:b6 (w::a::b::r)=g:=by rw[j1,Ao,<- z0,zd zf];exact beq_eq.mp ze
  have hf:=H6 h e f g d m w.tt (sub (sub l a.c) b.c) (w::a::b::r) (by simp;omega);rw[hm] at hf;rw[hf];ac_rfl
 cases j
 . simp only[w,r,l,n4,k5,k8,e5,K5,Bo,Hb,ae,↓reduceIte] at y x z1 za zc zb v u t z q p s z2 ⊢;rw[B4];cases beq (aQ (sub pz _) d) d;simp;simp only[ak,h8,B9,O5 _ z0,s6,z,q,p,s,y,x,z1,za,zc,zb,v,u,t];exact Iw _ _ _ _ _ _ _ _ (by ac_rfl) (by ac_rfl) (by ac_rfl) z2
 . simp only[w,r,l,n4,k5,k8,e5,K7,Bu,Hf,↓reduceIte] at y x z1 za zc zb v u t z q p s z2 ⊢;rw[B4];cases beq (aQ (sub pz _) d) d;simp;simp only[ak,h8,B9,O7 _ _ z0,s8,z,q,p,s,y,x,z1,za,zc,zb,v,u,t];exact Iw _ _ _ _ _ _ _ _ (by ac_rfl) (by ac_rfl) (by ac_rfl) z2
lemma Ay {l g j k d m pz:ℕ} (e:ac) {ws h i f:W G} {a b:G}
  (hsz:ws.length=m+3) (q:ws=h.reverse++a::(i.reverse++b::f)) :
  AA false ((if e then Cn l k d (rQ d 5) pz (g2 l g j k d m).fD0 else Ck k d (rQ d 5) pz (g2 l g j k d m).fD0) a b (oQ (b7 h) (b7 i)) (b7 f) h i (Z f) (if e then oQ a.tt b.tt else aQ a.tt b.tt))
   (beq (oQ (oQ (oQ (b7 h) (b7 i)) (b7 f)) (xor (if e then oQ a.lo b.lo else aQ a.lo b.lo) (if e then oQ a.hi b.hi else aQ a.hi b.hi))) k) =
  I0 l g j k d m pz e a b ws (b8 h i f):=by
 have hr:=M0 q;have p:=Ai k (e5 d e a b) h i f;have h0:oQ (e5 d e a b).s0 (b6 (b8 h i f))=b6 (e5 d e a b::b8 h i f):=rfl;have o:=F1 (e5 d e a b) (b8 h i f);have n:=D1 l g j k d m (e5 d e a b).tt (k8 pz e a b) (e5 d e a b::b8 h i f) (by simp;omega)
 cases e
 . simp only[I0,k5,k8,e5,Ck,ae,↓reduceIte] at p h0 o n ⊢;rw[B4,p,O5 _ q];simp only[s6,h0,o,n,h8,B9];ac_rfl
 . simp only[I0,k5,k8,e5,Cn,↓reduceIte] at p h0 o n ⊢;rw[B4,p,O7 _ _ q];simp only[s8,h0,o,n,h8,B9];ac_rfl
lemma Fu {f e g h d m ls pz:ℕ} {ws:W G} (hsz:ws.length=m+3) :
  let Ex:=∃ p a q b j,ws=p.reverse++a::(q.reverse++b::j)/\∃ i:ac,l8 ls a.tt b.tt (e5 d i a b).tt=true/\D3 f e g h d m pz i a b ws (b8 p q j)=true;
  (U0 f h d (rQ d 5) ls pz (g2 f e g h d m).fTight (g2 f e g h d m).fD0 (Z ws)=true->Ex) /\
  ((ws.map G.tt).Nodup->Ex->U0 f h d (rQ d 5) ls pz (g2 f e g h d m).fTight (g2 f e g h d m).fD0 (Z ws)=true):=by
 unfold U0;apply Ow ls ws _ _ (fun i a b r=>D3 f e g h d m pz i a b ws r);intro i p a q b j z;have:=M0 z;set w:=e5 d i a b;set r:=b8 p q j;set o:=k8 pz i a b;set fr:=k5 f d i a b ws
 have z0:∀ (x:G) (px:ℕ),AA false (AA false (fr&&(g2 f e g h d m).fTight w.tt px h (Z (w::x::r))) (beq (aQ px d) d)) (beq (oQ (oQ (b6 r) w.s0) x.s0) h) =
   (beq (oQ (oQ (b6 r) w.s0) x.s0) h&&beq (aQ px d) d&&fr&&e7 f e g h d (m+2) w.tt px (w::x::r)):=fun x px=>by
  cases hb:beq (oQ (oQ (b6 r) w.s0) x.s0) h;simp;cases beq (aQ px d) d;simp
  have hf:=H6 f e g h d m w.tt px (w::x::r) (by simp;omega);rw[Ov hb] at hf;rw[hf];simp
 have y:=Ai h w p q j;have v:=z0 a (sub o a.c);have u:=z0 b (sub o b.c);have n:=D1 f e g h d m w.tt o (w::r) (by simp;omega);have s:=F1 w r;have l:=K4 w a r;have k:=K4 w b r;have h0:oQ w.s0 (b6 r)=b6 (w::r):=rfl;have t:=Ip f d i z
 cases i
 . simp only[D3,w,r,o,fr,k5,k8,e5,ae,↓reduceIte] at y v u n s l k h0 t ⊢;rw[B4,x8];cases beq (aQ (sub pz _) d) d;simp;simp only[ak,h8,t,s,l,k];rw[h0,v,u,y,n];simp only[B9];ac_rfl
 . simp only[D3,w,r,o,fr,k5,k8,e5,↓reduceIte] at y v u n s l k h0 t ⊢;rw[B4,x8];cases beq (aQ (sub pz _) d) d;simp;simp only[ak,h8,t,s,l,k];rw[h0,v,u,y,n];simp only[B9];ac_rfl
lemma Bp {g e f j d m sz pz:ℕ} (i:ac) {ws n o l:W G} {a b:G}
  (hsz:ws.length=sz) (hlt:succ sz < m+3) (y:ws=n.reverse++a::(o.reverse++b::l)) :
  (let c9:=k8 pz i a b;let r5:=g2 g e f j d m
   AA false (X2 g j d (rQ d 5) sz (beq (succ (succ sz)) (succ (succ (succ m)))) (beq (succ (succ (succ sz))) (succ (succ (succ m)))) r5.fD0 r5.fD1 r5.fD2 i a b (oQ (b7 n) (b7 o)) (b7 l) n o (Z l) (if i then oQ a.tt b.tt else aQ a.tt b.tt) c9 (if i then oQ a.lo b.lo else aQ a.lo b.lo) (if i then oQ a.hi b.hi else aQ a.hi b.hi)) (beq (aQ c9 d) d)) =
  X0 g e f j d m sz pz i a b ws (b8 n o l):=by
 have hrl:=M0 y;set w:=e5 d i a b;set r:=b8 n o l;set k:=k8 pz i a b;set fr:=k5 g d i a b ws;have hD:=K8 g e f j d m w.tt k (w::r) (by simp;omega);rw[(by change _=sz - 1;simp;omega:(w::r).length=sub sz 1)] at hD;have z2:=@Bq g e f j d m w.tt (sub k a.c) sz (w::a::r) (by simp;omega) (by omega);have z1:=@Bq g e f j d m w.tt (sub k b.c) sz (w::b::r) (by simp;omega) (by omega)
 have u:AA (AA ((g2 g e f j d m).fD2 w.tt (sub (sub k a.c) b.c) (succ sz) (b6 (w::a::b::r)) (Z (w::a::b::r))) ((g2 g e f j d m).fD1 w.tt (sub (sub k a.c) b.c) (b6 (w::a::b::r)) (c5 (w::a::b::r)) (Z (w::a::b::r))) (beq (succ (succ (succ sz))) (succ (succ (succ m))))) (AA false ((g2 g e f j d m).fD0 w.tt (sub (sub k a.c) b.c) (b6 (w::a::b::r)) (Z (w::a::b::r))) (P1 j (Z (w::a::b::r)))) (beq (succ (succ sz)) (succ (succ (succ m)))) =
   (if beq (succ (succ sz)) (succ (succ (succ m))) then i6 j (w::a::b::r)&&e7 g e f j d (m+2) w.tt (sub (sub k a.c) b.c) (w::a::b::r) else e7 g e f j d (m+2) w.tt (sub (sub k a.c) b.c) (w::a::b::r)):=by
  cases hc:beq (succ (succ sz)) (succ (succ (succ m)))
  . have:succ (succ sz)≠m+3:=fun h=>by rw[beq_eq.mpr h] at hc;cases hc
    simp only[ae,↓reduceIte];exact Bq (by simp;omega) (by omega)
  . have:=beq_eq.mp hc;simp only[↓reduceIte];rw[Qg,B9,D1 g e f j d m _ _ _ (by simp;omega)]
 dsimp only[X0,X2];rw[B4];cases beq (aQ k d) d;simp;simp only[ak,h8,Ip g d i y];have x:=F1 w r;have q:=K4 w a r;have p:=K4 w b r;have s:=Gp w a b r;have za:oQ w.s0 (b6 r)=b6 (w::r):=rfl;have zc:oQ w.s0 (oQ a.s0 (b6 r))=b6 (w::a::r):=rfl;have zb:oQ w.s0 (oQ b.s0 (b6 r))=b6 (w::b::r):=rfl;have v:oQ w.s0 (oQ a.s0 (oQ b.s0 (b6 r)))=b6 (w::a::b::r):=rfl;have z0:=Gu w a r;have z:=Gu w b r;have t:=Qq w a b r;dsimp only[w,r,k,fr,e5] at hD z2 z1 u x q p s za zc zb v z0 z t ⊢;simp only[x,q,p,s,za,zc,zb,v,z0,z,t];rw[hD,z2,z1,u];simp only[B9];ac_rfl
lemma Sh (d:ac) {f g e:W G}:oQ (oQ (c6 d f) (c6 d g)) (c6 d e)=c6 d (b8 f g e):=by
 cases d;rw[<- j1,<- j1,<- j1,<- j1];exact x8
 rw[<- L8,<- L8,<- L8,<- L8];exact B4
lemma K1 (o j f:ℕ) (d:ac) (kT sz ls pz:ℕ) (ws p q n:W G) (a b:G) (m:ac) (P:i3->ac) :
  (q1 o j f d kT sz ls pz ws a b (d7 d a) (d7 d b) (oQ (c6 d p) (c6 d q)) (b8 p q n) n m).any P=true <->
  let w:=e5 f m a b;let k:=k8 pz m a b;let r:=b8 p q n
  let oD:=c6 d r;let bD:=oQ oD (d7 d w)
  l8 ls a.tt b.tt w.tt=true/\beq (aQ k f) f=true/\k5 o f m a b ws=true /\
  ((ble (sub sz 1) kT=true/\beq bD j=true/\(!(d&&beq sz kT)||(beq (oQ oD w.s0) j||beq (oQ oD w.a0) j))=true /\
    (if d&&beq sz kT then i6 j (w::r)=true/\P ⟨w.tt,k,w::r⟩=true else P ⟨w.tt,k,w::r⟩=true)) \/
   (ble sz kT=true/\beq (aQ (sub k a.c) f) f=true/\((d&&beq sz kT)||beq (oQ bD (d7 d a)) j)=true /\
    (!(d&&beq (succ sz) kT)||w4 j oD w.s0 w.a0 a.s0 a.a0)=true /\
    (if d&&beq sz kT then beq (c6 false (w::a::r)) j=true/\P ⟨w.tt,sub k a.c,w::a::r⟩=true
     else if d&&beq (succ sz) kT then i6 j (w::a::r)=true/\P ⟨w.tt,sub k a.c,w::a::r⟩=true
     else P ⟨w.tt,sub k a.c,w::a::r⟩=true)) \/
   (ble sz kT=true/\beq (aQ (sub k b.c) f) f=true/\((d&&beq sz kT)||beq (oQ bD (d7 d b)) j)=true /\
    (!(d&&beq (succ sz) kT)||w4 j oD w.s0 w.a0 b.s0 b.a0)=true /\
    (if d&&beq sz kT then beq (c6 false (w::b::r)) j=true/\P ⟨w.tt,sub k b.c,w::b::r⟩=true
     else if d&&beq (succ sz) kT then i6 j (w::b::r)=true/\P ⟨w.tt,sub k b.c,w::b::r⟩=true
     else P ⟨w.tt,sub k b.c,w::b::r⟩=true)) \/
   (ble (succ sz) kT=true/\beq (aQ (sub (sub k a.c) b.c) f) f=true /\
    (if d&&beq (succ sz) kT then beq (c6 false (w::a::b::r)) j=true/\P ⟨w.tt,sub (sub k a.c) b.c,w::a::b::r⟩=true
     else if d&&beq (succ (succ sz)) kT then i6 j (w::a::b::r)=true/\P ⟨w.tt,sub (sub k a.c) b.c,w::a::b::r⟩=true
     else P ⟨w.tt,sub (sub k a.c) b.c,w::a::b::r⟩=true))):=by
 dsimp only;unfold q1;have h1:∀ (c:ac) (l:W i3),(if !c then [] else l).any P=true<->c=true/\l.any P=true:=fun c l=>by cases c<;>simp
 have h2:∀ (c e g:ac) (i h:ℕ) (l:W G),(if c then z9 j e g i h l else []).any P=true <->
   c=true/\(if e then beq (c6 false l) j=true/\P ⟨i,h,l⟩=true else if g then i6 j l=true/\P ⟨i,h,l⟩=true else P ⟨i,h,l⟩=true):=fun c e g i h l=>by
  cases c<;>cases e<;>cases g<;>simp[H9]
 cases m<;>(
  simp only[e5,k8,k5,ae,↓reduceIte,h1,any_append,af,h2,Sh]
  cases d<;>simp only[d7,ae,↓reduceIte,al,ak,aj,an,ao,ah,af,true_and,true_or,false_or,and_assoc,or_assoc])
lemma Fm {i e g l d m ls pz:ℕ} {ws j k f:W G} {a b:G} (h:ac)
  (heq4:ws.length=m+4) :
  (l8 ls a.tt b.tt (e5 d h a b).tt=true/\P6 i e g l d m pz h a b ws (b8 j k f)=true) <->
  (q1 i l d false (succ (succ (succ m))) ws.length ls pz ws a b (d7 false a) (d7 false b) (oQ (c6 false j) (c6 false k)) (b8 j k f) f h).any
   (fun s=>e7 i e g l d (m+2) s.ls s.pz s.ws)=true:=by
 rw[K1];dsimp only
 simp only[P6,ble_eq.mpr (by change ws.length - 1<=m+3;omega:sub ws.length 1<=succ (succ (succ m))),C0 (by omega:succ (succ (succ m)) < ws.length),C0 (by omega:succ (succ (succ m)) < succ ws.length),
  d7,j1,ae,↓reduceIte,al,aj,an,true_and,false_and,or_false,ah];tauto
lemma Fx {i e g l d m ls pz:ℕ} {ws j k f:W G} {a b:G} (h:ac)
  (hlt2:succ ws.length < m+3) :
  (l8 ls a.tt b.tt (e5 d h a b).tt=true/\X0 i e g l d m ws.length pz h a b ws (b8 j k f)=true) <->
  (q1 i l d true (succ (succ (succ m))) ws.length ls pz ws a b (d7 true a) (d7 true b) (oQ (c6 true j) (c6 true k)) (b8 j k f) f h).any
   (fun s=>e7 i e g l d (m+2) s.ls s.pz s.ws)=true:=by
 rw[K1];dsimp only
 simp only[X0,W4 (by omega:ws.length<=succ (succ (succ m))),ble_eq.mpr (by omega:ws.length<=succ (succ (succ m))),ble_eq.mpr (by omega:succ ws.length<=succ (succ (succ m))),
  j3 (by omega:ws.length≠succ (succ (succ m))),j3 (by omega:succ ws.length≠succ (succ (succ m))),
  d7,L8,ae,↓reduceIte,ak,aj,an,ao,true_and,ah,af]
 cases beq (succ (succ ws.length)) (succ (succ (succ m)))<;>(simp only[ae,↓reduceIte,ah];tauto)
lemma H5 {i d e j f m pz:ℕ} {ws0f g:ac} {a b:G} {ws r:W G}
  (h:q8 i d e j f m pz g a b ws r=true) :
  n4 i d e j f m pz ws0f g a b ws r=true:=by
 unfold q8 at h;unfold n4;simp only[ah,af] at h ⊢;obtain ⟨⟨⟨hb,k⟩,hf⟩,he⟩:=h;exact ⟨k,inl (inl (inl ⟨⟨hb,hf⟩,he⟩))⟩
lemma Pn {i d e j f m pz:ℕ} {g:ac} {a b:G} {ws r:W G}
  (h:I0 i d e j f m pz g a b ws r=true) :
  D3 i d e j f m pz g a b ws r=true:=by
 unfold I0 at h;unfold D3;simp only[ah,af] at h ⊢;obtain ⟨⟨⟨⟨⟨hb,k⟩,h0⟩,hd⟩,hf⟩,he⟩:=h;exact ⟨k,inl (inl ⟨⟨⟨⟨hb,h0⟩,hd⟩,hf⟩,he⟩)⟩
lemma Bg {i e g j d m pz v1:ℕ} (f:ac) {ws k l h:W G} {a b:G}
  (n:ws.length=m+2) (o:ws=k.reverse++a::(l.reverse++b::h)) :
  (let r5:=g2 i e g j d m;let lo:=rQ d 5
   A3 j v1 f (if f then Q9 i d lo pz r5.fD1 else Q7 d lo pz r5.fD1)
    (if f then K7 i j d lo pz false r5.fTight r5.fD0 r5.fD1 else K5 j d lo pz false r5.fTight r5.fD0 r5.fD1)
    a b (oQ (b7 k) (b7 l)) (b7 h) k l (Z h) (if f then oQ a.tt b.tt else aQ a.tt b.tt)) =
  AA (AA (q8 i e g j d m pz f a b ws (b8 k l h))
   (n4 i e g j d m pz false f a b ws (b8 k l h)) (beq b.tt v1))
   (n4 i e g j d m pz false f a b ws (b8 k l h)) (beq a.tt v1):=by
 have hd:=@O9 i e g j d m pz f ws k l h a b n o;have hk:=@E8 i e g j d m pz false f ws k l h a b n o (by simp)
 cases f
 . simp only[ae,↓reduceIte] at hd hk ⊢;dsimp only[A3,i4];rw[hd,hk]
 . simp only[↓reduceIte] at hd hk ⊢;dsimp only[A3,i4];rw[hd,hk]
lemma Bh {i e g j d m pz v1 v2:ℕ} (f:ac) {ws k l h:W G} {a b:G}
  (n:ws.length=m+2) (o:ws=k.reverse++a::(l.reverse++b::h)) :
  (let r5:=g2 i e g j d m;let lo:=rQ d 5
   u0 j v1 v2 f (if f then Q9 i d lo pz r5.fD1 else Q7 d lo pz r5.fD1)
    (if f then K7 i j d lo pz false r5.fTight r5.fD0 r5.fD1 else K5 j d lo pz false r5.fTight r5.fD0 r5.fD1)
    a b (oQ (b7 k) (b7 l)) (b7 h) k l (Z h) (if f then oQ a.tt b.tt else aQ a.tt b.tt)) =
  AA (AA (q8 i e g j d m pz f a b ws (b8 k l h))
   (AA (q8 i e g j d m pz f a b ws (b8 k l h)) (n4 i e g j d m pz false f a b ws (b8 k l h)) (beq b.tt v1)) (beq a.tt v2))
   (AA (q8 i e g j d m pz f a b ws (b8 k l h)) (n4 i e g j d m pz false f a b ws (b8 k l h)) (beq b.tt v2)) (beq a.tt v1):=by
 have hd:=@O9 i e g j d m pz f ws k l h a b n o;have hk:=@E8 i e g j d m pz false f ws k l h a b n o (by simp)
 cases f
 . simp only[ae,↓reduceIte] at hd hk ⊢;dsimp only[u0,i4];rw[hd,hk]
 . simp only[↓reduceIte] at hd hk ⊢;dsimp only[u0,i4];rw[hd,hk]
lemma J8 (j k i:ℕ) (d:ac) (kT sz ls pz:ℕ) (ws:W G) (P:i3->ac) :
  ∀ g f,(u4 j k i d kT sz ls pz ws g f (c6 d f)).any P=true <->
  ∃ e a post1,g=e.reverse++a::post1 /\
   (z8 j k i d kT sz ls pz ws a (c6 d (e++f)) ((e++f).reverse++post1) post1).any P=true:=by
 intro g;induction g with
 | nil=>intro f;simp only[u4,any_nil,ae,false_iff];rintro ⟨e,_,_,h,_⟩;cases e.reverse<;>simp at h
 | cons a tl ih =>
  intro f;simp only[u4,any_append,af];have hnc:oQ (c6 d f) (d7 d a)=c6 d (a::f):=by rw[j2,f5,bn]
  rw[hnc,ih (a::f)];constructor
  . rintro (h1 | ⟨e,a',post1,hr,hh⟩)
    . exact ⟨[],a,tl,rfl,by simpa using h1⟩
    . exact ⟨e++[a],a',post1,by simpa[bf,be] using hr,by simpa[be] using hh⟩
  . rintro ⟨e,a',post1,hr,hh⟩;rcases B3 hr with ⟨rfl,h0⟩ | ⟨l3,rfl,c1⟩
    . simp only[cv] at h0;rcases h0 with ⟨rfl,rfl⟩;exact inl (by simpa using hh)
    . exact inr ⟨l3,a',post1,c1,by simpa[be] using hh⟩
lemma Tb (j n p l g m:ℕ) (s0:i3) :
  e7 j n p l g (succ (succ (succ m))) s0.ls s0.pz s0.ws=true ->
  (l7 n s0.ws||(s7 j l g (succ (succ m)) s0).any (fun q=>e7 j n p l g (succ (succ m)) q.ls q.pz q.ws))=true:=by
 rcases s0 with ⟨ls,pz,ws⟩;intro h;unfold e7 at h;dsimp only at h;rw[L4,C2] at h;rw[af]
 cases zf:l7 n ws;swap;left;exact rfl
 right;rw[zf] at h;dsimp only at h
 cases zr:ble ws.length (succ (succ (succ (succ m))));rw[zr] at h;cases h
 rw[zr] at h;dsimp only at h;have hle4:ws.length<=m+4:=ble_eq.mp zr
 set r4:=g2 j n p l g m
 have u:∀ (d:ac) (y v:q3),
   (∀ f a b i k e,ws=i.reverse++a::(k.reverse++b::e)->l8 ls a.tt b.tt (e5 g f a b).tt=true ->
    (if f then v else y) a b (oQ (b7 i) (b7 k)) (b7 e) (oQ (b6 i) (b6 k)) (b6 e) i k (Z e) (e5 g f a b).tt=true ->
    (q1 j l g d (succ (succ (succ m))) ws.length ls pz ws a b (d7 d a) (d7 d b) (oQ (c6 d i) (c6 d k)) (b8 i k e) e f).any (fun s=>e7 j n p l g (m+2) s.ls s.pz s.ws)=true) ->
   v6 ls y v (Z ws)=true ->
   (t6 j l g d (succ (succ (succ m))) ws.length ls pz ws ws [] 0).any (fun s=>e7 j n p l g (m+2) s.ls s.pz s.ws)=true:=fun d y v zm zy=>by
  obtain ⟨i,a,k,b,e,hs,qb⟩:=(B2 ..).1 zy;apply (J7 ..).mpr;simp only[AH];refine ⟨i,a,k,b,e,hs,?_⟩;rcases qb with ⟨o,hy⟩ | ⟨o,hv⟩;exact ⟨false,zm false a b i k e hs o hy⟩;exact ⟨true,zm true a b i k e hs o hv⟩
 unfold s7;dsimp only;rw[C2]
 cases h4:beq ws.length (succ (succ (succ (succ m))))
 . rw[h4] at h;simp only[ae,↓reduceIte,any_append,af];have hne4:ws.length≠m+4:=fun he=>by rw[beq_eq.mpr he] at h4;cases h4
   have ze:ws.length<=m+3:=by omega
   cases h3:beq ws.length (succ (succ (succ m)))
   . rw[h3] at h;have hne3:ws.length≠m+3:=fun he=>by rw[beq_eq.mpr he] at h3;cases h3
     cases h2:beq (succ ws.length) (succ (succ (succ m)))
     . rw[h2] at h;dsimp only[g2] at h;have hne2:succ ws.length≠m+3:=fun he=>by rw[beq_eq.mpr he] at h2;cases h2
       have zj:succ ws.length < m+3:=by omega
       have zs:M3 j l g (rQ g 5) (succ (succ (succ m))) ws.length ls pz r4.fD0 r4.fD1 r4.fD2 (Z ws)=true:=by
        change AA (M3 j l g (rQ g 5) (succ (succ (succ m))) ws.length ls pz r4.fD0 r4.fD1 r4.fD2 (Z ws)) true (AA false (P4 n (Z ws)) (beq ws.length 1))=true at h
        by_cases h1:ws.length=1;simp only[beq_eq.mpr h1,Be n h1,zf] at h;exact h;simp only[j3 h1] at h;exact h
       unfold M3 at zs;rw[h8,af] at zs;rcases zs with hb | hu
       . left;rw[r8] at hb;exact u true _ _ (fun f a b i k e hs o h1=>(Fx f zj).mp ⟨o,by cases f<;>exact (Bp _ rfl zj hs).symm.trans h1⟩) hb
       . right;unfold W3 at hu;obtain ⟨i,a,e,hs,hh⟩:=(Ge ..).mp hu;have zb:i.length+e.length+1=ws.length:=by have:=congrArg BQ hs;simp only[AL,AO,bh] at this;omega
         simp only[AH] at hh;rw[Gj (h:=hs)] at hh;apply (J8 _ _ _ true _ _ _ _ _ _ ws []).mpr;refine ⟨i,a,e,hs,?_⟩;simp only[AH];simp only[ah,af] at hh;obtain ⟨⟨⟨o,r⟩,zg⟩,z2⟩:=hh
         unfold z8;simp only[o,r,zg,ai,ae,↓reduceIte,any_append,U8,H9,
          ble_eq.mpr ze,ble_eq.mpr (by omega:succ ws.length<=succ (succ (succ m))),
          j3 (by omega:ws.length≠succ (succ (succ m))),j3 (by omega:succ ws.length≠succ (succ (succ m))),
          ak,aj,an,ao]
         simp only[af,ah,and_true];rcases z2 with ⟨zi,hd⟩ | ⟨x,hk⟩
         . left;refine ⟨zi,?_⟩
           by_cases zh:succ (succ ws.length)=m+3
           . rw[beq_eq.mpr zh] at hd;simp only[↓reduceIte] at hd;rw[H8 _ _ _ _ _ _ _ _ _ (by simp;omega)] at hd;exact hd
           . rw[j3 zh] at hd;simp only[ae,↓reduceIte] at hd;have zq:(⟨xor j a.tt,xor l a.lo,xor l a.hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩::(i.reverse++e)).length=ws.length:=by simp;omega
             rw[<- zq] at hd;rw[K8 _ _ _ _ _ _ _ _ _ (by simp;omega)] at hd;exact hd
         . right;refine ⟨x,?_⟩
           by_cases zh:succ (succ ws.length)=m+3
           . rw[beq_eq.mpr zh] at hk ⊢;simp only[↓reduceIte,ah] at hk ⊢;rw[D1 _ _ _ _ _ _ _ _ _ (by simp;omega)] at hk;exact hk
           . rw[j3 zh] at hk ⊢;simp only[ae,↓reduceIte] at hk ⊢
             by_cases qd:succ (succ (succ ws.length))=m+3
             . rw[beq_eq.mpr qd] at hk;simp only[↓reduceIte] at hk;rw[H8 _ _ _ _ _ _ _ _ _ (by simp;omega)] at hk;exact hk
             . rw[j3 qd] at hk;simp only[ae,↓reduceIte] at hk;have zp:(⟨xor j a.tt,xor l a.lo,xor l a.hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩::a::(i.reverse++e)).length=succ ws.length:=by simp;omega
               rw[<- zp] at hk;rw[K8 _ _ _ _ _ _ _ _ _ (by simp;omega)] at hk;exact hk
     . rw[h2] at h;have z0:ws.length=m+2:=by have:=beq_eq.mp h2;omega
       change W7 j l g (rQ g 5) (b6 ws) (c5 ws) ls pz r4.fTight r4.fD0 r4.fD1 (Z ws)=true at h
       have t:∀ (ws0f:ac),(ws0f=true->b6 ws=l)->∀ f a b i k e,ws=i.reverse++a::(k.reverse++b::e) ->
         l8 ls a.tt b.tt (e5 g f a b).tt=true->n4 j n p l g m pz ws0f f a b ws (b8 i k e)=true ->
         (q1 j l g true (succ (succ (succ m))) ws.length ls pz ws a b (d7 true a) (d7 true b) (oQ (c6 true i) (c6 true k)) (b8 i k e) e f).any (fun s=>e7 j n p l g (m+2) s.ls s.pz s.ws)=true:=fun ws0f zx f a b i k e hs o hP=>by
        rw[K1];dsimp only;simp only[n4,ah,af] at hP;obtain ⟨r,z2⟩:=hP
        simp only[W4 (by omega:ws.length<=succ (succ (succ m))),ble_eq.mpr (by omega:ws.length<=succ (succ (succ m))),ble_eq.mpr (by omega:succ ws.length<=succ (succ (succ m))),
         j3 (by omega:ws.length≠succ (succ (succ m))),beq_eq.mpr (by omega:succ ws.length=succ (succ (succ m))),
         d7,ae,↓reduceIte,ak,ai,aj,an,ao,true_and]
        rcases z2 with ((⟨⟨zv,hf⟩,he⟩ | ⟨⟨⟨⟨⟨zu,x⟩,zn⟩,z1⟩,hf⟩,he⟩) | ⟨⟨⟨⟨⟨zt,zd⟩,zn⟩,z1⟩,hf⟩,he⟩) | ⟨⟨⟨⟨qg,zo⟩,hncab⟩,hf⟩,he⟩
        . exact ⟨o,r,hf,inl ⟨zv,he⟩⟩
        . exact ⟨o,r,hf,inr (inl ⟨x,zu,zn,z1,he⟩)⟩
        . exact ⟨o,r,hf,inr (inr (inl ⟨zd,zt,zn,z1,he⟩))⟩
        . exact ⟨o,r,hf,inr (inr (inr ⟨zo,by rwa [Ao,<- hs,zx qg],he⟩))⟩
       unfold W7 at h;rw[h8,af] at h;rcases h with hb | hu
       . left;cases z:beq (b6 ws) l
         . rw[z] at hb;dsimp only[CI] at hb;rw[Im] at hb
           cases hf:ws.filter (fun w=>!j5 (xor l (c5 ws)) w) with
           | nil =>
            rw[hf] at hb;dsimp only at hb;rw[r8] at hb;exact u true _ _ (fun f a b i k e hs o h1=>t false (by simp) f a b i k e hs o (by cases f<;>exact (E8 false _ z0 hs (by simp)).symm.trans h1)) hb
           | cons u1 qf=>cases qf with
            | nil =>
             rw[hf] at hb;dsimp only at hb;rw[Hg,r8] at hb
             exact u true _ _ (fun f a b i k e hs o h1=>t false (by simp) f a b i k e hs o (by
              cases f<;>(have h1':=(Bg _ z0 hs).symm.trans h1;cases ha:beq a.tt u1.tt<;>cases hb':beq b.tt u1.tt<;>simp only[ha,hb'] at h1'<;>first | exact H5 h1' | exact h1'))) hb
            | cons u2 qe=>cases qe with
             | nil =>
              rw[hf] at hb;dsimp only at hb;rw[Hh,r8] at hb
              exact u true _ _ (fun f a b i k e hs o h1=>t false (by simp) f a b i k e hs o (by
               cases f<;>(have h1':=(Bh _ z0 hs).symm.trans h1;cases qk:beq a.tt u1.tt<;>cases qj:beq b.tt u2.tt<;>cases qi:beq a.tt u2.tt<;>cases qh:beq b.tt u1.tt<;>simp only[qk,qj,qi,qh] at h1'<;>first | exact H5 h1' | exact h1'))) hb
             | cons _ _ =>
              rw[hf] at hb;dsimp only at hb;rw[V6,r8] at hb;exact u true _ _ (fun f a b i k e hs o h1=>t false (by simp) f a b i k e hs o (H5 (by cases f<;>exact (O9 _ z0 hs).symm.trans h1))) hb
         . rw[z] at hb;rw[r8] at hb;exact u true _ _ (fun f a b i k e hs o h1=>t true (fun _=>beq_eq.mp z) f a b i k e hs o (by cases f<;>exact (E8 true _ z0 hs (fun _=>beq_eq.mp z)).symm.trans h1)) hb
       . right;unfold W2 at hu;obtain ⟨i,a,e,hs,hh⟩:=(Gd ..).mp hu;have zb:i.length+e.length+1=ws.length:=by have:=congrArg BQ hs;simp only[AL,AO,bh] at this;omega
         simp only[AH] at hh;rw[Gi (h:=hs)] at hh;apply (J8 _ _ _ true _ _ _ _ _ _ ws []).mpr;refine ⟨i,a,e,hs,?_⟩;simp only[AH];simp only[ah,af] at hh;obtain ⟨⟨⟨o,r⟩,zg⟩,z2⟩:=hh
         unfold z8;simp only[o,r,zg,ai,ae,↓reduceIte,any_append,U8,H9,
          ble_eq.mpr ze,ble_eq.mpr (by omega:succ ws.length<=succ (succ (succ m))),
          j3 (by omega:ws.length≠succ (succ (succ m))),beq_eq.mpr (by omega:succ ws.length=succ (succ (succ m))),
          ak,ai,ao]
         simp only[af,ah];rcases z2 with ⟨⟨⟨zi,zw⟩,z1⟩,hd⟩ | ⟨⟨qa,x⟩,hk⟩
         . left;rw[D1 _ _ _ _ _ _ _ _ _ (by simp;omega)] at hd;exact ⟨⟨zi,zw⟩,z1,hd⟩
         . right
           have za:c6 false (⟨xor j a.tt,xor l a.lo,xor l a.hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩::a::(i.reverse++e))=oQ (b6 ws) a.a0:=by
            rw[hs,j2,j2,m4,n3,j1,m4,n3,j2];simp only[d7,f5];ac_rfl
           have zz:b6 (⟨xor j a.tt,xor l a.lo,xor l a.hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩::a::(i.reverse++e))=l:=by
            rw[j1,za];exact beq_eq.mp qa
           have qc:=H6 j n p l g m (xor j a.tt) (sub (sub pz a.c) a.c)
            (⟨xor j a.tt,xor l a.lo,xor l a.hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩::a::(i.reverse++e)) (by simp;omega)
           rw[zz] at qc;rw[qc] at hk;exact ⟨x,by rw[za];exact qa,hk⟩
   . rw[h3] at h;have zl:=beq_eq.mp h3;change W6 j l g (rQ g 5) (b6 ws) ls pz r4.fTight r4.fD0 (Z ws)=true at h;unfold W6 at h;rw[h8,af] at h;rcases h with hb | hu
     . left
       have zc:∀ f a b i k e,ws=i.reverse++a::(k.reverse++b::e) ->
         l8 ls a.tt b.tt (e5 g f a b).tt=true->D3 j n p l g m pz f a b ws (b8 i k e)=true ->
         (q1 j l g true (succ (succ (succ m))) ws.length ls pz ws a b (d7 true a) (d7 true b) (oQ (c6 true i) (c6 true k)) (b8 i k e) e f).any (fun s=>e7 j n p l g (m+2) s.ls s.pz s.ws)=true:=fun f a b i k e _ o hP=>by
        rw[K1];dsimp only;simp only[D3,ah,af] at hP;obtain ⟨r,z2⟩:=hP
        simp only[W4 (by omega:ws.length<=succ (succ (succ m))),ble_eq.mpr (by omega:ws.length<=succ (succ (succ m))),
         beq_eq.mpr (by omega:ws.length=succ (succ (succ m))),j3 (by omega:succ ws.length≠succ (succ (succ m))),
         d7,ae,↓reduceIte,ak,ai,aj,an,ao,true_and]
        rcases z2 with (⟨⟨⟨⟨zi,zw⟩,z1⟩,hf⟩,he⟩ | ⟨⟨⟨zu,x⟩,hf⟩,he⟩) | ⟨⟨⟨zt,zd⟩,hf⟩,he⟩
        . exact ⟨o,r,hf,inl ⟨zi,(af ..).mpr zw,z1,he⟩⟩
        . exact ⟨o,r,hf,inr (inl ⟨x,by rw[K0,x8];exact zu,he⟩)⟩
        . exact ⟨o,r,hf,inr (inr (inl ⟨zd,by rw[K0,x8];exact zt,he⟩))⟩
       cases z:beq (b6 ws) l
       . rw[z] at hb;rw[V6,r8] at hb;exact u true _ _ (fun f a b i k e hs o h1=>zc f a b i k e hs o (Pn (by cases f<;>exact (Ay _ zl hs).symm.trans h1))) hb
       . rw[z] at hb;obtain ⟨i,a,k,b,e,hs,f,o,hP⟩:=(Fu zl).1 hb;apply (J7 ..).mpr;exact ⟨i,a,k,b,e,hs,f,by simpa using zc f a b i k e hs o hP⟩
     . right;unfold W1 at hu;obtain ⟨i,a,e,hs,_,hh⟩:=(Gc ..).mp hu;have zb:i.length+e.length+1=ws.length:=by have:=congrArg BQ hs;simp only[AL,AO,bh] at this;omega
       simp only[AH] at hh;rw[Gh (h:=hs)] at hh;apply (J8 _ _ _ true _ _ _ _ _ _ ws []).mpr;refine ⟨i,a,e,hs,?_⟩;simp only[AH];simp only[ah] at hh;obtain ⟨⟨⟨⟨zv,o⟩,r⟩,zg⟩,hd⟩:=hh
       unfold z8;simp only[o,r,zg,ai,ae,↓reduceIte,any_append,H9,any_nil,
        ble_eq.mpr ze,C0 (by omega:succ (succ (succ m)) < succ ws.length),
        beq_eq.mpr (by omega:ws.length=succ (succ (succ m))),j3 (by omega:succ ws.length≠succ (succ (succ m))),
        ak,al,aj,an,bs]
       simp only[ah]
       have za:c6 false (⟨xor j a.tt,xor l a.lo,xor l a.hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩::(i.reverse++e))=oQ (oQ (b6 i) (b6 e)) a.a0:=by
        rw[j2,m4,n3,j1,j1];simp only[d7,f5];ac_rfl
       rw[H6 _ _ _ _ _ _ _ _ _ (by simp;omega)] at hd;exact ⟨by rw[za];exact zv,hd⟩
 . rw[h4] at h;simp only[↓reduceIte];have zk:=beq_eq.mp h4;change AA false (T6 j l g (rQ g 5) ls pz r4.fTight (Z ws)) (beq (b6 ws) l)=true at h
   cases z:beq (b6 ws) l;rw[z] at h;cases h
   rw[z] at h;dsimp only at h;rw[Fq] at h;rw[<- j1,z];simp only[↓reduceIte];exact u false _ _ (fun f a b i k e hs o h1=>(Fm f zk).mp ⟨o,by cases f<;>exact (Bc _ zk hs).symm.trans h1⟩) h
lemma Bd (g d f i e k:ℕ) (L:W i3)
  (h1:L.all (fun s=>!l7 d s.ws)=true)
  (h2:(L.flatMap (s7 g i e (k+2))).all
   (fun s=>!e7 g d f i e (k+2) s.ls s.pz s.ws)=true) :
  L.all (fun s=>!e7 g d f i e (k+3) s.ls s.pz s.ws)=true:=by
 rw[bu] at h1 h2 ⊢;intro s hs;have hg:l7 d s.ws=false:=by simpa using h1 s hs
 rw[cm];cases h:e7 g d f i e (k+3) s.ls s.pz s.ws
 . rfl
 . exfalso;have j:=Tb g d f i e k s h;rw[hg,ao,ca] at j;obtain ⟨c,hc,l⟩:=j;have:=h2 c (List.mem_flatMap.mpr ⟨s,hs,hc⟩);simp[l] at this
def i8 (ws:W G):ℕ :=
 AN (motive:=fun _=>ℕ) 0 (fun x _ ih=>CI x.c ih) ws
def m8 (f d e k:ℕ) (l:W G):ac :=
 !l.isEmpty&&AP l.length (k+1) &&
 AE (AD (AJ e (i8 l)) d) d &&
 AE (c6 (!AE l.length (k+1)) l) f &&
 (if AE l.length k then i6 f l else true)
end FastEval
section Soundness
def Q8 (x L:ℕ) (P:ℕ->Prop):Prop :=
 x < 64^L/\∀ l < L,c4 x l <= 1/\(c4 x l=1->P l)
structure e8 (M:ℕ) (pairs:W (ℕ×ℕ)) (lanes:W (ℕ×ℕ)) (w:G):Prop where
 hsubw:w.tt&&&M=w.tt
 hlo:w.lo=u6 pairs w.tt
 hhi:w.hi=u5 pairs w.tt
 hs1:w.s1=w.lo^^^w.hi
 hs0:w.s0=w.lo&&&w.s1
 ha0:w.a0=w.s1^^^w.s0
 ha:Q8 w.a lanes.length (fun l=>w.tt&&&(lanes.getD l (0,0)).1=0)
 hb:Q8 w.b lanes.length (fun l=>w.tt&&&(lanes.getD l (0,0)).1=(lanes.getD l (0,0)).1)
 hc:w.c=w.a|||w.b
 hnc:w.nc=o6 lanes.length^^^w.c
lemma q9 {M:ℕ} {e:W (ℕ×ℕ)} {d:W (ℕ×ℕ)} {w:G}
  (hw:e8 M e d w) :
  Q8 w.c d.length (fun l=>g1 (d.getD l (0,0)).1 w.tt=true):=by
 refine ⟨hw.hc ▸ t1 hw.ha.1 hw.hb.1,fun l hl=>?_⟩;rw[hw.hc,r3];have ⟨i,h⟩:=hw.ha.2 l hl;have ⟨g,f⟩:=hw.hb.2 l hl;obtain ⟨h1,h2⟩:=Cf i g;refine ⟨h1,fun he=>(v0 _ _).mpr ?_⟩;rcases h2 he with ha | hb
 . exact inl (h ha)
 . exact inr (f hb)
lemma n2 {M:ℕ} {d:W (ℕ×ℕ)} {e:W (ℕ×ℕ)} {w:G}
  (hw:e8 M d e w) (r:ℕ) :
  w.s0.testBit r=if h:r < d.length then (w.tt.testBit d[r].1&&!w.tt.testBit d[r].2) else false:=by
 rw[hw.hs0,hw.hs1,hw.hlo,hw.hhi,ap,ay,s5,v3];split_ifs with hr
 . cases w.tt.testBit d[r].1<;>cases w.tt.testBit d[r].2<;>rfl
 . rfl
lemma m7 {M:ℕ} {d:W (ℕ×ℕ)} {e:W (ℕ×ℕ)} {w:G}
  (hw:e8 M d e w) (r:ℕ) :
  w.s1.testBit r=if h:r < d.length then (w.tt.testBit d[r].1 != w.tt.testBit d[r].2) else false:=by
 rw[hw.hs1,hw.hlo,hw.hhi,ay,s5,v3];split_ifs with hr
 . cases w.tt.testBit d[r].1<;>cases w.tt.testBit d[r].2<;>rfl
 . rfl
lemma x4 {M:ℕ} {d:W (ℕ×ℕ)} {e:W (ℕ×ℕ)} {w:G}
  (hw:e8 M d e w) (r:ℕ) :
  w.a0.testBit r=if h:r < d.length then (!w.tt.testBit d[r].1&&w.tt.testBit d[r].2) else false:=by
 rw[hw.ha0,hw.hs0,hw.hs1,hw.hlo,hw.hhi,ay,ap,ay,s5,v3];split_ifs with hr
 . cases w.tt.testBit d[r].1<;>cases w.tt.testBit d[r].2<;>rfl
 . rfl
lemma Qw {M:ℕ} {d:W (ℕ×ℕ)} {e:W (ℕ×ℕ)} {w:G}
  (hw:e8 M d e w):w.s0|||w.a0=w.s1:=by
 rw[hw.ha0,hw.hs0];apply aw;intro r;simp only[ar,ay,ap]
 cases w.lo.testBit r<;>cases w.s1.testBit r<;>rfl
lemma Tp {M:ℕ} {e:W (ℕ×ℕ)} {d:W (ℕ×ℕ)} {a b:G}
  (ha:e8 M e d a) (hb:e8 M e d b) :
  let tt:=a.tt&&&b.tt
  let lo:=a.lo&&&b.lo
  let hi:=a.hi&&&b.hi
  let s1:=lo^^^hi
  let s0:=lo&&&s1
  let a0:=s1^^^s0
  let xa:=a.a|||b.a
  let xb:=a.b&&&b.b
  let xc:=xa|||xb
  e8 M e d ⟨tt,lo,hi,s0,s1,a0,xa,xb,xc,o6 d.length^^^xc⟩:=by
 refine ⟨?_,?_,?_,rfl,rfl,rfl,?_,?_,rfl,rfl⟩
 . rw[s4,ha.hsubw,hb.hsubw]
 . rw[ha.hlo,hb.hlo,Tj]
 . rw[ha.hhi,hb.hhi,Th]
 . refine ⟨t1 ha.ha.1 hb.ha.1,fun l hl=>?_⟩;rw[r3];have ⟨u1,uP⟩:=ha.ha.2 l hl;have ⟨v1,vP⟩:=hb.ha.2 l hl;obtain ⟨h1,h2⟩:=Cf u1 v1;refine ⟨h1,fun he=>?_⟩;dsimp only;rw[s4];rcases h2 he with h | h
   . rw[uP h,Nat.zero_and]
   . rw[vP h,CA]
 . refine ⟨u7 ha.hb.1,fun l hl=>?_⟩;rw[x7];have ⟨u1,uP⟩:=ha.hb.2 l hl;have ⟨v1,vP⟩:=hb.hb.2 l hl;obtain ⟨h1,h2⟩:=V5 u1 v1;refine ⟨h1,fun he=>?_⟩;dsimp only;rw[s4,uP (h2 he).1,vP (h2 he).2,co]
lemma Um {M:ℕ} {e:W (ℕ×ℕ)} {d:W (ℕ×ℕ)} {a b:G}
  (ha:e8 M e d a) (hb:e8 M e d b) :
  let tt:=a.tt|||b.tt
  let lo:=a.lo|||b.lo
  let hi:=a.hi|||b.hi
  let s1:=lo^^^hi
  let s0:=lo&&&s1
  let a0:=s1^^^s0
  let xa:=a.a&&&b.a
  let xb:=a.b|||b.b
  let xc:=xa|||xb
  e8 M e d ⟨tt,lo,hi,s0,s1,a0,xa,xb,xc,o6 d.length^^^xc⟩:=by
 refine ⟨?_,?_,?_,rfl,rfl,rfl,?_,?_,rfl,rfl⟩
 . rw[t5,ha.hsubw,hb.hsubw]
 . rw[ha.hlo,hb.hlo,Tu]
 . rw[ha.hhi,hb.hhi,Ts]
 . refine ⟨u7 ha.ha.1,fun l hl=>?_⟩;rw[x7];have ⟨u1,uP⟩:=ha.ha.2 l hl;have ⟨v1,vP⟩:=hb.ha.2 l hl;obtain ⟨h1,h2⟩:=V5 u1 v1;refine ⟨h1,fun he=>?_⟩;dsimp only;rw[t5,uP (h2 he).1,vP (h2 he).2];rfl
 . refine ⟨t1 ha.hb.1 hb.hb.1,fun l hl=>?_⟩;rw[r3];have ⟨u1,uP⟩:=ha.hb.2 l hl;have ⟨v1,vP⟩:=hb.hb.2 l hl;obtain ⟨h1,h2⟩:=Cf u1 v1;refine ⟨h1,fun he=>?_⟩;dsimp only;rw[t5];rcases h2 he with h | h
   . rw[uP h,bn,F2 (by rw[bo,co])]
   . rw[vP h,F2 (by rw[bo,co])]
lemma Tq {M:ℕ} {d:W (ℕ×ℕ)} {e:W (ℕ×ℕ)} {a:G}
  (j:∀ pq ∈ d,M.testBit pq.1=true/\M.testBit pq.2=true)
  (f:∀ p ∈ e,p.1&&&M=p.1)
  (ha:e8 M d e a) :
  let k:=2^d.length - 1
  let lo:=k^^^a.lo
  let hi:=k^^^a.hi
  e8 M d e ⟨M^^^a.tt,lo,hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 . apply aw;intro r;have i:=congrArg (fun n=>n.testBit r) ha.hsubw;simp only[ap,ay] at i ⊢;revert i;cases M.testBit r<;>cases a.tt.testBit r<;>simp
 . rw[ha.hlo,Tk (fun pq h=>(j pq h).1)]
 . rw[ha.hhi,Ti (fun pq h=>(j pq h).2)]
 . rw[ha.hs1];apply aw;intro r;simp only[ay]
   cases (2^d.length - 1).testBit r<;>cases a.lo.testBit r<;>cases a.hi.testBit r<;>rfl
 . rw[ha.ha0,ha.hs0,ha.hs1,ha.hlo,ha.hhi];apply aw;intro r;simp only[ap,ay,ax,s5,v3]
   by_cases hr:r < d.length
   . simp only[hr,↓reduceDIte,decide_true]
     cases a.tt.testBit d[r].1<;>cases a.tt.testBit d[r].2<;>rfl
   . simp[hr]
 . rw[ha.ha0];apply aw;intro r;simp only[ay]
   cases a.s1.testBit r<;>cases a.s0.testBit r<;>rfl
 . refine ⟨ha.hb.1,fun l hl=>?_⟩;obtain ⟨h1,hP⟩:=ha.hb.2 l hl;refine ⟨h1,fun he=>?_⟩
   have g:e.getD l (0,0) ∈ e:=by
    rw[c2,da hl];exact cf hl
   dsimp only;rw[P0 (f _ g),hP he,CB]
 . refine ⟨ha.ha.1,fun l hl=>?_⟩;obtain ⟨h1,hP⟩:=ha.ha.2 l hl;refine ⟨h1,fun he=>?_⟩
   have g:e.getD l (0,0) ∈ e:=by
    rw[c2,da hl];exact cf hl
   dsimp only;rw[P0 (f _ g),hP he,Nat.xor_zero]
 . rw[ha.hc,bn]
 . exact ha.hnc
lemma Se {M:ℕ} {o:W (ℕ×ℕ)} {e:W (ℕ×ℕ)} {a b:G} {pz:ℕ}
  (z0:∀ p ∈ e,p.1≠0)
  (ha:e8 M o e a) (hb:e8 M o e b)
  (m:pz < 64^e.length)
  (g:∀ l < e.length,32 <= c4 pz l)
  (v:∀ l < e.length,c4 pz l <= 62)
  (r:ac) :
  (if r then AJ pz (AF (AD a.b b.nc) (AD b.b a.nc))
   else AJ pz (AF (AD a.a b.nc) (AD b.a a.nc))) =
  (pz+(a.c&&&b.c)) - ((if r then a.a&&&b.a else a.a|||b.a)|||(if r then a.b|||b.b else a.b&&&b.b)):=by
 have n:∀ (w:G),e8 M o e w->∀ l < e.length,¬(c4 w.a l=1/\c4 w.b l=1):=by
  intro w hw l hl ⟨h1,h2⟩
  have z1:e.getD l (0,0) ∈ e:=by
   rw[c2,da hl];exact cf hl
  have h0:=(hw.ha.2 l hl).2 h1;have hM:=(hw.hb.2 l hl).2 h2;exact z0 _ z1 (hM.symm.trans h0)
 have hnc_lt_a:a.nc < 64^e.length:=ha.hnc ▸ Gx (Gf _) (q9 ha).1;have hnc_lt_b:b.nc < 64^e.length:=hb.hnc ▸ Gx (Gf _) (q9 hb).1;have x:a.c < 64^e.length:=(q9 ha).1;have hbc_lt:b.c < 64^e.length:=(q9 hb).1
 have j:=An e.length pz (a.c&&&b.c) m (u7 x) (fun l hl=>by
  rw[x7];have:=v l hl;have:=((q9 ha).2 l hl).1;have:=((q9 hb).2 l hl).1;have:=(V5 (by omega:c4 a.c l <= 1) (by omega:c4 b.c l <= 1)).1;omega)
 cases r<;>simp only[↓reduceIte,ae,i7,f5]
 . set d:=(a.a&&&b.nc)|||(b.a&&&a.nc)
   set zc:=(a.a|||b.a)|||(a.b&&&b.b)
   have q:d < 64^e.length:=t1 (u7 ha.ha.1) (u7 hb.ha.1);have k:zc < 64^e.length:=t1 (t1 ha.ha.1 hb.ha.1) (u7 ha.hb.1)
   have f:∀ l < e.length,c4 d l <= 1/\c4 d l+c4 (a.c&&&b.c) l=c4 zc l:=by
    intro l hl;have h1:=(ha.ha.2 l hl).1;have h2:=(ha.hb.2 l hl).1;have h3:=(hb.ha.2 l hl).1;have h4:=(hb.hb.2 l hl).1;have h5:=n a ha l hl;have h6:=n b hb l hl;have u:=Qy h1 h2 h3 h4 h5 h6
    have t:c4 a.nc l=1^^^(c4 a.a l|||c4 a.b l):=by
     rw[ha.hnc,ha.hc,U9,T3 _ _ hl,r3]
    have s:c4 b.nc l=1^^^(c4 b.a l|||c4 b.b l):=by
     rw[hb.hnc,hb.hc,U9,T3 _ _ hl,r3]
    have z:c4 a.c l=c4 a.a l|||c4 a.b l:=by rw[ha.hc,r3]
    have y:c4 b.c l=c4 b.a l|||c4 b.b l:=by rw[hb.hc,r3]
    simpa[d,zc,r3,x7,t,s,z,y] using u
   have i:=o4 e.length pz d m q (fun l hl=>by
    have:=g l hl;have:=(f l hl).1;omega)
   have h:=o4 e.length (pz+(a.c&&&b.c)) zc j.1 k (fun l hl=>by
    rw[j.2 l hl];have:=g l hl;have:=(f l hl).1;have:=(f l hl).2;omega)
   exact Fw e.length _ _ i.1 h.1 (fun l hl=>by
    change c4 (pz - d) l=c4 (pz+(a.c&&&b.c) - zc) l;rw[i.2 l hl,h.2 l hl,j.2 l hl];have:=g l hl;have:=(f l hl).1;have:=(f l hl).2;omega)
 . set d:=(a.b&&&b.nc)|||(b.b&&&a.nc)
   set zc:=(a.a&&&b.a)|||(a.b|||b.b)
   have q:d < 64^e.length:=t1 (u7 ha.hb.1) (u7 hb.hb.1);have k:zc < 64^e.length:=t1 (u7 ha.ha.1) (t1 ha.hb.1 hb.hb.1)
   have f:∀ l < e.length,c4 d l <= 1/\c4 d l+c4 (a.c&&&b.c) l=c4 zc l:=by
    intro l hl;have h1:=(ha.ha.2 l hl).1;have h2:=(ha.hb.2 l hl).1;have h3:=(hb.ha.2 l hl).1;have h4:=(hb.hb.2 l hl).1;have h5:=n a ha l hl;have h6:=n b hb l hl;have u:=Sa h1 h2 h3 h4 h5 h6
    have t:c4 a.nc l=1^^^(c4 a.a l|||c4 a.b l):=by
     rw[ha.hnc,ha.hc,U9,T3 _ _ hl,r3]
    have s:c4 b.nc l=1^^^(c4 b.a l|||c4 b.b l):=by
     rw[hb.hnc,hb.hc,U9,T3 _ _ hl,r3]
    have z:c4 a.c l=c4 a.a l|||c4 a.b l:=by rw[ha.hc,r3]
    have y:c4 b.c l=c4 b.a l|||c4 b.b l:=by rw[hb.hc,r3]
    simpa[d,zc,r3,x7,t,s,z,y] using u
   have i:=o4 e.length pz d m q (fun l hl=>by
    have:=g l hl;have:=(f l hl).1;omega)
   have h:=o4 e.length (pz+(a.c&&&b.c)) zc j.1 k (fun l hl=>by
    rw[j.2 l hl];have:=g l hl;have:=(f l hl).1;have:=(f l hl).2;omega)
   exact Fw e.length _ _ i.1 h.1 (fun l hl=>by
    change c4 (pz - d) l=c4 (pz+(a.c&&&b.c) - zc) l;rw[i.2 l hl,h.2 l hl,j.2 l hl];have:=g l hl;have:=(f l hl).1;have:=(f l hl).2;omega)
lemma Oo {M:ℕ} {e:W (ℕ×ℕ)} {d:W (ℕ×ℕ)} {a b:G}
  (ha:e8 M e d a) (hb:e8 M e d b) (f:ac) :
  ∀ l < d.length,
   let za:=if f then a.a&&&b.a else a.a|||b.a
   let zb:=if f then a.b|||b.b else a.b&&&b.b
   let zc:=za|||zb
   c4 (a.c&&&b.c) l <= c4 zc l:=by
 intro l hl;have h1:=(ha.ha.2 l hl).1;have h2:=(ha.hb.2 l hl).1;have h3:=(hb.ha.2 l hl).1;have h4:=(hb.hb.2 l hl).1;rw[ha.hc,hb.hc]
 cases f<;>simp only[↓reduceIte,ae,x7,r3]
 . exact Pi h1 h2 h3 h4
 . exact Pv h1 h2 h3 h4
lemma Tf (M p q a b z:ℕ) (hz:z ∈ f1 M a b)
  (hd:z.testBit p≠z.testBit q) :
  a.testBit p≠a.testBit q\/b.testBit p≠b.testBit q:=by
 simp only[f1,bk,bj,bl] at hz
 rcases hz.1 with rfl | rfl<;>revert hd <;>
  simp only[ap,ar] <;>
  cases a.testBit p<;>cases a.testBit q<;>cases b.testBit p<;>cases b.testBit q<;>simp
lemma To (M p q:ℕ) (hp:M.testBit p=true) (hq:M.testBit q=true)
  (a z:ℕ) (hz:z ∈ g5 M a) (hd:z.testBit p≠z.testBit q) :
  a.testBit p≠a.testBit q:=by
 simp only[g5,bk,bl] at hz;rcases hz with ⟨rfl,_⟩;revert hd;simp only[ay,hp,hq]
 cases a.testBit p<;>cases a.testBit q<;>simp
lemma Q5 (M p q a b z:ℕ) (hz:z ∈ f1 M a b)
  (hd:z.testBit p=true/\z.testBit q=false) :
  (a.testBit p=true/\a.testBit q=false)\/(b.testBit p=true/\b.testBit q=false):=by
 simp only[f1,bk,bj,bl] at hz
 rcases hz.1 with rfl | rfl<;>revert hd <;>
  simp only[ap,ar] <;>
  cases a.testBit p<;>cases a.testBit q<;>cases b.testBit p<;>cases b.testBit q<;>simp
lemma Sx (M p q a b z:ℕ) (hz:z ∈ f1 M a b)
  (hd:z.testBit p=false/\z.testBit q=true) :
  (a.testBit p=false/\a.testBit q=true)\/(b.testBit p=false/\b.testBit q=true):=by
 simp only[f1,bk,bj,bl] at hz
 rcases hz.1 with rfl | rfl<;>revert hd <;>
  simp only[ap,ar] <;>
  cases a.testBit p<;>cases a.testBit q<;>cases b.testBit p<;>cases b.testBit q<;>simp
lemma H7 {M e:ℕ} {d:W (ℕ×ℕ)} {g:W (ℕ×ℕ)}
  (hp:∀ pq ∈ d,M.testBit pq.1=true/\e.testBit pq.1=true /\
            M.testBit pq.2=true/\e.testBit pq.2=false)
  {zs:W ℕ} {ws:W G} (j:∀ w ∈ ws,e8 M d g w)
  (h:j8 (f1 M) (g5 M) e zs (ws.map G.tt).toFinset) :
  c6 true ws=2^d.length - 1:=by
 apply aw;intro r;rw[o5,ax]
 by_cases hr:r < d.length
 . simp only[hr,decide_true,ca];have f:=hp _ (cf hr);have k:e.testBit d[r].1≠e.testBit d[r].2:=by simp[f.2.1,f.2.2.2]
   obtain ⟨t,ht,hd⟩:=Ol (fun w=>w.testBit d[r].1≠w.testBit d[r].2)
    k (Tf M d[r].1 d[r].2) (To M d[r].1 d[r].2 f.1 f.2.2.1) h
   obtain ⟨w,hw,rfl⟩:=az.mp (bc.mp ht);refine ⟨w,hw,?_⟩;change w.s1.testBit r=true;rw[m7 (j w hw)];simp[hr,hd]
 . simp only[hr,decide_false]
   cases h1:ws.any (fun w=>(d7 true w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,hw,i⟩:=ca.mp h1;change w.s1.testBit r=true at i;rw[m7 (j w hw)] at i;simp[hr] at i
lemma E9 {M e:ℕ} {d:W (ℕ×ℕ)} {g:W (ℕ×ℕ)}
  (hp:∀ pq ∈ d,M.testBit pq.1=true/\e.testBit pq.1=true /\
            M.testBit pq.2=true/\e.testBit pq.2=false)
  {k:ℕ} {zs:W ℕ} {ws:W G} (n:(ws.map G.tt).Nodup)
  (l:∀ w ∈ ws,e8 M d g w)
  (h:j8 (f1 M) (g5 M) e zs (ws.map G.tt).toFinset)
  (hle:zs.length <= k) (hc:ws.length=k+1) :
  c6 false ws=2^d.length - 1:=by
 have f:=x6 h;rw[cc n,ce,hc] at f;have j:zs.length=k:=by omega
 apply aw;intro r;rw[o5,ax]
 by_cases hr:r < d.length
 . simp only[hr,decide_true,ca];have m:=hp _ (cf hr);have o:e.testBit d[r].1=true/\e.testBit d[r].2=false:=⟨m.2.1,m.2.2.2⟩
   obtain ⟨t,ht,hd⟩:=Aw (fun w=>w.testBit d[r].1=true/\w.testBit d[r].2=false)
    o (Q5 M d[r].1 d[r].2) h (by rw[cc n,ce,hc,j])
   obtain ⟨w,hw,rfl⟩:=az.mp (bc.mp ht);refine ⟨w,hw,?_⟩;change w.s0.testBit r=true;rw[n2 (l w hw)];simp[hr,hd.1,hd.2]
 . simp only[hr,decide_false]
   cases h1:ws.any (fun w=>(d7 false w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,hw,i⟩:=ca.mp h1;change w.s0.testBit r=true at i;rw[n2 (l w hw)] at i;simp[hr] at i
lemma Ah {M j:ℕ} {d:W (ℕ×ℕ)}
  (hp:∀ pq ∈ d,M.testBit pq.1=true/\j.testBit pq.1=true /\
            M.testBit pq.2=true/\j.testBit pq.2=false) :
  ∀ (zs:W ℕ) (s:ad ℕ),j8 (f1 M) (g5 M) j zs s->s.card=zs.length ->
  ∃ R S:ad ℕ,R ⊆ s/\S ⊆ s/\Disjoint R S /\
   ∀ r (hr:r < d.length),
    (∃ w ∈ R,w.testBit d[r].1=true/\w.testBit d[r].2=false) \/
    (∃ w ∈ S,w.testBit d[r].1=false/\w.testBit d[r].2=true):=by
 intro zs;induction zs with
 | nil=>intro s h hc;change s={j} at h;simp[h] at hc
 | cons z zs ih =>
  intro s zj hc;rcases zj with ⟨s',⟨A,e,zl,zi,hs,rfl⟩,z0⟩;have t:z ∉ e:=fun hm=>zi (hs ▸ bx _ hm);have z1:=x6 z0;rw[bw t] at z1;rcases zl with ⟨a,b,zm,rfl,hz⟩ | ⟨a,rfl,hz⟩
  . have hs':s=insert a (insert b e):=by rw[hs];ext x;simp
    by_cases l:a ∈ e\/b ∈ e
    . have hrc:e.card >= zs.length:=by
       rw[hs'] at hc;simp only[bh] at hc;rcases l with ha' | hb'
       . rw[CE,AS ha'] at hc;have:=cy b e;omega
       . rw[AS hb'] at hc;have:=cy a e;omega
      have k:(insert z e).card=zs.length+1:=by
       rw[bw t];omega
      refine ⟨s,∅,dh _,BM _,AT _,fun r hr=>?_⟩;have n:=hp _ (cf hr)
      obtain ⟨w,hw,hd⟩:=Aw (fun w=>w.testBit d[r].1=true/\w.testBit d[r].2=false)
       ⟨n.2.1,n.2.2.2⟩ (Q5 M d[r].1 d[r].2) z0 k
      rcases bj.mp hw with rfl | hw'
      . rcases Q5 M d[r].1 d[r].2 a b w hz hd with h1 | h2
        . exact inl ⟨a,hs' ▸ by simp,h1⟩
        . exact inl ⟨b,hs' ▸ by simp,h2⟩
      . exact inl ⟨w,hs' ▸ by simp[hw'],hd⟩
    . push Not at l;obtain ⟨i,o⟩:=l
      have zk:s.card=e.card+2:=by
       rw[hs',bw (by simp[zm,i]),bw o]
      have k:(insert z e).card=zs.length:=by
       rw[bw t];simp only[bh] at hc;omega
      obtain ⟨R',S',hR',hS',m,q⟩:=ih (insert z e) z0 k
      have zg:R'.erase z ⊆ e:=fun u hu =>
       (bj.mp (hR' (cz.mp hu).2)).resolve_left (cz.mp hu).1
      have zf:S'.erase z ⊆ e:=fun u hu =>
       (bj.mp (hS' (cz.mp hu).2)).resolve_left (cz.mp hu).1
      by_cases za:z ∈ R'
      . have z2:z ∉ S':=dc.mp m za;have f:S' ⊆ e:=fun u hu=>(bj.mp (hS' hu)).resolve_left (fun he=>z2 (he ▸ hu))
        refine ⟨insert a (insert b (R'.erase z)),S',
         hs' ▸ ch a (ch b zg),
         f.trans (fun u hu=>hs' ▸ by simp[hu]),?_,fun r hr=>?_⟩
        . rw[dc];intro u hu zb;rcases bj.mp hu with rfl | ze
          . exact i (f zb)
          . rcases bj.mp ze with rfl | zd
            . exact o (f zb)
            . exact dc.mp m (cz.mp zd).2 zb
        . rcases q r hr with ⟨w,hw,y⟩ | ⟨w,hw,v⟩
          . by_cases p:w=z
            . subst p;rcases Q5 M d[r].1 d[r].2 a b w hz y with h1 | h2
              . exact inl ⟨a,by simp,h1⟩
              . exact inl ⟨b,by simp,h2⟩
            . exact inl ⟨w,by simp[p,hw],y⟩
          . exact inr ⟨w,hw,v⟩
      . by_cases z2:z ∈ S'
        . have g:R' ⊆ e:=fun u hu=>(bj.mp (hR' hu)).resolve_left (fun he=>za (he ▸ hu))
          refine ⟨R',insert a (insert b (S'.erase z)),
           g.trans (fun u hu=>hs' ▸ by simp[hu]),
           hs' ▸ ch a (ch b zf),?_,fun r hr=>?_⟩
          . rw[Finset.disjoint_right];intro u hu zc;rcases bj.mp hu with rfl | ze
            . exact i (g zc)
            . rcases bj.mp ze with rfl | zd
              . exact o (g zc)
              . exact Finset.disjoint_right.mp m (cz.mp zd).2 zc
          . rcases q r hr with ⟨w,hw,y⟩ | ⟨w,hw,v⟩
            . exact inl ⟨w,hw,y⟩
            . by_cases p:w=z
              . subst p;rcases Sx M d[r].1 d[r].2 a b w hz v with h1 | h2
                . exact inr ⟨a,by simp,h1⟩
                . exact inr ⟨b,by simp,h2⟩
              . exact inr ⟨w,by simp[p,hw],v⟩
        . have g:R' ⊆ e:=fun u hu=>(bj.mp (hR' hu)).resolve_left (fun he=>za (he ▸ hu));have f:S' ⊆ e:=fun u hu=>(bj.mp (hS' hu)).resolve_left (fun he=>z2 (he ▸ hu));exact ⟨R',S',g.trans (fun u hu=>hs' ▸ by simp[hu]),f.trans (fun u hu=>hs' ▸ by simp[hu]),m,q⟩
  . have hs':s=insert a e:=by rw[hs];ext x;simp
    have i:a ∉ e:=by
     intro hm;rw[hs',AS hm] at hc;simp only[bh] at hc;omega
    have zk:s.card=e.card+1:=by rw[hs',bw i]
    have k:(insert z e).card=zs.length+1:=by
     rw[bw t];simp only[bh] at hc;omega
    have zh:z=M^^^a:=bl.mp (bk.mp hz).1
    refine ⟨e,{a},fun u hu=>hs' ▸ by simp[hu],Finset.singleton_subset_iff.mpr (hs' ▸ by simp),
     Finset.disjoint_singleton_right.mpr i,fun r hr=>?_⟩
    have n:=hp _ (cf hr)
    obtain ⟨w,hw,hd⟩:=Aw (fun w=>w.testBit d[r].1=true/\w.testBit d[r].2=false)
     ⟨n.2.1,n.2.2.2⟩ (Q5 M d[r].1 d[r].2) z0 k
    rcases bj.mp hw with rfl | hw'
    . right;refine ⟨a,dg _,?_⟩;rw[zh,ay,ay,n.1,n.2.2.1] at hd
      cases ha1:a.testBit d[r].1<;>cases ha2:a.testBit d[r].2<;>simp_all
    . exact inl ⟨w,hw',hd⟩
lemma Fr {M:ℕ} {e:W (ℕ×ℕ)} {z1:W (ℕ×ℕ)}
  (ws:W G) (h:∀ w ∈ ws,e8 M e z1 w)
  (R S:ad ℕ)
  (hR:R ⊆ (ws.map G.tt).toFinset) (hS:S ⊆ (ws.map G.tt).toFinset) (q:Disjoint R S)
  (z:∀ r (hr:r < e.length),
   (∃ u ∈ R,u.testBit e[r].1=true/\u.testBit e[r].2=false) \/
   (∃ u ∈ S,u.testBit e[r].1=false/\u.testBit e[r].2=true)) :
  i6 (2^e.length - 1) ws=true:=by
 rw[L0,ah]
 set z0:=2^e.length - 1
 set d:=z0^^^c5 ws
 have y:∀ w ∈ ws,AD d w.s0≠0->w.tt ∈ R:=by
  intro w hw o
  have z2:∃ r,(d&&&w.s0).testBit r=true:=by
   by_contra v;push Not at v;apply o;apply aw;intro r;have h0:(d&&&w.s0).testBit r=false:=by cases hb:(d&&&w.s0).testBit r with | false=>rfl | true=>exact absurd hb (v r)
   rw[i7,cr,h0]
  obtain ⟨r,f⟩:=z2;rw[ap,ah] at f;have l:=f.2;rw[n2 (h w hw)] at l;split_ifs at l with hr;rw[ah,cm] at l;have j:w.s1.testBit r=true:=by rw[m7 (h w hw)];simp[hr,l.1,l.2]
  have k:(c5 ws).testBit r=false:=by
   have ho:=f.1;simp only[d,z0,ay,ax,hr,decide_true] at ho
   cases hd:(c5 ws).testBit r<;>simp[hd] at ho ⊢
  rcases z r hr with ⟨u,hu,g,i⟩ | ⟨u,hu,g,i⟩
  . obtain ⟨w',hw',rfl⟩:=az.mp (bc.mp (hR hu));have hw'_s1:w'.s1.testBit r=true:=by rw[m7 (h w' hw')];simp[hr,g,i]
    have p:=O6 ws r k w hw w' hw' j hw'_s1;exact p ▸ hu
  . exfalso;obtain ⟨w',hw',rfl⟩:=az.mp (bc.mp (hS hu));have hw'_s1:w'.s1.testBit r=true:=by rw[m7 (h w' hw')];simp[hr,g,i]
    have p:=O6 ws r k w hw w' hw' j hw'_s1;rw[<- p,l.1] at g;cases g
 have x:∀ w ∈ ws,AD d w.a0≠0->w.tt ∈ S:=by
  intro w hw o
  have z2:∃ r,(d&&&w.a0).testBit r=true:=by
   by_contra v;push Not at v;apply o;apply aw;intro r;have h0:(d&&&w.a0).testBit r=false:=by cases hb:(d&&&w.a0).testBit r with | false=>rfl | true=>exact absurd hb (v r)
   rw[i7,cr,h0]
  obtain ⟨r,f⟩:=z2;rw[ap,ah] at f;have m:=f.2;rw[x4 (h w hw)] at m;split_ifs at m with hr;rw[ah,cm] at m;have j:w.s1.testBit r=true:=by rw[m7 (h w hw)];simp[hr,m.1,m.2]
  have k:(c5 ws).testBit r=false:=by
   have ho:=f.1;simp only[d,z0,ay,ax,hr,decide_true] at ho
   cases hd:(c5 ws).testBit r<;>simp[hd] at ho ⊢
  rcases z r hr with ⟨u,hu,g,i⟩ | ⟨u,hu,g,i⟩
  . exfalso;obtain ⟨w',hw',rfl⟩:=az.mp (bc.mp (hR hu));have hw'_s1:w'.s1.testBit r=true:=by rw[m7 (h w' hw')];simp[hr,g,i]
    have p:=O6 ws r k w hw w' hw' j hw'_s1;rw[<- p,m.1] at g;cases g
  . obtain ⟨w',hw',rfl⟩:=az.mp (bc.mp (hS hu));have hw'_s1:w'.s1.testBit r=true:=by rw[m7 (h w' hw')];simp[hr,g,i]
    have p:=O6 ws r k w hw w' hw' j hw'_s1;exact p ▸ hu
 constructor
 . rw[bu];intro w hw;unfold j5;rw[af]
   by_cases h1:AD d w.s0=0
   . exact inl (beq_eq.mpr h1)
   . right;apply beq_eq.mpr;by_contra h2;exact dc.mp q (y w hw h1) (x w hw h2)
 . rw[beq_eq];apply aw;intro r;rw[Qc,ax]
   by_cases hr:r < e.length
   . simp only[hr,decide_true,ca];rcases z r hr with ⟨u,hu,g,i⟩ | ⟨u,hu,g,i⟩
     . obtain ⟨w,hw,rfl⟩:=az.mp (bc.mp (hR hu));refine ⟨w,hw,?_⟩
       have s:AE (AD d w.a0) 0=true:=beq_eq.mpr (by
        by_contra o;exact dc.mp q hu (x w hw o))
       unfold C1;simp only[s,↓reduceIte]
       by_cases t:AE (AD d w.s0) 0=true
       . simp only[t,↓reduceIte];rw[m7 (h w hw)];simp[hr,g,i]
       . simp only[t,ae,↓reduceIte];rw[n2 (h w hw)];simp[hr,g,i]
     . obtain ⟨w,hw,rfl⟩:=az.mp (bc.mp (hS hu));refine ⟨w,hw,?_⟩
       have t:AE (AD d w.s0) 0=true:=beq_eq.mpr (by
        by_contra o;exact Finset.disjoint_right.mp q hu (y w hw o))
       unfold C1;simp only[t,↓reduceIte]
       by_cases s:AE (AD d w.a0) 0=true
       . simp only[s,↓reduceIte];rw[m7 (h w hw)];simp[hr,g,i]
       . simp only[s,ae,↓reduceIte];rw[x4 (h w hw)];simp[hr,g,i]
   . simp only[hr,decide_false]
     cases ha:ws.any (fun w=>(C1 d w).testBit r)
     . rfl
     . exfalso;obtain ⟨w,hw,n⟩:=ca.mp ha;unfold C1 at n;split_ifs at n
       . rw[m7 (h w hw)] at n;simp[hr] at n
       . rw[x4 (h w hw)] at n;simp[hr] at n
       . rw[n2 (h w hw)] at n;simp[hr] at n
lemma As {M d:ℕ} {f:W (ℕ×ℕ)} {l:W (ℕ×ℕ)}
  (hp:∀ pq ∈ f,M.testBit pq.1=true/\d.testBit pq.1=true /\
            M.testBit pq.2=true/\d.testBit pq.2=false)
  {k:ℕ} {zs:W ℕ} {ws:W G} (m:(ws.map G.tt).Nodup)
  (j:∀ w ∈ ws,e8 M f l w)
  (h:j8 (f1 M) (g5 M) d zs (ws.map G.tt).toFinset)
  (hle:zs.length <= k) (hc:ws.length=k) :
  i6 (2^f.length - 1) ws=true:=by
 have g:=x6 h;rw[cc m,ce,hc] at g
 by_cases htight:zs.length+1=k
 . have o:=E9 hp m j h (Nat.le_refl _) (by omega);refine Fr ws j (ws.map G.tt).toFinset ∅ (dh _) (BM _) (AT _) (fun r hr=>?_);left;have i:=congrArg (fun x=>x.testBit r) o;rw[o5,ax] at i;simp only[hr,decide_true,ca] at i;obtain ⟨w,hw,e⟩:=i;change w.s0.testBit r=true at e;rw[n2 (j w hw)] at e;simp only[hr,↓reduceDIte,ah,cm] at e;exact ⟨w.tt,bc.mpr (az.mpr ⟨w,hw,rfl⟩),e.1,e.2⟩
 . have p:zs.length=k:=by omega
   obtain ⟨R,S,hR,hS,n,q⟩ :=
    Ah hp zs (ws.map G.tt).toFinset h (by rw[cc m,ce,hc,p])
   exact Fr ws j R S hR hS n q
lemma Gr {M j:ℕ} {d:W (ℕ×ℕ)} {p:W (ℕ×ℕ)}
  (hp:∀ pq ∈ d,M.testBit pq.1=true/\j.testBit pq.1=true /\
            M.testBit pq.2=true/\j.testBit pq.2=false)
  {k:ℕ} {zs:W ℕ} {nw:G} {r:W G} (z0:((nw::r).map G.tt).Nodup)
  (s:∀ w ∈ nw::r,e8 M d p w)
  (h:j8 (f1 M) (g5 M) j zs ((nw::r).map G.tt).toFinset)
  (hle:zs.length <= k) (hc:(nw::r).length=k) :
  (AE (AF (c6 true r) nw.s0) (2^d.length - 1) ||
   AE (AF (c6 true r) nw.a0) (2^d.length - 1))=true:=by
 have o:=x6 h;rw[cc z0,ce,hc] at o
 have t:∃ R S:ad ℕ,R ⊆ ((nw::r).map G.tt).toFinset/\S ⊆ ((nw::r).map G.tt).toFinset/\Disjoint R S /\
   ∀ i (hi:i < d.length),
    (∃ u ∈ R,u.testBit d[i].1=true/\u.testBit d[i].2=false) \/
    (∃ u ∈ S,u.testBit d[i].1=false/\u.testBit d[i].2=true):=by
  by_cases htight:zs.length+1=k
  . have z2:=E9 hp z0 s h (Nat.le_refl _) (by omega);refine ⟨((nw::r).map G.tt).toFinset,∅,dh _,BM _,AT _,fun i hi=>?_⟩;left;have q:=congrArg (fun x=>x.testBit i) z2;rw[o5,ax] at q;simp only[hi,decide_true,ca] at q;obtain ⟨w,hw,n⟩:=q;change w.s0.testBit i=true at n;rw[n2 (s w hw)] at n;simp only[hi,↓reduceDIte,ah,cm] at n;exact ⟨w.tt,bc.mpr (az.mpr ⟨w,hw,rfl⟩),n.1,n.2⟩
  . exact Ah hp zs _ h (by rw[cc z0,ce,hc];omega)
 obtain ⟨R,S,hR,hS,z1,z⟩:=t;have e:=s nw (by simp);have g:∀ w ∈ r,e8 M d p w:=fun w hw=>s w (by simp[hw])
 have y:∀ i,d.length <= i->(c6 true r).testBit i=false:=fun i hi=>by
  rw[o5];simp only[CJ];intro w hw;change ¬ w.s1.testBit i=true;rw[m7 (g w hw)];simp[show ¬ i < d.length by omega]
 rw[af,beq_eq,beq_eq]
 by_cases v:nw.tt ∈ R
 . left;apply aw;intro i;rw[f5,ar,ax]
   by_cases hi:i < d.length
   . simp only[hi,decide_true,af];rcases z i hi with ⟨u,hu,m,l⟩ | ⟨u,hu,m,l⟩
     . obtain ⟨w,hw,rfl⟩:=az.mp (bc.mp (hR hu));rcases bd.mp hw with rfl | f
       . right;rw[n2 e];simp[hi,m,l]
       . left;rw[o5,ca];refine ⟨w,f,?_⟩;change w.s1.testBit i=true;rw[m7 (g w f)];simp[hi,m,l]
     . obtain ⟨w,hw,rfl⟩:=az.mp (bc.mp (hS hu));rcases bd.mp hw with rfl | f
       . exact absurd hu (dc.mp z1 v)
       . left;rw[o5,ca];refine ⟨w,f,?_⟩;change w.s1.testBit i=true;rw[m7 (g w f)];simp[hi,m,l]
   . simp only[hi,decide_false,y i (db hi),ao];rw[n2 e];simp[hi]
 . right;apply aw;intro i;rw[f5,ar,ax]
   by_cases hi:i < d.length
   . simp only[hi,decide_true,af];rcases z i hi with ⟨u,hu,m,l⟩ | ⟨u,hu,m,l⟩
     . obtain ⟨w,hw,rfl⟩:=az.mp (bc.mp (hR hu));rcases bd.mp hw with rfl | f
       . exact absurd hu v
       . left;rw[o5,ca];refine ⟨w,f,?_⟩;change w.s1.testBit i=true;rw[m7 (g w f)];simp[hi,m,l]
     . obtain ⟨w,hw,rfl⟩:=az.mp (bc.mp (hS hu));rcases bd.mp hw with rfl | f
       . right;rw[x4 e];simp[hi,m,l]
       . left;rw[o5,ca];refine ⟨w,f,?_⟩;change w.s1.testBit i=true;rw[m7 (g w f)];simp[hi,m,l]
   . simp only[hi,decide_false,y i (db hi),ao];rw[x4 e];simp[hi]
lemma Gs {M j:ℕ} {d:W (ℕ×ℕ)} {s:W (ℕ×ℕ)}
  (hp:∀ pq ∈ d,M.testBit pq.1=true/\j.testBit pq.1=true /\
            M.testBit pq.2=true/\j.testBit pq.2=false)
  {k:ℕ} {zs:W ℕ} {nw kw:G} {r:W G} (z2:((nw::kw::r).map G.tt).Nodup)
  (v:∀ w ∈ nw::kw::r,e8 M d s w)
  (h:j8 (f1 M) (g5 M) j zs ((nw::kw::r).map G.tt).toFinset)
  (hle:zs.length <= k) (hc:(nw::kw::r).length=k) :
  w4 (2^d.length - 1) (c6 true r) nw.s0 nw.a0 kw.s0 kw.a0=true:=by
 have q:=x6 h;rw[cc z2,ce,hc] at q
 have z:∃ R S:ad ℕ,R ⊆ ((nw::kw::r).map G.tt).toFinset/\S ⊆ ((nw::kw::r).map G.tt).toFinset/\Disjoint R S /\
   ∀ i (hi:i < d.length),
    (∃ u ∈ R,u.testBit d[i].1=true/\u.testBit d[i].2=false) \/
    (∃ u ∈ S,u.testBit d[i].1=false/\u.testBit d[i].2=true):=by
  by_cases htight:zs.length+1=k
  . have za:=E9 hp z2 v h (Nat.le_refl _) (by omega);refine ⟨((nw::kw::r).map G.tt).toFinset,∅,dh _,BM _,AT _,fun i hi=>?_⟩;left;have y:=congrArg (fun x=>x.testBit i) za;rw[o5,ax] at y;simp only[hi,decide_true,ca] at y;obtain ⟨w,hw,m⟩:=y;change w.s0.testBit i=true at m;rw[n2 (v w hw)] at m;simp only[hi,↓reduceDIte,ah,cm] at m;exact ⟨w.tt,bc.mpr (az.mpr ⟨w,hw,rfl⟩),m.1,m.2⟩
  . exact Ah hp zs _ h (by rw[cc z2,ce,hc];omega)
 obtain ⟨R,S,hR,hS,l,zc⟩:=z;have e:=v nw (by simp);have f:=v kw (by simp);have n:∀ w ∈ r,e8 M d s w:=fun w hw=>v w (by simp[hw])
 have zb:∀ i,d.length <= i->(c6 true r).testBit i=false:=fun i hi=>by
  rw[o5];simp only[CJ];intro w hw;change ¬ w.s1.testBit i=true;rw[m7 (n w hw)];simp[show ¬ i < d.length by omega]
 have g:∀ (b1 b2:ac),
   (b1=true->nw.tt ∉ S)->(b1=false->nw.tt ∉ R) ->
   (b2=true->kw.tt ∉ S)->(b2=false->kw.tt ∉ R) ->
   AF (AF (c6 true r) (if b1 then nw.s0 else nw.a0)) (if b2 then kw.s0 else kw.a0)=2^d.length - 1:=by
  intro b1 b2 zd ze zf zg;apply aw;intro i;rw[f5,f5,ar,ar,ax]
  by_cases hi:i < d.length
  . simp only[hi,decide_true,af];rcases zc i hi with ⟨u,hu,p,o⟩ | ⟨u,hu,p,o⟩
    . obtain ⟨w,hw,rfl⟩:=az.mp (bc.mp (hR hu));rcases bd.mp hw with rfl | hw'
      . cases b1;· exact absurd hu (ze rfl)
        . left;right;simp only[↓reduceIte];rw[n2 e];simp[hi,p,o]
      . rcases bd.mp hw' with rfl | t
        . cases b2;· exact absurd hu (zg rfl)
          . right;simp only[↓reduceIte];rw[n2 f];simp[hi,p,o]
        . left;left;rw[o5,ca];refine ⟨w,t,?_⟩;change w.s1.testBit i=true;rw[m7 (n w t)];simp[hi,p,o]
    . obtain ⟨w,hw,rfl⟩:=az.mp (bc.mp (hS hu));rcases bd.mp hw with rfl | hw'
      . cases b1;· left;right;simp only[↓reduceIte,ae];rw[x4 e];simp[hi,p,o]
        . exact absurd hu (zd rfl)
      . rcases bd.mp hw' with rfl | t
        . cases b2;· right;simp only[↓reduceIte,ae];rw[x4 f];simp[hi,p,o]
          . exact absurd hu (zf rfl)
        . left;left;rw[o5,ca];refine ⟨w,t,?_⟩;change w.s1.testBit i=true;rw[m7 (n w t)];simp[hi,p,o]
  . simp only[hi,decide_false,zb i (db hi),ao]
    cases b1<;>cases b2<;>simp only[↓reduceIte,ae]
    . rw[x4 e,x4 f];simp[hi]
    . rw[x4 e,n2 f];simp[hi]
    . rw[n2 e,x4 f];simp[hi]
    . rw[n2 e,n2 f];simp[hi]
 unfold w4;simp only[h8,af,beq_eq]
 by_cases z0:nw.tt ∈ R<;>by_cases z1:kw.tt ∈ R
 . left;exact g true true (fun _=>dc.mp l z0) (by simp) (fun _=>dc.mp l z1) (by simp)
 . right;left;exact g true false (fun _=>dc.mp l z0) (by simp) (by simp) (fun _=>z1)
 . right;right;left;exact g false true (by simp) (fun _=>z0) (fun _=>dc.mp l z1) (by simp)
 . right;right;right;exact g false false (by simp) (fun _=>z0) (by simp) (fun _=>z1)
lemma Fz {M d:ℕ} {zs:W ℕ} {ws:W G}
  (g:(ws.map G.tt).Nodup)
  (h:j8 (f1 M) (g5 M) d zs (ws.map G.tt).toFinset) (s:zs.length <= 1) :
  A0 d (M^^^d) ws=true:=by
 cases zs with
 | nil =>
  obtain ⟨a,rfl,ha⟩:=T4 g h;simp[A0,C6,ha]
 | cons z zs =>
  have n:zs=[]:=AR (by simp only[bh] at s;omega);subst n;rcases h with ⟨s',⟨A,f,q,j,hs,rfl⟩,i⟩;change insert z f={d} at i;have l:z ∉ f:=fun hm=>j (hs ▸ bx _ hm)
  have p:f=∅:=by
   have hc:=congrArg Finset.card i;rw[bw l,cg] at hc;exact Finset.card_eq_zero.mp (by omega)
  subst p;have m:z=d:=Finset.singleton_injective (by simpa using i);subst m;rcases q with ⟨a,b,u,rfl,hz⟩ | ⟨a,rfl,hz⟩
  . have hs':(ws.map G.tt).toFinset={a,b}:=by simpa using hs
    have k:ws.length=2:=by
     rw[<- ce G.tt,<- cc g,hs',Finset.card_pair u]
    match ws,k,hs' with
    | [x,y],_,hs' =>
     have e:({x.tt,y.tt}:ad ℕ)={a,b}:=by simpa using hs'
     have o:(x.tt=a/\y.tt=b)\/(x.tt=b/\y.tt=a):=by
      have hx:x.tt ∈ ({a,b}:ad ℕ):=e ▸ by simp
      have hy:y.tt ∈ ({a,b}:ad ℕ):=e ▸ by simp
      simp only[bj,bl] at hx hy;have r:x.tt≠y.tt:=by simpa using (bg.mp g).1
      rcases hx with h1 | h1<;>rcases hy with h2 | h2 <;>
       first | exact absurd (h1.trans h2.symm) r | exact inl ⟨h1,h2⟩ | exact inr ⟨h1,h2⟩
     simp only[f1,bk,bj,bl] at hz;rcases o with ⟨h1,h2⟩ | ⟨h1,h2⟩
     . rcases hz.1 with he | he<;>simp[A0,C6,h1,h2,<- he]
     . rcases hz.1 with he | he
       . simp only[A0,C6,af,beq_eq,i7];left;rw[h1,h2,bp,<- he]
       . simp only[A0,C6,af,beq_eq,f5];right;rw[h1,h2,bn,<- he]
  . have hs':(ws.map G.tt).toFinset={a}:=by simpa using hs
    obtain ⟨x,rfl,hx⟩:=T4 g hs';simp only[g5,bk,bl] at hz
    have t:a=M^^^z:=by
     have:=congrArg (M^^^·) hz.1;simpa[<- BO] using this.symm
    simp[A0,C6,hx,t]
lemma Ps {M e:ℕ} {zs:W ℕ} {ws:W G}
  (qc:(ws.map G.tt).Nodup) (zp:∀ w ∈ ws,w.tt&&&M=w.tt) (qa:e≠0) (zz:e≠M)
  (h:j8 (f1 M) (g5 M) e zs (ws.map G.tt).toFinset) (hle:zs.length <= 2) :
  C3 M e (M^^^e) ws=true:=by
 have l:∀ a:ℕ,a&&&M=a->(M^^^a)&&&a=0/\(M^^^a)|||a=M:=by
  intro a ha;constructor
  . apply aw;intro r;have hr:=congrArg (fun n=>n.testBit r) ha;simp only[ap,ay,cr] at hr ⊢;revert hr;cases M.testBit r<;>cases a.testBit r<;>simp
  . apply aw;intro r;have hr:=congrArg (fun n=>n.testBit r) ha;simp only[ap,ar,ay] at hr ⊢;revert hr;cases M.testBit r<;>cases a.testBit r<;>simp
 by_cases h1:zs.length <= 1
 . have zr:=Fz qc h h1
   cases ws with
   | nil=>simp[A0] at zr
   | cons a t =>
    cases t with
    | nil=>simpa[C3,A0] using zr
    | cons b t2 =>
     cases t2 with
     | nil =>
      simp only[A0,C6,af,beq_eq] at zr;simp only[C3,Db,C6,af,beq_eq];rcases zr with h | h
      . right;right;left;exact h
      . right;right;right;left;exact h
     | cons _ _=>simp[A0] at zr
 . have zu:zs.length=2:=by omega
   have zb:=x6 h;rw[cc qc,ce,zu] at zb
   match zs,zu with
   | [z1,z2],_ =>
    rcases h with ⟨s1,⟨A1,d,zm,qk,hs0,rfl⟩,⟨s2,⟨A2,zg,zf,qj,hs1,rfl⟩,qi⟩⟩;change insert z2 zg={e} at qi;have qq:z2 ∉ zg:=fun hm=>qj (hs1 ▸ bx _ hm)
    have qr:zg=∅:=by
     have hc:=congrArg Finset.card qi;rw[bw qq,cg] at hc;exact Finset.card_eq_zero.mp (by omega)
    subst qr;have hz2g:z2=e:=Finset.singleton_injective (by simpa using qi);subst z2;have hs1':insert z1 d=A2:=by simpa using hs1
    have zi:z1 ∉ d:=fun hm=>qk (hs0 ▸ bx _ hm)
    have zy:ws≠[]:=by
     intro he;subst he;simp only[CC,List.toFinset_nil] at hs0
     rcases zm with ⟨a,_,_,rfl,_⟩ | ⟨a,rfl,_⟩ <;>
      exact absurd (hs0 ▸ bz _ (by simp):a ∈ (∅:ad ℕ)) (Finset.notMem_empty a)
    match ws,zb,zy with
    | [x],_,_ =>
     have zk:({x.tt}:ad ℕ)=A1 ∪ d:=by simpa using hs0
     rcases zm with ⟨a,b,zw,rfl,z⟩ | ⟨a,rfl,z⟩
     . exfalso;have ha:a ∈ ({x.tt}:ad ℕ):=zk ▸ bz _ (by simp);have hb:b ∈ ({x.tt}:ad ℕ):=zk ▸ bz _ (by simp);simp only[bl] at ha hb;exact zw (ha.trans hb.symm)
     . have qh:x.tt=a:=by
        have ha:a ∈ ({x.tt}:ad ℕ):=zk ▸ bz _ (by simp);exact (bl.mp ha).symm
       have f:z1=M^^^a:=bl.mp (bk.mp z).1
       have zq:d ⊆ {a}:=by
        intro u hu;have:u ∈ ({x.tt}:ad ℕ):=zk ▸ bx _ hu;simpa[qh] using this
       rcases zf with ⟨u,v,s,rfl,j⟩ | ⟨u,rfl,j⟩
       . exfalso;have zo:({u,v}:ad ℕ) ⊆ {z1,a}:=hs1' ▸ ch z1 zq;have hu:u=z1\/u=a:=by simpa using zo (by simp)
         have hv:v=z1\/v=a:=by simpa using zo (by simp)
         have o:(u=z1/\v=a)\/(u=a/\v=z1):=by
          rcases hu with rfl | rfl<;>rcases hv with rfl | rfl <;>
           first | exact absurd rfl s | exact inl ⟨rfl,rfl⟩ | exact inr ⟨rfl,rfl⟩
         have za:=l a (qh ▸ zp x (by simp));simp only[f1,bk,bj,bl] at j;rcases o with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
         . rcases j.1 with h | h
           . exact qa (h.trans (f ▸ za.1))
           . exact zz (h.trans (f ▸ za.2))
         . rcases j.1 with h | h
           . exact qa (h.trans (bp _ _ ▸ f ▸ za.1))
           . exact zz (h.trans (bn _ _ ▸ f ▸ za.2))
       . have z0:z1=u:=bl.mp (hs1' ▸ cj z1 d)
         have m:e=M^^^z1:=by
          have:=bl.mp (bk.mp j).1
          rwa [<- z0] at this
         have qt:x.tt=e:=by rw[m,f,<- BO,CB,Nat.zero_xor,qh]
         simp[C3,C6,qt]
    | [x,y],_,_ =>
     have hndxy:x.tt≠y.tt:=by simpa using (bg.mp qc).1
     have qg:({x.tt,y.tt}:ad ℕ)=A1 ∪ d:=by simpa using hs0
     simp only[C3,Db,C6,af,beq_eq,i7,f5,w5]
     have i:∀ u,u ∈ A1 ∪ d->u=x.tt\/u=y.tt:=fun u hu=>by
      rw[<- qg] at hu;simpa only[bj,bl] using hu
     rcases zm with ⟨a,b,zw,rfl,z⟩ | ⟨a,rfl,z⟩
     . have qe:(a=x.tt/\b=y.tt)\/(a=y.tt/\b=x.tt):=by
        have ha:=i a (bz _ (by simp));have hb:=i b (bz _ (by simp))
        rcases ha with rfl | rfl<;>rcases hb with rfl | rfl <;>
         first | exact absurd rfl zw | exact inl ⟨rfl,rfl⟩ | exact inr ⟨rfl,rfl⟩
       have zj:z1=x.tt&&&y.tt\/z1=x.tt|||y.tt:=by
        simp only[f1,bk,bj,bl] at z;rcases qe with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        . exact z.1
        . rcases z.1 with h | h
          . left;rw[h,bp]
          . right;rw[h,bn]
       rcases zf with ⟨u,v,s,rfl,j⟩ | ⟨u,rfl,j⟩
       . have zc:z1=u\/z1=v:=by
          have:z1 ∈ ({u,v}:ad ℕ):=hs1' ▸ cj _ _;simpa using this
         have zd:∃ w,(w=x.tt\/w=y.tt)/\((u=z1/\v=w)\/(u=w/\v=z1)):=by
          rcases zc with rfl | rfl
          . have hv:v ∈ d:=(bj.mp (hs1'.symm ▸ (by simp:v ∈ ({z1,v}:ad ℕ)))).resolve_left s.symm;exact ⟨v,i v (bx _ hv),inl ⟨rfl,rfl⟩⟩
          . have hu:u ∈ d:=(bj.mp (hs1'.symm ▸ (by simp:u ∈ ({u,z1}:ad ℕ)))).resolve_left s;exact ⟨u,i u (bx _ hu),inr ⟨rfl,rfl⟩⟩
         obtain ⟨w,hw,zh⟩:=zd;simp only[f1,bk,bj,bl] at j
         have ze:e=z1&&&w\/e=z1|||w:=by
          rcases zh with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
          . exact j.1
          . rcases j.1 with h | h
            . left;rw[h,bp]
            . right;rw[h,bn]
         have g:∀ p q:ℕ,(p&&&q)&&&p=p&&&q/\(p&&&q)|||p=p /\
           (p|||q)&&&p=p/\(p|||q)|||p=p|||q:=fun p q=>by
          refine ⟨?_,?_,?_,?_⟩<;>(apply aw;intro r;simp only[ap,ar];cases p.testBit r<;>cases q.testBit r<;>rfl)
         rcases zj with rfl | rfl<;>rcases hw with rfl | rfl<;>rcases ze with h | h
         . right;right;left;rw[h,(g x.tt y.tt).1]
         . left;rw[h,(g x.tt y.tt).2.1]
         . right;right;left;rw[h,bp x.tt y.tt,(g y.tt x.tt).1,bp]
         . right;left;rw[h,bp x.tt y.tt,(g y.tt x.tt).2.1]
         . left;rw[h,(g x.tt y.tt).2.2.1]
         . right;right;right;left;rw[h,(g x.tt y.tt).2.2.2]
         . right;left;rw[h,bn x.tt y.tt,(g y.tt x.tt).2.2.1]
         . right;right;right;left;rw[h,bn x.tt y.tt,(g y.tt x.tt).2.2.2,bn]
       . have z0:z1=u:=bl.mp (hs1' ▸ cj z1 d)
         have m:z1=M^^^e:=by
          have h1:=bl.mp (bk.mp j).1;rw[<- z0] at h1;have:=congrArg (M^^^·) h1;simpa[<- BO] using this.symm
         rcases zj with he | he
         . right;right;right;right;left;exact he.symm.trans m
         . right;right;right;right;right;left;exact he.symm.trans m
     . have zx:a=x.tt\/a=y.tt:=i a (bz _ (by simp));have f:z1=M^^^a:=bl.mp (bk.mp z).1;rcases zf with ⟨u,v,s,rfl,j⟩ | ⟨u,rfl,j⟩
       . have zc:z1=u\/z1=v:=by
          have:z1 ∈ ({u,v}:ad ℕ):=hs1' ▸ cj _ _;simpa using this
         have zd:∃ w,(w=x.tt\/w=y.tt)/\((u=z1/\v=w)\/(u=w/\v=z1)):=by
          rcases zc with rfl | rfl
          . have hv:v ∈ d:=(bj.mp (hs1'.symm ▸ (by simp:v ∈ ({z1,v}:ad ℕ)))).resolve_left s.symm;exact ⟨v,i v (bx _ hv),inl ⟨rfl,rfl⟩⟩
          . have hu:u ∈ d:=(bj.mp (hs1'.symm ▸ (by simp:u ∈ ({u,z1}:ad ℕ)))).resolve_left s;exact ⟨u,i u (bx _ hu),inr ⟨rfl,rfl⟩⟩
         obtain ⟨w,hw,zh⟩:=zd;simp only[f1,bk,bj,bl] at j
         have ze:e=z1&&&w\/e=z1|||w:=by
          rcases zh with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
          . exact j.1
          . rcases j.1 with h | h
            . left;rw[h,bp]
            . right;rw[h,bn]
         rcases zx with rfl | rfl<;>rcases hw with rfl | rfl
         . exfalso;have za:=l x.tt (zp x (by simp));rcases ze with h | h
           . exact qa (h.trans (f ▸ za.1))
           . exact zz (h.trans (f ▸ za.2))
         . rcases ze with h | h
           . right;right;right;right;right;right;left;exact (f ▸ h).symm
           . right;right;right;right;right;right;right;left;exact (f ▸ h).symm
         . rcases ze with h | h
           . right;right;right;right;right;right;right;right;left;rw[bp];exact (f ▸ h).symm
           . right;right;right;right;right;right;right;right;right;rw[bn];exact (f ▸ h).symm
         . exfalso;have za:=l y.tt (zp y (by simp));rcases ze with h | h
           . exact qa (h.trans (f ▸ za.1))
           . exact zz (h.trans (f ▸ za.2))
       . have z0:z1=u:=bl.mp (hs1' ▸ cj z1 d)
         have m:e=M^^^z1:=by
          have h1:=bl.mp (bk.mp j).1
          rwa [<- z0] at h1
         have qs:a=e:=by rw[m,f,<- BO,CB,Nat.zero_xor]
         rcases zx with rfl | rfl
         . left;exact qs
         . right;left;exact qs
    | [x,y,w],_,_ =>
     have zt:x.tt≠y.tt/\x.tt≠w.tt/\y.tt≠w.tt:=by
      have h1:=bg.mp qc;have h2:=bg.mp h1.2;exact ⟨fun he=>h1.1 (by simp[he]),fun he=>h1.1 (by simp[he]),fun he=>h2.1 (by simp[he])⟩
     have qf:({x.tt,y.tt,w.tt}:ad ℕ)=A1 ∪ d:=by simpa using hs0
     have zn:(A1 ∪ d).card=3:=by
      rw[<- qf,bw (by simp[zt.1,zt.2.1]),
        bw (by simp[zt.2.2]),cg]
     rcases zm with ⟨a,b,zw,rfl,z⟩ | ⟨a,rfl,_⟩
     . rcases zf with ⟨u,v,s,rfl,j⟩ | ⟨u,rfl,_⟩
       . have zl:d.card=1:=by
          have qm:(insert z1 d).card=2:=by rw[hs1',Finset.card_pair s]
          rw[bw zi] at qm;omega
         obtain ⟨c,ql⟩:=Finset.card_eq_one.mp zl;subst ql
         have o:(u=z1/\v=c)\/(u=c/\v=z1):=by
          have h1:u ∈ ({z1,c}:ad ℕ):=hs1' ▸ by simp
          have h2:v ∈ ({z1,c}:ad ℕ):=hs1' ▸ by simp
          simp only[bj,bl] at h1 h2
          rcases h1 with rfl | rfl<;>rcases h2 with rfl | rfl <;>
           first | exact absurd rfl s | exact inl ⟨rfl,rfl⟩ | exact inr ⟨rfl,rfl⟩
         have zv:({a,b,c}:ad ℕ)={x.tt,y.tt,w.tt}:=by
          rw[qf];ext q;simp only[BF,bj,bl];tauto
         have qp:a≠c:=by
          intro he;subst he;have:({a,b}:ad ℕ) ∪ {a}={a,b}:=by ext q;simp
          rw[this] at zn;have:=cy a {b};simp at this;omega
         have qo:b≠c:=by
          intro he;subst he;have:({a,b}:ad ℕ) ∪ {b}={a,b}:=by ext q;simp
          rw[this] at zn;have:=cy a {b};simp at this;omega
         have qb:(c=w.tt/\((a=x.tt/\b=y.tt)\/(a=y.tt/\b=x.tt))) \/
                (c=y.tt/\((a=x.tt/\b=w.tt)\/(a=w.tt/\b=x.tt))) \/
                (c=x.tt/\((a=y.tt/\b=w.tt)\/(a=w.tt/\b=y.tt))):=by
          have ha:a ∈ ({x.tt,y.tt,w.tt}:ad ℕ):=zv ▸ by simp
          have hb:b ∈ ({x.tt,y.tt,w.tt}:ad ℕ):=zv ▸ by simp
          have hc':c ∈ ({x.tt,y.tt,w.tt}:ad ℕ):=zv ▸ by simp
          simp only[bj,bl] at ha hb hc'
          rcases hc' with rfl | rfl | rfl<;>rcases ha with rfl | rfl | rfl<;>rcases hb with rfl | rfl | rfl <;>
           first
           | exact absurd rfl zw
           | exact absurd rfl qp
           | exact absurd rfl qo
           | exact inl ⟨rfl,inl ⟨rfl,rfl⟩⟩
           | exact inl ⟨rfl,inr ⟨rfl,rfl⟩⟩
           | exact inr (inl ⟨rfl,inl ⟨rfl,rfl⟩⟩)
           | exact inr (inl ⟨rfl,inr ⟨rfl,rfl⟩⟩)
           | exact inr (inr ⟨rfl,inl ⟨rfl,rfl⟩⟩)
           | exact inr (inr ⟨rfl,inr ⟨rfl,rfl⟩⟩)
         simp only[f1,bk,bj,bl] at z j
         have ze:e=z1&&&c\/e=z1|||c:=by
          rcases o with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
          . exact j.1
          . rcases j.1 with h | h
            . left;rw[h,bp]
            . right;rw[h,bn]
         simp only[C3,Db,C6,af,beq_eq,i7,f5]
         have qd:∀ p q r:ℕ,(p&&&q)&&&r=(q&&&p)&&&r/\(p|||q)|||r=(q|||p)|||r /\
           (p&&&r)&&&q=(p&&&q)&&&r/\(q&&&r)&&&p=(p&&&q)&&&r /\
           (p|||r)|||q=(p|||q)|||r/\(q|||r)|||p=(p|||q)|||r:=fun p q r=>by
          refine ⟨?_,?_,?_,?_,?_,?_⟩ <;>
           (apply aw;intro k;simp only[ap,ar];
            cases p.testBit k<;>cases q.testBit k<;>cases r.testBit k<;>rfl)
         rcases qb with ⟨rfl,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ | ⟨rfl,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ | ⟨rfl,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ <;>
          rcases z.1 with rfl | rfl<;>rcases ze with h | h
         all_goals
          try (rw[bp y.tt x.tt] at h)
          try (rw[bn y.tt x.tt] at h)
          try (rw[bp w.tt x.tt] at h)
          try (rw[bn w.tt x.tt] at h)
          try (rw[bp w.tt y.tt] at h)
          try (rw[bn w.tt y.tt] at h)
          try (rw[(qd x.tt y.tt w.tt).2.2.1] at h)
          try (rw[(qd x.tt y.tt w.tt).2.2.2.1] at h)
          try (rw[(qd x.tt y.tt w.tt).2.2.2.2.1] at h)
          try (rw[(qd x.tt y.tt w.tt).2.2.2.2.2] at h)
          simp[<- h]
       . exfalso;have qn:(insert z1 d).card=1:=by rw[hs1',cg]
         rw[bw zi] at qn;have hr0:d.card=0:=by omega
         have hu:=ci ({a,b}:ad ℕ) d;have h2:=cy a {b};simp at h2;omega
     . exfalso
       have zl:d.card <= 1:=by
        rcases zf with ⟨u,v,s,rfl,_⟩ | ⟨u,rfl,_⟩
        . have qm:(insert z1 d).card=2:=by rw[hs1',Finset.card_pair s]
          rw[bw zi] at qm;omega
        . have qn:(insert z1 d).card=1:=by rw[hs1',cg]
          rw[bw zi] at qn;omega
       have hu:=ci ({a}:ad ℕ) d;rw[cg] at hu;omega
    | _::_::_::_::_,hc,_=>simp only[bh] at hc;omega
def h9 (ws:W G) (l:ℕ):ℕ:=(ws.map fun w=>c4 w.c l).sum
lemma Oy {M:ℕ} {e:W (ℕ×ℕ)} {d:W (ℕ×ℕ)}
  {ws:W G} (k:(ws.map G.tt).Nodup) (i:∀ w ∈ ws,e8 M e d w)
  {l:ℕ} (hl:l < d.length) :
  h9 ws l <= ((ws.map G.tt).toFinset.filter (fun t=>g1 (d.getD l (0,0)).1 t=true)).card:=by
 induction ws with
 | nil=>simp[h9]
 | cons w f ih =>
  have hnd':=bg.mp k;have g:=i w (by simp);have h:∀ x ∈ f,e8 M e d x:=fun x hx=>i x (ck _ hx);have iht:=ih hnd'.2 h;have ⟨hc1,m⟩:=(q9 g).2 l hl;simp only[h9,cb,dd,AQ,BD]
  have j:w.tt ∉ (f.map G.tt).toFinset.filter (fun t=>g1 (d.getD l (0,0)).1 t=true) :=
   fun hm=>hnd'.1 (bc.mp (bk.mp hm).1)
  by_cases hf:g1 (d.getD l (0,0)).1 w.tt=true
  . simp only[hf,↓reduceIte,bw j];unfold h9 at iht;omega
  . have n:c4 w.c l=0:=by
     by_contra hne;exact hf (m (by omega))
    simp only[hf,n,Nat.zero_add];exact iht
def v9 (f:ℕ->ad ℕ) (d:W (ℕ×ℕ)) (k pz:ℕ) (ws:W G):Prop :=
 pz < 64^d.length /\
 ∀ l < d.length,
  let e:=(d.getD l (0,0)).1
  let lb_l:=(d.getD l (0,0)).2
  c4 pz l <= 62 /\
  ∃ u:ℕ,∃ av:ad ℕ,
   m5 (f1 e) (g5 e) u (f e) av /\
   (∀ w ∈ ws,j0 e av (w.tt&&&e)) /\
   c4 pz l+lb_l+h9 ws l=32+u+k
lemma K6 {M e:ℕ} {avM_fn:ℕ->ad ℕ} {n:W (ℕ×ℕ)} {d:W (ℕ×ℕ)}
  (s:∀ p ∈ d,p.1&&&M=p.1/\e&&&p.1≠0/\e&&&p.1≠p.1 /\
   1 <= p.2/\¬ k9 (f1 p.1) (g5 p.1) (e&&&p.1) (p.2 - 1) (avM_fn p.1))
  {k pz:ℕ} {zs:W ℕ} {ws:W G}
  (z1:(ws.map G.tt).Nodup) (y:∀ w ∈ ws,e8 M n d w)
  (j:v9 avM_fn d k pz ws)
  (z:j8 (f1 M) (g5 M) e zs (ws.map G.tt).toFinset) (hle:zs.length <= k) :
  pz&&&i0 d.length=i0 d.length:=by
 rw[H3 d.length pz j.1];intro l hl
 have v:d.getD l (0,0) ∈ d:=by
  rw[c2,da hl];exact cf hl
 obtain ⟨f,q,o,hlb1,z0⟩:=s _ v;obtain ⟨_,u,av,r,h,heq⟩:=j.2 l hl
 have i:∀ t ∈ (ws.map G.tt).toFinset,j0 (d.getD l (0,0)).1 av (t&&&(d.getD l (0,0)).1):=by
  intro t ht;obtain ⟨w,hw,rfl⟩:=az.mp (bc.mp ht);exact h w hw
 obtain ⟨m,hm_le,x⟩:=Oe f q o zs (ws.map G.tt).toFinset av z i;have g:=Gy r x
 have hge_lb:(d.getD l (0,0)).2 <= u+m:=by
  by_contra hlt;exact z0 (V0 g (by omega))
 have hfc:=Oy z1 y hl;omega
lemma Ot {j l g:ℕ} {d:ac} {kT sz ls pz:ℕ} {ws k:W G} {a b:G} :
  ∀ (l1 i:W G) (e:ℕ) (f:W G) (c:i3),
   (c ∈ q1 j l g d kT sz ls pz ws a b (d7 d a) (d7 d b)
      (AF e (c6 d l1)) (b8 k (l1.reverse++i) f) f false \/
    c ∈ q1 j l g d kT sz ls pz ws a b (d7 d a) (d7 d b)
      (AF e (c6 d l1)) (b8 k (l1.reverse++i) f) f true) ->
   c ∈ F5 j l g d kT sz ls pz ws a (d7 d a) k (l1++(b::f)) i e:=by
 intro l1;induction l1 with
 | nil =>
  intro i e f c hc;simp only[ct,F5,br,BA,F7,f5,cw] at hc ⊢;rcases hc with h | h
  . exact inl (inl h)
  . exact inl (inr h)
 | cons y ys ih =>
  intro i e f c hc;simp only[cl,F5,br];right;apply ih (y::i) (AF e (d7 d y)) f c;simpa[bf,be,j2,f5,bm] using hc
lemma Ou {i j g:ℕ} {d:ac} {kT sz ls pz:ℕ} {ws:W G} {a b:G} :
  ∀ (l0 h:W G) (e:ℕ) (l1 f:W G) (c:i3),
   (c ∈ q1 i j g d kT sz ls pz ws a b (d7 d a) (d7 d b)
      (AF (AF e (c6 d l0)) (c6 d l1)) (b8 (l0.reverse++h) l1.reverse f) f false \/
    c ∈ q1 i j g d kT sz ls pz ws a b (d7 d a) (d7 d b)
      (AF (AF e (c6 d l0)) (c6 d l1)) (b8 (l0.reverse++h) l1.reverse f) f true) ->
   c ∈ t6 i j g d kT sz ls pz ws (l0++(a::(l1++(b::f)))) h e:=by
 intro l0;induction l0 with
 | nil =>
  intro h e l1 f c hc;simp only[ct,t6,br,BA,F7,f5,cw] at hc ⊢;left;exact Ot l1 [] e f c (by simpa using hc)
 | cons y ys ih =>
  intro h e l1 f c hc;simp only[cl,t6,br];right;apply ih (y::h) (AF e (d7 d y)) l1 f c;simpa[bf,be,j2,f5,bm] using hc
lemma Qt {i j g:ℕ} {d:ac} {kT sz ls pz:ℕ} {ws:W G} {a:G} :
  ∀ (l0 h:W G) (e:ℕ) (f:W G) (c:i3),
   c ∈ z8 i j g d kT sz ls pz ws a (AF e (c6 d l0)) ((l0.reverse++h).reverse++f) f ->
   c ∈ u4 i j g d kT sz ls pz ws (l0++(a::f)) h e:=by
 intro l0;induction l0 with
 | nil =>
  intro h e f c hc;simp only[ct,u4,br,BA,F7,f5,cw] at hc ⊢;left;exact hc
 | cons y ys ih =>
  intro h e f c hc;simp only[cl,u4,br];right;apply ih (y::h) (AF e (d7 d y)) f c;simpa[bf,be,j2,f5,bm] using hc
lemma Gz {l1 l2:W G} (hp:l1.Perm l2) (l:ℕ):h9 l1 l=h9 l2 l :=
 (hp.map _).sum_eq
lemma Oj {M:ℕ} {y:ℕ->ad ℕ} {zh:W (ℕ×ℕ)} {e:W (ℕ×ℕ)}
  {k pz:ℕ} {ws r:W G} {a b nw:G} (m:ac)
  (j:e8 M zh e a) (n:e8 M zh e b)
  (s:nw.tt=if m then a.tt|||b.tt else a.tt&&&b.tt)
  (zd:nw.c=(if m then a.a&&&b.a else a.a|||b.a)|||(if m then a.b|||b.b else a.b&&&b.b))
  (zq:nw.tt ∈ f1 M a.tt b.tt)
  (v:ws.Perm (a::b::r))
  (ze:v9 y e (k+1) pz ws)
  (zl:∀ l < e.length,32 <= c4 pz l)
  (z2 z1:ac) :
  let z0:=(pz+(a.c&&&b.c)) - nw.c
  let pz':=match z2,z1 with
   | false,false=>z0
   | true,false=>z0 - a.c
   | false,true=>z0 - b.c
   | true,true=>(z0 - a.c) - b.c
  let qc:=match z2,z1 with
   | false,false=>nw::r
   | true,false=>nw::a::r
   | false,true=>nw::b::r
   | true,true=>nw::a::b::r
  v9 y e k pz' qc /\
  (z0 < 64^e.length/\∀ l < e.length,c4 z0 l <= 62 /\
   c4 z0 l+c4 nw.c l=c4 pz l+c4 (a.c&&&b.c) l):=by
 have g:=q9 j;have h:=q9 n;have zn:a.c&&&b.c < 64^e.length:=u7 g.1
 have zp:nw.c < 64^e.length:=by
  rw[zd];cases m<;>simp only[↓reduceIte,ae]
  . exact t1 (t1 j.ha.1 n.ha.1) (u7 j.hb.1)
  . exact t1 (u7 j.ha.1) (t1 j.hb.1 n.hb.1)
 have z:∀ l < e.length,c4 nw.c l <= 1:=by
  intro l hl;rw[zd];have h1:=(j.ha.2 l hl).1;have h2:=(j.hb.2 l hl).1;have h3:=(n.ha.2 l hl).1;have h4:=(n.hb.2 l hl).1
  cases m<;>simp only[↓reduceIte,ae,x7,r3]
  . exact Qp h1 h2 h3 h4
  . exact Qx h1 h2 h3 h4
 have zg:∀ l < e.length,c4 (a.c&&&b.c) l <= 1:=by
  intro l hl;rw[x7];have h1:=(g.2 l hl).1;have h2:=(h.2 l hl).1;exact (V5 h1 h2).1
 have zm:=An e.length pz (a.c&&&b.c) ze.1 zn (fun l hl=>by
  have:=(ze.2 l hl).1;have:=zg l hl;omega)
 have o:=o4 e.length (pz+(a.c&&&b.c)) nw.c zm.1 zp (fun l hl=>by
  rw[zm.2 l hl];have:=zl l hl;have:=z l hl;omega)
 have qb:=Oo j n m
 have d:∀ l < e.length,c4 ((pz+(a.c&&&b.c)) - nw.c) l <= 62 /\
   31 <= c4 ((pz+(a.c&&&b.c)) - nw.c) l /\
   c4 ((pz+(a.c&&&b.c)) - nw.c) l+c4 nw.c l=c4 pz l+c4 (a.c&&&b.c) l:=by
  intro l hl;rw[o.2 l hl,zm.2 l hl];have zv:=(ze.2 l hl).1;have h32:=zl l hl;have hcz:=z l hl;have hle_cz:c4 (a.c&&&b.c) l <= c4 nw.c l:=by rw[zd];exact qb l hl
  omega
 have i:∀ l (hl:l < e.length),
   let zo:=(e.getD l (0,0)).1;let lb_l:=(e.getD l (0,0)).2
   ∃ u':ℕ,∃ av':ad ℕ,
    m5 (f1 zo) (g5 zo) u' (y zo) av' /\
    (∀ w ∈ (nw::a::b::r),j0 zo av' (w.tt&&&zo)) /\
    c4 ((pz+(a.c&&&b.c)) - nw.c) l+lb_l+h9 (nw::r) l=32+u'+k:=by
  intro l hl;obtain ⟨_,u,av,zc,f,heq⟩:=ze.2 l hl;have q:a ∈ ws:=v.mem_iff.mpr (by simp);have p:b ∈ ws:=v.mem_iff.mpr (by simp);have zb:∀ x ∈ r,x ∈ ws:=fun x hx=>v.mem_iff.mpr (by simp[hx])
  have hsum_ws:h9 ws l=c4 a.c l+c4 b.c l+h9 r l:=by
   rw[Gz v l];simp only[h9,cb,dd];omega
  have hsum_nwr:h9 (nw::r) l=c4 nw.c l+h9 r l:=by
   simp only[h9,cb,dd]
  have ⟨_,_,zk⟩:=d l hl;have zy:=(g.2 l hl).1;have zx:=(h.2 l hl).1
  by_cases t:c4 a.c l=0/\c4 b.c l=0
  . rcases Aq av (f a q) (f b p) zq with za | ⟨a',ha',b',hb',hab',hz'⟩
    . refine ⟨u+1,av,Ft zc,?_,?_⟩
      . intro w hw;simp only[bd] at hw;rcases hw with rfl | hwa | hwb | zj
        . exact za
        . rw[hwa];exact f a q
        . rw[hwb];exact f b p
        . exact f w (zb w zj)
      . have zz:c4 (a.c&&&b.c) l=0:=by rw[x7,t.1,t.2];rfl
        omega
    . refine ⟨u+1,insert (nw.tt&&&(e.getD l (0,0)).1) av,Ga zc ha' hb' hab' hz',?_,?_⟩
      . intro w hw;simp only[bd] at hw;rcases hw with rfl | hwa | hwb | zj
        . exact inr (inr (cj _ _))
        . rw[hwa];rcases f a q with h0 | h1 | hm
          . exact inl h0
          . exact inr (inl h1)
          . exact inr (inr (c0 hm))
        . rw[hwb];rcases f b p with h0 | h1 | hm
          . exact inl h0
          . exact inr (inl h1)
          . exact inr (inr (c0 hm))
        . rcases f w (zb w zj) with h0 | h1 | hm
          . exact inl h0
          . exact inr (inl h1)
          . exact inr (inr (c0 hm))
      . have zz:c4 (a.c&&&b.c) l=0:=by rw[x7,t.1,t.2];rfl
        omega
  . have zs:c4 a.c l=1\/c4 b.c l=1:=by omega
    have za:j0 (e.getD l (0,0)).1 av (nw.tt&&&(e.getD l (0,0)).1):=by
     rcases zs with zu | zt
     . rcases (v0 _ _).mp ((g.2 l hl).2 zu) with h0 | h1
       . rw[s];cases m<;>simp only[↓reduceIte,ae]
         . rw[s4,h0];left;simp
         . rw[t5,h0,cx];exact f b p
       . rw[s];cases m<;>simp only[↓reduceIte,ae]
         . rw[s4,h1,bp,bo,co];exact f b p
         . rw[t5,h1,bn,F2 (by rw[bo,co])];right;left;rfl
     . rcases (v0 _ _).mp ((h.2 l hl).2 zt) with h0 | h1
       . rw[s];cases m<;>simp only[↓reduceIte,ae]
         . rw[s4,h0];left;simp
         . rw[t5,h0,cw];exact f a q
       . rw[s];cases m<;>simp only[↓reduceIte,ae]
         . rw[s4,h1,bo,co];exact f a q
         . rw[t5,h1,F2 (by rw[bo,co])];right;left;rfl
    refine ⟨u,av,zc,?_,?_⟩
    . intro w hw;simp only[bd] at hw;rcases hw with rfl | hwa | hwb | zj
      . exact za
      . rw[hwa];exact f a q
      . rw[hwb];exact f b p
      . exact f w (zb w zj)
    . have hrel:=(Qo zy zx).2 zs;rw[x7] at zk;omega
 refine ⟨?_,o.1,fun l hl=>⟨(d l hl).1,(d l hl).2.2⟩⟩
 cases z2<;>cases z1
 . refine ⟨o.1,fun l hl=>?_⟩;obtain ⟨u',av',hr',hav',heq'⟩:=i l hl;exact ⟨(d l hl).1,u',av',hr',fun w hw=>hav' w (by simp only[bd] at hw ⊢;tauto),heq'⟩
 . have zw:=o4 e.length ((pz+(a.c&&&b.c)) - nw.c) b.c o.1 h.1
    (fun l hl=>by have:=(d l hl).2.1;have:=(h.2 l hl).1;omega)
   refine ⟨zw.1,fun l hl=>?_⟩;obtain ⟨u',av',hr',hav',heq'⟩:=i l hl;have zv:=(d l hl).1;have qa:=(d l hl).2.1;have zt:=(h.2 l hl).1;rw[zw.2 l hl];refine ⟨by omega,u',av',hr',fun w hw=>hav' w (by simp only[bd] at hw ⊢;tauto),?_⟩
   have zi:h9 (nw::b::r) l=c4 b.c l+h9 (nw::r) l:=by
    simp only[h9,cb,dd];omega
   dsimp only at heq' ⊢;rw[zi];omega
 . have zf:=o4 e.length ((pz+(a.c&&&b.c)) - nw.c) a.c o.1 g.1
    (fun l hl=>by have:=(d l hl).2.1;have:=(g.2 l hl).1;omega)
   refine ⟨zf.1,fun l hl=>?_⟩;obtain ⟨u',av',hr',hav',heq'⟩:=i l hl;have zv:=(d l hl).1;have qa:=(d l hl).2.1;have zu:=(g.2 l hl).1;rw[zf.2 l hl];refine ⟨by omega,u',av',hr',fun w hw=>hav' w (by simp only[bd] at hw ⊢;tauto),?_⟩
   have zi:h9 (nw::a::r) l=c4 a.c l+h9 (nw::r) l:=by
    simp only[h9,cb,dd];omega
   dsimp only at heq' ⊢;rw[zi];omega
 . have zf:=o4 e.length ((pz+(a.c&&&b.c)) - nw.c) a.c o.1 g.1
    (fun l hl=>by have:=(d l hl).2.1;have:=(g.2 l hl).1;omega)
   have zr:=o4 e.length (((pz+(a.c&&&b.c)) - nw.c) - a.c) b.c zf.1 h.1
    (fun l hl=>by rw[zf.2 l hl];have:=(d l hl).2.1;have:=(g.2 l hl).1;have:=(h.2 l hl).1;omega)
   refine ⟨zr.1,fun l hl=>?_⟩;obtain ⟨u',av',hr',hav',heq'⟩:=i l hl;have zv:=(d l hl).1;have qa:=(d l hl).2.1;have zu:=(g.2 l hl).1;have zt:=(h.2 l hl).1;rw[zr.2 l hl,zf.2 l hl];refine ⟨by omega,u',av',hr',hav',?_⟩
   have zi:h9 (nw::a::b::r) l=c4 a.c l+c4 b.c l+h9 (nw::r) l:=by
    simp only[h9,cb,dd];omega
   dsimp only at heq' ⊢;rw[zi];omega
lemma Os {M:ℕ} {m:ℕ->ad ℕ} {zc:W (ℕ×ℕ)} {d:W (ℕ×ℕ)}
  (y:∀ p ∈ d,p.1&&&M=p.1)
  {k pz:ℕ} {ws r:W G} {a nw:G}
  (zd:e8 M zc d a)
  (za:nw.tt=M^^^a.tt) (ze:nw.c=a.c)
  (z2:nw.tt ∈ g5 M a.tt)
  (v:ws.Perm (a::r))
  (n:v9 m d (k+1) pz ws)
  (i:∀ l < d.length,32 <= c4 pz l)
  (o:ac) :
  let z:=pz - a.c
  let pz':=if o then z - a.c else z
  let zh:=if o then nw::a::r else nw::r
  v9 m d k pz' zh /\
  (z < 64^d.length/\∀ l < d.length,c4 z l <= 62/\c4 z l=c4 pz l - c4 a.c l):=by
 have g:=q9 zd
 have e:=o4 d.length pz a.c n.1 g.1 (fun l hl=>by
  have:=i l hl;have:=(g.2 l hl).1;omega)
 have h:∀ l (hl:l < d.length),
   let z1:=(d.getD l (0,0)).1;let lb_l:=(d.getD l (0,0)).2
   ∃ u':ℕ,∃ av':ad ℕ,
    m5 (f1 z1) (g5 z1) u' (m z1) av' /\
    (∀ w ∈ (nw::a::r),j0 z1 av' (w.tt&&&z1)) /\
    c4 (pz - a.c) l+lb_l+h9 (nw::r) l=32+u'+k:=by
  intro l hl
  have zb:d.getD l (0,0) ∈ d:=by
   rw[c2,da hl];exact cf hl
  obtain ⟨_,u,av,t,f,heq⟩:=n.2 l hl;have j:a ∈ ws:=v.mem_iff.mpr (by simp);have s:∀ x ∈ r,x ∈ ws:=fun x hx=>v.mem_iff.mpr (by simp[hx])
  have hsum_ws:h9 ws l=c4 a.c l+h9 r l:=by
   rw[Gz v l];simp only[h9,cb,dd]
  have hsum_nwr:h9 (nw::r) l=c4 a.c l+h9 r l:=by
   simp only[h9,cb,dd,ze]
  have hca1:=(g.2 l hl).1;have zg:=i l hl;rw[e.2 l hl]
  by_cases hca0:c4 a.c l=0
  . rcases Ar (y _ zb) av (f a j) z2 with q | ⟨a',ha',hz'⟩
    . refine ⟨u+1,av,Ft t,?_,by omega⟩;intro w hw;simp only[bd] at hw;rcases hw with rfl | hwa | z0
      . exact q
      . rw[hwa];exact f a j
      . exact f w (s w z0)
    . refine ⟨u+1,insert (nw.tt&&&(d.getD l (0,0)).1) av,Gb t ha' hz',?_,by omega⟩;intro w hw;simp only[bd] at hw;rcases hw with rfl | hwa | z0
      . exact inr (inr (cj _ _))
      . rw[hwa];rcases f a j with h0 | h1 | hm
        . exact inl h0
        . exact inr (inl h1)
        . exact inr (inr (c0 hm))
      . rcases f w (s w z0) with h0 | h1 | hm
        . exact inl h0
        . exact inr (inl h1)
        . exact inr (inr (c0 hm))
  . have hca1':c4 a.c l=1:=by omega
    have q:j0 (d.getD l (0,0)).1 av (nw.tt&&&(d.getD l (0,0)).1):=by
     rw[za,P0 (y _ zb)];rcases (v0 _ _).mp ((g.2 l hl).2 hca1') with h0 | h1
     . right;left;rw[h0,Nat.xor_zero]
     . left;rw[h1,CB]
    refine ⟨u,av,t,?_,by omega⟩;intro w hw;simp only[bd] at hw;rcases hw with rfl | hwa | z0
    . exact q
    . rw[hwa];exact f a j
    . exact f w (s w z0)
 refine ⟨?_,e.1,fun l hl=>⟨by rw[e.2 l hl];have:=(n.2 l hl).1;omega,e.2 l hl⟩⟩
 cases o<;>simp only[↓reduceIte,ae]
 . refine ⟨e.1,fun l hl=>?_⟩;obtain ⟨u',av',hr',hav',heq'⟩:=h l hl
   exact ⟨by rw[e.2 l hl];have:=(n.2 l hl).1;omega,u',av',hr',
    fun w hw=>hav' w (by simp only[bd] at hw ⊢;tauto),heq'⟩
 . have zf:=o4 d.length (pz - a.c) a.c e.1 g.1
    (fun l hl=>by rw[e.2 l hl];have:=i l hl;have:=(g.2 l hl).1;omega)
   refine ⟨zf.1,fun l hl=>?_⟩;obtain ⟨u',av',hr',hav',heq'⟩:=h l hl;have h62:=(n.2 l hl).1;have zg:=i l hl;have hca:=(g.2 l hl).1;rw[zf.2 l hl,e.2 l hl];refine ⟨by omega,u',av',hr',hav',?_⟩
   have hsc:h9 (nw::a::r) l=c4 a.c l+h9 (nw::r) l:=by
    simp only[h9,cb,dd];omega
   rw[e.2 l hl] at heq';omega
lemma Am {M:ℕ} {e j:W (ℕ×ℕ)} {ws:W G} {a b:G} (f:ac)
  (k:∀ w ∈ ws,e8 M e j w) (ha:a ∈ ws) (hb:b ∈ ws)
  (h:AF (b6 ws) (AD (if f then AF a.lo b.lo else AD a.lo b.lo)
   (AI (if f then AF a.lo b.lo else AD a.lo b.lo)
        (if f then AF a.hi b.hi else AD a.hi b.hi)))=2^e.length - 1) :
  b6 ws=2^e.length - 1:=by
 apply aw;intro r;have ha':=k a ha;have hb':=k b hb;have g:=congrArg (fun x=>x.testBit r) h;rw[f5,i7,w5,ar,ap,ay] at g;rw[<- g]
 cases d:(b6 ws).testBit r
 . simp only[ao]
   have m:a.s0.testBit r=false:=by
    by_contra h1;have ht:a.s0.testBit r=true:=by cases h2:a.s0.testBit r<;>simp_all
    have i:(b6 ws).testBit r=true:=by
     rw[j1,o5,ca];exact ⟨a,ha,ht⟩
    rw[i] at d;cases d
   have l:b.s0.testBit r=false:=by
    by_contra h1;have ht:b.s0.testBit r=true:=by cases h2:b.s0.testBit r<;>simp_all
    have i:(b6 ws).testBit r=true:=by
     rw[j1,o5,ca];exact ⟨b,hb,ht⟩
    rw[i] at d;cases d
   rw[ha'.hs0,ha'.hs1,ap,ay] at m;rw[hb'.hs0,hb'.hs1,ap,ay] at l
   cases f<;>simp only[ae,↓reduceIte,i7,f5,ap,ar] <;>
   cases hal:a.lo.testBit r<;>cases hah:a.hi.testBit r<;>cases hbl:b.lo.testBit r<;>cases hbh:b.hi.testBit r<;>simp_all
 . simp
lemma Qm {M:ℕ} {d e:W (ℕ×ℕ)} {a b:G}
  (ha:e8 M d e a) (hb:e8 M d e b) (f:ac) (r:ℕ) :
  (let g:=if f then AF a.lo b.lo else AD a.lo b.lo
   let h:=if f then AF a.hi b.hi else AD a.hi b.hi
   AI g h).testBit r=true->a.s1.testBit r=true\/b.s1.testBit r=true:=by
 cases f <;>
  simp only[ae,↓reduceIte,ha.hs1,hb.hs1,
   i7,f5,w5,ap,ar,ay] <;>
  cases a.lo.testBit r<;>cases a.hi.testBit r<;>cases b.lo.testBit r<;>cases b.hi.testBit r<;>simp
lemma Az {ws e f d:W G} {a b w:G}
  (g:ws=e.reverse++a::(f.reverse++b::d)) (h:w ∈ b8 e f d):w ∈ ws:=by
 rw[g];unfold b8 at h;simp only[br,List.mem_reverse] at h ⊢;rcases h with h | h | h<;>simp[h]
lemma Oa (ws:W G) (r:ℕ) :
  (c5 ws).testBit r=true <->
   ∃ l1 w1 l2 w2 l3,ws=l1++w1::l2++w2::l3/\w1.s1.testBit r=true/\w2.s1.testBit r=true:=by
 induction ws with
 | nil =>
  simp only[c5,cr,ae,false_iff,not_exists];intro l1 w1 l2 w2 l3 ⟨h,_⟩;cases l1<;>cases h
 | cons w tl ih =>
  simp only[c5,ar,ap,af,ah,Bj,ca,ih];constructor
  . rintro (⟨hw,⟨w2,f,e⟩⟩ | ⟨l1,w1,l2,w2,l3,g,h1,h2⟩)
    . obtain ⟨l2,l3,rfl⟩:=BP f;exact ⟨[],w,l2,w2,l3,by simp,hw,e⟩
    . exact ⟨w::l1,w1,l2,w2,l3,by simp[g],h1,h2⟩
  . rintro ⟨l1,w1,l2,w2,l3,d,h1,h2⟩
    cases l1 with
    | nil =>
     simp only[ct] at d;rcases d with ⟨rfl,rfl⟩;left;exact ⟨h1,⟨w2,by simp,h2⟩⟩
    | cons x l1' =>
     simp only[cl,cv] at d;rcases d with ⟨rfl,rfl⟩;right;exact ⟨l1',w1,l2,w2,l3,rfl,h1,h2⟩
lemma Fk {M:ℕ} {e q:W (ℕ×ℕ)} {n:ℕ}
  {ws k l d:W G} {a b i w:G} {p:ac}
  (zt:(ws.map G.tt).Nodup) (zh:∀ u ∈ ws,e8 M e q u)
  (z:ws=k.reverse++a::(l.reverse++b::d))
  (zj:i=a\/i=b) (t:w ∈ b8 k l d)
  (v:j5 ((2^e.length - 1)^^^c5 ws) w=false) :
  i6 (2^e.length - 1) (e5 n p a b::i::b8 k l d)=false:=by
 set o:=2^e.length - 1
 have ha:e8 M e q a:=zh a (z ▸ by simp)
 have hb:e8 M e q b:=zh b (z ▸ by simp)
 have zc:w ∈ ws:=Az z t;have s:e8 M e q w:=zh w zc
 have j:(a::b::b8 k l d).map G.tt |>.Nodup:=by
  have hp:List.Perm (a::b::b8 k l d) ws:=by
   rw[z];unfold b8;have h1:List.Perm (k.reverse++a::(l.reverse++b::d)) (a::(k.reverse++(l.reverse++b::d))):=BV
   have h2:List.Perm (k.reverse++(l.reverse++b::d)) (b::(k.reverse++(l.reverse++d))):=by
    rw[<- be];exact List.perm_middle.trans (by simp)
   exact (h1.trans (List.Perm.cons a h2)).symm
  exact (hp.map G.tt).nodup_iff.mpr zt
 have zo:w.tt≠a.tt:=fun zk=>(bg.mp j).1 (zk ▸ az.mpr ⟨w,ck _ t,rfl⟩);have zn:w.tt≠b.tt:=fun zk=>(bg.mp (bg.mp j).2).1 (zk ▸ az.mpr ⟨w,t,rfl⟩);have z1:(b8 k l d).map G.tt |>.Nodup:=(bg.mp (bg.mp j).2).2
 set g:=e5 n p a b::i::b8 k l d
 have za:∀ r,w.s1.testBit r=true->(c5 ws).testBit r=false->(c5 g).testBit r=false:=by
  intro r z2 zi;by_contra htrue;have ht:(c5 g).testBit r=true:=by cases h:(c5 g).testBit r<;>simp_all
  rw[Oa] at ht;have x:∀ u ∈ ws,u.s1.testBit r=true->u=w:=fun u hu zq=>O6 ws r zi u hu w zc zq z2;have ha0:a.s1.testBit r=false:=by cases h:a.s1.testBit r with | false=>rfl | true=>exact absurd (congrArg G.tt (x a (z ▸ by simp) h)).symm zo
  have hb0:b.s1.testBit r=false:=by cases h:b.s1.testBit r with | false=>rfl | true=>exact absurd (congrArg G.tt (x b (z ▸ by simp) h)).symm zn
  have zl:(e5 n p a b).s1.testBit r=false:=by
   cases h:(e5 n p a b).s1.testBit r with
   | false=>rfl
   | true=>rcases Qm ha hb p r h with ha' | hb'<;>simp_all
  have zw:i.s1.testBit r=false:=by rcases zj with rfl | rfl<;>assumption
  rcases ht with ⟨l1,u1,l2,u2,l3,y,zd,zr⟩
  have ze:∃ l1',l1=e5 n p a b::i::l1':=by
   cases l1 with
   | nil=>simp only[g,ct] at y;rw[<- (List.cons.inj y).1,zl] at zd;cases zd
   | cons x1 l1a =>
    cases l1a with
    | nil=>simp only[g,cl,ct] at y;rw[<- (List.cons.inj (List.cons.inj y).2).1,zw] at zd;cases zd
    | cons x2 l1'=>simp only[g,cl] at y;exact ⟨l1',by rw[(List.cons.inj y).1,(List.cons.inj (List.cons.inj y).2).1]⟩
  rcases ze with ⟨l1',rfl⟩;simp only[g,cl,cv] at y;have z0:b8 k l d=l1'++u1::l2++u2::l3:=y.2.2;have zy:u1=w:=x u1 (Az z (z0 ▸ by simp)) zd
  have zx:u2=w:=x u2 (Az z (z0 ▸ by simp)) zr
  subst zy;subst zx;rw[z0] at z1;simp only[be,AW,cb,List.nodup_append,bg,br,bd] at z1;exact z1.2.1.2.2 _ (inl rfl) _ (inl rfl) rfl
 have zb:j5 (o^^^c5 g) w=false:=by
  unfold j5 at v ⊢;simp only[Bool.or_eq_false_iff] at v ⊢
  have m:∀ f:ℕ,(∀ r,f.testBit r=true->w.s1.testBit r=true) ->
    AE (AD (o^^^c5 ws) f) 0=false->AE (AD (o^^^c5 g) f) 0=false:=by
   intro f zu zm;have zs:AD (o^^^c5 ws) f≠0:=fun hz=>by rw[beq_eq.mpr hz] at zm;cases zm
   by_contra htr;have hz':AD (o^^^c5 g) f=0:=beq_eq.mp (by cases h:AE (AD (o^^^c5 g) f) 0<;>simp_all);apply zs;apply aw;intro r;rw[cr,i7,ap]
   cases hm:f.testBit r
   . simp
   . simp only[CK];have z2:=zu r hm;have zv:r < e.length:=by have hs:=m7 s r;rw[z2] at hs;by_contra hge;simp[hge] at hs
     have zg:o.testBit r=true:=by simp[o,zv]
     have h0':((o^^^c5 g)&&&f).testBit r=false:=by rw[<- i7,hz',cr]
     rw[ap,hm,CK,ay,zg] at h0'
     cases hd:(c5 ws).testBit r
     . rw[za r z2 hd] at h0';cases h0'
     . rw[ay,zg,hd];rfl
  refine ⟨m w.s0 (fun r hr=>?_) v.1,m w.a0 (fun r hr=>?_) v.2⟩
  . rw[s.hs0,ap,ah] at hr;exact hr.2
  . rw[s.ha0,s.hs0,ay,ap] at hr
    cases zp:w.s1.testBit r<;>simp[zp] at hr;rfl
 rw[L0]
 have zf:g.all (j5 (o^^^c5 g))=false:=by
  rw[List.all_eq_false];exact ⟨w,ck _ (ck _ t),by simp[zb]⟩
 simp[zf]
lemma K3 {ws e f d:W G} {a b w:G}
  (g:ws=e.reverse++a::(f.reverse++b::d))
  (hw:w ∈ ws) (j:w.tt≠a.tt) (i:w.tt≠b.tt):w ∈ b8 e f d:=by
 rw[g] at hw;unfold b8;simp only[br,bd] at hw ⊢;rcases hw with h | rfl | h | rfl | h
 . exact inl h
 . exact absurd rfl j
 . exact inr (inl h)
 . exact absurd rfl i
 . exact inr (inr h)
lemma Fl {ws:W G} (d:(ws.map G.tt).Nodup)
  {x y:G} (hx:x ∈ ws) (hy:y ∈ ws) (e:x.tt=y.tt):x=y:=by
 induction ws with
 | nil=>cases hx
 | cons z zs ih =>
  simp only[cb,bg,az] at d;rcases bd.mp hx with rfl | hx'<;>rcases bd.mp hy with rfl | hy'
  . rfl
  . exact absurd ⟨y,hy',e.symm⟩ d.1
  . exact absurd ⟨x,hx',e⟩ d.1
  . exact ih d.2 hx' hy'
lemma Pk {ws l n j:W G} {a b u1 u2:G}
  (g:(ws.map G.tt).Nodup) (h:ws=l.reverse++a::(n.reverse++b::j))
  (P:G->ac) (hf:ws.filter P=[u1,u2]) (o:¬ (a.tt=u1.tt/\b.tt=u2.tt)) :
  ∃ w ∈ b8 l n j,P w=true:=by
 have e:u1 ∈ ws.filter P:=by rw[hf];simp
 have d:u2 ∈ ws.filter P:=by rw[hf];simp
 by_cases h1:u1.tt≠a.tt/\u1.tt≠b.tt
 . exact ⟨u1,K3 h (cd.mp e).1 h1.1 h1.2,(cd.mp e).2⟩
 by_cases h2:u2.tt≠a.tt/\u2.tt≠b.tt
 . exact ⟨u2,K3 h (cd.mp d).1 h2.1 h2.2,(cd.mp d).2⟩
 exfalso;have f:((ws.filter P).map G.tt).Nodup:=g.sublist (List.filter_sublist.map G.tt);rw[hf] at f;have k:u1.tt≠u2.tt:=by simp only[cb,CC,bg,List.mem_singleton] at f;exact f.1
 have h1':u1.tt=a.tt\/u1.tt=b.tt:=by by_cases ha:u1.tt=a.tt;exact inl ha;right;by_contra hb;exact h1 ⟨ha,hb⟩
 have h2':u2.tt=a.tt\/u2.tt=b.tt:=by by_cases ha:u2.tt=a.tt;exact inl ha;right;by_contra hb;exact h2 ⟨ha,hb⟩
 rcases h1' with h1a | m<;>rcases h2' with q | h2b
 . exact k (h1a.trans q.symm)
 . exact o ⟨h1a.symm,h2b.symm⟩
 . rw[h] at hf g
   have i:a.tt≠b.tt:=by
    rw[AW,cb,AW,cb] at g;exact fun he=>(bg.mp (List.nodup_append.mp g).2.1).1 (by simp[he])
   have s:P a=true:=by rw[<- Fl g (h ▸ (cd.mp d).1) (by simp) q];exact (cd.mp d).2
   have r:P b=true:=by rw[<- Fl g (h ▸ (cd.mp e).1) (by simp) m];exact (cd.mp e).2
   simp only[List.filter_append,BU,s,r,↓reduceIte] at hf
   cases hp:l.reverse.filter P with
   | nil=>rw[hp,ct] at hf;exact i ((List.cons.inj hf).1 ▸ m)
   | cons x xs=>rw[hp,cl] at hf;have p:=congrArg BQ hf;simp at p;omega
 . exact k (m.trans h2b.symm)
lemma Pj {ws k l i:W G} {a b u1 u2 u3:G} {us:W G}
  (m:(ws.map G.tt).Nodup) (j:ws=k.reverse++a::(l.reverse++b::i))
  (P:G->ac) (hf:ws.filter P=u1::u2::u3::us) :
  ∃ w ∈ b8 k l i,P w=true:=by
 have d:((ws.filter P).map G.tt).Nodup:=m.sublist (List.filter_sublist.map G.tt);rw[hf] at d;simp only[cb,bg,bd,not_or] at d;have g:u1 ∈ ws.filter P:=by rw[hf];simp
 have f:u2 ∈ ws.filter P:=by rw[hf];simp
 have e:u3 ∈ ws.filter P:=by rw[hf];simp
 by_cases c1:u1.tt≠a.tt/\u1.tt≠b.tt
 . exact ⟨u1,K3 j (cd.mp g).1 c1.1 c1.2,(cd.mp g).2⟩
 by_cases U:u2.tt≠a.tt/\u2.tt≠b.tt
 . exact ⟨u2,K3 j (cd.mp f).1 U.1 U.2,(cd.mp f).2⟩
 by_cases c3:u3.tt≠a.tt/\u3.tt≠b.tt
 . exact ⟨u3,K3 j (cd.mp e).1 c3.1 c3.2,(cd.mp e).2⟩
 exfalso;have e1:u1.tt=a.tt\/u1.tt=b.tt:=by by_cases h:u1.tt=a.tt;exact inl h;right;by_contra h';exact c1 ⟨h,h'⟩
 have e2:u2.tt=a.tt\/u2.tt=b.tt:=by by_cases h:u2.tt=a.tt;exact inl h;right;by_contra h';exact U ⟨h,h'⟩
 have e3:u3.tt=a.tt\/u3.tt=b.tt:=by by_cases h:u3.tt=a.tt;exact inl h;right;by_contra h';exact c3 ⟨h,h'⟩
 rcases e1 with h1 | h1<;>rcases e2 with h2 | h2<;>rcases e3 with h3 | h3 <;>
  first | exact d.1.1 (h1.trans h2.symm) | exact d.1.2.1 (h1.trans h3.symm) | exact d.2.1.1 (h2.trans h3.symm)
lemma Pf {M i:ℕ} {d t:W (ℕ×ℕ)} (k e ls pz m:ℕ)
  (ws:W G) (v:∀ w ∈ ws,e8 M d t w) (hsz:ws.length=m+3)
  (h:(u4 M (2^d.length - 1) e true (succ (succ (succ m))) ws.length ls pz ws ws [] 0).any (fun s=>e7 M i k (2^d.length - 1) e (m+2) s.ls s.pz s.ws)=true) :
  W1 M (2^d.length - 1) e (b6 ws) ls pz (g2 M i k (2^d.length - 1) e m).fTight (Z ws)=true:=by
 set q:=2^d.length - 1
 obtain ⟨g,a,f,hs,h1⟩:=(J8 _ _ _ true _ _ _ _ _ _ ws []).mp h;simp only[AH] at h1;unfold z8 at h1;dsimp only at h1
 cases l:q2 ls a.tt (xor M a.tt)
 . rw[l] at h1;simp at h1
 cases p:beq (aQ (sub pz a.c) e) e
 . rw[l,p] at h1;simp at h1
 cases u:n5 M (xor M a.tt) ws
 . rw[l,p,u] at h1;simp at h1
 simp only[l,p,u,ai,ae,↓reduceIte,any_append,H9,any_nil,
  ble_eq.mpr (by omega:ws.length<=succ (succ (succ m))),C0 (by omega:succ (succ (succ m)) < succ ws.length),
  beq_eq.mpr (by omega:ws.length=succ (succ (succ m))),j3 (by omega:succ ws.length≠succ (succ (succ m))),
  ak,al,aj,an,bs,ah] at h1
 obtain ⟨o,hn⟩:=h1
 have n:c6 false (⟨xor M a.tt,xor q a.lo,xor q a.hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩::(g.reverse++f))=oQ (oQ (b6 g) (b6 f)) a.a0:=by
  rw[j2,m4,n3,j1,j1];simp only[d7,f5];ac_rfl
 rw[n] at o
 have x:beq (oQ (b6 ws) a.s1) q=true:=by
  have qa:=v a (hs ▸ by simp)
  apply beq_eq.mpr;rw[j1];apply aw;intro r;rw[f5,ax];by_cases hr:r < d.length
  . simp only[hr,decide_true]
    have y:(oQ (oQ (b6 g) (b6 f)) a.a0|||a.s0).testBit r=true:=by
     rw[beq_eq.mp o,ar,ax];simp[hr]
    have ha0:c6 false ws|||a.s1=((c6 false g|||c6 false f)|||a.a0)|||a.s0:=by
     rw[hs,m4,n3,j2,<- Qw qa];apply aw;intro j;simp only[ar,d7];cases (c6 false g).testBit j<;>cases (c6 false f).testBit j<;>cases a.s0.testBit j<;>cases a.a0.testBit j<;>rfl
    rw[ha0];simpa[j1,f5] using y
  . simp only[hr,decide_false];rw[ar,o5,m7 qa];have h0:ws.any (fun w=>(d7 false w).testBit r)=false:=List.any_eq_false.mpr fun w hw=>by change ¬ w.s0.testBit r=true;rw[n2 (v w hw)];simp[hr]
    simp[h0,hr]
 have hlen_r:g.length+f.length+1=ws.length:=by have:=congrArg BQ hs;simp only[AL,AO,bh] at this;omega
 unfold W1;apply (Gc ..).mpr;refine ⟨g,a,f,hs,x,?_⟩;simp only[AH];rw[Gh (h:=hs)];simp only[o,l,p,u,ak];rw[H6 _ _ _ _ _ _ _ _ _ (by simp;omega)];exact hn
lemma Pg {M f:ℕ} {e:W (ℕ×ℕ)} (g d ls pz m:ℕ)
  (ws:W G) (hsz:ws.length=m+2)
  (h:(u4 M (2^e.length - 1) d true (succ (succ (succ m))) ws.length ls pz ws ws [] 0).any (fun s=>e7 M f g (2^e.length - 1) d (m+2) s.ls s.pz s.ws)=true) :
  W2 M (2^e.length - 1) d (b6 ws) ls pz
   (g2 M f g (2^e.length - 1) d m).fTight
   (g2 M f g (2^e.length - 1) d m).fD0 (Z ws)=true:=by
 set j:=2^e.length - 1
 obtain ⟨l,a,i,hs,h1⟩:=(J8 _ _ _ true _ _ _ _ _ _ ws []).mp h;simp only[AH] at h1;unfold z8 at h1;dsimp only at h1
 cases n:q2 ls a.tt (xor M a.tt)
 . rw[n] at h1;simp at h1
 cases p:beq (aQ (sub pz a.c) d) d
 . rw[n,p] at h1;simp at h1
 cases q:n5 M (xor M a.tt) ws
 . rw[n,p,q] at h1;simp at h1
 have hlen_r:l.length+i.length+1=ws.length:=by have:=congrArg BQ hs;simp only[AL,AO,bh] at this;omega
 simp only[n,p,q,ai,ae,↓reduceIte,any_append,U8,H9,
  ble_eq.mpr (by omega:ws.length<=succ (succ (succ m))),ble_eq.mpr (by omega:succ ws.length<=succ (succ (succ m))),
  j3 (by omega:ws.length≠succ (succ (succ m))),beq_eq.mpr (by omega:succ ws.length=succ (succ (succ m))),
  ak,ao] at h1
 simp only[af,ah] at h1;unfold W2;apply (Gd ..).mpr;refine ⟨l,a,i,hs,?_⟩;simp only[AH];rw[Gi (h:=hs)];simp only[n,p,q,ak,af,ah];rcases h1 with ⟨⟨w,x⟩,v,hd⟩ | ⟨r,o,hk⟩
 . left;refine ⟨⟨⟨w,x⟩,v⟩,?_⟩;rw[D1 _ _ _ _ _ _ _ _ _ (by simp;omega)];exact hd
 . right
   have k:c6 false (⟨xor M a.tt,xor j a.lo,xor j a.hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩::a::(l.reverse++i))=oQ (b6 ws) a.a0:=by
    rw[hs,j2,j2,m4,n3,j1,m4,n3,j2];simp only[d7,f5];ac_rfl
   rw[k] at o
   have t:b6 (⟨xor M a.tt,xor j a.lo,xor j a.hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩::a::(l.reverse++i))=j:=by
    rw[j1,k];exact beq_eq.mp o
   have u:=H6 M f g j d m (xor M a.tt) (sub (sub pz a.c) a.c)
    (⟨xor M a.tt,xor j a.lo,xor j a.hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩::a::(l.reverse++i)) (by simp;omega)
   rw[t] at u;exact ⟨⟨o,r⟩,u.trans hk⟩
lemma Ph {M f:ℕ} {e:W (ℕ×ℕ)} (g d ls pz m:ℕ)
  (ws:W G) (hlt:succ ws.length < m+3)
  (h:(u4 M (2^e.length - 1) d true (succ (succ (succ m))) ws.length ls pz ws ws [] 0).any (fun s=>e7 M f g (2^e.length - 1) d (m+2) s.ls s.pz s.ws)=true) :
  W3 M (2^e.length - 1) d ws.length (beq (succ (succ ws.length)) (succ (succ (succ m)))) (beq (succ (succ (succ ws.length))) (succ (succ (succ m)))) ls pz
   (g2 M f g (2^e.length - 1) d m).fD0
   (g2 M f g (2^e.length - 1) d m).fD1
   (g2 M f g (2^e.length - 1) d m).fD2 (Z ws)=true:=by
 set n:=2^e.length - 1
 obtain ⟨l,a,i,hs,h1⟩:=(J8 _ _ _ true _ _ _ _ _ _ ws []).mp h;simp only[AH] at h1;unfold z8 at h1;dsimp only at h1
 cases j:q2 ls a.tt (xor M a.tt)
 . rw[j] at h1;simp at h1
 cases o:beq (aQ (sub pz a.c) d) d
 . rw[j,o] at h1;simp at h1
 cases r:n5 M (xor M a.tt) ws
 . rw[j,o,r] at h1;simp at h1
 have hlen_r:l.length+i.length+1=ws.length:=by have:=congrArg BQ hs;simp only[AL,AO,bh] at this;omega
 simp only[j,o,r,ai,ae,↓reduceIte,any_append,U8,H9,
  ble_eq.mpr (by omega:ws.length<=succ (succ (succ m))),ble_eq.mpr (by omega:succ ws.length<=succ (succ (succ m))),
  j3 (by omega:ws.length≠succ (succ (succ m))),j3 (by omega:succ ws.length≠succ (succ (succ m))),
  ak,aj,an,ao] at h1
 simp only[af,ah,and_true] at h1;unfold W3;apply (Ge ..).mpr;refine ⟨l,a,i,hs,?_⟩;simp only[AH];rw[Gj (h:=hs)];simp only[j,o,r,ak,af,ah];rcases h1 with ⟨v,hd⟩ | ⟨t,hk⟩
 . left;refine ⟨v,?_⟩
   by_cases k:succ (succ ws.length)=m+3
   . rw[beq_eq.mpr k];simp only[↓reduceIte];rw[H8 _ _ _ _ _ _ _ _ _ (by simp;omega)];exact hd
   . rw[j3 k];simp only[ae,↓reduceIte];have q:(⟨xor M a.tt,xor n a.lo,xor n a.hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩::(l.reverse++i)).length=ws.length:=by simp;omega
     rw[<- q];rw[K8 _ _ _ _ _ _ _ _ _ (by simp;omega)];exact hd
 . right;refine ⟨t,?_⟩
   by_cases k:succ (succ ws.length)=m+3
   . rw[beq_eq.mpr k] at hk ⊢;simp only[↓reduceIte,ah] at hk ⊢;rw[D1 _ _ _ _ _ _ _ _ _ (by simp;omega)];exact hk
   . rw[j3 k] at hk ⊢;simp only[ae,↓reduceIte] at hk ⊢
     by_cases u:succ (succ (succ ws.length))=m+3
     . rw[beq_eq.mpr u];simp only[↓reduceIte];rw[H8 _ _ _ _ _ _ _ _ _ (by simp;omega)];exact hk
     . rw[j3 u];simp only[ae,↓reduceIte];have p:(⟨xor M a.tt,xor n a.lo,xor n a.hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩::a::(l.reverse++i)).length=succ ws.length:=by simp;omega
       rw[<- p];rw[K8 _ _ _ _ _ _ _ _ _ (by simp;omega)];exact hk
lemma Qv {M j:ℕ} {y z:W (ℕ×ℕ)} (g k:ℕ) (c:i3)
  (f:(c.ws.map G.tt).Nodup) (i:∀ w ∈ c.ws,e8 M y z w)
  (_p:c.pz < 64^z.length) (_s:∀ l < z.length,32<=c4 c.pz l) (a1:c.ws.length<=k+4) :
  (l7 j c.ws||(s7 M (2^y.length - 1) (i0 z.length) (k+2) c).any (fun q=>e7 M j g (2^y.length - 1) (i0 z.length) (k+2) q.ls q.pz q.ws))=true ->
  e7 M j g (2^y.length - 1) (i0 z.length) (k+3) c.ls c.pz c.ws=true:=by
 intro h;set p:=2^y.length - 1;set gd:=i0 z.length;set r4:=g2 M j g p gd k;unfold e7;dsimp only;rw[L4,C2];rw[af] at h
 cases zm:l7 j c.ws;swap;rfl
 rw[zm] at h;rcases h with h0 | o;cases h0;dsimp only;rw[ble_eq.mpr a1];dsimp only;unfold s7 at o;dsimp only at o;rw[C2] at o
 cases h4:beq c.ws.length (succ (succ (succ (succ k))))
 . rw[h4] at o;simp only[ae,↓reduceIte,any_append,af] at o;have hne4:c.ws.length≠k+4:=fun he=>by rw[beq_eq.mpr he] at h4;cases h4
   have hle3:c.ws.length<=k+3:=by omega
   cases h3:beq c.ws.length (succ (succ (succ k)))
   . have hne3:c.ws.length≠k+3:=fun he=>by rw[beq_eq.mpr he] at h3;cases h3
     cases h2:beq (succ c.ws.length) (succ (succ (succ k)))
     . dsimp only[g2];have hne2:succ c.ws.length≠k+3:=fun he=>by rw[beq_eq.mpr he] at h2;cases h2
       have zh:succ c.ws.length < k+3:=by omega
       have zo:M3 M p gd (rQ gd 5) (succ (succ (succ k))) c.ws.length c.ls c.pz r4.fD0 r4.fD1 r4.fD2 (Z c.ws)=true:=by
        unfold M3;rw[h8,af];rcases o with hB | hU
        . left;rw[r8];obtain ⟨m,a,n,b,e,hs,d,s⟩:=(J7 ..).mp hB;simp only[AH] at s;obtain ⟨t,hP⟩:=(Fx d zh).mpr s;apply (B2 ..).2 f;refine ⟨m,a,n,b,e,hs,?_⟩
          cases d;exact inl ⟨t,(Bp false rfl zh hs).trans hP⟩;exact inr ⟨t,(Bp true rfl zh hs).trans hP⟩
        . right;exact Ph g gd c.ls c.pz k c.ws zh hU
       by_cases h1:c.ws.length=1;simp only[beq_eq.mpr h1,Be j h1,zm];exact zo
       simp only[j3 h1];exact zo
     . dsimp only[g2];have x:c.ws.length=k+2:=by have:=beq_eq.mp h2;omega
       unfold W7;rw[h8,af];rcases o with hB | hU
       . left
         have zc:∀ (ws0f:ac),ws0f=beq (b6 c.ws) p ->
           ∃ m a n b e,c.ws=m.reverse++a::(n.reverse++b::e)/\∃ d:ac,l8 c.ls a.tt b.tt (e5 gd d a b).tt=true /\
            (q8 M j g p gd k c.pz d a b c.ws (b8 m n e)=true \/
             (n4 M j g p gd k c.pz ws0f d a b c.ws (b8 m n e)=true /\
             (ws0f=true\/i6 p (e5 gd d a b::a::b8 m n e)=true\/i6 p (e5 gd d a b::b::b8 m n e)=true))):=fun ws0f zx=>by
          obtain ⟨m,a,n,b,e,hs,d,s⟩:=(J7 ..).mp hB;simp only[AH] at s;rw[K1] at s;dsimp only at s;simp only[j3 (by omega:c.ws.length≠succ (succ (succ k))),beq_eq.mpr (by omega:succ c.ws.length=succ (succ (succ k))),d7,ae,↓reduceIte,ak,ai,aj,an,ao,true_and] at s;obtain ⟨t,zd,hf,zq⟩:=s;refine ⟨m,a,n,b,e,hs,d,t,?_⟩;rcases zq with ⟨_,zf,hn⟩ | ⟨_,zl,qf,zt,zb,hn⟩ | ⟨_,zk,qe,zt,zb,hn⟩ | ⟨_,zu,v,hn⟩
          . left;unfold q8;simp only[ah];exact ⟨⟨⟨zf,zd⟩,hf⟩,hn⟩
          . right;refine ⟨by unfold n4;simp only[ah,af];exact ⟨zd,inl (inl (inr ⟨⟨⟨⟨⟨qf,zl⟩,zt⟩,zb⟩,hf⟩,hn⟩))⟩,inr (inl zb)⟩
          . right;refine ⟨by unfold n4;simp only[ah,af];exact ⟨zd,inl (inr ⟨⟨⟨⟨⟨qe,zk⟩,zt⟩,zb⟩,hf⟩,hn⟩)⟩,inr (inr zb)⟩
          . right;have zr:c6 false (e5 gd d a b::a::b::b8 m n e)=oQ (b6 c.ws) (e5 gd d a b).s0:=by rw[Ao,<- hs]
            have zg:a ∈ c.ws:=by rw[hs];simp
            have ze:b ∈ c.ws:=by rw[hs];simp
            have zp:b6 c.ws=p:=Am d i zg ze (beq_eq.mp (by rwa [<- zr]));have zy:ws0f=true:=by rw[zx,beq_eq.mpr zp]
            have h0eq':oQ p (e5 gd d a b).s0=c6 false (e5 gd d a b::a::b::b8 m n e):=by rw[<- zp,<- zr]
            refine ⟨by unfold n4;simp only[ah,af];exact ⟨zd,inr ⟨⟨⟨⟨zy,zu⟩,by rw[h0eq'];exact v⟩,hf⟩,hn⟩⟩,inl zy⟩
         have z1:∀ {d a b m n e w},c.ws=m.reverse++a::(n.reverse++b::e)->w ∈ b8 m n e->j5 (p^^^c5 c.ws) w=false ->
           ¬ (i6 p (e5 gd d a b::a::b8 m n e)=true\/i6 p (e5 gd d a b::b::b8 m n e)=true):=fun hs hw hv hd=>by
          rcases hd with hd1 | zo
          . rw[Fk f i hs (inl rfl) hw hv] at hd1;cases hd1
          . rw[Fk f i hs (inr rfl) hw hv] at zo;cases zo
         cases z0:beq (b6 c.ws) p
         . dsimp only[CI];rw[Im]
           cases hf:c.ws.filter (fun w=>!j5 (xor p (c5 c.ws)) w) with
           | nil =>
            rw[r8];apply (B2 ..).2 f;obtain ⟨m,a,n,b,e,hs,d,t,u⟩:=zc false z0.symm;have hK:=u.elim H5 And.left;refine ⟨m,a,n,b,e,hs,?_⟩
            cases d;exact inl ⟨t,(E8 false false x hs (by simp)).trans hK⟩;exact inr ⟨t,(E8 false true x hs (by simp)).trans hK⟩
           | cons u1 qc=>cases qc with
            | nil =>
             dsimp only;rw[Hg,r8];apply (B2 ..).2 f;obtain ⟨m,a,n,b,e,hs,d,t,u⟩:=zc false z0.symm;refine ⟨m,a,n,b,e,hs,?_⟩
             have za:AA (AA (q8 M j g p gd k c.pz d a b c.ws (b8 m n e)) (n4 M j g p gd k c.pz false d a b c.ws (b8 m n e)) (beq b.tt u1.tt)) (n4 M j g p gd k c.pz false d a b c.ws (b8 m n e)) (beq a.tt u1.tt)=true:=by
              rcases u with hd | ⟨hk,h0 | z2⟩
              . cases beq a.tt u1.tt<;>cases beq b.tt u1.tt<;>first | exact hd | exact H5 hd
              . cases h0
              . have qd:beq a.tt u1.tt=true\/beq b.tt u1.tt=true:=by
                 by_contra hnot;push Not at hnot;have zz:=cd.mp (hf ▸ (by simp:u1 ∈ [u1]));exact z1 hs (K3 hs zz.1 (fun he=>hnot.1 (beq_eq.mpr he.symm)) (fun he=>hnot.2 (beq_eq.mpr he.symm))) (by simpa using zz.2) z2
                rcases qd with ha1 | zf;rw[ha1];exact hk;rw[zf];cases beq a.tt u1.tt<;>exact hk
             cases d;exact inl ⟨t,(Bg false x hs).trans za⟩;exact inr ⟨t,(Bg true x hs).trans za⟩
            | cons u2 qb =>
             obtain ⟨m,a,n,b,e,hs,d,t,u⟩:=zc false z0.symm
             cases qb with
             | nil =>
              dsimp only;rw[Hh,r8];apply (B2 ..).2 f;refine ⟨m,a,n,b,e,hs,?_⟩
              have za:AA (AA (q8 M j g p gd k c.pz d a b c.ws (b8 m n e)) (AA (q8 M j g p gd k c.pz d a b c.ws (b8 m n e)) (n4 M j g p gd k c.pz false d a b c.ws (b8 m n e)) (beq b.tt u1.tt)) (beq a.tt u2.tt)) (AA (q8 M j g p gd k c.pz d a b c.ws (b8 m n e)) (n4 M j g p gd k c.pz false d a b c.ws (b8 m n e)) (beq b.tt u2.tt)) (beq a.tt u1.tt)=true:=by
               rcases u with hd | ⟨hk,h0 | z2⟩
               . cases beq a.tt u1.tt<;>cases beq b.tt u2.tt<;>cases beq a.tt u2.tt<;>cases beq b.tt u1.tt<;>first | exact hd | exact H5 hd
               . cases h0
               . have qa:a.tt=u1.tt/\b.tt=u2.tt:=by by_contra hnot;obtain ⟨w,hw,hv⟩:=Pk f hs (fun w=>!j5 (p^^^c5 c.ws) w) hf hnot;exact z1 hs hw (by simpa using hv) z2
                 rw[beq_eq.mpr qa.1,beq_eq.mpr qa.2];exact hk
              cases d;exact inl ⟨t,(Bh false x hs).trans za⟩;exact inr ⟨t,(Bh true x hs).trans za⟩
             | cons u3 tl3 =>
              dsimp only;rw[V6,r8];apply (B2 ..).2 f;refine ⟨m,a,n,b,e,hs,?_⟩
              have hd:q8 M j g p gd k c.pz d a b c.ws (b8 m n e)=true:=by
               rcases u with hd | ⟨_,h0 | z2⟩;exact hd;cases h0;obtain ⟨w,hw,hv⟩:=Pj f hs (fun w=>!j5 (p^^^c5 c.ws) w) hf;exact (z1 hs hw (by simpa using hv) z2).elim
              cases d;exact inl ⟨t,(O9 false x hs).trans hd⟩;exact inr ⟨t,(O9 true x hs).trans hd⟩
         . rw[r8];apply (B2 ..).2 f;obtain ⟨m,a,n,b,e,hs,d,t,u⟩:=zc true z0.symm;have hK:=u.elim H5 And.left;refine ⟨m,a,n,b,e,hs,?_⟩
           cases d;exact inl ⟨t,(E8 true false x hs (fun _=>beq_eq.mp z0)).trans hK⟩;exact inr ⟨t,(E8 true true x hs (fun _=>beq_eq.mp z0)).trans hK⟩
       . exact inr (Pg g gd c.ls c.pz k c.ws x hU)
   . dsimp only[g2];have zi:=beq_eq.mp h3;unfold W6;rw[h8,af];rcases o with hB | hU
     . left;obtain ⟨m,a,n,b,e,hs,d,s⟩:=(J7 ..).mp hB;simp only[AH] at s;rw[K1] at s;dsimp only at s;simp only[W4 (by omega:c.ws.length<=succ (succ (succ k))),ble_eq.mpr (by omega:c.ws.length<=succ (succ (succ k))),C0 (by omega:succ (succ (succ k)) < succ c.ws.length),h3,j3 (by omega:succ c.ws.length≠succ (succ (succ k))),d7,ae,↓reduceIte,ak,ai,aj,an,ao,true_and,false_and,or_false] at s;obtain ⟨t,zd,hf,zq⟩:=s
       cases z0:beq (b6 c.ws) p
       . rw[V6,r8];apply (B2 ..).2 f;refine ⟨m,a,n,b,e,hs,?_⟩
         have hD:I0 M j g p gd k c.pz d a b c.ws (b8 m n e)=true:=by
          rcases zq with ⟨zf,zw,zb,hn⟩ | ⟨_,v,_⟩ | ⟨_,v,_⟩
          . unfold I0;simp only[ah];exact ⟨⟨⟨⟨⟨zf,zd⟩,zw⟩,zb⟩,hf⟩,hn⟩
          . exfalso;have zg:a ∈ c.ws:=by rw[hs];simp
            have ze:b ∈ c.ws:=by rw[hs];simp
            have h0:b6 c.ws=p:=Am d i zg ze (by
             apply aw;intro r;rw[f5,ar,ax]
             by_cases hr:r < y.length
             . simp only[hr,decide_true];have h1:=congrArg (·.testBit r) (beq_eq.mp v);rw[K0,x8,ax,decide_eq_true hr] at h1
               have zj:(oQ (oQ (b6 (b8 m n e)) (e5 gd d a b).s0) a.s0).testBit r=true->((b6 c.ws).testBit r||(e5 gd d a b).s0.testBit r)=true:=by
                intro ht;rw[j1,hs,m4,n3,j2,m4,n3,j2];rw[j1,b8,m4,n3,m4,n3] at ht;simp only[f5,d7,ar,af] at ht ⊢;tauto
               exact zj h1
             . simp only[hr,decide_false];have zv:(b6 c.ws).testBit r=false:=by rw[j1,o5];exact List.any_eq_false.mpr fun w hw=>by change ¬ w.s0.testBit r=true;rw[n2 (i w hw)];simp[hr]
               have zs:(e5 gd d a b).s0.testBit r=false:=by
                cases d<;>simp[(i a zg).hlo,(i b ze).hlo,s5,hr]
               rw[zv,zs];rfl)
            rw[beq_eq.mpr h0] at z0;cases z0
          . exfalso;have zg:a ∈ c.ws:=by rw[hs];simp
            have ze:b ∈ c.ws:=by rw[hs];simp
            have h0:b6 c.ws=p:=Am d i zg ze (by
             apply aw;intro r;rw[f5,ar,ax]
             by_cases hr:r < y.length
             . simp only[hr,decide_true];have h1:=congrArg (·.testBit r) (beq_eq.mp v);rw[K0,x8,ax,decide_eq_true hr] at h1
               have zj:(oQ (oQ (b6 (b8 m n e)) (e5 gd d a b).s0) b.s0).testBit r=true->((b6 c.ws).testBit r||(e5 gd d a b).s0.testBit r)=true:=by
                intro ht;rw[j1,hs,m4,n3,j2,m4,n3,j2];rw[j1,b8,m4,n3,m4,n3] at ht;simp only[f5,d7,ar,af] at ht ⊢;tauto
               exact zj h1
             . simp only[hr,decide_false];have zv:(b6 c.ws).testBit r=false:=by rw[j1,o5];exact List.any_eq_false.mpr fun w hw=>by change ¬ w.s0.testBit r=true;rw[n2 (i w hw)];simp[hr]
               have zs:(e5 gd d a b).s0.testBit r=false:=by
                cases d<;>simp[(i a zg).hlo,(i b ze).hlo,s5,hr]
               rw[zv,zs];rfl)
            rw[beq_eq.mpr h0] at z0;cases z0
         cases d;exact inl ⟨t,(Ay false zi hs).trans hD⟩;exact inr ⟨t,(Ay true zi hs).trans hD⟩
       . apply (Fu zi).2 f;refine ⟨m,a,n,b,e,hs,d,t,?_⟩;unfold D3;simp only[ah,af];refine ⟨zd,?_⟩;rcases zq with ⟨zf,zw,zb,hn⟩ | ⟨zl,v,hn⟩ | ⟨zk,v,hn⟩
         . exact inl (inl ⟨⟨⟨⟨zf,(af ..).mp zw⟩,zb⟩,hf⟩,hn⟩)
         . exact inl (inr ⟨⟨⟨by rw[K0,x8] at v;exact v,zl⟩,hf⟩,hn⟩)
         . exact inr ⟨⟨⟨by rw[K0,x8] at v;exact v,zk⟩,hf⟩,hn⟩
     . exact inr (Pf g gd c.ls c.pz k c.ws i zi hU)
 . rw[h4] at o;simp only[↓reduceIte] at o;dsimp only[g2];have zn:=beq_eq.mp h4
   cases z0:beq (b6 c.ws) p;rw[<- j1,z0] at o;simp at o
   dsimp only;rw[<- j1,z0] at o;simp only[↓reduceIte] at o;rw[Fq];obtain ⟨m,a,n,b,e,hs,d,s⟩:=(J7 ..).mp o;simp only[AH] at s;obtain ⟨t,hP⟩:=(Fm d zn).mpr s;apply (B2 ..).2 f;refine ⟨m,a,n,b,e,hs,?_⟩
   cases d;exact inl ⟨t,(Bc false zn hs).trans hP⟩;exact inr ⟨t,(Bc true zn hs).trans hP⟩
lemma Ss {M zi:ℕ} {qg:ℕ->ad ℕ} {t:W (ℕ×ℕ)} {f:W (ℕ×ℕ)}
  (hp:∀ pq ∈ t,M.testBit pq.1=true/\zi.testBit pq.1=true /\
            M.testBit pq.2=true/\zi.testBit pq.2=false)
  (qk:∀ p ∈ f,p.1&&&M=p.1/\zi&&&p.1≠0/\zi&&&p.1≠p.1 /\
   1 <= p.2/\¬ k9 (f1 p.1) (g5 p.1) (zi&&&p.1) (p.2 - 1) (qg p.1))
  {k ls pz:ℕ} {zs:W ℕ} {ws:W G}
  (xb:(ws.map G.tt).Nodup) (xa:∀ w ∈ ws,e8 M t f w)
  (qt:v9 qg f (k+3) pz ws)
  (y4:t9 (f1 M) (g5 M) zi ls zs (ws.map G.tt).toFinset)
  (yp:zs.length <= k+3) (yy:ws.map G.tt≠[zi]) :
  ∃ c ∈ s7 M (2^t.length - 1) (i0 f.length) (k+2) ⟨ls,pz,ws⟩,
   ∃ zs',zs'.length <= k+2 /\
    (c.ws.map G.tt).Nodup/\(∀ w ∈ c.ws,e8 M t f w) /\
    v9 qg f (k+2) c.pz c.ws /\
    t9 (f1 M) (g5 M) zi c.ls zs' (c.ws.map G.tt).toFinset:=by
 have ys:=D0 y4
 cases zs with
 | nil =>
  obtain ⟨x,rfl,hx⟩:=T4 xb y4;exact absurd (by simp[hx]) yy
 | cons z zs' =>
  rcases y4 with ⟨s',⟨A,m,yx,qx,qs,hs,rfl⟩,qn⟩;have y:=D0 qn;have qv:z ∉ m:=fun hm=>qs (hs ▸ bx _ hm);have hle':zs'.length <= k+2:=by simp only[bh] at yp;omega
  have xp:=x6 y;rw[bw qv] at xp
  have qp:∀ l < f.length,32 <= c4 pz l :=
   (H3 f.length pz qt.1).mp (K6 qk xb xa qt ys yp)
  let z2:=2^t.length - 1;let gd:=i0 f.length
  have zj:∀ (chkT chkS:ac) (cls zh:ℕ) (g:W G),
    (g.map G.tt).Nodup->(∀ w ∈ g,e8 M t f w) ->
    (g.map G.tt).toFinset=insert z m ->
    (chkT=true->g.length=k+3)->(chkS=true->g.length=k+2) ->
    ⟨cls,zh,g⟩ ∈ z9 z2 chkT chkS cls zh g:=by
   intro chkT chkS cls zh g hnc o z1 hT hS;unfold z9;cases chkT
   . simp only[ae,↓reduceIte]
     cases chkS
     . simp
     . have hd:=As hp hnc o (z1 ▸ y) hle' (hS rfl);simp[hd,z2]
   . have h0:=E9 hp hnc o (z1 ▸ y) hle' (hT rfl);simp[h0,z2]
  rcases yx with ⟨a_tt,b_tt,yh,rfl,hz⟩ | ⟨a_tt,rfl,hz⟩
  . have x1:a_tt ∈ ws.map G.tt:=bc.mp (hs ▸ bz _ (by simp));have yg:b_tt ∈ ws.map G.tt:=bc.mp (hs ▸ bz _ (by simp));obtain ⟨wa,xj,rfl⟩:=az.mp x1;obtain ⟨wb,xi,rfl⟩:=az.mp yg;have yj:wa≠wb:=fun he=>yh (congrArg G.tt he)
    have go:∀ {d:ac} {a b:G} {l0 l1 u:W G},
      ws=l0++(a::(l1++(b::u))) ->
      (ws.map G.tt).toFinset=({a.tt,b.tt}:ad ℕ) ∪ m ->
      z ∈ f1 M a.tt b.tt ->
      (ls=0\/ls=a.tt\/ls=b.tt\/ls < z) ->
      (∀ g:W G,(g.map G.tt).Nodup->(∀ w ∈ g,e8 M t f w) ->
       (g.map G.tt).toFinset=insert z m->c6 d g=z2) ->
      ∃ c ∈ t6 M z2 gd d (k+3) ws.length ls pz ws ws [] 0,
       ∃ zs',zs'.length <= k+2 /\
        (c.ws.map G.tt).Nodup/\(∀ w ∈ c.ws,e8 M t f w) /\
        v9 qg f (k+2) c.pz c.ws /\
        t9 (f1 M) (g5 M) zi c.ls zs' (c.ws.map G.tt).toFinset:=by
     intro d a b l0 l1 u qh y0 hz' y3 yf;let r:=l0++l1++u
     have ze:ws.Perm (a::b::r):=by
      rw[qh];have a7:(l0++(a::(l1++(b::u)))).Perm (a::(l0++(l1++(b::u)))):=BV
      have o3:(l0++(l1++(b::u))).Perm (b::(l0++l1++u)):=by
       simpa[be] using (BV (l₁:=l0++l1) (a:=b) (l₂:=u))
      exact a7.trans (o3.cons a)
     have qf:((a::b::r).map G.tt).Nodup:=(ze.map G.tt).nodup_iff.mp xb;have qj:a.tt ∉ r.map G.tt:=fun hm=>(bg.mp qf).1 (ck _ hm);have xg:b.tt ∉ r.map G.tt:=(bg.mp (bg.mp qf).2).1;have qc:(r.map G.tt).Nodup:=(bg.mp (bg.mp qf).2).2;have hab':a.tt≠b.tt:=fun he=>(bg.mp qf).1 (by simp[he]);have ya:ws.length=r.length+2:=by simpa using ze.length_eq
     have zg:e8 M t f a:=xa a (ze.mem_iff.mpr (by simp));have qb:e8 M t f b:=xa b (ze.mem_iff.mpr (by simp));have qa:∀ w ∈ r,e8 M t f w:=fun w hw=>xa w (ze.mem_iff.mpr (by simp[hw]));have z0:=bk.mp hz'
     have ye:n5 M z ws=true :=
      Gw z0.2.1 z0.2.2 (fun hm=>qs (bc.mpr hm))
     have yc:l8 ls a.tt b.tt z=true:=Tl ls a.tt b.tt z y3
     have ym:∃ e:ac,z=if e then a.tt|||b.tt else a.tt&&&b.tt:=by
      simp only[bj,bl] at z0;rcases z0.1 with h | h
      . exact ⟨false,h⟩
      . exact ⟨true,h⟩
     obtain ⟨e,zv⟩:=ym;let xo:=if e then a.lo|||b.lo else a.lo&&&b.lo;let xt:=if e then a.hi|||b.hi else a.hi&&&b.hi;let x2:=xo^^^xt;let xn:=xo&&&x2;let za:=if e then a.a&&&b.a else a.a|||b.a;let zb:=if e then a.b|||b.b else a.b&&&b.b;let zc:=za|||zb;let yl:=x2^^^xn;let znc:=o6 f.length^^^zc;let nw:G:=⟨z,xo,xt,xn,x2,yl,za,zb,zc,znc⟩
     have zq:e8 M t f nw:=by
      cases e<;>simp only[↓reduceIte,ae] at zv xo xt x2 xn yl za zb zc znc nw ⊢
      . subst zv;exact Tp zg qb
      . subst zv;exact Um zg qb
     have zw:∀ v,v ∈ r.map G.tt<->v ∈ m/\v≠a.tt/\v≠b.tt:=by
      intro v
      have xf:(ws.map G.tt).toFinset=insert a.tt (insert b.tt (r.map G.tt).toFinset):=by
       ext x;simp[(ze.map G.tt).mem_iff]
      have he:v ∈ insert a.tt (insert b.tt (r.map G.tt).toFinset)<->v ∈ ({a.tt,b.tt}:ad ℕ) ∪ m:=by
       rw[<- xf,<- y0]
      simp only[bj,BF,bl,bc] at he;constructor
      . intro hv;have h1:v≠a.tt:=fun h=>qj (h ▸ hv);have h2:v≠b.tt:=fun h=>xg (h ▸ hv);rcases he.mp (inr (inr hv)) with (h | h) | hr
        . exact absurd h h1
        . exact absurd h h2
        . exact ⟨hr,h1,h2⟩
      . rintro ⟨hv,h1,h2⟩;rcases he.mpr (inr hv) with h | h | hr
        . exact absurd h h1
        . exact absurd h h2
        . exact hr
     let n:ac:=decide (a.tt ∈ m);let zt:ac:=decide (b.tt ∈ m);let zd:=(pz+(a.c&&&b.c)) - nw.c;have xc:=Oj (nw:=nw) e zg qb zv rfl hz' ze qt qp n zt;have zk:=xc.1;have zl:=xc.2.1
     have xh:∃ g zh,
       g=(match n,zt with | false,false=>nw::r | true,false=>nw::a::r | false,true=>nw::b::r | true,true=>nw::a::b::r) /\
       zh=(match n,zt with | false,false=>zd | true,false=>zd - a.c | false,true=>zd - b.c | true,true=>(zd - a.c) - b.c) /\
       (g.map G.tt).Nodup/\(∀ w ∈ g,e8 M t f w) /\
       (g.map G.tt).toFinset=insert z m/\g.length <= k+3:=by
      have zz:z ∉ r.map G.tt:=fun hm=>qv (zw z |>.mp hm).1;have qw:z≠a.tt:=fun he=>qs (y0 ▸ by simp[he])
      have xw:z≠b.tt:=fun he=>qs (y0 ▸ by simp[he])
      cases zy:n<;>cases xr:zt
      . have ha':a.tt ∉ m:=by simpa[n] using zy
        have hb':b.tt ∉ m:=by simpa[zt] using xr
        have q:((nw::r).map G.tt).Nodup:=bg.mpr ⟨zz,qc⟩
        have zn:((nw::r).map G.tt).toFinset=insert z m:=by
         ext v;simp only[cb,AQ,bj,bc,zw,nw];constructor
         . rintro (rfl | ⟨hv,_,_⟩);exact inl rfl;exact inr hv
         . rintro (rfl | hv);exact inl rfl;exact inr ⟨hv,fun h=>ha' (h ▸ hv),fun h=>hb' (h ▸ hv)⟩
        have s:(nw::r).length <= k+3:=by
         rw[<- ce G.tt,<- cc q,zn,bw qv];omega
        exact ⟨nw::r,zd,rfl,rfl,q,fun w hw=>by rcases bd.mp hw with rfl | hw;exact zq;exact qa w hw,zn,s⟩
      . have ha':a.tt ∉ m:=by simpa[n] using zy
        have hb':b.tt ∈ m:=by simpa[zt] using xr
        have q:((nw::b::r).map G.tt).Nodup :=
         bg.mpr ⟨by simp[nw,xw,zz],bg.mpr ⟨xg,qc⟩⟩
        have zn:((nw::b::r).map G.tt).toFinset=insert z m:=by
         ext v;simp only[cb,AQ,bj,bc,zw,nw];constructor
         . rintro (rfl | rfl | ⟨hv,_,_⟩);exact inl rfl;exact inr hb';exact inr hv
         . rintro (rfl | hv);exact inl rfl
           by_cases h2:v=b.tt
           . exact inr (inl h2)
           . exact inr (inr ⟨hv,fun h=>ha' (h ▸ hv),h2⟩)
        have s:(nw::b::r).length <= k+3:=by
         rw[<- ce G.tt,<- cc q,zn,bw qv];omega
        exact ⟨nw::b::r,zd - b.c,rfl,rfl,q,fun w hw=>by rcases bd.mp hw with rfl | hw;exact zq;rcases bd.mp hw with rfl | hw;exact qb;exact qa w hw,zn,s⟩
      . have ha':a.tt ∈ m:=by simpa[n] using zy
        have hb':b.tt ∉ m:=by simpa[zt] using xr
        have q:((nw::a::r).map G.tt).Nodup :=
         bg.mpr ⟨by simp[nw,qw,zz],bg.mpr ⟨qj,qc⟩⟩
        have zn:((nw::a::r).map G.tt).toFinset=insert z m:=by
         ext v;simp only[cb,AQ,bj,bc,zw,nw];constructor
         . rintro (rfl | rfl | ⟨hv,_,_⟩);exact inl rfl;exact inr ha';exact inr hv
         . rintro (rfl | hv);exact inl rfl
           by_cases h1:v=a.tt
           . exact inr (inl h1)
           . exact inr (inr ⟨hv,h1,fun h=>hb' (h ▸ hv)⟩)
        have s:(nw::a::r).length <= k+3:=by
         rw[<- ce G.tt,<- cc q,zn,bw qv];omega
        exact ⟨nw::a::r,zd - a.c,rfl,rfl,q,fun w hw=>by rcases bd.mp hw with rfl | hw;exact zq;rcases bd.mp hw with rfl | hw;exact zg;exact qa w hw,zn,s⟩
      . have ha':a.tt ∈ m:=by simpa[n] using zy
        have hb':b.tt ∈ m:=by simpa[zt] using xr
        have q:((nw::a::b::r).map G.tt).Nodup :=
         bg.mpr ⟨by simp[nw,qw,xw,zz],bg.mpr ⟨by simp[hab',qj],bg.mpr ⟨xg,qc⟩⟩⟩
        have zn:((nw::a::b::r).map G.tt).toFinset=insert z m:=by
         ext v;simp only[cb,AQ,bj,bc,zw,nw];constructor
         . rintro (rfl | rfl | rfl | ⟨hv,_,_⟩);exact inl rfl;exact inr ha';exact inr hb';exact inr hv
         . rintro (rfl | hv);exact inl rfl
           by_cases h1:v=a.tt
           . exact inr (inl h1)
           . by_cases h2:v=b.tt
             . exact inr (inr (inl h2))
             . exact inr (inr (inr ⟨hv,h1,h2⟩))
        have s:(nw::a::b::r).length <= k+3:=by
         rw[<- ce G.tt,<- cc q,zn,bw qv];omega
        exact ⟨nw::a::b::r,(zd - a.c) - b.c,rfl,rfl,q,fun w hw=>by rcases bd.mp hw with rfl | hw;exact zq;rcases bd.mp hw with rfl | hw;exact zg;rcases bd.mp hw with rfl | hw;exact qb;exact qa w hw,zn,s⟩
     obtain ⟨g,zh,zu,zo,hnc,o,z1,s⟩:=xh;have hstep_inv':v9 qg f (k+2) zh g:=by rw[zu,zo];exact zk
     have zf:zh&&&gd=gd:=K6 qk hnc o hstep_inv' (z1 ▸ y) hle'
     have qo:zd&&&gd=gd:=by
      rw[H3 f.length zd zl];intro l hl;have xm:=(H3 f.length zh hstep_inv'.1).mp zf l hl
      have hsub_le:c4 zh l <= c4 zd l:=by
       rw[zo];have zr:=q9 zg;have qm:=q9 qb
       have yi:∀ j < f.length,31 <= c4 zd j:=by
        intro j hj;have hq:c4 zd j+c4 nw.c j=c4 pz j+c4 (a.c&&&b.c) j:=(xc.2.2 j hj).2;have:=qp j hj;have:=(q9 zq).2 j hj |>.1;omega
       cases n<;>cases zt
       . exact le_refl _
       . rw[(o4 f.length zd b.c zl qm.1 (fun j hj=>by
          have:=yi j hj;have:=(qm.2 j hj).1;omega)).2 l hl];omega
       . rw[(o4 f.length zd a.c zl zr.1 (fun j hj=>by
          have:=yi j hj;have:=(zr.2 j hj).1;omega)).2 l hl];omega
       . have y1:=o4 f.length zd a.c zl zr.1 (fun j hj=>by
          have:=yi j hj;have:=(zr.2 j hj).1;omega)
         have yu:=o4 f.length (zd - a.c) b.c y1.1 qm.1 (fun j hj=>by
          rw[y1.2 j hj];have:=yi j hj;have:=(zr.2 j hj).1;have:=(qm.2 j hj).1;omega)
         rw[yu.2 l hl,y1.2 l hl];omega
      omega
     have qu:c6 d g=z2:=yf g hnc o z1
     have zp:AF (AF (AF 0 (c6 d l0)) (c6 d l1)) (c6 d u)=c6 d r:=by
      simp[r,m4,bm]
     have yk:⟨z,zh,g⟩ ∈ q1 M z2 gd d (k+3) ws.length ls pz ws a b (d7 d a) (d7 d b)
       (AF (AF 0 (c6 d l0)) (c6 d l1)) r u e:=by
      unfold q1
      have hpor':l8 ls a.tt b.tt (if e then AF a.tt b.tt else AD a.tt b.tt)=true:=by
       cases e<;>simp only[↓reduceIte,ae] at zv ⊢<;>simpa[i7,f5,<- zv] using yc
      have hfr':(if e then I5 M z ws else I2 z ws)=true:=by
       cases e<;>simp only[↓reduceIte,ae]
       . exact Oi ye
       . exact Oq ye
      have yr:∀ p ∈ f,p.1≠0:=fun p hp h0=>(qk p hp).2.1 (by rw[h0,CA])
      have y2:(if e then AJ pz (AF (AD a.b b.nc) (AD b.b a.nc))
        else AJ pz (AF (AD a.a b.nc) (AD b.a a.nc)))=zd:=by
       have h1:=Se yr zg qb qt.1 qp (fun l hl=>(qt.2 l hl).1) e;simpa[zd,nw,zc,za,zb] using h1
      have xd:AE (AD zd gd) gd=true:=beq_eq.mpr qo;simp only[hpor',y2,xd,ai,ae,↓reduceIte]
      have qi:AF (AF (AF (AF 0 (c6 d l0)) (c6 d l1)) (c6 d u)) (if d then x2 else xn) =
        d7 d nw|||c6 d r:=by
       rw[zp,f5,bn];cases d<;>rfl
      have qy:(⟨if e then AF a.tt b.tt else AD a.tt b.tt,
        if e then AF a.lo b.lo else AD a.lo b.lo,
        if e then AF a.hi b.hi else AD a.hi b.hi,
        AD (if e then AF a.lo b.lo else AD a.lo b.lo) (AI (if e then AF a.lo b.lo else AD a.lo b.lo) (if e then AF a.hi b.hi else AD a.hi b.hi)),
        AI (if e then AF a.lo b.lo else AD a.lo b.lo) (if e then AF a.hi b.hi else AD a.hi b.hi),
        AI (AI (if e then AF a.lo b.lo else AD a.lo b.lo) (if e then AF a.hi b.hi else AD a.hi b.hi)) (AD (if e then AF a.lo b.lo else AD a.lo b.lo) (AI (if e then AF a.lo b.lo else AD a.lo b.lo) (if e then AF a.hi b.hi else AD a.hi b.hi))),
        if e then AD a.a b.a else AF a.a b.a,
        if e then AF a.b b.b else AD a.b b.b,
        AF (if e then AD a.a b.a else AF a.a b.a) (if e then AF a.b b.b else AD a.b b.b),
        AI (AU gd 5) (AF (if e then AD a.a b.a else AF a.a b.a) (if e then AF a.b b.b else AD a.b b.b))⟩:G)=nw:=by
       have yt:gd>>>5=o6 f.length:=Po f.length
       cases e<;>simp only[↓reduceIte,ae] at zv ⊢<;>simp[nw,zv,xo,xt,x2,xn,yl,za,zb,zc,znc,yt]
      have yn:(if e then AF a.tt b.tt else AD a.tt b.tt)=z:=by
       cases e<;>simp[zv]
      have xu:AD (if e then AF a.lo b.lo else AD a.lo b.lo)
        (AI (if e then AF a.lo b.lo else AD a.lo b.lo) (if e then AF a.hi b.hi else AD a.hi b.hi))=nw.s0:=by
       cases e<;>rfl
      have xv:AI (AI (if e then AF a.lo b.lo else AD a.lo b.lo) (if e then AF a.hi b.hi else AD a.hi b.hi))
        (AD (if e then AF a.lo b.lo else AD a.lo b.lo) (AI (if e then AF a.lo b.lo else AD a.lo b.lo) (if e then AF a.hi b.hi else AD a.hi b.hi)))=nw.a0:=by
       cases e<;>rfl
      have xs:AF (AF (AF (AF 0 (c6 d l0)) (c6 d l1)) (c6 d u))
        (if d then AI (if e then AF a.lo b.lo else AD a.lo b.lo) (if e then AF a.hi b.hi else AD a.hi b.hi)
         else AD (if e then AF a.lo b.lo else AD a.lo b.lo) (AI (if e then AF a.lo b.lo else AD a.lo b.lo) (if e then AF a.hi b.hi else AD a.hi b.hi))) =
        d7 d nw|||c6 d r:=by
       cases e<;>simpa[xo,xt,x2,xn,i7,f5,w5] using qi
      rw[qy,yn,xs,zp,xv,xu];simp only[hfr',ai,ae,↓reduceIte,br]
      cases zy:n<;>cases xr:zt<;>simp only[zy,xr] at zu zo
      . subst zu;subst zo;left;left;left;have zm:AP (AJ ws.length 1) (k+3)=true:=ble_eq.mpr (by change ws.length - 1 <= k+3;simp at s;omega);have zx:AE (d7 d nw|||c6 d r) z2=true:=by simpa[beq_eq,j2] using qu
        have xy:(!(d&&AE ws.length (k+3))||(AE (AF (c6 d r) nw.s0) z2||AE (AF (c6 d r) nw.a0) z2))=true:=by
         cases xe:d&&AE ws.length (k+3)
         . simp
         . simp only[ai,ao];obtain ⟨rfl,yo⟩:=ag.mp xe;have hlen0':=beq_eq.mp yo;exact Gr hp hnc o (z1 ▸ y) hle' (by simp;omega)
        simp only[zm,zx,xy,di,↓reduceIte]
        exact zj false (d&&AE ws.length (k+3)) z zd (nw::r) hnc o z1 (by simp)
         (fun h=>by have qq:=beq_eq.mp (ag.mp h).2;simp;omega)
      . subst zu;subst zo;left;right;have zm:AP ws.length (k+3)=true:=ble_eq.mpr (by simp at s;omega);have qe:AE (AD (AJ zd b.c) gd) gd=true:=beq_eq.mpr zf
        have zx:AE (AF (d7 d nw|||c6 d r) (d7 d b)) z2=true:=by
         rw[beq_eq,f5,<- qu,j2,j2];apply aw;intro i;simp only[ar]
         cases (d7 d nw).testBit i<;>cases (c6 d r).testBit i<;>cases (d7 d b).testBit i<;>rfl
        have xx:(!(d&&AE (AK ws.length) (k+3))||w4 z2 (c6 d r) nw.s0 nw.a0 b.s0 b.a0)=true:=by
         cases xe:d&&AE (AK ws.length) (k+3)
         . simp
         . simp only[ai,ao];obtain ⟨rfl,qz⟩:=ag.mp xe;have hlen1':=beq_eq.mp qz;exact Gs hp hnc o (z1 ▸ y) hle' (by simp;omega)
        simp only[zm,qe,zx,xx,CD,di,↓reduceIte]
        exact zj (d&&AE ws.length (k+3)) (d&&AE (AK ws.length) (k+3)) z (zd - b.c) (nw::b::r) hnc o z1
         (fun h=>by have qq:=beq_eq.mp (ag.mp h).2;simp;omega)
         (fun h=>by have qq:=beq_eq.mp (ag.mp h).2;simp;omega)
      . subst zu;subst zo;left;left;right;have zm:AP ws.length (k+3)=true:=ble_eq.mpr (by simp at s;omega);have qe:AE (AD (AJ zd a.c) gd) gd=true:=beq_eq.mpr zf
        have zx:AE (AF (d7 d nw|||c6 d r) (d7 d a)) z2=true:=by
         rw[beq_eq,f5,<- qu,j2,j2];apply aw;intro i;simp only[ar]
         cases (d7 d nw).testBit i<;>cases (c6 d r).testBit i<;>cases (d7 d a).testBit i<;>rfl
        have xx:(!(d&&AE (AK ws.length) (k+3))||w4 z2 (c6 d r) nw.s0 nw.a0 a.s0 a.a0)=true:=by
         cases xe:d&&AE (AK ws.length) (k+3)
         . simp
         . simp only[ai,ao];obtain ⟨rfl,qz⟩:=ag.mp xe;have hlen1':=beq_eq.mp qz;exact Gs hp hnc o (z1 ▸ y) hle' (by simp;omega)
        simp only[zm,qe,zx,xx,CD,di,↓reduceIte]
        exact zj (d&&AE ws.length (k+3)) (d&&AE (AK ws.length) (k+3)) z (zd - a.c) (nw::a::r) hnc o z1
         (fun h=>by have qq:=beq_eq.mp (ag.mp h).2;simp;omega)
         (fun h=>by have qq:=beq_eq.mp (ag.mp h).2;simp;omega)
      . subst zu;subst zo;right;have zm:AP (AK ws.length) (k+3)=true:=ble_eq.mpr (by simp at s;omega);have qe:AE (AD (AJ (AJ zd a.c) b.c) gd) gd=true:=beq_eq.mpr zf;simp only[zm,qe,di,↓reduceIte]
        exact zj (d&&AE (AK ws.length) (k+3)) (d&&AE (AK (AK ws.length)) (k+3)) z ((zd - a.c) - b.c) (nw::a::b::r) hnc o z1
         (fun h=>by have qq:=beq_eq.mp (ag.mp h).2;simp;omega)
         (fun h=>by have qq:=beq_eq.mp (ag.mp h).2;simp;omega)
     have xq:⟨z,zh,g⟩ ∈ t6 M z2 gd d (k+3) ws.length ls pz ws ws [] 0:=by
      have xz:⟨z,zh,g⟩ ∈ t6 M z2 gd d (k+3) ws.length ls pz ws (l0++(a::(l1++(b::u)))) [] 0:=by
       apply Ou l0 [] 0 l1 u ⟨z,zh,g⟩;have yv:b8 (l0.reverse++[]) l1.reverse u=r:=by simp[b8,r]
       rw[yv]
       cases e
       . exact inl yk
       . exact inr yk
      rwa [<- qh] at xz
     exact ⟨⟨z,zh,g⟩,xq,zs',hle',hnc,o,hstep_inv',z1 ▸ qn⟩
    unfold s7;simp only[C2];split_ifs with xk hcut0
    . have hlen_t:ws.length=k+4:=beq_eq.mp xk
      have ql:∀ (g:W G),(g.map G.tt).Nodup->(∀ w ∈ g,e8 M t f w) ->
        (g.map G.tt).toFinset=insert z m->c6 false g=z2:=by
       intro g hnc o z1
       have hwr:ws.length <= m.card+2:=by
        rw[<- ce G.tt,<- cc xb,hs];have h1:=ci ({wa.tt,wb.tt}:ad ℕ) m;have h2:=cy wa.tt {wb.tt};simp at h2;omega
       have yq:g.length=k+3:=by
        rw[<- ce G.tt,<- cc hnc,z1,bw qv];omega
       exact E9 hp hnc o (z1 ▸ y) hle' yq
      have qd:ls=0\/ls=wa.tt\/ls=wb.tt\/ls < z:=by
       rcases qx with h0 | hm | y7
       . exact inl h0
       . simp only[bj,bl] at hm;rcases hm with h | h
         . exact inr (inl h)
         . exact inr (inr (inl h))
       . exact inr (inr (inr y7))
      obtain ⟨l0,l1,u,qh | qh⟩:=Ia xj xi yj
      . exact go qh hs hz qd ql
      . exact go qh (by rw[hs,Finset.pair_comm]) (Hq M wa.tt wb.tt ▸ hz) (by tauto) ql
    . exfalso;have h0:=E9 hp xb xa ys yp (beq_eq.mp xk);simp[h0] at hcut0
    . have qd:ls=0\/ls=wa.tt\/ls=wb.tt\/ls < z:=by
       rcases qx with h0 | hm | y7
       . exact inl h0
       . simp only[bj,bl] at hm;rcases hm with h | h
         . exact inr (inl h)
         . exact inr (inr (inl h))
       . exact inr (inr (inr y7))
      obtain ⟨l0,l1,u,qh | qh⟩:=Ia xj xi yj
      . obtain ⟨c,hc,rest_ex⟩:=go qh hs hz qd (fun _ _ o z1=>H7 hp o (z1 ▸ y));exact ⟨c,BX _ hc,rest_ex⟩
      . obtain ⟨c,hc,rest_ex⟩:=go qh (by rw[hs,Finset.pair_comm]) (Hq M wa.tt wb.tt ▸ hz) (by tauto)
         (fun _ _ o z1=>H7 hp o (z1 ▸ y))
        exact ⟨c,BX _ hc,rest_ex⟩
  . have x1:a_tt ∈ ws.map G.tt:=bc.mp (hs ▸ bz _ (by simp));obtain ⟨a,y8,rfl⟩:=az.mp x1;have z0:=bk.mp hz;have qr:z=M^^^a.tt:=bl.mp z0.1
    have y9:ws.length <= k+3:=by
     rw[<- ce G.tt,<- cc xb,hs];have:=ci ({a.tt}:ad ℕ) m;rw[cg] at this;omega
    have ye:n5 M z ws=true :=
     Gw z0.2.1 z0.2.2 (fun hm=>qs (bc.mpr hm))
    have yb:q2 ls a.tt z=true:=Ta ls a.tt z (by
     rcases qx with h0 | hm | y7
     . exact inl h0
     . exact inr (inl (bl.mp hm))
     . exact inr (inr y7))
    obtain ⟨l0,u,qh⟩:=BP y8;let r:=l0++u;have ze:ws.Perm (a::r):=by rw[qh];exact BV
    have xl:((a::r).map G.tt).Nodup:=(ze.map G.tt).nodup_iff.mp xb;have qj:a.tt ∉ r.map G.tt:=(bg.mp xl).1;have qc:(r.map G.tt).Nodup:=(bg.mp xl).2;have ya:ws.length=r.length+1:=by simpa using ze.length_eq
    have zg:e8 M t f a:=xa a y8;have qa:∀ w ∈ r,e8 M t f w:=fun w hw=>xa w (ze.mem_iff.mpr (by simp[hw]));let nw:G:=⟨z,z2^^^a.lo,z2^^^a.hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩
    have zq:e8 M t f nw:=by
     subst qr;exact Tq (fun pq h=>⟨(hp pq h).1,(hp pq h).2.2.1⟩) (fun p h=>(qk p h).1) zg
    have zw:∀ v,v ∈ r.map G.tt<->v ∈ m/\v≠a.tt:=by
     intro v
     have xf:(ws.map G.tt).toFinset=insert a.tt (r.map G.tt).toFinset:=by
      ext x;simp[(ze.map G.tt).mem_iff]
     have he:v ∈ insert a.tt (r.map G.tt).toFinset<->v ∈ ({a.tt}:ad ℕ) ∪ m:=by rw[<- xf,<- hs]
     simp only[bj,BF,bl,bc] at he;constructor
     . intro hv;have yd:v≠a.tt:=fun h=>qj (h ▸ hv);rcases he.mp (inr hv) with h1 | hr
       . exact absurd h1 yd
       . exact ⟨hr,yd⟩
     . rintro ⟨hv,yd⟩;rcases he.mpr (inr hv) with h1 | hr
       . exact absurd h1 yd
       . exact hr
    let n:ac:=decide (a.tt ∈ m);have xc:=Os (nw:=nw) (fun p h=>(qk p h).1) zg qr rfl hz ze qt qp n;have zk:=xc.1;have zl:=xc.2.1;have zz:z ∉ r.map G.tt:=fun hm=>qv (zw z |>.mp hm).1;have qw:z≠a.tt:=fun he=>qs (hs ▸ by simp[he])
    let g:=if n then nw::a::r else nw::r;let zh:=if n then (pz - a.c) - a.c else pz - a.c
    have q:(g.map G.tt).Nodup:=by
     cases zy:n<;>simp only[g,zy,↓reduceIte,ae]
     . exact bg.mpr ⟨zz,qc⟩
     . exact bg.mpr ⟨by simp[nw,qw,zz],bg.mpr ⟨qj,qc⟩⟩
    have o:∀ w ∈ g,e8 M t f w:=by
     cases zy:n<;>simp only[g,zy,↓reduceIte,ae]
     . intro w hw;rcases bd.mp hw with rfl | hw;exact zq;exact qa w hw
     . intro w hw;rcases bd.mp hw with rfl | hw;exact zq;rcases bd.mp hw with rfl | hw;exact zg;exact qa w hw
    have z1:(g.map G.tt).toFinset=insert z m:=by
     cases zy:n<;>simp only[g,zy,↓reduceIte,ae]
     . have ha':a.tt ∉ m:=by simpa[n] using zy
       ext v;simp only[cb,AQ,bj,bc,zw,nw];constructor
       . rintro (rfl | ⟨hv,_⟩);exact inl rfl;exact inr hv
       . rintro (rfl | hv);exact inl rfl;exact inr ⟨hv,fun h=>ha' (h ▸ hv)⟩
     . have ha':a.tt ∈ m:=by simpa[n] using zy
       ext v;simp only[cb,AQ,bj,bc,zw,nw];constructor
       . rintro (rfl | rfl | ⟨hv,_⟩);exact inl rfl;exact inr ha';exact inr hv
       . rintro (rfl | hv);exact inl rfl
         by_cases h1:v=a.tt
         . exact inr (inl h1)
         . exact inr (inr ⟨hv,h1⟩)
    have s:g.length <= k+3:=by
     rw[<- ce G.tt,<- cc q,z1,bw qv];omega
    have zf:zh&&&gd=gd:=K6 qk q o zk (z1 ▸ y) hle'
    have qo:(pz - a.c)&&&gd=gd:=by
     rw[H3 f.length (pz - a.c) zl];intro l hl;have xm:=(H3 f.length zh zk.1).mp zf l hl
     cases zy:n<;>simp only[zh,zy,↓reduceIte,ae] at xm
     . exact xm
     . have zr:=q9 zg
       have y1:=o4 f.length (pz - a.c) a.c zl zr.1
        (fun j hj=>by rw[(xc.2.2 j hj).2];have:=qp j hj;have:=(zr.2 j hj).1;omega)
       rw[y1.2 l hl] at xm;omega
    have qu:c6 true g=z2:=H7 hp o (z1 ▸ y)
    have zp:AF (AF 0 (c6 true l0)) (c6 true u)=c6 true r:=by
     simp[r,m4]
    have yw:⟨z,zh,g⟩ ∈ z8 M z2 gd true (k+3) ws.length ls pz ws a (AF 0 (c6 true l0)) r u:=by
     unfold z8;have hpor':q2 ls a.tt (AI M a.tt)=true:=by simpa[w5,<- qr] using yb
     have hpz0':AE (AD (AJ pz a.c) gd) gd=true:=beq_eq.mpr qo;have hfr':n5 M (AI M a.tt) ws=true:=by simpa[w5,<- qr] using ye
     simp only[hpor',ai,ae,↓reduceIte,hpz0',hfr',br]
     have qy:(⟨AI M a.tt,AI z2 a.lo,AI z2 a.hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩:G)=nw:=by
      simp[nw,qr]
     have qi:AF (AF (AF 0 (c6 true l0)) (c6 true u)) a.s1=d7 true nw|||c6 true r:=by
      rw[zp,f5,bn];rfl
     rw[qy,qi,zp,show AI M a.tt=z from qr.symm]
     cases zy:n<;>simp only[g,zh,zy,↓reduceIte,ae] at q o z1 s zf qu ⊢
     . left;have zm:AP ws.length (k+3)=true:=ble_eq.mpr y9;have zx:AE (d7 true nw|||c6 true r) z2=true:=by simpa[beq_eq,j2] using qu
       have xy:(!(true&&AE (AK ws.length) (k+3))||(AE (AF (c6 true r) a.a0) z2||AE (AF (c6 true r) a.s0) z2))=true:=by
        cases xe:AE (AK ws.length) (k+3)
        . simp
        . simp only[ak,ai,ao];have qz:=beq_eq.mp xe;simpa[nw] using Gr hp q o (z1 ▸ y) hle' (by simp;omega)
       simp only[zm,zx,xy,CD,di,↓reduceIte]
       exact zj (true&&AE ws.length (k+3)) (true&&AE (AK ws.length) (k+3)) z (pz - a.c) (nw::r) q o z1
        (fun h=>by have qq:=beq_eq.mp (ag.mp h).2;simp;omega)
        (fun h=>by have qq:=beq_eq.mp (ag.mp h).2;simp;omega)
     . right;have zm:AP (AK ws.length) (k+3)=true:=ble_eq.mpr (by simp at s;omega);have qe:AE (AD (AJ (AJ pz a.c) a.c) gd) gd=true:=beq_eq.mpr zf;simp only[zm,qe,di,↓reduceIte]
       exact zj (true&&AE (AK ws.length) (k+3)) (true&&AE (AK (AK ws.length)) (k+3)) z ((pz - a.c) - a.c) (nw::a::r) q o z1
        (fun h=>by have qq:=beq_eq.mp (ag.mp h).2;simp;omega)
        (fun h=>by have qq:=beq_eq.mp (ag.mp h).2;simp;omega)
    have y6:⟨z,zh,g⟩ ∈ u4 M z2 gd true (k+3) ws.length ls pz ws ws [] 0:=by
     have xz:⟨z,zh,g⟩ ∈ u4 M z2 gd true (k+3) ws.length ls pz ws (l0++(a::u)) [] 0:=by
      apply Qt l0 [] 0 u ⟨z,zh,g⟩;simpa[r] using yw
     rwa [<- qh] at xz
    unfold s7;simp only[C2]
    have y5:AE ws.length (k+4)=false:=by
     cases hb:AE ws.length (k+4)
     . rfl
     . have:=beq_eq.mp hb;omega
    simp only[y5,ae,↓reduceIte];exact ⟨⟨z,zh,g⟩,List.mem_append_right _ y6,zs',hle',q,o,zk,z1 ▸ qn⟩
lemma Qj {M d:ℕ} {avM_fn:ℕ->ad ℕ} {h:W (ℕ×ℕ)} {e:W (ℕ×ℕ)}
  (y:d≠0) (v:d≠M)
  (hp:∀ pq ∈ h,M.testBit pq.1=true/\d.testBit pq.1=true /\
            M.testBit pq.2=true/\d.testBit pq.2=false)
  (o:∀ p ∈ e,p.1&&&M=p.1/\d&&&p.1≠0/\d&&&p.1≠p.1 /\
   1 <= p.2/\¬ k9 (f1 p.1) (g5 p.1) (d&&&p.1) (p.2 - 1) (avM_fn p.1)) :
  ∀ (k ls pz:ℕ) (zs:W ℕ) (ws:W G),
   (ws.map G.tt).Nodup->(∀ w ∈ ws,e8 M h e w) ->
   v9 avM_fn e k pz ws ->
   t9 (f1 M) (g5 M) d ls zs (ws.map G.tt).toFinset ->
   zs.length <= k ->
   e7 M d (M^^^d) (2^h.length - 1) (i0 e.length) k ls pz ws=true:=by
 intro k;induction k with
 | zero =>
  intro ls pz zs ws g _ _ f i;have u:zs=[]:=AR (by omega);subst u;obtain ⟨x,rfl,hx⟩:=T4 g f;simp[e7,L3,hx]
 | succ k ih =>
  cases k with
  | zero =>
   intro ls pz zs ws g _ _ f i;exact Fz g (D0 f) i
  | succ k =>
   cases k with
   | zero =>
    intro ls pz zs ws g n _ f i;exact Ps g (fun w hw=>(n w hw).hsubw) y v (D0 f) i
   | succ k =>
    intro ls pz zs ws g n j f i
    have m:ws.length <= k+4:=by
     have hc:=x6 (D0 f);rw[cc g,ce] at hc;omega
    have s:∀ l < e.length,32 <= c4 pz l :=
     (H3 e.length pz j.1).mp (K6 o g n j (D0 f) i)
    apply @Qv M d h e (M^^^d) k ⟨ls,pz,ws⟩
     g n j.1 s m
    rw[af]
    by_cases hg:ws.map G.tt=[d]
    . left;simp[L3,hg]
    . right;rw[ca];obtain ⟨c,hc,zs',hle',hnc,t,r,q⟩:=Ss hp o g n j f i hg;exact ⟨c,hc,ih c.ls c.pz zs' c.ws hnc t r q hle'⟩
def B6 (tt:ℕ):W (ℕ×ℕ)->ℕ
 | []=>0
 | (m,_)::rest=>(if AE (AD tt m) 0 then 1 else 0)+64*B6 tt rest
def B7 (tt:ℕ):W (ℕ×ℕ)->ℕ
 | []=>0
 | (m,_)::rest=>(if AE (AD tt m) m then 1 else 0)+64*B7 tt rest
lemma Pa (tt:ℕ) (d:W (ℕ×ℕ)) :
  Q8 (B6 tt d) d.length (fun l=>tt&&&(d.getD l (0,0)).1=0):=by
 induction d with
 | nil=>exact ⟨by simp[B6],fun l hl=>by simp at hl⟩
 | cons p e ih =>
  unfold B6;have f:(if AE (AD tt p.1) 0 then 1 else 0) <= 1:=by split_ifs<;>decide
  refine ⟨?_,fun l hl=>?_⟩
  . simp only[bh,cp,cq];have:=ih.1;omega
  . cases l with
    | zero =>
     rw[q7];simp only[BK]
     have hm:((if AE (AD tt p.1) 0 then 1 else 0)+64*B6 tt e) % 64 =
       (if AE (AD tt p.1) 0 then 1 else 0):=by omega
     rw[hm];refine ⟨f,fun he=>?_⟩;simpa[beq_eq,i7] using he
    | succ l =>
     rw[q6]
     have hd:((if AE (AD tt p.1) 0 then 1 else 0)+64*B6 tt e)/64 =
       B6 tt e:=by omega
     rw[hd];simpa[BL] using ih.2 l (df hl)
lemma Pb (tt:ℕ) (d:W (ℕ×ℕ)) :
  Q8 (B7 tt d) d.length (fun l=>tt&&&(d.getD l (0,0)).1=(d.getD l (0,0)).1):=by
 induction d with
 | nil=>exact ⟨by simp[B7],fun l hl=>by simp at hl⟩
 | cons p e ih =>
  unfold B7;have f:(if AE (AD tt p.1) p.1 then 1 else 0) <= 1:=by split_ifs<;>decide
  refine ⟨?_,fun l hl=>?_⟩
  . simp only[bh,cp,cq];have:=ih.1;omega
  . cases l with
    | zero =>
     rw[q7];simp only[BK]
     have hm:((if AE (AD tt p.1) p.1 then 1 else 0)+64*B7 tt e) % 64 =
       (if AE (AD tt p.1) p.1 then 1 else 0):=by omega
     rw[hm];refine ⟨f,fun he=>?_⟩;simpa[beq_eq,i7] using he
    | succ l =>
     rw[q6]
     have hd:((if AE (AD tt p.1) p.1 then 1 else 0)+64*B7 tt e)/64 =
       B7 tt e:=by omega
     rw[hd];simpa[BL] using ih.2 l (df hl)
lemma Hm {M:ℕ} {h:W (ℕ×ℕ)} {d:W (ℕ×ℕ)}
  {ws:W G} (o:∀ w ∈ ws,e8 M h d w) (i:ws.length <= 63) :
  i8 ws < 64^d.length /\
  ∀ l < d.length,c4 (i8 ws) l=h9 ws l/\h9 ws l <= ws.length:=by
 induction ws with
 | nil =>
  exact ⟨Nat.pos_of_ne_zero (by positivity),fun l _=>⟨by simp[i8,h9,V4],by simp[h9]⟩⟩
 | cons w e ih =>
  have k:=o w (by simp);have m:∀ x ∈ e,e8 M h d x:=fun x hx=>o x (ck _ hx);have ⟨n,g⟩:=ih m (by simp only[bh] at i;omega);have f:=q9 k
  have j:=An d.length w.c (i8 e) f.1 n (fun l hl=>by
   have:=(f.2 l hl).1;have:=(g l hl).1;have:=(g l hl).2;simp only[bh] at i;omega)
  refine ⟨j.1,fun l hl=>?_⟩
  change c4 (w.c+i8 e) l=c4 w.c l+h9 e l /\
   c4 w.c l+h9 e l <= e.length+1
  rw[j.2 l hl,(g l hl).1];have:=(f.2 l hl).1;have:=(g l hl).2;exact ⟨rfl,by omega⟩
end Soundness
section CircP
def i5:ℕ:=36
def f8:ℕ:=68719476735
def j9:ℕ:=25126302565
lemma Sz:f8=2^i5 - 1:=by decide +kernel
lemma F3 (r:ℕ):f8.testBit r=decide (r < i5):=by
 rw[Sz,ax]
def Ib:W (Fin 6×Fin 6):=[(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,0),(1,1),(1,2),(1,3),(1,4),(1,5),(2,0),(2,1),(2,2),(2,3),(2,4),(2,5),(3,0),(3,1),(3,2),(3,3),(3,4),(3,5),(4,0),(4,1),(4,2),(4,3),(4,4),(4,5),(5,0),(5,1),(5,2),(5,3),(5,4),(5,5)]
def Uo (p:Fin 6×Fin 6):W ac:=PEqualNP.Represents.oneEach p.1 p.2
def D7:W (W ac):=Ib.map Uo
def F8:W ℕ:=[63,4032,258048,16515072,1056964608,67645734912,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040]
def N6 (M:ℕ):ad ℕ:=(F8.map (·&&&M)).toFinset.filter (fun w=>w≠0/\w≠M)
def Br (M k:ℕ):Prop:=¬ k9 (f1 M) (g5 M) (j9&&&M) k (N6 M)
def M6 (M:ℕ) (e:W (ℕ×ℕ)) (d:W (ℕ×ℕ)) (w:G):ac :=
 AE (AD w.tt M) w.tt&&!AE w.tt 0&&!AE w.tt M &&
 AE w.lo (u6 e w.tt)&&AE w.hi (u5 e w.tt) &&
 AE w.s1 (AI w.lo w.hi)&&AE w.s0 (AD w.lo w.s1) &&
 AE w.a0 (AI w.s1 w.s0) &&
 AE w.a (B6 w.tt d)&&AE w.b (B7 w.tt d) &&
 AE w.c (AF w.a w.b)&&AE w.nc (AI (o6 d.length) w.c)
def C8 (e:W (ℕ×ℕ)) (d:W (ℕ×ℕ)) (w:ℕ):G :=
 let lo:=u6 e w
 let hi:=u5 e w
 let s1:=AI lo hi
 let s0:=AD lo s1
 let a0:=AI s1 s0
 let a:=B6 w d
 let b:=B7 w d
 let c:=AF a b
 let nc:=AI (o6 d.length) c
 ⟨w,lo,hi,s0,s1,a0,a,b,c,nc⟩
def t8:W ℕ->W ℕ->W ℕ
 | [],d=>d.reverse
 | x::xs,d=>if d.contains x then t8 xs d else t8 xs (x::d)
lemma Hk {M:ℕ} {e:W (ℕ×ℕ)} {d:W (ℕ×ℕ)} {w:G}
  (h:M6 M e d w=true):e8 M e d w:=by
 unfold M6 at h;simp only[ah,cm,beq_eq,i7,f5,w5] at h;obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨f,_⟩,_⟩,hlo⟩,hhi⟩,hs1⟩,hs0⟩,ha0⟩,ha⟩,hb⟩,hc⟩,hnc⟩:=h;refine ⟨f,hlo,hhi,hs1,hs0,ha0,?_,?_,hc,hnc⟩
 . rw[ha];exact Pa w.tt d
 . rw[hb];exact Pb w.tt d
def o7 (w:W ac) (g:Gate):W ac :=
 w++[g.op.eval (g.inputs.map fun i=>w.getD i false)]
def f9 (G:W (W ac)) (i:ℕ):ℕ:=E4 (G.map fun w=>w.getD i false)
lemma Rc (G:W (W ac)) (i r:ℕ) :
  (G.map fun w=>w.getD i false).getD r false=(G.getD r []).getD i false:=by
 simp only[c2,CG];cases G[r]?<;>simp
lemma z3 (G:W (W ac)) (i r:ℕ) :
  (f9 G i).testBit r=(G.getD r []).getD i false:=by
 rw[f9,Bn,Rc]
lemma Cb {G:W (W ac)} {r:ℕ} (h:r < G.length):G.getD r [] ∈ G:=by
 simp only[c2,da h,Option.getD_some];exact cf h
lemma Ca {G:W (W ac)} {r:ℕ} (h:G.length <= r):G.getD r []=[]:=by
 simp[BS h]
lemma Re {w:W ac} {g:Gate} {i:ℕ} (hi:i≠w.length) :
  (o7 w g).getD i false=w.getD i false:=by
 simp only[o7,c2];rcases Nat.lt_or_gt_of_ne hi with h | h
 . rw[List.getElem?_append_left h]
 . rw[BS (by simp;omega),BS (by omega)]
lemma Rd {w:W ac} {g:Gate} :
  (o7 w g).getD w.length false=g.op.eval (g.inputs.map fun i=>w.getD i false):=by
 simp[o7]
lemma Hi (G:W (W ac)) (g:Gate) (r:ℕ) :
  (G.map (fun w=>o7 w g)).getD r []=if r < G.length then o7 (G.getD r []) g else []:=by
 simp only[c2,CG]
 by_cases h:r < G.length
 . simp[h]
 . simp[h]
lemma Cm {G:W (W ac)} {L:ℕ} (hl:∀ w ∈ G,w.length=L) (g:Gate) {i:ℕ}
  (hi:i≠L):f9 (G.map (fun w=>o7 w g)) i=f9 G i:=by
 apply aw;intro r;rw[z3,z3,Hi]
 by_cases h:r < G.length
 . simp only[h,↓reduceIte];rw[Re (by rw[hl _ (Cb h)];exact hi)]
 . simp only[h,↓reduceIte];rw[Ca (db h)]
lemma Sj {G:W (W ac)} {L:ℕ} (hl:∀ w ∈ G,w.length=L) {i:ℕ}
  (hi:L <= i):f9 G i=0:=by
 apply aw;intro r;rw[z3,cr]
 by_cases h:r < G.length
 . exact List.getD_eq_default _ _ (by rw[hl _ (Cb h)];exact hi)
 . rw[Ca (db h)];rfl
lemma Te {G:W (W ac)} (hN:G.length=i5) (i r:ℕ) (hr:i5 <= r) :
  (f9 G i).testBit r=false:=by
 rw[z3,Ca (by omega)];rfl
lemma Hy {x:ℕ} (hx:∀ r,i5 <= r->x.testBit r=false):x&&&f8=x:=by
 apply aw;intro r;rw[ap,F3]
 by_cases h:r < i5<;>simp[h];exact hx r (db h)
lemma Il {x:ℕ} (hx:∀ r,i5 <= r->x.testBit r=false):x|||f8=f8:=by
 apply aw;intro r;rw[ar,F3]
 by_cases h:r < i5<;>simp[h];exact hx r (db h)
def Cp (g:Gate):Prop :=
 g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)/\g.inputs.length <= 2
lemma D6 {G:W (W ac)} {L:ℕ} (hl:∀ w ∈ G,w.length=L)
  (hN:G.length=i5) (g:Gate) (z:ℕ)
  (hz:∀ r,(r < i5->z.testBit r =
    g.op.eval (g.inputs.map fun i=>(G.getD r []).getD i false)) /\
   (i5 <= r->z.testBit r=false)) :
  f9 (G.map (fun w=>o7 w g)) L=z:=by
 apply aw;intro r;rw[z3,Hi]
 by_cases h:r < G.length
 . simp only[h,↓reduceIte];have:=Rd (w:=G.getD r []) (g:=g);rw[hl _ (Cb h)] at this;rw[this,(hz r).1 (hN ▸ h)]
 . simp only[h,↓reduceIte];rw[(hz r).2 (by omega)];rfl
lemma Sm {G:W (W ac)} {L:ℕ} (hl:∀ w ∈ G,w.length=L)
  (hN:G.length=i5) (av:ad ℕ) (d:∀ i,j0 f8 av (f9 G i))
  (g:Gate) (hg:Cp g) :
  ∃ z,(j0 f8 av z\/(∃ a ∈ av,∃ b ∈ av,a≠b/\z ∈ f1 f8 a b) \/
    (∃ a ∈ av,z ∈ g5 f8 a)) /\
   f9 (G.map (fun w=>o7 w g)) L=z:=by
 obtain ⟨op,inputs⟩:=g;obtain ⟨l,n⟩:=hg;simp only[Set.mem_insert_iff,Set.mem_singleton_iff] at l;simp only at n;have hi:=Te hN;have m:∀ r,i5 <= r->f8.testBit r=false:=fun r hr=>by rw[F3];simp;omega
 have hmk':∀ r,r < i5->f8.testBit r=true:=fun r hr=>by rw[F3];simp;omega
 match inputs,n with
 | [],_ =>
  rcases l with rfl | rfl | rfl
  . refine ⟨f8,inl (inr (inl rfl)),D6 hl hN _ _ ?_⟩;intro r;exact ⟨fun hr=>by simp[hmk' r hr,GateOp.eval],m r⟩
  . refine ⟨0,inl (inl rfl),D6 hl hN _ _ ?_⟩;intro r;exact ⟨fun _=>by simp[GateOp.eval],fun _=>by simp⟩
  . refine ⟨f8,inl (inr (inl rfl)),D6 hl hN _ _ ?_⟩;intro r;exact ⟨fun hr=>by simp[hmk' r hr,GateOp.eval],m r⟩
 | [i],_ =>
  rcases l with rfl | rfl | rfl
  . refine ⟨f9 G i,inl (d i),D6 hl hN _ _ ?_⟩;intro r;exact ⟨fun _=>by simp[z3,GateOp.eval],hi i r⟩
  . refine ⟨f9 G i,inl (d i),D6 hl hN _ _ ?_⟩;intro r;exact ⟨fun _=>by simp[z3,GateOp.eval],hi i r⟩
  . refine ⟨f8^^^f9 G i,?_,D6 hl hN _ _ ?_⟩
    . rcases d i with h0 | h1 | k
      . left;right;left;simp[h0]
      . left;left;simp[h1]
      . by_cases f:f8^^^f9 G i=0
        . exact inl (inl f)
        . by_cases e:f8^^^f9 G i=f8
          . exact inl (inr (inl e))
          . exact inr (inr ⟨f9 G i,k,bk.mpr ⟨dg _,f,e⟩⟩)
    . intro r;exact ⟨fun hr=>by simp[hmk' r hr,z3,GateOp.eval],
       fun hr=>by simp[m r hr,hi i r hr]⟩
 | [i,j],_ =>
  rcases l with rfl | rfl | rfl
  . refine ⟨f9 G i&&&f9 G j,?_,D6 hl hN _ _ ?_⟩
    . by_cases f:f9 G i&&&f9 G j=0
      . exact inl (inl f)
      . by_cases e:f9 G i&&&f9 G j=f8
        . exact inl (inr (inl e))
        . rcases d i with hi0 | hi1 | p
          . simp[hi0] at f
          . left;rw[hi1,bp,Hy (hi j)];exact d j
          . rcases d j with hj0 | hj1 | o
            . simp[hj0] at f
            . left;rw[hj1,Hy (hi i)];exact d i
            . by_cases he:f9 G i=f9 G j
              . left;rw[he,co];exact d j
              . exact inr (inl ⟨_,p,_,o,he,bk.mpr ⟨by simp,f,e⟩⟩)
    . intro r;exact ⟨fun _=>by simp[z3,GateOp.eval],fun hr=>by simp[hi i r hr]⟩
  . refine ⟨f9 G i|||f9 G j,?_,D6 hl hN _ _ ?_⟩
    . by_cases f:f9 G i|||f9 G j=0
      . exact inl (inl f)
      . by_cases e:f9 G i|||f9 G j=f8
        . exact inl (inr (inl e))
        . rcases d i with hi0 | hi1 | p
          . left;rw[hi0,cx];exact d j
          . rw[hi1,bn,Il (hi j)] at e;exact absurd rfl e
          . rcases d j with hj0 | hj1 | o
            . left;rw[hj0,cw];exact d i
            . rw[hj1,Il (hi i)] at e;exact absurd rfl e
            . by_cases he:f9 G i=f9 G j
              . left;rw[he,Nat.or_self];exact d j
              . exact inr (inl ⟨_,p,_,o,he,bk.mpr ⟨by simp,f,e⟩⟩)
    . intro r;exact ⟨fun _=>by simp[z3,GateOp.eval],fun hr=>by simp[hi i r hr,hi j r hr]⟩
  . refine ⟨f8^^^f9 G i,?_,D6 hl hN _ _ ?_⟩
    . rcases d i with h0 | h1 | k
      . left;right;left;simp[h0]
      . left;left;simp[h1]
      . by_cases f:f8^^^f9 G i=0
        . exact inl (inl f)
        . by_cases e:f8^^^f9 G i=f8
          . exact inl (inr (inl e))
          . exact inr (inr ⟨f9 G i,k,bk.mpr ⟨dg _,f,e⟩⟩)
    . intro r;exact ⟨fun hr=>by simp[hmk' r hr,z3,GateOp.eval],
       fun hr=>by simp[m r hr,hi i r hr]⟩
 | _::_::_::_,h=>simp at h
def R1 (d6:W Gate) (G:W (W ac)):W (W ac) :=
 d6.foldl (fun G g=>G.map (fun w=>o7 w g)) G
lemma Sr (d6:W Gate) :
  ∀ G,R1 d6 G=G.map (fun w=>d6.foldl o7 w):=by
 induction d6 with
 | nil=>intro G;simp[R1]
 | cons g d6 ih=>intro G;show R1 d6 (G.map (fun w=>o7 w g))=_;rw[ih,List.map_map];rfl
lemma Tc (tgt:ℕ) (d6:W Gate) (hg:∀ g ∈ d6,Cp g)
  (j:tgt≠0) (h:tgt≠f8) :
  ∀ (L:ℕ) (G:W (W ac)) (av:ad ℕ),(∀ w ∈ G,w.length=L)->G.length=i5 ->
   (∀ i,j0 f8 av (f9 G i))->∀ o,f9 (R1 d6 G) o=tgt ->
   k9 (f1 f8) (g5 f8) tgt d6.length av:=by
 induction d6 with
 | nil =>
  intro L G av _ _ d o ho;rcases (ho ▸ d o) with h0 | h1 | hmem
  . exact absurd h0 j
  . exact absurd h1 h
  . exact hmem
 | cons g d6 ih =>
  intro L G av hl hN d o ho;obtain ⟨z,hz,e⟩:=Sm hl hN av d g (hg g (by simp))
  have hl':∀ w ∈ G.map (fun w=>o7 w g),w.length=L+1:=by
   intro w hw;obtain ⟨w0,f,rfl⟩:=az.mp hw;simp[o7,hl w0 f]
  have hN':(G.map (fun w=>o7 w g)).length=i5:=by simp[hN]
  rw[bh];rcases hz with hin | ⟨a,ha,b,hb,k,hz⟩ | ⟨a,ha,hz⟩
  . have hinv':∀ i,j0 f8 av (f9 (G.map (fun w=>o7 w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw[e];exact hin
     . rw[Cm hl g hi];exact d i
    exact inl (ih (fun g hg'=>hg g (ck _ hg')) (L+1) _ av hl' hN' hinv' o ho)
  . have hinv':∀ i,j0 f8 (insert z av) (f9 (G.map (fun w=>o7 w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw[e];exact inr (inr (cj _ _))
     . rw[Cm hl g hi];rcases d i with h0 | h1 | hm
       . exact inl h0
       . exact inr (inl h1)
       . exact inr (inr (c0 hm))
    exact inr (inl ⟨a,ha,b,hb,k,z,hz,
     ih (fun g hg'=>hg g (ck _ hg')) (L+1) _ (insert z av) hl' hN' hinv' o ho⟩)
  . have hinv':∀ i,j0 f8 (insert z av) (f9 (G.map (fun w=>o7 w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw[e];exact inr (inr (cj _ _))
     . rw[Cm hl g hi];rcases d i with h0 | h1 | hm
       . exact inl h0
       . exact inr (inl h1)
       . exact inr (inr (c0 hm))
    exact inr (inr ⟨a,ha,z,hz,
     ih (fun g hg'=>hg g (ck _ hg')) (L+1) _ (insert z av) hl' hN' hinv' o ho⟩)
lemma Un:D7.length=i5:=by decide +kernel
lemma Io:∀ w ∈ D7,w.length=12:=by decide +kernel
lemma Tg:(AV 12).all (fun i =>
 let x:=f9 D7 i
 AE x 0||AE x f8||(F8.map (fun u=>AD u f8)).contains x)=true:=by decide +kernel
def x9 (i j w:Nat):Nat :=
 if w.testBit i=w.testBit j then w else w^^^((2^i)|||(2^j))
lemma Pu (i j w k:Nat) :
  (x9 i j w).testBit k=w.testBit (Equiv.swap i j k):=by
 by_cases eqij:i=j
 . subst j;simp[x9]
 by_cases ki:k=i
 . subst k;simp only[Equiv.swap_apply_left]
   by_cases h:w.testBit i=w.testBit j
   . simpa only[x9,ite_eq_left h] using h
   . simp only[x9,ite_eq_right h,ay,ar,
      Nat.testBit_two_pow_self,an]
     cases a:w.testBit i<;>cases b:w.testBit j<;>simp_all
 by_cases kj:k=j
 . subst k;simp only[Equiv.swap_apply_right]
   by_cases h:w.testBit i=w.testBit j
   . simpa only[x9,ite_eq_left h] using h.symm
   . simp only[x9,ite_eq_right h,ay,ar,
      Nat.testBit_two_pow_self,CD]
     cases a:w.testBit i<;>cases b:w.testBit j<;>simp_all
 . rw[Equiv.swap_apply_of_ne_of_ne ki kj];unfold x9
   split
   . rfl
   . simp[Nat.testBit_two_pow_of_ne (Ne.symm ki),
      Nat.testBit_two_pow_of_ne (Ne.symm kj)]
def i9:W (Nat×Nat)->Nat->Nat
 | [],w=>w
 | (i,j)::xs,w=>x9 i j (i9 xs w)
def Bf:W (Nat×Nat)->Equiv.Perm Nat
 | []=>Equiv.refl _
 | (i,j)::xs=>(Equiv.swap i j).trans (Bf xs)
lemma O8 (xs:W (Nat×Nat)) (w k:Nat) :
  (i9 xs w).testBit k=w.testBit (Bf xs k):=by
 induction xs generalizing k with
 | nil=>rfl
 | cons p tail ih =>
  rcases p with ⟨i,j⟩;exact (Pu i j _ k).trans (ih _)
lemma Pq (xs:W (Nat×Nat)):Function.Injective (i9 xs):=by
 intro x y eq;apply aw;intro k;obtain ⟨j,rfl⟩:=(Bf xs).surjective k;simpa only[O8] using congrArg (fun z:Nat=>z.testBit j) eq
lemma Pp (xs:W (Nat×Nat)) (a b:Nat) :
  i9 xs (a&&&b)=i9 xs a&&&i9 xs b:=by
 apply aw;intro j;simp only[O8,ap]
lemma Qa (xs:W (Nat×Nat)) (a b:Nat) :
  i9 xs (a|||b)=i9 xs a|||i9 xs b:=by
 apply aw;intro j;simp only[O8,ar]
lemma Pr (xs:W (Nat×Nat)) (a b:Nat) :
  i9 xs (a^^^b)=i9 xs a^^^i9 xs b:=by
 apply aw;intro j;simp only[O8,ay]
lemma Pc (xs:W (Nat×Nat)):i9 xs 0=0:=by
 apply aw;intro j;simp[O8]
lemma Ap (xs:W (Nat×Nat)) (m g:Nat) (k:Nat) (s:ad Nat) :
  k9 (f1 m) (g5 m) g k s ->
  k9 (f1 (i9 xs m)) (g5 (i9 xs m))
   (i9 xs g) k (s.image (i9 xs)):=by
 let f:=i9 xs;have fi:Function.Injective f:=Pq xs;have z0:f 0=0:=Pc xs
 have proper {x:Nat} (hn:x≠0/\x≠m):f x≠0/\f x≠f m :=
  ⟨fun eq=>hn.1 (fi (eq.trans z0.symm)),fun eq=>hn.2 (fi eq)⟩
 induction k generalizing s with
 | zero =>
  intro h;exact BB f h
 | succ k ih =>
  rintro (i | ⟨a,ha,b,hb,ne,z,hz,d⟩ | ⟨a,ha,z,hz,d⟩)
  . exact inl (ih s i)
  . obtain ⟨member,pr⟩:=bk.mp hz
    refine inr (inl ⟨f a,BB f ha,f b,BB f hb,
     fun e=>ne (fi e),f z,bk.mpr ⟨?_,proper pr⟩,?_⟩)
    . rcases bj.mp member with rfl | h
      . exact bj.mpr (inl (Pp xs a b))
      . rcases bl.mp h with rfl;exact bj.mpr (inr (bl.mpr (Qa xs a b)))
    . simpa only[Finset.image_insert] using ih _ d
  . obtain ⟨member,pr⟩:=bk.mp hz
    refine inr (inr ⟨f a,BB f ha,f z,bk.mpr
     ⟨?_,proper pr⟩,?_⟩)
    . rcases bl.mp member with rfl;exact bl.mpr (Pr xs m a)
    . simpa only[Finset.image_insert] using ih _ d
def i2 (M:ℕ) (A:W ℕ):ad ℕ:=(A.map (·&&&M)).toFinset.filter (fun w=>w≠0/\w≠M)
def b9 (M:ℕ) (A:W ℕ) (k:ℕ):Prop :=
 ¬ k9 (f1 M) (g5 M) (j9&&&M) k (i2 M A)
def M1:W ℕ->ℕ->W ℕ
 | [],_=>[]
 | x::xs,am=>if am % 2=1 then x::M1 xs (am/2) else M1 xs (am/2)
def c8 (am:ℕ):W ℕ:=M1 F8 am
lemma Pt {M k:ℕ} (h:b9 M F8 k):Br M k:=h
lemma Sw {M:ℕ} {A A':W ℕ} (h:∀ a ∈ A,a ∈ A'):i2 M A ⊆ i2 M A':=by
 intro x hx;simp only[i2,bk,bc,az] at hx ⊢;obtain ⟨⟨a,ha,rfl⟩,h0,h1⟩:=hx;exact ⟨⟨a,h a ha,rfl⟩,h0,h1⟩
lemma On {M k:ℕ} {A A':W ℕ} (h:∀ a ∈ A,a ∈ A')
  (h':b9 M A' k):b9 M A k :=
 fun hb=>h' (r9 hb (Sw h))
lemma H2 {M k:ℕ} {A A':W ℕ} (h:A.all (fun a=>A'.contains a)=true)
  (h':b9 M A' k):b9 M A k :=
 On (fun a ha=>bv.mp (bu.mp h a ha)) h'
lemma Rx (L:W ℕ):∀ (am a:ℕ),a ∈ M1 L am->a ∈ L:=by
 induction L with
 | nil=>intro am a ha;simp[M1] at ha
 | cons x xs ih =>
  intro am a ha;simp only[M1] at ha;split_ifs at ha
  . rcases bd.mp ha with rfl | h'
    . exact bd.mpr (inl rfl)
    . exact bd.mpr (inr (ih _ _ h'))
  . exact bd.mpr (inr (ih _ _ ha))
def Y (M:ℕ) (A:W ℕ) (K:ℕ) (d:W ℕ):Prop :=
 ∀ (zs:W ℕ) (S:ad ℕ),zs.length <= K->S ⊆ i2 M A->(∀ r ∈ d,r&&&M ∈ S) ->
  ¬ t9 (f1 M) (g5 M) (j9&&&M) 0 zs S
lemma d4 {M K:ℕ} {A:W ℕ} (h:Y M A K []) :
  b9 M A K:=by
 intro hb;obtain ⟨zs,e,S,hS,d⟩:=Qi hb;exact h zs S e hS (fun _ hr=>nomatch hr) d
lemma Go (w:ℕ) {M K:ℕ} {A A' f:W ℕ}
  (hA:A.all (fun a=>a==w||A'.contains a)=true)
  (h1:Y M A' K f) (h2:Y M A K (w::f)):Y M A K f:=by
 intro zs S h hS d e
 by_cases hw:w&&&M ∈ S
 . refine h2 zs S h hS ?_ e;intro r hr;rcases bd.mp hr with rfl | hr'
   . exact hw
   . exact d r hr'
 . refine h1 zs S h ?_ d e;intro x hx;have g:=hS hx;simp only[i2,bk,bc,az] at g ⊢;obtain ⟨⟨a,ha,rfl⟩,h0,h1'⟩:=g;refine ⟨⟨a,?_,rfl⟩,h0,h1'⟩;have hb:=bu.mp hA a ha;simp only[af,beq_iff_eq,bv] at hb;rcases hb with rfl | hmem
   . exact absurd hx hw
   . exact hmem
def n6 (M:ℕ) (d:W ℕ) (l:W G):ac :=
 d.all (fun r=>(l.map G.tt).contains (AD r M))
def j4 (M d:ℕ) (f:W (ℕ×ℕ)) (A:W ℕ):W G :=
 let e:=w3 M d (AV i5)
 let raw:=(A.map (fun x=>AD x M)).filter (fun y=>!AE y 0&&!AE y M)
 (t8 raw []).map (C8 e f)
def B5 (M d h k i j K:ℕ) (e:W (ℕ×ℕ)) (f:W G)
  (A:W ℕ):ac :=
 let g:=w3 M d (AV i5)
 AE (AD M f8) M &&
 AE d (AD j9 M)&&!AE d 0&&!AE d M &&
 AE h (AI M d) &&
 AE k (2^g.length - 1) &&
 AE i (i0 e.length) &&
 AE j (l6 K e) &&
 AP K 18 &&
 e.all (fun p=>AE (AD p.1 M) p.1 &&
  !AE (AD j9 p.1) 0&&!AE (AD j9 p.1) p.1 &&
  AP 1 p.2&&AP p.2 (13+K)) &&
 decide (f.map G.tt).Nodup &&
 f.all (M6 M g e) &&
 A.all (fun x=>let y:=AD x M;AE y 0||AE y M||(f.map G.tt).contains y) &&
 f.all (fun w=>(A.map (fun x=>AD x M)).contains w.tt)
lemma Ba {M d ze zn i f K:ℕ} {e:W (ℕ×ℕ)} {z1:W G}
  {A req:W ℕ}
  (zy:B5 M d ze zn i f K e z1 A=true)
  (hL:∀ p ∈ e,b9 p.1 A (p.2 - 1))
  (qg:((z1.sublists.filter (fun l=>n6 M req l&&m8 zn i f K l)).map
   (fun l=>(⟨0,AJ f (i8 l),l⟩:i3))).all
   (fun s=>!e7 M d ze zn i K s.ls s.pz s.ws)=true) :
  Y M A K req:=by
 unfold B5 at zy
 simp only[ah,cm,beq_eq,ble_eq,i7,w5,
  decide_eq_true_eq,bu,af,bv] at zy
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨zl,t⟩,ql⟩,qk⟩,qc⟩,zv⟩,zk⟩,qe⟩,hK13⟩,zm⟩,
  zp⟩,zo⟩,zh⟩,zg⟩:=zy
 have qv:d≠0:=fun he=>by simp[he] at ql
 have qu:d≠M:=fun he=>by simp[he] at qk
 let o:=w3 M d (AV i5)
 have m:∀ pq ∈ o,M.testBit pq.1=true/\d.testBit pq.1=true /\
   M.testBit pq.2=true/\d.testBit pq.2=false:=Ha M d (AV i5)
 have v:∀ p ∈ e,p.1&&&M=p.1/\d&&&p.1≠0/\d&&&p.1≠p.1 /\
   1 <= p.2/\¬ k9 (f1 p.1) (g5 p.1) (d&&&p.1) (p.2 - 1) (i2 p.1 A):=by
  intro p hp;obtain ⟨⟨⟨⟨zi,qt⟩,qs⟩,qn⟩,_⟩:=zm p hp
  have zb:d&&&p.1=j9&&&p.1:=by
   rw[t,bo,bp M p.1,zi]
  refine ⟨zi,?_,?_,qn,?_⟩
  . rw[zb];intro he;simp[he] at qt
  . rw[zb];intro he;simp[he] at qs
  . rw[zb];exact hL p hp
 have z0:∀ p ∈ e,1 <= p.2/\p.2 <= 13+K:=by
  intro p hp;have hc:=zm p hp;exact ⟨hc.1.2,hc.2⟩
 intro zs S z qf qw qh;rw[<- t] at qh;let l:=z1.filter (fun w=>decide (w.tt ∈ S));have qd:l ∈ z1.sublists:=List.mem_sublists.mpr BN
 have z2:(l.map G.tt).Nodup:=by
  have qm:(l.map G.tt).Sublist (z1.map G.tt):=List.Sublist.map G.tt BN;exact zp.sublist qm
 have k:∀ w ∈ l,e8 M o e w:=fun w hw =>
  Hk (zo w (cd.mp hw).1)
 have zx:(l.map G.tt).toFinset=S:=by
  ext x;simp only[l,bc,az,cd,decide_eq_true_eq];constructor
  . rintro ⟨w,⟨_,xc⟩,rfl⟩;exact xc
  . intro qr;have zq:=qf qr;simp only[i2,bk,bc,az] at zq;rcases zq with ⟨⟨u,zf,rfl⟩,xa,x2⟩;rcases zh u zf with (h0 | h1) | y
    . exact absurd h0 xa
    . exact absurd h1 x2
    . obtain ⟨w,qi,zr⟩:=az.mp y;exact ⟨w,⟨qi,zr.symm ▸ qr⟩,zr⟩
 have hpor':t9 (f1 M) (g5 M) d 0 zs (l.map G.tt).toFinset:=zx ▸ qh;have htr':=D0 hpor'
 have zz:l.length <= K+1:=by
  have:=x6 htr';rw[cc z2,ce] at this;omega
 have qq:=Fs K e (by omega)
  (fun p hp=>⟨(z0 p hp).1,by have:=(z0 p hp).2;omega⟩)
 have zu:=Hm k (by omega)
 have zc:=o4 e.length (l6 K e) (i8 l) qq.1 zu.1 (fun j g=>by
  have y:e.getD j (0,0) ∈ e:=by
   rw[c2,da g];exact cf g
  have:=z0 _ y;rw[qq.2 j g,(zu.2 j g).1];have:=(zu.2 j g).2;omega)
 have zj:v9 (fun M'=>i2 M' A) e K (f - i8 l) l:=by
  rw[qe];refine ⟨zc.1,fun j g=>?_⟩
  have y:e.getD j (0,0) ∈ e:=by
   rw[c2,da g];exact cf g
  have xl:=v _ y;have hlb:=z0 _ y;rw[zc.2 j g,qq.2 j g,(zu.2 j g).1];have hsl:=(zu.2 j g).2;refine ⟨by omega,0,i2 (e.getD j (0,0)).1 A,dh _,?_,by omega⟩;intro w hw;have zt:w ∈ z1:=(cd.mp hw).1;obtain ⟨u,zf,qj⟩:=az.mp (zg w zt)
  have xb:w.tt&&&(e.getD j (0,0)).1=u&&&(e.getD j (0,0)).1:=by
   rw[<- qj,bo,bp M _,xl.1]
  rw[xb]
  by_cases h0:u&&&(e.getD j (0,0)).1=0
  . exact inl h0
  . by_cases h1:u&&&(e.getD j (0,0)).1=(e.getD j (0,0)).1
    . exact inr (inl h1)
    . exact inr (inr (bk.mpr ⟨bc.mpr (az.mpr ⟨u,zf,rfl⟩),h0,h1⟩))
 have qp:(f - i8 l)&&&i=i:=by
  rw[zk];exact K6 (avM_fn:=fun M'=>i2 M' A) v z2 k zj htr' z
 have xk:l.isEmpty=false:=by
  cases hl:l
  . exfalso;have h1:=H7 m k htr';rw[hl,F7] at h1
    have qb:0 < o.length:=by
     have qy:∃ b < i5,M.testBit b=true/\d.testBit b=true:=by
      by_contra zd;push Not at zd;apply qv;apply aw;intro b;rw[cr]
      by_cases hb':b < i5
      . by_cases za:M.testBit b=true
        . exact dj.mpr (zd b hb' za)
        . have qo:M.testBit b=false:=dj.mpr za;rw[t,ap,qo,bt]
      . have za:M.testBit b=false:=by
         have:=congrArg (fun n=>n.testBit b) zl;rw[ap,F3] at this;simp[hb'] at this;exact this
        rw[t,ap,za,bt]
     have qz:∃ b < i5,M.testBit b=true/\d.testBit b=false:=by
      by_contra zd;push Not at zd;apply qu;apply aw;intro b
      by_cases hb':b < i5
      . by_cases za:M.testBit b=true
        . have xd:d.testBit b=true:=by
           cases h:d.testBit b
           . exact absurd h (zd b hb' za)
           . rfl
          rw[xd,za]
        . have qo:M.testBit b=false:=dj.mpr za;rw[t,ap,qo,bt]
      . have za:M.testBit b=false:=by
         have:=congrArg (fun n=>n.testBit b) zl;rw[ap,F3] at this;simp[hb'] at this;exact this
        rw[t,ap,za,bt]
     obtain ⟨p,qn,xi,xh⟩:=qy;obtain ⟨q,xg,xf,xe⟩:=qz
     have y:(p,q) ∈ o:=by
      simp only[o,Ax,P5,BI,az,cd,List.mem_range,
       ah,cm]
      exact ⟨p,⟨qn,xi,xh⟩,q,⟨xg,xf,xe⟩,rfl⟩
     exact List.length_pos_of_mem y
    have hpow:1 < 2^o.length:=Nat.one_lt_pow (Nat.ne_of_gt qb) (by decide);omega
  . rfl
 have xj:m8 zn i f K l=true:=by
  unfold m8;simp only[xk,aj,ak,ah,ble_eq,beq_eq,i7];refine ⟨⟨⟨zz,qp⟩,?_⟩,?_⟩
  . rw[zv]
    cases x1:AE l.length (K+1)
    . simp only[aj];exact H7 m k htr'
    . simp only[ai];exact E9 m z2 k htr' z (beq_eq.mp x1)
  . split_ifs with h
    . rw[zv];exact As m z2 k htr' z h
    . rfl
 have qa:n6 M req l=true:=by
  simp only[n6,bu,i7,bv];intro r hr;have qx:=qw r hr;rw[<- zx] at qx;exact bc.mp qx
 have zw:l ∈ z1.sublists.filter (fun l=>n6 M req l&&m8 zn i f K l) :=
  cd.mpr ⟨qd,by simp[qa,xj]⟩
 have h1:=Qj (avM_fn:=fun M'=>i2 M' A) qv qu m v K 0
  (f - i8 l) zs l z2 k zj hpor' z
 rw[<- qc,<- zv,<- zk] at h1;have h2:=bu.mp qg ⟨0,AJ f (i8 l),l⟩ (az.mpr ⟨l,zw,rfl⟩);change !e7 M d ze zn i K 0 (f - i8 l) l=true at h2;rw[h1] at h2;exact BW h2
lemma Pl (M:ℕ) (p:W G->ac) (L:W (W G)) :
  L.filter (fun l=>n6 M [] l&&p l)=L.filter p:=by
 have h:(fun l=>n6 M [] l&&p l)=p:=by
  funext l;simp[n6]
 rw[h]
lemma Qu {M f g k d e K:ℕ} {h:W (ℕ×ℕ)} {j:W G}
  {A:W ℕ}
  (m:B5 M f g k d e K h j A=true)
  (hL:∀ p ∈ h,b9 p.1 A (p.2 - 1))
  (i:((j.sublists.filter (m8 k d e K)).map
   (fun l=>(⟨0,AJ e (i8 l),l⟩:i3))).all
   (fun s=>!e7 M f g k d K s.ls s.pz s.ws)=true) :
  b9 M A K:=by
 refine d4 (Ba (req:=[]) m hL ?_);rw[Pl];exact i
lemma Su (xs:W (ℕ×ℕ)) {M M' k:ℕ} {A A':W ℕ}
  (hM:i9 xs M=M')
  (hT:i9 xs (j9&&&M)=j9&&&M')
  (hA:(i2 M A).image (i9 xs)=i2 M' A')
  (h:b9 M' A' k):b9 M A k:=by
 intro hb;have hb':=Ap xs M (j9&&&M) k (i2 M A) hb;rw[hM,hT,hA] at hb';exact h hb'
def o9 (M d g j h i K:ℕ) (e:W (ℕ×ℕ)):ac :=
 let f:=w3 M d (AV i5)
 AE (AD M f8) M &&
 AE d (AD j9 M)&&!AE d 0&&!AE d M &&
 AE g (AI M d) &&
 AE j (2^f.length - 1) &&
 AE h (i0 e.length) &&
 AE i (l6 K e) &&
 AP K 18 &&
 e.all (fun p=>AE (AD p.1 M) p.1 &&
  !AE (AD j9 p.1) 0&&!AE (AD j9 p.1) p.1 &&
  AP 1 p.2&&AP p.2 (13+K))
lemma Qe (M d g j h i K:ℕ) (f:W (ℕ×ℕ)) (e:W G)
  (A:W ℕ) :
  B5 M d g j h i K f e A =
   (o9 M d g j h i K f &&
   decide (e.map G.tt).Nodup &&
   e.all (M6 M (w3 M d (AV i5)) f) &&
   A.all (fun x=>let y:=AD x M;AE y 0||AE y M||(e.map G.tt).contains y) &&
   e.all (fun w=>(A.map (fun x=>AD x M)).contains w.tt)):=rfl
lemma Hc:∀ (xs d:W ℕ) (y:ℕ),y ∈ t8 xs d<->y ∈ xs\/y ∈ d:=by
 intro xs
 induction xs with
 | nil=>intro d y;simp[t8]
 | cons x xs ih =>
  intro d y
  by_cases hc:d.contains x=true
  . have hx:x ∈ d:=bv.mp hc;rw[t8,ite_eq_left hc,ih,bd];constructor
    . rintro (h | h)
      . exact inl (inr h)
      . exact inr h
    . rintro ((rfl | h) | h)
      . exact inr hx
      . exact inl h
      . exact inr h
  . rw[t8,ite_eq_right hc,ih,bd,bd];tauto
lemma Qf:∀ (xs d:W ℕ),d.Nodup->(t8 xs d).Nodup:=by
 intro xs
 induction xs with
 | nil=>intro d h;rw[t8];exact List.nodup_reverse.mpr h
 | cons x xs ih =>
  intro d h
  by_cases hc:d.contains x=true
  . rw[t8,ite_eq_left hc];exact ih d h
  . rw[t8,ite_eq_right hc];exact ih _ (bg.mpr ⟨fun hx=>hc (bv.mpr hx),h⟩)
lemma Iq (d e:W (ℕ×ℕ)) (w:ℕ):(C8 d e w).tt=w:=by simp[C8]
lemma Sp (d e:W (ℕ×ℕ)) :
  ∀ L:W ℕ,(L.map (C8 d e)).map G.tt=L:=by
 intro L
 induction L with
 | nil=>rfl
 | cons x L ih=>simp only[cb,ih,Iq]
lemma Hl (M d:ℕ) (e:W (ℕ×ℕ)) (A:W ℕ) :
  (j4 M d e A).map G.tt =
   t8 ((A.map (fun x=>AD x M)).filter (fun y=>!AE y 0&&!AE y M)) [] :=
 Sp _ _ _
lemma Sk {M:ℕ} {d e:W (ℕ×ℕ)} {y:ℕ} (hy:AD y M=y)
  (h0:AE y 0=false) (h1:AE y M=false) :
  M6 M d e (C8 d e y)=true:=by
 unfold M6 C8;simp only[hy,h0,h1,aj,Nat.beq_refl,CK]
lemma Hj {M d:ℕ} {e:W (ℕ×ℕ)} {A:W ℕ} {w:G}
  (hw:w ∈ j4 M d e A) :
  ∃ x ∈ A,w=C8 (w3 M d (AV i5)) e (AD x M) /\
   AE (AD x M) 0=false/\AE (AD x M) M=false:=by
 simp only[j4,az] at hw;obtain ⟨y,hy,rfl⟩:=hw;have h:=(Hc _ [] y).mp hy
 simp only[List.not_mem_nil,or_false,cd,az,ah,
  cm] at h
 obtain ⟨⟨x,hx,rfl⟩,h0,h1⟩:=h;exact ⟨x,hx,rfl,h0,h1⟩
lemma T8 {M d f j g i K:ℕ} {e:W (ℕ×ℕ)} {A:W ℕ}
  (h:o9 M d f j g i K e=true) :
  B5 M d f j g i K e (j4 M d e A) A=true:=by
 rw[Qe,h,ak];simp only[ah,decide_eq_true_eq,bu];refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩
 . rw[Hl];exact Qf _ _ List.nodup_nil
 . intro w hw;obtain ⟨x,_,rfl,h0,h1⟩:=Hj hw;exact Sk (by rw[i7,i7,bo,co]) h0 h1
 . intro x hx
   show (AE (AD x M) 0||AE (AD x M) M ||
    ((j4 M d e A).map G.tt).contains (AD x M))=true
   rw[Hl]
   cases h0:AE (AD x M) 0
   . cases h1:AE (AD x M) M
     . simp only[ao];apply bv.mpr;apply (Hc _ _ _).mpr;left;simp only[cd,az,ah,cm];exact ⟨⟨x,hx,rfl⟩,h0,h1⟩
     . simp
   . simp
 . intro w hw;obtain ⟨x,hx,rfl,_,_⟩:=Hj hw;exact bv.mpr (az.mpr ⟨x,hx,(Iq _ _ _).symm⟩)
lemma Ql {M d h j f g K:ℕ} {e:W (ℕ×ℕ)} {A:W ℕ}
  (k:o9 M d h j f g K e=true)
  (hL:∀ p ∈ e,b9 p.1 A (p.2 - 1))
  (i:(((j4 M d e A).sublists.filter (m8 j f g K)).map
   (fun l=>(⟨0,AJ g (i8 l),l⟩:i3))).all
   (fun s=>!e7 M d h j f K s.ls s.pz s.ws)=true) :
  b9 M A K :=
 Qu (T8 k) hL i
def v4 (M:ℕ) (e:W ℕ):W G->W (W G)
 | []=>[[]]
 | w::ws =>
  let d:=v4 M e ws
  if e.any (fun r=>AD r M==w.tt) then
   d.map (w::·)
  else
   d++d.map (w::·)
lemma Om {M:ℕ} {g:W ℕ} {I l:W G}
  (k:List.Sublist l I) (e:(I.map G.tt).Nodup)
  (f:∀ r ∈ g,AD r M ∈ I.map G.tt->AD r M ∈ l.map G.tt) :
  l ∈ v4 M g I:=by
 induction k with
 | slnil=>simp[v4]
 | @cons l ws w hsub' ih =>
  simp only[cb,bg] at e
  have j:g.any (fun r=>AD r M==w.tt)=false:=by
   rw[CJ];intro r hr o;have n:AD r M=w.tt:=beq_iff_eq.mp o;have d:w.tt ∈ l.map G.tt:=n ▸ f r hr (by rw[n];exact List.mem_cons_self);exact e.1 ((hsub'.map G.tt).subset d)
  simp only[v4,j,ae,↓reduceIte];exact BX _ (ih e.2 (fun r hr i=>f r hr (ck _ i)))
 | @cons_cons l ws w hsub' ih =>
  simp only[cb,bg] at e
  have m:l ∈ v4 M g ws:=ih e.2 (fun r hr i=>by
   have p:AD r M≠w.tt:=fun h=>e.1 (h ▸ i);have d:=f r hr (ck _ i);simp only[cb,bd] at d;exact d.resolve_left p)
  simp only[v4]
  split
  . exact BZ m
  . exact List.mem_append_right _ (BZ m)
lemma Fy {M d k n g h K:ℕ} {e:W (ℕ×ℕ)}
  {A j:W ℕ}
  (t:o9 M d k n g h K e=true)
  (hL:∀ p ∈ e,b9 p.1 A (p.2 - 1))
  (i:(((v4 M j (j4 M d e A)).filter
   (fun l=>n6 M j l&&m8 n g h K l)).map
   (fun l=>(⟨0,AJ h (i8 l),l⟩:i3))).all
   (fun s=>!e7 M d k n g K s.ls s.pz s.ws)=true) :
  Y M A K j:=by
 have f:=T8 (A:=A) t;apply Ba f hL;rw[bu];intro s hs;obtain ⟨l,hl,rfl⟩:=az.mp hs;rw[cd,List.mem_sublists,ah] at hl;obtain ⟨o,m,u⟩:=hl
 have v:((j4 M d e A).map G.tt).Nodup:=by
  unfold B5 at f;simp only[ah,decide_eq_true_eq] at f;exact f.1.1.1.2
 have hreq':∀ r ∈ j,AD r M ∈ (j4 M d e A).map G.tt->AD r M ∈ l.map G.tt:=by
  simp only[n6,bu,bv] at m;exact fun r hr _=>m r hr
 have q:l ∈ v4 M j (j4 M d e A):=Om o v hreq';rw[bu] at i;exact i _ (BZ (cd.mpr ⟨q,(ah _ _).mpr ⟨m,u⟩⟩))
lemma F {α:Type} {P:α->Prop} {a:α} {l:W α} (ha:P a) (hl:∀ x ∈ l,P x) :
 ∀ x ∈ a::l,P x:=Ho ha hl
lemma Rb {M d qg zv m o K:ℕ} {e:W (ℕ×ℕ)} {z:W G}
  {A zu:W ℕ}
  (zr:B5 M d qg zv m o K e z A=true)
  (hL:∀ p ∈ e,b9 p.1 A (p.2 - 1))
  (qd:∀ l ∈ z.sublists.filter (fun l=>n6 M zu l&&m8 zv m o K l),
   ∀ zs:W ℕ,zs.length <= K->¬ t9 (f1 M) (g5 M) d 0 zs (l.map G.tt).toFinset) :
  Y M A K zu:=by
 unfold B5 at zr
 simp only[ah,cm,beq_eq,ble_eq,i7,w5,
  decide_eq_true_eq,bu,af,bv] at zr
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨zh,k⟩,qk⟩,qj⟩,hngoal⟩,qf⟩,qa⟩,qb⟩,hK13⟩,zi⟩,
  zk⟩,zj⟩,zf⟩,ze⟩:=zr
 have xc:d≠0:=fun he=>by simp[he] at qk
 have xb:d≠M:=fun he=>by simp[he] at qj
 let i:=w3 M d (AV i5)
 have v:∀ pq ∈ i,M.testBit pq.1=true/\d.testBit pq.1=true /\
   M.testBit pq.2=true/\d.testBit pq.2=false:=Ha M d (AV i5)
 have z1:∀ p ∈ e,p.1&&&M=p.1/\d&&&p.1≠0/\d&&&p.1≠p.1 /\
   1 <= p.2/\¬ k9 (f1 p.1) (g5 p.1) (d&&&p.1) (p.2 - 1) (i2 p.1 A):=by
  intro p hp;obtain ⟨⟨⟨⟨zg,qs⟩,qr⟩,qm⟩,_⟩:=zi p hp
  have z2:d&&&p.1=j9&&&p.1:=by
   rw[k,bo,bp M p.1,zg]
  refine ⟨zg,?_,?_,qm,?_⟩
  . rw[z2];intro he;simp[he] at qs
  . rw[z2];intro he;simp[he] at qr
  . rw[z2];exact hL p hp
 have y:∀ p ∈ e,1 <= p.2/\p.2 <= 13+K:=by
  intro p hp;have hc:=zi p hp;exact ⟨hc.1.2,hc.2⟩
 intro zs S t qc qt qe;rw[<- k] at qe;let l:=z.filter (fun w=>decide (w.tt ∈ S));have zy:l ∈ z.sublists:=List.mem_sublists.mpr BN
 have za:(l.map G.tt).Nodup:=by
  have ql:(l.map G.tt).Sublist (z.map G.tt):=List.Sublist.map G.tt BN;exact zk.sublist ql
 have j:∀ w ∈ l,e8 M i e w:=fun w hw =>
  Hk (zj w (cd.mp hw).1)
 have zq:(l.map G.tt).toFinset=S:=by
  ext x;simp only[l,bc,az,cd,decide_eq_true_eq];constructor
  . rintro ⟨w,⟨_,x2⟩,rfl⟩;exact x2
  . intro qq;have zl:=qc qq;simp only[i2,bk,bc,az] at zl;rcases zl with ⟨⟨u,zd,rfl⟩,qz,qy⟩;rcases zf u zd with (h0 | h1) | s
    . exact absurd h0 qz
    . exact absurd h1 qy
    . obtain ⟨w,qh,zm⟩:=az.mp s;exact ⟨w,⟨qh,zm.symm ▸ qq⟩,zm⟩
 have hpor':t9 (f1 M) (g5 M) d 0 zs (l.map G.tt).toFinset:=zq ▸ qe;have htr':=D0 hpor'
 have zt:l.length <= K+1:=by
  have:=x6 htr';rw[cc za,ce] at this;omega
 have qp:=Fs K e (by omega)
  (fun p hp=>⟨(y p hp).1,by have:=(y p hp).2;omega⟩)
 have zo:=Hm j (by omega)
 have zb:=o4 e.length (l6 K e) (i8 l) qp.1 zo.1 (fun g f=>by
  have s:e.getD g (0,0) ∈ e:=by
   rw[c2,da f];exact cf f
  have:=y _ s;rw[qp.2 g f,(zo.2 g f).1];have:=(zo.2 g f).2;omega)
 have zz:v9 (fun M'=>i2 M' A) e K (o - i8 l) l:=by
  rw[qb];refine ⟨zb.1,fun g f=>?_⟩
  have s:e.getD g (0,0) ∈ e:=by
   rw[c2,da f];exact cf f
  have xk:=z1 _ s;have hlb:=y _ s;rw[zb.2 g f,qp.2 g f,(zo.2 g f).1];have hsl:=(zo.2 g f).2;refine ⟨by omega,0,i2 (e.getD g (0,0)).1 A,dh _,?_,by omega⟩;intro w hw;have zn:w ∈ z:=(cd.mp hw).1;obtain ⟨u,zd,qi⟩:=az.mp (ze w zn)
  have x1:w.tt&&&(e.getD g (0,0)).1=u&&&(e.getD g (0,0)).1:=by
   rw[<- qi,bo,bp M _,xk.1]
  rw[x1]
  by_cases h0:u&&&(e.getD g (0,0)).1=0
  . exact inl h0
  . by_cases h1:u&&&(e.getD g (0,0)).1=(e.getD g (0,0)).1
    . exact inr (inl h1)
    . exact inr (inr (bk.mpr ⟨bc.mpr (az.mpr ⟨u,zd,rfl⟩),h0,h1⟩))
 have qo:(o - i8 l)&&&m=m:=by
  rw[qa];exact K6 (avM_fn:=fun M'=>i2 M' A) z1 za j zz htr' t
 have xj:l.isEmpty=false:=by
  cases hl:l
  . exfalso;have h1:=H7 v j htr';rw[hl,F7] at h1
    have zx:0 < i.length:=by
     have qv:∃ b < i5,M.testBit b=true/\d.testBit b=true:=by
      by_contra zc;push Not at zc;apply xc;apply aw;intro b;rw[cr]
      by_cases hb':b < i5
      . by_cases z0:M.testBit b=true
        . exact dj.mpr (zc b hb' z0)
        . have qn:M.testBit b=false:=dj.mpr z0;rw[k,ap,qn,bt]
      . have z0:M.testBit b=false:=by
         have:=congrArg (fun n=>n.testBit b) zh;rw[ap,F3] at this;simp[hb'] at this;exact this
        rw[k,ap,z0,bt]
     have qw:∃ b < i5,M.testBit b=true/\d.testBit b=false:=by
      by_contra zc;push Not at zc;apply xb;apply aw;intro b
      by_cases hb':b < i5
      . by_cases z0:M.testBit b=true
        . have xa:d.testBit b=true:=by
           cases h:d.testBit b
           . exact absurd h (zc b hb' z0)
           . rfl
          rw[xa,z0]
        . have qn:M.testBit b=false:=dj.mpr z0;rw[k,ap,qn,bt]
      . have z0:M.testBit b=false:=by
         have:=congrArg (fun n=>n.testBit b) zh;rw[ap,F3] at this;simp[hb'] at this;exact this
        rw[k,ap,z0,bt]
     obtain ⟨p,qm,xh,xg⟩:=qv;obtain ⟨q,xf,xe,xd⟩:=qw
     have s:(p,q) ∈ i:=by
      simp only[i,Ax,P5,BI,az,cd,List.mem_range,
       ah,cm]
      exact ⟨p,⟨qm,xh,xg⟩,q,⟨xf,xe,xd⟩,rfl⟩
     exact List.length_pos_of_mem s
    have hpow:1 < 2^i.length:=Nat.one_lt_pow (Nat.ne_of_gt zx) (by decide);omega
  . rfl
 have xi:m8 zv m o K l=true:=by
  unfold m8;simp only[xj,aj,ak,ah,ble_eq,beq_eq,i7];refine ⟨⟨⟨zt,qo⟩,?_⟩,?_⟩
  . rw[qf]
    cases qx:AE l.length (K+1)
    . simp only[aj];exact H7 v j htr'
    . simp only[ai];exact E9 v za j htr' t (beq_eq.mp qx)
  . split_ifs with h
    . rw[qf];exact As v za j htr' t h
    . rfl
 have zw:n6 M zu l=true:=by
  simp only[n6,bu,i7,bv];intro r hr;have qu:=qt r hr;rw[<- zq] at qu;exact bc.mp qu
 have zp:l ∈ z.sublists.filter (fun l=>n6 M zu l&&m8 zv m o K l) :=
  cd.mpr ⟨zy,by simp[zw,xi]⟩
 exact qd l zp zs t hpor'
def X1 (M:ℕ) (A:W ℕ):W ℕ :=
 (A.map (fun x=>AD x M)).filter (fun y=>!AE y 0&&!AE y M)
def Av (xs:W (ℕ×ℕ)) (M M':ℕ) (A A':W ℕ):ac :=
 AE (i9 xs M) M' &&
 AE (i9 xs (AD j9 M)) (AD j9 M') &&
 let L1:=(X1 M A).map (i9 xs)
 let L2:=X1 M' A'
 L1.all (fun x=>L2.contains x)&&L2.all (fun x=>L1.contains x)
lemma Ob {M:ℕ} {A:W ℕ} {x:ℕ} :
  x ∈ X1 M A<->x ∈ i2 M A:=by
 simp only[X1,i2,cd,az,bk,bc,
  ah,cm,i7]
 have d:∀ a b:ℕ,a.beq b=false<->a≠b:=fun a b=>by
  constructor
  . intro h he;subst he;simp at h
  . intro h;cases hb:a.beq b
    . rfl
    . exact absurd (beq_eq.mp hb) h
 simp only[d]
lemma Qn (xs:W (ℕ×ℕ)) {M M' k:ℕ} {A A':W ℕ}
  (d:Av xs M M' A A'=true)
  (h:b9 M' A' k):b9 M A k:=by
 unfold Av at d;simp only[ah,beq_eq,i7,bu,bv] at d;obtain ⟨⟨hM,hT⟩,f,e⟩:=d;apply Su xs hM hT ?_ h;ext y;simp only[Finset.mem_image,<- Ob];constructor
 . rintro ⟨x,hx,rfl⟩;exact f _ (az.mpr ⟨x,hx,rfl⟩)
 . intro hy;obtain ⟨x,hx,rfl⟩:=az.mp (e y hy);exact ⟨x,hx,rfl⟩
lemma Og {l d:W G}
  (f:l.Sublist d) (h:(d.map G.tt).Nodup)
  (g:∀ x ∈ d,x.tt ∈ l.map G.tt):l=d:=by
 have i:d.length <= l.length:=by
  have e:(d.map G.tt).toFinset.card <= (l.map G.tt).toFinset.card :=
   Finset.card_le_card (fun y hy=>bc.mpr (by
    obtain ⟨x,hx,rfl⟩:=az.mp (bc.mp hy);exact g x hx))
  rw[cc h,ce] at e;exact e.trans ((List.toFinset_card_le _).trans (by simp))
 exact List.Sublist.eq_of_length f (Nat.le_antisymm f.length_le i)
lemma Al {M d i m g h K:ℕ} {e:W (ℕ×ℕ)} {A:W ℕ}
  (u:o9 M d i m g h K e=true)
  (hL:∀ p ∈ e,b9 p.1 A (p.2 - 1))
  (v:(let j:=j4 M d e A
       if m8 m g h K j then
        !e7 M d i m g K 0 (AJ h (i8 j)) j
       else true)=true) :
  Y M A K A:=by
 have f:=T8 (A:=A) u;apply Ba f hL;rw[bu];intro s hs;obtain ⟨l,hl,rfl⟩:=az.mp hs;rw[cd,List.mem_sublists,ah] at hl;obtain ⟨o,k,y⟩:=hl
 have z:((j4 M d e A).map G.tt).Nodup:=by
  unfold B5 at f;simp only[ah,decide_eq_true_eq] at f;exact f.1.1.1.2
 have n:∀ w ∈ j4 M d e A,w.tt ∈ A.map (fun x=>AD x M):=by
  unfold B5 at f;simp only[ah,bu,bv] at f;exact f.2
 have hreq':∀ r ∈ A,AD r M ∈ l.map G.tt:=by
  simp only[n6,bu,bv] at k;exact k
 have t:∀ w ∈ j4 M d e A,w.tt ∈ l.map G.tt:=fun w hw=>by
  obtain ⟨r,hr,z0⟩:=az.mp (n w hw);exact z0 ▸ hreq' r hr
 have q:l=j4 M d e A:=Og o z t;subst q;simpa[y] using v
def g9 (M d f g:ℕ):ac :=
 let e:=w3 M d (AV i5)
 AE (AD M f8) M &&
 AE d (AD j9 M)&&!AE d 0&&!AE d M &&
 AE f (AI M d) &&
 AE g (2^e.length - 1)
def Au (M e f K:ℕ) (d:W (ℕ×ℕ)):ac :=
 AE e (i0 d.length) &&
 AE f (l6 K d) &&
 AP K 18 &&
 d.all (fun p=>AE (AD p.1 M) p.1 &&
  !AE (AD j9 p.1) 0&&!AE (AD j9 p.1) p.1 &&
  AP 1 p.2&&AP p.2 (13+K))
lemma Oh {M d e i g h K:ℕ} {f:W (ℕ×ℕ)}
  (hb:g9 M d e i=true)
  (hl:Au M g h K f=true) :
  o9 M d e i g h K f=true:=by
 unfold o9;unfold g9 at hb;unfold Au at hl;simp only[ah] at hb hl ⊢;exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨hb.1.1.1.1.1,hb.1.1.1.1.2⟩,hb.1.1.1.2⟩,hb.1.1.2⟩,hb.1.2⟩,hb.2⟩,hl.1.1.1⟩,hl.1.1.2⟩,hl.1.2⟩,hl.2⟩
def Cd (d:W (ℕ×ℕ)):W ℕ->ℕ
 | []=>0
 | tt::ts=>CI (AF (B6 tt d) (B7 tt d)) (Cd d ts)
lemma Rz (e:W (ℕ×ℕ)) (d:W (ℕ×ℕ)) (xs:W ℕ) :
  i8 (xs.map (C8 e d))=Cd d xs:=by
 induction xs with
 | nil=>rfl
 | cons x xs ih =>
  change CI (C8 e d x).c (i8 (xs.map (C8 e d)))=_;rw[ih];rfl
def Cl (M:ℕ) (d:W (ℕ×ℕ)) (A:W ℕ):ℕ :=
 let raw:=(A.map (fun x=>AD x M)).filter (fun y=>!AE y 0&&!AE y M)
 Cd d (t8 raw [])
lemma Of {m60 d e k:ℕ} {l:W G}
  (hf:AE (AD (AJ e (i8 l)) d) d=false) :
  m8 m60 d e k l=false:=by
 unfold m8;rw[hf];simp
lemma Ox {M g j m60 d f K:ℕ} {e:W (ℕ×ℕ)} {A:W ℕ}
  (l:o9 M g j m60 d f K e=true)
  (hL:∀ p ∈ e,b9 p.1 A (p.2 - 1))
  (i:!AE (AD (AJ f (Cl M e A)) d) d=true) :
  Y M A K A:=by
 apply Al l hL
 have hf:AE (AD (AJ f (i8 (j4 M g e A))) d) d=false:=by
  unfold j4;rw[Rz]
  cases h:AE (AD (AJ f (Cl M e A)) d) d
  . exact h
  . rw[h] at i;cases i
 have m:=Of (m60:=m60) (k:=K) hf;dsimp only;rw[m];rfl
def Z8 (i j w:ℕ):ℕ :=
 cond (AE (AD 1 (AU w i)) (AD 1 (AU w j))) w
  (AI w (AF (Nat.pow 2 i) (Nat.pow 2 j)))
def S7 (xs:W (ℕ×ℕ)) (w:ℕ):ℕ :=
 AN (motive:=fun _=>ℕ) w (fun p _ ih=>Z8 p.1 p.2 ih) xs
lemma bT (i j w:ℕ):Z8 i j w=x9 i j w:=by
 have key:∀ a:ℕ,AD 1 (AU w a)=(w.testBit a).toNat:=by
  intro a;change 1&&&(w>>>a)=_;rw[Nat.one_and_eq_mod_two,Nat.toNat_testBit,BJ]
 unfold Z8 x9;rw[key i,key j]
 cases w.testBit i<;>cases w.testBit j<;>rfl
lemma Ir (xs:W (ℕ×ℕ)) (w:ℕ):S7 xs w=i9 xs w:=by
 induction xs with
 | nil=>rfl
 | cons p xs ih =>
  obtain ⟨i,j⟩:=p;change Z8 i j (S7 xs w)=x9 i j (i9 xs w);rw[bT,ih]
def Mg (M' p:ℕ) (B:W ℕ):ac :=
 !AE p 0&&!AE p M'&&B.any (fun b=>AE (AD b M') p)
def Nc (xs:W (ℕ×ℕ)) (M M':ℕ) (B:W ℕ) (w:ℕ):ac :=
 AE w 0||AE w M||Mg M' (S7 xs w) B
def Z9 (xs:W (ℕ×ℕ)) (M M':ℕ) (A B:W ℕ):ac :=
 AE (S7 xs M) M'&&AE (S7 xs (AD j9 M)) (AD j9 M') &&
  A.all (fun a=>Nc xs M M' B (AD a M))
lemma Hn (xs:W (ℕ×ℕ)) {M M' k:ℕ} {A A':W ℕ}
  (hc:Z9 xs M M' A A'=true) (h:b9 M' A' k):b9 M A k:=by
 intro hb;simp only[Z9,ah,beq_eq,Ir,bu] at hc;obtain ⟨⟨hM,hT⟩,hA⟩:=hc;have hb':=Ap xs M (j9&&&M) k (i2 M A) hb;have hT':i9 xs (j9&&&M)=j9&&&M':=hT;rw[hM,hT'] at hb';refine h (r9 hb' ?_);intro y hy;obtain ⟨w,hw,rfl⟩:=Finset.mem_image.mp hy;simp only[i2,bk,bc,az] at hw ⊢;obtain ⟨⟨a,ha,rfl⟩,h0,h1⟩:=hw;have hw:=hA a ha
 have e0:AE (AD a M) 0=false:=by
  rw[<- Bool.not_eq_true,beq_eq];exact h0
 have e1:AE (AD a M) M=false:=by
  rw[<- Bool.not_eq_true,beq_eq];exact h1
 rw[Nc,e0,e1,ao,ao,Ir] at hw;simp only[Mg,ah,cm,ca,beq_eq] at hw;obtain ⟨⟨c9,a7⟩,b,e,d⟩:=hw;refine ⟨⟨b,e,d⟩,?_,?_⟩
 . intro h';have:AE (i9 xs (AD a M)) 0=true:=beq_eq.mpr h';rw[c9] at this;exact BW this
 . intro h';have:AE (i9 xs (AD a M)) M'=true:=beq_eq.mpr h';rw[a7] at this;exact BW this
lemma Nx {M K:ℕ} {A:W ℕ} (e:W ℕ) (h:b9 M A K) :
 Y M A K e:=fun _ _ f hS _ d=>h (r9 (V0 (Fp (D0 d)) f) hS)
abbrev j7 (m a k:ℕ):=b9 m (c8 a) k
abbrev T2 (a:ℕ) (ls:W (ℕ×ℕ)):=∀ p ∈ ls,b9 p.1 (c8 a) (p.2 - 1)
def P8 (M K:ℕ) (d:W (ℕ×ℕ)) (A f:W ℕ):ac :=
 let t:=AD j9 M
 let ng:=AI M t
 let e:=2^(w3 M t (AV 36)).length - 1
 let gd:=i0 d.length
 let bi:=l6 K d
 o9 M t ng e gd bi K d &&
  (((v4 M f (j4 M t d A)).filter
   (fun l=>n6 M f l&&m8 e gd bi K l)).map
   (fun l=>(⟨0,AJ bi (i8 l),l⟩:i3))).all
   (fun s=>!e7 M t ng e gd K s.ls s.pz s.ws)
lemma Cw {M K:ℕ} {d:W (ℕ×ℕ)} {A e:W ℕ}
  (hL:∀ p ∈ d,b9 p.1 A (p.2 - 1))
  (h:P8 M K d A e=true):Y M A K e:=by
 unfold P8 at h;simp only[ah] at h;exact Fy h.1 hL h.2
lemma Ae {a:ℕ}:T2 a []:=a5
lemma w9 {m a a' k ls} (h:j7 m a' k) (t:T2 a ls)
 (hx:(c8 a).all (fun x=>(c8 a').contains x)=true:=by decide +kernel) :
 T2 a ((m,k+1)::ls):=F (H2 hx h) t
lemma Fh {m a k ls} (h:T2 a ls) (v:P8 m k ls (c8 a) []=true:=by decide +kernel):j7 m a k :=
 d4 (Cw h v)
def Fj (n:ℕ):W (ℕ×ℕ) :=
 AG (motive:=fun _=>ℕ->W (ℕ×ℕ)) (fun _=>[])
  (fun _ ih n=>cond (AE n 0) [] ((AD (AU n 6) 63,AD n 63)::ih (AU n 12))) 40 n
lemma n0 (n:ℕ) {M M' k:ℕ} {A A':W ℕ} (h:b9 M' A' k)
 (hc:Z9 (Fj n) M M' A A'=true:=by decide +kernel):b9 M A k:=Hn (Fj n) hc h
def N7 (M:ℕ) (S:W ℕ):W ℕ:=S.flatMap fun a=>AI M (AD a M) ::
 S.flatMap fun b=>[AD (AD a M) (AD b M),AF (AD a M) (AD b M)]
lemma Co {M z:ℕ} {S:W ℕ}:z ∈ N7 M S<->∃ a ∈ S,z=M^^^(a&&&M) \/
  ∃ b ∈ S,z=(a&&&M)&&&(b&&&M)\/z=(a&&&M)|||(b&&&M):=by
 simp only[N7,BI,bd,List.not_mem_nil,or_false];rfl
lemma r7 {M x:ℕ} {S:W ℕ}:x ∈ i2 M S<->(∃ a ∈ S,a&&&M=x)/\x≠0/\x≠M:=by
 simp only[i2,bk,bc,az]
lemma Df {M p a:ℕ} {S:W ℕ} (hp:p&&&M=p) (ha:a ∈ S):j0 p (i2 p S) ((a&&&M)&&&p):=by
 have e:(a&&&M)&&&p=a&&&p:=by rw[bo,bp M p,hp]
 rw[e];unfold j0
 by_cases h0:a&&&p=0
 . exact inl h0
 . by_cases h1:a&&&p=p
   . exact inr (inl h1)
   . exact inr (inr (r7.mpr ⟨⟨a,ha,rfl⟩,h0,h1⟩))
lemma Ce {p r:ℕ} {S:W ℕ} (h:j0 p (i2 p S) (r&&&p)):i2 p (r::S) ⊆ i2 p S:=by
 intro x hx;obtain ⟨⟨a,ha,rfl⟩,h0,h1⟩:=r7.mp hx;rcases bd.mp ha with rfl | ha
 . rcases h with h | h | h
   . exact absurd h h0
   . exact absurd h h1
   . exact h
 . exact r7.mpr ⟨⟨a,ha,rfl⟩,h0,h1⟩
lemma Id {p r:ℕ} {S:W ℕ}:i2 p (r::S) ⊆ insert (r&&&p) (i2 p S):=by
 intro x hx;obtain ⟨⟨a,ha,rfl⟩,h0,h1⟩:=r7.mp hx;rcases bd.mp ha with rfl | ha
 . exact cj _ _
 . exact c0 (r7.mpr ⟨⟨a,ha,rfl⟩,h0,h1⟩)
def S3 (M:ℕ) (S:W ℕ) (r:ℕ):ac:=!AE r 0&&!AE r M&&(N7 M S).any (AE r)
lemma Tt {M r:ℕ} {S:W ℕ} (h:S3 M S r=true):r≠0/\r≠M/\r ∈ N7 M S:=by
 unfold S3 at h;simp only[ah,cm,ca,beq_eq] at h;obtain ⟨⟨h0,h1⟩,x,hx,e⟩:=h
 have nb:∀ a b:ℕ,AE a b=false->a≠b:=fun a b h e=>by
  rw[beq_eq.mpr e] at h;exact BW h
 exact ⟨nb _ _ h0,nb _ _ h1,e ▸ hx⟩
lemma Iv {M r p m:ℕ} {S:W ℕ} (hr:S3 M S r=true) (hp:p&&&M=p)
  (h:b9 p S (m+1)):b9 p (r::S) m:=by
 obtain ⟨h0,h1,hm⟩:=Tt hr;intro hb;apply h;obtain ⟨a,ha,e | ⟨b,hb',e⟩⟩:=Co.mp hm
 . have hz:r ∈ g5 M (a&&&M):=bk.mpr ⟨bl.mpr e,h0,h1⟩;rcases Ar hp (i2 p S) (Df hp ha) hz with h | ⟨a',ha',hz'⟩
   . exact inl (r9 hb (Ce h))
   . exact inr (inr ⟨a',ha',_,hz',r9 hb Id⟩)
 . have hz:r ∈ f1 M (a&&&M) (b&&&M):=bk.mpr
    ⟨by rcases e with e | e<;>simp[e],h0,h1⟩
   rcases Aq (i2 p S) (Df hp ha) (Df hp hb') hz with h | ⟨a',ha',b',d,f,hz'⟩
   . exact inl (r9 hb (Ce h))
   . exact inr (inl ⟨a',ha',b',d,f,_,hz',r9 hb Id⟩)
lemma It {M z:ℕ} {S:W ℕ} (hz:z&&&M=z) (h0:z≠0) (h1:z≠M) :
  insert z (i2 M S) ⊆ i2 M (z::S):=by
 intro x hx;rcases bj.mp hx with rfl | hx
 . exact r7.mpr ⟨⟨x,List.mem_cons_self,hz⟩,h0,h1⟩
 . obtain ⟨⟨a,ha,e⟩,h2,h3⟩:=r7.mp hx;exact r7.mpr ⟨⟨a,ck _ ha,e⟩,h2,h3⟩
lemma bS {M m:ℕ} {S:W ℕ} (h0:b9 M S m)
  (h:∀ z ∈ N7 M S,z≠0->z≠M->b9 M (z::S) m):b9 M S (m+1):=by
 rintro (hb | ⟨a,ha,b,hb,-,z,hz,t⟩ | ⟨a,ha,z,hz,t⟩)
 . exact h0 hb
 . obtain ⟨⟨a,ia,rfl⟩,-,-⟩:=r7.mp ha;obtain ⟨⟨b,ib,rfl⟩,-,-⟩:=r7.mp hb;simp only[f1,bk,bj,bl] at hz;refine h z (Co.mpr ⟨a,ia,inr ⟨b,ib,hz.1⟩⟩) hz.2.1 hz.2.2 (r9 t (It ?_ hz.2.1 hz.2.2));apply aw;intro r
   rcases hz.1 with rfl | rfl<;>simp only[ap,ar] <;>
    cases a.testBit r<;>cases b.testBit r<;>cases M.testBit r<;>rfl
 . obtain ⟨⟨a,ia,rfl⟩,-,-⟩:=r7.mp ha;simp only[g5,bk,bl] at hz;refine h z (Co.mpr ⟨a,ia,inl hz.1⟩) hz.2.1 hz.2.2 (r9 t (It ?_ hz.2.1 hz.2.2));rw[hz.1];apply aw;intro r;simp only[ap,ay];cases a.testBit r<;>cases M.testBit r<;>rfl
lemma gV {M K:ℕ} {S:W ℕ} (h0:b9 M S 0)
  (h:∀ m,m+1 <= K->b9 M S m->b9 M S (m+1)):b9 M S K:=by
 have H:∀ n,n <= K->b9 M S n:=by
  intro n;induction n with
  | zero=>exact fun _=>h0
  | succ n ih=>exact fun hn=>h n hn (ih (by omega))
 exact H K le_rfl
def w7 (au:W ℕ) (M:ℕ) (S:W ℕ) (cs:W (W ℕ×W (ℕ×ℕ))):ac :=
 (N7 M S).all fun z=>AE z 0||AE z M||S.any (fun a=>AE (AD a M) (AD z M)) ||
  cs.any fun c=>c.2.any fun q=>AE q.1 z&&Z9 (Fj (au.getD q.2 0)) M M (z::S) c.1
lemma A9 {au:W ℕ} {M m:ℕ} {S:W ℕ} {cs:W (W ℕ×W (ℕ×ℕ))} (h0:b9 M S m)
  (hT:∀ c ∈ cs,b9 M c.1 m) (hc:w7 au M S cs=true):b9 M S (m+1):=by
 refine bS h0 fun z hz z0 z1=>?_;have h:=bu.mp hc z hz;simp only[af,beq_eq,ca,ah] at h;rcases h with ((h | h) | ⟨a,ha,e⟩) | ⟨c,d,q,hq,rfl,ht⟩
 . exact absurd h z0
 . exact absurd h z1
 . refine fun hb=>h0 (r9 hb ?_);intro x hx;obtain ⟨⟨b,hb,rfl⟩,h2,h3⟩:=r7.mp hx;rcases bd.mp hb with rfl | hb
   . exact r7.mpr ⟨⟨a,ha,e⟩,h2,h3⟩
   . exact r7.mpr ⟨⟨b,hb,rfl⟩,h2,h3⟩
 . exact Hn _ ht (hT c d)
lemma e9 {M A K m q} (h:Y M A K q) (hm:m <= K):Y M A m q:=fun zs S hz=>h zs S (hz.trans hm)
lemma V (w:ℕ) {M m:ℕ} {A A' q:W ℕ} (h1:b9 M A' m) (h2:Y M A m (w::q))
  (hA:A.all (fun x=>x==w||A'.contains x)=true:=by decide +kernel):Y M A m q :=
 Go w hA (Nx _ h1) h2
lemma a6 {M m K:ℕ} {S:W ℕ} (h:b9 M S K) (hm:m <= K):b9 M S m :=
 fun hb=>h (V0 hb hm)
def Fi (_M:ℕ) (S:W ℕ) (r:ℕ) (p:ℕ×ℕ):ℕ×ℕ :=
 cond (AE (AD r p.1) 0||AE (AD r p.1) p.1||S.any fun a=>AE (AD a p.1) (AD r p.1)) p (p.1,p.2 - 1)
def Em (M:ℕ) (S:W ℕ) (r:ℕ) (ls:W (ℕ×ℕ)):ac :=
 S3 M S r&&ls.all (fun p=>AE (AD p.1 M) p.1&&AP 2 p.2)
lemma yO (r:ℕ) {M:ℕ} {S:W ℕ} {ls:W (ℕ×ℕ)} (h:∀ p ∈ ls,b9 p.1 S (p.2 - 1))
  (hc:Em M S r ls=true):∀ p ∈ ls.map (Fi M S r),b9 p.1 (r::S) (p.2 - 1):=by
 unfold Em at hc;simp only[ah,bu,beq_eq,ble_eq] at hc;obtain ⟨hr,hl⟩:=hc;intro p hp;obtain ⟨p,ip,rfl⟩:=az.mp hp;obtain ⟨hM,h2⟩:=hl p ip;have H:=h p ip;unfold Fi
 cases hb:(AE (AD r p.1) 0||AE (AD r p.1) p.1||S.any fun a=>AE (AD a p.1) (AD r p.1))
 . refine Iv hr hM ?_;have e:p.2 - 1 - 1+1=p.2 - 1:=by omega
   show b9 p.1 S (p.2 - 1 - 1+1)
   rw[e];exact H
 . simp only[af,beq_eq,ca] at hb;refine fun hb'=>H (r9 hb' (Ce ?_));rcases hb with (h | h) | ⟨a,ha,e⟩
   . exact inl h
   . exact inr (inl h)
   . by_cases h0:r&&&p.1=0
     . exact inl h0
     . by_cases h1:r&&&p.1=p.1
       . exact inr (inl h1)
       . exact inr (inr (r7.mpr ⟨⟨a,ha,e⟩,h0,h1⟩))
def Z0 (M:ℕ) (S:W ℕ) (ls:W (ℕ×ℕ)):W ℕ->W (ℕ×ℕ)
 | []=>ls
 | r::D=>(Z0 M S ls D).map (Fi M (D++S) r)
def Y9 (M:ℕ) (S:W ℕ) (ls:W (ℕ×ℕ)):W ℕ->ac
 | []=>true
 | r::D=>Em M (D++S) r (Z0 M S ls D)&&Y9 M S ls D
lemma Mh {M:ℕ} {S:W ℕ} {ls:W (ℕ×ℕ)} (h:∀ p ∈ ls,b9 p.1 S (p.2 - 1)) :
  ∀ D:W ℕ,Y9 M S ls D=true->∀ p ∈ Z0 M S ls D,b9 p.1 (D++S) (p.2 - 1)
 | [],_=>h
 | r::D,hc=>by
  unfold Y9 at hc
  simp only[ah] at hc
  exact yO r (Mh h D hc.2) hc.1
lemma d6 {M K:ℕ} {S D q:W ℕ} {ls:W (ℕ×ℕ)} (h:∀ p ∈ ls,b9 p.1 S (p.2 - 1)) (ls':W (ℕ×ℕ))
  (v:P8 M K ls' (D++S) q=true:=by decide +kernel)
  (hc:(Y9 M S ls D&&decide (Z0 M S ls D=ls'))=true:=by decide +kernel):Y M (D++S) K q:=by
 simp only[ah,decide_eq_true_eq] at hc;obtain ⟨hc,rfl⟩:=hc;exact Cw (Mh h D hc) v
lemma B0 {M:ℕ} {S:W ℕ} (v:P8 M 0 [] S []=true:=by decide +kernel):b9 M S 0 :=
 d4 (Cw a5 v)
lemma E (r:ℕ) {M m:ℕ} {S:W ℕ} (h:b9 M S (m+1)) (hr:S3 M S r=true:=by decide +kernel) :
 b9 M (r::S) m:=Iv hr (co M) h
lemma U {M m:ℕ} {T:W ℕ} {q:W (ℕ×ℕ)} {cs:W (W ℕ×W (ℕ×ℕ))} (h:b9 M T m)
 (t:∀ c ∈ cs,b9 M c.1 m):∀ c ∈ (T,q)::cs,b9 M c.1 m:=Ho h t
lemma n1 {M m:ℕ}:∀ c ∈ ([]:W (W ℕ×W (ℕ×ℕ))),b9 M c.1 m:=a5
lemma Sg (g d f i e k:ℕ) (st0:i3)
  (h1:!l7 d st0.ws=true)
  (h2:(s7 g i e (k+2) st0).all
   (fun s=>!e7 g d f i e (k+2) s.ls s.pz s.ws)=true) :
  !e7 g d f i e (k+3) st0.ls st0.pz st0.ws=true:=by
 have h:=Bd g d f i e k [st0] (by simpa using h1) (by simpa using h2);simpa using h
lemma Nz {M d g i f h k:ℕ} {e:W (ℕ×ℕ)} {A:W ℕ}
  (j:o9 M d g i f h (k+3) e=true)
  (hL:∀ p ∈ e,b9 p.1 A (p.2 - 1))
  (h1:!l7 d (j4 M d e A)=true)
  (h2:(s7 M i f (k+2) ⟨0,AJ h (i8 (j4 M d e A)),j4 M d e A⟩).all
   (fun s=>!e7 M d g i f (k+2) s.ls s.pz s.ws)=true) :
  Y M A (k+3) A:=by
 apply Al j hL;dsimp only;split_ifs
 . exact Sg M d g i f k _ h1 h2
 . rfl
lemma Nw {M target ngoal m60 guard binit k:ℕ} {lanes:W (ℕ×ℕ)} {A:W ℕ} {inpw:W G}
  (hI:inpw=j4 M target lanes A)
  (d:o9 M target ngoal m60 guard binit (k+3) lanes=true)
  (hL:∀ p ∈ lanes,b9 p.1 A (p.2 - 1))
  (h1:!l7 target inpw=true)
  (h2:(s7 M m60 guard (k+2) ⟨0,AJ binit (i8 inpw),inpw⟩).all
   (fun s=>!e7 M target ngoal m60 guard (k+2) s.ls s.pz s.ws)=true) :
  Y M A (k+3) A:=by
 subst hI;exact Nz d hL h1 h2
lemma b5 {M t ng pm gd bi k:ℕ} {ps:W (ℕ×ℕ)}
 (base:g9 M t ng pm=true)
 (d:Au M gd bi k ps=true:=by decide +kernel) :
 o9 M t ng pm gd bi k ps=true:=Oh base d
lemma Ie:g9 2665 609 2056 255=true:=by decide +kernel
abbrev dk:=[(1022361660,8),(56720621620,8),(30541873180,8),(47994372140,8),(61083746360,8),(65431142460,8),(64440238140,8),(65446871040,8)]
abbrev dl:=[(65446871100,11)]
abbrev dm:=[(1022361660,6),(56720621620,6),(30541873180,6),(47994372140,6),(61083746360,7),(65431142460,6),(64440238140,7),(65446871040,7)]
abbrev dn:=[(1022361660,5),(56720621620,5),(30541873180,5),(47994372140,6),(61083746360,6),(65431142460,5),(64440238140,6),(65446871040,6)]
abbrev dp:=[(738200364,6),(872418612,6),(939527736,6),(340788480,5),(613419264,5),(469763840,5),(26172458496,5),(25769805336,5),(21810382080,5),(11537152,5),(10488360,5),(9439524,5),(30064772864,5),(42949675560,5),(1022365500,10),(64440241980,10),(65431146300,10),(65446874880,10),(55848209716,7),(60144225792,6)]
abbrev dq:=[(1022361660,6),(56720621620,6),(30541873180,6),(47994372140,6),(61083746360,7),(65431142460,7),(64440238140,6),(65446871040,7)]
abbrev dr:=[(58902408576,10),(33294250015,10),(58902183990,9),(58888252854,10),(57996438966,10),(45108169386,9),(45812809770,9),(920346678,9),(64340865083,11),(988520506,9),(50478382016,11),(12516335,11),(16510910,11),(51254590447,12),(33806219231,12)]
abbrev ds:=[(903086133,7),(494141469,7),(1023660093,9),(1039401021,9),(889409589,7),(956534841,7),(486658077,7),(971243577,7),(755159085,7),(766771245,7),(1039650816,7),(1022607420,10)]
abbrev dt:=[(1022361660,7),(56720621620,6),(30541873180,6),(47994372140,6),(61083746360,6),(65431142460,7),(64440238140,7),(65446871040,7)]
abbrev du:=[(1022361660,6),(56720621620,6),(30541873180,7),(47994372140,6),(61083746360,7),(65431142460,7),(64440238140,6),(65446871040,7)]
abbrev dv:=[(1022361660,6),(56720621620,6),(30541873180,7),(47994372140,6),(61083746360,7),(65431142460,6),(64440238140,7),(65446871040,7)]
abbrev dw:=[(1022361660,6),(56720621620,6),(30541873180,7),(47994372140,6),(61083746360,6),(65431142460,7),(64440238140,7),(65446871040,7)]
abbrev dx:=[(1022361660,6),(56720621620,6),(30541873180,7),(47994372140,6),(61083746360,6),(65431142460,7),(64440238140,6),(65446871040,7)]
abbrev dy:=[(1022361660,6),(56720621620,6),(30541873180,6),(47994372140,7),(61083746360,7),(65431142460,7),(64440238140,6),(65446871040,7)]
abbrev dz:=[(1022361660,6),(56720621620,6),(30541873180,6),(47994372140,7),(61083746360,6),(65431142460,7),(64440238140,6),(65446871040,7)]
abbrev ea:=[(1022361660,6),(56720621620,6),(30541873180,6),(47994372140,6),(61083746360,7),(65431142460,7),(64440238140,7),(65446871040,7)]
abbrev eb:=[(1022361660,5),(56720621620,6),(30541873180,5),(47994372140,5),(61083746360,6),(65431142460,5),(64440238140,6),(65446871040,6)]
abbrev ec:=[(1022361660,5),(56720621620,5),(30541873180,5),(47994372140,6),(61083746360,6),(65431142460,6),(64440238140,6),(65446871040,5)]
abbrev ed:=[(1022361660,5),(56720621620,5),(30541873180,4),(47994372140,5),(61083746360,5),(65431142460,5),(64440238140,5),(65446871040,4)]
abbrev ee:=[(1022607420,10)]
abbrev ef:=[(12250030,10)]
abbrev eg:=[(65447116860,12)]
abbrev eh:=[(64440238140,4),(65446871040,6)]
abbrev ei:=[(1022365500,11)]
abbrev ej:=[(903303168,9)]
abbrev ek:=[(56720621620,12),(30541873180,10)]
abbrev el:=[(47994372140,13),(61083746360,11)]
abbrev em:=[(65431146300,11)]
abbrev en:=[(47994372140,13),(64440238140,4)]
abbrev eo:=[(47982837804,5),(60144222264,15)]
abbrev ep:=[(43631247400,15),(64424509500,5)]
abbrev er:=[(32715696030,11)]
abbrev es:=[(26188185624,5),(65432190980,15)]
abbrev et:=[(26178748440,10),(65431142400,7)]
abbrev eu:=[(18202230800,12),(22486712340,0)]
abbrev ev:=[(17464033340,5),(39670775844,15)]
abbrev ew:=[(17452499004,2),(35374759968,14)]
abbrev ex:=[(13894680588,15),(64708673552,5)]
abbrev ey:=[(8739880968,10),(64492666884,7)]
abbrev ez:=[(61083746360,9),(65431142460,1)]
abbrev fa:=[(5317328900,0),(21826109460,12)]
abbrev fb:=[(5302648892,0),(52360642608,12)]
abbrev fc:=[(4363124796,0),(34912337952,12)]
abbrev fd:=[(35374759968,14),(8726249532,8)]
abbrev fe:=[(30541873180,8),(65446871040,6)]
abbrev ff:=[(1022361660,0),(56720621620,12)]
abbrev fg:=[(1022361600,2),(21815623700,14)]
abbrev fh:=[(1006633020,0),(52357496880,12)]
abbrev fj:=[(5302648892,0),(18190696508,2)]
abbrev fk:=[(45108341376,9)]
abbrev fl:=[(4377804804,0),(17464033296,2)]
abbrev fm:=[(4294967296,7),(17179869184,5)]
abbrev fo:=[(34359738368,7),(8589934592,5)]
abbrev fp:=[(134217728,3),(17179869184,11)]
abbrev fq:=[(1006633020,0),(13089374220,8)]
abbrev fs:=[(15728700,4),(39268122660,13)]
abbrev ft:=[(2097152,4),(4294967296,13)]
abbrev fu:=[(15728700,0),(1022361600,2)]
abbrev fv:=[(839065650,8)]
abbrev fw:=[(67108864,2),(4194304,14)]
abbrev fx:=[(8388608,6),(2097152,4)]
abbrev fy:=[(1048576,6),(4194304,4)]
abbrev fz:=0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
abbrev ga:=5302648836
abbrev gb:=34905131040
abbrev gc:=4363124796
abbrev gf:=67645734912
abbrev gg:=8726282760
abbrev gh:=17464033296
abbrev gi:=1056964608
abbrev gj:=17452565520
abbrev gk:=15728700
abbrev gl:=1006633020
abbrev gm:=17452499004
abbrev gn:=4377804804
abbrev gp:=64560824328
abbrev gq:=16515072
abbrev gr:=65446871100
abbrev gs:=68719476735
abbrev gu:=64969768992
abbrev gv:=8726249532
abbrev gw:=4363141380
abbrev gx:=35374759968
abbrev gy:=0x7fffffffffffffff
abbrev gz:=1022361660
abbrev g0:=0x7ffffffffffffffffffffffff
abbrev ic:=18190696464
abbrev ie:=0xfffffffffffffffffffffffff
abbrev ig:=0xffffffffffffffff
abbrev ii:=34904997948
abbrev ij:=258048
abbrev ik:=34912337952
abbrev il:=5302648892
abbrev im:=0xffffffffffffffffffffffff
abbrev io:=30541873180
abbrev iq:=9598664712
abbrev ir:=65431142460
abbrev it:=61083746360
abbrev iu:=56720621620
abbrev iv:=47994372140
abbrev iw:=65446871040
abbrev ix:=64440238140
abbrev iy:=1022607420
abbrev iz:=39268122660
abbrev ja:=21815623700
abbrev jb:=8739880968
abbrev jc:=64440238080
abbrev jd:=0x7ffffffff
abbrev je:=0xfffffffffffffff
abbrev jf:=65431142400
abbrev jg:=12250030
abbrev jh:=22486712340
abbrev ji:=65446874940
abbrev jj:=0x7ffffffffffffffffffffff
abbrev jk:=4377804860
abbrev jl:=0xfffffffff
abbrev jm:=5317328900
abbrev jn:=64697139216
abbrev jo:=64492666884
abbrev jp:=60144222264
abbrev jq:=52357496880
abbrev jr:=50164067246
abbrev js:=32715696030
abbrev jt:=22486712380
abbrev ju:=1039650877
abbrev jv:=1022361600
abbrev jw:=0x3fffffffffffff
abbrev jx:=15036113806
abbrev jy:=49404373888
abbrev jz:=63250341946
abbrev ka:=920346678
abbrev kb:=1022365500
abbrev kc:=33814216735
abbrev kd:=664694823
abbrev ke:=64424509500
abbrev kf:=2181570690
abbrev kg:=63265546240
abbrev kh:=61083746304
abbrev kk:=39268122684
abbrev kl:=937393600
abbrev km:=22497198100
abbrev kn:=17464033340
abbrev ko:=937390135
abbrev kp:=12516335
abbrev kr:=988520506
abbrev ks:=43631247400
abbrev kt:=34912337980
abbrev ku:=0x820820820820820820820820820820
abbrev kv:=12247086
abbrev kx:=45108338688
abbrev ky:=13894680636
abbrev kz:=269484032
abbrev la:=65434288140
abbrev lc:=54526156850
abbrev ld:=34359738368
abbrev lf:=26178748440
abbrev lg:=13089374220
abbrev lh:=10117158
abbrev li:=536870912
abbrev lj:=268435456
abbrev lk:=0x8510369d71b5235a15e0562
abbrev ll:=10383399
abbrev lm:=8589934592
abbrev ln:=4429185024
abbrev lp:=503441310
abbrev lq:=436314112
abbrev lr:=268435460
abbrev lu:=25126302565
abbrev lv:=134217732
abbrev lw:=67108868
abbrev lx:=704815146
abbrev ly:=134217728
abbrev lz:=67108880
abbrev ma:=49404185472
abbrev mb:=17179869184
abbrev mc:=12061614
abbrev md:=10737459840
abbrev me:=0x820820820820820820
abbrev mf:=174762
abbrev mg:=8388640
abbrev mh:=4194320
abbrev mi:=1048580
abbrev mj:=0xfffff
abbrev ml:=654471207
abbrev mm:=369188886
abbrev mn:=67108864
abbrev mo:=4294967296
abbrev mq:=11182122
abbrev mr:=10119552
abbrev ms:=0x20820820820820820820820
abbrev mt:=49404185518
abbrev mu:=46171077355
abbrev mv:=45097159338
abbrev mw:=40812153216
abbrev mx:=36516274176
abbrev my:=36516134946
abbrev mz:=28353601562
abbrev nd:=15267266574
abbrev nf:=10740080640
abbrev nh:=886046772
abbrev ni:=855846963
abbrev nj:=738200364
abbrev nl:=11182080
abbrev nm:=0x9510315b0e16947157546e05165a15d55628228e1
abbrev nn:=0x851231570dd6a37227566e25165a15d55628228e1
abbrev np:=8388608
abbrev nq:=3146508
abbrev nr:=1048576
abbrev ns:=0xffffffff
abbrev nt:=0x13883c940a44b
abbrev nu:=0x16006417027436846c578c7cd88e8515945d5
abbrev nv:=0x11804801c14c12422c350354578c7cd80f851
abbrev ny:=0x11018c18028437c58852872c77536946d5717
abbrev nz:=53687296050
abbrev oa:=50478189551
abbrev ob:=40802189350
abbrev oc:=29444124699
abbrev od:=29444015808
abbrev oe:=21887976228
abbrev og:=19629416448
abbrev oh:=16110059535
abbrev oi:=10385856
abbrev oj:=10119590
abbrev ol:=0xffffffffffffffffffffffffffffffffffff
abbrev om:=954204216
abbrev oo:=903089472
abbrev oq:=453095451
abbrev os:=0xa21211600e36967157546d75215a35e2560
abbrev ot:=0x15815425034c45c528724885a81b7dc8dd
abbrev ou:=178923
abbrev ov:=155686
abbrev ow:=1039650816
abbrev ox:=0x110114248658754950b60c70d6cf691
abbrev oy:=4194304
abbrev oz:=3728270
abbrev pa:=2097152
abbrev pb:=12249984
abbrev pc:=11714604
abbrev pe:=11537196
abbrev pf:=0x9648618619a69a69a69a69a69a5965
abbrev pg:=903303221
abbrev ph:=788721711
abbrev pi:=749731884
abbrev pj:=494141469
abbrev pk:=477102108
abbrev pl:=430231589
abbrev pn:=369190272
abbrev po:=143395
abbrev pp:=0x188058170240354d6ce7d2654818
abbrev pt:=65432190980
abbrev pu:=65431146300
abbrev pv:=54761045184
abbrev pw:=54525952050
abbrev py:=50478382016
abbrev p0:=50163878830
abbrev p1:=46171074603
abbrev p2:=45801799722
abbrev p3:=45108169344
abbrev p4:=45108166698
abbrev p5:=43593174170
abbrev p6:=39670775844
abbrev p7:=33806090271
abbrev p8:=32715694110
abbrev p9:=29451091995
abbrev qb:=28991139867
abbrev qc:=28353601536
abbrev qd:=26843648025
abbrev qe:=23628177430
abbrev qf:=15036113792
abbrev qg:=15036056462
abbrev qh:=13894680588
abbrev qi:=9052194
abbrev qj:=3407885
abbrev qk:=3194892
abbrev ql:=0x15404c15035c520624638c3cc
abbrev qm:=0x11c16412426832c47053ce450
abbrev qn:=0x110114258754950b70d6cf691
abbrev qo:=166440
abbrev qp:=141474
abbrev qq:=0x9c11a15b0dd5165d58228e1
abbrev qr:=0x951161570d46a17227636e0
abbrev qs:=0x228a38e3963965964925924
abbrev qt:=939753528
abbrev qu:=939527736
abbrev qv:=903303168
abbrev qw:=872418612
abbrev qx:=869216256
abbrev qy:=839065600
abbrev qz:=838860850
abbrev ra:=754977645
abbrev rb:=738377772
abbrev rc:=609419288
abbrev rd:=318844947
abbrev re:=201327372
abbrev rf:=0xfffffffffffffffffffff
abbrev rg:=9439524
abbrev rh:=167977
abbrev ri:=0x3ffff
abbrev rj:=0x13883c944b
abbrev rk:=0x14c35c53498cb44b7cf
abbrev rl:=0x14c15425035c52483ce
abbrev rm:=0x14805015845c538d699
abbrev rn:=0x14804c15425035c53ce
abbrev ro:=0x14804c15035c52483ce
abbrev rp:=0x13801422c35033c6549
abbrev rq:=0x12c18c32457c55cf4d1
abbrev rr:=0x12c14c34432453455cf
abbrev rs:=0x12001422c3503546246
abbrev rt:=0x10c17868477c98cb3cd
abbrev ru:=(iu,6)
abbrev rv:=(gz,6)
abbrev rx:=(iv,6)
abbrev ry:=(it,7)
abbrev rz:=(io,6)
abbrev sc:=(iw,7)
abbrev sd:=(ix,7)
abbrev se:=(ir,6)
abbrev sf:=(ix,6)
abbrev sg:=(2665,5)
abbrev sh:=(ir,7)
abbrev si:=(lj,2)
abbrev sj:=(32,1)
abbrev sk:=(16,0)
abbrev sn:=(iw,6)
abbrev so:=(li,3)
abbrev sp:=(gz,0)
abbrev sq:=(iu,12)
abbrev sr:=(8,1)
abbrev ss:=(4,0)
abbrev su:=(mr,6)
abbrev sv:=(mn,2)
abbrev sw:=(ly,3)
abbrev sx:=(lh,6)
abbrev sy:=(iw,8)
abbrev ta:=(it,6)
abbrev tb:=(io,8)
abbrev tc:=(io,7)
abbrev td:=(13089374268,8)
abbrev te:=(lf,10)
abbrev tf:=(po,5)
abbrev tg:=(oy,4)
abbrev th:=(np,6)
abbrev ti:=(lq,5)
abbrev tj:=(ke,1)
abbrev tk:=(jn,5)
abbrev tm:=(iv,7)
abbrev tn:=(ir,1)
abbrev tp:=(gn,0)
abbrev tq:=(2860,5)
abbrev tr:=(77843,4)
lemma If:g9 ni 285224993 570621970 jl=true:=by decide +kernel
lemma L9:g9 kd 25456677 639238146 gy=true:=by decide +kernel
lemma Ig:g9 oc 20820570113 8623554586 je=true:=by decide +kernel
lemma Ih:g9 qo 33312 133128 511=true:=by decide +kernel
lemma Ii:g9 oj 8413476 1706114 jl=true:=by decide +kernel
lemma Q6:g9 jx 6444606212 8591507594 jw=true:=by decide +kernel
lemma Ij:g9 10385895 8679781 1706114 je=true:=by decide +kernel
lemma Ik:g9 45108341376 2158010880 42950330496 jl=true:=by decide +kernel
lemma Cj:g9 lp 402711300 100730010 ig=true:=by decide +kernel
lemma Hr:g9 mf 41504 133258 mj=true:=by decide +kernel
lemma Hs:g9 112347 45633 66714 jl=true:=by decide +kernel
lemma Bv:g9 ou 45665 133258 jd=true:=by decide +kernel
lemma Bw:g9 lc 19595796512 34930360338 jd=true:=by decide +kernel
lemma I3:g9 ka 276848676 643498002 je=true:=by decide +kernel
lemma P9:g9 jz 19730047008 43520294938 gy=true:=by decide +kernel
lemma V7:g9 kr 413179936 575340570 gy=true:=by decide +kernel
lemma L5:g9 jy 6452994816 42951379072 gy=true:=by decide +kernel
lemma Ht:g9 py 7527002944 42951379072 jj=true:=by decide +kernel
lemma Bx:g9 kv 10543140 1703946 jd=true:=by decide +kernel
lemma t7:g9 jg 10543908 1706122 gy=true:=by decide +kernel
lemma Hu:g9 mc 10486564 1575050 jl=true:=by decide +kernel
lemma Hv:g9 oz 2155268 1573002 jd=true:=by decide +kernel
lemma L6:g9 kp 10810213 1706122 jj=true:=by decide +kernel
lemma I4:g9 jr 6576726820 43587340426 ie=true:=by decide +kernel
lemma F6:g9 js 24025031428 8690664602 g0=true:=by decide +kernel
lemma By:g9 mt 6452937508 42951248010 ig=true:=by decide +kernel
lemma Q0:g9 ji oe 43558898712 ie=true:=by decide +kernel
lemma L7:g9 kb 413139748 609225752 ig=true:=by decide +kernel
lemma Hw:g9 ph 151056421 637665290 jw=true:=by decide +kernel
lemma Q1:g9 ko 293892133 643498002 ie=true:=by decide +kernel
lemma Q2:g9 kl 293892416 643501184 g0=true:=by decide +kernel
lemma Q3:g9 kc 25117851653 8696365082 g0=true:=by decide +kernel
lemma Hx:g9 mu 3221271137 42949806218 gy=true:=by decide +kernel
lemma V8:g9 kg 19740532736 43525013504 ig=true:=by decide +kernel
lemma D5:g9 iy 413188132 rc ig=true:=by decide +kernel
lemma V9:g9 ju pl rc im=true:=by decide +kernel
lemma f7:g9 gs lu p5 fz=true:=by decide +kernel
def In:ℕ->ℕ->List (ℕ×ℕ)
 | 0,_=>[]
 | n+1,w=>(w % 64,(w/64) % 64)::In n (w/4096)
abbrev X (a:ℕ):=c8 a
abbrev z4 (m:ℕ):=AD j9 m
abbrev I8 (m:ℕ):=AI m (z4 m)
theorem a9 (a:ℕ) {m b k:ℕ} (h:b9 m (X b) k)
  (hc:(X a).all (fun x=>(X b).contains x)=true):b9 m (X a) k :=
 H2 hc h
abbrev J (m a k:ℕ):=b9 m (X a) k
theorem d5 (w m k a b:ℕ) (req:List ℕ) (h1:Y m (X b) k req) (h2:Y m (X a) k (w::req)) (hA:(X a).all (fun x=>x==w||(X b).contains x)=true:=by decide +kernel):Y m (X a) k req:=Go w hA h1 h2
theorem O {m a:ℕ} (code:ℕ) {src b k:ℕ} (h:b9 src (X b) k)
  (hc:Av (In (code.log2/12) code) m src (X a) (X b)=true:=by decide +kernel) :
  b9 m (X a) k:=Qn _ hc h
theorem c7 {m a k:ℕ} (bitMask:ℕ) (ps:List (ℕ×ℕ)) (hchk:o9 m (z4 m) (I8 m) bitMask (i0 ps.length) (l6 k ps) k ps=true) (hL:∀ p ∈ ps,b9 p.1 (X a) (p.2 - 1)) (hR:(((j4 m (z4 m) ps (X a)).sublists.filter (fun l=>m8 bitMask (i0 ps.length) (l6 k ps) k l)).map (fun l=>(⟨0,AJ (l6 k ps) (i8 l),l⟩:i3))).all (fun s=>!e7 m (z4 m) (I8 m) bitMask (i0 ps.length) k s.ls s.pz s.ws)=true:=by decide +kernel):b9 m (X a) k:=Ql hchk hL hR
theorem d0 {m a k:ℕ} (bitMask:ℕ) (ps:List (ℕ×ℕ)) (req:List ℕ) (hchk:o9 m (z4 m) (I8 m) bitMask (i0 ps.length) (l6 k ps) k ps=true) (hL:∀ p ∈ ps,b9 p.1 (X a) (p.2 - 1)) (hR:(((v4 m req (j4 m (z4 m) ps (X a))).filter (fun l=>n6 m req l&&m8 bitMask (i0 ps.length) (l6 k ps) k l)).map (fun l=>(⟨0,AJ (l6 k ps) (i8 l),l⟩:i3))).all (fun s=>!e7 m (z4 m) (I8 m) bitMask (i0 ps.length) k s.ls s.pz s.ws)=true:=by decide +kernel):Y m (X a) k req:=Fy hchk hL hR
theorem P7 {m a k:ℕ} (bitMask:ℕ) (ps:List (ℕ×ℕ)) (hchk:o9 m (z4 m) (I8 m) bitMask (i0 ps.length) (l6 k ps) k ps=true) (hL:∀ p ∈ ps,b9 p.1 (X a) (p.2 - 1)) (hOne:(let inpw:=j4 m (z4 m) ps (X a);if m8 bitMask (i0 ps.length) (l6 k ps) k inpw then !e7 m (z4 m) (I8 m) bitMask (i0 ps.length) k 0 (AJ (l6 k ps) (i8 inpw)) inpw else true)=true:=by decide +kernel):Y m (X a) k (X a):=Al hchk hL hOne
theorem g3 {m a k:ℕ} (bitMask:ℕ) (ps:List (ℕ×ℕ)) (hchk:o9 m (z4 m) (I8 m) bitMask (i0 ps.length) (l6 k ps) k ps=true) (hL:∀ p ∈ ps,b9 p.1 (X a) (p.2 - 1)) (hFail:!AE (AD (AJ (l6 k ps) (Cl m ps (X a))) (i0 ps.length)) (i0 ps.length)=true:=by decide +kernel):Y m (X a) k (X a):=Ox hchk hL hFail
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem Nn:j7 om 4095 5:=Fh Ae
theorem No:j7 pk 4095 5:=Fh Ae
theorem yD:j7 om 4095 5:=n0 0x8e0d615c3d445a3d15db Nn
theorem yE:j7 nh 4095 5:=n0 0x9c0c511a0db5165570dd No
theorem yF:j7 pi 4095 5:=n0 0x850dd11a09738245444355b58e59559c591 Nn
theorem G9:j7 gz 4095 7:=Fh (w9 yD (w9 yE (w9 yF (w9 No Ae))))
theorem yG:j7 iu 4095 7:=n0 0x970ce11d0e03e346254f59a6d10d5 G9
theorem yH:j7 io 4095 7:=n0 0x9c0c40d614e1603e146251a5420d45cf0dd6c55570d1543 G9
theorem yI:j7 iv 4095 7:=n0 0x850dd10e0971203e146350355b58f09568409c09151668251a G9
theorem yJ:j7 it 4095 7:=n0 0x8e0d615c0a23e146350f5db691 G9
theorem yK:j7 ir 4095 7:=n0 0x850c43a23e146350e56058f5d169d6dc557515 G9
theorem yM:j7 ix 4095 7:=n0 0x950d41161573a23e146368e6e071174f75a75c G9
theorem uY:j7 iw 4095 7:=n0 0x910e010e14f1221610a35045455835c26966d771575469c69d69b G9
def B1:List ℕ:=[0x0,lk,qq,0x9b11d15c0da5215a35e2560,qr,os,0x971141550d66a37207616e25215a35e2560,0xa01231620e16947177566d5,0x1141600da7157615e2,nn,nm,0xa215c0d66a36d7521,0x9711d0e36966e2560,0xa011a1600d46a171b7546d55235a35e05608228e1,0x9c1161620d669d7177636e25235a35e05608228e1,0x9b1211557207545a3]
abbrev N:List ℕ:=c8 3897
abbrev f0 (D:List ℕ) (k:ℕ) (q:List ℕ):=Y gr (D++N) k q
abbrev d9 (m:ℕ):=b9 gr N m
theorem yX:b9 gr (N) 0:=B0
theorem e6:T2 3897 dk:=(w9 G9 (w9 yG (w9 yH (w9 yI (w9 yJ (w9 yK (w9 yM (w9 uY Ae))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem uZ:Y gr (c8 3881) 10 [63,gq,gf,gw,gj,gb,gg]:=d6 (D:=[]) (S:=c8 3881) (fun p hp=>H2 (by decide +kernel) (e6 p hp)) dk
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem yN:j7 gr 3880 10:=d4 (d6 (D:=[]) (S:=c8 3880) (fun p hp=>H2 (by decide +kernel) (e6 p hp)) dk)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem Np:j7 gr 3873 10:=d4 (d6 (D:=[]) (S:=c8 3873) (fun p hp=>H2 (by decide +kernel) (e6 p hp)) dk)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem Nq:j7 gr 3625 10:=d4 (d6 (D:=[]) (S:=c8 3625) (fun p hp=>H2 (by decide +kernel) (e6 p hp)) dk)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem Nr:j7 gr 2857 10:=d4 (d6 (D:=[]) (S:=c8 2857) (fun p hp=>H2 (by decide +kernel) (e6 p hp)) dk)
theorem H0:j7 gr 3881 10:=d4 (V gg (n0 (M:=gr) (A:=c8 3369) lk Nr) (V gb (n0 (M:=gr) (A:=c8 1833) lk Nq) (V gj Nr (V gw Nq (V gf (n0 (M:=gr) (A:=c8 3849) lk Np) (V gq Np (V 63 yN uZ)))))))
theorem A8:j7 gr 3896 10:=n0 qq H0
theorem h7:j7 gr 2873 10:=n0 nn H0
theorem f2:j7 gr 3865 10:=n0 qr H0
theorem f3:j7 gr 3385 10:=n0 0x1141600da7157615e2 H0
theorem f6:j7 gr 1849 10:=n0 0xa215c0d66a36d7521 H0
theorem q5:j7 gr 3641 10:=n0 nm H0
theorem j6:j7 gr 3889 10:=n0 os H0
theorem l5:j7 gr 3881 10:=H0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem uL:f0 [16] 9 [16,gi,gq,gw,gb,gg,gf]:=d6 (e6) [(gz,7),(iu,7),tc,(iv,8),ry,sh,sd,sy]
theorem g6 (m:ℕ) (hm:m+1 ≤ 10) (hQ:d9 (m+0)):b9 gr (16::N) m:=d4 (V gf (E 16 (a6 f2 hm)) (V gg (E 16 (a6 f3 hm)) (V gb (E 16 (a6 f6 hm)) (V gw (E 16 (a6 q5 hm)) (V gq (E 16 (a6 j6 hm)) (V gi (E 16 (a6 l5 hm)) (V 16 hQ (e9 uL (by omega)))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem uM:f0 [4] 9 [4,gi,gq,gj,gb,gg,gf]:=d6 (e6) [(gz,7),(iu,7),tc,tm,(it,8),sh,sd,sy]
theorem g7 (m:ℕ) (hm:m+1 ≤ 10) (hQ:d9 (m+0)):b9 gr (4::N) m:=d4 (V gf (E 4 (a6 f2 hm)) (V gg (E 4 (a6 f3 hm)) (V gb (E 4 (a6 f6 hm)) (V gj (E 4 (a6 h7 hm)) (V gq (E 4 (a6 j6 hm)) (V gi (E 4 (a6 l5 hm)) (V 4 hQ (e9 uM (by omega)))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem uN:f0 [gz] 9 [gz,63,gi,gq,gw,gj,gb,gg]:=d6 (e6) [(gz,8),(iu,7),tc,tm,ry,sh,sd,sc]
theorem g8 (m:ℕ) (hm:m+1 ≤ 10) (hQ:d9 (m+0)):b9 gr (gz::N) m:=d4 (V gg (E gz (a6 f3 hm)) (V gb (E gz (a6 f6 hm)) (V gj (E gz (a6 h7 hm)) (V gw (E gz (a6 q5 hm)) (V gq (E gz (a6 j6 hm)) (V gi (E gz (a6 l5 hm)) (V 63 (E gz (a6 A8 hm)) (V gz hQ (e9 uN (by omega))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem uR:f0 [ja,gl] 8 [gl,ja,gq,gb,gg,gf]:=d6 (e6) [rv,ru,rz,tm,ry,se,sd,sc]
theorem Nu (m:ℕ) (hm:m+2 ≤ 10) (hQ:d9 (m+1)):b9 gr (ja::gl::N) m:=d4 (V gf (E ja (E gl (a6 f2 hm))) (V gg (E ja (E gl (a6 f3 hm))) (V gb (E ja (E gl (a6 f6 hm))) (V gq (E ja (E gl (a6 j6 hm))) (V ja (E gl hQ) (V gl (E ja hQ) (e9 uR (by omega))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem uS:f0 [iz,gl] 8 [gl,iz,gq,gj,gg,gf]:=d6 (e6) dv
theorem Nv (m:ℕ) (hm:m+2 ≤ 10) (hQ:d9 (m+1)):b9 gr (iz::gl::N) m:=d4 (V gf (E iz (E gl (a6 f2 hm))) (V gg (E iz (E gl (a6 f3 hm))) (V gj (E iz (E gl (a6 h7 hm))) (V gq (E iz (E gl (a6 j6 hm))) (V iz (E gl hQ) (V gl (E iz hQ) (e9 uS (by omega))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem uU:f0 [jq,gl] 8 [gl,jq,gq,gw,gg,gf]:=d6 (e6) [rv,ru,tc,tm,ta,se,sd,sc]
theorem yU (m:ℕ) (hm:m+2 ≤ 10) (hQ:d9 (m+1)):b9 gr (jq::gl::N) m:=d4 (V gf (E jq (E gl (a6 f2 hm))) (V gg (E jq (E gl (a6 f3 hm))) (V gw (E jq (E gl (a6 q5 hm))) (V gq (E jq (E gl (a6 j6 hm))) (V jq (E gl hQ) (V gl (E jq hQ) (e9 uU (by omega))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem uV:f0 [jc,gl] 8 [gl,jc,63,gi,gq,gw,gj,gb,gg,gf]:=d6 (e6) dt
theorem yV (m:ℕ) (hm:m+2 ≤ 10) (hQ:d9 (m+1)):b9 gr (jc::gl::N) m:=d4 (V gf (E jc (E gl (a6 f2 hm))) (V gg (E jc (E gl (a6 f3 hm))) (V gb (E jc (E gl (a6 f6 hm))) (V gj (E jc (E gl (a6 h7 hm))) (V gw (E jc (E gl (a6 q5 hm))) (V gq (E jc (E gl (a6 j6 hm))) (V gi (E gl (E jc (a6 l5 hm))) (V 63 (E gl (E jc (a6 A8 hm))) (V jc (E gl hQ) (V gl (E jc hQ) (e9 uV (by omega))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem uW:f0 [lw,gl] 8 [lw,gq,gj,gb,gg,gf]:=d6 (e6) dm
theorem yW (m:ℕ) (hm:m+2 ≤ 10) (hQ:d9 (m+1)):b9 gr (lw::gl::N) m:=d4 (V gf (E lw (E gl (a6 f2 hm))) (V gg (E lw (E gl (a6 f3 hm))) (V gb (E lw (E gl (a6 f6 hm))) (V gj (E lw (E gl (a6 h7 hm))) (V gq (E lw (E gl (a6 j6 hm))) (V lw (E gl hQ) (e9 uW (by omega))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem uX:f0 [gc,gl] 8 [gl,gc,gq,gj,gb,gg,gf]:=d6 (e6) [rv,ru,rz,rx,ry,se,sd,sy]
theorem Ag (m:ℕ) (hm:m+2 ≤ 10) (hQ:d9 (m+1)):b9 gr (gc::gl::N) m:=d4 (V gf (E gc (E gl (a6 f2 hm))) (V gg (E gc (E gl (a6 f3 hm))) (V gb (E gc (E gl (a6 f6 hm))) (V gj (E gc (E gl (a6 h7 hm))) (V gq (E gc (E gl (a6 j6 hm))) (V gc (E gl hQ) (V gl (E gc hQ) (e9 uX (by omega)))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem dY:f0 [il,gl] 8 [il,gq,gj,gb,gg,gf]:=d6 (e6) dm
theorem wX (m:ℕ) (hm:m+2 ≤ 10) (hQ:d9 (m+1)):b9 gr (il::gl::N) m:=d4 (V gf (E il (E gl (a6 f2 hm))) (V gg (E il (E gl (a6 f3 hm))) (V gb (E il (E gl (a6 f6 hm))) (V gj (E il (E gl (a6 h7 hm))) (V gq (E il (E gl (a6 j6 hm))) (V il (E gl hQ) (e9 dY (by omega))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem dZ:f0 [ik,gl] 8 [gl,ik,gw,gj,gg,gf]:=d6 (e6) dw
theorem Ey (m:ℕ) (hm:m+2 ≤ 10) (hQ:d9 (m+1)):b9 gr (ik::gl::N) m:=d4 (V gf (E ik (E gl (a6 f2 hm))) (V gg (E ik (E gl (a6 f3 hm))) (V gj (E ik (E gl (a6 h7 hm))) (V gw (E ik (E gl (a6 q5 hm))) (V ik (E gl hQ) (V gl (E ik hQ) (e9 dZ (by omega))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem eA:f0 [gk,gl] 8 [gl,gk,gw,gj,gb,gg,gf]:=d6 (e6) [rv,ru,rz,rx,ta,sh,sd,sy]
theorem Nd (m:ℕ) (hm:m+2 ≤ 10) (hQ:d9 (m+1)):b9 gr (gk::gl::N) m:=d4 (V gf (E gk (E gl (a6 f2 hm))) (V gg (E gk (E gl (a6 f3 hm))) (V gb (E gk (E gl (a6 f6 hm))) (V gj (E gk (E gl (a6 h7 hm))) (V gw (E gk (E gl (a6 q5 hm))) (V gk (E gl hQ) (V gl (E gk hQ) (e9 eA (by omega)))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem eB:f0 [ga,gl] 8 [gl,ga,gq,gj,gb,gg,gf]:=d6 (e6) [rv,ru,rz,rx,ry,se,(ix,8),sc]
theorem A4 (m:ℕ) (hm:m+2 ≤ 10) (hQ:d9 (m+1)):b9 gr (ga::gl::N) m:=d4 (V gf (E ga (E gl (a6 f2 hm))) (V gg (E ga (E gl (a6 f3 hm))) (V gb (E ga (E gl (a6 f6 hm))) (V gj (E ga (E gl (a6 h7 hm))) (V gq (E ga (E gl (a6 j6 hm))) (V ga (E gl hQ) (V gl (E ga hQ) (e9 eB (by omega)))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem eC:f0 [gn,gl] 8 [gl,gn,gj,gb,gg,gf]:=d6 (e6) ea
theorem T0 (m:ℕ) (hm:m+2 ≤ 10) (hQ:d9 (m+1)):b9 gr (gn::gl::N) m:=d4 (V gf (E gn (E gl (a6 f2 hm))) (V gg (E gn (E gl (a6 f3 hm))) (V gb (E gn (E gl (a6 f6 hm))) (V gj (E gn (E gl (a6 h7 hm))) (V gn (E gl hQ) (V gl (E gn hQ) (e9 eC (by omega))))))))
theorem uO:b9 gr (gl::N) 0:=B0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem uQ:w7 B1 gr (gl::N) [(ja::gl::N,[(ja,0),(ks,1)]),(iz::gl::N,[(iz,0),(lf,2)]),(jq::gl::N,[(jq,0),(lg,1)]),(jc::gl::N,[(jc,0)]),(lw::gl::N,[(lw,0),(268435472,2),(536870944,1),(134217736,3)]),(gc::gl::N,[(gc,0),(ic,2),(ii,1),(iq,3)]),(il::gl::N,[(il,0),(18190696508,2),(35374759996,1),(9598664764,3)]),(ik::gl::N,[(ik,0),(jb,2),(jo,1),(jn,3)]),(gk::gl::N,[(gk,0),(jv,2),tj,(jf,3)]),(ga::gl::N,[(ga,0),(gm,2),(gx,1),(gv,3)]),(gn::gl::N,[tp,(gh,2),(gu,1),(gp,3)]),(gl::4::N,[ss,sj,si,sw]),(gl::16::N,[sk,sr,sv,so]),(jc::16::N,[(nr,6),tg,(ld,7),(lm,5)]),(jc::4::N,[th,(pa,4),(mo,7),(mb,5)]),(gl::gz::N,[sp,tn]),(jq::gz::N,[sq,(io,10),(iv,13),(it,11)]),(jc::gz::N,eh)]=true:=by decide +kernel
theorem yT (m:ℕ) (hm:m+1 ≤ 10) (hQ:d9 (m+0)):b9 gr (gl::N) m:=match m,hm,hQ with
 | 0,_,_=>uO
 | m+1,hm,hQ=>A9 (E gl hQ) (U (Nu m (by omega) hQ) (U (Nv m (by omega) hQ) (U (yU m (by omega) hQ) (U (yV m (by omega) hQ) (U (yW m (by omega) hQ) (U (Ag m (by omega) hQ) (U (wX m (by omega) hQ) (U (Ey m (by omega) hQ) (U (Nd m (by omega) hQ) (U (A4 m (by omega) hQ) (U (T0 m (by omega) hQ) (U (E gl (g7 (m+1) (by omega) hQ)) (U (E gl (g6 (m+1) (by omega) hQ)) (U (E jc (g6 (m+1) (by omega) hQ)) (U (E jc (g7 (m+1) (by omega) hQ)) (U (E gl (g8 (m+1) (by omega) hQ)) (U (E jq (g8 (m+1) (by omega) hQ)) (U (E jc (g8 (m+1) (by omega) hQ)) n1)))))))))))))))))) uQ
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem eF:f0 [ja,gk] 8 [gk,ja,gi,gb,gg,gf]:=d6 (e6) dy
theorem wZ (m:ℕ) (hm:m+2 ≤ 10) (hQ:d9 (m+1)):b9 gr (ja::gk::N) m:=d4 (V gf (E ja (E gk (a6 f2 hm))) (V gg (E ja (E gk (a6 f3 hm))) (V gb (E ja (E gk (a6 f6 hm))) (V gi (E ja (E gk (a6 l5 hm))) (V ja (E gk hQ) (V gk (E ja hQ) (e9 eF (by omega))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem eG:f0 [iz,gk] 8 [gk,iz,gi,gj,gg,gf]:=d6 (e6) du
theorem xA (m:ℕ) (hm:m+2 ≤ 10) (hQ:d9 (m+1)):b9 gr (iz::gk::N) m:=d4 (V gf (E iz (E gk (a6 f2 hm))) (V gg (E iz (E gk (a6 f3 hm))) (V gj (E iz (E gk (a6 h7 hm))) (V gi (E iz (E gk (a6 l5 hm))) (V iz (E gk hQ) (V gk (E iz hQ) (e9 eG (by omega))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem eH:f0 [jf,gk] 8 [gk,jf,63,gi,gq,gw,gj,gb,gg,gf]:=d6 (e6) dt
theorem xB (m:ℕ) (hm:m+2 ≤ 10) (hQ:d9 (m+1)):b9 gr (jf::gk::N) m:=d4 (V gf (E jf (E gk (a6 f2 hm))) (V gg (E jf (E gk (a6 f3 hm))) (V gb (E jf (E gk (a6 f6 hm))) (V gj (E jf (E gk (a6 h7 hm))) (V gw (E jf (E gk (a6 q5 hm))) (V gq (E gk (E jf (a6 j6 hm))) (V gi (E jf (E gk (a6 l5 hm))) (V 63 (E gk (E jf (a6 A8 hm))) (V jf (E gk hQ) (V gk (E jf hQ) (e9 eH (by omega))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem eI:f0 [mi,gk] 8 [mi,gi,gj,gb,gg,gf]:=d6 (e6) dq
theorem xC (m:ℕ) (hm:m+2 ≤ 10) (hQ:d9 (m+1)):b9 gr (mi::gk::N) m:=d4 (V gf (E mi (E gk (a6 f2 hm))) (V gg (E mi (E gk (a6 f3 hm))) (V gb (E mi (E gk (a6 f6 hm))) (V gj (E mi (E gk (a6 h7 hm))) (V gi (E mi (E gk (a6 l5 hm))) (V mi (E gk hQ) (e9 eI (by omega))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem eJ:f0 [gc,gk] 8 [gk,gc,gi,gj,gb,gg,gf]:=d6 (e6) [rv,ru,rz,rx,ry,sh,sf,sy]
theorem Aa (m:ℕ) (hm:m+2 ≤ 10) (hQ:d9 (m+1)):b9 gr (gc::gk::N) m:=d4 (V gf (E gc (E gk (a6 f2 hm))) (V gg (E gc (E gk (a6 f3 hm))) (V gb (E gc (E gk (a6 f6 hm))) (V gj (E gc (E gk (a6 h7 hm))) (V gi (E gc (E gk (a6 l5 hm))) (V gc (E gk hQ) (V gk (E gc hQ) (e9 eJ (by omega)))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem eK:f0 [mh,gk] 8 [mh,gi,gw,gb,gg,gf]:=d6 (e6) dz
theorem xD (m:ℕ) (hm:m+2 ≤ 10) (hQ:d9 (m+1)):b9 gr (mh::gk::N) m:=d4 (V gf (E mh (E gk (a6 f2 hm))) (V gg (E mh (E gk (a6 f3 hm))) (V gb (E mh (E gk (a6 f6 hm))) (V gw (E mh (E gk (a6 q5 hm))) (V gi (E mh (E gk (a6 l5 hm))) (V mh (E gk hQ) (e9 eK (by omega))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem eL:f0 [ic,gk] 8 [gk,ic,gw,gb,gg,gf]:=d6 (e6) [rv,ru,rz,tm,ta,sh,sd,sc]
theorem Ez (m:ℕ) (hm:m+2 ≤ 10) (hQ:d9 (m+1)):b9 gr (ic::gk::N) m:=d4 (V gf (E ic (E gk (a6 f2 hm))) (V gg (E ic (E gk (a6 f3 hm))) (V gb (E ic (E gk (a6 f6 hm))) (V gw (E ic (E gk (a6 q5 hm))) (V ic (E gk hQ) (V gk (E ic hQ) (e9 eL (by omega))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem eM:f0 [iq,gk] 8 [gk,iq,gw,gj,gb,gf]:=d6 (e6) [rv,(iu,7),rz,rx,ta,sh,sd,sc]
theorem Ab (m:ℕ) (hm:m+2 ≤ 10) (hQ:d9 (m+1)):b9 gr (iq::gk::N) m:=d4 (V gf (E iq (E gk (a6 f2 hm))) (V gb (E iq (E gk (a6 f6 hm))) (V gj (E iq (E gk (a6 h7 hm))) (V gw (E iq (E gk (a6 q5 hm))) (V iq (E gk hQ) (V gk (E iq hQ) (e9 eM (by omega))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem eN:f0 [jk,gk] 8 [jk,gi,gj,gb,gg,gf]:=d6 (e6) dq
theorem xE (m:ℕ) (hm:m+2 ≤ 10) (hQ:d9 (m+1)):b9 gr (jk::gk::N) m:=d4 (V gf (E jk (E gk (a6 f2 hm))) (V gg (E jk (E gk (a6 f3 hm))) (V gb (E jk (E gk (a6 f6 hm))) (V gj (E jk (E gk (a6 h7 hm))) (V gi (E jk (E gk (a6 l5 hm))) (V jk (E gk hQ) (e9 eN (by omega))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem eO:f0 [kt,gk] 8 [kt,gi,gw,gj,gg,gf]:=d6 (e6) dx
theorem xF (m:ℕ) (hm:m+2 ≤ 10) (hQ:d9 (m+1)):b9 gr (kt::gk::N) m:=d4 (V gf (E kt (E gk (a6 f2 hm))) (V gg (E kt (E gk (a6 f3 hm))) (V gj (E kt (E gk (a6 h7 hm))) (V gw (E kt (E gk (a6 q5 hm))) (V gi (E kt (E gk (a6 l5 hm))) (V kt (E gk hQ) (e9 eO (by omega))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem eP:f0 [ii,gk] 8 [gk,ii,gi,gw,gj,gg,gf]:=d6 (e6) [rv,ru,tc,rx,ta,sh,sf,sy]
theorem Nf (m:ℕ) (hm:m+2 ≤ 10) (hQ:d9 (m+1)):b9 gr (ii::gk::N) m:=d4 (V gf (E ii (E gk (a6 f2 hm))) (V gg (E ii (E gk (a6 f3 hm))) (V gj (E ii (E gk (a6 h7 hm))) (V gw (E ii (E gk (a6 q5 hm))) (V gi (E ii (E gk (a6 l5 hm))) (V ii (E gk hQ) (V gk (E ii hQ) (e9 eP (by omega)))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem eQ:f0 [jv,gk] 8 [gk,jv,gw,gj,gb,gg,gf]:=d6 (e6) [rv,ru,rz,rx,ta,(ir,8),sd,sc]
theorem xG (m:ℕ) (hm:m+2 ≤ 10) (hQ:d9 (m+1)):b9 gr (jv::gk::N) m:=d4 (V gf (E jv (E gk (a6 f2 hm))) (V gg (E jv (E gk (a6 f3 hm))) (V gb (E jv (E gk (a6 f6 hm))) (V gj (E jv (E gk (a6 h7 hm))) (V gw (E jv (E gk (a6 q5 hm))) (V jv (E gk hQ) (V gk (E jv hQ) (e9 eQ (by omega)))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem eR:f0 [mg,gk] 8 [mg,gi,gw,gj,gg,gf]:=d6 (e6) dx
theorem xH (m:ℕ) (hm:m+2 ≤ 10) (hQ:d9 (m+1)):b9 gr (mg::gk::N) m:=d4 (V gf (E mg (E gk (a6 f2 hm))) (V gg (E mg (E gk (a6 f3 hm))) (V gj (E mg (E gk (a6 h7 hm))) (V gw (E mg (E gk (a6 q5 hm))) (V gi (E mg (E gk (a6 l5 hm))) (V mg (E gk hQ) (e9 eR (by omega))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem eS:f0 [kn,gk] 8 [kn,gi,gw,gb,gg,gf]:=d6 (e6) dz
theorem xI (m:ℕ) (hm:m+2 ≤ 10) (hQ:d9 (m+1)):b9 gr (kn::gk::N) m:=d4 (V gf (E kn (E gk (a6 f2 hm))) (V gg (E kn (E gk (a6 f3 hm))) (V gb (E kn (E gk (a6 f6 hm))) (V gw (E kn (E gk (a6 q5 hm))) (V gi (E kn (E gk (a6 l5 hm))) (V kn (E gk hQ) (e9 eS (by omega))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem eT:f0 [gm,gk] 8 [gk,gm,gi,gw,gb,gg,gf]:=d6 (e6) [rv,ru,rz,tm,ta,sh,sf,sy]
theorem w8 (m:ℕ) (hm:m+2 ≤ 10) (hQ:d9 (m+1)):b9 gr (gm::gk::N) m:=d4 (V gf (E gm (E gk (a6 f2 hm))) (V gg (E gm (E gk (a6 f3 hm))) (V gb (E gm (E gk (a6 f6 hm))) (V gw (E gm (E gk (a6 q5 hm))) (V gi (E gm (E gk (a6 l5 hm))) (V gm (E gk hQ) (V gk (E gm hQ) (e9 eT (by omega)))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem eU:f0 [gn,gk] 8 [gk,gn,gi,gj,gb,gg,gf]:=d6 (e6) [rv,ru,rz,rx,ry,(ir,8),sf,sc]
theorem G8 (m:ℕ) (hm:m+2 ≤ 10) (hQ:d9 (m+1)):b9 gr (gn::gk::N) m:=d4 (V gf (E gn (E gk (a6 f2 hm))) (V gg (E gn (E gk (a6 f3 hm))) (V gb (E gn (E gk (a6 f6 hm))) (V gj (E gn (E gk (a6 h7 hm))) (V gi (E gn (E gk (a6 l5 hm))) (V gn (E gk hQ) (V gk (E gn hQ) (e9 eU (by omega)))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem eV:f0 [ga,gk] 8 [gk,ga,gj,gb,gg,gf]:=d6 (e6) ea
theorem T1 (m:ℕ) (hm:m+2 ≤ 10) (hQ:d9 (m+1)):b9 gr (ga::gk::N) m:=d4 (V gf (E ga (E gk (a6 f2 hm))) (V gg (E ga (E gk (a6 f3 hm))) (V gb (E ga (E gk (a6 f6 hm))) (V gj (E ga (E gk (a6 h7 hm))) (V ga (E gk hQ) (V gk (E ga hQ) (e9 eV (by omega))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem eW:f0 [gx,gk] 8 [gk,gx,gw,gj,gg,gf]:=d6 (e6) dw
theorem Fa (m:ℕ) (hm:m+2 ≤ 10) (hQ:d9 (m+1)):b9 gr (gx::gk::N) m:=d4 (V gf (E gx (E gk (a6 f2 hm))) (V gg (E gx (E gk (a6 f3 hm))) (V gj (E gx (E gk (a6 h7 hm))) (V gw (E gx (E gk (a6 q5 hm))) (V gx (E gk hQ) (V gk (E gx hQ) (e9 eW (by omega))))))))
theorem eD:b9 gr (gk::N) 0:=B0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem eE:w7 B1 gr (gk::N) [(ja::gk::N,[(ja,0),(lf,4)]),(iz::gk::N,[(iz,0),(ks,4)]),(jf::gk::N,[(jf,0)]),(mi::gk::N,[(mi,0),(2097160,4)]),(gc::gk::N,[(gc,0),(jb,4)]),(mh::gk::N,[(mh,0)]),(ic::gk::N,[(ic,0),(jn,4)]),(iq::gk::N,[(iq,0),(jo,4)]),(jk::gk::N,[(jk,0),(8739881020,4)]),(kt::gk::N,[(kt,0)]),(ii::gk::N,[(ii,0),(ik,4)]),(jv::gk::N,[(jv,0),(ke,4)]),(mg::gk::N,[(mg,0)]),(kn::gk::N,[(kn,0)]),(gm::gk::N,[(gm,0),(gh,4)]),(gn::gk::N,[tp,(gv,4)]),(ga::gk::N,[(ga,0),(gp,4)]),(gx::gk::N,[(gx,0),(gu,4)]),(gk::4::N,[ss,(pa,4)]),(gk::16::N,[sk,tg]),(ke::4::N,[sj,th]),(ke::16::N,[sr,(nr,6)]),(jv::16::N,[sv,(lm,5)]),(jv::4::N,[si,(mb,5)]),(jf::16::N,[so,(ld,7)]),(jf::4::N,[sw,(mo,7)]),(gk::gl::N,[(gl,0),(jc,4)]),(gk::gz::N,[sp,(ix,4)]),(iz::gl::N,[(jq,9)]),(iz::gz::N,[sq,(it,9)]),(ja::gl::N,[(lg,8)]),(ja::gz::N,[tb]),(ks::gz::N,[(iv,13)]),(ke::gz::N,[tn,sn])]=true:=by decide +kernel
theorem wY (m:ℕ) (hm:m+1 ≤ 10) (hQ:d9 (m+0)):b9 gr (gk::N) m:=match m,hm,hQ with
 | 0,_,_=>eD
 | m+1,hm,hQ=>A9 (E gk hQ) (U (wZ m (by omega) hQ) (U (xA m (by omega) hQ) (U (xB m (by omega) hQ) (U (xC m (by omega) hQ) (U (Aa m (by omega) hQ) (U (xD m (by omega) hQ) (U (Ez m (by omega) hQ) (U (Ab m (by omega) hQ) (U (xE m (by omega) hQ) (U (xF m (by omega) hQ) (U (Nf m (by omega) hQ) (U (xG m (by omega) hQ) (U (xH m (by omega) hQ) (U (xI m (by omega) hQ) (U (w8 m (by omega) hQ) (U (G8 m (by omega) hQ) (U (T1 m (by omega) hQ) (U (Fa m (by omega) hQ) (U (E gk (g7 (m+1) (by omega) hQ)) (U (E gk (g6 (m+1) (by omega) hQ)) (U (E ke (g7 (m+1) (by omega) hQ)) (U (E ke (g6 (m+1) (by omega) hQ)) (U (E jv (g6 (m+1) (by omega) hQ)) (U (E jv (g7 (m+1) (by omega) hQ)) (U (E jf (g6 (m+1) (by omega) hQ)) (U (E jf (g7 (m+1) (by omega) hQ)) (U (Nd m (by omega) hQ) (U (E gk (g8 (m+1) (by omega) hQ)) (U (Nv m (by omega) hQ) (U (E iz (g8 (m+1) (by omega) hQ)) (U (Nu m (by omega) hQ) (U (E ja (g8 (m+1) (by omega) hQ)) (U (E ks (g8 (m+1) (by omega) hQ)) (U (E ke (g8 (m+1) (by omega) hQ)) n1)))))))))))))))))))))))))))))))))) eE
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem eZ:f0 [il,gc] 8 [il,gq,gj,gb,gg,gf]:=d6 (e6) dm
theorem Fb (m:ℕ) (hm:m+2 ≤ 10) (hQ:d9 (m+1)):b9 gr (il::gc::N) m:=d4 (V gf (E il (E gc (a6 f2 hm))) (V gg (E il (E gc (a6 f3 hm))) (V gb (E il (E gc (a6 f6 hm))) (V gj (E il (E gc (a6 h7 hm))) (V gq (E il (E gc (a6 j6 hm))) (V il (E gc hQ) (e9 eZ (by omega))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fB:f0 [jk,gc] 8 [jk,gi,gj,gb,gg,gf]:=d6 (e6) dq
theorem Fc (m:ℕ) (hm:m+2 ≤ 10) (hQ:d9 (m+1)):b9 gr (jk::gc::N) m:=d4 (V gf (E jk (E gc (a6 f2 hm))) (V gg (E jk (E gc (a6 f3 hm))) (V gb (E jk (E gc (a6 f6 hm))) (V gj (E jk (E gc (a6 h7 hm))) (V gi (E jk (E gc (a6 l5 hm))) (V jk (E gc hQ) (e9 fB (by omega))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fC:f0 [kk,gc] 8 [kk,gi,gq,gj,gg,gf]:=d6 (e6) [rv,ru,tc,rx,ry,se,sf,sc]
theorem Fd (m:ℕ) (hm:m+2 ≤ 10) (hQ:d9 (m+1)):b9 gr (kk::gc::N) m:=d4 (V gf (E kk (E gc (a6 f2 hm))) (V gg (E kk (E gc (a6 f3 hm))) (V gj (E kk (E gc (a6 h7 hm))) (V gq (E kk (E gc (a6 j6 hm))) (V gi (E kk (E gc (a6 l5 hm))) (V kk (E gc hQ) (e9 fC (by omega))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fD:f0 [ii,gc] 8 [gc,ii,gi,gq,gj,gg,gf]:=d6 (e6) [rv,ru,tc,rx,ry,se,sf,sy]
theorem Fe (m:ℕ) (hm:m+2 ≤ 10) (hQ:d9 (m+1)):b9 gr (ii::gc::N) m:=d4 (V gf (E ii (E gc (a6 f2 hm))) (V gg (E ii (E gc (a6 f3 hm))) (V gj (E ii (E gc (a6 h7 hm))) (V gq (E ii (E gc (a6 j6 hm))) (V gi (E ii (E gc (a6 l5 hm))) (V ii (E gc hQ) (V gc (E ii hQ) (e9 fD (by omega)))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fE:f0 [gn,gc] 8 [gc,gn,gi,gj,gb,gg,gf]:=d6 (e6) [rv,ru,rz,rx,(it,8),sh,sf,sc]
theorem s9 (m:ℕ) (hm:m+2 ≤ 10) (hQ:d9 (m+1)):b9 gr (gn::gc::N) m:=d4 (V gf (E gn (E gc (a6 f2 hm))) (V gg (E gn (E gc (a6 f3 hm))) (V gb (E gn (E gc (a6 f6 hm))) (V gj (E gn (E gc (a6 h7 hm))) (V gi (E gn (E gc (a6 l5 hm))) (V gn (E gc hQ) (V gc (E gn hQ) (e9 fE (by omega)))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fF:f0 [ga,gc] 8 [gc,ga,gq,gj,gb,gg,gf]:=d6 (e6) [rv,ru,rz,rx,(it,8),se,sd,sc]
theorem E5 (m:ℕ) (hm:m+2 ≤ 10) (hQ:d9 (m+1)):b9 gr (ga::gc::N) m:=d4 (V gf (E ga (E gc (a6 f2 hm))) (V gg (E ga (E gc (a6 f3 hm))) (V gb (E ga (E gc (a6 f6 hm))) (V gj (E ga (E gc (a6 h7 hm))) (V gq (E ga (E gc (a6 j6 hm))) (V ga (E gc hQ) (V gc (E ga hQ) (e9 fF (by omega)))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fG:f0 [gx,gc] 8 [gc,gx,gq,gj,gg,gf]:=d6 (e6) dv
theorem J3 (m:ℕ) (hm:m+2 ≤ 10) (hQ:d9 (m+1)):b9 gr (gx::gc::N) m:=d4 (V gf (E gx (E gc (a6 f2 hm))) (V gg (E gx (E gc (a6 f3 hm))) (V gj (E gx (E gc (a6 h7 hm))) (V gq (E gx (E gc (a6 j6 hm))) (V gx (E gc hQ) (V gc (E gx hQ) (e9 fG (by omega))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fH:f0 [gh,gc] 8 [gc,gh,gi,gb,gg,gf]:=d6 (e6) dy
theorem Ff (m:ℕ) (hm:m+2 ≤ 10) (hQ:d9 (m+1)):b9 gr (gh::gc::N) m:=d4 (V gf (E gh (E gc (a6 f2 hm))) (V gg (E gh (E gc (a6 f3 hm))) (V gb (E gh (E gc (a6 f6 hm))) (V gi (E gh (E gc (a6 l5 hm))) (V gh (E gc hQ) (V gc (E gh hQ) (e9 fH (by omega))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fI:f0 [kh,gc] 8 [kh,gi,gq,gj,gb,gg,gf]:=d6 (e6) [rv,ru,rz,rx,ry,se,sf,sc]
theorem Ng (m:ℕ) (hm:m+2 ≤ 10) (hQ:d9 (m+1)):b9 gr (kh::gc::N) m:=d4 (V gf (E kh (E gc (a6 f2 hm))) (V gg (E kh (E gc (a6 f3 hm))) (V gb (E kh (E gc (a6 f6 hm))) (V gj (E kh (E gc (a6 h7 hm))) (V gq (E kh (E gc (a6 j6 hm))) (V gi (E kh (E gc (a6 l5 hm))) (V kh (E gc hQ) (e9 fI (by omega)))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fJ:f0 [ik,gc] 8 [gc,ik,gi,gj,gg,gf]:=d6 (e6) du
theorem Nh (m:ℕ) (hm:m+2 ≤ 10) (hQ:d9 (m+1)):b9 gr (ik::gc::N) m:=d4 (V gf (E ik (E gc (a6 f2 hm))) (V gg (E ik (E gc (a6 f3 hm))) (V gj (E ik (E gc (a6 h7 hm))) (V gi (E ik (E gc (a6 l5 hm))) (V ik (E gc hQ) (V gc (E ik hQ) (e9 fJ (by omega))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fK:f0 [gu,gc] 8 [gc,gu,gi,gq,gj,gg]:=d6 (e6) [(gz,7),ru,tc,rx,ry,se,sf,sc]
theorem Ni (m:ℕ) (hm:m+2 ≤ 10) (hQ:d9 (m+1)):b9 gr (gu::gc::N) m:=d4 (V gg (E gu (E gc (a6 f3 hm))) (V gj (E gu (E gc (a6 h7 hm))) (V gq (E gu (E gc (a6 j6 hm))) (V gi (E gu (E gc (a6 l5 hm))) (V gu (E gc hQ) (V gc (E gu hQ) (e9 fK (by omega))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fL:f0 [iq,gc] 8 [gc,iq,gq,gj,gb,gf]:=d6 (e6) [rv,(iu,7),rz,rx,ry,se,sd,sc]
theorem xK (m:ℕ) (hm:m+2 ≤ 10) (hQ:d9 (m+1)):b9 gr (iq::gc::N) m:=d4 (V gf (E iq (E gc (a6 f2 hm))) (V gb (E iq (E gc (a6 f6 hm))) (V gj (E iq (E gc (a6 h7 hm))) (V gq (E iq (E gc (a6 j6 hm))) (V iq (E gc hQ) (V gc (E iq hQ) (e9 fL (by omega))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fP:f0 [jt,ic,gc] 7 [jt,gq,gb,gg,gf]:=d6 (e6) dn
theorem xM (m:ℕ) (hm:m+3 ≤ 10) (hQ:d9 (m+2)):b9 gr (jt::ic::gc::N) m:=d4 (V gf (E jt (E ic (E gc (a6 f2 hm)))) (V gg (E jt (E ic (E gc (a6 f3 hm)))) (V gb (E jt (E ic (E gc (a6 f6 hm)))) (V gq (E jt (E ic (E gc (a6 j6 hm)))) (V jt (E ic (E gc hQ)) (e9 fP (by omega)))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fQ:f0 [lz,ic,gc] 7 [lz,gq,gb,gg,gf]:=d6 (e6) dn
theorem xN (m:ℕ) (hm:m+3 ≤ 10) (hQ:d9 (m+2)):b9 gr (lz::ic::gc::N) m:=d4 (V gf (E lz (E ic (E gc (a6 f2 hm)))) (V gg (E lz (E ic (E gc (a6 f3 hm)))) (V gb (E lz (E ic (E gc (a6 f6 hm)))) (V gq (E lz (E ic (E gc (a6 j6 hm)))) (V lz (E ic (E gc hQ)) (e9 fQ (by omega)))))))
theorem fM:b9 gr (ic::gc::N) 0:=B0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fN:w7 B1 gr (ic::gc::N) [(jt::ic::gc::N,[(jt,0)]),(lz::ic::gc::N,[(lz,0)]),(ic::gc::4::N,[ss,si]),(ic::gc::16::N,[sk,sv]),(iq::ii::4::N,[sj,sw]),(iq::ii::16::N,[sr,so]),(ic::gc::gl::N,[(gl,0)]),(jb::jn::16::N,fy),(jb::jn::4::N,fx),(ic::gc::gk::N,fu),(ic::gc::gz::N,[sp]),(ik::jo::4::N,fm),(jb::gn::gc::N,[(ga,14),(gm,8)]),(ic::il::gc::N,fj),(ic::gn::gc::N,fl),(ic::jk::gc::N,[(jk,0),(18202230800,2)]),(jb::gc::gk::N,[(ja,8)]),(jb::jk::gc::N,[(21815623740,8),(jh,14)]),(ik::jo::16::N,fo),(ic::ii::gc::N,[(ii,0),(iq,2)]),(jb::ga::gc::N,fd),(ic::ik::gc::N,[(ik,0),(jb,2)]),(ik::ic::gk::N,[(iz,12),te]),(ic::kk::gc::N,[(kk,0),(26782728216,2)]),(jb::gc::gl::N,[(jq,14),(lg,8)]),(jb::il::gc::N,[(52558823472,14),td]),(ic::ik::gz::N,ek),(jo::iq::gk::N,[(ks,9)]),(ic::kh::gc::N,[(47256174636,2),(kh,0)]),(jn::ii::gz::N,el),(ii::iq::gk::N,[tj,(jf,3)]),(iq::ii::gz::N,[tn]),(jb::ii::gc::N,[(jo,8),(jn,14)]),(jb::kk::gc::N,[(64492666940,8),(65435336720,14)]),(jb::gx::gc::N,[(gu,14),(gp,8)]),(jo::ik::gl::N,[(jc,5)]),(jn::jb::gz::N,eh)]=true:=by decide +kernel
theorem xL (m:ℕ) (hm:m+2 ≤ 10) (hQ:d9 (m+1)):b9 gr (ic::gc::N) m:=match m,hm,hQ with
 | 0,_,_=>fM
 | m+1,hm,hQ=>A9 (E ic (E gc hQ)) (U (xM m (by omega) hQ) (U (xN m (by omega) hQ) (U (E ic (E gc (g7 (m+2) (by omega) hQ))) (U (E ic (E gc (g6 (m+2) (by omega) hQ))) (U (E iq (E ii (g7 (m+2) (by omega) hQ))) (U (E iq (E ii (g6 (m+2) (by omega) hQ))) (U (E ic (Ag (m+1) (by omega) hQ)) (U (E jb (E jn (g6 (m+2) (by omega) hQ))) (U (E jb (E jn (g7 (m+2) (by omega) hQ))) (U (E ic (Aa (m+1) (by omega) hQ)) (U (E ic (E gc (g8 (m+2) (by omega) hQ))) (U (E ik (E jo (g7 (m+2) (by omega) hQ))) (U (E jb (s9 (m+1) (by omega) hQ)) (U (E ic (Fb (m+1) (by omega) hQ)) (U (E ic (s9 (m+1) (by omega) hQ)) (U (E ic (Fc (m+1) (by omega) hQ)) (U (E jb (Aa (m+1) (by omega) hQ)) (U (E jb (Fc (m+1) (by omega) hQ)) (U (E ik (E jo (g6 (m+2) (by omega) hQ))) (U (E ic (Fe (m+1) (by omega) hQ)) (U (E jb (E5 (m+1) (by omega) hQ)) (U (E ic (Nh (m+1) (by omega) hQ)) (U (E ik (Ez (m+1) (by omega) hQ)) (U (E ic (Fd (m+1) (by omega) hQ)) (U (E jb (Ag (m+1) (by omega) hQ)) (U (E jb (Fb (m+1) (by omega) hQ)) (U (E ic (E ik (g8 (m+2) (by omega) hQ))) (U (E jo (Ab (m+1) (by omega) hQ)) (U (E ic (Ng (m+1) (by omega) hQ)) (U (E jn (E ii (g8 (m+2) (by omega) hQ))) (U (E ii (Ab (m+1) (by omega) hQ)) (U (E iq (E ii (g8 (m+2) (by omega) hQ))) (U (E jb (Fe (m+1) (by omega) hQ)) (U (E jb (Fd (m+1) (by omega) hQ)) (U (E jb (J3 (m+1) (by omega) hQ)) (U (E jo (Ey (m+1) (by omega) hQ)) (U (E jn (E jb (g8 (m+2) (by omega) hQ))) n1))))))))))))))))))))))))))))))))))))) fN
theorem eX:b9 gr (gc::N) 0:=B0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem eY:w7 B1 gr (gc::N) [(il::gc::N,[(il,0),td]),(jk::gc::N,[(jk,0),(21815623740,8)]),(kk::gc::N,[(kk,0),(64492666940,8)]),(ii::gc::N,[(ii,0),(jo,8)]),(gn::gc::N,[tp,(gm,8)]),(ga::gc::N,[(ga,0),(gv,8)]),(gx::gc::N,[(gx,0),(gp,8)]),(gh::gc::N,[(gh,0)]),(kh::gc::N,[(kh,0)]),(ik::gc::N,[(ik,0),tk]),(gu::gc::N,[(gu,0)]),(iq::gc::N,[(iq,0)]),(ic::gc::N,[(ic,0),(jb,8)]),(gc::4::N,[ss]),(gc::16::N,[sk,(nr,8)]),(ii::4::N,[sj,(mo,13)]),(ii::16::N,[sr,(mn,13)]),(ic::4::N,[si,(pa,10)]),(iq::16::N,[so,(lm,15)]),(iq::4::N,[sw]),(gc::gl::N,fq),(jb::16::N,[tg]),(jn::4::N,[th,(mb,11)]),(gc::gk::N,[(gk,0),(ja,8)]),(ic::gk::N,[(jv,2),te]),(gc::gz::N,[sp,tb]),(jo::16::N,[(ld,7)]),(ii::gk::N,[(iz,13),tj]),(ik::gl::N,[(jq,12),(jc,5)]),(ik::gz::N,[sq,(ix,5)]),(iq::gk::N,[(ks,15),(jf,3)]),(ii::gz::N,[(iv,13),tn]),(jo::gz::N,[(it,9),sc])]=true:=by decide +kernel
theorem xJ (m:ℕ) (hm:m+1 ≤ 10) (hQ:d9 (m+0)):b9 gr (gc::N) m:=match m,hm,hQ with
 | 0,_,_=>eX
 | m+1,hm,hQ=>A9 (E gc hQ) (U (Fb m (by omega) hQ) (U (Fc m (by omega) hQ) (U (Fd m (by omega) hQ) (U (Fe m (by omega) hQ) (U (s9 m (by omega) hQ) (U (E5 m (by omega) hQ) (U (J3 m (by omega) hQ) (U (Ff m (by omega) hQ) (U (Ng m (by omega) hQ) (U (Nh m (by omega) hQ) (U (Ni m (by omega) hQ) (U (xK m (by omega) hQ) (U (xL m (by omega) hQ) (U (E gc (g7 (m+1) (by omega) hQ)) (U (E gc (g6 (m+1) (by omega) hQ)) (U (E ii (g7 (m+1) (by omega) hQ)) (U (E ii (g6 (m+1) (by omega) hQ)) (U (E ic (g7 (m+1) (by omega) hQ)) (U (E iq (g6 (m+1) (by omega) hQ)) (U (E iq (g7 (m+1) (by omega) hQ)) (U (Ag m (by omega) hQ) (U (E jb (g6 (m+1) (by omega) hQ)) (U (E jn (g7 (m+1) (by omega) hQ)) (U (Aa m (by omega) hQ) (U (Ez m (by omega) hQ) (U (E gc (g8 (m+1) (by omega) hQ)) (U (E jo (g6 (m+1) (by omega) hQ)) (U (Nf m (by omega) hQ) (U (Ey m (by omega) hQ) (U (E ik (g8 (m+1) (by omega) hQ)) (U (Ab m (by omega) hQ) (U (E ii (g8 (m+1) (by omega) hQ)) (U (E jo (g8 (m+1) (by omega) hQ)) n1))))))))))))))))))))))))))))))))) eY
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fT:f0 [il,ga] 8 [il,gq,gj,gb,gg,gf]:=d6 (e6) dm
theorem A5 (m:ℕ) (hm:m+2 ≤ 10) (hQ:d9 (m+1)):b9 gr (il::ga::N) m:=d4 (V gf (E il (E ga (a6 f2 hm))) (V gg (E il (E ga (a6 f3 hm))) (V gb (E il (E ga (a6 f6 hm))) (V gj (E il (E ga (a6 h7 hm))) (V gq (E il (E ga (a6 j6 hm))) (V il (E ga hQ) (e9 fT (by omega))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fU:f0 [jh,ga] 8 [jh,63,gq,gb,gg,gf]:=d6 (e6) [rv,ru,rz,tm,ry,se,sd,sn]
theorem A6 (m:ℕ) (hm:m+2 ≤ 10) (hQ:d9 (m+1)):b9 gr (jh::ga::N) m:=d4 (V gf (E jh (E ga (a6 f2 hm))) (V gg (E jh (E ga (a6 f3 hm))) (V gb (E jh (E ga (a6 f6 hm))) (V gq (E jh (E ga (a6 j6 hm))) (V 63 (E jh (E ga (a6 A8 hm))) (V jh (E ga hQ) (e9 fU (by omega))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fV:f0 [jm,ga] 8 [jm,63,gj,gb,gg,gf]:=d6 (e6) [rv,ru,rz,rx,ry,sh,sd,sn]
theorem A7 (m:ℕ) (hm:m+2 ≤ 10) (hQ:d9 (m+1)):b9 gr (jm::ga::N) m:=d4 (V gf (E jm (E ga (a6 f2 hm))) (V gg (E jm (E ga (a6 f3 hm))) (V gb (E jm (E ga (a6 f6 hm))) (V gj (E jm (E ga (a6 h7 hm))) (V 63 (E jm (E ga (a6 A8 hm))) (V jm (E ga hQ) (e9 fV (by omega))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fW:f0 [jp,ga] 8 [jp,63,gq,gj,gb,gg,gf]:=d6 (e6) [rv,ru,rz,rx,ry,se,sd,sn]
theorem J4 (m:ℕ) (hm:m+2 ≤ 10) (hQ:d9 (m+1)):b9 gr (jp::ga::N) m:=d4 (V gf (E jp (E ga (a6 f2 hm))) (V gg (E jp (E ga (a6 f3 hm))) (V gb (E jp (E ga (a6 f6 hm))) (V gj (E jp (E ga (a6 h7 hm))) (V gq (E jp (E ga (a6 j6 hm))) (V 63 (E jp (E ga (a6 A8 hm))) (V jp (E ga hQ) (e9 fW (by omega)))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fZ:f0 [gh,gn,ga] 7 [ga,gn,gh,63,gb,gg,gf]:=d6 (e6) [(gz,5),(iu,5),(io,5),rx,ry,sh,sf,(iw,5)]
theorem Fg (m:ℕ) (hm:m+3 ≤ 10) (hQ:d9 (m+2)):b9 gr (gh::gn::ga::N) m:=d4 (V gf (E gh (E gn (E ga (a6 f2 hm)))) (V gg (E gh (E gn (E ga (a6 f3 hm)))) (V gb (E gh (E gn (E ga (a6 f6 hm)))) (V 63 (E gh (E gn (E ga (a6 A8 hm)))) (V gh (E gn (E ga hQ)) (V gn (E gh (E ga hQ)) (V ga (E gh (E gn hQ)) (e9 fZ (by omega)))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem gB:f0 [gv,gn,ga] 7 [ga,gn,gv,gj,gb,gf]:=d6 (e6) [(gz,5),ru,(io,5),(iv,5),ry,se,sf,sn]
theorem Ac (m:ℕ) (hm:m+3 ≤ 10) (hQ:d9 (m+2)):b9 gr (gv::gn::ga::N) m:=d4 (V gf (E gv (E gn (E ga (a6 f2 hm)))) (V gb (E gv (E gn (E ga (a6 f6 hm)))) (V gj (E gv (E gn (E ga (a6 h7 hm)))) (V gv (E gn (E ga hQ)) (V gn (E gv (E ga hQ)) (V ga (E gv (E gn hQ)) (e9 gB (by omega))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem gC:f0 [gm,gn,ga] 7 [ga,gn,gm,gb,gg,gf]:=d6 (e6) [(gz,5),(iu,5),(io,5),rx,ry,se,sf,sn]
theorem Ad (m:ℕ) (hm:m+3 ≤ 10) (hQ:d9 (m+2)):b9 gr (gm::gn::ga::N) m:=d4 (V gf (E gm (E gn (E ga (a6 f2 hm)))) (V gg (E gm (E gn (E ga (a6 f3 hm)))) (V gb (E gm (E gn (E ga (a6 f6 hm)))) (V gm (E gn (E ga hQ)) (V gn (E gm (E ga hQ)) (V ga (E gm (E gn hQ)) (e9 gC (by omega))))))))
theorem fX:b9 gr (gn::ga::N) 0:=B0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fY:w7 B1 gr (gn::ga::N) [(gh::gn::ga::N,[(gh,0),(gx,7)]),(gv::gn::ga::N,[(gv,0),(gp,7)]),(gm::gn::ga::N,[(gm,0),(gu,7)]),(gn::ga::4::N,[ss,(mo,7)]),(gn::ga::16::N,[sk,(ld,7)]),(gu::gx::4::N,[sj,(mb,5)]),(gu::gx::16::N,[sr,(lm,5)]),(gh::gm::16::N,[sv,(nr,6)]),(gh::gm::4::N,[si,th]),(gp::gv::16::N,[so,tg]),(gp::gv::4::N,[sw,(pa,4)]),(gn::ga::gl::N,[(gl,0),(jc,7)]),(ga::gn::gk::N,[(gk,0),(jf,7)]),(gh::gm::gk::N,[(jv,2)]),(gn::ga::gz::N,[sp,sc]),(ga::gn::gc::N,[(gc,0),(jo,7)]),(gn::il::ga::N,[(il,0),(64507346948,7)]),(gx::jh::ga::N,[(jk,10),(pt,15)]),(gn::jm::ga::N,[(jm,0)]),(gh::gn::gc::N,[(ic,14),(ik,12)]),(gv::gm::gk::N,[(ja,8),(iz,13)]),(gn::jh::ga::N,[(jh,0),(39274414116,7)]),(gx::jm::ga::N,[(21826109460,10),(p6,15)]),(gu::gx::gc::N,[(ii,1),tk]),(gh::gn::gl::N,[(jq,12)]),(gn::gh::gz::N,[sq]),(gx::ga::gc::N,[(iq,15),(jb,10)]),(gx::ga::gl::N,[(lg,10)]),(gx::il::ga::N,[(qh,15),(13101957132,10)]),(gx::ga::gk::N,[te,(ks,15)]),(gm::gv::gz::N,[tb,(iv,13)]),(gn::jp::ga::N,[(61069066296,7),(jp,0)]),(gu::gp::gz::N,[(it,9)]),(gu::gx::gk::N,[tj]),(gu::gx::gz::N,[tn,(ix,5)])]=true:=by decide +kernel
theorem xP (m:ℕ) (hm:m+2 ≤ 10) (hQ:d9 (m+1)):b9 gr (gn::ga::N) m:=match m,hm,hQ with
 | 0,_,_=>fX
 | m+1,hm,hQ=>A9 (E gn (E ga hQ)) (U (Fg m (by omega) hQ) (U (Ac m (by omega) hQ) (U (Ad m (by omega) hQ) (U (E gn (E ga (g7 (m+2) (by omega) hQ))) (U (E gn (E ga (g6 (m+2) (by omega) hQ))) (U (E gu (E gx (g7 (m+2) (by omega) hQ))) (U (E gu (E gx (g6 (m+2) (by omega) hQ))) (U (E gh (E gm (g6 (m+2) (by omega) hQ))) (U (E gh (E gm (g7 (m+2) (by omega) hQ))) (U (E gp (E gv (g6 (m+2) (by omega) hQ))) (U (E gp (E gv (g7 (m+2) (by omega) hQ))) (U (E gn (A4 (m+1) (by omega) hQ)) (U (E ga (G8 (m+1) (by omega) hQ)) (U (E gh (w8 (m+1) (by omega) hQ)) (U (E gn (E ga (g8 (m+2) (by omega) hQ))) (U (E ga (s9 (m+1) (by omega) hQ)) (U (E gn (A5 (m+1) (by omega) hQ)) (U (E gx (A6 (m+1) (by omega) hQ)) (U (E gn (A7 (m+1) (by omega) hQ)) (U (E gh (s9 (m+1) (by omega) hQ)) (U (E gv (w8 (m+1) (by omega) hQ)) (U (E gn (A6 (m+1) (by omega) hQ)) (U (E gx (A7 (m+1) (by omega) hQ)) (U (E gu (J3 (m+1) (by omega) hQ)) (U (E gh (T0 (m+1) (by omega) hQ)) (U (E gn (E gh (g8 (m+2) (by omega) hQ))) (U (E gx (E5 (m+1) (by omega) hQ)) (U (E gx (A4 (m+1) (by omega) hQ)) (U (E gx (A5 (m+1) (by omega) hQ)) (U (E gx (T1 (m+1) (by omega) hQ)) (U (E gm (E gv (g8 (m+2) (by omega) hQ))) (U (E gn (J4 (m+1) (by omega) hQ)) (U (E gu (E gp (g8 (m+2) (by omega) hQ))) (U (E gu (Fa (m+1) (by omega) hQ)) (U (E gu (E gx (g8 (m+2) (by omega) hQ))) n1))))))))))))))))))))))))))))))))))) fY
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem gF:f0 [kz,gh,ga] 7 [kz,63,gb,gg,gf]:=d6 (e6) ec
theorem Nj (m:ℕ) (hm:m+3 ≤ 10) (hQ:d9 (m+2)):b9 gr (kz::gh::ga::N) m:=d4 (V gf (E kz (E gh (E ga (a6 f2 hm)))) (V gg (E kz (E gh (E ga (a6 f3 hm)))) (V gb (E kz (E gh (E ga (a6 f6 hm)))) (V 63 (E kz (E gh (E ga (a6 A8 hm)))) (V kz (E gh (E ga hQ)) (e9 gF (by omega)))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem gG:f0 [km,gh,ga] 7 [km,63,gb,gg,gf]:=d6 (e6) ec
theorem Nk (m:ℕ) (hm:m+3 ≤ 10) (hQ:d9 (m+2)):b9 gr (km::gh::ga::N) m:=d4 (V gf (E km (E gh (E ga (a6 f2 hm)))) (V gg (E km (E gh (E ga (a6 f3 hm)))) (V gb (E km (E gh (E ga (a6 f6 hm)))) (V 63 (E km (E gh (E ga (a6 A8 hm)))) (V km (E gh (E ga hQ)) (e9 gG (by omega)))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem gH:f0 [gv,gh,ga] 7 [ga,gh,gv,gb,gf]:=d6 (e6) [(gz,5),ru,(io,5),rx,ta,se,sf,sn]
theorem Nl (m:ℕ) (hm:m+3 ≤ 10) (hQ:d9 (m+2)):b9 gr (gv::gh::ga::N) m:=d4 (V gf (E gv (E gh (E ga (a6 f2 hm)))) (V gb (E gv (E gh (E ga (a6 f6 hm)))) (V gv (E gh (E ga hQ)) (V gh (E gv (E ga hQ)) (V ga (E gv (E gh hQ)) (e9 gH (by omega)))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem gK:f0 [la,gp,gh,ga] 6 [gh,la,63,gb]:=d6 (e6) ed
theorem xR (m:ℕ) (hm:m+4 ≤ 10) (hQ:d9 (m+3)):b9 gr (la::gp::gh::ga::N) m:=d4 (V gb (E la (E gp (E gh (E ga (a6 f6 hm))))) (V 63 (E la (E gp (E gh (E ga (a6 A8 hm))))) (V la (E gp (E gh (E ga hQ))) (V gh (E la (E gp (E ga hQ))) (e9 gK (by omega))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem gL:f0 [ln,gp,gh,ga] 6 [gh,ln,63,gb]:=d6 (e6) ed
theorem xS (m:ℕ) (hm:m+4 ≤ 10) (hQ:d9 (m+3)):b9 gr (ln::gp::gh::ga::N) m:=d4 (V gb (E ln (E gp (E gh (E ga (a6 f6 hm))))) (V 63 (E ln (E gp (E gh (E ga (a6 A8 hm))))) (V ln (E gp (E gh (E ga hQ))) (V gh (E ln (E gp (E ga hQ))) (e9 gL (by omega))))))
theorem gI:b9 gr (gp::gh::ga::N) 0:=B0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem gJ:w7 B1 gr (gp::gh::ga::N) [(la::gp::gh::ga::N,[(la,0),(64842891288,12)]),(ln::gp::gh::ga::N,[(ln,0),(17181966336,12)]),(gp::gh::ga::4::N,[ss,(np,12)]),(gp::gh::ga::16::N,[sk,(li,12)]),(gh::gp::gx::4::N,[sj]),(gh::gp::gx::16::N,[sr,(ld,9)]),(gu::gn::gm::16::N,fw),(gu::gn::gm::4::N,[si]),(gn::gu::gv::4::N,fp),(gp::gh::ga::gl::N,fh),(gx::gv::gh::16::N,[(nr,6)]),(gp::kz::gh::ga::N,[(kz,0)]),(gm::gp::jp::ga::N,[(nh,4)]),(ga::gm::gp::4::N,ft),(ga::gp::gm::gk::N,fs),(gu::gn::gm::gk::N,fg),(gp::gh::ga::gz::N,ff),(gp::gh::ga::gc::N,fc),(gp::gh::il::ga::N,fb),(gp::gh::gn::ga::N,[tp]),(gp::gh::jm::ga::N,fa),(gu::gm::gn::ga::N,ew),(gu::gm::gn::gc::N,[(ic,2)]),(gm::gu::jm::ga::N,ev),(gp::gh::jh::ga::N,eu),(gp::km::gh::ga::N,[(km,0)]),(gh::gp::gx::gc::N,[(ii,1)]),(gm::ga::gu::16::N,[(lm,5)]),(gu::gv::gn::ga::N,[(gv,3),(gu,11)]),(gu::gv::gn::gc::N,[(iq,3),(jn,11)]),(gv::gx::gn::gc::N,ey),(gp::gm::ga::gl::N,[(lg,13),(jc,4)]),(gm::gu::il::ga::N,ex),(gv::gx::gn::gk::N,et),(gm::gu::jh::ga::N,es),(gx::gh::gv::gz::N,fe),(gu::ga::gm::gk::N,ep),(gm::gu::jp::ga::N,eo),(ga::gp::gm::gz::N,en),(gh::gx::gp::gz::N,ez),(gm::gp::jm::ga::N,[(64560824380,4),(65106083880,13)]),(gp::gm::jh::ga::N,[(65433239560,13),(64833454104,4)]),(gp::gm::il::ga::N,[(64628981772,13),(64574455816,4)])]=true:=by decide +kernel
theorem Nm (m:ℕ) (hm:m+3 ≤ 10) (hQ:d9 (m+2)):b9 gr (gp::gh::ga::N) m:=match m,hm,hQ with
 | 0,_,_=>gI
 | m+1,hm,hQ=>A9 (E gp (E gh (E ga hQ))) (U (xR m (by omega) hQ) (U (xS m (by omega) hQ) (U (E gp (E gh (E ga (g7 (m+3) (by omega) hQ)))) (U (E gp (E gh (E ga (g6 (m+3) (by omega) hQ)))) (U (E gh (E gp (E gx (g7 (m+3) (by omega) hQ)))) (U (E gh (E gp (E gx (g6 (m+3) (by omega) hQ)))) (U (E gu (E gn (E gm (g6 (m+3) (by omega) hQ)))) (U (E gu (E gn (E gm (g7 (m+3) (by omega) hQ)))) (U (E gn (E gu (E gv (g7 (m+3) (by omega) hQ)))) (U (E gp (E gh (A4 (m+2) (by omega) hQ))) (U (E gx (E gv (E gh (g6 (m+3) (by omega) hQ)))) (U (E gp (Nj (m+1) (by omega) hQ)) (U (E gm (E gp (J4 (m+2) (by omega) hQ))) (U (E ga (E gm (E gp (g7 (m+3) (by omega) hQ)))) (U (E ga (E gp (w8 (m+2) (by omega) hQ))) (U (E gu (E gn (w8 (m+2) (by omega) hQ))) (U (E gp (E gh (E ga (g8 (m+3) (by omega) hQ)))) (U (E gp (E gh (E5 (m+2) (by omega) hQ))) (U (E gp (E gh (A5 (m+2) (by omega) hQ))) (U (E gp (Fg (m+1) (by omega) hQ)) (U (E gp (E gh (A7 (m+2) (by omega) hQ))) (U (E gu (Ad (m+1) (by omega) hQ)) (U (E gu (E gm (s9 (m+2) (by omega) hQ))) (U (E gm (E gu (A7 (m+2) (by omega) hQ))) (U (E gp (E gh (A6 (m+2) (by omega) hQ))) (U (E gp (Nk (m+1) (by omega) hQ)) (U (E gh (E gp (J3 (m+2) (by omega) hQ))) (U (E gm (E ga (E gu (g6 (m+3) (by omega) hQ)))) (U (E gu (Ac (m+1) (by omega) hQ)) (U (E gu (E gv (s9 (m+2) (by omega) hQ))) (U (E gv (E gx (s9 (m+2) (by omega) hQ))) (U (E gp (E gm (A4 (m+2) (by omega) hQ))) (U (E gm (E gu (A5 (m+2) (by omega) hQ))) (U (E gv (E gx (G8 (m+2) (by omega) hQ))) (U (E gm (E gu (A6 (m+2) (by omega) hQ))) (U (E gx (E gh (E gv (g8 (m+3) (by omega) hQ)))) (U (E gu (E ga (w8 (m+2) (by omega) hQ))) (U (E gm (E gu (J4 (m+2) (by omega) hQ))) (U (E ga (E gp (E gm (g8 (m+3) (by omega) hQ)))) (U (E gh (E gx (E gp (g8 (m+3) (by omega) hQ)))) (U (E gm (E gp (A7 (m+2) (by omega) hQ))) (U (E gp (E gm (A6 (m+2) (by omega) hQ))) (U (E gp (E gm (A5 (m+2) (by omega) hQ))) n1))))))))))))))))))))))))))))))))))))))))))) gJ
theorem gD:b9 gr (gh::ga::N) 0:=B0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem gE:w7 B1 gr (gh::ga::N) [(kz::gh::ga::N,[(kz,0)]),(km::gh::ga::N,[(km,0)]),(gv::gh::ga::N,[(gv,0),(gu,6)]),(gp::gh::ga::N,[(gp,0)]),(gh::ga::4::N,[ss,(np,12)]),(gh::ga::16::N,[sk,(li,12)]),(gp::gx::4::N,[sj]),(gp::gx::16::N,[sr,(ld,9)]),(gn::gm::16::N,fw),(gn::gm::4::N,[si]),(gu::gv::4::N,fp),(gh::ga::gl::N,fh),(gv::gh::16::N,[(nr,6)]),(gm::gp::4::N,ft),(gp::gm::gk::N,fs),(gn::gm::gk::N,fg),(gh::ga::gz::N,ff),(gh::ga::gc::N,fc),(gh::il::ga::N,fb),(gh::gn::ga::N,[tp]),(gh::jm::ga::N,fa),(gm::gn::ga::N,ew),(gm::gn::gc::N,[(ic,2)]),(gu::jm::ga::N,ev),(gh::jh::ga::N,eu),(gp::gx::gc::N,[(ii,1)]),(ga::gu::16::N,[(lm,5)]),(gu::ga::gc::N,[(iq,15),tk]),(gx::gn::gc::N,ey),(gu::ga::gl::N,[(lg,15),(jc,5)]),(gu::il::ga::N,ex),(gx::gn::gk::N,et),(gu::jh::ga::N,es),(gh::gv::gz::N,fe),(gu::ga::gk::N,ep),(gu::jp::ga::N,eo),(gp::gm::gz::N,en),(gx::gp::gz::N,ez)]=true:=by decide +kernel
theorem xQ (m:ℕ) (hm:m+2 ≤ 10) (hQ:d9 (m+1)):b9 gr (gh::ga::N) m:=match m,hm,hQ with
 | 0,_,_=>gD
 | m+1,hm,hQ=>A9 (E gh (E ga hQ)) (U (Nj m (by omega) hQ) (U (Nk m (by omega) hQ) (U (Nl m (by omega) hQ) (U (Nm m (by omega) hQ) (U (E gh (E ga (g7 (m+2) (by omega) hQ))) (U (E gh (E ga (g6 (m+2) (by omega) hQ))) (U (E gp (E gx (g7 (m+2) (by omega) hQ))) (U (E gp (E gx (g6 (m+2) (by omega) hQ))) (U (E gn (E gm (g6 (m+2) (by omega) hQ))) (U (E gn (E gm (g7 (m+2) (by omega) hQ))) (U (E gu (E gv (g7 (m+2) (by omega) hQ))) (U (E gh (A4 (m+1) (by omega) hQ)) (U (E gv (E gh (g6 (m+2) (by omega) hQ))) (U (E gm (E gp (g7 (m+2) (by omega) hQ))) (U (E gp (w8 (m+1) (by omega) hQ)) (U (E gn (w8 (m+1) (by omega) hQ)) (U (E gh (E ga (g8 (m+2) (by omega) hQ))) (U (E gh (E5 (m+1) (by omega) hQ)) (U (E gh (A5 (m+1) (by omega) hQ)) (U (Fg m (by omega) hQ) (U (E gh (A7 (m+1) (by omega) hQ)) (U (Ad m (by omega) hQ) (U (E gm (s9 (m+1) (by omega) hQ)) (U (E gu (A7 (m+1) (by omega) hQ)) (U (E gh (A6 (m+1) (by omega) hQ)) (U (E gp (J3 (m+1) (by omega) hQ)) (U (E ga (E gu (g6 (m+2) (by omega) hQ))) (U (E gu (E5 (m+1) (by omega) hQ)) (U (E gx (s9 (m+1) (by omega) hQ)) (U (E gu (A4 (m+1) (by omega) hQ)) (U (E gu (A5 (m+1) (by omega) hQ)) (U (E gx (G8 (m+1) (by omega) hQ)) (U (E gu (A6 (m+1) (by omega) hQ)) (U (E gh (E gv (g8 (m+2) (by omega) hQ))) (U (E gu (T1 (m+1) (by omega) hQ)) (U (E gu (J4 (m+1) (by omega) hQ)) (U (E gp (E gm (g8 (m+2) (by omega) hQ))) (U (E gx (E gp (g8 (m+2) (by omega) hQ))) n1)))))))))))))))))))))))))))))))))))))) gE
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem gP:f0 [ky,gv,ga] 7 [ky,gq,gj,gb,gf]:=d6 (e6) eb
theorem xU (m:ℕ) (hm:m+3 ≤ 10) (hQ:d9 (m+2)):b9 gr (ky::gv::ga::N) m:=d4 (V gf (E ky (E gv (E ga (a6 f2 hm)))) (V gb (E ky (E gv (E ga (a6 f6 hm)))) (V gj (E ky (E gv (E ga (a6 h7 hm)))) (V gq (E ky (E gv (E ga (a6 j6 hm)))) (V ky (E gv (E ga hQ)) (e9 gP (by omega)))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem gQ:f0 [lv,gv,ga] 7 [lv,gq,gj,gb,gf]:=d6 (e6) eb
theorem xV (m:ℕ) (hm:m+3 ≤ 10) (hQ:d9 (m+2)):b9 gr (lv::gv::ga::N) m:=d4 (V gf (E lv (E gv (E ga (a6 f2 hm)))) (V gb (E lv (E gv (E ga (a6 f6 hm)))) (V gj (E lv (E gv (E ga (a6 h7 hm)))) (V gq (E lv (E gv (E ga (a6 j6 hm)))) (V lv (E gv (E ga hQ)) (e9 gQ (by omega)))))))
theorem gM:b9 gr (gv::ga::N) 0:=B0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem gN:w7 B1 gr (gv::ga::N) [(ky::gv::ga::N,[(ky,0)]),(lv::gv::ga::N,[(lv,0)]),(gv::ga::4::N,[ss,sw]),(gv::ga::16::N,[sk,so,(nr,8),(lm,15)]),(gm::gx::4::N,[sj,si,(pa,10),(mo,13)]),(gm::gx::16::N,[sr,sv]),(gv::ga::gl::N,fq),(gn::gp::16::N,[tg,(ld,7)]),(gu::gh::4::N,[th,(mb,5)]),(gp::gn::gk::N,[(gk,4),(ja,14),(ks,9),(jf,7)]),(gx::gm::gk::N,[(jv,2),(iz,13),te,tj]),(gv::ga::gz::N,[sp,tb,(iv,15),(ir,3)]),(gv::ga::gc::N,[(gc,0),(iq,3)]),(gv::il::ga::N,[(il,0),(9598664764,3),td,(qh,15)]),(gv::gn::ga::N,[tp,(gm,8),(gx,15),(gp,3)]),(gv::jm::ga::N,[(jm,0),(p6,15),(26178748476,8),(64560824380,3)]),(gp::gn::gc::N,[(ic,14),(ii,9),(jb,4),(jo,7)]),(gv::gh::ga::N,[(gh,0),(gu,3)]),(gv::jh::ga::N,[(jh,0),(8739881020,8),(43631247420,3),(pt,15)]),(gu::gh::gc::N,[(ik,6),tk]),(gp::gn::gl::N,[(jq,9),(jc,4)]),(gv::jp::ga::N,[(56720621568,3),(jp,0)]),(gu::gh::gz::N,[sq,(it,11),(ix,5),sn])]=true:=by decide +kernel
theorem xT (m:ℕ) (hm:m+2 ≤ 10) (hQ:d9 (m+1)):b9 gr (gv::ga::N) m:=match m,hm,hQ with
 | 0,_,_=>gM
 | m+1,hm,hQ=>A9 (E gv (E ga hQ)) (U (xU m (by omega) hQ) (U (xV m (by omega) hQ) (U (E gv (E ga (g7 (m+2) (by omega) hQ))) (U (E gv (E ga (g6 (m+2) (by omega) hQ))) (U (E gm (E gx (g7 (m+2) (by omega) hQ))) (U (E gm (E gx (g6 (m+2) (by omega) hQ))) (U (E gv (A4 (m+1) (by omega) hQ)) (U (E gn (E gp (g6 (m+2) (by omega) hQ))) (U (E gu (E gh (g7 (m+2) (by omega) hQ))) (U (E gp (G8 (m+1) (by omega) hQ)) (U (E gx (w8 (m+1) (by omega) hQ)) (U (E gv (E ga (g8 (m+2) (by omega) hQ))) (U (E gv (E5 (m+1) (by omega) hQ)) (U (E gv (A5 (m+1) (by omega) hQ)) (U (Ac m (by omega) hQ) (U (E gv (A7 (m+1) (by omega) hQ)) (U (E gp (s9 (m+1) (by omega) hQ)) (U (Nl m (by omega) hQ) (U (E gv (A6 (m+1) (by omega) hQ)) (U (E gu (Ff (m+1) (by omega) hQ)) (U (E gp (T0 (m+1) (by omega) hQ)) (U (E gv (J4 (m+1) (by omega) hQ)) (U (E gu (E gh (g8 (m+2) (by omega) hQ))) n1))))))))))))))))))))))) gN
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem gT:f0 [jt,gm,ga] 7 [jt,gq,gb,gg,gf]:=d6 (e6) dn
theorem xX (m:ℕ) (hm:m+3 ≤ 10) (hQ:d9 (m+2)):b9 gr (jt::gm::ga::N) m:=d4 (V gf (E jt (E gm (E ga (a6 f2 hm)))) (V gg (E jt (E gm (E ga (a6 f3 hm)))) (V gb (E jt (E gm (E ga (a6 f6 hm)))) (V gq (E jt (E gm (E ga (a6 j6 hm)))) (V jt (E gm (E ga hQ)) (e9 gT (by omega)))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem gU:f0 [lr,gm,ga] 7 [lr,gq,gb,gg,gf]:=d6 (e6) dn
theorem xY (m:ℕ) (hm:m+3 ≤ 10) (hQ:d9 (m+2)):b9 gr (lr::gm::ga::N) m:=d4 (V gf (E lr (E gm (E ga (a6 f2 hm)))) (V gg (E lr (E gm (E ga (a6 f3 hm)))) (V gb (E lr (E gm (E ga (a6 f6 hm)))) (V gq (E lr (E gm (E ga (a6 j6 hm)))) (V lr (E gm (E ga hQ)) (e9 gU (by omega)))))))
theorem gR:b9 gr (gm::ga::N) 0:=B0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem gS:w7 B1 gr (gm::ga::N) [(jt::gm::ga::N,[(jt,0)]),(lr::gm::ga::N,[(lr,0)]),(gm::ga::4::N,[ss,si]),(gm::ga::16::N,[sk,sv]),(gv::gx::4::N,[sj,sw]),(gv::gx::16::N,[sr,so]),(gm::ga::gl::N,[(gl,0)]),(gp::gh::16::N,fy),(gp::gh::4::N,fx),(ga::gm::gk::N,fu),(gm::ga::gz::N,[sp]),(gu::gn::4::N,fm),(gv::gn::gc::N,[(gc,8),(ic,14)]),(gm::il::ga::N,fj),(gm::gn::ga::N,fl),(gm::jm::ga::N,[(jm,0),(kn,2)]),(gv::gn::gk::N,[(ja,8)]),(gm::jh::ga::N,[(21815623740,2),(jh,0)]),(gu::gn::16::N,fo),(gp::ga::gc::N,[(ii,9),(iq,15)]),(gv::gn::ga::N,fd),(gh::gx::gc::N,[(ik,12),(jb,10)]),(gu::gm::gk::N,[(iz,13),(lf,11)]),(gp::jm::ga::N,[(p6,15),(26178748476,9)]),(gp::ga::gl::N,[(jq,9),(lg,15)]),(gp::il::ga::N,[(52357496892,9),(qh,15)]),(gx::gh::gz::N,ek),(gp::ga::gk::N,[(ks,9)]),(gm::jp::ga::N,[(47994372096,2),(jp,0)]),(gu::gm::gz::N,el),(gu::gn::gk::N,[(ke,5),(jf,7)]),(gv::gx::gz::N,[tn]),(gu::gn::gc::N,[(jo,7),tk]),(gp::jh::ga::N,[(pt,15),(64697139260,9)]),(gp::gh::ga::N,[(gu,6),(gp,4)]),(gu::gn::gl::N,[(jc,5)]),(gh::gp::gz::N,eh)]=true:=by decide +kernel
theorem xW (m:ℕ) (hm:m+2 ≤ 10) (hQ:d9 (m+1)):b9 gr (gm::ga::N) m:=match m,hm,hQ with
 | 0,_,_=>gR
 | m+1,hm,hQ=>A9 (E gm (E ga hQ)) (U (xX m (by omega) hQ) (U (xY m (by omega) hQ) (U (E gm (E ga (g7 (m+2) (by omega) hQ))) (U (E gm (E ga (g6 (m+2) (by omega) hQ))) (U (E gv (E gx (g7 (m+2) (by omega) hQ))) (U (E gv (E gx (g6 (m+2) (by omega) hQ))) (U (E gm (A4 (m+1) (by omega) hQ)) (U (E gp (E gh (g6 (m+2) (by omega) hQ))) (U (E gp (E gh (g7 (m+2) (by omega) hQ))) (U (E ga (w8 (m+1) (by omega) hQ)) (U (E gm (E ga (g8 (m+2) (by omega) hQ))) (U (E gu (E gn (g7 (m+2) (by omega) hQ))) (U (E gv (s9 (m+1) (by omega) hQ)) (U (E gm (A5 (m+1) (by omega) hQ)) (U (Ad m (by omega) hQ) (U (E gm (A7 (m+1) (by omega) hQ)) (U (E gv (G8 (m+1) (by omega) hQ)) (U (E gm (A6 (m+1) (by omega) hQ)) (U (E gu (E gn (g6 (m+2) (by omega) hQ))) (U (E gp (E5 (m+1) (by omega) hQ)) (U (Ac m (by omega) hQ) (U (E gh (J3 (m+1) (by omega) hQ)) (U (E gu (w8 (m+1) (by omega) hQ)) (U (E gp (A7 (m+1) (by omega) hQ)) (U (E gp (A4 (m+1) (by omega) hQ)) (U (E gp (A5 (m+1) (by omega) hQ)) (U (E gx (E gh (g8 (m+2) (by omega) hQ))) (U (E gp (T1 (m+1) (by omega) hQ)) (U (E gm (J4 (m+1) (by omega) hQ)) (U (E gu (E gm (g8 (m+2) (by omega) hQ))) (U (E gu (G8 (m+1) (by omega) hQ)) (U (E gv (E gx (g8 (m+2) (by omega) hQ))) (U (E gu (s9 (m+1) (by omega) hQ)) (U (E gp (A6 (m+1) (by omega) hQ)) (U (Nm m (by omega) hQ) (U (E gu (T0 (m+1) (by omega) hQ)) (U (E gh (E gp (g8 (m+2) (by omega) hQ))) n1))))))))))))))))))))))))))))))))))))) gS
theorem fR:b9 gr (ga::N) 0:=B0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fS:w7 B1 gr (ga::N) [(il::ga::N,[(il,0),(qh,15)]),(jh::ga::N,[(jh,0),(pt,15)]),(jm::ga::N,[(jm,0),(p6,15)]),(jp::ga::N,[(jp,0)]),(gn::ga::N,[tp,(gx,14)]),(gh::ga::N,[(gh,0),(gu,6)]),(gv::ga::N,[(gv,0)]),(gm::ga::N,[(gm,0),(gp,13)]),(ga::4::N,[ss,(ly,15)]),(ga::16::N,[sk,(lm,15)]),(gx::4::N,[sj,(pa,10)]),(gx::16::N,[sr]),(gm::16::N,[sv]),(gm::4::N,[si,(mo,13)]),(gv::16::N,[so,(nr,8)]),(ga::gl::N,[(gl,0),(lg,15)]),(gp::16::N,[tg,(ld,9)]),(gh::4::N,[th]),(ga::gk::N,[(gk,0),(ks,15)]),(gm::gk::N,[(jv,2),(iz,13)]),(ga::gz::N,[sp,(iv,15)]),(ga::gc::N,[(gc,0),(iq,15)]),(gu::4::N,[(mb,5)]),(gn::gc::N,[(ic,14),(jo,7)]),(gn::gk::N,[(ja,14),(jf,7)]),(gx::gc::N,[(ii,1),(jb,10)]),(gh::gc::N,[(ik,6)]),(gn::gl::N,[(jq,14),(jc,7)]),(gh::gz::N,[sq,sn]),(gx::gk::N,[te,tj]),(gv::gz::N,[tb,(ir,3)]),(gp::gz::N,[(it,9),(ix,4)]),(gu::gc::N,[tk])]=true:=by decide +kernel
theorem xO (m:ℕ) (hm:m+1 ≤ 10) (hQ:d9 (m+0)):b9 gr (ga::N) m:=match m,hm,hQ with
 | 0,_,_=>fR
 | m+1,hm,hQ=>A9 (E ga hQ) (U (A5 m (by omega) hQ) (U (A6 m (by omega) hQ) (U (A7 m (by omega) hQ) (U (J4 m (by omega) hQ) (U (xP m (by omega) hQ) (U (xQ m (by omega) hQ) (U (xT m (by omega) hQ) (U (xW m (by omega) hQ) (U (E ga (g7 (m+1) (by omega) hQ)) (U (E ga (g6 (m+1) (by omega) hQ)) (U (E gx (g7 (m+1) (by omega) hQ)) (U (E gx (g6 (m+1) (by omega) hQ)) (U (E gm (g6 (m+1) (by omega) hQ)) (U (E gm (g7 (m+1) (by omega) hQ)) (U (E gv (g6 (m+1) (by omega) hQ)) (U (A4 m (by omega) hQ) (U (E gp (g6 (m+1) (by omega) hQ)) (U (E gh (g7 (m+1) (by omega) hQ)) (U (T1 m (by omega) hQ) (U (w8 m (by omega) hQ) (U (E ga (g8 (m+1) (by omega) hQ)) (U (E5 m (by omega) hQ) (U (E gu (g7 (m+1) (by omega) hQ)) (U (s9 m (by omega) hQ) (U (G8 m (by omega) hQ) (U (J3 m (by omega) hQ) (U (Ff m (by omega) hQ) (U (T0 m (by omega) hQ) (U (E gh (g8 (m+1) (by omega) hQ)) (U (Fa m (by omega) hQ) (U (E gv (g8 (m+1) (by omega) hQ)) (U (E gp (g8 (m+1) (by omega) hQ)) (U (Ni m (by omega) hQ) n1))))))))))))))))))))))))))))))))) fS
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem xZ:w7 B1 gr (N) [(16::N,[sk,sr,sv,so,(nr,6),tg,(ld,7),(lm,5)]),(4::N,[ss,sj,si,sw,th,(pa,4),(mo,7),(mb,5)]),(gz::N,[sp,sq,tb,(iv,13),(it,9),tn,(ix,4),sn]),(gl::N,[(gl,0),(jq,9),(lg,8),(jc,4)]),(gk::N,[(gk,0),(jv,2),(ja,8),(iz,12),te,(ks,9),tj,(jf,3)]),(gc::N,[(gc,0),(ic,2),(ii,1),(ik,6),(iq,3),(jb,4),(jo,7),tk]),(ga::N,[(ga,0),(gn,7),(gm,2),(gh,5),(gx,1),(gv,3),(gu,6),(gp,4)])]=true:=by decide +kernel
theorem yC:j7 gr 3897 10:=gV yX fun m hm hQ=>A9 hQ (U (g6 m (by omega) hQ) (U (g7 m (by omega) hQ) (U (g8 m (by omega) hQ) (U (yT m (by omega) hQ) (U (wY m (by omega) hQ) (U (xJ m (by omega) hQ) (U (xO m (by omega) hQ) n1))))))) xZ
theorem Ul:b9 gr (c8 4095) 10:=n0 0 yC
lemma c9:J 2665 4094 4:=c7 255 []  (b5 Ie) a5
lemma a7:J 2860 4094 4:=O 0x1080206 c9
lemma o3:J nj 4094 6:=c7 mj [tq]  (by decide +kernel) (F a7 a5)
lemma Af:J ra 4094 7:=c7 ns [sg,(nj,7)]  (by decide +kernel) (F c9 (F o3 a5))
lemma Ns:J ll 4091 7:=O 0x11803002c12023824432453456127536946d7 Af
lemma yP:J 822083633 4094 4:=O 0x110360670974b c9
lemma J5:J po 4094 4:=O 0x10c130634944b c9
lemma x0:J 715 4030 3:=c7 511 []  (by decide +kernel) a5
lemma Nt:J 318767123 4030 3:=O 0x1103606647709 x0
lemma J6:J ni 4030 8:=c7 jl [(822083633,5),tf,(318767123,4)]  (b5 If) (F (a9 4030 yP rfl) (F (a9 4030 J5 rfl) (F Nt a5)))
lemma Mi:J 855850227 4030 9:=c7 gy [(ni,9)]  (by decide +kernel) (F J6 a5)
lemma Mj:J 869219520 4027 9:=O 0x14806003004c17414015846444445c57053452c7287 Mi
lemma vC:J 855850227 4027 9:=O 0x16003007414016444447053452c7287 Mi
lemma Mk:J 46170901227 4030 8:=O 0x110360664770974b78c7cd8508d1 J6
lemma Ml:J 46182173419 4030 9:=c7 gy [(46170901227,9)]  (by decide +kernel) (F Mk a5)
lemma Mm:J pg 4027 9:=O 0x14801803004015c22424434c454538558750b7988da7dc85d Ml
lemma vD:J 61218459705 4027 9:=O 0x11803004012c34431c42453c55935d589f8e1 Ml
lemma J2:J 145635 4094 5:=c7 mj [tf]  (by decide +kernel) (F J5 a5)
lemma vE:J 596520960 4091 5:=O 0x14803004c14415c534560674764b J2
lemma vF:J 630607872 4091 5:=O 0x148030050144138560674768b5cd J2
lemma S4:J ml 4030 7:=c7 jd [tf]  (by decide +kernel) (F (a9 4030 J5 rfl) a5)
lemma vG:J ml 4027 7:=O 0x1300441382345759 S4
lemma Ep:J kd 4027 9:=c7 gy [(ll,8),(596520960,6),(630607872,6),(ml,8)]  (b5 L9) (F (a9 4027 Ns rfl) (F (a9 4027 vE rfl) (F (a9 4027 vF rfl) (F vG a5))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vH:J 664697319 4027 10:=c7 g0 [(kd,10)]  (by decide +kernel) (F Ep a5)
lemma vI:J qb 4027 7:=O 0x16007803006814018823427436443c57ce851 S4
lemma vJ:J oq 4027 7:=O 0x16003007414013c26836444447053456ce S4
lemma vK:J rd 4091 5:=O 0x11806003002c14011c4705345651 J2
lemma Eq:J qj 4094 4:=O 0x114248654950b c9
lemma Er:J 3408717 4094 5:=c7 16383 [(qj,5)]  (by decide +kernel) (F Eq a5)
lemma Mn:J 11799405 4030 7:=c7 0x7ffffff [sg,(3408717,6)]  (by decide +kernel) (F (a9 4030 c9 rfl) (F (a9 4030 Er rfl) a5))
lemma vL:J 29444124672 4027 7:=O 0x13003424033c57867c888984b6126547156d7 Mn
lemma vM:J qd 4091 5:=O 0x11807803004012c31c43c588d851 J2
lemma vN:J oc 4027 9:=c7 je [(qb,8),(oq,8),(rd,6),(29444124672,8),(qd,6)]  (b5 Ig) (F vI (F vJ (F (a9 4027 vK rfl) (F vL (F (a9 4027 vM rfl) a5)))))
lemma k4:J gr 4095 10:=Ul
lemma i1:J qp 4094 4:=c7 255 []  (by decide +kernel) a5
lemma vO:J 10740039690 4063 4:=O 0x12c18411c37c554d4d1 i1
lemma N8:J qo 4094 4:=c7 511 []  (b5 Ih) a5
lemma vQ:J my 4063 4:=O rq N8
lemma Mo:J p4 3935 7:=c7 mj [(10740039690,5),(my,5)]  (by decide +kernel) (F (a9 3935 vO rfl) (F (a9 3935 vQ rfl) a5))
lemma vR:J 46182170667 3935 8:=c7 jd [(p4,8)]  (by decide +kernel) (F Mo a5)
lemma vS:J 46903590912 3935 8:=O 0x16006417436c55d58e1 vR
lemma Z1:J lq 4091 4:=O 0x13c04033456c670964b c9
lemma N9:J qc 3963 7:=c7 ri [ti]  (by decide +kernel) (F (a9 3963 Z1 rfl) a5)
lemma Mp:J mz 3963 8:=c7 jl [(qc,8)]  (by decide +kernel) (F N9 a5)
lemma Mq:J mz 3935 8:=O 0x11037cd88f85071b Mp
lemma vT:J 805309488 4094 4:=O 0x110128770d751 i1
lemma vU:J 340787220 4094 4:=O 0x110114258750b70d691 i1
lemma q4:J qo 4095 3:=c7 511 []  (b5 Ih) a5
lemma vV:J 335545620 4095 3:=O 0x12426832c47053c844a q4
lemma Z2:J 886050100 4094 7:=c7 jd [(805309488,5),(340787220,5),(335545620,4)]  (by decide +kernel) (F vT (F vU (F (a9 4094 vV rfl) a5)))
lemma vW:J 54539264000 4063 7:=O 0x17c28c488534844a40b693654756717 Z2
lemma vX:J 1597824 3963 3:=O 0x13404c15031c3386248 x0
lemma vY:J qp 4091 4:=O 0x14413452c7 i1
lemma Mr:J 9054336 4091 4:=O 0x14c14415c53452c7 i1
lemma Es:J lh 4091 6:=O 0x12c12023824432453457536946d7 o3
lemma vZ:J qi 4091 4:=O rr N8
lemma Ms:J ov 4091 4:=O 0x13802c1182443245345 c9
lemma S5:J oj 3963 8:=c7 jl [(1597824,4),(qp,5),(9054336,5),(lh,7),(qi,5),(ov,5)]  (b5 Ii) (F vX (F (a9 3963 vY rfl) (F (a9 3963 Mr rfl) (F (a9 3963 Es rfl) (F (a9 3963 vZ rfl) (F (a9 3963 Ms rfl) a5))))))
lemma wA:J qg 3935 8:=O 0x11c12022c32457cd80e8515d5 S5
lemma wB:J jx 3935 9:=c7 jw [(qg,9)]  (b5 Q6) (F wA a5)
lemma wC:J 10385895 3963 9:=c7 je [(oj,9)]  (b5 Ij) (F S5 a5)
lemma wD:J 41886157287 3935 9:=O 0x178c7cd80e8d1 wC
lemma wE:J 11184810 3963 8:=O rl S5
lemma O0:J md 3967 4:=O 0x13401c37c53c684b c9
lemma Z3:J kx 3967 6:=O 0x13424c37c53c854984b6916d78dd o3
lemma S6:J nf 3967 4:=O 0x13404c37c53c654984b c9
lemma Mt:J 45108341376 3963 8:=c7 jl [(9054336,5),(md,5),(kx,7),(nf,5)]  (b5 Ik) (F (a9 3963 Mr rfl) (F (a9 3963 O0 rfl) (F (a9 3963 Z3 rfl) (F (a9 3963 S6 rfl) a5))))
lemma wF:J 46182349504 3963 9:=c7 je fk  (by decide +kernel) (F Mt a5)
lemma wG:J 46903767040 3963 9:=O 0x16066476c974b wF
lemma Mu:J 41610 3963 3:=O 0x13401c33c6 x0
lemma wH:J 100687878 3963 3:=O 0x13400c1641242386687 x0
lemma wI:J 100688256 3963 3:=O 0x13406416831c3386248 x0
lemma Mv:J 302064768 4091 4:=O 0x14017053452c7287651 i1
lemma Mw:J 302063634 4091 4:=O 0x12c14011c4705345651 i1
lemma wJ:J 436315802 3963 7:=c7 jd [ti,(302064768,5),(41610,4)]  (by decide +kernel) (F (a9 3963 Z1 rfl) (F (a9 3963 Mv rfl) (F Mu a5)))
lemma Mx:J 184549387 4030 3:=O 0x16066476c9 x0
lemma Et:J 102425 4030 3:=O 0x11013064073c9 x0
lemma Z4:J 77843 4030 3:=O 0x10c1101306407349 x0
lemma Eu:J oq 4030 7:=c7 jd [(318767123,4),(184549387,4),(102425,4),tr]  (by decide +kernel) (F Nt (F Mx (F Et (F Z4 a5))))
lemma wK:J 234939278 3963 7:=O 0x10803406431031c33c86086c970938c690 Eu
lemma wL:J lp 3963 9:=c7 ig [ti,(41610,4),(100687878,4),(100688256,4),(302064768,5),(302063634,5),(436315802,8),(234939278,8)]  (b5 Cj) (F (a9 3963 Z1 rfl) (F Mu (F wH (F wI (F (a9 3963 Mv rfl) (F (a9 3963 Mw rfl) (F wJ (F wK a5))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wM:J 520222687 3963 10:=c7 im [(lp,10)]  (by decide +kernel) (F wL a5)
lemma wN:J 788724719 3963 10:=O 0x16006416c26837447052482ca3ce450 wM
lemma My:J 2795 4030 5:=c7 65535 [sg]  (by decide +kernel) (F (a9 4030 c9 rfl) a5)
lemma wO:J 251658255 4030 5:=O 0x11426066476c968b My
lemma wP:J 385875991 4030 5:=O 0x114210360664770968b My
lemma wQ:J 176171 4030 5:=c7 32767 [tf]  (by decide +kernel) (F (a9 4030 J5 rfl) a5)
lemma wR:J 486539293 4030 5:=O 0x11010c114260c6cd70f691 wQ
lemma wS:J 2883595 4030 3:=O 0x14864c7549 x0
lemma Z5:J 11448363 4030 7:=c7 ns [tf,(2883595,4)]  (by decide +kernel) (F (a9 4030 J5 rfl) (F wS a5))
lemma wT:J 486658077 4030 7:=O 0x110114248c60c70d5ce54f6cf4d0691 Z5
lemma wU:J 352321557 4094 4:=O 0x114210360670968b c9
lemma wV:J 218157069 4094 5:=O 0x13063883c96126946d5 Er
lemma Mz:J 520220703 4030 9:=c7 jw [(oq,8),tr,(102425,4),(184549387,4),(251658255,6),(385875991,6),(486539293,6),(486658077,8),(352321557,5),(218157069,6)]  (by decide +kernel) (F Eu (F Z4 (F Et (F Mx (F wO (F wP (F wR (F wT (F (a9 4030 wU rfl) (F (a9 4030 wV rfl) a5))))))))))
lemma Na:J jx 3963 9:=O 0x17c00803406431c34c43c86086c980c38c51071585a Mz
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma wW:J 16110121935 3963 10:=c7 rf [(jx,10)]  (by decide +kernel) (F Na a5)
lemma Ev:J 13312000 3967 4:=O 0x14c15c534558740b i1
lemma Z6:J og 3967 4:=O 0x17c064334588670940b c9
lemma Ew:J 613419264 4093 4:=O 0x16812c12057475cd511 i1
lemma Nb:J 340788480 4093 4:=O 0x128120558750b70d691 i1
lemma Ix:J 920128896 4093 6:=c7 0x7ffffff [(613419264,5),(340788480,5)]  (by decide +kernel) (F Ew (F Nb a5))
lemma gW:J 852176000 3967 6:=O 0x13484ca64b510691717 Ix
lemma l9:J mf 4095 5:=c7 mj [(qo,4)]  (b5 Hr) (F q4 a5)
lemma G2:J mr 4095 5:=O 0x14c15035c52483ce l9
lemma X9:J pn 4095 5:=O 0x16416837052482ca3ce450 l9
lemma R3:J mw 4095 5:=O 0x14c15035c52487cd80f8d1 l9
lemma Iy:J 54539059200 4095 5:=O 0x14c15835c564770974b7cd88f8d1 l9
lemma Iz:J 738197548 4095 3:=O 0x12423c56c568b751 q4
lemma gX:J 771751982 4094 4:=c7 32767 [(738197548,4)]  (by decide +kernel) (F (a9 4094 Iz rfl) a5)
lemma gY:J 37086699520 3967 4:=O 0x18c17416413424c37c56916d7 gX
lemma gZ:J 58902408576 3967 9:=c7 im [(13312000,5),(og,5),(852176000,7),su,(pn,6),(mw,6),(54539059200,6),(37086699520,5)]  (by decide +kernel) (F Ev (F Z6 (F gW (F (a9 3967 G2 rfl) (F (a9 3967 X9 rfl) (F (a9 3967 R3 rfl) (F (a9 3967 Iy rfl) (F gY a5))))))))
lemma Dg:J 27917395584 3963 6:=c7 mj [(md,5)]  (by decide +kernel) (F (a9 3963 O0 rfl) a5)
lemma hE:J 27917395610 3963 7:=c7 jd [(27917395584,7)]  (by decide +kernel) (F Dg a5)
lemma hH:J 503318430 3581 7:=O 0x11012811c18824036437c83497096cf85a hE
lemma Dh:J 469763840 4093 4:=O 0x17002402832056c668b c9
lemma Ja:J 2665 4095 3:=c7 255 []  (b5 Ie) a5
lemma hJ:J nq 4095 3:=O rs Ja
lemma C7:J 3670926 4095 4:=c7 mj [(nq,4)]  (by decide +kernel) (F hJ a5)
lemma hV:J 234881934 4095 4:=O 0x16536946d5 C7
lemma Up:Y lp (X 3581) 8 []:=d0 ig [(503318430,8)] [] (b5 Cj) (F hH a5)
lemma Uq:Y lp (X 4093) 8 [gg]:=d0 ig [(pn,6),(469763840,5),(234881934,5)] [gg] (b5 Cj) (F (a9 4093 X9 rfl) (F Dh (F (a9 4093 hV rfl) a5)))
lemma Ur:Y lp (X 4093) 8 []:=d5 gg lp 8 4093 3581 [] Up Uq
lemma hW:J lp 4093 8:=d4 Ur
lemma hX:J 32220241950 3967 8:=O 0x11c15811013422428826435034037c84ca3ce6ce80e71585a hW
lemma hY:J 33294250015 3967 9:=c7 im [(32220241950,9)]  (by decide +kernel) (F hX a5)
lemma hZ:J 10907811840 4095 3:=O 0x18437c55494cb6cf651 q4
lemma Jb:J 15036055566 4095 5:=O 0x11c14c12422c35035457cd80f851 l9
lemma R4:J nd 4095 5:=O 0x11c16412422c36836c57cd80f851 l9
lemma Di:J qi 4095 3:=O rr q4
lemma n8:J lh 4095 5:=c7 mj [(qi,4)]  (by decide +kernel) (F Di a5)
lemma iA:J 28360310784 4095 5:=O 0x16417026c57cd88e8515945d5 n8
lemma Jc:J 13844532 4095 4:=O 0x14012023824431c42455935d5 C7
lemma Dj:J 14377014 4095 6:=c7 jd [sx,(13844532,5)]  (by decide +kernel) (F n8 (F Jc a5))
lemma iB:J 28360310810 4095 6:=O 0x158170240388554d6ce8516547d7 Dj
lemma iC:J 939524152 4095 3:=O 0x12c37434446c970f q4
lemma iD:J 872415284 4095 3:=O 0x12421033c570568b751 q4
lemma iE:J 469762076 4095 3:=O 0x11422c36834446c970f q4
lemma Jd:J qu 4095 5:=O 0x110128770d6cf751 l9
lemma Y0:J qw 4095 5:=O 0x17413c26834443457052872c7248 l9
lemma Je:J nj 4095 5:=O 0x12c13822024433452457536946d7 n8
lemma Jf:J 469763868 4095 5:=O 0x12815c22425034c420570d6ce691 n8
lemma N0:J 1006636860 4095 7:=c7 jl [(738197548,4),(939524152,4),(872415284,4),(469762076,4),(qu,6),(qw,6),(nj,6),(469763868,6)]  (by decide +kernel) (F Iz (F iC (F iD (F iE (F Jd (F Y0 (F Je (F Jf a5))))))))
lemma Jg:J io 4095 7:=O 0x11428027438436832c450488854970958a N0
lemma iF:J 32723435550 4095 8:=c7 gy [(10907811840,4),(15036055566,6),(nd,6),(28360310784,6),(28360310810,7),tb]  (by decide +kernel) (F hZ (F Jb (F R4 (F iA (F iB (F Jg a5))))))
lemma iG:J 58902183990 4095 8:=O 0x16417027436846c55945d58a08e1 iF
lemma iH:J 839068850 3967 6:=O 0x12814c15847055c534864b510691 Ix
lemma n9:J nq 4094 4:=c7 255 []  (by decide +kernel) a5
lemma Dk:J ov 3967 4:=O 0x10c1242342545388511 n9
lemma Y1:J ob 3967 4:=O 0x10c12427c25458088d4 n9
lemma Jh:J 905973174 4094 6:=c7 ns [(qw,6)]  (by decide +kernel) (F (a9 4094 Y0 rfl) a5)
lemma Ji:J 53687299250 3967 6:=O 0x11012811c17c270534588864b40b7518da Jh
lemma iI:J pw 4095 5:=O 0x110364770974b7cd88f8d1 l9
lemma iJ:J 58888252854 3967 9:=c7 g0 [(og,5),(pn,6),(839068850,7),(ov,5),(ob,5),(53687299250,7),(pw,6)]  (by decide +kernel) (F Z6 (F (a9 3967 X9 rfl) (F iH (F Dk (F Y1 (F Ji (F (a9 3967 iI rfl) a5)))))))
lemma iK:J 53687091250 4095 3:=O 0x12c18c34447c988f q4
lemma Jj:J mx 4095 3:=O rk q4
lemma Dl:J my 4095 3:=O rq q4
lemma Jk:J 36507361314 4095 3:=O 0x10c13498cb44b7cf q4
lemma Dm:J 10117120 4095 3:=O 0x15034435c53494cb3ce q4
lemma iL:J 55848206388 4095 5:=O 0x110188d80e8d1593 n8
lemma Jl:J 40812150822 4095 5:=O 0x17cd80e8d1 n8
lemma Jm:J nz 4095 5:=O 0x10c11014078893498cb44b7cf l9
lemma iM:J 53700403200 4095 5:=O 0x15814c35c54078893498cb44b7cf l9
lemma iN:J 55848419328 4095 5:=O 0x15815035c54073898cb44b88d80f l9
lemma iO:J 108186 4095 3:=c7 ri []  (by decide +kernel) a5
lemma iP:J 112347 4095 4:=c7 jl [(108186,4)]  (b5 Hs) (F iO a5)
lemma iQ:J qe 4095 4:=O 0x18801c15811013422425034037c64ca80c3ce iP
lemma m6:J ou 4095 6:=c7 jd [(mf,6)]  (b5 Bv) (F l9 a5)
lemma iR:J 57982279734 4095 6:=O 0x10800c11013864078893498cb44b80c7cf m6
lemma Jn:J 57996435510 4095 8:=c7 ig [(14377014,7),sx,(qi,4),(53687091250,4),(mx,4),(my,4),(36507361314,4),(10117120,4),(55848206388,6),(40812150822,6),(nz,6),(53700403200,6),(55848419328,6),(qe,5),(57982279734,7)]  (by decide +kernel) (F Dj (F n8 (F Di (F iK (F Jj (F Dl (F Jk (F Dm (F iL (F Jl (F Jm (F iM (F iN (F iQ (F iR a5)))))))))))))))
lemma iS:J 57996438966 3967 9:=c7 g0 [(53687299250,7),su,(mw,6),(57996435510,9)]  (by decide +kernel) (F Ji (F (a9 3967 G2 rfl) (F (a9 3967 R3 rfl) (F (a9 3967 Jn rfl) a5))))
lemma D9:J 839065650 3966 7:=c7 ri []  (by decide +kernel) a5
lemma iT:J 839065650 2031 7:=O 0x1401741444644345705 D9
lemma Jo:J 839065650 2043 7:=O 0x1441404345759 D9
lemma iU:J qz 2047 4:=O 0x12c174144464770d i1
lemma iV:J 204850 2047 4:=O 0x14412c4407 i1
lemma o8:J mf 4094 6:=c7 mj [(qo,5),(qp,5)]  (b5 Hr) (F N8 (F i1 a5))
lemma iW:J nz 2047 6:=O 0x14418c32c44078897cf o8
lemma iX:J pw 2047 6:=O 0x12c17418c34446477c970d88f o8
lemma iY:J 52344913968 4095 3:=O 0x110370974b88f8d1 q4
lemma Us:Y lc (X 2031) 8 []:=d0 jd fv [] (b5 Bw) (F iT a5)
lemma Ut:Y lc (X 2043) 8 [gi]:=d0 jd fv [gi] (b5 Bw) (F Jo a5)
lemma Uu:Y lc (X 2047) 8 [ij,gi]:=d0 jd [(36507361314,4),(qz,5),(204850,5),(nz,7),(pw,7),(52344913968,4)] [ij,gi] (b5 Bw) (F (a9 2047 Jk rfl) (F iU (F iV (F iW (F iX (F (a9 2047 iY rfl) a5))))))
lemma Uv:Y lc (X 2047) 8 [gi]:=d5 ij lc 8 2047 2043 [gi] Ut Uu
lemma Uw:Y lc (X 2047) 8 []:=d5 gi lc 8 2047 2031 [] Us Uv
lemma Dn:J lc 2047 8:=d4 Uw
lemma Jp:J 45108169386 3967 8:=O 0x17418416434c48c47055457c544734940b897 Dn
lemma iZ:J 45812809770 3967 8:=O 0x17414018416434434c48c47055457c56cd897 Dn
lemma Do:J 771754926 4094 7:=c7 jd [(nj,7)]  (by decide +kernel) (F o3 a5)
lemma jA:J 647651366 2047 7:=O 0x16811c14c17412025c214244338950b6cd Do
lemma jB:J 9584676 3839 4:=O 0x10805031853855c944b c9
lemma jC:J 13844480 3839 4:=O 0x150138558740b5cd i1
lemma jD:J 906190902 3839 7:=O 0x12c11425c238274458440468434864a511 Z2
lemma jE:J 374956054 3839 6:=O 0x12c15011423827444046844c734858a64a Jh
lemma jF:J mm 3071 6:=O 0x11c110134224240370564b3ce691 o8
lemma jG:J nh 3071 6:=O 0x15812421033c570550768b5cd751 o8
lemma jH:J mm 4079 6:=O qm o8
lemma jI:J 613564416 4087 4:=O 0x15015c568774b38d i1
lemma jJ:J 579477504 4087 4:=O 0x14c15c564774b i1
lemma Jq:J nh 4095 5:=O 0x16813427434443c57055075c958b l9
lemma jK:J 872628276 4095 5:=O 0x17413c26834441c434570538940b l9
lemma Dp:J mm 4095 5:=O qm l9
lemma Ux:Y ka (X 2047) 8 []:=d0 je [(647651366,8)] [] (b5 I3) (F jA a5)
lemma Uy:Y ka (X 3839) 8 [gb]:=d0 je [(9584676,5),(13844480,5),(906190902,8),(374956054,7)] [gb] (b5 I3) (F jB (F jC (F jD (F jE a5))))
lemma Uz:Y ka (X 3071) 8 [gw,gb]:=d0 je [(mm,7),(nh,7)] [gw,gb] (b5 I3) (F jF (F jG a5))
lemma Va:Y ka (X 4079) 8 [gj,gw,gb]:=d0 je [(mm,7)] [gj,gw,gb] (b5 I3) (F jH a5)
lemma Vb:Y ka (X 4087) 8 [gi,gj,gw,gb]:=d0 je [sx,(613564416,5),(579477504,5)] [gi,gj,gw,gb] (b5 I3) (F (a9 4087 n8 rfl) (F jI (F jJ a5)))
lemma Vc:Y ka (X 4091) 8 [gq,gi,gj,gw,gb]:=d0 je [(lh,7)] [gq,gi,gj,gw,gb] (b5 I3) (F Es a5)
lemma Vd:Y ka (X 4095) 8 [ij,gq,gi,gj,gw,gb]:=d0 je [sx,(14377014,7),(qi,4),(nh,6),(872628276,6),(mm,6)] [ij,gq,gi,gj,gw,gb] (b5 I3) (F n8 (F Dj (F Di (F Jq (F jK (F Dp a5))))))
lemma Ve:Y ka (X 4095) 8 [gq,gi,gj,gw,gb]:=d5 ij ka 8 4095 4091 [gq,gi,gj,gw,gb] Vc Vd
lemma Vf:Y ka (X 4095) 8 [gi,gj,gw,gb]:=d5 gq ka 8 4095 4087 [gi,gj,gw,gb] Vb Ve
lemma Vg:Y ka (X 4095) 8 [gj,gw,gb]:=d5 gi ka 8 4095 4079 [gj,gw,gb] Va Vf
lemma Tv:Y ka (X 4095) 8 [gw,gb]:=d5 gj ka 8 4095 3071 [gw,gb] Uz Vg
lemma Tw:Y ka (X 4095) 8 [gb]:=d5 gw ka 8 4095 3839 [gb] Uy Tv
lemma Tx:Y ka (X 4095) 8 []:=d5 gb ka 8 4095 2047 [] Ux Tw
lemma jL:J ka 4095 8:=d4 Tx
lemma jM:J 60129771576 3067 7:=O 0x18c14017436448444447053c588d D9
lemma jN:J 63250341888 3579 8:=O 0x14417438c47cd88d70d6cd3cd650850 Mp
lemma jO:J 570564642 4091 4:=O 0x144134574764b i1
lemma jP:J 25769902104 4091 4:=O 0x14012c31c43c588d851 i1
lemma Jr:J 27917393920 4091 4:=O 0x13404033c57c688984b c9
lemma jQ:J 45801971754 4091 7:=O 0x16813427435834447053c57c88ca84b6546d7 Z2
lemma Vh:Y jz (X 3067) 9 []:=d0 gy [(60129771576,8)] [] (b5 P9) (F jM a5)
lemma Vi:Y jz (X 2043) 9 [gj]:=d0 gy fv [gj] (b5 P9) (F Jo a5)
lemma Vj:Y jz (X 3579) 9 [gb,gj]:=d0 gy [(63250341888,9)] [gb,gj] (b5 P9) (F jN a5)
lemma Vk:Y jz (X 3963) 9 [gg,gb,gj]:=d0 gy [(qc,8)] [gg,gb,gj] (b5 P9) (F N9 a5)
lemma Vl:Y jz (X 4091) 9 [kf,gg,gb,gj]:=d0 gy [(nz,6),ti,(302063634,5),(570564642,5),(25769902104,5),(27917393920,5),(45801971754,8)] [kf,gg,gb,gj] (b5 P9) (F (a9 4091 Jm rfl) (F Z1 (F Mw (F jO (F jP (F Jr (F jQ a5)))))))
lemma Vm:Y jz (X 4091) 9 [gg,gb,gj]:=d5 kf jz 9 4091 3963 [gg,gb,gj] Vk Vl
lemma Vn:Y jz (X 4091) 9 [gb,gj]:=d5 gg jz 9 4091 3579 [gb,gj] Vj Vm
lemma Vo:Y jz (X 4091) 9 [gj]:=d5 gb jz 9 4091 2043 [gj] Vi Vn
lemma Vp:Y jz (X 4091) 9 []:=d5 gj jz 9 4091 3067 [] Vh Vo
lemma jR:J jz 4091 9:=d4 Vp
lemma jS:J jz 3967 9:=O 0x14410c17411018c13cd6cd70d88d7cd850650 jR
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jT:J 64340865083 3967 10:=c7 g0 [(jz,10)]  (by decide +kernel) (F jS a5)
lemma jU:J om 2047 6:=O 0x15c22c31037435487096c9696 o3
lemma jV:J lx 2047 6:=O 0x12c17414436476c9349 o8
lemma jW:J 851968000 3071 4:=O 0x15817054c764b5cd751 i1
lemma jX:J qy 3071 4:=O 0x140170564744774b i1
lemma jY:J qz 3071 4:=O 0x11c110134570564b751 i1
lemma jZ:J lq 3071 4:=O 0x17024036c83c954d654 n9
lemma kB:J 954204160 3071 4:=O 0x17025836c85c9549754 n9
lemma Dq:J qt 4095 5:=O 0x11014076c93c974b44b70d l9
lemma Js:J lq 3967 4:=O 0x13426433c86c9510715 n9
lemma R6:J nl 3967 4:=O 0x13424c33c85c9549511 n9
lemma kC:J 204850 3967 4:=O 0x11c434540b i1
lemma kD:J qy 3967 4:=O 0x164170534574740b44b i1
lemma Dr:J lx 4095 5:=O 0x16476c974b l9
lemma kE:J om 4095 5:=O 0x15815425034c45c570d6ce751 n8
lemma kF:J 436314138 4095 4:=O 0x13421c36434c43c86c9510715 C7
lemma Y2:J mq 4095 5:=O 0x14c15425035c53ce n8
lemma Vq:Y kr (X 2047) 8 []:=d0 gy [(om,7),(lx,7)] [] (b5 V7) (F jU (F jV a5))
lemma Vr:Y kr (X 3071) 8 [gb]:=d0 gy [(851968000,5),(qy,5),(qz,5),ti,(954204160,5),(qt,6)] [gb] (b5 V7) (F jW (F jX (F jY (F jZ (F kB (F (a9 3071 Dq rfl) a5))))))
lemma Vs:Y kr (X 3967) 8 [gj,gb]:=d0 gy [(13312000,5),ti,(nl,5),(204850,5),(qy,5),(lx,6)] [gj,gb] (b5 V7) (F Ev (F Js (F R6 (F kC (F kD (F (a9 3967 Dr rfl) a5))))))
lemma Vt:Y kr (X 4095) 8 [kf,gj,gb]:=d0 gy [(qt,6),(lx,6),(om,6),(436314138,5),(mq,6)] [kf,gj,gb] (b5 V7) (F Dq (F Dr (F kE (F kF (F Y2 a5)))))
lemma Vu:Y kr (X 4095) 8 [gj,gb]:=d5 kf kr 8 4095 3967 [gj,gb] Vs Vt
lemma Vv:Y kr (X 4095) 8 [gb]:=d5 gj kr 8 4095 3071 [gb] Vr Vu
lemma Vw:Y kr (X 4095) 8 []:=d5 gb kr 8 4095 2047 [] Vq Vv
lemma Jt:J kr 4095 8:=d4 Vw
lemma kG:J p3 3935 7:=O 0x11c12c32455d58e1 Mo
lemma kH:J p4 3967 6:=O 0x11c34c33457c554984b5cf8d1 o8
lemma kI:J 49404182574 3966 8:=c7 jl [(ob,5),(15036055566,6),(my,4),(p4,7)]  (by decide +kernel) (F (a9 3966 Y1 rfl) (F (a9 3966 Jb rfl) (F (a9 3966 Dl rfl) (F (a9 3966 kH rfl) a5))))
lemma Ju:J ma 3965 8:=O 0x11c12022c32455d58e1 kI
lemma Jv:J mx 4087 4:=O rk N8
lemma Jw:J kx 3959 7:=c7 mj [(nf,5),(nl,5),(mx,5)]  (by decide +kernel) (F (a9 3959 S6 rfl) (F (a9 3959 R6 rfl) (F (a9 3959 Jv rfl) a5)))
lemma kJ:J 45108341376 3959 8:=c7 jl [(kx,8)]  (b5 Ik) (F Jw a5)
lemma kK:J p3 3967 6:=O 0x18c12c11c14c37c53495c954f851 o8
lemma Vx:Y jy (X 3935) 9 []:=d0 gy [(p3,8)] [] (b5 L5) (F kG a5)
lemma Vy:Y jy (X 3963) 9 [gf]:=d0 gy fk [gf] (b5 L5) (F Mt a5)
lemma Vz:Y jy (X 3965) 9 [ij,gf]:=d0 gy [(ma,9)] [ij,gf] (b5 L5) (F Ju a5)
lemma Wa:Y jy (X 3959) 9 [4032,ij,gf]:=d0 gy fk [4032,ij,gf] (b5 L5) (F kJ a5)
lemma Wb:Y jy (X 3967) 9 [gq,4032,ij,gf]:=d0 gy [(kx,7),su,(mw,6),(nl,5),(md,5),(nf,5),(p3,7)] [gq,4032,ij,gf] (b5 L5) (F Z3 (F (a9 3967 G2 rfl) (F (a9 3967 R3 rfl) (F R6 (F O0 (F S6 (F kK a5)))))))
lemma Wc:Y jy (X 3967) 9 [4032,ij,gf]:=d5 gq jy 9 3967 3959 [4032,ij,gf] Wa Wb
lemma Wd:Y jy (X 3967) 9 [ij,gf]:=d5 4032 jy 9 3967 3965 [ij,gf] Vz Wc
lemma We:Y jy (X 3967) 9 [gf]:=d5 ij jy 9 3967 3963 [gf] Vy Wd
lemma Wf:Y jy (X 3967) 9 []:=d5 gf jy 9 3967 3935 [] Vx We
lemma kL:J jy 3967 9:=d4 Wf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma kM:J py 3967 10:=c7 jj [(jy,10)]  (b5 Ht) (F kL a5)
lemma kN:J pc 3579 7:=O 0x16c264370538d3cd4508547d5897 N9
lemma kS:J pc 3835 7:=O 0x17c284388538d4506546d5717 N9
lemma kV:J 11714560 4091 4:=O 0x13c04433855465c950b c9
lemma kW:J nl 4091 4:=O 0x13c04433455465c94cb c9
lemma lA:J 10649640 4091 4:=O 0x13c25034435452055c9 n9
lemma lB:J 9584676 4091 4:=O 0x12023824432455d5 n9
lemma lC:J 180268 4091 4:=O 0x13801822c34432453c5 c9
lemma lD:J mq 4091 6:=O 0x17413c26834436c53455485c94cb o3
lemma Wg:Y kv (X 3579) 8 []:=d0 jd [(pc,8)] [] (b5 Bx) (F kN a5)
lemma Wh:Y kv (X 3835) 8 [gg]:=d0 jd [(pc,8)] [gg] (b5 Bx) (F kS a5)
lemma Wi:Y kv (X 4091) 8 [gw,gg]:=d0 jd [(lh,7),(ov,5),(10117120,4),(11714560,5),(nl,5),(10649640,5),(9584676,5),(180268,5),(mq,7)] [gw,gg] (b5 Bx) (F Es (F Ms (F (a9 4091 Dm rfl) (F kV (F kW (F lA (F lB (F lC (F lD a5)))))))))
lemma Wj:Y kv (X 4091) 8 [gg]:=d5 gw kv 8 4091 3835 [gg] Wh Wi
lemma Wk:Y kv (X 4091) 8 []:=d5 gg kv 8 4091 3579 [] Wg Wj
lemma Ds:J kv 4091 8:=d4 Wk
lemma Jx:J jg 4091 9:=c7 gy [(kv,9)]  (b5 t7) (F Ds a5)
lemma Y3:J mc 3966 7:=c7 jl []  (b5 Hu) a5
lemma lE:J mz 3966 7:=O 0x13421c36434c47c53c86c984b510715897 Y3
lemma Jy:J p8 3966 9:=c7 gy [(nd,6),(mm,6),(mz,8)]  (by decide +kernel) (F (a9 3966 R4 rfl) (F (a9 3966 Dp rfl) (F lE a5)))
lemma lF:J jg 3965 9:=O 0x10c18411c13c28022023424c46c57c964b510691895717 Jy
lemma lG:J mc 3959 7:=O 0x14c15425035c5248 Y3
lemma Dt:J 11184810 4094 7:=c7 jl [(mf,7)]  (by decide +kernel) (F o8 a5)
lemma lH:J oj 4087 7:=O rl Dt
lemma N1:J ou 4094 7:=c7 jd [(mf,7),tf,sg]  (b5 Bv) (F o8 (F J5 (F c9 a5)))
lemma Du:J pb 4087 7:=O ql N1
lemma Dv:J re 4094 4:=O 0x16946d5 n9
lemma lI:J 21810380820 4094 4:=O 0x1103808889694715 n9
lemma Y4:J 30534534940 4094 7:=c7 jd [(469763868,6),(re,5),(21810380820,5)]  (by decide +kernel) (F (a9 4094 Jf rfl) (F Dv (F lI a5)))
lemma Dw:J kv 3967 7:=O 0x10c18412423424c46c538850a80f691895717 Y4
lemma lJ:J 11012778 4095 4:=O 0x14c11c15c22425032c3545205 C7
lemma lK:J 9963942 4095 4:=O 0x11c12022c32455d5 C7
lemma Dx:J pe 4095 5:=c7 ri []  (by decide +kernel) a5
lemma Dy:J mc 4095 6:=c7 jl [(3670926,5),(11012778,5),(9963942,5),(pe,6)]  (b5 Hu) (F C7 (F lJ (F lK (F Dx a5))))
lemma lL:J oz 4095 5:=c7 jd [(3670926,5)]  (b5 Hv) (F C7 a5)
lemma Wl:Y jg (X 3963) 9 []:=d0 gy ef [] (b5 t7) (F (a9 3963 Jx rfl) a5)
lemma Wm:Y jg (X 3965) 9 [ij]:=d0 gy ef [ij] (b5 t7) (F lF a5)
lemma Wn:Y jg (X 3959) 9 [4032,ij]:=d0 gy [(mq,6),(mc,8),(oj,8),(pb,8),(kv,8)] [4032,ij] (b5 t7) (F (a9 3959 Y2 rfl) (F lG (F (a9 3959 lH rfl) (F (a9 3959 Du rfl) (F (a9 3959 Dw rfl) a5)))))
lemma Wo:Y jg (X 3966) 9 [gq,4032,ij]:=d0 gy [(mf,7),(kv,8),(mc,8),(qp,5)] [gq,4032,ij] (b5 t7) (F (a9 3966 o8 rfl) (F (a9 3966 Dw rfl) (F Y3 (F (a9 3966 i1 rfl) a5))))
lemma Wp:Y jg (X 3967) 9 [63,gq,4032,ij]:=d0 gy [(3670926,5),(kv,8),(mf,6),su,(mq,6),(ov,5),(mc,7),(oz,6)] [63,gq,4032,ij] (b5 t7) (F (a9 3967 C7 rfl) (F Dw (F (a9 3967 l9 rfl) (F (a9 3967 G2 rfl) (F (a9 3967 Y2 rfl) (F Dk (F (a9 3967 Dy rfl) (F (a9 3967 lL rfl) a5))))))))
lemma Wq:Y jg (X 3967) 9 [gq,4032,ij]:=d5 63 jg 9 3967 3966 [gq,4032,ij] Wo Wp
lemma Wr:Y jg (X 3967) 9 [4032,ij]:=d5 gq jg 9 3967 3959 [4032,ij] Wn Wq
lemma Ws:Y jg (X 3967) 9 [ij]:=d5 4032 jg 9 3967 3965 [ij] Wm Wr
lemma Wt:Y jg (X 3967) 9 []:=d5 ij jg 9 3967 3963 [] Wl Ws
lemma Y5:J jg 3967 9:=d4 Wt
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lM:J kp 3967 10:=c7 jj ef  (b5 L6) (F Y5 a5)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lN:J 16510910 3967 10:=c7 g0 ef  (by decide +kernel) (F Y5 a5)
lemma lO:J 15267267470 3935 8:=O 0x11c12022c32457cd80e8516536946d7 S5
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lP:J jr 3935 10:=c7 ie [(15267267470,9)]  (b5 I4) (F lO a5)
lemma lQ:J p2 3951 7:=O 0x16417431037056c57cd8d0851 D9
lemma Jz:J mv 3965 7:=O 0x16411c17432c47052457cd8d0851 D9
lemma Ka:J 15267324814 3963 9:=O 0x17c00803406431031c33c86086c970980c38c850690 Mz
lemma Kb:J mv 3966 7:=O 0x110364770974b7cd8508d1 D9
lemma lR:J 45801799680 3967 4:=O 0x16417c57478cb6cd851 i1
lemma lS:J 45097156650 3967 4:=O 0x11c33457c584b8d1 i1
lemma lT:J 45097159296 3967 4:=O 0x18c12c11c17c5349851 i1
lemma lU:J p0 4095 8:=O 0x16416c21427027431036834c75485c958b7cd80f8d0851 Jt
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Wu:Y jr (X 3935) 10 []:=d0 ie [(jr,11)] [] (b5 I4) (F lP a5)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Wv:Y jr (X 3951) 10 [gf]:=d0 ie [(p2,8)] [gf] (b5 I4) (F lQ a5)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ww:Y jr (X 3965) 10 [gi,gf]:=d0 ie [(mv,8)] [gi,gf] (b5 I4) (F Jz a5)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Wx:Y jr (X 3963) 10 [4032,gi,gf]:=d0 ie [(15267324814,10)] [4032,gi,gf] (b5 I4) (F Ka a5)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Wy:Y jr (X 3966) 10 [ij,4032,gi,gf]:=d0 ie [(mv,8)] [ij,4032,gi,gf] (b5 I4) (F Kb a5)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Wz:Y jr (X 3967) 10 [63,ij,4032,gi,gf]:=d0 ie [(ob,5),(md,5),(ov,5),(mf,6),(lx,6),(nd,6),(45801799680,5),(45097156650,5),(45097159296,5),(p0,9)] [63,ij,4032,gi,gf] (b5 I4) (F Y1 (F O0 (F Dk (F (a9 3967 l9 rfl) (F (a9 3967 Dr rfl) (F (a9 3967 R4 rfl) (F lR (F lS (F lT (F (a9 3967 lU rfl) a5))))))))))
lemma Xa:Y jr (X 3967) 10 [ij,4032,gi,gf]:=d5 63 jr 10 3967 3966 [ij,4032,gi,gf] Wy Wz
lemma Xb:Y jr (X 3967) 10 [4032,gi,gf]:=d5 ij jr 10 3967 3963 [4032,gi,gf] Wx Xa
lemma Xc:Y jr (X 3967) 10 [gi,gf]:=d5 4032 jr 10 3967 3965 [gi,gf] Ww Xb
lemma Xd:Y jr (X 3967) 10 [gf]:=d5 gi jr 10 3967 3951 [gf] Wv Xc
lemma Ty:Y jr (X 3967) 10 []:=d5 gf jr 10 3967 3935 [] Wu Xd
lemma lV:J jr 3967 10:=d4 Ty
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lW:J 51254590447 3967 11:=c7 0x3fffffffffffffffffffffffffffffffffffff [(jr,11)]  (by decide +kernel) (F lV a5)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lZ:J js 3935 10:=c7 g0 [(mz,9)]  (b5 F6) (F Mq a5)
lemma mA:J 671091240 4094 4:=O 0x16cf751 N8
lemma mB:J ov 4094 4:=O 0x10800c138634944b c9
lemma mC:J 180268 4094 4:=O 0x10803863c944b c9
lemma mD:J rb 4094 6:=O rj o3
lemma Kc:J lx 4094 6:=O 0x16476c974b o8
lemma Kd:J 191406 4094 7:=O 0x108020638c N1
lemma mE:J 771943342 4094 9:=c7 ig [(771754926,8),(qp,5),(qo,5),(re,5),(671091240,5),(ov,5),(180268,5),(rb,7),(lx,7),(191406,8)]  (by decide +kernel) (F Do (F i1 (F N8 (F Dv (F mA (F mB (F mC (F mD (F Kc (F Kd a5))))))))))
lemma mF:J lp 4079 9:=O 0x16416c26837447052482ca3ce450 mE
lemma Ke:J 32715573120 3967 7:=O 0x17c21c36442486c870888880884a68a Y4
lemma mG:J 28353603200 4093 7:=O 0x13422421c34042843c885969981b7db89c Y4
lemma Kf:J 15032386432 3967 4:=O 0x17c21c3248548808854 n9
lemma mH:J 27917289088 4095 3:=O 0x18437c52452c744a88f q4
lemma mI:J 10905191040 4095 3:=O 0x18437c52c76cf651 q4
lemma mJ:J 32715696000 3965 9:=c7 je [(md,5),(pn,6),(32715573120,8),(28353603200,8),(15032386432,5),(27917289088,4),(10905191040,4)]  (by decide +kernel) (F (a9 3965 O0 rfl) (F (a9 3965 X9 rfl) (F (a9 3965 Ke rfl) (F (a9 3965 mG rfl) (F (a9 3965 Kf rfl) (F (a9 3965 mH rfl) (F (a9 3965 mI rfl) a5)))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mK:J js 3965 10:=c7 g0 [(32715696000,10)]  (b5 F6) (F mJ a5)
lemma Kg:J 10905231360 3967 4:=O 0x13406437c53c66c984b c9
lemma Kh:J 28353495040 3967 4:=O 0x17c26438887098546d5 n9
lemma mL:J mq 2047 6:=O 0x17415c22c34435483c96cd693 o3
lemma mM:J mf 2047 6:=O 0x12c1443349 o8
lemma mN:J 2730 3583 4:=O 0x11c12c14410c1345245 i1
lemma mO:J nq 3583 4:=O 0x108024054520650b c9
lemma mP:J qk 3583 4:=O 0x13c024254538650b c9
lemma Ki:J nq 3839 4:=O rs c9
lemma mQ:J qk 3839 4:=O rp c9
lemma Kj:J rg 3839 4:=O 0x10805031852055c9 c9
lemma Xe:Y jg (X 2047) 8 []:=d0 gy [(mq,7),(mf,7)] [] (b5 t7) (F mL (F mM a5))
lemma Xf:Y jg (X 3583) 8 [gb]:=d0 gy [(mf,6),(mq,6),(2730,5),(nq,5),(qk,5)] [gb] (b5 t7) (F (a9 3583 l9 rfl) (F (a9 3583 Y2 rfl) (F mN (F mO (F mP a5)))))
lemma Xg:Y jg (X 3839) 8 [gg,gb]:=d0 gy [su,sx,(nq,5),(qk,5),(rg,5)] [gg,gb] (b5 t7) (F (a9 3839 G2 rfl) (F (a9 3839 n8 rfl) (F Ki (F mQ (F Kj a5)))))
lemma Xh:Y jg (X 4087) 8 [gw,gg,gb]:=d0 gy [(pb,8)] [gw,gg,gb] (b5 t7) (F Du a5)
lemma Xi:Y jg (X 4091) 8 [gq,gw,gg,gb]:=d0 gy ef [gq,gw,gg,gb] (b5 t7) (F Jx a5)
lemma Xj:Y jg (X 3967) 8 [ij,gq,gw,gg,gb]:=d0 gy ef [ij,gq,gw,gg,gb] (b5 t7) (F Y5 a5)
lemma Xk:Y jg (X 4095) 8 [kf,ij,gq,gw,gg,gb]:=d0 gy [(pe,6),su,sx,(mf,6),(mc,7)] [kf,ij,gq,gw,gg,gb] (b5 t7) (F Dx (F G2 (F n8 (F l9 (F Dy a5)))))
lemma Xl:Y jg (X 4095) 8 [ij,gq,gw,gg,gb]:=d5 kf jg 8 4095 3967 [ij,gq,gw,gg,gb] Xj Xk
lemma Xm:Y jg (X 4095) 8 [gq,gw,gg,gb]:=d5 ij jg 8 4095 4091 [gq,gw,gg,gb] Xi Xl
lemma Xn:Y jg (X 4095) 8 [gw,gg,gb]:=d5 gq jg 8 4095 4087 [gw,gg,gb] Xh Xm
lemma Tz:Y jg (X 4095) 8 [gg,gb]:=d5 gw jg 8 4095 3839 [gg,gb] Xg Xn
lemma Ua:Y jg (X 4095) 8 [gb]:=d5 gg jg 8 4095 3583 [gb] Xf Tz
lemma Ub:Y jg (X 4095) 8 []:=d5 gb jg 8 4095 2047 [] Xe Ua
lemma Dz:J jg 4095 8:=d4 Ub
lemma mR:J p8 4095 8:=O 0x11c18410c13422028023c24c46c57c964b510691895717 Dz
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xo:Y js (X 3935) 10 []:=d0 g0 er [] (b5 F6) (F lZ a5)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xp:Y js (X 3963) 10 [gf]:=d0 g0 [(15267324814,10)] [gf] (b5 F6) (F Ka a5)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xq:Y js (X 3951) 10 [ij,gf]:=d0 g0 [(lp,10)] [ij,gf] (b5 F6) (F (a9 3951 mF rfl) a5)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xr:Y js (X 3965) 10 [gi,ij,gf]:=d0 g0 er [gi,ij,gf] (b5 F6) (F mK a5)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xs:Y js (X 3966) 10 [4032,gi,ij,gf]:=d0 g0 [(p8,10)] [4032,gi,ij,gf] (b5 F6) (F Jy a5)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xt:Y js (X 3967) 10 [63,4032,gi,ij,gf]:=d0 g0 [(32715573120,8),(mm,6),(nd,6),(md,5),ti,(og,5),(10905231360,5),(28353495040,5),(p8,9)] [63,4032,gi,ij,gf] (b5 F6) (F Ke (F (a9 3967 Dp rfl) (F (a9 3967 R4 rfl) (F O0 (F Js (F Z6 (F Kg (F Kh (F (a9 3967 mR rfl) a5)))))))))
lemma Xu:Y js (X 3967) 10 [4032,gi,ij,gf]:=d5 63 js 10 3967 3966 [4032,gi,ij,gf] Xs Xt
lemma Xv:Y js (X 3967) 10 [gi,ij,gf]:=d5 4032 js 10 3967 3965 [gi,ij,gf] Xr Xu
lemma Xw:Y js (X 3967) 10 [ij,gf]:=d5 gi js 10 3967 3951 [ij,gf] Xq Xv
lemma Xx:Y js (X 3967) 10 [gf]:=d5 ij js 10 3967 3963 [gf] Xp Xw
lemma Uc:Y js (X 3967) 10 []:=d5 gf js 10 3967 3935 [] Xo Xx
lemma mS:J js 3967 10:=d4 Uc
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mT:J 33806219231 3967 11:=c7 ol er  (by decide +kernel) (F mS a5)
lemma mU:J mc 3965 7:=O 0x11c12022c32455d5 Y3
lemma mV:J 10737418890 4093 4:=O 0x11c12c32457cd851 i1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ea:J mt 3965 10:=c7 ig [(ma,9),(15032386432,5),(mv,8),(mw,6),(mc,8),(10737418890,5)]  (b5 By) (F Ju (F (a9 3965 Kf rfl) (F Jz (F (a9 3965 R3 rfl) (F mU (F (a9 3965 mV rfl) a5))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mW:J oa 3965 11:=c7 im [(mt,11)]  (by decide +kernel) (F Ea a5)
lemma Kk:J pu 2045 10:=O ny Ea
lemma Eb:J kb 3069 10:=O ot Ea
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma mX:J ji 3069 11:=c7 ie ei  (b5 Q0) (F Eb a5)
lemma Kl:J pe 3837 7:=O 0x17c28438853483c940b6546d5717 N9
lemma mY:J 15036056448 3837 6:=O 0x14075073483c95494ca89f81f Dg
lemma mZ:J 49392126894 3837 8:=O 0x12006411c16027432c470524580c7cd8d0851 J6
lemma nA:J 27924209664 3963 6:=O 0x14c754958a Dg
lemma Km:J 62292467712 3963 8:=c7 jl [(27917393920,5),(13312000,5),(nl,5),(mx,4),(kx,7),(27924209664,7)]  (by decide +kernel) (F (a9 3963 Jr rfl) (F (a9 3963 Ev rfl) (F (a9 3963 R6 rfl) (F (a9 3963 Jj rfl) (F (a9 3963 Z3 rfl) (F nA a5))))))
lemma nB:J ma 3837 8:=O 0x14073483c944b59351389f81f Km
lemma nC:J 47244643116 4093 5:=O 0x12008412c13024433452458068c7 J2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Y6:J mt 3837 10:=c7 ig [(mw,6),(nq,5),(rg,5),(pe,8),(15036056448,7),(49392126894,9),(ma,9),(47244643116,6)]  (b5 By) (F (a9 3837 R3 rfl) (F (a9 3837 Ki rfl) (F (a9 3837 Kj rfl) (F Kl (F mY (F mZ (F nB (F (a9 3837 nC rfl) a5))))))))
lemma nD:J 65446874880 3581 10:=O 0x17416c26837052872c72485938d38548157d7897 Y6
lemma nE:J pu 3837 10:=O ny Y6
lemma nF:J 26172458496 4093 4:=O 0x17022422836c8854895 n9
lemma nG:J 25769805336 4093 4:=O 0x12812c31c424588d851 i1
lemma nH:J 21810382080 4093 4:=O 0x1802202283889694715 n9
lemma Kn:J 11537152 4093 4:=O 0x15c02405032c3205546 c9
lemma nI:J 10488360 4093 4:=O 0x15c22425032c3545205 n9
lemma Ko:J rg 4093 4:=O 0x12022c32455d5 n9
lemma nJ:J 30064772864 4093 4:=O 0x120028388524580684b c9
lemma nK:J 42949675560 4093 4:=O 0x18412c14433452458c7 i1
lemma nL:J 886050048 2045 7:=O 0x12c12842055cd590511699759 D9
lemma Kp:J kb 3581 10:=O ot Y6
lemma nM:J 2860 4093 4:=O 0x12001822c3245 c9
lemma Xy:Y kb (X 2045) 9 []:=d0 ig [(886050048,8)] [] (b5 L7) (F nL a5)
lemma Xz:Y kb (X 3069) 9 [gb]:=d0 ig ei [gb] (b5 L7) (F Eb a5)
lemma Ya:Y kb (X 3581) 9 [gj,gb]:=d0 ig ei [gj,gb] (b5 L7) (F Kp a5)
lemma Yb:Y kb (X 3837) 9 [gg,gj,gb]:=d0 ig [(pe,8)] [gg,gj,gb] (b5 L7) (F Kl a5)
lemma Yc:Y kb (X 4093) 9 [gw,gg,gj,gb]:=d0 ig [(613419264,5),(469763840,5),(rg,5),(11537152,5),(1006636860,8),(qw,6),tq] [gw,gg,gj,gb] (b5 L7) (F Ew (F Dh (F Ko (F Kn (F (a9 4093 N0 rfl) (F (a9 4093 Y0 rfl) (F nM a5)))))))
lemma Yd:Y kb (X 4093) 9 [gg,gj,gb]:=d5 gw kb 9 4093 3837 [gg,gj,gb] Yb Yc
lemma Ye:Y kb (X 4093) 9 [gj,gb]:=d5 gg kb 9 4093 3581 [gj,gb] Ya Yd
lemma Yf:Y kb (X 4093) 9 [gb]:=d5 gj kb 9 4093 3069 [gb] Xz Ye
lemma Yg:Y kb (X 4093) 9 []:=d5 gb kb 9 4093 2045 [] Xy Yf
lemma N2:J kb 4093 9:=d4 Yg
lemma nN:J 64440241980 4093 9:=O 0x15425035845c524885a81b89c8dd N2
lemma nO:J pu 4093 9:=O 0x16c26837447052482ca8548158d6897 N2
lemma nP:J 65446874880 4093 9:=O 0x18028438c48852ca6946d5756717 N2
lemma nQ:J oj 4095 6:=c7 jl [su,sx]  (b5 Ii) (F G2 (F n8 a5))
lemma nR:J 55848209716 4095 6:=O 0x110128788d80e8d1593 nQ
lemma nS:J 60144225792 4095 5:=O 0x18c18438852872c75cd54f591 l9
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Yh:Y ji (X 2045) 11 []:=d0 ie em [] (b5 Q0) (F Kk a5)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Yi:Y ji (X 3069) 11 [gb]:=d0 ie [(ji,12)] [gb] (b5 Q0) (F mX a5)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Yj:Y ji (X 3581) 11 [gj,gb]:=d0 ie [(65446874880,11)] [gj,gb] (b5 Q0) (F nD a5)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Yk:Y ji (X 3837) 11 [gg,gj,gb]:=d0 ie em [gg,gj,gb] (b5 Q0) (F nE a5)
abbrev v5 (d:ℕ) (s:i3):=!e7 ji oe 43558898712 ie ku d s.ls s.pz s.ws
abbrev Sn:List G:=j4 ji oe dp (X 4093)
abbrev V1:List i3:=((v4 ji [gw,gg,gj,gb] Sn).filter (fun l=>n6 ji [gw,gg,gj,gb] l&&m8 ie ku pf 11 l)).map (fun l=>⟨0,AJ pf (i8 l),l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Sb:V1.all (fun s=>!l7 oe s.ws)=true:=by decide +kernel
abbrev z5:List i3:=V1.flatMap (s7 ji ie ku 10)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Rf:(z5.take 8).all (v5 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Rg:((z5.drop 8).take 8).all (v5 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Rh:((z5.drop 16).take 8).all (v5 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ri:((z5.drop 24).take 8).all (v5 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Rj:((z5.drop 32).take 8).all (v5 10)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Rk:(z5.drop 40).all (v5 10)=true:=by decide +kernel
lemma Qr:V1.all (v5 11)=true:=Bd ji oe 43558898712 ie ku 8 V1 Sb (Bs z5 (v5 10) 8 Rf (B8 z5 (v5 10) 8 8 Rg (B8 z5 (v5 10) 16 8 Rh (B8 z5 (v5 10) 24 8 Ri (B8 z5 (v5 10) 32 8 Rj Rk)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Yl:Y ji (X 4093) 11 [gw,gg,gj,gb]:=d0 ie dp [gw,gg,gj,gb] (by decide +kernel) (F (a9 4093 Je rfl) (F (a9 4093 Y0 rfl) (F (a9 4093 Jd rfl) (F Nb (F Ew (F Dh (F nF (F nG (F nH (F Kn (F nI (F Ko (F nJ (F nK (F N2 (F nN (F nO (F nP (F (a9 4093 nR rfl) (F (a9 4093 nS rfl) a5)))))))))))))))))))) Qr
lemma Ym:Y ji (X 4093) 11 [gg,gj,gb]:=d5 gw ji 11 4093 3837 [gg,gj,gb] Yk Yl
lemma Yn:Y ji (X 4093) 11 [gj,gb]:=d5 gg ji 11 4093 3581 [gj,gb] Yj Ym
lemma Yo:Y ji (X 4093) 11 [gb]:=d5 gj ji 11 4093 3069 [gb] Yi Yn
lemma Yp:Y ji (X 4093) 11 []:=d5 gb ji 11 4093 2045 [] Yh Yo
lemma Kq:J ji 4093 11:=d4 Yp
lemma R7:J 65447116860 4091 11:=O nt Kq
lemma N3:J ni 4031 7:=c7 jl []  (b5 If) a5
lemma nT:J 46892318763 4031 7:=O 0x110378c7cd8508d171b N3
lemma Ec:J qx 4031 7:=O 0x14804c15845c5 N3
lemma G3:J 23997186070 4063 6:=c7 jd []  (by decide +kernel) a5
lemma Kr:J 391906752 4031 6:=O 0x11c15012022846848067d2656898 G3
lemma m2:J ll 4095 6:=c7 ns [sx]  (by decide +kernel) (F n8 a5)
lemma Ks:J 31632654336 4095 6:=O 0x16006817026c578c80d88e8515935135d5 m2
lemma nU:J 16110060480 4095 6:=O 0x11801c120224578c7cd80e8515d5 m2
lemma nV:J od 4095 6:=O 0x16006417026c54864c75c950a78c7cd88e851 m2
lemma Kt:J 29451091968 4095 6:=O 0x16006417026c578c7cd88e8515945d5 m2
lemma nW:J 31146116928 4095 6:=O 0x118028120224578c88d80e8515935d5 m2
lemma nX:J 33814218688 4031 9:=c7 im [(391906752,7),(31632654336,7),(16110060480,7),(od,7),(29451091968,7),(31146116928,7)]  (by decide +kernel) (F Kr (F (a9 4031 Ks rfl) (F (a9 4031 nU rfl) (F (a9 4031 nV rfl) (F (a9 4031 Kt rfl) (F (a9 4031 nW rfl) a5))))))
lemma nY:J 56922210357 4095 6:=O 0x110178c88d80e8d1593 m2
lemma Ku:J 56922427392 4095 6:=O 0x14805815035c57863064073898cb44b88d80f m6
lemma Kv:J 54774411264 4095 6:=O 0x14805814c35c57863064078893498cb44b7cf m6
lemma nZ:J 54761041971 4095 6:=O 0x10c11017863064078893498cb44b7cf m6
lemma oA:J 41886154791 4095 6:=O 0x178c7cd80e8d1 m2
lemma E2:J 170601 4095 4:=c7 ri [(qo,4)]  (by decide +kernel) (F q4 a5)
lemma Kw:J 9318435 4095 4:=O 0x11804803002c14c34432453455cf E2
lemma oB:J 52626194481 4095 4:=O 0x11807808c32c424588548c5cf591 E2
lemma oC:J 59070443575 4095 9:=c7 im [(ll,7),(57996435510,9),(56922210357,7),(56922427392,7),(54774411264,7),(54761041971,7),(41886154791,7),(9318435,5),(52626194481,5)]  (by decide +kernel) (F m2 (F Jn (F nY (F Ku (F Kv (F nZ (F oA (F Kw (F oB a5)))))))))
lemma oE:J qk 4095 3:=O rp Ja
lemma N4:J 3727374 4091 4:=c7 mj [(qk,4)]  (by decide +kernel) (F (a9 4091 oE rfl) a5)
lemma oF:J 11995709451 4031 4:=O 0x13407c24c364378e60f8546d5 N4
lemma R8:J oz 4091 6:=c7 jd [(3727374,5)]  (b5 Hv) (F N4 a5)
lemma oG:J qb 4031 6:=O 0x13402001c18410c17823c24c47c938c510895 R8
lemma oH:J oq 4031 6:=O 0x13400801c36434c46083c86c938c510715 R8
lemma oI:J 29444014107 4031 6:=O 0x13407c24c36431c488870978e60f8546d5 R8
lemma oJ:J qd 4031 4:=O 0x13408410c17823c24c438c510895 N4
lemma oK:J rd 4031 4:=O 0x13400806434c438c60f510715 N4
lemma oL:J oc 4031 8:=c7 je [(11995709451,5),(qb,7),(oq,7),(29444014107,7),(qd,5),(rd,5)]  (b5 Ig) (F oF (F oG (F oH (F oI (F oJ (F oK a5))))))
lemma Ed:J qe 4063 5:=c7 jl []  (by decide +kernel) a5
lemma oM:J pv 4031 5:=O 0x11c140118288228458b7cc38c4d18d481e Ed
lemma oN:J 41886157248 4095 6:=O 0x14804c15035c524878c7cd80f8d1 m6
lemma oO:J 23991508992 4095 4:=O 0x18804037057c634964b80c3ce691 E2
lemma oP:J 23997276160 4063 5:=c7 jl [(23991508992,5)]  (by decide +kernel) (F (a9 4063 oO rfl) a5)
lemma oR:J 23991509014 4095 6:=O 0x18801c11013422424037057c664b80c3ce691 m6
lemma R9:J 23997276182 4063 8:=c7 0xffffffffffffff [(qe,6),(23997186070,7),(23997276160,6),(23991509014,7)]  (by decide +kernel) (F Ed (F G3 (F oP (F (a9 4063 oR rfl) a5))))
lemma Ee:J 14646720 4031 8:=O 0x11c12023422844c47c664b80c510691892717 R9
lemma oS:J 59070447040 4031 9:=c7 g0 [(56922427392,7),(54774411264,7),(pv,6),(41886157248,7),(14646720,9)]  (by decide +kernel) (F (a9 4031 Ku rfl) (F (a9 4031 Kv rfl) (F oM (F (a9 4031 oN rfl) (F Ee a5)))))
lemma Kx:J 989859579 4031 8:=O 0x18805812811427024037c64c734964b50b6ce81875a R9
lemma oT:J 755159085 4094 7:=O 0x13063883c944b Af
lemma oU:J ph 4094 8:=c7 jw [(lx,7),(755159085,8)]  (b5 Hw) (F Kc (F oT a5))
lemma oV:J jx 3583 8:=O 0x18003c06418410c13426022425456873883085117537db oU
lemma oW:J oz 3835 7:=O 0x12403807415011422024436873cc60d54d653 S4
lemma Ky:J 630458725 4094 5:=c7 ns []  (by decide +kernel) a5
lemma oX:J 15032443790 4091 5:=O 0x13806816023427433c58065074887c85c984b Ky
lemma Kz:J 15036112910 4095 6:=O 0x18003c01c18410c13421825457c94cb38c511 m6
lemma Ef:J qf 4095 6:=O 0x12403801c15012028053cc48d54d8517d7 m2
lemma Yq:Y jx (X 3579) 8 []:=d0 jw [(jx,9)] [] (b5 Q6) (F (a9 3579 oV rfl) a5)
lemma Yr:Y jx (X 3963) 8 [gg]:=d0 jw [(jx,10)] [gg] (b5 Q6) (F Na a5)
lemma Ys:Y jx (X 3835) 8 [kf,gg]:=d0 jw [(oz,8)] [kf,gg] (b5 Q6) (F oW a5)
lemma Yt:Y jx (X 4091) 8 [gw,kf,gg]:=d0 jw [(oz,7),(15032443790,6),(15036112910,7),(qf,7)] [gw,kf,gg] (b5 Q6) (F R8 (F oX (F (a9 4091 Kz rfl) (F (a9 4091 Ef rfl) a5))))
lemma Yu:Y jx (X 4091) 8 [kf,gg]:=d5 gw jx 8 4091 3835 [kf,gg] Ys Yt
lemma Yv:Y jx (X 4091) 8 [gg]:=d5 kf jx 8 4091 3963 [gg] Yr Yu
lemma Yw:Y jx (X 4091) 8 []:=d5 gg jx 8 4091 3579 [] Yq Yv
lemma La:J jx 4091 8:=d4 Yw
lemma oY:J ph 4031 8:=O 0x13c08000c18416412426023425456873083885117537db La
lemma Lb:J qv 4015 8:=O 0x14806006815847445c570538d450654 J6
lemma Lc:J qv 4023 8:=O rm J6
lemma oZ:J qv 4031 7:=O rm N3
lemma Ld:J 391905303 4031 6:=O 0x18005016847d2656898 G3
lemma pA:J 937164855 4031 8:=O 0x18005016843855cd7507d2656898 R9
lemma pB:J 385970199 4095 6:=O 0x11806001c16412426832c47053ce450 m6
lemma Eg:J 903086133 4095 6:=O 0x13006006813427434443c57054865075c958b m6
lemma pC:J ll 4023 7:=O rn Z5
lemma pD:J ml 4015 7:=O 0x16006416c26837447053ce450 Eu
lemma pE:J ml 4031 6:=O 0x13c00c1641242602342545687308388511753 R8
lemma Le:J 3993615 4091 5:=c7 ns [(3727374,5)]  (by decide +kernel) (F N4 a5)
lemma pF:J 630607909 4031 5:=O 0x13003800806814435034853c560d7535d5 Le
lemma Yx:Y kd (X 4023) 8 []:=d0 gy [(ll,8)] [] (b5 L9) (F pC a5)
lemma Yy:Y kd (X 4027) 8 [gq]:=d0 gy [(kd,10)] [gq] (b5 L9) (F Ep a5)
lemma Yz:Y kd (X 4015) 8 [ij,gq]:=d0 gy [(ml,8)] [ij,gq] (b5 L9) (F pD a5)
lemma Za:Y kd (X 4030) 8 [gi,ij,gq]:=d0 gy [(ml,8)] [gi,ij,gq] (b5 L9) (F S4 a5)
lemma Zb:Y kd (X 4031) 8 [63,gi,ij,gq]:=d0 gy [(ll,7),(ml,7),(630607909,6)] [63,gi,ij,gq] (b5 L9) (F (a9 4031 m2 rfl) (F pE (F pF a5)))
lemma Zc:Y kd (X 4031) 8 [gi,ij,gq]:=d5 63 kd 8 4031 4030 [gi,ij,gq] Za Zb
lemma Zd:Y kd (X 4031) 8 [ij,gq]:=d5 gi kd 8 4031 4015 [ij,gq] Yz Zc
lemma Ze:Y kd (X 4031) 8 [gq]:=d5 ij kd 8 4031 4027 [gq] Yy Zd
lemma Zf:Y kd (X 4031) 8 []:=d5 gq kd 8 4031 4023 [] Yx Ze
lemma Lf:J kd 4031 8:=d4 Zf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Zg:Y ko (X 4015) 10 []:=d0 ie ej [] (b5 Q1) (F Lb a5)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Zh:Y ko (X 4023) 10 [gi]:=d0 ie ej [gi] (b5 Q1) (F Lc a5)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Zi:Y ko (X 4027) 10 [gq,gi]:=d0 ie [(pg,10)] [gq,gi] (b5 Q1) (F Mm a5)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Zj:Y ko (X 4030) 10 [ij,gq,gi]:=d0 ie [(ni,9)] [ij,gq,gi] (b5 Q1) (F J6 a5)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Zk:Y ko (X 4031) 10 [63,ij,gq,gi]:=d0 ie [(qx,8),(ll,7),(ni,8),(qv,8),(391905303,7),(937164855,9),(385970199,7),(903086133,7),(kd,9)] [63,ij,gq,gi] (b5 Q1) (F Ec (F (a9 4031 m2 rfl) (F N3 (F oZ (F Ld (F pA (F (a9 4031 pB rfl) (F (a9 4031 Eg rfl) (F Lf a5)))))))))
lemma Zl:Y ko (X 4031) 10 [ij,gq,gi]:=d5 63 ko 10 4031 4030 [ij,gq,gi] Zj Zk
lemma Zm:Y ko (X 4031) 10 [gq,gi]:=d5 ij ko 10 4031 4027 [gq,gi] Zi Zl
lemma Zn:Y ko (X 4031) 10 [gi]:=d5 gq ko 10 4031 4023 [gi] Zh Zm
lemma Zo:Y ko (X 4031) 10 []:=d5 gi ko 10 4031 4015 [] Zg Zn
lemma pG:J ko 4031 10:=d4 Zo
lemma Lg:J 64340627195 4031 10:=O 0x16006416c21427027431036834864c75c950a58b78c7cd88e8d0851 pG
lemma Lh:J oo 4029 8:=O 0x11802812c420548c60c5cd70d510750691656 J6
lemma Li:J oo 4031 7:=O 0x14805015845c530634840a44b699 N3
lemma pH:J 869010624 4031 6:=O 0x12815c27021c44c45847c664b50b89281875a G3
lemma pI:J 664537536 4031 6:=O 0x12c16812021c45048068925937536537177d8 G3
lemma pJ:J 922975680 4031 8:=O 0x11c12023422846447c64cb80c690511756898 R9
lemma Y7:J oi 4095 6:=O ro m6
lemma pK:J 385971648 4095 6:=O 0x16006416837052482ca3ce450 m6
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Zp:Y kl (X 4015) 10 []:=d0 g0 ej [] (b5 Q2) (F Lb a5)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Zq:Y kl (X 4023) 10 [gi]:=d0 g0 ej [gi] (b5 Q2) (F Lc a5)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Zr:Y kl (X 4027) 10 [gq,gi]:=d0 g0 [(869219520,10)] [gq,gi] (b5 Q2) (F Mj a5)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Zs:Y kl (X 4029) 10 [ij,gq,gi]:=d0 g0 [(oo,9)] [ij,gq,gi] (b5 Q2) (F Lh a5)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Zt:Y kl (X 4031) 10 [4032,ij,gq,gi]:=d0 g0 [(391906752,7),(14646720,9),(qx,8),(oo,8),(869010624,7),(664537536,7),(922975680,9),(oi,7),(385971648,7)] [4032,ij,gq,gi] (b5 Q2) (F Kr (F Ee (F Ec (F Li (F pH (F pI (F pJ (F (a9 4031 Y7 rfl) (F (a9 4031 pK rfl) a5)))))))))
lemma Zu:Y kl (X 4031) 10 [ij,gq,gi]:=d5 4032 kl 10 4031 4029 [ij,gq,gi] Zs Zt
lemma Zv:Y kl (X 4031) 10 [gq,gi]:=d5 ij kl 10 4031 4027 [gq,gi] Zr Zu
lemma Zw:Y kl (X 4031) 10 [gi]:=d5 gq kl 10 4031 4023 [gi] Zq Zv
lemma Zx:Y kl (X 4031) 10 []:=d5 gi kl 10 4031 4015 [] Zp Zw
lemma pL:J kl 4031 10:=d4 Zx
lemma pM:J p9 3999 9:=O nu Ep
lemma Eh:J rh 4094 4:=O 0x13063c944b c9
lemma S2:J ou 4030 8:=c7 jd [tf,sg,(715,4),(rh,5)]  (b5 Bv) (F (a9 4030 J5 rfl) (F (a9 4030 c9 rfl) (F x0 (F (a9 4030 Eh rfl) a5))))
lemma pN:J 721596459 4030 8:=O 0x16066476c974b S2
lemma pO:J ph 4030 9:=c7 jw [(721596459,9)]  (b5 Hw) (F pN a5)
lemma pP:J p7 4015 9:=O 0x16006416c214270274310368378c7cd88e80f851 pO
lemma pQ:J oh 4023 8:=O nv S2
lemma pR:J pj 4030 8:=O ox S2
lemma pS:J 25081937943 4031 5:=O 0x10802007806812c15047c5605806892717759 Ky
lemma pT:J 460062747 4031 5:=O pp Ed
lemma pU:J 528220191 4031 8:=O pp R9
lemma pV:J p7 4031 8:=O 0x13407c24c36431c488870978e60f6948546d5 La
lemma pW:J p9 4031 8:=O nu Lf
lemma Ei:J pj 4095 6:=O ox m6
lemma Lj:J oh 4095 6:=O nv m6
lemma pX:J 13962051597 4095 4:=O 0x11804802422c350354578c80f851 E2
lemma pY:J 221511693 4095 4:=O 0x114248654950b60c6cf691 E2
lemma pZ:J 31146115101 4095 6:=O 0x11804805812422c35031c454578c88d80f851 m6
lemma qA:J 31625052189 4095 6:=O 0x14807808415c28824c350480560c6cd70e691 m2
lemma Lk:J 31632654365 4095 8:=c7 je [tb,(31632654336,7),(pj,7),(13962051597,5),(221511693,5),(31146115101,7),(31625052189,7)]  (by decide +kernel) (F Jg (F Ks (F Ei (F pX (F pY (F pZ (F qA a5)))))))
lemma qB:J 16357785615 4095 6:=O 0x11806001c16412422c36836c578c7cd80f851 m6
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Zy:Y kc (X 3999) 10 []:=d0 g0 [(p9,10)] [] (b5 Q3) (F pM a5)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Zz:Y kc (X 4015) 10 [gf]:=d0 g0 [(p7,10)] [gf] (b5 Q3) (F pP a5)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma aA:Y kc (X 4023) 10 [gi,gf]:=d0 g0 [(oh,9)] [gi,gf] (b5 Q3) (F pQ a5)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma aB:Y kc (X 4030) 10 [gq,gi,gf]:=d0 g0 [(pj,9)] [gq,gi,gf] (b5 Q3) (F pR a5)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma aC:Y kc (X 4031) 10 [63,gq,gi,gf]:=d0 g0 [(29451091968,7),(391905303,7),(25081937943,6),(460062747,6),(528220191,9),(p7,9),(p9,9),(pj,7),(oh,7),(31632654365,9),(16357785615,7)] [63,gq,gi,gf] (b5 Q3) (F (a9 4031 Kt rfl) (F Ld (F pS (F pT (F pU (F pV (F pW (F (a9 4031 Ei rfl) (F (a9 4031 Lj rfl) (F (a9 4031 Lk rfl) (F (a9 4031 qB rfl) a5)))))))))))
lemma aD:Y kc (X 4031) 10 [gq,gi,gf]:=d5 63 kc 10 4031 4030 [gq,gi,gf] aB aC
lemma aE:Y kc (X 4031) 10 [gi,gf]:=d5 gq kc 10 4031 4023 [gi,gf] aA aD
lemma aF:Y kc (X 4031) 10 [gf]:=d5 gi kc 10 4031 4015 [gf] Zz aE
lemma aG:Y kc (X 4031) 10 []:=d5 gf kc 10 4031 3999 [] Zy aF
lemma Ll:J kc 4031 10:=d4 aG
lemma qC:J 59992965175 4031 10:=O 0x16006417027436846c55945d58a08e1 Ll
lemma qD:J 9320640 4031 4:=O 0x11c11823422c34c338c48f5115d5 N4
lemma qE:J 9320675 4031 5:=c7 jd [(9318435,5),(9320640,5)]  (by decide +kernel) (F (a9 4031 Kw rfl) (F qD a5))
lemma qF:J 37581109475 4031 5:=O 0x13004413452c77928d37d7 qE
lemma Lm:J 48330362880 4095 6:=O 0x17804803008415014413c254538580d5cd8d3 m2
lemma qG:J 16110120975 4095 7:=c7 0x7fffffffffffff [(oh,7),(15036112910,7)]  (by decide +kernel) (F Lj (F Kz a5))
lemma qH:J 630458725 4031 5:=O 0x13002000806812c35034853c538660d7535d5 Le
lemma qI:J 834928689 4095 4:=O 0x11806007432c424570548c5cf591 E2
lemma Ln:J 889195893 4095 6:=O 0x13006007413c26834443457052872c7248 m6
lemma qJ:J 903089525 4031 8:=c7 gy [(903086133,7),(oo,8),(630458725,6),(834928689,5),(889195893,7)]  (by decide +kernel) (F (a9 4031 Eg rfl) (F Li (F qH (F (a9 4031 qI rfl) (F (a9 4031 Ln rfl) a5)))))
lemma qK:J mu 4031 8:=O 0x16003006813427434447053c54867865077c85c98ca58b84b qJ
lemma qL:J 46182346795 4095 8:=O 0x14806003007805017c25838c344484454570580d88f6936d7 Lk
lemma qM:J oi 4087 7:=O ro N1
lemma Lo:J 9701696 4093 4:=O 0x14801805032c32055c9 c9
lemma Lp:J 2665 4093 4:=O 0x11802c3245 c9
lemma qN:J 11448363 4095 6:=O rn m2
lemma aH:Y kp (X 4087) 9 []:=d0 jj [(pb,8),(oi,8)] [] (b5 L6) (F Du (F qM a5))
lemma aI:Y kp (X 4093) 9 [gq]:=d0 jj [(jg,9),(9701696,5),sg] [gq] (b5 L6) (F (a9 4093 Dz rfl) (F Lo (F Lp a5)))
lemma aJ:Y kp (X 4091) 9 [4032,gq]:=d0 jj [(kv,9)] [4032,gq] (b5 L6) (F Ds a5)
lemma aK:Y kp (X 4094) 9 [ij,4032,gq]:=d0 jj [(191406,8),(ou,8)] [ij,4032,gq] (b5 L6) (F Kd (F N1 a5))
lemma aL:Y kp (X 4095) 9 [63,ij,4032,gq]:=d0 jj [(jg,9),(ou,7),(ll,7),(oi,7),(11448363,7)] [63,ij,4032,gq] (b5 L6) (F Dz (F m6 (F m2 (F Y7 (F qN a5)))))
lemma aM:Y kp (X 4095) 9 [ij,4032,gq]:=d5 63 kp 9 4095 4094 [ij,4032,gq] aK aL
lemma aN:Y kp (X 4095) 9 [4032,gq]:=d5 ij kp 9 4095 4091 [4032,gq] aJ aM
lemma aO:Y kp (X 4095) 9 [gq]:=d5 4032 kp 9 4095 4093 [gq] aI aN
lemma aP:Y kp (X 4095) 9 []:=d5 gq kp 9 4095 4087 [] aH aO
lemma qO:J kp 4095 9:=d4 aP
lemma qP:J 9853248 4095 4:=O 0x14805035c52483ce E2
lemma qQ:J 46182346752 4095 6:=O 0x17804803008c14c14413c27c55c534554e854 m2
lemma qR:J 956305017 4095 6:=O 0x110128760c70d6cf751 m6
lemma qS:J ra 4095 6:=O 0x13001802c13822024433452456127536946d7 m2
lemma qT:J 486541149 4095 6:=O 0x14801802815c22425034c420560c70d6ce691 m2
lemma Ej:J 1023414141 4095 8:=c7 jw [(1006636860,8),(889195893,7),(956305017,7),(ra,7),(486541149,7)]  (by decide +kernel) (F N0 (F Ln (F qR (F qS (F qT a5)))))
lemma qU:J 50478189504 4095 8:=O 0x14805425034c45c528724879885a81b7dc8dd Ej
lemma qV:J 47256354816 4095 5:=O 0x18415014413c254538580d5cd8d3 n8
lemma qW:J 15036112896 4095 4:=O 0x18003c08435453467c94cb38c511 E2
lemma qX:J kx 4095 5:=O 0x18c14c14413c27c55c534554e854 n8
lemma qY:J pb 4095 6:=O ql m6
lemma qZ:J ma 4095 7:=O 0x15425034c45c528724885a81b7dc8dd N0
lemma rA:J jy 4095 8:=c7 gy [(10117120,4),su,(qf,7),(47256354816,6),(15036112896,5),(kx,6),(pb,7),(ma,8)]  (b5 L5) (F Dm (F G2 (F Ef (F qV (F qW (F qX (F qY (F qZ a5))))))))
lemma rB:J py 4095 9:=c7 jj [(oi,7),(48330362880,7),(qf,7),(9853248,5),(46182346752,7),(50478189504,9),(jy,9)]  (b5 Ht) (F Y7 (F Lm (F Ef (F qP (F qQ (F qU (F rA a5)))))))
lemma Lq:J 37580963875 4094 4:=O 0x10c17867c98cb c9
lemma rC:J p1 4094 7:=O rt N1
lemma rD:J 42949836840 4094 4:=O 0x10c18478cb3cd i1
lemma rE:J 42949675560 4094 4:=O 0x10c184734944b8cb i1
lemma Lr:J 36507224226 4094 4:=O 0x17cd8d1 i1
lemma rF:J 45097328682 4094 6:=O 0x10c18477c98cb3cd o8
lemma Ls:J 45097331370 4094 8:=c7 jd [(mf,7),(qp,5),(42949836840,5),(42949675560,5),(36507224226,5),(45097328682,7)]  (by decide +kernel) (F o8 (F i1 (F rD (F rE (F Lr (F rF a5))))))
lemma rG:J mu 4094 9:=c7 gy [(145635,6),(ou,8),sg,(rh,5),(37580963875,5),(p1,8),(45097331370,9)]  (b5 Hx) (F J2 (F N1 (F c9 (F Eh (F Lq (F rC (F Ls a5)))))))
lemma rH:J pg 4079 9:=O 0x13007806006813427434448443c57054865075c958b7ce8d0 rG
lemma rI:J 55834574900 4094 4:=O 0x10801038068898cb c9
lemma rJ:J 56706990132 4094 6:=O 0x11038088898cb71b o3
lemma rK:J 61069069880 4094 8:=O 0x11010c12878477c98898cb6cd70f751 Ls
lemma Lt:J pu 4094 9:=c7 ig [tq,(30534534940,8),(nj,7),(55834574900,5),(56706990132,7),(61069069880,9)]  (by decide +kernel) (F a7 (F Y4 (F o3 (F rI (F rJ (F rK a5))))))
lemma Lu:J iy 4079 9:=O 0x16c26837447053c838944a40b8548158d6897 Lt
lemma rL:J qj 4087 4:=O 0x11804802422c3503545 c9
lemma rM:J 9850880 4087 4:=O 0x14805035c530638944b c9
lemma rN:J 834928640 4087 4:=O 0x14805835c560670974b c9
lemma Lv:J iy 4087 9:=O 0x11423885c83c954940a58a44b50b75a N2
lemma Lw:J 1039401021 4095 8:=O 0x16007021426c26831037434865485c950a58b Ej
lemma Lx:J 50465868783 4094 7:=c7 jw [(37580963875,5),tq]  (by decide +kernel) (F Lq (F a7 a5))
lemma rO:J ow 4087 7:=O 0x14805015425835c56066876c870974b78c7ce80f8508d1 Lx
lemma rP:J 352407552 4091 4:=O 0x130040338560670968b c9
lemma rR:J 9850880 4091 4:=O 0x13004433854865c950b c9
lemma rS:J rh 4091 4:=O 0x11803002c34432453c5 c9
lemma rT:J ow 4091 7:=O 0x13004013c24433854865875485c950b7988da81b7dc85d Lx
lemma Ly:J iy 4091 9:=O nt N2
lemma Lz:J 1023660093 4095 8:=O 0x13063883c940a44b Ej
lemma rU:J qu 4094 6:=O 0x110128770d6cf751 o8
lemma rV:J pk 4094 6:=O qn o8
lemma rW:J 11534380 4094 4:=O 0x10801405c654950b c9
lemma rX:J 10488360 4094 4:=O 0x11425c854950b n9
lemma rY:J 681574440 4094 4:=O 0x11425c86c9549754 n9
lemma rZ:J pi 4094 6:=O 0x11425c854950b75a o3
lemma Ek:J 749734700 4094 8:=c7 jd [(nj,7),tq,(nq,5),(re,5),(11534380,5),(10488360,5),(681574440,5),(pi,7)]  (by decide +kernel) (F o3 (F a7 (F n9 (F Dv (F rW (F rX (F rY (F rZ a5))))))))
lemma sA:J kb 4094 9:=c7 ig [(886050100,8),(qu,7),(pk,7),(749734700,9)]  (b5 L7) (F Z2 (F rU (F rV (F Ek a5))))
lemma sB:J iy 4094 9:=O nt sA
lemma sC:J 218103821 4094 4:=O 0x11426066c968b c9
lemma sD:J 687865897 4094 4:=O 0x16066c974b c9
lemma sE:J 766771245 4094 7:=O 0x11424865c854950b75a Af
lemma sF:J 766774125 4094 9:=c7 0x7fffffffffffff [(749734700,9),sg,(qj,5),(ra,8),(218103821,5),(687865897,5),(766771245,8)]  (by decide +kernel) (F Ek (F c9 (F Eq (F Af (F sC (F sD (F sE a5)))))))
lemma sG:J 766955565 4094 9:=O 0x13063883c944b sF
lemma sH:J 889409589 4095 6:=O 0x13001806007413c26834441c434570538940b m6
lemma sI:J 956534841 4095 6:=O 0x11016063064076c93c974b44b70d m6
lemma sJ:J 486658077 4095 6:=O 0x14806003004015c23c25034c46c538570d691 m2
lemma sK:J 971243577 4095 6:=O 0x14805815425034c45c560c70d6ce751 m2
lemma sL:J 755159085 4095 6:=O 0x13000c14413823453c56127536946d7 m2
lemma sM:J 766771245 4095 6:=O 0x13006004807415013426c25c2443385545693 m2
lemma sN:J 1005563904 4095 6:=c7 jw []  (by decide +kernel) a5
lemma sO:J ow 4095 6:=O 0x138d513699 sN
lemma sP:J 852172800 3951 7:=O 0x14c16415847445c5705450 D9
lemma sQ:J kg 4087 9:=O 0x15424c35845c53c834940a44b85969981b7db89c8dd Lt
lemma sR:J 45812809728 3967 6:=O 0x16414c37c57475c98cb6cd54f851 o8
lemma aR:Y kg (X 3951) 9 []:=d0 ig [(852172800,8)] [] (b5 V8) (F sP a5)
lemma aS:Y kg (X 3959) 9 [gi]:=d0 ig [(kg,10)] [gi] (b5 V8) (F (a9 3959 sQ rfl) a5)
lemma aT:Y kg (X 3963) 9 [gq,gi]:=d0 ig [(62292467712,9)] [gq,gi] (b5 V8) (F Km a5)
lemma aU:Y kg (X 3967) 9 [ij,gq,gi]:=d0 ig [(kx,7),(54539059200,6),(nl,5),(10905231360,5),(og,5),(28353495040,5),(nf,5),(45812809728,7)] [ij,gq,gi] (b5 V8) (F Z3 (F (a9 3967 Iy rfl) (F R6 (F Kg (F Z6 (F Kh (F S6 (F sR a5))))))))
lemma aV:Y kg (X 3967) 9 [gq,gi]:=d5 ij kg 9 3967 3963 [gq,gi] aT aU
lemma aW:Y kg (X 3967) 9 [gi]:=d5 gq kg 9 3967 3959 [gi] aS aV
lemma aX:Y kg (X 3967) 9 []:=d5 gi kg 9 3967 3951 [] aR aW
lemma Ma:J kg 3967 9:=d4 aX
lemma sS:J iy 2047 9:=O 0x18828438c47c538d70d5cd6cf54f7504d0510651691591 Ma
lemma sT:J 47256177452 3839 8:=O 0x18413c224254538850b44b80d8d3 Ds
lemma sU:J mt 3839 9:=c7 ig [(47256177452,9)]  (b5 By) (F sT a5)
lemma sV:J iy 3583 9:=O 0x15815425034c45c54073c838944b85a81b7dc8dd sU
lemma sW:J iy 3839 9:=O 0x17c28438c488538d4506936546d5756717 Ma
lemma sX:J 886259764 3071 8:=O 0x16817c28c45847448855c570538d450654 Dn
lemma sY:J 749912108 4094 8:=O rj Ek
lemma sZ:J 14909496 4095 4:=O 0x14013c25034434c45452055875c9 C7
lemma tA:J pc 4095 5:=O rj Dx
lemma tB:J pk 4095 5:=O qn l9
lemma tC:J rb 4095 5:=O 0x10c14413823453c57536946d7 n8
lemma tD:J pi 4095 5:=O 0x17415013426c25c2443385545693 n8
lemma tE:J 7454748 4095 4:=O 0x11014073883c9593 C7
lemma tF:J 1006878780 4095 7:=O nt N0
lemma tG:J 15974460 4095 6:=O 0x11014073883c944b593 Dy
lemma tH:J gz 4095 7:=O 0x17021426c26831037435485c950a58b N0
lemma aY:Y iy (X 2047) 9 []:=d0 ig ee [] (b5 D5) (F sS a5)
lemma aZ:Y iy (X 3583) 9 [gb]:=d0 ig ee [gb] (b5 D5) (F sV a5)
lemma bA:Y iy (X 3839) 9 [gg,gb]:=d0 ig ee [gg,gb] (b5 D5) (F sW a5)
lemma bB:Y iy (X 3071) 9 [gw,gg,gb]:=d0 ig [(886259764,9)] [gw,gg,gb] (b5 D5) (F sX a5)
lemma bC:Y iy (X 4079) 9 [gj,gw,gg,gb]:=d0 ig ee [gj,gw,gg,gb] (b5 D5) (F Lu a5)
lemma bE:Y iy (X 4087) 9 [gi,gj,gw,gg,gb]:=d0 ig ee [gi,gj,gw,gg,gb] (b5 D5) (F Lv a5)
lemma bF:Y iy (X 4091) 9 [gq,gi,gj,gw,gg,gb]:=d0 ig ee [gq,gi,gj,gw,gg,gb] (b5 D5) (F Ly a5)
lemma bG:Y iy (X 4094) 9 [ij,gq,gi,gj,gw,gg,gb]:=d0 ig [(749912108,9)] [ij,gq,gi,gj,gw,gg,gb] (b5 D5) (F sY a5)
lemma bH:Y iy (X 4095) 9 [63,ij,gq,gi,gj,gw,gg,gb]:=d0 ig [(qt,6),(nh,6),(13844532,5),(14909496,5),(pc,6),(pk,6),(rb,6),(pi,6),(7454748,5),(1006878780,8),(15974460,7),(gz,8)] [63,ij,gq,gi,gj,gw,gg,gb] (b5 D5) (F Dq (F Jq (F Jc (F sZ (F tA (F tB (F tC (F tD (F tE (F tF (F tG (F tH a5))))))))))))
lemma bI:Y iy (X 4095) 9 [ij,gq,gi,gj,gw,gg,gb]:=d5 63 iy 9 4095 4094 [ij,gq,gi,gj,gw,gg,gb] bG bH
lemma Ud:Y iy (X 4095) 9 [gq,gi,gj,gw,gg,gb]:=d5 ij iy 9 4095 4091 [gq,gi,gj,gw,gg,gb] bF bI
lemma Ue:Y iy (X 4095) 9 [gi,gj,gw,gg,gb]:=d5 gq iy 9 4095 4087 [gi,gj,gw,gg,gb] bE Ud
lemma Uf:Y iy (X 4095) 9 [gj,gw,gg,gb]:=d5 gi iy 9 4095 4079 [gj,gw,gg,gb] bC Ue
lemma Ug:Y iy (X 4095) 9 [gw,gg,gb]:=d5 gj iy 9 4095 3071 [gw,gg,gb] bB Uf
lemma Uh:Y iy (X 4095) 9 [gg,gb]:=d5 gw iy 9 4095 3839 [gg,gb] bA Ug
lemma Ui:Y iy (X 4095) 9 [gb]:=d5 gg iy 9 4095 3583 [gb] aZ Uh
lemma Uj:Y iy (X 4095) 9 []:=d5 gb iy 9 4095 2047 [] aY Ui
lemma tI:J iy 4095 9:=d4 Uj
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bJ:Y ju (X 4079) 10 []:=d0 im [(pg,10),(iy,10)] [] (b5 V9) (F rH (F Lu a5))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bK:Y ju (X 4087) 10 [gi]:=d0 im [(qj,5),(9850880,5),(834928640,5),(iy,10),(1039401021,9),(ow,8)] [gi] (b5 V9) (F rL (F rM (F rN (F Lv (F (a9 4087 Lw rfl) (F rO a5))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bL:Y ju (X 4091) 10 [gq,gi]:=d0 im [(352407552,5),(9850880,5),(rh,5),(ow,8),(iy,10),(1023660093,9)] [gq,gi] (b5 V9) (F rP (F rR (F rS (F rT (F Ly (F (a9 4091 Lz rfl) a5))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bM:Y ju (X 4094) 10 [ij,gq,gi]:=d0 im [(iy,10),(766955565,10)] [ij,gq,gi] (b5 V9) (F sB (F sG a5))
abbrev F4 (d:ℕ) (s:i3):=!e7 ju pl rc im me d s.ls s.pz s.ws
abbrev So:List G:=j4 ju pl ds (X 4095)
abbrev V2:List i3:=((v4 ju [63,ij,gq,gi] So).filter (fun l=>n6 ju [63,ij,gq,gi] l&&m8 im me 0x8238e38e38e38618e3 10 l)).map (fun l=>⟨0,AJ 0x8238e38e38e38618e3 (i8 l),l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Sc:V2.all (fun s=>!l7 pl s.ws)=true:=by decide +kernel
abbrev I1:List i3:=V2.flatMap (s7 ju im me 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Rl:(I1.take 12).all (F4 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Rm:((I1.drop 12).take 12).all (F4 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Rn:((I1.drop 24).take 12).all (F4 9)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ro:(I1.drop 36).all (F4 9)=true:=by decide +kernel
lemma Qs:V2.all (F4 10)=true:=Bd ju pl rc im me 7 V2 Sc (Bs I1 (F4 9) 12 Rl (B8 I1 (F4 9) 12 12 Rm (B8 I1 (F4 9) 24 12 Rn Ro)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma bN:Y ju (X 4095) 10 [63,ij,gq,gi]:=d0 im ds [63,ij,gq,gi] (by decide +kernel) (F Eg (F Ei (F Lz (F Lw (F sH (F sI (F sJ (F sK (F sL (F sM (F sO (F tI a5)))))))))))) Qs
lemma bO:Y ju (X 4095) 10 [ij,gq,gi]:=d5 63 ju 10 4095 4094 [ij,gq,gi] bM bN
lemma bP:Y ju (X 4095) 10 [gq,gi]:=d5 ij ju 10 4095 4091 [gq,gi] bL bO
lemma bQ:Y ju (X 4095) 10 [gi]:=d5 gq ju 10 4095 4087 [gi] bK bP
lemma bR:Y ju (X 4095) 10 []:=d5 gi ju 10 4095 4079 [] bJ bQ
lemma Mb:J ju 4095 10:=d4 bR
lemma Mc:J oa 4095 10:=O 0x14805815425034c45c53064073c838944b79885a81b7dc8dd Mb
lemma tJ:J 10385895 4095 7:=c7 je [(oi,7),(ll,7)]  (b5 Ij) (F Y7 (F m2 a5))
lemma tK:J 46182349504 4095 7:=O 0x17804803008c14c14413c27c55c53452c724854e854 tJ
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma tL:J 50478382063 4031 11:=c7 ol [(ll,7),(ou,7),(170601,5),(37581109475,6),(48330362880,7),(16110120975,8),(mu,9),(46182346795,9),(kp,10),(py,10),(oa,11),(46182349504,8)]  (by decide +kernel) (F (a9 4031 m2 rfl) (F (a9 4031 m6 rfl) (F (a9 4031 E2 rfl) (F qF (F (a9 4031 Lm rfl) (F (a9 4031 qG rfl) (F qK (F (a9 4031 qL rfl) (F (a9 4031 qO rfl) (F (a9 4031 rB rfl) (F (a9 4031 Mc rfl) (F (a9 4031 tK rfl) a5))))))))))))
lemma Md:J od 4029 7:=O 0x11801c128324578c7cd88f8516126537156d7 Z5
lemma Me:J 112347 4030 6:=c7 jl [(102425,4),tr,(715,4)]  (b5 Hs) (F Et (F Z4 (F x0 a5)))
lemma tM:J pv 4029 6:=O 0x17803001804412818c34031c32c48893497cf Me
lemma tN:J 212211 4031 6:=O 0x18801015811c13427057c64ca64b80c510691 G3
lemma tO:J 13581504 4031 6:=O 0x11c13422844c47c664b80c510691892717 G3
lemma tP:J 855850176 4031 6:=O 0x11c13422846447c64cb80c690511756898 G3
lemma tQ:J 7188507 4030 6:=O 0x14864c754958a Me
lemma tR:J 8253471 4030 8:=c7 0xffffffffffffff [tr,(qj,5),(7188507,7)]  (by decide +kernel) (F Z4 (F (a9 4030 Eq rfl) (F tQ a5)))
lemma tS:J 59978550720 4029 8:=O 0x11801c12022832c478c7cd80e88f8d0612653694715756 tR
lemma tT:J 79040 4029 3:=O 0x13001802814031c3349 x0
lemma tU:J 28991141568 4029 7:=O 0x11802811c324548c78c54d88d5cf7cf4d0851 Z5
lemma tV:J 31625054016 4029 7:=O 0x178018080220228388524584b6126947156d7 Mn
lemma tW:J 11811205824 4093 5:=O 0x13001803422421c33c87928547d5 Er
lemma tX:J 352322880 4093 4:=O 0x160018028320570968b c9
lemma tY:J 11811160768 4093 4:=O 0x17801801c37c524584b c9
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma tZ:J 33806219200 4029 10:=c7 rf [(od,8),(79040,4),(28991141568,8),(31625054016,8),(11811205824,6),(352322880,5),(11811160768,5)]  (by decide +kernel) (F Md (F tT (F tU (F tV (F (a9 4029 tW rfl) (F (a9 4029 tX rfl) (F (a9 4029 tY rfl) a5)))))))
lemma uA:J p1 4030 8:=O rt S2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Y8:J mu 4030 10:=c7 gy [(145635,6),(rh,5),(ou,9),(46170901227,9),(p1,9)]  (b5 Hx) (F (a9 4030 J2 rfl) (F (a9 4030 Eh rfl) (F S2 (F Mk (F uA a5)))))
lemma uB:J 55630049280 4023 10:=O 0x14804c15835c560664770974b78c7cd88f8508d1 Y8
lemma uC:J 903089525 4015 10:=O 0x13006006813427434443c57057864865077c85c98ca84b58b Y8
lemma uD:J 46182173419 3999 10:=O 0x11807802c18411c38c32457c548c54d5cf4d1 Y8
lemma uE:J p2 3966 7:=O 0x11037cd8508d171b D9
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Mf:J p0 3966 10:=c7 gy [(nd,6),(mv,8),(36507224226,5),(771754926,8),(ob,5),(p2,8)]  (by decide +kernel) (F (a9 3966 R4 rfl) (F Kb (F (a9 3966 Lr rfl) (F (a9 3966 Do rfl) (F (a9 3966 Y1 rfl) (F uE a5))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma uF:J 51254397935 3966 11:=c7 g0 [(p0,11)]  (by decide +kernel) (F Mf a5)
lemma uG:J qg 4087 7:=O 0x11c14c12425c22c35032055457cd80f851 Dt
lemma uH:J 40812153254 4087 7:=O 0x14c15425035c52487cd80f8d1 Dt
lemma uI:J 36516137088 4087 4:=O 0x14c15c57cd8d1 i1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma uJ:J 49404373934 3959 11:=c7 g0 [(mx,5),(nf,5),(40812150822,6),(kx,8),(45108169386,9),(my,4),(jg,10),(qg,8),(40812153254,8),(36516137088,5)]  (by decide +kernel) (F (a9 3959 Jv rfl) (F (a9 3959 S6 rfl) (F (a9 3959 Jl rfl) (F Jw (F (a9 3959 Jp rfl) (F (a9 3959 Dl rfl) (F (a9 3959 Y5 rfl) (F (a9 3959 uG rfl) (F (a9 3959 uH rfl) (F (a9 3959 uI rfl) a5))))))))))
lemma uK:J kr 3951 10:=O 0x16417021426c26831037434c75485c958b7cd80f8d0851 Mf
lemma bU:Y gs (X 2015) 14 (X 2015):=g3 fz dl  (b5 f7) (F (a9 2015 k4 rfl) a5)
lemma bV:Y gs (X 2031) 14 (X 2031):=g3 fz dl  (b5 f7) (F (a9 2031 k4 rfl) a5)
lemma bW:Y gs (X 2039) 14 (X 2039):=g3 fz dl  (b5 f7) (F (a9 2039 k4 rfl) a5)
lemma bX:Y gs (X 2043) 14 (X 2043):=g3 fz eg  (b5 f7) (F (a9 2043 R7 rfl) a5)
lemma bY:Y gs (X 2045) 14 (X 2045):=g3 fz em  (b5 f7) (F Kk a5)
lemma bZ:Y gs (X 2046) 14 (X 2046):=g3 fz dl  (b5 f7) (F (a9 2046 k4 rfl) a5)
lemma cA:Y gs (X 2047) 14 (X 2047):=g3 fz dl  (b5 f7) (F (a9 2047 k4 rfl) a5)
lemma cB:Y gs (X 3039) 14 (X 3039):=g3 fz dl  (b5 f7) (F (a9 3039 k4 rfl) a5)
lemma cC:Y gs (X 3055) 14 (X 3055):=g3 fz dl  (b5 f7) (F (a9 3055 k4 rfl) a5)
lemma cD:Y gs (X 3063) 14 (X 3063):=g3 fz dl  (b5 f7) (F (a9 3063 k4 rfl) a5)
lemma cE:Y gs (X 3067) 14 (X 3067):=g3 fz eg  (b5 f7) (F (a9 3067 R7 rfl) a5)
lemma cG:Y gs (X 3069) 14 (X 3069):=g3 fz ei  (b5 f7) (F Eb a5)
lemma cH:Y gs (X 3070) 14 (X 3070):=g3 fz dl  (b5 f7) (F (a9 3070 k4 rfl) a5)
lemma cI:Y gs (X 3071) 14 (X 3071):=g3 fz dl  (b5 f7) (F (a9 3071 k4 rfl) a5)
lemma cJ:Y gs (X 3551) 14 (X 3551):=g3 fz dl  (b5 f7) (F (a9 3551 k4 rfl) a5)
lemma cK:Y gs (X 3567) 14 (X 3567):=g3 fz dl  (b5 f7) (F (a9 3567 k4 rfl) a5)
lemma cL:Y gs (X 3575) 14 (X 3575):=g3 fz dl  (b5 f7) (F (a9 3575 k4 rfl) a5)
lemma cM:Y gs (X 3579) 14 (X 3579):=g3 fz eg  (b5 f7) (F (a9 3579 R7 rfl) a5)
lemma cN:Y gs (X 3581) 14 (X 3581):=g3 fz ei  (b5 f7) (F Kp a5)
lemma cO:Y gs (X 3582) 14 (X 3582):=g3 fz dl  (b5 f7) (F (a9 3582 k4 rfl) a5)
lemma cP:Y gs (X 3583) 14 (X 3583):=g3 fz dl  (b5 f7) (F (a9 3583 k4 rfl) a5)
lemma cQ:Y gs (X 3807) 14 (X 3807):=g3 fz dl  (b5 f7) (F (a9 3807 k4 rfl) a5)
lemma cR:Y gs (X 3823) 14 (X 3823):=g3 fz dl  (b5 f7) (F (a9 3823 k4 rfl) a5)
lemma cS:Y gs (X 3831) 14 (X 3831):=g3 fz dl  (b5 f7) (F (a9 3831 k4 rfl) a5)
lemma cT:Y gs (X 3835) 14 (X 3835):=g3 fz eg  (b5 f7) (F (a9 3835 R7 rfl) a5)
lemma cU:Y gs (X 3837) 14 (X 3837):=g3 fz [(mt,11)]  (b5 f7) (F Y6 a5)
lemma cV:Y gs (X 3838) 14 (X 3838):=g3 fz dl  (b5 f7) (F (a9 3838 k4 rfl) a5)
lemma cW:Y gs (X 3839) 14 (X 3839):=g3 fz dl  (b5 f7) (F (a9 3839 k4 rfl) a5)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cX:Y gs (X 3935) 14 (X 3935):=P7 fz [(gr,11),(46903590912,9),(mz,9),(54539264000,8),(jx,10),(41886157287,10)]  (b5 f7) (F (a9 3935 k4 rfl) (F vS (F Mq (F (a9 3935 vW rfl) (F wB (F wD a5))))))
lemma cY:Y gs (X 3951) 14 (X 3951):=g3 fz [(kr,11)]  (b5 f7) (F uK a5)
lemma cZ:Y gs (X 3959) 14 (X 3959):=g3 fz [(49404373934,12)]  (b5 f7) (F uJ a5)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma dB:Y gs (X 3963) 14 (X 3963):=P7 fz [(oj,9),(qc,8),(11184810,9),(46903767040,10),(788724719,11),(16110121935,11)]  (b5 f7) (F S5 (F N9 (F wE (F wG (F wN (F wW a5))))))
lemma dC:Y gs (X 3965) 14 (X 3965):=g3 fz [(oa,12)]  (b5 f7) (F mW a5)
lemma dD:Y gs (X 3966) 14 (X 3966):=g3 fz [(51254397935,12)]  (b5 f7) (F uF a5)
abbrev z6 (d:ℕ) (s:i3):=!e7 gs lu p5 fz ms d s.ls s.pz s.ws
abbrev V3:List G:=j4 gs lu dr (X 3967)
abbrev z7:List i3:=s7 gs fz ms 13 ⟨0,AJ qs (i8 V3),V3⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Sd:(!l7 lu V3)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Rp:(z7.take 8).all (z6 13)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Rq:((z7.drop 8).take 8).all (z6 13)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Rr:((z7.drop 16).take 8).all (z6 13)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Rs:((z7.drop 24).take 8).all (z6 13)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Rt:((z7.drop 32).take 8).all (z6 13)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ru:(z7.drop 40).all (z6 13)=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma dE:Y gs (X 3967) 14 (X 3967):=Nw (M:=gs) (target:=lu) (ngoal:=p5) (m60:=fz) (guard:=ms) (binit:=qs) (lanes:=dr) (A:=X 3967) (k:=11) (inpw:=V3) rfl (by decide +kernel) (F gZ (F hY (F (a9 3967 iG rfl) (F iJ (F iS (F Jp (F iZ (F (a9 3967 jL rfl) (F jT (F (a9 3967 Jt rfl) (F kM (F lM (F lN (F lW (F mT a5))))))))))))))) Sd (Bs z7 (z6 13) 8 Rp (B8 z7 (z6 13) 8 8 Rq (B8 z7 (z6 13) 16 8 Rr (B8 z7 (z6 13) 24 8 Rs (B8 z7 (z6 13) 32 8 Rt Ru)))))
lemma dF:Y gs (X 3999) 14 (X 3999):=g3 fz [(46182173419,11)]  (b5 f7) (F uD a5)
lemma dG:Y gs (X 4015) 14 (X 4015):=g3 fz [(903089525,11)]  (b5 f7) (F uC a5)
lemma dH:Y gs (X 4023) 14 (X 4023):=g3 fz [(55630049280,11)]  (b5 f7) (F uB a5)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma dI:Y gs (X 4027) 14 (X 4027):=P7 fz [(ll,8),(869219520,10),(855850227,10),(pg,10),(61218459705,10),(664697319,11),(oc,10)]  (b5 f7) (F (a9 4027 Ns rfl) (F Mj (F vC (F Mm (F vD (F vH (F vN a5)))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma dJ:Y gs (X 4029) 14 (X 4029):=P7 fz [(oa,11),sg,(9701696,5),(989859579,9),(64340627195,11),(14646720,9),(oo,9),(od,8),(pv,7),(212211,7),(13581504,7),(855850176,7),(59978550720,9),(33806219200,11)]  (b5 f7) (F (a9 4029 Mc rfl) (F (a9 4029 Lp rfl) (F (a9 4029 Lo rfl) (F (a9 4029 Kx rfl) (F (a9 4029 Lg rfl) (F (a9 4029 Ee rfl) (F Lh (F Md (F tM (F (a9 4029 tN rfl) (F (a9 4029 tO rfl) (F (a9 4029 tP rfl) (F tS (F tZ a5))))))))))))))
lemma dK:Y gs (X 4030) 14 (X 4030):=g3 fz [(mu,11)]  (b5 f7) (F Y8 a5)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma dL:Y gs (X 4031) 14 (X 4031):=P7 fz [(gr,11),(46892318763,8),(ni,8),(qx,8),(33814218688,10),(59070443575,10),(oc,9),(59070447040,10),(989859579,9),(ph,9),(64340627195,11),(kl,11),(59992965175,11),(kc,11),(50478382063,12),(ju,11)]  (b5 f7) (F (a9 4031 k4 rfl) (F nT (F N3 (F Ec (F nX (F (a9 4031 oC rfl) (F oL (F oS (F Kx (F oY (F Lg (F pL (F qC (F Ll (F tL (F (a9 4031 Mb rfl) a5))))))))))))))))
lemma dM:Y gs (X 4063) 14 (X 4063):=g3 fz dl  (b5 f7) (F (a9 4063 k4 rfl) a5)
lemma dN:Y gs (X 4079) 14 (X 4079):=g3 fz dl  (b5 f7) (F (a9 4079 k4 rfl) a5)
lemma dP:Y gs (X 4087) 14 (X 4087):=g3 fz dl  (b5 f7) (F (a9 4087 k4 rfl) a5)
lemma dQ:Y gs (X 4091) 14 (X 4091):=g3 fz eg  (b5 f7) (F R7 a5)
lemma dR:Y gs (X 4093) 14 (X 4093):=g3 fz [(ji,12)]  (b5 f7) (F Kq a5)
lemma dS:Y gs (X 4094) 14 (X 4094):=g3 fz dl  (b5 f7) (F (a9 4094 k4 rfl) a5)
lemma dT:Y gs (X 4095) 14 (X 4095):=g3 fz dl  (b5 f7) (F k4 a5)
abbrev Ic:List ℕ:=[2015,2031,2039,2043,2045,2046,2047,3039,3055,3063,3067,3069,3070,3071,3551,3567,3575,3579,3581,3582,3583,3807,3823,3831,3835,3837,3838,3839,3935,3951,3959,3963,3965,3966,3967,3999,4015,4023,4027,4029,4030,4031,4063,4079,4087,4091,4093,4094,4095]
abbrev Td:List G:=j4 gs lu [] F8
abbrev Sv:List (List G):=Td.sublists.filter (fun l=>n6 gs [] l&&m8 fz 0 0 14 l)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ry:Sv.all (fun l=>Ic.any (fun m=>l.map G.tt==c8 m))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Px:F8.all (fun x=>(AD x gs==x)&&(x != 0)&&(x != gs))=true:=by decide +kernel
theorem Op {m:ℕ} (h:Y gs (c8 m) 14 (c8 m)) (zs:List ℕ)
  (hk:zs.length ≤ 14) :
  ¬t9 (f1 gs) (g5 gs) lu 0 zs (c8 m).toFinset:=by
 have valid {x:ℕ} (hx:x ∈ c8 m):x&&&gs=x/\x≠0/\x≠gs:=by
  have hp:=List.all_eq_true.mp Px x (Rx F8 m x hx)
  simpa [Bool.and_eq_true,i7,and_assoc] using hp
 apply h zs (c8 m).toFinset hk
 . intro x hx
   have hm:=List.mem_toFinset.mp hx
   have hp:=valid hm
   exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨x,hm,hp.1⟩),hp.2⟩
 . intro x hx
   rw [(valid hx).1]
   exact List.mem_toFinset.mpr hx
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem Sl
  (every:∀ m ∈ Ic,Y gs (c8 m) 14 (c8 m)):Br gs 14:=by
 apply Pt
 apply d4
 have chk:o9 gs lu p5 fz 0 0 14 []=true:=by decide +kernel
 apply Rb (T8 (A:=F8) chk) a5
 intro l hl zs hz hp
 have h:=List.all_eq_true.mp Ry l hl
 obtain ⟨m,hm,he⟩:=List.any_eq_true.mp h
 have e:=beq_iff_eq.mp he
 rw [e] at hp
 exact Op (every m hm) zs hz hp
lemma Sf:Br gs 14:=Sl (F (P:=fun m:ℕ=>Y gs (c8 m) 14 (c8 m)) bU (F (P:=fun m:ℕ=>Y gs (c8 m) 14 (c8 m)) bV (F (P:=fun m:ℕ=>Y gs (c8 m) 14 (c8 m)) bW (F (P:=fun m:ℕ=>Y gs (c8 m) 14 (c8 m)) bX (F (P:=fun m:ℕ=>Y gs (c8 m) 14 (c8 m)) bY (F (P:=fun m:ℕ=>Y gs (c8 m) 14 (c8 m)) bZ (F (P:=fun m:ℕ=>Y gs (c8 m) 14 (c8 m)) cA (F (P:=fun m:ℕ=>Y gs (c8 m) 14 (c8 m)) cB (F (P:=fun m:ℕ=>Y gs (c8 m) 14 (c8 m)) cC (F (P:=fun m:ℕ=>Y gs (c8 m) 14 (c8 m)) cD (F (P:=fun m:ℕ=>Y gs (c8 m) 14 (c8 m)) cE (F (P:=fun m:ℕ=>Y gs (c8 m) 14 (c8 m)) cG (F (P:=fun m:ℕ=>Y gs (c8 m) 14 (c8 m)) cH (F (P:=fun m:ℕ=>Y gs (c8 m) 14 (c8 m)) cI (F (P:=fun m:ℕ=>Y gs (c8 m) 14 (c8 m)) cJ (F (P:=fun m:ℕ=>Y gs (c8 m) 14 (c8 m)) cK (F (P:=fun m:ℕ=>Y gs (c8 m) 14 (c8 m)) cL (F (P:=fun m:ℕ=>Y gs (c8 m) 14 (c8 m)) cM (F (P:=fun m:ℕ=>Y gs (c8 m) 14 (c8 m)) cN (F (P:=fun m:ℕ=>Y gs (c8 m) 14 (c8 m)) cO (F (P:=fun m:ℕ=>Y gs (c8 m) 14 (c8 m)) cP (F (P:=fun m:ℕ=>Y gs (c8 m) 14 (c8 m)) cQ (F (P:=fun m:ℕ=>Y gs (c8 m) 14 (c8 m)) cR (F (P:=fun m:ℕ=>Y gs (c8 m) 14 (c8 m)) cS (F (P:=fun m:ℕ=>Y gs (c8 m) 14 (c8 m)) cT (F (P:=fun m:ℕ=>Y gs (c8 m) 14 (c8 m)) cU (F (P:=fun m:ℕ=>Y gs (c8 m) 14 (c8 m)) cV (F (P:=fun m:ℕ=>Y gs (c8 m) 14 (c8 m)) cW (F (P:=fun m:ℕ=>Y gs (c8 m) 14 (c8 m)) cX (F (P:=fun m:ℕ=>Y gs (c8 m) 14 (c8 m)) cY (F (P:=fun m:ℕ=>Y gs (c8 m) 14 (c8 m)) cZ (F (P:=fun m:ℕ=>Y gs (c8 m) 14 (c8 m)) dB (F (P:=fun m:ℕ=>Y gs (c8 m) 14 (c8 m)) dC (F (P:=fun m:ℕ=>Y gs (c8 m) 14 (c8 m)) dD (F (P:=fun m:ℕ=>Y gs (c8 m) 14 (c8 m)) dE (F (P:=fun m:ℕ=>Y gs (c8 m) 14 (c8 m)) dF (F (P:=fun m:ℕ=>Y gs (c8 m) 14 (c8 m)) dG (F (P:=fun m:ℕ=>Y gs (c8 m) 14 (c8 m)) dH (F (P:=fun m:ℕ=>Y gs (c8 m) 14 (c8 m)) dI (F (P:=fun m:ℕ=>Y gs (c8 m) 14 (c8 m)) dJ (F (P:=fun m:ℕ=>Y gs (c8 m) 14 (c8 m)) dK (F (P:=fun m:ℕ=>Y gs (c8 m) 14 (c8 m)) dL (F (P:=fun m:ℕ=>Y gs (c8 m) 14 (c8 m)) dM (F (P:=fun m:ℕ=>Y gs (c8 m) 14 (c8 m)) dN (F (P:=fun m:ℕ=>Y gs (c8 m) 14 (c8 m)) dP (F (P:=fun m:ℕ=>Y gs (c8 m) 14 (c8 m)) dQ (F (P:=fun m:ℕ=>Y gs (c8 m) 14 (c8 m)) dR (F (P:=fun m:ℕ=>Y gs (c8 m) 14 (c8 m)) dS (F (P:=fun m:ℕ=>Y gs (c8 m) 14 (c8 m)) dT a5)))))))))))))))))))))))))))))))))))))))))))))))))
abbrev W5:List (Nat×Nat):=[(7,13),(13,19),(19,25),(13,1),(17,23),(11,29),(25,35),(23,8),(5,14),(11,20),(20,26),(19,32),(17,2),(17,6),(11,12),(6,18),(14,24),(13,30),(12,0),(11,10),(10,16),(5,22),(8,28),(7,34),(6,4),(5,9),(4,15),(0,21),(2,27),(1,33),(0,3)]
abbrev F0:Nat:=19491975612
lemma Gn:F0≠0/\F0≠f8:=by decide +kernel
lemma Qk:E4 (Ib.map (fun p=>(F0:ℕ).testBit (6*p.1.val+p.2.val)))=F0:=by decide +kernel
lemma Sq:i9 W5 f8=f8:=by decide +kernel
lemma Rw:i9 W5 F0=j9&&&f8:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Rv:(N6 f8).image (i9 W5)=N6 f8:=by decide +kernel
theorem refute_core (C:Circuit) (hF:∀ g ∈ C.gates,Cp g) (hs:C.size ≤ 14)
  (hrep:PEqualNP.Represents.Represents (fun (u:Fin 6) (v:Fin 6)=>(19491975612:ℕ).testBit (6*u.val+v.val)) C):False:=by
 have hinv:∀ i,j0 f8 (N6 f8) (f9 D7 i):=by
  intro i;by_cases h:i < 12
  . have hm:=List.all_eq_true.mp Tg i (List.mem_range.mpr h)
    simp only [Bool.or_eq_true,Nat.beq_eq,List.contains_iff_mem] at hm
    rcases hm with (h0 | h1) | hmem
    . exact Or.inl h0
    . exact Or.inr (Or.inl h1)
    . by_cases hx0:f9 D7 i=0
      . exact Or.inl hx0
      . by_cases hx1:f9 D7 i=f8
        . exact Or.inr (Or.inl hx1)
        . obtain ⟨u,hu,heq⟩:=List.mem_map.mp hmem
          exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u,hu,heq⟩),hx0,hx1⟩))
  . exact Or.inl (Sj Io (Nat.le_of_not_lt h))
 have hfin:f9 (R1 C.gates D7) C.output=F0:=by
  rw [← Qk,f9,Sr,List.map_map]
  congr 1;unfold D7;rw [List.map_map]
  apply List.map_congr_left;intro p _;exact hrep p.1 p.2
 have hb:=V0 (Tc F0 C.gates hF Gn.1 Gn.2 12 D7 (N6 f8) Io Un hinv C.output hfin) hs
 have moved:=Ap W5 f8 F0 14 (N6 f8) hb
 rw [Sq,Rw,Rv] at moved
 exact Sf moved
end CircP
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity in
theorem dV (C:Circuit) (hf:FanInTwo C)
  (_:NestedCover.ReadsBack 12 C)
  (hr:PEqualNP.Represents.Represents (fun (u v:Fin 6) =>
   (19491975612:ℕ).testBit (6*u.val+v.val)) C):15 ≤ C.size:=by
 by_contra h
 exact PEqualNP.Outside.V_meta_125499__k15_aux.refute_core C
  (fun g hg=>⟨(hf g hg).1,(hf g hg).2⟩) (by omega) hr
def Cr:PEqualNP.CircuitLowerBounds.Circuit:=⟨[⟨.or,[0,8]⟩,⟨.or,[5,6]⟩,⟨.or,[3,7]⟩,⟨.or,[13,14]⟩,⟨.or,[9,12]⟩,⟨.or,[12,14]⟩,⟨.or,[9,13]⟩,⟨.and,[15,16]⟩,⟨.or,[4,19]⟩,⟨.or,[4,10]⟩,⟨.not,[20]⟩,⟨.and,[18,21]⟩,⟨.and,[17,22]⟩,⟨.or,[23,24]⟩,⟨.or,[2,25]⟩],26⟩
theorem dU:PEqualNP.MetaComplexity.FanInTwo Cr:=by
 intro g hg
 simp only [Cr,List.mem_cons,List.not_mem_nil,or_false] at hg
 rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
end
end PEqualNP.Outside.V_meta_125499__k15_aux
open PEqualNP.Outside.V_meta_125499__k15_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_125499__k15 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 19491975612 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 19491975612 (6 * i.val + j.val)) C →
  15 ≤ C.size) := by
  refine ⟨⟨Cr, dU, ?_, ?_, ?_⟩, fun C hb hrb hr => dV C hb hrb hr⟩
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide
  · unfold PEqualNP.Represents.Represents
    decide +kernel
