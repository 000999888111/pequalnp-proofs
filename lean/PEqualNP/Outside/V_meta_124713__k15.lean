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
namespace PEqualNP.Outside.V_meta_124713__k15_aux
open Bool renaming rec → qaa, and_left_comm → qaw, and_assoc → qay, and_self → qaC, toNat_true → qaD, or_true → qaI
open Nat renaming shiftRight → qab, rec → qac, zero_lt_succ → qaf, testBit_mod_two_pow → qak, testBit_div_two_pow → qal, succ_lt_succ → qar, sub → qaE, pow_mul → qaF, zero_or → qaG, xor_assoc → qaH, mul → qaJ
open List renaming rec → qad, toFinset_cons → qae, eq_nil_of_length_eq_zero → qag, range → qai, any_map → qan, any_eq_false → qao, getD_cons_zero → qas, getD_cons_succ → qat, append_of_mem → qav, map_append → qax, mem_flatMap → qaz, filter_cons → qaA, perm_middle → qaB
open Finset renaming insert_eq_of_mem → qah, disjoint_empty_right → qaj, mem_image_of_mem → qam, filter_insert → qap, mem_union → qaq, empty_subset → qau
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
lemma ar(x y i:ℕ):(x&&&y).testBit i=(x.testBit i&&y.testBit i):=Nat.testBit_and x y i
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
lemma bu{α:Type*}[BEq α][LawfulBEq α]{a:α}{l:List α}:l.contains a=true↔a∈l:=List.contains_iff_mem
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
def l6:ℕ->ℕ->ad α->Prop
 | 0,_,av=>goal ∈ av
 | k+1,nu,av=>l6 k nu av \/
   (∃ a ∈ av,∃ b ∈ av,a≠b/\∃ z ∈ bop a b,l6 k nu (insert z av)) \/
   (0 < nu/\∃ a ∈ av,∃ z ∈ uop a,l6 k (nu - 1) (insert z av))
def n4:ℕ->ℕ->ad α->ad α->Prop
 | 0,_,d,av=>av ⊆ d
 | u+1,un,d,av=>n4 u un d av \/
   (∃ a ∈ d,∃ b ∈ d,a≠b/\∃ z ∈ bop a b,n4 u un (insert z d) av) \/
   (0 < un/\∃ a ∈ d,∃ z ∈ uop a,n4 u (un - 1) (insert z d) av)
def Jv (isU:ac) (A:ad α) (z:α):Prop :=
 match isU with
 | false=>∃ a b,a≠b/\A={a,b}/\z ∈ bop a b
 | true=>∃ a,A={a}/\z ∈ uop a
def t1 (isU:ac) (s:ad α) (z:α) (s':ad α):Prop:=∃ A d:ad α,Jv bop uop isU A z/\z ∉ s/\s=A ∪ d/\s'=insert z d
def j2:ℕ->W α->ad α->Prop
 | _,[],s=>s={goal}
 | nu,z::zs,s=>∃ s',
   (t1 bop uop false s z s'/\j2 nu zs s') \/
   (0 < nu/\t1 bop uop true s z s'/\j2 (nu - 1) zs s')
variable {bop uop goal}
lemma G5 {k d nu2:ℕ} {av:ad α} (h:l6 bop uop goal k d av) (f:d<=nu2) :
  l6 bop uop goal k nu2 av:=by
 induction k generalizing d nu2 av with
 | zero=>exact h
 | succ k ih =>
  rcases h with e | ⟨a,ha,b,hb,g,z,hz,tail⟩ | ⟨hpos,a,ha,z,hz,tail⟩
  . exact inl (ih e f)
  . exact inr (inl ⟨a,ha,b,hb,g,z,hz,ih tail f⟩)
  . exact inr (inr ⟨by omega,a,ha,z,hz,ih tail (by omega)⟩)
lemma X0 {k n d nu2:ℕ} {av:ad α} (h:l6 bop uop goal k d av)
  (f:k<=n) (e:d<=nu2):l6 bop uop goal n nu2 av:=by
 have h1:l6 bop uop goal k nu2 av:=G5 h e
 induction f with
 | refl=>exact h1
 | step _ ih=>exact inl ih
lemma I9 {k nu:ℕ} {av1 av2:ad α} (h:l6 bop uop goal k nu av1) (d:av1 ⊆ av2) :
  l6 bop uop goal k nu av2:=by
 induction k generalizing nu av1 av2 with
 | zero=>exact d h
 | succ k ih =>
  rcases h with e | ⟨a,ha,b,hb,g,z,hz,tail⟩ | ⟨f,a,ha,z,hz,tail⟩
  . exact inl (ih e d)
  . exact inr (inl ⟨a,d ha,b,d hb,g,z,hz,ih tail (ce z d)⟩)
  . exact inr (inr ⟨f,a,d ha,z,hz,ih tail (ce z d)⟩)
lemma Co {u un:ℕ} {d av1 av2:ad α}
  (h:n4 bop uop u un d av1) (f:av2 ⊆ av1):n4 bop uop u un d av2:=by
 induction u generalizing un d with
 | zero=>exact f.trans h
 | succ u ih =>
  rcases h with e | ⟨a,ha,b,hb,i,z,hz,tail⟩ | ⟨g,a,ha,z,hz,tail⟩
  . exact inl (ih e)
  . exact inr (inl ⟨a,ha,b,hb,i,z,hz,ih tail⟩)
  . exact inr (inr ⟨g,a,ha,z,hz,ih tail⟩)
lemma Iw {u un m mn:ℕ} {d av:ad α}
  (hr:n4 bop uop u un d av) (hb:l6 bop uop goal m mn av) :
  l6 bop uop goal (u+m) (un+mn) d:=by
 induction u generalizing un d with
 | zero=>simpa using G5 (I9 hb hr) (Nat.le_add_left mn un)
 | succ u ih =>
  rw[Nat.succ_add];rcases hr with e | ⟨a,ha,b,hb',g,z,hz,tail⟩ | ⟨hpos,a,ha,z,hz,tail⟩
  . exact inl (ih e)
  . exact inr (inl ⟨a,ha,b,hb',g,z,hz,ih tail⟩)
  . have f:un - 1+mn=un+mn - 1:=by omega
    exact inr (inr ⟨by omega,a,ha,z,hz,f ▸ ih tail⟩)
lemma Ii {u un:ℕ} {d av:ad α} (h:n4 bop uop u un d av) :
 n4 bop uop (u+1) un d av:=inl h
lemma Ik {u un:ℕ} {d av:ad α} (h:n4 bop uop u un d av)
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
lemma Il {u un:ℕ} {d av:ad α} (h:n4 bop uop u un d av)
  {a z:α} (ha:a ∈ av) (hz:z ∈ uop a) :
  n4 bop uop (u+1) (un+1) d (insert z av):=by
 induction u generalizing un d with
 | zero =>
  exact inr (inr ⟨qaf un,a,h ha,z,hz,ce z h⟩)
 | succ u ih =>
  rcases h with e | ⟨x,hx,y,hy,f,w,hw,tail⟩ | ⟨hpos,x,hx,w,hw,tail⟩
  . exact inl (ih e)
  . exact inr (inl ⟨x,hx,y,hy,f,w,hw,ih tail⟩)
  . have g:(un - 1)+1=un:=by omega
    exact inr (inr ⟨qaf un,x,hx,w,hw,by simpa[g] using ih tail⟩)
lemma Ig {u un:ℕ} {h s s':ad α} {z:α} {isU:ac}
  (hr:n4 bop uop u un h s) (hs:t1 bop uop isU s z s') :
  n4 bop uop (u+1) (un+isU.toNat) h s':=by
 rcases hs with ⟨A,f,g,_,d,rfl⟩;have e:f ⊆ s:=d ▸ cr
 cases isU with
 | false =>
  rcases g with ⟨a,b,i,rfl,hz⟩;have ha:a ∈ s:=d ▸ bx _ (by simp);have hb:b ∈ s:=d ▸ bx _ (by simp);simpa using Co (Ik hr ha hb i hz) (ce z e)
 | true =>
  rcases g with ⟨a,rfl,hz⟩;have ha:a ∈ s:=d ▸ bx _ (by simp);simpa using Co (Il hr ha hz) (ce z e)
lemma Ih {d nu2:ℕ} {zs:W α} {s:ad α}
  (h:j2 bop uop goal d zs s) (g:d<=nu2) :
  j2 bop uop goal nu2 zs s:=by
 induction zs generalizing d nu2 s with
 | nil=>exact h
 | cons z zs ih =>
  rcases h with ⟨s',⟨f,e⟩ | ⟨hpos,f,e⟩⟩
  . exact ⟨s',inl ⟨f,ih e g⟩⟩
  . exact ⟨s',inr ⟨by omega,f,ih e (by omega)⟩⟩
lemma Iu {k nu:ℕ} {av:ad α} (h:l6 bop uop goal k nu av) :
  ∃ zs:W α,zs.length<=k/\∃ s ⊆ av,j2 bop uop goal nu zs s:=by
 induction k generalizing nu av with
 | zero=>exact ⟨[],Nat.le_refl 0,{goal},Finset.singleton_subset_iff.mpr h,rfl⟩
 | succ k ih =>
  rcases h with l | ⟨a,ha,b,hb,n,z,hz,tail⟩ | ⟨m,a,ha,z,hz,tail⟩
  . obtain ⟨zs,e,s,hs,i⟩:=ih l;exact ⟨zs,Nat.le_succ_of_le e,s,hs,i⟩
  . obtain ⟨zs,e,t,ht,i⟩:=ih tail
    by_cases sub:t ⊆ av
    . exact ⟨zs,Nat.le_succ_of_le e,t,sub,i⟩
    . have g:z ∈ t:=by
       by_contra hn;apply sub;intro u hu;rcases bh.mp (ht hu) with rfl | ok
       . exact False.elim (hn hu)
       . exact ok
      have f:z ∉ av:=fun hh=>sub ((qah hh) ▸ ht);let d:=t.erase z
      have j:d ⊆ av:=by
       intro u hu;have hu':=cu.mp hu;exact (bh.mp (ht hu'.2)).resolve_left hu'.1
      let s:ad α:=({a,b}:ad α) ∪ d;have hs:s ⊆ av:=Finset.union_subset (Finset.insert_subset ha (Finset.singleton_subset_iff.mpr hb)) j
      refine ⟨z::zs,Nat.succ_le_succ e,s,hs,insert z d,
       inl ⟨⟨{a,b},d,⟨a,b,n,rfl,hz⟩,fun hm=>f (hs hm),rfl,rfl⟩,?_⟩⟩
      simpa[d,Finset.insert_erase g] using i
  . obtain ⟨zs,e,t,ht,i⟩:=ih tail
    by_cases sub:t ⊆ av
    . exact ⟨zs,Nat.le_succ_of_le e,t,sub,Ih i (by omega)⟩
    . have g:z ∈ t:=by
       by_contra hn;apply sub;intro u hu;rcases bh.mp (ht hu) with rfl | ok
       . exact False.elim (hn hu)
       . exact ok
      have f:z ∉ av:=fun hh=>sub ((qah hh) ▸ ht);let d:=t.erase z
      have j:d ⊆ av:=by
       intro u hu;have hu':=cu.mp hu;exact (bh.mp (ht hu'.2)).resolve_left hu'.1
      let s:ad α:={a} ∪ d;have hs:s ⊆ av:=Finset.union_subset (Finset.singleton_subset_iff.mpr ha) j
      refine ⟨z::zs,Nat.succ_le_succ e,s,hs,insert z d,
       inr ⟨m,⟨{a},d,⟨a,rfl,hz⟩,fun hm=>f (hs hm),rfl,rfl⟩,?_⟩⟩
      simpa[d,Finset.insert_erase g] using i
lemma Ic {nu:ℕ} {zs:W α} {s:ad α} (h:j2 bop uop goal nu zs s) :
  l6 bop uop goal zs.length nu s:=by
 induction zs generalizing nu s with
 | nil=>change s={goal} at h;rw[h];exact dd goal
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,e,i,_,d,rfl⟩,g⟩ | ⟨j,⟨A,e,i,_,d,rfl⟩,g⟩⟩
  . have hb:=ih g;have f:insert z e ⊆ insert z s:=ce z (d ▸ cr);rcases i with ⟨a,b,k,rfl,hz⟩
    exact inr (inl ⟨a,d ▸ bx _ (by simp),
     b,d ▸ bx _ (by simp),k,z,hz,I9 hb f⟩)
  . have hb:=ih g;have f:insert z e ⊆ insert z s:=ce z (d ▸ cr);rcases i with ⟨a,rfl,hz⟩;exact inr (inr ⟨j,a,d ▸ bx _ (by simp),z,hz,I9 hb f⟩)
lemma p3 {nu:ℕ} {zs:W α} {s:ad α} (h:j2 bop uop goal nu zs s) :
  s.card<=zs.length+1:=by
 induction zs generalizing nu s with
 | nil=>change s={goal} at h;simp[h]
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,d,⟨a,b,_,rfl,_⟩,e,rfl,rfl⟩,g⟩ |
            ⟨_,⟨A,d,⟨a,rfl,_⟩,e,rfl,rfl⟩,g⟩⟩
  . have f:z ∉ d:=fun hm=>e (bw _ hm);have ht:=ih g;rw[bv f] at ht;have hu:=cf ({a,b}:ad α) d;have h1:=ct a {b};simp only[cd] at h1;simp only[bg];omega
  . have f:z ∉ d:=fun hm=>e (bw _ hm);have ht:=ih g;rw[bv f] at ht;have hu:=cf ({a}:ad α) d;simp only[cd,bg] at hu ⊢;omega
lemma cA (D:α->Prop) (hd:D goal)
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
lemma cB (D:α->Prop) (hd:D goal)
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
lemma Cu (D:α->Prop) (hd:D goal)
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
def O0 (isU:ac) (ls:ℕ) (s:ad ℕ) (z:ℕ) (s':ad ℕ):Prop:=∃ A d:ad ℕ,Jv bop uop isU A z/\(ls=0\/ls ∈ A\/ls < z)/\z ∉ s/\s=A ∪ d/\s'=insert z d
def n9:ℕ->ℕ->W ℕ->ad ℕ->Prop
 | _,_,[],s=>s={goal}
 | nu,ls,z::zs,s=>∃ s',
   (O0 bop uop false ls s z s'/\n9 nu z zs s') \/
   (0 < nu/\O0 bop uop true ls s z s'/\n9 (nu - 1) z zs s')
variable {bop uop goal}
lemma o6 {nu ls:ℕ} {zs:W ℕ} {s:ad ℕ} (h:n9 bop uop goal nu ls zs s) :
  j2 bop uop goal nu zs s:=by
 induction zs generalizing nu ls s with
 | nil=>exact h
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,d,f,_,hz,hs,hs'⟩,e⟩ | ⟨g,⟨A,d,f,_,hz,hs,hs'⟩,e⟩⟩
  . exact ⟨s',inl ⟨⟨A,d,f,hz,hs,hs'⟩,ih e⟩⟩
  . exact ⟨s',inr ⟨g,⟨A,d,f,hz,hs,hs'⟩,ih e⟩⟩
lemma cG {nu ls:ℕ} {zs:W ℕ} {s:ad ℕ}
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
lemma dJ {k j:ac} {s0 s1 i1:ad ℕ} {z1 z2:ℕ}
  (h1:t1 bop uop k s0 z1 s1) (h2:t1 bop uop j s1 z2 i1)
  (v:¬ O0 bop uop j z1 s1 z2 i1) :
  (∃ s' ⊆ s0,t1 bop uop k s' z1 i1) \/
  (z2 < z1/\∃ sm,t1 bop uop j s0 z2 sm/\t1 bop uop k sm z1 i1):=by
 rcases h1 with ⟨A1,r1,t,i,hs0,hs1⟩;rcases h2 with ⟨A2,r2,s,g,hs1',u⟩;have y:z1≠z2:=fun he=>g (hs1 ▸ he ▸ cg _ _)
 have o:¬ (z1=0\/z1 ∈ A2\/z1 < z2):=fun hc =>
  v ⟨A2,r2,s,hc,g,hs1',u⟩
 have f:z1 ∉ A2:=fun hm=>o (inr (inl hm))
 have z:z2 < z1:=by
  have hle:z2<=z1:=cy (fun h=>o (inr (inr h)));omega
 have q:z1 ∈ r2:=by
  have hm:z1 ∈ A2 ∪ r2:=hs1' ▸ hs1 ▸ cg _ _;exact (Finset.mem_union.mp hm).resolve_left f
 let Q:=r2.erase z1;have r:z1 ∉ Q:=Finset.notMem_erase z1 r2;have e:r2=insert z1 Q:=(Finset.insert_erase q).symm;have n:z1 ∉ r1:=fun hm=>i (hs0 ▸ bw _ hm)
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
   . rw[hs0,d];exact Finset.union_subset_union_right cr
   . intro hm;exact i (hs0 ▸ (Finset.union_subset_union_right (d ▸ cr)) hm)
   . ext x;simp only[qaq,bh];constructor
     . rintro (h | h)
       . exact inl h
       . exact inr (inr h)
     . rintro (h | rfl | h)
       . exact inl h
       . exact inl p
       . exact inr h
   . rw[u,e,Finset.insert_comm]
 . right
   refine ⟨z,insert z2 (A1 ∪ Q),
    ⟨A2,A1 ∪ Q,s,m,?_,rfl⟩,
    ⟨A1,insert z2 Q,t,?_,?_,?_⟩⟩
   . rw[hs0,d];ext x;simp only[qaq];tauto
   . intro hm;rcases bh.mp hm with he | hm'
     . exact y he
     . exact i (hs0 ▸ (Finset.union_subset_union_right (d ▸ cr)) hm')
   . rw[Finset.union_insert]
   . rw[u,e,Finset.insert_comm]
def J7:W ℕ->W ℕ->Prop
 | [],[]=>False
 | a::xs,b::ys=>a < b\/(a=b/\J7 xs ys)
 | _,_=>False
lemma cF (d:W ℕ) {xs ys:W ℕ} (h:J7 xs ys) :
  J7 (d++xs) (d++ys):=by
 induction d with
 | nil=>exact h
 | cons a d ih=>exact inr ⟨rfl,ih⟩
lemma dW:∀ (t:ℕ) (P:W ℕ->Prop),
  (∃ xs,xs.length=t/\P xs) ->
  ∃ xs,xs.length=t/\P xs/\∀ ys,ys.length=t->P ys->¬ J7 ys xs:=by
 intro t;induction t with
 | zero =>
  intro P ⟨xs,e,hP⟩;have hx:xs=[]:=qag e;subst hx;exact ⟨[],rfl,hP,fun ys h _=>by rw[qag h];exact id⟩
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
def u5 (bop:ℕ->ℕ->ad ℕ) (uop:ℕ->ad ℕ):ℕ->W ℕ->ad ℕ->ad ℕ->Prop
 | un,[],s0,s=>un=0/\s=s0
 | un,z::zs,s0,s=>∃ sm,
   (t1 bop uop false s0 z sm/\u5 bop uop un zs sm s) \/
   (0 < un/\t1 bop uop true s0 z sm/\u5 bop uop (un - 1) zs sm s)
lemma cS {u1 u2:ℕ} {p q:W ℕ} {s0 s1 i1:ad ℕ}
  (h1:u5 bop uop u1 p s0 s1) (h2:u5 bop uop u2 q s1 i1) :
  u5 bop uop (u1+u2) (p++q) s0 i1:=by
 induction p generalizing u1 s0 with
 | nil=>rcases h1 with ⟨rfl,rfl⟩;simpa using h2
 | cons z p ih =>
  rcases h1 with ⟨sm,⟨hs,d⟩ | ⟨hpos,hs,d⟩⟩
  . exact ⟨sm,inl ⟨hs,ih d⟩⟩
  . have e:(u1 - 1)+u2=(u1+u2) - 1:=by omega
    exact ⟨sm,inr ⟨by omega,hs,e ▸ ih d⟩⟩
lemma dK {un:ℕ} {isU:ac} {p:W ℕ} {s0 s1 i1:ad ℕ} {z:ℕ}
  (h1:u5 bop uop un p s0 s1) (h2:t1 bop uop isU s1 z i1) :
  u5 bop uop (un+isU.toNat) (p++[z]) s0 i1:=by
 apply cS h1
 cases isU with
 | false=>exact ⟨i1,inl ⟨h2,rfl,rfl⟩⟩
 | true=>exact ⟨i1,inr ⟨Nat.zero_lt_one,h2,rfl,rfl⟩⟩
lemma bT {u1 u2:ℕ} {p q:W ℕ} {s0 s1:ad ℕ}
  (h1:u5 bop uop u1 p s0 s1) (h2:j2 bop uop goal u2 q s1) :
  j2 bop uop goal (u1+u2) (p++q) s0:=by
 induction p generalizing u1 s0 with
 | nil=>rcases h1 with ⟨rfl,rfl⟩;simpa using h2
 | cons z p ih =>
  rcases h1 with ⟨sm,⟨hs,d⟩ | ⟨hpos,hs,d⟩⟩
  . exact ⟨sm,inl ⟨hs,ih d⟩⟩
  . have e:(u1 - 1)+u2=(u1+u2) - 1:=by omega
    exact ⟨sm,inr ⟨by omega,hs,e ▸ ih d⟩⟩
lemma cC {un:ℕ} {p:W ℕ} {e s0 s:ad ℕ}
  (j:s0 ⊆ e) (h:u5 bop uop un p s0 s) :
  n4 bop uop p.length un e s:=by
 have go:∀ (p:W ℕ) (u un0 un1:ℕ) (s1 i1:ad ℕ),
   n4 bop uop u un0 e s1->u5 bop uop un1 p s1 i1 ->
   n4 bop uop (u+p.length) (un0+un1) e i1:=by
  intro p;induction p with
  | nil =>
   intro u un0 un1 s1 i1 hr f;rcases f with ⟨rfl,rfl⟩;simpa using hr
  | cons z p ih =>
   intro u un0 un1 s1 i1 hr f;rcases f with ⟨sm,⟨i,g⟩ | ⟨hpos,i,g⟩⟩
   . have hr':=Ig hr i;have d:=ih (u+1) un0 un1 sm i1 (by simpa using hr') g;simpa[bg,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using d
   . have hr':=Ig hr i;have d:=ih (u+1) (un0+1) (un1 - 1) sm i1 (by simpa using hr') g;have k:(un0+1)+(un1 - 1)=un0+un1:=by omega
     rw[k] at d;simpa[bg,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using d
 simpa using go p 0 0 un s0 s j h
lemma bW:∀ (L:W ℕ) (un:ℕ) (z1:ℕ) (f s:ad ℕ),
  u5 bop uop un (L++[z1]) f s ->
  ∃ (g:ac) (d:ℕ) (e:ad ℕ),
   d+g.toNat=un/\u5 bop uop d L f e/\t1 bop uop g e z1 s:=by
 intro L;induction L with
 | nil =>
  intro un z1 f s hr;simp only[cq] at hr;rcases hr with ⟨sm,⟨hs1,rfl,rfl⟩ | ⟨m,hs1,h0,rfl⟩⟩
  . exact ⟨false,0,f,rfl,⟨rfl,rfl⟩,hs1⟩
  . exact ⟨true,0,f,by simp only[qaD];omega,⟨rfl,rfl⟩,hs1⟩
 | cons u us ihp =>
  intro un z1 f s hr;rcases hr with ⟨sm,⟨l,h⟩ | ⟨m,l,h⟩⟩
  . obtain ⟨g,d,e,j,i,k⟩:=ihp un z1 sm s h;exact ⟨g,d,e,j,⟨sm,inl ⟨l,i⟩⟩,k⟩
  . obtain ⟨g,d,e,j,i,k⟩:=ihp (un - 1) z1 sm s h;exact ⟨g,d+1,e,by omega,⟨sm,inr ⟨qaf _,l,by simpa using i⟩⟩,k⟩
lemma cQ {m t:ℕ} {ze s0:ad ℕ} {g:W ℕ} (hs0:s0 ⊆ ze)
  (z0:∀ zs,zs.length < t->∀ s ⊆ ze,¬ j2 bop uop goal m zs s)
  (z:∀ ys,ys.length=t->(∃ s' ⊆ ze,j2 bop uop goal m ys s')->¬ J7 ys g) :
  ∀ (k:W ℕ) (l:W ℕ) (h f:ℕ) (s:ad ℕ),
   h+f<=m ->
   l++k=g ->
   g.length=t ->
   u5 bop uop h l s0 s ->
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
    O0 bop uop n (l.getLastD 0) s z2 d /\
    n9 bop uop goal i z2 k d:=by
   intro n i d hnu2 p e
   have zn:O0 bop uop n (l.getLastD 0) s z2 d:=by
    cases zj:l.reverse with
    | nil =>
     have hp:l=[]:=List.reverse_eq_nil_iff.mp zj;subst hp;rcases p with ⟨A,zt,zz,hz,hs,hs'⟩;exact ⟨A,zt,zz,inl rfl,hz,hs,hs'⟩
    | cons z1 prev_rev =>
     have hp:l=prev_rev.reverse++[z1]:=by
      have:=congrArg List.reverse zj;simpa using this
     have zq:l.getLastD 0=z1:=by rw[hp];simp
     rw[zq];by_contra zx
     obtain ⟨q,zf,zg,hu_eq,u,zu⟩ :=
      bW prev_rev.reverse h z1 s0 s (hp ▸ x)
     rcases dJ zu p zx with ⟨s',hs'sub,o⟩ | ⟨x1,sm,zc,zb⟩
     . have zm:n4 bop uop prev_rev.reverse.length zf ze s' :=
        Co (cC hs0 u) hs'sub
       have w:j2 bop uop goal (q.toNat+i) (z1::k) s':=by
        cases q with
        | false=>exact ⟨d,inl ⟨o,by simpa using e⟩⟩
        | true=>exact ⟨d,inr ⟨by simp only[qaD];omega,o,by simpa using e⟩⟩
       have zr:l6 bop uop goal (1+k.length) (q.toNat+i) s':=by
        simpa[Nat.add_comm] using Ic w
       have zi:l6 bop uop goal (prev_rev.reverse.length+(1+k.length)) m ze :=
        G5 (Iw zm zr) (by omega)
       obtain ⟨zs',hzs'_le,s_w,zv,zk⟩:=Iu zi
       have zp:zs'.length < t:=by
        rw[<- j,hp] at v;simp only[length_append,bg,length_nil] at v;omega
       exact z0 zs' zp s_w zv zk
     . let ys:=prev_rev.reverse++(z2::z1::k)
       have y:j2 bop uop goal (n.toNat+(q.toNat+i)) (z2::z1::k) zg:=by
        have h1:j2 bop uop goal (q.toNat+i) (z1::k) sm:=by
         cases q with
         | false=>exact ⟨d,inl ⟨zb,by simpa using e⟩⟩
         | true=>exact ⟨d,inr ⟨by simp only[qaD];omega,zb,by simpa using e⟩⟩
        cases n with
        | false=>exact ⟨sm,inl ⟨zc,by simpa using h1⟩⟩
        | true=>exact ⟨sm,inr ⟨by simp only[qaD];omega,zc,by simpa using h1⟩⟩
       have zh:j2 bop uop goal m ys s0 :=
        Ih (bT u y) (by omega)
       have zd:ys.length=t:=by
        rw[<- j,hp] at v;simp only[ys,length_append,bg,length_nil] at v ⊢;omega
       have zy:J7 ys g:=by
        have x2:g=prev_rev.reverse++(z1::z2::k):=by rw[<- j,hp];simp
        rw[x2];exact cF prev_rev.reverse (inl x1)
       exact z ys zd ⟨s0,hs0,zh⟩ zy
   have hreach':u5 bop uop (h+n.toNat) (l++[z2]) s0 d:=dK x p;have heq':(l++[z2])++k=g:=by simpa[bd] using j
   have hlast':(l++[z2]).getLastD 0=z2:=by simp
   have r:=ih (l++[z2]) (h+n.toNat) i d (by omega) heq' v hreach' e;rw[hlast'] at r;exact ⟨zn,r⟩
  rcases zl with ⟨d,⟨p,e⟩ | ⟨zw,p,e⟩⟩
  . obtain ⟨zo,za⟩:=mk_step false f d (by simp) p e;exact ⟨d,inl ⟨zo,za⟩⟩
  . obtain ⟨zo,za⟩:=mk_step true (f - 1) d (by simp;omega) p e;exact ⟨d,inr ⟨zw,zo,za⟩⟩
lemma dN {k nu:ℕ} {g:ad ℕ} (h:l6 bop uop goal k nu g) :
  ∃ zs:W ℕ,zs.length<=k/\∃ s ⊆ g,n9 bop uop goal nu 0 zs s:=by
 classical
 obtain ⟨m,q,s0,hs0,l⟩:=Iu h
 have j:∃ t:ℕ,∃ zs:W ℕ,zs.length=t/\∃ s ⊆ g,j2 bop uop goal nu zs s :=
  ⟨m.length,m,rfl,s0,hs0,l⟩
 let t:=Nat.find j;have o:t<=k:=le_trans (Nat.find_min' j ⟨m,rfl,s0,hs0,l⟩) q;have i:∃ zs:W ℕ,zs.length=t/\∃ s ⊆ g,j2 bop uop goal nu zs s:=Nat.find_spec j
 have e:∀ zs,zs.length < t->∀ s ⊆ g,¬ j2 bop uop goal nu zs s:=by
  intro zs r s hs n;exact Nat.find_min j r ⟨zs,rfl,s,hs,n⟩
 obtain ⟨zs,d,⟨s,hs,n⟩,f⟩ :=
  dW t (fun xs=>∃ s ⊆ g,j2 bop uop goal nu xs s) i
 refine ⟨zs,d ▸ o,s,hs,?_⟩;have p:=cQ hs e f zs [] 0 nu s (by omega) rfl d ⟨rfl,rfl⟩ n;simpa using p
end Por
section Lists
lemma fG {β:Type} (L:W β) (f:β->ac) (c:ℕ)
  (h1:(L.take c).all f=true) (h2:(L.drop c).all f=true):L.all f=true:=by
 rw[<- List.take_append_drop c L,all_append,h1,h2];rfl
lemma fR {β:Type} (L:W β) (f:β->ac) (s c:ℕ)
  (h1:((L.drop s).take c).all f=true) (h2:(L.drop (s+c)).all f=true) :
  (L.drop s).all f=true:=by
 have h2':((L.drop s).drop c).all f=true:=by rwa [List.drop_drop]
 rw[<- List.take_append_drop c (L.drop s),all_append,h1,h2'];rfl
lemma Ck {β:Type} {L:W β} {f:β->ac} {c:ℕ}
  (h1:(L.take c).all f=true) (h2:(L.drop c).all f=true):L.all f=true :=
 fG L f c h1 h2
lemma G1 {β:Type} {L:W β} {f:β->ac} {s c:ℕ}
  (h1:((L.drop s).take c).all f=true) (h2:(L.drop (s+c)).all f=true) :
  (L.drop s).all f=true :=
 fR L f s c h1 h2
lemma Z {α:Type} {P:α->Prop}:∀ x ∈ ([]:W α),P x:=fun _ h=>nomatch h
lemma fI {α:Type} {P:α->Prop} {a:α} {l:W α} (ha:P a) (hl:∀ x ∈ l,P x) :
 ∀ x ∈ a::l,P x:=fun _ h=>(aN.mp h).elim (fun e=>e ▸ ha) (hl _)
lemma V5 {α:Type} {f:α->ℕ} {goal:ℕ} {ws:W α}
  (hn:(ws.map f).Nodup) (hs:(ws.map f).toFinset={goal}) :
  ∃ a,ws=[a]/\f a=goal:=by
 have hc:=bR hn;rw[hs] at hc
 cases ws with
 | nil=>simp at hc
 | cons w ws =>
  cases ws with
  | nil=>exact ⟨w,rfl,by simpa using hs⟩
  | cons=>simp at hc
lemma Jq {α:Type} {a b:α} {ws:W α} (ha:a ∈ ws) (hb:b ∈ ws) (e:a≠b) :
  ∃ l0 l1 d,ws=l0++(a::(l1++(b::d)))\/ws=l0++(b::(l1++(a::d))):=by
 induction ws with
 | nil=>simp at ha
 | cons x xs ih =>
  simp only[aN] at ha hb;rcases ha with rfl | ha'
  . rcases hb with rfl | hb'
    . exact absurd rfl e
    . obtain ⟨l1,d,rfl⟩:=qav hb';exact ⟨[],l1,d,inl rfl⟩
  . rcases hb with rfl | hb'
    . obtain ⟨l1,d,rfl⟩:=qav ha';exact ⟨[],l1,d,inr rfl⟩
    . obtain ⟨l0,l1,d,h | h⟩:=ih ha' hb'
      . exact ⟨x::l0,l1,d,inl (by simp[h])⟩
      . exact ⟨x::l0,l1,d,inr (by simp[h])⟩
end Lists
section BitPacked
lemma i0 (a b:ℕ):land a b=a&&&b:=rfl
lemma i7 (a b:ℕ):lor a b=a|||b:=rfl
lemma u8 (a b:ℕ):xor a b=a^^^b:=rfl
lemma g6 {α:Type} (f t:α) (c:ac) :
  (qaa (motive:=fun _=>α) f t c)=if c=true then t else f:=by
 cases c<;>rfl
def c5 (x l:ℕ):ℕ:=(x>>>(6*l))&&&63
lemma X5 (x l:ℕ):c5 x l=(x/64^l) % 64:=by
 unfold c5;have e:(63:ℕ)=2^6 - 1:=by decide
 have d:(64:ℕ)^l=2^(6*l):=by
  have:(64:ℕ)=2^6:=by decide
  rw[this,<- qaF]
 rw[Nat.shiftRight_eq_div_pow,e,Nat.and_two_pow_sub_one_eq_mod,d]
lemma p9 (x:ℕ):c5 x 0=x % 64:=by rw[X5];simp
lemma p8 (x l:ℕ):c5 x (l+1)=c5 (x/64) l:=by
 rw[X5,X5,Nat.div_div_eq_div_mul,cn,co]
lemma w9 (x y l:ℕ):c5 (x&&&y) l=c5 x l&&&c5 y l:=by
 unfold c5;apply aw;intro r;simp only[ar,Nat.testBit_shiftRight]
 cases x.testBit (6*l+r)<;>cases y.testBit (6*l+r)<;>cases (63:ℕ).testBit r<;>rfl
lemma q0 (x y l:ℕ):c5 (x|||y) l=c5 x l|||c5 y l:=by
 unfold c5;apply aw;intro r;simp only[ar,au,Nat.testBit_shiftRight]
 cases x.testBit (6*l+r)<;>cases y.testBit (6*l+r)<;>cases (63:ℕ).testBit r<;>rfl
lemma Cr:∀ (L x y:ℕ),x < 64^L->y < 64^L ->
  (∀ l < L,c5 x l+c5 y l < 64) ->
  x+y < 64^L/\∀ l < L,c5 (x+y) l=c5 x l+c5 y l:=by
 intro L;induction L with
 | zero =>
  intro x y hx hy _;have j:x=0:=by simp at hx;omega
  have i:y=0:=by simp at hy;omega
  subst j i;exact ⟨by decide,fun l hl=>by omega⟩
 | succ L ih =>
  intro x y hx hy d;have hx':x/64 < 64^L:=cl (by simpa[cn,co] using hx);have hy':y/64 < 64^L:=cl (by simpa[cn,co] using hy);have h0:x % 64+y % 64 < 64:=by simpa[p9] using d 0 (qaf L)
  have e:∀ l < L,c5 (x/64) l+c5 (y/64) l < 64:=fun l hl=>by
   simpa[p8] using d (l+1) (qar hl)
  obtain ⟨hlt',f⟩:=ih (x/64) (y/64) hx' hy' e;have h:(x+y)/64=x/64+y/64:=by omega
  have g:(x+y) % 64=x % 64+y % 64:=by omega
  refine ⟨?_,fun l hl=>?_⟩
  . have:64^(L+1)=64*64^L:=by rw[cn,co]
    omega
  . cases l with
    | zero=>rw[p9,p9,p9,g]
    | succ l=>rw[p8,p8,p8,h];exact f l (dc hl)
lemma m4:∀ (L x y:ℕ),x < 64^L->y < 64^L ->
  (∀ l < L,c5 y l<=c5 x l) ->
  x - y < 64^L/\∀ l < L,c5 (x - y) l=c5 x l - c5 y l:=by
 intro L;induction L with
 | zero =>
  intro x y hx hy _;have m:x=0:=by simp at hx;omega
  have j:y=0:=by simp at hy;omega
  subst m j;exact ⟨by decide,fun l hl=>by omega⟩
 | succ L ih =>
  intro x y hx hy g;have hx':x/64 < 64^L:=cl (by simpa[cn,co] using hx);have hy':y/64 < 64^L:=cl (by simpa[cn,co] using hy);have h0:y % 64<=x % 64:=by simpa[p9] using g 0 (qaf L)
  have d:∀ l < L,c5 (y/64) l<=c5 (x/64) l:=fun l hl=>by
   simpa[p8] using g (l+1) (qar hl)
  obtain ⟨hlt',e⟩:=ih (x/64) (y/64) hx' hy' d
  have hge_div:y/64<=x/64:=by
   by_contra n;have o:x/64 < y/64:=Nat.lt_of_not_le n
   have:∀ (k a b:ℕ),a < 64^k->b < 64^k->(∀ l < k,c5 b l<=c5 a l)->b<=a:=by
    intro k;induction k with
    | zero=>intro a b ha hb _;simp at ha hb;omega
    | succ k ihk =>
     intro a b ha hb h;have ha':a/64 < 64^k:=cl (by simpa[cn,co] using ha);have hb':b/64 < 64^k:=cl (by simpa[cn,co] using hb);have hhd:b % 64<=a % 64:=by simpa[p9] using h 0 (qaf k)
     have htl:=ihk (a/64) (b/64) ha' hb' (fun l hl=>by simpa[p8] using h (l+1) (qar hl))
     omega
   exact absurd (this L (x/64) (y/64) hx' hy' d) (Nat.not_le_of_gt o)
  have i:(x - y)/64=x/64 - y/64:=by omega
  have f:(x - y) % 64=x % 64 - y % 64:=by omega
  refine ⟨lt_of_le_of_lt (Nat.sub_le x y) hx,fun l hl=>?_⟩
  cases l with
  | zero=>rw[p9,p9,p9,f]
  | succ l=>rw[p8,p8,p8,i];exact e l (dc hl)
def g0:ℕ->ℕ
 | 0=>0
 | L+1=>32+64*g0 L
def m0 (K:ℕ):W (ℕ×ℕ)->ℕ
 | []=>0
 | (_,lb)::rest=>(32+K - lb)+64*m0 K rest
lemma w7:∀ (L x:ℕ),x < 64^L ->
  (x&&&g0 L=g0 L<->∀ l < L,32<=c5 x l):=by
 intro L;induction L with
 | zero =>
  intro x hx;have g:x=0:=by simp at hx;omega
  subst g;simp[g0]
 | succ L ih =>
  intro x hx;have hx':x/64 < 64^L:=cl (by simpa[cn,co] using hx)
  have e:∀ a b:ℕ,(a&&&b=b)<->(a % 64&&&b % 64=b % 64/\(a/64)&&&(b/64)=b/64):=by
   intro a b;constructor
   . intro h;constructor
     . apply aw;intro r;have d:(64:ℕ)=2^6:=by decide
       rw[ar,d,qak,qak]
       by_cases hr:r < 6
       . simp only[hr,decide_true,ak];rw[<- ar,h]
       . simp[hr]
     . apply aw;intro r;have d:(64:ℕ)=2^6:=by decide
       rw[ar,d,qal,qal,<- ar,h]
   . rintro ⟨hlo,hhi⟩;apply aw;intro r
     by_cases hr:r < 6
     . have d:(64:ℕ)=2^6:=by decide
       have h1:=congrArg (fun n=>n.testBit r) hlo;rw[ar,d,qak,qak] at h1;simp only[hr,decide_true,ak] at h1;rw[ar];exact h1
     . have d:(64:ℕ)=2^6:=by decide
       have hr':r=(r - 6)+6:=by omega
       have h1:=congrArg (fun n=>n.testBit (r - 6)) hhi;rw[ar,d,qal,qal] at h1;rw[hr',ar];exact h1
  rw[e];unfold g0;have hm:(32+64*g0 L) % 64=32:=by omega
  have hd:(32+64*g0 L)/64=g0 L:=by omega
  rw[hm,hd,ih (x/64) hx'];have f:∀ v < 64,(v&&&32=32<->32<=v):=by decide
  rw[f (x % 64) (Nat.mod_lt x (by decide))];constructor
  . rintro ⟨h0,i⟩ l hl
    cases l with
    | zero=>rw[p9];exact h0
    | succ l=>rw[p8];exact i l (dc hl)
  . intro h;exact ⟨by simpa[p9] using h 0 (qaf L),
     fun l hl=>by simpa[p8] using h (l+1) (qar hl)⟩
lemma V7 (K:ℕ) (d:W (ℕ×ℕ))
  (hK:K<=30) (h:∀ p ∈ d,1<=p.2/\p.2<=19+K) :
  m0 K d < 64^d.length /\
  ∀ l < d.length,c5 (m0 K d) l=32+K - (d.getD l (0,0)).2:=by
 induction d with
 | nil=>exact ⟨by simp[m0],fun l hl=>by simp at hl⟩
 | cons p e ih =>
  have hp:=h p (by simp);obtain ⟨hlt,f⟩:=ih (fun q hq=>h q (ch _ hq));have hval:32+K - p.2 < 64:=by omega
  unfold m0;refine ⟨?_,fun l hl=>?_⟩
  . simp only[bg,cn,co];omega
  . cases l with
    | zero=>rw[p9];simp only[qas];omega
    | succ l =>
     rw[p8];have g:((32+K - p.2)+64*m0 K e)/64=m0 K e:=by omega
     rw[g];simpa[qat] using f l (dc hl)
lemma w6 {x y L:ℕ} (hx:x < 64^L):x&&&y < 64^L :=
 lt_of_le_of_lt Nat.and_le_left hx
lemma Dx {u v:ℕ} (hu:u<=1) (hv:v<=1):(u|||v)<=1/\((u|||v)=1->u=1\/v=1):=by
 rcases (by omega:u=0\/u=1) with rfl | rfl<;>rcases (by omega:v=0\/v=1) with rfl | rfl<;>decide
lemma X9 {u v:ℕ} (hu:u<=1) (hv:v<=1):(u&&&v)<=1/\((u&&&v)=1->u=1/\v=1):=by
 rcases (by omega:u=0\/u=1) with rfl | rfl<;>rcases (by omega:v=0\/v=1) with rfl | rfl<;>decide
lemma eC {x y:ℕ} (hx:x<=1) (hy:y<=1) :
  (x=0/\y=0->(x&&&y)=0/\x+y=0) /\
  (x=1\/y=1->x+y=(x&&&y)+1):=by
 rcases (by omega:x=0\/x=1) with rfl | rfl<;>rcases (by omega:y=0\/y=1) with rfl | rfl<;>decide
lemma cZ {aa ab ba bb:ℕ} (h1:aa<=1) (h2:ab<=1) (h3:ba<=1) (h4:bb<=1) :
  ((aa|||ab)&&&(ba|||bb))<=((aa|||ba)|||(ab&&&bb)):=by
 rcases (by omega:aa=0\/aa=1) with rfl | rfl<;>rcases (by omega:ab=0\/ab=1) with rfl | rfl <;>
 rcases (by omega:ba=0\/ba=1) with rfl | rfl<;>rcases (by omega:bb=0\/bb=1) with rfl | rfl<;>decide
lemma dM {aa ab ba bb:ℕ} (h1:aa<=1) (h2:ab<=1) (h3:ba<=1) (h4:bb<=1) :
  ((aa|||ab)&&&(ba|||bb))<=((aa&&&ba)|||(ab|||bb)):=by
 rcases (by omega:aa=0\/aa=1) with rfl | rfl<;>rcases (by omega:ab=0\/ab=1) with rfl | rfl <;>
 rcases (by omega:ba=0\/ba=1) with rfl | rfl<;>rcases (by omega:bb=0\/bb=1) with rfl | rfl<;>decide
lemma eD {u v x y:ℕ} (h1:u<=1) (h2:v<=1) (h3:x<=1) (h4:y<=1) :
  ((u|||x)|||(v&&&y))<=1:=by
 rcases (by omega:u=0\/u=1) with rfl | rfl<;>rcases (by omega:v=0\/v=1) with rfl | rfl <;>
 rcases (by omega:x=0\/x=1) with rfl | rfl<;>rcases (by omega:y=0\/y=1) with rfl | rfl<;>decide
lemma eI {u v x y:ℕ} (h1:u<=1) (h2:v<=1) (h3:x<=1) (h4:y<=1) :
  ((u&&&x)|||(v|||y))<=1:=by
 rcases (by omega:u=0\/u=1) with rfl | rfl<;>rcases (by omega:v=0\/v=1) with rfl | rfl <;>
 rcases (by omega:x=0\/x=1) with rfl | rfl<;>rcases (by omega:y=0\/y=1) with rfl | rfl<;>decide
lemma v4 {x y L:ℕ} (hx:x < 64^L) (hy:y < 64^L):x|||y < 64^L:=by
 have d:(64:ℕ)^L=2^(6*L):=by
  have:(64:ℕ)=2^6:=by decide
  rw[this,<- qaF]
 rw[d] at hx hy ⊢;exact Nat.or_lt_two_pow hx hy
def o3:ℕ->ℕ
 | 0=>0
 | n+1=>1+64*o3 n
lemma Dc (L:ℕ):o3 L < 64^L:=by
 induction L with
 | zero=>decide
 | succ L ih =>
  unfold o3;rw[cn,co];omega
lemma N3 (L l:ℕ) (hl:l < L):c5 (o3 L) l=1:=by
 induction L generalizing l with
 | zero=>omega
 | succ L ih =>
  unfold o3
  cases l with
  | zero=>rw[p9];omega
  | succ l =>
   rw[p8];have d:(1+64*o3 L)/64=o3 L:=by omega
   rw[d];exact ih l (dc hl)
lemma bV (L:ℕ):g0 L=32*o3 L:=by
 induction L with
 | zero=>rfl
 | succ L ih =>
  unfold g0 o3;rw[ih];omega
lemma dE (L:ℕ):qab (g0 L) 5=o3 L:=by
 change (g0 L)>>>5=o3 L;rw[Nat.shiftRight_eq_div_pow,bV];have d:(2:ℕ)^5=32:=by decide
 rw[d,Nat.mul_div_cancel_left _ (by decide)]
lemma O6 (x y l:ℕ):c5 (x^^^y) l=c5 x l^^^c5 y l:=by
 unfold c5;apply aw;intro r;simp only[ar,ay,Nat.testBit_shiftRight]
 cases x.testBit (6*l+r)<;>cases y.testBit (6*l+r)<;>cases (63:ℕ).testBit r<;>rfl
lemma Jd {x y L:ℕ} (hx:x < 64^L) (hy:y < 64^L):x^^^y < 64^L:=by
 have d:64^L=2^(6*L):=by
  have:(64:ℕ)=2^6:=by decide
  rw[this,<- qaF]
 rw[d] at hx hy ⊢;exact Nat.xor_lt_two_pow hx hy
lemma Iq:∀ (L x y:ℕ),x < 64^L->y < 64^L ->
  (∀ l < L,c5 x l=c5 y l)->x=y:=by
 intro L;induction L with
 | zero =>
  intro x y hx hy _;simp at hx hy;omega
 | succ L ih =>
  intro x y hx hy d;have hx':x/64 < 64^L:=cl (by simpa[cn,co] using hx);have hy':y/64 < 64^L:=cl (by simpa[cn,co] using hy);have h0:x % 64=y % 64:=by simpa[p9] using d 0 (qaf L)
  have hdiv:x/64=y/64:=ih (x/64) (y/64) hx' hy' (fun l hl=>by
   simpa[p8] using d (l+1) (qar hl))
  omega
lemma eJ {aa ab ba bb:ℕ} (h1:aa<=1) (h2:ab<=1) (h3:ba<=1) (h4:bb<=1)
  (ha:¬(aa=1/\ab=1)) (hb:¬(ba=1/\bb=1)) :
  let d:=(aa&&&(1^^^(ba|||bb)))|||(ba&&&(1^^^(aa|||ab)))
  d<=1/\d+((aa|||ab)&&&(ba|||bb))=(aa|||ba)|||(ab&&&bb):=by
 rcases db.mp h1 with rfl | rfl <;>
 rcases db.mp h2 with rfl | rfl <;>
 rcases db.mp h3 with rfl | rfl <;>
 rcases db.mp h4 with rfl | rfl <;>
 first | exact False.elim (ha ⟨rfl,rfl⟩) | exact False.elim (hb ⟨rfl,rfl⟩) | decide
lemma eQ {aa ab ba bb:ℕ} (h1:aa<=1) (h2:ab<=1) (h3:ba<=1) (h4:bb<=1)
  (ha:¬(aa=1/\ab=1)) (hb:¬(ba=1/\bb=1)) :
  let d:=(ab&&&(1^^^(ba|||bb)))|||(bb&&&(1^^^(aa|||ab)))
  d<=1/\d+((aa|||ab)&&&(ba|||bb))=(aa&&&ba)|||(ab|||bb):=by
 rcases db.mp h1 with rfl | rfl <;>
 rcases db.mp h2 with rfl | rfl <;>
 rcases db.mp h3 with rfl | rfl <;>
 rcases db.mp h4 with rfl | rfl <;>
 first | exact False.elim (ha ⟨rfl,rfl⟩) | exact False.elim (hb ⟨rfl,rfl⟩) | decide
lemma Df (a b:ℕ):a<=a|||b:=by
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
lemma Db (a b:ℕ):a&&&b<=a:=by
 have h:a=(a&&&b)|||a:=by
  apply aw;intro r;simp only[au,ar]
  cases a.testBit r<;>cases b.testBit r<;>rfl
 conv_rhs=>rw[h]
 exact Df (a&&&b) a
lemma Ir (a b:ℕ):a&&&b<=b:=by
 rw[bo];exact Db b a
end BitPacked
section MaskOps
def e8 (M a b:ℕ):ad ℕ:=({a&&&b,a|||b}:ad ℕ).filter (fun z=>z≠0/\z≠M)
def g5 (M a:ℕ):ad ℕ:=({M^^^a}:ad ℕ).filter (fun z=>z≠0/\z≠M)
def k7 (M:ℕ) (av:ad ℕ) (x:ℕ):Prop:=x=0\/x=M\/x ∈ av
lemma Jn (M a b:ℕ):e8 M a b=e8 M b a:=by
 simp[e8,bo,bl,Finset.pair_comm]
lemma u4 (M a b:ℕ):(a&&&b)&&&M=(a&&&M)&&&(b&&&M):=by
 apply aw;intro r;simp only[ar]
 cases a.testBit r<;>cases b.testBit r<;>cases M.testBit r<;>rfl
lemma v7 (M a b:ℕ):(a|||b)&&&M=(a&&&M)|||(b&&&M):=by
 apply aw;intro r;simp only[ar,au]
 cases a.testBit r<;>cases b.testBit r<;>cases M.testBit r<;>rfl
lemma O1 {M M':ℕ} (d:M'&&&M=M') (a:ℕ):(M^^^a)&&&M'=M'^^^(a&&&M'):=by
 apply aw;intro r;have hm:=congrArg (fun n=>n.testBit r) d;simp only[ar,ay] at hm ⊢;revert hm;cases M'.testBit r<;>cases M.testBit r<;>cases a.testBit r<;>simp
lemma D0 {M x:ℕ} (h:x&&&M=x):x|||M=M:=by
 apply aw;intro r;have hm:=congrArg (fun n=>n.testBit r) h;simp only[ar,au] at hm ⊢;revert hm;cases x.testBit r<;>cases M.testBit r<;>simp
lemma Im {M M':ℕ} (av:ad ℕ) {a b z:ℕ}
  (ha:k7 M' av (a&&&M')) (hb:k7 M' av (b&&&M'))
  (hz:z ∈ e8 M a b) :
  k7 M' av (z&&&M') \/
  (∃ a' ∈ av,∃ b' ∈ av,a'≠b'/\(z&&&M') ∈ e8 M' a' b'):=by
 simp only[e8,bi,bh,bj] at hz
 by_cases h0:z&&&M'=0
 . exact inl (inl h0)
 . by_cases h1:z&&&M'=M'
   . exact inl (inr (inl h1))
   . rcases hz.1 with rfl | rfl
     . rw[u4] at h0 h1 ⊢;rcases ha with ha0 | ha1 | e
       . simp[ha0] at h0
       . left;rw[ha1,bo,u4];simpa[cm] using hb
       . rcases hb with hb0 | hb1 | d
         . simp[hb0] at h0
         . left;rw[hb1,bn,cm];exact inr (inr e)
         . by_cases he:a&&&M'=b&&&M'
           . left;rw[he,cm];exact inr (inr d)
           . exact inr ⟨a&&&M',e,b&&&M',d,he,
              bi.mpr ⟨by simp,h0,h1⟩⟩
     . rw[v7] at h0 h1 ⊢;rcases ha with ha0 | ha1 | e
       . left;rw[ha0,qaG];exact hb
       . rw[ha1,bl,D0 (by rw[bn,cm])] at h1;exact absurd rfl h1
       . rcases hb with hb0 | hb1 | d
         . left;rw[hb0,cs];exact inr (inr e)
         . rw[hb1,D0 (by rw[bn,cm])] at h1;exact absurd rfl h1
         . by_cases he:a&&&M'=b&&&M'
           . left;rw[he,Nat.or_self];exact inr (inr d)
           . exact inr ⟨a&&&M',e,b&&&M',d,he,
              bi.mpr ⟨by simp,h0,h1⟩⟩
lemma In {M M':ℕ} (d:M'&&&M=M') (av:ad ℕ) {a z:ℕ}
  (ha:k7 M' av (a&&&M')) (hz:z ∈ g5 M a) :
  k7 M' av (z&&&M')\/(∃ a' ∈ av,(z&&&M') ∈ g5 M' a'):=by
 simp only[g5,bi,bj] at hz;rcases hz with ⟨rfl,_⟩;rw[O1 d];rcases ha with ha0 | ha1 | e
 . left;right;left;simp[ha0]
 . left;left;simp[ha1]
 . by_cases h0:M'^^^(a&&&M')=0
   . exact inl (inl h0)
   . by_cases h1:M'^^^(a&&&M')=M'
     . exact inl (inr (inl h1))
     . exact inr ⟨a&&&M',e,bi.mpr ⟨dd _,h0,h1⟩⟩
def g4 (M' w:ℕ):ac:=decide (w&&&M'=0\/w&&&M'=M')
lemma w8 (M' w:ℕ):g4 M' w=true<->(w&&&M'=0\/w&&&M'=M'):=by
 unfold g4;simp
lemma Ia {M M' f:ℕ} (z2:M'&&&M=M')
  (zd:f&&&M'≠0) (zc:f&&&M'≠M') :
  ∀ (zs:W ℕ) (nu:ℕ) (s:ad ℕ) (av:ad ℕ),
   j2 (e8 M) (g5 M) f nu zs s ->
   (∀ w ∈ s,k7 M' av (w&&&M')) ->
   ∃ m,m+(s.filter (fun w=>g4 M' w=true)).card<=zs.length /\
    l6 (e8 M') (g5 M') (f&&&M') m nu av:=by
 intro zs;induction zs with
 | nil =>
  intro nu s av z0 n;change s={f} at z0;subst z0
  have zf:g4 M' f=false:=by
   cases h:g4 M' f
   . rfl
   . rcases (w8 M' f).mp h with h0 | h1
     . exact absurd h0 zd
     . exact absurd h1 zc
  have zg:({f}:ad ℕ).filter (fun w=>g4 M' w=true)=∅:=by
   ext x;simp only[bi,bj,Finset.notMem_empty,iff_false,not_and];rintro rfl;simp[zf]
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
    have g:(s.filter (fun w=>g4 M' w=true)).card <=
      (d.filter (fun w=>g4 M' w=true)).card +
      (if g4 M' a=true then 1 else 0)+(if g4 M' b=true then 1 else 0):=by
     rw[hs,Finset.filter_union]
     have hu:=cf (({a,b}:ad ℕ).filter (fun w=>g4 M' w=true))
      (d.filter (fun w=>g4 M' w=true))
     have hpair:(({a,b}:ad ℕ).filter (fun w=>g4 M' w=true)).card <=
       (if g4 M' a=true then 1 else 0)+(if g4 M' b=true then 1 else 0):=by
      rw[qap,Finset.filter_singleton];split_ifs
      . exact le_trans (ct _ _) (by simp)
      . simp
      . simp
      . simp
     omega
    have hcard_s':((insert z d).filter (fun w=>g4 M' w=true)).card =
      (d.filter (fun w=>g4 M' w=true)).card+(if g4 M' z=true then 1 else 0):=by
     rw[qap];split_ifs with hf
     . rw[bv (fun hm=>za (bi.mp hm).1)]
     . simp
    have r:g4 M' a=true->g4 M' b=true->g4 M' z=true:=by
     intro j l;rw[w8] at j l ⊢;simp only[e8,bi,bh,bj] at hz;rcases hz.1 with rfl | rfl
     . rw[u4];rcases j with h1 | h1<;>rcases l with h2 | h2<;>simp[h1,h2]
     . rw[v7];rcases j with h1 | h1<;>rcases l with h2 | h2<;>simp[h1,h2]
    by_cases t:g4 M' a=true\/g4 M' b=true\/g4 M' z=true
    . have i:k7 M' av (z&&&M'):=by
       rcases t with j | l | y
       . rcases (w8 M' a).mp j with h0 | h1
         . simp only[e8,bi,bh,bj] at hz;rcases hz.1 with rfl | rfl
           . rw[u4,h0];left;simp
           . rw[v7,h0,qaG];exact p
         . simp only[e8,bi,bh,bj] at hz;rcases hz.1 with rfl | rfl
           . rw[u4,h1,bo,bn,cm];exact p
           . rw[v7,h1,bl,D0 (by rw[bn,cm])];right;left;rfl
       . rcases (w8 M' b).mp l with h0 | h1
         . simp only[e8,bi,bh,bj] at hz;rcases hz.1 with rfl | rfl
           . rw[u4,h0];left;simp
           . rw[v7,h0,cs];exact k
         . simp only[e8,bi,bh,bj] at hz;rcases hz.1 with rfl | rfl
           . rw[u4,h1,bn,cm];exact k
           . rw[v7,h1,D0 (by rw[bn,cm])];right;left;rfl
       . rcases (w8 M' z).mp y with h0 | h1
         . exact inl h0
         . exact inr (inl h1)
      have hinv':∀ w ∈ insert z d,k7 M' av (w&&&M'):=fun w hw =>
       (bh.mp hw).elim (fun he=>he ▸ i) (e w)
      obtain ⟨m',hm',hb'⟩:=ih nu (insert z d) av u hinv';refine ⟨m',?_,hb'⟩;simp only[bg]
      cases j:g4 M' a<;>cases l:g4 M' b
      . simp only[j,l,ae,↓reduceIte] at g hcard_s';omega
      . simp only[j,l,ae,↓reduceIte] at g hcard_s';omega
      . simp only[j,l,ae,↓reduceIte] at g hcard_s';omega
      . have y:=r j l;simp only[j,l,y,↓reduceIte] at g hcard_s';omega
    . push Not at t
      obtain ⟨j,l,y⟩:=t;have hfa':g4 M' a=false:=df.mpr j;have hfb':g4 M' b=false:=df.mpr l;have hfz':g4 M' z=false:=df.mpr y;simp only[hfa',hfb',hfz',ae,↓reduceIte,Nat.add_zero] at g hcard_s';rcases Im av k p hz with i | ⟨a',ha',b',hb',hab',hz'⟩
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
    have o:g4 M' z=g4 M' a:=by
     rw[zb,Bool.eq_iff_iff,w8,w8,O1 z2];constructor
     . rintro (h0 | h1)
       . right;have:=congrArg (M'^^^·) h0;simpa[<- qaH] using this
       . left;have:=congrArg (M'^^^·) h1;simpa[<- qaH] using this
     . rintro (h0 | h1)
       . right;simp[h0]
       . left;simp[h1]
    have g:(s.filter (fun w=>g4 M' w=true)).card <=
      (d.filter (fun w=>g4 M' w=true)).card+(if g4 M' a=true then 1 else 0):=by
     rw[hs,Finset.filter_union,Finset.filter_singleton]
     have hu:=cf (if g4 M' a=true then {a} else ∅)
      (d.filter (fun w=>g4 M' w=true))
     split_ifs at hu ⊢<;>simp only[cd,Finset.card_empty] at hu<;>omega
    have hcard_s':((insert z d).filter (fun w=>g4 M' w=true)).card =
      (d.filter (fun w=>g4 M' w=true)).card+(if g4 M' a=true then 1 else 0):=by
     rw[qap,o];split_ifs with hf
     . rw[bv (fun hm=>za (bi.mp hm).1)]
     . simp
    by_cases j:g4 M' a=true
    . have i:k7 M' av (z&&&M'):=by
       rcases (w8 M' z).mp (o ▸ j) with h0 | h1
       . exact inl h0
       . exact inr (inl h1)
      have hinv':∀ w ∈ insert z d,k7 M' av (w&&&M'):=fun w hw =>
       (bh.mp hw).elim (fun he=>he ▸ i) (e w)
      obtain ⟨m',hm',hb'⟩:=ih (nu - 1) (insert z d) av u hinv';exact ⟨m',by simp only[bg];omega,G5 hb' (by omega)⟩
    . rcases In z2 av k hz with i | ⟨a',ha',hz'⟩
      . have hinv':∀ w ∈ insert z d,k7 M' av (w&&&M'):=fun w hw =>
         (bh.mp hw).elim (fun he=>he ▸ i) (e w)
        obtain ⟨m',hm',hb'⟩:=ih (nu - 1) (insert z d) av u hinv';exact ⟨m',by simp only[bg];omega,G5 hb' (by omega)⟩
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
def z5:W ac->ℕ
 | []=>0
 | b::l=>b.toNat+2*z5 l
lemma Dq (l:W ac) (i:ℕ):(z5 l).testBit i=l.getD i false:=by
 induction l generalizing i with
 | nil=>simp[z5]
 | cons b l ih =>
  cases i with
  | zero=>simp only[z5,Nat.testBit_zero,qas];cases b<;>simp
  | succ i =>
   rw[Nat.testBit_add_one,qat,<- ih i];congr 1;simp only[z5];cases b
   . simp
   . simp;omega
lemma Am (w p:ℕ):beq (land w (Nat.pow 2 p)) 0=!w.testBit p:=by
 change (w&&&2^p==0)=!w.testBit p;cases hb:w.testBit p
 . simp only[aj,beq_iff_eq];apply aw;intro k;rw[Nat.testBit_and,Nat.testBit_two_pow];by_cases hk:p=k
   . subst hk;simp[hb]
   . simp[hk]
 . simp only[ai,beq_eq_false_iff_ne];intro h0;have:=congrArg (·.testBit p) h0;rw[Nat.testBit_and,Nat.testBit_two_pow] at this;simp[hb] at this
def t7 (d:W (ℕ×ℕ)) (w:ℕ):ℕ:=qad (motive:=fun _=>ℕ) 0 (fun pq _ ih=>qaa (motive:=fun _=>ℕ) (add 1 (qaJ 2 ih)) (qaJ 2 ih) (beq (land w (Nat.pow 2 pq.1)) 0)) d
def t6 (d:W (ℕ×ℕ)) (w:ℕ):ℕ:=qad (motive:=fun _=>ℕ) 0 (fun pq _ ih=>qaa (motive:=fun _=>ℕ) (add 1 (qaJ 2 ih)) (qaJ 2 ih) (beq (land w (Nat.pow 2 pq.2)) 0)) d
lemma zK (d:W (ℕ×ℕ)) (w:ℕ):t7 d w=z5 (d.map fun pq=>w.testBit pq.1):=by
 induction d with
 | nil=>rfl
 | cons pq tl ih =>
  change qaa (motive:=fun _=>ℕ) (add 1 (qaJ 2 (t7 tl w))) (qaJ 2 (t7 tl w)) (beq (land w (Nat.pow 2 pq.1)) 0)=_;rw[Am,ih,bL,z5];cases w.testBit pq.1<;>simp
lemma zJ (d:W (ℕ×ℕ)) (w:ℕ):t6 d w=z5 (d.map fun pq=>w.testBit pq.2):=by
 induction d with
 | nil=>rfl
 | cons pq tl ih =>
  change qaa (motive:=fun _=>ℕ) (add 1 (qaJ 2 (t6 tl w))) (qaJ 2 (t6 tl w)) (beq (land w (Nat.pow 2 pq.2)) 0)=_;rw[Am,ih,bL,z5];cases w.testBit pq.2<;>simp
lemma Jb {α:Type} (l:W α) (f:α->ac) (r:ℕ) :
  (l.map f).getD r false=if h:r < l.length then f l[r] else false:=by
 simp only[cw,List.getElem?_map];by_cases h:r < l.length<;>simp[h]
lemma v6 (d:W (ℕ×ℕ)) (w r:ℕ) :
  (t7 d w).testBit r=if h:r < d.length then w.testBit d[r].1 else false:=by
 rw[zK,Dq,Jb]
lemma v5 (d:W (ℕ×ℕ)) (w r:ℕ) :
  (t6 d w).testBit r=if h:r < d.length then w.testBit d[r].2 else false:=by
 rw[zJ,Dq,Jb]
lemma fZ (d:W (ℕ×ℕ)) (a b:ℕ):t7 d (a&&&b)=t7 d a&&&t7 d b:=by
 apply aw;intro r;rw[ar,v6,v6,v6];split_ifs<;>simp
lemma gW (d:W (ℕ×ℕ)) (a b:ℕ):t7 d (a|||b)=t7 d a|||t7 d b:=by
 apply aw;intro r;rw[au,v6,v6,v6];split_ifs<;>simp
lemma fX (d:W (ℕ×ℕ)) (a b:ℕ):t6 d (a&&&b)=t6 d a&&&t6 d b:=by
 apply aw;intro r;rw[ar,v5,v5,v5];split_ifs<;>simp
lemma gF (d:W (ℕ×ℕ)) (a b:ℕ):t6 d (a|||b)=t6 d a|||t6 d b:=by
 apply aw;intro r;rw[au,v5,v5,v5];split_ifs<;>simp
lemma gA {M:ℕ} {d:W (ℕ×ℕ)} (hM:∀ pq ∈ d,M.testBit pq.1=true) (a:ℕ) :
  t7 d (M^^^a)=(2^d.length - 1)^^^t7 d a:=by
 apply aw;intro r;rw[ay,ax,v6,v6]
 by_cases hr:r < d.length
 . simp[hr,hM _ (cc hr)]
 . simp[hr]
lemma fY {M:ℕ} {d:W (ℕ×ℕ)} (hM:∀ pq ∈ d,M.testBit pq.2=true) (a:ℕ) :
  t6 d (M^^^a)=(2^d.length - 1)^^^t6 d a:=by
 apply aw;intro r;rw[ay,ax,v5,v5]
 by_cases hr:r < d.length
 . simp[hr,hM _ (cc hr)]
 . simp[hr]
def O8 (M d:ℕ) (cells:W ℕ):W (ℕ×ℕ):=(cells.filter fun b=>M.testBit b&&d.testBit b).flatMap fun p=>(cells.filter fun b=>M.testBit b&&!d.testBit b).map fun q=>(p,q)
def Dt (pq:ℕ×ℕ):ac:=beq (pq.1/6) (pq.2/6)||beq (pq.1 % 6) (pq.2 % 6)
def w3 (M d:ℕ) (cells:W ℕ):W (ℕ×ℕ) :=
 let pos:=cells.filter fun b=>M.testBit b&&d.testBit b
 let neg:=cells.filter fun b=>M.testBit b&&!d.testBit b
 (pos.flatMap fun p=>(neg.filter fun q=>Dt (p,q)).map fun q=>(p,q)) ++
 (pos.flatMap fun p=>(neg.filter fun q=>!Dt (p,q)).map fun q=>(p,q))
lemma Da (M d:ℕ) (cells:W ℕ) (pq:ℕ×ℕ) :
  pq ∈ w3 M d cells<->pq ∈ O8 M d cells:=by
 simp only[w3,O8,bp,qaz,az,ca];constructor
 . rintro (⟨p,hp,q,⟨hq,_⟩,rfl⟩ | ⟨p,hp,q,⟨hq,_⟩,rfl⟩)
   . exact ⟨p,hp,q,hq,rfl⟩
   . exact ⟨p,hp,q,hq,rfl⟩
 . rintro ⟨p,hp,q,hq,rfl⟩
   cases ha:Dt (p,q)
   . right;exact ⟨p,hp,q,⟨hq,by simp[ha]⟩,rfl⟩
   . left;exact ⟨p,hp,q,⟨hq,ha⟩,rfl⟩
lemma Dl (M d:ℕ) (cells:W ℕ) :
  ∀ pq ∈ w3 M d cells,
   M.testBit pq.1=true/\d.testBit pq.1=true /\
   M.testBit pq.2=true/\d.testBit pq.2=false:=by
 intro pq e;rw[Da] at e;simp only[O8,qaz,az,ca,ah,cj] at e;rcases e with ⟨p,⟨_,i,g⟩,q,⟨_,h,f⟩,rfl⟩;exact ⟨i,g,h,f⟩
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
inductive o5 where
 | nil:o5
 | cons:J->ℕ->o5->o5
inductive e6 where
 | nil:e6
 | cons:J->ℕ->ℕ->e6->e6
inductive d5 where
 | nil:d5
 | cons:J->ac->ℕ->d5->d5
section FastEval
def h9 (n:ℕ) (f:ℕ->ac):ac:=f n
def U6 {α:Type} (n:ℕ) (f:ℕ->α):α:=f n
lemma f5 (n:ℕ) (f:ℕ->ac):h9 n f=f n:=rfl
lemma Ej {α:Type} (n:ℕ) (f:ℕ->α):U6 n f=f n:=rfl
lemma e9 (x y:ac):qaa y true x=(x||y):=by cases x<;>rfl
lemma D8 (x y:ac):(if x=true then true else y)=(x||y):=by cases x<;>rfl
lemma g2 {c t:ac} (h:qaa false t c=true) :
 c=true/\t=true:=by cases c<;>simp_all
lemma g3 {c t:ac} (hc:c=true) (ht:t=true) :
 qaa false t c=true:=by rw[hc];exact ht
def i2 (ls a b s:ℕ):ac:=qaa (qaa (qaa (qaa true false (ble s ls)) true (beq b ls)) true (beq a ls)) true (beq ls 0)
def E0 (ls a s:ℕ):ac:=qaa (qaa (qaa true false (ble s ls)) true (beq a ls)) true (beq ls 0)
lemma gB (ls a b s:ℕ) (h:ls=0\/ls=a\/ls=b\/ls < s):i2 ls a b s=true:=by
 unfold i2;simp only[g6];rcases h with rfl | h | h | hlt
 . simp
 . subst h;simp[beq_eq]
 . subst h;simp[beq_eq]
 . have hble:ble s ls=false:=by
    cases hb:ble s ls
    . rfl
    . have:=ble_eq.mp hb;omega
   split_ifs<;>simp_all
lemma fL (ls a s:ℕ) (h:ls=0\/ls=a\/ls < s):E0 ls a s=true:=by
 unfold E0;simp only[g6];rcases h with rfl | h | hlt
 . simp
 . subst h;simp[beq_eq]
 . have hble:ble s ls=false:=by
    cases hb:ble s ls
    . rfl
    . have:=ble_eq.mp hb;omega
   split_ifs<;>simp_all
lemma p4 (ls a b s:ℕ):i2 ls a b s=true<->ls=0\/a=ls\/b=ls\/ls < s:=by
 unfold i2;simp only[g6]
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
def e7 (d:ac) (w:J):ℕ:=qaa (motive:=fun _=>ℕ) w.s0 w.s1 d
def d0 (d:ac) (ws:W J):ℕ:=qad (motive:=fun _=>ℕ) 0 (fun w _ ih=>lor (e7 d w) ih) ws
lemma D5 (d:ac):d0 d []=0:=rfl
lemma o7 (d:ac) (w:J) (ws:W J):d0 d (w::ws)=(e7 d w)|||d0 d ws:=rfl
lemma D1 (d:ac) (l1 l2:W J):d0 d (l1++l2)=d0 d l1|||d0 d l2:=by
 induction l1 with
 | nil=>simp[D5]
 | cons x xs ih=>simp[o7,ih,bk]
lemma Di (d:ac) (l:W J):d0 d l.reverse=d0 d l:=by
 induction l with
 | nil=>rfl
 | cons x xs ih=>rw[be,D1,ih,o7,o7,D5,cs,bl]
lemma m5 (d:ac) (ws:W J) (r:ℕ) :
  (d0 d ws).testBit r=ws.any (fun w=>(e7 d w).testBit r):=by
 induction ws with
 | nil=>simp[D5]
 | cons w ws ih=>simp[o7,ih]
def b8 (ws:W J):ℕ:=qad (motive:=fun _=>ℕ) 0 (fun w _ ih=>lor w.s0 ih) ws
def c0 (ws:W J):ℕ:=qad (motive:=fun _=>ℕ) 0 (fun w _ ih=>lor w.s1 ih) ws
def J9 (d:ac):W J->W ℕ
 | []=>[]
 | _::tl =>
  let e:=J9 d tl
  match tl,e with
  | [],_=>[0]
  | w2::_,i1::_=>lor (e7 d w2) i1::e
  | _,[]=>[0]
lemma eU (d:ac):∀ ws:W J,
  J9 d ws=match ws with | []=>[] | _::tl=>d0 d tl::J9 d tl:=by
 intro ws;induction ws with
 | nil=>rfl
 | cons _ tl ih =>
  cases tl with
  | nil=>rfl
  | cons w2 tl2 =>
   conv_lhs=>unfold J9
   simp only[ih];rfl
lemma m8 (ws:W J):b8 ws=d0 false ws:=by
 induction ws with
 | nil=>rfl
 | cons w ws ih=>change lor w.s0 (b8 ws)=lor w.s0 (d0 false ws);rw[ih]
lemma k6 (ws:W J):c0 ws=d0 true ws:=by
 induction ws with
 | nil=>rfl
 | cons w ws ih=>change lor w.s1 (c0 ws)=lor w.s1 (d0 true ws);rw[ih]
def t5:W J->o5
 | []=>.nil
 | w::tl=>.cons w (b8 tl) (t5 tl)
def f7:W J->e6
 | []=>.nil
 | w::tl=>.cons w (c0 tl) (b8 tl) (f7 tl)
def J6 (l:o5):W J:=o5.rec (motive:=fun _=>W J) [] (fun w _ _ ih=>w::ih) l
def m3 (l:e6):W J:=e6.rec (motive:=fun _=>W J) [] (fun w _ _ _ ih=>w::ih) l
lemma Cz (ws:W J):J6 (t5 ws)=ws:=by
 induction ws with
 | nil=>rfl
 | cons w tl ih=>change w::J6 (t5 tl)=w::tl;rw[ih]
lemma j6 (ws:W J):m3 (f7 ws)=ws:=by
 induction ws with
 | nil=>rfl
 | cons w tl ih=>change w::m3 (f7 tl)=w::tl;rw[ih]
def Ei (ws:W J) (k:ℕ->e6->ac):ac:=qad (motive:=fun _=>(ℕ->ℕ->e6->ac)->ac) (fun k=>k 0 0 .nil) (fun w _ ih k=>ih fun d e tl=>let g:=lor w.s0 d;let f:=lor w.s1 e;k g f (.cons w e d tl)) ws (fun d _ l2=>k d l2)
lemma Y1 (ws:W J) (k:ℕ->e6->ac) :
  Ei ws k=k (b8 ws) (f7 ws):=by
 have go:∀ (l:W J) (k2:ℕ->ℕ->e6->ac),
   qad (motive:=fun _=>(ℕ->ℕ->e6->ac)->ac)
    (fun k=>k 0 0 .nil)
    (fun w _ ih k =>
     ih fun d e tl =>
      let g:=lor w.s0 d;
      let f:=lor w.s1 e;
       k g f (.cons w e d tl))
    l k2=k2 (b8 l) (c0 l) (f7 l):=by
  intro l;induction l with
  | nil=>intro _;rfl
  | cons w tl ih =>
   intro k2;rw[ih];rfl
 exact go ws (fun d _ l2=>k d l2)
def f8 (ck:J->ac):W J->d5
 | []=>.nil
 | w::tl=>.cons w (ck w) (c0 tl) (f8 ck tl)
def l9 (l:d5):W J:=d5.rec (motive:=fun _=>W J) [] (fun w _ _ _ ih=>w::ih) l
lemma m9 (ck:J->ac) (ws:W J):l9 (f8 ck ws)=ws:=by
 induction ws with
 | nil=>rfl
 | cons w tl ih=>change w::l9 (f8 ck tl)=w::tl;rw[ih]
def Ed (pz h:ℕ) (ws:W J) (k:ℕ->d5->ac):ac:=qad (motive:=fun _=>(ℕ->ℕ->d5->ac)->ac) (fun k=>k 0 0 .nil) (fun w _ ih k=>ih fun e d tl=>let g:=lor w.s0 e;let f:=lor w.s1 d;qaa (k g f (.cons w false d tl)) (k g f (.cons w true d tl)) (beq (land (sub pz w.c) h) h)) ws (fun e _ i=>k e i)
lemma X6 (pz d:ℕ) (ws:W J) (k:ℕ->d5->ac) :
  Ed pz d ws k=k (b8 ws) (f8 (fun w=>beq (land (sub pz w.c) d) d) ws):=by
 have go:∀ (l:W J) (k2:ℕ->ℕ->d5->ac),
   qad (motive:=fun _=>(ℕ->ℕ->d5->ac)->ac)
    (fun k=>k 0 0 .nil)
    (fun w _ ih k =>
     ih fun f e tl =>
      let h:=lor w.s0 f;
      let g:=lor w.s1 e;
       qaa
        (k h g (.cons w false e tl))
        (k h g (.cons w true e tl))
        (beq (land (sub pz w.c) d) d))
    l k2=k2 (b8 l) (c0 l) (f8 (fun w=>beq (land (sub pz w.c) d) d) l):=by
  intro l;induction l with
  | nil=>intro _;rfl
  | cons w tl ih =>
   intro k2;rw[ih];simp only[f8]
   cases beq (land (sub pz w.c) d) d<;>rfl
 exact go ws (fun f _ i=>k f i)
def Ds (ws:W J) (k:ℕ->d5->ac):ac:=qad (motive:=fun _=>(ℕ->ℕ->d5->ac)->ac) (fun k=>k 0 0 .nil) (fun w _ ih k=>ih fun d e tl=>k (lor w.s0 d) (lor w.s1 e) (.cons w false e tl)) ws (fun d _ f=>k d f)
lemma Je (ws:W J) (k:ℕ->d5->ac) :
  Ds ws k=k (b8 ws) (f8 (fun _=>false) ws):=by
 have go:∀ (l:W J) (k2:ℕ->ℕ->d5->ac),
   qad (motive:=fun _=>(ℕ->ℕ->d5->ac)->ac)
    (fun k=>k 0 0 .nil)
    (fun w _ ih k=>ih fun d e tl=>k (lor w.s0 d) (lor w.s1 e) (.cons w false e tl))
    l k2=k2 (b8 l) (c0 l) (f8 (fun _=>false) l):=by
  intro l;induction l with
  | nil=>intro _;rfl
  | cons w tl ih=>intro k2;rw[ih];rfl
 exact go ws (fun d _ f=>k d f)
def Y6 (ws:W J) (k:ℕ->o5->ac):ac :=
 qad (motive:=fun _=>(ℕ->o5->ac)->ac)
  (fun k=>k 0 .nil)
  (fun w _ ih k=>ih fun d tl=>let ns:=lor w.s0 d;k ns (.cons w d tl))
  ws k
lemma Y0 (ws:W J):∀ k,Y6 ws k=k (b8 ws) (t5 ws):=by
 induction ws with
 | nil=>intro _;rfl
 | cons w tl ih=>intro k;change Y6 tl _=_;rw[ih];rfl
def f9:W J->ℕ
 | []=>0
 | w::tl=>w.s1|||f9 tl
def d9:W J->ℕ
 | []=>0
 | w::tl=>(w.s1&&&f9 tl)|||d9 tl
lemma O5 (l1 l2:W J):f9 (l1++l2)=f9 l1|||f9 l2:=by
 induction l1 with
 | nil=>simp[f9]
 | cons w tl ih=>simp[f9,ih,bk]
lemma X2 (l1 l2:W J):d9 (l1++l2)=(f9 l1&&&f9 l2)|||d9 l1|||d9 l2:=by
 induction l1 with
 | nil=>simp[f9,d9]
 | cons w tl ih =>
  simp only[ci,d9,f9,O5,ih];apply aw;intro r;simp only[au,ar]
  cases w.s1.testBit r<;>cases (f9 tl).testBit r<;>cases (f9 l2).testBit r<;>cases (d9 tl).testBit r<;>cases (d9 l2).testBit r<;>rfl
lemma W7 (l:W J):f9 l.reverse=f9 l:=by
 induction l with
 | nil=>rfl
 | cons w tl ih=>rw[be,O5,ih];simp[f9,bl]
lemma Dn (l:W J):d9 l.reverse=d9 l:=by
 induction l with
 | nil=>rfl
 | cons w tl ih =>
  rw[be,X2,W7,ih];simp only[f9,d9,cs,Nat.and_zero];rw[bo,bl]
lemma Do (ws:W J) (r:ℕ) :
  (f9 ws).testBit r=ws.any (fun w=>w.s1.testBit r):=by
 induction ws with
 | nil=>simp[f9]
 | cons w tl ih=>simp[f9,ih]
lemma N4 (ws:W J) (r:ℕ) :
  (d9 ws).testBit r=false ->
   ∀ w1 ∈ ws,∀ w2 ∈ ws,w1.s1.testBit r=true->w2.s1.testBit r=true->w1=w2:=by
 induction ws with
 | nil=>intro _ _ h;cases h
 | cons w tl ih =>
  intro h w1 e w2 d h1 h2;simp only[d9,au,ar,Bool.or_eq_false_iff,Bool.and_eq_false_iff] at h;rcases aN.mp e with rfl | hw1'<;>rcases aN.mp d with rfl | hw2'
  . rfl
  . exfalso
    have hs:(f9 tl).testBit r=true:=by
     rw[Do,bz];exact ⟨w2,hw2',h2⟩
    rcases h.1 with ha | hb
    . rw[h1] at ha;cases ha
    . rw[hs] at hb;cases hb
  . exfalso
    have hs:(f9 tl).testBit r=true:=by
     rw[Do,bz];exact ⟨w1,hw1',h1⟩
    rcases h.1 with ha | hb
    . rw[h2] at ha;cases ha
    . rw[hs] at hb;cases hb
  . exact ih h.2 w1 hw1' w2 hw2' h1 h2
def v8 (ws:W J) (s d:ℕ) (k:ℕ->ℕ->ac):ac:=qad (motive:=fun _=>ℕ->ℕ->ac) (fun s d=>k s d) (fun w _ ih s d=>ih (lor s w.s1) (lor d (land s w.s1))) ws s d
lemma x0 (ws:W J):∀ s d k,
  v8 ws s d k=k (s|||f9 ws) (d|||(s&&&f9 ws)|||d9 ws):=by
 induction ws with
 | nil=>intro s d k;simp[v8,f9,d9]
 | cons w tl ih =>
  intro s d k;change v8 tl (lor s w.s1) (lor d (land s w.s1)) k=_;rw[ih];congr 1
  . simp only[f9,i7,bk]
  . simp only[f9,d9,i7,i0];apply aw;intro r;simp only[au,ar]
    cases s.testBit r<;>cases w.s1.testBit r<;>cases d.testBit r<;>cases (f9 tl).testBit r<;>cases (d9 tl).testBit r<;>rfl
def Jo (ws:e6) (s d:ℕ) (k:ℕ->ℕ->ac):ac:=e6.rec (motive:=fun _=>ℕ->ℕ->ac) (fun s d=>k s d) (fun w _ _ _ ih s d=>ih (lor s w.s1) (lor d (land s w.s1))) ws s d
lemma eL (ws:e6):∀ s d k,Jo ws s d k=v8 (m3 ws) s d k:=by
 induction ws with
 | nil=>intro _ _ _;rfl
 | cons w _ _ tl ih=>intro s d k;exact ih _ _ k
def n0 (d:ℕ) (w:J):ac:=beq (land d w.s0) 0||beq (land d w.a0) 0
def z6 (d:ℕ) (w:J):ℕ:=if beq (land d w.s0) 0 then (if beq (land d w.a0) 0 then w.s1 else w.a0) else w.s0
def o4 (d:ℕ):W J->ℕ
 | []=>0
 | w::tl=>z6 d w|||o4 d tl
lemma W4 (d:ℕ) (l1 l2:W J) :
  o4 d (l1++l2)=o4 d l1|||o4 d l2:=by
 induction l1 with
 | nil=>simp[o4]
 | cons w tl ih=>simp[o4,ih,bk]
lemma Cy (d:ℕ) (l:W J):o4 d l.reverse=o4 d l:=by
 induction l with
 | nil=>rfl
 | cons w tl ih=>rw[be,W4,ih];simp[o4,bl]
lemma dR (d:ℕ) (ws:W J) (r:ℕ) :
  (o4 d ws).testBit r=ws.any (fun w=>(z6 d w).testBit r):=by
 induction ws with
 | nil=>simp[o4]
 | cons w tl ih=>simp[o4,ih]
def o8 (d:ℕ) (ws:W J) (e:ℕ) (k:ℕ->ac):ac:=qad (motive:=fun _=>ℕ->ac) k (fun w _ ih e=>qaa (qaa false (ih (lor e w.s0)) (beq (land d w.a0) 0)) (qaa (ih (lor e w.a0)) (ih (lor e w.s1)) (beq (land d w.a0) 0)) (beq (land d w.s0) 0)) ws e
lemma X1 (d:ℕ) (ws:W J):∀ e k,
  o8 d ws e k=(ws.all (n0 d)&&k (e|||o4 d ws)):=by
 induction ws with
 | nil=>intro e k;simp[o8,o4]
 | cons w tl ih =>
  intro e k
  change qaa (motive:=fun _=>ac)
   (qaa false (o8 d tl (lor e w.s0) k) (beq (land d w.a0) 0))
   (qaa (o8 d tl (lor e w.a0) k) (o8 d tl (lor e w.s1) k) (beq (land d w.a0) 0))
   (beq (land d w.s0) 0)=_
  simp only[g6,ih,all_cons,n0,z6,o4,i7,bk]
  cases beq (land d w.s0) 0<;>cases beq (land d w.a0) 0<;>simp
def P1 (d:ℕ) (ws:e6) (e:ℕ) (k:ℕ->ac):ac:=e6.rec (motive:=fun _=>ℕ->ac) k (fun w _ _ _ ih e=>qaa (qaa false (ih (lor e w.s0)) (beq (land d w.a0) 0)) (qaa (ih (lor e w.a0)) (ih (lor e w.s1)) (beq (land d w.a0) 0)) (beq (land d w.s0) 0)) ws e
lemma eK (d:ℕ) (ws:e6):∀ e k,P1 d ws e k=o8 d (m3 ws) e k:=by
 induction ws with
 | nil=>intro _ _;rfl
 | cons w _ _ tl ih =>
  intro e k
  change qaa (motive:=fun _=>ac)
   (qaa false (P1 d tl (lor e w.s0) k) (beq (land d w.a0) 0))
   (qaa (P1 d tl (lor e w.a0) k) (P1 d tl (lor e w.s1) k) (beq (land d w.a0) 0))
   (beq (land d w.s0) 0)=_
  simp only[ih];rfl
def m1 (f:ℕ) (ws:W J):ac:=v8 ws 0 0 fun _ d=>let e:=xor f d;o8 e ws 0 fun g=>beq g f
lemma O4 (d:ℕ) (ws:W J) :
  m1 d ws=(ws.all (n0 (d^^^d9 ws))&&beq (o4 (d^^^d9 ws) ws) d):=by
 unfold m1;rw[x0,X1];simp
def Dd (k h g f:ℕ) (i j:W J) (e:e6):ac :=
 v8 i g 0 fun s1 d1 =>
 v8 j s1 d1 fun i1 d2 =>
 Jo e i1 d2 fun _ d3 =>
  let d:=xor k d3;
   let go (l:ℕ):ac :=
    o8 d i l fun c1 =>
    o8 d j c1 fun c2 =>
    P1 d e c2 fun c3=>beq c3 k
   qaa
    (qaa false (go h) (beq (land d f) 0))
    (qaa (go f) (go g) (beq (land d f) 0))
    (beq (land d h) 0)
def E1 (e d f g ks0 ka0:ℕ):ac:=let o0:=lor d f;qaa (qaa (let o1:=lor d g;qaa (beq (lor o1 ka0) e) true (beq (lor o1 ks0) e)) true (beq (lor o0 ka0) e)) true (beq (lor o0 ks0) e)
def e5 (e f d:W J):W J:=e.reverse++(f.reverse++d)
lemma V6 (g:ℕ) (nw:J) (e f:W J) (d:e6) :
  Dd g nw.s0 nw.s1 nw.a0 e f d =
   m1 g (nw::e5 e f (m3 d)):=by
 unfold Dd;rw[x0,x0,eL,x0,O4]
 have i :
   ((((0|||(nw.s1&&&f9 e)|||d9 e) |||
    ((nw.s1|||f9 e)&&&f9 f)|||d9 f) |||
    (((nw.s1|||f9 e)|||f9 f)&&&f9 (m3 d))|||d9 (m3 d))) =
   d9 (nw::e5 e f (m3 d)):=by
  simp only[e5,d9,X2,O5,Dn,W7];apply aw;intro r;simp only[au,ar,cp]
  cases nw.s1.testBit r<;>cases (f9 e).testBit r<;>cases (d9 e).testBit r <;>
  cases (f9 f).testBit r<;>cases (d9 f).testBit r <;>
  cases (f9 (m3 d)).testBit r<;>cases (d9 (m3 d)).testBit r<;>rfl
 rw[show xor g _=g^^^d9 (nw::e5 e f (m3 d)) from congrArg (g^^^·) i]
 set h:=g^^^d9 (nw::e5 e f (m3 d))
 simp only[g6,eK,X1,e5,all_cons,all_append,all_reverse,
  n0,z6,o4,W4,Cy,bk,qay]
 cases beq (land h nw.s0) 0<;>cases beq (land h nw.a0) 0 <;>
 simp
def Dr (ws:d5) (s d:ℕ) (k:ℕ->ℕ->ac):ac:=d5.rec (motive:=fun _=>ℕ->ℕ->ac) (fun s d=>k s d) (fun w _ _ _ ih s d=>ih (lor s w.s1) (lor d (land s w.s1))) ws s d
lemma Ja (ws:d5):∀ s d k,Dr ws s d k=v8 (l9 ws) s d k:=by
 induction ws with
 | nil=>intro _ _ _;rfl
 | cons w _ _ tl ih=>intro s d k;exact ih _ _ k
def D4 (d:ℕ) (ws:d5) (e:ℕ) (k:ℕ->ac):ac:=d5.rec (motive:=fun _=>ℕ->ac) k (fun w _ _ _ ih e=>qaa (qaa false (ih (lor e w.s0)) (beq (land d w.a0) 0)) (qaa (ih (lor e w.a0)) (ih (lor e w.s1)) (beq (land d w.a0) 0)) (beq (land d w.s0) 0)) ws e
lemma Iz (d:ℕ) (ws:d5):∀ e k,D4 d ws e k=o8 d (l9 ws) e k:=by
 induction ws with
 | nil=>intro _ _;rfl
 | cons w _ _ tl ih =>
  intro e k
  change qaa (motive:=fun _=>ac)
   (qaa false (D4 d tl (lor e w.s0) k) (beq (land d w.a0) 0))
   (qaa (D4 d tl (lor e w.a0) k) (D4 d tl (lor e w.s1) k) (beq (land d w.a0) 0))
   (beq (land d w.s0) 0)=_
  simp only[ih];rfl
def V1 (j m k l:ℕ) (e:J) (h i:W J) (f:d5):ac :=
 v8 h (lor k e.s1) (land k e.s1) fun s1 d1 =>
 v8 i s1 d1 fun i1 d2 =>
 Dr f i1 d2 fun _ d3 =>
 let d:=xor j d3;
  let go (g:ℕ):ac :=
   qaa
    (qaa false
     (o8 d h (lor g e.s0) fun c1 =>
      o8 d i c1 fun c2 =>
      D4 d f c2 fun c3=>beq c3 j)
     (beq (land d e.a0) 0))
    (qaa
     (o8 d h (lor g e.a0) fun c1 =>
      o8 d i c1 fun c2 =>
      D4 d f c2 fun c3=>beq c3 j)
     (o8 d h (lor g e.s1) fun c1 =>
      o8 d i c1 fun c2 =>
      D4 d f c2 fun c3=>beq c3 j)
     (beq (land d e.a0) 0))
    (beq (land d e.s0) 0)
  qaa
   (qaa false (go m) (beq (land d l) 0))
   (qaa (go l) (go k) (beq (land d l) 0))
   (beq (land d m) 0)
lemma C8 (i:ℕ) (nw d:J) (f g:W J) (e:d5) :
  V1 i nw.s0 nw.s1 nw.a0 d f g e =
   m1 i (nw::d::e5 f g (l9 e)):=by
 unfold V1;rw[x0,x0,Ja,x0,O4]
 have j :
   ((((land nw.s1 d.s1|||(lor nw.s1 d.s1&&&f9 f)|||d9 f) |||
    ((lor nw.s1 d.s1|||f9 f)&&&f9 g)|||d9 g) |||
    (((lor nw.s1 d.s1|||f9 f)|||f9 g)&&&f9 (l9 e))|||d9 (l9 e))) =
   d9 (nw::d::e5 f g (l9 e)):=by
  simp only[e5,d9,f9,X2,O5,Dn,W7,i0,i7];apply aw;intro r;simp only[au,ar]
  cases nw.s1.testBit r<;>cases d.s1.testBit r<;>cases (f9 f).testBit r <;>
  cases (d9 f).testBit r<;>cases (f9 g).testBit r<;>cases (d9 g).testBit r <;>
  cases (f9 (l9 e)).testBit r<;>cases (d9 (l9 e)).testBit r<;>rfl
 rw[show xor i _=i^^^d9 (nw::d::e5 f g (l9 e)) from congrArg (i^^^·) j]
 set h:=i^^^d9 (nw::d::e5 f g (l9 e))
 simp only[g6,Iz,X1,e5,all_cons,all_append,all_reverse,
  n0,z6,o4,W4,Cy,i7,bk,qay]
 cases beq (land h nw.s0) 0<;>cases beq (land h nw.a0) 0 <;>
 cases beq (land h d.s0) 0<;>cases beq (land h d.a0) 0 <;>
 simp
def V0 (k h g f:ℕ) (i j:W J) (e:d5):ac :=
 v8 i g 0 fun s1 d1 =>
 v8 j s1 d1 fun i1 d2 =>
 Dr e i1 d2 fun _ d3 =>
 let d:=xor k d3;
  let go (l:ℕ):ac :=
   o8 d i l fun c1 =>
   o8 d j c1 fun c2 =>
   D4 d e c2 fun c3=>beq c3 k
  qaa
   (qaa false (go h) (beq (land d f) 0))
   (qaa (go f) (go g) (beq (land d f) 0))
   (beq (land d h) 0)
lemma U8 (g:ℕ) (nw:J) (e f:W J) (d:d5) :
  V0 g nw.s0 nw.s1 nw.a0 e f d =
   m1 g (nw::e5 e f (l9 d)):=by
 unfold V0;rw[x0,x0,Ja,x0,O4]
 have i :
   ((((0|||(nw.s1&&&f9 e)|||d9 e) |||
    ((nw.s1|||f9 e)&&&f9 f)|||d9 f) |||
    (((nw.s1|||f9 e)|||f9 f)&&&f9 (l9 d))|||d9 (l9 d))) =
   d9 (nw::e5 e f (l9 d)):=by
  simp only[e5,d9,X2,O5,Dn,W7];apply aw;intro r;simp only[au,ar,cp]
  cases nw.s1.testBit r<;>cases (f9 e).testBit r<;>cases (d9 e).testBit r <;>
  cases (f9 f).testBit r<;>cases (d9 f).testBit r <;>
  cases (f9 (l9 d)).testBit r<;>cases (d9 (l9 d)).testBit r<;>rfl
 rw[show xor g _=g^^^d9 (nw::e5 e f (l9 d)) from congrArg (g^^^·) i]
 set h:=g^^^d9 (nw::e5 e f (l9 d))
 simp only[g6,Iz,X1,e5,all_cons,all_append,all_reverse,
  n0,z6,o4,W4,Cy,bk,qay]
 cases beq (land h nw.s0) 0<;>cases beq (land h nw.a0) 0<;>simp
def Dy (d:ℕ) (ws:W J)
  (k0:ac) (k1:ℕ->ac) (k2:ℕ->ℕ->ac) (k3:ac):ac :=
 qad (motive:=fun _=>ℕ->ℕ->ac)
  (fun v1 v2 =>
   qaa (qaa (k2 (Nat.pred v1) (Nat.pred v2)) (k1 (Nat.pred v1)) (beq v2 0)) k0 (beq v1 0))
  (fun w _ ih v1 v2 =>
   qaa
    (qaa
     (qaa
      (qaa k3 (ih v1 (succ w.tt)) (beq v2 0))
      (ih (succ w.tt) 0) (beq v1 0))
     (ih v1 v2) (beq (land d w.a0) 0))
    (ih v1 v2) (beq (land d w.s0) 0))
  ws 0 0
lemma Jf (d:ℕ) (ws:W J) (k0:ac) (k1:ℕ->ac) (k2:ℕ->ℕ->ac) (k3:ac) :
  Dy d ws k0 k1 k2 k3 =
   match ws.filter (fun w=>!n0 d w) with
   | []=>k0
   | [u1]=>k1 u1.tt
   | [u1,u2]=>k2 u1.tt u2.tt
   | _::_::_::_=>k3:=by
 have go:∀ (l:W J) (f:W J) (v1 v2:ℕ),
   (f=[]/\v1=0/\v2=0 \/
    (∃ u1,f=[u1]/\v1=succ u1.tt/\v2=0) \/
    (∃ u1 u2,f=[u1,u2]/\v1=succ u1.tt/\v2=succ u2.tt)) ->
   qad (motive:=fun _=>ℕ->ℕ->ac)
    (fun v1 v2=>qaa (qaa (k2 (Nat.pred v1) (Nat.pred v2)) (k1 (Nat.pred v1)) (beq v2 0)) k0 (beq v1 0))
    (fun w _ ih v1 v2=>qaa (qaa (qaa (qaa k3 (ih v1 (succ w.tt)) (beq v2 0)) (ih (succ w.tt) 0) (beq v1 0)) (ih v1 v2) (beq (land d w.a0) 0)) (ih v1 v2) (beq (land d w.s0) 0))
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
   intro f v1 v2 e;dsimp only;rw[qaA];have g:(!n0 d w)=!((beq (land d w.s0) 0)||(beq (land d w.a0) 0)):=rfl;rw[g]
   cases hs:beq (land d w.s0) 0
   . cases ha:beq (land d w.a0) 0
     . simp only[ao,aj,↓reduceIte];rcases e with ⟨rfl,rfl,rfl⟩ | ⟨u1,rfl,rfl,rfl⟩ | ⟨u1,u2,rfl,rfl,rfl⟩
       . exact ih [w] (succ w.tt) 0 (inr (inl ⟨w,rfl,rfl,rfl⟩))
       . have:=ih [u1,w] (succ u1.tt) (succ w.tt) (inr (inr ⟨u1,w,rfl,rfl,rfl⟩));simpa only[ci,cq,Nat.beq,g6,↓reduceIte] using this
       . simp only[ci,Nat.beq,g6];rfl
     . simp only[ao,ai,ae,↓reduceIte];exact ih f v1 v2 e
   . simp only[an,ai,ae,↓reduceIte];exact ih f v1 v2 e
 unfold Dy;exact go ws [] 0 0 (inl ⟨rfl,rfl,rfl⟩)
def G9 (z:ℕ) (ws:W J):ac:=qad (motive:=fun _=>ac) false (fun x _ ih=>qaa ih true (beq z x.tt)) ws
lemma gX (z:ℕ) (ws:W J):G9 z ws=(ws.map J.tt).contains z:=by
 induction ws with
 | nil=>rfl
 | cons x xs ih =>
  change qaa (motive:=fun _=>ac) (G9 z xs) true (beq z x.tt)=_;rw[g6,ih,bL,List.contains_cons];have hq:beq z x.tt=(z==x.tt):=rfl;rw[hq];cases z==x.tt<;>simp
def v9 (d z:ℕ) (ws:W J):ac:=qaa (qaa (qaa true false (G9 z ws)) false (beq z d)) false (beq z 0)
def n7 (z:ℕ) (ws:W J):ac:=qaa (qaa true false (G9 z ws)) false (beq z 0)
def n8 (d z:ℕ) (ws:W J):ac:=qaa (qaa true false (G9 z ws)) false (beq z d)
lemma Jc {d z:ℕ} {ws:W J} (h0:z≠0) (h1:z≠d) (hm:z ∉ ws.map J.tt) :
  v9 d z ws=true:=by
 unfold v9;simp only[g6,gX]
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
lemma cD {d z:ℕ} {ws:W J} (h:v9 d z ws=true) :
  n7 z ws=true:=by
 unfold v9 at h;unfold n7;simp only[g6] at h ⊢
 cases h0:beq z 0<;>cases h1:beq z d<;>cases hm:G9 z ws<;>simp_all
lemma cM {d z:ℕ} {ws:W J} (h:v9 d z ws=true) :
  n8 d z ws=true:=by
 unfold v9 at h;unfold n8;simp only[g6] at h ⊢
 cases h0:beq z 0<;>cases h1:beq z d<;>cases hm:G9 z ws<;>simp_all
def i5 (xs d:W J) (k:W J->ac):ac:=qad (motive:=fun _=>W J->ac) (fun d=>k d) (fun x _ ih d=>ih (x::d)) xs d
lemma l5 (xs:W J):∀ d k,i5 xs d k=k (xs.reverse++d):=by
 induction xs with
 | nil=>intro _ _;rfl
 | cons x xs ih=>intro d k;change i5 xs (x::d) k=_;rw[ih];simp
def x5 (d:ℕ) (ws:W J):ac:=qad (motive:=fun _=>ac) false (fun a t _=>qad (motive:=fun _=>ac) (beq a.tt d) (fun _ _ _=>false) t) ws
lemma Jl (d:ℕ) (ws:W J):x5 d ws=(ws.map J.tt==[d]):=by
 cases ws with
 | nil=>rfl
 | cons a t =>
  cases t with
  | nil=>simp[x5];rfl
  | cons _ _=>simp[x5]
def x6 (nb:ac) (d e:ℕ) (ws:W J):ac:=qad (motive:=fun _=>ac) false (fun a t _=>qad (motive:=fun _=>ac) (qaa (qaa false (beq a.tt e) nb) true (beq a.tt d)) (fun b t2 _=>qad (motive:=fun _=>ac) (qaa (beq (lor a.tt b.tt) d) true (beq (land a.tt b.tt) d)) (fun _ _ _=>false) t2) t) ws
def B5 (nb:ac) (f d e:ℕ) (ws:W J):ac:=qad (motive:=fun _=>ac) false (fun a t _=>qad (motive:=fun _=>ac) (qaa (qaa false (beq a.tt e) nb) true (beq a.tt d)) (fun b t2 _=>qad (motive:=fun _=>ac) (let ab:=land a.tt b.tt;let aob:=lor a.tt b.tt;qaa (qaa (qaa (qaa (qaa false (qaa (qaa (let na:=xor f a.tt;let nbw:=xor f b.tt;qaa (qaa (qaa (beq (lor a.tt nbw) d) true (beq (land a.tt nbw) d)) true (beq (lor na b.tt) d)) true (beq (land na b.tt) d)) true (beq aob e)) true (beq ab e)) nb) true (beq aob d)) true (beq ab d)) true (beq b.tt d)) true (beq a.tt d)) (fun c t3 _=>qad (motive:=fun _=>ac) (let ab:=land a.tt b.tt;let aob:=lor a.tt b.tt;qaa (qaa (qaa (qaa (qaa (qaa (qaa (qaa (qaa (qaa (beq (land (lor b.tt c.tt) a.tt) d) true (beq (lor (land b.tt c.tt) a.tt) d)) true (beq (land (lor a.tt c.tt) b.tt) d)) true (beq (lor (land a.tt c.tt) b.tt) d)) true (beq (land aob c.tt) d)) true (beq (lor ab c.tt) d)) true (beq (lor aob c.tt) d)) true (beq (land ab c.tt) d)) true (beq c.tt d)) true (beq b.tt d)) true (beq a.tt d)) (fun _ _ _=>false) t3) t2) t) ws
def h7 (ws:W J):ℕ:=qad (motive:=fun _=>ℕ) 0 (fun _ _ ih=>succ ih) ws
lemma y9 (ws:W J):h7 ws=ws.length:=by
 induction ws with
 | nil=>rfl
 | cons _ _ ih=>change h7 _+1=_+1;rw[ih]
def j3 (d tt g h f e i:ℕ) (a b:J) (k:J->ac):ac:=qac (motive:=fun _=>ac) false (fun tt _=>qac (motive:=fun _=>ac) false (fun g _=>qac (motive:=fun _=>ac) false (fun h _=>qac (motive:=fun _=>ac) false (fun f _=>qac (motive:=fun _=>ac) false (fun e _=>qac (motive:=fun _=>ac) false (fun i _=>qac (motive:=fun _=>ac) false (fun x _=>qac (motive:=fun _=>ac) false (fun y _=>qac (motive:=fun _=>ac) false (fun zc _=>qac (motive:=fun _=>ac) false (fun znc _=>k ⟨tt,g,h,f,e,i,x,y,zc,znc⟩) (add (xor d zc) 1)) (add (lor x y) 1)) (add (land a.b b.b) 1)) (add (lor a.a b.a) 1)) (add i 1)) (add e 1)) (add f 1)) (add h 1)) (add g 1)) (add tt 1)
def j4 (d tt g h f e i:ℕ) (a b:J) (k:J->ac):ac:=qac (motive:=fun _=>ac) false (fun tt _=>qac (motive:=fun _=>ac) false (fun g _=>qac (motive:=fun _=>ac) false (fun h _=>qac (motive:=fun _=>ac) false (fun f _=>qac (motive:=fun _=>ac) false (fun e _=>qac (motive:=fun _=>ac) false (fun i _=>qac (motive:=fun _=>ac) false (fun x _=>qac (motive:=fun _=>ac) false (fun y _=>qac (motive:=fun _=>ac) false (fun zc _=>qac (motive:=fun _=>ac) false (fun znc _=>k ⟨tt,g,h,f,e,i,x,y,zc,znc⟩) (add (xor d zc) 1)) (add (lor x y) 1)) (add (lor a.b b.b) 1)) (add (land a.a b.a) 1)) (add i 1)) (add e 1)) (add f 1)) (add h 1)) (add g 1)) (add tt 1)
def Dz (k i d ls pz:ℕ) (e:ac) (g:ℕ->ℕ->W J->ac) (ws:W J)
  (a:J) (l j:W J):ac :=
 let tt:=xor k a.tt;
 qaa false
  (let f:=sub pz a.c;
   qaa false
    (qaa false
     (let baseZ0:=lor (lor (b8 l) (b8 j)) a.a0;
      qac (motive:=fun _=>ac) false (fun tt _ =>
      qac (motive:=fun _=>ac) false (fun m _ =>
      qac (motive:=fun _=>ac) false (fun n _ =>
       i5 l j fun r =>
        let nw:J:=⟨tt,m,n,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩
        qaa (qaa false
          (let h:=sub f a.c;
           qaa false
            (qaa false
             (qac (motive:=fun _=>ac) false (fun h _=>g tt h (nw::a::r)) (add h 1))
             (beq (lor baseZ0 a.s0) i))
            (beq (land h d) d))
          e) true
         (qaa false
          (qac (motive:=fun _=>ac) false (fun f _=>g tt f (nw::r)) (add f 1))
          (beq baseZ0 i)))
       (add (xor i a.hi) 1)) (add (xor i a.lo) 1)) (add tt 1))
     (v9 k tt ws))
    (beq (land f d) d))
  (E0 ls a.tt tt)
def G8 (k j h e ls pz:ℕ) (d:ac) (g:ℕ->ℕ->W J->ac) (ws:W J):W J->W J->ac:=fun l f=>qad (motive:=fun _=>W J->ac) (fun _=>false) (fun a i ih f=>qaa (ih (a::f)) true (qaa false (Dz k j h ls pz d g ws a f i) (beq (lor e a.s1) j))) l f
def N9 (t e d pz:ℕ) (n:ℕ->ℕ->W J->ac) (ws:W J) (a b:J) (q k:ℕ) (p s:W J) (l:o5) (tt:ℕ):ac:=let i:=land a.lo b.lo;let j:=land a.hi b.hi;let g:=xor i j;let h:=land i g;qaa false (let f:=sub pz (lor (land a.a b.nc) (land b.a a.nc));qaa false (qaa false (let o:=xor g h;j3 d tt i j h g o a b fun nw=>i5 s (J6 l) fun m=>i5 p m fun r=>qac (motive:=fun _=>ac) false (fun f _=>n nw.tt f (nw::r)) (add f 1)) (n7 tt ws)) (beq (land f e) e)) (beq (lor (lor q k) h) t)
def O2 (o u e d pz:ℕ) (n:ℕ->ℕ->W J->ac) (ws:W J) (a b:J) (s k:ℕ) (q t:W J) (l:o5) (tt:ℕ):ac:=let i:=lor a.lo b.lo;let j:=lor a.hi b.hi;let g:=xor i j;let h:=land i g;qaa false (let f:=sub pz (lor (land a.b b.nc) (land b.b a.nc));qaa false (qaa false (let p:=xor g h;j4 d tt i j h g p a b fun nw=>i5 t (J6 l) fun m=>i5 q m fun r=>qac (motive:=fun _=>ac) false (fun f _=>n nw.tt f (nw::r)) (add f 1)) (n8 o tt ws)) (beq (land f e) e)) (beq (lor (lor s k) h) u)
def O3 (o n g d ls pz:ℕ) (j:ℕ->ℕ->W J->ac) (ws:W J)
  (p:o5) (f:W J) (e:ℕ):ac :=
 o5.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
  (fun a _ m ih f e =>
   qaa (ih (a::f) (lor e a.s0)) true (o5.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
     (fun b h i ih2 l k =>
      qaa (qaa (ih2 (b::l) (lor k b.s0)) true (let tt:=lor a.tt b.tt;qaa false (O2 o n g d pz j ws a b k h f l i tt) (i2 ls a.tt b.tt tt))) true (let tt:=land a.tt b.tt;qaa false (N9 n g d pz j ws a b k h f l i tt) (i2 ls a.tt b.tt tt)))
     m [] e))
  p f e
def J4 (z1 w d e j sz _pz:ℕ) (h:ℕ->ℕ->W J->ac) (ws:W J)
  (u:ac) (a b:J) (z2 y:ℕ) (z z0:W J) (t:o5) (tt i o v:ℕ):ac :=
 let l:=xor o v;
 let n:=land o l;
 let f:=lor (lor z2 y) n;
  let s (k:J->W J->ac):ac :=
   qaa false
    (let x:=xor l n;
     qaa
      (j3 e tt o v n l x a b fun nw =>
       i5 z0 (J6 t) fun m=>i5 z m fun r=>k nw r)
      (j4 e tt o v n l x a b fun nw =>
       i5 z0 (J6 t) fun m=>i5 z m fun r=>k nw r)
      u)
    (qaa (n7 tt ws) (n8 z1 tt ws) u)
  qaa (qaa (qaa (qaa false
    (let g:=sub (sub i a.c) b.c;
     qaa false (s fun nw r=>qac (motive:=fun _=>ac) false (fun g _=>h nw.tt g (nw::a::b::r)) (add g 1)) (beq (land g d) d))
    (ble (succ sz) j)) true (qaa false
    (let p:=sub i b.c;
     qaa false (s fun nw r=>qac (motive:=fun _=>ac) false (fun p _=>h nw.tt p (nw::b::r)) (add p 1)) (beq (land p d) d))
    (beq (lor f b.s0) w))) true (qaa false
    (let q:=sub i a.c;
     qaa false (s fun nw r=>qac (motive:=fun _=>ac) false (fun q _=>h nw.tt q (nw::a::r)) (add q 1)) (beq (land q d) d))
    (beq (lor f a.s0) w))) true (qaa false (s fun nw r=>qac (motive:=fun _=>ac) false (fun i _=>h nw.tt i (nw::r)) (add i 1)) (beq f w))
def X3 (m s d e f sz ls pz:ℕ) (l:ℕ->ℕ->W J->ac) (ws:W J) (t:o5) (i:W J) (g:ℕ):ac:=o5.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false) (fun a _ r ih i g=>qaa (ih (a::i) (lor g a.s0)) true (o5.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false) (fun b j k ih2 q p=>qaa (qaa (ih2 (b::q) (lor p b.s0)) true (let tt:=lor a.tt b.tt;qaa false (let h:=sub pz (lor (land a.b b.nc) (land b.b a.nc));qaa false (let n:=lor a.lo b.lo;let o:=lor a.hi b.hi;J4 m s d e f sz pz l ws true a b p j i q k tt h n o) (beq (land h d) d)) (i2 ls a.tt b.tt tt))) true (let tt:=land a.tt b.tt;qaa false (let h:=sub pz (lor (land a.a b.nc) (land b.a a.nc));qaa false (let n:=land a.lo b.lo;let o:=land a.hi b.hi;J4 m s d e f sz pz l ws false a b p j i q k tt h n o) (beq (land h d) d)) (i2 ls a.tt b.tt tt))) r [] g)) t i g
def D6 (ls:ℕ)
  (n o:J->J->ℕ->ℕ->ℕ->ℕ->W J->W J->e6->ℕ->ac)
  (l2:e6):ac :=
 let q (a:J) (f:W J) (p:e6) (d e:ℕ):ac :=
  e6.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>false)
   (fun b g h i ih l j k =>
    qaa (qaa (ih (b::l) (lor j b.s1) (lor k b.s0)) true (o a b j g k h f l i (lor a.tt b.tt))) true (n a b j g k h f l i (land a.tt b.tt)))
   p [] d e
 let u (a:J) (f:W J) (p:e6) (d e:ℕ):ac :=
  e6.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>false)
   (fun b g h i ih l j k =>
    qaa (ih (b::l) (lor j b.s1) (lor k b.s0)) true (qaa
      (let tt:=lor a.tt b.tt;
       qaa (o a b j g k h f l i tt) false (ble tt ls))
      (qaa (o a b j g k h f l i (lor a.tt b.tt)) true (n a b j g k h f l i (land a.tt b.tt)))
      (beq b.tt ls)))
   p [] d e
 let v (a:J) (f:W J) (p:e6) (d e:ℕ):ac :=
  e6.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>false)
   (fun b g h i ih l j k =>
    qaa (qaa (ih (b::l) (lor j b.s1) (lor k b.s0)) true (o a b j g k h f l i (lor a.tt b.tt))) true (qaa
      (qaa
       (let tt:=land a.tt b.tt;
        qaa (n a b j g k h f l i tt) false (ble tt ls))
       false (ble b.tt ls))
      (n a b j g k h f l i (land a.tt b.tt))
      (beq b.tt ls)))
   p [] d e
 let s (a:J) (f:W J) (p:e6) (d e:ℕ):ac :=
  e6.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>false)
   (fun b g h i ih l j k =>
    qaa (ih (b::l) (lor j b.s1) (lor k b.s0)) true (let tt:=lor a.tt b.tt;
      qaa (o a b j g k h f l i tt) false (ble tt ls)))
   p [] d e
 let t (a:J) (f:W J) (p:e6) (d e:ℕ):ac :=
  e6.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>false)
   (fun b g h i ih l j k =>
    qaa (qaa (ih (b::l) (lor j b.s1) (lor k b.s0)) true (o a b j g k h f l i (lor a.tt b.tt))) true (qaa
      (let tt:=land a.tt b.tt;
       qaa (n a b j g k h f l i tt) false (ble tt ls))
      false (ble b.tt ls)))
   p [] d e
 qaa
  (e6.rec (motive:=fun _=>ac) false
   (fun a _ _ m _ =>
    qaa
     (e6.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>false)
      (fun a _ _ m ih f d e =>
       qaa (ih (a::f) (lor d a.s1) (lor e a.s0)) true (qaa
         (qaa
          (v a f m d e) (u a f m d e) (ble a.tt ls))
         (q a f m d e)
         (beq a.tt ls)))
      l2 [] 0 0)
     (qaa (e6.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>false)
       (fun a2 _ _ r ih f d e =>
        qaa (ih (a2::f) (lor d a2.s1) (lor e a2.s0)) true (qaa
          (t a2 f r d e) (s a2 f r d e) (ble a2.tt ls)))
       m [a] a.s1 a.s0) true (q a [] m 0 0))
     (beq a.tt ls))
   l2)
  (e6.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>false)
   (fun a _ _ m ih f d e =>
    qaa (ih (a::f) (lor d a.s1) (lor e a.s0)) true (q a f m d e))
   l2 [] 0 0)
  (beq ls 0)
def y7 (ls:ℕ)
  (k l:J->ac->J->ac->ℕ->ℕ->W J->W J->d5->ℕ->ac)
  (l1:d5):ac :=
 let n (a:J) (ka:ac) (e:W J) (m:d5) (d:ℕ):ac :=
  d5.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
   (fun b kb f g ih i h =>
    qaa (qaa (ih (b::i) (lor h b.s1)) true (l a ka b kb h f e i g (lor a.tt b.tt))) true (k a ka b kb h f e i g (land a.tt b.tt)))
   m [] d
 let r (a:J) (ka:ac) (e:W J) (m:d5) (d:ℕ):ac :=
  d5.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
   (fun b kb f g ih i h =>
    qaa (ih (b::i) (lor h b.s1)) true (qaa
      (let tt:=lor a.tt b.tt;
       qaa (l a ka b kb h f e i g tt) false (ble tt ls))
      (qaa (l a ka b kb h f e i g (lor a.tt b.tt)) true (k a ka b kb h f e i g (land a.tt b.tt)))
      (beq b.tt ls)))
   m [] d
 let s (a:J) (ka:ac) (e:W J) (m:d5) (d:ℕ):ac :=
  d5.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
   (fun b kb f g ih i h =>
    qaa (qaa (ih (b::i) (lor h b.s1)) true (l a ka b kb h f e i g (lor a.tt b.tt))) true (qaa
      (qaa
       (let tt:=land a.tt b.tt;
        qaa (k a ka b kb h f e i g tt) false (ble tt ls))
       false (ble b.tt ls))
      (k a ka b kb h f e i g (land a.tt b.tt))
      (beq b.tt ls)))
   m [] d
 let p (a:J) (ka:ac) (e:W J) (m:d5) (d:ℕ):ac :=
  d5.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
   (fun b kb f g ih i h =>
    qaa (ih (b::i) (lor h b.s1)) true (let tt:=lor a.tt b.tt;
      qaa (l a ka b kb h f e i g tt) false (ble tt ls)))
   m [] d
 let q (a:J) (ka:ac) (e:W J) (m:d5) (d:ℕ):ac :=
  d5.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
   (fun b kb f g ih i h =>
    qaa (qaa (ih (b::i) (lor h b.s1)) true (l a ka b kb h f e i g (lor a.tt b.tt))) true (qaa
      (let tt:=land a.tt b.tt;
       qaa (k a ka b kb h f e i g tt) false (ble tt ls))
      false (ble b.tt ls)))
   m [] d
 qaa
  (d5.rec (motive:=fun _=>ac) false
   (fun a ka _ j _ =>
    qaa
     (d5.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
      (fun a ka _ j ih e d =>
       qaa (ih (a::e) (lor d a.s1)) true (qaa
         (qaa
          (s a ka e j d) (r a ka e j d) (ble a.tt ls))
         (n a ka e j d)
         (beq a.tt ls)))
      l1 [] 0)
     (qaa (d5.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
       (fun a2 ka2 _ o ih e d =>
        qaa (ih (a2::e) (lor d a2.s1)) true (qaa
          (q a2 ka2 e o d) (p a2 ka2 e o d) (ble a2.tt ls)))
       j [a] a.s1) true (n a ka [] j 0))
     (beq a.tt ls))
   l1)
  (d5.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
   (fun a ka _ j ih e d =>
    qaa (ih (a::e) (lor d a.s1)) true (n a ka e j d))
   l1 [] 0)
  (beq ls 0)
def O7 (d:ℕ) (k:ℕ->ℕ->W J->ac) (ws:W J) (a b:J) (n o:W J) (j:d5) (tt g:ℕ):ac:=qaa false (let f:=land a.lo b.lo;let i:=land a.hi b.hi;let e:=xor f i;let h:=land f e;let l:=xor e h;j3 d tt f i h e l a b fun nw=>i5 o (l9 j) fun m=>i5 n m fun r=>qac (motive:=fun _=>ac) false (fun g _=>k nw.tt g (nw::r)) (add g 1)) (n7 tt ws)
def P0 (l d:ℕ) (k:ℕ->ℕ->W J->ac) (ws:W J) (a b:J) (o p:W J) (j:d5) (tt g:ℕ):ac:=qaa false (let f:=lor a.lo b.lo;let i:=lor a.hi b.hi;let e:=xor f i;let h:=land f e;let n:=xor e h;j4 d tt f i h e n a b fun nw=>i5 p (l9 j) fun m=>i5 o m fun r=>qac (motive:=fun _=>ac) false (fun g _=>k nw.tt g (nw::r)) (add g 1)) (n8 l tt ws)
def G6 (s f e:ℕ) (p:ℕ->ℕ->W J->ac) (ws:W J) (a b d:J) (j:ℕ) (o q:W J) (k:d5) (tt u n t g:ℕ):ac:=let i:=sub u d.c;qaa false (let h:=land n g;let l:=xor g h;qaa false (qaa false (qaa false (j3 e tt n t h g l a b fun nw=>i5 q (l9 k) fun m=>i5 o m fun r=>qac (motive:=fun _=>ac) false (fun i _=>p nw.tt i (nw::d::r)) (add i 1)) (n7 tt ws)) (V1 s h g l d o q k)) (E1 s j h l d.s0 d.a0)) (beq (land i f) f)
def G7 (t s f e:ℕ) (p:ℕ->ℕ->W J->ac) (ws:W J) (a b d:J) (j:ℕ) (o q:W J) (k:d5) (tt v n u g:ℕ):ac:=let i:=sub v d.c;qaa false (let h:=land n g;let l:=xor g h;qaa false (qaa false (qaa false (j4 e tt n u h g l a b fun nw=>i5 q (l9 k) fun m=>i5 o m fun r=>qac (motive:=fun _=>ac) false (fun i _=>p nw.tt i (nw::d::r)) (add i 1)) (n8 t tt ws)) (V1 s h g l d o q k)) (E1 s j h l d.s0 d.a0)) (beq (land i f) f)
def Dm (l f e:ℕ) (k:ℕ->ℕ->W J->ac) (ws:W J) (a b:J) (q s:W J) (j:d5) (tt p i n g:ℕ):ac:=let d:=sub (sub p a.c) b.c;qaa false (let h:=land i g;qaa false (qaa false (let o:=xor g h;j3 e tt i n h g o a b fun nw=>i5 s (l9 j) fun m=>i5 q m fun r=>qac (motive:=fun _=>ac) false (fun d _=>k nw.tt d (nw::a::b::r)) (add d 1)) (n7 tt ws)) (beq (lor l h) l)) (beq (land d f) f)
def Dp (n l f e:ℕ) (k:ℕ->ℕ->W J->ac) (ws:W J) (a b:J) (s t:W J) (j:d5) (tt q i o g:ℕ):ac:=let d:=sub (sub q a.c) b.c;qaa false (let h:=land i g;qaa false (qaa false (let p:=xor g h;j4 e tt i o h g p a b fun nw=>i5 t (l9 j) fun m=>i5 s m fun r=>qac (motive:=fun _=>ac) false (fun d _=>k nw.tt d (nw::a::b::r)) (add d 1)) (n8 n tt ws)) (beq (lor l h) l)) (beq (land d f) f)
def I5 (m e d pz:ℕ) (i:ℕ->ℕ->W J->ac) (ws:W J) (a b:J) (k f:ℕ) (j l:W J) (h:d5) (tt:ℕ):ac:=qaa false (let g:=sub pz (lor (land a.a b.nc) (land b.a a.nc));qaa false (O7 d i ws a b j l h tt g) (beq (land g e) e)) (beq (lor (lor k f) (xor (land a.lo b.lo) (land a.hi b.hi))) m)
def I8 (j n e d pz:ℕ) (i:ℕ->ℕ->W J->ac) (ws:W J) (a b:J) (l f:ℕ) (k m:W J) (h:d5) (tt:ℕ):ac:=qaa false (let g:=sub pz (lor (land a.b b.nc) (land b.b a.nc));qaa false (P0 j d i ws a b k m h tt g) (beq (land g e) e)) (beq (lor (lor l f) (xor (lor a.lo b.lo) (lor a.hi b.hi))) n)
def W1 (l e d pz:ℕ) (j:ℕ->ℕ->W J->ac) (ws:W J) (a b g:J) (s p:ℕ) (q r:W J) (i:d5) (tt:ℕ):ac:=let k:=sub pz (lor (land a.a b.nc) (land b.a a.nc));qaa false (let n:=land a.lo b.lo;let o:=land a.hi b.hi;let m:=xor n o;let f:=lor s p;let h:=lor f m;qaa (qaa false (G6 l e d j ws a b g f q r i tt k n o m) (beq (lor h g.s1) l)) true (qaa false (O7 d j ws a b q r i tt k) (beq h l))) (beq (land k e) e)
def W2 (k m e d pz:ℕ) (j:ℕ->ℕ->W J->ac) (ws:W J) (a b g:J) (t q:ℕ) (r s:W J) (i:d5) (tt:ℕ):ac:=let l:=sub pz (lor (land a.b b.nc) (land b.b a.nc));qaa false (let o:=lor a.lo b.lo;let p:=lor a.hi b.hi;let n:=xor o p;let f:=lor t q;let h:=lor f n;qaa (qaa false (G7 k m e d j ws a b g f r s i tt l o p n) (beq (lor h g.s1) m)) true (qaa false (P0 k d j ws a b r s i tt l) (beq h m))) (beq (land l e) e)
def p6 (j e d pz:ℕ) (k:ac) (i:ℕ->ℕ->W J->ac) (ws:W J) (a:J) (ka:ac) (b:J) (kb:ac) (s r:ℕ) (p q:W J) (h:d5) (tt:ℕ):ac:=let l:=sub pz (lor (land a.a b.nc) (land b.a a.nc));qaa false (let n:=land a.lo b.lo;let o:=land a.hi b.hi;let m:=xor n o;let f:=lor s r;let g:=lor f m;qaa (qaa (qaa (qaa false (Dm j e d i ws a b p q h tt l n o m) k) true (qaa false (qaa false (G6 j e d i ws a b b f p q h tt l n o m) (beq (lor g b.s1) j)) kb)) true (qaa false (qaa false (G6 j e d i ws a b a f p q h tt l n o m) (beq (lor g a.s1) j)) ka)) true (qaa false (O7 d i ws a b p q h tt l) (beq g j))) (beq (land l e) e)
def p7 (j k e d pz:ℕ) (l:ac) (i:ℕ->ℕ->W J->ac) (ws:W J) (a:J) (ka:ac) (b:J) (kb:ac) (t s:ℕ) (q r:W J) (h:d5) (tt:ℕ):ac:=let m:=sub pz (lor (land a.b b.nc) (land b.b a.nc));qaa false (let o:=lor a.lo b.lo;let p:=lor a.hi b.hi;let n:=xor o p;let f:=lor t s;let g:=lor f n;qaa (qaa (qaa (qaa false (Dp j k e d i ws a b q r h tt m o p n) l) true (qaa false (qaa false (G7 j k e d i ws a b b f q r h tt m o p n) (beq (lor g b.s1) k)) kb)) true (qaa false (qaa false (G7 j k e d i ws a b a f q r h tt m o p n) (beq (lor g a.s1) k)) ka)) true (qaa false (P0 j d i ws a b q r h tt m) (beq g k))) (beq (land m e) e)
def Eb (l e d pz:ℕ) (h:ℕ->ℕ->W J->ac) (ws:W J)
  (a:J) (ka:ac) (b:J) (kb:ac) (j f:ℕ) (i k:W J) (g:d5) (tt:ℕ):ac :=
 qaa
  (qaa (I5 l e d pz h ws a b j f i k g tt)
       (W1 l e d pz h ws a b b j f i k g tt) kb)
  (qaa (W1 l e d pz h ws a b a j f i k g tt)
       (p6 l e d pz false h ws a true b true j f i k g tt) kb) ka
def Ef (i m e d pz:ℕ) (h:ℕ->ℕ->W J->ac) (ws:W J)
  (a:J) (ka:ac) (b:J) (kb:ac) (k f:ℕ) (j l:W J) (g:d5) (tt:ℕ):ac :=
 qaa
  (qaa (I8 i m e d pz h ws a b k f j l g tt)
       (W2 i m e d pz h ws a b b k f j l g tt) kb)
  (qaa (W2 i m e d pz h ws a b a k f j l g tt)
       (p7 i m e d pz false h ws a true b true k f j l g tt) kb) ka
def Dg (v s o k ls pz:ℕ) (r:ℕ->ℕ->W J->ac) (ws:W J) (l1:d5):ac :=
 let dA:=I5 s o k pz r ws
 let dO:=I8 v s o k pz r ws
 let m (a:J) (e:W J) (l:d5) (d:ℕ):ac :=
  d5.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
   (fun b _ f g ih i h =>
    qaa (qaa (ih (b::i) (lor h b.s1)) true (dO a b h f e i g (lor a.tt b.tt))) true (dA a b h f e i g (land a.tt b.tt)))
   l [] d
 let t (a:J) (e:W J) (l:d5) (d:ℕ):ac :=
  d5.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
   (fun b _ f g ih i h =>
    qaa (ih (b::i) (lor h b.s1)) true (qaa
      (let tt:=lor a.tt b.tt;
       qaa (dO a b h f e i g tt) false (ble tt ls))
      (qaa (dO a b h f e i g (lor a.tt b.tt)) true (dA a b h f e i g (land a.tt b.tt)))
      (beq b.tt ls)))
   l [] d
 let u (a:J) (e:W J) (l:d5) (d:ℕ):ac :=
  d5.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
   (fun b _ f g ih i h =>
    qaa (qaa (ih (b::i) (lor h b.s1)) true (dO a b h f e i g (lor a.tt b.tt))) true (qaa
      (qaa
       (let tt:=land a.tt b.tt;
        qaa (dA a b h f e i g tt) false (ble tt ls))
       false (ble b.tt ls))
      (dA a b h f e i g (land a.tt b.tt))
      (beq b.tt ls)))
   l [] d
 let p (a:J) (e:W J) (l:d5) (d:ℕ):ac :=
  d5.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
   (fun b _ f g ih i h =>
    qaa (ih (b::i) (lor h b.s1)) true (let tt:=lor a.tt b.tt;
      qaa (dO a b h f e i g tt) false (ble tt ls)))
   l [] d
 let q (a:J) (e:W J) (l:d5) (d:ℕ):ac :=
  d5.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
   (fun b _ f g ih i h =>
    qaa (qaa (ih (b::i) (lor h b.s1)) true (dO a b h f e i g (lor a.tt b.tt))) true (qaa
      (let tt:=land a.tt b.tt;
       qaa (dA a b h f e i g tt) false (ble tt ls))
      false (ble b.tt ls)))
   l [] d
 qaa
  (d5.rec (motive:=fun _=>ac) false
   (fun a _ _ j _ =>
    qaa
     (d5.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
      (fun a _ _ j ih e d =>
       qaa (ih (a::e) (lor d a.s1)) true (qaa
         (qaa
          (u a e j d) (t a e j d) (ble a.tt ls))
         (m a e j d)
         (beq a.tt ls)))
      l1 [] 0)
     (qaa (d5.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
       (fun a2 _ _ n ih e d =>
        qaa (ih (a2::e) (lor d a2.s1)) true (qaa
          (q a2 e n d) (p a2 e n d) (ble a2.tt ls)))
       j [a] a.s1) true (m a [] j 0))
     (beq a.tt ls))
   l1)
  (d5.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
   (fun a _ _ j ih e d =>
    qaa (ih (a::e) (lor d a.s1)) true (m a e j d))
   l1 [] 0)
  (beq ls 0)
def K0 (n m h e o ls pz:ℕ) (l:ℕ->ℕ->W J->ac) (ws:W J) (l1d:d5):ac :=
 qaa
  (let ck (w:J):=beq (land (sub pz w.c) h) h
   let drA:=I5 m h e pz l ws
   let drO:=I8 n m h e pz l ws
   let doA:=Eb m h e pz l ws
   let doO:=Ef n m h e pz l ws
   v8 ws 0 0 fun _ d =>
   Dy (xor m d) ws
    (Ed pz h ws fun _ p=>y7 ls doA doO p)
    (fun v1 =>
     y7 ls
      (fun a _ b _ j f i k g tt =>
       qaa (qaa (drA a b j f i k g tt) (doA a (ck a) b (ck b) j f i k g tt) (beq b.tt v1))
        (doA a (ck a) b (ck b) j f i k g tt) (beq a.tt v1))
      (fun a _ b _ j f i k g tt =>
       qaa (qaa (drO a b j f i k g tt) (doO a (ck a) b (ck b) j f i k g tt) (beq b.tt v1))
        (doO a (ck a) b (ck b) j f i k g tt) (beq a.tt v1))
      l1d)
    (fun v1 v2 =>
     y7 ls
      (fun a _ b _ j f i k g tt =>
       qaa (drA a b j f i k g tt)
        (qaa (drA a b j f i k g tt) (doA a (ck a) b (ck b) j f i k g tt) (beq b.tt v2))
        (beq a.tt v1))
      (fun a _ b _ j f i k g tt =>
       qaa (drO a b j f i k g tt)
        (qaa (drO a b j f i k g tt) (doO a (ck a) b (ck b) j f i k g tt) (beq b.tt v2))
        (beq a.tt v1))
      l1d)
    (Dg n m h e ls pz l ws l1d))
  (Ed pz h ws fun _ p =>
   y7 ls (p6 m h e pz true l ws) (p7 n m h e pz true l ws) p)
  (beq o m)
def N6 (j g e pz:ℕ) (s:ℕ->ℕ->W J->ac) (ws:W J)
  (a b:J) (u p:ℕ) (q t:W J) (k:d5) (tt:ℕ):ac :=
 let l:=land a.lo b.lo
 let o:=land a.hi b.hi
 let f:=xor l o
 let d:=lor u p
 qaa false
  (let i:=sub pz (lor (land a.a b.nc) (land b.a a.nc))
   qaa false
    (let h:=land l f
    let n:=xor f h
    qaa false
     (qaa false
      (qaa false
       (j3 e tt l o h f n a b fun nw =>
        i5 t (l9 k) fun m=>i5 q m fun r =>
         qac (motive:=fun _=>ac) false (fun i _=>s nw.tt i (nw::r)) (add i 1))
       (n7 tt ws))
      (V0 j h f n q t k))
     (qaa (beq (lor d n) j) true (beq (lor d h) j)))
    (beq (land i g) g))
  (beq (lor d f) j)
def N8 (u j g e pz:ℕ) (s:ℕ->ℕ->W J->ac) (ws:W J)
  (a b:J) (v p:ℕ) (q t:W J) (k:d5) (tt:ℕ):ac :=
 let l:=lor a.lo b.lo
 let o:=lor a.hi b.hi
 let f:=xor l o
 let d:=lor v p
 qaa false
  (let i:=sub pz (lor (land a.b b.nc) (land b.b a.nc))
   qaa false
    (let h:=land l f
    let n:=xor f h
    qaa false
     (qaa false
      (qaa false
       (j4 e tt l o h f n a b fun nw =>
        i5 t (l9 k) fun m=>i5 q m fun r =>
         qac (motive:=fun _=>ac) false (fun i _=>s nw.tt i (nw::r)) (add i 1))
       (n8 u tt ws))
      (V0 j h f n q t k))
     (qaa (beq (lor d n) j) true (beq (lor d h) j)))
    (beq (land i g) g))
  (beq (lor d f) j)
def Dw (zc s d g ls pz:ℕ) (v:ℕ->ℕ->W J->ac) (ws:W J) (l2:e6):ac :=
 let bOneG (z0:ac) (a b:J) (t l u n:ℕ) (o p:W J) (f:e6) (tt e x z1:ℕ):ac :=
  let i:=xor x z1
  let j:=land x i
  let w:=lor (lor u n) j
  let z2 (q:ℕ) (k:J->W J->ac):ac :=
   qaa false
    (qaa
     (j3 g tt x z1 j i q a b fun nw=>i5 p (m3 f) fun m=>i5 o m fun r=>k nw r)
     (j4 g tt x z1 j i q a b fun nw=>i5 p (m3 f) fun m=>i5 o m fun r=>k nw r)
     z0)
    (qaa (n7 tt ws) (n8 zc tt ws) z0)
  qaa
   (qaa
    (qaa false
     (let y:=sub e b.c
      qaa false (z2 (xor i j) fun nw r=>qac (motive:=fun _=>ac) false (fun y _=>v nw.tt y (nw::b::r)) (add y 1)) (beq (land y d) d))
     (beq (lor w b.s0) s))
    true
    (qaa false
     (let z:=sub e a.c
      qaa false (z2 (xor i j) fun nw r=>qac (motive:=fun _=>ac) false (fun z _=>v nw.tt z (nw::a::r)) (add z 1)) (beq (land z d) d))
     (beq (lor w a.s0) s)))
   true
   (let h:=lor t l
    qaa false
     (let q:=xor i j
     qaa false
      (qaa false
       (z2 q fun nw r=>qac (motive:=fun _=>ac) false (fun e _=>v nw.tt e (nw::r)) (add e 1))
       (Dd s j i q o p f))
      (qaa (beq (lor h q) s) true (beq (lor h j) s)))
     (beq (lor h i) s))
 let za (a b:J) (t l u n:ℕ) (o p:W J) (f:e6) (tt:ℕ):ac :=
  let e:=sub pz (lor (land a.a b.nc) (land b.a a.nc))
  qaa false (bOneG false a b t l u n o p f tt e (land a.lo b.lo) (land a.hi b.hi)) (beq (land e d) d)
 let zb (a b:J) (t l u n:ℕ) (o p:W J) (f:e6) (tt:ℕ):ac :=
  let e:=sub pz (lor (land a.b b.nc) (land b.b a.nc))
  qaa false (bOneG true a b t l u n o p f tt e (lor a.lo b.lo) (lor a.hi b.hi)) (beq (land e d) d)
 D6 ls za zb l2
def P5 (i h e d g ls pz:ℕ) (f:ℕ->ℕ->W J->ac) (ws:W J) (j:d5):ac :=
 qaa
  (y7 ls (fun a _ b _=>N6 h e d pz f ws a b)
          (fun a _ b _=>N8 i h e d pz f ws a b) j)
  (Ei ws fun _ l2=>Dw i h e d ls pz f ws l2)
  (beq g h)
def P6 (zb v d g ls pz:ℕ) (z:ac) (j:ℕ->ℕ->W J->ac) (ws:W J) (l2:e6):ac :=
 let bOneG (w:ac) (a b:J) (t i:ℕ) (o p:W J) (f:e6) (tt e h l:ℕ):ac :=
  let q:=xor h l;
  let n:=lor (lor t i) q;
   let u (k:J->W J->ac):ac :=
    qaa false
     (let x:=land h q;
      let z0:=xor q x;
       qaa
        (j3 g tt h l x q z0 a b fun nw =>
         i5 p (m3 f) fun m=>i5 o m fun r=>k nw r)
        (j4 g tt h l x q z0 a b fun nw =>
         i5 p (m3 f) fun m=>i5 o m fun r=>k nw r)
        w)
     (qaa (n7 tt ws) (n8 zb tt ws) w)
   qaa (qaa (qaa (let s:=sub (sub e a.c) b.c;
     qaa false
      (u fun nw r =>
       qaa
        (j tt s (nw::a::b::r))
        (qaa false (j tt s (nw::a::b::r)) (m1 v (nw::a::b::r)))
        z)
      (beq (land s d) d)) true (qaa false
     (let z1:=sub e b.c;
      qaa false (u fun nw r=>j tt z1 (nw::b::r)) (beq (land z1 d) d))
     (beq (lor n b.s1) v))) true (qaa false
     (let z2:=sub e a.c;
      qaa false (u fun nw r=>j tt z2 (nw::a::r)) (beq (land z2 d) d))
     (beq (lor n a.s1) v))) true (qaa false (u fun nw r=>j tt e (nw::r)) (beq n v))
 let y (a b:J) (t i _ _:ℕ) (o p:W J) (f:e6) (tt:ℕ):ac :=
  let e:=sub pz (lor (land a.a b.nc) (land b.a a.nc));
   qaa false
    (let h:=land a.lo b.lo;let l:=land a.hi b.hi;
     bOneG false a b t i o p f tt e h l)
    (beq (land e d) d)
 let za (a b:J) (t i _ _:ℕ) (o p:W J) (f:e6) (tt:ℕ):ac :=
  let e:=sub pz (lor (land a.b b.nc) (land b.b a.nc));
   qaa false
    (let h:=lor a.lo b.lo;let l:=lor a.hi b.hi;
     bOneG true a b t i o p f tt e h l)
    (beq (land e d) d)
 D6 ls y za l2
def X7 (j i k g e nk:ℕ) (f:ℕ->ℕ->W J->ac) (ls pz:ℕ) (ws:W J):ac:=let sz:=h7 ws;let d:=succ nk;qaa (qaa false (Y6 ws fun h l0=>qaa false (qaa (X3 j k g e d sz ls pz f ws l0 [] 0) (O3 j k g e ls pz f ws l0 [] 0) (beq sz (succ d))) (beq h k)) (ble sz (succ d))) true (x5 i ws)
def Y2 (h l j g f nk:ℕ) (i k:ℕ->ℕ->W J->ac) (ls pz:ℕ) (ws:W J):ac:=let sz:=h7 ws;let e:=succ nk;qaa (qaa false (qaa (qaa (qaa (Ei ws fun d l2=>qaa (G8 h j g d ls pz true i ws ws []) true (P6 h j g f ls pz (beq (succ (succ sz)) e) k ws l2)) (Ds ws fun d l1d=>qaa (G8 h j g d ls pz true i ws ws []) true (K0 h j g f d ls pz k ws l1d)) (beq (succ sz) e)) (Ds ws fun d m=>qaa (G8 h j g d ls pz false i ws ws []) true (P5 h j g f d ls pz k ws m)) (beq sz e)) (Y6 ws fun d l0=>qaa false (O3 h j g f ls pz i ws l0 [] 0) (beq d j)) (beq sz (succ e))) (ble sz (succ e))) true (x5 l ws)
def y6 (h d f i g:ℕ):ℕ->(ℕ->ℕ->W J->ac)×(ℕ->ℕ->W J->ac):=let e:=qab g 5;qac (motive:=fun _=>(ℕ->ℕ->W J->ac)×(ℕ->ℕ->W J->ac)) (fun _ _ ws=>x5 d ws,fun _ _ ws=>x5 d ws) (fun k ih=>qac (motive:=fun _=>(ℕ->ℕ->W J->ac)×(ℕ->ℕ->W J->ac)) (fun _ _ ws=>x6 false d f ws,fun _ _ ws=>x6 true d f ws) (fun k1 _=>qac (motive:=fun _=>(ℕ->ℕ->W J->ac)×(ℕ->ℕ->W J->ac)) (fun _ _ ws=>B5 false h d f ws,fun _ _ ws=>B5 true h d f ws) (fun k2 _=>Prod.rec (motive:=fun _=>(ℕ->ℕ->W J->ac)×(ℕ->ℕ->W J->ac)) (fun ih0 ih1=>(X7 h d i g e (succ (succ k2)) ih0,Y2 h d i g e (succ (succ k2)) ih0 ih1)) ih) k1) k)
def l7 (g d e h f:ℕ) (k:ℕ) (nb:ac) (ls pz:ℕ) (ws:W J):ac:=if nb then (y6 g d e h f k).2 ls pz ws else (y6 g d e h f k).1 ls pz ws
lemma V9 (f e g h d k:ℕ) :
  y6 f e g h d (k+3) =
   (X7 f e h d (qab d 5) (k+2)
    (y6 f e g h d (k+2)).1,
    Y2 f e h d (qab d 5) (k+2)
    (y6 f e g h d (k+2)).1
    (y6 f e g h d (k+2)).2):=by
 rfl
def D9 (d:ℕ) (chkT chkS:ac) (ls pz:ℕ) (c:W J):W g7:=if chkT then (if beq (d0 false c) d then [⟨ls,pz,c⟩] else []) else if chkS then (if m1 d c then [⟨ls,pz,c⟩] else []) else [⟨ls,pz,c⟩]
def k8 (v g f:ℕ) (d:ac) (e sz ls pz:ℕ) (ws:W J)
  (a b:J) (sa sb pmCut:ℕ) (r u:W J) (h:ac):W g7 :=
 let tt:=if h then lor a.tt b.tt else land a.tt b.tt
 if !i2 ls a.tt b.tt tt then [] else
 let l:=if h then sub pz (lor (land a.b b.nc) (land b.b a.nc))
       else sub pz (lor (land a.a b.nc) (land b.a a.nc))
 if !beq (land l f) f then [] else
 if !(if h then n8 v tt ws else n7 tt ws) then [] else
 let x:=if h then land a.a b.a else lor a.a b.a
 let y:=if h then lor a.b b.b else land a.b b.b
 let zc:=lor x y
 let k:=qab f 5
 let znc:=xor k zc
 let p:=if h then lor a.lo b.lo else land a.lo b.lo
 let q:=if h then lor a.hi b.hi else land a.hi b.hi
 let m:=xor p q
 let j:=land p m
 let n:=xor m j
 let nw:J:=⟨tt,p,q,j,m,n,x,y,zc,znc⟩
 let other:=lor pmCut (d0 d u)
 let i:=lor other (if d then m else j)
 (if ble (sub sz 1) e&&beq i g &&
   (!(d&&beq sz e)||(beq (lor other j) g||beq (lor other n) g))
  then D9 g false (d&&beq sz e) tt l (nw::r) else []) ++
 (let t:=sub l a.c
  if ble sz e&&beq (land t f) f &&
   ((d&&beq sz e)||beq (lor i sa) g) &&
   (!(d&&beq (succ sz) e)||E1 g other j n a.s0 a.a0)
  then D9 g (d&&beq sz e) (d&&beq (succ sz) e) tt t (nw::a::r) else []) ++
 (let s:=sub l b.c
  if ble sz e&&beq (land s f) f &&
   ((d&&beq sz e)||beq (lor i sb) g) &&
   (!(d&&beq (succ sz) e)||E1 g other j n b.s0 b.a0)
  then D9 g (d&&beq sz e) (d&&beq (succ sz) e) tt s (nw::b::r) else []) ++
 (let o:=sub (sub l a.c) b.c
  if ble (succ sz) e&&beq (land o f) f
  then D9 g (d&&beq (succ sz) e) (d&&beq (succ (succ sz)) e) tt o (nw::a::b::r) else [])
def l4 (h i f:ℕ) (d:ac) (e sz ls pz:ℕ) (ws:W J) (a:J) (sa:ℕ) (j:W J) :
  W J->W J->ℕ->W g7
 | [],_,_=>[]
 | b::g,k,pmCut =>
  let sb:=e7 d b
  let r:=e5 j k g
  k8 h i f d e sz ls pz ws a b sa sb pmCut r g false ++
  k8 h i f d e sz ls pz ws a b sa sb pmCut r g true ++
  l4 h i f d e sz ls pz ws a sa j g (b::k) (lor pmCut sb)
def i4 (g i f:ℕ) (d:ac) (e sz ls pz:ℕ) (ws:W J):W J->W J->ℕ->W g7
 | [],_,_=>[]
 | a::rest,h,preCut =>
  let sa:=e7 d a
  l4 g i f d e sz ls pz ws a sa h rest [] preCut ++
  i4 g i f d e sz ls pz ws rest (a::h) (lor preCut sa)
def J3 (h g d:ℕ) (e sz ls pz:ℕ) (ws:W J) (a:J) (f:ℕ) (r k:W J):W g7 :=
 let tt:=xor h a.tt
 if !E0 ls a.tt tt then [] else
 let i:=sub pz a.c
 if !beq (land i d) d then [] else
 if !v9 h tt ws then [] else
 let l:=xor g a.lo
 let m:=xor g a.hi
 let nw:J:=⟨tt,l,m,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩
 let baseZ0:=lor (lor f (d0 false k)) a.a0
 (if ble sz e&&beq baseZ0 g then [⟨tt,i,nw::r⟩] else []) ++
 (let j:=sub i a.c
  if ble (succ sz) e&&beq (land j d) d&&beq (lor baseZ0 a.s0) g
  then [⟨tt,j,nw::a::r⟩] else [])
def x7 (g i f:ℕ) (e sz ls pz:ℕ) (ws:W J):W J->W J->ℕ->W g7
 | [],_,_=>[]
 | a::post,h,d =>
  J3 g i f e sz ls pz ws a d (h.reverse++post) post ++
  x7 g i f e sz ls pz ws post (a::h) (lor d a.s0)
def u6 (f g e nk:ℕ) (p:ac×g7):W (ac×g7) :=
 let sz:=h7 p.2.ws
 let d:=succ nk
 if !p.1||beq sz (succ d) then
  if beq (d0 false p.2.ws) g then
   (i4 f g e false d sz p.2.ls p.2.pz p.2.ws p.2.ws [] 0).map (fun s=>(false,s))
  else []
 else
  (i4 f g e true d sz p.2.ls p.2.pz p.2.ws p.2.ws [] 0).map (fun s=>(true,s)) ++
  (x7 f g e d sz p.2.ls p.2.pz p.2.ws p.2.ws [] 0).map (fun s=>(false,s))
lemma m6 {α:Type} (c:ac) (l:W α) (f:α->ac) :
  (if c=true then l else []).any f=(c&&l.any f):=by
 cases c<;>simp
lemma m7 (d:ℕ) (chkT chkS:ac) (ls pz:ℕ) (c:W J) (f:g7->ac) :
  (D9 d chkT chkS ls pz c).any f =
   if chkT then (beq (d0 false c) d&&f ⟨ls,pz,c⟩)
   else if chkS then (m1 d c&&f ⟨ls,pz,c⟩)
   else f ⟨ls,pz,c⟩:=by
 unfold D9;cases chkT<;>cases chkS<;>cases beq (d0 false c) d<;>cases m1 d c<;>simp
lemma V2 (nw a b:J) (e f d:W J) :
  d0 false (nw::a::b::e5 e f d) =
   lor (b8 (e.reverse++a::(f.reverse++b::d))) nw.s0:=by
 simp only[e5,m8,o7,D1,Di,e7,i7];apply aw;intro r;simp only[au]
 cases nw.s0.testBit r<;>cases a.s0.testBit r<;>cases b.s0.testBit r <;>
 cases (d0 false e).testBit r<;>cases (d0 false f).testBit r<;>cases (d0 false d).testBit r<;>rfl
lemma C9 (nw a:J) (e f d:W J) :
  d0 false (nw::a::e5 e f d) =
   lor (lor (lor (lor (b8 e) (b8 f)) (b8 d)) nw.s0) a.s0:=by
 simp only[e5,m8,o7,D1,Di,e7,i7];apply aw;intro r;simp only[au]
 cases nw.s0.testBit r<;>cases a.s0.testBit r <;>
 cases (d0 false e).testBit r<;>cases (d0 false f).testBit r<;>cases (d0 false d).testBit r<;>rfl
lemma dL (o l e d ls pz:ℕ) (j:ℕ->ℕ->W J->ac)
  (ws:W J) (a b:J) (k:ℕ) (m n f:W J) :
  (qaa false
   (N9 l e (qab e 5) pz j ws a b k (b8 f) m n (t5 f) (land a.tt b.tt))
   (i2 ls a.tt b.tt (land a.tt b.tt))) =
  (k8 o l e false d (succ d) ls pz ws a b a.s0 b.s0 k (e5 m n f) f false).any
   (fun s=>j s.ls s.pz s.ws):=by
 unfold N9 j3 k8 e5;simp only[g6,l5,Cz,m8,al,ae,↓reduceIte];have hble0:ble (sub (succ d) 1) d=true:=ble_eq.mpr (by change d.succ - 1<=d;omega)
 have i:ble (succ d) d=false:=by
  cases h:ble (succ d) d
  . rfl
  . have:=ble_eq.mp h;omega
 have g:ble (succ (succ d)) d=false:=by
  cases h:ble (succ (succ d)) d
  . rfl
  . have:=ble_eq.mp h;omega
 cases i2 ls a.tt b.tt (land a.tt b.tt)
 . simp
 . simp only[↓reduceIte,ai,ae]
   cases beq (lor (lor k (d0 false f)) (land (land a.lo b.lo) (xor (land a.lo b.lo) (land a.hi b.hi)))) l
   . cases beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) e) e <;>
     cases n7 (land a.tt b.tt) ws<;>simp[i,g]
   . simp only[↓reduceIte]
     cases beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) e) e
     . simp
     . simp only[↓reduceIte,ai,ae]
       cases n7 (land a.tt b.tt) ws<;>simp[i,g,m7]
lemma dT (g m e d ls pz:ℕ) (k:ℕ->ℕ->W J->ac)
  (ws:W J) (a b:J) (l:ℕ) (n o f:W J) :
  (qaa false
   (O2 g m e (qab e 5) pz k ws a b l (b8 f) n o (t5 f) (lor a.tt b.tt))
   (i2 ls a.tt b.tt (lor a.tt b.tt))) =
  (k8 g m e false d (succ d) ls pz ws a b a.s0 b.s0 l (e5 n o f) f true).any
   (fun s=>k s.ls s.pz s.ws):=by
 unfold O2 j4 k8 e5;simp only[g6,l5,Cz,m8,al,ae,↓reduceIte];have hble0:ble (sub (succ d) 1) d=true:=ble_eq.mpr (by change d.succ - 1<=d;omega)
 have j:ble (succ d) d=false:=by
  cases h:ble (succ d) d
  . rfl
  . have:=ble_eq.mp h;omega
 have i:ble (succ (succ d)) d=false:=by
  cases h:ble (succ (succ d)) d
  . rfl
  . have:=ble_eq.mp h;omega
 cases i2 ls a.tt b.tt (lor a.tt b.tt)
 . simp
 . simp only[↓reduceIte,ai,ae]
   cases beq (lor (lor l (d0 false f)) (land (lor a.lo b.lo) (xor (lor a.lo b.lo) (lor a.hi b.hi)))) m
   . cases beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) e) e <;>
     cases n8 g (lor a.tt b.tt) ws<;>simp[j,i]
   . simp only[↓reduceIte]
     cases beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) e) e
     . simp
     . simp only[↓reduceIte,ai,ae]
       cases n8 g (lor a.tt b.tt) ws<;>simp[j,i,m7]
lemma W3 (i l d e ls pz:ℕ) (f:ℕ->ℕ->W J->ac) (ws:W J) :
  ∀ m g n,
   O3 i l d (qab d 5) ls pz f ws (t5 m) g n =
    (i4 i l d false e (succ e) ls pz ws m g n).any (fun s=>f s.ls s.pz s.ws):=by
 have o:∀ a g m k j,
   o5.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
    (fun b p h ih2 k j =>
     qaa (qaa (ih2 (b::k) (lor j b.s0)) true (h9 (lor a.tt b.tt) fun tt=>qaa false (O2 i l d (qab d 5) pz f ws a b j p g k h tt) (i2 ls a.tt b.tt tt))) true (h9 (land a.tt b.tt) fun tt=>qaa false (N9 l d (qab d 5) pz f ws a b j p g k h tt) (i2 ls a.tt b.tt tt)))
    (t5 m) k j =
   (l4 i l d false e (succ e) ls pz ws a a.s0 g m k j).any (fun s=>f s.ls s.pz s.ws):=by
  intro a g m;induction m with
  | nil=>intro _ _;rfl
  | cons b h ih =>
   intro k j;change qaa (motive:=fun _=>ac) (qaa (motive:=fun _=>ac) _ true (h9 (lor a.tt b.tt) fun tt=>qaa false (O2 i l d (qab d 5) pz f ws a b j (b8 h) g k (t5 h) tt) (i2 ls a.tt b.tt tt))) true (h9 (land a.tt b.tt) fun tt=>qaa false (N9 l d (qab d 5) pz f ws a b j (b8 h) g k (t5 h) tt) (i2 ls a.tt b.tt tt))=_;rw[e9,e9,ih];simp only[l4,e7,aq];rw[Bool.or_assoc];congr 1
   . rw[f5];simpa only[e5,bd] using dL i l d e ls pz f ws a b j g k h
   . congr 1;rw[f5];simpa only[e5,bd] using dT i l d e ls pz f ws a b j g k h
 intro m;induction m with
 | nil=>intro _ _;rfl
 | cons a q ih =>
  intro g n
  conv_lhs=>unfold O3
  change qaa (motive:=fun _=>ac) (O3 i l d (qab d 5) ls pz f ws (t5 q) (a::g) (lor n a.s0)) true _=_;rw[e9,ih];simp only[i4,e7,aq];congr 1;exact o a g q [] n
lemma Iy (h o d e sz ls pz:ℕ) (l:ℕ->ℕ->W J->ac) (ws:W J)
  (y:sz<=e) :
  ∀ r i n,
   X3 h o d (qab d 5) e sz ls pz l ws (t5 r) i n =
    (i4 h o d false e sz ls pz ws r i n).any (fun s=>l s.ls s.pz s.ws):=by
 have x:ble (sub sz 1) e=true:=ble_eq.mpr (by change sz - 1<=e;omega);have w:ble sz e=true:=ble_eq.mpr y
 have v:∀ (g:ac) (a b:J) (j:ℕ) (i k f:W J),
   (qaa false
    (h9 (sub pz (if g then lor (land a.b b.nc) (land b.b a.nc) else lor (land a.a b.nc) (land b.a a.nc))) fun m =>
     qaa false
      (h9 (if g then lor a.lo b.lo else land a.lo b.lo) fun p =>
       h9 (if g then lor a.hi b.hi else land a.hi b.hi) fun q =>
        J4 h o d (qab d 5) e sz pz l ws g a b j (b8 f) i k (t5 f)
         (if g then lor a.tt b.tt else land a.tt b.tt) m p q)
      (beq (land m d) d))
    (i2 ls a.tt b.tt (if g then lor a.tt b.tt else land a.tt b.tt))) =
   (k8 h o d false e sz ls pz ws a b a.s0 b.s0 j (e5 i k f) f g).any (fun s=>l s.ls s.pz s.ws):=by
  intro g a b j i k f;unfold J4 j3 j4 k8 e5
  simp only[f5,g6,D8,l5,Cz,m8,x,w,
   al,ak,aj,an,ao,ap]
  cases g<;>simp only[↓reduceIte,ae]
  . cases i2 ls a.tt b.tt (land a.tt b.tt)
    . simp
    . simp only[↓reduceIte,ai,ae]
      cases beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) d) d
      . simp
      . simp only[↓reduceIte,ai,ae]
        cases n7 (land a.tt b.tt) ws
        . simp
        . simp only[↓reduceIte,ai,ae,aq,m6,m7,Bool.or_assoc];have hd:∀ (b1 c:ac),(if b1=true then c else false)=(b1&&c):=by intro b1 c;cases b1<;>simp
          simp only[hd,qay];congr 1;congr 1
          . rw[qaw]
          . congr 1
            . rw[qaw]
  . cases i2 ls a.tt b.tt (lor a.tt b.tt)
    . simp
    . simp only[↓reduceIte,ai,ae]
      cases beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) d) d
      . simp
      . simp only[↓reduceIte,ai,ae]
        cases n8 h (lor a.tt b.tt) ws
        . simp
        . simp only[↓reduceIte,ai,ae,aq,m6,m7,Bool.or_assoc];have hd:∀ (b1 c:ac),(if b1=true then c else false)=(b1&&c):=by intro b1 c;cases b1<;>simp
          simp only[hd,qay];congr 1;congr 1
          . rw[qaw]
          . congr 1
            . rw[qaw]
 intro r;induction r with
 | nil=>intro _ _;rfl
 | cons a u ih =>
  intro i n
  conv_lhs=>unfold X3
  change qaa (motive:=fun _=>ac) (X3 h o d (qab d 5) e sz ls pz l ws (t5 u) (a::i) (lor n a.s0)) true _=_;rw[e9,ih];simp only[i4,e7,aq];congr 1;clear ih
  have z:∀ rem2 k j,
    o5.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
     (fun b t f ih2 k j =>
      qaa (qaa (ih2 (b::k) (lor j b.s0)) true (h9 (lor a.tt b.tt) fun tt =>
        qaa false
         (h9 (sub pz (lor (land a.b b.nc) (land b.b a.nc))) fun m =>
          qaa false
           (h9 (lor a.lo b.lo) fun p=>h9 (lor a.hi b.hi) fun q =>
            J4 h o d (qab d 5) e sz pz l ws true a b j t i k f tt m p q)
           (beq (land m d) d))
         (i2 ls a.tt b.tt tt))) true (h9 (land a.tt b.tt) fun tt =>
        qaa false
         (h9 (sub pz (lor (land a.a b.nc) (land b.a a.nc))) fun m =>
          qaa false
           (h9 (land a.lo b.lo) fun p=>h9 (land a.hi b.hi) fun q =>
            J4 h o d (qab d 5) e sz pz l ws false a b j t i k f tt m p q)
           (beq (land m d) d))
         (i2 ls a.tt b.tt tt)))
     (t5 rem2) k j =
    (l4 h o d false e sz ls pz ws a a.s0 i rem2 k j).any (fun s=>l s.ls s.pz s.ws):=by
   intro rem2;induction rem2 with
   | nil=>intro _ _;rfl
   | cons b f ih2 =>
    intro k j;change qaa (motive:=fun _=>ac) (qaa (motive:=fun _=>ac) _ true (h9 (lor a.tt b.tt) _)) true (h9 (land a.tt b.tt) _)=_;rw[e9,e9,ih2];simp only[l4,e7,aq,bd];congr 1
    . rw[f5];have hF:=v false a b j i k f;simp only[ae,↓reduceIte,e5] at hF;exact hF
    . congr 1;rw[f5];have hT:=v true a b j i k f;simp only[↓reduceIte,e5] at hT;exact hT
  exact z u [] n
lemma Dk (i l e j f sz ls pz:ℕ) (d:ac)
  (k:ℕ->ℕ->W J->ac) (ws:W J)
  (t:sz<=f) (u:d=ble (succ sz) f) :
  ∀ o g,
   G8 i l e j ls pz d k ws o g=true ->
    (x7 i l e f sz ls pz ws o g (b8 g)).any (fun s=>k s.ls s.pz s.ws)=true:=by
 have p:ble sz f=true:=ble_eq.mpr t;intro o;induction o with
 | nil=>intro _ h;cases h
 | cons a m ih =>
  intro g h;change qaa (motive:=fun _=>ac) (G8 i l e j ls pz d k ws m (a::g)) true _=true at h;rw[e9,af] at h;simp only[x7,aq,af];rcases h with h1 | h2
  . left;unfold J3;simp only[Dz,g6,l5,m8] at h1
    by_cases hw:beq (lor j a.s1) l=true
    . simp only[hw,↓reduceIte] at h1
      by_cases hp:E0 ls a.tt (xor i a.tt)=true
      . simp only[hp,↓reduceIte] at h1
        by_cases hg:beq (land (sub pz a.c) e) e=true
        . simp only[hg,↓reduceIte] at h1
          by_cases hf:v9 i (xor i a.tt) ws=true
          . simp only[hf,↓reduceIte,D8,af] at h1
            simp only[hp,hg,hf,ai,ae,↓reduceIte,aq,
             m6,List.any_cons,bc,bq,p,ak,
             <- u,m8,af]
            rcases h1 with hd | hk
            . left
              by_cases hb:beq (lor (lor (d0 false g) (d0 false m)) a.a0) l=true
              . simp only[hb,↓reduceIte] at hd;exact ag.mpr ⟨hb,hd⟩
              . simp only[hb] at hd;cases hd
            . right
              by_cases ha:d=true
              . simp only[ha,↓reduceIte] at hk
                by_cases n:beq (land (sub (sub pz a.c) a.c) e) e=true
                . simp only[n,↓reduceIte] at hk
                  by_cases q:beq (lor (lor (lor (d0 false g) (d0 false m)) a.a0) a.s0) l=true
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
abbrev M9 (doAnd doOr:J->J->ℕ->ℕ->ℕ->ℕ->W J->W J->e6->ℕ->ac) (a:J) (pre:W J) (l:e6) (mid:W J) (pm1 pm0:ℕ):ac :=
 e6.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>false)
  (fun b suf1 suf0 post ih mid pm1 pm0 =>
   qaa (qaa (ih (b::mid) (lor pm1 b.s1) (lor pm0 b.s0)) true (h9 (lor a.tt b.tt) fun tt=>doOr a b pm1 suf1 pm0 suf0 pre mid post tt)) true (h9 (land a.tt b.tt) fun tt=>doAnd a b pm1 suf1 pm0 suf0 pre mid post tt)) l mid pm1 pm0
abbrev U0 (ls:ℕ) (doAnd doOr:J->J->ℕ->ℕ->ℕ->ℕ->W J->W J->e6->ℕ->ac) (a:J) (pre:W J) (l:e6) (mid:W J) (pm1 pm0:ℕ):ac :=
 e6.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>false)
  (fun b suf1 suf0 post ih mid pm1 pm0 =>
   qaa (ih (b::mid) (lor pm1 b.s1) (lor pm0 b.s0)) true (qaa
    (h9 (lor a.tt b.tt) fun tt=>qaa (doOr a b pm1 suf1 pm0 suf0 pre mid post tt) false (ble tt ls))
    (qaa (h9 (lor a.tt b.tt) fun tt=>doOr a b pm1 suf1 pm0 suf0 pre mid post tt) true (h9 (land a.tt b.tt) fun tt=>doAnd a b pm1 suf1 pm0 suf0 pre mid post tt))
    (beq b.tt ls))) l mid pm1 pm0
abbrev T9 (ls:ℕ) (doAnd doOr:J->J->ℕ->ℕ->ℕ->ℕ->W J->W J->e6->ℕ->ac) (a:J) (pre:W J) (l:e6) (mid:W J) (pm1 pm0:ℕ):ac :=
 e6.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>false)
  (fun b suf1 suf0 post ih mid pm1 pm0 =>
   qaa (qaa (ih (b::mid) (lor pm1 b.s1) (lor pm0 b.s0)) true (h9 (lor a.tt b.tt) fun tt=>doOr a b pm1 suf1 pm0 suf0 pre mid post tt)) true (qaa
    (qaa (h9 (land a.tt b.tt) fun tt=>qaa (doAnd a b pm1 suf1 pm0 suf0 pre mid post tt) false (ble tt ls)) false (ble b.tt ls))
    (h9 (land a.tt b.tt) fun tt=>doAnd a b pm1 suf1 pm0 suf0 pre mid post tt) (beq b.tt ls))) l mid pm1 pm0
abbrev Q5 (ls:ℕ) (doOr:J->J->ℕ->ℕ->ℕ->ℕ->W J->W J->e6->ℕ->ac) (a:J) (pre:W J) (l:e6) (mid:W J) (pm1 pm0:ℕ):ac :=
 e6.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>false)
  (fun b suf1 suf0 post ih mid pm1 pm0 =>
   qaa (ih (b::mid) (lor pm1 b.s1) (lor pm0 b.s0)) true (h9 (lor a.tt b.tt) fun tt=>qaa (doOr a b pm1 suf1 pm0 suf0 pre mid post tt) false (ble tt ls))) l mid pm1 pm0
abbrev Q4 (ls:ℕ) (doAnd doOr:J->J->ℕ->ℕ->ℕ->ℕ->W J->W J->e6->ℕ->ac) (a:J) (pre:W J) (l:e6) (mid:W J) (pm1 pm0:ℕ):ac :=
 e6.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>false)
  (fun b suf1 suf0 post ih mid pm1 pm0 =>
   qaa (qaa (ih (b::mid) (lor pm1 b.s1) (lor pm0 b.s0)) true (h9 (lor a.tt b.tt) fun tt=>doOr a b pm1 suf1 pm0 suf0 pre mid post tt)) true (qaa (h9 (land a.tt b.tt) fun tt=>qaa (doAnd a b pm1 suf1 pm0 suf0 pre mid post tt) false (ble tt ls)) false (ble b.tt ls))) l mid pm1 pm0
abbrev An (doAnd doOr:J->J->ℕ->ℕ->ℕ->ℕ->W J->W J->e6->ℕ->ac) (l:e6) (pre:W J) (pre1 pre0:ℕ):ac :=
 e6.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>false)
  (fun a _ _ rest ih pre pre1 pre0=>qaa (ih (a::pre) (lor pre1 a.s1) (lor pre0 a.s0)) true (M9 doAnd doOr a pre rest [] pre1 pre0)) l pre pre1 pre0
abbrev Ao (ls:ℕ) (doAnd doOr:J->J->ℕ->ℕ->ℕ->ℕ->W J->W J->e6->ℕ->ac) (l:e6) (pre:W J) (pre1 pre0:ℕ):ac :=
 e6.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>false)
  (fun a _ _ rest ih pre pre1 pre0 =>
   qaa (ih (a::pre) (lor pre1 a.s1) (lor pre0 a.s0)) true (qaa
    (qaa (T9 ls doAnd doOr a pre rest [] pre1 pre0) (U0 ls doAnd doOr a pre rest [] pre1 pre0) (ble a.tt ls))
    (M9 doAnd doOr a pre rest [] pre1 pre0) (beq a.tt ls))) l pre pre1 pre0
abbrev Ap (ls:ℕ) (doAnd doOr:J->J->ℕ->ℕ->ℕ->ℕ->W J->W J->e6->ℕ->ac) (l:e6) (pre:W J) (pre1 pre0:ℕ):ac :=
 e6.rec (motive:=fun _=>W J->ℕ->ℕ->ac) (fun _ _ _=>false)
  (fun a2 _ _ rest2 ih pre pre1 pre0 =>
   qaa (ih (a2::pre) (lor pre1 a2.s1) (lor pre0 a2.s0)) true (qaa (Q4 ls doAnd doOr a2 pre rest2 [] pre1 pre0) (Q5 ls doOr a2 pre rest2 [] pre1 pre0) (ble a2.tt ls))) l pre pre1 pre0
lemma W6 (v z o k sz ls pz:ℕ) (r:ℕ->ℕ->W J->ac) (ws:W J)
  (p u:J->J->ℕ->ℕ->ℕ->ℕ->W J->W J->e6->ℕ->ac)
  (z1:∀ a b d e f,
   ws=d.reverse++a::(e.reverse++b::f) ->
   i2 ls a.tt b.tt (land a.tt b.tt)=true ->
   p a b (lor (c0 d) (c0 e)) (c0 f) (lor (b8 d) (b8 e)) (b8 f) d e (f7 f) (land a.tt b.tt)=true ->
   (k8 v z o true k sz ls pz ws a b a.s1 b.s1 (lor (c0 d) (c0 e)) (e5 d e f) f false).any (fun s=>r s.ls s.pz s.ws)=true)
  (zf:∀ a b d e f,
   ws=d.reverse++a::(e.reverse++b::f) ->
   i2 ls a.tt b.tt (lor a.tt b.tt)=true ->
   u a b (lor (c0 d) (c0 e)) (c0 f) (lor (b8 d) (b8 e)) (b8 f) d e (f7 f) (lor a.tt b.tt)=true ->
   (k8 v z o true k sz ls pz ws a b a.s1 b.s1 (lor (c0 d) (c0 e)) (e5 d e f) f true).any (fun s=>r s.ls s.pz s.ws)=true) :
  D6 ls p u (f7 ws)=true ->
   (i4 v z o true k sz ls pz ws ws [] 0).any (fun s=>r s.ls s.pz s.ws)=true:=by
 have m:∀ (x:J) (xs:W J),lor (c0 xs) x.s1=c0 (x::xs):=fun x xs=>by
  change c0 xs|||x.s1=x.s1|||c0 xs;exact bl _ _
 have t:∀ (x:J) (xs:W J),lor (b8 xs) x.s0=b8 (x::xs):=fun x xs=>by
  change b8 xs|||x.s0=x.s0|||b8 xs;exact bl _ _
 have j:∀ (d e:W J) (b:J),lor (lor (c0 d) (c0 e)) b.s1=lor (c0 d) (c0 (b::e)):=fun d e b=>by
  change (c0 d|||c0 e)|||b.s1=c0 d|||(b.s1|||c0 e);rw[bk,bl (c0 e) b.s1]
 have q:∀ (d e:W J) (b:J),lor (lor (b8 d) (b8 e)) b.s0=lor (b8 d) (b8 (b::e)):=fun d e b=>by
  change (b8 d|||b8 e)|||b.s0=b8 d|||(b.s0|||b8 e);rw[bk,bl (b8 e) b.s0]
 have i:∀ x y:ℕ,ble x y=false->y < x:=by
  intro x y h;by_contra zr;have:=ble_eq.mpr (cy zr);rw[this] at h;cases h
 unfold D6;dsimp only
 have zd:∀ a d g e,
   ws=d.reverse++a::(e.reverse++g) ->
   (ls=0\/a.tt=ls) ->
   M9 p u a d (f7 g) e (lor (c0 d) (c0 e)) (lor (b8 d) (b8 e))=true ->
   (l4 v z o true k sz ls pz ws a a.s1 d g e (lor (c0 d) (c0 e))).any (fun s=>r s.ls s.pz s.ws)=true:=by
  intro a d g;induction g with
  | nil=>intro _ _ _ h;cases h
  | cons b f ih =>
   intro e l zl h;change qaa (motive:=fun _=>ac) (qaa (motive:=fun _=>ac) _ true (h9 (lor a.tt b.tt) fun tt=>u a b (lor (c0 d) (c0 e)) (c0 f) (lor (b8 d) (b8 e)) (b8 f) d e (f7 f) tt)) true (h9 (land a.tt b.tt) fun tt=>p a b (lor (c0 d) (c0 e)) (c0 f) (lor (b8 d) (b8 e)) (b8 f) d e (f7 f) tt)=true at h;rw[e9,e9,f5,f5,af,af] at h;simp only[l4,e7,aq,af];rcases h with h1 | h2 | h3
   . left;left;exact z1 a b d e f l (p4 _ _ _ _ |>.mpr (by tauto)) h1
   . left;right;exact zf a b d e f l (p4 _ _ _ _ |>.mpr (by tauto)) h2
   . right;rw[j,q] at h3;rw[j];exact ih (b::e) (by simpa[be,bd] using l) zl h3
 have zs:∀ a d g e,
   ws=d.reverse++a::(e.reverse++g) ->
   U0 ls p u a d (f7 g) e (lor (c0 d) (c0 e)) (lor (b8 d) (b8 e))=true ->
   (l4 v z o true k sz ls pz ws a a.s1 d g e (lor (c0 d) (c0 e))).any (fun s=>r s.ls s.pz s.ws)=true:=by
  intro a d g;induction g with
  | nil=>intro _ _ h;cases h
  | cons b f ih =>
   intro e l h;change qaa (motive:=fun _=>ac) _ true _=true at h;rw[e9,af] at h;simp only[l4,e7,aq,af];rcases h with h1 | h2
   . simp only[f5,g6,D8] at h1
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
   T9 ls p u a d (f7 g) e (lor (c0 d) (c0 e)) (lor (b8 d) (b8 e))=true ->
   (l4 v z o true k sz ls pz ws a a.s1 d g e (lor (c0 d) (c0 e))).any (fun s=>r s.ls s.pz s.ws)=true:=by
  intro a d g;induction g with
  | nil=>intro _ _ _ h;cases h
  | cons b f ih =>
   intro e l zh h;change qaa (motive:=fun _=>ac) (qaa (motive:=fun _=>ac) _ true _) true _=true at h;rw[e9,e9,af,af] at h;simp only[l4,e7,aq,af];rcases h with h1 | h2 | h3
   . left;left;simp only[f5,g6] at h1
     by_cases za:beq b.tt ls=true
     . simp only[za,↓reduceIte] at h1;exact z1 a b d e f l (p4 _ _ _ _ |>.mpr (inr (inr (inl (beq_eq.mp za))))) h1
     . simp only[za,ae,↓reduceIte] at h1
       cases zi:ble b.tt ls
       . simp only[zi,ae,↓reduceIte] at h1
         cases zb:ble (land a.tt b.tt) ls
         . simp only[zb,ae,↓reduceIte] at h1;exact z1 a b d e f l (p4 _ _ _ _ |>.mpr (inr (inr (inr (i _ _ zb))))) h1
         . simp only[zb,↓reduceIte] at h1;cases h1
       . simp only[zi,↓reduceIte] at h1;cases h1
   . left;right;rw[f5] at h2;have z0:ls < lor a.tt b.tt:=lt_of_lt_of_le zh (Df a.tt b.tt);exact zf a b d e f l (p4 _ _ _ _ |>.mpr (inr (inr (inr z0)))) h2
   . right;rw[j,q] at h3;rw[j];exact ih (b::e) (by simpa[be,bd] using l) zh h3
 have zn:∀ a d g e,
   ws=d.reverse++a::(e.reverse++g) ->
   Q5 ls u a d (f7 g) e (lor (c0 d) (c0 e)) (lor (b8 d) (b8 e))=true ->
   (l4 v z o true k sz ls pz ws a a.s1 d g e (lor (c0 d) (c0 e))).any (fun s=>r s.ls s.pz s.ws)=true:=by
  intro a d g;induction g with
  | nil=>intro _ _ h;cases h
  | cons b f ih =>
   intro e l h;change qaa (motive:=fun _=>ac) _ true _=true at h;rw[e9,af] at h;simp only[l4,e7,aq,af];rcases h with h1 | h2
   . simp only[f5,g6] at h1
     cases n:ble (lor a.tt b.tt) ls
     . simp only[n,ae,↓reduceIte] at h1;left;right;exact zf a b d e f l (p4 _ _ _ _ |>.mpr (inr (inr (inr (i _ _ n))))) h1
     . simp only[n,↓reduceIte] at h1;cases h1
   . right;rw[j,q] at h2;rw[j];exact ih (b::e) (by simpa[be,bd] using l) h2
 have zo:∀ a d g e,
   ws=d.reverse++a::(e.reverse++g) ->
   ls < a.tt ->
   Q4 ls p u a d (f7 g) e (lor (c0 d) (c0 e)) (lor (b8 d) (b8 e))=true ->
   (l4 v z o true k sz ls pz ws a a.s1 d g e (lor (c0 d) (c0 e))).any (fun s=>r s.ls s.pz s.ws)=true:=by
  intro a d g;induction g with
  | nil=>intro _ _ _ h;cases h
  | cons b f ih =>
   intro e l zh h;change qaa (motive:=fun _=>ac) (qaa (motive:=fun _=>ac) _ true _) true _=true at h;rw[e9,e9,af,af] at h;simp only[l4,e7,aq,af];rcases h with h1 | h2 | h3
   . left;left;simp only[f5,g6] at h1
     cases zi:ble b.tt ls
     . simp only[zi,ae,↓reduceIte] at h1
       cases zb:ble (land a.tt b.tt) ls
       . simp only[zb,ae,↓reduceIte] at h1;exact z1 a b d e f l (p4 _ _ _ _ |>.mpr (inr (inr (inr (i _ _ zb))))) h1
       . simp only[zb,↓reduceIte] at h1;cases h1
     . simp only[zi,↓reduceIte] at h1;cases h1
   . left;right;rw[f5] at h2;have z0:ls < lor a.tt b.tt:=lt_of_lt_of_le zh (Df a.tt b.tt);exact zf a b d e f l (p4 _ _ _ _ |>.mpr (inr (inr (inr z0)))) h2
   . right;rw[j,q] at h3;rw[j];exact ih (b::e) (by simpa[be,bd] using l) zh h3
 have ze:∀ g d,
   ws=d.reverse++g ->
   ls=0 ->
   An p u (f7 g) d (c0 d) (b8 d)=true ->
   (i4 v z o true k sz ls pz ws g d (c0 d)).any (fun s=>r s.ls s.pz s.ws)=true:=by
  intro g;induction g with
  | nil=>intro _ _ _ h;cases h
  | cons a w ih =>
   intro d l zl h;change qaa (motive:=fun _=>ac) _ true _=true at h;rw[e9,af] at h;simp only[i4,e7,aq,af];rcases h with h1 | h2
   . left;have z2:c0 d=lor (c0 d) (c0 []):=by change c0 d=c0 d|||0;simp
     have zk:b8 d=lor (b8 d) (b8 []):=by change b8 d=b8 d|||0;simp
     rw[z2,zk] at h1;rw[z2];exact zd a d w [] (by simpa using l) (inl zl) h1
   . right;rw[m,t] at h2;rw[m];exact ih (a::d) (by simpa[be,bd] using l) zl h2
 have zj:∀ g d,
   ws=d.reverse++g ->
   Ao ls p u (f7 g) d (c0 d) (b8 d)=true ->
   (i4 v z o true k sz ls pz ws g d (c0 d)).any (fun s=>r s.ls s.pz s.ws)=true:=by
  intro g;induction g with
  | nil=>intro _ _ h;cases h
  | cons a w ih =>
   intro d l h;change qaa (motive:=fun _=>ac) _ true _=true at h;rw[e9,af] at h;simp only[i4,e7,aq,af];rcases h with h1 | h2
   . left;have z2:c0 d=lor (c0 d) (c0 []):=by change c0 d=c0 d|||0;simp
     have zk:b8 d=lor (b8 d) (b8 []):=by change b8 d=b8 d|||0;simp
     rw[z2,zk] at h1;rw[z2];rw[g6] at h1
     by_cases zc:beq a.tt ls=true
     . simp only[zc,↓reduceIte] at h1;exact zd a d w [] (by simpa using l) (inr (beq_eq.mp zc)) h1
     . simp only[zc,ae,↓reduceIte] at h1;rw[g6] at h1
       cases n:ble a.tt ls
       . simp only[n,ae,↓reduceIte] at h1;exact zt a d w [] (by simpa using l) (i _ _ n) h1
       . simp only[n,↓reduceIte] at h1;exact zs a d w [] (by simpa using l) h1
   . right;rw[m,t] at h2;rw[m];exact ih (a::d) (by simpa[be,bd] using l) h2
 have zm:∀ g d,
   ws=d.reverse++g ->
   Ap ls p u (f7 g) d (c0 d) (b8 d)=true ->
   (i4 v z o true k sz ls pz ws g d (c0 d)).any (fun s=>r s.ls s.pz s.ws)=true:=by
  intro g;induction g with
  | nil=>intro _ _ h;cases h
  | cons a2 zg ih =>
   intro d l h;change qaa (motive:=fun _=>ac) _ true _=true at h;rw[e9,af] at h;simp only[i4,e7,aq,af];rcases h with h1 | h2
   . left;have z2:c0 d=lor (c0 d) (c0 []):=by change c0 d=c0 d|||0;simp
     have zk:b8 d=lor (b8 d) (b8 []):=by change b8 d=b8 d|||0;simp
     rw[z2,zk] at h1;rw[z2];rw[g6] at h1
     cases n:ble a2.tt ls
     . simp only[n,ae,↓reduceIte] at h1;exact zo a2 d zg [] (by simpa using l) (i _ _ n) h1
     . simp only[n,↓reduceIte] at h1;exact zn a2 d zg [] (by simpa using l) h1
   . right;rw[m,t] at h2;rw[m];exact ih (a2::d) (by simpa[be,bd] using l) h2
 intro h;rw[g6] at h
 by_cases h0:beq ls 0=true
 . simp only[h0,↓reduceIte] at h;exact ze ws [] rfl (beq_eq.mp h0) h
 . simp only[h0,ae,↓reduceIte] at h
   cases ws with
   | nil=>cases h
   | cons a w =>
    change qaa (motive:=fun _=>ac) _ _ (beq a.tt ls)=true at h;rw[g6] at h
    by_cases zc:beq a.tt ls=true
    . simp only[zc,↓reduceIte] at h;rw[e9,af] at h;simp only[i4,e7,aq,af];rcases h with h1 | h2
      . left;exact zd a [] w [] rfl (inr (beq_eq.mp zc)) h1
      . right;have zu:c0 [a]=a.s1:=by change a.s1|||0=a.s1;simp
        have zv:b8 [a]=a.s0:=by change a.s0|||0=a.s0;simp
        have zq:lor 0 a.s1=c0 [a]:=by change 0|||a.s1=a.s1|||0;simp
        rw[<- zu,<- zv] at h2;rw[zq];exact zm w [a] rfl h2
    . simp only[zc,ae,↓reduceIte] at h;exact zj (a::w) [] rfl h
lemma V8 (z z2 p l sz ls pz:ℕ) (u:ℕ->ℕ->W J->ac) (ws:W J)
  (zy:(ws.map J.tt).Nodup)
  (q w:J->J->ℕ->ℕ->ℕ->ℕ->W J->W J->e6->ℕ->ac)
  (zf:∀ a b d e f,
   ws=d.reverse++a::(e.reverse++b::f) ->
   (k8 z z2 p true l sz ls pz ws a b a.s1 b.s1 (lor (c0 d) (c0 e)) (e5 d e f) f false).any (fun s=>u s.ls s.pz s.ws)=true ->
   i2 ls a.tt b.tt (land a.tt b.tt)=true /\
   q a b (lor (c0 d) (c0 e)) (c0 f) (lor (b8 d) (b8 e)) (b8 f) d e (f7 f) (land a.tt b.tt)=true)
  (zr:∀ a b d e f,
   ws=d.reverse++a::(e.reverse++b::f) ->
   (k8 z z2 p true l sz ls pz ws a b a.s1 b.s1 (lor (c0 d) (c0 e)) (e5 d e f) f true).any (fun s=>u s.ls s.pz s.ws)=true ->
   i2 ls a.tt b.tt (lor a.tt b.tt)=true /\
   w a b (lor (c0 d) (c0 e)) (c0 f) (lor (b8 d) (b8 e)) (b8 f) d e (f7 f) (lor a.tt b.tt)=true) :
  (i4 z z2 p true l sz ls pz ws ws [] 0).any (fun s=>u s.ls s.pz s.ws)=true ->
   D6 ls q w (f7 ws)=true:=by
 have n:∀ (x:J) (xs:W J),lor (c0 xs) x.s1=c0 (x::xs):=fun x xs=>by
  change c0 xs|||x.s1=x.s1|||c0 xs;exact bl _ _
 have v:∀ (x:J) (xs:W J),lor (b8 xs) x.s0=b8 (x::xs):=fun x xs=>by
  change b8 xs|||x.s0=x.s0|||b8 xs;exact bl _ _
 have j:∀ (d e:W J) (b:J),lor (lor (c0 d) (c0 e)) b.s1=lor (c0 d) (c0 (b::e)):=fun d e b=>by
  change (c0 d|||c0 e)|||b.s1=c0 d|||(b.s1|||c0 e);rw[bk,bl (c0 e) b.s1]
 have r:∀ (d e:W J) (b:J),lor (lor (b8 d) (b8 e)) b.s0=lor (b8 d) (b8 (b::e)):=fun d e b=>by
  change (b8 d|||b8 e)|||b.s0=b8 d|||(b.s0|||b8 e);rw[bk,bl (b8 e) b.s0]
 have i:∀ x y:ℕ,y < x->ble x y=false:=by
  intro x y h;cases hb:ble x y
  . rfl
  . have:=ble_eq.mp hb;omega
 unfold D6;dsimp only
 have zk:∀ a d g e,
   ws=d.reverse++a::(e.reverse++g) ->
   (l4 z z2 p true l sz ls pz ws a a.s1 d g e (lor (c0 d) (c0 e))).any (fun s=>u s.ls s.pz s.ws)=true ->
   M9 q w a d (f7 g) e (lor (c0 d) (c0 e)) (lor (b8 d) (b8 e))=true:=by
  intro a d g;induction g with
  | nil=>intro _ _ h;cases h
  | cons b f ih =>
   intro e m h;simp only[l4,e7,aq,af] at h;change qaa (motive:=fun _=>ac) (qaa (motive:=fun _=>ac) _ true (h9 (lor a.tt b.tt) fun tt=>w a b (lor (c0 d) (c0 e)) (c0 f) (lor (b8 d) (b8 e)) (b8 f) d e (f7 f) tt)) true (h9 (land a.tt b.tt) fun tt=>q a b (lor (c0 d) (c0 e)) (c0 f) (lor (b8 d) (b8 e)) (b8 f) d e (f7 f) tt)=true;rw[e9,e9,f5,f5,af,af];rcases h with (h1 | h2) | h3
   . left;exact (zf a b d e f m h1).2
   . right;left;simpa only[f5] using (zr a b d e f m h2).2
   . right;right;rw[j] at h3;rw[j,r];exact ih (b::e) (by simpa[be,bd] using m) h3
 have x1:∀ a d g e,
   ws=d.reverse++a::(e.reverse++g) ->
   ls≠0->a.tt≠ls->a.tt<=ls ->
   (l4 z z2 p true l sz ls pz ws a a.s1 d g e (lor (c0 d) (c0 e))).any (fun s=>u s.ls s.pz s.ws)=true ->
   U0 ls q w a d (f7 g) e (lor (c0 d) (c0 e)) (lor (b8 d) (b8 e))=true:=by
  intro a d g;induction g with
  | nil=>intro _ _ _ _ _ h;cases h
  | cons b f ih =>
   intro e m k o ze h;simp only[l4,e7,aq,af] at h;change qaa (motive:=fun _=>ac) _ true _=true;rw[e9,af];rcases h with (h1 | h2) | h3
   . left;simp only[f5,g6,D8];have ⟨z0,za⟩:=zf a b d e f m h1;have hpor':=(p4 _ _ _ _).mp z0;have zm:land a.tt b.tt<=ls:=le_trans (Db a.tt b.tt) ze;have zz:b.tt=ls:=by rcases hpor' with h | h | h | h<;>first | exact absurd h k | exact absurd h o | exact h | omega
     simp only[beq_eq.mpr zz,↓reduceIte,af,za,true_or]
   . left;simp only[f5,g6,D8];have ⟨z0,za⟩:=zr a b d e f m h2
     by_cases zi:beq b.tt ls=true
     . simp only[zi,↓reduceIte,af,za,or_true]
     . have z1:b.tt≠ls:=fun he=>zi (beq_eq.mpr he);have hpor':=(p4 _ _ _ _).mp z0;have zb:ls < lor a.tt b.tt:=by rcases hpor' with h | h | h | h<;>first | exact absurd h k | exact absurd h o | exact absurd h z1 | exact h
       simp only[zi,i _ _ zb,↓reduceIte,ae,za]
   . right;rw[j] at h3;rw[j,r];exact ih (b::e) (by simpa[be,bd] using m) k o ze h3
 have x2:∀ a d g e,
   ws=d.reverse++a::(e.reverse++g) ->
   ls≠0->a.tt≠ls ->
   (l4 z z2 p true l sz ls pz ws a a.s1 d g e (lor (c0 d) (c0 e))).any (fun s=>u s.ls s.pz s.ws)=true ->
   T9 ls q w a d (f7 g) e (lor (c0 d) (c0 e)) (lor (b8 d) (b8 e))=true:=by
  intro a d g;induction g with
  | nil=>intro _ _ _ _ h;cases h
  | cons b f ih =>
   intro e m k o h;simp only[l4,e7,aq,af] at h;change qaa (motive:=fun _=>ac) (qaa (motive:=fun _=>ac) _ true _) true _=true;rw[e9,e9,af,af];rcases h with (h1 | h2) | h3
   . left;simp only[f5,g6];have ⟨z0,za⟩:=zf a b d e f m h1
     by_cases zi:beq b.tt ls=true
     . simp only[zi,↓reduceIte,za]
     . have z1:b.tt≠ls:=fun he=>zi (beq_eq.mpr he);have hpor':=(p4 _ _ _ _).mp z0;have zb:ls < land a.tt b.tt:=by rcases hpor' with h | h | h | h<;>first | exact absurd h k | exact absurd h o | exact absurd h z1 | exact h
       have zn:ls < b.tt:=lt_of_lt_of_le zb (Ir a.tt b.tt);simp only[zi,i _ _ zn,i _ _ zb,↓reduceIte,ae,za]
   . right;left;simpa only[f5] using (zr a b d e f m h2).2
   . right;right;rw[j] at h3;rw[j,r];exact ih (b::e) (by simpa[be,bd] using m) k o h3
 have zv:∀ a d g e,
   ws=d.reverse++a::(e.reverse++g) ->
   ls≠0->a.tt≠ls->a.tt<=ls->(∀ b ∈ g,b.tt≠ls) ->
   (l4 z z2 p true l sz ls pz ws a a.s1 d g e (lor (c0 d) (c0 e))).any (fun s=>u s.ls s.pz s.ws)=true ->
   Q5 ls w a d (f7 g) e (lor (c0 d) (c0 e)) (lor (b8 d) (b8 e))=true:=by
  intro a d g;induction g with
  | nil=>intro _ _ _ _ _ _ h;cases h
  | cons b f ih =>
   intro e m k o ze zd h;have z1:b.tt≠ls:=zd b (by simp);simp only[l4,e7,aq,af] at h;change qaa (motive:=fun _=>ac) _ true _=true;rw[e9,af];rcases h with (h1 | h2) | h3
   . exfalso;have hpor':=(p4 _ _ _ _).mp (zf a b d e f m h1).1;have zm:land a.tt b.tt<=ls:=le_trans (Db a.tt b.tt) ze;rcases hpor' with h | h | h | h<;>first | exact k h | exact o h | exact z1 h | omega
   . left;simp only[f5,g6];have ⟨z0,za⟩:=zr a b d e f m h2;have hpor':=(p4 _ _ _ _).mp z0;have zb:ls < lor a.tt b.tt:=by rcases hpor' with h | h | h | h<;>first | exact absurd h k | exact absurd h o | exact absurd h z1 | exact h
     simp only[i _ _ zb,↓reduceIte,ae,za]
   . right;rw[j] at h3;rw[j,r];exact ih (b::e) (by simpa[be,bd] using m) k o ze (fun x hx=>zd x (by simp[hx])) h3
 have zw:∀ a d g e,
   ws=d.reverse++a::(e.reverse++g) ->
   ls≠0->a.tt≠ls->(∀ b ∈ g,b.tt≠ls) ->
   (l4 z z2 p true l sz ls pz ws a a.s1 d g e (lor (c0 d) (c0 e))).any (fun s=>u s.ls s.pz s.ws)=true ->
   Q4 ls q w a d (f7 g) e (lor (c0 d) (c0 e)) (lor (b8 d) (b8 e))=true:=by
  intro a d g;induction g with
  | nil=>intro _ _ _ _ _ h;cases h
  | cons b f ih =>
   intro e m k o zd h;have z1:b.tt≠ls:=zd b (by simp);simp only[l4,e7,aq,af] at h;change qaa (motive:=fun _=>ac) (qaa (motive:=fun _=>ac) _ true _) true _=true;rw[e9,e9,af,af];rcases h with (h1 | h2) | h3
   . left;simp only[f5,g6];have ⟨z0,za⟩:=zf a b d e f m h1;have hpor':=(p4 _ _ _ _).mp z0;have zb:ls < land a.tt b.tt:=by rcases hpor' with h | h | h | h<;>first | exact absurd h k | exact absurd h o | exact absurd h z1 | exact h
     have zn:ls < b.tt:=lt_of_lt_of_le zb (Ir a.tt b.tt);simp only[i _ _ zn,i _ _ zb,↓reduceIte,ae,za]
   . right;left;simpa only[f5] using (zr a b d e f m h2).2
   . right;right;rw[j] at h3;rw[j,r];exact ih (b::e) (by simpa[be,bd] using m) k o (fun x hx=>zd x (by simp[hx])) h3
 have zl:∀ g d,
   ws=d.reverse++g ->
   (i4 z z2 p true l sz ls pz ws g d (c0 d)).any (fun s=>u s.ls s.pz s.ws)=true ->
   An q w (f7 g) d (c0 d) (b8 d)=true:=by
  intro g;induction g with
  | nil=>intro _ _ h;cases h
  | cons a t ih =>
   intro d m h;simp only[i4,e7,aq,af] at h;change qaa (motive:=fun _=>ac) _ true _=true;rw[e9,af];rcases h with h1 | h2
   . left;have zg:c0 d=lor (c0 d) (c0 []):=by change c0 d=c0 d|||0;simp
     have zs:b8 d=lor (b8 d) (b8 []):=by change b8 d=b8 d|||0;simp
     rw[zg] at h1;rw[zg,zs];exact zk a d t [] (by simpa using m) h1
   . right;rw[n] at h2;rw[n,v];exact ih (a::d) (by simpa[be,bd] using m) h2
 have zq:∀ g d,
   ws=d.reverse++g ->
   ls≠0 ->
   (i4 z z2 p true l sz ls pz ws g d (c0 d)).any (fun s=>u s.ls s.pz s.ws)=true ->
   Ao ls q w (f7 g) d (c0 d) (b8 d)=true:=by
  intro g;induction g with
  | nil=>intro _ _ _ h;cases h
  | cons a t ih =>
   intro d m k h;simp only[i4,e7,aq,af] at h;change qaa (motive:=fun _=>ac) _ true _=true;rw[e9,af];rcases h with h1 | h2
   . left;have zg:c0 d=lor (c0 d) (c0 []):=by change c0 d=c0 d|||0;simp
     have zs:b8 d=lor (b8 d) (b8 []):=by change b8 d=b8 d|||0;simp
     rw[zg] at h1;rw[zg,zs];rw[g6]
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
   (i4 z z2 p true l sz ls pz ws g d (c0 d)).any (fun s=>u s.ls s.pz s.ws)=true ->
   Ap ls q w (f7 g) d (c0 d) (b8 d)=true:=by
  intro g;induction g with
  | nil=>intro _ _ _ _ h;cases h
  | cons a2 zh ih =>
   intro d m k zd h;have zp:a2.tt≠ls:=zd a2 (by simp);have zc:∀ x ∈ zh,x.tt≠ls:=fun x hx=>zd x (by simp[hx]);simp only[i4,e7,aq,af] at h;change qaa (motive:=fun _=>ac) _ true _=true;rw[e9,af];rcases h with h1 | h2
   . left;have zg:c0 d=lor (c0 d) (c0 []):=by change c0 d=c0 d|||0;simp
     have zs:b8 d=lor (b8 d) (b8 []):=by change b8 d=b8 d|||0;simp
     rw[zg] at h1;rw[zg,zs]
     cases zo:ble a2.tt ls
     .
      exact zw a2 d zh [] (by simpa using m) k zp zc h1
     .
      exact zv a2 d zh [] (by simpa using m) k zp (ble_eq.mp zo) zc h1
   . right;rw[n] at h2;rw[n,v];exact ih (a2::d) (by simpa[be,bd] using m) k zc h2
 intro h;rw[g6]
 by_cases h0:beq ls 0=true
 . simp only[h0,↓reduceIte];exact zl ws [] rfl h
 . simp only[h0,ae,↓reduceIte];have k:ls≠0:=fun he=>h0 (beq_eq.mpr he)
   cases ws with
   | nil=>cases h
   | cons a t =>
    change qaa (motive:=fun _=>ac) _ _ (beq a.tt ls)=true;rw[g6]
    by_cases zj:beq a.tt ls=true
    . simp only[zj,↓reduceIte];rw[e9,af];simp only[i4,e7,aq,af] at h;rcases h with h1 | h2
      . left;exact zk a [] t [] rfl h1
      . right;have xa:c0 [a]=a.s1:=by change a.s1|||0=a.s1;simp
        have xb:b8 [a]=a.s0:=by change a.s0|||0=a.s0;simp
        have zx:lor 0 a.s1=c0 [a]:=by change 0|||a.s1=a.s1|||0;simp
        have zu:a.tt ∉ t.map J.tt:=(bf.mp zy).1
        have zc:∀ x ∈ t,x.tt≠ls:=fun x hx he =>
         zu (az.mpr ⟨x,hx,he.trans (beq_eq.mp zj).symm⟩)
        rw[zx] at h2;rw[<- xa,<- xb];exact zt t [a] rfl k zc h2
    . simp only[zj,ae,↓reduceIte];exact zq (a::t) [] rfl k h
lemma W0 (ck:J->ac) (ls:ℕ)
  (n o:J->ac->J->ac->ℕ->ℕ->W J->W J->d5->ℕ->ac)
  (fAnd fOr:J->J->ℕ->ℕ->ℕ->ℕ->W J->W J->e6->ℕ->ac)
  (hA:∀ a b f d e h tt,
   n a (ck a) b (ck b) f (c0 h) d e (f8 ck h) tt =
   fAnd a b f (c0 h) (lor (b8 d) (b8 e)) (b8 h) d e (f7 h) tt)
  (hO:∀ a b f d e h tt,
   o a (ck a) b (ck b) f (c0 h) d e (f8 ck h) tt =
   fOr a b f (c0 h) (lor (b8 d) (b8 e)) (b8 h) d e (f7 h) tt)
  (ws:W J) :
  y7 ls n o (f8 ck ws)=D6 ls fAnd fOr (f7 ws):=by
 have m:∀ (x:J) (xs:W J),lor (b8 xs) x.s0=b8 (x::xs):=fun x xs=>by
  change b8 xs|||x.s0=x.s0|||b8 xs;exact bl _ _
 have k:∀ (d e:W J) (b:J),lor (lor (b8 d) (b8 e)) b.s0=lor (b8 d) (b8 (b::e)):=fun d e b=>by
  change (b8 d|||b8 e)|||b.s0=b8 d|||(b.s0|||b8 e);rw[bk,bl (b8 e) b.s0]
 have w:∀ d:W J,b8 d=lor (b8 d) (b8 []):=fun d=>by change b8 d=b8 d|||0;simp
 have z0:∀ a:J,a.s0=b8 [a]:=fun a=>by change a.s0=a.s0|||0;simp
 let iF (a:J) (ka:ac) (d:W J) (g:d5):=d5.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
  (fun b kb j h ih e f=>qaa (qaa (ih (b::e) (lor f b.s1)) true (o a ka b kb f j d e h (lor a.tt b.tt))) true (n a ka b kb f j d e h (land a.tt b.tt))) g
 let iL (a:J) (ka:ac) (d:W J) (g:d5):=d5.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
  (fun b kb j h ih e f=>qaa (ih (b::e) (lor f b.s1)) true (qaa (let tt:=lor a.tt b.tt;qaa (o a ka b kb f j d e h tt) false (ble tt ls)) (qaa (o a ka b kb f j d e h (lor a.tt b.tt)) true (n a ka b kb f j d e h (land a.tt b.tt))) (beq b.tt ls))) g
 let iG (a:J) (ka:ac) (d:W J) (g:d5):=d5.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
  (fun b kb j h ih e f=>qaa (qaa (ih (b::e) (lor f b.s1)) true (o a ka b kb f j d e h (lor a.tt b.tt))) true (qaa (qaa (let tt:=land a.tt b.tt;qaa (n a ka b kb f j d e h tt) false (ble tt ls)) false (ble b.tt ls)) (n a ka b kb f j d e h (land a.tt b.tt)) (beq b.tt ls))) g
 let iLN (a:J) (ka:ac) (d:W J) (g:d5):=d5.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
  (fun b kb j h ih e f=>qaa (ih (b::e) (lor f b.s1)) true (let tt:=lor a.tt b.tt;qaa (o a ka b kb f j d e h tt) false (ble tt ls))) g
 let iGN (a:J) (ka:ac) (d:W J) (g:d5):=d5.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false)
  (fun b kb j h ih e f=>qaa (qaa (ih (b::e) (lor f b.s1)) true (o a ka b kb f j d e h (lor a.tt b.tt))) true (qaa (let tt:=land a.tt b.tt;qaa (n a ka b kb f j d e h tt) false (ble tt ls)) false (ble b.tt ls))) g
 have q:∀ a d g e f,iF a (ck a) d (f8 ck g) e f=M9 fAnd fOr a d (f7 g) e f (lor (b8 d) (b8 e)):=by
  intro a d g;induction g with | nil=>intro _ _;rfl | cons b h ih=>intro e f;dsimp only[iF,f8,f7,M9] at ih ⊢;rw[hA,hO,k,ih (b::e) (lor f b.s1)];rfl
 have y:∀ a d g e f,iL a (ck a) d (f8 ck g) e f=U0 ls fAnd fOr a d (f7 g) e f (lor (b8 d) (b8 e)):=by
  intro a d g;induction g with | nil=>intro _ _;rfl | cons b h ih=>intro e f;dsimp only[iL,f8,f7,U0] at ih ⊢;rw[hA,hO,k,ih (b::e) (lor f b.s1)];rfl
 have z:∀ a d g e f,iG a (ck a) d (f8 ck g) e f=T9 ls fAnd fOr a d (f7 g) e f (lor (b8 d) (b8 e)):=by
  intro a d g;induction g with | nil=>intro _ _;rfl | cons b h ih=>intro e f;dsimp only[iG,f8,f7,T9] at ih ⊢;rw[hA,hO,k,ih (b::e) (lor f b.s1)];rfl
 have u:∀ a d g e f,iLN a (ck a) d (f8 ck g) e f=Q5 ls fOr a d (f7 g) e f (lor (b8 d) (b8 e)):=by
  intro a d g;induction g with | nil=>intro _ _;rfl | cons b h ih=>intro e f;dsimp only[iLN,f8,f7,Q5] at ih ⊢;rw[hO,k,ih (b::e) (lor f b.s1)];rfl
 have v:∀ a d g e f,iGN a (ck a) d (f8 ck g) e f=Q4 ls fAnd fOr a d (f7 g) e f (lor (b8 d) (b8 e)):=by
  intro a d g;induction g with | nil=>intro _ _;rfl | cons b h ih=>intro e f;dsimp only[iGN,f8,f7,Q4] at ih ⊢;rw[hA,hO,k,ih (b::e) (lor f b.s1)];rfl
 have t:∀ g d i,d5.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false) (fun a ka _ l ih d i=>qaa (ih (a::d) (lor i a.s1)) true (iF a ka d l [] i)) (f8 ck g) d i=An fAnd fOr (f7 g) d i (b8 d):=by
  intro g;induction g with | nil=>intro _ _;rfl | cons a l ih=>intro d i;dsimp only[f8,f7,An];rw[q,m,<- w d,ih (a::d) (lor i a.s1)]
 have s:∀ g d i,d5.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false) (fun a ka _ l ih d i=>qaa (ih (a::d) (lor i a.s1)) true (qaa (qaa (iG a ka d l [] i) (iL a ka d l [] i) (ble a.tt ls)) (iF a ka d l [] i) (beq a.tt ls))) (f8 ck g) d i=Ao ls fAnd fOr (f7 g) d i (b8 d):=by
  intro g;induction g with | nil=>intro _ _;rfl | cons a l ih=>intro d i;dsimp only[f8,f7,Ao];rw[z,y,q,m,<- w d,ih (a::d) (lor i a.s1)]
 have r:∀ g d i,d5.rec (motive:=fun _=>W J->ℕ->ac) (fun _ _=>false) (fun a2 ka2 _ p ih d i=>qaa (ih (a2::d) (lor i a2.s1)) true (qaa (iGN a2 ka2 d p [] i) (iLN a2 ka2 d p [] i) (ble a2.tt ls))) (f8 ck g) d i=Ap ls fAnd fOr (f7 g) d i (b8 d):=by
  intro g;induction g with | nil=>intro _ _;rfl | cons a2 p ih=>intro d i;dsimp only[f8,f7,Ap];rw[v,u,m,<- w d,ih (a2::d) (lor i a2.s1)]
 unfold y7 D6;dsimp only
 cases beq ls 0
 . cases ws with
   | nil=>rfl
   | cons a l=>change qaa (motive:=fun _=>ac) _ _ (beq a.tt ls)=_;have hF:=q a [] l [] 0;dsimp only[iF] at hF;rw[s (a::l) [] 0,r l [a] a.s1,hF,<- z0 a];rfl
 . exact t ws [] 0
lemma G2 (j e d pz:ℕ) (h:ℕ->ℕ->W J->ac) (ws:W J)
  (a b:J) (i f:ℕ) (k l:W J) (g:d5) (tt:ℕ) :
  I5 j e d pz h ws a b i f k l g tt =
  p6 j e d pz false h ws a false b false i f k l g tt:=by
 unfold I5 p6;dsimp only
 cases beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) e) e <;>
 cases beq (lor (lor i f) (xor (land a.lo b.lo) (land a.hi b.hi))) j<;>simp[g6]
lemma G3 (i k e d pz:ℕ) (h:ℕ->ℕ->W J->ac) (ws:W J)
  (a b:J) (j f:ℕ) (l m:W J) (g:d5) (tt:ℕ) :
  I8 i k e d pz h ws a b j f l m g tt =
  p7 i k e d pz false h ws a false b false j f l m g tt:=by
 unfold I8 p7;dsimp only
 cases beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) e) e <;>
 cases beq (lor (lor j f) (xor (lor a.lo b.lo) (lor a.hi b.hi))) k<;>simp[g6]
lemma J0 (l e d pz:ℕ) (h:ℕ->ℕ->W J->ac) (ws:W J)
  (a:J) (ka:ac) (b:J) (kb:ac) (j f:ℕ) (i k:W J) (g:d5) (tt:ℕ) :
  Eb l e d pz h ws a ka b kb j f i k g tt =
  p6 l e d pz false h ws a ka b kb j f i k g tt:=by
 unfold Eb
 cases ka<;>cases kb
 . exact G2 ..
 . simp[W1,p6,g6]
 . simp[W1,p6,g6]
 . rfl
lemma J2 (i m e d pz:ℕ) (h:ℕ->ℕ->W J->ac) (ws:W J)
  (a:J) (ka:ac) (b:J) (kb:ac) (k f:ℕ) (j l:W J) (g:d5) (tt:ℕ) :
  Ef i m e d pz h ws a ka b kb k f j l g tt =
  p7 i m e d pz false h ws a ka b kb k f j l g tt:=by
 unfold Ef
 cases ka<;>cases kb
 . exact G3 ..
 . simp[W2,p7,g6]
 . simp[W2,p7,g6]
 . rfl
lemma Io (g h e d ls pz:ℕ) (f:ℕ->ℕ->W J->ac) (ws:W J) (l1:d5) :
  Dg g h e d ls pz f ws l1 =
  y7 ls (fun a _ b _=>I5 h e d pz f ws a b)
         (fun a _ b _=>I8 g h e d pz f ws a b) l1:=by
 unfold Dg y7;rfl
lemma Cp {m e d pz:ℕ} {w0:ac} {i:ℕ->ℕ->W J->ac} {ws:W J}
  {a:J} {ka:ac} {b:J} {kb:ac} {k f:ℕ} {j l:W J} {g:d5} {tt:ℕ} :
  p6 m e d pz w0 i ws a false b false k f j l g tt=true ->
  p6 m e d pz w0 i ws a ka b kb k f j l g tt=true:=by
 unfold p6;dsimp only
 cases beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) e) e
 . intro h;cases h
 . cases ka<;>cases kb<;>cases w0<;>simp[g6]<;>tauto
lemma Cq {j n e d pz:ℕ} {w0:ac} {i:ℕ->ℕ->W J->ac} {ws:W J}
  {a:J} {ka:ac} {b:J} {kb:ac} {l f:ℕ} {k m:W J} {g:d5} {tt:ℕ} :
  p7 j n e d pz w0 i ws a false b false l f k m g tt=true ->
  p7 j n e d pz w0 i ws a ka b kb l f k m g tt=true:=by
 unfold p7;dsimp only
 cases beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) e) e
 . intro h;cases h
 . cases ka<;>cases kb<;>cases w0<;>simp[g6]<;>tauto
abbrev d8 (guard:ℕ) (isOr:ac) (a b:J):J :=
 let tt:=if isOr then lor a.tt b.tt else land a.tt b.tt
 let lo:=if isOr then lor a.lo b.lo else land a.lo b.lo
 let hi:=if isOr then lor a.hi b.hi else land a.hi b.hi
 let s1:=xor lo hi
 let s0:=land lo s1
 let a0:=xor s1 s0
 let xa:=if isOr then land a.a b.a else lor a.a b.a
 let yb:=if isOr then lor a.b b.b else land a.b b.b
 let zc:=lor xa yb
 ⟨tt,lo,hi,s0,s1,a0,xa,yb,zc,xor (qab guard 5) zc⟩
abbrev D3 (cell m60 guard maxNext sz pz:ℕ) (next:ℕ->ℕ->W J->ac) (ws:W J) (isOr:ac) (a b:J) (pre mid post:W J):ac :=
 h9 (sub pz (if isOr then lor (land a.b b.nc) (land b.b a.nc) else lor (land a.a b.nc) (land b.a a.nc))) fun pz0 =>
  qaa false
   (h9 (if isOr then lor a.lo b.lo else land a.lo b.lo) fun zlo =>
    h9 (if isOr then lor a.hi b.hi else land a.hi b.hi) fun zhi =>
    h9 (xor zlo zhi) fun zs1 =>
    h9 (lor (lor (lor (c0 pre) (c0 mid)) (c0 post)) zs1) fun baseZ =>
     let tt:=if isOr then lor a.tt b.tt else land a.tt b.tt
     let mkC (k:J->W J->ac):ac :=
      qaa false (h9 (land zlo zs1) fun zs0=>h9 (xor zs1 zs0) fun za0=>qaa (j3 (qab guard 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>i5 mid (m3 (f7 post)) fun m=>i5 pre m fun r=>k nw r) (j4 (qab guard 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>i5 mid (m3 (f7 post)) fun m=>i5 pre m fun r=>k nw r) isOr) (qaa (n7 tt ws) (n8 cell tt ws) isOr)
     qaa (qaa (qaa (h9 (sub (sub pz0 a.c) b.c) fun pzab=>qaa false (mkC fun nw r=>qaa (next tt pzab (nw::a::b::r)) (qaa false (next tt pzab (nw::a::b::r)) (m1 m60 (nw::a::b::r))) (beq (succ (succ sz)) maxNext)) (beq (land pzab guard) guard)) true (qaa false (h9 (sub pz0 b.c) fun pzb=>qaa false (mkC fun nw r=>next tt pzb (nw::b::r)) (beq (land pzb guard) guard)) (beq (lor baseZ b.s1) m60))) true (qaa false (h9 (sub pz0 a.c) fun pza=>qaa false (mkC fun nw r=>next tt pza (nw::a::r)) (beq (land pza guard) guard)) (beq (lor baseZ a.s1) m60))) true (qaa false (mkC fun nw r=>next tt pz0 (nw::r)) (beq baseZ m60)))
   (beq (land pz0 guard) guard)
lemma fN (m j d e sz ls pz:ℕ) (l:ℕ->ℕ->W J->ac) (ws:W J)
  (zk:succ sz=e) :
  K0 m j d (qab d 5) (b8 ws) ls pz l ws (f8 (fun _=>false) ws)=true ->
   (i4 m j d true e sz ls pz ws ws [] 0).any (fun s=>l s.ls s.pz s.ws)=true:=by
 have zb:ble (sub sz 1) e=true:=ble_eq.mpr (by change sz - 1<=e;omega);have za:ble sz e=true:=ble_eq.mpr (by omega);have z2:ble (succ sz) e=true:=ble_eq.mpr (by omega);have ze:beq sz e=false:=by cases h:beq sz e with | false=>rfl | true=>have:=beq_eq.mp h;omega
 have zd:beq (succ sz) e=true:=beq_eq.mpr zk;have zc:beq (succ (succ sz)) e=false:=by cases h:beq (succ (succ sz)) e with | false=>rfl | true=>have:=beq_eq.mp h;omega
 have v:∀ (ck':J->ac) (q:ac) a b g i f,
   ws=g.reverse++a::(i.reverse++b::f) ->
   i2 ls a.tt b.tt (if q then lor a.tt b.tt else land a.tt b.tt)=true ->
   (if q then p7 m j d (qab d 5) pz (beq (b8 ws) j) l ws
    a (beq (land (sub pz a.c) d) d) b (beq (land (sub pz b.c) d) d)
    (lor (c0 g) (c0 i)) (c0 f) g i (f8 ck' f) (lor a.tt b.tt)
    else p6 j d (qab d 5) pz (beq (b8 ws) j) l ws
    a (beq (land (sub pz a.c) d) d) b (beq (land (sub pz b.c) d) d)
    (lor (c0 g) (c0 i)) (c0 f) g i (f8 ck' f) (land a.tt b.tt))=true ->
   (k8 m j d true e sz ls pz ws a b a.s1 b.s1 (lor (c0 g) (c0 i)) (e5 g i f) f q).any (fun s=>l s.ls s.pz s.ws)=true:=by
  intro ck' q a b g i f t o h
  cases q<;>(
   simp only[p6,p7,ae,↓reduceIte] at o h;obtain ⟨zl,h⟩:=g2 h;rw[e9,e9,e9,af,af,af] at h;unfold k8
   simp only[ae,↓reduceIte,o,zl,ai,zb,za,z2,ze,zd,zc,
    aj,ak,an,ao,ap,
    k6]
   rcases h with h1 | h2 | h3 | h4
   . obtain ⟨hb,h1⟩:=g2 h1
     first | unfold O7 at h1 | unfold P0 at h1
     obtain ⟨hf,h1⟩:=g2 h1;simp only[k6] at hb
     (first | unfold j3 at h1 | unfold j4 at h1)
     simp only[l5,m9] at h1;simp only[hf,ai,ae,↓reduceIte,aq,m6,m7,af];left;left;left;exact ag.mpr ⟨hb,h1⟩
   . obtain ⟨_,h2⟩:=g2 h2;obtain ⟨hb,h2⟩:=g2 h2;simp only[k6] at hb
     first | unfold G6 at h2 | unfold G7 at h2
     obtain ⟨zh,h2⟩:=g2 h2;obtain ⟨u,h2⟩:=g2 h2;simp only[k6] at u;obtain ⟨r,h2⟩:=g2 h2;obtain ⟨hf,h2⟩:=g2 h2
     (first | unfold j3 at h2 | unfold j4 at h2);simp only[l5,m9] at h2
     simp only[hf,ai,ae,↓reduceIte,aq,m6,m7,af]
     first
     | (have hd:=C8 j (d8 d false a b) a g i (f8 ck' f);simp only[d8,ae,↓reduceIte,m9] at hd;rw[hd] at r)
     | (have hd:=C8 j (d8 d true a b) a g i (f8 ck' f);simp only[d8,↓reduceIte,m9] at hd;rw[hd] at r)
     left;left;right;exact ag.mpr ⟨ag.mpr ⟨ag.mpr ⟨zh,hb⟩,u⟩,ag.mpr ⟨r,h2⟩⟩
   . obtain ⟨_,h3⟩:=g2 h3;obtain ⟨hb,h3⟩:=g2 h3;simp only[k6] at hb
     first | unfold G6 at h3 | unfold G7 at h3
     obtain ⟨zg,h3⟩:=g2 h3;obtain ⟨u,h3⟩:=g2 h3;simp only[k6] at u;obtain ⟨r,h3⟩:=g2 h3;obtain ⟨hf,h3⟩:=g2 h3
     (first | unfold j3 at h3 | unfold j4 at h3);simp only[l5,m9] at h3
     simp only[hf,ai,ae,↓reduceIte,aq,m6,m7,af]
     first
     | (have hd:=C8 j (d8 d false a b) b g i (f8 ck' f);simp only[d8,ae,↓reduceIte,m9] at hd;rw[hd] at r)
     | (have hd:=C8 j (d8 d true a b) b g i (f8 ck' f);simp only[d8,↓reduceIte,m9] at hd;rw[hd] at r)
     left;right;exact ag.mpr ⟨ag.mpr ⟨ag.mpr ⟨zg,hb⟩,u⟩,ag.mpr ⟨r,h3⟩⟩
   . obtain ⟨zf,h4⟩:=g2 h4;have z1:b8 ws=j:=beq_eq.mp zf
     first | unfold Dm at h4 | unfold Dp at h4
     obtain ⟨z0,h4⟩:=g2 h4;obtain ⟨y,h4⟩:=g2 h4;obtain ⟨hf,h4⟩:=g2 h4
     conv at y=>arg 1;arg 1;rw[<- z1]
     (first | unfold j3 at h4 | unfold j4 at h4);simp only[l5,m9] at h4
     simp only[hf,ai,ae,↓reduceIte,aq,m6,m7,af]
     first
     | (have hc:=(V2 (d8 d false a b) a b g i f).symm;simp only[d8,ae,↓reduceIte] at hc;rw[<- t] at hc;rw[hc] at y)
     | (have hc:=(V2 (d8 d true a b) a b g i f).symm;simp only[d8,↓reduceIte] at hc;rw[<- t] at hc;rw[hc] at y)
     right;exact ag.mpr ⟨z0,ag.mpr ⟨y,h4⟩⟩)
 let ck (w:J):=beq (land (sub pz w.c) d) d
 have x:∀ (ck':J->ac) (fA fO:J->ac->J->ac->ℕ->ℕ->W J->W J->d5->ℕ->ac),
   (∀ a b p k g i f tt,fA a (ck' a) b (ck' b) p k g i f tt=true->p6 j d (qab d 5) pz (beq (b8 ws) j) l ws a (ck a) b (ck b) p k g i f tt=true) ->
   (∀ a b p k g i f tt,fO a (ck' a) b (ck' b) p k g i f tt=true->p7 m j d (qab d 5) pz (beq (b8 ws) j) l ws a (ck a) b (ck b) p k g i f tt=true) ->
   y7 ls fA fO (f8 ck' ws)=true ->
    (i4 m j d true e sz ls pz ws ws [] 0).any (fun s=>l s.ls s.pz s.ws)=true:=by
  intro ck' fA fO zn zm z
  rw[W0 ck' ls fA fO
   (fun a b p k _ _ g i f tt=>fA a (ck' a) b (ck' b) p k g i (f8 ck' (m3 f)) tt)
   (fun a b p k _ _ g i f tt=>fO a (ck' a) b (ck' b) p k g i (f8 ck' (m3 f)) tt)
   (fun _ _ _ _ _ _ _=>by simp only[j6])
   (fun _ _ _ _ _ _ _=>by simp only[j6]) ws] at z
  exact W6 m j d e sz ls pz l ws _ _
   (fun a b g i f t o h=>v ck' false a b g i f t o (by simpa only[j6,ae,↓reduceIte] using zn a b _ _ g i _ _ h))
   (fun a b g i f t o h=>v ck' true a b g i f t o (by simpa only[j6,↓reduceIte] using zm a b _ _ g i _ _ h)) z
 unfold K0
 cases n:beq (b8 ws) j
 . rw[x0];dsimp only;rw[Jf]
   cases ws.filter (fun w=>!n0 (xor j (0|||(0&&&f9 ws)|||d9 ws)) w) with
   | nil =>
    rw[X6];exact x ck _ _ (fun _ _ _ _ _ _ _ _=>by rw[n,J0];exact id) (fun _ _ _ _ _ _ _ _=>by rw[n,J2];exact id)
   | cons u1 zj =>
    cases zj with
    | nil =>
     exact x (fun _=>false) _ _
      (fun a b _ _ _ _ _ _ h=>by rw[n];cases ha:beq a.tt u1.tt<;>cases hb:beq b.tt u1.tt<;>simp only[ha,hb] at h<;>first | (rw[J0] at h;exact h) | (rw[G2] at h;exact Cp h))
      (fun a b _ _ _ _ _ _ h=>by rw[n];cases ha:beq a.tt u1.tt<;>cases hb:beq b.tt u1.tt<;>simp only[ha,hb] at h<;>first | (rw[J2] at h;exact h) | (rw[G3] at h;exact Cq h))
    | cons u2 zi =>
     cases zi with
     | nil =>
      exact x (fun _=>false) _ _
       (fun a b _ _ _ _ _ _ h=>by rw[n];cases ha:beq a.tt u1.tt<;>cases hb:beq b.tt u2.tt<;>simp only[ha,hb] at h<;>first | (rw[J0] at h;exact h) | (rw[G2] at h;exact Cp h))
       (fun a b _ _ _ _ _ _ h=>by rw[n];cases ha:beq a.tt u1.tt<;>cases hb:beq b.tt u2.tt<;>simp only[ha,hb] at h<;>first | (rw[J2] at h;exact h) | (rw[G3] at h;exact Cq h))
     | cons u3 tl3 =>
      rw[Io];exact x (fun _=>false) _ _ (fun _ _ _ _ _ _ _ _ h=>by rw[n];rw[G2] at h;exact Cp h) (fun _ _ _ _ _ _ _ _ h=>by rw[n];rw[G3] at h;exact Cq h)
 . rw[X6];exact x ck _ _ (fun _ _ _ _ _ _ _ _=>by rw[n];exact id) (fun _ _ _ _ _ _ _ _=>by rw[n];exact id)
lemma fM (l j e d ls pz:ℕ) (k:ℕ->ℕ->W J->ac) (ws:W J) :
  P5 l j e (qab e 5) (b8 ws) ls pz k ws (f8 (fun _=>false) ws)=true ->
   (i4 l j e true d d ls pz ws ws [] 0).any (fun s=>k s.ls s.pz s.ws)=true:=by
 have u:ble (sub d 1) d=true:=ble_eq.mpr (by change d - 1<=d;omega);have t:ble d d=true:=ble_eq.mpr (le_refl _);have r:ble (succ d) d=false:=by cases h:ble (succ d) d with | false=>rfl | true=>have:=ble_eq.mp h;omega
 have w:beq d d=true:=beq_eq.mpr rfl;have v:beq (succ d) d=false:=by cases h:beq (succ d) d with | false=>rfl | true=>have:=beq_eq.mp h;omega
 unfold P5
 cases beq (b8 ws) j
 . intro x
   rw[W0 (fun _=>false) ls _ _
    (fun a b y p _ _ g i f tt=>N6 j e (qab e 5) pz k ws a b y p g i (f8 (fun _=>false) (m3 f)) tt)
    (fun a b y p _ _ g i f tt=>N8 l j e (qab e 5) pz k ws a b y p g i (f8 (fun _=>false) (m3 f)) tt)
    (fun _ _ _ _ _ _ _=>by simp only[j6])
    (fun _ _ _ _ _ _ _=>by simp only[j6]) ws] at x
   refine W6 l j e d d ls pz k ws _ _ ?_ ?_ x
   all_goals (
    intro a b g i f _ q h;dsimp only[N6,N8] at h;simp only[j6] at h;obtain ⟨hb,h⟩:=g2 h;obtain ⟨z,h⟩:=g2 h;obtain ⟨m,h⟩:=g2 h;obtain ⟨n,h⟩:=g2 h;obtain ⟨hf,h⟩:=g2 h;simp only[k6] at hb m;rw[e9] at m
    (first | unfold j3 at h | unfold j4 at h);simp only[l5,m9] at h
    unfold k8
    simp only[ae,↓reduceIte,q,z,hf,ai,u,t,r,w,v,
     aj,ak,al,an,ao,ap,
     k6,aq,bc,m6,m7,af,bq]
    first
    | (have hd:=U8 j (d8 e false a b) g i (f8 (fun _=>false) f);simp only[d8,ae,↓reduceIte,m9] at hd;rw[hd] at n)
    | (have hd:=U8 j (d8 e true a b) g i (f8 (fun _=>false) f);simp only[d8,↓reduceIte,m9] at hd;rw[hd] at n)
    left;left;exact ag.mpr ⟨ag.mpr ⟨hb,m⟩,ag.mpr ⟨n,h⟩⟩)
 . rw[Y1];unfold Dw;refine W6 l j e d d ls pz k ws _ _ ?_ ?_
   all_goals (
    intro a b g i f _ q h;dsimp only at h;obtain ⟨z,h⟩:=g2 h;rw[e9,af] at h;unfold k8
    simp only[ae,↓reduceIte,q,z,ai,u,t,r,w,v,
     aj,ak,al,an,ao,ap,
     k6]
    rcases h with h1 | z2
    . obtain ⟨hb,h1⟩:=g2 h1;simp only[k6] at hb;obtain ⟨m,h1⟩:=g2 h1;simp only[k6] at m;obtain ⟨n,h1⟩:=g2 h1;obtain ⟨hf,h1⟩:=g2 h1
      (first | unfold j3 at h1 | unfold j4 at h1);simp only[l5,j6] at h1
      simp only[hf,ai,ae,↓reduceIte,aq,bc,m6,m7,af,bq]
      first
      | (have hd:=V6 j (d8 e false a b) g i (f7 f);simp only[d8,ae,↓reduceIte,j6] at hd;rw[hd] at n)
      | (have hd:=V6 j (d8 e true a b) g i (f7 f);simp only[d8,↓reduceIte,j6] at hd;rw[hd] at n)
      rw[e9] at m;left;left;exact ag.mpr ⟨ag.mpr ⟨hb,m⟩,ag.mpr ⟨n,h1⟩⟩
    . rw[e9,af] at z2;rcases z2 with h2 | h3
      . obtain ⟨o,h2⟩:=g2 h2;obtain ⟨z1,h2⟩:=g2 h2;obtain ⟨hf,h2⟩:=g2 h2
        (first | unfold j3 at h2 | unfold j4 at h2);simp only[l5,j6] at h2
        simp only[hf,ai,ae,↓reduceIte,aq,bc,m6,m7,af,bq]
        first
        | (have hc:=(C9 (d8 e false a b) a g i f).symm;simp only[d8,ae,↓reduceIte] at hc;rw[hc] at o)
        | (have hc:=(C9 (d8 e true a b) a g i f).symm;simp only[d8,↓reduceIte] at hc;rw[hc] at o)
        left;right;exact ag.mpr ⟨z1,ag.mpr ⟨o,h2⟩⟩
      . obtain ⟨o,h3⟩:=g2 h3;obtain ⟨z0,h3⟩:=g2 h3;obtain ⟨hf,h3⟩:=g2 h3
        (first | unfold j3 at h3 | unfold j4 at h3);simp only[l5,j6] at h3
        simp only[hf,ai,ae,↓reduceIte,aq,bc,m6,m7,af,bq]
        first
        | (have hc:=(C9 (d8 e false a b) b g i f).symm;simp only[d8,ae,↓reduceIte] at hc;rw[hc] at o)
        | (have hc:=(C9 (d8 e true a b) b g i f).symm;simp only[d8,↓reduceIte] at hc;rw[hc] at o)
        right;exact ag.mpr ⟨z0,ag.mpr ⟨o,h3⟩⟩)
lemma fP (m n f d sz ls pz:ℕ) (k:ℕ->ℕ->W J->ac) (ws:W J)
  (hsz:succ sz < d) :
  P6 m n f (qab f 5) ls pz (beq (succ (succ sz)) d) k ws (f7 ws)=true ->
   (i4 m n f true d sz ls pz ws ws [] 0).any (fun s=>k s.ls s.pz s.ws)=true:=by
 have u:ble (sub sz 1) d=true:=ble_eq.mpr (by change sz - 1<=d;omega);have t:ble sz d=true:=ble_eq.mpr (by omega);have r:ble (succ sz) d=true:=ble_eq.mpr (by omega);have w:beq sz d=false:=by cases h:beq sz d with | false=>rfl | true=>have:=beq_eq.mp h;omega
 have v:beq (succ sz) d=false:=by cases h:beq (succ sz) d with | false=>rfl | true=>have:=beq_eq.mp h;omega
 have o:∀ (l:ac) a b i j e,
   ws=i.reverse++a::(j.reverse++b::e) ->
   i2 ls a.tt b.tt (if l then lor a.tt b.tt else land a.tt b.tt)=true ->
   D3 m n f d sz pz k ws l a b i j e=true ->
   (k8 m n f true d sz ls pz ws a b a.s1 b.s1 (lor (c0 i) (c0 j)) (e5 i j e) e l).any (fun s=>k s.ls s.pz s.ws)=true:=by
  intro l a b i j e _ g h
  cases l<;>(
   simp only[D3,ae,↓reduceIte] at g h;rw[f5] at h;obtain ⟨z,h⟩:=g2 h;rw[f5,f5,f5,f5,e9,e9,e9,af,af,af] at h;unfold k8
   simp only[ae,↓reduceIte,g,z,ai,u,t,r,w,v,
    aj,ak,an,ao,ap,
    k6]
   rcases h with h1 | h2 | h3 | h4
   . obtain ⟨hb,h1⟩:=g2 h1;obtain ⟨hf,h1⟩:=g2 h1;simp only[k6] at hb;rw[f5,f5] at h1;(first | unfold j3 at h1 | unfold j4 at h1);simp only[l5,j6] at h1;simp only[hf,ai,ae,↓reduceIte,aq,m6,m7,af];left;left;left;exact ag.mpr ⟨hb,h1⟩
   . obtain ⟨hb,h2⟩:=g2 h2;simp only[k6] at hb;rw[f5] at h2;obtain ⟨y,h2⟩:=g2 h2;obtain ⟨hf,h2⟩:=g2 h2;rw[f5,f5] at h2;(first | unfold j3 at h2 | unfold j4 at h2);simp only[l5,j6] at h2;simp only[hf,ai,ae,↓reduceIte,aq,m6,m7,af];left;left;right;exact ag.mpr ⟨ag.mpr ⟨y,hb⟩,h2⟩
   . obtain ⟨hb,h3⟩:=g2 h3;simp only[k6] at hb;rw[f5] at h3;obtain ⟨x,h3⟩:=g2 h3;obtain ⟨hf,h3⟩:=g2 h3;rw[f5,f5] at h3;(first | unfold j3 at h3 | unfold j4 at h3);simp only[l5,j6] at h3;simp only[hf,ai,ae,↓reduceIte,aq,m6,m7,af];left;right;exact ag.mpr ⟨ag.mpr ⟨x,hb⟩,h3⟩
   . rw[f5] at h4;obtain ⟨q,h4⟩:=g2 h4;obtain ⟨hf,h4⟩:=g2 h4;rw[f5,f5] at h4;(first | unfold j3 at h4 | unfold j4 at h4);simp only[l5,j6] at h4;simp only[hf,ai,ae,↓reduceIte,aq,m6,m7,af];right;rw[ah];refine ⟨q,?_⟩
     cases hc:beq (succ (succ sz)) d
     . simp only[hc,ae,↓reduceIte] at h4 ⊢;exact h4
     . simp only[hc,↓reduceIte] at h4 ⊢;obtain ⟨z0,h4⟩:=g2 h4;exact ag.mpr ⟨z0,h4⟩)
 unfold P6
 exact W6 m n f d sz ls pz k ws _ _
  (fun a b i j e p g h=>o false a b i j e p g (by simpa only[D3,f5,ae,↓reduceIte] using h))
  (fun a b i j e p g h=>o true a b i j e p g (by simpa only[D3,f5,↓reduceIte] using h))
lemma fC (f i m g e k2:ℕ) (p:ac×g7) :
  l7 f i m g e (succ (succ (succ k2))) p.1 p.2.ls p.2.pz p.2.ws=true ->
   (x5 i p.2.ws||(u6 f g e (succ (succ k2)) p).any
    (fun q=>l7 f i m g e (succ (succ k2)) q.1 q.2.ls q.2.pz q.2.ws))=true:=by
 cases s:p.1
 . unfold l7 u6;simp only[s,ae,↓reduceIte,aj,an,V9];unfold X7;simp only[e9,Y0,m8,af];intro h;rcases h with hg | d
   . exact inl hg
   . right;obtain ⟨r,d⟩:=g2 d;obtain ⟨o,d⟩:=g2 d;simp only[o,↓reduceIte,qan,bs]
     cases n:beq (h7 p.2.ws) (succ (succ (succ (succ k2))))
     . rw[n] at d
       have w:h7 p.2.ws<=succ (succ (succ k2)):=by
        have h1:=ble_eq.mp r
        have hne:h7 p.2.ws≠succ (succ (succ (succ k2))):=fun he=>by
         rw[beq_eq.mpr he] at n;cases n
        omega
       rw[Iy f g e (succ (succ (succ k2))) (h7 p.2.ws) p.2.ls p.2.pz _ p.2.ws w] at d;exact d
     . rw[n] at d;rw[beq_eq.mp n];rw[W3 f g e (succ (succ (succ k2))) p.2.ls p.2.pz _ p.2.ws] at d;exact d
 . unfold l7 u6;simp only[s,↓reduceIte,ai,ao,V9];unfold Y2;simp only[e9,Y0,Y1,Je,m8,af];intro h;rcases h with hg | d
   . exact inl hg
   . right;obtain ⟨r,d⟩:=g2 d;have hle_all:h7 p.2.ws<=succ (succ (succ (succ k2))):=ble_eq.mp r
     cases j:beq (h7 p.2.ws) (succ (succ (succ (succ k2))))
     . rw[j] at d;simp only[↓reduceIte,ae,aq,qan,bs,af]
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
           . left;exact fP f g e (succ (succ (succ k2))) (h7 p.2.ws) p.2.ls p.2.pz _ p.2.ws v hb
           . right;exact Dk f g e (d0 false p.2.ws) (succ (succ (succ k2))) (h7 p.2.ws) p.2.ls p.2.pz true _ p.2.ws (by omega) (ble_eq.mpr (by omega)).symm p.2.ws [] hu
         . rw[k] at d;rw[af] at d;have t:succ (h7 p.2.ws)=succ (succ (succ k2)):=beq_eq.mp k;rcases d with hb | hu
           . left;exact fN f g e (succ (succ (succ k2))) (h7 p.2.ws) p.2.ls p.2.pz _ p.2.ws t (by simpa[m8] using hb)
           . right;exact Dk f g e (d0 false p.2.ws) (succ (succ (succ k2))) (h7 p.2.ws) p.2.ls p.2.pz true _ p.2.ws (by omega) (ble_eq.mpr (by omega)).symm p.2.ws [] hu
       . rw[l] at d;rw[af] at d;have u:h7 p.2.ws=succ (succ (succ k2)):=beq_eq.mp l;rcases d with hb | hu
         . left;rw[u];exact fM f g e (succ (succ (succ k2))) p.2.ls p.2.pz _ p.2.ws (by simpa[m8] using hb)
         . right
           have y:false=ble (succ (h7 p.2.ws)) (succ (succ (succ k2))):=by
            cases x:ble (succ (h7 p.2.ws)) (succ (succ (succ k2))) with
            | false=>rfl
            | true=>have:=ble_eq.mp x;omega
           exact Dk f g e (d0 false p.2.ws) (succ (succ (succ k2))) (h7 p.2.ws) p.2.ls p.2.pz false _ p.2.ws (by omega) y p.2.ws [] hu
     . rw[j] at d;obtain ⟨o,d⟩:=g2 d;simp only[o,↓reduceIte,qan,bs];rw[beq_eq.mp j];rw[W3 f g e (succ (succ (succ k2))) p.2.ls p.2.pz _ p.2.ws] at d;exact d
lemma cH (f d g i e k2:ℕ) (ps:W (ac×g7))
  (k:ps.all (fun p=>!x5 d p.2.ws)=true)
  (j:(ps.flatMap (u6 f i e (succ (succ k2)))).all
   (fun q=>!l7 f d g i e (succ (succ k2)) q.1 q.2.ls q.2.pz q.2.ws)=true) :
  ps.all (fun p=>!l7 f d g i e (succ (succ (succ k2))) p.1 p.2.ls p.2.pz p.2.ws)=true:=by
 rw[bt] at k j ⊢;intro p hp;have hg:x5 d p.2.ws=false:=by simpa using k p hp
 rw[cj]
 cases h:l7 f d g i e (succ (succ (succ k2))) p.1 p.2.ls p.2.pz p.2.ws
 . rfl
 . exfalso;have l:=fC f d g i e k2 p h;rw[hg,ao,bz] at l;obtain ⟨q,hq,m⟩:=l;have hm:q ∈ ps.flatMap (u6 f i e (succ (succ k2))):=List.mem_flatMap.mpr ⟨p,hp,hq⟩;have:=j q hm;simp[m] at this
lemma V4 (g d f h e k2:ℕ) (rs:W g7)
  (j:rs.all (fun s=>!x5 d s.ws)=true)
  (i:(rs.flatMap (fun s=>u6 g h e (succ (succ k2)) (true,s))).all
   (fun q=>!l7 g d f h e (succ (succ k2)) q.1 q.2.ls q.2.pz q.2.ws)=true) :
  rs.all (fun s=>!l7 g d f h e (succ (succ (succ k2))) true s.ls s.pz s.ws)=true:=by
 have h1:=cH g d f h e k2 (rs.map (fun s=>(true,s)))
  (by simpa[List.all_map,Function.comp] using j)
  (by simpa[List.flatMap_map,Function.comp] using i)
 simpa[List.all_map,Function.comp] using h1
def f6 (ws:W J):ℕ:=qad (motive:=fun _=>ℕ) 0 (fun x _ ih=>add x.c ih) ws
def z8 (f d e k:ℕ) (l:W J):ac:=!l.isEmpty&&ble l.length (k+1)&&beq (land (sub e (f6 l)) d) d&&beq (d0 (!beq l.length (k+1)) l) f&&(if beq l.length k then m1 f l else true)
end FastEval
section Soundness
def P2 (x L:ℕ) (P:ℕ->Prop):Prop:=x < 64^L/\∀ l < L,c5 x l<=1/\(c5 x l=1->P l)
structure d6 (M:ℕ) (pairs:W (ℕ×ℕ)) (lanes:W (ℕ×ℕ)) (w:J):Prop where
 sub:w.tt&&&M=w.tt
 hlo:w.lo=t7 pairs w.tt
 hhi:w.hi=t6 pairs w.tt
 hs1:w.s1=w.lo^^^w.hi
 hs0:w.s0=w.lo&&&w.s1
 ha0:w.a0=w.s1^^^w.s0
 ha:P2 w.a lanes.length (fun l=>w.tt&&&(lanes.getD l (0,0)).1=0)
 hb:P2 w.b lanes.length (fun l=>w.tt&&&(lanes.getD l (0,0)).1=(lanes.getD l (0,0)).1)
 hc:w.c=w.a|||w.b
 hnc:w.nc=o3 lanes.length^^^w.c
lemma n6 {M:ℕ} {e:W (ℕ×ℕ)} {d:W (ℕ×ℕ)} {w:J}
  (hw:d6 M e d w) :
  P2 w.c d.length (fun l=>g4 (d.getD l (0,0)).1 w.tt=true):=by
 refine ⟨hw.hc ▸ v4 hw.ha.1 hw.hb.1,fun l hl=>?_⟩;rw[hw.hc,q0];have ⟨i,h⟩:=hw.ha.2 l hl;have ⟨g,f⟩:=hw.hb.2 l hl;obtain ⟨h1,h2⟩:=Dx i g;refine ⟨h1,fun he=>(w8 _ _).mpr ?_⟩;rcases h2 he with ha | hb
 . exact inl (h ha)
 . exact inr (f hb)
lemma n5 {M:ℕ} {d:W (ℕ×ℕ)} {e:W (ℕ×ℕ)} {w:J}
  (hw:d6 M d e w) (r:ℕ) :
  w.s0.testBit r=if h:r < d.length then (w.tt.testBit d[r].1&&!w.tt.testBit d[r].2) else false:=by
 rw[hw.hs0,hw.hs1,hw.hlo,hw.hhi,ar,ay,v6,v5];split_ifs with hr
 . cases w.tt.testBit d[r].1<;>cases w.tt.testBit d[r].2<;>rfl
 . rfl
lemma n1 {M:ℕ} {d:W (ℕ×ℕ)} {e:W (ℕ×ℕ)} {w:J}
  (hw:d6 M d e w) (r:ℕ) :
  w.s1.testBit r=if h:r < d.length then (w.tt.testBit d[r].1 != w.tt.testBit d[r].2) else false:=by
 rw[hw.hs1,hw.hlo,hw.hhi,ay,v6,v5];split_ifs with hr
 . cases w.tt.testBit d[r].1<;>cases w.tt.testBit d[r].2<;>rfl
 . rfl
lemma y4 {M:ℕ} {d:W (ℕ×ℕ)} {e:W (ℕ×ℕ)} {w:J}
  (hw:d6 M d e w) (r:ℕ) :
  w.a0.testBit r=if h:r < d.length then (!w.tt.testBit d[r].1&&w.tt.testBit d[r].2) else false:=by
 rw[hw.ha0,hw.hs0,hw.hs1,hw.hlo,hw.hhi,ay,ar,ay,v6,v5];split_ifs with hr
 . cases w.tt.testBit d[r].1<;>cases w.tt.testBit d[r].2<;>rfl
 . rfl
lemma eH {M:ℕ} {d:W (ℕ×ℕ)} {e:W (ℕ×ℕ)} {w:J}
  (hw:d6 M d e w):w.s0|||w.a0=w.s1:=by
 rw[hw.ha0,hw.hs0];apply aw;intro r;simp only[au,ay,ar]
 cases w.lo.testBit r<;>cases w.s1.testBit r<;>rfl
lemma gD {M:ℕ} {e:W (ℕ×ℕ)} {d:W (ℕ×ℕ)} {a b:J}
  (ha:d6 M e d a) (hb:d6 M e d b) :
  let tt:=a.tt&&&b.tt
  let lo:=a.lo&&&b.lo
  let hi:=a.hi&&&b.hi
  let s1:=lo^^^hi
  let s0:=lo&&&s1
  let a0:=s1^^^s0
  let xa:=a.a|||b.a
  let xb:=a.b&&&b.b
  let xc:=xa|||xb
  d6 M e d ⟨tt,lo,hi,s0,s1,a0,xa,xb,xc,o3 d.length^^^xc⟩:=by
 refine ⟨?_,?_,?_,rfl,rfl,rfl,?_,?_,rfl,rfl⟩
 . rw[u4,ha.sub,hb.sub]
 . rw[ha.hlo,hb.hlo,fZ]
 . rw[ha.hhi,hb.hhi,fX]
 . refine ⟨v4 ha.ha.1 hb.ha.1,fun l hl=>?_⟩;rw[q0];have ⟨u1,uP⟩:=ha.ha.2 l hl;have ⟨v1,vP⟩:=hb.ha.2 l hl;obtain ⟨h1,h2⟩:=Dx u1 v1;refine ⟨h1,fun he=>?_⟩;dsimp only;rw[u4];rcases h2 he with h | h
   . rw[uP h,Nat.zero_and]
   . rw[vP h,Nat.and_zero]
 . refine ⟨w6 ha.hb.1,fun l hl=>?_⟩;rw[w9];have ⟨u1,uP⟩:=ha.hb.2 l hl;have ⟨v1,vP⟩:=hb.hb.2 l hl;obtain ⟨h1,h2⟩:=X9 u1 v1;refine ⟨h1,fun he=>?_⟩;dsimp only;rw[u4,uP (h2 he).1,vP (h2 he).2,cm]
lemma gY {M:ℕ} {e:W (ℕ×ℕ)} {d:W (ℕ×ℕ)} {a b:J}
  (ha:d6 M e d a) (hb:d6 M e d b) :
  let tt:=a.tt|||b.tt
  let lo:=a.lo|||b.lo
  let hi:=a.hi|||b.hi
  let s1:=lo^^^hi
  let s0:=lo&&&s1
  let a0:=s1^^^s0
  let xa:=a.a&&&b.a
  let xb:=a.b|||b.b
  let xc:=xa|||xb
  d6 M e d ⟨tt,lo,hi,s0,s1,a0,xa,xb,xc,o3 d.length^^^xc⟩:=by
 refine ⟨?_,?_,?_,rfl,rfl,rfl,?_,?_,rfl,rfl⟩
 . rw[v7,ha.sub,hb.sub]
 . rw[ha.hlo,hb.hlo,gW]
 . rw[ha.hhi,hb.hhi,gF]
 . refine ⟨w6 ha.ha.1,fun l hl=>?_⟩;rw[w9];have ⟨u1,uP⟩:=ha.ha.2 l hl;have ⟨v1,vP⟩:=hb.ha.2 l hl;obtain ⟨h1,h2⟩:=X9 u1 v1;refine ⟨h1,fun he=>?_⟩;dsimp only;rw[v7,uP (h2 he).1,vP (h2 he).2];rfl
 . refine ⟨v4 ha.hb.1 hb.hb.1,fun l hl=>?_⟩;rw[q0];have ⟨u1,uP⟩:=ha.hb.2 l hl;have ⟨v1,vP⟩:=hb.hb.2 l hl;obtain ⟨h1,h2⟩:=Dx u1 v1;refine ⟨h1,fun he=>?_⟩;dsimp only;rw[v7];rcases h2 he with h | h
   . rw[uP h,bl,D0 (by rw[bn,cm])]
   . rw[vP h,D0 (by rw[bn,cm])]
lemma gE {M:ℕ} {d:W (ℕ×ℕ)} {e:W (ℕ×ℕ)} {a:J}
  (j:∀ pq ∈ d,M.testBit pq.1=true/\M.testBit pq.2=true)
  (f:∀ p ∈ e,p.1&&&M=p.1)
  (ha:d6 M d e a) :
  let k:=2^d.length - 1
  let lo:=k^^^a.lo
  let hi:=k^^^a.hi
  d6 M d e ⟨M^^^a.tt,lo,hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 . apply aw;intro r;have i:=congrArg (fun n=>n.testBit r) ha.sub;simp only[ar,ay] at i ⊢;revert i;cases M.testBit r<;>cases a.tt.testBit r<;>simp
 . rw[ha.hlo,gA (fun pq h=>(j pq h).1)]
 . rw[ha.hhi,fY (fun pq h=>(j pq h).2)]
 . rw[ha.hs1];apply aw;intro r;simp only[ay]
   cases (2^d.length - 1).testBit r<;>cases a.lo.testBit r<;>cases a.hi.testBit r<;>rfl
 . rw[ha.ha0,ha.hs0,ha.hs1,ha.hlo,ha.hhi];apply aw;intro r;simp only[ar,ay,ax,v6,v5]
   by_cases hr:r < d.length
   . simp only[hr,↓reduceDIte,decide_true]
     cases a.tt.testBit d[r].1<;>cases a.tt.testBit d[r].2<;>rfl
   . simp[hr]
 . rw[ha.ha0];apply aw;intro r;simp only[ay]
   cases a.s1.testBit r<;>cases a.s0.testBit r<;>rfl
 . refine ⟨ha.hb.1,fun l hl=>?_⟩;obtain ⟨h1,hP⟩:=ha.hb.2 l hl;refine ⟨h1,fun he=>?_⟩
   have g:e.getD l (0,0) ∈ e:=by
    rw[cw,cx hl];exact cc hl
   dsimp only;rw[O1 (f _ g),hP he,Nat.xor_self]
 . refine ⟨ha.ha.1,fun l hl=>?_⟩;obtain ⟨h1,hP⟩:=ha.ha.2 l hl;refine ⟨h1,fun he=>?_⟩
   have g:e.getD l (0,0) ∈ e:=by
    rw[cw,cx hl];exact cc hl
   dsimp only;rw[O1 (f _ g),hP he,Nat.xor_zero]
 . rw[ha.hc,bl]
 . exact ha.hnc
lemma eS {M:ℕ} {o:W (ℕ×ℕ)} {e:W (ℕ×ℕ)} {a b:J} {pz:ℕ}
  (z0:∀ p ∈ e,p.1≠0)
  (ha:d6 M o e a) (hb:d6 M o e b)
  (m:pz < 64^e.length)
  (g:∀ l < e.length,32<=c5 pz l)
  (v:∀ l < e.length,c5 pz l<=62)
  (r:ac) :
  (if r then sub pz (lor (land a.b b.nc) (land b.b a.nc))
   else sub pz (lor (land a.a b.nc) (land b.a a.nc))) =
  (pz+(a.c&&&b.c)) - ((if r then a.a&&&b.a else a.a|||b.a)|||(if r then a.b|||b.b else a.b&&&b.b)):=by
 have n:∀ (w:J),d6 M o e w->∀ l < e.length,¬(c5 w.a l=1/\c5 w.b l=1):=by
  intro w hw l hl ⟨h1,h2⟩
  have z1:e.getD l (0,0) ∈ e:=by
   rw[cw,cx hl];exact cc hl
  have h0:=(hw.ha.2 l hl).2 h1;have hM:=(hw.hb.2 l hl).2 h2;exact z0 _ z1 (hM.symm.trans h0)
 have hnc_lt_a:a.nc < 64^e.length:=ha.hnc ▸ Jd (Dc _) (n6 ha).1;have hnc_lt_b:b.nc < 64^e.length:=hb.hnc ▸ Jd (Dc _) (n6 hb).1;have x:a.c < 64^e.length:=(n6 ha).1;have hbc_lt:b.c < 64^e.length:=(n6 hb).1
 have j:=Cr e.length pz (a.c&&&b.c) m (w6 x) (fun l hl=>by
  rw[w9];have:=v l hl;have:=((n6 ha).2 l hl).1;have:=((n6 hb).2 l hl).1;have:=(X9 (by omega:c5 a.c l<=1) (by omega:c5 b.c l<=1)).1;omega)
 cases r<;>simp only[↓reduceIte,ae,i0,i7]
 . set d:=(a.a&&&b.nc)|||(b.a&&&a.nc)
   set zc:=(a.a|||b.a)|||(a.b&&&b.b)
   have q:d < 64^e.length:=v4 (w6 ha.ha.1) (w6 hb.ha.1);have k:zc < 64^e.length:=v4 (v4 ha.ha.1 hb.ha.1) (w6 ha.hb.1)
   have f:∀ l < e.length,c5 d l<=1/\c5 d l+c5 (a.c&&&b.c) l=c5 zc l:=by
    intro l hl;have h1:=(ha.ha.2 l hl).1;have h2:=(ha.hb.2 l hl).1;have h3:=(hb.ha.2 l hl).1;have h4:=(hb.hb.2 l hl).1;have h5:=n a ha l hl;have h6:=n b hb l hl;have u:=eJ h1 h2 h3 h4 h5 h6
    have t:c5 a.nc l=1^^^(c5 a.a l|||c5 a.b l):=by
     rw[ha.hnc,ha.hc,O6,N3 _ _ hl,q0]
    have s:c5 b.nc l=1^^^(c5 b.a l|||c5 b.b l):=by
     rw[hb.hnc,hb.hc,O6,N3 _ _ hl,q0]
    have z:c5 a.c l=c5 a.a l|||c5 a.b l:=by rw[ha.hc,q0]
    have y:c5 b.c l=c5 b.a l|||c5 b.b l:=by rw[hb.hc,q0]
    simpa[d,zc,q0,w9,t,s,z,y] using u
   have i:=m4 e.length pz d m q (fun l hl=>by
    have:=g l hl;have:=(f l hl).1;omega)
   have h:=m4 e.length (pz+(a.c&&&b.c)) zc j.1 k (fun l hl=>by
    rw[j.2 l hl];have:=g l hl;have:=(f l hl).1;have:=(f l hl).2;omega)
   exact Iq e.length _ _ i.1 h.1 (fun l hl=>by
    change c5 (pz - d) l=c5 (pz+(a.c&&&b.c) - zc) l;rw[i.2 l hl,h.2 l hl,j.2 l hl];have:=g l hl;have:=(f l hl).1;have:=(f l hl).2;omega)
 . set d:=(a.b&&&b.nc)|||(b.b&&&a.nc)
   set zc:=(a.a&&&b.a)|||(a.b|||b.b)
   have q:d < 64^e.length:=v4 (w6 ha.hb.1) (w6 hb.hb.1);have k:zc < 64^e.length:=v4 (w6 ha.ha.1) (v4 ha.hb.1 hb.hb.1)
   have f:∀ l < e.length,c5 d l<=1/\c5 d l+c5 (a.c&&&b.c) l=c5 zc l:=by
    intro l hl;have h1:=(ha.ha.2 l hl).1;have h2:=(ha.hb.2 l hl).1;have h3:=(hb.ha.2 l hl).1;have h4:=(hb.hb.2 l hl).1;have h5:=n a ha l hl;have h6:=n b hb l hl;have u:=eQ h1 h2 h3 h4 h5 h6
    have t:c5 a.nc l=1^^^(c5 a.a l|||c5 a.b l):=by
     rw[ha.hnc,ha.hc,O6,N3 _ _ hl,q0]
    have s:c5 b.nc l=1^^^(c5 b.a l|||c5 b.b l):=by
     rw[hb.hnc,hb.hc,O6,N3 _ _ hl,q0]
    have z:c5 a.c l=c5 a.a l|||c5 a.b l:=by rw[ha.hc,q0]
    have y:c5 b.c l=c5 b.a l|||c5 b.b l:=by rw[hb.hc,q0]
    simpa[d,zc,q0,w9,t,s,z,y] using u
   have i:=m4 e.length pz d m q (fun l hl=>by
    have:=g l hl;have:=(f l hl).1;omega)
   have h:=m4 e.length (pz+(a.c&&&b.c)) zc j.1 k (fun l hl=>by
    rw[j.2 l hl];have:=g l hl;have:=(f l hl).1;have:=(f l hl).2;omega)
   exact Iq e.length _ _ i.1 h.1 (fun l hl=>by
    change c5 (pz - d) l=c5 (pz+(a.c&&&b.c) - zc) l;rw[i.2 l hl,h.2 l hl,j.2 l hl];have:=g l hl;have:=(f l hl).1;have:=(f l hl).2;omega)
lemma cK {M:ℕ} {e:W (ℕ×ℕ)} {d:W (ℕ×ℕ)} {a b:J}
  (ha:d6 M e d a) (hb:d6 M e d b) (f:ac) :
  ∀ l < d.length,
   let za:=if f then a.a&&&b.a else a.a|||b.a
   let zb:=if f then a.b|||b.b else a.b&&&b.b
   let zc:=za|||zb
   c5 (a.c&&&b.c) l<=c5 zc l:=by
 intro l hl;have h1:=(ha.ha.2 l hl).1;have h2:=(ha.hb.2 l hl).1;have h3:=(hb.ha.2 l hl).1;have h4:=(hb.hb.2 l hl).1;rw[ha.hc,hb.hc]
 cases f<;>simp only[↓reduceIte,ae,w9,q0]
 . exact cZ h1 h2 h3 h4
 . exact dM h1 h2 h3 h4
lemma fT (M p q a b z:ℕ) (hz:z ∈ e8 M a b)
  (hd:z.testBit p≠z.testBit q) :
  a.testBit p≠a.testBit q\/b.testBit p≠b.testBit q:=by
 simp only[e8,bi,bh,bj] at hz
 rcases hz.1 with rfl | rfl<;>revert hd <;>
  simp only[ar,au] <;>
  cases a.testBit p<;>cases a.testBit q<;>cases b.testBit p<;>cases b.testBit q<;>simp
lemma gC (M p q:ℕ) (hp:M.testBit p=true) (hq:M.testBit q=true)
  (a z:ℕ) (hz:z ∈ g5 M a) (hd:z.testBit p≠z.testBit q) :
  a.testBit p≠a.testBit q:=by
 simp only[g5,bi,bj] at hz;rcases hz with ⟨rfl,_⟩;revert hd;simp only[ay,hp,hq]
 cases a.testBit p<;>cases a.testBit q<;>simp
lemma J5 (M p q a b z:ℕ) (hz:z ∈ e8 M a b)
  (hd:z.testBit p=true/\z.testBit q=false) :
  (a.testBit p=true/\a.testBit q=false)\/(b.testBit p=true/\b.testBit q=false):=by
 simp only[e8,bi,bh,bj] at hz
 rcases hz.1 with rfl | rfl<;>revert hd <;>
  simp only[ar,au] <;>
  cases a.testBit p<;>cases a.testBit q<;>cases b.testBit p<;>cases b.testBit q<;>simp
lemma fJ (M p q a b z:ℕ) (hz:z ∈ e8 M a b)
  (hd:z.testBit p=false/\z.testBit q=true) :
  (a.testBit p=false/\a.testBit q=true)\/(b.testBit p=false/\b.testBit q=true):=by
 simp only[e8,bi,bh,bj] at hz
 rcases hz.1 with rfl | rfl<;>revert hd <;>
  simp only[ar,au] <;>
  cases a.testBit p<;>cases a.testBit q<;>cases b.testBit p<;>cases b.testBit q<;>simp
lemma I4 {M f:ℕ} {e:W (ℕ×ℕ)} {i:W (ℕ×ℕ)}
  (hp:∀ pq ∈ e,M.testBit pq.1=true/\f.testBit pq.1=true /\
            M.testBit pq.2=true/\f.testBit pq.2=false)
  {nu:ℕ} {zs:W ℕ} {ws:W J} (k:∀ w ∈ ws,d6 M e i w)
  (h:j2 (e8 M) (g5 M) f nu zs (ws.map J.tt).toFinset) :
  d0 true ws=2^e.length - 1:=by
 apply aw;intro r;rw[m5,ax]
 by_cases hr:r < e.length
 . simp only[hr,decide_true,bz];have g:=hp _ (cc hr);have l:f.testBit e[r].1≠f.testBit e[r].2:=by simp[g.2.1,g.2.2.2]
   obtain ⟨t,ht,hd⟩:=cA (fun w=>w.testBit e[r].1≠w.testBit e[r].2)
    l (fT M e[r].1 e[r].2) (gC M e[r].1 e[r].2 g.1 g.2.2.1) h
   obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp ht);refine ⟨w,hw,?_⟩;change w.s1.testBit r=true;rw[n1 (k w hw)];simp[hr,hd]
 . simp only[hr,decide_false]
   cases h1:ws.any (fun w=>(e7 true w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,hw,j⟩:=bz.mp h1;change w.s1.testBit r=true at j;rw[n1 (k w hw)] at j;simp[hr] at j
lemma Cv {M e:ℕ} {d:W (ℕ×ℕ)} {f:W (ℕ×ℕ)}
  (hp:∀ pq ∈ d,M.testBit pq.1=true/\e.testBit pq.1=true /\
            M.testBit pq.2=true/\e.testBit pq.2=false)
  {zs:W ℕ} {ws:W J} (i:∀ w ∈ ws,d6 M d f w)
  (h:j2 (e8 M) (g5 M) e 0 zs (ws.map J.tt).toFinset) :
  d0 false ws=2^d.length - 1:=by
 apply aw;intro r;rw[m5,ax]
 by_cases hr:r < d.length
 . simp only[hr,decide_true,bz];have j:=hp _ (cc hr);have k:e.testBit d[r].1=true/\e.testBit d[r].2=false:=⟨j.2.1,j.2.2.2⟩
   obtain ⟨t,ht,hd⟩:=cB (fun w=>w.testBit d[r].1=true/\w.testBit d[r].2=false)
    k (J5 M d[r].1 d[r].2) h
   obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp ht);refine ⟨w,hw,?_⟩;change w.s0.testBit r=true;rw[n5 (i w hw)];simp[hr,hd.1,hd.2]
 . simp only[hr,decide_false]
   cases h1:ws.any (fun w=>(e7 false w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,hw,g⟩:=bz.mp h1;change w.s0.testBit r=true at g;rw[n5 (i w hw)] at g;simp[hr] at g
lemma G4 {M e:ℕ} {d:W (ℕ×ℕ)} {g:W (ℕ×ℕ)}
  (hp:∀ pq ∈ d,M.testBit pq.1=true/\e.testBit pq.1=true /\
            M.testBit pq.2=true/\e.testBit pq.2=false)
  {k nu:ℕ} {zs:W ℕ} {ws:W J} (n:(ws.map J.tt).Nodup)
  (l:∀ w ∈ ws,d6 M d g w)
  (h:j2 (e8 M) (g5 M) e nu zs (ws.map J.tt).toFinset)
  (hle:zs.length<=k) (hc:ws.length=k+1) :
  d0 false ws=2^d.length - 1:=by
 have f:=p3 h;rw[bR n,cb,hc] at f;have j:zs.length=k:=by omega
 apply aw;intro r;rw[m5,ax]
 by_cases hr:r < d.length
 . simp only[hr,decide_true,bz];have m:=hp _ (cc hr);have o:e.testBit d[r].1=true/\e.testBit d[r].2=false:=⟨m.2.1,m.2.2.2⟩
   obtain ⟨t,ht,hd⟩:=Cu (fun w=>w.testBit d[r].1=true/\w.testBit d[r].2=false)
    o (J5 M d[r].1 d[r].2) h (by rw[bR n,cb,hc,j])
   obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp ht);refine ⟨w,hw,?_⟩;change w.s0.testBit r=true;rw[n5 (l w hw)];simp[hr,hd.1,hd.2]
 . simp only[hr,decide_false]
   cases h1:ws.any (fun w=>(e7 false w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,hw,i⟩:=bz.mp h1;change w.s0.testBit r=true at i;rw[n5 (l w hw)] at i;simp[hr] at i
lemma Cm {M j:ℕ} {d:W (ℕ×ℕ)}
  (hp:∀ pq ∈ d,M.testBit pq.1=true/\j.testBit pq.1=true /\
            M.testBit pq.2=true/\j.testBit pq.2=false) :
  ∀ (zs:W ℕ) (nu:ℕ) (s:ad ℕ),j2 (e8 M) (g5 M) j nu zs s->s.card=zs.length ->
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
       . rw[Finset.insert_comm,qah ha'] at hc;have:=ct b e;omega
       . rw[qah hb'] at hc;have:=ct a e;omega
      have k:(insert z e).card=zs.length+1:=by
       rw[bv q];omega
      refine ⟨s,∅,de _,qau _,qaj _,fun r hr=>?_⟩;have o:=hp _ (cc hr)
      obtain ⟨w,hw,hd⟩:=Cu (fun w=>w.testBit d[r].1=true/\w.testBit d[r].2=false)
       ⟨o.2.1,o.2.2.2⟩ (J5 M d[r].1 d[r].2) t k
      rcases bh.mp hw with rfl | hw'
      . rcases J5 M d[r].1 d[r].2 a b w hz hd with h1 | h2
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
            . subst v;rcases J5 M d[r].1 d[r].2 a b w hz z2 with h1 | h2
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
              . subst v;rcases fJ M d[r].1 d[r].2 a b w hz z1 with h1 | h2
                . exact inr ⟨a,by simp,h1⟩
                . exact inr ⟨b,by simp,h2⟩
              . exact inr ⟨w,by simp[v,hw],z1⟩
        . have g:R' ⊆ e:=fun u hu=>(bh.mp (hR' hu)).resolve_left (fun he=>zb (he ▸ hu));have f:S' ⊆ e:=fun u hu=>(bh.mp (hS' hu)).resolve_left (fun he=>za (he ▸ hu));exact ⟨R',S',g.trans (fun u hu=>hs' ▸ by simp[hu]),f.trans (fun u hu=>hs' ▸ by simp[hu]),n,z0⟩
  . have q:z ∉ e:=fun hm=>y (hs ▸ bw _ hm);have l:=p3 t;rw[bv q] at l;have hs':s=insert a e:=by rw[hs];ext x;simp
    have i:a ∉ e:=by
     intro hm;rw[hs',qah hm] at hc;simp only[bg] at hc;omega
    have zk:s.card=e.card+1:=by rw[hs',bv i]
    have k:(insert z e).card=zs.length+1:=by
     rw[bv q];simp only[bg] at hc;omega
    have zi:z=M^^^a:=bj.mp (bi.mp hz).1
    refine ⟨e,{a},fun u hu=>hs' ▸ by simp[hu],Finset.singleton_subset_iff.mpr (hs' ▸ by simp),
     Finset.disjoint_singleton_right.mpr i,fun r hr=>?_⟩
    have o:=hp _ (cc hr)
    obtain ⟨w,hw,hd⟩:=Cu (fun w=>w.testBit d[r].1=true/\w.testBit d[r].2=false)
     ⟨o.2.1,o.2.2.2⟩ (J5 M d[r].1 d[r].2) t k
    rcases bh.mp hw with rfl | hw'
    . right;refine ⟨a,dd _,?_⟩;rw[zi,ay,ay,o.1,o.2.2.1] at hd
      cases ha1:a.testBit d[r].1<;>cases ha2:a.testBit d[r].2<;>simp_all
    . exact inl ⟨w,hw',hd⟩
lemma Ij {M:ℕ} {e:W (ℕ×ℕ)} {z1:W (ℕ×ℕ)}
  (ws:W J) (h:∀ w ∈ ws,d6 M e z1 w)
  (R S:ad ℕ)
  (hR:R ⊆ (ws.map J.tt).toFinset) (hS:S ⊆ (ws.map J.tt).toFinset) (q:Disjoint R S)
  (z:∀ r (hr:r < e.length),
   (∃ u ∈ R,u.testBit e[r].1=true/\u.testBit e[r].2=false) \/
   (∃ u ∈ S,u.testBit e[r].1=false/\u.testBit e[r].2=true)) :
  m1 (2^e.length - 1) ws=true:=by
 rw[O4,ah]
 set z0:=2^e.length - 1
 set d:=z0^^^d9 ws
 have y:∀ w ∈ ws,land d w.s0≠0->w.tt ∈ R:=by
  intro w hw o
  have z2:∃ r,(d&&&w.s0).testBit r=true:=by
   by_contra v;push Not at v;apply o;apply aw;intro r;have h0:(d&&&w.s0).testBit r=false:=by cases hb:(d&&&w.s0).testBit r with | false=>rfl | true=>exact absurd hb (v r)
   rw[i0,cp,h0]
  obtain ⟨r,f⟩:=z2;rw[ar,ah] at f;have l:=f.2;rw[n5 (h w hw)] at l;split_ifs at l with hr;rw[ah,cj] at l;have j:w.s1.testBit r=true:=by rw[n1 (h w hw)];simp[hr,l.1,l.2]
  have k:(d9 ws).testBit r=false:=by
   have ho:=f.1;simp only[d,z0,ay,ax,hr,decide_true] at ho
   cases hd:(d9 ws).testBit r<;>simp[hd] at ho ⊢
  rcases z r hr with ⟨u,hu,g,i⟩ | ⟨u,hu,g,i⟩
  . obtain ⟨w',hw',rfl⟩:=az.mp (aF.mp (hR hu));have hw'_s1:w'.s1.testBit r=true:=by rw[n1 (h w' hw')];simp[hr,g,i]
    have p:=N4 ws r k w hw w' hw' j hw'_s1;exact p ▸ hu
  . exfalso;obtain ⟨w',hw',rfl⟩:=az.mp (aF.mp (hS hu));have hw'_s1:w'.s1.testBit r=true:=by rw[n1 (h w' hw')];simp[hr,g,i]
    have p:=N4 ws r k w hw w' hw' j hw'_s1;rw[<- p,l.1] at g;cases g
 have x:∀ w ∈ ws,land d w.a0≠0->w.tt ∈ S:=by
  intro w hw o
  have z2:∃ r,(d&&&w.a0).testBit r=true:=by
   by_contra v;push Not at v;apply o;apply aw;intro r;have h0:(d&&&w.a0).testBit r=false:=by cases hb:(d&&&w.a0).testBit r with | false=>rfl | true=>exact absurd hb (v r)
   rw[i0,cp,h0]
  obtain ⟨r,f⟩:=z2;rw[ar,ah] at f;have m:=f.2;rw[y4 (h w hw)] at m;split_ifs at m with hr;rw[ah,cj] at m;have j:w.s1.testBit r=true:=by rw[n1 (h w hw)];simp[hr,m.1,m.2]
  have k:(d9 ws).testBit r=false:=by
   have ho:=f.1;simp only[d,z0,ay,ax,hr,decide_true] at ho
   cases hd:(d9 ws).testBit r<;>simp[hd] at ho ⊢
  rcases z r hr with ⟨u,hu,g,i⟩ | ⟨u,hu,g,i⟩
  . exfalso;obtain ⟨w',hw',rfl⟩:=az.mp (aF.mp (hR hu));have hw'_s1:w'.s1.testBit r=true:=by rw[n1 (h w' hw')];simp[hr,g,i]
    have p:=N4 ws r k w hw w' hw' j hw'_s1;rw[<- p,m.1] at g;cases g
  . obtain ⟨w',hw',rfl⟩:=az.mp (aF.mp (hS hu));have hw'_s1:w'.s1.testBit r=true:=by rw[n1 (h w' hw')];simp[hr,g,i]
    have p:=N4 ws r k w hw w' hw' j hw'_s1;exact p ▸ hu
 constructor
 . rw[bt];intro w hw;unfold n0;rw[af]
   by_cases h1:land d w.s0=0
   . exact inl (beq_eq.mpr h1)
   . right;apply beq_eq.mpr;by_contra h2;exact cz.mp q (y w hw h1) (x w hw h2)
 . rw[beq_eq];apply aw;intro r;rw[dR,ax]
   by_cases hr:r < e.length
   . simp only[hr,decide_true,bz];rcases z r hr with ⟨u,hu,g,i⟩ | ⟨u,hu,g,i⟩
     . obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp (hR hu));refine ⟨w,hw,?_⟩
       have s:beq (land d w.a0) 0=true:=beq_eq.mpr (by
        by_contra o;exact cz.mp q hu (x w hw o))
       unfold z6;simp only[s,↓reduceIte]
       by_cases t:beq (land d w.s0) 0=true
       . simp only[t,↓reduceIte];rw[n1 (h w hw)];simp[hr,g,i]
       . simp only[t,ae,↓reduceIte];rw[n5 (h w hw)];simp[hr,g,i]
     . obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp (hS hu));refine ⟨w,hw,?_⟩
       have t:beq (land d w.s0) 0=true:=beq_eq.mpr (by
        by_contra o;exact Finset.disjoint_right.mp q hu (y w hw o))
       unfold z6;simp only[t,↓reduceIte]
       by_cases s:beq (land d w.a0) 0=true
       . simp only[s,↓reduceIte];rw[n1 (h w hw)];simp[hr,g,i]
       . simp only[s,ae,↓reduceIte];rw[y4 (h w hw)];simp[hr,g,i]
   . simp only[hr,decide_false]
     cases ha:ws.any (fun w=>(z6 d w).testBit r)
     . rfl
     . exfalso;obtain ⟨w,hw,n⟩:=bz.mp ha;unfold z6 at n;split_ifs at n
       . rw[n1 (h w hw)] at n;simp[hr] at n
       . rw[y4 (h w hw)] at n;simp[hr] at n
       . rw[n5 (h w hw)] at n;simp[hr] at n
lemma Cs {M d:ℕ} {f:W (ℕ×ℕ)} {l:W (ℕ×ℕ)}
  (hp:∀ pq ∈ f,M.testBit pq.1=true/\d.testBit pq.1=true /\
            M.testBit pq.2=true/\d.testBit pq.2=false)
  {k nu:ℕ} {zs:W ℕ} {ws:W J} (m:(ws.map J.tt).Nodup)
  (j:∀ w ∈ ws,d6 M f l w)
  (h:j2 (e8 M) (g5 M) d nu zs (ws.map J.tt).toFinset)
  (hle:zs.length<=k) (hc:ws.length=k) :
  m1 (2^f.length - 1) ws=true:=by
 have g:=p3 h;rw[bR m,cb,hc] at g
 by_cases htight:zs.length+1=k
 . have o:=G4 hp m j h (Nat.le_refl _) (by omega);refine Ij ws j (ws.map J.tt).toFinset ∅ (de _) (qau _) (qaj _) (fun r hr=>?_);left;have i:=congrArg (fun x=>x.testBit r) o;rw[m5,ax] at i;simp only[hr,decide_true,bz] at i;obtain ⟨w,hw,e⟩:=i;change w.s0.testBit r=true at e;rw[n5 (j w hw)] at e;simp only[hr,↓reduceDIte,ah,cj] at e;exact ⟨w.tt,aF.mpr (az.mpr ⟨w,hw,rfl⟩),e.1,e.2⟩
 . have p:zs.length=k:=by omega
   obtain ⟨R,S,hR,hS,n,q⟩ :=
    Cm hp zs nu (ws.map J.tt).toFinset h (by rw[bR m,cb,hc,p])
   exact Ij ws j R S hR hS n q
lemma dS {M j:ℕ} {d:W (ℕ×ℕ)} {p:W (ℕ×ℕ)}
  (hp:∀ pq ∈ d,M.testBit pq.1=true/\j.testBit pq.1=true /\
            M.testBit pq.2=true/\j.testBit pq.2=false)
  {k nu:ℕ} {zs:W ℕ} {nw:J} {r:W J} (z0:((nw::r).map J.tt).Nodup)
  (s:∀ w ∈ nw::r,d6 M d p w)
  (h:j2 (e8 M) (g5 M) j nu zs ((nw::r).map J.tt).toFinset)
  (hle:zs.length<=k) (hc:(nw::r).length=k) :
  (beq (lor (d0 true r) nw.s0) (2^d.length - 1) ||
   beq (lor (d0 true r) nw.a0) (2^d.length - 1))=true:=by
 have o:=p3 h;rw[bR z0,cb,hc] at o
 have t:∃ R S:ad ℕ,R ⊆ ((nw::r).map J.tt).toFinset/\S ⊆ ((nw::r).map J.tt).toFinset/\Disjoint R S /\
   ∀ i (hi:i < d.length),
    (∃ u ∈ R,u.testBit d[i].1=true/\u.testBit d[i].2=false) \/
    (∃ u ∈ S,u.testBit d[i].1=false/\u.testBit d[i].2=true):=by
  by_cases htight:zs.length+1=k
  . have z2:=G4 hp z0 s h (Nat.le_refl _) (by omega);refine ⟨((nw::r).map J.tt).toFinset,∅,de _,qau _,qaj _,fun i hi=>?_⟩;left;have q:=congrArg (fun x=>x.testBit i) z2;rw[m5,ax] at q;simp only[hi,decide_true,bz] at q;obtain ⟨w,hw,n⟩:=q;change w.s0.testBit i=true at n;rw[n5 (s w hw)] at n;simp only[hi,↓reduceDIte,ah,cj] at n;exact ⟨w.tt,aF.mpr (az.mpr ⟨w,hw,rfl⟩),n.1,n.2⟩
  . exact Cm hp zs nu _ h (by rw[bR z0,cb,hc];omega)
 obtain ⟨R,S,hR,hS,z1,z⟩:=t;have e:=s nw (by simp);have g:∀ w ∈ r,d6 M d p w:=fun w hw=>s w (by simp[hw])
 have y:∀ i,d.length<=i->(d0 true r).testBit i=false:=fun i hi=>by
  rw[m5];simp only[qao];intro w hw;change ¬ w.s1.testBit i=true;rw[n1 (g w hw)];simp[show ¬ i < d.length by omega]
 rw[af,beq_eq,beq_eq]
 by_cases v:nw.tt ∈ R
 . left;apply aw;intro i;rw[i7,au,ax]
   by_cases hi:i < d.length
   . simp only[hi,decide_true,af];rcases z i hi with ⟨u,hu,m,l⟩ | ⟨u,hu,m,l⟩
     . obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp (hR hu));rcases aN.mp hw with rfl | f
       . right;rw[n5 e];simp[hi,m,l]
       . left;rw[m5,bz];refine ⟨w,f,?_⟩;change w.s1.testBit i=true;rw[n1 (g w f)];simp[hi,m,l]
     . obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp (hS hu));rcases aN.mp hw with rfl | f
       . exact absurd hu (cz.mp z1 v)
       . left;rw[m5,bz];refine ⟨w,f,?_⟩;change w.s1.testBit i=true;rw[n1 (g w f)];simp[hi,m,l]
   . simp only[hi,decide_false,y i (cy hi),ao];rw[n5 e];simp[hi]
 . right;apply aw;intro i;rw[i7,au,ax]
   by_cases hi:i < d.length
   . simp only[hi,decide_true,af];rcases z i hi with ⟨u,hu,m,l⟩ | ⟨u,hu,m,l⟩
     . obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp (hR hu));rcases aN.mp hw with rfl | f
       . exact absurd hu v
       . left;rw[m5,bz];refine ⟨w,f,?_⟩;change w.s1.testBit i=true;rw[n1 (g w f)];simp[hi,m,l]
     . obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp (hS hu));rcases aN.mp hw with rfl | f
       . right;rw[y4 e];simp[hi,m,l]
       . left;rw[m5,bz];refine ⟨w,f,?_⟩;change w.s1.testBit i=true;rw[n1 (g w f)];simp[hi,m,l]
   . simp only[hi,decide_false,y i (cy hi),ao];rw[y4 e];simp[hi]
lemma Ix {M j:ℕ} {d:W (ℕ×ℕ)} {s:W (ℕ×ℕ)}
  (hp:∀ pq ∈ d,M.testBit pq.1=true/\j.testBit pq.1=true /\
            M.testBit pq.2=true/\j.testBit pq.2=false)
  {k nu:ℕ} {zs:W ℕ} {nw kw:J} {r:W J} (z2:((nw::kw::r).map J.tt).Nodup)
  (v:∀ w ∈ nw::kw::r,d6 M d s w)
  (h:j2 (e8 M) (g5 M) j nu zs ((nw::kw::r).map J.tt).toFinset)
  (hle:zs.length<=k) (hc:(nw::kw::r).length=k) :
  E1 (2^d.length - 1) (d0 true r) nw.s0 nw.a0 kw.s0 kw.a0=true:=by
 have q:=p3 h;rw[bR z2,cb,hc] at q
 have z:∃ R S:ad ℕ,R ⊆ ((nw::kw::r).map J.tt).toFinset/\S ⊆ ((nw::kw::r).map J.tt).toFinset/\Disjoint R S /\
   ∀ i (hi:i < d.length),
    (∃ u ∈ R,u.testBit d[i].1=true/\u.testBit d[i].2=false) \/
    (∃ u ∈ S,u.testBit d[i].1=false/\u.testBit d[i].2=true):=by
  by_cases htight:zs.length+1=k
  . have za:=G4 hp z2 v h (Nat.le_refl _) (by omega);refine ⟨((nw::kw::r).map J.tt).toFinset,∅,de _,qau _,qaj _,fun i hi=>?_⟩;left;have y:=congrArg (fun x=>x.testBit i) za;rw[m5,ax] at y;simp only[hi,decide_true,bz] at y;obtain ⟨w,hw,m⟩:=y;change w.s0.testBit i=true at m;rw[n5 (v w hw)] at m;simp only[hi,↓reduceDIte,ah,cj] at m;exact ⟨w.tt,aF.mpr (az.mpr ⟨w,hw,rfl⟩),m.1,m.2⟩
  . exact Cm hp zs nu _ h (by rw[bR z2,cb,hc];omega)
 obtain ⟨R,S,hR,hS,l,zc⟩:=z;have e:=v nw (by simp);have f:=v kw (by simp);have n:∀ w ∈ r,d6 M d s w:=fun w hw=>v w (by simp[hw])
 have zb:∀ i,d.length<=i->(d0 true r).testBit i=false:=fun i hi=>by
  rw[m5];simp only[qao];intro w hw;change ¬ w.s1.testBit i=true;rw[n1 (n w hw)];simp[show ¬ i < d.length by omega]
 have g:∀ (b1 b2:ac),
   (b1=true->nw.tt ∉ S)->(b1=false->nw.tt ∉ R) ->
   (b2=true->kw.tt ∉ S)->(b2=false->kw.tt ∉ R) ->
   lor (lor (d0 true r) (if b1 then nw.s0 else nw.a0)) (if b2 then kw.s0 else kw.a0)=2^d.length - 1:=by
  intro b1 b2 zd ze zf zg;apply aw;intro i;rw[i7,i7,au,au,ax]
  by_cases hi:i < d.length
  . simp only[hi,decide_true,af];rcases zc i hi with ⟨u,hu,p,o⟩ | ⟨u,hu,p,o⟩
    . obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp (hR hu));rcases aN.mp hw with rfl | hw'
      . cases b1;· exact absurd hu (ze rfl)
        . left;right;simp only[↓reduceIte];rw[n5 e];simp[hi,p,o]
      . rcases aN.mp hw' with rfl | t
        . cases b2;· exact absurd hu (zg rfl)
          . right;simp only[↓reduceIte];rw[n5 f];simp[hi,p,o]
        . left;left;rw[m5,bz];refine ⟨w,t,?_⟩;change w.s1.testBit i=true;rw[n1 (n w t)];simp[hi,p,o]
    . obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp (hS hu));rcases aN.mp hw with rfl | hw'
      . cases b1;· left;right;simp only[↓reduceIte,ae];rw[y4 e];simp[hi,p,o]
        . exact absurd hu (zd rfl)
      . rcases aN.mp hw' with rfl | t
        . cases b2;· right;simp only[↓reduceIte,ae];rw[y4 f];simp[hi,p,o]
          . exact absurd hu (zf rfl)
        . left;left;rw[m5,bz];refine ⟨w,t,?_⟩;change w.s1.testBit i=true;rw[n1 (n w t)];simp[hi,p,o]
  . simp only[hi,decide_false,zb i (cy hi),ao]
    cases b1<;>cases b2<;>simp only[↓reduceIte,ae]
    . rw[y4 e,y4 f];simp[hi]
    . rw[y4 e,n5 f];simp[hi]
    . rw[n5 e,y4 f];simp[hi]
    . rw[n5 e,n5 f];simp[hi]
 unfold E1;simp only[e9,af,beq_eq]
 by_cases z0:nw.tt ∈ R<;>by_cases z1:kw.tt ∈ R
 . left;exact g true true (fun _=>cz.mp l z0) (by simp) (fun _=>cz.mp l z1) (by simp)
 . right;left;exact g true false (fun _=>cz.mp l z0) (by simp) (by simp) (fun _=>z1)
 . right;right;left;exact g false true (by simp) (fun _=>z0) (fun _=>cz.mp l z1) (by simp)
 . right;right;right;exact g false false (by simp) (fun _=>z0) (by simp) (fun _=>z1)
lemma Cw {M d:ℕ} {nb:ac} {zs:W ℕ} {ws:W J}
  (j:(ws.map J.tt).Nodup)
  (h:j2 (e8 M) (g5 M) d nb.toNat zs (ws.map J.tt).toFinset) (s:zs.length<=1) :
  x6 nb d (M^^^d) ws=true:=by
 cases zs with
 | nil =>
  obtain ⟨a,rfl,ha⟩:=V5 j h;simp[x6,ha]
 | cons z zs =>
  have p:zs=[]:=qag (by simp only[bg] at s;omega);subst p
  rcases h with ⟨s',⟨⟨A,e,⟨a,b,u,rfl,hz⟩,i,hs,rfl⟩,f⟩ |
            ⟨n,⟨A,e,⟨a,rfl,hz⟩,i,hs,rfl⟩,f⟩⟩
  . change insert z e={d} at f;have k:z ∉ e:=fun hm=>i (hs ▸ bw _ hm)
    have m:e=∅:=by
     have hc:=congrArg Finset.card f;rw[bv k,cd] at hc;exact Finset.card_eq_zero.mp (by omega)
    subst m;have l:z=d:=Finset.singleton_injective (by simpa using f);subst l;have hs':(ws.map J.tt).toFinset={a,b}:=by simpa using hs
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
     . rcases hz.1 with he | he<;>simp[x6,e9,h1,h2,<- he]
     . rcases hz.1 with he | he
       . simp only[x6,e9,af,beq_eq,i0];left;rw[h1,h2,bo,<- he]
       . simp only[x6,e9,af,beq_eq,i7];right;rw[h1,h2,bl,<- he]
  . cases nb with
    | false=>simp at n
    | true =>
     change insert z e={d} at f;have k:z ∉ e:=fun hm=>i (hs ▸ bw _ hm)
     have m:e=∅:=by
      have hc:=congrArg Finset.card f;rw[bv k,cd] at hc;exact Finset.card_eq_zero.mp (by omega)
     subst m;have l:z=d:=Finset.singleton_injective (by simpa using f);subst l;have hs':(ws.map J.tt).toFinset={a}:=by simpa using hs
     obtain ⟨x,rfl,hx⟩:=V5 j hs';simp only[g5,bi,bj] at hz
     have t:a=M^^^z:=by
      have:=congrArg (M^^^·) hz.1;simpa[<- qaH] using this.symm
     simp[x6,e9,hx,t]
lemma Is {M e:ℕ} {nb:ac} {zs:W ℕ} {ws:W J}
  (xd:(ws.map J.tt).Nodup) (zu:∀ w ∈ ws,w.tt&&&M=w.tt) (xb:e≠0) (xa:e≠M)
  (h:j2 (e8 M) (g5 M) e nb.toNat zs (ws.map J.tt).toFinset) (hle:zs.length<=2) :
  B5 nb M e (M^^^e) ws=true:=by
 have j:∀ a:ℕ,a&&&M=a->(M^^^a)&&&a=0/\(M^^^a)|||a=M:=by
  intro a ha;constructor
  . apply aw;intro r;have hr:=congrArg (fun n=>n.testBit r) ha;simp only[ar,ay,cp] at hr ⊢;revert hr;cases M.testBit r<;>cases a.testBit r<;>simp
  . apply aw;intro r;have hr:=congrArg (fun n=>n.testBit r) ha;simp only[ar,au,ay] at hr ⊢;revert hr;cases M.testBit r<;>cases a.testBit r<;>simp
 by_cases h1:zs.length<=1
 . have zw:=Cw xd h h1
   cases ws with
   | nil=>simp[x6] at zw
   | cons a t =>
    cases t with
    | nil=>simpa[B5,x6] using zw
    | cons b t2 =>
     cases t2 with
     | nil =>
      simp only[x6,e9,af,beq_eq] at zw;simp only[B5,e9,af,beq_eq];rcases zw with h | h
      . right;right;left;exact h
      . right;right;right;left;exact h
     | cons _ _=>simp[x6] at zw
 . have zy:zs.length=2:=by omega
   have ze:=p3 h;rw[bR xd,cb,zy] at ze
   match zs,zy with
   | [z1,z2],_ =>
    have xv:∃ za o s1 i1,
      za.toNat+o.toNat<=nb.toNat /\
      t1 (e8 M) (g5 M) za (ws.map J.tt).toFinset z1 s1 /\
      t1 (e8 M) (g5 M) o s1 z2 i1/\i1={e}:=by
     rcases h with ⟨s1,⟨hs1,⟨i1,⟨zj,zd⟩ | ⟨xu,zj,zd⟩⟩⟩ | ⟨xw,hs1,⟨i1,⟨zj,zd⟩ | ⟨xu,zj,zd⟩⟩⟩⟩
     . exact ⟨false,false,s1,i1,by simp,hs1,zj,zd⟩
     . exact ⟨false,true,s1,i1,by simp;omega,hs1,zj,zd⟩
     . exact ⟨true,false,s1,i1,by simp;omega,hs1,zj,zd⟩
     . exact ⟨true,true,s1,i1,by cases nb<;>simp at xw xu,hs1,zj,zd⟩
    obtain ⟨za,o,s1,i1,zh,⟨A1,d,z,xk,hs0,rfl⟩,⟨A2,zr,s,xj,hs1,rfl⟩,zd⟩:=xv;have xr:z2 ∉ zr:=fun hm=>xj (hs1 ▸ bw _ hm)
    have xt:zr=∅:=by
     have hc:=congrArg Finset.card zd;rw[bv xr,cd] at hc;exact Finset.card_eq_zero.mp (by omega)
    subst xt;have hz2g:z2=e:=Finset.singleton_injective (by simpa using zd);subst z2;have hs1':insert z1 d=A2:=by simpa using hs1
    have zl:z1 ∉ d:=fun hm=>xk (hs0 ▸ bw _ hm)
    have x2:ws≠[]:=by
     intro he;subst he;simp only[List.map_nil,List.toFinset_nil] at hs0
     cases za
     . rcases z with ⟨a,_,_,rfl,_⟩;exact absurd (hs0 ▸ bx _ (by simp):a ∈ (∅:ad ℕ)) (Finset.notMem_empty a)
     . rcases z with ⟨a,rfl,_⟩;exact absurd (hs0 ▸ bx _ (by simp):a ∈ (∅:ad ℕ)) (Finset.notMem_empty a)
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
       simp only[B5,e9,af,beq_eq,i0,i7];rcases zn with rfl | rfl<;>rcases hw with rfl | rfl<;>rcases zi with h | h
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
         have h1:=bj.mp (bi.mp l).1;rw[<- xi] at h1;have:=congrArg (M^^^·) h1;simpa[<- qaH] using this.symm
        simp only[B5,e9,af,beq_eq,i0,i7,u8];rcases zn with he | he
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
        simp only[B5,e9,af,beq_eq,i0,i7,u8];rcases xp with rfl | rfl<;>rcases hw with rfl | rfl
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
        rw[xg];ext q;simp only[qaq,bh,bj];tauto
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
       simp only[B5,e9,af,beq_eq,i0,i7]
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
def h8 (ws:W J) (l:ℕ):ℕ:=(ws.map fun w=>c5 w.c l).sum
lemma cR {M:ℕ} {e:W (ℕ×ℕ)} {d:W (ℕ×ℕ)}
  {ws:W J} (k:(ws.map J.tt).Nodup) (i:∀ w ∈ ws,d6 M e d w)
  {l:ℕ} (hl:l < d.length) :
  h8 ws l<=((ws.map J.tt).toFinset.filter (fun t=>g4 (d.getD l (0,0)).1 t=true)).card:=by
 induction ws with
 | nil=>simp[h8]
 | cons w f ih =>
  have hnd':=bf.mp k;have g:=i w (by simp);have h:∀ x ∈ f,d6 M e d x:=fun x hx=>i x (ch _ hx);have iht:=ih hnd'.2 h;have ⟨hc1,m⟩:=(n6 g).2 l hl;simp only[h8,bL,da,qae,qap]
  have j:w.tt ∉ (f.map J.tt).toFinset.filter (fun t=>g4 (d.getD l (0,0)).1 t=true) :=
   fun hm=>hnd'.1 (aF.mp (bi.mp hm).1)
  by_cases hf:g4 (d.getD l (0,0)).1 w.tt=true
  . simp only[hf,↓reduceIte,bv j];unfold h8 at iht;omega
  . have n:c5 w.c l=0:=by
     by_contra hne;exact hf (m (by omega))
    simp only[hf,n,Nat.zero_add];exact iht
def t4 (f:ℕ->ad ℕ) (d:W (ℕ×ℕ)) (k nu pz:ℕ) (ws:W J):Prop :=
 pz < 64^d.length /\
 ∀ l < d.length,
  let e:=(d.getD l (0,0)).1
  let lb_l:=(d.getD l (0,0)).2
  c5 pz l<=62 /\
  ∃ u un:ℕ,∃ av:ad ℕ,
   un+nu<=1 /\
   n4 (e8 e) (g5 e) u un (f e) av /\
   (∀ w ∈ ws,k7 e av (w.tt&&&e)) /\
   c5 pz l+lb_l+h8 ws l=32+u+k
lemma dD {d:ℕ->ad ℕ} {e:W (ℕ×ℕ)} {k f nu2 pz:ℕ} {ws:W J}
  (h:t4 d e k nu2 pz ws) (hle:f<=nu2) :
  t4 d e k f pz ws:=by
 refine ⟨h.1,fun l hl=>?_⟩;obtain ⟨j,u,un,av,hun,hr,i,g⟩:=h.2 l hl;exact ⟨j,u,un,av,by omega,hr,i,g⟩
lemma I6 {M e:ℕ} {avM_fn:ℕ->ad ℕ} {n:W (ℕ×ℕ)} {d:W (ℕ×ℕ)}
  (s:∀ p ∈ d,p.1&&&M=p.1/\e&&&p.1≠0/\e&&&p.1≠p.1 /\
   1<=p.2/\¬ l6 (e8 p.1) (g5 p.1) (e&&&p.1) (p.2 - 1) 1 (avM_fn p.1))
  {k nu pz:ℕ} {zs:W ℕ} {ws:W J}
  (z2:(ws.map J.tt).Nodup) (y:∀ w ∈ ws,d6 M n d w)
  (j:t4 avM_fn d k nu pz ws)
  (z0:j2 (e8 M) (g5 M) e nu zs (ws.map J.tt).toFinset) (hle:zs.length<=k) :
  pz&&&g0 d.length=g0 d.length:=by
 rw[w7 d.length pz j.1];intro l hl
 have v:d.getD l (0,0) ∈ d:=by
  rw[cw,cx hl];exact cc hl
 obtain ⟨f,q,o,hlb1,z1⟩:=s _ v;obtain ⟨_,u,un,av,z,r,h,heq⟩:=j.2 l hl
 have i:∀ t ∈ (ws.map J.tt).toFinset,k7 (d.getD l (0,0)).1 av (t&&&(d.getD l (0,0)).1):=by
  intro t ht;obtain ⟨w,hw,rfl⟩:=az.mp (aF.mp ht);exact h w hw
 obtain ⟨m,hm_le,x⟩:=Ia f q o zs nu (ws.map J.tt).toFinset av z0 i;have g:=Iw r x
 have hge_lb:(d.getD l (0,0)).2<=u+m:=by
  by_contra hlt;exact z1 (X0 g (by omega) z)
 have hfc:=cR z2 y hl;omega
lemma cN {k m i:ℕ} {d:ac} {g sz ls pz:ℕ} {ws l:W J} {a b:J} :
  ∀ (l1 j:W J) (e:ℕ) (f:W J) (c:g7),
   (c ∈ k8 k m i d g sz ls pz ws a b (e7 d a) (e7 d b)
      (lor e (d0 d l1)) (e5 l (l1.reverse++j) f) f false \/
    c ∈ k8 k m i d g sz ls pz ws a b (e7 d a) (e7 d b)
      (lor e (d0 d l1)) (e5 l (l1.reverse++j) f) f true) ->
   c ∈ l4 k m i d g sz ls pz ws a (e7 d a) l (l1++(b::f)) j e:=by
 intro l1;induction l1 with
 | nil =>
  intro j e f c hc;simp only[cq,l4,bp,List.reverse_nil,D5,i7,cs] at hc ⊢;rcases hc with h | h
  . exact inl (inl h)
  . exact inl (inr h)
 | cons y ys ih =>
  intro j e f c hc;simp only[ci,l4,bp];right;apply ih (y::j) (lor e (e7 d y)) f c;simpa[be,bd,o7,i7,bk] using hc
lemma cO {j k h:ℕ} {d:ac} {g sz ls pz:ℕ} {ws:W J} {a b:J} :
  ∀ (l0 i:W J) (e:ℕ) (l1 f:W J) (c:g7),
   (c ∈ k8 j k h d g sz ls pz ws a b (e7 d a) (e7 d b)
      (lor (lor e (d0 d l0)) (d0 d l1)) (e5 (l0.reverse++i) l1.reverse f) f false \/
    c ∈ k8 j k h d g sz ls pz ws a b (e7 d a) (e7 d b)
      (lor (lor e (d0 d l0)) (d0 d l1)) (e5 (l0.reverse++i) l1.reverse f) f true) ->
   c ∈ i4 j k h d g sz ls pz ws (l0++(a::(l1++(b::f)))) i e:=by
 intro l0;induction l0 with
 | nil =>
  intro i e l1 f c hc;simp only[cq,i4,bp,List.reverse_nil,D5,i7,cs] at hc ⊢;left;exact cN l1 [] e f c (by simpa using hc)
 | cons y ys ih =>
  intro i e l1 f c hc;simp only[ci,i4,bp];right;apply ih (y::i) (lor e (e7 d y)) l1 f c;simpa[be,bd,o7,i7,bk] using hc
lemma dX {i j g:ℕ} {f sz ls pz:ℕ} {ws:W J} {a:J} :
  ∀ (l0 h:W J) (d:ℕ) (e:W J) (c:g7),
   c ∈ J3 i j g f sz ls pz ws a (lor d (d0 false l0)) ((l0.reverse++h).reverse++e) e ->
   c ∈ x7 i j g f sz ls pz ws (l0++(a::e)) h d:=by
 intro l0;induction l0 with
 | nil =>
  intro h d e c hc;simp only[cq,x7,bp,List.reverse_nil,D5,i7,cs] at hc ⊢;left;exact hc
 | cons y ys ih =>
  intro h d e c hc;simp only[ci,x7,bp];right;apply ih (y::h) (lor d y.s0) e c;simpa[be,bd,o7,e7,i7,bk] using hc
lemma Jg {l1 l2:W J} (hp:l1.Perm l2) (l:ℕ):h8 l1 l=h8 l2 l :=
 (hp.map _).sum_eq
lemma bZ {M:ℕ} {y:ℕ->ad ℕ} {zh:W (ℕ×ℕ)} {e:W (ℕ×ℕ)}
  {k nu pz:ℕ} {ws r:W J} {a b nw:J} (m:ac)
  (j:d6 M zh e a) (n:d6 M zh e b)
  (s:nw.tt=if m then a.tt|||b.tt else a.tt&&&b.tt)
  (zd:nw.c=(if m then a.a&&&b.a else a.a|||b.a)|||(if m then a.b|||b.b else a.b&&&b.b))
  (zq:nw.tt ∈ e8 M a.tt b.tt)
  (v:ws.Perm (a::b::r))
  (ze:t4 y e (k+1) nu pz ws)
  (zl:∀ l < e.length,32<=c5 pz l)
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
  (z0 < 64^e.length/\∀ l < e.length,c5 z0 l<=62 /\
   c5 z0 l+c5 nw.c l=c5 pz l+c5 (a.c&&&b.c) l):=by
 have g:=n6 j;have h:=n6 n;have zn:a.c&&&b.c < 64^e.length:=w6 g.1
 have zp:nw.c < 64^e.length:=by
  rw[zd];cases m<;>simp only[↓reduceIte,ae]
  . exact v4 (v4 j.ha.1 n.ha.1) (w6 j.hb.1)
  . exact v4 (w6 j.ha.1) (v4 j.hb.1 n.hb.1)
 have z:∀ l < e.length,c5 nw.c l<=1:=by
  intro l hl;rw[zd];have h1:=(j.ha.2 l hl).1;have h2:=(j.hb.2 l hl).1;have h3:=(n.ha.2 l hl).1;have h4:=(n.hb.2 l hl).1
  cases m<;>simp only[↓reduceIte,ae,w9,q0]
  . exact eD h1 h2 h3 h4
  . exact eI h1 h2 h3 h4
 have zg:∀ l < e.length,c5 (a.c&&&b.c) l<=1:=by
  intro l hl;rw[w9];have h1:=(g.2 l hl).1;have h2:=(h.2 l hl).1;exact (X9 h1 h2).1
 have zm:=Cr e.length pz (a.c&&&b.c) ze.1 zn (fun l hl=>by
  have:=(ze.2 l hl).1;have:=zg l hl;omega)
 have o:=m4 e.length (pz+(a.c&&&b.c)) nw.c zm.1 zp (fun l hl=>by
  rw[zm.2 l hl];have:=zl l hl;have:=z l hl;omega)
 have xa:=cK j n m
 have d:∀ l < e.length,c5 ((pz+(a.c&&&b.c)) - nw.c) l<=62 /\
   31<=c5 ((pz+(a.c&&&b.c)) - nw.c) l /\
   c5 ((pz+(a.c&&&b.c)) - nw.c) l+c5 nw.c l=c5 pz l+c5 (a.c&&&b.c) l:=by
  intro l hl;rw[o.2 l hl,zm.2 l hl];have zw:=(ze.2 l hl).1;have h32:=zl l hl;have hcz:=z l hl;have hle_cz:c5 (a.c&&&b.c) l<=c5 nw.c l:=by rw[zd];exact xa l hl
  omega
 have i:∀ l (hl:l < e.length),
   let zo:=(e.getD l (0,0)).1;let lb_l:=(e.getD l (0,0)).2
   ∃ u' un':ℕ,∃ av':ad ℕ,
    un'+nu<=1 /\
    n4 (e8 zo) (g5 zo) u' un' (y zo) av' /\
    (∀ w ∈ (nw::a::b::r),k7 zo av' (w.tt&&&zo)) /\
    c5 ((pz+(a.c&&&b.c)) - nw.c) l+lb_l+h8 (nw::r) l=32+u'+k:=by
  intro l hl;obtain ⟨_,u,un,av,zt,zc,f,heq⟩:=ze.2 l hl;have q:a ∈ ws:=v.mem_iff.mpr (by simp);have p:b ∈ ws:=v.mem_iff.mpr (by simp);have zb:∀ x ∈ r,x ∈ ws:=fun x hx=>v.mem_iff.mpr (by simp[hx])
  have hsum_ws:h8 ws l=c5 a.c l+c5 b.c l+h8 r l:=by
   rw[Jg v l];simp only[h8,bL,da];omega
  have hsum_nwr:h8 (nw::r) l=c5 nw.c l+h8 r l:=by
   simp only[h8,bL,da]
  have ⟨_,_,zk⟩:=d l hl;have zz:=(g.2 l hl).1;have zy:=(h.2 l hl).1
  by_cases t:c5 a.c l=0/\c5 b.c l=0
  . rcases Im av (f a q) (f b p) zq with za | ⟨a',ha',b',hb',hab',hz'⟩
    . refine ⟨u+1,un,av,zt,Ii zc,?_,?_⟩
      . intro w hw;simp only[aN] at hw;rcases hw with rfl | hwa | hwb | zj
        . exact za
        . rw[hwa];exact f a q
        . rw[hwb];exact f b p
        . exact f w (zb w zj)
      . have x1:c5 (a.c&&&b.c) l=0:=by rw[w9,t.1,t.2];rfl
        omega
    . refine ⟨u+1,un,insert (nw.tt&&&(e.getD l (0,0)).1) av,zt,Ik zc ha' hb' hab' hz',?_,?_⟩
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
      . have x1:c5 (a.c&&&b.c) l=0:=by rw[w9,t.1,t.2];rfl
        omega
  . have zs:c5 a.c l=1\/c5 b.c l=1:=by omega
    have za:k7 (e.getD l (0,0)).1 av (nw.tt&&&(e.getD l (0,0)).1):=by
     rcases zs with zv | zu
     . rcases (w8 _ _).mp ((g.2 l hl).2 zv) with h0 | h1
       . rw[s];cases m<;>simp only[↓reduceIte,ae]
         . rw[u4,h0];left;simp
         . rw[v7,h0,qaG];exact f b p
       . rw[s];cases m<;>simp only[↓reduceIte,ae]
         . rw[u4,h1,bo,bn,cm];exact f b p
         . rw[v7,h1,bl,D0 (by rw[bn,cm])];right;left;rfl
     . rcases (w8 _ _).mp ((h.2 l hl).2 zu) with h0 | h1
       . rw[s];cases m<;>simp only[↓reduceIte,ae]
         . rw[u4,h0];left;simp
         . rw[v7,h0,cs];exact f a q
       . rw[s];cases m<;>simp only[↓reduceIte,ae]
         . rw[u4,h1,bn,cm];exact f a q
         . rw[v7,h1,D0 (by rw[bn,cm])];right;left;rfl
    refine ⟨u,un,av,zt,zc,?_,?_⟩
    . intro w hw;simp only[aN] at hw;rcases hw with rfl | hwa | hwb | zj
      . exact za
      . rw[hwa];exact f a q
      . rw[hwb];exact f b p
      . exact f w (zb w zj)
    . have hrel:=(eC zz zy).2 zs;rw[w9] at zk;omega
 refine ⟨?_,o.1,fun l hl=>⟨(d l hl).1,(d l hl).2.2⟩⟩
 cases z2<;>cases z1
 . refine ⟨o.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=i l hl;exact ⟨(d l hl).1,u',un',av',hun',hr',fun w hw=>hav' w (by simp only[aN] at hw ⊢;tauto),heq'⟩
 . have zx:=m4 e.length ((pz+(a.c&&&b.c)) - nw.c) b.c o.1 h.1
    (fun l hl=>by have:=(d l hl).2.1;have:=(h.2 l hl).1;omega)
   refine ⟨zx.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=i l hl;have zw:=(d l hl).1;have x2:=(d l hl).2.1;have zu:=(h.2 l hl).1;rw[zx.2 l hl];refine ⟨by omega,u',un',av',hun',hr',fun w hw=>hav' w (by simp only[aN] at hw ⊢;tauto),?_⟩
   have zi:h8 (nw::b::r) l=c5 b.c l+h8 (nw::r) l:=by
    simp only[h8,bL,da];omega
   dsimp only at heq' ⊢;rw[zi];omega
 . have zf:=m4 e.length ((pz+(a.c&&&b.c)) - nw.c) a.c o.1 g.1
    (fun l hl=>by have:=(d l hl).2.1;have:=(g.2 l hl).1;omega)
   refine ⟨zf.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=i l hl;have zw:=(d l hl).1;have x2:=(d l hl).2.1;have zv:=(g.2 l hl).1;rw[zf.2 l hl];refine ⟨by omega,u',un',av',hun',hr',fun w hw=>hav' w (by simp only[aN] at hw ⊢;tauto),?_⟩
   have zi:h8 (nw::a::r) l=c5 a.c l+h8 (nw::r) l:=by
    simp only[h8,bL,da];omega
   dsimp only at heq' ⊢;rw[zi];omega
 . have zf:=m4 e.length ((pz+(a.c&&&b.c)) - nw.c) a.c o.1 g.1
    (fun l hl=>by have:=(d l hl).2.1;have:=(g.2 l hl).1;omega)
   have zr:=m4 e.length (((pz+(a.c&&&b.c)) - nw.c) - a.c) b.c zf.1 h.1
    (fun l hl=>by rw[zf.2 l hl];have:=(d l hl).2.1;have:=(g.2 l hl).1;have:=(h.2 l hl).1;omega)
   refine ⟨zr.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=i l hl;have zw:=(d l hl).1;have x2:=(d l hl).2.1;have zv:=(g.2 l hl).1;have zu:=(h.2 l hl).1;rw[zr.2 l hl,zf.2 l hl];refine ⟨by omega,u',un',av',hun',hr',hav',?_⟩
   have zi:h8 (nw::a::b::r) l=c5 a.c l+c5 b.c l+h8 (nw::r) l:=by
    simp only[h8,bL,da];omega
   dsimp only at heq' ⊢;rw[zi];omega
lemma cE {M:ℕ} {m:ℕ->ad ℕ} {zc:W (ℕ×ℕ)} {d:W (ℕ×ℕ)}
  (y:∀ p ∈ d,p.1&&&M=p.1)
  {k pz:ℕ} {ws r:W J} {a nw:J}
  (zd:d6 M zc d a)
  (za:nw.tt=M^^^a.tt) (ze:nw.c=a.c)
  (z2:nw.tt ∈ g5 M a.tt)
  (v:ws.Perm (a::r))
  (n:t4 m d (k+1) 1 pz ws)
  (i:∀ l < d.length,32<=c5 pz l)
  (o:ac) :
  let z:=pz - a.c
  let pz':=if o then z - a.c else z
  let zh:=if o then nw::a::r else nw::r
  t4 m d k 0 pz' zh /\
  (z < 64^d.length/\∀ l < d.length,c5 z l<=62/\c5 z l=c5 pz l - c5 a.c l):=by
 have g:=n6 zd
 have e:=m4 d.length pz a.c n.1 g.1 (fun l hl=>by
  have:=i l hl;have:=(g.2 l hl).1;omega)
 have h:∀ l (hl:l < d.length),
   let z1:=(d.getD l (0,0)).1;let lb_l:=(d.getD l (0,0)).2
   ∃ u' un':ℕ,∃ av':ad ℕ,
    un'+0<=1 /\
    n4 (e8 z1) (g5 z1) u' un' (m z1) av' /\
    (∀ w ∈ (nw::a::r),k7 z1 av' (w.tt&&&z1)) /\
    c5 (pz - a.c) l+lb_l+h8 (nw::r) l=32+u'+k:=by
  intro l hl
  have zb:d.getD l (0,0) ∈ d:=by
   rw[cw,cx hl];exact cc hl
  obtain ⟨_,u,un,av,hun,t,f,heq⟩:=n.2 l hl;have j:a ∈ ws:=v.mem_iff.mpr (by simp);have s:∀ x ∈ r,x ∈ ws:=fun x hx=>v.mem_iff.mpr (by simp[hx])
  have hsum_ws:h8 ws l=c5 a.c l+h8 r l:=by
   rw[Jg v l];simp only[h8,bL,da]
  have hsum_nwr:h8 (nw::r) l=c5 a.c l+h8 r l:=by
   simp only[h8,bL,da,ze]
  have hca1:=(g.2 l hl).1;have zg:=i l hl;rw[e.2 l hl]
  by_cases hca0:c5 a.c l=0
  . rcases In (y _ zb) av (f a j) z2 with q | ⟨a',ha',hz'⟩
    . refine ⟨u+1,un,av,by omega,Ii t,?_,by omega⟩;intro w hw;simp only[aN] at hw;rcases hw with rfl | hwa | z0
      . exact q
      . rw[hwa];exact f a j
      . exact f w (s w z0)
    . refine ⟨u+1,un+1,insert (nw.tt&&&(d.getD l (0,0)).1) av,by omega,Il t ha' hz',?_,by omega⟩;intro w hw;simp only[aN] at hw;rcases hw with rfl | hwa | z0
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
    have q:k7 (d.getD l (0,0)).1 av (nw.tt&&&(d.getD l (0,0)).1):=by
     rw[za,O1 (y _ zb)];rcases (w8 _ _).mp ((g.2 l hl).2 hca1') with h0 | h1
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
   have hsc:h8 (nw::a::r) l=c5 a.c l+h8 (nw::r) l:=by
    simp only[h8,bL,da];omega
   rw[e.2 l hl] at heq';omega
lemma Ct {M:ℕ} {d u:W (ℕ×ℕ)}
  (i g sz ls pz:ℕ) (e:ac) (l:ℕ->ℕ->W J->ac) (ws:W J)
  (z1:∀ w ∈ ws,d6 M d u w)
  (zb:sz<=g) (ze:e=ble (succ sz) g) :
  ∀ n f,
   ws=f.reverse++n ->
   (x7 M (2^d.length - 1) i g sz ls pz ws n f (b8 f)).any (fun s=>l s.ls s.pz s.ws)=true ->
    G8 M (2^d.length - 1) i (b8 ws) ls pz e l ws n f=true:=by
 have z:ble sz g=true:=ble_eq.mpr zb;intro n;induction n with
 | nil=>intro _ _ h;cases h
 | cons a m ih =>
  intro f y h;simp only[x7,aq,af] at h;change qaa (motive:=fun _=>ac) (G8 M (2^d.length - 1) i (b8 ws) ls pz e l ws m (a::f)) true _=true;rw[e9,af];rcases h with h1 | h2
  . left;unfold J3 at h1
    cases hp':E0 ls a.tt (xor M a.tt)
    . simp only[hp',aj,↓reduceIte,bc,ae] at h1
    cases hg':beq (land (sub pz a.c) i) i
    . simp only[hp',hg',ai,aj,ae,↓reduceIte,bc] at h1
    cases hf':v9 M (xor M a.tt) ws
    . simp only[hp',hg',hf',ai,aj,ae,↓reduceIte,bc] at h1
    simp only[hp',hg',hf',ai,ae,↓reduceIte,aq,m6,List.any_cons,bc,bq,z,ak,<- ze,m8,af] at h1;simp only[Dz,g6,D8,l5,m8]
    have p:beq (lor (d0 false ws) a.s1) (2^d.length - 1)=true:=by
     have z0:a ∈ ws:=y ▸ by simp
     have o:=z1 a z0
     have zc:∀ r,d.length<=r->(d0 false ws|||a.s1).testBit r=false:=fun r hr=>by
      rw[au,m5,n1 o]
      have h1:ws.any (fun w=>(e7 false w).testBit r)=false:=by
       simp only[qao];intro w hw;change ¬ w.s0.testBit r=true;rw[n5 (z1 w hw)];simp[show ¬ r < d.length by omega]
      simp[h1,show ¬ r < d.length by omega]
     have k:∀ (x:ℕ),lor (lor (d0 false f) (d0 false m)) a.a0=x ->
       (x=2^d.length - 1\/lor x a.s0=2^d.length - 1) ->
       lor (d0 false ws) a.s1=2^d.length - 1:=by
      intro x hx v;apply aw;intro r;rw[i7,ax]
      by_cases hr:r < d.length
      . simp only[hr,decide_true]
        have t:(x|||a.s0).testBit r=true:=by
         rcases v with rfl | v
         . rw[au,ax];simp[hr]
         . rw[<- i7,v,ax];simp[hr]
        rw[<- hx] at t
        have q:d0 false ws|||a.s1=((d0 false f|||d0 false m)|||a.a0)|||a.s0:=by
         rw[y,D1,Di,o7,<- eH o];apply aw;intro j;simp only[au,e7]
         cases (d0 false f).testBit j<;>cases (d0 false m).testBit j<;>cases a.s0.testBit j<;>cases a.a0.testBit j<;>rfl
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
lemma U9 {L pz δ c:ℕ}
  (n:pz < 64^L) (j:∀ l < L,32<=c5 pz l)
  (hδ_lt:δ < 64^L) (hδ_le:∀ l < L,c5 δ l<=1)
  (k:c < 64^L) (m:∀ l < L,c5 c l<=1)
  (h1:beq (land (sub pz δ) (g0 L)) (g0 L)=true)
  (h2:beq (land (sub (sub pz δ) c) (g0 L)) (g0 L)=true) :
  beq (land (sub pz c) (g0 L)) (g0 L)=true:=by
 have d:=m4 L pz δ n hδ_lt (fun l hl=>by have:=j l hl;have:=hδ_le l hl;omega)
 have i:∀ l < L,32<=c5 (pz - δ) l :=
  (w7 L (pz - δ) d.1).mp (by simpa[i0,beq_eq] using h1)
 have f:=m4 L (pz - δ) c d.1 k (fun l hl=>by have:=i l hl;have:=m l hl;omega)
 have g:∀ l < L,32<=c5 (pz - δ - c) l :=
  (w7 L (pz - δ - c) f.1).mp (by simpa[i0,beq_eq] using h2)
 have e:=m4 L pz c n k (fun l hl=>by have:=j l hl;have:=m l hl;omega)
 exact beq_eq.mpr ((w7 L (pz - c) e.1).mpr fun l hl=>by
  have hA:=d.2 l hl;have hB:=f.2 l hl;have hC:=e.2 l hl;have hG:=g l hl;omega)
lemma Ip {L x1 y1 x2 y2:ℕ}
  (h:x1 < 64^L/\∀ l < L,c5 x1 l<=1)
  (f:y1 < 64^L/\∀ l < L,c5 y1 l<=1)
  (g:x2 < 64^L/\∀ l < L,c5 x2 l<=1)
  (e:y2 < 64^L/\∀ l < L,c5 y2 l<=1) :
  lor (land x1 y1) (land x2 y2) < 64^L /\
  ∀ l < L,c5 (lor (land x1 y1) (land x2 y2)) l<=1:=by
 have d:∀ a b:ℕ,a < 64^L->b < 64^L->(a&&&b) < 64^L/\(a|||b) < 64^L:=by
  intro a b ha hb;have i:(64:ℕ)^L=2^(6*L):=by rw[qaF]
  rw[i] at ha hb ⊢;constructor
  . exact Nat.and_lt_two_pow a hb
  . exact Nat.or_lt_two_pow ha hb
 have h1:=(d x1 y1 h.1 f.1).1;have h2:=(d x2 y2 g.1 e.1).1;refine ⟨(d _ _ h1 h2).2,fun l hl=>?_⟩;simp only[i7,i0,q0,w9];have a1:=h.2 l hl;have b1:=f.2 l hl;have a2:=g.2 l hl;have b2:=e.2 l hl
 have:∀ p q r s:ℕ,p<=1->q<=1->r<=1->s<=1->((p&&&q)|||(r&&&s))<=1:=by
  intro p q r s hp hq hr hs
  interval_cases p<;>interval_cases q<;>interval_cases r<;>interval_cases s<;>decide
 exact this _ _ _ _ a1 b1 a2 b2
lemma X8 {M:ℕ} {e d:W (ℕ×ℕ)} {w:J} (hw:d6 M e d w) :
  w.nc < 64^d.length/\∀ l < d.length,c5 w.nc l<=1:=by
 have hc:=n6 hw;have h1:o3 d.length < 64^d.length:=Dc d.length;have f:(64:ℕ)^d.length=2^(6*d.length):=by rw[qaF]
 rw[hw.hnc];refine ⟨by rw[f];exact Nat.xor_lt_two_pow (f ▸ h1) (f ▸ hc.1),fun l hl=>?_⟩;rw[O6,N3 d.length l hl];have hcl:=(hc.2 l hl).1
 interval_cases c5 w.c l<;>decide
lemma If {M:ℕ} {e j:W (ℕ×ℕ)} {ws:W J} {a b:J} (f:ac)
  (k:∀ w ∈ ws,d6 M e j w) (ha:a ∈ ws) (hb:b ∈ ws)
  (h:lor (b8 ws) (land (if f then lor a.lo b.lo else land a.lo b.lo)
   (xor (if f then lor a.lo b.lo else land a.lo b.lo)
        (if f then lor a.hi b.hi else land a.hi b.hi)))=2^e.length - 1) :
  b8 ws=2^e.length - 1:=by
 apply aw;intro r;have ha':=k a ha;have hb':=k b hb;have g:=congrArg (fun x=>x.testBit r) h;rw[i7,i0,u8,au,ar,ay] at g;rw[<- g]
 cases d:(b8 ws).testBit r
 . simp only[ao]
   have m:a.s0.testBit r=false:=by
    by_contra h1;have ht:a.s0.testBit r=true:=by cases h2:a.s0.testBit r<;>simp_all
    have i:(b8 ws).testBit r=true:=by
     rw[m8,m5,bz];exact ⟨a,ha,ht⟩
    rw[i] at d;cases d
   have l:b.s0.testBit r=false:=by
    by_contra h1;have ht:b.s0.testBit r=true:=by cases h2:b.s0.testBit r<;>simp_all
    have i:(b8 ws).testBit r=true:=by
     rw[m8,m5,bz];exact ⟨b,hb,ht⟩
    rw[i] at d;cases d
   rw[ha'.hs0,ha'.hs1,ar,ay] at m;rw[hb'.hs0,hb'.hs1,ar,ay] at l
   cases f<;>simp only[ae,↓reduceIte,i0,i7,ar,au] <;>
   cases hal:a.lo.testBit r<;>cases hah:a.hi.testBit r<;>cases hbl:b.lo.testBit r<;>cases hbh:b.hi.testBit r<;>simp_all
 . simp
lemma eA {M:ℕ} {d e:W (ℕ×ℕ)} {a b:J}
  (ha:d6 M d e a) (hb:d6 M d e b) (f:ac) (r:ℕ) :
  (let g:=if f then lor a.lo b.lo else land a.lo b.lo
   let h:=if f then lor a.hi b.hi else land a.hi b.hi
   land g (xor g h)).testBit r=true->a.s0.testBit r=true\/b.s0.testBit r=true:=by
 cases f <;>
  simp only[ae,↓reduceIte,ha.hs0,ha.hs1,hb.hs0,hb.hs1,
   i0,i7,u8,ar,au,ay] <;>
  cases a.lo.testBit r<;>cases a.hi.testBit r<;>cases b.lo.testBit r<;>cases b.hi.testBit r<;>simp
lemma eB {M:ℕ} {d e:W (ℕ×ℕ)} {a b:J}
  (ha:d6 M d e a) (hb:d6 M d e b) (f:ac) (r:ℕ) :
  (let g:=if f then lor a.lo b.lo else land a.lo b.lo
   let h:=if f then lor a.hi b.hi else land a.hi b.hi
   xor g h).testBit r=true->a.s1.testBit r=true\/b.s1.testBit r=true:=by
 cases f <;>
  simp only[ae,↓reduceIte,ha.hs1,hb.hs1,
   i0,i7,u8,ar,au,ay] <;>
  cases a.lo.testBit r<;>cases a.hi.testBit r<;>cases b.lo.testBit r<;>cases b.hi.testBit r<;>simp
lemma W5 {ws e f d:W J} {a b w:J}
  (g:ws=e.reverse++a::(f.reverse++b::d)) (h:w ∈ e5 e f d):w ∈ ws:=by
 rw[g];unfold e5 at h;simp only[bp,List.mem_reverse] at h ⊢;rcases h with h | h | h<;>simp[h]
lemma V3 {M:ℕ} {d f:W (ℕ×ℕ)} {guard:ℕ} {ws i j h:W J} {a b k:J} {isOr:ac}
  (l:∀ w ∈ ws,d6 M d f w) (g:ws=i.reverse++a::(j.reverse++b::h))
  (hk:k=a\/k=b)
  (o:d0 false (d8 guard isOr a b::k::e5 i j h)=2^d.length - 1) :
  b8 ws=2^d.length - 1:=by
 rw[m8];have ha:d6 M d f a:=l a (g ▸ by simp)
 have hb:d6 M d f b:=l b (g ▸ by simp)
 apply aw;intro r;rw[ax,m5]
 by_cases hr:r < d.length
 . simp only[hr,decide_true,bz]
   have n:(d0 false (d8 guard isOr a b::k::e5 i j h)).testBit r=true:=by
    rw[o,ax];simp[hr]
   rw[m5,bz] at n;rcases n with ⟨w,m,e⟩;simp only[aN] at m;rcases m with rfl | rfl | p
   . rcases eA ha hb isOr r e with ha' | hb'
     . exact ⟨a,g ▸ by simp,ha'⟩
     . exact ⟨b,g ▸ by simp,hb'⟩
   . rcases hk with rfl | rfl
     . exact ⟨w,g ▸ by simp,e⟩
     . exact ⟨w,g ▸ by simp,e⟩
   . exact ⟨w,W5 g p,e⟩
 . simp only[hr,decide_false,qao];intro w hw;change ¬ w.s0.testBit r=true;rw[n5 (l w hw)];simp[hr]
lemma bU (ws:W J) (r:ℕ) :
  (d9 ws).testBit r=true <->
   ∃ l1 w1 l2 w2 l3,ws=l1++w1::l2++w2::l3/\w1.s1.testBit r=true/\w2.s1.testBit r=true:=by
 induction ws with
 | nil =>
  simp only[d9,cp,ae,false_iff,not_exists];intro l1 w1 l2 w2 l3 ⟨h,_⟩;cases l1<;>cases h
 | cons w tl ih =>
  simp only[d9,au,ar,af,ah,Do,bz,ih];constructor
  . rintro (⟨hw,⟨w2,f,e⟩⟩ | ⟨l1,w1,l2,w2,l3,g,h1,h2⟩)
    . obtain ⟨l2,l3,rfl⟩:=qav f;exact ⟨[],w,l2,w2,l3,by simp,hw,e⟩
    . exact ⟨w::l1,w1,l2,w2,l3,by simp[g],h1,h2⟩
  . rintro ⟨l1,w1,l2,w2,l3,d,h1,h2⟩
    cases l1 with
    | nil =>
     simp only[cq] at d;rcases d with ⟨rfl,rfl⟩;left;exact ⟨h1,⟨w2,by simp,h2⟩⟩
    | cons x l1' =>
     simp only[ci,List.cons.injEq] at d;rcases d with ⟨rfl,rfl⟩;right;exact ⟨l1',w1,l2,w2,l3,rfl,h1,h2⟩
lemma I3 {M:ℕ} {e q:W (ℕ×ℕ)} {n:ℕ}
  {ws k l d:W J} {a b i w:J} {p:ac}
  (zt:(ws.map J.tt).Nodup) (zh:∀ u ∈ ws,d6 M e q u)
  (z:ws=k.reverse++a::(l.reverse++b::d))
  (zj:i=a\/i=b) (t:w ∈ e5 k l d)
  (v:n0 ((2^e.length - 1)^^^d9 ws) w=false) :
  m1 (2^e.length - 1) (d8 n p a b::i::e5 k l d)=false:=by
 set o:=2^e.length - 1
 have ha:d6 M e q a:=zh a (z ▸ by simp)
 have hb:d6 M e q b:=zh b (z ▸ by simp)
 have zc:w ∈ ws:=W5 z t;have s:d6 M e q w:=zh w zc
 have j:(a::b::e5 k l d).map J.tt |>.Nodup:=by
  have hp:List.Perm (a::b::e5 k l d) ws:=by
   rw[z];unfold e5;have h1:List.Perm (k.reverse++a::(l.reverse++b::d)) (a::(k.reverse++(l.reverse++b::d))):=qaB
   have h2:List.Perm (k.reverse++(l.reverse++b::d)) (b::(k.reverse++(l.reverse++d))):=by
    rw[<- bd];exact List.perm_middle.trans (by simp)
   exact (h1.trans (List.Perm.cons a h2)).symm
  exact (hp.map J.tt).nodup_iff.mpr zt
 have zo:w.tt≠a.tt:=fun zk=>(bf.mp j).1 (zk ▸ az.mpr ⟨w,ch _ t,rfl⟩);have zn:w.tt≠b.tt:=fun zk=>(bf.mp (bf.mp j).2).1 (zk ▸ az.mpr ⟨w,t,rfl⟩);have z1:(e5 k l d).map J.tt |>.Nodup:=(bf.mp (bf.mp j).2).2
 set g:=d8 n p a b::i::e5 k l d
 have za:∀ r,w.s1.testBit r=true->(d9 ws).testBit r=false->(d9 g).testBit r=false:=by
  intro r z2 zi;by_contra htrue;have ht:(d9 g).testBit r=true:=by cases h:(d9 g).testBit r<;>simp_all
  rw[bU] at ht;have x:∀ u ∈ ws,u.s1.testBit r=true->u=w:=fun u hu zq=>N4 ws r zi u hu w zc zq z2;have ha0:a.s1.testBit r=false:=by cases h:a.s1.testBit r with | false=>rfl | true=>exact absurd (congrArg J.tt (x a (z ▸ by simp) h)).symm zo
  have hb0:b.s1.testBit r=false:=by cases h:b.s1.testBit r with | false=>rfl | true=>exact absurd (congrArg J.tt (x b (z ▸ by simp) h)).symm zn
  have zl:(d8 n p a b).s1.testBit r=false:=by
   cases h:(d8 n p a b).s1.testBit r with
   | false=>rfl
   | true=>rcases eB ha hb p r h with ha' | hb'<;>simp_all
  have zw:i.s1.testBit r=false:=by rcases zj with rfl | rfl<;>assumption
  rcases ht with ⟨l1,u1,l2,u2,l3,y,zd,zr⟩
  have ze:∃ l1',l1=d8 n p a b::i::l1':=by
   cases l1 with
   | nil=>simp only[g,cq] at y;rw[<- (List.cons.inj y).1,zl] at zd;cases zd
   | cons x1 l1a =>
    cases l1a with
    | nil=>simp only[g,ci,cq] at y;rw[<- (List.cons.inj (List.cons.inj y).2).1,zw] at zd;cases zd
    | cons x2 l1'=>simp only[g,ci] at y;exact ⟨l1',by rw[(List.cons.inj y).1,(List.cons.inj (List.cons.inj y).2).1]⟩
  rcases ze with ⟨l1',rfl⟩;simp only[g,ci,List.cons.injEq] at y;have z0:e5 k l d=l1'++u1::l2++u2::l3:=y.2.2;have zy:u1=w:=x u1 (W5 z (z0 ▸ by simp)) zd
  have zx:u2=w:=x u2 (W5 z (z0 ▸ by simp)) zr
  subst zy;subst zx;rw[z0] at z1;simp only[bd,qax,bL,List.nodup_append,bf,bp,aN] at z1;exact z1.2.1.2.2 _ (inl rfl) _ (inl rfl) rfl
 have zb:n0 (o^^^d9 g) w=false:=by
  unfold n0 at v ⊢;simp only[Bool.or_eq_false_iff] at v ⊢
  have m:∀ f:ℕ,(∀ r,f.testBit r=true->w.s1.testBit r=true) ->
    beq (land (o^^^d9 ws) f) 0=false->beq (land (o^^^d9 g) f) 0=false:=by
   intro f zu zm;have zs:land (o^^^d9 ws) f≠0:=fun hz=>by rw[beq_eq.mpr hz] at zm;cases zm
   by_contra htr;have hz':land (o^^^d9 g) f=0:=beq_eq.mp (by cases h:beq (land (o^^^d9 g) f) 0<;>simp_all);apply zs;apply aw;intro r;rw[cp,i0,ar]
   cases hm:f.testBit r
   . simp
   . simp only[ap];have z2:=zu r hm;have zv:r < e.length:=by have hs:=n1 s r;rw[z2] at hs;by_contra hge;simp[hge] at hs
     have zg:o.testBit r=true:=by simp[o,zv]
     have h0':((o^^^d9 g)&&&f).testBit r=false:=by rw[<- i0,hz',cp]
     rw[ar,hm,ap,ay,zg] at h0'
     cases hd:(d9 ws).testBit r
     . rw[za r z2 hd] at h0';cases h0'
     . rw[ay,zg,hd];rfl
  refine ⟨m w.s0 (fun r hr=>?_) v.1,m w.a0 (fun r hr=>?_) v.2⟩
  . rw[s.hs0,ar,ah] at hr;exact hr.2
  . rw[s.ha0,s.hs0,ay,ar] at hr
    cases zp:w.s1.testBit r<;>simp[zp] at hr;rfl
 rw[O4]
 have zf:g.all (n0 (o^^^d9 g))=false:=by
  rw[List.all_eq_false];exact ⟨w,ch _ (ch _ t),by simp[zb]⟩
 simp[zf]
lemma I7 {ws e f d:W J} {a b w:J}
  (g:ws=e.reverse++a::(f.reverse++b::d))
  (hw:w ∈ ws) (j:w.tt≠a.tt) (i:w.tt≠b.tt):w ∈ e5 e f d:=by
 rw[g] at hw;unfold e5;simp only[bp,aN] at hw ⊢;rcases hw with h | rfl | h | rfl | h
 . exact inl h
 . exact absurd rfl j
 . exact inr (inl h)
 . exact absurd rfl i
 . exact inr (inr h)
lemma Ib {ws:W J} (d:(ws.map J.tt).Nodup)
  {x y:J} (hx:x ∈ ws) (hy:y ∈ ws) (e:x.tt=y.tt):x=y:=by
 induction ws with
 | nil=>cases hx
 | cons z zs ih =>
  simp only[bL,bf,az] at d;rcases aN.mp hx with rfl | hx'<;>rcases aN.mp hy with rfl | hy'
  . rfl
  . exact absurd ⟨y,hy',e.symm⟩ d.1
  . exact absurd ⟨x,hx',e⟩ d.1
  . exact ih d.2 hx' hy'
lemma dC {ws l n j:W J} {a b u1 u2:J}
  (g:(ws.map J.tt).Nodup) (h:ws=l.reverse++a::(n.reverse++b::j))
  (P:J->ac) (hf:ws.filter P=[u1,u2]) (o:¬ (a.tt=u1.tt/\b.tt=u2.tt)) :
  ∃ w ∈ e5 l n j,P w=true:=by
 have e:u1 ∈ ws.filter P:=by rw[hf];simp
 have d:u2 ∈ ws.filter P:=by rw[hf];simp
 by_cases h1:u1.tt≠a.tt/\u1.tt≠b.tt
 . exact ⟨u1,I7 h (ca.mp e).1 h1.1 h1.2,(ca.mp e).2⟩
 by_cases h2:u2.tt≠a.tt/\u2.tt≠b.tt
 . exact ⟨u2,I7 h (ca.mp d).1 h2.1 h2.2,(ca.mp d).2⟩
 exfalso;have f:((ws.filter P).map J.tt).Nodup:=g.sublist (List.filter_sublist.map J.tt);rw[hf] at f;have k:u1.tt≠u2.tt:=by simp only[bL,List.map_nil,bf,List.mem_singleton] at f;exact f.1
 have h1':u1.tt=a.tt\/u1.tt=b.tt:=by by_cases ha:u1.tt=a.tt;exact inl ha;right;by_contra hb;exact h1 ⟨ha,hb⟩
 have h2':u2.tt=a.tt\/u2.tt=b.tt:=by by_cases ha:u2.tt=a.tt;exact inl ha;right;by_contra hb;exact h2 ⟨ha,hb⟩
 rcases h1' with h1a | m<;>rcases h2' with q | h2b
 . exact k (h1a.trans q.symm)
 . exact o ⟨h1a.symm,h2b.symm⟩
 . rw[h] at hf g
   have i:a.tt≠b.tt:=by
    rw[qax,bL,qax,bL] at g;exact fun he=>(bf.mp (List.nodup_append.mp g).2.1).1 (by simp[he])
   have s:P a=true:=by rw[<- Ib g (h ▸ (ca.mp d).1) (by simp) q];exact (ca.mp d).2
   have r:P b=true:=by rw[<- Ib g (h ▸ (ca.mp e).1) (by simp) m];exact (ca.mp e).2
   simp only[List.filter_append,qaA,s,r,↓reduceIte] at hf
   cases hp:l.reverse.filter P with
   | nil=>rw[hp,cq] at hf;exact i ((List.cons.inj hf).1 ▸ m)
   | cons x xs=>rw[hp,ci] at hf;have p:=congrArg List.length hf;simp at p;omega
 . exact k (m.trans h2b.symm)
lemma dB {ws k l i:W J} {a b u1 u2 u3:J} {us:W J}
  (m:(ws.map J.tt).Nodup) (j:ws=k.reverse++a::(l.reverse++b::i))
  (P:J->ac) (hf:ws.filter P=u1::u2::u3::us) :
  ∃ w ∈ e5 k l i,P w=true:=by
 have d:((ws.filter P).map J.tt).Nodup:=m.sublist (List.filter_sublist.map J.tt);rw[hf] at d;simp only[bL,bf,aN,not_or] at d;have g:u1 ∈ ws.filter P:=by rw[hf];simp
 have f:u2 ∈ ws.filter P:=by rw[hf];simp
 have e:u3 ∈ ws.filter P:=by rw[hf];simp
 by_cases c1:u1.tt≠a.tt/\u1.tt≠b.tt
 . exact ⟨u1,I7 j (ca.mp g).1 c1.1 c1.2,(ca.mp g).2⟩
 by_cases c2:u2.tt≠a.tt/\u2.tt≠b.tt
 . exact ⟨u2,I7 j (ca.mp f).1 c2.1 c2.2,(ca.mp f).2⟩
 by_cases c3:u3.tt≠a.tt/\u3.tt≠b.tt
 . exact ⟨u3,I7 j (ca.mp e).1 c3.1 c3.2,(ca.mp e).2⟩
 exfalso;have e1:u1.tt=a.tt\/u1.tt=b.tt:=by by_cases h:u1.tt=a.tt;exact inl h;right;by_contra h';exact c1 ⟨h,h'⟩
 have e2:u2.tt=a.tt\/u2.tt=b.tt:=by by_cases h:u2.tt=a.tt;exact inl h;right;by_contra h';exact c2 ⟨h,h'⟩
 have e3:u3.tt=a.tt\/u3.tt=b.tt:=by by_cases h:u3.tt=a.tt;exact inl h;right;by_contra h';exact c3 ⟨h,h'⟩
 rcases e1 with h1 | h1<;>rcases e2 with h2 | h2<;>rcases e3 with h3 | h3 <;>
  first | exact d.1.1 (h1.trans h2.symm) | exact d.1.2.1 (h1.trans h3.symm) | exact d.2.1.1 (h2.trans h3.symm)
lemma eF {M:ℕ} {zd n:W (ℕ×ℕ)} (j sz ls pz:ℕ)
  (t:ℕ->ℕ->W J->ac) (ws:W J)
  (ze:(ws.map J.tt).Nodup) (za:∀ w ∈ ws,d6 M zd n w)
  (z0:pz < 64^n.length) (zf:∀ l < n.length,32<=c5 pz l)
  (xk:succ sz=j) :
  (i4 M (2^zd.length - 1) (g0 n.length) true j sz ls pz ws ws [] 0).any (fun s=>t s.ls s.pz s.ws)=true ->
   K0 M (2^zd.length - 1) (g0 n.length) (qab (g0 n.length) 5) (b8 ws) ls pz t ws (f8 (fun _=>false) ws)=true:=by
 let e:=g0 n.length;let k:=2^zd.length - 1;let ck (w:J):=beq (land (sub pz w.c) e) e;have x2:ble (sub sz 1) j=true:=ble_eq.mpr (by change sz - 1<=j;omega);have x1:ble sz j=true:=ble_eq.mpr (by omega);have zz:ble (succ sz) j=true:=ble_eq.mpr (by omega);have xc:beq sz j=false:=by cases h:beq sz j with | false=>rfl | true=>have:=beq_eq.mp h;omega
 have xb:beq (succ sz) j=true:=beq_eq.mpr xk;have xa:beq (succ (succ sz)) j=false:=by cases h:beq (succ (succ sz)) j with | false=>rfl | true=>have:=beq_eq.mp h;omega
 have zu:∀ (ck':J->ac) (m:ac) (f:J->J->ac) a b g i d,
   ws=g.reverse++a::(i.reverse++b::d) ->
   ((m1 k (d8 e m a b::a::e5 g i d)=true \/
    m1 k (d8 e m a b::b::e5 g i d)=true)->f a b=true) ->
   (k8 M k e true j sz ls pz ws a b a.s1 b.s1 (lor (c0 g) (c0 i)) (e5 g i d) d m).any (fun s=>t s.ls s.pz s.ws)=true ->
   i2 ls a.tt b.tt (if m then lor a.tt b.tt else land a.tt b.tt)=true /\
   (if m then p7 M k e (qab e 5) pz (beq (b8 ws) k) t ws
    a (f a b&&ck a) b (f a b&&ck b)
    (lor (c0 g) (c0 i)) (c0 d) g i (f8 ck' d) (lor a.tt b.tt)
    else p6 k e (qab e 5) pz (beq (b8 ws) k) t ws
    a (f a b&&ck a) b (f a b&&ck b)
    (lor (c0 g) (c0 i)) (c0 d) g i (f8 ck' d) (land a.tt b.tt))=true:=by
  intro ck' m f a b g i d o zk h;have zn:a ∈ ws:=o ▸ by simp
  have zm:b ∈ ws:=o ▸ by simp
  have q:=za a zn;have p:=za b zm;have z2:a.c < 64^n.length/\∀ l < n.length,c5 a.c l<=1:=⟨(n6 q).1,fun l hl=>((n6 q).2 l hl).1⟩;have z1:b.c < 64^n.length/\∀ l < n.length,c5 b.c l<=1:=⟨(n6 p).1,fun l hl=>((n6 p).2 l hl).1⟩;have hδ_and:=Ip ⟨q.ha.1,fun l hl=>(q.ha.2 l hl).1⟩ (X8 p) ⟨p.ha.1,fun l hl=>(p.ha.2 l hl).1⟩ (X8 q);have hδ_or:=Ip ⟨q.hb.1,fun l hl=>(q.hb.2 l hl).1⟩ (X8 p) ⟨p.hb.1,fun l hl=>(p.hb.2 l hl).1⟩ (X8 q)
  cases m<;>(
   unfold k8 at h
   simp only[ae,↓reduceIte,x2,x1,zz,xc,xb,xa,
    aj,ak,an,ao,ap,k6] at h
   first
   | (
    cases u:i2 ls a.tt b.tt (land a.tt b.tt)
    . rw[u] at h;simp at h
    cases z:beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) e) e
    . rw[u,z] at h;simp at h
    cases hf:n7 (land a.tt b.tt) ws
    . rw[u,z,hf] at h;simp at h
    simp only[u,z,hf,ai,ae,↓reduceIte,aq,m6,m7,af] at h)
   | (
    cases u:i2 ls a.tt b.tt (lor a.tt b.tt)
    . rw[u] at h;simp at h
    cases z:beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) e) e
    . rw[u,z] at h;simp at h
    cases hf:n8 M (lor a.tt b.tt) ws
    . rw[u,z,hf] at h;simp at h
    simp only[u,z,hf,ai,ae,↓reduceIte,aq,m6,m7,af] at h)
   refine ⟨u,?_⟩;simp only[p6,p7,ae,↓reduceIte];apply g3 z;rw[e9,e9,e9,af,af,af];rcases h with ((h1 | h2) | h3) | h4
   . left;obtain ⟨hb,hn⟩:=ag.mp h1;simp only[<- k6] at hb;apply g3 hb
     first | unfold O7 | unfold P0
     apply g3 hf;(first | unfold j3 | unfold j4);simp only[l5,m9];exact hn
   . right;left;obtain ⟨h1',h2'⟩:=ag.mp h2;obtain ⟨h1'',zq⟩:=ag.mp h1';obtain ⟨zx,hb⟩:=ag.mp h1'';obtain ⟨zg,hn⟩:=ag.mp h2';have xg:f a b=true:=zk (inl (by simpa[d8] using zg))
     have xm:ck a=true:=by
      first
      | exact U9 z0 zf hδ_and.1 hδ_and.2 z2.1 z2.2 z zx
      | exact U9 z0 zf hδ_or.1 hδ_or.2 z2.1 z2.2 z zx
     apply g3 (by simp[xg,xm]);simp only[<- k6] at hb;apply g3 hb
     first | unfold G6 | unfold G7
     apply g3 zx;simp only[<- k6] at zq;apply g3 zq
     first
     | (have hd:=C8 k (d8 e false a b) a g i (f8 ck' d);simp only[d8,ae,↓reduceIte,m9] at hd;rw[<- hd] at zg)
     | (have hd:=C8 k (d8 e true a b) a g i (f8 ck' d);simp only[d8,↓reduceIte,m9] at hd;rw[<- hd] at zg)
     apply g3 zg;apply g3 hf;(first | unfold j3 | unfold j4);simp only[l5,m9];exact hn
   . right;right;left;obtain ⟨h1',h2'⟩:=ag.mp h3;obtain ⟨h1'',zq⟩:=ag.mp h1';obtain ⟨zv,hb⟩:=ag.mp h1'';obtain ⟨zg,hn⟩:=ag.mp h2';have xg:f a b=true:=zk (inr (by simpa[d8] using zg))
     have xl:ck b=true:=by
      first
      | exact U9 z0 zf hδ_and.1 hδ_and.2 z1.1 z1.2 z zv
      | exact U9 z0 zf hδ_or.1 hδ_or.2 z1.1 z1.2 z zv
     apply g3 (by simp[xg,xl]);simp only[<- k6] at hb;apply g3 hb
     first | unfold G6 | unfold G7
     apply g3 zv;simp only[<- k6] at zq;apply g3 zq
     first
     | (have hd:=C8 k (d8 e false a b) b g i (f8 ck' d);simp only[d8,ae,↓reduceIte,m9] at hd;rw[<- hd] at zg)
     | (have hd:=C8 k (d8 e true a b) b g i (f8 ck' d);simp only[d8,↓reduceIte,m9] at hd;rw[<- hd] at zg)
     apply g3 zg;apply g3 hf;(first | unfold j3 | unfold j4);simp only[l5,m9];exact hn
   . right;right;right;obtain ⟨zw,h2'⟩:=ag.mp h4;obtain ⟨zl,hn⟩:=ag.mp h2'
     first
     | (have hc:=(V2 (d8 e false a b) a b g i d).symm;simp only[d8,ae,↓reduceIte] at hc;rw[<- o] at hc;rw[<- hc] at zl;have y:=If false za zn zm (beq_eq.mp zl);have zo:beq (b8 ws) k=true:=beq_eq.mpr y;apply g3 zo;unfold Dm;apply g3 zw;rw[y] at zl;apply g3 zl)
     | (have hc:=(V2 (d8 e true a b) a b g i d).symm;simp only[d8,↓reduceIte] at hc;rw[<- o] at hc;rw[<- hc] at zl;have y:=If true za zn zm (beq_eq.mp zl);have zo:beq (b8 ws) k=true:=beq_eq.mpr y;apply g3 zo;unfold Dp;apply g3 zw;rw[y] at zl;apply g3 zl)
     apply g3 hf;(first | unfold j3 | unfold j4);simp only[l5,m9];exact hn)
 have r:∀ (ck':J->ac) (f:J->J->ac)
   (fA fO:J->ac->J->ac->ℕ->ℕ->W J->W J->d5->ℕ->ac),
   (∀ m a b g i d,ws=g.reverse++a::(i.reverse++b::d) ->
    (m1 k (d8 e m a b::a::e5 g i d)=true \/
     m1 k (d8 e m a b::b::e5 g i d)=true)->f a b=true) ->
   (∀ a b zc x g i d tt,p6 k e (qab e 5) pz (beq (b8 ws) k) t ws a (f a b&&ck a) b (f a b&&ck b) zc x g i d tt=true->fA a (ck' a) b (ck' b) zc x g i d tt=true) ->
   (∀ a b zc x g i d tt,p7 M k e (qab e 5) pz (beq (b8 ws) k) t ws a (f a b&&ck a) b (f a b&&ck b) zc x g i d tt=true->fO a (ck' a) b (ck' b) zc x g i d tt=true) ->
   (i4 M k e true j sz ls pz ws ws [] 0).any (fun s=>t s.ls s.pz s.ws)=true ->
   y7 ls fA fO (f8 ck' ws)=true:=by
  intro ck' f fA fO zk xo xn v
  rw[W0 ck' ls fA fO
   (fun a b zc x _ _ g i d tt=>fA a (ck' a) b (ck' b) zc x g i (f8 ck' (m3 d)) tt)
   (fun a b zc x _ _ g i d tt=>fO a (ck' a) b (ck' b) zc x g i (f8 ck' (m3 d)) tt)
   (fun _ _ _ _ _ _ _=>by simp only[j6])
   (fun _ _ _ _ _ _ _=>by simp only[j6]) ws]
  exact V8 M k e j sz ls pz t ws ze _ _
   (fun a b g i d o h=>by have ⟨hp,hd⟩:=zu ck' false f a b g i d o (zk false a b g i d o) h;exact ⟨hp,by simpa only[j6,ae,↓reduceIte] using xo a b _ _ g i _ _ (by simpa only[ae,↓reduceIte] using hd)⟩)
   (fun a b g i d o h=>by have ⟨hp,hd⟩:=zu ck' true f a b g i d o (zk true a b g i d o) h;exact ⟨hp,by simpa only[j6,↓reduceIte] using xn a b _ _ g i _ _ (by simpa only[↓reduceIte] using hd)⟩) v
 intro v;change K0 M k e (qab e 5) (b8 ws) ls pz t ws (f8 (fun _=>false) ws)=true;unfold K0
 cases zb:beq (b8 ws) k
 . rw[x0];simp only[qaG,Nat.zero_and,u8];rw[Jf]
   cases hf:ws.filter (fun w=>!n0 (k^^^d9 ws) w) with
   | nil =>
    rw[X6];exact r ck (fun _ _=>true) _ _ (fun _ _ _ _ _ _ _ _=>rfl) (fun _ _ _ _ _ _ _ _=>by rw[zb];simp only[ak,J0];exact id) (fun _ _ _ _ _ _ _ _=>by rw[zb];simp only[ak,J2];exact id) v
   | cons u1 xj =>
    cases xj with
    | nil =>
     have xf:∀ m a b g i d,ws=g.reverse++a::(i.reverse++b::d) ->
       (m1 k (d8 e m a b::a::e5 g i d)=true \/
        m1 k (d8 e m a b::b::e5 g i d)=true)->(beq a.tt u1.tt||beq b.tt u1.tt)=true:=by
      intro m a b g i d o hd;rw[af,beq_eq,beq_eq];by_contra zy;push Not at zy;have zt:u1 ∈ ws.filter (fun w=>!n0 (k^^^d9 ws) w):=by rw[hf];simp
      have zs:=I7 o (ca.mp zt).1 zy.1.symm zy.2.symm;have zr:n0 (k^^^d9 ws) u1=false:=by simpa using (ca.mp zt).2
      rcases hd with hda | zj
      . rw[I3 ze za o (inl rfl) zs zr] at hda;cases hda
      . rw[I3 ze za o (inr rfl) zs zr] at zj;cases zj
     exact r (fun _=>false) (fun a b=>beq a.tt u1.tt||beq b.tt u1.tt) _ _ xf
      (fun a b _ _ _ _ _ _=>by rw[zb];cases beq a.tt u1.tt<;>cases beq b.tt u1.tt<;>simp only[ao,an,al,ak,J0,G2];all_goals exact id)
      (fun a b _ _ _ _ _ _=>by rw[zb];cases beq a.tt u1.tt<;>cases beq b.tt u1.tt<;>simp only[ao,an,al,ak,J2,G3];all_goals exact id) v
    | cons u2 xi =>
     cases xi with
     | nil =>
      have xe:∀ m a b g i d,ws=g.reverse++a::(i.reverse++b::d) ->
        (m1 k (d8 e m a b::a::e5 g i d)=true \/
         m1 k (d8 e m a b::b::e5 g i d)=true)->(beq a.tt u1.tt&&beq b.tt u2.tt)=true:=by
       intro m a b g i d o hd;rw[ah,beq_eq,beq_eq];by_contra xh;obtain ⟨w,zi,zp⟩:=dC ze o (fun w=>!n0 (k^^^d9 ws) w) hf xh;have zh:n0 (k^^^d9 ws) w=false:=by simpa using zp
       rcases hd with hda | zj
       . rw[I3 ze za o (inl rfl) zi zh] at hda;cases hda
       . rw[I3 ze za o (inr rfl) zi zh] at zj;cases zj
      exact r (fun _=>false) (fun a b=>beq a.tt u1.tt&&beq b.tt u2.tt) _ _ xe
       (fun a b _ _ _ _ _ _=>by rw[zb];cases beq a.tt u1.tt<;>cases beq b.tt u2.tt<;>simp only[al,ak,J0,G2];all_goals exact id)
       (fun a b _ _ _ _ _ _=>by rw[zb];cases beq a.tt u1.tt<;>cases beq b.tt u2.tt<;>simp only[al,ak,J2,G3];all_goals exact id) v
     | cons u3 tl3 =>
      have xd:∀ m a b g i d,ws=g.reverse++a::(i.reverse++b::d) ->
        (m1 k (d8 e m a b::a::e5 g i d)=true \/
         m1 k (d8 e m a b::b::e5 g i d)=true)->false=true:=by
       intro m a b g i d o hd;obtain ⟨w,zi,zp⟩:=dB ze o (fun w=>!n0 (k^^^d9 ws) w) hf;have zh:n0 (k^^^d9 ws) w=false:=by simpa using zp
       rcases hd with hda | zj
       . rw[I3 ze za o (inl rfl) zi zh] at hda;cases hda
       . rw[I3 ze za o (inr rfl) zi zh] at zj;cases zj
      rw[Io];exact r (fun _=>false) (fun _ _=>false) _ _ xd (fun _ _ _ _ _ _ _ _=>by rw[zb];simp only[al,G2];exact id) (fun _ _ _ _ _ _ _ _=>by rw[zb];simp only[al,G3];exact id) v
 . rw[X6];exact r ck (fun _ _=>true) _ _ (fun _ _ _ _ _ _ _ _=>rfl) (fun _ _ _ _ _ _ _ _=>by rw[zb];simp only[ak];exact id) (fun _ _ _ _ _ _ _ _=>by rw[zb];simp only[ak];exact id) v
lemma eE {M:ℕ} {n za:W (ℕ×ℕ)} (guard d ls pz:ℕ)
  (m:ℕ->ℕ->W J->ac) (ws:W J)
  (ze:(ws.map J.tt).Nodup) (z0:∀ w ∈ ws,d6 M n za w) :
  (i4 M (2^n.length - 1) guard true d d ls pz ws ws [] 0).any (fun s=>m s.ls s.pz s.ws)=true ->
   P5 M (2^n.length - 1) guard (qab guard 5) (b8 ws) ls pz m ws (f8 (fun _=>false) ws)=true:=by
 set l:=2^n.length - 1
 have v:ble (sub d 1) d=true:=ble_eq.mpr (by change d - 1<=d;omega);have u:ble d d=true:=ble_eq.mpr (le_refl _);have t:ble (succ d) d=false:=by cases h:ble (succ d) d with | false=>rfl | true=>have:=ble_eq.mp h;omega
 have y:beq d d=true:=beq_eq.mpr rfl;have x:beq (succ d) d=false:=by cases h:beq (succ d) d with | false=>rfl | true=>have:=beq_eq.mp h;omega
 intro r;unfold P5
 cases z1:beq (b8 ws) l
 . rw[W0 (fun _=>false) ls _ _
    (fun a b z2 q _ _ i j f tt=>N6 l guard (qab guard 5) pz m ws a b z2 q i j (f8 (fun _=>false) (m3 f)) tt)
    (fun a b z2 q _ _ i j f tt=>N8 M l guard (qab guard 5) pz m ws a b z2 q i j (f8 (fun _=>false) (m3 f)) tt)
    (fun _ _ _ _ _ _ _=>by simp only[j6])
    (fun _ _ _ _ _ _ _=>by simp only[j6]) ws]
   refine V8 M l guard d d ls pz m ws ze _ _ ?_ ?_ r
   all_goals (
    intro a b i j f z h;unfold k8 at h
    simp only[ae,↓reduceIte,v,u,t,y,x,
     aj,ak,al,an,ap,k6] at h
    first
    | (
     cases e:i2 ls a.tt b.tt (land a.tt b.tt)
     . rw[e] at h;simp at h
     cases g:beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) guard) guard
     . rw[e,g] at h;simp at h
     cases hf:n7 (land a.tt b.tt) ws
     . rw[e,g,hf] at h;simp at h
     simp only[e,g,hf,ai,ae,↓reduceIte,aq,bc,m6,m7,af,bq] at h)
    | (
     cases e:i2 ls a.tt b.tt (lor a.tt b.tt)
     . rw[e] at h;simp at h
     cases g:beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) guard) guard
     . rw[e,g] at h;simp at h
     cases hf:n8 M (lor a.tt b.tt) ws
     . rw[e,g,hf] at h;simp at h
     simp only[e,g,hf,ai,ae,↓reduceIte,aq,bc,m6,m7,af,bq] at h)
    refine ⟨rfl,?_⟩
    first | unfold N6 | unfold N8
    simp only[j6];rcases h with (h1 | h2) | h3
    . obtain ⟨h1',h2'⟩:=ag.mp h1;obtain ⟨hb,o⟩:=ag.mp h1';obtain ⟨p,hn⟩:=ag.mp h2';simp only[<- k6] at hb;apply g3 hb;apply g3 g;simp only[<- k6] at o;rw[<- e9] at o;apply g3 o
      first
      | (have hd:=U8 l (d8 guard false a b) i j (f8 (fun _=>false) f);simp only[d8,ae,↓reduceIte,m9] at hd;rw[<- hd] at p)
      | (have hd:=U8 l (d8 guard true a b) i j (f8 (fun _=>false) f);simp only[d8,↓reduceIte,m9] at hd;rw[<- hd] at p)
      apply g3 p;apply g3 hf;(first | unfold j3 | unfold j4);simp only[l5,m9];exact hn
    . exfalso;obtain ⟨_,h2'⟩:=ag.mp h2;obtain ⟨k,_⟩:=ag.mp h2'
      have zb:b8 ws=l:=by
       first
       | exact V3 z0 z (inl rfl) (isOr:=false) (guard:=guard) (beq_eq.mp (by simpa[d8] using k))
       | exact V3 z0 z (inl rfl) (isOr:=true) (guard:=guard) (beq_eq.mp (by simpa[d8] using k))
      rw[beq_eq.mpr zb] at z1;cases z1
    . exfalso;obtain ⟨_,h3'⟩:=ag.mp h3;obtain ⟨k,_⟩:=ag.mp h3'
      have zb:b8 ws=l:=by
       first
       | exact V3 z0 z (inr rfl) (isOr:=false) (guard:=guard) (beq_eq.mp (by simpa[d8] using k))
       | exact V3 z0 z (inr rfl) (isOr:=true) (guard:=guard) (beq_eq.mp (by simpa[d8] using k))
      rw[beq_eq.mpr zb] at z1;cases z1)
 . rw[Y1];unfold Dw;refine V8 M l guard d d ls pz m ws ze _ _ ?_ ?_ r
   all_goals (
    intro a b i j f _ h;unfold k8 at h
    simp only[ae,↓reduceIte,v,u,t,y,x,
     aj,ak,al,an,ap,k6] at h
    first
    | (
     cases e:i2 ls a.tt b.tt (land a.tt b.tt)
     . rw[e] at h;simp at h
     cases g:beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) guard) guard
     . rw[e,g] at h;simp at h
     cases hf:n7 (land a.tt b.tt) ws
     . rw[e,g,hf] at h;simp at h
     simp only[e,g,hf,ai,ae,↓reduceIte,aq,bc,m6,m7,af,bq] at h)
    | (
     cases e:i2 ls a.tt b.tt (lor a.tt b.tt)
     . rw[e] at h;simp at h
     cases g:beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) guard) guard
     . rw[e,g] at h;simp at h
     cases hf:n8 M (lor a.tt b.tt) ws
     . rw[e,g,hf] at h;simp at h
     simp only[e,g,hf,ai,ae,↓reduceIte,aq,bc,m6,m7,af,bq] at h)
    refine ⟨rfl,?_⟩;dsimp only;apply g3 g;rw[e9,af];rcases h with (h1 | h2) | h3
    . left;obtain ⟨h1',h2'⟩:=ag.mp h1;obtain ⟨hb,o⟩:=ag.mp h1';obtain ⟨p,hn⟩:=ag.mp h2';simp only[<- k6] at hb;apply g3 hb;simp only[<- k6] at o;rw[<- e9] at o;apply g3 o
      first
      | (have hd:=V6 l (d8 guard false a b) i j (f7 f);simp only[d8,ae,↓reduceIte,j6] at hd;rw[<- hd] at p)
      | (have hd:=V6 l (d8 guard true a b) i j (f7 f);simp only[d8,↓reduceIte,j6] at hd;rw[<- hd] at p)
      apply g3 p;apply g3 hf;(first | unfold j3 | unfold j4);simp only[l5,j6];exact hn
    . right;rw[e9,af];left;obtain ⟨zd,h2'⟩:=ag.mp h2;obtain ⟨k,hn⟩:=ag.mp h2'
      first
      | (have hc:=(C9 (d8 guard false a b) a i j f).symm;simp only[d8,ae,↓reduceIte] at hc;rw[<- hc] at k)
      | (have hc:=(C9 (d8 guard true a b) a i j f).symm;simp only[d8,↓reduceIte] at hc;rw[<- hc] at k)
      apply g3 k;apply g3 zd;apply g3 hf;(first | unfold j3 | unfold j4);simp only[l5,j6];exact hn
    . right;rw[e9,af];right;obtain ⟨zc,h2'⟩:=ag.mp h3;obtain ⟨k,hn⟩:=ag.mp h2'
      first
      | (have hc:=(C9 (d8 guard false a b) b i j f).symm;simp only[d8,ae,↓reduceIte] at hc;rw[<- hc] at k)
      | (have hc:=(C9 (d8 guard true a b) b i j f).symm;simp only[d8,↓reduceIte] at hc;rw[<- hc] at k)
      apply g3 k;apply g3 zc;apply g3 hf;(first | unfold j3 | unfold j4);simp only[l5,j6];exact hn)
lemma eG (i o e d sz ls pz:ℕ) (l:ℕ->ℕ->W J->ac) (ws:W J)
  (z0:(ws.map J.tt).Nodup) (hsz:succ sz < d) :
  (i4 i o e true d sz ls pz ws ws [] 0).any (fun s=>l s.ls s.pz s.ws)=true ->
   P6 i o e (qab e 5) ls pz (beq (succ (succ sz)) d) l ws (f7 ws)=true:=by
 have v:ble (sub sz 1) d=true:=ble_eq.mpr (by change sz - 1<=d;omega);have u:ble sz d=true:=ble_eq.mpr (by omega);have t:ble (succ sz) d=true:=ble_eq.mpr (by omega);have x:beq sz d=false:=by cases h:beq sz d with | false=>rfl | true=>have:=beq_eq.mp h;omega
 have w:beq (succ sz) d=false:=by cases h:beq (succ sz) d with | false=>rfl | true=>have:=beq_eq.mp h;omega
 have p:∀ (m:ac) a b j k g,
   ws=j.reverse++a::(k.reverse++b::g) ->
   (k8 i o e true d sz ls pz ws a b a.s1 b.s1 (lor (c0 j) (c0 k)) (e5 j k g) g m).any (fun s=>l s.ls s.pz s.ws)=true ->
   i2 ls a.tt b.tt (if m then lor a.tt b.tt else land a.tt b.tt)=true /\
   D3 i o e d sz pz l ws m a b j k g=true:=by
  intro m a b j k g _ h
  cases m<;>(
   unfold k8 at h
   simp only[ae,↓reduceIte,v,u,t,x,w,
    aj,ak,an,ao,ap,k6] at h
   first
   | (
    cases f:i2 ls a.tt b.tt (land a.tt b.tt)
    . simp only[f,aj,↓reduceIte,bc,ae] at h
    cases n:beq (land (sub pz (lor (land a.a b.nc) (land b.a a.nc))) e) e
    . simp only[f,n,ai,aj,ae,↓reduceIte,bc] at h
    cases hf:n7 (land a.tt b.tt) ws
    . simp only[f,n,hf,ai,aj,ae,↓reduceIte,bc] at h
    simp only[f,n,hf,ai,ae,↓reduceIte,aq,m6,m7,af] at h)
   | (
    cases f:i2 ls a.tt b.tt (lor a.tt b.tt)
    . simp only[f,aj,↓reduceIte,bc,ae] at h
    cases n:beq (land (sub pz (lor (land a.b b.nc) (land b.b a.nc))) e) e
    . simp only[f,n,ai,aj,ae,↓reduceIte,bc] at h
    cases hf:n8 i (lor a.tt b.tt) ws
    . simp only[f,n,hf,ai,aj,ae,↓reduceIte,bc] at h
    simp only[f,n,hf,ai,ae,↓reduceIte,aq,m6,m7,af] at h)
   refine ⟨f,?_⟩;simp only[D3,ae,↓reduceIte];rw[f5];apply g3 n;rw[f5,f5,f5,f5,e9,e9,e9,af,af,af];rcases h with ((h1 | h2) | h3) | h4
   . left;obtain ⟨hb,hn⟩:=ag.mp h1;simp only[<- k6] at hb;apply g3 hb;apply g3 hf;rw[f5,f5]
     (first | unfold j3 | unfold j4);simp only[l5,j6];exact hn
   . right;left;obtain ⟨h1',hn⟩:=ag.mp h2;obtain ⟨z,hb⟩:=ag.mp h1';simp only[<- k6] at hb;apply g3 hb;rw[f5];apply g3 z;apply g3 hf;rw[f5,f5]
     (first | unfold j3 | unfold j4);simp only[l5,j6];exact hn
   . right;right;left;obtain ⟨h1',hn⟩:=ag.mp h3;obtain ⟨y,hb⟩:=ag.mp h1';simp only[<- k6] at hb;apply g3 hb;rw[f5];apply g3 y;apply g3 hf;rw[f5,f5]
     (first | unfold j3 | unfold j4);simp only[l5,j6];exact hn
   . right;right;right;obtain ⟨r,h2'⟩:=ag.mp h4;rw[f5];apply g3 r;apply g3 hf;rw[f5,f5]
     (first | unfold j3 | unfold j4);simp only[l5,j6]
     cases hc:beq (succ (succ sz)) d
     . simp only[hc,ae,↓reduceIte] at h2' ⊢;exact h2'
     . simp only[hc,↓reduceIte] at h2' ⊢;obtain ⟨z1,hn⟩:=ag.mp h2';exact g3 z1 hn)
 unfold P6
 exact V8 i o e d sz ls pz l ws z0 _ _
  (fun a b j k g q h=>by
   have ⟨hp,hd⟩:=p false a b j k g q h;exact ⟨hp,by simpa only[D3,f5,ae,↓reduceIte] using hd⟩)
  (fun a b j k g q h=>by
   have ⟨hp,hd⟩:=p true a b j k g q h;exact ⟨hp,by simpa only[D3,f5,↓reduceIte] using hd⟩)
lemma dZ {M target:ℕ} {pairs lanes:W (ℕ×ℕ)} (f k:ℕ) (nb:ac) (st0:g7)
  (p:(st0.ws.map J.tt).Nodup) (g:∀ w ∈ st0.ws,d6 M pairs lanes w)
  (n:st0.pz < 64^lanes.length) (r:∀ l < lanes.length,32<=c5 st0.pz l)
  (t:st0.ws.length<=k+4) :
  (x5 target st0.ws||(u6 M (2^pairs.length - 1) (g0 lanes.length) (k+2) (nb,st0)).any
   (fun q=>l7 M target f (2^pairs.length - 1) (g0 lanes.length) (k+2) q.1 q.2.ls q.2.pz q.2.ws))=true ->
   l7 M target f (2^pairs.length - 1) (g0 lanes.length) (k+3) nb st0.ls st0.pz st0.ws=true:=by
 have o:ble (h7 st0.ws) (succ (succ (k+2)))=true:=by
  rw[y9];exact ble_eq.mpr t
 cases nb
 . unfold l7 u6;simp only[ae,↓reduceIte,aj,an,V9];unfold X7;simp only[g6,D8,Y0,m8,o,af];intro h;rcases h with hg | d
   . exact inl hg
   . right
     cases hc:beq (d0 false st0.ws) (2^pairs.length - 1)
     . simp[hc] at d
     . simp only[hc,↓reduceIte,qan,bs,ae] at d ⊢
       cases m:beq (h7 st0.ws) (succ (succ (k+2)))
       . simp only[↓reduceIte,ae]
         have y:h7 st0.ws<=succ (k+2):=by
          rw[y9] at m ⊢;have hne:st0.ws.length≠k+4:=fun he=>by rw[beq_eq.mpr he] at m;cases m
          omega
         rw[Iy M (2^pairs.length - 1) (g0 lanes.length) (succ (k+2)) (h7 st0.ws) st0.ls st0.pz _ st0.ws y];exact d
       . simp only[↓reduceIte];rw[beq_eq.mp m] at d;rw[W3 M (2^pairs.length - 1) (g0 lanes.length) (succ (k+2)) st0.ls st0.pz _ st0.ws];exact d
 . unfold l7 u6;simp only[↓reduceIte,ai,ao,V9];unfold Y2;simp only[g6,D8,Y0,Y1,Je,m8,o,af];intro h;rcases h with hg | d
   . exact inl hg
   . right
     cases e:beq (h7 st0.ws) (succ (succ (k+2)))
     . simp only[e,↓reduceIte,ae,aq,qan,bs,af] at d ⊢;have s:h7 st0.ws≠k+4:=fun he=>by rw[beq_eq.mpr he] at e;cases e
       rw[y9] at s
       cases j:beq (h7 st0.ws) (succ (k+2))
       . simp only[↓reduceIte,ae];have hne0:st0.ws.length≠k+3:=fun he=>by rw[y9,beq_eq.mpr he] at j;cases j
         cases i:beq (succ (h7 st0.ws)) (succ (k+2))
         . simp only[↓reduceIte,ae,af];have hne1:succ st0.ws.length≠k+3:=fun he=>by rw[y9,beq_eq.mpr he] at i;cases i
           have x:succ (h7 st0.ws) < succ (k+2):=by rw[y9];omega
           rcases d with hb | hu
           . left;exact eG M (2^pairs.length - 1) (g0 lanes.length) (succ (k+2)) (h7 st0.ws) st0.ls st0.pz _ st0.ws p x hb
           . right;rw[<- m8];exact Ct (g0 lanes.length) (succ (k+2)) (h7 st0.ws) st0.ls st0.pz true _ st0.ws g (by rw[y9];omega) (ble_eq.mpr (by rw[y9];omega)).symm st0.ws [] rfl hu
         . simp only[↓reduceIte,af];have u:succ (h7 st0.ws)=succ (k+2):=beq_eq.mp i;rcases d with hb | hu
           . left;rw[<- m8];exact eF (succ (k+2)) (h7 st0.ws) st0.ls st0.pz _ st0.ws p g n r u hb
           . right;rw[<- m8];exact Ct (g0 lanes.length) (succ (k+2)) (h7 st0.ws) st0.ls st0.pz true _ st0.ws g (by rw[y9];omega) (ble_eq.mpr (by rw[y9];omega)).symm st0.ws [] rfl hu
       . simp only[↓reduceIte,af];have v:h7 st0.ws=succ (k+2):=beq_eq.mp j;rcases d with hb | hu
         . left;rw[v] at hb;rw[<- m8];exact eE (g0 lanes.length) (succ (k+2)) st0.ls st0.pz _ st0.ws p g hb
         . right
           have z0:false=ble (succ (h7 st0.ws)) (succ (k+2)):=by
            cases z:ble (succ (h7 st0.ws)) (succ (k+2))
            . rfl
            . have:=ble_eq.mp z;omega
           rw[<- m8];exact Ct (g0 lanes.length) (succ (k+2)) (h7 st0.ws) st0.ls st0.pz false _ st0.ws g (by omega) z0 st0.ws [] rfl hu
     . simp only[e,↓reduceIte] at d ⊢
       cases hc:beq (d0 false st0.ws) (2^pairs.length - 1)
       . simp[hc] at d
       . simp only[hc,↓reduceIte,qan,bs,ae] at d ⊢;rw[beq_eq.mp e] at d;rw[W3 M (2^pairs.length - 1) (g0 lanes.length) (succ (k+2)) st0.ls st0.pz _ st0.ws];exact d
lemma eV {M y:ℕ} {xh:ℕ->ad ℕ} {n:W (ℕ×ℕ)} {f:W (ℕ×ℕ)}
  (hp:∀ pq ∈ n,M.testBit pq.1=true/\y.testBit pq.1=true /\
            M.testBit pq.2=true/\y.testBit pq.2=false)
  (xn:∀ p ∈ f,p.1&&&M=p.1/\y&&&p.1≠0/\y&&&p.1≠p.1 /\
   1<=p.2/\¬ l6 (e8 p.1) (g5 p.1) (y&&&p.1) (p.2 - 1) 1 (xh p.1))
  {k ls pz:ℕ} {nb:ac} {zs:W ℕ} {ws:W J}
  (yf:(ws.map J.tt).Nodup) (yb:∀ w ∈ ws,d6 M n f w)
  (xx:t4 xh f (k+3) nb.toNat pz ws)
  (ue:n9 (e8 M) (g5 M) y nb.toNat ls zs (ws.map J.tt).toFinset)
  (va:zs.length<=k+3) (vl:ws.map J.tt≠[y]) :
  ∃ (c:g7) (nb':ac),
   (if !nb||beq ws.length (k+4) then
     d0 false ws=2^n.length - 1/\nb'=false /\
     c ∈ i4 M (2^n.length - 1) (g0 f.length) false (k+3) ws.length ls pz ws ws [] 0
    else
     (nb'=true/\c ∈ i4 M (2^n.length - 1) (g0 f.length) true (k+3) ws.length ls pz ws ws [] 0) \/
     (nb'=false/\c ∈ x7 M (2^n.length - 1) (g0 f.length) (k+3) ws.length ls pz ws ws [] 0)) /\
   ∃ zs',zs'.length<=k+2 /\
    (c.ws.map J.tt).Nodup/\(∀ w ∈ c.ws,d6 M n f w) /\
    t4 xh f (k+2) nb'.toNat c.pz c.ws /\
    n9 (e8 M) (g5 M) y nb'.toNat c.ls zs' (c.ws.map J.tt).toFinset:=by
 have uz:=o6 ue
 cases zs with
 | nil =>
  obtain ⟨x,rfl,hx⟩:=V5 yf ue;exact absurd (by simp[hx]) vl
 | cons z zs' =>
  let z0:=2^n.length - 1;let gd:=g0 f.length
  have xv:∀ l < f.length,32<=c5 pz l :=
   (w7 f.length pz xx.1).mp (I6 xn yf yb xx uz va)
  have hle':zs'.length<=k+2:=by simp only[bg] at va;omega
  have x2:∀ (nu_c:ℕ) (g:ad ℕ) (zx:j2 (e8 M) (g5 M) y nu_c zs' (insert z g))
    (chkT chkS:ac) (cls zi:ℕ) (m:W J),
    (m.map J.tt).Nodup->(∀ w ∈ m,d6 M n f w) ->
    (m.map J.tt).toFinset=insert z g ->
    (chkT=true->m.length=k+3)->(chkS=true->m.length=k+2) ->
    ⟨cls,zi,m⟩ ∈ D9 z0 chkT chkS cls zi m:=by
   intro nu_c g zx chkT chkS cls zi m hnc u zh hT hS;unfold D9;cases chkT
   . simp only[ae,↓reduceIte]
     cases chkS
     . simp
     . have hd:=Cs hp hnc u (zh ▸ zx) hle' (hS rfl);simp[hd,z0]
   . have h0:=G4 hp hnc u (zh ▸ zx) hle' (hT rfl);simp[h0,z0]
  rcases ue with ⟨s',⟨⟨A,g,⟨a_tt,b_tt,ut,rfl,hz⟩,y1,xo,hs,rfl⟩,zl⟩ |
            ⟨vi,⟨A,g,⟨a_tt,rfl,hz⟩,y1,xo,hs,rfl⟩,zl⟩⟩
  . have zx:=o6 zl;have xr:z ∉ g:=fun hm=>xo (hs ▸ bw _ hm);have xj:=p3 zx;rw[bv xr] at xj;have ya:a_tt ∈ ws.map J.tt:=aF.mp (hs ▸ bx _ (by simp));have us:b_tt ∈ ws.map J.tt:=aF.mp (hs ▸ bx _ (by simp));obtain ⟨wa,yo,rfl⟩:=az.mp ya;obtain ⟨wb,yn,rfl⟩:=az.mp us;have uv:wa≠wb:=fun he=>ut (congrArg J.tt he)
    have go:∀ {d:ac} {nu_out:ℕ} {a b:J} {l0 l1 t:W J},
      nu_out<=nb.toNat ->
      ws=l0++(a::(l1++(b::t))) ->
      (ws.map J.tt).toFinset=({a.tt,b.tt}:ad ℕ) ∪ g ->
      z ∈ e8 M a.tt b.tt ->
      (ls=0\/ls=a.tt\/ls=b.tt\/ls < z) ->
      n9 (e8 M) (g5 M) y nu_out z zs' (insert z g) ->
      (∀ m:W J,(m.map J.tt).Nodup->(∀ w ∈ m,d6 M n f w) ->
       (m.map J.tt).toFinset=insert z g->d0 d m=z0) ->
      ∃ c ∈ i4 M z0 gd d (k+3) ws.length ls pz ws ws [] 0,
       ∃ zs',zs'.length<=k+2 /\
        (c.ws.map J.tt).Nodup/\(∀ w ∈ c.ws,d6 M n f w) /\
        t4 xh f (k+2) nu_out c.pz c.ws /\
        n9 (e8 M) (g5 M) y nu_out c.ls zs' (c.ws.map J.tt).toFinset:=by
     intro d nu_out a b l0 l1 t uo xi ua hz' ud xf ur;have q:=o6 xf;let r:=l0++l1++t
     have ze:ws.Perm (a::b::r):=by
      rw[xi];have p1:(l0++(a::(l1++(b::t)))).Perm (a::(l0++(l1++(b::t)))):=qaB
      have p2:(l0++(l1++(b::t))).Perm (b::(l0++l1++t)):=by
       simpa[bd] using (qaB (l₁:=l0++l1) (a:=b) (l₂:=t))
      exact p1.trans (p2.cons a)
     have xg:((a::b::r).map J.tt).Nodup:=(ze.map J.tt).nodup_iff.mp yf;have xm:a.tt ∉ r.map J.tt:=fun hm=>(bf.mp xg).1 (ch _ hm);have yl:b.tt ∉ r.map J.tt:=(bf.mp (bf.mp xg).2).1;have xd:(r.map J.tt).Nodup:=(bf.mp (bf.mp xg).2).2;have hab':a.tt≠b.tt:=fun he=>(bf.mp xg).1 (by simp[he]);have ul:ws.length=r.length+2:=by simpa using ze.length_eq
     have zg:d6 M n f a:=yb a (ze.mem_iff.mpr (by simp));have xc:d6 M n f b:=yb b (ze.mem_iff.mpr (by simp));have xb:∀ w ∈ r,d6 M n f w:=fun w hw=>yb w (ze.mem_iff.mpr (by simp[hw]));have z2:=bi.mp hz'
     have uq:v9 M z ws=true :=
      Jc z2.2.1 z2.2.2 (fun hm=>xo (aF.mpr hm))
     have un:i2 ls a.tt b.tt z=true:=gB ls a.tt b.tt z ud
     have ux:∃ e:ac,z=if e then a.tt|||b.tt else a.tt&&&b.tt:=by
      simp only[bh,bj] at z2;rcases z2.1 with h | h
      . exact ⟨false,h⟩
      . exact ⟨true,h⟩
     obtain ⟨e,zw⟩:=ux;let ys:=if e then a.lo|||b.lo else a.lo&&&b.lo;let yx:=if e then a.hi|||b.hi else a.hi&&&b.hi;let ye:=ys^^^yx;let yr:=ys&&&ye;let za:=if e then a.a&&&b.a else a.a|||b.a;let zb:=if e then a.b|||b.b else a.b&&&b.b;let zc:=za|||zb;let vd:=ye^^^yr;let znc:=o3 f.length^^^zc;let nw:J:=⟨z,ys,yx,yr,ye,vd,za,zb,zc,znc⟩
     have zr:d6 M n f nw:=by
      cases e<;>simp only[↓reduceIte,ae] at zw ys yx ye yr za zb zc nw ⊢
      . subst zw;exact gD zg xc
      . subst zw;exact gY zg xc
     have zy:∀ v,v ∈ r.map J.tt<->v ∈ g/\v≠a.tt/\v≠b.tt:=by
      intro v
      have yk:(ws.map J.tt).toFinset=insert a.tt (insert b.tt (r.map J.tt).toFinset):=by
       ext x;simp[(ze.map J.tt).mem_iff]
      have he:v ∈ insert a.tt (insert b.tt (r.map J.tt).toFinset)<->v ∈ ({a.tt,b.tt}:ad ℕ) ∪ g:=by
       rw[<- yk,<- ua]
      simp only[bh,qaq,bj,aF] at he;constructor
      . intro hv;have h1:v≠a.tt:=fun h=>xm (h ▸ hv);have h2:v≠b.tt:=fun h=>yl (h ▸ hv);rcases he.mp (inr (inr hv)) with (h | h) | hr
        . exact absurd h h1
        . exact absurd h h2
        . exact ⟨hr,h1,h2⟩
      . rintro ⟨hv,h1,h2⟩;rcases he.mpr (inr hv) with h | h | hr
        . exact absurd h h1
        . exact absurd h h2
        . exact hr
     let o:ac:=decide (a.tt ∈ g);let zu:ac:=decide (b.tt ∈ g);let zd:=(pz+(a.c&&&b.c)) - nw.c;have yg:=bZ (nw:=nw) e zg xc zw rfl hz' ze (dD xx uo) xv o zu;have zm:=yg.1;have zn:=yg.2.1
     have ym:∃ m zi,
       m=(match o,zu with | false,false=>nw::r | true,false=>nw::a::r | false,true=>nw::b::r | true,true=>nw::a::b::r) /\
       zi=(match o,zu with | false,false=>zd | true,false=>zd - a.c | false,true=>zd - b.c | true,true=>(zd - a.c) - b.c) /\
       (m.map J.tt).Nodup/\(∀ w ∈ m,d6 M n f w) /\
       (m.map J.tt).toFinset=insert z g/\m.length<=k+3:=by
      have xa:z ∉ r.map J.tt:=fun hm=>xr (zy z |>.mp hm).1;have xy:z≠a.tt:=fun he=>xo (ua ▸ by simp[he])
      have u1:z≠b.tt:=fun he=>xo (ua ▸ by simp[he])
      cases x1:o<;>cases yu:zu
      . have ha':a.tt ∉ g:=by simpa[o] using x1
        have hb':b.tt ∉ g:=by simpa[zu] using yu
        have z1:((nw::r).map J.tt).Nodup:=bf.mpr ⟨xa,xd⟩
        have zp:((nw::r).map J.tt).toFinset=insert z g:=by
         ext v;simp only[bL,qae,bh,aF,zy,nw];constructor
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
         ext v;simp only[bL,qae,bh,aF,zy,nw];constructor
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
         ext v;simp only[bL,qae,bh,aF,zy,nw];constructor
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
         ext v;simp only[bL,qae,bh,aF,zy,nw];constructor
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
     have zf:zi&&&gd=gd:=I6 xn hnc u hstep_inv' (zh ▸ q) hle'
     have xt:zd&&&gd=gd:=by
      rw[w7 f.length zd zn];intro l hl;have yq:=(w7 f.length zi hstep_inv'.1).mp zf l hl
      have hsub_le:c5 zi l<=c5 zd l:=by
       rw[zq];have zt:=n6 zg;have xq:=n6 xc
       have uu:∀ j < f.length,31<=c5 zd j:=by
        intro j hj;have hq:c5 zd j+c5 nw.c j=c5 pz j+c5 (a.c&&&b.c) j:=(yg.2.2 j hj).2;have:=xv j hj;have:=(n6 zr).2 j hj |>.1;omega
       cases o<;>cases zu
       . exact le_refl _
       . rw[(m4 f.length zd b.c zn xq.1 (fun j hj=>by
          have:=uu j hj;have:=(xq.2 j hj).1;omega)).2 l hl];omega
       . rw[(m4 f.length zd a.c zn zt.1 (fun j hj=>by
          have:=uu j hj;have:=(zt.2 j hj).1;omega)).2 l hl];omega
       . have ub:=m4 f.length zd a.c zn zt.1 (fun j hj=>by
          have:=uu j hj;have:=(zt.2 j hj).1;omega)
         have vg:=m4 f.length (zd - a.c) b.c ub.1 xq.1 (fun j hj=>by
          rw[ub.2 j hj];have:=uu j hj;have:=(zt.2 j hj).1;have:=(xq.2 j hj).1;omega)
         rw[vg.2 l hl,ub.2 l hl];omega
      omega
     have uh:d0 d m=z0:=ur m hnc u zh
     have zz:lor (lor (lor 0 (d0 d l0)) (d0 d l1)) (d0 d t)=d0 d r:=by
      simp[r,D1,bk]
     have uw:⟨z,zi,m⟩ ∈ k8 M z0 gd d (k+3) ws.length ls pz ws a b (e7 d a) (e7 d b)
       (lor (lor 0 (d0 d l0)) (d0 d l1)) r t e:=by
      unfold k8
      have hpor':i2 ls a.tt b.tt (if e then lor a.tt b.tt else land a.tt b.tt)=true:=by
       cases e<;>simp only[↓reduceIte,ae] at zw ⊢<;>simpa[i0,i7,<- zw] using un
      have hfr':(if e then n8 M z ws else n7 z ws)=true:=by
       cases e<;>simp only[↓reduceIte,ae]
       . exact cD uq
       . exact cM uq
      have vc:∀ p ∈ f,p.1≠0:=fun p hp h0=>(xn p hp).2.1 (by rw[h0,Nat.and_zero])
      have uc:(if e then sub pz (lor (land a.b b.nc) (land b.b a.nc))
        else sub pz (lor (land a.a b.nc) (land b.a a.nc)))=zd:=by
       have h1:=eS vc zg xc xx.1 xv (fun l hl=>(xx.2 l hl).1) e;simpa[zd,nw,zc,za,zb] using h1
      have yj:beq (land zd gd) gd=true:=beq_eq.mpr xt;simp only[hpor',uc,yj,ai,ae,↓reduceIte]
      have xl:lor (lor (lor (lor 0 (d0 d l0)) (d0 d l1)) (d0 d t)) (if d then ye else yr) =
        e7 d nw|||d0 d r:=by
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
        xor (qab gd 5) (lor (if e then land a.a b.a else lor a.a b.a) (if e then lor a.b b.b else land a.b b.b))⟩:J)=nw:=by
       have vf:gd>>>5=o3 f.length:=dE f.length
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
        e7 d nw|||d0 d r:=by
       cases e<;>simpa[ys,yx,ye,yr,i0,i7,u8] using xl
      rw[y2,uy,yw,zz,yz,yy];simp only[hfr',ai,ae,↓reduceIte,bp]
      cases x1:o<;>cases yu:zu<;>simp only[x1,yu] at zv zq
      . subst zv;subst zq;left;left;left;have zo:ble (sub ws.length 1) (k+3)=true:=ble_eq.mpr (by change ws.length - 1<=k+3;simp at s;omega);have zj:beq (e7 d nw|||d0 d r) z0=true:=by simpa[beq_eq,o7] using uh
        have ve:(!(d&&beq ws.length (k+3))||(beq (lor (d0 d r) nw.s0) z0||beq (lor (d0 d r) nw.a0) z0))=true:=by
         cases ui:d&&beq ws.length (k+3)
         . simp
         . simp only[ai,ao];obtain ⟨rfl,v2⟩:=ag.mp ui;have hlen0':=beq_eq.mp v2;exact dS hp hnc u (zh ▸ q) hle' (by simp;omega)
        simp only[zo,zj,ve,qaC,↓reduceIte]
        exact x2 nu_out g q false (d&&beq ws.length (k+3)) z zd (nw::r) hnc u zh (by simp)
         (fun h=>by have yv:=beq_eq.mp (ag.mp h).2;simp;omega)
      . subst zv;subst zq;left;right;have zo:ble ws.length (k+3)=true:=ble_eq.mpr (by simp at s;omega);have xe:beq (land (sub zd b.c) gd) gd=true:=beq_eq.mpr zf
        have zj:beq (lor (e7 d nw|||d0 d r) (e7 d b)) z0=true:=by
         rw[beq_eq,i7,<- uh,o7,o7];apply aw;intro i;simp only[au]
         cases (e7 d nw).testBit i<;>cases (d0 d r).testBit i<;>cases (e7 d b).testBit i<;>rfl
        have u2:(!(d&&beq (succ ws.length) (k+3))||E1 z0 (d0 d r) nw.s0 nw.a0 b.s0 b.a0)=true:=by
         cases ui:d&&beq (succ ws.length) (k+3)
         . simp
         . simp only[ai,ao];obtain ⟨rfl,yh⟩:=ag.mp ui;have hlen1':=beq_eq.mp yh;exact Ix hp hnc u (zh ▸ q) hle' (by simp;omega)
        simp only[zo,xe,zj,u2,qaI,qaC,↓reduceIte]
        exact x2 nu_out g q (d&&beq ws.length (k+3)) (d&&beq (succ ws.length) (k+3)) z (zd - b.c) (nw::b::r) hnc u zh
         (fun h=>by have yv:=beq_eq.mp (ag.mp h).2;simp;omega)
         (fun h=>by have yv:=beq_eq.mp (ag.mp h).2;simp;omega)
      . subst zv;subst zq;left;left;right;have zo:ble ws.length (k+3)=true:=ble_eq.mpr (by simp at s;omega);have xe:beq (land (sub zd a.c) gd) gd=true:=beq_eq.mpr zf
        have zj:beq (lor (e7 d nw|||d0 d r) (e7 d a)) z0=true:=by
         rw[beq_eq,i7,<- uh,o7,o7];apply aw;intro i;simp only[au]
         cases (e7 d nw).testBit i<;>cases (d0 d r).testBit i<;>cases (e7 d a).testBit i<;>rfl
        have u2:(!(d&&beq (succ ws.length) (k+3))||E1 z0 (d0 d r) nw.s0 nw.a0 a.s0 a.a0)=true:=by
         cases ui:d&&beq (succ ws.length) (k+3)
         . simp
         . simp only[ai,ao];obtain ⟨rfl,yh⟩:=ag.mp ui;have hlen1':=beq_eq.mp yh;exact Ix hp hnc u (zh ▸ q) hle' (by simp;omega)
        simp only[zo,xe,zj,u2,qaI,qaC,↓reduceIte]
        exact x2 nu_out g q (d&&beq ws.length (k+3)) (d&&beq (succ ws.length) (k+3)) z (zd - a.c) (nw::a::r) hnc u zh
         (fun h=>by have yv:=beq_eq.mp (ag.mp h).2;simp;omega)
         (fun h=>by have yv:=beq_eq.mp (ag.mp h).2;simp;omega)
      . subst zv;subst zq;right;have zo:ble (succ ws.length) (k+3)=true:=ble_eq.mpr (by simp at s;omega);have xe:beq (land (sub (sub zd a.c) b.c) gd) gd=true:=beq_eq.mpr zf;simp only[zo,xe,qaC,↓reduceIte]
        exact x2 nu_out g q (d&&beq (succ ws.length) (k+3)) (d&&beq (succ (succ ws.length)) (k+3)) z ((zd - a.c) - b.c) (nw::a::b::r) hnc u zh
         (fun h=>by have yv:=beq_eq.mp (ag.mp h).2;simp;omega)
         (fun h=>by have yv:=beq_eq.mp (ag.mp h).2;simp;omega)
     have yt:⟨z,zi,m⟩ ∈ i4 M z0 gd d (k+3) ws.length ls pz ws ws [] 0:=by
      have u3:⟨z,zi,m⟩ ∈ i4 M z0 gd d (k+3) ws.length ls pz ws (l0++(a::(l1++(b::t)))) [] 0:=by
       apply cO l0 [] 0 l1 t ⟨z,zi,m⟩;have vh:e5 (l0.reverse++[]) l1.reverse t=r:=by simp[e5,r]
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
    . have yd:d0 false ws=z0:=by
       rcases Bool.or_eq_true_iff.mp xk with hnb0 | xz
       . cases nb with
         | false=>exact Cv hp yb uz
         | true=>simp at hnb0
       . exact G4 hp yf yb uz va (beq_eq.mp xz)
      have zk:n9 (e8 M) (g5 M) y 0 z zs' (insert z g):=by
       rcases Bool.or_eq_true_iff.mp xk with hnb0 | xz
       . cases nb with
         | false=>simpa using zl
         | true=>simp at hnb0
       . have hlen_t:ws.length=k+4:=beq_eq.mp xz
         have hwr:ws.length<=g.card+2:=by
          rw[<- cb J.tt,<- bR yf,hs];have h1:=cf ({wa.tt,wb.tt}:ad ℕ) g;have h2:=ct wa.tt {wb.tt};simp at h2;omega
         have vb:(insert z g).card=zs'.length+1:=by
          rw[bv xr];omega
         exact cG zl vb
      have xp:∀ (m:W J),(m.map J.tt).Nodup->(∀ w ∈ m,d6 M n f w) ->
        (m.map J.tt).toFinset=insert z g->d0 false m=z0:=fun m _ u zh =>
       Cv hp u (zh ▸ o6 zk)
      obtain ⟨l0,l1,t,xi | xi⟩:=Jq yo yn uv
      . obtain ⟨c,hc,rest_ex⟩:=go (d:=false) (nu_out:=0) (Nat.zero_le _) xi hs hz xu zk xp;exact ⟨c,false,by simp[xk,yd,hc,z0,gd],rest_ex⟩
      . obtain ⟨c,hc,rest_ex⟩:=go (d:=false) (nu_out:=0) (Nat.zero_le _) xi (by rw[hs,Finset.pair_comm]) (Jn M wa.tt wb.tt ▸ hz) (by tauto) zk xp;exact ⟨c,false,by simp[xk,yd,hc,z0,gd],rest_ex⟩
    . have vj:nb=true:=by
       cases nb with
       | false=>simp at xk
       | true=>rfl
      subst vj
      have yc:beq ws.length (k+4)=false:=by
       cases hb:beq ws.length (k+4)
       . rfl
       . exfalso;exact xk (by simp[hb])
      obtain ⟨l0,l1,t,xi | xi⟩:=Jq yo yn uv
      . obtain ⟨c,hc,rest_ex⟩:=go (d:=true) (nu_out:=1) (le_refl _) xi hs hz xu zl (fun _ _ u zh=>I4 hp u (zh ▸ zx));exact ⟨c,true,by simp[yc,hc,z0,gd],rest_ex⟩
      . obtain ⟨c,hc,rest_ex⟩:=go (d:=true) (nu_out:=1) (le_refl _) xi (by rw[hs,Finset.pair_comm]) (Jn M wa.tt wb.tt ▸ hz) (by tauto) zl (fun _ _ u zh=>I4 hp u (zh ▸ zx));exact ⟨c,true,by simp[yc,hc,z0,gd],rest_ex⟩
  . cases nb with
    | false=>simp at vi
    | true =>
     have zk:n9 (e8 M) (g5 M) y 0 z zs' (insert z g):=by simpa using zl
     have xs:=o6 zk;have xr:z ∉ g:=fun hm=>xo (hs ▸ bw _ hm);have xj:=p3 xs;rw[bv xr] at xj;have ya:a_tt ∈ ws.map J.tt:=aF.mp (hs ▸ bx _ (by simp));obtain ⟨a,uj,rfl⟩:=az.mp ya;have z2:=bi.mp hz;have xw:z=M^^^a.tt:=bj.mp z2.1
     have uk:ws.length<=k+3:=by
      rw[<- cb J.tt,<- bR yf,hs];have:=cf ({a.tt}:ad ℕ) g;rw[cd] at this;omega
     have uq:v9 M z ws=true :=
      Jc z2.2.1 z2.2.2 (fun hm=>xo (aF.mpr hm))
     have um:E0 ls a.tt z=true:=fL ls a.tt z (by
      rcases y1 with h0 | hm | v1
      . exact inl h0
      . exact inr (inl (bj.mp hm))
      . exact inr (inr v1))
     obtain ⟨l0,t,xi⟩:=qav uj;let r:=l0++t;have ze:ws.Perm (a::r):=by rw[xi];exact qaB
     have yp:((a::r).map J.tt).Nodup:=(ze.map J.tt).nodup_iff.mp yf;have xm:a.tt ∉ r.map J.tt:=(bf.mp yp).1;have xd:(r.map J.tt).Nodup:=(bf.mp yp).2;have ul:ws.length=r.length+1:=by simpa using ze.length_eq
     have zg:d6 M n f a:=yb a uj;have xb:∀ w ∈ r,d6 M n f w:=fun w hw=>yb w (ze.mem_iff.mpr (by simp[hw]));let nw:J:=⟨z,z0^^^a.lo,z0^^^a.hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩
     have zr:d6 M n f nw:=by
      subst xw;exact gE (fun pq h=>⟨(hp pq h).1,(hp pq h).2.2.1⟩) (fun p h=>(xn p h).1) zg
     have zy:∀ v,v ∈ r.map J.tt<->v ∈ g/\v≠a.tt:=by
      intro v
      have yk:(ws.map J.tt).toFinset=insert a.tt (r.map J.tt).toFinset:=by
       ext x;simp[(ze.map J.tt).mem_iff]
      have he:v ∈ insert a.tt (r.map J.tt).toFinset<->v ∈ ({a.tt}:ad ℕ) ∪ g:=by rw[<- yk,<- hs]
      simp only[bh,qaq,bj,aF] at he;constructor
      . intro hv;have up:v≠a.tt:=fun h=>xm (h ▸ hv);rcases he.mp (inr hv) with h1 | hr
        . exact absurd h1 up
        . exact ⟨hr,up⟩
      . rintro ⟨hv,up⟩;rcases he.mpr (inr hv) with h1 | hr
        . exact absurd h1 up
        . exact hr
     let o:ac:=decide (a.tt ∈ g);have yg:=cE (nw:=nw) (fun p h=>(xn p h).1) zg xw rfl hz ze xx xv o;have zm:=yg.1;have zn:=yg.2.1;have xa:z ∉ r.map J.tt:=fun hm=>xr (zy z |>.mp hm).1;have xy:z≠a.tt:=fun he=>xo (hs ▸ by simp[he])
     let m:=if o then nw::a::r else nw::r;let zi:=if o then (pz - a.c) - a.c else pz - a.c
     have z1:(m.map J.tt).Nodup:=by
      cases x1:o<;>simp only[m,x1,↓reduceIte,ae]
      . exact bf.mpr ⟨xa,xd⟩
      . exact bf.mpr ⟨by simp[nw,xy,xa],bf.mpr ⟨xm,xd⟩⟩
     have u:∀ w ∈ m,d6 M n f w:=by
      cases x1:o<;>simp only[m,x1,↓reduceIte,ae]
      . intro w hw;rcases aN.mp hw with rfl | hw;exact zr;exact xb w hw
      . intro w hw;rcases aN.mp hw with rfl | hw;exact zr;rcases aN.mp hw with rfl | hw;exact zg;exact xb w hw
     have zh:(m.map J.tt).toFinset=insert z g:=by
      cases x1:o<;>simp only[m,x1,↓reduceIte,ae]
      . have ha':a.tt ∉ g:=by simpa[o] using x1
        ext v;simp only[bL,qae,bh,aF,zy,nw];constructor
        . rintro (rfl | ⟨hv,_⟩);exact inl rfl;exact inr hv
        . rintro (rfl | hv);exact inl rfl;exact inr ⟨hv,fun h=>ha' (h ▸ hv)⟩
      . have ha':a.tt ∈ g:=by simpa[o] using x1
        ext v;simp only[bL,qae,bh,aF,zy,nw];constructor
        . rintro (rfl | rfl | ⟨hv,_⟩);exact inl rfl;exact inr ha';exact inr hv
        . rintro (rfl | hv);exact inl rfl
          by_cases h1:v=a.tt
          . exact inr (inl h1)
          . exact inr (inr ⟨hv,h1⟩)
     have s:m.length<=k+3:=by
      rw[<- cb J.tt,<- bR z1,zh,bv xr];omega
     have zf:zi&&&gd=gd:=I6 xn z1 u zm (zh ▸ xs) hle'
     have xt:(pz - a.c)&&&gd=gd:=by
      rw[w7 f.length (pz - a.c) zn];intro l hl;have yq:=(w7 f.length zi zm.1).mp zf l hl
      cases x1:o<;>simp only[zi,x1,↓reduceIte,ae] at yq
      . exact yq
      . have zt:=n6 zg
        have ub:=m4 f.length (pz - a.c) a.c zn zt.1
         (fun j hj=>by rw[(yg.2.2 j hj).2];have:=xv j hj;have:=(zt.2 j hj).1;omega)
        rw[ub.2 l hl] at yq;omega
     have yi:d0 false m=z0:=Cv hp u (zh ▸ xs)
     have zz:lor (lor 0 (d0 false l0)) (d0 false t)=d0 false r:=by
      simp[r,D1]
     have vk:⟨z,zi,m⟩ ∈ J3 M z0 gd (k+3) ws.length ls pz ws a (lor 0 (d0 false l0)) r t:=by
      unfold J3;have hpor':E0 ls a.tt (xor M a.tt)=true:=by simpa[u8,<- xw] using um
      have hpz0':beq (land (sub pz a.c) gd) gd=true:=beq_eq.mpr xt;have hfr':v9 M (xor M a.tt) ws=true:=by simpa[u8,<- xw] using uq
      simp only[hpor',ai,ae,↓reduceIte,hpz0',hfr',bp]
      have y2:(⟨xor M a.tt,xor z0 a.lo,xor z0 a.hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩:J)=nw:=by
       simp[nw,xw]
      have xl:lor (lor (lor 0 (d0 false l0)) (d0 false t)) a.a0 =
        e7 false nw|||d0 false r:=by
       rw[zz,i7,bl];rfl
      rw[y2,xl,show xor M a.tt=z from xw.symm]
      cases x1:o<;>simp only[m,zi,x1,↓reduceIte,ae] at z1 u zh s zf yi ⊢
      . left;have zo:ble ws.length (k+3)=true:=ble_eq.mpr uk;have zj:beq (e7 false nw|||d0 false r) z0=true:=by simpa[beq_eq,o7] using yi
        simp[zo,zj]
      . right;have zo:ble (succ ws.length) (k+3)=true:=ble_eq.mpr (by simp at s;omega);have xe:beq (land (sub (sub pz a.c) a.c) gd) gd=true:=beq_eq.mpr zf
        have zj:beq (lor (e7 false nw|||d0 false r) a.s0) z0=true:=by
         rw[beq_eq,i7,<- yi,o7,o7];apply aw;intro i;simp only[au]
         change ((e7 false nw).testBit i||(d0 false r).testBit i||(e7 false a).testBit i) =
             ((e7 false nw).testBit i||((e7 false a).testBit i||(d0 false r).testBit i))
         cases (e7 false nw).testBit i<;>cases (d0 false r).testBit i<;>cases (e7 false a).testBit i<;>rfl
        simp only[zo,xe,zj,qaC,↓reduceIte,List.mem_singleton];rfl
     have ug:⟨z,zi,m⟩ ∈ x7 M z0 gd (k+3) ws.length ls pz ws ws [] 0:=by
      have u3:⟨z,zi,m⟩ ∈ x7 M z0 gd (k+3) ws.length ls pz ws (l0++(a::t)) [] 0:=by
       apply dX l0 [] 0 t ⟨z,zi,m⟩;simpa[r] using vk
      rwa [<- xi] at u3
     have uf:beq ws.length (k+4)=false:=by
      cases hb:beq ws.length (k+4)
      . rfl
      . have:=beq_eq.mp hb;omega
     exact ⟨⟨z,zi,m⟩,false,by simp[uf,ug,z0,gd],zs',hle',z1,u,zm,zh ▸ zk⟩
lemma Iv {M target:ℕ} {avM_fn:ℕ->ad ℕ} {pairs:W (ℕ×ℕ)} {lanes:W (ℕ×ℕ)}
  (z:target≠0) (y:target≠M)
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  (t:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1<=p.2/\¬ l6 (e8 p.1) (g5 p.1) (target&&&p.1) (p.2 - 1) 1 (avM_fn p.1)) :
  ∀ (k:ℕ) (nb:ac) (ls pz:ℕ) (zs:W ℕ) (ws:W J),
   (ws.map J.tt).Nodup->(∀ w ∈ ws,d6 M pairs lanes w) ->
   t4 avM_fn lanes k nb.toNat pz ws ->
   n9 (e8 M) (g5 M) target nb.toNat ls zs (ws.map J.tt).toFinset ->
   zs.length<=k ->
   l7 M target (M^^^target) (2^pairs.length - 1) (g0 lanes.length) k nb ls pz ws=true:=by
 intro k;induction k with
 | zero =>
  intro nb ls pz zs ws e _ _ d f;have z0:zs=[]:=qag (by omega);subst z0;obtain ⟨x,rfl,hx⟩:=V5 e d
  cases nb<;>simp[l7,y6,Jl,hx]
 | succ k ih =>
  cases k with
  | zero =>
   intro nb ls pz zs ws e _ _ d f
   cases nb
   . unfold l7 y6;simp only[ae,↓reduceIte];exact Cw e (o6 d) f
   . unfold l7 y6;simp only[↓reduceIte];exact Cw e (o6 d) f
  | succ k =>
   cases k with
   | zero =>
    intro nb ls pz zs ws e m _ d f
    cases nb
    . unfold l7 y6;simp only[ae,↓reduceIte];exact Is e (fun w hw=>(m w hw).sub) z y (o6 d) f
    . unfold l7 y6;simp only[↓reduceIte];exact Is e (fun w hw=>(m w hw).sub) z y (o6 d) f
   | succ k =>
    intro nb ls pz zs ws e m j d f
    have o:ws.length<=k+4:=by
     have hc:=p3 (o6 d);rw[bR e,cb] at hc;omega
    have n:∀ l < lanes.length,32<=c5 pz l :=
     (w7 lanes.length pz j.1).mp (I6 t e m j (o6 d) f)
    apply dZ (M:=M) (target:=target) (pairs:=pairs) (lanes:=lanes) (M^^^target) k nb ⟨ls,pz,ws⟩
     e m j.1 n o
    rw[af]
    by_cases hg:ws.map J.tt=[target]
    . left;simp[Jl,hg]
    . right;obtain ⟨c,nb',i,zs',hle',hnc,q,h,g⟩:=eV hp t e m j d f hg;unfold u6;simp only[y9]
      by_cases r:(!nb||beq ws.length (k+4))=true
      . simp only[r,↓reduceIte] at i ⊢;obtain ⟨s,rfl,v⟩:=i;have u:beq (d0 false ws) (2^pairs.length - 1)=true:=beq_eq.mpr s;simp only[u,↓reduceIte,qan,bs,bz];exact ⟨c,v,ih false c.ls c.pz zs' c.ws hnc q h g hle'⟩
      . simp only[r,ae,↓reduceIte,aq,qan,bs,af,bz] at i ⊢;rcases i with ⟨rfl,v⟩ | ⟨rfl,z1⟩
        . left;exact ⟨c,v,ih true c.ls c.pz zs' c.ws hnc q h g hle'⟩
        . right;exact ⟨c,z1,ih false c.ls c.pz zs' c.ws hnc q h g hle'⟩
def B2 (tt:ℕ):W (ℕ×ℕ)->ℕ
 | []=>0
 | (m,_)::rest=>(if beq (land tt m) 0 then 1 else 0)+64*B2 tt rest
def B3 (tt:ℕ):W (ℕ×ℕ)->ℕ
 | []=>0
 | (m,_)::rest=>(if beq (land tt m) m then 1 else 0)+64*B3 tt rest
lemma cU (tt:ℕ) (d:W (ℕ×ℕ)) :
  P2 (B2 tt d) d.length (fun l=>tt&&&(d.getD l (0,0)).1=0):=by
 induction d with
 | nil=>exact ⟨by simp[B2],fun l hl=>by simp at hl⟩
 | cons p e ih =>
  unfold B2;have f:(if beq (land tt p.1) 0 then 1 else 0)<=1:=by split_ifs<;>decide
  refine ⟨?_,fun l hl=>?_⟩
  . simp only[bg,cn,co];have:=ih.1;omega
  . cases l with
    | zero =>
     rw[p9];simp only[qas]
     have hm:((if beq (land tt p.1) 0 then 1 else 0)+64*B2 tt e) % 64 =
       (if beq (land tt p.1) 0 then 1 else 0):=by omega
     rw[hm];refine ⟨f,fun he=>?_⟩;simpa[beq_eq,i0] using he
    | succ l =>
     rw[p8]
     have hd:((if beq (land tt p.1) 0 then 1 else 0)+64*B2 tt e)/64 =
       B2 tt e:=by omega
     rw[hd];simpa[qat] using ih.2 l (dc hl)
lemma cV (tt:ℕ) (d:W (ℕ×ℕ)) :
  P2 (B3 tt d) d.length (fun l=>tt&&&(d.getD l (0,0)).1=(d.getD l (0,0)).1):=by
 induction d with
 | nil=>exact ⟨by simp[B3],fun l hl=>by simp at hl⟩
 | cons p e ih =>
  unfold B3;have f:(if beq (land tt p.1) p.1 then 1 else 0)<=1:=by split_ifs<;>decide
  refine ⟨?_,fun l hl=>?_⟩
  . simp only[bg,cn,co];have:=ih.1;omega
  . cases l with
    | zero =>
     rw[p9];simp only[qas]
     have hm:((if beq (land tt p.1) p.1 then 1 else 0)+64*B3 tt e) % 64 =
       (if beq (land tt p.1) p.1 then 1 else 0):=by omega
     rw[hm];refine ⟨f,fun he=>?_⟩;simpa[beq_eq,i0] using he
    | succ l =>
     rw[p8]
     have hd:((if beq (land tt p.1) p.1 then 1 else 0)+64*B3 tt e)/64 =
       B3 tt e:=by omega
     rw[hd];simpa[qat] using ih.2 l (dc hl)
lemma O9 {M:ℕ} {h:W (ℕ×ℕ)} {d:W (ℕ×ℕ)}
  {ws:W J} (o:∀ w ∈ ws,d6 M h d w) (i:ws.length<=63) :
  f6 ws < 64^d.length /\
  ∀ l < d.length,c5 (f6 ws) l=h8 ws l/\h8 ws l<=ws.length:=by
 induction ws with
 | nil =>
  exact ⟨Nat.pos_of_ne_zero (by positivity),fun l _=>⟨by simp[f6,h8,X5],by simp[h8]⟩⟩
 | cons w e ih =>
  have k:=o w (by simp);have m:∀ x ∈ e,d6 M h d x:=fun x hx=>o x (ch _ hx);have ⟨n,g⟩:=ih m (by simp only[bg] at i;omega);have f:=n6 k
  have j:=Cr d.length w.c (f6 e) f.1 n (fun l hl=>by
   have:=(f.2 l hl).1;have:=(g l hl).1;have:=(g l hl).2;simp only[bg] at i;omega)
  refine ⟨j.1,fun l hl=>?_⟩
  change c5 (w.c+f6 e) l=c5 w.c l+h8 e l /\
   c5 w.c l+h8 e l<=e.length+1
  rw[j.2 l hl,(g l hl).1];have:=(f.2 l hl).1;have:=(g l hl).2;exact ⟨rfl,by omega⟩
end Soundness
section CircP
def i9:ℕ:=36
def c4:ℕ:=68719476735
def g8:ℕ:=2901559154
lemma fK:c4=2^i9 - 1:=by decide +kernel
lemma D2 (r:ℕ):c4.testBit r=decide (r < i9):=by
 rw[fK,ax]
def Jr:W (Fin 6×Fin 6):=[(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,0),(1,1),(1,2),(1,3),(1,4),(1,5),(2,0),(2,1),(2,2),(2,3),(2,4),(2,5),(3,0),(3,1),(3,2),(3,3),(3,4),(3,5),(4,0),(4,1),(4,2),(4,3),(4,4),(4,5),(5,0),(5,1),(5,2),(5,3),(5,4),(5,5)]
def hU (p:Fin 6×Fin 6):W ac:=PEqualNP.Represents.oneEach p.1 p.2
def B6:W (W ac):=Jr.map hU
def b9:W ℕ:=[63,4032,258048,16515072,1056964608,67645734912,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040]
def Hf (M:ℕ):ad ℕ:=(b9.map (·&&&M)).toFinset.filter (fun w=>w≠0/\w≠M)
def c9 (M k:ℕ):Prop:=¬ l6 (e8 M) (g5 M) (g8&&&M) k 1 (Hf M)
def J8 (M:ℕ) (e:W (ℕ×ℕ)) (d:W (ℕ×ℕ)) (w:J):ac:=beq (land w.tt M) w.tt&&!beq w.tt 0&&!beq w.tt M&&beq w.lo (t7 e w.tt)&&beq w.hi (t6 e w.tt)&&beq w.s1 (xor w.lo w.hi)&&beq w.s0 (land w.lo w.s1)&&beq w.a0 (xor w.s1 w.s0)&&beq w.a (B2 w.tt d)&&beq w.b (B3 w.tt d)&&beq w.c (lor w.a w.b)&&beq w.nc (xor (o3 d.length) w.c)
def M8 (e:W (ℕ×ℕ)) (d:W (ℕ×ℕ)) (w:ℕ):J :=
 let lo:=t7 e w
 let hi:=t6 e w
 let s1:=xor lo hi
 let s0:=land lo s1
 let a0:=xor s1 s0
 let a:=B2 w d
 let b:=B3 w d
 let c:=lor a b
 let nc:=xor (o3 d.length) c
 ⟨w,lo,hi,s0,s1,a0,a,b,c,nc⟩
def x3:W ℕ->W ℕ->W ℕ
 | [],d=>d.reverse
 | x::xs,d=>if d.contains x then x3 xs d else x3 xs (x::d)
lemma X4 {M:ℕ} {e:W (ℕ×ℕ)} {d:W (ℕ×ℕ)} {w:J}
  (h:J8 M e d w=true):d6 M e d w:=by
 unfold J8 at h;simp only[ah,cj,beq_eq,i0,i7,u8] at h;obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨f,_⟩,_⟩,hlo⟩,hhi⟩,hs1⟩,hs0⟩,ha0⟩,ha⟩,hb⟩,hc⟩,hnc⟩:=h;refine ⟨f,hlo,hhi,hs1,hs0,ha0,?_,?_,hc,hnc⟩
 . rw[ha];exact cU w.tt d
 . rw[hb];exact cV w.tt d
def step (w:W ac) (g:Gate):W ac:=w++[g.op.eval (g.inputs.map fun i=>w.getD i false)]
def g9 (J:W (W ac)) (i:ℕ):ℕ:=z5 (J.map fun w=>w.getD i false)
lemma eM (J:W (W ac)) (i r:ℕ) :
  (J.map fun w=>w.getD i false).getD r false=(J.getD r []).getD i false:=by
 simp only[cw,List.getElem?_map];cases J[r]?<;>simp
lemma y5 (J:W (W ac)) (i r:ℕ) :
  (g9 J i).testBit r=(J.getD r []).getD i false:=by
 rw[g9,Dq,eM]
lemma Dv {J:W (W ac)} {r:ℕ} (h:r < J.length):J.getD r [] ∈ J:=by
 simp only[cw,cx h,Option.getD_some];exact cc h
lemma Du {J:W (W ac)} {r:ℕ} (h:J.length<=r):J.getD r []=[]:=by
 simp[List.getElem?_eq_none h]
lemma eO {w:W ac} {g:Gate} {i:ℕ} (hi:i≠w.length) :
  (step w g).getD i false=w.getD i false:=by
 simp only[step,cw];rcases Nat.lt_or_gt_of_ne hi with h | h
 . rw[List.getElem?_append_left h]
 . rw[List.getElem?_eq_none (by simp;omega),List.getElem?_eq_none (by omega)]
lemma eN {w:W ac} {g:Gate} :
  (step w g).getD w.length false=g.op.eval (g.inputs.map fun i=>w.getD i false):=by
 simp[step]
lemma Jj (J:W (W ac)) (g:Gate) (r:ℕ) :
  (J.map (fun w=>step w g)).getD r []=if r < J.length then step (J.getD r []) g else []:=by
 simp only[cw,List.getElem?_map]
 by_cases h:r < J.length
 . simp[h]
 . simp[h]
lemma Ea {J:W (W ac)} {L:ℕ} (hl:∀ w ∈ J,w.length=L) (g:Gate) {i:ℕ}
  (hi:i≠L):g9 (J.map (fun w=>step w g)) i=g9 J i:=by
 apply aw;intro r;rw[y5,y5,Jj]
 by_cases h:r < J.length
 . simp only[h,↓reduceIte];rw[eO (by rw[hl _ (Dv h)];exact hi)]
 . simp only[h,↓reduceIte];rw[Du (cy h)]
lemma eX {J:W (W ac)} {L:ℕ} (hl:∀ w ∈ J,w.length=L) {i:ℕ}
  (hi:L<=i):g9 J i=0:=by
 apply aw;intro r;rw[y5,cp]
 by_cases h:r < J.length
 . exact List.getD_eq_default _ _ (by rw[hl _ (Dv h)];exact hi)
 . rw[Du (cy h)];rfl
lemma fS {J:W (W ac)} (hN:J.length=i9) (i r:ℕ) (hr:i9<=r) :
  (g9 J i).testBit r=false:=by
 rw[y5,Du (by omega)];rfl
lemma Jp {x:ℕ} (hx:∀ r,i9<=r->x.testBit r=false):x&&&c4=x:=by
 apply aw;intro r;rw[ar,D2]
 by_cases h:r < i9<;>simp[h];exact hx r (cy h)
lemma Js {x:ℕ} (hx:∀ r,i9<=r->x.testBit r=false):x|||c4=c4:=by
 apply aw;intro r;rw[au,D2]
 by_cases h:r < i9<;>simp[h];exact hx r (cy h)
def Ec (g:Gate):Prop:=g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)/\g.inputs.length<=2
lemma B4 {J:W (W ac)} {L:ℕ} (hl:∀ w ∈ J,w.length=L)
  (hN:J.length=i9) (g:Gate) (z:ℕ)
  (hz:∀ r,(r < i9->z.testBit r =
    g.op.eval (g.inputs.map fun i=>(J.getD r []).getD i false)) /\
   (i9<=r->z.testBit r=false)) :
  g9 (J.map (fun w=>step w g)) L=z:=by
 apply aw;intro r;rw[y5,Jj]
 by_cases h:r < J.length
 . simp only[h,↓reduceIte];have:=eN (w:=J.getD r []) (g:=g);rw[hl _ (Dv h)] at this;rw[this,(hz r).1 (hN ▸ h)]
 . simp only[h,↓reduceIte];rw[(hz r).2 (by omega)];rfl
def Ju:GateOp->ac
 | GateOp.not=>true
 | _=>false
def y8 (gs:W Gate):ℕ:=(gs.filter fun g=>Ju g.op).length
lemma bX (C:Circuit):y8 C.gates=PEqualNP.NotBracket.notCount C:=by
 unfold y8 PEqualNP.NotBracket.notCount;congr 1;apply List.filter_congr;intro g _
 cases g.op<;>rfl
lemma eZ {J:W (W ac)} {L:ℕ} (hl:∀ w ∈ J,w.length=L)
  (hN:J.length=i9) (av:ad ℕ) (d:∀ i,k7 c4 av (g9 J i))
  (g:Gate) (hg:Ec g) :
  ∃ z,(k7 c4 av z\/(∃ a ∈ av,∃ b ∈ av,a≠b/\z ∈ e8 c4 a b) \/
    (g.op=GateOp.not/\∃ a ∈ av,z ∈ g5 c4 a)) /\
   g9 (J.map (fun w=>step w g)) L=z:=by
 obtain ⟨op,inputs⟩:=g;obtain ⟨l,n⟩:=hg;simp only[Set.mem_insert_iff,Set.mem_singleton_iff] at l;simp only at n;have hi:=fS hN;have m:∀ r,i9<=r->c4.testBit r=false:=fun r hr=>by rw[D2];simp;omega
 have hmk':∀ r,r < i9->c4.testBit r=true:=fun r hr=>by rw[D2];simp;omega
 match inputs,n with
 | [],_ =>
  rcases l with rfl | rfl | rfl
  . refine ⟨c4,inl (inr (inl rfl)),B4 hl hN _ _ ?_⟩;intro r;exact ⟨fun hr=>by simp[hmk' r hr,GateOp.eval],m r⟩
  . refine ⟨0,inl (inl rfl),B4 hl hN _ _ ?_⟩;intro r;exact ⟨fun _=>by simp[GateOp.eval],fun _=>by simp⟩
  . refine ⟨c4,inl (inr (inl rfl)),B4 hl hN _ _ ?_⟩;intro r;exact ⟨fun hr=>by simp[hmk' r hr,GateOp.eval],m r⟩
 | [i],_ =>
  rcases l with rfl | rfl | rfl
  . refine ⟨g9 J i,inl (d i),B4 hl hN _ _ ?_⟩;intro r;exact ⟨fun _=>by simp[y5,GateOp.eval],hi i r⟩
  . refine ⟨g9 J i,inl (d i),B4 hl hN _ _ ?_⟩;intro r;exact ⟨fun _=>by simp[y5,GateOp.eval],hi i r⟩
  . refine ⟨c4^^^g9 J i,?_,B4 hl hN _ _ ?_⟩
    . rcases d i with h0 | h1 | k
      . left;right;left;simp[h0]
      . left;left;simp[h1]
      . by_cases f:c4^^^g9 J i=0
        . exact inl (inl f)
        . by_cases e:c4^^^g9 J i=c4
          . exact inl (inr (inl e))
          . exact inr (inr ⟨rfl,g9 J i,k,bi.mpr ⟨dd _,f,e⟩⟩)
    . intro r;exact ⟨fun hr=>by simp[hmk' r hr,y5,GateOp.eval],
       fun hr=>by simp[m r hr,hi i r hr]⟩
 | [i,j],_ =>
  rcases l with rfl | rfl | rfl
  . refine ⟨g9 J i&&&g9 J j,?_,B4 hl hN _ _ ?_⟩
    . by_cases f:g9 J i&&&g9 J j=0
      . exact inl (inl f)
      . by_cases e:g9 J i&&&g9 J j=c4
        . exact inl (inr (inl e))
        . rcases d i with hi0 | hi1 | p
          . simp[hi0] at f
          . left;rw[hi1,bo,Jp (hi j)];exact d j
          . rcases d j with hj0 | hj1 | o
            . simp[hj0] at f
            . left;rw[hj1,Jp (hi i)];exact d i
            . by_cases he:g9 J i=g9 J j
              . left;rw[he,cm];exact d j
              . exact inr (inl ⟨_,p,_,o,he,bi.mpr ⟨by simp,f,e⟩⟩)
    . intro r;exact ⟨fun _=>by simp[y5,GateOp.eval],fun hr=>by simp[hi i r hr]⟩
  . refine ⟨g9 J i|||g9 J j,?_,B4 hl hN _ _ ?_⟩
    . by_cases f:g9 J i|||g9 J j=0
      . exact inl (inl f)
      . by_cases e:g9 J i|||g9 J j=c4
        . exact inl (inr (inl e))
        . rcases d i with hi0 | hi1 | p
          . left;rw[hi0,qaG];exact d j
          . rw[hi1,bl,Js (hi j)] at e;exact absurd rfl e
          . rcases d j with hj0 | hj1 | o
            . left;rw[hj0,cs];exact d i
            . rw[hj1,Js (hi i)] at e;exact absurd rfl e
            . by_cases he:g9 J i=g9 J j
              . left;rw[he,Nat.or_self];exact d j
              . exact inr (inl ⟨_,p,_,o,he,bi.mpr ⟨by simp,f,e⟩⟩)
    . intro r;exact ⟨fun _=>by simp[y5,GateOp.eval],fun hr=>by simp[hi i r hr,hi j r hr]⟩
  . refine ⟨c4^^^g9 J i,?_,B4 hl hN _ _ ?_⟩
    . rcases d i with h0 | h1 | k
      . left;right;left;simp[h0]
      . left;left;simp[h1]
      . by_cases f:c4^^^g9 J i=0
        . exact inl (inl f)
        . by_cases e:c4^^^g9 J i=c4
          . exact inl (inr (inl e))
          . exact inr (inr ⟨rfl,g9 J i,k,bi.mpr ⟨dd _,f,e⟩⟩)
    . intro r;exact ⟨fun hr=>by simp[hmk' r hr,y5,GateOp.eval],
       fun hr=>by simp[m r hr,hi i r hr]⟩
 | _::_::_::_,h=>simp at h
def P3 (gs:W Gate) (J:W (W ac)):W (W ac):=gs.foldl (fun J g=>J.map (fun w=>step w g)) J
lemma fD (gs:W Gate) :
  ∀ J,P3 gs J=J.map (fun w=>gs.foldl step w):=by
 induction gs with
 | nil=>intro J;simp[P3]
 | cons g gs ih=>intro J;show P3 gs (J.map (fun w=>step w g))=_;rw[ih,List.map_map];rfl
lemma fE (gs:W Gate) (hg:∀ g ∈ gs,Ec g)
  (m:g8≠0) (l:g8≠c4) :
  ∀ (L:ℕ) (J:W (W ac)) (av:ad ℕ),(∀ w ∈ J,w.length=L)->J.length=i9 ->
   (∀ i,k7 c4 av (g9 J i))->∀ o,g9 (P3 gs J) o=g8 ->
   l6 (e8 c4) (g5 c4) g8 gs.length (y8 gs) av:=by
 induction gs with
 | nil =>
  intro L J av _ _ d o ho;rcases (ho ▸ d o) with h0 | h1 | hmem
  . exact absurd h0 m
  . exact absurd h1 l
  . exact hmem
 | cons g gs ih =>
  intro L J av hl hN d o ho;obtain ⟨z,hz,f⟩:=eZ hl hN av d g (hg g (by simp))
  have hl':∀ w ∈ J.map (fun w=>step w g),w.length=L+1:=by
   intro w hw;obtain ⟨w0,k,rfl⟩:=az.mp hw;simp[step,hl w0 k]
  have hN':(J.map (fun w=>step w g)).length=i9:=by simp[hN]
  have e:y8 gs<=y8 (g::gs):=by
   unfold y8;rw[qaA];split_ifs<;>simp
  rw[bg];rcases hz with hin | ⟨a,ha,b,hb,n,hz⟩ | ⟨j,a,ha,hz⟩
  . have hinv':∀ i,k7 c4 av (g9 (J.map (fun w=>step w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw[f];exact hin
     . rw[Ea hl g hi];exact d i
    exact inl (G5 (ih (fun g hg'=>hg g (ch _ hg')) (L+1) _ av hl' hN' hinv' o ho) e)
  . have hinv':∀ i,k7 c4 (insert z av) (g9 (J.map (fun w=>step w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw[f];exact inr (inr (cg _ _))
     . rw[Ea hl g hi];rcases d i with h0 | h1 | hm
       . exact inl h0
       . exact inr (inl h1)
       . exact inr (inr (cv hm))
    exact inr (inl ⟨a,ha,b,hb,n,z,hz,
     G5 (ih (fun g hg'=>hg g (ch _ hg')) (L+1) _ (insert z av) hl' hN' hinv' o ho) e⟩)
  . have hinv':∀ i,k7 c4 (insert z av) (g9 (J.map (fun w=>step w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw[f];exact inr (inr (cg _ _))
     . rw[Ea hl g hi];rcases d i with h0 | h1 | hm
       . exact inl h0
       . exact inr (inl h1)
       . exact inr (inr (cv hm))
    have hnc_succ:y8 (g::gs)=y8 gs+1:=by
     unfold y8;rw[qaA,ite_eq_left (by simp[Ju,j])];simp
    have h:y8 (g::gs) - 1=y8 gs:=by omega
    exact inr (inr ⟨by omega,a,ha,z,hz,
     h.symm ▸ ih (fun g hg'=>hg g (ch _ hg')) (L+1) _ (insert z av) hl' hN' hinv' o ho⟩)
lemma gZ:B6.length=i9:=by decide +kernel
lemma Jt:∀ w ∈ B6,w.length=12:=by decide +kernel
lemma N7:g8≠0/\g8≠c4/\g8&&&c4=g8:=by decide +kernel
lemma fW:(qai 12).all (fun i =>
 let x:=g9 B6 i
 beq x 0||beq x c4||(b9.map (fun u=>land u c4)).contains x)=true:=by decide +kernel
lemma fV:z5 (Jr.map (fun p=>(2901559154:ℕ).testBit (6*p.1.val+p.2.val)))=g8:=by decide +kernel
def W9 (i j w:Nat):Nat:=U6 (Nat.pow 2 i) fun pi=>U6 (Nat.pow 2 j) fun pj=>qaa (motive:=fun _=>Nat) (xor w (lor pi pj)) w (Bool.beq (beq (land w pi) 0) (beq (land w pj) 0))
lemma q7D (i j w:Nat):W9 i j w=if w.testBit i=w.testBit j then w else w^^^((2^i)|||(2^j)):=by
 unfold W9;rw[Ej,Ej,Am,Am];cases w.testBit i<;>cases w.testBit j<;>rfl
lemma dI (i j w k:Nat) :
  (W9 i j w).testBit k=w.testBit (Equiv.swap i j k):=by
 rw[q7D]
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
      Nat.testBit_two_pow_self,qaI]
     cases a:w.testBit i<;>cases b:w.testBit j<;>simp_all
 . rw[Equiv.swap_apply_of_ne_of_ne ki kj]
   split
   . rfl
   . simp[Nat.testBit_two_pow_of_ne (Ne.symm ki),
      Nat.testBit_two_pow_of_ne (Ne.symm kj)]
def n3:W (Nat×Nat)->Nat->Nat
 | [],w=>w
 | (i,j)::xs,w=>W9 i j (n3 xs w)
def Dj:W (Nat×Nat)->Equiv.Perm Nat
 | []=>Equiv.refl _
 | (i,j)::xs=>(Equiv.swap i j).trans (Dj xs)
lemma N5 (xs:W (Nat×Nat)) (w k:Nat) :
  (n3 xs w).testBit k=w.testBit (Dj xs k):=by
 induction xs generalizing k with
 | nil=>rfl
 | cons p tail ih =>
  rcases p with ⟨i,j⟩;exact (dI i j _ k).trans (ih _)
lemma dG (xs:W (Nat×Nat)):Function.Injective (n3 xs):=by
 intro x y eq;apply aw;intro k;obtain ⟨j,rfl⟩:=(Dj xs).surjective k;simpa only[N5] using congrArg (fun z:Nat=>z.testBit j) eq
lemma dF (xs:W (Nat×Nat)) (a b:Nat) :
  n3 xs (a&&&b)=n3 xs a&&&n3 xs b:=by
 apply aw;intro j;simp only[N5,ar]
lemma dP (xs:W (Nat×Nat)) (a b:Nat) :
  n3 xs (a|||b)=n3 xs a|||n3 xs b:=by
 apply aw;intro j;simp only[N5,au]
lemma dH (xs:W (Nat×Nat)) (a b:Nat) :
  n3 xs (a^^^b)=n3 xs a^^^n3 xs b:=by
 apply aw;intro j;simp only[N5,ay]
lemma cW (xs:W (Nat×Nat)):n3 xs 0=0:=by
 apply aw;intro j;simp[N5]
lemma cI (xs:W (Nat×Nat)) (m g:Nat) (k nu:Nat) (s:ad Nat) :
  l6 (e8 m) (g5 m) g k nu s ->
  l6 (e8 (n3 xs m)) (g5 (n3 xs m))
   (n3 xs g) k nu (s.image (n3 xs)):=by
 let f:=n3 xs;have fi:Function.Injective f:=dG xs;have z0:f 0=0:=cW xs
 have proper {x:Nat} (hn:x≠0/\x≠m):f x≠0/\f x≠f m :=
  ⟨fun eq=>hn.1 (fi (eq.trans z0.symm)),fun eq=>hn.2 (fi eq)⟩
 induction k generalizing nu s with
 | zero =>
  intro h;exact qam f h
 | succ k ih =>
  rintro (i | ⟨a,ha,b,hb,ne,z,hz,d⟩ | ⟨j,a,ha,z,hz,d⟩)
  . exact inl (ih nu s i)
  . obtain ⟨member,pr⟩:=bi.mp hz
    refine inr (inl ⟨f a,qam f ha,f b,qam f hb,
     fun e=>ne (fi e),f z,bi.mpr ⟨?_,proper pr⟩,?_⟩)
    . rcases bh.mp member with rfl | h
      . exact bh.mpr (inl (dF xs a b))
      . rcases bj.mp h with rfl;exact bh.mpr (inr (bj.mpr (dP xs a b)))
    . simpa only[Finset.image_insert] using ih nu _ d
  . obtain ⟨member,pr⟩:=bi.mp hz
    refine inr (inr ⟨j,f a,qam f ha,f z,bi.mpr
     ⟨?_,proper pr⟩,?_⟩)
    . rcases bj.mp member with rfl;exact bj.mpr (dH xs m a)
    . simpa only[Finset.image_insert] using ih (nu - 1) _ d
def m2 (M:ℕ) (A:W ℕ):ad ℕ:=(A.map (·&&&M)).toFinset.filter (fun w=>w≠0/\w≠M)
def V (M:ℕ) (A:W ℕ) (k:ℕ):Prop:=¬ l6 (e8 M) (g5 M) (g8&&&M) k 1 (m2 M A)
def D7:W ℕ->ℕ->W ℕ
 | [],_=>[]
 | x::xs,am=>if am % 2=1 then x::D7 xs (am/2) else D7 xs (am/2)
def B (am:ℕ):W ℕ:=D7 b9 am
lemma cY {M k:ℕ} (h:c9 M k):V M b9 k:=h
lemma It {M k:ℕ} (h:V M b9 k):c9 M k:=h
lemma fH {M:ℕ} {A A':W ℕ} (h:∀ a ∈ A,a ∈ A'):m2 M A ⊆ m2 M A':=by
 intro x hx;simp only[m2,bi,aF,az] at hx ⊢;obtain ⟨⟨a,ha,rfl⟩,h0,h1⟩:=hx;exact ⟨⟨a,h a ha,rfl⟩,h0,h1⟩
lemma Ie {M k:ℕ} {A A':W ℕ} (h:∀ a ∈ A,a ∈ A')
  (h':V M A' k):V M A k :=
 fun hb=>h' (I9 hb (fH h))
lemma cP {M k:ℕ} {A A':W ℕ} (h:A.all (fun a=>A'.contains a)=true)
  (h':V M A' k):V M A k :=
 Ie (fun a ha=>bu.mp (bt.mp h a ha)) h'
lemma W8 (L:W ℕ):∀ (am a:ℕ),a ∈ D7 L am->a ∈ L:=by
 induction L with
 | nil=>intro am a ha;simp[D7] at ha
 | cons x xs ih =>
  intro am a ha;simp only[D7] at ha;split_ifs at ha
  . rcases aN.mp ha with rfl | h'
    . exact aN.mpr (inl rfl)
    . exact aN.mpr (inr (ih _ _ h'))
  . exact aN.mpr (inr (ih _ _ ha))
lemma bY (am:ℕ) {M k:ℕ} (h:c9 M k):V M (B am) k :=
 Ie (fun a ha=>W8 b9 am a ha) h
def U (M:ℕ) (A:W ℕ) (K:ℕ) (d:W ℕ):Prop:=∀ (zs:W ℕ) (S:ad ℕ),zs.length<=K->S ⊆ m2 M A->(∀ r ∈ d,r&&&M ∈ S)->¬ n9 (e8 M) (g5 M) (g8&&&M) 1 0 zs S
lemma Cl {M K:ℕ} {A:W ℕ} (h:U M A K []) :
  V M A K:=by
 intro hb;obtain ⟨zs,e,S,hS,d⟩:=dN hb;exact h zs S e hS (fun _ hr=>nomatch hr) d
lemma dY (w:ℕ) {M K:ℕ} {A A' f:W ℕ}
  (hA:A.all (fun a=>a==w||A'.contains a)=true)
  (h1:U M A' K f) (h2:U M A K (w::f)):U M A K f:=by
 intro zs S h hS d e
 by_cases hw:w&&&M ∈ S
 . refine h2 zs S h hS ?_ e;intro r hr;rcases aN.mp hr with rfl | hr'
   . exact hw
   . exact d r hr'
 . refine h1 zs S h ?_ d e;intro x hx;have g:=hS hx;simp only[m2,bi,aF,az] at g ⊢;obtain ⟨⟨a,ha,rfl⟩,h0,h1'⟩:=g;refine ⟨⟨a,?_,rfl⟩,h0,h1'⟩;have hb:=bt.mp hA a ha;simp only[af,beq_iff_eq,bu] at hb;rcases hb with rfl | hmem
   . exact absurd hx hw
   . exact hmem
def P4 (M:ℕ) (d:W ℕ) (l:W J):ac:=d.all (fun r=>(l.map J.tt).contains (land r M))
def k9 (M d:ℕ) (f:W (ℕ×ℕ)) (A:W ℕ):W J :=
 let e:=w3 M d (qai i9)
 let raw:=(A.map (fun x=>land x M)).filter (fun y=>!beq y 0&&!beq y M)
 (x3 raw []).map (M8 e f)
def B1 (M d h k i j K:ℕ) (e:W (ℕ×ℕ)) (f:W J)
  (A:W ℕ):ac :=
 let g:=w3 M d (qai i9)
 beq (land M c4) M &&
 beq d (land g8 M)&&!beq d 0&&!beq d M &&
 beq h (xor M d) &&
 beq k (2^g.length - 1) &&
 beq i (g0 e.length) &&
 beq j (m0 K e) &&
 ble K 15 &&
 e.all (fun p=>beq (land p.1 M) p.1 &&
  !beq (land g8 p.1) 0&&!beq (land g8 p.1) p.1 &&
  ble 1 p.2&&ble p.2 (16+K)) &&
 decide (f.map J.tt).Nodup &&
 f.all (J8 M g e) &&
 A.all (fun x=>let y:=land x M;beq y 0||beq y M||(f.map J.tt).contains y) &&
 f.all (fun w=>(A.map (fun x=>land x M)).contains w.tt)
def c6 (M d g j h i K:ℕ) (e:W (ℕ×ℕ)):ac :=
 let f:=w3 M d (qai i9)
 beq (land M c4) M &&
 beq d (land g8 M)&&!beq d 0&&!beq d M &&
 beq g (xor M d) &&
 beq j (2^f.length - 1) &&
 beq h (g0 e.length) &&
 beq i (m0 K e) &&
 ble K 15 &&
 e.all (fun p=>beq (land p.1 M) p.1 &&
  !beq (land g8 p.1) 0&&!beq (land g8 p.1) p.1 &&
  ble 1 p.2&&ble p.2 (16+K))
def i8 (M d f g:ℕ):ac :=
 let e:=w3 M d (qai i9)
 beq (land M c4) M &&
 beq d (land g8 M)&&!beq d 0&&!beq d M &&
 beq f (xor M d) &&
 beq g (2^e.length - 1)
def a6 (M e f K:ℕ) (d:W (ℕ×ℕ)):ac :=
 beq e (g0 d.length) &&
 beq f (m0 K d) &&
 ble K 15 &&
 d.all (fun p=>beq (land p.1 M) p.1 &&
  !beq (land g8 p.1) 0&&!beq (land g8 p.1) p.1 &&
  ble 1 p.2&&ble p.2 (16+K))
lemma a7 {M d e i g h K:ℕ} {f:W (ℕ×ℕ)}
  (hb:i8 M d e i=true)
  (hl:a6 M g h K f=true) :
  c6 M d e i g h K f=true:=by
 unfold c6;unfold i8 at hb;unfold a6 at hl;simp only[ah] at hb hl ⊢;exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨hb.1.1.1.1.1,hb.1.1.1.1.2⟩,hb.1.1.1.2⟩,hb.1.1.2⟩,hb.1.2⟩,hb.2⟩,hl.1.1.1⟩,hl.1.1.2⟩,hl.1.2⟩,hl.2⟩
lemma dU (M d g j h i K:ℕ) (f:W (ℕ×ℕ)) (e:W J)
  (A:W ℕ) :
  B1 M d g j h i K f e A =
   (c6 M d g j h i K f &&
   decide (e.map J.tt).Nodup &&
   e.all (J8 M (w3 M d (qai i9)) f) &&
   A.all (fun x=>let y:=land x M;beq y 0||beq y M||(e.map J.tt).contains y) &&
   e.all (fun w=>(A.map (fun x=>land x M)).contains w.tt)):=rfl
lemma Ji:∀ (xs d:W ℕ) (y:ℕ),y ∈ x3 xs d<->y ∈ xs\/y ∈ d:=by
 intro xs
 induction xs with
 | nil=>intro d y;simp[x3]
 | cons x xs ih =>
  intro d y
  by_cases hc:d.contains x=true
  . have hx:x ∈ d:=bu.mp hc;rw[x3,ite_eq_left hc,ih,aN];constructor
    . rintro (h | h)
      . exact inl (inr h)
      . exact inr h
    . rintro ((rfl | h) | h)
      . exact inr hx
      . exact inl h
      . exact inr h
  . rw[x3,ite_eq_right hc,ih,aN,aN];tauto
lemma dV:∀ (xs d:W ℕ),d.Nodup->(x3 xs d).Nodup:=by
 intro xs
 induction xs with
 | nil=>intro d h;rw[x3];exact List.nodup_reverse.mpr h
 | cons x xs ih =>
  intro d h
  by_cases hc:d.contains x=true
  . rw[x3,ite_eq_left hc];exact ih d h
  . rw[x3,ite_eq_right hc];exact ih _ (bf.mpr ⟨fun hx=>hc (bu.mpr hx),h⟩)
lemma hE (d e:W (ℕ×ℕ)) (w:ℕ):(M8 d e w).tt=w:=rfl
lemma fB (d e:W (ℕ×ℕ)) :
  ∀ L:W ℕ,(L.map (M8 d e)).map J.tt=L:=by
 intro L
 induction L with
 | nil=>rfl
 | cons x L ih=>simp only[bL,ih,hE]
lemma Jm (M d:ℕ) (e:W (ℕ×ℕ)) (A:W ℕ) :
  (k9 M d e A).map J.tt =
   x3 ((A.map (fun x=>land x M)).filter (fun y=>!beq y 0&&!beq y M)) [] :=
 fB _ _ _
lemma eY {M:ℕ} {d e:W (ℕ×ℕ)} {y:ℕ} (hy:land y M=y)
  (h0:beq y 0=false) (h1:beq y M=false) :
  J8 M d e (M8 d e y)=true:=by
 unfold J8 M8;simp only[hy,h0,h1,aj,Nat.beq_refl,ap]
lemma Jk {M d:ℕ} {e:W (ℕ×ℕ)} {A:W ℕ} {w:J}
  (hw:w ∈ k9 M d e A) :
  ∃ x ∈ A,w=M8 (w3 M d (qai i9)) e (land x M) /\
   beq (land x M) 0=false/\beq (land x M) M=false:=by
 simp only[k9,az] at hw;obtain ⟨y,hy,rfl⟩:=hw;have h:=(Ji _ [] y).mp hy
 simp only[List.not_mem_nil,or_false,ca,az,ah,
  cj] at h
 obtain ⟨⟨x,hx,rfl⟩,h0,h1⟩:=h;exact ⟨x,hx,rfl,h0,h1⟩
lemma Dh {M d f j g i K:ℕ} {e:W (ℕ×ℕ)} {A:W ℕ}
  (h:c6 M d f j g i K e=true) :
  B1 M d f j g i K e (k9 M d e A) A=true:=by
 rw[dU,h,ak];simp only[ah,decide_eq_true_eq,bt];refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩
 . rw[Jm];exact dV _ _ List.nodup_nil
 . intro w hw;obtain ⟨x,_,rfl,h0,h1⟩:=Jk hw;exact eY (by rw[i0,i0,bn,cm]) h0 h1
 . intro x hx
   show (beq (land x M) 0||beq (land x M) M ||
    ((k9 M d e A).map J.tt).contains (land x M))=true
   rw[Jm]
   cases h0:beq (land x M) 0
   . cases h1:beq (land x M) M
     . simp only[ao];apply bu.mpr;apply (Ji _ _ _).mpr;left;simp only[ca,az,ah,cj];exact ⟨⟨x,hx,rfl⟩,h0,h1⟩
     . simp
   . simp
 . intro w hw;obtain ⟨x,hx,rfl,_,_⟩:=Jk hw;exact bu.mpr (az.mpr ⟨x,hx,rfl⟩)
lemma E {α:Type} {P:α->Prop} {a:α} {l:W α} (ha:P a) (hl:∀ x ∈ l,P x) :
 ∀ x ∈ a::l,P x:=fI ha hl
lemma cX {M K:ℕ} {A d req':W ℕ}
  (e:req'.all (fun r=>d.contains r)=true) (h:U M A K req'):U M A K d :=
 fun zs S i hS f g =>
  h zs S i hS (fun r hr=>f r (bu.mp (bt.mp e r hr))) g
lemma bS {M K:ℕ} {A:W ℕ} (e:W ℕ) (h:V M A K) :
  U M A K e:=by
 intro zs S f hS _ d;exact h (I9 (X0 (Ic (o6 d)) f (le_refl 1)) hS)
lemma Jh {M d xe zv m o K:ℕ} {e:W (ℕ×ℕ)} {z:W J}
  {A zu:W ℕ}
  (zr:B1 M d xe zv m o K e z A=true)
  (hL:∀ p ∈ e,V p.1 A (p.2 - 1))
  (xb:∀ l ∈ z.sublists.filter (fun l=>P4 M zu l&&z8 zv m o K l),
   ∀ zs:W ℕ,zs.length<=K->¬ n9 (e8 M) (g5 M) d 1 0 zs (l.map J.tt).toFinset) :
  U M A K zu:=by
 unfold B1 at zr
 simp only[ah,cj,beq_eq,ble_eq,i0,u8,
  decide_eq_true_eq,bt,af,bu] at zr
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨zh,k⟩,xi⟩,xh⟩,hngoal⟩,xd⟩,x1⟩,x2⟩,hK15⟩,zi⟩,
  zk⟩,zj⟩,zf⟩,ze⟩:=zr
 have ya:d≠0:=fun he=>by simp[he] at xi
 have y2:d≠M:=fun he=>by simp[he] at xh
 let i:=w3 M d (qai i9)
 have v:∀ pq ∈ i,M.testBit pq.1=true/\d.testBit pq.1=true /\
   M.testBit pq.2=true/\d.testBit pq.2=false:=Dl M d (qai i9)
 have z1:∀ p ∈ e,p.1&&&M=p.1/\d&&&p.1≠0/\d&&&p.1≠p.1 /\
   1<=p.2/\¬ l6 (e8 p.1) (g5 p.1) (d&&&p.1) (p.2 - 1) 1 (m2 p.1 A):=by
  intro p hp;obtain ⟨⟨⟨⟨zg,xq⟩,xp⟩,xk⟩,_⟩:=zi p hp
  have z2:d&&&p.1=g8&&&p.1:=by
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
 have j:∀ w ∈ l,d6 M i e w:=fun w hw =>
  X4 (zj w (ca.mp hw).1)
 have zq:(l.map J.tt).toFinset=S:=by
  ext x;simp only[l,aF,az,ca,decide_eq_true_eq];constructor
  . rintro ⟨w,⟨_,xz⟩,rfl⟩;exact xz
  . intro xo;have zl:=xa xo;simp only[m2,bi,aF,az] at zl;rcases zl with ⟨⟨u,zd,rfl⟩,xx,xw⟩;rcases zf u zd with (h0 | h1) | s
    . exact absurd h0 xx
    . exact absurd h1 xw
    . obtain ⟨w,xf,zm⟩:=az.mp s;exact ⟨w,⟨xf,zm.symm ▸ xo⟩,zm⟩
 have hpor':n9 (e8 M) (g5 M) d 1 0 zs (l.map J.tt).toFinset:=zq ▸ xc;have htr':=o6 hpor'
 have zt:l.length<=K+1:=by
  have:=p3 htr';rw[bR za,cb] at this;omega
 have xn:=V7 K e (by omega)
  (fun p hp=>⟨(y p hp).1,by have:=(y p hp).2;omega⟩)
 have zo:=O9 j (by omega)
 have zb:=m4 e.length (m0 K e) (f6 l) xn.1 zo.1 (fun g f=>by
  have s:e.getD g (0,0) ∈ e:=by
   rw[cw,cx f];exact cc f
  have:=y _ s;rw[xn.2 g f,(zo.2 g f).1];have:=(zo.2 g f).2;omega)
 have zz:t4 (fun M'=>m2 M' A) e K 1 (o - f6 l) l:=by
  rw[x2];refine ⟨zb.1,fun g f=>?_⟩
  have s:e.getD g (0,0) ∈ e:=by
   rw[cw,cx f];exact cc f
  have yi:=z1 _ s;have hlb:=y _ s;rw[zb.2 g f,xn.2 g f,(zo.2 g f).1];have hsl:=(zo.2 g f).2;refine ⟨by omega,0,0,m2 (e.getD g (0,0)).1 A,by omega,de _,?_,by omega⟩;intro w hw;have zn:w ∈ z:=(ca.mp hw).1;obtain ⟨u,zd,xg⟩:=az.mp (ze w zn)
  have xy:w.tt&&&(e.getD g (0,0)).1=u&&&(e.getD g (0,0)).1:=by
   rw[<- xg,bn,bo M _,yi.1]
  rw[xy]
  by_cases h0:u&&&(e.getD g (0,0)).1=0
  . exact inl h0
  . by_cases h1:u&&&(e.getD g (0,0)).1=(e.getD g (0,0)).1
    . exact inr (inl h1)
    . exact inr (inr (bi.mpr ⟨aF.mpr (az.mpr ⟨u,zd,rfl⟩),h0,h1⟩))
 have xm:(o - f6 l)&&&m=m:=by
  rw[x1];exact I6 (avM_fn:=fun M'=>m2 M' A) z1 za j zz htr' t
 have yh:l.isEmpty=false:=by
  cases hl:l
  . exfalso;have h1:=I4 v j htr';rw[hl,D5] at h1
    have zx:0 < i.length:=by
     have xt:∃ b < i9,M.testBit b=true/\d.testBit b=true:=by
      by_contra zc;push Not at zc;apply ya;apply aw;intro b;rw[cp]
      by_cases hb':b < i9
      . by_cases z0:M.testBit b=true
        . exact df.mpr (zc b hb' z0)
        . have xl:M.testBit b=false:=df.mpr z0;rw[k,ar,xl,br]
      . have z0:M.testBit b=false:=by
         have:=congrArg (fun n=>n.testBit b) zh;rw[ar,D2] at this;simp[hb'] at this;exact this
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
         have:=congrArg (fun n=>n.testBit b) zh;rw[ar,D2] at this;simp[hb'] at this;exact this
        rw[k,ar,z0,br]
     obtain ⟨p,xk,yf,ye⟩:=xt;obtain ⟨q,yd,yc,yb⟩:=xu
     have s:(p,q) ∈ i:=by
      simp only[i,Da,O8,qaz,az,ca,List.mem_range,
       ah,cj]
      exact ⟨p,⟨xk,yf,ye⟩,q,⟨yd,yc,yb⟩,rfl⟩
     exact List.length_pos_of_mem s
    have hpow:1 < 2^i.length:=Nat.one_lt_pow (Nat.ne_of_gt zx) (by decide);omega
  . rfl
 have yg:z8 zv m o K l=true:=by
  unfold z8;simp only[yh,aj,ak,ah,ble_eq,beq_eq,i0];refine ⟨⟨⟨zt,xm⟩,?_⟩,?_⟩
  . rw[xd]
    cases xv:beq l.length (K+1)
    . simp only[aj];exact I4 v j htr'
    . simp only[ai];exact G4 v za j htr' t (beq_eq.mp xv)
  . split_ifs with h
    . rw[xd];exact Cs v za j htr' t h
    . rfl
 have zw:P4 M zu l=true:=by
  simp only[P4,bt,i0,bu];intro r hr;have xs:=xr r hr;rw[<- zq] at xs;exact aF.mp xs
 have zp:l ∈ z.sublists.filter (fun l=>P4 M zu l&&z8 zv m o K l) :=
  ca.mpr ⟨zy,by simp[zw,yg]⟩
 exact xb l zp zs t hpor'
lemma cJ {M d ze zn o j K:ℕ} {e:W (ℕ×ℕ)} {f:W J}
  {A:W ℕ}
  (zt:B1 M d ze zn o j K e f A=true)
  (hL:∀ p ∈ e,V p.1 A (p.2 - 1))
  (zv:z8 zn o j K f=true ->
   !l7 M d ze zn o K true 0 (sub j (f6 f)) f=true) :
  U M A K A:=by
 unfold B1 at zt
 simp only[ah,cj,beq_eq,ble_eq,i0,u8,
  decide_eq_true_eq,bt,af,bu] at zt
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨zk,t⟩,xb⟩,xa⟩,zx⟩,zr⟩,zj⟩,zy⟩,hK15⟩,zl⟩,
  g⟩,zm⟩,zg⟩,z2⟩:=zt
 have xm:d≠0:=fun he=>by simp[he] at xb
 have xl:d≠M:=fun he=>by simp[he] at xa
 let s:=w3 M d (qai i9)
 have r:∀ pq ∈ s,M.testBit pq.1=true/\d.testBit pq.1=true /\
   M.testBit pq.2=true/\d.testBit pq.2=false:=Dl M d (qai i9)
 have v:∀ p ∈ e,p.1&&&M=p.1/\d&&&p.1≠0/\d&&&p.1≠p.1 /\
   1<=p.2/\¬ l6 (e8 p.1) (g5 p.1) (d&&&p.1) (p.2 - 1) 1 (m2 p.1 A):=by
  intro p hp;obtain ⟨⟨⟨⟨zh,xk⟩,xj⟩,xc⟩,_⟩:=zl p hp
  have zb:d&&&p.1=g8&&&p.1:=by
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
 have m:∀ w ∈ f,d6 M s e w:=fun w hw=>X4 (zm w hw)
 have xe:(f.map J.tt).toFinset=S:=by
  rw[<- xf];ext x;simp only[l,aF,az,ca,decide_eq_true_eq];constructor
  . rintro ⟨w,⟨_,xv⟩,rfl⟩;exact xv
  . intro xi;have zo:=zz xi;simp only[m2,bi,aF,az] at zo;rcases zo with ⟨⟨u,z1,rfl⟩,xt,xs⟩;rcases zg u z1 with (h0 | h1) | y
    . exact absurd h0 xt
    . exact absurd h1 xs
    . obtain ⟨w,x2,zp⟩:=az.mp y;exact ⟨w,⟨x2,zp.symm ▸ xi⟩,zp⟩
 have hpor':n9 (e8 M) (g5 M) d 1 0 zs (f.map J.tt).toFinset:=xe ▸ x1;have htr':=o6 hpor'
 have zu:f.length<=K+1:=by
  have:=p3 htr';rw[bR g,cb] at this;omega
 have xh:=V7 K e (by omega)
  (fun p hp=>⟨(z0 p hp).1,by have:=(z0 p hp).2;omega⟩)
 have zq:=O9 m (by omega)
 have zc:=m4 e.length (m0 K e) (f6 f) xh.1 zq.1 (fun k i=>by
  have y:e.getD k (0,0) ∈ e:=by
   rw[cw,cx i];exact cc i
  have:=z0 _ y;rw[xh.2 k i,(zq.2 k i).1];have:=(zq.2 k i).2;omega)
 have zi:t4 (fun M'=>m2 M' A) e K 1 (j - f6 f) f:=by
  rw[zy];refine ⟨zc.1,fun k i=>?_⟩
  have y:e.getD k (0,0) ∈ e:=by
   rw[cw,cx i];exact cc i
  have yc:=v _ y;have hlb:=z0 _ y;rw[zc.2 k i,xh.2 k i,(zq.2 k i).1];have hsl:=(zq.2 k i).2;refine ⟨by omega,0,0,m2 (e.getD k (0,0)).1 A,by omega,de _,?_,by omega⟩;intro w hw;obtain ⟨u,z1,zf⟩:=az.mp (z2 w hw)
  have xu:w.tt&&&(e.getD k (0,0)).1=u&&&(e.getD k (0,0)).1:=by
   rw[<- zf,bn,bo M _,yc.1]
  rw[xu]
  by_cases h0:u&&&(e.getD k (0,0)).1=0
  . exact inl h0
  . by_cases h1:u&&&(e.getD k (0,0)).1=(e.getD k (0,0)).1
    . exact inr (inl h1)
    . exact inr (inr (bi.mpr ⟨aF.mpr (az.mpr ⟨u,z1,rfl⟩),h0,h1⟩))
 have xg:(j - f6 f)&&&o=o:=by
  rw[zj];exact I6 (avM_fn:=fun M'=>m2 M' A) v g m zi htr' z
 have yb:f.isEmpty=false:=by
  cases hl:f
  . exfalso;have h1:=I4 r m htr';rw[hl,D5] at h1
    have zw:0 < s.length:=by
     have xp:∃ b < i9,M.testBit b=true/\d.testBit b=true:=by
      by_contra zd;push Not at zd;apply xm;apply aw;intro b;rw[cp]
      by_cases hb':b < i9
      . by_cases za:M.testBit b=true
        . exact df.mpr (zd b hb' za)
        . have xd:M.testBit b=false:=df.mpr za;rw[t,ar,xd,br]
      . have za:M.testBit b=false:=by
         have:=congrArg (fun n=>n.testBit b) zk;rw[ar,D2] at this;simp[hb'] at this;exact this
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
         have:=congrArg (fun n=>n.testBit b) zk;rw[ar,D2] at this;simp[hb'] at this;exact this
        rw[t,ar,za,br]
     obtain ⟨p,xc,y2,y1⟩:=xp;obtain ⟨q,xz,xy,xx⟩:=xq
     have y:(p,q) ∈ s:=by
      simp only[s,Da,O8,qaz,az,ca,List.mem_range,
       ah,cj]
      exact ⟨p,⟨xc,y2,y1⟩,q,⟨xz,xy,xx⟩,rfl⟩
     exact List.length_pos_of_mem y
    have hpow:1 < 2^s.length:=Nat.one_lt_pow (Nat.ne_of_gt zw) (by decide);omega
  . rfl
 have ya:z8 zn o j K f=true:=by
  unfold z8;simp only[yb,aj,ak,ah,ble_eq,beq_eq,i0];refine ⟨⟨⟨zu,xg⟩,?_⟩,?_⟩
  . rw[zr]
    cases xr:beq f.length (K+1)
    . simp only[aj];exact I4 r m htr'
    . simp only[ai];exact G4 r g m htr' z (beq_eq.mp xr)
  . split_ifs with h
    . rw[zr];exact Cs r g m htr' z h
    . rfl
 have h1:=Iv (avM_fn:=fun M'=>m2 M' A) xm xl r v K true 0
  (j - f6 f) zs f g m zi hpor' z
 rw[<- zx,<- zr,<- zj] at h1;have h2:=zv ya;change !l7 M d ze zn o K true 0 (j - f6 f) f=true at h2;rw[h1] at h2;exact Bool.noConfusion h2
lemma w5 {M d f j g h K:ℕ} {e:W (ℕ×ℕ)} {A:W ℕ}
  (k:c6 M d f j g h K e=true)
  (hL:∀ p ∈ e,V p.1 A (p.2 - 1))
  (i:([⟨0,sub h (f6 (k9 M d e A)),k9 M d e A⟩]:W g7).all
   (fun s=>!l7 M d f j g K true s.ls s.pz s.ws)=true) :
  U M A K A :=
 cJ (Dh k) hL (fun _=>by simpa using i)
lemma cL {K m:ℕ}
  (d:b9.all (fun x=>(land x c4==x)&&(x != 0)&&(x != c4))=true)
  (h:U c4 (B m) K (B m)) (zs:W ℕ) (hk:zs.length<=K) :
  ¬ n9 (e8 c4) (g5 c4) g8 1 0 zs (B m).toFinset:=by
 have valid {x:ℕ} (hx:x ∈ B m):x&&&c4=x/\x≠0/\x≠c4:=by
  have hp:=bt.mp d x (W8 b9 m x hx);simpa[ah,i0,and_assoc] using hp
 have ht:g8&&&c4=g8:=N7.2.2;rw[<- ht];apply h zs (B m).toFinset hk
 . intro x hx;have hm:=aF.mp hx;have hp:=valid hm;exact bi.mpr ⟨aF.mpr (az.mpr ⟨x,hm,hp.1⟩),hp.2⟩
 . intro x hx;rw[(valid hx).1];exact aF.mpr hx
lemma a8 {M k:ℕ} {A A':W ℕ} (h:A.all (fun a=>A'.contains a)=true) (h':V M A' k):V M A k:=cP h h'
lemma X (am:ℕ) {M k:ℕ} (h:c9 M k):V M (B am) k:=bY am h
lemma b7 {M k:ℕ} (h:c9 M k):V M b9 k:=h
lemma d4 {M k:ℕ} (h:V M b9 k):c9 M k:=h
lemma b5 (w:ℕ) {M K:ℕ} {A A' d:W ℕ}
 (hA:A.all (fun a=>a==w||A'.contains a)=true) (h1:U M A' K d) (h2:U M A K (w::d)):U M A K d:=dY w hA h1 h2
lemma b4 {M K:ℕ} {A d req':W ℕ} (e:req'.all (fun r=>d.contains r)=true) (h:U M A K req'):U M A K d:=cX e h
lemma l8 {M K:ℕ} {A:W ℕ} (d:W ℕ) (h:V M A K):U M A K d:=bS d h
lemma g1 {M K:ℕ} {A:W ℕ} (h:U M A K []):V M A K:=Cl h
lemma O {a b:ac} (h:(a&&b)=true):a=true:=(ah a b ▸ h).1
lemma N {a b:ac} (h:(a&&b)=true):b=true:=(ah a b ▸ h).2
lemma G {a b c d:ac} (h:(((a&&b)&&c)&&d)=true):a=true:=O (O (O h))
lemma F {a b c d:ac} (h:(((a&&b)&&c)&&d)=true):b=true:=N (O (O h))
lemma H {a b c d:ac} (h:(((a&&b)&&c)&&d)=true):c=true:=N (O h)
lemma I {a b c d:ac} (h:(((a&&b)&&c)&&d)=true):d=true:=N h
def Y4 (M:ℕ) (A:W ℕ):W ℕ:=(A.map (fun a=>land a M)).filter (fun y=>!beq y 0&&!beq y M)
lemma Hz {M:ℕ} {A:W ℕ} {x:ℕ} :
  x ∈ Y4 M A<->x ∈ m2 M A:=by
 simp only[Y4,m2,ca,az,bi,aF,
  ah,cj,i0]
 constructor
 . rintro ⟨⟨a,ha,rfl⟩,h0,h1⟩;exact ⟨⟨a,ha,rfl⟩,fun h=>by simp[h] at h0,fun h=>by simp[h] at h1⟩
 . rintro ⟨⟨a,ha,rfl⟩,h0,h1⟩;exact ⟨⟨a,ha,rfl⟩,df.mpr (fun h=>h0 (beq_eq.mp h)),df.mpr (fun h=>h1 (beq_eq.mp h))⟩
def a4 (n:ℕ):W (ℕ×ℕ):=if h:n=0 then [] else (n % 64,(n/64) % 64)::a4 (n/4096)
def Cx (xs:W (ℕ×ℕ)) (M M':ℕ) (A A':W ℕ):ac:=beq (n3 xs M) M'&&beq (n3 xs (land g8 M)) (land g8 M')&&(Y4 M A).all (fun x=>(Y4 M' A').contains (n3 xs x))
lemma q7E {xs:W (ℕ×ℕ)} {M M' k:ℕ} {A A':W ℕ}
  (d:Cx xs M M' A A'=true)
  (h:V M' A' k):V M A k:=by
 unfold Cx at d;simp only[ah,beq_eq,i0,bt,bu] at d;obtain ⟨⟨hM,hT⟩,e⟩:=d;intro hb;have hb':=cI xs M (g8&&&M) k 1 (m2 M A) hb;rw[hM,hT] at hb';apply h;apply I9 hb';intro y hy;obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hy;exact Hz.mp (e x (Hz.mpr hx))
lemma De:∀ (xs:W ℕ) (m:ℕ),xs.Nodup->(D7 xs m).Nodup
 | [],_,_=>List.nodup_nil
 | x::xs,m,d=>by
  rw[bf] at d
  unfold D7
  split_ifs
  . rw[bf]
    exact ⟨fun e=>d.1 (W8 xs (m/2) x e),De xs (m/2) d.2⟩
  . exact De xs (m/2) d.2
def i3 (M_sub K_sub K:ℕ) (A:W ℕ):ac:=beq (land M_sub c4) M_sub&&!beq (land g8 M_sub) 0&&!beq (land g8 M_sub) M_sub&&ble K ((A.filter (fun u=>g4 M_sub u)).length+K_sub)
lemma j0 {M_sub K_sub K m:ℕ}
  (p:b9.all (fun x=>(land x c4==x)&&(x != 0)&&(x != c4))=true)
  (z1:b9.Nodup)
  (d:i3 M_sub K_sub K (B m)=true)
  (hL:V M_sub (B m) K_sub) :
  U c4 (B m) K (B m):=by
 unfold i3 at d;simp only[ah,cj,beq_eq,ble_eq,i0] at d;obtain ⟨⟨⟨j,o⟩,n⟩,hlen_ge⟩:=d;have z0:g8&&&M_sub≠0:=fun h=>by simp[h] at o
 have z:g8&&&M_sub≠M_sub:=fun h=>by simp[h] at n
 have ht:g8&&&c4=g8:=N7.2.2
 have valid {x:ℕ} (hx:x ∈ B m):x&&&c4=x/\x≠0/\x≠c4:=by
  have hp:=bt.mp p x (W8 b9 m x hx);simpa[ah,i0,and_assoc] using hp
 intro zs S hzs_le i s k;rw[ht] at k
 have r:S=(B m).toFinset:=by
  ext x;constructor
  . intro hx;have v:=i hx;simp only[m2,bi,aF,az] at v;rcases v with ⟨⟨u,hu,rfl⟩,_,_⟩;rw[(valid hu).1];exact aF.mpr hu
  . intro hx;have hu:=aF.mp hx;have hr:=s x hu
    rwa [(valid hu).1] at hr
 subst r;have y:=o6 k
 have g:∀ t ∈ (B m).toFinset,k7 M_sub (m2 M_sub (B m)) (t&&&M_sub):=by
  intro t l;have hu:=aF.mp l
  by_cases h0:t&&&M_sub=0
  . exact inl h0
  . by_cases h1:t&&&M_sub=M_sub
    . exact inr (inl h1)
    . exact inr (inr (bi.mpr ⟨aF.mpr (az.mpr ⟨t,hu,rfl⟩),h0,h1⟩))
 obtain ⟨mc,hmc_le,z2⟩:=Ia j z0 z zs 1 (B m).toFinset (m2 M_sub (B m)) y g;have q:(B m).Nodup:=De b9 m z1
 have f:((B m).toFinset.filter (fun w=>g4 M_sub w=true)) =
   ((B m).filter (fun w=>g4 M_sub w)).toFinset:=by
  ext x;simp
 have hflt_card:((B m).toFinset.filter (fun w=>g4 M_sub w=true)).card =
   ((B m).filter (fun w=>g4 M_sub w)).length:=by
  rw[f,bR (q.filter _)]
 have e:mc<=K_sub:=by omega
 exact hL (X0 z2 e (le_refl 1))
def J1 (e d K:ℕ) (g:W ℕ) (M:ℕ) :
  W J->W ℕ->ℕ->ℕ->ℕ->W J->W g7
 | [],_,len,pz,cut1,f =>
   qaa (motive:=fun _=>W g7) []
    (let l:=f.reverse
     qaa (motive:=fun _=>W g7) [] [⟨0,pz,l⟩]
      (qaa
       (qaa true (m1 e l) (beq len K))
       (beq (d0 false l) e)
       (beq len (K+1))))
    (!f.isEmpty&&beq cut1 e)
 | w::ws,sufs,len,pz,cut1,f =>
   qad (motive:=fun _=>W g7) []
    (fun h sufsTl _ =>
     let om :=
      qaa (motive:=fun _=>W g7)
       (qaa (motive:=fun _=>W g7) []
        (J1 e d K g M ws sufsTl len pz cut1 f)
        (beq (lor cut1 h) e))
       []
       (g.any (fun r=>beq (land r M) w.tt))
     let incl :=
      qaa (motive:=fun _=>W g7) []
       (U6 (sub pz w.c) fun pz' =>
        qaa (motive:=fun _=>W g7) []
         (U6 (lor cut1 w.s1) fun cut1' =>
          qaa (motive:=fun _=>W g7) []
           (J1 e d K g M ws sufsTl (succ len) pz' cut1' (w::f))
           (beq (lor cut1' h) e))
         (beq (land pz' d) d))
       (ble (succ len) (K+1))
     om++incl)
    sufs
def x4 (h e f K:ℕ) (g:W ℕ) (M:ℕ) (d:W J):W g7:=J1 h e K g M d (J9 true d) 0 f 0 []
lemma eW (l1 l2:W J):f6 (l1++l2)=f6 l1+f6 l2:=by
 induction l1 with
 | nil=>simp[f6]
 | cons w ws ih=>change w.c+f6 (ws++l2)=(w.c+f6 ws)+f6 l2;omega
lemma fF {M:ℕ} {d:W (ℕ×ℕ)} {e:W (ℕ×ℕ)} {w:J}
  (hw:d6 M d e w) (r:ℕ) (hr:d.length<=r):w.s1.testBit r=false:=by
 rw[hw.hs1,hw.hlo,hw.hhi,ay,v6,v5];have hn:¬ r < d.length:=by omega
 simp[hn]
lemma Cn {M:ℕ} {e:W (ℕ×ℕ)} {f:W (ℕ×ℕ)} {d:ac}
  {ws:W J} (g:∀ w ∈ ws,d6 M e f w) (r:ℕ) (hr:e.length<=r) :
  (d0 d ws).testBit r=false:=by
 rw[m5];simp only[qao];intro w hw;have h1:=fF (g w hw) r hr
 cases d
 . change ¬ (w.s0.testBit r=true);rw[(g w hw).hs0,ar,h1,br];decide
 . change ¬ (w.s1.testBit r=true);rw[h1];decide
lemma Id {M:ℕ} {d:W (ℕ×ℕ)} {f:W (ℕ×ℕ)}
  {ws:W J} (g:∀ w ∈ ws,d6 M d f w) (h:d0 false ws=2^d.length - 1) :
  d0 true ws=2^d.length - 1:=by
 apply aw;intro r
 by_cases hr:r < d.length
 . have hm:(2^d.length - 1).testBit r=true:=by rw[ax];simpa using hr
   rw[hm];have hf:=congrArg (fun x=>x.testBit r) h;rw[hm,m5,bz] at hf;obtain ⟨w,hw,e⟩:=hf;rw[m5,bz];refine ⟨w,hw,?_⟩;change w.s0.testBit r=true at e;rw[(g w hw).hs0,ar,ah] at e;exact e.2
 . have i:d.length<=r:=by omega
   rw[Cn g r i,ax];simp[hr]
lemma Hx {M:ℕ} {d:W (ℕ×ℕ)} {e:W (ℕ×ℕ)}
  {l1 l2 ws:W J} (i:l2.Sublist ws)
  (h:∀ w ∈ l1,d6 M d e w) (g:∀ w ∈ ws,d6 M d e w)
  (f:d0 true (l1++l2)=2^d.length - 1) :
  lor (d0 true l1) (d0 true ws)=2^d.length - 1:=by
 apply aw;intro r;change ((d0 true l1)|||(d0 true ws)).testBit r=_;rw[au]
 by_cases hr:r < d.length
 . have hm:(2^d.length - 1).testBit r=true:=by rw[ax];simpa using hr
   rw[hm];have hf:=congrArg (fun x=>x.testBit r) f;rw[hm,D1,au,af] at hf;rcases hf with h1 | h2
   . rw[h1,an]
   . rw[m5,bz] at h2;obtain ⟨w,hw,l⟩:=h2
     have k:(d0 true ws).testBit r=true:=by
      rw[m5,bz];exact ⟨w,i.subset hw,l⟩
     rw[k,qaI]
 . have j:d.length<=r:=by omega
   rw[Cn h r j,Cn g r j,ax];simp[hr]
lemma cT {M K:ℕ} {l:W (ℕ×ℕ)} {d:W (ℕ×ℕ)}
  (hK15:K<=15) (h:∀ p ∈ d,1<=p.2/\p.2<=16+K)
  {p q:W J} (m:∀ w ∈ p,d6 M l d w) (o:∀ w ∈ q,d6 M l d w)
  (t:(p++q).length<=K+1)
  (hg:(m0 K d - f6 (p++q))&&&g0 d.length=g0 d.length) :
  (m0 K d - f6 p)&&&g0 d.length=g0 d.length:=by
 have u:=V7 K d (by omega)
  (fun r hr=>⟨(h r hr).1,by have:=(h r hr).2;omega⟩)
 have n:∀ w ∈ p++q,d6 M l d w:=fun w hw=>by
  rcases bp.mp hw with hp | hq
  . exact m w hp
  . exact o w hq
 have g:=O9 n (by omega);have j:=O9 m (by simp at t;omega)
 have i:=m4 d.length (m0 K d) (f6 (p++q)) u.1 g.1 (fun f e=>by
  have s:d.getD f (0,0) ∈ d:=by
   rw[cw,cx e];exact cc e
  have:=h _ s;rw[u.2 f e,(g.2 f e).1];have:=(g.2 f e).2;omega)
 have k:=m4 d.length (m0 K d) (f6 p) u.1 j.1 (fun f e=>by
  have s:d.getD f (0,0) ∈ d:=by
   rw[cw,cx e];exact cc e
  have:=h _ s;rw[u.2 f e,(j.2 f e).1];have:=(j.2 f e).2;simp at t;omega)
 rw[w7 d.length _ i.1] at hg;rw[w7 d.length _ k.1];intro f e;have h1:=hg f e;rw[i.2 f e,(g.2 f e).1] at h1;rw[k.2 f e,(j.2 f e).1]
 have hle_sl:h8 p f<=h8 (p++q) f:=by
  clear h1 i k g j u hg n m o t
  induction p with
  | nil=>simp[h8]
  | cons w ws ih=>simp only[ci,h8];exact Nat.add_le_add_left ih _
 omega
lemma Hy {M K:ℕ} {e:W (ℕ×ℕ)} {lanes:W (ℕ×ℕ)} {zb:W ℕ}
  (zu:K<=15) (zj:∀ p ∈ lanes,1<=p.2/\p.2<=16+K) :
  ∀ (ws d l2:W J),
   l2.Sublist ws ->
   ((d.reverse++ws).map J.tt).Nodup ->
   (∀ w ∈ d.reverse++ws,d6 M e lanes w) ->
   P4 M zb (d.reverse++l2)=true ->
   z8 (2^e.length - 1) (g0 lanes.length) (m0 K lanes) K (d.reverse++l2)=true ->
   (⟨0,m0 K lanes - f6 (d.reverse++l2),d.reverse++l2⟩:g7) ∈
    J1 (2^e.length - 1) (g0 lanes.length) K zb M ws (J9 true ws)
     d.length (m0 K lanes - f6 d.reverse) (d0 true d.reverse) d:=by
 intro ws;induction ws with
 | nil =>
  intro d l2 t _ o _ q
  cases t
  simp only[List.append_nil] at o q ⊢;unfold z8 at q;simp only[ah,cj,ble_eq,beq_eq,i0] at q;obtain ⟨⟨⟨⟨zw,hlen⟩,hgd⟩,hnc⟩,zs⟩:=q
  have z2:(!d.isEmpty)=true:=by
   cases d with
   | nil=>simp at zw
   | cons _ _=>rfl
  have zq:d0 true d.reverse=2^e.length - 1:=by
   cases f:d.length.beq (K+1)
   . simp[f] at hnc;exact hnc
   . simp[f] at hnc;exact Id o hnc
  unfold J1
  have zi:(!d.isEmpty&&beq (d0 true d.reverse) (2^e.length - 1))=true:=by
   simp[z2,zq]
  have zh:qaa
    (qaa true (m1 (2^e.length - 1) d.reverse) (beq d.length K))
    (beq (d0 false d.reverse) (2^e.length - 1))
    (beq d.length (K+1))=true:=by
   cases h1:d.length.beq (K+1)
   . simp only[g6]
     cases h2:d.length.beq K
     . rfl
     . simp only[↓reduceIte];have zt:d.length=K:=beq_eq.mp h2;simp[zt] at zs;exact zs
   . simp[h1] at hnc;exact beq_eq.mpr hnc
  rw[zi]
  change (⟨0,m0 K lanes - f6 d.reverse,d.reverse⟩:g7) ∈
   qaa (motive:=fun _=>W g7) [] [⟨0,m0 K lanes - f6 d.reverse,d.reverse⟩]
    (qaa
     (qaa true (m1 (2^e.length - 1) d.reverse) (beq d.length K))
     (beq (d0 false d.reverse) (2^e.length - 1))
     (beq d.length (K+1)))
  rw[zh];exact List.mem_singleton_self _
 | cons w ws ih =>
  intro d l2 t zg o z1 q;have h:∀ x ∈ d.reverse,d6 M e lanes x:=fun x hx=>o x (List.mem_append_left _ hx);have zl:d6 M e lanes w:=o w (List.mem_append_right _ (List.mem_cons_self));have j:∀ x ∈ ws,d6 M e lanes x:=fun x hx=>o x (List.mem_append_right _ (ch _ hx))
  have zm:∀ x ∈ d.reverse++l2,d6 M e lanes x:=fun x hx=>by
   rcases bp.mp hx with ha | hl
   . exact h x ha
   . exact o x (List.mem_append_right _ (t.subset hl))
  have i:=q;unfold z8 at i;simp only[ah,cj,ble_eq,beq_eq,i0] at i
  have l:d0 true (d.reverse++l2)=2^e.length - 1:=by
   have hnc:=i.1.2
   cases f:(d.length+l2.length).beq (K+1)
   . simp[f] at hnc;exact hnc
   . simp[f] at hnc;exact Id zm hnc
  rw[eU true (w::ws)];unfold J1;simp only[bp]
  cases t with
  | cons _ hsub' =>
   left
   have v:zb.any (fun r=>beq (land r M) w.tt)=false:=by
    cases ze:zb.any (fun r=>beq (land r M) w.tt)
    . rfl
    . exfalso;obtain ⟨r,zn,zo⟩:=bz.mp ze;have g:=bt.mp z1 r zn;rw[bu] at g;have zc:land r M=w.tt:=beq_eq.mp zo;rw[zc] at g;rw[qax,List.nodup_append] at zg;obtain ⟨hnd1,zk,zp⟩:=zg;rw[bL,bf] at zk;rw[qax,bp] at g;rcases g with z0 | za
      . exact zp w.tt z0 w.tt (List.mem_cons_self) rfl
      . exact zk.1 ((List.Sublist.map J.tt hsub').subset za)
   have k:lor (d0 true d.reverse) (d0 true ws)=2^e.length - 1 :=
    Hx hsub' h j l
   simp only[v,k,Nat.beq_refl]
   have hnd':((d.reverse++ws).map J.tt).Nodup:=by
    have u:(d.reverse++ws).Sublist (d.reverse++(w::ws)) :=
     List.Sublist.append (List.Sublist.refl _) (List.sublist_cons_self w ws)
    exact zg.sublist (u.map J.tt)
   have hwf':∀ x ∈ d.reverse++ws,d6 M e lanes x:=fun x hx=>by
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
   have zd:f6 (w::d).reverse=f6 d.reverse+w.c:=by
    rw[be,eW];change f6 d.reverse+(w.c+0)=_;omega
   have zf:sub (m0 K lanes - f6 d.reverse) w.c =
     m0 K lanes - f6 (w::d).reverse:=by
    rw[zd];exact Nat.sub_sub _ _ _
   have m:∀ x ∈ (w::d).reverse,d6 M e lanes x:=fun x hx=>by
    rw[be,bp,List.mem_singleton] at hx;rcases hx with ha | rfl
    . exact h x ha
    . exact zl
   have hwf_l2':∀ x ∈ l2',d6 M e lanes x:=fun x hx=>j x (hsub'.subset hx)
   have y:(m0 K lanes - f6 (w::d).reverse)&&&g0 lanes.length =
     g0 lanes.length:=by
    apply cT zu zj m hwf_l2'
    . rw[n];exact i.1.1.1.2
    . rw[n];exact i.1.1.2
   have z:lor (d0 true d.reverse) w.s1=d0 true (w::d).reverse:=by
    rw[be,D1];change (d0 true d.reverse)|||w.s1=(d0 true d.reverse)|||(w.s1|||0);simp
   have k:lor (d0 true (w::d).reverse) (d0 true ws)=2^e.length - 1:=by
    apply Hx hsub' m j;rw[n];exact l
   simp only[s,g6,↓reduceIte,Ej,zf,i0,y,Nat.beq_refl,z,k]
   have hnd':(((w::d).reverse++ws).map J.tt).Nodup:=by
    simpa[be,bd] using zg
   have hwf':∀ x ∈ (w::d).reverse++ws,d6 M e lanes x:=by
    simpa[be,bd] using o
   have zr:=ih (w::d) l2' hsub' hnd' hwf' (by rw[n];exact z1) (by rw[n];exact q);simpa[n] using zr
lemma dQ {M e z1 zf k g K:ℕ} {d:W (ℕ×ℕ)} {m:W J}
  {A zr:W ℕ}
  (zc:B1 M e z1 zf k g K d m A=true)
  (hL:∀ p ∈ d,V p.1 A (p.2 - 1))
  (zq:(x4 zf k g K zr M m).all
   (fun s=>!l7 M e z1 zf k K true s.ls s.pz s.ws)=true) :
  U M A K zr:=by
 have zz:=zc;unfold B1 at zc
 simp only[ah,cj,beq_eq,ble_eq,i0,u8,
  decide_eq_true_eq,bt,af,bu] at zc
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub,zv⟩,zx⟩,zw⟩,zo⟩,zi⟩,r⟩,t⟩,xb⟩,v⟩,
  n⟩,zd⟩,hcov_inpw⟩,z2⟩:=zc
 have xe:e≠0:=fun he=>by simp[he] at zx
 have xd:e≠M:=fun he=>by simp[he] at zw
 let z0:=w3 M e (qai i9)
 have zn:∀ pq ∈ z0,M.testBit pq.1=true/\e.testBit pq.1=true /\
   M.testBit pq.2=true/\e.testBit pq.2=false:=Dl M e (qai i9)
 have o:∀ p ∈ d,p.1&&&M=p.1/\e&&&p.1≠0/\e&&&p.1≠p.1 /\
   1<=p.2/\¬ l6 (e8 p.1) (g5 p.1) (e&&&p.1) (p.2 - 1) 1 (m2 p.1 A):=by
  intro p hp;obtain ⟨⟨⟨⟨za,xa⟩,x2⟩,xf⟩,_⟩:=v p hp
  have q:e&&&p.1=g8&&&p.1:=by
   rw[zv,bn,bo M p.1,za]
  refine ⟨za,?_,?_,xf,?_⟩
  . rw[q];intro he;simp[he] at xa
  . rw[q];intro he;simp[he] at x2
  . rw[q];exact hL p hp
 have i:∀ p ∈ d,1<=p.2/\p.2<=16+K:=fun p hp=>⟨(v p hp).1.2,(v p hp).2⟩;have x:∀ w ∈ m,d6 M z0 d w:=fun w hw=>X4 (zd w hw);apply Jh zz hL;intro l hl zs zl hpor';obtain ⟨z,zk⟩:=ca.mp hl;have j:l.Sublist m:=List.mem_sublists.mp z;obtain ⟨zm,zy⟩:=ah _ _ ▸ zk
 have ze:(⟨0,g - f6 l,l⟩:g7) ∈ x4 zf k g K zr M m:=by
  unfold x4;rw[zi,r,t]
  have h1:=Hy xb i m [] l j
   (by simpa using n) (by simpa using x)
   (by simpa using zm) (by simpa[zi,r,t] using zy)
  simpa[f6,d0] using h1
 have zg:∀ w ∈ l,d6 M z0 d w:=fun w hw=>x w (j.subset hw);have zj:(l.map J.tt).Nodup:=n.sublist (j.map J.tt);have htr':=o6 hpor'
 have hcard_l:l.length<=K+1:=by
  have:=p3 htr';rw[bR zj,cb] at this;omega
 have x1:=V7 K d (by omega)
  (fun p hp=>⟨(i p hp).1,by have:=(i p hp).2;omega⟩)
 have zh:=O9 zg (by omega)
 have y:=m4 d.length (m0 K d) (f6 l) x1.1 zh.1 (fun h f=>by
  have zb:d.getD h (0,0) ∈ d:=by
   rw[cw,cx f];exact cc f
  have:=i _ zb;rw[x1.2 h f,(zh.2 h f).1];have:=(zh.2 h f).2;omega)
 have zp:t4 (fun M'=>m2 M' A) d K 1 (g - f6 l) l:=by
  rw[t];refine ⟨y.1,fun h f=>?_⟩
  have zb:d.getD h (0,0) ∈ d:=by
   rw[cw,cx f];exact cc f
  have xg:=o _ zb;have hlb:=i _ zb;rw[y.2 h f,x1.2 h f,(zh.2 h f).1];have hsl:=(zh.2 h f).2;refine ⟨by omega,0,0,m2 (d.getD h (0,0)).1 A,by omega,de _,?_,by omega⟩;intro w hw;obtain ⟨u,zt,zu⟩:=az.mp (z2 w (j.subset hw))
  have xc:w.tt&&&(d.getD h (0,0)).1=u&&&(d.getD h (0,0)).1:=by
   rw[<- zu,bn,bo M _,xg.1]
  rw[xc]
  by_cases h0:u&&&(d.getD h (0,0)).1=0
  . exact inl h0
  . by_cases h1:u&&&(d.getD h (0,0)).1=(d.getD h (0,0)).1
    . exact inr (inl h1)
    . exact inr (inr (bi.mpr ⟨aF.mpr (az.mpr ⟨u,zt,rfl⟩),h0,h1⟩))
 have h1:=Iv (avM_fn:=fun M'=>m2 M' A) xe xd zn o K true 0
  (g - f6 l) zs l zj zg zp hpor' zl
 rw[<- zo,<- zi,<- r] at h1;have h2:=bt.mp zq ⟨0,g - f6 l,l⟩ ze;change !l7 M e z1 zf k K true 0 (g - f6 l) l=true at h2;rw[h1] at h2;exact Bool.noConfusion h2
lemma b3 {M d g j f h K:ℕ} {e:W (ℕ×ℕ)} {A k:W ℕ}
  (l:c6 M d g j f h K e=true)
  (hL:∀ p ∈ e,V p.1 A (p.2 - 1))
  (i:(x4 j f h K k M (k9 M d e A)).all
   (fun s=>!l7 M d g j f K true s.ls s.pz s.ws)=true) :
  U M A K k :=
 dQ (Dh l) hL i
lemma c8 {M d g j f h K:ℕ} {e:W (ℕ×ℕ)} {A:W ℕ}
  (k:c6 M d g j f h K e=true)
  (hL:∀ p ∈ e,V p.1 A (p.2 - 1))
  (i:(x4 j f h K [] M (k9 M d e A)).all
   (fun s=>!l7 M d g j f K true s.ls s.pz s.ws)=true) :
  V M A K :=
 Cl (b3 k hL i)
lemma n2 {M d g j f h K:ℕ} {e:W (ℕ×ℕ)}
  (k:c6 M d g j f h K e=true)
  (hL:∀ p ∈ e,c9 p.1 (p.2 - 1))
  (i:(x4 j f h K [] M (k9 M d e b9)).all
   (fun s=>!l7 M d g j f K true s.ls s.pz s.ws)=true) :
  c9 M K :=
 It (c8 k (fun p hp=>cY (hL p hp)) i)
abbrev u7 (cell target ngoal m60 guard k:ℕ) (s:g7):ac :=
 !l7 cell target ngoal m60 guard k true s.ls s.pz s.ws
abbrev Y3 (cell target ngoal m60 guard k:ℕ) (q:ac×g7):ac :=
 !l7 cell target ngoal m60 guard k q.1 q.2.ls q.2.pz q.2.ws
abbrev a5 (M T NG M60 GD BI K:ℕ) (req:W ℕ) (L:W (ℕ×ℕ)) (A:W ℕ):ac :=
 (x4 M60 GD BI K req M (k9 M T L A)).all (u7 M T NG M60 GD K)
lemma eR {K u t:ℕ} {masks:W ℕ}
  (z1:c6 c4 g8 t u 0 0 K []=true)
  (v:b9.all (fun x=>(land x c4==x)&&(x != 0)&&(x != c4))=true)
  (z0:(x4 u 0 0 K [] c4 (k9 c4 g8 [] b9)).all
   (fun s=>masks.any (fun m=>s.ws.map J.tt==B m))=true)
  (every:∀ m ∈ masks,U c4 (B m) K (B m)) :
  c9 c4 K:=by
 have d:=Dh (A:=b9) z1;have z:=d;unfold B1 at d
 simp only[ah,cj,beq_eq,ble_eq,i0,u8,
  decide_eq_true_eq,bt,af,bu] at d
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_,_⟩,_⟩,_⟩,_⟩,q⟩,hguard⟩,hbinit⟩,z2⟩,_⟩,
  i⟩,g⟩,_⟩,_⟩:=d
 let r:=w3 c4 g8 (qai i9)
 have k:∀ w ∈ k9 c4 g8 [] b9,d6 c4 r [] w :=
  fun w hw=>X4 (g w hw)
 apply It;apply Cl;apply Jh z Z;intro l hl zs hz hp;obtain ⟨f,n⟩:=ca.mp hl;have p:l.Sublist (k9 c4 g8 [] b9):=List.mem_sublists.mp f;obtain ⟨o,y⟩:=ah _ _ ▸ n
 have j:(⟨0,0 - f6 l,l⟩:g7) ∈
   x4 u 0 0 K [] c4 (k9 c4 g8 [] b9):=by
  unfold x4
  have h1:=Hy (lanes:=[]) z2 (fun _ h=>by cases h)
   (k9 c4 g8 [] b9) [] l p
   (by simpa using i) (by simpa using k)
   (by simpa using o) (by simpa[q,g0,m0] using y)
  rw[q];simpa[f6,d0,g0,m0] using h1
 have h:=bt.mp z0 ⟨0,0 - f6 l,l⟩ j;obtain ⟨m,hm,he⟩:=bz.mp h;have e:=beq_iff_eq.mp he;rw[e] at hp;exact cL v (every m hm) zs hz hp
abbrev f4 (xs ys:W ℕ):ac:=xs.all (fun a=>ys.contains a)
abbrev e0 (xs:W ℕ) (w:ℕ) (ys:W ℕ):ac:=xs.all (fun a=>a==w||ys.contains a)
abbrev c7 (xs:W ℕ) (w:ℕ) (ys:W ℕ):ac:=xs.all (fun r=>(w::ys).contains r)
lemma a3 (xs:W (ℕ×ℕ)) {M M' k:ℕ} {A A':W ℕ}
 (h:V M' A' k) (hc:Cx xs M M' A A'=true:=by decide +kernel):V M A k:=q7E hc h
abbrev dg:=B 4093
abbrev dh:=B 4091
abbrev di:=B 4087
abbrev dj:=B 4094
abbrev dk:=B 2047
abbrev dl:=B 3071
abbrev dm:=B 3839
abbrev dn:=B 4031
abbrev dp:=B 3967
abbrev dq:=B 3583
abbrev dr:=B 4063
abbrev ds:=B 3063
abbrev dt:=B 3067
abbrev du:=B 4023
abbrev dv:=B 3575
abbrev dw:=B 4079
abbrev dx:=B 2043
abbrev dy:=B 3835
abbrev dz:=B 3831
abbrev ea:=B 4030
abbrev eb:=B 3579
abbrev ec:=B 4027
abbrev ed:=B 3069
abbrev ee:=B 2039
abbrev ef:=B 3963
abbrev eg:=B 3966
abbrev eh:=B 2046
abbrev ei:=B 4029
abbrev ej:=B 3959
abbrev ek:=B 2045
abbrev el:=B 3070
abbrev em:=B 3055
abbrev en:=B 2015
abbrev eo:=B 3999
abbrev ep:=B 3838
abbrev er:=B 3582
abbrev es:=B 3837
abbrev et:=B 3951
abbrev eu:=B 3823
abbrev ev:=B 2031
abbrev ew:=B 3965
abbrev ex:=B 3581
abbrev ey:=B 3039
abbrev ez:=B 3567
abbrev fa:=B 3551
abbrev fb:=B 4015
abbrev fc:=B 3935
abbrev fd:=B 3807
abbrev fe:=34905131040
abbrev ff:=17452565520
abbrev fg:=2181570690
abbrev fh:=8726282760
abbrev fj:=1090785345
abbrev fk:=0x3fffffffffffffffffffffffffffffffffffff
abbrev fl:=0x7ffffffffffffffffffffffff
abbrev fm:=16515072
abbrev fo:=4363141380
abbrev fp:=0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
abbrev fq:=67645734912
abbrev fr:=1056964608
abbrev fs:=0x7fffffffffffffff
abbrev ft:=64356335296
abbrev fu:=0xffffffffffffffffffffffffffffffffffffffffffffffffffffffff
abbrev fv:=258048
abbrev fw:=1039654781
abbrev fx:=0xfffffffffffffffffffffffff
abbrev fy:=0xffffffffffffffff
abbrev fz:=57982283190
abbrev ga:=0xfffffffffffffffffffffffffffffffffffffff
abbrev gb:=0x20820820820820820820820820820820
abbrev gc:=0xffffffffffffffffffffffff
abbrev gf:=0x20820820820
abbrev gg:=12516335
abbrev gh:=57996435510
abbrev gi:=33294251999
abbrev gj:=0x820820820
abbrev gk:=1056698302
abbrev gl:=0x3ffffffffffffffffffffffffffffffffffffff
abbrev gm:=0xfffffffffffffff
abbrev gn:=0x820820820820
abbrev gp:=49392315310
abbrev gq:=0x20820820
abbrev gr:=0x820820
abbrev gu:=32715696030
abbrev gv:=0x7ffffffff
abbrev gw:=0x820820820820820
abbrev gx:=57996438966
abbrev gy:=971480697
abbrev gz:=14380470
abbrev ia:=67628687422
abbrev ib:=46182349504
abbrev ic:=67662512127
abbrev ie:=14646775
abbrev ig:=0x820820820820820820820820820820820820820820820820820820820820820
abbrev ii:=40802344998
abbrev ij:=2901559154
abbrev ik:=16244605
abbrev il:=0x20820820820820
abbrev im:=68719476672
abbrev io:=49404370990
abbrev ip:=66572251070
abbrev iq:=32715694110
abbrev ir:=12250030
abbrev it:=23622410262
abbrev iu:=0x7ffffffffffffffffffffff
abbrev iv:=67612434494
abbrev iw:=66588500030
abbrev ix:=0x20820
abbrev iy:=61522950272
abbrev iz:=0xfffffffff
abbrev ja:=1039654720
abbrev jb:=11451115
abbrev jc:=469878556
abbrev jd:=65817917581
abbrev je:=754075504
abbrev jf:=285579277
abbrev jg:=2833385024
abbrev jh:=0xfffff
abbrev ji:=45108338688
abbrev jj:=23628177430
abbrev jk:=11983725
abbrev jl:=6125015
abbrev jm:=0xffffffffffffff
abbrev jn:=49392315264
abbrev jo:=32212379550
abbrev jp:=939757112
abbrev jq:=528349151
abbrev jr:=469876764
abbrev js:=14114165
abbrev jt:=16510910
abbrev ju:=11682658
abbrev jv:=0xffffffff
abbrev jw:=55834650756
abbrev jx:=12782592
abbrev jy:=988524218
abbrev jz:=971247225
abbrev kc:=1006882620
abbrev kd:=63265549952
abbrev ke:=55834791220
abbrev kf:=49392312366
abbrev kg:=31139410061
abbrev kh:=23622411648
abbrev kk:=15032443776
abbrev kl:=2161262642
abbrev km:=2147632434
abbrev kn:=36507361314
abbrev ko:=15036112896
abbrev kp:=477216796
abbrev kq:=2154841938
abbrev kr:=15179385
abbrev ks:=12247086
abbrev kt:=0x1412c24445c50cd24e3d05512d321425621721f1e00e22e3
abbrev ku:=754075442
abbrev kv:=302622860
abbrev kx:=63265308730
abbrev ky:=6123543
abbrev kz:=54774414528
abbrev la:=47244683404
abbrev lc:=10918464
abbrev ld:=0x4468c75c974a78d48f6108536d6899
abbrev lf:=57982279734
abbrev lg:=55835172868
abbrev lh:=50164064302
abbrev li:=30366867596
abbrev lj:=23628177408
abbrev lk:=833677
abbrev ll:=3727374
abbrev lm:=2147631906
abbrev ln:=1006878780
abbrev lp:=13048896
abbrev lq:=973319808
abbrev lr:=903089525
abbrev lu:=234938382
abbrev lv:=249660
abbrev lw:=216372
abbrev lx:=9963942
abbrev ly:=5857302
abbrev lz:=65499150477
abbrev ma:=63250108090
abbrev mb:=59070443575
abbrev md:=55835175044
abbrev me:=45097331370
abbrev mf:=45097331328
abbrev mg:=28353496704
abbrev mh:=2348828434
abbrev mi:=2163361650
abbrev mj:=14377014
abbrev ml:=11983680
abbrev mm:=11814044352
abbrev mo:=10488360
abbrev mq:=973319866
abbrev mr:=954437120
abbrev ms:=685901424
abbrev mt:=511303710
abbrev mu:=285579273
abbrev mv:=0x7fffffffffffff
abbrev mw:=0x3fffffffffffff
abbrev mx:=191406
abbrev my:=11717420
abbrev mz:=5591061
abbrev nd:=5324820
abbrev nf:=220533
abbrev ng:=2161263922
abbrev nh:=1056694334
abbrev ni:=1023663997
abbrev nj:=971480640
abbrev nl:=64727130124
abbrev nm:=63250341946
abbrev nn:=54539062400
abbrev np:=53700406400
abbrev nq:=44034333248
abbrev nr:=40812150822
abbrev nt:=40802347430
abbrev nv:=33294250015
abbrev nx:=28360310784
abbrev ny:=23991420310
abbrev nz:=23622411670
abbrev oa:=0xfffffffffffffffffffff
abbrev ob:=0x9e49259649649e3968a28a66a68a228a28e38a38e38e59659249659a69a69a6
abbrev oc:=13780338
abbrev od:=12848192
abbrev oe:=11451072
abbrev og:=10652160
abbrev oh:=988286650
abbrev oi:=939757056
abbrev oj:=2901557298
abbrev ol:=268533772
abbrev oo:=257982
abbrev oq:=65817917568
abbrev os:=64424618124
abbrev ot:=63250345600
abbrev ou:=57982283136
abbrev ov:=47245205516
abbrev ow:=46892497600
abbrev ox:=45108341376
abbrev oy:=45108338730
abbrev oz:=44024248448
abbrev pa:=40802347392
abbrev pb:=28353495066
abbrev pc:=15978300
abbrev pd:=10226151
abbrev pe:=224694
abbrev pf:=6815770
abbrev pg:=1835463
abbrev ph:=956305017
abbrev pk:=755161965
abbrev pl:=754075456
abbrev pm:=688036416
abbrev pn:=528347167
abbrev po:=408944664
abbrev pp:=2901559104
abbrev pt:=2159165474
abbrev pu:=2158101056
abbrev pv:=2147632946
abbrev pw:=15878000
abbrev px:=0x7c14c23437c58075083894cb88d58e40f1118d35d41157d7
abbrev py:=7722845
abbrev ra:=7720989
abbrev rb:=64726605836
abbrev rc:=64425140236
abbrev rd:=64424755260
abbrev re:=64356093632
abbrev rf:=63250108032
abbrev rg:=62292467770
abbrev rh:=58902183990
abbrev ri:=53687299250
abbrev rj:=45801971712
abbrev rk:=45097159338
abbrev rl:=40812153254
abbrev rm:=40812153216
abbrev rn:=32723558430
abbrev ro:=30366867468
abbrev rp:=28360310810
abbrev rq:=19332145152
abbrev rr:=16110121920
abbrev rt:=0x8218659228a38e4
abbrev ru:=0x3ffff
abbrev rv:=903089472
abbrev rx:=201344784
abbrev ry:=13780274
abbrev rz:=11274987
abbrev sc:=10750569
abbrev sd:=0x6007036c474528940f595
abbrev se:=0x3004023c344528810e594
abbrev sf:=866437
abbrev sg:=7516221888
abbrev sh:=3994575
abbrev si:=2885828658
abbrev sj:=2348826642
abbrev sk:=2163359794
abbrev sl:=2147631138
abbrev sn:=2147500050
abbrev so:=203889
abbrev sp:=1006882560
abbrev sq:=0x10170240328540d6ce25171921d11f7204211e3
abbrev sr:=91542
abbrev ss:=63265546240
abbrev su:=59978550775
abbrev sv:=55629843648
abbrev sw:=54774411315
abbrev sx:=54761045235
abbrev sy:=50478382016
abbrev s2:=45108166698
abbrev s4:=41886154791
abbrev s5:=41439723558
abbrev s6:=40802191782
abbrev s7:=32723558400
abbrev s8:=32220241950
abbrev ta:=27917395610
abbrev tb:=24702186944
abbrev tc:=24702185495
abbrev td:=23997186070
abbrev te:=23628087318
abbrev tf:=15267323904
abbrev tg:=13372659
abbrev th:=11814089408
abbrev ti:=11682656
abbrev tj:=11682594
abbrev tk:=10750528
abbrev tm:=10617442
abbrev tn:=0x64d68e710751
abbrev tp:=0x6126946d5757
abbrev tq:=988524160
abbrev tr:=9701696
abbrev ts:=956538489
abbrev tu:=9439524
abbrev tv:=939527736
abbrev tw:=5059795
abbrev tx:=503441310
abbrev ty:=426086400
abbrev tz:=425984025
abbrev ua:=319664269
abbrev ub:=285579264
abbrev uc:=268535820
abbrev ud:=268535816
abbrev ue:=208684882
abbrev uf:=0x40010158438608750a40d4903d20d3556
abbrev ug:=6442475526
abbrev uh:=366605
abbrev ui:=183084
abbrev uj:=158118
abbrev uk:=1022607420
abbrev ul:=1005567680
abbrev um:=0x29968a29a278a38e48e28a28a39249a5
abbrev uo:=0x25969966a68a238a28a39649a5965965
abbrev uq:=0x24a279e69e78a29679269a68e38e28a5
abbrev ur:=0x249e59a68a3a289e7a239a48a58648a4
abbrev ut:=6030807
abbrev uu:=5767190
abbrev uv:=5260626
abbrev uw:=15877938
abbrev ux:=13897077
abbrev uy:=13847860
abbrev uz:=13581555
abbrev va:=11012778
abbrev vb:=0x5414c35844c754958a3cd6df661722
abbrev vc:=0x3004023c344528810e49859a55b5dd
abbrev vd:=0x29a28a289269249239659658a2966
abbrev ve:=0x20820820820820820820820820820
abbrev vf:=954437176
abbrev vg:=889195893
abbrev vh:=872418612
abbrev vi:=817892352
abbrev vj:=788724719
abbrev vk:=771940398
abbrev vl:=600196
abbrev vm:=443129882
abbrev vn:=183040
abbrev vo:=174762
abbrev vp:=162279
abbrev vq:=153957
abbrev vr:=148784
abbrev vs:=145635
abbrev vt:=100364
abbrev vu:=66537905984
abbrev vv:=64439435324
abbrev vw:=64424607756
abbrev vx:=63265546298
abbrev vy:=60432164992
abbrev vz:=60431638536
abbrev wc:=60431534216
abbrev wd:=56909180933
abbrev we:=55834648580
abbrev wf:=55834642436
abbrev wg:=54774414579
abbrev wh:=54774205632
abbrev wi:=53700403250
abbrev wj:=53687299200
abbrev wk:=51254590400
abbrev wl:=50478189551
abbrev wm:=49404373934
abbrev wn:=47244683392
abbrev wo:=46892321515
abbrev wp:=45801974400
abbrev wq:=45108341418
abbrev wr:=42949839360
abbrev wt:=41886157248
abbrev wu:=41876090919
abbrev wv:=38654713860
abbrev ww:=37592412160
abbrev wx:=37590141120
abbrev wy:=37581109440
abbrev wz:=31139409933
abbrev xd:=30064877708
abbrev xe:=29451202587
abbrev xf:=28998108891
abbrev xg:=28353603226
abbrev xh:=21474910212
abbrev xi:=20406076608
abbrev xj:=19327354002
abbrev xk:=16110120960
abbrev xl:=0x9278e29259a58a49258a59658a2
abbrev xm:=0x8e18a28a2
abbrev xn:=0x8218a28a2
abbrev xo:=0x820820820820820820820820820
abbrev xp:=0x50854958a
abbrev xq:=7454748
abbrev xr:=2884299
abbrev xt:=0x238a2
abbrev xu:=864389
abbrev xv:=833673
abbrev xw:=83220
abbrev xx:=7518027776
abbrev xy:=567436
abbrev xz:=2833384960
abbrev ya:=2818703410
abbrev yc:=2818573874
abbrev yd:=2154840082
abbrev ye:=2152742930
abbrev yf:=2147631872
abbrev yg:=2147631154
abbrev yh:=2147501842
abbrev yi:=1040445374
abbrev yj:=1022611260
abbrev yk:=0x6536946d5757
abbrev yl:=0x4c750854958a
abbrev ym:=0x4435065c
abbrev yn:=0x28624a7126536d675789e862
abbrev yo:=0x24a3d0556862
abbrev yp:=0x248238a2
abbrev yq:=0x218628a2
abbrev yr:=0x28a249249638e49a28a2965
abbrev yu:=0x20820820820820820820820
abbrev yv:=0x8320969b821
abbrev yw:=988520506
abbrev yx:=954433592
abbrev yy:=954207800
abbrev yz:=905973174
abbrev zd:=872415284
abbrev ze:=822086769
abbrev zf:=754073650
abbrev zg:=738346864
abbrev zh:=738346800
abbrev zi:=685901362
abbrev zj:=685901312
abbrev zk:=671221298
abbrev zl:=671221296
abbrev zm:=620759397
abbrev zn:=486658077
abbrev zo:=391906775
abbrev zp:=340787220
abbrev zq:=319664141
abbrev zr:=302622856
abbrev zt:=302620684
abbrev zu:=302098568
abbrev zv:=29127
abbrev zw:=285317133
abbrev zx:=208683026
abbrev zy:=0x8e99e8a248e59e78628a2
abbrev zz:=0x820820820820820820820
abbrev L2:=0x7ffffff
abbrev St:=0x1c02c228420504634c44e
abbrev aa0:=8788032
abbrev aa1:=8255455
abbrev aa2:=7079643
abbrev aa3:=632972
abbrev aa4:=364557
abbrev aa5:=301056
abbrev aa6:=2662410
abbrev aa7:=116508
abbrev aa8:=0xc264d6ce710751554860
abbrev aa9:=0xc224864d6ce710751554
abbrev ab0:=(jx,5)
abbrev ab1:=(ji,6)
abbrev ab2:=(js,9)
abbrev ab3:=(ky,7)
abbrev ab4:=(gz,9)
abbrev ab5:=(fz,10)
abbrev ab6:=(jz,9)
abbrev ab7:=(fw,12)
abbrev ab8:=(mj,7)
abbrev ab9:=(ll,6)
abbrev ac0:=(kh,6)
abbrev ac1:=(ii,7)
abbrev ac2:=(nd,5)
abbrev ac3:=(lr,9)
abbrev ac4:=(lc,6)
abbrev ac5:=(sr,6)
abbrev ac6:=(pg,6)
abbrev ac7:=(mz,5)
abbrev ac8:=(mt,9)
abbrev ac9:=(lx,6)
abbrev ad0:=(kn,5)
abbrev ad1:=(it,7)
abbrev ad2:=(3185,5)
abbrev ad3:=(od,5)
abbrev ad4:=(mx,8)
abbrev ad5:=(mo,5)
abbrev ad6:=(lj,6)
abbrev ad7:=(ks,7)
abbrev ad8:=(jr,7)
abbrev ad9:=(gk,12)
abbrev ae0:=(gh,10)
abbrev ae1:=(ft,12)
abbrev ae2:=(xw,5)
abbrev ae3:=(my,7)
abbrev ae4:=(mg,6)
abbrev ae5:=(lq,7)
abbrev ae6:=(ko,6)
abbrev ae7:=(kk,6)
abbrev ae8:=(kc,9)
abbrev ae9:=(jj,8)
abbrev af0:=(58254,7)
abbrev af1:=(kx,10)
abbrev af2:=(jl,10)
abbrev af3:=(vo,7)
abbrev af4:=(ra,7)
abbrev af5:=(og,5)
abbrev af6:=(nz,8)
abbrev af7:=(nf,8)
abbrev af8:=(ly,6)
abbrev af9:=(lw,6)
abbrev ag0:=(lp,6)
abbrev ag1:=(kf,7)
abbrev ag2:=(jr,6)
abbrev ag3:=(jp,9)
abbrev ag4:=(jc,8)
abbrev ag5:=(1235,5)
lemma i6:b9.all (fun x=>(Nat.land x c4==x)&&(x != 0)&&(x != c4))=true:=by decide +kernel
lemma j1:b9.Nodup:=by decide +kernel
abbrev d7:List (ℕ×ℕ):=[]
abbrev aZ:=[(mm,7),(kk,7),(sg,7),(ko,7)]
abbrev bA:=[af3,(rk,7)]
abbrev F7:=[(mf,8)]
abbrev bB:=[(kk,7)]
abbrev bC:=[(ss,10),(np,9),(nx,7),(45108169344,7),(rf,9),(nn,9),(ox,9)]
abbrev bD:=[ae2]
abbrev bE:=[(so,7),ae2,(3380,5),ad2,(lw,8),(216320,5)]
abbrev Cc:=[ac4]
abbrev bF:=[(ui,7),(9701733,7),(sc,7),(ml,8),(vq,6)]
abbrev bG:=[(aa7,6)]
abbrev Qn:=[ac2,(rq,5),(te,7),af8]
abbrev Qo:=[ab0]
abbrev Qp:=[ac1,(nr,7),(wi,8),ab8]
abbrev E4:=[(jj,9)]
abbrev Qq:=[(va,7),ad5,(uj,7),(ll,7),ac9]
abbrev Qr:=[(ly,8)]
abbrev Qs:=[(ii,6),(s6,6),(pa,6)]
abbrev Qt:=[(it,6),(wi,8),ae9,ab8]
abbrev Qu:=[(tr,5),(jk,10),(ks,8),(rz,9),(pd,9),(ir,10),ac4]
abbrev Qv:=[ad0,ac1]
abbrev Qw:=[(vn,5),(mx,9),(lw,8),(241338,9)]
abbrev Qx:=[(ui,8),(lc,8),(vq,8),(sc,7)]
abbrev Qy:=[(3380,5),(ui,7),(233016,7),(aa7,6),(lw,8)]
abbrev Qz:=[(3380,5),(ui,7),(233016,7),(aa7,6)]
abbrev Ra:=[(233016,7),(671091240,5),(oi,7)]
abbrev Rb:=[ag3,(pm,7),(ph,9),(nf,9),(ln,8),(vg,9),(pk,10),(so,6)]
abbrev Rc:=[(oi,6)]
abbrev Rd:=[(145600,5)]
abbrev Re:=[af3,(lv,9),(pe,8),af0]
abbrev Rf:=[af3,(lv,9)]
abbrev E5:=[(oo,10)]
abbrev Rg:=[(ou,9),(jn,9)]
abbrev Rh:=[ad0]
abbrev Ri:=[ac1,ad1,ac0,(lf,9),ad0]
abbrev K2:=[(wj,8)]
abbrev Rj:=[ac1,ad1,ac0,(ri,9),ae2]
abbrev Rk:=[(ii,8),ad1,ac0,ad0]
abbrev Ac:=[(it,8)]
abbrev Rl:=[ac1,ad1,ac0,(lf,9)]
abbrev Rm:=[ac1,ad1,ac0]
abbrev A0:=[(mx,9)]
abbrev Rn:=[(jn,9)]
abbrev Ro:=[ae7,(pa,6),ac1,(vn,5),ad4,(ug,5),(mf,8),ad0]
abbrev Rp:=[ae7,(pa,6),ac1,(vn,5),ad4,(ug,5)]
abbrev Rq:=[ab5,(gp,10)]
abbrev Rr:=[ac4,(11184768,5)]
abbrev Rs:=[(pe,9)]
abbrev Rt:=[(ri,9)]
abbrev Ad:=[(lw,8)]
abbrev Ru:=[(ke,9)]
abbrev Rv:=[af9]
abbrev Rw:=[(nt,8),(pa,6),ad0,(ke,7)]
abbrev Ae:=[ab1]
abbrev Rx:=[(973082298,9),(pb,7),(rk,7),(rf,8)]
abbrev Ry:=[(ou,9),(xj,5),ad0,ac1,(pe,8)]
abbrev Rz:=[(ou,9)]
abbrev Sa:=[af6,ac5,af9,(pa,6),(s6,6),(it,6),(nt,8),(ke,7)]
abbrev Sb:=[af6,(kk,7)]
abbrev Sc:=[af6,ae7]
abbrev Sd:=[ac1]
abbrev Se:=[ag1,ab5,ae7,ad4,(jo,9),(me,9),(rk,7)]
abbrev Sf:=[ag1,ab5,ae7,ad4,(jo,9)]
abbrev Sg:=[(vn,5)]
abbrev Af:=[(ny,9)]
abbrev Sh:=[ad8,ae2]
abbrev Si:=[(108186,6)]
abbrev Sj:=[(ta,8),(436315802,8)]
abbrev Sk:=[ae4,ae2,(it,6),af6,(ny,8),ad8,ag4,ac0,(xg,10)]
abbrev Sl:=[ac2,(po,5)]
abbrev Sm:=[ae4,ae2,(it,6),af6,(ny,8),ad8,(jc,9),ac0]
abbrev Sn:=[ae4,ae2,(it,6),af6,(ny,8),ad8,ag4,ac0]
abbrev So:=[(wy,8)]
abbrev K3:=[(jk,10)]
abbrev E6:=[(ul,11)]
abbrev Sp:=[(mm,7)]
abbrev Sq:=[(nq,8)]
abbrev Sr:=[ab1,ac4,(nq,7),(mm,6),(oe,8),(aa0,5)]
abbrev Ss:=[ab1,ac4,(nq,7),(mm,6),(th,8),(45108169344,7)]
abbrev Su:=[ab1,ac4,(nq,7),(mm,6)]
abbrev Sv:=[(oe,7),ag0,(oi,6),ab1,ae5,(ib,9),(ot,9),(kz,9),(ty,4)]
abbrev Sw:=[(38168168640,8)]
abbrev Sx:=[(54525955200,8)]
abbrev Sy:=[(lp,7),ad3,ab0,(rq,5),(wh,8),(np,8)]
abbrev Sz:=[(ow,10)]
abbrev Ta:=[ae6]
abbrev Tb:=[(pa,6),ae6,ae7,(ml,7),(ib,9)]
abbrev Tc:=[ae5,(ot,9),(wp,8),(nx,6),ae4,(sv,9),(re,10)]
abbrev Ag:=[af9,ac5,ac9,af8,ab8,ab0]
abbrev Td:=[af9,ac5,ac9,af8,ab8,(pe,9),(uj,7)]
abbrev Te:=[af9,ac5,ac9,af8,ab8,(pe,8)]
abbrev Tf:=[af9,ac5,ac9,af8,ab8]
abbrev Tg:=[ab9]
abbrev Th:=[(ln,7),ag2]
abbrev Ti:=[ac4,ag0]
abbrev Tj:=[ad2,(jk,9),af7,af4]
abbrev Tk:=[(vi,5),ab0]
abbrev Tl:=[(my,8),(tk,5),(tr,5)]
abbrev Tm:=[ae3,(tk,5),(tr,5)]
abbrev Ah:=[(ra,8)]
abbrev Tn:=[ab2,(tr,5),(tk,5),(jk,9),(mz,6),(16240701,9),(py,9),(kr,9)]
abbrev To:=[(lv,9),(jk,10)]
abbrev Tp:=[(kr,9),ac4,af4,af7]
abbrev Tq:=[af4]
abbrev Tr:=[af4,af7,ac4,ag0,ab2,(py,8),(sc,6)]
abbrev Ts:=[ab6,(pm,6),(vg,8),(ik,11),(pk,9),(zn,7),(620759360,5)]
abbrev Tt:=[ab6,(pm,6),(vg,8),(ik,11)]
abbrev Tu:=[af5,(xq,6),ad5,(my,8),(14913080,8)]
abbrev Tv:=[(pc,10)]
abbrev Tw:=[(tv,8)]
abbrev Tx:=[(jp,8),(vn,5),ag2,(lv,8)]
abbrev Ty:=[(kc,10)]
abbrev Tz:=[(ni,11)]
abbrev Ua:=[ad1]
abbrev Ub:=[(738380588,7),(tv,6),ad5,(lv,8),ab6,(zn,8)]
abbrev Ai:=[ag3]
abbrev Uc:=[ab6,ad5,(lv,8),(nj,9)]
abbrev Ud:=[(vh,8)]
abbrev Ue:=[ac2,ab0]
abbrev Uf:=[(kp,8),(tu,5),(zp,5),(uy,8),(886050100,8),(xq,6)]
abbrev Ug:=[(yj,11)]
abbrev Aj:=[ad8]
abbrev Uh:=[(zp,5),(jk,9),ac3,(1023660093,9),ag4,(pk,9)]
abbrev Vb:=[ag2]
abbrev Ui:=[(oi,6),(tv,6),af9,(vh,6),(sp,7),(738380588,7),(ln,7),(jc,7)]
abbrev Uj:=[(14114112,8)]
abbrev Uk:=[(rv,8)]
abbrev Ul:=[(477216768,5),(tr,5)]
abbrev Um:=[(rv,7),(sp,7)]
abbrev Un:=[ac3,(sp,7),(zp,5),ab2,ae8,(pk,9),(ja,10)]
abbrev Ak:=[(kp,9)]
abbrev Uo:=[ac2,ab0,(kp,8),ab2,ab6,(ze,6),ag4,(uk,10)]
abbrev Up:=[ac2,ab0,(kp,8),ac3,ab6,(ze,6),ag4,(ph,9)]
abbrev Uq:=[(kp,8),ab2,ac3,ab6,ag4,(po,5),(zd,5),(oi,6),(kr,9),(872418560,5)]
abbrev Ur:=[(tu,5),ab0,(lv,9),ae3]
abbrev Us:=[(pc,10),ag3]
abbrev Ut:=[(nj,9),ab6,(tk,5),(kr,9),ag0,(tz,6)]
abbrev Oy:=[(po,5),(vi,5)]
abbrev Uu:=[(mr,8),(po,5),ab0,(vi,5),(yy,8)]
abbrev Al:=[(vf,10)]
abbrev Uv:=[ag3,(kr,10)]
abbrev Uw:=[(nj,9),(yx,6),(tz,5),ab6,(kr,9),ad3,(tk,5),(mr,7)]
abbrev Ux:=[(gy,11)]
abbrev Uy:=[(ik,11)]
abbrev Uz:=[ad8,ab2,ac3,ab6]
abbrev Va:=[ag2,ac3,ab6,ae8,(620759360,5),(pk,9)]
abbrev Vc:=[ab2,(ml,7),ae3,af5,ad5,(lv,8),(pc,10)]
abbrev Vd:=[ab2,(ml,7),ae3,af5,ad5,(lv,8)]
abbrev Ve:=[ab2,(ml,7),ae3]
abbrev Vf:=[(oi,6),ab2,(ml,7),ae3,(ln,7),ag0,(jc,7),(ik,10),(ty,4),(jp,8)]
abbrev Vg:=[ac4,(vh,6),ae8,ab2,ab6,ae3,ac3,(ln,7),(jc,7),(kp,7)]
abbrev Vh:=[ae5,(jp,8)]
abbrev Vi:=[ae5,(pe,8),af0,(lu,7),(yz,8),(mq,9)]
abbrev Vj:=[ag5,ad2,(2275,5),(vs,7)]
abbrev Vk:=[(7987230,9)]
abbrev Vl:=[(16506942,10)]
abbrev K4:=[(ir,10)]
abbrev Vm:=[ab4,ac9,ad4,ab9]
abbrev Vn:=[(yi,11),(jt,11)]
abbrev Vo:=[ag3,(pc,10)]
abbrev Vp:=[(pe,9),(tu,5),(ly,7),(lx,7),(uy,8),(uu,5)]
abbrev Vq:=[(pe,9),(tu,5),(ly,7),(lx,7)]
abbrev Vr:=[(gz,10),(yz,9)]
abbrev Vs:=[(vm,8)]
abbrev Vt:=[ab0,(yw,9),(jp,8),(436315802,8)]
abbrev Vu:=[(jy,11)]
abbrev Vv:=[(uk,10)]
abbrev Vw:=[ae5,(oh,9),(mq,9)]
abbrev Vx:=[ae5,(oh,9)]
abbrev Vy:=[(ii,6),ab9,ab1,ae6,ad7,(kf,8)]
abbrev Vz:=[(ii,6),(ll,7),ab1,ae6,ad7,ag1]
abbrev Wa:=[(ii,6),(nr,7),ab9,ab1,ae6,(s2,7),ad7,ag1]
abbrev Wb:=[(ii,6),ab9,(ko,7),ad7,ag1,ab1]
abbrev Wc:=[(ii,6),ab9,ab1,ae6,ad7,ag1]
abbrev Wd:=[ac2,(jy,10),(920128950,9),ac8,ab4,(838864000,5),(zd,5),ag4,(939527680,5)]
abbrev We:=[ag3,af3,(lq,8)]
abbrev Wf:=[(oh,10),(mq,10)]
abbrev Wg:=[ac9,ab9,ad7,ae3,ad4]
abbrev Wh:=[ac8,(ks,8),ab8,(vk,8)]
abbrev Wi:=[ac8,ad7,ab8,(vk,7)]
abbrev Wj:=[(oh,9),ad7,ab4,(ir,9),(pf,5),(mr,7),(kp,8),(nh,10)]
abbrev Wk:=[(lv,9)]
abbrev Wl:=[(jy,10),(ir,9),ab4,ae8,ac8,(oh,9),(tx,9),(jp,8)]
abbrev Wm:=[(ir,9),ab4,ae8,ac8,(920128950,9),(oh,9),(ln,7),ae5,(771943342,9),(tx,9)]
abbrev E7:=[(lf,9)]
abbrev Wn:=[ad6,ad1,ac1]
abbrev Wo:=[(64340627195,11),(su,11),(gu,11),ae1,ab7,ad9,(rh,10),af1,ac3,(zd,5)]
abbrev Wp:=[(rq,5),(nx,6),(rp,9),(jj,9),(kp,9)]
abbrev Wq:=[(tw,8),ac2,ae2]
abbrev Wr:=[(28360417306,10)]
abbrev Ws:=[(gu,11),(jy,11),ab7,(wj,8),ab2,af2,(xe,11),(rd,7),ac0]
abbrev Wt:=[(jp,10)]
abbrev Wu:=[ae0,af1]
abbrev Wv:=[(rn,11)]
abbrev Ww:=[(58888028214,9)]
abbrev Wx:=[(45801971754,9)]
abbrev Wy:=[(ln,9)]
abbrev Wz:=[ad0,(rj,6)]
abbrev Xa:=[(rj,6),(ln,8),(vk,8),ad0,(nm,9)]
abbrev Xb:=[(wi,8),(pf,5)]
abbrev Xc:=[ag1,ae0,(ll,7),(pf,5),(rd,7),(rg,9)]
abbrev Xd:=[(oy,9)]
abbrev Xe:=[(s2,7),ab1,(ks,8),(nr,7)]
abbrev Xf:=[(io,10)]
abbrev Xg:=[(87381,6)]
abbrev Xh:=[ab8,ab1,ad0,(gh,9),(ks,8),(15441978,8),(vv,7)]
abbrev Xi:=[(iv,11),(iw,11)]
abbrev Xj:=[(pb,7),(rj,6)]
abbrev Xk:=[(zv,6),ac5,af8,(tw,7),ab3]
abbrev Xl:=[(ui,8)]
abbrev Xm:=[(ui,7),(lx,7),(uj,7)]
abbrev Xn:=[af0,af3,ac9]
abbrev Xo:=[(ui,7),ac9,af3]
abbrev Xp:=[ab1,(rj,6),(pb,7),(vm,8),(nm,9),(rg,9),af1]
abbrev Xq:=[(vx,11)]
abbrev Xr:=[(rh,10),ae0]
abbrev Kg:=[(uu,5),ac7,ab3,ac6,(ut,8)]
abbrev Kh:=[(uu,5),ac7,ab3,ac6,(ly,7)]
abbrev Ki:=[(uu,5),(mz,6),ab3,ac6]
abbrev Kj:=[(uu,5),ac7,ab3,ac6]
abbrev Kk:=[(lu,8)]
abbrev Kl:=[(pb,7),ad8,(lu,7)]
abbrev Km:=[(jr,8)]
abbrev Kn:=[(lu,7),ad8,(it,6)]
abbrev Ko:=[(rp,8),ac8,(lh,9),(nx,6),(lu,6),(rj,6),(td,8),(iq,10)]
abbrev Kp:=[(rp,8),ac8,(lh,9),(td,8),(io,9),ae9,(53700403200,6),ag2,af8,(988282938,7)]
abbrev Kq:=[(tg,8),(ut,8),(uu,5),ad3]
abbrev Kr:=[(14421495,10)]
abbrev Y7:=[af2]
abbrev Ks:=[(xr,7),(pf,5)]
abbrev Kt:=[(vs,7),(tg,8),ad2,(aa0,5),(so,7),(13581504,8)]
abbrev Ku:=[ac5,ab8,(ux,7),(ut,8),(tg,8),(so,6),ab0,ab2,ab4,af2]
abbrev Kv:=[ac5,ab8,(ux,7),(ut,8),(tg,8),(so,6),ab0,ab2,ab4,(uz,10)]
abbrev Kw:=[ac5,ab8,(ux,7),(ut,8),(tg,8),(so,6),ab0,ab2,ab4]
abbrev Kx:=[(zo,10)]
abbrev Ky:=[(jc,9)]
abbrev Kz:=[ad8,(po,5),ac2,(ut,8),(aa2,8)]
abbrev La:=[(rq,5),(xi,6)]
abbrev Lb:=[ac3,ae9,(ik,10),(ma,10),(su,11),(ia,12),ab7,ae1,ad9,(gu,11),ab5,(ie,11),(1005326075,11),(jq,12),(ux,7),ac0,ac2,ad6,ae4,(kx,9),(po,5)]
abbrev Lc:=[(rk,7),(pb,7),(rf,9),(61069069880,9)]
abbrev Ld:=[(11184810,9),(aa6,5),ad5,af5,(10740080640,5),(oy,9),(ox,8),(s2,7),(10740039690,5)]
abbrev Le:=[(wq,11)]
abbrev Lf:=[(mf,8),(mx,9),(kf,8),(wr,5),ae7]
abbrev Lg:=[(212211,9),ad2,(54761041971,8),(54760836339,9),(37581109475,9),(37581107235,6)]
abbrev Lh:=[(wx,8)]
abbrev Li:=[(ib,10)]
abbrev Lj:=[ab1,(mr,7),(nn,8),(ox,8),(nj,9),(kz,9),ad3]
abbrev Lk:=[(ir,10),(sh,10)]
abbrev E2:=[(pd,9)]
abbrev Y8:=[(rz,9)]
abbrev Ll:=[(ir,9),(tk,5),(rz,8),(pd,8),(jk,9)]
abbrev Y9:=[(vp,9)]
abbrev Lm:=[ad4,(oe,7),ab9,af5,(vp,8),(jb,9),(zv,6),(sh,10),af0]
abbrev Ln:=[ad4,(oe,7),ab9,af5,(vp,8),(jb,9),(zv,6)]
abbrev Lo:=[(sc,7),af3,(vs,7),(rz,8),(oe,8)]
abbrev Lp:=[(jk,10),(jb,10)]
abbrev Z0:=[(sh,10)]
abbrev Lq:=[ac6,(lx,7),(vp,8),(jk,9)]
abbrev Lr:=[(vp,8),ad7,ab9,ac4,ad4,(pd,8),(rz,8),ac9,(vq,6),(oe,7)]
abbrev Ls:=[(va,8)]
abbrev Lt:=[(xr,7),(vs,7)]
abbrev Lu:=[(va,7),(sc,7)]
abbrev Lv:=[(xr,8)]
abbrev Lw:=[(va,7),ad5,(xr,7)]
abbrev Z1:=[(nt,9)]
abbrev Lx:=[(s5,8)]
abbrev Ly:=[(s6,6),(me,8),(uj,7),ac1,af0]
abbrev Lz:=[(s6,6),(me,8),(uj,7)]
abbrev Ma:=[(vm,8),ab6,ab7,ae1,(me,9),(jo,9),(xf,9),(lh,9),(vj,11),(oh,10),af1,(29444015835,10),(rf,8),(wo,10),ae7,(oi,6),ab1,(tv,6),ad5]
abbrev Mb:=[(27924103194,7),ab9,(xq,6),(pf,5),(10740080640,5),(sh,9),(rr,9)]
abbrev Mc:=[(sh,10),af2]
abbrev Md:=[(rr,10),(tb,10)]
abbrev Me:=[(20406075411,6),(24702091287,8),(ky,8)]
abbrev Mf:=[(tc,10)]
abbrev Mg:=[(nv,11)]
abbrev Mh:=[(20406076627,9)]
abbrev Mi:=[ad1,(s8,9),ab3]
abbrev Mj:=[ac8,ab3,(ty,4),af4,(460062747,7)]
abbrev Mk:=[ac8,ab3,(ty,4)]
abbrev Ml:=[(jl,9),af4,(zv,6),(sg,6),(24696157655,9),(nv,10),(28998219483,10)]
abbrev Mm:=[(py,8),ab3,(zv,6),ac6,(7190235,8)]
abbrev Mn:=[af4,(py,8),(24702092759,9),ac7,ab3,ac6,(28998219483,10),(24696157655,9),(aa1,10),(26850099225,4)]
abbrev Mo:=[(s8,10)]
abbrev Mp:=[(mm,6),ad6,(te,7),(aa6,5),(jl,9),(xq,6),(28998107163,8)]
abbrev Mq:=[(mr,8),(nx,6),(np,8),(nn,8),ab0,(rq,5),(vi,5)]
abbrev Mr:=[(59992968640,11)]
abbrev Ms:=[(kd,12)]
abbrev Mt:=[(sy,10),ae6,ad6,(xx,5),(ja,10),(s7,9),(wt,8)]
abbrev Mu:=[(nj,10),(755161920,8),(14114112,8),(rv,8),(sp,7)]
abbrev Mv:=[(ja,11)]
abbrev Mw:=[(vu,12)]
abbrev Mx:=[(wk,11)]
abbrev My:=[(sg,6),ad6,(rv,7),(sp,7),(ml,7),(58888031616,8),(ja,10),(41876093376,8),(7633633280,5)]
abbrev Ng:=[ab5,ae0]
abbrev Nh:=[(jj,9),ab4,ac2,ab0,ad6,ab5]
abbrev Ni:=[ae9,ab4,ac2,ab0,ad6,ab5]
abbrev Nj:=[(rl,8),ab4,ab5,(tu,5),ab0,(rm,6),(gh,9),(np,8)]
abbrev Nk:=[(rl,8),ab4,ab5,(tu,5),ab0,(rm,6),(gh,9)]
abbrev Nl:=[ab5,(gz,10)]
abbrev Nm:=[ae9,(rm,6),ad6,(rl,8),(gh,9),ab4,(nr,7),(te,7),ab5,(np,8)]
abbrev Nn:=[ae9,(rm,6),ad6,(rl,8),(gh,9),ab4,ab5]
abbrev Mz:=[ab7,ad9,(gi,12),(im,13),(te,7),(nr,7),(s7,9),(gg,11),ae0,(rm,6),ae6,(374865942,7),(xx,5),(58902187446,11)]
abbrev Na:=[(lu,7),(s5,8),(45801799722,8),(tf,6)]
abbrev Nb:=[(s8,10),(jo,10)]
abbrev Nc:=[ab7,(gi,12),(pe,9),(lh,9),(25081939415,10),(rh,10),(vj,11),(58888031616,8),(im,13),(ly,7),(xx,5),(ou,8)]
abbrev Nd:=[(wy,8),(nq,7),(wx,8),(th,8),ab1,(ww,7)]
abbrev Nf:=[(so,7),(aa0,5),ad3,ad2,(9701733,7),(5592405,8),(lp,7),(nf,9),(vq,6)]
abbrev No:=[(sh,10),(32715696000,10),af1,(gx,11),(wt,9),(s7,10)]
abbrev Np:=[(sx,11)]
abbrev Nq:=[(kz,11)]
abbrev Nr:=[(wg,12)]
abbrev Ns:=[(41886157287,11)]
abbrev Nt:=[(wl,12)]
abbrev Nu:=[(js,11)]
abbrev Nv:=[(41876093415,11)]
abbrev Nw:=[ae0,ac7,ae9,ab3,(s4,7),(wu,7),(sw,8)]
abbrev Nx:=[(gh,9),ac7,ae9,ab3,(s4,7),(wu,7),(sw,8)]
abbrev Ny:=[ac6,ab3,(9177315,7),ac7,ad3,ag5,af7,(9701733,7)]
abbrev Nz:=[ac6,ab3,(9177315,7),ac7,ad3,ag5,af7,af2]
abbrev Oa:=[ac6,ab3,(9177315,7),ac7,ad3,ag5,af7]
abbrev Ob:=[(kz,9),(gg,11),(37590141155,9),(gi,12),af7,(ik,11),(37581109475,9),ab3,(aa1,10),ag5,(xi,6),(sg,6),ad3,ad2,(mb,10),(ie,11),(s4,7),(wu,7),(sw,8),ab9,(jb,9)]
abbrev Oc:=[(ot,9),ac3,ab7,ad9,ae1,(28353496730,8),(iq,10),(su,11),(vj,11),ae8,(wo,10),(rh,10),af1,ae4,(zm,6)]
abbrev Od:=[(jk,9),ad9,ae1,(gx,11),(63265312442,11),(gy,11),(td,8),(kp,8),(nn,8),(sy,10),(s2,7),ac3,(ia,12),(gi,12),(27924103194,7),(nr,7),(np,8),(ux,7),(xk,7),(xi,6),(46182173419,10)]
abbrev Oe:=[(32715696000,10),(jo,10)]
abbrev Of:=[ad1,(lu,6),ag2,(pb,7),(tf,6)]
abbrev Og:=[(iq,10)]
abbrev Oh:=[ad1,ac5,(tx,9),(jo,9),ac0,(436315776,4)]
abbrev Oi:=[ab2,(jl,9),ae8,(ot,9),ab4,(vp,8),ae0,(kz,9),(gg,11),ad9,ab7,ae1,(gu,11),ac0,ab1,af5,(sw,8),(uz,9),(51539807232,5),(jo,9),(ow,9)]
abbrev Oj:=[(jz,11)]
abbrev Ok:=[(ts,11)]
abbrev Ol:=[(kr,11)]
abbrev Om:=[(ph,10)]
abbrev On:=[ag3,(671091240,5),(aa0,5),(so,7),(kr,10),(nj,10),(pm,7),(ph,9)]
abbrev Oo:=[(ir,10),(jb,10),(57996217782,10),(gp,10),af2,(lu,7),ab7,(iq,10),(zo,10),(s4,7)]
abbrev Op:=[(lq,8),(oe,8),(869010624,8),(nj,10)]
abbrev Oq:=[(62174764608,11)]
abbrev Os:=[(nn,9),(wp,9)]
abbrev Ot:=[(wh,9)]
abbrev Ou:=[ae5,(mr,7)]
abbrev Ov:=[ae4,(ot,9),(sv,9),(ow,9),(tq,8),(re,10),(54539059200,6)]
abbrev Ow:=[(kz,9),(ib,9),ae4,(nx,6),(mm,6),(ot,9),ab1,(mr,7),(nq,7),(sv,9),(pm,6),(851971200,5),ag0,(971247168,7),(ow,9),(tq,8),(ty,4),(13581504,7)]
abbrev Ox:=[(ny,8),(td,8),(rl,8),af6,(rp,8),(pd,8),ae8,ac8,(kd,10),(jy,10),ab4,ab2,ab6,(63265312442,11),(gx,11),(64340627195,11),(su,11),ad9,(gg,11),(vj,11),ae1,(ia,12),ab7,ag0,ag2,(851971200,5),(tq,8),ac7,(23997186048,6),(so,6),(ze,6),(sv,9),(ip,11),(14945913,7),(ik,10),(lh,9),(wk,10),(xf,9),(62292233914,9),(59992965175,10),(64356089915,10),(391905303,7)]
lemma Y:(((((((((((f4 fc dp)&&(e0 dr fh fa))&&((c7 [fg,fh,fe] fh [fg,fe])&&(e0 dr fe en)))&&((c7 [fg,fe] fe [fg])&&(e0 dr fg fc)))&&((c7 [fg] fg [])&&(i3 kd 11 14 en)))&&(((((f4 en dr)&&(f4 el dl))&&((f4 ed dg)&&(f4 ed dl)))&&((i3 jp 9 14 ev)&&(f4 ds dl)))&&((f4 ds di)&&(f4 eh dj))))&&(((((f4 eg dp)&&(e0 dj fo ep))&&((c7 [fg,fo,ff,fe] fo [fg,ff,fe])&&(e0 dj fg eg)))&&((c7 [fg,ff,fe] fg [ff,fe])&&(e0 dj ff el)))&&((c7 [ff,fe] ff [fe])&&(e0 dj fe eh))))&&(((((c7 [fe] fe [])&&(f4 ee di))&&((f4 ee dk)&&(i3 gg 11 14 ee)))&&((f4 dx dh)&&(i3 oo 10 14 dx)))&&((f4 ek dg)&&(i3 kr 10 14 ek))))&&((((((((e0 dg ff ed)&&(c7 [ff] ff []))&&((i3 ni 11 14 eh)&&(f4 eh dk)))&&((i3 ni 11 14 dk)&&(i3 kd 11 14 ey)))&&((f4 ey dr)&&(f4 ew dg)))&&(((((f4 ew dp)&&(e0 dg fg ew))&&((f4 dx dk)&&(f4 dt dh)))&&((f4 dt dl)&&(f4 ef dh)))&&((f4 ef dp)&&(f4 dy dh))))&&(((((e0 dh fo dy)&&(e0 dh fg ef))&&((e0 dh ff dt)&&(e0 dh fe dx)))&&((f4 eb dq)&&(c7 [fg,fo,fh,fe] fg [fo,fh,fe])))&&((c7 [fo,fh,fe] fo [fh,fe])&&(e0 dh fh eb))))&&(((((c7 [fh,fe] fh [fe])&&(e0 dk fv dx))&&((c7 [63,4032,fv,fq] fv [63,4032,fq])&&(e0 dk 4032 ek)))&&((c7 [63,4032,fq] 4032 [63,fq])&&(e0 dk fq en)))&&((c7 [63,fq] fq [63])&&(e0 dk 63 eh)))))&&((((((((c7 [63] 63 [])&&(e0 b9 63 dj))&&((c7 [63,fv,fq,fg,fo,ff,fe] 63 [fv,fq,fg,fo,ff,fe])&&(e0 b9 fv dh)))&&((c7 [fv,fq,fg,fo,ff,fe] fv [fq,fg,fo,ff,fe])&&(e0 b9 fq dr)))&&((c7 [fq,fg,fo,ff,fe] fq [fg,fo,ff,fe])&&(e0 b9 fg dp)))&&(((((c7 [fg,fo,ff,fe] fg [fo,ff,fe])&&(e0 b9 fo dm))&&((c7 [fo,ff,fe] fo [ff,fe])&&(e0 b9 ff dl)))&&((e0 b9 fe dk)&&(c7 [fq] fq [])))&&((e0 b9 fh dq)&&(c7 [63,4032,fv,fq,fh] fh [63,4032,fv,fq]))))&&(((((e0 b9 4032 dg)&&(f4 eb dh))&&((e0 dl 4032 ed)&&(c7 [4032,fv,fr,fq] 4032 [fv,fr,fq])))&&((e0 dl fv dt)&&(c7 [fv,fr,fq] fv [fr,fq])))&&((e0 dl fr em)&&(c7 [fr,fq] fr [fq]))))&&(((((e0 dl fq ey)&&(c7 [4032,fq,fg,fe] fq [4032,fg,fe]))&&((c7 [4032,fg,fe] 4032 [fg,fe])&&(c7 [fj,fg,fh,ff,fe] fe [fj,fg,fh,ff])))&&((c7 [fj,fg,fh,ff] fh [fj,fg,ff])&&(c7 [fj,fg,ff] ff [fj,fg])))&&((c7 [fj,fg] fg [fj])&&(e0 dh fj ec)))))&&((((((((c7 [fj] fj [])&&(f4 fb dn))&&((f4 ev dk)&&(e0 dw fe ev)))&&((e0 dw fh ez)&&(e0 dw ff em)))&&((e0 dw fg et)&&(e0 dw fj fb)))&&(((((c7 [ff,fe] fe [ff])&&(f4 ea dn))&&((f4 dv di)&&(e0 di fh dv)))&&((c7 [fh] fh [])&&(f4 du di)))&&((f4 ei dg)&&(f4 ec dn))))&&(((((e0 dn fv ec)&&(c7 [63,4032,fv,fm] fv [63,4032,fm]))&&((e0 dn 4032 ei)&&(c7 [63,4032,fm] 4032 [63,fm])))&&((e0 dn fm du)&&(c7 [63,fm] fm [63])))&&((e0 dn 63 ea)&&(f4 fb dw))))&&(((((e0 dn fr fb)&&(c7 [fr] fr []))&&((f4 dv dq)&&(f4 er dj)))&&((f4 er dq)&&(f4 ex dg)))&&((e0 dq 4032 ex)&&(c7 [63,4032,fv,fm,fr,fj] 4032 [63,fv,fm,fr,fj])))))=true:=by decide +kernel
lemma b6:(((((((((((e0 dq 63 er)&&(c7 [63,fv,fm,fr,fj] 63 [fv,fm,fr,fj]))&&((e0 dq fv eb)&&(c7 [fv,fm,fr,fj] fv [fm,fr,fj])))&&((e0 dq fr ez)&&(c7 [fm,fr,fj] fr [fm,fj])))&&((e0 dq fm dv)&&(c7 [fm,fj] fm [fj])))&&(((((f4 dz di)&&(f4 dz dm))&&((f4 es dg)&&(f4 em dl)))&&((f4 ep dm)&&(f4 ep dj)))&&((e0 dm fm dz)&&(c7 [fv,fm,fr] fm [fv,fr]))))&&(((((e0 dm fr eu)&&(c7 [fv,fr] fr [fv]))&&((e0 dm fv dy)&&(c7 [fv] fv [])))&&((e0 dm 63 ep)&&(c7 [63,4032,fv,fm,fr] 63 [4032,fv,fm,fr])))&&((e0 dm 4032 es)&&(c7 [4032,fv,fm,fr] 4032 [fv,fm,fr]))))&&(((((c7 [fv,fm,fr] fv [fm,fr])&&(c7 [fm,fr] fm [fr]))&&((c7 [4032,fm,fj,fo,fh] 4032 [fm,fj,fo,fh])&&(e0 dl fm ds)))&&((c7 [fm,fj,fo,fh] fm [fj,fo,fh])&&(c7 [fj,fh,ff,fe] fh [fj,ff,fe])))&&((e0 di fe ee)&&(c7 [fj,ff,fe] fe [fj,ff]))))&&((((((((e0 di ff ds)&&(c7 [fj,ff] ff [fj]))&&((e0 di fj du)&&(c7 [fm] fm [])))&&((c7 [63,4032,fv,fm,fr,fj,fo,fh,ff,fe] fv [63,4032,fm,fr,fj,fo,fh,ff,fe])&&(e0 b9 fr dw)))&&((c7 [63,4032,fm,fr,fj,fo,fh,ff,fe] fr [63,4032,fm,fj,fo,fh,ff,fe])&&(c7 [63,4032,fm,fj,fo,fh,ff,fe] 63 [4032,fm,fj,fo,fh,ff,fe])))&&(((((c7 [4032,fm,fj,fo,fh,ff,fe] 4032 [fm,fj,fo,fh,ff,fe])&&(e0 b9 fm di))&&((c7 [fm,fj,fo,fh,ff,fe] fm [fj,fo,fh,ff,fe])&&(c7 [fj,fo,fh,ff,fe] fe [fj,fo,fh,ff])))&&((c7 [fj,fo,fh,ff] ff [fj,fo,fh])&&(c7 [fj,fo,fh] fo [fj,fh])))&&((c7 [fj,fh] fh [fj])&&(e0 b9 fj dn))))&&(((((f4 eg dj)&&(e0 dp 4032 ew))&&((c7 [63,4032,fv,fm] 4032 [63,fv,fm])&&(e0 dp fv ef)))&&((c7 [63,fv,fm] fv [63,fm])&&(e0 dp fm ej)))&&((e0 dp 63 eg)&&(c7 [63,fv,fm,fq] fq [63,fv,fm]))))&&(((((c7 [63,fv,fm] fm [63,fv])&&(c7 [63,fv] 63 [fv]))&&((c7 [4032,fv,fm,fg,fo,fe] fm [4032,fv,fg,fo,fe])&&(c7 [4032,fv,fg,fo,fe] 4032 [fv,fg,fo,fe])))&&((c7 [fv,fg,fo,fe] fv [fg,fo,fe])&&(c7 [63,4032,fv,fm,fg,fo,fh,ff,fe] fv [63,4032,fm,fg,fo,fh,ff,fe])))&&((c7 [63,4032,fm,fg,fo,fh,ff,fe] 4032 [63,fm,fg,fo,fh,ff,fe])&&(c7 [63,fm,fg,fo,fh,ff,fe] fm [63,fg,fo,fh,ff,fe])))))&&((((((((c7 [63,fg,fo,fh,ff,fe] 63 [fg,fo,fh,ff,fe])&&(c7 [fg,fo,fh,ff,fe] fh [fg,fo,ff,fe]))&&((c7 [fg,fo,ff,fe] ff [fg,fo,fe])&&(c7 [fg,fo,fe] fo [fg,fe])))&&((f4 em dw)&&(i3 rn 11 14 ds)))&&((i3 ts 10 14 ed)&&(i3 pe 9 14 el)))&&(((((c7 [63,fv,fr,fq] 63 [fv,fr,fq])&&(c7 [fr,fq] fq [fr]))&&((e0 dk fr ev)&&(c7 [63,fv,fm,fq] fv [63,fm,fq])))&&((e0 dk fm ee)&&(c7 [63,fm,fq] fm [63,fq])))&&((f4 es dm)&&(f4 ex dq))))&&(((((e0 dg fh ex)&&(c7 [fg,fo,fh,fe] fh [fg,fo,fe]))&&((c7 [fg,fo,fe] fg [fo,fe])&&(e0 dg fo es)))&&((c7 [fo,fe] fo [fe])&&(e0 dg fe ek)))&&((c7 [fj,fo,ff] fj [fo,ff])&&(e0 di fo dz))))&&(((((c7 [fo,ff] fo [ff])&&(c7 [fg,fh,ff] ff [fg,fh]))&&((e0 dj fh er)&&(c7 [fg,fh] fh [fg])))&&((c7 [fr,fg,fo,fh,ff,fe] fr [fg,fo,fh,ff,fe])&&(c7 [fg,fo,fh,ff,fe] fo [fg,fh,ff,fe])))&&((c7 [fg,fh,ff,fe] fh [fg,ff,fe])&&(c7 [fg,ff,fe] fe [fg,ff])))))&&((((((((c7 [fg,ff] ff [fg])&&(f4 el dj))&&((e0 dl 63 el)&&(c7 [63,fv,fm] 63 [fv,fm])))&&((c7 [fv,fm] fv [fm])&&(c7 [4032,fv,fm,fr] fv [4032,fm,fr])))&&((c7 [4032,fm,fr] fm [4032,fr])&&(c7 [4032,fr] 4032 [fr])))&&(((((f4 fa dq)&&(f4 fa dr))&&((i3 ma 10 14 fa)&&(i3 45801974442 10 14 ez)))&&((i3 wm 11 14 dv)&&(i3 gp 10 14 eb)))&&((i3 ph 9 14 ex)&&(i3 62277267130 10 14 er))))&&(((((f4 du dn)&&(c7 [fj,fg,fh,ff,fe] fh [fj,fg,ff,fe]))&&((c7 [fj,fg,ff,fe] fe [fj,fg,ff])&&(e0 di fg ej)))&&((c7 [63,fj,fg,fo,fh,fe] fo [63,fj,fg,fh,fe])&&(c7 [63,fj,fg,fh,fe] fh [63,fj,fg,fe])))&&((c7 [63,fj,fg,fe] fe [63,fj,fg])&&(c7 [63,fj,fg] fj [63,fg]))))&&(((((c7 [63,fg] fg [63])&&(c7 [63,fm,fj,fg,fo,fh,fe] fg [63,fm,fj,fo,fh,fe]))&&((c7 [63,fm,fj,fo,fh,fe] fo [63,fm,fj,fh,fe])&&(c7 [63,fm,fj,fh,fe] fh [63,fm,fj,fe])))&&((c7 [63,fm,fj,fe] fe [63,fm,fj])&&(c7 [63,fm,fj] fj [63,fm])))&&((c7 [63,4032,fv,fm,fg,fo,fh,fe] fo [63,4032,fv,fm,fg,fh,fe])&&(c7 [63,4032,fv,fm,fg,fh,fe] fe [63,4032,fv,fm,fg,fh])))))=true:=by decide +kernel
lemma e4:((((((((c7 [63,4032,fv,fm,fg,fh] fg [63,4032,fv,fm,fh])&&((c7 [63,4032,fv,fm,fh] fh [63,4032,fv,fm])&&(f4 ea dj)))&&((((c7 [fj,fg,fh,fe] fg [fj,fh,fe])&&(c7 [fj,fh,fe] fe [fj,fh]))&&(e0 dj fj ea))&&(c7 [fj,fh] fj [fh])))&&((i3 58888031670 10 14 fd)&&((i3 922750455 10 14 eu)&&(f4 eo dr))))&&((((f4 ec dh)&&(c7 [63,4032,fv,fm,fq] fv [63,4032,fm,fq]))&&(c7 [63,4032,fm,fq] 4032 [63,fm,fq]))&&(e0 dn fq eo)))&&(((((f4 ej dp)&&((c7 [fj,fg,fo,fh,ff] fg [fj,fo,fh,ff])&&(c7 [fj,fo,fh,ff] fo [fj,fh,ff])))&&((((c7 [fj,fh,ff] ff [fj,fh])&&(f4 fd dr))&&(c7 [4032,fv,fm,fr,fq] fv [4032,fm,fr,fq]))&&(c7 [4032,fm,fr,fq] 4032 [fm,fr,fq])))&&((((c7 [fm,fr,fq] fm [fr,fq])&&(e0 dm fq fd))&&(c7 [fm,fg] fm [fg]))&&(c7 [fm,fg,ff] fm [fg,ff])))&&((((c7 [fm,fg,fo,ff,fe] fm [fg,fo,ff,fe])&&(i3 228855 10 14 dy))&&(i3 nf 9 14 es))&&(f4 et dp))))&&(((((i3 tx 10 14 ep)&&((i3 kd 11 14 fc)&&(f4 fc dr)))&&((((i3 lh 10 14 et)&&(i3 re 11 14 ej))&&(i3 ib 10 14 ef))&&(i3 re 11 14 ew)))&&((((f4 ei dn)&&(i3 gz 10 14 eg))&&(i3 ib 10 14 eo))&&(i3 42530245095 10 14 fb)))&&((((i3 41886157287 10 14 du)&&(i3 41876093415 10 14 ec))&&(i3 js 10 14 ei))&&(i3 sx 10 14 ea))))&&(((((c7 [63,4032,fv,fm] 63 [4032,fv,fm])&&((c7 [4032,fv,fm] 4032 [fv,fm])&&(i3 ic 13 14 dn)))&&((((i3 kd 11 14 dr)&&(c7 [fg,fo,fh,ff] fo [fg,fh,ff]))&&(c7 [fg,fh,ff] fh [fg,ff]))&&(e0 dg fj ei)))&&((((i3 gy 11 14 dg)&&(c7 [4032,fm,fr,fq,fj,fg,fh,ff,fe] fr [4032,fm,fq,fj,fg,fh,ff,fe]))&&(c7 [4032,fm,fq,fj,fg,fh,ff,fe] fq [4032,fm,fj,fg,fh,ff,fe]))&&(c7 [4032,fm,fj,fg,fh,ff,fe] 4032 [fm,fj,fg,fh,ff,fe])))&&((((c7 [fm,fj,fg,fh,ff,fe] fm [fj,fg,fh,ff,fe])&&(c7 [fj,fg,fh,ff,fe] fg [fj,fh,ff,fe]))&&(c7 [fj,fh,ff,fe] fe [fj,fh,ff]))&&(c7 [fj,fh,ff] fh [fj,ff]))))=true:=by decide +kernel
lemma j8:((((((((c6 wr 131584 42949707776 255 0 0 4 d7)&&(c6 it sn xh jh 0 0 6 d7))&&((c6 ug 2147500034 4294975492 511 0 0 4 d7)&&(c6 rr 2150646592 13959475328 fs gr 0x8a28a2 9 aZ)))&&((c6 aa6 2097154 565256 255 0 0 4 d7)&&(c6 me 2147615266 42949716104 gv 2080 2145 8 bA)))&&((c6 mf 2147615232 42949716096 ru 0 0 7 d7)&&(c6 kd xz vy fl gf 0x228a29248a1 11 bC)))&&(((((c6 uj 147746 10372 jh 0 0 6 d7)&&(c6 149796 147744 2052 255 0 0 4 d7))&&((c6 nd 5259280 65540 255 0 0 4 d7)&&(c6 pf 6291474 524296 255 0 0 4 d7)))&&((c6 lw vr 67588 ru 32 34 7 bD)&&(c6 nf 148848 71685 gv gj 0x921924922 9 bE)))&&((c6 tr 9437504 264192 255 0 0 4 d7)&&(c6 pf 6291474 524296 255 0 0 4 d7))))&&(((((c6 ii sl wv jh 0 0 6 d7)&&(c6 vn 148224 34816 255 0 0 4 d7))&&((c6 lc 10617408 aa5 jh 0 0 5 d7)&&(c6 ml 11682624 aa5 jv 32 33 7 Cc)))&&((c6 vq 147808 6149 jh 0 0 5 d7)&&(c6 aa7 18192 98316 jh 0 0 5 d7)))&&((c6 xj 2147484690 17179869312 255 0 0 4 d7)&&(c6 sr 17682 73860 jh 0 0 5 d7))))&&(((((c6 jj ye 21475434500 iz gr 0x8a18e3 8 Qn)&&(c6 lp 12715072 333824 jh 32 33 6 Qo))&&((c6 ml 11682624 aa5 jv 32 32 6 Cc)&&(c6 mo 10486304 2056 255 0 0 4 d7)))&&((c6 s5 2751463458 38688260100 jh 0 0 7 d7)&&(c6 zv 16706 12421 jh 0 0 5 d7)))&&((c6 ii sl wv jh 0 0 5 d7)&&(c6 tf 2348826624 12918497280 jh 0 0 5 d7))))=true:=by decide +kernel
lemma j9:((((((((c6 nt 2147631394 38654716036 iz ix 0x21861 7 Qs)&&(c6 lf yg we iz 2080 2147 8 Qv))&&((c6 lv 149296 vt gv gq 0x208a1863 8 Qy)&&(c6 lv 149296 vt gv gr 0x8a1863 8 Qz)))&&((c6 og 10617344 34816 255 0 0 4 d7)&&(c6 jp zl ud gv ix 0x218e1 8 Ra)))&&((c6 ni zg zw fl gn 0x9618a38a2922 11 Rb)&&(c6 zm 603980128 16779269 jh 0 0 5 d7)))&&(((((c6 jp zl ud gv 32 33 7 Rc)&&(c6 145600 131136 14464 255 0 0 4 d7))&&((c6 vs 131170 14465 jh 32 33 6 Rd)&&(c6 oy 2158100514 42950238216 iz 32 35 8 Rh)))&&((c6 ri 2147615794 51539683456 iz 32 32 8 K2)&&(c6 it sn xh jh 0 0 7 d7)))&&((c6 lf yg we iz 32 32 8 Ac)&&(c6 tz 140509200 285474825 jh 0 0 4 d7))))&&(((((c6 oe 10617408 833664 gv 2080 2144 6 Rr)&&(c6 lw vr 67588 ru 0 0 5 d7))&&((c6 ox 2158100992 42950240384 gv 32 33 7 Ae)&&(c6 ma yc wc fy gr 0x8628a0 9 Rx)))&&((c6 jo yh xd fs 2080 2144 8 Sb)&&(c6 jo yh xd fs 2080 2208 8 Sc)))&&((c6 kf sl 47244681228 gv 32 32 7 Sd)&&(c6 mx 148258 43148 iz 32 35 8 Sg))))&&(((((c6 108186 1554 106632 jh 0 0 5 d7)&&(c6 ta 2147485202 25769910408 gv 32 33 7 Si))&&((c6 xg 2281702930 26071900296 mw 2080 2145 9 Sj)&&(c6 kp 208683024 ol gv 2080 2275 8 Sl)))&&((c6 48330365805 ti 48318683149 fl 32 32 10 K3)&&(c6 th 2149581376 9664508032 jv 32 32 7 Sp)))&&((c6 2275 98 2177 511 0 0 4 d7)&&(c6 40349204517 603979808 39745224709 ru 0 0 3 d7))))=true:=by decide +kernel
lemma k4:((((((((c6 kz 2160198720 52614215808 gm gj 0x861924922 9 Sy)&&(c6 xk 2150645760 13959475200 jv 32 32 6 Ta))&&((c6 sy 2159166272 48319215744 fl gq 0x208a38e3 9 Tb)&&(c6 ks 11681826 565260 gv 32 32 6 Tg)))&&((c6 65431388220 738345008 64693043212 fs 2080 2144 7 Th)&&(c6 1235 1106 129 255 0 0 4 d7)))&&((c6 kr 14812784 366601 fs 2080 2210 8 Ti)&&(c6 tw 4195410 864385 gv 0 0 6 d7)))&&(((((c6 mr zj 268535808 jv 2080 2210 7 Tk)&&(c6 tw 4195410 864385 gv 0 0 7 d7))&&((c6 16240701 15876144 aa4 jm 32 32 8 Ah)&&(c6 py 7358288 aa4 fs 32 32 8 Ah)))&&((c6 py 7358288 aa4 fs 32 32 7 Tq)&&(c6 pc 15877936 vt mv gq 0x218648e4 9 Tu)))&&((c6 kc zh uc gm gr 0x863921 9 Tx)&&(c6 ni zg zw fl 32 32 10 Ty))))&&(((((c6 32212377630 sn 30064877580 jv 32 32 7 Ua)&&(c6 rd 147504 vw jv 0 0 6 d7))&&((c6 uy 13780272 67588 L2 2080 2210 7 Ue)&&(c6 yj 754075440 uc oa gj 0x9228a5962 10 Uf)))&&((c6 30534649628 rx 30333304844 jm 32 33 8 Aj)&&(c6 kc zh uc gm gn 0x8618618a28a2 8 Ui)))&&((c6 469878528 201344768 268533760 ru 0 0 4 d7)&&(c6 uk 754073648 ol mv 32 32 9 Ak))))&&(((((c6 pc 15877936 vt mv gr 0x8a0924 9 Ur)&&(c6 yy 685770288 268437512 L2 2080 2210 7 Oy))&&((c6 vf 685901360 ud 0x3ffffffffffff gq 0x21924921 9 Uu)&&(c6 yx 685899824 268533768 jv 0 0 5 d7)))&&((c6 mq zk zu fy 2080 2081 8 Vh)&&(c6 yi 738346802 302098572 fl gj 0x8628e38a3 10 Vi)))&&((c6 212211 132210 80001 iz gr 0x8638e3 8 Vj)&&(c6 16506942 15876146 630796 mw 32 32 9 Vk))))=true:=by decide +kernel
lemma k5:((((((((c6 yw 685899826 302620680 fs 32 32 8 Vs)&&(c6 mq zk zu fy ix 0x218a0 9 We))&&((c6 nh zf zt gc gr 0x862860 9 Wh)&&(c6 nh zf zt gc gr 0x8a28a0 9 Wi)))&&((c6 rn 2356166674 30367391756 fl gq 0x228a2966 11 Wp)&&(c6 xe 2287992850 27163209737 oa 32 32 10 Wr)))&&((c6 ts 671221360 285317129 fy 32 32 10 Wt)&&(c6 nm ya vz fs 2080 2211 8 Wz)))&&(((((c6 rg 2162294834 60130172936 fy 2080 2272 8 Xb)&&(c6 5592405 5260624 331781 gv 32 33 7 Xg))&&((c6 vv 14827568 vw jm 0 0 6 d7)&&(c6 nm ya vz fs 2080 2209 8 Xj)))&&((c6 vx 2833383474 60432162824 fx gf 0x208618a3924 10 Xp)&&(c6 14421495 13632882 788613 mw gr 0x924861 9 Kq)))&&((c6 aa2 6293074 786569 gv 2080 2208 7 Ks)&&(c6 uz 12715122 866433 fy gj 0x862924862 9 Kt))))&&(((((c6 tb 2152744256 22549442688 fs 2080 2211 8 La)&&(c6 ss 2833383424 60432162816 fs 32 34 8 Ae))&&((c6 ma yc wc fy gr 0x8618e3 10 Lc)&&(c6 wq 2158101026 42950240392 jm il 0x258e2865965961 10 Ld)))&&((c6 wm 2159166242 47245207692 fx 32 32 11 Le)&&(c6 sx 2147615858 52613429377 fs gj 0x921862961 10 Lg)))&&((c6 41439725990 2751463714 38688262276 iz 32 32 8 Lx)&&(c6 tc ye 22549442565 gm ix 0x21863 9 Me))))&&(((((c6 nv yd wz iu 32 32 10 Mf)&&(c6 nv yd wz iu ix 0x22822 9 Mi))&&((c6 pn zx zq gc gq 0x228a58a0 9 Mj)&&(c6 pn zx zq gc ix 0x258a0 9 Mk)))&&((c6 aa1 7358290 897165 fx gq 0x218e38a1 9 Mm)&&(c6 kd xz vy fl gf 0x259658a2922 10 Mq)))&&((c6 vu pl 65783830528 ga 32 32 11 Mv)&&(c6 lh 2885828642 47278235660 fy gr 0x9228a3 10 Na))))=true:=by decide +kernel
lemma F8:(((((c6 ww 2158100480 35434311680 0xfffffff 0 0 6 d7)&&(c6 js 13780336 333829 gm il 0x248638a3965963 10 Nf))&&((c6 wg 2160198770 52614215809 fl 32 32 11 Nq)&&(c6 wl 2159018850 48319170701 fl 32 32 11 Ns)))&&((c6 mb kl wd fl gf 0x218a28a191f 9 Nw)&&(c6 mb kl wd fl gf 0x218a28a1920 9 Nx)))&&((c6 ul 685901376 319666304 fl gr 0x8228a2 10 Op)&&(c6 tq zj 302622848 fy 2080 2080 7 Ou)))=true:=by decide +kernel
lemma a9:((((((((i8 jn yf wn gv)&&(i8 jk ti 301069 fs))&&((i8 jc rx ol gv)&&(i8 gh kl lg fs)))&&((i8 ir tj xy fs)&&(i8 gg ju lk fx)))&&((i8 oo 149298 108684 jm)&&(i8 ip pv os fl)))&&(((((i8 fz km jw fy)&&(i8 gp lm la fs))&&((i8 ke vr wf iz)&&(i8 gu mh li fl)))&&((i8 ft jg iy fk)&&(i8 ib pu oz gm)))&&((i8 gz ry vl gm)&&(i8 ik pw uh gc))))&&(((((i8 fw je jf fk)&&(i8 ja pl ub iu))&&((i8 gy ms mu fl)&&(i8 jt uw aa3 gc)))&&((i8 gk ku kv fk)&&(i8 jy zi zr fl)))&&((i8 io pt ov fy)&&(i8 c4 ij jd fp))))&&(((((i8 jl uv xu fy)&&(i8 ia oj nl ga))&&((i8 iv si rb fl)&&(i8 iw sk rc fx)))&&((i8 iq sj ro gm)&&(i8 ie oc sf fl)))&&((i8 jq ue ua ga)&&(i8 jb tm xv fs))))=true:=by decide +kernel
lemma j7:((((i8 gi kq kg gl)&&(i8 im pp oq fu))&&(i8 gx ng md fl))&&(i8 ic mi lz fu))=true:=by decide +kernel
lemma f0:((((((((((a6 jn 32 32 8 F7)&&(a6 jn 32 32 8 F7))&&(a6 jn 32 33 8 bB))&&(a6 jk gq 0x238628a2 9 bF))&&((((a6 jc 32 33 7 bG)&&(a6 gh gr 0x8a18a2 9 Qp))&&(a6 gh 32 32 9 E4))&&(a6 ir gq 0x238a2922 9 Qq)))&&((((a6 gh 32 33 9 Qr)&&(a6 gh gr 0x8a1863 9 Qt))&&(a6 gg gf 0x258628a3866 11 Qu))&&(a6 oo gr 0x862865 10 Qw)))&&((((a6 jk gr 0x8e28a2 10 Qx)&&(a6 oo gr 0x8a1822 9 Re))&&(a6 oo 2080 2082 9 Rf))&&(a6 ip 32 32 10 E5)))&&(((((((a6 ip 2080 2145 10 Rg)&&(a6 ip 32 32 10 E5))&&(a6 fz gq yp 9 Ri))&&(a6 fz gq yp 9 Rj))&&((((a6 fz gr 0x9238a1 9 Rk)&&(a6 fz gr 0x8238a2 9 Rl))&&(a6 fz ix xt 9 Rm))&&(a6 gp 32 32 9 A0)))&&((((a6 gp 32 32 9 Rn)&&(a6 gp 32 32 9 A0))&&(a6 gp gn 0x9219219228e3 9 Ro))&&(a6 gp gj 0x9219228e3 9 Rp)))&&((((a6 ip 2080 2080 10 Rq)&&(a6 fz 32 32 9 Rs))&&(a6 fz 32 32 9 Rt))&&(a6 fz 32 33 9 K2))))&&(((((((a6 ke 32 32 8 Ad)&&(a6 fz 32 32 9 Ru))&&(a6 ke 32 32 6 Rv))&&(a6 fz gr 0x8a48e1 9 Rw))&&((((a6 fz gq 0x218a4920 9 Ry)&&(a6 fz 32 32 9 Rz))&&(a6 fz gn 0x8a18e38e38e1 9 Sa))&&(a6 ip gf 0x238618a4823 10 Se)))&&((((a6 ip gq 0x218a4823 10 Sf)&&(a6 gu 32 33 10 Af))&&(a6 gu 32 33 10 Af))&&(a6 jc 2080 2208 7 Sh)))&&((((a6 gu il 0x209228e28a4964 10 Sk)&&(a6 gu gn 0x9218e28a4964 10 Sm))&&(a6 gu gn 0x9228e28a4964 10 Sn))&&(a6 ft 32 35 11 So))))&&(((((((a6 ft 32 35 11 F7)&&(a6 ft 32 35 11 K2))&&(a6 ft 32 35 11 F7))&&(a6 ft 32 32 11 E6))&&((((a6 ib 0 0 8 d7)&&(a6 ib 32 32 8 Sq))&&(a6 ib gj 0x8e08a18a2 8 Sr))&&(a6 ib gj 0x8608a18a2 8 Ss)))&&((((a6 ib gr 0x8a18a2 8 Su)&&(a6 ft il 0x278a28a4965964 11 Sv))&&(a6 ft 32 35 11 Sw))&&(a6 ft 32 35 11 Sx)))&&((((a6 ft 32 33 11 Sz)&&(a6 ft 32 32 11 E6))&&(a6 ft gf 0x218a59638a4 11 Tc))&&(a6 gz gj xm 8 Ag))))=true:=by decide +kernel
lemma f1:((((((((((a6 gz gj xm 8 Ag)&&(a6 gz gf 0x217e18a28a2 8 Td))&&(a6 gz gj xn 8 Te))&&(a6 gz gq 0x218a28a2 8 Tf))&&((((a6 ik gr 0x8e2865 10 Tj)&&(a6 jk ix 0x238e0 8 Tl))&&(a6 jk ix 0x238e1 8 Tm))&&(a6 ik gn 0x861864865961 10 Tn)))&&((((a6 ik 2080 2081 10 To)&&(a6 ik gr 0x8a3921 10 Tp))&&(a6 ik gf 0x248a19248a3 10 Tr))&&(a6 fw gf 0x26922823962 11 Ts)))&&((((a6 fw gr 0x823962 11 Tt)&&(a6 fw 32 33 11 Tv))&&(a6 fw 32 35 11 Tw))&&(a6 fw 32 32 11 Tz)))&&(((((((a6 fw gj 0x8e28e6964 11 Ub)&&(a6 fw 32 34 11 Ai))&&(a6 fw gr 0x8a39a2 11 Uc))&&(a6 fw 32 35 11 Ud))&&((((a6 fw 32 32 11 Ug)&&(a6 fw 32 35 11 Ad))&&(a6 fw 32 33 11 K3))&&(a6 jc 32 32 7 Aj)))&&((((a6 fw gj 0x8a38a28a6 11 Uh)&&(a6 jc 32 32 6 Vb))&&(a6 ja 32 33 9 Uj))&&(a6 ja 32 33 9 Uk)))&&((((a6 ja 2080 2340 9 Ul)&&(a6 ja 2080 2210 9 Um))&&(a6 fw gf 0x218a28a6922 11 Un))&&(a6 fw gn 0x8639628a39a6 11 Uo))))&&(((((((a6 fw gn 0x8a39628a39a6 11 Up)&&(a6 fw gw 0x9a29669a38a28a3 11 Uq))&&(a6 fw 2080 2209 11 Us))&&(a6 gy gj 0x924865861 10 Ut))&&((((a6 gy 32 32 10 Al)&&(a6 gy 2080 2081 10 Uv))&&(a6 gy 32 32 10 Al))&&(a6 gy gn 0x8e5961865921 10 Uw)))&&((((a6 fw 32 32 11 Ux)&&(a6 fw 32 32 11 Uy))&&(a6 fw gr 0x8a28a4 11 Uz))&&(a6 fw gj 0x8a68a28a5 11 Va)))&&((((a6 ik gf 0x1f8649228a0 9 Vc)&&(a6 ik gj 0x8649228a0 9 Vd))&&(a6 ik ix 0x228a0 9 Ve))&&(a6 fw gw 0x8e78649649248a5 11 Vf))))&&(((((((a6 fw gw 0x9249229228a2965 11 Vg)&&(a6 jt 32 32 10 E5))&&(a6 jt 32 32 10 Vl))&&(a6 gh 32 32 9 E4))&&((((a6 jt 32 32 10 K4)&&(a6 jt 32 32 10 E5))&&(a6 jt gr 0x922921 10 Vm))&&(a6 gk 2080 2080 11 Vn)))&&((((a6 gk 2080 2146 11 Vo)&&(a6 gz gj 0x9218a2920 9 Vp))&&(a6 gz gr 0x8a2920 9 Vq))&&(a6 gk 2080 2209 11 Vr)))&&((((a6 jy gr 0x8a2865 10 Vt)&&(a6 gk 32 32 11 Vu))&&(a6 gk 32 34 11 Ai))&&(a6 gk 32 33 11 Vv))))=true:=by decide +kernel
lemma f2:((((((((((a6 jy ix 0x20822 9 Vw)&&(a6 jy 2080 2082 9 Vx))&&(a6 io gj xn 8 Vy))&&(a6 io gj 0x8618a2862 8 Vz))&&((((a6 io gn 0x8618628a2862 8 Wa)&&(a6 io gj 0x8a18618a2 8 Wb))&&(a6 io gj 0x8618a28a2 8 Wc))&&(a6 gk il 0x268e69a28a2866 11 Wd)))&&((((a6 gk 2080 2145 11 Wf)&&(a6 gk 32 33 11 K4))&&(a6 ir gq 0x208618a2 8 Wg))&&(a6 gk gn 0x8639268a2922 11 Wj)))&&((((a6 gk 32 34 11 Wk)&&(a6 gk gn 0x8e28a28a28a1 11 Wl))&&(a6 gk gw 0x8a29248a28a28a2 11 Wm))&&(a6 gh 32 32 9 E7)))&&(((((((a6 gh 32 32 9 E4)&&(a6 gh 32 32 9 E7))&&(a6 gh ix 0x228a3 9 Wn))&&(a6 c4 gw 0xa659248a28a38e3 14 Wo))&&((((a6 jl ix 0x24921 9 Wq)&&(a6 c4 il 0x289e39259a28e3 14 Ws))&&(a6 ia 2080 2145 11 Wu))&&(a6 ia 32 32 11 Wv)))&&((((a6 iv 32 33 10 Ww)&&(a6 iv 32 33 10 Wx))&&(a6 iv 32 33 10 E7))&&(a6 iv 32 33 10 Wy)))&&((((a6 iv gq 0x219628a4 10 Xa)&&(a6 iw gj 0x863963823 10 Xc))&&(a6 iw 32 33 10 Xd))&&(a6 io gr 0x8a18e2 9 Xe))))&&(((((((a6 iw 32 32 10 Xf)&&(a6 iw 32 33 10 E7))&&(a6 iw gf 0x238a2865923 10 Xh))&&(a6 ia 2080 2080 11 Xi))&&((((a6 jl gq yq 8 Xk)&&(a6 ir 32 33 9 Xl))&&(a6 ir ix 0x228a2 9 Xm))&&(a6 ir ix xt 9 Xn)))&&((((a6 ir ix 0x228e2 9 Xo)&&(a6 ia 32 32 11 Xq))&&(a6 ia 2080 2145 11 Xr))&&(a6 jl gq 0x208a18e3 8 Kg)))&&((((a6 jl gq 0x218a18e3 8 Kh)&&(a6 jl gr 0x8a18a3 8 Ki))&&(a6 jl gr 0x8a18e3 8 Kj))&&(a6 iq 32 33 9 Kk))))&&(((((((a6 iq ix 0x228a2 9 Kl)&&(a6 iq 32 33 9 Km))&&(a6 iq ix xt 9 Kn))&&(a6 ia gn 0x8639659628a3 11 Ko))&&((((a6 ia gw 0x9259658e28e28a3 11 Kp)&&(a6 ie 32 32 10 Kr))&&(a6 ie 32 32 10 Y7))&&(a6 ie gw rt 10 Ku)))&&((((a6 ie gw rt 10 Kv)&&(a6 ie il 0x218659228a38e4 10 Kw))&&(a6 jq 32 33 11 Kx))&&(a6 jq 32 34 11 Ky)))&&((((a6 jq 32 34 11 Ak)&&(a6 jq 32 33 11 Y7))&&(a6 jq gq 0x238e69a4 11 Kz))&&(a6 c4 gb um 14 Lb))))=true:=by decide +kernel
lemma f3:((((((((((a6 ke 0 0 8 d7)&&(a6 gp gq 0x24962862 10 Lf))&&(a6 ft 32 35 11 Lh))&&(a6 ft 32 32 11 E6))&&((((a6 ft 32 33 11 Li)&&(a6 ft gf 0x268a28e3925 11 Lj))&&(a6 gg 2080 2080 10 Lk))&&(a6 gg 32 33 10 E2)))&&((((a6 gg 32 33 10 E2)&&(a6 gg 32 33 10 Y8))&&(a6 gg 32 33 10 Y8))&&(a6 gg 32 33 10 E2)))&&((((a6 gg gq 0x218a2961 10 Ll)&&(a6 gg 32 33 10 Y9))&&(a6 gg 32 33 10 A0))&&(a6 gg 32 33 10 A0)))&&(((((((a6 gg 32 33 10 A0)&&(a6 gg il 0x238248629648e2 10 Lm))&&(a6 gg gf 0x248629648e2 10 Ln))&&(a6 jb gq yq 9 Lo))&&((((a6 gg 2080 2080 10 Lp)&&(a6 gg 32 32 10 K4))&&(a6 gg 32 32 10 Z0))&&(a6 gg 32 32 10 K3)))&&((((a6 gg gr 0x8628e4 10 Lq)&&(a6 gg gw 0x8e49228a29248e2 10 Lr))&&(a6 jb 32 33 9 Ls))&&(a6 jb 2080 2210 9 Lt)))&&((((a6 jb 2080 2210 9 Lu)&&(a6 jb 32 33 9 Lv))&&(a6 jb ix 0x22922 9 Lw))&&(a6 gp 32 32 9 Z1))))&&(((((((a6 gp 32 32 9 Z1)&&(a6 gp gq 0x228a2863 9 Ly))&&(a6 gp ix 0x22863 9 Lz))&&(a6 c4 ve vd 14 Ma))&&((((a6 gi gf 0x228a69a5964 11 Mb)&&(a6 gi 2080 2145 11 Mc))&&(a6 gi 2080 2145 11 Md))&&(a6 gi 32 32 11 Mg)))&&((((a6 gi 32 34 11 Mh)&&(a6 gi gf 0x21862965922 11 Ml))&&(a6 gi gw 0x9e18a19649a28e4 11 Mn))&&(a6 gi 32 34 11 E4)))&&((((a6 gi 32 33 11 Mo)&&(a6 gi 32 33 11 Z0))&&(a6 gi gf 0x239629a4965 11 Mp))&&(a6 im 32 33 12 Mr))))&&(((((((a6 im 32 32 12 Ms)&&(a6 im gf 0x248e29e69a2 12 Mt))&&(a6 ja gq 0x238a28a0 10 Mu))&&(a6 im 32 32 12 Mw))&&((((a6 im 32 33 12 Mx)&&(a6 im il 0x279229259659a6 12 My))&&(a6 gx 2080 2080 10 Ng))&&(a6 gx gj 0x824965861 10 Nh)))&&((((a6 gx gj 0x824965862 10 Ni)&&(a6 gx gn 0x8a1925960862 10 Nj))&&(a6 gx gf 0x21925960862 10 Nk))&&(a6 gx 2080 2080 10 Nl)))&&((((a6 gx gw 0x8a08e38618a4922 10 Nm)&&(a6 gx gf 0x208618a4922 10 Nn))&&(a6 c4 zz zy 14 Mz))&&(a6 gi 2080 2145 11 Nb))))=true:=by decide +kernel
lemma j5:((((((((a6 c4 0x820820820820820820 0x9a99e19a39249658a2 14 Nc)&&(a6 ib gj 0x8e48a28e2 10 Nd))&&((a6 c4 gj 0x9258e4924 14 No)&&(a6 ic 32 34 13 Np)))&&((a6 ic 32 33 13 Nr)&&(a6 ic 32 33 13 Nt)))&&((a6 ic 32 34 13 Nu)&&(a6 ic 32 34 13 Nv)))&&(((((a6 ie 32 33 10 E2)&&(a6 ie 32 33 10 Y9))&&((a6 ie gn 0x8e29659638e4 10 Ny)&&(a6 ie gn 0x8229659638e4 10 Nz)))&&((a6 ie gf 0x229659638e4 10 Oa)&&(a6 ic gb ur 13 Ob)))&&((a6 c4 yu yr 14 Oc)&&((a6 c4 gb uq 14 Od)&&(a6 gu 2080 2080 10 Oe)))))&&(((((a6 iq gq 0x238a38e2 9 Of)&&(a6 gu 32 32 10 Og))&&((a6 gu 32 34 10 Ac)&&(a6 gu gj 0x9a4861923 10 Oh)))&&((a6 c4 gb uo 14 Oi)&&(a6 gy 32 32 11 Oj)))&&((a6 gy 32 32 11 Ok)&&((a6 gy 32 32 11 Ol)&&(a6 gy 32 33 11 Om)))))&&(((((a6 gy gn 0x8a48619269a2 11 On)&&(a6 c4 gw 0x9e49229e4924924 14 Oo))&&((a6 ft 32 32 11 Oq)&&(a6 ft 2080 2210 11 Os)))&&((a6 ft 32 32 11 E6)&&(a6 ft 32 34 11 Ot)))&&((a6 ft gf 0x258638a28a5 11 Ov)&&((a6 ft xo xl 11 Ow)&&(a6 c4 ig ob 14 Ox)))))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma r6:(((((((a5 wr 131584 42949707776 255 0 0 4 [] d7 dh)&&(a5 it sn xh jh 0 0 6 [] d7 dh))&&(a5 ug 2147500034 4294975492 511 0 0 4 [] d7 dh))&&(a5 rr 2150646592 13959475328 fs gr 0x8a28a2 9 [] aZ dr))&&((((a5 aa6 2097154 565256 255 0 0 4 [] d7 di)&&(a5 mf 2147615232 42949716096 ru 0 0 7 [] d7 eb))&&(a5 jn yf wn gv 32 32 8 [fg] F7 en))&&(a5 jn yf wn gv 32 32 8 [fg,fe] F7 fa)))&&((((a5 uj 147746 10372 jh 0 0 6 [] d7 dm)&&(a5 149796 147744 2052 255 0 0 4 [] d7 dm))&&(a5 nd 5259280 65540 255 0 0 4 [] d7 dl))&&(a5 pf 6291474 524296 255 0 0 4 [] d7 dj)))&&((((a5 lw vr 67588 ru 32 34 7 [] bD el)&&(a5 tr 9437504 264192 255 0 0 4 [] d7 di))&&(a5 pf 6291474 524296 255 0 0 4 [] d7 di))&&(a5 ii sl wv jh 0 0 6 [] d7 dh)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma t9:(((((a5 vn 148224 34816 255 0 0 4 [] d7 dh)&&((a5 lc 10617408 aa5 jh 0 0 5 [] d7 b9)&&(a5 ml 11682624 aa5 jv 32 33 7 [] Cc dg)))&&((((a5 vq 147808 6149 jh 0 0 5 [] d7 b9)&&(a5 jk ti 301069 fs gq 0x238628a2 9 [] bF dg))&&(a5 aa7 18192 98316 jh 0 0 5 [] d7 dg))&&(a5 jc rx ol gv 32 33 7 [] bG dg)))&&((((a5 xj 2147484690 17179869312 255 0 0 4 [] d7 dp)&&(a5 sr 17682 73860 jh 0 0 5 [] d7 b9))&&(a5 jj ye 21475434500 iz gr 0x8a18e3 8 [] Qn ds))&&(a5 lp 12715072 333824 jh 32 33 6 [] Qo ds)))&&((((a5 ml 11682624 aa5 jv 32 32 6 [] Cc b9)&&(a5 gh kl lg fs gr 0x8a18a2 9 [] Qp eh))&&(a5 gh kl lg fs 32 32 9 [fe] E4 el))&&(a5 mo 10486304 2056 255 0 0 4 [] d7 dj)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma F9:(((((a5 ir tj xy fs gq 0x238a2922 9 [] Qq dj)&&(a5 s5 2751463458 38688260100 jh 0 0 7 [] d7 et))&&((a5 gh kl lg fs 32 33 9 [fg,ff,fe] Qr ep)&&(a5 zv 16706 12421 jh 0 0 5 [] d7 b9)))&&((a5 ii sl wv jh 0 0 5 [] d7 b9)&&(a5 tf 2348826624 12918497280 jh 0 0 5 [] d7 b9)))&&((a5 nt 2147631394 38654716036 iz ix 0x21861 7 [] Qs b9)&&(a5 gg ju lk fx gf 0x258628a3866 11 [] Qu ee)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma r7:(((((((a5 lf yg we iz 2080 2147 8 [] Qv fc)&&(a5 oo 149298 108684 jm gr 0x862865 10 [] Qw dx))&&(a5 jk ti 301069 fs gr 0x8e28a2 10 [] Qx ek))&&(a5 lv 149296 vt gv gq 0x208a1863 8 [] Qy ed))&&((((a5 og 10617344 34816 255 0 0 4 [] d7 dh)&&(a5 jp zl ud gv ix 0x218e1 8 [] Ra dg))&&(a5 zm 603980128 16779269 jh 0 0 5 [] d7 b9))&&(a5 jp zl ud gv 32 33 7 [] Rc dh)))&&((((a5 145600 131136 14464 255 0 0 4 [] d7 dn)&&(a5 vs 131170 14465 jh 32 33 6 [] Rd dn))&&(a5 oo 149298 108684 jm gr 0x8a1822 9 [] Re ew))&&(a5 oo 149298 108684 jm 2080 2082 9 [fg] Rf dg)))&&((((a5 ip pv os fl 32 32 10 [] E5 dj)&&(a5 ip pv os fl 2080 2145 10 [63] Rg dr))&&(a5 ip pv os fl 32 32 10 [63,fq] E5 dg))&&(a5 fz km jw fy gq yp 9 [] Ri dx)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma r8:(((((((a5 ri 2147615794 51539683456 iz 32 32 8 [] K2 dt)&&(a5 fz km jw fy gq yp 9 [fe] Rj dt))&&(a5 fz km jw fy gr 0x9238a1 9 [ff,fe] Rk ef))&&(a5 it sn xh jh 0 0 7 [] d7 dy))&&((((a5 lf yg we iz 32 32 8 [] Ac dy)&&(a5 fz km jw fy gr 0x8238a2 9 [fg,ff,fe] Rl dy))&&(a5 fz km jw fy ix xt 9 [fg,fo,ff,fe] Rm dh))&&(a5 gp lm la fs 32 32 9 [] A0 dx)))&&((((a5 gp lm la fs 32 32 9 [] Rn dr)&&(a5 gp lm la fs 32 32 9 [fh,fe] A0 dy))&&(a5 gp lm la fs gn 0x9219219228e3 9 [fo,fh,fe] Ro ef))&&(a5 gp lm la fs gj 0x9219228e3 9 [fg,fo,fh,fe] Rp dh)))&&((((a5 ip pv os fl 2080 2080 10 [63,4032,fq] Rq dh)&&(a5 tz 140509200 285474825 jh 0 0 4 [] d7 b9))&&(a5 oe 10617408 833664 gv 2080 2144 6 [] Rr b9))&&(a5 fz km jw fy 32 32 9 [] Rs dj)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma r9:(((((((a5 fz km jw fy 32 32 9 [63] Rt en)&&(a5 fz km jw fy 32 33 9 [63,fq] K2 ek))&&(a5 ke vr wf iz 32 32 8 [] Ad dx))&&(a5 fz km jw fy 32 32 9 [63,4032,fq] Ru dx))&&((((a5 lw vr 67588 ru 0 0 5 [] d7 b9)&&(a5 ke vr wf iz 32 32 6 [] Rv b9))&&(a5 ox 2158100992 42950240384 gv 32 33 7 [] Ae di))&&(a5 ma yc wc fy gr 0x8628a0 9 [] Rx dq)))&&((((a5 fz km jw fy gq 0x218a4920 9 [] Ry dp)&&(a5 fz km jw fy 32 32 9 [] Rz dr))&&(a5 jo yh xd fs 2080 2144 8 [] Sb dr))&&(a5 jo yh xd fs 2080 2208 8 [fq] Sc b9)))&&((((a5 kf sl 47244681228 gv 32 32 7 [] Sd dh)&&(a5 ip pv os fl gf 0x238618a4823 10 [63,4032,fv,fq] Se dq))&&(a5 ip pv os fl gq 0x218a4823 10 [63,4032,fv,fq,fh] Sf b9))&&(a5 mx 148258 43148 iz 32 35 8 [] Sg eb)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma s3:(((((((a5 gu mh li fl 32 33 10 [] Af ey)&&(a5 gu mh li fl 32 33 10 [fq] Af em))&&(a5 jc rx ol gv 2080 2208 7 [] Sh dl))&&(a5 108186 1554 106632 jh 0 0 5 [] d7 dt))&&((((a5 ta 2147485202 25769910408 gv 32 33 7 [] Si dt)&&(a5 gu mh li fl il 0x209228e28a4964 10 [fr,fq] Sk dt))&&(a5 kp 208683024 ol gv 2080 2275 8 [] Sl ds))&&(a5 gu mh li fl gn 0x9218e28a4964 10 [fv,fr,fq] Sm ed)))&&((((a5 ft jg iy fk 32 35 11 [] So ec)&&(a5 ft jg iy fk 32 35 11 [fj] F7 ef))&&(a5 ft jg iy fk 32 35 11 [fj,fg] K2 dt))&&(a5 ft jg iy fk 32 35 11 [fj,fg,ff] F7 eb)))&&((((a5 48330365805 ti 48318683149 fl 32 32 10 [] K3 dg)&&(a5 ft jg iy fk 32 32 11 [fj,fg,fh,ff] E6 dx))&&(a5 th 2149581376 9664508032 jv 32 32 7 [] Sp dr))&&(a5 ib pu oz gm 0 0 8 [] d7 dp)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma s9:(((((((a5 ib pu oz gm 32 32 8 [fg] Sq dk)&&(a5 2275 98 2177 511 0 0 4 [] d7 dn))&&(a5 ib pu oz gm gj 0x8e08a18a2 8 [fg,fe] Sr dg))&&(a5 ib pu oz gm gj 0x8608a18a2 8 [4032,fg,fe] Ss dr))&&((((a5 40349204517 603979808 39745224709 ru 0 0 3 [] d7 b9)&&(a5 ft jg iy fk 32 35 11 [fj] Sw et))&&(a5 ft jg iy fk 32 35 11 [fj,fg] Sx em))&&(a5 kz 2160198720 52614215808 gm gj 0x861924922 9 [] Sy ds)))&&((((a5 ft jg iy fk 32 33 11 [fj,fg,ff] Sz ez)&&(a5 ft jg iy fk 32 32 11 [fj,fg,fh,ff] E6 ev))&&(a5 xk 2150645760 13959475200 jv 32 32 6 [] Ta di))&&(a5 sy 2159166272 48319215744 fl gq 0x208a38e3 9 [] Tb b9)))&&((((a5 gz ry vl gm gj xm 8 [] Ag dl)&&(a5 gz ry vl gm gj xm 8 [ff] Ag dk))&&(a5 gz ry vl gm gf 0x217e18a28a2 8 [ff,fe] Td dm))&&(a5 gz ry vl gm gj xn 8 [fo,ff,fe] Te dp)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma C6:(((((a5 gz ry vl gm gq 0x218a28a2 8 [fg,fo,ff,fe] Tf b9)&&(a5 ks 11681826 565260 gv 32 32 6 [] Tg b9))&&((a5 65431388220 738345008 64693043212 fs 2080 2144 7 [] Th b9)&&(a5 1235 1106 129 255 0 0 4 [] d7 dn)))&&((a5 kr 14812784 366601 fs 2080 2210 8 [] Ti ec)&&(a5 tw 4195410 864385 gv 0 0 6 [] d7 dh)))&&((a5 mr zj 268535808 jv 2080 2210 7 [] Tk ds)&&((a5 jk ti 301069 fs ix 0x238e0 8 [] Tl dv)&&(a5 jk ti 301069 fs ix 0x238e1 8 [fh] Tm di))))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma t0:(((((((a5 tw 4195410 864385 gv 0 0 7 [] d7 dt)&&(a5 16240701 15876144 aa4 jm 32 32 8 [] Ah du))&&(a5 py 7358288 aa4 fs 32 32 8 [] Ah du))&&(a5 ik pw uh gc gn 0x861864865961 10 [63] Tn du))&&((((a5 ik pw uh gc 2080 2081 10 [] To dg)&&(a5 py 7358288 aa4 fs 32 32 7 [] Tq dn))&&(a5 fw je jf fk gr 0x823962 11 [fr] Tt dn))&&(a5 fw je jf fk 32 33 11 [fj] Tv dv)))&&((((a5 fw je jf fk 32 35 11 [fm,fj] Tw ez)&&(a5 ni zg zw fl 32 32 10 [] Ty eb))&&(a5 fw je jf fk 32 32 11 [fm,fr,fj] Tz eb))&&(a5 32212377630 sn 30064877580 jv 32 32 7 [] Ua dt)))&&((((a5 fw je jf fk 32 34 11 [63,fv,fm,fr,fj] Ai ex)&&(a5 rd 147504 vw jv 0 0 6 [] d7 dh))&&(a5 fw je jf fk 32 35 11 [] Ud eu))&&(a5 uy 13780272 67588 L2 2080 2210 7 [] Ue ds)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma q1:(((((((a5 fw je jf fk 32 32 11 [fr] Ug dz)&&(a5 fw je jf fk 32 35 11 [fm,fr] Ad dy))&&(a5 fw je jf fk 32 33 11 [fv,fm,fr] K3 es))&&(a5 30534649628 rx 30333304844 jm 32 33 8 [] Aj em))&&((((a5 jc rx ol gv 32 32 7 [] Aj dj)&&(a5 fw je jf fk gj 0x8a38a28a6 11 [4032,fv,fm,fr] Uh ep))&&(a5 jc rx ol gv 32 32 6 [] Vb b9))&&(a5 kc zh uc gm gn 0x8618618a28a2 8 [] Ui b9)))&&((((a5 ja pl ub iu 32 33 9 [] Uj dy)&&(a5 ja pl ub iu 32 33 9 [fv] Uk eu))&&(a5 469878528 201344768 268533760 ru 0 0 4 [] d7 es))&&(a5 uk 754073648 ol mv 32 32 9 [] Ak ds)))&&((((a5 fw je jf fk gn 0x8639628a39a6 11 [fj,fo,fh] Uo ds)&&(a5 fw je jf fk gn 0x8a39628a39a6 11 [fm,fj,fo,fh] Up ed))&&(a5 fw je jf fk 2080 2209 11 [fj,fo,fh,ff] Us dk))&&(a5 yy 685770288 268437512 L2 2080 2210 7 [] Oy ds)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma q2:(((((((a5 gy ms mu fl 32 32 10 [fj] Al ds)&&(a5 gy ms mu fl 2080 2081 10 [] Uv dk))&&(a5 gy ms mu fl 32 32 10 [fj,ff,fe] Al dv))&&(a5 yx 685899824 268533768 jv 0 0 5 [] d7 di))&&((((a5 fw je jf fk 32 32 11 [fj,fo,fh,ff,fe] Ux di)&&(a5 fw je jf fk 32 32 11 [fm,fj,fo,fh,ff,fe] Uy dg))&&(a5 fw je jf fk gr 0x8a28a4 11 [4032,fm,fj,fo,fh,ff,fe] Uz dj))&&(a5 ik pw uh gc gf 0x1f8649228a0 9 [] Vc dv)))&&((((a5 ik pw uh gc gj 0x8649228a0 9 [fm] Vd dq)&&(a5 ik pw uh gc ix 0x228a0 9 [fh] Ve b9))&&(a5 mq zk zu fy 2080 2081 8 [] Vh dh))&&(a5 yi 738346802 302098572 fl gj 0x8628e38a3 10 [] Vi dp)))&&((((a5 jt uw aa3 gc 32 32 10 [] E5 eg)&&(a5 212211 132210 80001 iz gr 0x8638e3 8 [] Vj ea))&&(a5 16506942 15876146 630796 mw 32 32 9 [] Vk ej))&&(a5 jt uw aa3 gc 32 32 10 [63] Vl ej)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma q3:(((((((a5 gh kl lg fs 32 32 9 [] E4 ey)&&(a5 jt uw aa3 gc 32 32 10 [63,fm] K4 ef))&&(a5 jt uw aa3 gc 32 32 10 [63,fv,fm] E5 ew))&&(a5 gk ku kv fk 2080 2080 11 [] Vn dp))&&((((a5 gk ku kv fk 2080 2146 11 [fg] Vo dk)&&(a5 gz ry vl gm gj 0x9218a2920 9 [] Vp dz))&&(a5 gz ry vl gm gr 0x8a2920 9 [fm] Vq dm))&&(a5 gk ku kv fk 2080 2209 11 [fg,fe] Vr dm)))&&((((a5 yw 685899826 302620680 fs 32 32 8 [] Vs dt)&&(a5 gk ku kv fk 32 32 11 [fg,fo,fe] Vu dt))&&(a5 gk ku kv fk 32 34 11 [fv,fg,fo,fe] Ai ed))&&(a5 gk ku kv fk 32 33 11 [4032,fv,fg,fo,fe] Vv ds)))&&((((a5 jy zi zr fl ix 0x20822 9 [] Vw dh)&&(a5 jy zi zr fl 2080 2082 9 [fv] Vx b9))&&(a5 io pt ov fy gj xn 8 [] Vy dh))&&(a5 io pt ov fy gj 0x8618a2862 8 [fv] Vz dj)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma q4:(((((((a5 io pt ov fy gn 0x8618628a2862 8 [63,fv] Wa di)&&(a5 io pt ov fy gj 0x8a18618a2 8 [63,fv,fm] Wb dr))&&(a5 io pt ov fy gj 0x8618a28a2 8 [63,fv,fm,fq] Wc b9))&&(a5 mq zk zu fy ix 0x218a0 9 [] We dg))&&((((a5 gk ku kv fk 2080 2145 11 [fg,fo,ff,fe] Wf dq)&&(a5 gk ku kv fk 32 33 11 [fg,fo,fh,ff,fe] K4 dj))&&(a5 ir tj xy fs gq 0x208618a2 8 [] Wg b9))&&(a5 nh zf zt gc gr 0x862860 9 [] Wh dk)))&&((((a5 nh zf zt gc gr 0x8a28a0 9 [fe] Wi b9)&&(a5 gk ku kv fk 32 34 11 [63,fm,fg,fo,fh,ff,fe] Wk dg))&&(a5 gh kl lg fs 32 32 9 [] E7 dx))&&(a5 gh kl lg fs 32 32 9 [fe] E4 dt)))&&((((a5 gh kl lg fs 32 32 9 [fg,ff,fe] E7 dy)&&(a5 xe 2287992850 27163209737 oa 32 32 10 [] Wr dt))&&(a5 ts 671221360 285317129 fy 32 32 10 [] Wt ev))&&(a5 ia oj nl ga 2080 2145 11 [] Wu dp)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma q5:(((((((a5 ia oj nl ga 32 32 11 [fg] Wv dl)&&(a5 iv si rb fl 32 33 10 [] Ww ev))&&(a5 iv si rb fl 32 33 10 [fr] Wx en))&&(a5 iv si rb fl 32 33 10 [] E7 dx))&&((((a5 iv si rb fl 32 33 10 [fv,fr,fq] Wy eh)&&(a5 nm ya vz fs 2080 2211 8 [] Wz dk))&&(a5 rg 2162294834 60130172936 fy 2080 2272 8 [] Xb dj))&&(a5 iw sk rc fx 32 33 10 [63] Xd en)))&&((((a5 io pt ov fy gr 0x8a18e2 9 [] Xe ee)&&(a5 iw sk rc fx 32 32 10 [63,fq] Xf ee))&&(a5 iw sk rc fx 32 33 10 [63,fm,fq] E7 dx))&&(a5 vv 14827568 vw jm 0 0 6 [] d7 dk)))&&((((a5 ia oj nl ga 2080 2080 11 [fg,ff] Xi dk)&&(a5 nm ya vz fs 2080 2209 8 [] Xj dq))&&(a5 jl uv xu fy gq yq 8 [] Xk dh))&&(a5 ir tj xy fs 32 33 9 [] Xl ek)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma q6:(((((((a5 ir tj xy fs ix 0x228a2 9 [fe] Xm es)&&(a5 ir tj xy fs ix xt 9 [fo,fe] Xn ew))&&(a5 ia oj nl ga 32 32 11 [fg,ff,fe] Xq dq))&&(a5 ia oj nl ga 2080 2145 11 [fg,fh,ff,fe] Xr dm))&&((((a5 jl uv xu fy gq 0x208a18e3 8 [] Kg ds)&&(a5 jl uv xu fy gq 0x218a18e3 8 [ff] Kh dz))&&(a5 jl uv xu fy gr 0x8a18a3 8 [fo,ff] Ki du))&&(a5 jl uv xu fy gr 0x8a18e3 8 [fj,fo,ff] Kj di)))&&((((a5 iq sj ro gm 32 33 9 [] Kk eg)&&(a5 iq sj ro gm ix 0x228a2 9 [fg] Kl er))&&(a5 iq sj ro gm 32 33 9 [fg,fh] Km el))&&(a5 ia oj nl ga gn 0x8639659628a3 11 [fg,fo,fh,ff,fe] Ko dw)))&&((((a5 ie oc sf fl 32 32 10 [] Kr ds)&&(a5 ie oc sf fl 32 32 10 [fm] Y7 dt))&&(a5 aa2 6293074 786569 gv 2080 2208 7 [] Ks dj))&&(a5 uz 12715122 866433 fy gj 0x862924862 9 [] Kt dg)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma q7:(((((((a5 ie oc sf fl gw rt 10 [fv,fm] Ku el)&&(a5 ie oc sf fl gw rt 10 [63,fv,fm] Kv ed))&&(a5 jq ue ua ga 32 33 11 [] Kx em))&&(a5 jq ue ua ga 32 34 11 [fr] Ky ed))&&((((a5 jq ue ua ga 32 34 11 [4032,fr] Ak ds)&&(a5 jq ue ua ga 32 33 11 [4032,fm,fr] Y7 dt))&&(a5 tb 2152744256 22549442688 fs 2080 2211 8 [] La ds))&&(a5 ss 2833383424 60432162816 fs 32 34 8 [] Ae ee)))&&((((a5 wm 2159166242 47245207692 fx 32 32 11 [] Le dv)&&(a5 ft jg iy fk 32 35 11 [fj] Lh ej))&&(a5 ft jg iy fk 32 32 11 [fj,fg,ff] E6 ee))&&(a5 ft jg iy fk 32 33 11 [fj,fg,ff,fe] Li dv)))&&((((a5 gg ju lk fx 2080 2080 10 [] Lk dj)&&(a5 gg ju lk fx 32 33 10 [63] E2 ej))&&(a5 gg ju lk fx 32 33 10 [63,fg] E2 du))&&(a5 gg ju lk fx 32 33 10 [63,fj,fg] Y8 ee)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma q8:(((((((a5 gg ju lk fx 32 33 10 [63,fj,fg,fe] Y8 dv)&&(a5 gg ju lk fx 32 33 10 [63,fj,fg,fh,fe] E2 dz))&&(a5 gg ju lk fx 32 33 10 [63,fm] Y9 ec))&&(a5 gg ju lk fx 32 33 10 [63,fm,fj] A0 dx))&&((((a5 gg ju lk fx 32 33 10 [63,fm,fj,fe] A0 eb)&&(a5 gg ju lk fx 32 33 10 [63,fm,fj,fh,fe] A0 dy))&&(a5 gg ju lk fx il 0x238248629648e2 10 [63,fm,fj,fo,fh,fe] Lm ef))&&(a5 jb tm xv fs gq yq 9 [] Lo dg)))&&((((a5 gg ju lk fx 2080 2080 10 [63,fv,fm] Lp dg)&&(a5 gg ju lk fx 32 32 10 [63,4032,fv,fm] K4 dq))&&(a5 gg ju lk fx 32 32 10 [63,4032,fv,fm,fh] Z0 dp))&&(a5 gg ju lk fx 32 32 10 [63,4032,fv,fm,fg,fh] K3 dk)))&&((((a5 jb tm xv fs 32 33 9 [] Ls er)&&(a5 jb tm xv fs 2080 2210 9 [fh] Lt ea))&&(a5 jb tm xv fs 2080 2210 9 [fj,fh] Lu eh))&&(a5 jb tm xv fs 32 33 9 [fj,fh,fe] Lv eg)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma q9:(((((((a5 gp lm la fs 32 32 9 [] Z1 eh)&&(a5 41439725990 2751463714 38688262276 iz 32 32 8 [] Lx et))&&(a5 gp lm la fs 32 32 9 [fh,fe] Z1 ep))&&(a5 gp lm la fs gq 0x228a2863 9 [fo,fh,fe] Ly eg))&&((((a5 gi kq kg gl 2080 2145 11 [] Mc dj)&&(a5 gi kq kg gl 2080 2145 11 [] Md dr))&&(a5 nv yd wz iu 32 32 10 [] Mf du))&&(a5 gi kq kg gl 32 32 11 [63,fq] Mg du)))&&((((a5 gi kq kg gl 32 34 11 [63,fm,fq] Mh ei)&&(a5 pn zx zq gc ix 0x258a0 9 [fj] Mk dh))&&(a5 aa1 7358290 897165 fx gq 0x218e38a1 9 [] Mm dn))&&(a5 gi kq kg gl 32 34 11 [fj,fh] E4 ds)))&&((((a5 gi kq kg gl 32 33 11 [fj,fh,ff] Mo dz)&&(a5 gi kq kg gl 32 33 11 [fj,fo,fh,ff] Z0 ej))&&(a5 kd xz vy fl gf 0x259658a2922 10 [] Mq ds))&&(a5 im pp oq fu 32 33 12 [] Mr eu)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma r0:(((((((a5 im pp oq fu 32 32 12 [fr] Ms fd)&&(a5 ja pl ub iu gq 0x238a28a0 10 [] Mu dg))&&(a5 vu pl 65783830528 ga 32 32 11 [] Mv dg))&&(a5 im pp oq fu 32 32 12 [fm,fr,fq] Mw es))&&((((a5 im pp oq fu 32 33 12 [4032,fm,fr,fq] Mx dy)&&(a5 gx ng md fl 2080 2080 10 [] Ng dp))&&(a5 gx ng md fl gj 0x824965861 10 [fg] Nh ds))&&(a5 gx ng md fl gj 0x824965862 10 [fm,fg] Ni dl)))&&((((a5 gx ng md fl gn 0x8a1925960862 10 [fg,ff] Nj ee)&&(a5 gx ng md fl gf 0x21925960862 10 [fm,fg,ff] Nk dk))&&(a5 gx ng md fl 2080 2080 10 [fg,ff,fe] Nl dm))&&(a5 gx ng md fl gw 0x8a08e38618a4922 10 [fg,fo,ff,fe] Nm di)))&&((((a5 gx ng md fl gf 0x208618a4922 10 [fm,fg,fo,ff,fe] Nn b9)&&(a5 lh 2885828642 47278235660 fy gr 0x9228a3 10 [] Na et))&&(a5 gi kq kg gl 2080 2145 11 [] Nb dm))&&(a5 ww 2158100480 35434311680 0xfffffff 0 0 6 [] d7 eo)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma r3:(((((((a5 ic mi lz fu 32 34 13 [] Np ea)&&(a5 wg 2160198770 52614215809 fl 32 32 11 [] Nq eo))&&(a5 ic mi lz fu 32 33 13 [63] Nr eo))&&(a5 wl 2159018850 48319170701 fl 32 32 11 [] Ns du))&&((((a5 ic mi lz fu 32 33 13 [63,fq] Nt du)&&(a5 ic mi lz fu 32 34 13 [63,fm,fq] Nu ei))&&(a5 ic mi lz fu 32 34 13 [63,4032,fm,fq] Nv ec))&&(a5 mb kl wd fl gf 0x218a28a191f 9 [] Nw dh)))&&((((a5 ie oc sf fl 32 33 10 [] E2 du)&&(a5 ie oc sf fl 32 33 10 [fm] Y9 ec))&&(a5 ie oc sf fl gn 0x8e29659638e4 10 [fv,fm] Ny ei))&&(a5 ie oc sf fl gn 0x8229659638e4 10 [4032,fv,fm] Nz ea)))&&((((a5 gu mh li fl 2080 2080 10 [] Oe dp)&&(a5 gu mh li fl 32 32 10 [fg,ff] Og eb))&&(a5 gu mh li fl 32 34 10 [fg,fh,ff] Ac dy))&&(a5 gy ms mu fl 32 32 11 [] Oj ei)))=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma B7:(((((a5 gy ms mu fl 32 32 11 [fj] Ok ed)&&(a5 gy ms mu fl 32 32 11 [fj,ff] Ol ek))&&((a5 gy ms mu fl 32 33 11 [fj,ff,fe] Om ex)&&(a5 ul 685901376 319666304 fl gr 0x8228a2 10 [] Op dg)))&&((a5 ft jg iy fk 32 32 11 [fj,fh,ff] Oq dk)&&(a5 ft jg iy fk 2080 2210 11 [fj,fh,ff,fe] Os dp)))&&((a5 ft jg iy fk 32 32 11 [fm,fj,fg,fh,ff,fe] E6 dg)&&((a5 ft jg iy fk 32 34 11 [4032,fm,fj,fg,fh,ff,fe] Ot dr)&&(a5 tq zj 302622848 fy 2080 2080 7 [] Ou b9))))=true:=by decide +kernel
lemma i1:V wr dh 4:=c8 (O (G (G j8))) Z (G (G r6))
lemma p5:V it dh 6:=c8 (N (G (G j8))) Z (F (G r6))
lemma U7:V xr dj 6:=a3 (a4 0x2411c21840cd24e01055f4e04a2) p5
lemma bQ:V mm dr 6:=a3 (a4 0x7807c1843) U7
lemma Hv:V kk dr 6:=a3 (a4 0x2011c224480d7ce8503e2) p5
lemma Hw:V ug dh 4:=c8 (O (F (G j8))) Z (H (G r6))
lemma N0:V ko dr 6:=a3 (a4 0x5014c254480d7ce8503e2) p5
lemma Hg:V rr dr 9:=c8 (N (F (G j8))) (E bQ (E Hv (E (a3 (a4 0x2011c218480d7ce790322) p5) (E N0 Z)))) (I (G r6))
lemma Cd:V sh dj 9:=a3 (a4 0x1e05f0a00e1) Hg
lemma bH:V s7 dp 9:=a3 (a4 0x3407c14c264338680750868940c88d58e70f7128535546d5) Cd
lemma Hh:V 32715696000 dp 9:=a3 (a4 0x1d3214255296) bH
lemma H9:V vo dg 6:=a3 (a4 0x1410c21442cd24e1d045f3e02e2) p5
lemma Hi:V aa6 di 4:=c8 (O (H (G j8))) Z (G (F r6))
set_option maxHeartbeats 0 in
lemma q7F:a5 me 2147615266 42949716104 gv 2080 2145 8 [] bA dg=true:=by decide +kernel
lemma Ce:V np dr 8:=a3 (a4 0x5814c35c58877c98cb40d40f29f8a1) (c8 (N (H (G j8))) (E H9 (E (a3 (a4 0xc21441cd24e2d08608e2) p5) Z)) q7F)
lemma bI:V 45108169344 dr 6:=a3 (a4 0x8c07c18435c64c75492d2) U7
lemma Hj:V ou dp 8:=a3 (a4 0x88740b8cd813216397) Ce
lemma I0:V mf eb 7:=c8 (O (I (G j8))) Z (F (F r6))
set_option maxHeartbeats 0 in
lemma q7G:a5 jn yf wn gv 32 33 8 [fg,fh,fe] bB dr=true:=by decide +kernel
lemma Cf:V jn dr 8:=g1 (b5 fg (N (H (G (G Y)))) (l8 [] (a8 (O (G (G (G Y)))) (a3 (a4 0x24a3d0862) Hj))) (b4 (O (I (G (G Y)))) (b5 fe (N (F (G (G Y)))) (b3 (a7 (O (G (G a9))) (G (G (G f0)))) (E (a3 (a4 0x3c744934b84d8cf7d1) I0) Z) (H (F r6))) (b4 (O (H (G (G Y)))) (b5 fh (N (G (G (G Y)))) (b3 (a7 (O (G (G a9))) (F (G (G f0)))) (E (a3 (a4 0x2c78cd84f7d1) I0) Z) (I (F r6))) (b4 (O (F (G (G Y)))) (b3 (a7 (O (G (G a9))) (H (G (G f0)))) (E Hv Z) q7G)))))))
lemma Hk:V wh dr 8:=a3 (a4 0x4c75885c948b4cd28e48f1918a08e17a3) Cf
lemma Hl:V rf dr 8:=a3 (a4 yn) Hk
set_option maxHeartbeats 0 in
lemma q7H:a5 kd xz vy fl gf 0x228a29248a1 11 [] bC dr=true:=by decide +kernel
lemma N1:V kd dr 11:=c8 (N (I (G j8))) (E (a3 (a4 0x8c75c874944a88d58e70f85955a4e0) Hh) (E Ce (E (a3 (a4 0x64d6ce70f5545958608a1) N0) (E bI (E Hl (E (a3 (a4 0x64d710751) Ce) (E (a3 (a4 yo) Ce) Z))))))) q7H
lemma U1:V uj dm 6:=c8 (O (G (F j8))) Z (G (H r6))
lemma Cg:V so dg 6:=a3 (a4 0x4412c230718800b40d28e111) U1
lemma Hm:V 149796 dm 4:=c8 (N (G (F j8))) Z (F (H r6))
lemma u0:V nd dl 4:=c8 (O (F (F j8))) Z (H (H r6))
lemma G0:V xw dl 4:=a3 (a4 0x214296) u0
lemma U2:V pf dj 4:=c8 (N (F (F j8))) Z (I (H r6))
lemma Ch:V 3380 dg 4:=a3 (a4 0x2012c3284093155296) U2
lemma bJ:V 3185 dg 4:=a3 (a4 0x1812c3284013155296) U2
lemma bK:V lw el 7:=c8 (O (H (F j8))) (E (a8 (N (G (F (G Y)))) G0) Z) (G (I r6))
lemma Hn:V lw dx 7:=a3 (a4 0x40244438544838a40b) bK
lemma bM:V lw ed 7:=a3 (a4 0x14438844a40b) Hn
set_option maxHeartbeats 0 in
lemma q7I:a5 nf 148848 71685 gv gj 0x921924922 9 [] bE ed=true:=by decide +kernel
lemma Ho:V nf ed 9:=c8 (N (H (F j8))) (E (a8 (O (F (F (G Y)))) Cg) (E (a8 (N (F (F (G Y)))) G0) (E (a8 (O (F (F (G Y)))) Ch) (E (a8 (O (F (F (G Y)))) bJ) (E bM (E (a3 (a4 0x288445384402) Ch) Z)))))) q7I
lemma bN:V pe el 9:=a3 (a4 St) Ho
lemma bO:V jp ev 9:=a3 (a4 0x4412c27443c72486ca0cb40d6ce710751) bN
lemma C7:V tr di 4:=c8 (O (I (F j8))) Z (F (I r6))
lemma Hp:V pf di 4:=c8 (N (I (F j8))) Z (H (I r6))
lemma B0:V ii dh 6:=c8 (O (G (H j8))) Z (I (I r6))
lemma Hq:V 45801799722 dw 6:=a3 (a4 0xc264d6ce751860) B0
lemma U3:V 27924103194 di 6:=a3 (a4 0x1054d955b59d8a3) Hq
lemma I1:V va dj 6:=a3 (a4 0x5414c35c415625f1e12e2) U3
lemma U4:V ui dg 6:=a3 (a4 0x2412c32052c720908b3d3455397) I1
lemma Hr:V 9701733 dg 6:=a3 (a4 0x1412c25c500718848b48d18e511) U1
lemma Hs:V sc dg 6:=a3 (a4 0x1812c32450074935d5) I1
lemma I2:V vn dh 4:=c8 (N (G (H j8))) Z (O (G t9))
lemma v0:c9 lc 5:=n2 (O (F (H j8))) Z (O (N (G t9)))
lemma Ci:V ml dg 7:=c8 (N (F (H j8))) (E (X 4093 v0) Z) (N (N (G t9)))
lemma R9:c9 vq 5:=n2 (O (H (H j8))) Z (G (F t9))
lemma N2:V jk dg 9:=c8 (a7 (N (G (G a9))) (I (G (G f0)))) (E U4 (E Hr (E Hs (E Ci (E (X 4093 R9) Z))))) (F (F t9))
lemma Ht:V jk dk 9:=a3 (a4 0x4823031855c844954e) N2
lemma U5:V aa7 dg 5:=c8 (N (H (H j8))) Z (H (F t9))
lemma bP:V jc dg 7:=c8 (a7 (O (F (G a9))) (G (F (G f0)))) (E U5 Z) (I (F t9))
lemma Hu:V ln dk 7:=a3 (a4 0x70240374844914a6ce) bP
lemma Cj:V vk dk 7:=a3 (a4 ym) Hu
lemma Aq:V ks dk 7:=a3 (a4 0x4d951a55b5dd) Cj
lemma H0:V ly dm 6:=a3 (a4 0x10534738840b4cd50e591) U1
lemma Fl:V xj dp 4:=c8 (O (I (H j8))) Z (G (H t9))
lemma Q6:V rq di 4:=a3 (a4 0x7c988b4cf591361423) i1
lemma E8:V nr di 6:=a3 (a4 0x834d951b5dd821) Hq
lemma Ar:V te di 6:=a3 (a4 0x1055978a3) E8
lemma x8:c9 sr 5:=n2 (N (I (H j8))) Z (F (H t9))
lemma C4:c9 ly 5:=d4 (a3 (a4 0x4c750858a) (b7 x8))
lemma A3:V jj ds 8:=c8 (O (G (I j8))) (E (a8 (N (H (F (G Y)))) u0) (E (a8 (O (I (F (G Y)))) Q6) (E (a8 (O (I (F (G Y)))) Ar) (E (X 3063 C4) Z)))) (H (H t9))
lemma Xs:V rz ee 8:=a3 (a4 0x2410c25441cd24e4d02d31545d619f0204a2) A3
lemma Fm:V mx dy 8:=a3 (a4 0x1412c24440cd24e3d02d321425615f1e00e2) A3
lemma Xt:V pd ee 8:=a3 (a4 0x1812c21c320500718948d5ce4cf511) Fm
lemma t8:V jx dl 4:=a3 (a4 0x2c228444e5d4) u0
lemma Fn:V lp ds 6:=c8 (N (G (I j8))) (E (a8 (N (H (F (G Y)))) t8) Z) (I (H t9))
lemma As:V kp di 7:=a3 (a4 xp) bP
lemma Fo:V wi dj 7:=a3 (a4 0x8c28837c444e40f3501547d50565da05b4dc) As
lemma F2:c9 ml 6:=n2 (O (F (I j8))) (E v0 Z) (G (I t9))
lemma M0:c9 ux 6:=d4 (a3 (a4 0x28828900c10e08f151594595) (b7 F2))
lemma r4:c9 mj 6:=d4 (a3 (a4 0x34040244438504644838a40b4d25945d6) (b7 M0))
lemma At:V mo dj 4:=c8 (N (F (I j8))) Z (I (I t9))
lemma Fp:V uj dj 6:=a3 (a4 0x83209353395457) I1
lemma Fq:V ll dj 6:=a3 (a4 0x5f0a00e1) N0
lemma z4:c9 lx 5:=d4 (a3 (a4 0x1441cd20e2d05d6) (b7 C4))
lemma Q7:V ir dj 9:=c8 (a7 (O (H (G a9))) (I (F (G f0)))) (E I1 (E At (E Fp (E Fq (E (X 4094 z4) Z))))) (O (G F9))
lemma Au:V gh dp 9:=a3 (a4 px) Q7
lemma Av:V s5 et 7:=c8 (O (H (I j8))) Z (N (G F9))
lemma Xu:V 45801799722 et 7:=a3 (a4 0xc26da860) Av
lemma Q8:V ii ef 7:=a3 (a4 0x8335939b45d821) Xu
lemma K5:c9 zv 5:=n2 (N (H (I j8))) Z (N (F F9))
lemma u9:c9 pg 5:=d4 (a3 (a4 0x48c4cd50e) (b7 K5))
lemma H1:c9 it 5:=d4 (a3 (a4 0x4003813421063473888928137d4) (b7 u9))
lemma K6:c9 ii 5:=n2 (O (I (I j8))) Z (O (H F9))
lemma Aw:c9 s6 5:=d4 (a3 (a4 0x1441cd20e2d08e2) (b7 H1))
lemma Ax:c9 tf 5:=n2 (N (I (I j8))) Z (N (H F9))
lemma w4:c9 kk 5:=d4 (a3 (a4 0x1d921a25b) (b7 Ax))
lemma K7:c9 pa 5:=d4 (a3 (a4 0x3473884492cf8e1) (b7 w4))
lemma Ay:c9 nt 7:=n2 (O (G (G j9))) (E K6 (E Aw (E K7 Z))) (O (I F9))
lemma E9:c9 nz 7:=d4 (a3 (a4 0x10534738840b2918a3) (b7 Ay))
lemma z3:c9 jj 7:=d4 (a3 (a4 0x4c750858a) (b7 E9))
set_option maxHeartbeats 0 in
lemma zL:a5 gh kl lg fs gr 0x8a1863 9 [fg,fo,ff,fe] Qt dj=true:=by decide +kernel
lemma Fr:V gh dj 9:=g1 (b5 fe (N (I (H (G Y)))) (b3 (a7 (N (F (G a9))) (F (F (G f0)))) (E (a3 (a4 0x38644a34b80c8d07d1092156057) Fn) (E (a3 (a4 0x5065ca4cb80c8d07d1092156057) Fn) (E (a8 (N (I (F (G Y)))) Fo) (E (X 2046 r4) Z)))) (F (I t9))) (b4 (O (G (I (G Y)))) (b5 ff (N (H (H (G Y)))) (b3 (a7 (N (F (G a9))) (H (F (G f0)))) (E (a3 (a4 0x5014c258480d7ce890) A3) Z) (H (I t9))) (b4 (O (I (H (G Y)))) (b5 fg (N (F (H (G Y)))) (l8 [ff,fe] (a8 (O (G (H (G Y)))) Au)) (b4 (O (H (H (G Y)))) (b5 fo (N (G (H (G Y)))) (b3 (a7 (N (F (G a9))) (G (H (G f0)))) (E (a3 (a4 0x5014c25854cd50e11151f4e0423) Q8) Z) (O (F F9))) (b4 (O (F (H (G Y)))) (b3 (a7 (N (F (G a9))) (F (H (G f0)))) (E (X 4094 H1) (E Fo (E (X 4094 z3) (E (X 4094 r4) Z)))) zL)))))))))
lemma Fs:V mx dx 8:=a3 (a4 0xc02463d2353394457) Xt
lemma Q9:V kn dp 4:=a3 (a4 0x14434744a8e2) Fl
lemma Ft:V ii dp 6:=a3 (a4 0x4418c27ce) B0
lemma Xv:V lf fc 8:=c8 (N (G (G j9))) (E (a8 (O (G (G (G Y)))) Q9) (E (a8 (O (G (G (G Y)))) Ft) Z)) (G (G r7))
lemma Xw:V oo dx 10:=c8 (a7 (O (I (G a9))) (I (H (G f0)))) (E (a8 (O (H (I (G Y)))) I2) (E Fs (E Hn (E (a3 (a4 0x1410c21442cd24e1d029129f3e02e21e3) Xv) Z)))) (F (G r7))
lemma Xx:V ui ek 7:=a3 (a4 0x4413c23852cd24e21125f0e03e3) Q8
lemma Xy:V kr ek 10:=a3 (a4 se) (c8 (a7 (N (G (G a9))) (G (I (G f0)))) (E Xx (E (a3 (a4 0x5c14825452cd18e25125f3203e3) Q8) (E (a3 (a4 0x4413023852cd18e21119f020323) Q8) (E (a8 (O (I (I (G Y)))) Hs) Z)))) (H (G r7)))
lemma Fu:V 233016 dg 6:=a3 (a4 0x1412d325529645f3e1422) U3
set_option maxHeartbeats 0 in
lemma zM:a5 lv 149296 vt gv gr 0x8a1863 8 [ff] Qz dg=true:=by decide +kernel
lemma H2:V lv dg 8:=g1 (b5 ff (O (G (G (F Y)))) (b3 (O (F (G j9))) (E (a8 (O (F (F (G Y)))) Ch) (E (a8 (O (F (F (G Y)))) U4) (E (a8 (O (F (F (G Y)))) Fu) (E (a8 (O (F (F (G Y)))) U5) (E bM Z))))) (I (G r7))) (b4 (N (G (G (F Y)))) (b3 (N (F (G j9))) (E Ch (E U4 (E Fu (E U5 Z)))) zM)))
lemma R0:V jp dk 8:=a3 (a4 0x7024032857484496ce) H2
lemma Xz:V 671091240 dg 4:=a3 (a4 0x2c32457556d7) At
lemma Az:V og dh 4:=c8 (O (H (G j9))) Z (G (F r7))
lemma K8:V jp dg 8:=c8 (N (H (G j9))) (E Fu (E Xz (E (a3 (a4 0x7417026c52d329425745f4203e3) E8) Z))) (F (F r7))
lemma Ba:V vg dk 8:=a3 (a4 0x8368420520974a00f61019169b) K8
lemma Ya:V pk dk 9:=a3 (a4 tp) Ht
lemma P7:c9 so 5:=d4 (a3 (a4 0x30040244528810e) (b7 R9))
set_option maxHeartbeats 0 in
lemma zN:a5 ni zg zw fl gn 0x9618a38a2922 11 [] Rb dk=true:=by decide +kernel
lemma Yb:V ni dk 11:=c8 (O (I (G j9))) (E R0 (E (a3 (a4 0x2413c36c52d945b19f321623) Hq) (E (a3 (a4 0xc22486da) Ba) (E (a3 (a4 0x31839a41c45d) Ba) (E Hu (E Ba (E Ya (E (X 2047 P7) Z)))))))) zN
lemma Fv:c9 zm 5:=n2 (N (I (G j9))) Z (H (F r7))
lemma K9:c9 oi 5:=d4 (a3 (a4 0x4003c24452862487186da) (b7 Fv))
lemma L0:V jp dh 7:=c8 (O (G (F j9))) (E (X 4091 K9) Z) (I (F r7))
lemma A4:V nf dn 7:=a3 (a4 0x8338420520944a00f31019139b31c19d) L0
lemma R1:V pe dp 7:=a3 (a4 St) A4
lemma Fw:V 145600 dn 4:=c8 (N (G (F j9))) Z (G (H r7))
lemma R2:V vs dn 6:=c8 (O (F (F j9))) (E Fw Z) (F (H r7))
lemma B8:V jr dl 6:=a3 (a4 0x7006c16851060c708b40c3cd391) R2
lemma R3:V 58254 dp 6:=a3 (a4 0x4435021a25b1dc) B8
lemma Fx:V oo dg 9:=g1 (b5 fg (N (G (F (F Y)))) (b3 (a7 (O (I (G a9))) (F (I (G f0)))) (E (a8 (N (I (G (F Y)))) H9) (E (a8 (N (I (G (F Y)))) H2) (E (a8 (O (G (F (F Y)))) R1) (E (a8 (O (G (F (F Y)))) R3) Z)))) (H (H r7))) (b4 (O (I (G (G Y)))) (b3 (a7 (O (I (G a9))) (H (I (G f0)))) (E H9 (E H2 Z)) (I (H r7)))))
lemma Yc:V oo dj 9:=a3 (a4 0x2412c21c32842053cd44e) Fx
lemma Yd:V ou dr 8:=a3 (a4 0x34738844940b40f2918e18a3) Cf
lemma x9:c9 kh 5:=d4 (a3 (a4 0x28940f8a1) (b7 w4))
set_option maxHeartbeats 0 in
lemma zO:a5 oy 2158100514 42950238216 iz 32 35 8 [] Rh eg=true:=by decide +kernel
lemma Ye:V oy eg 8:=c8 (N (F (F j9))) (E (a8 (O (G (H (G Y)))) Q9) Z) zO
lemma R4:V lf dx 8:=a3 (a4 0x4418c340d88f1114137d511739f8210a3) Ye
lemma R6:V kn dk 4:=a3 (a4 0x1411448c77ca45f362) Fl
lemma R5:V wj dt 7:=a3 (a4 0x28940f8a1) I0
lemma Yf:V ri dt 8:=c8 (O (H (F j9))) (E R5 Z) (G (G r8))
lemma Fy:V it dy 7:=c8 (N (H (F j9))) Z (I (G r8))
lemma Yg:V lf dy 8:=c8 (O (I (F j9))) (E Fy Z) (G (F r8))
lemma Yh:V fz dh 9:=g1 (b5 fe (N (F (H (F Y)))) (b3 (a7 (O (G (F a9))) (H (G (F f0)))) (E (a8 (O (H (I (G Y)))) B0) (E (a8 (O (H (I (G Y)))) p5) (E (X 2043 x9) (E R4 (E (a8 (O (F (F (F Y)))) R6) Z))))) (I (I r7))) (b4 (O (G (I (G Y)))) (b5 ff (O (F (H (F Y)))) (b3 (a7 (O (G (F a9))) (I (G (F f0)))) (E (a8 (N (F (F (F Y)))) B0) (E (a8 (N (F (F (F Y)))) p5) (E (X 3067 x9) (E Yf (E (a8 (O (H (F (F Y)))) G0) Z))))) (F (G r8))) (b4 (O (I (H (G Y)))) (b5 fg (N (G (H (F Y)))) (b3 (a7 (O (G (F a9))) (G (F (F f0)))) (E Q8 (E (a8 (N (H (F (F Y)))) p5) (E (X 3963 x9) (E (a8 (O (I (F (F Y)))) Q9) Z)))) (H (G r8))) (b4 (O (H (H (G Y)))) (b5 fo (O (G (H (F Y)))) (b3 (a7 (O (G (F a9))) (F (F (F f0)))) (E (a8 (N (I (F (F Y)))) B0) (E (a8 (N (I (F (F Y)))) p5) (E (X 3835 x9) (E Yg Z)))) (F (F r8))) (b4 (O (F (H (G Y)))) (b3 (a7 (O (G (F a9))) (H (F (F f0)))) (E B0 (E p5 (E (X 4091 x9) Z))) (H (F r8)))))))))))
lemma Yi:V gp dq 9:=a3 (a4 0x2018033857c934b8cf) (c8 (a7 (N (G (F a9))) (G (H (F f0)))) (E Cf Z) (G (H r8)))
lemma F0:c9 vp 7:=d4 (a3 (a4 0x2013841cd20e1d02d315445619f020322) (b7 z3))
lemma B9:c9 mx 7:=d4 (a3 (a4 0xc02463cc) (b7 F0))
lemma Yj:V mf ef 7:=a3 (a4 0x8477c98cb3cd) I0
lemma Yk:V gp dh 9:=g1 (b5 fe (N (F (H (F Y)))) (b3 (a7 (N (G (F a9))) (I (F (F f0)))) (E Fs Z) (I (F r8))) (b4 (O (G (I (G Y)))) (b5 fh (N (I (H (F Y)))) (l8 [fe] (a8 (O (H (H (F Y)))) Yi)) (b4 (O (G (I (F Y)))) (b5 fo (O (G (H (F Y)))) (b3 (a7 (N (G (F a9))) (F (H (F f0)))) (E Fm Z) (F (H r8))) (b4 (O (I (H (F Y)))) (b5 fg (N (G (H (F Y)))) (b3 (a7 (N (G (F a9))) (H (H (F f0)))) (E (X 3963 w4) (E (X 3963 K7) (E (a8 (N (H (F (F Y)))) B0) (E (a8 (N (H (F (F Y)))) I2) (E (X 3963 B9) (E (a8 (N (H (F (F Y)))) Hw) (E Yj (E (a8 (O (I (F (F Y)))) Q9) Z)))))))) (H (H r8))) (b4 (N (H (H (F Y)))) (b3 (a7 (N (G (F a9))) (I (H (F f0)))) (E (X 4091 w4) (E (X 4091 K7) (E B0 (E I2 (E (X 4091 B9) (E Hw Z)))))) (I (H r8)))))))))))
lemma Yl:c9 tz 4:=n2 (N (I (F j9))) Z (F (I r8))
lemma Ym:c9 11184768 4:=d4 (a3 (a4 0x3403c34444d25d61d825b2dc) (b7 Yl))
lemma C0:c9 oe 6:=n2 (O (G (H j9))) (E v0 (E Ym Z)) (H (I r8))
lemma C1:c9 kf 6:=d4 (a3 (a4 0x3863c744934b80c84d8cf7d10920d3155057) (b7 C0))
lemma Yn:V fz dj 9:=c8 (a7 (O (G (F a9))) (F (I (F f0)))) (E (a3 (a4 0x2c21c328420504944e34f) H2) Z) (I (I r8))
lemma C2:c9 lw 5:=n2 (N (G (H j9))) Z (G (F r9))
lemma Yo:c9 ke 6:=n2 (a7 (O (F (F a9))) (H (G (H f0)))) (E C2 Z) (F (F r9))
set_option maxHeartbeats 0 in
lemma zP:a5 fz km jw fy gr 0x8a48e1 9 [63,4032,fv,fq] Rw dk=true:=by decide +kernel
lemma Yp:U fz dk 9 []:=b5 63 (N (I (I (F Y)))) (l8 [] (a8 (N (I (F (G Y)))) Yn)) (b4 (O (G (G (H Y)))) (b5 fq (N (H (I (F Y)))) (b3 (a7 (O (G (F a9))) (H (I (F f0)))) (E (a3 (a4 0x10114440744a34b88d8d07d1) Yf) Z) (G (G r9))) (b4 (O (I (I (F Y)))) (b5 4032 (N (F (I (F Y)))) (b3 (a7 (O (G (F a9))) (I (I (F f0)))) (E (a3 (a4 0x34744940b40f2918e18a3) I0) Z) (F (G r9))) (b4 (O (H (I (F Y)))) (b5 fv (N (G (I (F Y)))) (b3 (a7 (O (G (F a9))) (F (G (H f0)))) (E (c8 (a7 (O (F (F a9))) (G (G (H f0)))) (E Hn Z) (H (G r9))) Z) (I (G r9))) (b4 (O (F (I (F Y)))) (b3 (a7 (O (G (F a9))) (I (G (H f0)))) (E (X 2047 Ay) (E (X 2047 K7) (E R6 (E (X 2047 Yo) Z)))) zP))))))))
lemma Fz:V fz dk 9:=g1 Yp
lemma R7:V fz dl 9:=a3 (a4 0x14434738844a40b8e2) Fz
lemma L1:V pe dm 8:=a3 (a4 0x2c344420938a08b1cf35005139b35c05d) K8
lemma L3:V pb dq 6:=a3 (a4 0x6427036c47ce88f85005a) B8
lemma Ga:V rk dq 6:=a3 (a4 0x1c27c40cd24e85015f2e08e2) p5
lemma o2:c9 ji 5:=d4 (a3 (a4 0x4c75c854944e8e0) (b7 w4))
lemma R8:V ox di 7:=c8 (O (F (H j9))) (E (X 4087 o2) Z) (H (F r9))
lemma Gb:V 41876093376 dm 7:=a3 (a4 0x78718930b8cd30f8132153977a1) R8
lemma Bb:V wh dl 7:=a3 (a4 0x28848c4cd58e5d18a0) Gb
lemma Yq:V rf dq 7:=a3 (a4 yn) Bb
lemma Yr:V fz dm 9:=a3 (a4 0x8320935939b41c45d821) (c8 (N (F (H j9))) (E (a3 (a4 0xc224864d6ce710751) L1) (E L3 (E Ga (E Yq Z)))) (I (F r9)))
lemma Ys:V fz dp 9:=c8 (a7 (O (G (F a9))) (G (F (H f0)))) (E Hj (E Fl (E Q9 (E Ft (E R1 Z))))) (G (H r9))
set_option maxHeartbeats 0 in
lemma zQ:a5 fz km jw fy gn 0x8a18e38e38e1 9 [63,fv,fq,fg,fo,ff,fe] Sa b9=true:=by decide +kernel
lemma Bc:c9 fz 9:=d4 (g1 (b5 fe (O (H (F (H Y)))) Yp (b4 (O (G (I (G Y)))) (b5 ff (N (F (F (H Y)))) (l8 [fe] R7) (b4 (O (I (H (G Y)))) (b5 fo (N (G (F (H Y)))) (l8 [ff,fe] Yr) (b4 (O (F (F (H Y)))) (b5 fg (N (I (G (H Y)))) (l8 [fo,ff,fe] Ys) (b4 (O (G (F (H Y)))) (b5 fq (N (H (G (H Y)))) (l8 [fg,fo,ff,fe] (c8 (a7 (O (G (F a9))) (F (F (H f0)))) (E Yd Z) (F (H r9)))) (b4 (O (I (G (H Y)))) (b5 fv (N (F (G (H Y)))) (l8 [fq,fg,fo,ff,fe] Yh) (b4 (O (H (G (H Y)))) (b5 63 (N (G (G (H Y)))) (l8 [fv,fq,fg,fo,ff,fe] Yn) (b4 (O (F (G (H Y)))) (b3 (a7 (O (G (F a9))) (H (F (H f0)))) (E (b7 E9) (E (b7 x8) (E (b7 C2) (E (b7 K7) (E (b7 Aw) (E (b7 H1) (E (b7 Ay) (E (b7 Yo) Z)))))))) zQ))))))))))))))))
lemma L4:c9 jo 8:=d4 (g1 (b5 fq (N (H (G (H Y)))) (b3 (O (H (H j9))) (E (X 4063 E9) (E Hv Z)) (H (H r9))) (b4 (N (H (F (H Y)))) (b3 (N (H (H j9))) (E (b7 E9) (E (b7 w4) Z)) (I (H r9))))))
lemma S0:V kf dh 7:=c8 (O (I (H j9))) (E B0 Z) (G (I r9))
lemma Yt:V ta dp 7:=a3 (a4 0x2818824031051cd7ce1cf29125f8601e1423) S0
lemma Bd:V 37581109475 dn 8:=a3 (a4 0x7c604a34b8d2353156457022323) Hk
lemma Yu:V me dq 8:=a3 (a4 0xc02463cc85e) Bd
lemma Yv:c9 ip 10:=d4 (g1 (b5 63 (N (G (G (H Y)))) (b3 (a7 (N (I (G a9))) (I (I (G f0)))) (E Yc Z) (G (I r7))) (b4 (O (G (G (H Y)))) (b5 fq (N (H (G (H Y)))) (b3 (a7 (N (I (G a9))) (G (G (F f0)))) (E Yd (E Cf Z)) (F (I r7))) (b4 (O (I (I (F Y)))) (b5 4032 (O (G (H (H Y)))) (b3 (a7 (N (I (G a9))) (F (G (F f0)))) (E Fx Z) (H (I r7))) (b4 (O (H (I (F Y)))) (b5 fv (N (F (G (H Y)))) (b3 (a7 (N (I (G a9))) (G (I (F f0)))) (E Yh (E Yk Z)) (G (I r8))) (b4 (O (F (I (F Y)))) (b5 fh (O (I (F (H Y)))) (b3 (a7 (N (I (G a9))) (I (F (H f0)))) (E (X 3583 C1) (E (X 3583 Bc) (E (X 3583 w4) (E (X 3583 B9) (E (X 3583 L4) (E Yu (E Ga Z))))))) (F (I r9))) (b4 (N (I (F (H Y)))) (b3 (a7 (N (I (G a9))) (G (H (H f0)))) (E (b7 C1) (E (b7 Bc) (E (b7 w4) (E (b7 B9) (E (b7 L4) Z))))) (H (I r9))))))))))))))
lemma S1:c9 su 10:=d4 (a3 (a4 0x318964d68e60f7107517a1) (b7 Yv))
lemma Yw:c9 64340627195 10:=d4 (a3 (a4 0xc22486da860) (b7 S1))
lemma L5:V mx eb 8:=c8 (N (I (H j9))) (E (a8 (N (G (H (H Y)))) I2) Z) (I (I r9))
lemma C3:c9 mg 5:=d4 (a3 (a4 0x8807c18422862487126536d4) (b7 u9))
lemma Be:c9 rp 7:=d4 (a3 (a4 0xc264d6ce710554860) (b7 z3))
lemma Yx:c9 28353496730 7:=d4 (a3 (a4 0x1d3255296) (b7 Be))
lemma Bf:c9 ny 7:=d4 (a3 (a4 yv) (b7 Yx))
lemma H3:V jc dl 7:=c8 (a7 (O (F (G a9))) (I (H (H f0)))) (E B8 (E G0 Z)) (H (G s3))
lemma Yy:V 108186 dt 5:=c8 (O (G (I j9))) Z (I (G s3))
lemma Bg:V ta dt 7:=c8 (N (G (I j9))) (E Yy Z) (G (F s3))
lemma Yz:V 436315802 dt 7:=a3 (a4 0x2411c32843cd6df661722) Bg
set_option maxHeartbeats 0 in
lemma zR:a5 xg 2281702930 26071900296 mw 2080 2145 9 [] Sj dt=true:=by decide +kernel
lemma Za:V xg dt 9:=c8 (O (F (I j9))) (E Bg (E Yz Z)) zR
lemma L6:V po dl 4:=a3 (a4 0x6c1544713) Hp
lemma S2:V kp ds 8:=c8 (N (F (I j9))) (E (a8 (N (H (F (G Y)))) u0) (E (a8 (N (H (F (G Y)))) L6) Z)) (H (F s3))
lemma Zb:V jc ed 8:=a3 (a4 0x214255296) S2
set_option maxHeartbeats 0 in
lemma zS:a5 gu mh li fl gn 0x9228e28a4964 10 [4032,fv,fr,fq] Sn dl=true:=by decide +kernel
lemma S3:V gu dl 10:=g1 (b5 fq (O (G (I (H Y)))) (b3 (a7 (N (F (F a9))) (F (H (H f0)))) (E (a3 (a4 0x6818032056476887c964b70d10e88f291) L5) Z) (G (G s3))) (b4 (N (H (F (H Y)))) (b5 fr (O (I (H (H Y)))) (b3 (a7 (N (F (F a9))) (H (H (H f0)))) (E (a3 (a4 0x7c11c26437c580768980b88d28e70f111) L5) Z) (F (G s3))) (b4 (N (I (H (H Y)))) (b5 fv (O (H (H (H Y)))) (b3 (a7 (N (F (F a9))) (G (I (H f0)))) (E (X 3067 C3) (E (a8 (O (H (F (F Y)))) G0) (E (X 3067 H1) (E (X 3067 E9) (E (X 3067 Bf) (E (a8 (O (H (F (F Y)))) B8) (E (a8 (O (H (F (F Y)))) H3) (E (X 3067 x9) (E Za Z))))))))) (F (F s3))) (b4 (N (H (H (H Y)))) (b5 4032 (O (F (H (H Y)))) (b3 (a7 (N (F (F a9))) (F (I (H f0)))) (E (X 3069 C3) (E (a8 (N (F (F (G Y)))) G0) (E (X 3069 H1) (E (X 3069 E9) (E (X 3069 Bf) (E (a8 (N (F (F (G Y)))) B8) (E Zb (E (X 3069 x9) Z)))))))) (I (F s3))) (b4 (N (F (H (H Y)))) (b3 (a7 (N (F (F a9))) (H (I (H f0)))) (E (X 3071 C3) (E G0 (E (X 3071 H1) (E (X 3071 E9) (E (X 3071 Bf) (E B8 (E H3 (E (X 3071 x9) Z)))))))) zS)))))))))
lemma Bh:V wy ec 7:=a3 (a4 0x18a3107a2) R5
lemma Gc:V ul dk 10:=a3 (a4 0x3004826031854465c874940c58e70f2917125546d575735e4e06611e3) (c8 (O (H (I j9))) (E N2 Z) (G (I s3)))
lemma H4:c9 lp 5:=d4 (a3 (a4 0x28940f595) (b7 v0))
lemma F1:c9 lq 6:=d4 (a3 (a4 0x28640c7126536d5757) (b7 C0))
lemma Zc:V th dr 7:=c8 (N (H (I j9))) (E bQ Z) (H (I s3))
lemma S4:c9 nq 6:=d4 (a3 (a4 0x4468c75c978d48f853) (b7 C0))
lemma S5:c9 xi 5:=d4 (a3 (a4 0x7807c1882288594) (b7 u9))
lemma S6:c9 mm 5:=d4 (a3 (a4 0x24a556862) (b7 S5))
lemma S7:V ky dj 7:=a3 (a4 0x5014c24835854cd50e00f11151f4e0321423) S0
lemma Gd:V oe dg 7:=a3 (a4 0x1c01812c224434c44e3d04d25d4556) S7
lemma aH:V 2275 dn 4:=c8 (O (I (I j9))) Z (F (G s9))
lemma Z4:V aa0 dg 4:=a3 (a4 0x2c04415c530748b) aH
set_option maxHeartbeats 0 in
lemma zT:a5 ib pu oz gm gr 0x8a18a2 8 [4032,fq,fg,fe] Su b9=true:=by decide +kernel
lemma S8:c9 ib 8:=d4 (g1 (b5 fg (N (I (G (H Y)))) (b3 (a7 (N (H (F a9))) (G (F (I f0)))) Z (I (I s3))) (b4 (O (I (G (G Y)))) (b5 fe (O (H (F (H Y)))) (b3 (a7 (N (H (F a9))) (F (F (I f0)))) (E (a3 (a4 0x2413c28435452cd44e8cf5d119f3207a14a3) S0) Z) (G (G s9))) (b4 (O (H (G (G Y)))) (b5 4032 (O (G (H (H Y)))) (b3 (a7 (N (H (F a9))) (H (F (I f0)))) (E (X 4093 o2) (E (X 4093 v0) (E (X 4093 S4) (E (X 4093 S6) (E Gd (E Z4 Z)))))) (H (G s9))) (b4 (O (F (I (H Y)))) (b5 fq (N (H (G (H Y)))) (b3 (a7 (N (H (F a9))) (I (F (I f0)))) (E (X 4063 o2) (E (X 4063 v0) (E (X 4063 S4) (E (X 4063 S6) (E Zc (E bI Z)))))) (I (G s9))) (b4 (N (G (I (H Y)))) (b3 (a7 (N (H (F a9))) (G (H (I f0)))) (E (b7 o2) (E (b7 v0) (E (b7 S4) (E (b7 S6) Z)))) zT))))))))))
lemma Bi:c9 ow 8:=d4 (a3 (a4 0x6126536d5757) (b7 S8))
lemma L7:c9 ot 8:=d4 (a3 (a4 0x28640c71889e) (b7 Bi))
lemma L8:c9 kz 8:=d4 (a3 (a4 0x28940f5958a1) (b7 S8))
lemma Zd:c9 40349204517 3:=n2 (N (I (I j9))) Z (G (F s9))
lemma L9:c9 ty 3:=d4 (a3 (a4 0x6007026c549859a55d31e4203e3) (b7 Zd))
set_option maxHeartbeats 0 in
lemma zU:a5 ft jg iy fk il 0x278a28a4965964 11 [fj,fg,fh,ff,fe] Sv dh=true:=by decide +kernel
lemma Ze:V ft dh 11:=g1 (b5 fj (N (I (I (H Y)))) (b3 (a7 (O (H (F a9))) (I (I (H f0)))) (E Bh Z) (G (H s3))) (b4 (O (G (G (I Y)))) (b5 fg (N (G (H (F Y)))) (b3 (a7 (O (H (F a9))) (G (G (I f0)))) (E Yj Z) (F (H s3))) (b4 (O (I (I (H Y)))) (b5 ff (O (F (H (F Y)))) (b3 (a7 (O (H (F a9))) (F (G (I f0)))) (E R5 Z) (H (H s3))) (b4 (N (H (I (H Y)))) (b5 fh (N (I (H (F Y)))) (b3 (a7 (O (H (F a9))) (H (G (I f0)))) (E I0 Z) (I (H s3))) (b4 (O (H (I (H Y)))) (b5 fe (N (F (H (F Y)))) (b3 (a7 (O (H (F a9))) (I (G (I f0)))) (E (a8 (O (F (F (F Y)))) Gc) Z) (F (I s3))) (b4 (N (F (I (H Y)))) (b3 (a7 (O (H (F a9))) (F (H (I f0)))) (E (X 4091 C0) (E (X 4091 H4) (E (X 4091 K9) (E (X 4091 o2) (E (X 4091 F1) (E (X 4091 S8) (E (X 4091 L7) (E (X 4091 L8) (E (X 4091 L9) Z))))))))) zU)))))))))))
lemma Ge:V ft dn 11:=a3 (a4 ld) Ze
lemma Bj:V od di 4:=a3 (a4 0x288594) C7
lemma S9:V nn di 7:=a3 (a4 0x7468c75ca71289365e) Bb
lemma T0:V np di 7:=a3 (a4 0x35941c45d) S9
lemma Zf:V kz ds 9:=c8 (O (G (G k4))) (E Fn (E (a8 (O (I (F (G Y)))) Bj) (E (a8 (N (H (F (G Y)))) t8) (E (a8 (O (I (F (G Y)))) Q6) (E (a8 (N (H (F (G Y)))) Bb) (E (a8 (O (I (F (G Y)))) T0) Z)))))) (I (F s9))
lemma A5:c9 ko 5:=d4 (a3 (a4 0x4c7508549) (b7 w4))
lemma Zg:V xk di 6:=c8 (N (G (G k4))) (E (X 4087 A5) Z) (H (H s9))
lemma H5:c9 nx 5:=d4 (a3 (a4 0x4c754958a) (b7 C3))
lemma Bk:c9 sv 8:=d4 (a3 (a4 0x60c64d710751) (b7 L8))
lemma Bl:c9 sy 9:=n2 (O (F (G k4))) (E K7 (E A5 (E w4 (E F2 (E S8 Z))))) (I (H s9))
lemma Gf:c9 re 9:=d4 (a3 (a4 0x24828960c64d6ce70f7515545958608a1) (b7 Bl))
set_option maxHeartbeats 0 in
lemma zV:a5 ft jg iy fk gf 0x218a59638a4 11 [fj,fg,fh,ff,fe] Tc dw=true:=by decide +kernel
lemma Gg:V ft dw 11:=g1 (b5 fj (N (I (G (I Y)))) (l8 [] (a8 (N (G (G (I Y)))) Ge)) (b4 (O (G (G (I Y)))) (b5 fg (O (I (G (I Y)))) (b3 (a7 (O (H (F a9))) (H (H (I f0)))) (E (a3 (a4 0x7c67878cb64c60d751) Bh) Z) (F (F s9))) (b4 (O (I (I (H Y)))) (b5 ff (N (H (G (I Y)))) (b3 (a7 (O (H (F a9))) (I (H (I f0)))) (E (a3 (a4 0x64d710751) R5) Z) (H (F s9))) (b4 (N (H (I (H Y)))) (b5 fh (O (H (G (I Y)))) (b3 (a7 (O (H (F a9))) (G (I (I f0)))) (E (a3 (a4 0x24a3d06126536d6757862) Zf) Z) (G (H s9))) (b4 (O (H (I (H Y)))) (b5 fe (N (F (G (I Y)))) (b3 (a7 (O (H (F a9))) (F (I (I f0)))) (E (a8 (O (F (G (I Y)))) Gc) Z) (F (H s9))) (b4 (N (F (I (H Y)))) (b3 (a7 (O (H (F a9))) (H (I (I f0)))) (E (X 4079 F1) (E (X 4079 L7) (E (a3 (a4 0x6536d5757) R8) (E (X 4079 H5) (E (X 4079 C3) (E (X 4079 Bk) (E (X 4079 Gf) Z))))))) zV)))))))))))
lemma Bm:V jx dk 4:=a3 (a4 0x58828940b5ce40f) I2
lemma o9:c9 gz 8:=d4 (g1 (b5 ff (N (F (F (H Y)))) (b3 (a7 (O (I (F a9))) (I (I (I f0)))) (E (X 3071 C2) (E (X 3071 x8) (E (X 3071 z4) (E (X 3071 C4) (E (X 3071 r4) (E t8 Z)))))) (G (I s9))) (b4 (N (G (G (F Y)))) (b5 fe (O (H (F (H Y)))) (b3 (a7 (O (I (F a9))) (G (G (G f1)))) (E (X 2047 C2) (E (X 2047 x8) (E (X 2047 z4) (E (X 2047 C4) (E (X 2047 r4) (E Bm Z)))))) (F (I s9))) (b4 (O (G (F (I Y)))) (b5 fo (N (G (F (H Y)))) (b3 (a7 (O (I (F a9))) (F (G (G f1)))) (E (X 3839 C2) (E (X 3839 x8) (E (X 3839 z4) (E (X 3839 C4) (E (X 3839 r4) (E L1 (E U1 Z))))))) (H (I s9))) (b4 (O (F (F (H Y)))) (b5 fg (N (I (G (H Y)))) (b3 (a7 (O (I (F a9))) (H (G (G f1)))) (E (X 3967 C2) (E (X 3967 x8) (E (X 3967 z4) (E (X 3967 C4) (E (X 3967 r4) (E R1 Z)))))) (I (I s9))) (b4 (O (G (F (H Y)))) (b3 (a7 (O (I (F a9))) (I (G (G f1)))) (E (b7 C2) (E (b7 x8) (E (b7 z4) (E (b7 C4) (E (b7 r4) Z))))) (O (G C6))))))))))))
lemma p0:c9 js 8:=d4 (a3 (a4 0x1812c228420500730d44e4935d4) (b7 o9))
lemma y0:c9 lr 8:=d4 (a3 (a4 0x60c68e710751) (b7 p0))
lemma v3:c9 jz 8:=d4 (a3 (a4 0xc22485546da) (b7 y0))
lemma Gh:c9 pm 5:=d4 (a3 (a4 0x3003c244524860c6ce751) (b7 R9))
lemma Zh:V vg dn 7:=a3 (a4 0x60c68e710751) A4
lemma y3:c9 ll 5:=d4 (a3 (a4 0x5f0a00e1) (b7 A5))
lemma A6:c9 ks 6:=n2 (N (F (G k4))) (E y3 Z) (N (G C6))
lemma Zi:c9 vk 6:=d4 (a3 (a4 yk) (b7 A6))
lemma T1:c9 ln 6:=d4 (a3 (a4 0x10140d719) (b7 Zi))
lemma F3:c9 jr 5:=d4 (a3 (a4 0xc01016c67076883d2413394) (b7 u9))
lemma Zj:c9 7190235 7:=d4 (a3 (a4 0xc200304404554e48f4d059125a19b1dc29d4a03213624e3) (b7 (n2 (O (H (G k4))) (E T1 (E F3 Z)) (O (F C6)))))
lemma H6:V 1235 dn 4:=c8 (N (H (G k4))) Z (N (F C6))
lemma M1:V 3185 dn 4:=a3 (a4 0x1412c7) H6
lemma Zk:V kr ec 8:=c8 (O (I (G k4))) (E (X 4027 v0) (E (X 4027 H4) Z)) (O (H C6))
lemma Zl:V tw dh 6:=c8 (N (I (G k4))) Z (N (H C6))
lemma H7:V ra dn 6:=a3 (a4 uf) Zl
set_option maxHeartbeats 0 in
lemma zW:a5 ik pw uh gc gr 0x8e2865 10 [] Tj ea=true:=by decide +kernel
lemma M2:V tk di 4:=a3 (a4 0x248554) C7
lemma A7:c9 my 6:=d4 (a3 (a4 0x1465c84490cc54e092) (b7 F2))
lemma Bn:V vi dl 4:=a3 (a4 0x70274528858e5d1) Hm
lemma M3:V mr ds 7:=c8 (O (G (F k4))) (E (a8 (N (H (F (G Y)))) Bn) (E (a8 (N (H (F (G Y)))) t8) Z)) (O (I C6))
lemma Zm:V my dv 7:=a3 (a4 0x20920a08f0d015151551639b09c15d) M3
lemma M4:V jk di 8:=g1 (b5 fh (N (F (F (I Y)))) (b3 (a7 (N (G (G a9))) (F (F (G f1)))) (E Zm (E (a8 (O (F (F (I Y)))) M2) (E (a8 (O (F (F (I Y)))) C7) Z))) (O (N (I C6)))) (b4 (O (H (F (I Y)))) (b3 (a7 (N (G (G a9))) (H (F (G f1)))) (E (X 4087 A7) (E M2 (E C7 Z))) (N (N (I C6))))))
lemma q3J:V 6922266 dt 5:=a3 (a4 0x4c754958a) Yy
lemma Gi:V 20406075411 ea 5:=a3 (a4 0x58188348d78f0107d5) q3J
lemma Gj:V mz du 5:=a3 (a4 0x48050158409331e39f422) Gi
lemma Gk:V tw dt 7:=c8 (N (G (F k4))) Z (G (G t0))
lemma Zn:V ra du 7:=a3 (a4 uf) Gk
lemma Bo:V kr di 8:=a3 (a4 se) M4
lemma Zo:V ik dg 10:=c8 (a7 (N (I (F a9))) (G (H (G f1)))) (E H2 (E N2 Z)) (G (F t0))
set_option maxHeartbeats 0 in
lemma zX:a5 ik pw uh gc gr 0x8a3921 10 [63,4032,fm] Tp ec=true:=by decide +kernel
lemma Gl:V py dn 7:=c8 (O (H (F k4))) (E H7 Z) (F (F t0))
set_option maxHeartbeats 0 in
lemma zY:a5 ik pw uh gc gf 0x248a19248a3 10 [63,4032,fv,fm] Tr dn=true:=by decide +kernel
lemma Gm:V ik dn 10:=g1 (b5 63 (O (I (H (I Y)))) (b3 (a7 (N (I (F a9))) (G (F (G f1)))) (E (a8 (N (G (F (I Y)))) M1) (E (a3 (a4 0x3003c338444520a090516) Zk) (E (a8 (N (G (F (I Y)))) A4) (E (a8 (N (G (F (I Y)))) H7) Z)))) zW) (b4 (O (G (G (H Y)))) (b5 fm (O (H (H (I Y)))) (b3 (a7 (N (I (F a9))) (I (F (G f1)))) (E (X 4023 p0) (E (a8 (N (H (F (I Y)))) C7) (E (a8 (N (H (F (I Y)))) M2) (E (a8 (N (H (F (I Y)))) M4) (E Gj (E (c8 (O (F (F k4))) (E Zn Z) (F (G t0))) (E (c8 (N (F (F k4))) (E Zn Z) (H (G t0))) (E (a8 (N (H (F (I Y)))) Bo) Z)))))))) (I (G t0))) (b4 (N (H (H (I Y)))) (b5 4032 (O (F (H (I Y)))) (l8 [63,fm] (a8 (O (I (F (I Y)))) Zo)) (b4 (N (F (H (I Y)))) (b5 fv (O (G (H (I Y)))) (b3 (a7 (N (I (F a9))) (F (H (G f1)))) (E Zk (E (X 4027 v0) (E (a8 (N (I (F (I Y)))) H7) (E (a8 (N (I (F (I Y)))) A4) Z)))) zX) (b4 (N (G (H (I Y)))) (b3 (a7 (N (I (F a9))) (H (H (G f1)))) (E H7 (E A4 (E (X 4031 v0) (E (X 4031 H4) (E (X 4031 p0) (E Gl (E (a3 (a4 0x4453c3300) (b7 v0)) Z))))))) zY)))))))))
lemma Zp:V pk dw 8:=a3 (a4 tp) M4
lemma aD:V 620759360 dw 4:=a3 (a4 0x612694757) C7
set_option maxHeartbeats 0 in
lemma zZ:a5 fw je jf fk gf 0x26922823962 11 [] Ts fb=true:=by decide +kernel
lemma Bp:V og dq 4:=a3 (a4 0x5c844954e) I2
lemma Bq:V xq di 5:=a3 (a4 xp) U5
lemma M5:V mo dq 4:=a3 (a4 0xc224854e5d1) Hm
set_option maxHeartbeats 0 in
lemma qa:a5 pc 15877936 vt mv gq 0x218648e4 9 [] Tu dv=true:=by decide +kernel
lemma Zq:V pc dv 9:=c8 (N (H (F k4))) (E (a8 (O (F (I (I Y)))) Bp) (E (a8 (O (F (F (I Y)))) Bq) (E (a8 (O (F (I (I Y)))) M5) (E Zm (E (a3 (a4 0x28940f59511b0dc15d) M3) Z))))) qa
lemma Zr:V lw dy 7:=a3 (a4 0x402384445288) bK
lemma Zs:V vh eu 7:=a3 (a4 0x68e710751) Zr
lemma T2:V lv dq 7:=a3 (a4 0xc02463cc) A4
set_option maxHeartbeats 0 in
lemma qb:a5 kc zh uc gm gr 0x863921 9 [] Tx eb=true:=by decide +kernel
lemma Gn:c9 738380588 6:=d4 (a3 (a4 0x6946d5757) (b7 A7))
lemma Br:c9 tv 5:=d4 (a3 (a4 0xc22486ce710751) (b7 C2))
lemma qc:a5 fw je jf fk gj 0x8e28e6964 11 [fv,fm,fr,fj] Ub er=true:=by decide +kernel
lemma Zt:V rd dh 6:=c8 (N (G (H k4))) Z (F (I t0))
lemma Go:V jk dm 8:=a3 (a4 0x4823031855c844954e) M4
lemma Gp:V pk dm 8:=a3 (a4 tp) Go
lemma Zu:V kr dl 8:=a3 (a4 vc) Gp
set_option maxHeartbeats 0 in
lemma qd:a5 fw je jf fk gr 0x8a39a2 11 [63,4032,fv,fm,fr,fj] Uc dq=true:=by decide +kernel
lemma Gq:V tu dm 4:=a3 (a4 0x50e5d1) Hm
lemma Gr:V zp dm 4:=a3 (a4 0x10658870b092697) C7
lemma Zv:V uy ds 7:=c8 (O (F (H k4))) (E (a8 (N (H (F (G Y)))) u0) (E (a8 (N (H (F (G Y)))) t8) Z)) (I (I t0))
lemma Zw:V uy dz 7:=a3 (a4 0x402384445288594) Zv
set_option maxHeartbeats 0 in
lemma qe:a5 yj 754075440 uc oa gj 0x9228a5962 10 [] Uf dz=true:=by decide +kernel
lemma Bs:V jr dj 6:=a3 (a4 0x40d7136946d511f0a00e1) N0
lemma T3:c9 sp 6:=d4 (a3 (a4 0x7024032857484496ce) (b7 Gn))
lemma Zx:c9 vh 5:=d4 (a3 (a4 0x8320969b) (b7 Br))
lemma Bu:c9 jc 6:=n2 (a7 (O (F (G a9))) (F (H (F f1)))) (E F3 Z) (H (F q1))
lemma F4:c9 kc 8:=n2 (N (H (H k4))) (E K9 (E Br (E C2 (E Zx (E T3 (E Gn (E T1 (E Bu Z)))))))) (I (F q1))
set_option maxHeartbeats 0 in
lemma qf:a5 ja pl ub iu 2080 2340 9 [fv,fr] Ul dz=true:=by decide +kernel
lemma Gs:c9 rv 6:=d4 (a3 (a4 0x1812c228420560d74e7106914935d4) (b7 r4))
set_option maxHeartbeats 0 in
lemma qg:a5 ja pl ub iu 2080 2210 9 [fv,fm,fr] Um dm=true:=by decide +kernel
lemma Gt:V ja dm 9:=g1 (b5 fv (O (F (H (G b6)))) (b3 (a7 (N (G (H a9))) (H (H (F f1)))) (E (a3 (a4 0x5c944a48f31019151539621739b31c19d) M3) Z) (G (H q1))) (b4 (N (F (H (G b6)))) (b5 fr (O (G (H (G b6)))) (b3 (a7 (N (G (H a9))) (I (H (F f1)))) (E (a3 (a4 0x5c974a48f61019151569621769b) M3) Z) (F (H q1))) (b4 (N (G (H (G b6)))) (b5 fm (O (I (F (G b6)))) (b3 (a7 (N (G (H a9))) (G (I (F f1)))) (E (a3 (a4 xp) (c8 (O (I (H k4))) Z (H (H q1)))) (E (a8 (O (G (F (G b6)))) C7) Z)) qf) (b4 (N (I (F (G b6)))) (b3 (a7 (N (G (H a9))) (F (I (F f1)))) (E (X 3839 Gs) (E (X 3839 T3) Z)) qg)))))))
set_option maxHeartbeats 0 in
lemma qh:a5 fw je jf fk gf 0x218a28a6922 11 [63,4032,fv,fm,fr] Un dm=true:=by decide +kernel
lemma Gu:V fw dm 11:=g1 (b5 fr (O (G (H (G b6)))) (b3 (a7 (O (G (H a9))) (I (G (F f1)))) (E Zs Z) (H (I t0))) (b4 (N (G (I (I Y)))) (b5 fm (O (I (F (G b6)))) (b3 (a7 (O (G (H a9))) (G (F (F f1)))) (E (c8 (N (F (H k4))) (E (a8 (O (G (F (G b6)))) As) (E (a8 (N (G (F (G b6)))) Gq) (E (a8 (N (G (F (G b6)))) Gr) (E Zw (E (a3 (a4 0x70268474528868e710751594) Zv) (E (a3 [] Bq) Z)))))) qe) Z) (G (G q1))) (b4 (N (G (I (G b6)))) (b5 fv (O (F (H (G b6)))) (b3 (a7 (O (G (H a9))) (F (F (F f1)))) (E Zr Z) (F (G q1))) (b4 (O (G (I (G b6)))) (b5 4032 (O (I (H (G b6)))) (b3 (a7 (O (G (H a9))) (H (F (F f1)))) (E (a8 (O (F (F (G b6)))) N2) Z) (H (G q1))) (b4 (N (I (H (G b6)))) (b5 63 (O (H (H (G b6)))) (b3 (a7 (O (G (H a9))) (G (H (F f1)))) (E (a8 (O (H (F (G b6)))) Gr) (E (a8 (O (H (F (G b6)))) Go) (E (X 3838 y0) (E (a3 (a4 0x70240374844914a6ce620321022) (c8 (O (H (H k4))) (E (a8 (N (F (F (G b6)))) B8) Z) (I (G q1)))) (E (a8 (N (H (F (G b6)))) (c8 (a7 (O (F (G a9))) (I (F (F f1)))) (E Bs Z) (G (F q1)))) (E (a8 (O (H (F (G b6)))) Gp) Z)))))) (F (F q1))) (b4 (N (H (H (G b6)))) (b3 (a7 (O (G (H a9))) (H (I (F f1)))) (E (X 3839 y0) (E (X 3839 T3) (E Gr (E (X 3839 p0) (E (X 3839 F4) (E Gp (E Gt Z))))))) qh)))))))))))
lemma Gv:V kp dl 7:=a3 (a4 xp) H3
lemma Gw:c9 ze 5:=d4 (a3 (a4 0x60070274528811a) (b7 Fv))
lemma Bt:V zd dl 4:=a3 (a4 0x68908b70f111755157) Az
lemma Zy:V uk ds 9:=c8 (N (I (H k4))) (E S2 Z) (I (H q1))
lemma Zz:V ph dg 8:=a3 (a4 0x70328574960f010191) R0
set_option maxHeartbeats 0 in
lemma qi:a5 fw je jf fk gw 0x9a29669a38a28a3 11 [4032,fm,fj,fo,fh] Uq dl=true:=by decide +kernel
lemma Gx:V tu dk 4:=a3 (a4 0x14420e2d05d6) u0
set_option maxHeartbeats 0 in
lemma qj:a5 pc 15877936 vt mv gr 0x8a0924 9 [] Ur dk=true:=by decide +kernel
lemma aA:V pc dk 9:=c8 (O (G (I k4))) (E Gx (E Bm (E (a3 (a4 0x2412c22842050c73cd44e) L1) (E (X 2047 A7) Z)))) qj
lemma Gy:V nj di 8:=a3 (a4 sd) Bo
set_option maxHeartbeats 0 in
lemma qk:a5 gy ms mu fl gj 0x924865861 10 [] Ut du=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma ql:a5 vf 685901360 ud 0x3ffffffffffff gq 0x21924921 9 [] Uu ds=true:=by decide +kernel
lemma aB:V vf ds 9:=c8 (O (F (I k4))) (E M3 (E (a8 (N (H (F (G Y)))) L6) (E (a8 (N (H (F (G Y)))) t8) (E (a8 (N (H (F (G Y)))) Bn) (E (c8 (N (G (I k4))) (E (a8 (N (H (F (G Y)))) L6) (E (a8 (N (H (F (G Y)))) Bn) Z)) (I (I q1))) Z))))) ql
lemma T4:c9 mr 6:=d4 (a3 (a4 0x3c24034452482896ce70f751554595) (b7 A7))
set_option maxHeartbeats 0 in
lemma qm:a5 gy ms mu fl gn 0x8e5961865921 10 [fj,fh,ff,fe] Uw di=true:=by decide +kernel
lemma aC:V gy di 10:=g1 (b5 fj (O (F (G (F b6)))) (b3 (a7 (O (F (H a9))) (I (G (H f1)))) (E (a8 (N (H (F (I Y)))) Gy) (E (X 4023 v3) (E (a8 (N (H (F (I Y)))) M2) (E (a8 (N (H (F (I Y)))) Bo) (E (X 4023 H4) (E (a3 (a4 0xc260c6ce710554) Gj) Z)))))) qk) (b4 (O (G (G (I Y)))) (b5 ff (O (G (G (F b6)))) (b3 (a7 (O (F (H a9))) (G (F (H f1)))) (E aB Z) (G (G q2))) (b4 (N (G (G (F b6)))) (b5 fe (O (I (I (G b6)))) (l8 [fj,ff] (a8 (O (F (I (G Y)))) (c8 (a7 (O (F (H a9))) (F (F (H f1)))) (E R0 (E (a3 (a4 vc) Ya) Z)) (F (G q2))))) (b4 (N (I (I (G b6)))) (b5 fh (N (F (F (I Y)))) (b3 (a7 (O (F (H a9))) (H (F (H f1)))) (E (a3 (a4 0x7036c474528940f595) aB) Z) (H (G q2))) (b4 (N (H (I (G b6)))) (b3 (a7 (O (F (H a9))) (I (F (H f1)))) (E Gy (E (c8 (N (F (I k4))) Z (I (G q2))) (E (X 4087 Yl) (E (X 4087 v3) (E Bo (E Bj (E M2 (E (X 4087 T4) Z)))))))) qm)))))))))
set_option maxHeartbeats 0 in
lemma qn:a5 fw je jf fk gj 0x8a68a28a5 11 [63,4032,fm,fj,fo,fh,ff,fe] Va dw=true:=by decide +kernel
lemma Gz:c9 851971200 4:=d4 (a3 (a4 0x64774970b64d70f2915d5597) (b7 Ym))
lemma A8:c9 mz 4:=d4 (a3 (a4 0x710a08b49351731941c39d) (b7 Gz))
lemma Ha:c9 ik 9:=d4 (g1 (b5 fh (O (I (F (H Y)))) (b5 fm (O (I (G (G b6)))) (b3 (a7 (N (I (F a9))) (G (I (H f1)))) (E (X 3575 p0) (E (X 3575 F2) (E (X 3575 A7) (E (a8 (O (F (I (I Y)))) Bp) (E (a8 (O (F (I (I Y)))) M5) (E (a8 (O (F (I (I Y)))) T2) (E Zq Z))))))) (I (F q2))) (b4 (N (F (G (F b6)))) (b3 (a7 (N (I (F a9))) (F (I (H f1)))) (E (X 3583 p0) (E (X 3583 F2) (E (X 3583 A7) (E Bp (E M5 (E T2 Z)))))) (G (H q2))))) (b4 (O (H (F (I Y)))) (b3 (a7 (N (I (F a9))) (H (I (H f1)))) (E (b7 p0) (E (b7 F2) (E (b7 A7) Z))) (F (H q2))))))
set_option maxHeartbeats 0 in
lemma qo:a5 fw je jf fk gw 0x8e78649649248a5 11 [63,4032,fm,fr,fj,fo,fh,ff,fe] Vf dh=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma qp:a5 fw je jf fk gw 0x9249229228a2965 11 [63,4032,fv,fm,fr,fj,fo,fh,ff,fe] Vg b9=true:=by decide +kernel
lemma F5:c9 fw 11:=d4 (g1 (b5 fj (N (I (F (F b6)))) (b5 fr (O (G (I (I Y)))) (b3 (a7 (O (G (H a9))) (I (H (G f1)))) (E (X 4015 v3) (E (X 4015 Gh) (E (a8 (N (G (G (I Y)))) Zh) (E (a8 (N (G (G (I Y)))) Gm) (E (a8 (N (I (H (I Y)))) Zp) (E (a8 (N (I (H (I Y)))) (a3 (a4 0x40d6127136946d501e11f0a00e1) Zg)) (E (a8 (N (I (H (I Y)))) aD) Z))))))) zZ) (b4 (N (G (I (I Y)))) (b3 (a7 (O (G (H a9))) (G (I (G f1)))) (E (X 4031 v3) (E (X 4031 Gh) (E Zh (E Gm Z)))) (H (F t0))))) (b4 (O (G (G (I Y)))) (b5 fh (O (I (F (H Y)))) (b5 fm (O (I (G (G b6)))) (b3 (a7 (O (G (H a9))) (F (I (G f1)))) (E Zq Z) (I (F t0))) (b4 (N (I (G (G b6)))) (b5 fr (O (H (G (G b6)))) (b3 (a7 (O (G (H a9))) (H (I (G f1)))) (E (a3 (a4 0xc22486da) Zs) Z) (G (H t0))) (b4 (N (H (G (G b6)))) (b5 fv (O (F (G (G b6)))) (b3 (a7 (O (G (H a9))) (I (I (G f1)))) (E (c8 (N (I (F k4))) (E (c8 (O (I (F k4))) (E (a8 (N (G (H (H Y)))) L0) (E (a8 (N (G (H (H Y)))) I2) (E (X 3579 F3) (E (a8 (O (H (H (F Y)))) T2) Z)))) qb) Z) (F (H t0))) Z) (H (H t0))) (b4 (N (F (G (G b6)))) (b5 63 (O (G (G (G b6)))) (b3 (a7 (O (G (H a9))) (G (G (F f1)))) (E (X 3582 Gn) (E (X 3582 Br) (E (a8 (N (F (I (I Y)))) At) (E (a8 (O (H (I (I Y)))) T2) (E (X 3582 v3) (E (a3 (a4 0x6817026036c470d6ce00f6106df620321022) (c8 (O (G (H k4))) (E (a8 (N (F (F (F Y)))) p5) Z) (I (H t0)))) Z)))))) qc) (b4 (N (G (G (G b6)))) (b5 4032 (O (I (I (I Y)))) (b3 (a7 (O (G (H a9))) (F (G (F f1)))) (E (a8 (N (H (I (I Y)))) K8) Z) (G (I t0))) (b4 (N (I (I (I Y)))) (b3 (a7 (O (G (H a9))) (H (G (F f1)))) (E (X 3583 v3) (E M5 (E T2 (E (a3 (a4 sd) Zu) Z)))) qd))))))))))) (b4 (O (I (F (F b6)))) (b5 fo (N (G (F (H Y)))) (l8 [fj,fh] Gu) (b4 (N (H (F (F b6)))) (b5 ff (N (F (F (H Y)))) (b5 fm (N (F (I (G b6)))) (b3 (a7 (O (G (H a9))) (I (I (F f1)))) (E (a8 (N (H (F (G Y)))) u0) (E (a8 (N (H (F (G Y)))) t8) (E (a8 (N (H (F (G Y)))) Gv) (E (X 3063 p0) (E (X 3063 v3) (E (X 3063 Gw) (E (a8 (N (H (F (G Y)))) H3) (E Zy Z)))))))) (G (I q1))) (b4 (O (H (I (G b6)))) (b5 4032 (O (F (H (H Y)))) (b3 (a7 (O (G (H a9))) (G (G (H f1)))) (E (a8 (N (F (F (G Y)))) u0) (E (a8 (N (F (F (G Y)))) t8) (E (a8 (N (F (F (G Y)))) Gv) (E (X 3069 y0) (E (X 3069 v3) (E (X 3069 Gw) (E (a8 (N (F (F (G Y)))) H3) (E (a8 (O (F (F (G Y)))) Zz) Z)))))))) (F (I q1))) (b4 (O (F (I (G b6)))) (b3 (a7 (O (G (H a9))) (F (G (H f1)))) (E Gv (E (X 3071 p0) (E (X 3071 y0) (E (X 3071 v3) (E H3 (E L6 (E Bt (E (X 3071 K9) (E Zu (E (a3 (a4 0x75a2052842c2) Bt) Z)))))))))) qi))))) (b4 (O (H (F (F b6)))) (b5 fe (O (H (F (H Y)))) (b3 (a7 (O (G (H a9))) (H (G (H f1)))) (E aA (E R0 Z)) (H (I q1))) (b4 (N (F (F (F b6)))) (b5 fm (N (G (F (F b6)))) (b3 (a7 (O (G (H a9))) (G (H (H f1)))) (E aC Z) (G (F q2))) (b4 (O (F (F (F b6)))) (b5 4032 (O (G (H (H Y)))) (b3 (a7 (O (G (H a9))) (F (H (H f1)))) (E Zo Z) (F (F q2))) (b4 (O (G (F (F b6)))) (b5 63 (N (G (G (H Y)))) (b3 (a7 (O (G (H a9))) (H (H (H f1)))) (E Bs (E (X 4094 p0) (E (X 4094 y0) (E (X 4094 v3) Z)))) (H (F q2))) (b4 (N (I (G (F b6)))) (b5 fr (N (H (G (F b6)))) (b3 (a7 (O (G (H a9))) (I (H (H f1)))) (E (X 4079 F3) (E (X 4079 y0) (E (X 4079 v3) (E (X 4079 F4) (E aD (E Zp Z)))))) qn) (b4 (O (I (G (F b6)))) (b5 fv (N (F (G (H Y)))) (b3 (a7 (O (G (H a9))) (I (I (H f1)))) (E (X 4091 K9) (E (X 4091 p0) (E (X 4091 F2) (E (X 4091 A7) (E (X 4091 T1) (E (X 4091 H4) (E (X 4091 Bu) (E (X 4091 Ha) (E (X 4091 L9) (E L0 Z)))))))))) qo) (b4 (O (H (G (F b6)))) (b3 (a7 (O (G (H a9))) (G (G (I f1)))) (E (b7 v0) (E (b7 Zx) (E (b7 F4) (E (b7 p0) (E (b7 v3) (E (b7 A7) (E (b7 y0) (E (b7 T1) (E (b7 Bu) (E (a3 (a4 0x58a549508) (b7 Bu)) Z)))))))))) qp))))))))))))))))))))))
lemma aE:V lu dp 6:=a3 (a4 ym) B8
lemma aG:V mq dh 8:=c8 (O (H (I k4))) (E (X 4091 F1) (E L0 Z)) (H (H q2))
lemma T5:V 212211 ea 8:=c8 (O (I (I k4))) (E (a8 (N (G (F (I Y)))) H6) (E (a8 (N (G (F (I Y)))) M1) (E (a8 (N (G (F (I Y)))) aH) (E (a8 (N (G (F (I Y)))) R2) Z)))) (F (I q2))
lemma aI:V jj dt 8:=a3 (a4 0x7c14c23437c58075083894cb88d58e40f111) L5
set_option maxHeartbeats 0 in
lemma qq:a5 jt uw aa3 gc gr 0x922921 10 [63,4032,fv,fm] Vm dp=true:=by decide +kernel
lemma Bv:V lx dm 6:=a3 (a4 0x1441cd20e2d05d6) H0
lemma K1:V uu di 4:=a3 (a4 0x50404e4d0) u0
lemma Hb:V gz dm 9:=g1 (b5 fm (O (I (F (G b6)))) (b3 (a7 (O (I (F a9))) (F (H (I f1)))) (E (a8 (N (G (F (G b6)))) L1) (E (a8 (N (G (F (G b6)))) Gq) (E (a8 (N (G (F (G b6)))) H0) (E (a8 (N (G (F (G b6)))) Bv) (E Zw (E (a8 (O (G (F (G b6)))) K1) Z)))))) (F (F q3))) (b4 (N (F (G (F b6)))) (b3 (a7 (O (I (F a9))) (H (H (I f1)))) (E L1 (E Gq (E H0 (E Bv Z)))) (H (F q3)))))
lemma qr:a5 jy zi zr fl gr 0x8a2865 10 [] Vt dt=true:=by decide +kernel
lemma aJ:V jy dt 10:=c8 (a7 (N (H (H a9))) (G (I (I f1)))) (E (a8 (O (H (F (F Y)))) t8) (E (c8 (O (G (G k5))) (E (a3 (a4 vb) Bg) Z) (G (H q3))) (E (a8 (N (F (F (F Y)))) L0) (E Yz Z)))) qr
lemma M6:c9 oh 8:=d4 (a3 (a4 aa9) (b7 o9))
lemma Hc:c9 jy 9:=d4 (g1 (b5 fv (N (F (G (H Y)))) (b3 (a7 (N (H (H a9))) (G (G (G f2)))) (E (X 4091 F1) (E (X 4091 M6) (E aG Z))) (G (I q3))) (b4 (N (F (H (G b6)))) (b3 (a7 (N (H (H a9))) (F (G (G f2)))) (E (b7 F1) (E (b7 M6) Z)) (F (I q3))))))
lemma aK:c9 920128950 8:=d4 (a3 (a4 0x8320951569b) (b7 M6))
lemma Bw:V s2 di 6:=a3 (a4 0x1445d68e2) U3
lemma Hd:c9 io 8:=d4 (g1 (b5 fv (N (F (G (H Y)))) (b3 (a7 (O (I (H a9))) (H (G (G f2)))) (E (X 4091 K6) (E (X 4091 y3) (E (X 4091 o2) (E (X 4091 A5) (E (X 4091 A6) (E S0 Z)))))) (H (I q3))) (b4 (N (F (H (G b6)))) (b5 63 (N (G (G (H Y)))) (b3 (a7 (O (I (H a9))) (I (G (G f2)))) (E (X 4094 K6) (E Fq (E (X 4094 o2) (E (X 4094 A5) (E (X 4094 A6) (E (X 4094 C1) Z)))))) (I (I q3))) (b4 (N (G (I (F b6)))) (b5 fm (N (G (F (F b6)))) (b3 (a7 (O (I (H a9))) (G (F (G f2)))) (E (X 4087 K6) (E E8 (E (X 4087 y3) (E (X 4087 o2) (E (X 4087 A5) (E Bw (E (X 4087 A6) (E (X 4087 C1) Z)))))))) (G (G q4))) (b4 (O (G (I (F b6)))) (b5 fq (N (H (G (H Y)))) (b3 (a7 (O (I (H a9))) (F (F (G f2)))) (E (X 4063 K6) (E (X 4063 y3) (E N0 (E (X 4063 A6) (E (X 4063 C1) (E (X 4063 o2) Z)))))) (F (G q4))) (b4 (N (I (H (F b6)))) (b3 (a7 (O (I (H a9))) (H (F (G f2)))) (E (b7 K6) (E (b7 y3) (E (b7 o2) (E (b7 A5) (E (b7 A6) (E (b7 C1) Z)))))) (H (G q4))))))))))))
lemma M7:c9 lh 8:=d4 (a3 (a4 yk) (b7 Hd))
lemma Bx:c9 tx 8:=d4 (a3 (a4 sq) (b7 M7))
lemma A9:c9 mt 8:=d4 (a3 (a4 yl) (b7 Bx))
set_option maxHeartbeats 0 in
lemma qs:a5 gk ku kv fk il 0x268e69a28a2866 11 [4032,fv,fm,fg,fo,fe] Wd dl=true:=by decide +kernel
lemma aL:V oh dq 9:=a3 (a4 aa9) Hb
lemma aM:V lq dg 7:=a3 (a4 0x1c02812c224434c40d44e3d06527137546d6) S7
lemma T6:c9 ir 8:=n2 (a7 (O (H (G a9))) (H (H (G f2)))) (E z4 (E y3 (E A6 (E A7 (E B9 Z))))) (H (F q4))
set_option maxHeartbeats 0 in
lemma qt:a5 gk ku kv fk gn 0x8639268a2922 11 [63,fg,fo,fh,ff,fe] Wj di=true:=by decide +kernel
lemma aO:c9 771943342 8:=d4 (a3 (a4 yk) (b7 T6))
set_option maxHeartbeats 0 in
lemma qu:a5 gk ku kv fk gn 0x8e28a28a28a1 11 [63,4032,fm,fg,fo,fh,ff,fe] Wl dh=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma qv:a5 gk ku kv fk gw 0x8a29248a28a28a2 11 [63,4032,fv,fm,fg,fo,fh,ff,fe] Wm b9=true:=by decide +kernel
lemma H8:c9 gk 11:=d4 (g1 (b5 fg (N (I (G (H Y)))) (b3 (a7 (O (H (H a9))) (I (F (I f1)))) (E (c8 (N (H (I k4))) (E (X 3967 F1) (E R1 (E R3 (E aE (E (a3 (a4 tn) R1) (E (a3 (a4 0x4412c37443c76ca650) aG) Z)))))) (I (H q2))) (E (g1 (b5 63 (O (I (H (F b6)))) (b3 (a7 (N (F (H a9))) (F (G (I f1)))) (E (a8 (O (G (H (F b6)))) Yc) Z) (G (I q2))) (b4 (O (G (G (H Y)))) (b5 fm (N (H (H (F b6)))) (b3 (a7 (N (F (H a9))) (H (G (I f1)))) (E (c8 (N (I (I k4))) (E (a3 (a4 0x4c05415845055460c758a08b34c3cd391) T5) Z) (H (I q2))) Z) (I (I q2))) (b4 (N (H (H (I Y)))) (b5 fv (N (F (H (F b6)))) (b3 (a7 (N (F (H a9))) (G (F (I f1)))) (E (a3 (a4 kt) (c8 (a7 (N (F (G a9))) (I (G (I f1)))) (E (a3 (a4 0x5014c258480d7ce890) aI) Z) (G (G q3)))) Z) (F (G q3))) (b4 (O (H (H (F b6)))) (b5 4032 (N (G (H (F b6)))) (b3 (a7 (N (F (H a9))) (F (F (I f1)))) (E (a8 (N (I (G (F Y)))) Fx) Z) (H (G q3))) (b4 (O (F (H (F b6)))) (b3 (a7 (N (F (H a9))) (H (F (I f1)))) (E (X 3967 o9) (E (X 3967 z4) (E (X 3967 B9) (E (X 3967 y3) Z)))) qq)))))))))) Z)) (I (G q3))) (b4 (O (I (G (G Y)))) (b5 fe (O (H (F (H Y)))) (b3 (a7 (O (H (H a9))) (G (H (I f1)))) (E R0 (E aA Z)) (G (F q3))) (b4 (O (H (G (G Y)))) (b5 fo (N (G (F (H Y)))) (b3 (a7 (O (H (H a9))) (I (H (I f1)))) (E Hb (E (a3 (a4 0x1c02c228420504665875a) Ba) Z)) (I (F q3))) (b4 (N (F (G (H b6)))) (b5 ff (N (F (F (H Y)))) (b5 fv (O (H (H (H Y)))) (b3 (a7 (O (H (H a9))) (F (I (I f1)))) (E aJ Z) (F (H q3))) (b4 (O (H (I (F b6)))) (b5 4032 (O (F (H (H Y)))) (b3 (a7 (O (H (H a9))) (H (I (I f1)))) (E (a8 (O (F (F (G Y)))) K8) Z) (H (H q3))) (b4 (N (F (I (F b6)))) (b5 fm (N (F (I (G b6)))) (b3 (a7 (O (H (H a9))) (I (I (I f1)))) (E Zy Z) (I (H q3))) (b4 (O (F (I (F b6)))) (b3 (a7 (O (H (H a9))) (I (F (G f2)))) (E u0 (E (X 3071 Hc) (E (X 3071 aK) (E (X 3071 A9) (E (X 3071 o9) (E (a3 (a4 0x28670c64d751) Fw) (E Bt (E H3 (E (a3 (a4 0x2892467456c4700) M1) Z))))))))) qs))))))) (b4 (O (F (G (H b6)))) (b5 fh (O (I (F (H Y)))) (b3 (a7 (O (H (H a9))) (G (H (G f2)))) (E aL (E (a3 (a4 0x4412c37443c76ca650) (c8 (N (G (G k5))) (E K8 (E H9 (E aM Z))) (I (G q4)))) Z)) (G (F q4))) (b4 (N (G (G (H b6)))) (b5 63 (N (G (G (H Y)))) (b3 (a7 (O (H (H a9))) (F (H (G f2)))) (E Q7 Z) (F (F q4))) (b4 (O (G (G (H b6)))) (b5 fm (N (G (F (F b6)))) (b3 (a7 (O (H (H a9))) (I (H (G f2)))) (E (X 4087 M6) (E (X 4087 A6) (E (X 4087 o9) (E (X 4087 T6) (E Hp (E (X 4087 T4) (E As (E (X 4087 (d4 (g1 (b5 fe (O (H (F (H Y)))) (b3 (O (F (G k5))) (E (X 2047 A9) (E Aq (E (X 2047 r4) (E Cj Z)))) (I (F q4))) (b4 (O (G (I (G Y)))) (b3 (N (F (G k5))) (E (b7 A9) (E (b7 A6) (E (b7 r4) (E (b7 Zi) Z)))) (G (H q4)))))))) Z)))))))) qt) (b4 (N (I (I (F b6)))) (b5 4032 (O (G (H (H Y)))) (b3 (a7 (O (H (H a9))) (G (I (G f2)))) (E H2 Z) (F (H q4))) (b4 (O (I (I (F b6)))) (b5 fv (N (F (G (H Y)))) (b3 (a7 (O (H (H a9))) (F (I (G f2)))) (E (X 4091 Hc) (E (X 4091 T6) (E (X 4091 o9) (E (X 4091 F4) (E (X 4091 A9) (E (X 4091 M6) (E (X 4091 Bx) (E L0 Z)))))))) qu) (b4 (N (H (I (F b6)))) (b3 (a7 (O (H (H a9))) (H (I (G f2)))) (E (b7 T6) (E (b7 o9) (E (b7 F4) (E (b7 A9) (E (b7 aK) (E (b7 M6) (E (b7 T1) (E (b7 F1) (E (b7 aO) (E (b7 Bx) Z)))))))))) qv))))))))))))))))))))
lemma C5:c9 lj 5:=d4 (a3 (a4 0x40f5958a1) (b7 A5))
set_option maxHeartbeats 0 in
lemma qw:a5 gh kl lg fs ix 0x228a3 9 [fg,fo,ff,fe] Wn dh=true:=by decide +kernel
lemma T7:V gh dh 9:=g1 (b5 fe (N (F (H (F Y)))) (b3 (a7 (N (F (G a9))) (I (I (G f2)))) (E R4 Z) (H (H q4))) (b4 (O (G (I (G Y)))) (b5 ff (O (F (H (F Y)))) (b3 (a7 (N (F (G a9))) (G (G (F f2)))) (E aI Z) (I (H q4))) (b4 (O (I (H (G Y)))) (b5 fg (N (G (H (F Y)))) (l8 [ff,fe] (a8 (O (I (F (F Y)))) Au)) (b4 (O (H (H (G Y)))) (b5 fo (O (G (H (F Y)))) (b3 (a7 (N (F (G a9))) (F (G (F f2)))) (E Yg Z) (G (I q4))) (b4 (O (F (H (G Y)))) (b3 (a7 (N (F (G a9))) (H (G (F f2)))) (E (X 4091 C5) (E p5 (E B0 Z))) qw)))))))))
lemma aP:V rh dw 9:=a3 (a4 tn) T7
lemma aQ:V kx dw 9:=a3 (a4 aa8) T7
abbrev Ql:=k9 c4 ij Wo em
abbrev zH:=u7 c4 ij jd fp gw
abbrev q17:List g7:=[⟨0,qaE 0xa659248a28a38e3 (f6 Ql),Ql⟩]
set_option maxHeartbeats 0 in
lemma qx:q17.all (zH 14)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma qy:a5 rn 2356166674 30367391756 fl gq 0x228a2966 11 [] Wp ds=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma qz:a5 jl uv xu fy ix 0x24921 9 [] Wq dt=true:=by decide +kernel
lemma By:V jl dt 9:=c8 (a7 (O (G (I a9))) (G (F (F f2)))) (E Gk (E (a8 (O (H (F (F Y)))) u0) (E (a8 (O (H (F (F Y)))) G0) Z))) qz
lemma q6H:V 28360417306 dt 9:=a3 (a4 0x4c754958a) Za
abbrev Qm:=k9 c4 ij Ws dt
abbrev zI:=u7 c4 ij jd fp il
abbrev q18:List g7:=[⟨0,qaE 0x289e39259a28e3 (f6 Qm),Qm⟩]
lemma q10:q18.all (zI 14)=true:=by decide +kernel
lemma aR:V ts ed 10:=a3 (a4 0x3c06c424544674a610) (c8 (O (I (G k5))) (E bO Z) (H (I q4)))
lemma aS:V kx dp 9:=a3 (a4 0x7c14c26437c58475486c964b88d58e70f1118d35d47557d7) Q7
lemma T8:c9 rj 5:=d4 (a3 (a4 0x44e75a8e0) (b7 Ax))
set_option maxHeartbeats 0 in
lemma q11:a5 iv si rb fl gq 0x219628a4 10 [63,fv,fr,fq] Xa dk=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma q12:a5 iw sk rc fx gj 0x863963823 10 [] Xc dj=true:=by decide +kernel
lemma F6:c9 gh 8:=d4 (a3 (a4 0x7c14c23437c58075083894cb88d58e40f1118d95da11b7dd) (b7 aO))
set_option maxHeartbeats 0 in
lemma q13:a5 5592405 5260624 331781 gv 32 33 7 [] Xg dg=true:=by decide +kernel
lemma aT:V 5592405 dg 7:=c8 (N (G (F k5))) (E (a3 (a4 0x318930f) U5) Z) q13
set_option maxHeartbeats 0 in
lemma q14:a5 iw sk rc fx gf 0x238a2865923 10 [63,fv,fm,fq] Xh dk=true:=by decide +kernel
lemma aU:V vm dq 7:=a3 (a4 vb) Yt
lemma He:c9 460062747 6:=d4 (a3 (a4 0x460071090cb64c60d70f6d14d2595597) (b7 C0))
lemma r5:c9 ky 6:=d4 (a3 (a4 0x8351531835939b41c) (b7 He))
lemma Bz:V jl dh 8:=c8 (a7 (O (G (I a9))) (G (F (H f2)))) (E (X 4091 K5) (E (X 4091 x8) (E (X 4091 C4) (E Zl (E (X 4091 r5) Z))))) (H (I q5))
lemma aV:V ir dq 9:=a3 (a4 kt) T7
set_option maxHeartbeats 0 in
lemma q15:a5 ir tj xy fs ix 0x228e2 9 [fg,fo,fh,fe] Xo dg=true:=by decide +kernel
lemma Ca:V gh dm 9:=a3 (a4 px) (g1 (b5 fe (N (H (H (H b6)))) (b3 (a7 (O (H (G a9))) (F (F (H f2)))) (E Xx Z) (I (I q5))) (b4 (O (G (I (G Y)))) (b5 fo (N (F (H (H b6)))) (b3 (a7 (O (H (G a9))) (H (F (H f2)))) (E (a8 (O (F (F (G b6)))) U4) (E (a8 (O (I (F (H b6)))) Bv) (E (a8 (O (I (F (H b6)))) U1) Z))) (G (G q6))) (b4 (O (H (H (H b6)))) (b5 fg (N (G (F (F Y)))) (b3 (a7 (O (H (G a9))) (I (F (H f2)))) (E (a8 (O (G (F (F Y)))) R3) (E (a8 (N (I (G (F Y)))) H9) (E (X 3965 z4) Z))) (F (G q6))) (b4 (O (F (H (H b6)))) (b5 fh (O (G (H (H b6)))) (l8 [fg,fo,fe] (a8 (N (I (F (H b6)))) aV)) (b4 (N (G (H (H b6)))) (b3 (a7 (O (H (G a9))) (G (H (H f2)))) (E U4 (E (X 4093 z4) (E H9 Z))) q15))))))))))
lemma aW:V kx dq 9:=a3 (a4 aa8) Ca
set_option maxHeartbeats 0 in
lemma q16:a5 vx 2833383474 60432162824 fx gf 0x208618a3924 10 [] Xp dq=true:=by decide +kernel
lemma aX:V rh dm 9:=a3 (a4 tn) Ca
lemma aY:c9 lu 5:=d4 (a3 (a4 ym) (b7 F3))
lemma Cb:c9 td 7:=d4 (a3 (a4 0x64d68e710) (b7 z3))
lemma Oz:V oy dv 8:=a3 (a4 0x5c18c24444cd7ce4d05d155f8603e20e3) Xv
lemma Pa:V 10740080640 di 4:=a3 (a4 0x7c1843) Hi
lemma Pb:c9 s8 8:=d4 (a3 (a4 yl) (b7 L4))
lemma E3:V ut dl 7:=a3 (a4 0x31054cd50e48f5911d921a19b29d) Cj
lemma Eq:V jr el 7:=a3 (a4 0x6817026c470d6ce0d06df0e03e2) Fy
lemma Er:V lu dj 6:=a3 (a4 0x6536946d505f0a00e1) N0
set_option maxHeartbeats 0 in
lemma iM:a5 iq sj ro gm ix xt 9 [fg,fh,ff] Kn dj=true:=by decide +kernel
lemma Pc:V iq dj 9:=g1 (b5 fg (N (F (H (G Y)))) (b3 (a7 (O (H (I a9))) (I (I (H f2)))) (E (a3 (a4 ym) Eq) Z) (G (H q6))) (b4 (O (I (G (G Y)))) (b5 fh (O (F (I (H b6)))) (b3 (a7 (O (H (I a9))) (G (G (I f2)))) (E (a8 (O (H (I (I Y)))) L3) (E (a8 (N (F (I (I Y)))) Bs) (E (a8 (N (F (I (I Y)))) Er) Z))) (F (H q6))) (b4 (N (F (I (H b6)))) (b5 ff (N (H (H (G Y)))) (b3 (a7 (O (H (I a9))) (F (G (I f2)))) (E Eq Z) (H (H q6))) (b4 (N (G (I (H b6)))) (b3 (a7 (O (H (I a9))) (H (G (I f2)))) (E Er (E Bs (E (X 4094 H1) Z))) iM)))))))
lemma Pd:V iq dw 9:=a3 (a4 0x6816427036c480d7ce88f850) Pc
set_option maxHeartbeats 0 in
lemma iN:a5 ia oj nl ga gw 0x9259658e28e28a3 11 [fr,fg,fo,fh,ff,fe] Kp b9=true:=by decide +kernel
lemma Es:c9 ia 11:=d4 (g1 (b5 fg (N (I (G (H Y)))) (b3 (a7 (N (G (I a9))) (H (F (F f2)))) (E Au (E aS Z)) (I (I q4))) (b4 (O (I (G (G Y)))) (b5 ff (N (F (F (H Y)))) (b3 (a7 (N (G (I a9))) (I (F (F f2)))) (E (a3 (a4 yl) S3) Z) (G (G q5))) (b4 (O (G (G (I b6)))) (b5 fe (O (H (F (H Y)))) (b3 (a7 (N (G (I a9))) (I (G (H f2)))) (E (g1 (b5 fr (O (F (F (H b6)))) (b3 (a7 (O (F (I a9))) (G (H (F f2)))) (E (a3 (a4 tn) R4) Z) (F (G q5))) (b4 (N (G (I (I Y)))) (b5 fq (N (H (I (F Y)))) (b3 (a7 (O (F (I a9))) (F (H (F f2)))) (E (a3 (a4 0x8c04411447457c634744a64b84c3cd0d06d1) T5) Z) (H (G q5))) (b4 (N (G (F (H b6)))) (b5 fv (N (G (I (F Y)))) (l8 [fr,fq] (c8 (a7 (O (F (I a9))) (H (H (F f2)))) (E R4 Z) (I (G q5)))) (b4 (N (H (H (H Y)))) (b5 63 (N (I (I (F Y)))) (b3 (a7 (O (F (I a9))) (I (H (F f2)))) (E (a3 (a4 0x7024036ce754455156) S2) Z) (G (F q5))) (b4 (O (G (F (H b6)))) (b3 (a7 (O (F (I a9))) (G (I (F f2)))) (E (X 2047 T8) (E Hu (E Cj (E R6 (E (c8 (N (I (G k5))) (E R6 (E (X 2047 T8) Z)) (F (F q5))) Z))))) q11)))))))))) (E (g1 (b5 63 (N (I (I (F Y)))) (l8 [] (a8 (N (I (F (G Y)))) (c8 (a7 (N (F (I a9))) (F (I (F f2)))) (E (X 4094 C1) (E Fr (E Fq (E U2 (E (a3 (a4 0x4023c33844458a0) Zt) (E (c8 (O (G (F k5))) (E Fo (E U2 Z)) (H (F q5))) Z)))))) q12))) (b4 (O (G (G (H Y)))) (b5 fq (N (H (I (F Y)))) (b3 (a7 (N (F (I a9))) (H (I (F f2)))) (E (a3 (a4 0x8c04411445c57c634744a4cb84c3cd0d0551) T5) Z) (I (F q5))) (b4 (O (I (I (F Y)))) (b5 fm (O (H (F (H b6)))) (b3 (a7 (N (F (I a9))) (G (G (H f2)))) (E (c8 (a7 (O (I (H a9))) (I (I (F f2)))) (E (a8 (N (G (I (G Y)))) Bw) (E (X 2039 o2) (E (a8 (O (F (I (G Y)))) Aq) (E (a8 (N (G (I (G Y)))) E8) Z)))) (G (H q5))) Z) (F (H q5))) (b4 (N (H (F (H b6)))) (b5 fv (N (G (I (F Y)))) (b3 (a7 (N (F (I a9))) (F (G (H f2)))) (E R4 Z) (H (H q5))) (b4 (N (F (F (H b6)))) (b3 (a7 (N (F (I a9))) (H (G (H f2)))) (E (X 2047 r4) (E (X 2047 o2) (E R6 (E (X 2047 F6) (E Aq (E (a3 (a4 0x3404c20444465c814a3cc54e0d00d2594056) aT) (E (c8 (O (F (F k5))) Z (I (H q5))) Z))))))) q14)))))))))) Z)) (G (I q5))) (b4 (N (I (I (H b6)))) (b5 fh (O (I (F (H Y)))) (b3 (a7 (N (G (I a9))) (F (H (H f2)))) (E (c8 (O (H (F k5))) (E (X 3583 o2) (E (X 3583 T8) (E L3 (E aU (E (c8 (N (F (F k5))) (E L3 (E (X 3583 T8) Z)) (F (I q5))) (E (a3 (a4 0x3407c14c27c44468c75c814a3cc84d54e0d00d28935947d6) Bz) (E aW Z))))))) q16) Z) (H (G q6))) (b4 (O (I (I (H b6)))) (b5 fo (N (G (F (H Y)))) (b3 (a7 (N (G (I a9))) (H (H (H f2)))) (E aX (E Ca Z)) (I (G q6))) (b4 (N (H (I (H b6)))) (b5 fr (N (H (G (F b6)))) (b3 (a7 (N (G (I a9))) (I (G (I f2)))) (E (X 4079 Be) (E (X 4079 A9) (E (X 4079 M7) (E (X 4079 H5) (E (X 4079 aY) (E (X 4079 T8) (E (X 4079 Cb) (E Pd Z)))))))) (I (H q6))) (b4 (O (H (I (H b6)))) (b3 (a7 (N (G (I a9))) (G (F (I f2)))) (E (b7 Be) (E (b7 A9) (E (b7 M7) (E (b7 Cb) (E (a3 [] (b7 Hd)) (E (a3 [] (b7 z3)) (E (a3 (a4 0x8a159540f) (b7 o2)) (E (a3 [] (b7 F3)) (E (a3 [] (b7 C4)) (E (a3 (a4 0x5547517106ce64d0c2) (b7 r4)) Z)))))))))) iN))))))))))))))
lemma Et:V ft dl 11:=a3 (a4 ld) Gg
lemma Z3:V tg dl 7:=a3 (a4 0x1c01812c22841484d25d4) E3
set_option maxHeartbeats 0 in
lemma iO:a5 14421495 13632882 788613 mw gr 0x924861 9 [] Kq ds=true:=by decide +kernel
lemma Pe:V vs dg 6:=a3 (a4 0x2c0441307) R2
lemma Pf:V uz dg 9:=c8 (N (I (F k5))) (E Pe (E (a3 (a4 0x1c01812c32841494d25d5) (c8 (O (I (F k5))) (E U7 (E U2 Z)) (H (I q6)))) (E bJ (E Z4 (E Cg (E (a3 (a4 0x2814035842c74495ca2cd2cf4d019f3214a2) Yt) Z)))))) (I (I q6))
lemma P8:V jl dj 9:=a3 (a4 0x1c018128420508b34c3914d2517) Pf
set_option maxHeartbeats 0 in
lemma iP:a5 ie oc sf fl il 0x218659228a38e4 10 [63,4032,fv,fm] Kw dl=true:=by decide +kernel
lemma Pg:V ie dl 10:=g1 (b5 fm (N (F (I (G b6)))) (b3 (a7 (N (H (I a9))) (F (F (I f2)))) (E (c8 (N (H (F k5))) (E (a8 (N (H (F (G Y)))) Z3) (E (a8 (N (H (F (G Y)))) E3) (E (a8 (O (I (F (G Y)))) K1) (E (a8 (O (I (F (G Y)))) Bj) Z)))) iO) Z) (G (I q6))) (b4 (N (F (G (F b6)))) (b5 fv (O (H (H (H Y)))) (b3 (a7 (N (H (I a9))) (H (F (I f2)))) (E By Z) (F (I q6))) (b4 (O (H (G (I b6)))) (b5 63 (O (F (G (I b6)))) (b3 (a7 (N (H (I a9))) (I (F (I f2)))) (E (X 3070 x8) (E (X 3070 r4) (E (X 3070 M0) (E (a8 (N (G (F (G Y)))) E3) (E (a8 (N (G (F (G Y)))) Z3) (E (X 3070 P7) (E (a8 (N (G (F (G Y)))) t8) (E (X 3070 p0) (E (X 3070 o9) (E (a8 (N (G (G (I b6)))) P8) Z)))))))))) (G (G q7))) (b4 (N (F (G (I b6)))) (b5 4032 (O (F (H (H Y)))) (b3 (a7 (N (H (I a9))) (G (H (I f2)))) (E (X 3069 x8) (E (X 3069 r4) (E (X 3069 M0) (E (a8 (N (F (F (G Y)))) E3) (E (a8 (N (F (F (G Y)))) Z3) (E (X 3069 P7) (E (a8 (N (F (F (G Y)))) t8) (E (X 3069 p0) (E (X 3069 o9) (E (a8 (O (F (F (G Y)))) Pf) Z)))))))))) (F (G q7))) (b4 (O (F (H (F b6)))) (b3 (a7 (N (H (I a9))) (F (H (I f2)))) (E (X 3071 x8) (E (X 3071 r4) (E (X 3071 M0) (E E3 (E Z3 (E (X 3071 P7) (E t8 (E (X 3071 p0) (E (X 3071 o9) Z))))))))) iP)))))))))
set_option maxHeartbeats 0 in
lemma iQ:a5 jq ue ua ga gq 0x238e69a4 11 [4032,fv,fm,fr] Kz dl=true:=by decide +kernel
lemma Eu:c9 sg 5:=d4 (a3 (a4 0x20a312353396822) (b7 S5))
lemma Ph:V tb ds 8:=c8 (O (G (H k5))) (E (a8 (O (I (F (G Y)))) Q6) (E (X 3063 S5) Z)) (H (F q7))
lemma mO:V 16357848000 dp 9:=a3 (a4 0x38680768978d60f6128536946d5661) Hg
lemma Z5:V xx dm 4:=a3 (a4 0x5064874cb80c78d7d1) Fw
lemma Pi:V s7 dz 8:=a3 (a4 0x39151769d823) (c8 (N (G (H k5))) (E (X 2039 o2) Z) (I (F q7)))
lemma Z6:c9 sw 7:=d4 (a3 (a4 0x3407c14c37c44468c75c914a78d48f7907928935957d6) (b7 Zj))
abbrev Jw:=k9 c4 ij Lb dl
abbrev hX:=u7 c4 ij jd fp gb
abbrev Em:List g7:=[⟨0,qaE um (f6 Jw),Jw⟩]
abbrev Ek:=Em.flatMap (fun s=>u6 c4 fp gb 13 (true,s))
abbrev Eg:=Y3 c4 ij jd fp gb 13
set_option maxHeartbeats 0 in
lemma gG:(Ek.take 12).all (Eg)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma gH:(Ek.drop 12).all (Eg)=true:=by decide +kernel
lemma hH:Ek.all (Eg)=true:=Ck gG gH
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma iR:Em.all (hX 14)=true:=V4 c4 ij jd fp gb 11 Em (by decide +kernel) hH
set_option maxHeartbeats 0 in
lemma iS:a5 ke vr wf iz 0 0 8 [] d7 ey=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma iT:a5 ma yc wc fy gr 0x8618e3 10 [] Lc fa=true:=by decide +kernel
lemma Pj:V ma fa 10:=c8 (O (F (H k5))) (E (a8 (O (G (F (I b6)))) Ga) (E (a8 (O (G (F (I b6)))) L3) (E (a8 (N (G (F (I b6)))) Hl) (E (a3 (a4 0x2c22442857486ca70b6ce0d02518e0862863) (c8 (a7 (O (F (F a9))) (G (G (G f3)))) Z iS)) Z)))) iT
set_option maxHeartbeats 0 in
lemma iU:a5 wq 2158101026 42950240392 jm il 0x258e2865965961 10 [] Ld dv=true:=by decide +kernel
lemma Pk:V wq dv 10:=c8 (N (F (H k5))) (E (a3 (a4 0x5414c35c53cd25f1e12e3) Ye) (E (a8 (O (F (F (I Y)))) Hi) (E (a8 (O (F (I (I Y)))) M5) (E (a8 (O (F (I (I Y)))) Bp) (E (a8 (O (F (F (I Y)))) Pa) (E Oz (E (a8 (O (F (F (I Y)))) R8) (E (a8 (O (F (F (I Y)))) Bw) (E (a8 (O (F (F (I Y)))) (a3 (a4 0xc24cd54e860) Hw)) Z))))))))) iU
set_option maxHeartbeats 0 in
lemma iV:a5 gp lm la fs gq 0x24962862 10 [] Lf eb=true:=by decide +kernel
lemma Ev:V gp eb 10:=c8 (a7 (N (G (F a9))) (F (G (G f3)))) (E I0 (E L5 (E (a8 (N (G (H (H Y)))) S0) (E (a8 (N (G (H (H Y)))) i1) (E (X 3579 w4) Z))))) iV
lemma Pl:V ph ex 9:=a3 (a4 0x6007026c474528824a60c6ce0d0751) Ho
set_option maxHeartbeats 0 in
lemma iW:a5 sx 2147615858 52613429377 fs gj 0x921862961 10 [] Lg ea=true:=by decide +kernel
lemma Ew:V sx ea 10:=c8 (N (H (H k5))) (E T5 (E (a8 (N (G (F (I Y)))) M1) (E (a3 (a4 0x3407c17c44468c714a78d7907928937d6) Gk) (E (a3 (a4 0x1412c778c8cd8907d1) T5) (E (a8 (N (G (F (I Y)))) Bd) (E (a3 (a4 0x8e25914cd48c144) Gi) Z)))))) iW
set_option maxHeartbeats 0 in
lemma iX:a5 ft jg iy fk gf 0x268a28e3925 11 [fj,fg,fh,ff,fe] Lj di=true:=by decide +kernel
lemma Pm:U ft di 11 [fj,fg,fh,ff,fe]:=b3 (a7 (O (H (F a9))) (F (F (G f3)))) (E (X 4087 o2) (E (X 4087 T4) (E S9 (E R8 (E Gy (E (X 4087 L8) (E Bj Z))))))) iX
lemma Pn:V ft di 11:=g1 (b5 fj (O (F (G (F b6)))) (l8 [] (a8 (O (G (H (I b6)))) Ge)) (b4 (O (G (G (I Y)))) (b5 fg (N (F (H (I b6)))) (b3 (a7 (O (H (F a9))) (H (G (G f3)))) (E (a3 (a4 0x7c67878cb4cc48d5d1) Bh) Z) (F (H q7))) (b4 (O (I (I (H Y)))) (b5 ff (O (G (G (F b6)))) (l8 [fj,fg] (a8 (N (H (F (G Y)))) Et)) (b4 (N (H (I (H Y)))) (b5 fe (O (I (I (G b6)))) (b3 (a7 (O (H (F a9))) (I (G (G f3)))) (E (a8 (O (F (I (G Y)))) Gc) Z) (H (H q7))) (b4 (O (F (H (I b6)))) (b5 fh (N (F (F (I Y)))) (b3 (a7 (O (H (F a9))) (G (F (G f3)))) (E (a3 (a4 yo) Zf) Z) (I (H q7))) (b4 (N (G (H (I b6)))) Pm))))))))))
lemma Po:V ft dq 11:=a3 (a4 ld) Pn
lemma Ex:c9 xf 8:=d4 (a3 (a4 0xc20031054cd54e48f5911d32541952978607a18a3) (b7 Hd))
lemma Z7:V vp ec 8:=a3 (a4 0x318930f) L5
lemma Pp:V pd du 8:=a3 (a4 0x48c4cd50e5d1) Z7
lemma Ey:c9 rz 7:=d4 (a3 (a4 0xc224848c4cd54e5d1) (b7 F0))
lemma Ez:c9 pd 7:=d4 (a3 (a4 0x48c4cd50e5d1) (b7 F0))
set_option maxHeartbeats 0 in
lemma iY:a5 gg ju lk fx gq 0x218a2961 10 [63,fj,fg,fo,fh,fe] Ll di=true:=by decide +kernel
lemma Fa:c9 24696157655 8:=d4 (a3 (a4 0x330f1d32141952967a1) (b7 Pb))
lemma Fb:c9 jb 8:=d4 (a3 (a4 0x3c02410c25444462c71485ca34c2cd24e4d02de45f3e04a2) (b7 Fa))
lemma Z8:V sh dp 9:=a3 (a4 0x4984d951a55b01e05f0a00e1) mO
set_option maxHeartbeats 0 in
lemma iZ:a5 gg ju lk fx gf 0x248629648e2 10 [63,fm,fj,fg,fo,fh,fe] Ln dh=true:=by decide +kernel
lemma Pq:V jb dg 9:=c8 (a7 (N (I (I a9))) (I (G (F f3)))) (E Hs (E H9 (E Pe (E (X 4093 Ey) (E Gd Z))))) (I (F q8))
lemma jA:a5 gg ju lk fx gr 0x8628e4 10 [63,4032,fv,fm,fg,fh,fe] Lq dm=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma jB:a5 gg ju lk fx gw 0x8e49228a29248e2 10 [63,4032,fv,fm,fg,fo,fh,fe] Lr b9=true:=by decide +kernel
lemma P9:c9 gg 10:=d4 (g1 (b5 63 (N (G (G (H Y)))) (b3 (a7 (N (H (G a9))) (H (F (G f3)))) (E Q7 (E Cd Z)) (G (I q7))) (b4 (O (G (G (H Y)))) (b5 fm (N (G (F (F b6)))) (b5 fg (N (F (H (I b6)))) (b3 (a7 (N (H (G a9))) (I (F (G f3)))) (E (a3 (a4 0x1c01812c22054cc48d5ce511) Z7) Z) (F (I q7))) (b4 (O (G (I (I b6)))) (b5 fj (O (F (G (F b6)))) (b3 (a7 (N (H (G a9))) (G (H (G f3)))) (E Pp Z) (H (I q7))) (b4 (N (I (H (I b6)))) (b5 fe (O (I (I (G b6)))) (b3 (a7 (N (H (G a9))) (F (H (G f3)))) (E Xs Z) (I (I q7))) (b4 (O (I (H (I b6)))) (b5 fh (N (F (F (I Y)))) (b3 (a7 (N (H (G a9))) (H (H (G f3)))) (E (a3 (a4 0x1412c25c400d18e4900d325455615f1e00e2) A3) Z) (G (G q8))) (b4 (N (H (H (I b6)))) (b5 fo (N (I (H (H b6)))) (b3 (a7 (N (H (G a9))) (I (H (G f3)))) (E (a3 (a4 0x1412c25c400d18e4902d321421615f1e02e2) A3) Z) (F (G q8))) (b4 (O (H (H (I b6)))) (b3 (a7 (N (H (G a9))) (G (I (G f3)))) (E (X 4087 T6) (E M2 (E (X 4087 Ey) (E (X 4087 Ez) (E M4 Z))))) iY))))))))))) (b4 (N (H (H (I Y)))) (b5 fv (N (F (G (H Y)))) (b5 fj (N (I (I (H Y)))) (b3 (a7 (N (H (G a9))) (F (I (G f3)))) (E Z7 Z) (H (G q8))) (b4 (N (H (I (I b6)))) (b5 fe (N (F (H (F Y)))) (b3 (a7 (N (H (G a9))) (H (I (G f3)))) (E Fs Z) (I (G q8))) (b4 (O (H (I (I b6)))) (b5 fh (N (I (H (F Y)))) (b3 (a7 (N (H (G a9))) (I (I (G f3)))) (E L5 Z) (G (F q8))) (b4 (N (F (I (I b6)))) (b5 fo (O (G (H (F Y)))) (b3 (a7 (N (H (G a9))) (G (G (F f3)))) (E Fm Z) (F (F q8))) (b4 (O (F (I (I b6)))) (b5 fg (N (G (H (F Y)))) (b3 (a7 (N (H (G a9))) (F (G (F f3)))) (E (X 3963 B9) (E (X 3963 C0) (E (X 3963 y3) (E (a8 (N (H (F (F Y)))) Az) (E (X 3963 F0) (E (X 3963 Fb) (E (X 3963 K5) (E (a8 (O (I (F (F Y)))) Z8) (E (a8 (O (I (F (F Y)))) R3) Z))))))))) (H (F q8))) (b4 (N (G (I (I b6)))) (b3 (a7 (N (H (G a9))) (H (G (F f3)))) (E (X 4091 B9) (E (X 4091 C0) (E (X 4091 y3) (E Az (E (X 4091 F0) (E (X 4091 Fb) (E (X 4091 K5) Z))))))) iZ))))))))))) (b4 (O (H (H (F b6)))) (b5 4032 (O (G (H (H Y)))) (b3 (a7 (N (H (G a9))) (G (F (F f3)))) (E N2 (E Pq Z)) (G (H q8))) (b4 (O (F (H (F b6)))) (b5 fh (O (I (F (H Y)))) (b3 (a7 (N (H (G a9))) (F (F (F f3)))) (E aV Z) (F (H q8))) (b4 (O (N (G (G e4)))) (b5 fg (N (I (G (H Y)))) (b3 (a7 (N (H (G a9))) (H (F (F f3)))) (E Z8 Z) (H (H q8))) (b4 (O (G (G e4))) (b5 fe (O (H (F (H Y)))) (b3 (a7 (N (H (G a9))) (I (F (F f3)))) (E Ht Z) (I (H q8))) (b4 (N (I (I (I b6)))) (b5 fo (N (G (F (H Y)))) (b3 (a7 (N (H (G a9))) (G (H (F f3)))) (E (X 3839 u9) (E Bv (E (X 3839 F0) (E Go Z)))) jA) (b4 (O (I (I (I b6)))) (b3 (a7 (N (H (G a9))) (F (H (F f3)))) (E (b7 F0) (E (b7 A6) (E (b7 y3) (E (b7 v0) (E (b7 B9) (E (b7 Ez) (E (b7 Ey) (E (b7 z4) (E (b7 R9) (E (b7 C0) Z)))))))))) jB))))))))))))))))))
lemma Z9:c9 vj 10:=d4 (a3 (a4 0x6126536946d5757) (b7 P9))
set_option maxHeartbeats 0 in
lemma jC:a5 jb tm xv fs ix 0x22922 9 [fj,fg,fh,fe] Lw dj=true:=by decide +kernel
lemma Pr:V jb dj 9:=g1 (b5 fh (O (F (I (H b6)))) (b3 (a7 (N (I (I a9))) (H (H (F f3)))) (E (a3 (a4 0x5414c25c50d955a5dd25f1e02e3) Av) Z) (G (I q8))) (b4 (O (H (F (I Y)))) (b5 fj (H (F (G e4))) (b3 (a7 (N (I (I a9))) (I (H (F f3)))) (E (a8 (N (N (G (G e4)))) U7) (E (a8 (N (G (F (I Y)))) R2) Z)) (F (I q8))) (b4 (I (F (G e4))) (b5 fe (N (I (H (G Y)))) (b3 (a7 (N (I (I a9))) (G (I (F f3)))) (E (a8 (N (I (F (G Y)))) I1) (E (a8 (N (F (G (F Y)))) (a3 (a4 0x1812c224400d14e0d04935d4556) H0)) Z)) (H (I q8))) (b4 (F (F (G e4))) (b5 fg (N (F (H (G Y)))) (b3 (a7 (N (I (I a9))) (F (I (F f3)))) (E (a3 (a4 0xc200304454e48f4d025a19b1dc) Eq) Z) (I (I q8))) (b4 (G (F (G e4))) (b3 (a7 (N (I (I a9))) (H (I (F f3)))) (E I1 (E At (E U7 Z))) jC)))))))))
lemma Fc:V 29444015835 dq 9:=a3 (a4 0x8406c12457c66476c964b78c60d84f7d1892713115297) Pr
lemma Ps:V me dj 7:=a3 (a4 0x3c744934b84d8cf7d10d3155057) R8
set_option maxHeartbeats 0 in
lemma jD:a5 gp lm la fs ix 0x22863 9 [fg,fo,fh,fe] Lz dj=true:=by decide +kernel
lemma Pt:V gp dj 9:=g1 (b5 fe (N (I (H (G Y)))) (b3 (a7 (N (G (F a9))) (I (I (F f3)))) (E (a3 (a4 0x38134244480d7ce8d08137d415621f1e02e2) A3) Z) (G (G q9))) (b4 (O (G (I (G Y)))) (b5 fh (O (F (I (H b6)))) (l8 [fe] (a8 (O (H (I (I Y)))) Yi)) (b4 (O (G (I (F Y)))) (b5 fo (N (G (H (G Y)))) (b3 (a7 (N (G (F a9))) (G (G (H f3)))) (E (a3 (a4 0x3813424458077c88cb35939a45d) (c8 (O (I (H k5))) (E Av Z) (F (G q9)))) Z) (H (G q9))) (b4 (O (I (H (F Y)))) (b5 fg (N (F (H (G Y)))) (b3 (a7 (N (G (F a9))) (F (G (H f3)))) (E (X 3966 Aw) (E (a8 (O (G (H (F b6)))) Ps) (E (a8 (O (G (H (F b6)))) Fp) (E (a8 (O (G (H (G Y)))) Ft) (E (a8 (O (G (H (G Y)))) R3) Z))))) (I (G q9))) (b4 (N (H (H (F Y)))) (b3 (a7 (N (G (F a9))) (H (G (H f3)))) (E (X 4094 Aw) (E Ps (E Fp Z))) jD)))))))))
abbrev Jx:=k9 c4 ij Ma dq
abbrev hY:=u7 c4 ij jd fp ve
abbrev kG:List g7:=[⟨0,qaE vd (f6 Jx),Jx⟩]
set_option maxHeartbeats 0 in
lemma jE:kG.all (hY 14)=true:=by decide +kernel
lemma Pu:V 922750455 eu 10:=a3 (a4 0x1812c21c328420500718960d74e64f710691) Xw
set_option maxHeartbeats 0 in
lemma jF:a5 gi kq kg gl gf 0x228a69a5964 11 [] Mb dv=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma jG:a5 tc ye 22549442565 gm ix 0x21863 9 [] Me ea=true:=by decide +kernel
lemma jH:a5 nv yd wz iu ix 0x22822 9 [] Mi dh=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma jI:a5 pn zx zq gc gq 0x228a58a0 9 [] Mj ec=true:=by decide +kernel
lemma Pv:V 28998219483 dn 9:=a3 (a4 0x3407c11c24c37c478d18e48f7907928932945957d679885925a7db89c) (g1 (b5 fj (N (I (I (H Y)))) (b3 (O (F (I k5))) (E (X 4027 A9) (E (X 4027 r5) (E (X 4027 L9) (E (a8 (N (I (F (I Y)))) H7) (E (a3 [] (b7 He)) Z))))) jI) (b4 (O (G (G (I Y)))) (b3 (N (F (I k5))) (E (X 4091 A9) (E (X 4091 r5) (E (X 4091 L9) Z))) (F (H q9))))))
set_option maxHeartbeats 0 in
lemma jJ:a5 gi kq kg gl gf 0x21862965922 11 [63,4032,fm,fq] Ml ec=true:=by decide +kernel
lemma Pw:V aa1 dn 9:=c8 (O (H (I k5))) (E Gl (E (X 4031 r5) (E (X 4031 K5) (E (X 4031 u9) (E (X 4031 Zj) Z))))) (H (H q9))
set_option maxHeartbeats 0 in
lemma jK:a5 gi kq kg gl gw 0x9e18a19649a28e4 11 [63,4032,fv,fm,fq] Mn dn=true:=by decide +kernel
lemma Px:V gi dn 11:=g1 (b5 63 (O (I (H (I Y)))) (l8 [] (a8 (N (N (G (G e4)))) (c8 (a7 (G j7) (F (F (H f3)))) (E Cd (E P8 Z)) (G (F q9))))) (b4 (O (G (G (H Y)))) (b5 fq (I (I (G e4))) (l8 [63] (a8 (N (N (H (G e4)))) (c8 (a7 (G j7) (H (F (H f3)))) (E Hg (E (a3 (a4 0x7807c180288328940f595) Cd) Z)) (F (F q9))))) (b4 (O (I (I (F Y)))) (b5 fm (O (H (H (I Y)))) (b3 (a7 (G j7) (I (F (H f3)))) (E (c8 (O (G (I k5))) (E (a3 (a4 0x4805014c258478c80d7ce890) (c8 (N (I (H k5))) (E Gi (E (a3 (a4 0x5818834c77c958a48d78f01051f8210a2) Bg) (E (a8 (N (N (G (G e4)))) S7) Z))) jG)) Z) (H (F q9))) Z) (I (F q9))) (b4 (N (H (F (H b6)))) (b5 4032 (O (F (H (I Y)))) (b3 (a7 (G j7) (G (H (H f3)))) (E (a3 (a4 0x31054cd48f5911d31952977a18a3) Oz) Z) (G (H q9))) (b4 (H (I (G e4))) (b5 fv (O (G (H (I Y)))) (b3 (a7 (G j7) (F (H (H f3)))) (E (a8 (G (I (G e4))) Bz) (E (a8 (N (I (F (I Y)))) H7) (E (X 4027 K5) (E (X 4027 Eu) (E (X 4027 Fa) (E (a8 (G (I (G e4))) (c8 (N (G (I k5))) (E p5 (E (X 4091 Pb) (E (X 4091 r5) Z))) jH)) (E (a8 (N (I (F (I Y)))) Pv) Z))))))) jJ) (b4 (F (I (G e4))) (b3 (a7 (G j7) (H (H (H f3)))) (E H7 (E Gl (E (X 4031 (d4 (a3 (a4 0x83209515821) (b7 Ex)))) (E (X 4031 A8) (E (X 4031 r5) (E (X 4031 u9) (E Pv (E (X 4031 Fa) (E Pw (E (a3 (a4 0x8e28607566956121440c2) (b7 Zd)) Z)))))))))) jK)))))))))))
lemma Fd:V s8 dm 9:=a3 (a4 0xc00835464c750958a3d835939b41c85e821) Fc
set_option maxHeartbeats 0 in
lemma jL:a5 gi kq kg gl gf 0x239629a4965 11 [fj,fg,fo,fh,ff] Mp di=true:=by decide +kernel
lemma Py:V gi di 11:=g1 (b5 fh (N (F (F (I Y)))) (b3 (a7 (G j7) (G (F (H f3)))) (E (a8 (O (F (F (I Y)))) U3) (E (X 3575 y3) (E (a8 (O (F (F (I Y)))) Bq) (E (a8 (O (F (F (I Y)))) Hp) (E (a8 (O (F (F (I Y)))) Pa) (E (a3 (a4 0x24a3d055601e05f0a00e2) Ph) (E (a3 (a4 yo) Ph) Z))))))) jF) (b4 (O (H (F (I Y)))) (b5 fj (O (F (G (F b6)))) (l8 [fh] (a8 (O (G (H (I b6)))) Px)) (b4 (I (F (G e4))) (b5 ff (O (G (G (F b6)))) (b3 (a7 (G j7) (I (H (H f3)))) (E A3 Z) (I (H q9))) (b4 (G (F (F e4))) (b5 fo (N (I (H (H b6)))) (b3 (a7 (G j7) (G (I (H f3)))) (E (a8 (N (G (F (G b6)))) Fd) Z) (G (I q9))) (b4 (N (N (G (F e4)))) (b5 fg (N (F (H (I b6)))) (b3 (a7 (G j7) (F (I (H f3)))) (E (a8 (O (G (F e4))) Z8) Z) (F (I q9))) (b4 (O (N (G (F e4)))) (b3 (a7 (G j7) (H (I (H f3)))) (E (X 4087 S6) (E (X 4087 C5) (E Ar (E Hi (E (g1 (b5 ff (O (G (G (F b6)))) (b3 (a7 (O (G (I a9))) (I (H (H f2)))) (E (a8 (O (I (F (G Y)))) K1) (E (X 3063 A8) (E (X 3063 r5) (E (X 3063 u9) (E (a8 (N (H (F (G Y)))) E3) Z))))) (G (F q6))) (b4 (N (G (G (F Y)))) (b5 fo (N (I (H (H b6)))) (b3 (a7 (O (G (I a9))) (G (I (H f2)))) (E (a8 (O (G (F (G b6)))) K1) (E (X 3831 A8) (E (X 3831 r5) (E (X 3831 u9) (E (a8 (N (G (F (G b6)))) H0) Z))))) (F (F q6))) (b4 (O (G (I (H b6)))) (b5 fj (O (F (G (F b6)))) (b3 (a7 (O (G (I a9))) (F (I (H f2)))) (E (a8 (N (H (F (I Y)))) K1) (E Gj (E (X 4023 r5) (E (X 4023 u9) Z)))) (H (F q6))) (b4 (O (I (H (H b6)))) (b3 (a7 (O (G (I a9))) (H (I (H f2)))) (E K1 (E (X 4087 A8) (E (X 4087 r5) (E (X 4087 u9) Z)))) (I (F q6)))))))))) (E Bq (E (a3 (a4 0x4805414c258478c84d7ce8900d3554) S7) Z))))))) jL)))))))))))
lemma Pz:V wk dy 10:=a3 (a4 0x8c774944a78d60f31019181369539621785961c7a2) (c8 (N (H (I k5))) (E M3 (E (X 3063 H5) (E (a8 (O (I (F (G Y)))) T0) (E (a8 (O (I (F (G Y)))) S9) (E (a8 (N (H (F (G Y)))) t8) (E (a8 (O (I (F (G Y)))) Q6) (E (a8 (N (H (F (G Y)))) Bn) Z))))))) (H (I q9)))
set_option maxHeartbeats 0 in
lemma jM:a5 im pp oq fu gf 0x248e29e69a2 12 [fr,fq] Mt dz=true:=by decide +kernel
lemma Qa:V kr dg 9:=a3 (a4 se) N2
lemma Fe:V nj dg 9:=a3 (a4 sd) Qa
lemma Qb:V 58888031616 dm 7:=a3 (a4 0x8c774a813696217899) S9
set_option maxHeartbeats 0 in
lemma jN:a5 im pp oq fu il 0x279229259659a6 12 [4032,fv,fm,fr,fq] My dm=true:=by decide +kernel
lemma Qc:V im dm 12:=g1 (b5 fr (O (G (H (G b6)))) (b3 (a7 (F j7) (I (I (H f3)))) (E (a3 (a4 0x28960c64d68e70f7514984d951a59b5dd8a1) Pz) Z) (I (I q9))) (b4 (N (G (I (I Y)))) (b5 fq (F (H (F e4))) (b3 (a7 (F j7) (G (G (I f3)))) (E (a8 (F (F (F e4))) N1) Z) (G (G r0))) (b4 (N (G (F (H b6)))) (b5 fm (O (I (F (G b6)))) (b3 (a7 (F j7) (F (G (I f3)))) (E (X 3831 Bl) (E (X 3831 A5) (E (X 3831 C5) (E (a8 (N (G (F (G b6)))) Z5) (E (a8 (N (G (F (G b6)))) Gt) (E Pi (E (a8 (N (G (F (G b6)))) (a3 (a4 0x20a516822) Bb)) Z))))))) jM) (b4 (G (H (F e4))) (b5 4032 (O (I (H (G b6)))) (b3 (a7 (F j7) (I (G (I f3)))) (E (a8 (O (F (F (G b6)))) (c8 (O (I (I k5))) (E (c8 (a7 (N (G (H a9))) (H (G (I f3)))) (E Fe (E (a3 (a4 tp) Ci) (E (a3 (a4 0x28940f595) Ci) (E (a3 (a4 0x28960c68e70f751595) Ci) (E (X 4093 T3) Z))))) (F (G r0))) Z) (H (G r0)))) Z) (I (G r0))) (b4 (I (F (F e4))) (b5 fv (O (F (H (G b6)))) (b3 (a7 (F j7) (G (F (I f3)))) (E Pz Z) (G (F r0))) (b4 (H (F (F e4))) (b3 (a7 (F j7) (F (F (I f3)))) (E (X 3839 Eu) (E (X 3839 C5) (E (X 3839 Gs) (E (X 3839 T3) (E (X 3839 F2) (E Qb (E Gt (E Gb (E (a3 (a4 0x694653612) Z5) Z))))))))) jN)))))))))))
lemma Q0:c9 rl 7:=d4 (a3 (a4 0x4cd50e5d1) (b7 Ay))
lemma Q1:c9 rm 5:=d4 (a3 (a4 0x4c75085c94cd50e2cf8e1) (b7 w4))
lemma Q3:c9 gx 10:=d4 (g1 (b5 fg (N (I (G (H Y)))) (b3 (a7 (H j7) (H (F (I f3)))) (E Ys (E Au Z)) (F (F r0))) (b4 (O (I (G (G Y)))) (b5 ff (N (F (F (H Y)))) (b5 fm (N (F (I (G b6)))) (b3 (a7 (H j7) (I (F (I f3)))) (E A3 (E (X 3063 o9) (E (a8 (N (H (F (G Y)))) u0) (E (a8 (N (H (F (G Y)))) t8) (E (X 3063 C5) (E (a8 (N (H (F (G Y)))) R7) Z)))))) (H (F r0))) (b4 (H (H (F e4))) (b3 (a7 (H j7) (G (H (I f3)))) (E (X 3071 z3) (E (X 3071 o9) (E u0 (E t8 (E (X 3071 C5) (E R7 Z)))))) (I (F r0))))) (b4 (O (G (G (I b6)))) (b5 fe (O (H (F (H Y)))) (b5 fm (O (H (F (H b6)))) (b3 (a7 (H j7) (F (H (I f3)))) (E (X 2039 Q0) (E (X 2039 o9) (E (a8 (O (F (I (G Y)))) Fz) (E (a8 (O (F (I (G Y)))) Gx) (E (a8 (O (F (I (G Y)))) Bm) (E (X 2039 Q1) (E (X 2039 F6) (E (a8 (N (G (I (G Y)))) T0) Z)))))))) (G (H r0))) (b4 (I (H (F e4))) (b3 (a7 (H j7) (H (H (I f3)))) (E (X 2047 Q0) (E (X 2047 o9) (E Fz (E Gx (E Bm (E (X 2047 Q1) (E (X 2047 F6) Z))))))) (F (H r0))))) (b4 (N (I (I (H b6)))) (b5 fo (N (G (F (H Y)))) (b3 (a7 (H j7) (I (H (I f3)))) (E Yr (E Hb Z)) (H (H r0))) (b4 (O (F (H (G Y)))) (b5 fm (N (G (F (F b6)))) (b3 (a7 (H j7) (G (I (I f3)))) (E (X 4087 z3) (E (X 4087 Q1) (E (X 4087 C5) (E (X 4087 Q0) (E (X 4087 F6) (E (X 4087 o9) (E E8 (E Ar (E (X 4087 Bc) (E T0 Z)))))))))) (I (H r0))) (b4 (G (I (F e4))) (b3 (a7 (H j7) (F (I (I f3)))) (E (b7 z3) (E (b7 Q1) (E (b7 C5) (E (b7 Q0) (E (b7 F6) (E (b7 o9) (E (b7 Bc) Z))))))) (G (I r0))))))))))))))
abbrev Jy:=k9 c4 ij Mz dz
abbrev hZ:=u7 c4 ij jd fp zz
abbrev kH:List g7:=[⟨0,qaE zy (f6 Jy),Jy⟩]
set_option maxHeartbeats 0 in
lemma jO:kH.all (hZ 14)=true:=by decide +kernel
lemma Qd:V lh et 10:=c8 (N (I (I k5))) (E (a8 (I (I (F e4))) aE) (E Av (E Xu (E (X 3951 Ax) Z)))) (F (I r0))
abbrev Jz:=k9 c4 ij Nc dm
abbrev iA:=u7 c4 ij jd fp 0x820820820820820820
abbrev kI:List g7:=[⟨0,qaE 0x9a99e19a39249658a2 (f6 Jz),Jz⟩]
set_option maxHeartbeats 0 in
lemma jP:kI.all (iA 14)=true:=by decide +kernel
lemma Qe:V re dp 11:=a3 (a4 0x8c75c974a78d48f6101918536d6899) N1
lemma Qf:V wx eo 7:=a3 (a4 0x2c778c8cd7d149e5df4e3) Bh
set_option maxHeartbeats 0 in
lemma jQ:a5 ib pu oz gm gj 0x8e48a28e2 10 [] Nd eo=true:=by decide +kernel
lemma Ff:V ib eo 10:=c8 (a7 (N (H (F a9))) (N (G (G j5)))) (E (a3 (a4 0x312353457) Qf) (E (X 3999 S4) (E Qf (E (a8 (N (N (H (G e4)))) Zc) (E (X 3999 o2) (E (c8 (O (G F8)) Z (I (I r0))) Z)))))) jQ
lemma Q2:V od dn 4:=a3 (a4 0x4805c15842c7) H6
set_option maxHeartbeats 0 in
lemma jR:a5 js 13780336 333829 gm il 0x248638a3965963 10 [] Nf ei=true:=by decide +kernel
lemma Aa:V js ei 10:=c8 (N (G F8)) (E (a8 (O (I (F (I Y)))) Cg) (E (a8 (O (I (F (I Y)))) Z4) (E (a8 (G (H (H e4))) Q2) (E (a8 (G (H (H e4))) M1) (E (a8 (O (I (F (I Y)))) Hr) (E (a8 (O (I (F (I Y)))) aT) (E (a8 (O (I (F (I Y)))) (a3 (a4 0x4412c25c430d18e490493294) H0)) (E (a8 (O (I (F (I Y)))) (a3 (a4 0x318930f) H2)) (E (X 4029 R9) Z))))))))) jR
abbrev Ka:=k9 c4 ij No dp
abbrev iB:=u7 c4 ij jd fp gj
abbrev kJ:List g7:=[⟨0,qaE 0x9258e4924 (f6 Ka),Ka⟩]
lemma jS:kJ.all (iB 14)=true:=by decide +kernel
lemma Fg:V 41876093415 ec 10:=a3 (a4 0x318930f7a1) Ev
lemma Qg:V 41886157287 du 10:=a3 (a4 0x31894cd50e48f5d17a1) Ev
lemma Ab:c9 s4 6:=d4 (a3 (a4 0x34cd50e48f5d17a1) (b7 C1))
lemma Fh:c9 wu 6:=d4 (a3 (a4 0x330f7a1) (b7 C1))
set_option maxHeartbeats 0 in
lemma jT:a5 mb kl wd fl gf 0x218a28a1920 9 [fv] Nx b9=true:=by decide +kernel
lemma Fi:c9 mb 9:=d4 (g1 (b5 fv (N (F (G (H Y)))) (b3 (O (H F8)) (E T7 (E (X 4091 A8) (E (X 4091 z3) (E (X 4091 r5) (E (X 4091 Ab) (E (X 4091 Fh) (E (X 4091 Z6) Z))))))) (I (F r3))) (b4 (N (F (H (G b6)))) (b3 (N (H F8)) (E (b7 F6) (E (b7 A8) (E (b7 z3) (E (b7 r5) (E (b7 Ab) (E (b7 Fh) (E (b7 Z6) Z))))))) jT))))
lemma Fj:V 9177315 dn 6:=a3 (a4 0x48c4cd5d1) R2
set_option maxHeartbeats 0 in
lemma jU:a5 ie oc sf fl gf 0x229659638e4 10 [63,4032,fv,fm] Oa dn=true:=by decide +kernel
abbrev hV:=k9 ic mi Ob dn
abbrev iC:=u7 ic mi lz fu gb
abbrev En:=x4 fu gb ur 13 [63,4032,fv,fm,fq] ic hV
abbrev Z2:=En.flatMap (fun s=>u6 ic fu gb 12 (true,s))
abbrev Y5:=Y3 ic mi lz fu gb 12
set_option maxHeartbeats 0 in
lemma gI:(Z2.take 10).all (Y5)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma gJ:((Z2.drop 10).take 9).all (Y5)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma gK:(Z2.drop 19).all (Y5)=true:=by decide +kernel
lemma hI:Z2.all (Y5)=true:=Ck gI (G1 gJ gK)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jV:En.all (iC 13)=true:=V4 ic mi lz fu gb 10 En (by decide +kernel) hI
lemma Qh:V wo dw 9:=a3 (a4 0xc200324818964d6ce60f7518607a1) Yk
abbrev Kb:=k9 c4 ij Oc dw
abbrev iD:=u7 c4 ij jd fp yu
abbrev kK:List g7:=[⟨0,qaE yr (f6 Kb),Kb⟩]
set_option maxHeartbeats 0 in
lemma jW:kK.all (iD 14)=true:=by decide +kernel
lemma Qi:c9 63265312442 10:=d4 (a3 (a4 0xc224864d6ce710751554860) (b7 Q3))
abbrev Kc:=k9 c4 ij Od di
abbrev iE:=u7 c4 ij jd fp gb
abbrev kL:List g7:=[⟨0,qaE uq (f6 Kc),Kc⟩]
set_option maxHeartbeats 0 in
lemma jX:kL.all (iE 14)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma jY:a5 iq sj ro gm gq 0x238a38e2 9 [] Of eb=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma jZ:a5 gu mh li fl gj 0x9a4861923 10 [fg,fo,fh,ff] Oh dh=true:=by decide +kernel
lemma Qj:V nn dp 8:=a3 (a4 0x8c75c974a89959b4e1) Hl
abbrev Kd:=k9 c4 ij Oi dh
abbrev iH:=u7 c4 ij jd fp gb
abbrev Eo:List g7:=[⟨0,qaE uo (f6 Kd),Kd⟩]
abbrev El:=Eo.flatMap (fun s=>u6 c4 fp gb 13 (true,s))
abbrev Eh:=Y3 c4 ij jd fp gb 13
set_option maxHeartbeats 0 in
lemma gL:(El.take 6).all (Eh)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma gM:(El.drop 6).all (Eh)=true:=by decide +kernel
lemma hJ:El.all (Eh)=true:=Ck gL gM
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma kA:Eo.all (iH 14)=true:=V4 c4 ij jd fp gb 11 Eo (by decide +kernel) hJ
set_option maxHeartbeats 0 in
lemma kB:a5 gy ms mu fl gn 0x8a48619269a2 11 [fj,fh,ff,fe] On dg=true:=by decide +kernel
abbrev Ke:=k9 c4 ij Oo dj
abbrev iI:=u7 c4 ij jd fp gw
abbrev kM:List g7:=[⟨0,qaE 0x9e49229e4924924 (f6 Ke),Ke⟩]
lemma kC:kM.all (iI 14)=true:=by decide +kernel
lemma Qk:V ul dg 10:=c8 (O (I F8)) (E aM (E Gd (E (a3 (a4 0x1c01812c228464c60d74e7104d25d4) S7) (E Fe Z)))) (N (F B7))
lemma Fk:c9 tq 7:=n2 (N (I F8)) (E F1 (E T4 Z)) (N (N (I B7)))
set_option maxHeartbeats 0 in
lemma kD:a5 ft jg iy fk gf 0x258638a28a5 11 [4032,fm,fq,fj,fg,fh,ff,fe] Ov dw=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma kE:a5 ft jg iy fk xo xl 11 [4032,fm,fr,fq,fj,fg,fh,ff,fe] Ow b9=true:=by decide +kernel
abbrev Kf:=k9 c4 ij Ox (B 4095)
abbrev iJ:=u7 c4 ij jd fp ig
abbrev Ep:List g7:=[⟨0,qaE ob (f6 Kf),Kf⟩]
abbrev z9:=Ep.flatMap (fun s=>u6 c4 fp ig 13 (true,s))
abbrev z7:=Y3 c4 ij jd fp ig 13
set_option maxHeartbeats 0 in
lemma gN:(z9.take 2).all (z7)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma gO:((z9.drop 2).take 6).all (z7)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma gP:((z9.drop 8).take 2).all (z7)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma gQ:((z9.drop 10).take 5).all (z7)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma gR:((z9.drop 15).take 6).all (z7)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma gS:((z9.drop 21).take 3).all (z7)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma gT:((z9.drop 24).take 5).all (z7)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma gU:((z9.drop 29).take 2).all (z7)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma gV:(z9.drop 31).all (z7)=true:=by decide +kernel
lemma hQ:z9.all (z7)=true:=Ck gN (G1 gO (G1 gP (G1 gQ (G1 gR (G1 gS (G1 gT (G1 gU gV)))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma kF:Ep.all (iJ 14)=true:=V4 c4 ij jd fp ig 11 Ep (by decide +kernel) hQ
abbrev fQ:List ℕ:=[2015,2031,2039,2043,2045,2046,2047,3039,3055,3063,3067,3069,3070,3071,3551,3567,3575,3579,3581,3582,3583,3807,3823,3831,3835,3837,3838,3839,3935,3951,3959,3963,3965,3966,3967,3999,4015,4023,4027,4029,4030,4031,4063,4079,4087,4091,4093,4094,4095]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fU:c6 c4 g8 jd fp 0 0 14 []=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma eP:(x4 fp 0 0 14 [] c4 (k9 c4 g8 [] b9)).all (fun s=>fQ.any (fun m=>s.ws.map J.tt==B m))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma eT:c9 c4 14:=eR fU i6 eP (E (j0 i6 j1 (N (I (G (G Y)))) (a8 (O (G (F (G Y)))) N1)) (E (j0 i6 j1 (O (H (F (G Y)))) bO) (E (j0 i6 j1 (N (F (I (G Y)))) (c8 (a7 (N (H (G a9))) (H (H (G f0)))) (E (a8 (N (G (I (G Y)))) C7) (E (a8 (O (F (I (G Y)))) Ht) (E (a8 (O (F (I (G Y)))) Aq) (E Xs (E Xt (E (a8 (O (F (I (G Y)))) (a3 (a4 kt) Fr)) (E (X 2039 v0) Z))))))) (N (I F9)))) (E (j0 i6 j1 (N (H (I (G Y)))) Xw) (E (j0 i6 j1 (N (I (I (G Y)))) Xy) (E (j0 i6 j1 (O (F (G (F Y)))) (a8 (N (F (G (F Y)))) Yb)) (E (j0 i6 j1 (O (H (G (F Y)))) Yb) (E (j0 i6 j1 (N (H (G (F Y)))) (a8 (O (I (G (F Y)))) N1)) (E (w5 (a7 (N (I (H a9))) (I (G (F f2)))) (E (X 3055 Yw) (E (X 3055 S1) (E (a8 (N (F (F (G b6)))) S3) (E (a8 (O (H (G (H b6)))) Gg) (E (X 3055 F5) (E (X 3055 H8) (E (a8 (O (H (G (H b6)))) aP) (E (a8 (O (H (G (H b6)))) aQ) (E (X 3055 y0) (E (a8 (N (F (F (G b6)))) Bt) Z)))))))))) qx) (E (j0 i6 j1 (N (H (G (H b6)))) (c8 (O (H (G k5))) (E (a8 (O (I (F (G Y)))) Q6) (E (X 3063 H5) (E (a3 (a4 0xc264d6ce710554860) A3) (E A3 (E S2 Z))))) qy)) (E (w5 (a7 (N (I (H a9))) (F (F (F f2)))) (E (a8 (O (H (F (F Y)))) S3) (E aJ (E (X 3067 F5) (E R5 (E (X 3067 p0) (E By (E (c8 (N (H (G k5))) (E q6H Z) (F (I q4))) (E (a8 (N (F (F (F Y)))) Zt) (E (X 3067 x9) Z))))))))) q10) (E (j0 i6 j1 (O (I (G (H b6)))) aR) (E (j0 i6 j1 (N (I (G (H b6)))) bN) (E (w5 (a7 (N (I (H a9))) (I (I (I f2)))) (E (X 3071 y0) (E (X 3071 z3) (E (X 3071 Ha) (E (a3 (a4 0xc224864d6ce710751860) R7) (E (X 3071 S1) (E (X 3071 Es) (E (X 3071 F5) (E Et (E (X 3071 H8) (E S3 (E R7 (E Pg (E (a3 (a4 0xc224860c64d6ce710751554) Pg) (E (g1 (b5 fr (O (I (H (H Y)))) (b3 (a7 (O (I (I a9))) (H (H (I f2)))) (E (a3 (a4 0x60c64d68e710) By) Z) (H (G q7))) (b4 (N (G (I (I Y)))) (b5 4032 (O (F (H (H Y)))) (b3 (a7 (O (I (I a9))) (I (H (I f2)))) (E Zb Z) (I (G q7))) (b4 (N (I (G (I b6)))) (b5 fm (N (F (I (G b6)))) (b3 (a7 (O (I (I a9))) (G (I (I f2)))) (E S2 Z) (G (F q7))) (b4 (O (I (G (I b6)))) (b5 fv (O (H (H (H Y)))) (b3 (a7 (O (I (I a9))) (F (I (I f2)))) (E By Z) (F (F q7))) (b4 (N (H (G (I b6)))) (b3 (a7 (O (I (I a9))) (H (I (I f2)))) (E B8 (E L6 (E u0 (E E3 (E (a3 (a4 0xc2248554) E3) Z))))) iQ)))))))))) (E (X 3071 M0) (E (X 3071 x9) (E u0 (E (X 3071 C5) (E (X 3071 C3) (E (a3 (a4 0x8605547517106ce64d0c2) (b7 F6)) (E (a3 [] L6) Z))))))))))))))))))))) iR) (E (j0 i6 j1 (O (F (F (I b6)))) Pj) (E (j0 i6 j1 (N (F (F (I b6)))) (a3 (a4 0x6536d5757) Pk)) (E (j0 i6 j1 (O (H (F (I b6)))) (c8 (O (H (H k5))) (E Pk Z) (G (H q7)))) (E (j0 i6 j1 (N (H (F (I b6)))) Ev) (E (j0 i6 j1 (O (I (F (I b6)))) Pl) (E (j0 i6 j1 (N (I (F (I b6)))) (a3 (a4 0xc02463cc85e) Ew)) (E (w5 (a7 (N (I (H a9))) (I (G (H f3)))) (E aU (E (X 3583 v3) (E (X 3583 F5) (E Po (E Yu (E (X 3583 L4) (E (X 3583 Ex) (E (X 3583 M7) (E (X 3583 Z9) (E aL (E aW (E Fc (E Yq (E (a3 (a4 0x2410c28436c52487c964b64d6ce8cf75119f0207a1623) Pt) (E (X 3583 w4) (E (X 3583 K9) (E (X 3583 o2) (E (X 3583 Br) (E M5 Z))))))))))))))))))) jE) (E (j0 i6 j1 (O (H (G e4))) (a3 (a4 yv) Pj)) (E (j0 i6 j1 (O (N (H (G e4)))) Pu) (E (w5 (a7 (N (I (H a9))) (H (I (I f3)))) (E (a8 (N (G (F (G b6)))) Gu) (E (X 3831 H8) (E (a8 (O (G (F (G b6)))) Py) (E (a8 (N (G (F (G b6)))) Qc) (E (a8 (O (G (F (G b6)))) Ar) (E (a8 (O (G (F (G b6)))) E8) (E Pi (E (X 3831 P9) (E (a8 (N (G (F (G b6)))) Ca) (E (X 3831 Q1) (E (X 3831 A5) (E (a8 (N (G (F (G b6)))) (a3 (a4 0x10170258571369469711f660723) E8)) (E (a8 (N (G (F (G b6)))) Z5) (E (a3 (a4 0x75171068e64d) (b7 Q3)) Z)))))))))))))) jO) (E (j0 i6 j1 (F (I (F e4))) (a3 (a4 0x31835939a41c45d) Pu)) (E (j0 i6 j1 (H (I (F e4))) (a3 (a4 0x300402384445288) Ho)) (E (j0 i6 j1 (O (G (H e4))) (a3 (a4 sq) Qd)) (E (w5 (a7 (N (I (H a9))) (O (G (G j5)))) (E Gu (E (c8 (a7 (G j7) (I (I (I f3)))) (E Fd (E (a3 (a4 0x1d3214255296) Fd) Z)) (H (I r0))) (E L1 (E (X 3839 M7) (E (a3 (a4 yv) Fc) (E aX (E (X 3839 Z9) (E Qb (E Qc (E H0 (E Z5 (E (a3 (a4 0x89e40c286) Gb) Z)))))))))))) jP) (E (j0 i6 j1 (O (N (G (H e4)))) (a8 (N (N (G (H e4)))) N1)) (E (j0 i6 j1 (G (F (H e4))) Qd) (E (j0 i6 j1 (F (F (H e4))) (a8 (O (G (F e4))) Qe)) (E (j0 i6 j1 (H (F (H e4))) (a3 (a4 0x4468c75c978d48f853) Ff)) (E (j0 i6 j1 (I (F (H e4))) (a8 (O (G (F (F Y)))) Qe)) (E (j0 i6 j1 (F (H (H e4))) (a3 (a4 0x1c02c228420504634c44e4d25d4) Aa)) (E (w5 (a7 (N (I (H a9))) (O (F (G j5)))) (E Z8 (E Hh (E aS (E (X 3967 Q3) (E (a3 (a4 0x18a4cd50e4905d17a2) Hj) (E bH Z)))))) jS) (E (j0 i6 j1 (H (H (H e4))) Ff) (E (j0 i6 j1 (I (H (H e4))) (a3 (a4 0x60c64d68e751) Fg)) (E (j0 i6 j1 (G (I (H e4))) Qg) (E (j0 i6 j1 (F (I (H e4))) Fg) (E (j0 i6 j1 (H (I (H e4))) Aa) (E (j0 i6 j1 (I (I (H e4))) Ew) (E (j0 i6 j1 (N (N (G (I e4)))) (g1 (b5 63 (O (I (H (I Y)))) (b3 (a7 (I j7) (N (F (G j5)))) (E Ew Z) (G (G r3))) (b4 (O (G (G (H Y)))) (b5 fq (I (I (G e4))) (b3 (a7 (I j7) (O (H (G j5)))) (E (c8 (O (F F8)) (E (a3 (a4 0x28940f5958a1) Ff) Z) (F (G r3))) Z) (H (G r3))) (b4 (O (I (I (F Y)))) (b5 fm (O (H (H (I Y)))) (b3 (a7 (I j7) (N (H (G j5)))) (E (c8 (N (F F8)) (E Qg Z) (I (G r3))) Z) (G (F r3))) (b4 (N (H (F (H b6)))) (b5 4032 (O (F (H (I Y)))) (b3 (a7 (I j7) (O (I (G j5)))) (E Aa Z) (F (F r3))) (b4 (H (I (G e4))) (b5 fv (O (G (H (I Y)))) (b3 (a7 (I j7) (N (I (G j5)))) (E Fg Z) (H (F r3))) (b4 (F (I (G e4))) (b3 (a7 (I j7) (N (H (F j5)))) (E (X 4031 L8) (E (X 4031 P9) (E (a3 (a4 0x48c4cd5d1) Bd) (E Px (E A4 (E Gm (E Bd (E (X 4031 r5) (E Pw (E H6 (E (X 4031 S5) (E (X 4031 Eu) (E Q2 (E M1 (E (X 4031 Fi) (E (g1 (b5 fm (O (H (H (I Y)))) (b3 (a7 (N (H (I a9))) (O (G (F j5)))) (E Pp Z) (G (H r3))) (b4 (N (F (G (F b6)))) (b5 fv (O (G (H (I Y)))) (b3 (a7 (N (H (I a9))) (N (G (F j5)))) (E Z7 Z) (F (H r3))) (b4 (O (H (G (I b6)))) (b5 4032 (O (F (H (I Y)))) (b3 (a7 (N (H (I a9))) (O (F (F j5)))) (E (X 4029 u9) (E (X 4029 r5) (E (a8 (G (H (H e4))) Fj) (E (X 4029 A8) (E (a8 (G (H (H e4))) Q2) (E (a8 (G (H (H e4))) H6) (E (a8 (G (H (H e4))) A4) (E (a8 (O (I (F (I Y)))) Hr) Z)))))))) (H (H r3))) (b4 (O (N (G (I e4)))) (b5 63 (O (I (H (I Y)))) (b3 (a7 (N (H (I a9))) (N (F (F j5)))) (E (X 4030 u9) (E (X 4030 r5) (E (a8 (N (G (F (I Y)))) Fj) (E (X 4030 A8) (E (a8 (N (G (F (I Y)))) Q2) (E (a8 (N (G (F (I Y)))) H6) (E (a8 (N (G (F (I Y)))) A4) (E (a8 (N (N (G (G e4)))) P8) Z)))))))) (I (H r3))) (b4 (O (G (I e4))) (b3 (a7 (N (H (I a9))) (O (H (F j5)))) (E (X 4031 u9) (E (X 4031 r5) (E Fj (E (X 4031 A8) (E Q2 (E H6 (E A4 Z))))))) jU)))))))))) (E (X 4031 Ab) (E (X 4031 Fh) (E (X 4031 Z6) (E (X 4031 y3) (E (a3 [] (b7 Fb)) Z))))))))))))))))))))) jV))))))))))))) (E (j0 i6 j1 (G (F (I e4))) N1) (E (w5 (a7 (N (I (H a9))) (O (I (F j5)))) (E (X 4079 L7) (E (X 4079 y0) (E (X 4079 F5) (E (X 4079 H8) (E Gg (E (X 4079 Yx) (E Pd (E (X 4079 S1) (E (X 4079 Z9) (E (X 4079 F4) (E Qh (E aP (E aQ (E (X 4079 C3) (E (X 4079 Fv) Z))))))))))))))) jW) (E (w5 (a7 (N (I (H a9))) (O (N (I (F j5))))) (E M4 (E (X 4087 H8) (E Pn (E (X 4087 Q3) (E (X 4087 Qi) (E aC (E (X 4087 Cb) (E As (E S9 (E (X 4087 Bl) (E Bw (E (X 4087 y0) (E (X 4087 Es) (E Py (E U3 (E E8 (E T0 (E (X 4087 M0) (E Zg (E (X 4087 S5) (E (a3 (a4 0x7576d5653612) Qh) Z))))))))))))))))))))) jX) (E (w5 (a7 (N (I (H a9))) (O (H (H j5)))) (E (X 4091 p0) (E Bz (E (X 4091 F4) (E (X 4091 L7) (E (X 4091 o9) (E (X 4091 F0) (E T7 (E (X 4091 L8) (E (X 4091 P9) (E (X 4091 H8) (E (X 4091 F5) (E Ze (E (g1 (b5 fg (N (G (H (F Y)))) (l8 [] (a8 (O (I (F (F Y)))) (c8 (a7 (N (F (F a9))) (N (N (I (F j5))))) (E Hh (E (a3 (a4 0x8003810832057c634738934b84c3cd08f391892413115297) Pq) Z)) (G (I r3))))) (b4 (O (I (G (G Y)))) (b5 ff (O (F (H (F Y)))) (l8 [fg] (a8 (O (H (F (F Y)))) S3)) (b4 (O (G (G (I b6)))) (b5 fh (N (I (H (F Y)))) (b3 (a7 (N (F (F a9))) (N (G (H j5)))) (E (c8 (a7 (O (H (I a9))) (O (G (H j5)))) (E (a8 (N (G (H (H Y)))) p5) (E (X 3579 aY) (E (X 3579 F3) (E (a8 (O (H (H (F Y)))) L3) (E (X 3579 Ax) Z))))) jY) Z) (F (I r3))) (b4 (H (F (I e4))) (b5 fo (O (G (H (F Y)))) (b3 (a7 (N (F (F a9))) (O (F (H j5)))) (E Fy Z) (H (I r3))) (b4 (F (F (I e4))) (b3 (a7 (N (F (F a9))) (N (F (H j5)))) (E p5 (E (X 4091 x8) (E (X 4091 Bx) (E (X 4091 L4) (E (X 4091 x9) (E (a3 (a4 0x65834c58a549487) (b7 L9)) Z)))))) jZ)))))))))) (E (X 4091 x9) (E (X 4091 o2) (E Az (E (X 4091 Z6) (E (a3 (a4 0x5d44d244e34c2052842c21811c0) Bz) (E (a3 (a4 0x8a140f289) i1) (E (a3 [] (b7 L4)) (E (a3 [] (b7 Bi)) Z))))))))))))))))))))) kA) (E (j0 i6 j1 (G (H (I e4))) (g1 (b5 fj (I (F (I e4))) (b3 (a7 (O (F (H a9))) (N (H (H j5)))) (E (a3 (a4 0xc224860c6ce710751554) Aa) Z) (I (I r3))) (b4 (O (G (G (I Y)))) (b5 ff (O (G (G (F Y)))) (b3 (a7 (O (F (H a9))) (O (I (H j5)))) (E aR Z) (O (G B7))) (b4 (N (G (G (F b6)))) (b5 fe (N (H (H (H b6)))) (b3 (a7 (O (F (H a9))) (O (N (I (H j5))))) (E Xy Z) (N (G B7))) (b4 (N (I (I (G b6)))) (b5 fh (O (G (H (H b6)))) (b3 (a7 (O (F (H a9))) (N (N (I (H j5))))) (E Pl Z) (O (F B7))) (b4 (N (H (I (G b6)))) (b3 (a7 (O (F (H a9))) (O (G (I j5)))) (E K8 (E Xz (E Z4 (E Cg (E Qa (E Fe (E (a3 (a4 0x1812c32453074493cb6137556d7) I1) (E Zz Z)))))))) kB))))))))))) (E (w5 (a7 (N (I (H a9))) (N (G (I j5)))) (E Q7 (E Pr (E (a3 (a4 0x1441cd20e2d02915d68e2) Fr) (E Pt (E P8 (E Er (E (X 4094 F5) (E Pc (E (a3 (a4 0x60c64d68e710) P8) (E (X 4094 Ab) Z)))))))))) kC) (E (w5 (a7 (N (I (H a9))) (N (N (I (I j5))))) (E (X 4095 Bf) (E (X 4095 Cb) (E (X 4095 Q0) (E (X 4095 E9) (E (X 4095 Be) (E (X 4095 Ez) (E (X 4095 F4) (E (X 4095 A9) (E (X 4095 (d4 (a3 (a4 0x4468c75c974a3d28536d641889935e) (b7 Gf)))) (E (X 4095 Hc) (E (X 4095 o9) (E (X 4095 p0) (E (X 4095 v3) (E (X 4095 Qi) (E (X 4095 Q3) (E (X 4095 Yw) (E (X 4095 S1) (E (X 4095 H8) (E (X 4095 P9) (E (X 4095 Z9) (E (X 4095 (d4 (g1 (b5 fj (N (I (F (F b6)))) (l8 [] Ge) (b4 (O (G (G (I Y)))) (b5 ff (N (F (F (H Y)))) (l8 [fj] Et) (b4 (N (G (G (F b6)))) (b5 fh (O (I (F (H Y)))) (l8 [fj,ff] Po) (b4 (I (I (I e4))) (b5 fe (O (H (F (H Y)))) (b3 (a7 (O (H (F a9))) (O (F (I j5)))) (E (a3 (a4 ld) Qk) Z) (O (H B7))) (b4 (H (I (I e4))) (b5 fg (N (I (G (H Y)))) (b3 (a7 (O (H (F a9))) (N (F (I j5)))) (E Qj (E (a3 (a4 0x24a6536d67573593dc45d862) Qj) Z)) (N (H B7))) (b4 (F (I (I e4))) (b5 fm (N (G (F (F b6)))) Pm (b4 (G (I (I e4))) (b5 4032 (O (G (H (H Y)))) (b3 (a7 (O (H (F a9))) (O (H (I j5)))) (E Qk Z) (O (I B7))) (b4 (I (H (I e4))) (b5 fq (N (H (G (H Y)))) (b3 (a7 (O (H (F a9))) (N (H (I j5)))) (E Hk Z) (O (N (I B7)))) (b4 (H (H (I e4))) (b5 fr (N (H (G (F b6)))) (b3 (a7 (O (H (F a9))) (O (I (I j5)))) (E (X 4079 C3) (E (X 4079 L7) (E (X 4079 Bk) (E (X 4079 Bi) (E (X 4079 Fk) (E (X 4079 Gf) (E (a3 (a4 0x8e175b5d5) (b7 H5)) Z))))))) kD) (b4 (F (H (I e4))) (b3 (a7 (O (H (F a9))) (O (N (I (I j5))))) (E (b7 L8) (E (b7 S8) (E (b7 C3) (E (b7 H5) (E (b7 S6) (E (b7 L7) (E (b7 o2) (E (b7 T4) (E (b7 S4) (E (b7 Bk) (E (b7 Gh) (E (b7 Gz) (E (b7 H4) (E (b7 (d4 (a3 (a4 0x2485546da) (b7 Gs)))) (E (b7 Bi) (E (b7 Fk) (E (b7 L9) (E (a3 (a4 0x59540f289) (b7 C0)) Z)))))))))))))))))) kE)))))))))))))))))))))) (E (X 4095 Es) (E (X 4095 F5) (E (X 4095 H4) (E (X 4095 F3) (E (X 4095 Gz) (E (X 4095 Fk) (E (X 4095 A8) (E (X 4095 (d4 (a3 (a4 0x51569b821) (b7 H5)))) (E (X 4095 P7) (E (X 4095 Gw) (E (X 4095 Bk) (E (X 4095 Yv) (E (X 4095 (d4 (a3 (a4 0x1812c224428500d28e0d02514935d4556557) (b7 r4)))) (E (X 4095 Ha) (E (X 4095 M7) (E (X 4095 (d4 (a3 (a4 0x6126536946d5757) (b7 Bl)))) (E (X 4095 (d4 (a3 [] (b7 Ex)))) (E (X 4095 (d4 (a3 (a4 0x8e28605d655440b44a3893471440c2) (b7 F6)))) (E (X 4095 (d4 (a3 (a4 0x75171068e64d60c) (b7 Fi)))) (E (X 4095 (d4 (a3 (a4 0x8605547517106ce64d60c0c2) (b7 Fi)))) (E (X 4095 (d4 (a3 (a4 0x6da5540c2) (b7 He)))) Z)))))))))))))))))))))))))))))))))))))))))) kF) Z)))))))))))))))))))))))))))))))))))))))))))))))))
theorem refute_core (C:Circuit) (hF:∀ g ∈ C.gates,Ec g)
  (hN:PEqualNP.NotBracket.notCount C ≤ 1) (hs:C.size ≤ 14)
  (hrep:PEqualNP.Represents.Represents (fun (u:Fin 6) (v:Fin 6)=>(2901559154:ℕ).testBit (6*u.val+v.val)) C):False:=by
 have hinv:∀ i,k7 c4 (Hf c4) (g9 B6 i):=by
  intro i;by_cases h:i < 12
  . have hm:=List.all_eq_true.mp fW i (List.mem_range.mpr h)
    simp only [Bool.or_eq_true,Nat.beq_eq,List.contains_iff_mem] at hm
    rcases hm with (h0 | h1) | hmem
    . exact Or.inl h0
    . exact Or.inr (Or.inl h1)
    . by_cases hx0:g9 B6 i=0
      . exact Or.inl hx0
      . by_cases hx1:g9 B6 i=c4
        . exact Or.inr (Or.inl hx1)
        . obtain ⟨u,hu,heq⟩:=List.mem_map.mp hmem
          exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u,hu,heq⟩),hx0,hx1⟩))
  . exact Or.inl (eX Jt (Nat.le_of_not_lt h))
 have hfin:g9 (P3 C.gates B6) C.output=g8:=by
  rw [← fV,g9,fD,List.map_map]
  congr 1;unfold B6;rw [List.map_map]
  apply List.map_congr_left;intro p _;exact hrep p.1 p.2
 have hb:=X0 (nu2:=1) (fE C.gates hF N7.1 N7.2.1 12 B6 (Hf c4) Jt gZ hinv C.output hfin) hs (by rw [bX];exact hN)
 rw [← N7.2.2] at hb
 exact eT hb
end CircP
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity in
theorem iK (C:Circuit) (hf:FanInTwo C)
  (_:NestedCover.ReadsBack 12 C)
  (hn:PEqualNP.NotBracket.notCount C ≤ 1)
  (hr:PEqualNP.Represents.Represents (fun (u v:Fin 6) =>
   (2901559154:ℕ).testBit (6*u.val+v.val)) C):15 ≤ C.size:=by
 by_contra h
 exact PEqualNP.Outside.V_meta_124713__k15_aux.refute_core C
  (fun g hg=>⟨(hf g hg).1,(hf g hg).2⟩) hn (by omega) hr
def Ee:PEqualNP.CircuitLowerBounds.Circuit:=⟨[⟨.or,[2,11]⟩,⟨.or,[1,10]⟩,⟨.or,[0,6]⟩,⟨.or,[4,14]⟩,⟨.and,[13,15]⟩,⟨.or,[5,14]⟩,⟨.or,[9,13]⟩,⟨.or,[0,18]⟩,⟨.and,[12,19]⟩,⟨.or,[16,20]⟩,⟨.or,[7,21]⟩,⟨.and,[17,22]⟩,⟨.or,[17,22]⟩,⟨.not,[24]⟩,⟨.or,[23,25]⟩],26⟩
theorem hW:PEqualNP.MetaComplexity.FanInTwo Ee:=by
 intro g hg
 simp only [Ee,List.mem_cons,List.not_mem_nil,or_false] at hg
 rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
end
end PEqualNP.Outside.V_meta_124713__k15_aux
open PEqualNP.Outside.V_meta_124713__k15_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_124713__k15 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 2901559154 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.NotBracket.notCount C ≤ 1 →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 2901559154 (6 * i.val + j.val)) C →
  15 ≤ C.size) := by
  refine ⟨⟨Ee, hW, ?_, ?_, ?_, ?_⟩, fun C hb hrb hn hr => iK C hb hrb hn hr⟩
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · unfold PEqualNP.NotBracket.notCount
    decide +kernel
  · decide +kernel
  · unfold PEqualNP.Represents.Represents
    decide +kernel
