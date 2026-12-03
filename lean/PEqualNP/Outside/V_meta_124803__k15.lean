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
extended to exact notBudget<=1 (ONE-NOT-POR-SWAR-COVER OPT3).
-/
namespace PEqualNP.Outside.V_meta_124803__k15_aux
open Bool renaming rec → a0a
open Nat renaming succ → a0b
open Or renaming inr → a0c
open Or renaming inl → a0d
open Nat renaming beq_eq → a0e
open Nat renaming sub → a0f
open Finset renaming mem_insert → a0g
open Nat renaming ble_eq → a0h
open List renaming mem_map → a0i
open List renaming mem_toFinset → a0j
open Finset renaming mem_filter → a0k
open List renaming mem_cons → a0l
open Finset renaming mem_singleton → a0m
open Finset renaming card_insert_of_notMem → a0n
open Nat renaming or_comm → a0o
open Nat renaming testBit_xor → a0p
open List renaming any_nil → a0q
open List renaming length_cons → a0r
open List renaming append_assoc → a0s
open List renaming reverse_cons → a0t
open List renaming nodup_cons → a0u
open Finset renaming mem_union_right → a0v
open List renaming any_eq_true → a0w
open Finset renaming mem_union_left → a0x
open Nat renaming and_comm → a0y
open List renaming rec → a0z
open List renaming toFinset_card_of_nodup → a00
open List renaming getElem_mem → a01
open List renaming length_map → a02
open Nat renaming and_assoc → a03
open List renaming map_cons → a04
open List renaming getD_eq_getElem?_getD → a05
open Bool renaming not_eq_true' → a06
open Nat renaming and_self → a07
open List renaming all_eq_true → a08
open Nat renaming pow_succ → a09
open Nat renaming mul_comm → a1a
open Nat renaming or_assoc → a1b
open List renaming contains_iff_mem → a1c
open Finset renaming card_singleton → a1d
open List renaming mem_append → a1e
open List renaming mem_filter → a1f
open List renaming getElem?_eq_getElem → a1g
open Finset renaming insert_subset_insert → a1h
open Nat renaming le_of_not_lt → a1i
open List renaming range → a1j
open Finset renaming card_union_le → a1k
open Finset renaming mem_insert_self → a1l
open Nat renaming div_lt_of_lt_mul → a1m
open Bool renaming eq_false_iff → a1n
open Finset renaming card_insert_le → a1o
open Finset renaming mem_insert_of_mem → a1p
open Finset renaming disjoint_left → a1q
open Nat renaming or_zero → a1r
open Bool renaming or_false → a1s
open List renaming sum_cons → a1t
open Bool renaming and_false → a1u
open Nat renaming zero_lt_succ → a1v
open Finset renaming mem_erase → a1w
open List renaming mem_cons_of_mem → a1x
open Nat renaming le_one_iff_eq_zero_or_eq_one → a1y
open Nat renaming mul → a1z
open List renaming any_map → a10
open Function renaming comp_def → a11
open Finset renaming mem_union → a12
open Nat renaming lt_of_succ_lt_succ → a13
open Nat renaming pow → a14
open Nat renaming zero_testBit → a15
open Finset.Subset renaming refl → a16
open List renaming toFinset_cons → a17
open Finset renaming subset_union_right → a18
open Finset renaming mem_singleton_self → a19
open Finset renaming insert_eq_of_mem → a2a
open Nat renaming succ_lt_succ → a2b
open List renaming mem_flatMap → a2c
open List renaming cons_append → a2d
open List renaming any_eq_false → a2e
open Bool renaming and_self → a2f
open Finset renaming singleton_subset_iff → a2g
open List renaming eq_nil_of_length_eq_zero → a2h
open List renaming nil_append → a2i
open Bool renaming toNat_true → a2j
open List renaming all_append → a2k
open Nat renaming testBit_mod_two_pow → a2l
open Nat renaming testBit_div_two_pow → a2m
open List renaming getD_cons_zero → a2n
open List renaming getD_cons_succ → a2o
open Finset renaming filter_insert → a2p
open Nat renaming xor_assoc → a2q
open Bool renaming and_assoc → a2r
open Bool renaming and_left_comm → a2s
open Finset renaming empty_subset → a2t
open Finset renaming disjoint_empty_right → a2u
open Bool renaming or_true → a2v
open Finset renaming mem_image_of_mem → a2w
open List renaming Sublist → a2x
open Nat renaming le_succ_of_le → a2y
open Finset renaming insert_erase → a2z
open Finset renaming union_subset_union_right → a20
open Finset renaming insert_comm → a21
open List renaming length_append → a22
open List renaming append_of_mem → a23
open Nat renaming testBit_shiftRight → a24
open Finset renaming pair_comm → a25
open Finset renaming notMem_empty → a26
open List renaming getElem?_map → a27
open Finset renaming disjoint_right → a28
open Finset renaming card_eq_zero → a29
open Finset renaming singleton_injective → a3a
open Finset renaming card_pair → a3b
open List renaming reverse_nil → a3c
open List renaming perm_middle → a3d
open List renaming getElem?_eq_none → a3e
open List renaming mem_sublists → a3f
open Bool renaming noConfusion → a3g
open List renaming mem_append_right → a3h
open Nat (land lor xor beq ble shiftRight)
lemma ac:(false=true)=False:=Bool.false_eq_true
lemma ad(a b:Bool):((a||b)=true)=(a=true∨b=true):=Bool.or_eq_true a b
lemma ae{a b:Bool}:((a&&b)=true)↔(a=true∧b=true):=Bool.and_eq_true_iff
lemma af(a b:Bool):((a&&b)=true)=(a=true∧b=true):=Bool.and_eq_true a b
lemma ag:(!true)=false:=rfl
lemma ah:(!false)=true:=rfl
lemma ai(b:Bool):(true&&b)=b:=Bool.true_and b
lemma aj(b:Bool):(false&&b)=false:=Bool.false_and b
lemma ak(b:Bool):(true||b)=true:=Bool.true_or b
lemma al(b:Bool):(false||b)=b:=Bool.false_or b
lemma an(b:Bool):(b&&true)=b:=Bool.and_true b
lemma ao{α:Type*}{l1 l2:List α}{p:α→Bool}:(l1++l2).any p=(l1.any p||l2.any p):=List.any_append
lemma ap(x y i:ℕ):(x&&&y).testBit i=(x.testBit i&&y.testBit i):=Nat.testBit_and x y i
lemma aq(x y i:ℕ):(x|||y).testBit i=(x.testBit i||y.testBit i):=Nat.testBit_or x y i
lemma ar{x y:ℕ}(h:∀i,x.testBit i=y.testBit i):x=y:=Nat.eq_of_testBit_eq h
lemma au(n i:ℕ):(2^n-1).testBit i=decide (i<n):=Nat.testBit_two_pow_sub_one n i
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
section Live
variable {α:Type} [DecidableEq α] (bop:α->α->Finset α) (uop:α->Finset α) (goal:α)
def j4:ℕ->ℕ->Finset α->Prop
 | 0,_,av=>goal ∈ av
 | k+1,nu,av=>j4 k nu av \/
   (∃ a ∈ av,∃ b ∈ av,a≠b/\∃ z ∈ bop a b,j4 k nu (insert z av)) \/
   (0 < nu/\∃ a ∈ av,∃ z ∈ uop a,j4 k (nu - 1) (insert z av))
def l4:ℕ->ℕ->Finset α->Finset α->Prop
 | 0,_,av0,av=>av ⊆ av0
 | u+1,un,av0,av=>l4 u un av0 av \/
   (∃ a ∈ av0,∃ b ∈ av0,a≠b/\∃ z ∈ bop a b,l4 u un (insert z av0) av) \/
   (0 < un/\∃ a ∈ av0,∃ z ∈ uop a,l4 u (un - 1) (insert z av0) av)
def Er (isU:Bool) (A:Finset α) (z:α):Prop :=
 match isU with
 | false=>∃ a b,a≠b/\A={a,b}/\z ∈ bop a b
 | true=>∃ a,A={a}/\z ∈ uop a
def q2 (isU:Bool) (s:Finset α) (z:α) (s':Finset α):Prop :=
 ∃ A e:Finset α,Er bop uop isU A z/\z ∉ s/\s=A ∪ e/\s'=insert z e
def i1:ℕ->List α->Finset α->Prop
 | _,[],s=>s={goal}
 | nu,z::zs,s=>∃ s',
   (q2 bop uop false s z s'/\i1 nu zs s') \/
   (0 < nu/\q2 bop uop true s z s'/\i1 (nu - 1) zs s')
variable {bop uop goal}
theorem B3 {k nu1 nu2:ℕ} {av:Finset α} (h:j4 bop uop goal k nu1 av) (e:nu1 <= nu2) :
  j4 bop uop goal k nu2 av:=by
 induction k generalizing nu1 nu2 av with
 | zero=>exact h
 | succ k ih =>
  rcases h with skip | ⟨a,ha,b,hb,f,z,hz,tail⟩ | ⟨hpos,a,ha,z,hz,tail⟩
  . exact a0d (ih skip e)
  . exact a0c (a0d ⟨a,ha,b,hb,f,z,hz,ih tail e⟩)
  . exact a0c (a0c ⟨by omega,a,ha,z,hz,ih tail (by omega)⟩)
theorem N5 {k n nu1 nu2:ℕ} {av:Finset α} (h:j4 bop uop goal k nu1 av)
  (f:k <= n) (e:nu1 <= nu2):j4 bop uop goal n nu2 av:=by
 have h1:j4 bop uop goal k nu2 av:=B3 h e
 induction f with
 | refl=>exact h1
 | step _ ih=>exact a0d ih
theorem D6 {k nu:ℕ} {av1 av2:Finset α} (h:j4 bop uop goal k nu av1) (e:av1 ⊆ av2) :
  j4 bop uop goal k nu av2:=by
 induction k generalizing nu av1 av2 with
 | zero=>exact e h
 | succ k ih =>
  rcases h with skip | ⟨a,ha,b,hb,i,z,hz,tail⟩ | ⟨f,a,ha,z,hz,tail⟩
  . exact a0d (ih skip e)
  . exact a0c (a0d ⟨a,e ha,b,e hb,i,z,hz,ih tail (a1h z e)⟩)
  . exact a0c (a0c ⟨f,a,e ha,z,hz,ih tail (a1h z e)⟩)
theorem T9 {u un:ℕ} {av0 av1 av2:Finset α}
  (h:l4 bop uop u un av0 av1) (e:av2 ⊆ av1):l4 bop uop u un av0 av2:=by
 induction u generalizing un av0 with
 | zero=>exact e.trans h
 | succ u ih =>
  rcases h with skip | ⟨a,ha,b,hb,i,z,hz,tail⟩ | ⟨f,a,ha,z,hz,tail⟩
  . exact a0d (ih skip)
  . exact a0c (a0d ⟨a,ha,b,hb,i,z,hz,ih tail⟩)
  . exact a0c (a0c ⟨f,a,ha,z,hz,ih tail⟩)
theorem Dp {u un m mn:ℕ} {av0 av:Finset α}
  (hr:l4 bop uop u un av0 av) (hb:j4 bop uop goal m mn av) :
  j4 bop uop goal (u+m) (un+mn) av0:=by
 induction u generalizing un av0 with
 | zero=>simpa using B3 (D6 hb hr) (Nat.le_add_left mn un)
 | succ u ih =>
  rw [Nat.succ_add];rcases hr with skip | ⟨a,ha,b,hb',f,z,hz,tail⟩ | ⟨hpos,a,ha,z,hz,tail⟩
  . exact a0d (ih skip)
  . exact a0c (a0d ⟨a,ha,b,hb',f,z,hz,ih tail⟩)
  . have e:un - 1+mn=un+mn - 1:=by omega
    exact a0c (a0c ⟨by omega,a,ha,z,hz,e ▸ ih tail⟩)
theorem Da {u un:ℕ} {av0 av:Finset α} (h:l4 bop uop u un av0 av) :
 l4 bop uop (u+1) un av0 av:=a0d h
theorem Dd {u un:ℕ} {av0 av:Finset α} (h:l4 bop uop u un av0 av)
  {a b z:α} (ha:a ∈ av) (hb:b ∈ av) (i:a≠b) (hz:z ∈ bop a b) :
  l4 bop uop (u+1) un av0 (insert z av):=by
 induction u generalizing un av0 with
 | zero =>
  exact a0c (a0d ⟨a,h ha,b,h hb,i,z,hz,a1h z h⟩)
 | succ u ih =>
  rcases h with skip | ⟨x,hx,y,hy,f,w,hw,tail⟩ | ⟨e,x,hx,w,hw,tail⟩
  . exact a0d (ih skip)
  . exact a0c (a0d ⟨x,hx,y,hy,f,w,hw,ih tail⟩)
  . exact a0c (a0c ⟨e,x,hx,w,hw,ih tail⟩)
theorem De {u un:ℕ} {av0 av:Finset α} (h:l4 bop uop u un av0 av)
  {a z:α} (ha:a ∈ av) (hz:z ∈ uop a) :
  l4 bop uop (u+1) (un+1) av0 (insert z av):=by
 induction u generalizing un av0 with
 | zero =>
  exact a0c (a0c ⟨a1v un,a,h ha,z,hz,a1h z h⟩)
 | succ u ih =>
  rcases h with skip | ⟨x,hx,y,hy,e,w,hw,tail⟩ | ⟨hpos,x,hx,w,hw,tail⟩
  . exact a0d (ih skip)
  . exact a0c (a0d ⟨x,hx,y,hy,e,w,hw,ih tail⟩)
  . have f:(un - 1)+1=un:=by omega
    exact a0c (a0c ⟨a1v un,x,hx,w,hw,by simpa [f] using ih tail⟩)
theorem Cy {u un:ℕ} {av0 s s':Finset α} {z:α} {isU:Bool}
  (hr:l4 bop uop u un av0 s) (hs:q2 bop uop isU s z s') :
  l4 bop uop (u+1) (un+isU.toNat) av0 s':=by
 rcases hs with ⟨A,h,i,_,e,rfl⟩;have f:h ⊆ s:=e ▸ a18
 cases isU with
 | false =>
  rcases i with ⟨a,b,j,rfl,hz⟩;have ha:a ∈ s:=e ▸ a0x _ (by simp);have hb:b ∈ s:=e ▸ a0x _ (by simp);simpa using T9 (Dd hr ha hb j hz) (a1h z f)
 | true =>
  rcases i with ⟨a,rfl,hz⟩;have ha:a ∈ s:=e ▸ a0x _ (by simp);simpa using T9 (De hr ha hz) (a1h z f)
theorem Cz {nu1 nu2:ℕ} {zs:List α} {s:Finset α}
  (h:i1 bop uop goal nu1 zs s) (i:nu1 <= nu2) :
  i1 bop uop goal nu2 zs s:=by
 induction zs generalizing nu1 nu2 s with
 | nil=>exact h
 | cons z zs ih =>
  rcases h with ⟨s',⟨f,e⟩ | ⟨hpos,f,e⟩⟩
  . exact ⟨s',a0d ⟨f,ih e i⟩⟩
  . exact ⟨s',a0c ⟨by omega,f,ih e (by omega)⟩⟩
theorem Dm {k nu:ℕ} {av:Finset α} (h:j4 bop uop goal k nu av) :
  ∃ zs:List α,zs.length <= k/\∃ s ⊆ av,i1 bop uop goal nu zs s:=by
 induction k generalizing nu av with
 | zero=>exact ⟨[],Nat.le_refl 0,{goal},a2g.mpr h,rfl⟩
 | succ k ih =>
  rcases h with skip | ⟨a,ha,b,hb,o,z,hz,tail⟩ | ⟨n,a,ha,z,hz,tail⟩
  . obtain ⟨zs,f,s,hs,l⟩:=ih skip;exact ⟨zs,a2y f,s,hs,l⟩
  . obtain ⟨zs,f,t,ht,l⟩:=ih tail
    by_cases sub:t ⊆ av
    . exact ⟨zs,a2y f,t,sub,l⟩
    . have j:z ∈ t:=by
       by_contra hn;apply sub;intro u hu
       rcases a0g.mp (ht hu) with rfl | ok
       . exact False.elim (hn hu)
       . exact ok
      have i:z ∉ av:=fun hh=>sub ((a2a hh) ▸ ht);let e:=t.erase z
      have m:e ⊆ av:=by
       intro u hu;have hu':=a1w.mp hu;exact (a0g.mp (ht hu'.2)).resolve_left hu'.1
      let s:Finset α:=({a,b}:Finset α) ∪ e;have hs:s ⊆ av:=Finset.union_subset (Finset.insert_subset ha (a2g.mpr hb)) m
      refine ⟨z::zs,Nat.succ_le_succ f,s,hs,insert z e,
       a0d ⟨⟨{a,b},e,⟨a,b,o,rfl,hz⟩,fun hm=>i (hs hm),rfl,rfl⟩,?_⟩⟩
      simpa [e,a2z j] using l
  . obtain ⟨zs,f,t,ht,l⟩:=ih tail
    by_cases sub:t ⊆ av
    . exact ⟨zs,a2y f,t,sub,Cz l (by omega)⟩
    . have j:z ∈ t:=by
       by_contra hn;apply sub;intro u hu
       rcases a0g.mp (ht hu) with rfl | ok
       . exact False.elim (hn hu)
       . exact ok
      have i:z ∉ av:=fun hh=>sub ((a2a hh) ▸ ht);let e:=t.erase z
      have m:e ⊆ av:=by
       intro u hu;have hu':=a1w.mp hu;exact (a0g.mp (ht hu'.2)).resolve_left hu'.1
      let s:Finset α:={a} ∪ e;have hs:s ⊆ av:=Finset.union_subset (a2g.mpr ha) m
      refine ⟨z::zs,Nat.succ_le_succ f,s,hs,insert z e,
       a0c ⟨n,⟨{a},e,⟨a,rfl,hz⟩,fun hm=>i (hs hm),rfl,rfl⟩,?_⟩⟩
      simpa [e,a2z j] using l
theorem Ct {nu:ℕ} {zs:List α} {s:Finset α} (h:i1 bop uop goal nu zs s) :
  j4 bop uop goal zs.length nu s:=by
 induction zs generalizing nu s with
 | nil=>change s={goal} at h;rw [h];exact a19 goal
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,f,k,_,e,rfl⟩,j⟩ | ⟨l,⟨A,f,k,_,e,rfl⟩,j⟩⟩
  . have hb:=ih j;have i:insert z f ⊆ insert z s:=a1h z (e ▸ a18);rcases k with ⟨a,b,m,rfl,hz⟩
    exact a0c (a0d ⟨a,e ▸ a0x _ (by simp),
     b,e ▸ a0x _ (by simp),m,z,hz,D6 hb i⟩)
  . have hb:=ih j;have i:insert z f ⊆ insert z s:=a1h z (e ▸ a18);rcases k with ⟨a,rfl,hz⟩;exact a0c (a0c ⟨l,a,e ▸ a0x _ (by simp),z,hz,D6 hb i⟩)
theorem m8 {nu:ℕ} {zs:List α} {s:Finset α} (h:i1 bop uop goal nu zs s) :
  s.card <= zs.length+1:=by
 induction zs generalizing nu s with
 | nil=>change s={goal} at h;simp [h]
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,e,⟨a,b,_,rfl,_⟩,f,rfl,rfl⟩,j⟩ |
            ⟨_,⟨A,e,⟨a,rfl,_⟩,f,rfl,rfl⟩,j⟩⟩
  . have i:z ∉ e:=fun hm=>f (a0v _ hm);have ht:=ih j;rw [a0n i] at ht;have hu:=a1k ({a,b}:Finset α) e;have h1:=a1o a {b};simp only [a1d] at h1;simp only [a0r];omega
  . have i:z ∉ e:=fun hm=>f (a0v _ hm);have ht:=ih j;rw [a0n i] at ht;have hu:=a1k ({a}:Finset α) e;simp only [a1d,a0r] at hu ⊢;omega
theorem Tu (D:α->Prop) (hd:D goal)
  (j:∀ a b,∀ z ∈ bop a b,D z->D a\/D b)
  (i:∀ a,∀ z ∈ uop a,D z->D a)
  {nu:ℕ} {zs:List α} {s:Finset α} (h:i1 bop uop goal nu zs s):∃ w ∈ s,D w:=by
 induction zs generalizing nu s with
 | nil=>change s={goal} at h;exact ⟨goal,by simp [h],hd⟩
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,f,⟨a,b,_,rfl,hz⟩,_,rfl,rfl⟩,e⟩ |
            ⟨_,⟨A,f,⟨a,rfl,hz⟩,_,rfl,rfl⟩,e⟩⟩
  . obtain ⟨w,hw,hD⟩:=ih e;rcases a0g.mp hw with rfl | hw
    . rcases j a b w hz hD with ha | hb
      . exact ⟨a,a0x _ (by simp),ha⟩
      . exact ⟨b,a0x _ (by simp),hb⟩
    . exact ⟨w,a0v _ hw,hD⟩
  . obtain ⟨w,hw,hD⟩:=ih e;rcases a0g.mp hw with rfl | hw
    . exact ⟨a,a0x _ (by simp),i a w hz hD⟩
    . exact ⟨w,a0v _ hw,hD⟩
theorem Tv (D:α->Prop) (hd:D goal)
  (f:∀ a b,∀ z ∈ bop a b,D z->D a\/D b)
  {zs:List α} {s:Finset α} (h:i1 bop uop goal 0 zs s):∃ w ∈ s,D w:=by
 induction zs generalizing s with
 | nil=>change s={goal} at h;exact ⟨goal,by simp [h],hd⟩
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,rest,⟨a,b,_,rfl,hz⟩,_,rfl,rfl⟩,i⟩ | ⟨e,_,_⟩⟩
  . obtain ⟨w,hw,hD⟩:=ih i;rcases a0g.mp hw with rfl | hw
    . rcases f a b w hz hD with ha | hb
      . exact ⟨a,a0x _ (by simp),ha⟩
      . exact ⟨b,a0x _ (by simp),hb⟩
    . exact ⟨w,a0v _ hw,hD⟩
  . exact absurd e (Nat.not_lt_zero 0)
theorem U4 (D:α->Prop) (hd:D goal)
  (k:∀ a b,∀ z ∈ bop a b,D z->D a\/D b)
  {nu:ℕ} {zs:List α} {s:Finset α} (h:i1 bop uop goal nu zs s) (hc:s.card=zs.length+1) :
  ∃ w ∈ s,D w:=by
 induction zs generalizing nu s with
 | nil=>change s={goal} at h;exact ⟨goal,by simp [h],hd⟩
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,e,⟨a,b,_,rfl,hz⟩,f,rfl,rfl⟩,j⟩ |
            ⟨_,⟨A,e,⟨a,rfl,_⟩,f,rfl,rfl⟩,j⟩⟩
  . have i:z ∉ e:=fun hm=>f (a0v _ hm);have ht:=m8 j;rw [a0n i] at ht;have hu:=a1k ({a,b}:Finset α) e;have h1:=a1o a {b};simp only [a1d] at h1
    have hcard':(insert z e).card=zs.length+1:=by
     rw [a0n i];simp only [a0r] at hc;omega
    obtain ⟨w,hw,hD⟩:=ih j hcard';rcases a0g.mp hw with rfl | hw
    . rcases k a b w hz hD with ha | hb
      . exact ⟨a,a0x _ (by simp),ha⟩
      . exact ⟨b,a0x _ (by simp),hb⟩
    . exact ⟨w,a0v _ hw,hD⟩
  . have i:z ∉ e:=fun hm=>f (a0v _ hm);have ht:=m8 j;rw [a0n i] at ht;have hu:=a1k ({a}:Finset α) e;simp only [a1d,a0r] at hu hc;omega
end Live
section Por
variable (bop:ℕ->ℕ->Finset ℕ) (uop:ℕ->Finset ℕ) (goal:ℕ)
def H0 (isU:Bool) (ls:ℕ) (s:Finset ℕ) (z:ℕ) (s':Finset ℕ):Prop :=
 ∃ A e:Finset ℕ,Er bop uop isU A z/\(ls=0\/ls ∈ A\/ls < z) /\
  z ∉ s/\s=A ∪ e/\s'=insert z e
def m0:ℕ->ℕ->List ℕ->Finset ℕ->Prop
 | _,_,[],s=>s={goal}
 | nu,ls,z::zs,s=>∃ s',
   (H0 bop uop false ls s z s'/\m0 nu z zs s') \/
   (0 < nu/\H0 bop uop true ls s z s'/\m0 (nu - 1) z zs s')
variable {bop uop goal}
theorem m7 {nu ls:ℕ} {zs:List ℕ} {s:Finset ℕ} (h:m0 bop uop goal nu ls zs s) :
  i1 bop uop goal nu zs s:=by
 induction zs generalizing nu ls s with
 | nil=>exact h
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,e,i,_,hz,hs,hs'⟩,f⟩ | ⟨j,⟨A,e,i,_,hz,hs,hs'⟩,f⟩⟩
  . exact ⟨s',a0d ⟨⟨A,e,i,hz,hs,hs'⟩,ih f⟩⟩
  . exact ⟨s',a0c ⟨j,⟨A,e,i,hz,hs,hs'⟩,ih f⟩⟩
theorem Ub {nu ls:ℕ} {zs:List ℕ} {s:Finset ℕ}
  (h:m0 bop uop goal nu ls zs s) (hc:s.card=zs.length+1) :
  m0 bop uop goal 0 ls zs s:=by
 induction zs generalizing nu ls s with
 | nil=>exact h
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,e,k,l,f,hs,rfl⟩,j⟩ | ⟨_,⟨A,e,k,_,f,hs,rfl⟩,j⟩⟩
  . have i:z ∉ e:=fun hm=>f (hs ▸ a0v _ hm);have ht:=m8 (m7 j);rw [a0n i] at ht;rcases k with ⟨a,b,m,rfl,hz⟩;have hu:=a1k ({a,b}:Finset ℕ) e;have h1:=a1o a {b};simp only [a1d] at h1
    have hcard':(insert z e).card=zs.length+1:=by
     rw [a0n i];rw [hs] at hc;simp only [a0r] at hc;omega
    exact ⟨insert z e,a0d ⟨⟨{a,b},e,⟨a,b,m,rfl,hz⟩,l,f,hs,rfl⟩,ih j hcard'⟩⟩
  . have i:z ∉ e:=fun hm=>f (hs ▸ a0v _ hm);have ht:=m8 (m7 j);rw [a0n i] at ht;rcases k with ⟨a,rfl,_⟩;have hu:=a1k ({a}:Finset ℕ) e;rw [hs] at hc;simp only [a1d,a0r] at hu hc;omega
lemma Uy {isU1 isU2:Bool} {s0 s1 i4:Finset ℕ} {z1 z2:ℕ}
  (h1:q2 bop uop isU1 s0 z1 s1) (h2:q2 bop uop isU2 s1 z2 i4)
  (v:¬ H0 bop uop isU2 z1 s1 z2 i4) :
  (∃ s' ⊆ s0,q2 bop uop isU1 s' z1 i4) \/
  (z2 < z1/\∃ sm,q2 bop uop isU2 s0 z2 sm/\q2 bop uop isU1 sm z1 i4):=by
 rcases h1 with ⟨A1,r1,t,k,hs0,hs1⟩;rcases h2 with ⟨A2,r2,s,j,hs1',u⟩;have z:z1≠z2:=fun he=>j (hs1 ▸ he ▸ a1l _ _)
 have o:¬ (z1=0\/z1 ∈ A2\/z1 < z2):=fun hc =>
  v ⟨A2,r2,s,hc,j,hs1',u⟩
 have i:z1 ∉ A2:=fun hm=>o (a0c (a0d hm))
 have z0:z2 < z1:=by
  have hle:z2 <= z1:=a1i (fun h=>o (a0c (a0c h)));omega
 have q:z1 ∈ r2:=by
  have hm:z1 ∈ A2 ∪ r2:=hs1' ▸ hs1 ▸ a1l _ _;exact (a12.mp hm).resolve_left i
 let Q:=r2.erase z1;have r:z1 ∉ Q:=Finset.notMem_erase z1 r2;have f:r2=insert z1 Q:=(a2z q).symm;have n:z1 ∉ r1:=fun hm=>k (hs0 ▸ a0v _ hm)
 have e:r1=A2 ∪ Q:=by
  ext x
  have y:x ∈ insert z1 r1<->x ∈ insert z1 (A2 ∪ Q):=by
   have:insert z1 r1=A2 ∪ insert z1 Q:=by rw [<- hs1,hs1',<- f]
   rw [this,Finset.union_insert]
  by_cases hx:x=z1
  . subst hx;simp [n,i,r]
  . simpa [a0g,hx] using y
 by_cases m:z2 ∈ s0
 . left;have l:z2 ∉ r1:=fun hm=>j (hs1 ▸ a1p hm);have p:z2 ∈ A1:=(a12.mp (hs0 ▸ m)).resolve_right l;refine ⟨A1 ∪ Q,?_,A1,insert z2 Q,t,?_,?_,?_⟩
   . rw [hs0,e];exact a20 a18
   . intro hm;exact k (hs0 ▸ (a20 (e ▸ a18)) hm)
   . ext x;simp only [a12,a0g];constructor
     . rintro (h | h)
       . exact a0d h
       . exact a0c (a0c h)
     . rintro (h | rfl | h)
       . exact a0d h
       . exact a0d p
       . exact a0c h
   . rw [u,f,a21]
 . right
   refine ⟨z0,insert z2 (A1 ∪ Q),
    ⟨A2,A1 ∪ Q,s,m,?_,rfl⟩,
    ⟨A1,insert z2 Q,t,?_,?_,?_⟩⟩
   . rw [hs0,e];ext x;simp only [a12];tauto
   . intro hm;rcases a0g.mp hm with he | hm'
     . exact z he
     . exact k (hs0 ▸ (a20 (e ▸ a18)) hm')
   . rw [Finset.union_insert]
   . rw [u,f,a21]
def E2:List ℕ->List ℕ->Prop
 | [],[]=>False
 | a::xs,b::ys=>a < b\/(a=b/\E2 xs ys)
 | _,_=>False
lemma Ua (pfx:List ℕ) {xs ys:List ℕ} (h:E2 xs ys) :
  E2 (pfx++xs) (pfx++ys):=by
 induction pfx with
 | nil=>exact h
 | cons a pfx ih=>exact a0c ⟨rfl,ih⟩
lemma Vk:∀ (t:ℕ) (P:List ℕ->Prop),
  (∃ xs,xs.length=t/\P xs) ->
  ∃ xs,xs.length=t/\P xs/\∀ ys,ys.length=t->P ys->¬ E2 ys xs:=by
 intro t;induction t with
 | zero =>
  intro P ⟨xs,f,hP⟩;have hx:xs=[]:=a2h f;subst hx;exact ⟨[],rfl,hP,fun ys j _=>by rw [a2h j];exact id⟩
 | succ t ih =>
  intro P n
  classical
  have e:∃ a:ℕ,∃ tl:List ℕ,tl.length=t/\P (a::tl):=by
   rcases n with ⟨xs,f,hP⟩
   cases xs with
   | nil=>simp at f
   | cons a tl=>exact ⟨a,tl,a0b.inj f,hP⟩
  let a0:=Nat.find e;have ha0:∃ tl:List ℕ,tl.length=t/\P (a0::tl):=Nat.find_spec e;obtain ⟨tl0,i,k,h⟩:=ih (fun tl=>P (a0::tl)) ha0;refine ⟨a0::tl0,by simp [i],k,fun ys j m l=>?_⟩
  cases ys with
  | nil=>simp at j
  | cons b yt =>
   rcases l with hlt | ⟨rfl,hlex'⟩
   . exact Nat.find_min e hlt ⟨yt,a0b.inj j,m⟩
   . exact h yt (a0b.inj j) m hlex'
def r4 (bop:ℕ->ℕ->Finset ℕ) (uop:ℕ->Finset ℕ):ℕ->List ℕ->Finset ℕ->Finset ℕ->Prop
 | un,[],s0,s=>un=0/\s=s0
 | un,z::zs,s0,s=>∃ sm,
   (q2 bop uop false s0 z sm/\r4 bop uop un zs sm s) \/
   (0 < un/\q2 bop uop true s0 z sm/\r4 bop uop (un - 1) zs sm s)
lemma Uk {u1 u2:ℕ} {p q:List ℕ} {s0 s1 i4:Finset ℕ}
  (h1:r4 bop uop u1 p s0 s1) (h2:r4 bop uop u2 q s1 i4) :
  r4 bop uop (u1+u2) (p++q) s0 i4:=by
 induction p generalizing u1 s0 with
 | nil=>rcases h1 with ⟨rfl,rfl⟩;simpa using h2
 | cons z p ih =>
  rcases h1 with ⟨sm,⟨hs,e⟩ | ⟨hpos,hs,e⟩⟩
  . exact ⟨sm,a0d ⟨hs,ih e⟩⟩
  . have f:(u1 - 1)+u2=(u1+u2) - 1:=by omega
    exact ⟨sm,a0c ⟨by omega,hs,f ▸ ih e⟩⟩
lemma Uz {un:ℕ} {isU:Bool} {p:List ℕ} {s0 s1 i4:Finset ℕ} {z:ℕ}
  (h1:r4 bop uop un p s0 s1) (h2:q2 bop uop isU s1 z i4) :
  r4 bop uop (un+isU.toNat) (p++[z]) s0 i4:=by
 apply Uk h1
 cases isU with
 | false=>exact ⟨i4,a0d ⟨h2,rfl,rfl⟩⟩
 | true=>exact ⟨i4,a0c ⟨Nat.zero_lt_one,h2,rfl,rfl⟩⟩
lemma To {u1 u2:ℕ} {p q:List ℕ} {s0 s1:Finset ℕ}
  (h1:r4 bop uop u1 p s0 s1) (h2:i1 bop uop goal u2 q s1) :
  i1 bop uop goal (u1+u2) (p++q) s0:=by
 induction p generalizing u1 s0 with
 | nil=>rcases h1 with ⟨rfl,rfl⟩;simpa using h2
 | cons z p ih =>
  rcases h1 with ⟨sm,⟨hs,e⟩ | ⟨hpos,hs,e⟩⟩
  . exact ⟨sm,a0d ⟨hs,ih e⟩⟩
  . have f:(u1 - 1)+u2=(u1+u2) - 1:=by omega
    exact ⟨sm,a0c ⟨by omega,hs,f ▸ ih e⟩⟩
lemma Tx {un:ℕ} {p:List ℕ} {av0 s0 s:Finset ℕ}
  (j:s0 ⊆ av0) (h:r4 bop uop un p s0 s) :
  l4 bop uop p.length un av0 s:=by
 have go:∀ (p:List ℕ) (u un0 un1:ℕ) (s1 i4:Finset ℕ),
   l4 bop uop u un0 av0 s1->r4 bop uop un1 p s1 i4 ->
   l4 bop uop (u+p.length) (un0+un1) av0 i4:=by
  intro p;induction p with
  | nil =>
   intro u un0 un1 s1 i4 hr e;rcases e with ⟨rfl,rfl⟩;simpa using hr
  | cons z p ih =>
   intro u un0 un1 s1 i4 hr e;rcases e with ⟨sm,⟨i,f⟩ | ⟨hpos,i,f⟩⟩
   . have hr':=Cy hr i;have res:=ih (u+1) un0 un1 sm i4 (by simpa using hr') f;simpa [a0r,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using res
   . have hr':=Cy hr i;have res:=ih (u+1) (un0+1) (un1 - 1) sm i4 (by simpa using hr') f;have k:(un0+1)+(un1 - 1)=un0+un1:=by omega
     rw [k] at res;simpa [a0r,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using res
 simpa using go p 0 0 un s0 s j h
lemma Tq:∀ (L:List ℕ) (un:ℕ) (z1:ℕ) (s_cur s:Finset ℕ),
  r4 bop uop un (L++[z1]) s_cur s ->
  ∃ (isU1:Bool) (u_prev:ℕ) (s_prev:Finset ℕ),
   u_prev+isU1.toNat=un/\r4 bop uop u_prev L s_cur s_prev/\q2 bop uop isU1 s_prev z1 s:=by
 intro L;induction L with
 | nil =>
  intro un z1 s_cur s hr;simp only [a2i] at hr;rcases hr with ⟨sm,⟨hs1,rfl,rfl⟩ | ⟨k,hs1,h0,rfl⟩⟩
  . exact ⟨false,0,s_cur,rfl,⟨rfl,rfl⟩,hs1⟩
  . exact ⟨true,0,s_cur,by simp only [a2j];omega,⟨rfl,rfl⟩,hs1⟩
 | cons u us ihp =>
  intro un z1 s_cur s hr;rcases hr with ⟨sm,⟨j,e⟩ | ⟨k,j,e⟩⟩
  . obtain ⟨isU1,u_prev,s_prev,h,f,i⟩:=ihp un z1 sm s e;exact ⟨isU1,u_prev,s_prev,h,⟨sm,a0d ⟨j,f⟩⟩,i⟩
  . obtain ⟨isU1,u_prev,s_prev,h,f,i⟩:=ihp (un - 1) z1 sm s e;exact ⟨isU1,u_prev+1,s_prev,by omega,⟨sm,a0c ⟨a1v _,j,by simpa using f⟩⟩,i⟩
lemma Ui {nu_tot t:ℕ} {av0 s0:Finset ℕ} {full_zs:List ℕ} (hs0:s0 ⊆ av0)
  (q:∀ zs,zs.length < t->∀ s ⊆ av0,¬ i1 bop uop goal nu_tot zs s)
  (p:∀ ys,ys.length=t->(∃ s' ⊆ av0,i1 bop uop goal nu_tot ys s')->¬ E2 ys full_zs) :
  ∀ (sfx:List ℕ) (pfx:List ℕ) (un_pfx nu_sfx:ℕ) (s:Finset ℕ),
   un_pfx+nu_sfx <= nu_tot ->
   pfx++sfx=full_zs ->
   full_zs.length=t ->
   r4 bop uop un_pfx pfx s0 s ->
   i1 bop uop goal nu_sfx sfx s ->
   m0 bop uop goal nu_sfx (pfx.getLastD 0) sfx s:=by
 intro sfx;induction sfx with
 | nil=>intro pfx un_pfx nu_sfx s _ _ _ _ zb;exact zb
 | cons z2 sfx ih =>
  intro pfx un_pfx nu_sfx s hsum f l n zb
  have mk_step:∀ (isU2:Bool) (nu_tl:ℕ) (s_next:Finset ℕ),
    isU2.toNat+nu_tl <= nu_sfx ->
    q2 bop uop isU2 s z2 s_next ->
    i1 bop uop goal nu_tl sfx s_next ->
    H0 bop uop isU2 (pfx.getLastD 0) s z2 s_next /\
    m0 bop uop goal nu_tl z2 sfx s_next:=by
   intro isU2 nu_tl s_next hnu2 i e
   have zd:H0 bop uop isU2 (pfx.getLastD 0) s z2 s_next:=by
    cases z0:pfx.reverse with
    | nil =>
     have hp:pfx=[]:=List.reverse_eq_nil_iff.mp z0;subst hp;rcases i with ⟨A,zi,zo,hz,hs,hs'⟩;exact ⟨A,zi,zo,a0d rfl,hz,hs,hs'⟩
    | cons z1 prev_rev =>
     have hp:pfx=prev_rev.reverse++[z1]:=by
      have:=congrArg List.reverse z0;simpa using this
     have zg:pfx.getLastD 0=z1:=by rw [hp];simp
     rw [zg]
     by_contra zm
     obtain ⟨isU1,u_prev,s_prev,hu_eq,k,zj⟩ :=
      Tq prev_rev.reverse un_pfx z1 s0 s (hp ▸ n)
     rcases Uy zj i zm with ⟨s',hs'sub,h⟩ | ⟨zp,sm,v,u⟩
     . have zc:l4 bop uop prev_rev.reverse.length u_prev av0 s' :=
        T9 (Tx hs0 k) hs'sub
       have m:i1 bop uop goal (isU1.toNat+nu_tl) (z1::sfx) s':=by
        cases isU1 with
        | false=>exact ⟨s_next,a0d ⟨h,by simpa using e⟩⟩
        | true=>exact ⟨s_next,a0c ⟨by simp only [a2j];omega,h,by simpa using e⟩⟩
       have zh:j4 bop uop goal (1+sfx.length) (isU1.toNat+nu_tl) s':=by
        simpa [Nat.add_comm] using Ct m
       have z:j4 bop uop goal (prev_rev.reverse.length+(1+sfx.length)) nu_tot av0 :=
        B3 (Dp zc zh) (by omega)
       obtain ⟨zs',hzs'_le,s_w,zk,za⟩:=Dm z
       have zf:zs'.length < t:=by
        rw [<- f,hp] at l;simp only [a22,a0r,List.length_nil] at l;omega
       exact q zs' zf s_w zk za
     . let ys:=prev_rev.reverse++(z2::z1::sfx)
       have o:i1 bop uop goal (isU2.toNat+(isU1.toNat+nu_tl)) (z2::z1::sfx) s_prev:=by
        have h1:i1 bop uop goal (isU1.toNat+nu_tl) (z1::sfx) sm:=by
         cases isU1 with
         | false=>exact ⟨s_next,a0d ⟨u,by simpa using e⟩⟩
         | true=>exact ⟨s_next,a0c ⟨by simp only [a2j];omega,u,by simpa using e⟩⟩
        cases isU2 with
        | false=>exact ⟨sm,a0d ⟨v,by simpa using h1⟩⟩
        | true=>exact ⟨sm,a0c ⟨by simp only [a2j];omega,v,by simpa using h1⟩⟩
       have y:i1 bop uop goal nu_tot ys s0 :=
        Cz (To k o) (by omega)
       have x:ys.length=t:=by
        rw [<- f,hp] at l;simp only [ys,a22,a0r,List.length_nil] at l ⊢;omega
       have zn:E2 ys full_zs:=by
        have zq:full_zs=prev_rev.reverse++(z1::z2::sfx):=by rw [<- f,hp];simp
        rw [zq];exact Ua prev_rev.reverse (a0d zp)
       exact p ys x ⟨s0,hs0,y⟩ zn
   have hreach':r4 bop uop (un_pfx+isU2.toNat) (pfx++[z2]) s0 s_next:=Uz n i;have heq':(pfx++[z2])++sfx=full_zs:=by simpa [a0s] using f
   have hlast':(pfx++[z2]).getLastD 0=z2:=by simp
   have j:=ih (pfx++[z2]) (un_pfx+isU2.toNat) nu_tl s_next (by omega) heq' l hreach' e;rw [hlast'] at j;exact ⟨zd,j⟩
  rcases zb with ⟨s_next,⟨i,e⟩ | ⟨zl,i,e⟩⟩
  . obtain ⟨ze,r⟩:=mk_step false nu_sfx s_next (by simp) i e;exact ⟨s_next,a0d ⟨ze,r⟩⟩
  . obtain ⟨ze,r⟩:=mk_step true (nu_sfx - 1) s_next (by simp;omega) i e;exact ⟨s_next,a0c ⟨zl,ze,r⟩⟩
theorem Vc {k nu:ℕ} {av0:Finset ℕ} (h:j4 bop uop goal k nu av0) :
  ∃ zs:List ℕ,zs.length <= k/\∃ s ⊆ av0,m0 bop uop goal nu 0 zs s:=by
 classical
 obtain ⟨zs0,q,s0,hs0,m⟩:=Dm h
 have l:∃ t:ℕ,∃ zs:List ℕ,zs.length=t/\∃ s ⊆ av0,i1 bop uop goal nu zs s :=
  ⟨zs0.length,zs0,rfl,s0,hs0,m⟩
 let t:=Nat.find l;have o:t <= k:=le_trans (Nat.find_min' l ⟨zs0,rfl,s0,hs0,m⟩) q;have j:∃ zs:List ℕ,zs.length=t/\∃ s ⊆ av0,i1 bop uop goal nu zs s:=Nat.find_spec l
 have f:∀ zs,zs.length < t->∀ s ⊆ av0,¬ i1 bop uop goal nu zs s:=by
  intro zs r s hs n;exact Nat.find_min l r ⟨zs,rfl,s,hs,n⟩
 obtain ⟨zs,e,⟨s,hs,n⟩,i⟩ :=
  Vk t (fun xs=>∃ s ⊆ av0,i1 bop uop goal nu xs s) j
 refine ⟨zs,e ▸ o,s,hs,?_⟩;have p:=Ui hs f i zs [] 0 nu s (by omega) rfl e ⟨rfl,rfl⟩ n;simpa using p
end Por
section Lists
theorem Xd {β:Type} (L:List β) (f:β->Bool) (c:ℕ)
  (h1:(L.take c).all f=true) (h2:(L.drop c).all f=true):L.all f=true:=by
 rw [<- List.take_append_drop c L,a2k,h1,h2];rfl
theorem Xp {β:Type} (L:List β) (f:β->Bool) (s c:ℕ)
  (h1:((L.drop s).take c).all f=true) (h2:(L.drop (s+c)).all f=true) :
  (L.drop s).all f=true:=by
 have h2':((L.drop s).drop c).all f=true:=by rwa [List.drop_drop]
 rw [<- List.take_append_drop c (L.drop s),a2k,h1,h2'];rfl
theorem y3 {β:Type} {L:List β} {f:β->Bool} {c:ℕ}
  (h1:(L.take c).all f=true) (h2:(L.drop c).all f=true):L.all f=true :=
 Xd L f c h1 h2
theorem i9 {β:Type} {L:List β} {f:β->Bool} {s c:ℕ}
  (h1:((L.drop s).take c).all f=true) (h2:(L.drop (s+c)).all f=true) :
  (L.drop s).all f=true :=
 Xp L f s c h1 h2
theorem a5 {α:Type} {P:α->Prop}:∀ x ∈ ([]:List α),P x:=fun _ h=>nomatch h
theorem Xf {α:Type} {P:α->Prop} {a:α} {l:List α} (ha:P a) (hl:∀ x ∈ l,P x) :
 ∀ x ∈ a::l,P x:=fun _ h=>(a0l.mp h).elim (fun e=>e ▸ ha) (hl _)
theorem M5 {α:Type} {f:α->ℕ} {goal:ℕ} {ws:List α}
  (hn:(ws.map f).Nodup) (hs:(ws.map f).toFinset={goal}) :
  ∃ a,ws=[a]/\f a=goal:=by
 have hc:=a00 hn;rw [hs] at hc
 cases ws with
 | nil=>simp at hc
 | cons w ws =>
  cases ws with
  | nil=>exact ⟨w,rfl,by simpa using hs⟩
  | cons=>simp at hc
lemma Em {α:Type} {a b:α} {ws:List α} (ha:a ∈ ws) (hb:b ∈ ws) (f:a≠b) :
  ∃ l0 l1 e,ws=l0++(a::(l1++(b::e)))\/ws=l0++(b::(l1++(a::e))):=by
 induction ws with
 | nil=>simp at ha
 | cons x xs ih =>
  simp only [a0l] at ha hb;rcases ha with rfl | ha'
  . rcases hb with rfl | hb'
    . exact absurd rfl f
    . obtain ⟨l1,e,rfl⟩:=a23 hb';exact ⟨[],l1,e,a0d rfl⟩
  . rcases hb with rfl | hb'
    . obtain ⟨l1,e,rfl⟩:=a23 ha';exact ⟨[],l1,e,a0c rfl⟩
    . obtain ⟨l0,l1,e,h | h⟩:=ih ha' hb'
      . exact ⟨x::l0,l1,e,a0d (by simp [h])⟩
      . exact ⟨x::l0,l1,e,a0c (by simp [h])⟩
end Lists
section BitPacked
lemma i2 (a b:ℕ):land a b=a&&&b:=rfl
lemma h7 (a b:ℕ):lor a b=a|||b:=rfl
lemma r5 (a b:ℕ):xor a b=a^^^b:=rfl
theorem d7 {α:Type} (f t:α) (c:Bool) :
  (a0a (motive:=fun _=>α) f t c)=if c=true then t else f:=by
 cases c <;> rfl
def b6 (x l:ℕ):ℕ:=(x>>>(6*l))&&&63
lemma O0 (x l:ℕ):b6 x l=(x/64^l) % 64:=by
 unfold b6;have f:(63:ℕ)=2^6 - 1:=by decide
 have e:(64:ℕ)^l=2^(6*l):=by
  have:(64:ℕ)=2^6:=by decide
  rw [this,<- Nat.pow_mul]
 rw [Nat.shiftRight_eq_div_pow,f,Nat.and_two_pow_sub_one_eq_mod,e]
lemma n4 (x:ℕ):b6 x 0=x % 64:=by rw [O0];simp
lemma n3 (x l:ℕ):b6 x (l+1)=b6 (x/64) l:=by
 rw [O0,O0,Nat.div_div_eq_div_mul,a09,a1a]
lemma u8 (x y l:ℕ):b6 (x&&&y) l=b6 x l&&&b6 y l:=by
 unfold b6;apply ar;intro r;simp only [ap,a24]
 cases x.testBit (6*l+r) <;> cases y.testBit (6*l+r) <;> cases (63:ℕ).testBit r <;> rfl
lemma q1 (x y l:ℕ):b6 (x|||y) l=b6 x l|||b6 y l:=by
 unfold b6;apply ar;intro r;simp only [ap,aq,a24]
 cases x.testBit (6*l+r) <;> cases y.testBit (6*l+r) <;> cases (63:ℕ).testBit r <;> rfl
lemma U0:∀ (L x y:ℕ),x < 64^L->y < 64^L ->
  (∀ l < L,b6 x l+b6 y l < 64) ->
  x+y < 64^L/\∀ l < L,b6 (x+y) l=b6 x l+b6 y l:=by
 intro L;induction L with
 | zero =>
  intro x y hx hy _;have m:x=0:=by simp at hx;omega
  have k:y=0:=by simp at hy;omega
  subst m k;exact ⟨by decide,fun l hl=>by omega⟩
 | succ L ih =>
  intro x y hx hy e;have hx':x/64 < 64^L:=a1m (by simpa [a09,a1a] using hx);have hy':y/64 < 64^L:=a1m (by simpa [a09,a1a] using hy);have h0:x % 64+y % 64 < 64:=by simpa [n4] using e 0 (a1v L)
  have f:∀ l < L,b6 (x/64) l+b6 (y/64) l < 64:=fun l hl=>by
   simpa [n3] using e (l+1) (a2b hl)
  obtain ⟨hlt',h⟩:=ih (x/64) (y/64) hx' hy' f;have j:(x+y)/64=x/64+y/64:=by omega
  have i:(x+y) % 64=x % 64+y % 64:=by omega
  refine ⟨?_,fun l hl=>?_⟩
  . have:64^(L+1)=64*64^L:=by rw [a09,a1a]
    omega
  . cases l with
    | zero=>rw [n4,n4,n4,i]
    | succ l=>rw [n3,n3,n3,j];exact h l (a13 hl)
lemma k9:∀ (L x y:ℕ),x < 64^L->y < 64^L ->
  (∀ l < L,b6 y l <= b6 x l) ->
  x - y < 64^L/\∀ l < L,b6 (x - y) l=b6 x l - b6 y l:=by
 intro L;induction L with
 | zero =>
  intro x y hx hy _;have o:x=0:=by simp at hx;omega
  have n:y=0:=by simp at hy;omega
  subst o n;exact ⟨by decide,fun l hl=>by omega⟩
 | succ L ih =>
  intro x y hx hy j;have hx':x/64 < 64^L:=a1m (by simpa [a09,a1a] using hx);have hy':y/64 < 64^L:=a1m (by simpa [a09,a1a] using hy);have h0:y % 64 <= x % 64:=by simpa [n4] using j 0 (a1v L)
  have e:∀ l < L,b6 (y/64) l <= b6 (x/64) l:=fun l hl=>by
   simpa [n3] using j (l+1) (a2b hl)
  obtain ⟨hlt',f⟩:=ih (x/64) (y/64) hx' hy' e
  have hge_div:y/64 <= x/64:=by
   by_contra p
   have q:x/64 < y/64:=Nat.lt_of_not_le p
   have:∀ (k a b:ℕ),a < 64^k->b < 64^k->(∀ l < k,b6 b l <= b6 a l)->b <= a:=by
    intro k;induction k with
    | zero=>intro a b ha hb _;simp at ha hb;omega
    | succ k ihk =>
     intro a b ha hb h;have ha':a/64 < 64^k:=a1m (by simpa [a09,a1a] using ha);have hb':b/64 < 64^k:=a1m (by simpa [a09,a1a] using hb);have hhd:b % 64 <= a % 64:=by simpa [n4] using h 0 (a1v k)
     have htl:=ihk (a/64) (b/64) ha' hb' (fun l hl=>by simpa [n3] using h (l+1) (a2b hl))
     omega
   exact absurd (this L (x/64) (y/64) hx' hy' e) (Nat.not_le_of_gt q)
  have m:(x - y)/64=x/64 - y/64:=by omega
  have i:(x - y) % 64=x % 64 - y % 64:=by omega
  refine ⟨lt_of_le_of_lt (Nat.sub_le x y) hx,fun l hl=>?_⟩
  cases l with
  | zero=>rw [n4,n4,n4,i]
  | succ l=>rw [n3,n3,n3,m];exact f l (a13 hl)
def g1:ℕ->ℕ
 | 0=>0
 | L+1=>32+64*g1 L
def k4 (K:ℕ):List (ℕ×ℕ)->ℕ
 | []=>0
 | (_,lb)::rest=>(32+K - lb)+64*k4 K rest
lemma y5:∀ (L x:ℕ),x < 64^L ->
  (x&&&g1 L=g1 L<->∀ l < L,32 <= b6 x l):=by
 intro L;induction L with
 | zero =>
  intro x hx;have j:x=0:=by simp at hx;omega
  subst j;simp [g1]
 | succ L ih =>
  intro x hx;have hx':x/64 < 64^L:=a1m (by simpa [a09,a1a] using hx)
  have f:∀ a b:ℕ,(a&&&b=b)<->(a % 64&&&b % 64=b % 64/\(a/64)&&&(b/64)=b/64):=by
   intro a b;constructor
   . intro h;constructor
     . apply ar;intro r;have e:(64:ℕ)=2^6:=by decide
       rw [ap,e,a2l,a2l]
       by_cases hr:r < 6
       . simp only [hr,decide_true,ai];rw [<- ap,h]
       . simp [hr]
     . apply ar;intro r;have e:(64:ℕ)=2^6:=by decide
       rw [ap,e,a2m,a2m,<- ap,h]
   . rintro ⟨hlo,hhi⟩
     apply ar;intro r
     by_cases hr:r < 6
     . have e:(64:ℕ)=2^6:=by decide
       have h1:=congrArg (fun n=>n.testBit r) hlo;rw [ap,e,a2l,a2l] at h1;simp only [hr,decide_true,ai] at h1;rw [ap];exact h1
     . have e:(64:ℕ)=2^6:=by decide
       have hr':r=(r - 6)+6:=by omega
       have h1:=congrArg (fun n=>n.testBit (r - 6)) hhi;rw [ap,e,a2m,a2m] at h1;rw [hr',ap];exact h1
  rw [f];unfold g1;have hm:(32+64*g1 L) % 64=32:=by omega
  have hd:(32+64*g1 L)/64=g1 L:=by omega
  rw [hm,hd,ih (x/64) hx'];have i:∀ v < 64,(v&&&32=32<->32 <= v):=by decide
  rw [i (x % 64) (Nat.mod_lt x (by decide))];constructor
  . rintro ⟨h0,k⟩ l hl
    cases l with
    | zero=>rw [n4];exact h0
    | succ l=>rw [n3];exact k l (a13 hl)
  . intro h;exact ⟨by simpa [n4] using h 0 (a1v L),
     fun l hl=>by simpa [n3] using h (l+1) (a2b hl)⟩
lemma M8 (K:ℕ) (lanes:List (ℕ×ℕ))
  (hK:K <= 30) (i:∀ p ∈ lanes,1 <= p.2/\p.2 <= 19+K) :
  k4 K lanes < 64^lanes.length /\
  ∀ l < lanes.length,b6 (k4 K lanes) l=32+K - (lanes.getD l (0,0)).2:=by
 induction lanes with
 | nil=>exact ⟨by simp [k4],fun l hl=>by simp at hl⟩
 | cons p e ih =>
  have hp:=i p (by simp);obtain ⟨hlt,f⟩:=ih (fun q hq=>i q (a1x _ hq));have hval:32+K - p.2 < 64:=by omega
  unfold k4;refine ⟨?_,fun l hl=>?_⟩
  . simp only [a0r,a09,a1a];omega
  . cases l with
    | zero=>rw [n4];simp only [a2n];omega
    | succ l =>
     rw [n3];have h:((32+K - p.2)+64*k4 K e)/64=k4 K e:=by omega
     rw [h];simpa [a2o] using f l (a13 hl)
lemma t5 {x y L:ℕ} (hx:x < 64^L):x&&&y < 64^L :=
 lt_of_le_of_lt Nat.and_le_left hx
lemma W9 {u v:ℕ} (hu:u <= 1) (hv:v <= 1):(u|||v) <= 1/\((u|||v)=1->u=1\/v=1):=by
 rcases (by omega:u=0\/u=1) with rfl | rfl <;> rcases (by omega:v=0\/v=1) with rfl | rfl <;> decide
lemma O2 {u v:ℕ} (hu:u <= 1) (hv:v <= 1):(u&&&v) <= 1/\((u&&&v)=1->u=1/\v=1):=by
 rcases (by omega:u=0\/u=1) with rfl | rfl <;> rcases (by omega:v=0\/v=1) with rfl | rfl <;> decide
lemma Vp {x y:ℕ} (hx:x <= 1) (hy:y <= 1) :
  (x=0/\y=0->(x&&&y)=0/\x+y=0) /\
  (x=1\/y=1->x+y=(x&&&y)+1):=by
 rcases (by omega:x=0\/x=1) with rfl | rfl <;> rcases (by omega:y=0\/y=1) with rfl | rfl <;> decide
lemma Ur {aa ab ba bb:ℕ} (h1:aa <= 1) (h2:ab <= 1) (h3:ba <= 1) (h4:bb <= 1) :
  ((aa|||ab)&&&(ba|||bb)) <= ((aa|||ba)|||(ab&&&bb)):=by
 rcases (by omega:aa=0\/aa=1) with rfl | rfl <;> rcases (by omega:ab=0\/ab=1) with rfl | rfl <;>
 rcases (by omega:ba=0\/ba=1) with rfl | rfl <;> rcases (by omega:bb=0\/bb=1) with rfl | rfl <;> decide
lemma Vb {aa ab ba bb:ℕ} (h1:aa <= 1) (h2:ab <= 1) (h3:ba <= 1) (h4:bb <= 1) :
  ((aa|||ab)&&&(ba|||bb)) <= ((aa&&&ba)|||(ab|||bb)):=by
 rcases (by omega:aa=0\/aa=1) with rfl | rfl <;> rcases (by omega:ab=0\/ab=1) with rfl | rfl <;>
 rcases (by omega:ba=0\/ba=1) with rfl | rfl <;> rcases (by omega:bb=0\/bb=1) with rfl | rfl <;> decide
lemma Vq {u v x y:ℕ} (h1:u <= 1) (h2:v <= 1) (h3:x <= 1) (h4:y <= 1) :
  ((u|||x)|||(v&&&y)) <= 1:=by
 rcases (by omega:u=0\/u=1) with rfl | rfl <;> rcases (by omega:v=0\/v=1) with rfl | rfl <;>
 rcases (by omega:x=0\/x=1) with rfl | rfl <;> rcases (by omega:y=0\/y=1) with rfl | rfl <;> decide
lemma Vv {u v x y:ℕ} (h1:u <= 1) (h2:v <= 1) (h3:x <= 1) (h4:y <= 1) :
  ((u&&&x)|||(v|||y)) <= 1:=by
 rcases (by omega:u=0\/u=1) with rfl | rfl <;> rcases (by omega:v=0\/v=1) with rfl | rfl <;>
 rcases (by omega:x=0\/x=1) with rfl | rfl <;> rcases (by omega:y=0\/y=1) with rfl | rfl <;> decide
lemma r7 {x y L:ℕ} (hx:x < 64^L) (hy:y < 64^L):x|||y < 64^L:=by
 have e:(64:ℕ)^L=2^(6*L):=by
  have:(64:ℕ)=2^6:=by decide
  rw [this,<- Nat.pow_mul]
 rw [e] at hx hy ⊢;exact Nat.or_lt_two_pow hx hy
def m2:ℕ->ℕ
 | 0=>0
 | n+1=>1+64*m2 n
lemma Do (L:ℕ):m2 L < 64^L:=by
 induction L with
 | zero=>decide
 | succ L ih =>
  unfold m2;rw [a09,a1a];omega
lemma M2 (L l:ℕ) (hl:l < L):b6 (m2 L) l=1:=by
 induction L generalizing l with
 | zero=>omega
 | succ L ih =>
  unfold m2
  cases l with
  | zero=>rw [n4];omega
  | succ l =>
   rw [n3];have e:(1+64*m2 L)/64=m2 L:=by omega
   rw [e];exact ih l (a13 hl)
lemma Tp (L:ℕ):g1 L=32*m2 L:=by
 induction L with
 | zero=>rfl
 | succ L ih =>
  unfold g1 m2;rw [ih];omega
lemma Ut (L:ℕ):shiftRight (g1 L) 5=m2 L:=by
 change (g1 L)>>>5=m2 L;rw [Nat.shiftRight_eq_div_pow,Tp];have e:(2:ℕ)^5=32:=by decide
 rw [e,Nat.mul_div_cancel_left _ (by decide)]
lemma N7 (x y l:ℕ):b6 (x^^^y) l=b6 x l^^^b6 y l:=by
 unfold b6;apply ar;intro r;simp only [ap,a0p,a24]
 cases x.testBit (6*l+r) <;> cases y.testBit (6*l+r) <;> cases (63:ℕ).testBit r <;> rfl
lemma Dx {x y L:ℕ} (hx:x < 64^L) (hy:y < 64^L):x^^^y < 64^L:=by
 have e:64^L=2^(6*L):=by
  have:(64:ℕ)=2^6:=by decide
  rw [this,<- Nat.pow_mul]
 rw [e] at hx hy ⊢;exact Nat.xor_lt_two_pow hx hy
lemma Dh:∀ (L x y:ℕ),x < 64^L->y < 64^L ->
  (∀ l < L,b6 x l=b6 y l)->x=y:=by
 intro L;induction L with
 | zero =>
  intro x y hx hy _;simp at hx hy;omega
 | succ L ih =>
  intro x y hx hy e;have hx':x/64 < 64^L:=a1m (by simpa [a09,a1a] using hx);have hy':y/64 < 64^L:=a1m (by simpa [a09,a1a] using hy);have h0:x % 64=y % 64:=by simpa [n4] using e 0 (a1v L)
  have hdiv:x/64=y/64:=ih (x/64) (y/64) hx' hy' (fun l hl=>by
   simpa [n3] using e (l+1) (a2b hl))
  omega
lemma Vw {aa ab ba bb:ℕ} (h1:aa <= 1) (h2:ab <= 1) (h3:ba <= 1) (h4:bb <= 1)
  (ha:¬(aa=1/\ab=1)) (hb:¬(ba=1/\bb=1)) :
  let d:=(aa&&&(1^^^(ba|||bb)))|||(ba&&&(1^^^(aa|||ab)))
  d <= 1/\d+((aa|||ab)&&&(ba|||bb))=(aa|||ba)|||(ab&&&bb):=by
 rcases a1y.mp h1 with rfl | rfl <;>
 rcases a1y.mp h2 with rfl | rfl <;>
 rcases a1y.mp h3 with rfl | rfl <;>
 rcases a1y.mp h4 with rfl | rfl <;>
 first | exact False.elim (ha ⟨rfl,rfl⟩) | exact False.elim (hb ⟨rfl,rfl⟩) | decide
lemma Wd {aa ab ba bb:ℕ} (h1:aa <= 1) (h2:ab <= 1) (h3:ba <= 1) (h4:bb <= 1)
  (ha:¬(aa=1/\ab=1)) (hb:¬(ba=1/\bb=1)) :
  let d:=(ab&&&(1^^^(ba|||bb)))|||(bb&&&(1^^^(aa|||ab)))
  d <= 1/\d+((aa|||ab)&&&(ba|||bb))=(aa&&&ba)|||(ab|||bb):=by
 rcases a1y.mp h1 with rfl | rfl <;>
 rcases a1y.mp h2 with rfl | rfl <;>
 rcases a1y.mp h3 with rfl | rfl <;>
 rcases a1y.mp h4 with rfl | rfl <;>
 first | exact False.elim (ha ⟨rfl,rfl⟩) | exact False.elim (hb ⟨rfl,rfl⟩) | decide
lemma V2 (a b:ℕ):a <= a|||b:=by
 have go:∀ k x y:ℕ,x < 2^k->y < 2^k->(x|||y)=x+(y&&&(x^^^(x|||y))):=by
  intro k;induction k with
  | zero=>intro x y hx hy;simp at hx hy;subst hx hy;rfl
  | succ k ih =>
   intro x y hx hy;have hx':x/2 < 2^k:=a1m (by simpa [a09,a1a] using hx);have hy':y/2 < 2^k:=a1m (by simpa [a09,a1a] using hy);have hih:=ih (x/2) (y/2) hx' hy'
   have hd1:(x|||y)/2=(x/2)|||(y/2):=by
    apply ar;intro r;simp only [Nat.testBit_div_two,aq]
   have hd2:(y&&&(x^^^(x|||y)))/2=(y/2)&&&((x/2)^^^((x/2)|||(y/2))):=by
    apply ar;intro r;simp only [Nat.testBit_div_two,ap,a0p,aq]
   have h1:∀ n:ℕ,n % 2=(n.testBit 0).toNat:=by
    intro n;rw [Nat.testBit_zero];rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h]
   have hm:(x|||y) % 2=x % 2+(y&&&(x^^^(x|||y))) % 2:=by
    rw [h1,h1,h1,aq,ap,a0p,aq]
    cases x.testBit 0 <;> cases y.testBit 0 <;> decide
   omega
 have e:max a b < 2^(max a b+1) :=
  Nat.lt_trans (Nat.lt_succ_self (max a b)) (Nat.lt_two_pow_self)
 have h:=go (max a b+1) a b
  (lt_of_le_of_lt (le_max_left a b) e)
  (lt_of_le_of_lt (le_max_right a b) e)
 omega
lemma U9 (a b:ℕ):a&&&b <= a:=by
 have h:a=(a&&&b)|||a:=by
  apply ar;intro r;simp only [aq,ap]
  cases a.testBit r <;> cases b.testBit r <;> rfl
 conv_rhs=>rw [h]
 exact V2 (a&&&b) a
lemma Di (a b:ℕ):a&&&b <= b:=by
 rw [a0y];exact U9 b a
end BitPacked
section MaskOps
def e7 (M a b:ℕ):Finset ℕ:=({a&&&b,a|||b}:Finset ℕ).filter (fun z=>z≠0/\z≠M)
def f2 (M a:ℕ):Finset ℕ:=({M^^^a}:Finset ℕ).filter (fun z=>z≠0/\z≠M)
def j0 (M:ℕ) (av:Finset ℕ) (x:ℕ):Prop:=x=0\/x=M\/x ∈ av
lemma Ej (M a b:ℕ):e7 M a b=e7 M b a:=by
 simp [e7,a0y,a0o,a25]
lemma r3 (M a b:ℕ):(a&&&b)&&&M=(a&&&M)&&&(b&&&M):=by
 apply ar;intro r;simp only [ap]
 cases a.testBit r <;> cases b.testBit r <;> cases M.testBit r <;> rfl
lemma r8 (M a b:ℕ):(a|||b)&&&M=(a&&&M)|||(b&&&M):=by
 apply ar;intro r;simp only [ap,aq]
 cases a.testBit r <;> cases b.testBit r <;> cases M.testBit r <;> rfl
lemma H1 {M M':ℕ} (e:M'&&&M=M') (a:ℕ):(M^^^a)&&&M'=M'^^^(a&&&M'):=by
 apply ar;intro r;have hm:=congrArg (fun n=>n.testBit r) e;simp only [ap,a0p] at hm ⊢;revert hm;cases M'.testBit r <;> cases M.testBit r <;> cases a.testBit r <;> simp
lemma y8 {M x:ℕ} (h:x&&&M=x):x|||M=M:=by
 apply ar;intro r;have hm:=congrArg (fun n=>n.testBit r) h;simp only [ap,aq] at hm ⊢;revert hm;cases x.testBit r <;> cases M.testBit r <;> simp
lemma Df {M M':ℕ} (av:Finset ℕ) {a b z:ℕ}
  (ha:j0 M' av (a&&&M')) (hb:j0 M' av (b&&&M'))
  (hz:z ∈ e7 M a b) :
  j0 M' av (z&&&M') \/
  (∃ a' ∈ av,∃ b' ∈ av,a'≠b'/\(z&&&M') ∈ e7 M' a' b'):=by
 simp only [e7,a0k,a0g,a0m] at hz
 by_cases h0:z&&&M'=0
 . exact a0d (a0d h0)
 . by_cases h1:z&&&M'=M'
   . exact a0d (a0c (a0d h1))
   . rcases hz.1 with rfl | rfl
     . rw [r3] at h0 h1 ⊢;rcases ha with ha0 | ha1 | f
       . simp [ha0] at h0
       . left;rw [ha1,a0y,r3];simpa [a07] using hb
       . rcases hb with hb0 | hb1 | e
         . simp [hb0] at h0
         . left;rw [hb1,a03,a07];exact a0c (a0c f)
         . by_cases he:a&&&M'=b&&&M'
           . left;rw [he,a07];exact a0c (a0c e)
           . exact a0c ⟨a&&&M',f,b&&&M',e,he,
              a0k.mpr ⟨by simp,h0,h1⟩⟩
     . rw [r8] at h0 h1 ⊢;rcases ha with ha0 | ha1 | f
       . left;rw [ha0,Nat.zero_or];exact hb
       . rw [ha1,a0o,y8 (by rw [a03,a07])] at h1;exact absurd rfl h1
       . rcases hb with hb0 | hb1 | e
         . left;rw [hb0,a1r];exact a0c (a0c f)
         . rw [hb1,y8 (by rw [a03,a07])] at h1;exact absurd rfl h1
         . by_cases he:a&&&M'=b&&&M'
           . left;rw [he,Nat.or_self];exact a0c (a0c e)
           . exact a0c ⟨a&&&M',f,b&&&M',e,he,
              a0k.mpr ⟨by simp,h0,h1⟩⟩
lemma Dg {M M':ℕ} (e:M'&&&M=M') (av:Finset ℕ) {a z:ℕ}
  (ha:j0 M' av (a&&&M')) (hz:z ∈ f2 M a) :
  j0 M' av (z&&&M')\/(∃ a' ∈ av,(z&&&M') ∈ f2 M' a'):=by
 simp only [f2,a0k,a0m] at hz;rcases hz with ⟨rfl,_⟩;rw [H1 e];rcases ha with ha0 | ha1 | f
 . left;right;left;simp [ha0]
 . left;left;simp [ha1]
 . by_cases h0:M'^^^(a&&&M')=0
   . exact a0d (a0d h0)
   . by_cases h1:M'^^^(a&&&M')=M'
     . exact a0d (a0c (a0d h1))
     . exact a0c ⟨a&&&M',f,a0k.mpr ⟨a19 _,h0,h1⟩⟩
def f1 (M' w:ℕ):Bool:=decide (w&&&M'=0\/w&&&M'=M')
lemma t6 (M' w:ℕ):f1 M' w=true<->(w&&&M'=0\/w&&&M'=M'):=by
 unfold f1;simp
theorem Cr {M M' target:ℕ} (za:M'&&&M=M')
  (ze:target&&&M'≠0) (zd:target&&&M'≠M') :
  ∀ (zs:List ℕ) (nu:ℕ) (s:Finset ℕ) (av:Finset ℕ),
   i1 (e7 M) (f2 M) target nu zs s ->
   (∀ w ∈ s,j0 M' av (w&&&M')) ->
   ∃ m,m+(s.filter (fun w=>f1 M' w=true)).card <= zs.length /\
    j4 (e7 M') (f2 M') (target&&&M') m nu av:=by
 intro zs;induction zs with
 | nil =>
  intro nu s av z1 o;change s={target} at z1;subst z1
  have zg:f1 M' target=false:=by
   cases h:f1 M' target
   . rfl
   . rcases (t6 M' target).mp h with h0 | h1
     . exact absurd h0 ze
     . exact absurd h1 zd
  have zh:({target}:Finset ℕ).filter (fun w=>f1 M' w=true)=∅:=by
   ext x;simp only [a0k,a0m,a26,iff_false,not_and]
   rintro rfl;simp [zg]
  refine ⟨0,by simp [zh],?_⟩;rcases o target (a19 _) with h0 | h1 | hm
  . exact absurd h0 ze
  . exact absurd h1 zd
  . exact hm
 | cons z zs ih =>
  intro nu s av z1 o
  rcases z1 with ⟨s',⟨⟨A,e,⟨a,b,hab,rfl,hz⟩,y,hs,rfl⟩,v⟩ |
            ⟨zf,⟨A,e,⟨a,rfl,hz⟩,y,hs,rfl⟩,v⟩⟩
  . have zb:z ∉ e:=fun hm=>y (hs ▸ a0v _ hm)
    have f:∀ w ∈ e,j0 M' av (w&&&M'):=fun w hw =>
     o w (hs ▸ a0v _ hw)
    have r:a ∈ s:=hs ▸ a0x _ (by simp);have z2:b ∈ s:=hs ▸ a0x _ (by simp);have l:=o a r;have q:=o b z2
    have i:(s.filter (fun w=>f1 M' w=true)).card <=
      (e.filter (fun w=>f1 M' w=true)).card +
      (if f1 M' a=true then 1 else 0)+(if f1 M' b=true then 1 else 0):=by
     rw [hs,Finset.filter_union]
     have hu:=a1k (({a,b}:Finset ℕ).filter (fun w=>f1 M' w=true))
      (e.filter (fun w=>f1 M' w=true))
     have hpair:(({a,b}:Finset ℕ).filter (fun w=>f1 M' w=true)).card <=
       (if f1 M' a=true then 1 else 0)+(if f1 M' b=true then 1 else 0):=by
      rw [a2p,Finset.filter_singleton]
      split_ifs
      . exact le_trans (a1o _ _) (by simp)
      . simp
      . simp
      . simp
     omega
    have hcard_s':((insert z e).filter (fun w=>f1 M' w=true)).card =
      (e.filter (fun w=>f1 M' w=true)).card+(if f1 M' z=true then 1 else 0):=by
     rw [a2p]
     split_ifs with hf
     . rw [a0n (fun hm=>zb (a0k.mp hm).1)]
     . simp
    have t:f1 M' a=true->f1 M' b=true->f1 M' z=true:=by
     intro k n;rw [t6] at k n ⊢;simp only [e7,a0k,a0g,a0m] at hz;rcases hz.1 with rfl | rfl
     . rw [r3];rcases k with h1 | h1 <;> rcases n with h2 | h2 <;> simp [h1,h2]
     . rw [r8];rcases k with h1 | h1 <;> rcases n with h2 | h2 <;> simp [h1,h2]
    by_cases u:f1 M' a=true\/f1 M' b=true\/f1 M' z=true
    . have j:j0 M' av (z&&&M'):=by
       rcases u with k | n | z0
       . rcases (t6 M' a).mp k with h0 | h1
         . simp only [e7,a0k,a0g,a0m] at hz;rcases hz.1 with rfl | rfl
           . rw [r3,h0];left;simp
           . rw [r8,h0,Nat.zero_or];exact q
         . simp only [e7,a0k,a0g,a0m] at hz;rcases hz.1 with rfl | rfl
           . rw [r3,h1,a0y,a03,a07];exact q
           . rw [r8,h1,a0o,y8 (by rw [a03,a07])];right;left;rfl
       . rcases (t6 M' b).mp n with h0 | h1
         . simp only [e7,a0k,a0g,a0m] at hz;rcases hz.1 with rfl | rfl
           . rw [r3,h0];left;simp
           . rw [r8,h0,a1r];exact l
         . simp only [e7,a0k,a0g,a0m] at hz;rcases hz.1 with rfl | rfl
           . rw [r3,h1,a03,a07];exact l
           . rw [r8,h1,y8 (by rw [a03,a07])];right;left;rfl
       . rcases (t6 M' z).mp z0 with h0 | h1
         . exact a0d h0
         . exact a0c (a0d h1)
      have hinv':∀ w ∈ insert z e,j0 M' av (w&&&M'):=fun w hw =>
       (a0g.mp hw).elim (fun he=>he ▸ j) (f w)
      obtain ⟨m',hm',hb'⟩:=ih nu (insert z e) av v hinv';refine ⟨m',?_,hb'⟩;simp only [a0r]
      cases k:f1 M' a <;> cases n:f1 M' b
      . simp only [k,n,ac,↓reduceIte] at i hcard_s';omega
      . simp only [k,n,ac,↓reduceIte] at i hcard_s';omega
      . simp only [k,n,ac,↓reduceIte] at i hcard_s';omega
      . have z0:=t k n;simp only [k,n,z0,↓reduceIte] at i hcard_s';omega
    . push Not at u
      obtain ⟨k,n,z0⟩:=u;have hfa':f1 M' a=false:=a1n.mpr k;have hfb':f1 M' b=false:=a1n.mpr n;have hfz':f1 M' z=false:=a1n.mpr z0;simp only [hfa',hfb',hfz',ac,↓reduceIte,Nat.add_zero] at i hcard_s';rcases Df av l q hz with j | ⟨a',ha',b',hb',hab',hz'⟩
      . have hinv':∀ w ∈ insert z e,j0 M' av (w&&&M'):=fun w hw =>
         (a0g.mp hw).elim (fun he=>he ▸ j) (f w)
        obtain ⟨m',hm',hbm'⟩:=ih nu (insert z e) av v hinv';exact ⟨m',by simp only [a0r];omega,hbm'⟩
      . have hinv':∀ w ∈ insert z e,j0 M' (insert (z&&&M') av) (w&&&M'):=by
         intro w hw;rcases a0g.mp hw with rfl | hw'
         . exact a0c (a0c (a1l _ _))
         . rcases f w hw' with h0 | h1 | hm
           . exact a0d h0
           . exact a0c (a0d h1)
           . exact a0c (a0c (a1p hm))
        obtain ⟨m',hm',hbm'⟩:=ih nu (insert z e) (insert (z&&&M') av) v hinv'
        exact ⟨m'+1,by simp only [a0r];omega,
         a0c (a0d ⟨a',ha',b',hb',hab',z&&&M',hz',hbm'⟩)⟩
  . have zb:z ∉ e:=fun hm=>y (hs ▸ a0v _ hm)
    have f:∀ w ∈ e,j0 M' av (w&&&M'):=fun w hw =>
     o w (hs ▸ a0v _ hw)
    have r:a ∈ s:=hs ▸ a0x _ (by simp);have l:=o a r;have zc:z=M^^^a:=(a0m.mp (a0k.mp hz).1)
    have p:f1 M' z=f1 M' a:=by
     rw [zc,Bool.eq_iff_iff,t6,t6,H1 za];constructor
     . rintro (h0 | h1)
       . right;have:=congrArg (M'^^^·) h0;simpa [<- a2q] using this
       . left;have:=congrArg (M'^^^·) h1;simpa [<- a2q] using this
     . rintro (h0 | h1)
       . right;simp [h0]
       . left;simp [h1]
    have i:(s.filter (fun w=>f1 M' w=true)).card <=
      (e.filter (fun w=>f1 M' w=true)).card+(if f1 M' a=true then 1 else 0):=by
     rw [hs,Finset.filter_union,Finset.filter_singleton]
     have hu:=a1k (if f1 M' a=true then {a} else ∅)
      (e.filter (fun w=>f1 M' w=true))
     split_ifs at hu ⊢ <;> simp only [a1d,Finset.card_empty] at hu <;> omega
    have hcard_s':((insert z e).filter (fun w=>f1 M' w=true)).card =
      (e.filter (fun w=>f1 M' w=true)).card+(if f1 M' a=true then 1 else 0):=by
     rw [a2p,p]
     split_ifs with hf
     . rw [a0n (fun hm=>zb (a0k.mp hm).1)]
     . simp
    by_cases k:f1 M' a=true
    . have j:j0 M' av (z&&&M'):=by
       rcases (t6 M' z).mp (p ▸ k) with h0 | h1
       . exact a0d h0
       . exact a0c (a0d h1)
      have hinv':∀ w ∈ insert z e,j0 M' av (w&&&M'):=fun w hw =>
       (a0g.mp hw).elim (fun he=>he ▸ j) (f w)
      obtain ⟨m',hm',hb'⟩:=ih (nu - 1) (insert z e) av v hinv';exact ⟨m',by simp only [a0r];omega,B3 hb' (by omega)⟩
    . rcases Dg za av l hz with j | ⟨a',ha',hz'⟩
      . have hinv':∀ w ∈ insert z e,j0 M' av (w&&&M'):=fun w hw =>
         (a0g.mp hw).elim (fun he=>he ▸ j) (f w)
        obtain ⟨m',hm',hb'⟩:=ih (nu - 1) (insert z e) av v hinv';exact ⟨m',by simp only [a0r];omega,B3 hb' (by omega)⟩
      . have hinv':∀ w ∈ insert z e,j0 M' (insert (z&&&M') av) (w&&&M'):=by
         intro w hw;rcases a0g.mp hw with rfl | hw'
         . exact a0c (a0c (a1l _ _))
         . rcases f w hw' with h0 | h1 | hm
           . exact a0d h0
           . exact a0c (a0d h1)
           . exact a0c (a0c (a1p hm))
        obtain ⟨m',hm',hb'⟩:=ih (nu - 1) (insert z e) (insert (z&&&M') av) v hinv'
        exact ⟨m'+1,by simp only [a0r];omega,
         a0c (a0c ⟨zf,a',ha',z&&&M',hz',hb'⟩)⟩
end MaskOps
section Encoding
def v5:List Bool->ℕ
 | []=>0
 | b::l=>b.toNat+2*v5 l
theorem W2 (l:List Bool) (i:ℕ):(v5 l).testBit i=l.getD i false:=by
 induction l generalizing i with
 | nil=>simp [v5]
 | cons b l ih =>
  cases i with
  | zero=>simp only [v5,Nat.testBit_zero,a2n];cases b <;> simp
  | succ i =>
   rw [Nat.testBit_add_one,a2o,<- ih i];congr 1;simp only [v5];cases b
   . simp
   . simp;omega
lemma P1 (w p:ℕ):beq (land w (a14 2 p)) 0=!w.testBit p:=by
 change (w&&&2^p==0)=!w.testBit p;cases hb:w.testBit p
 . simp only [ah,beq_iff_eq];apply ar;intro k;rw [Nat.testBit_and,Nat.testBit_two_pow];by_cases hk:p=k
   . subst hk;simp [hb]
   . simp [hk]
 . simp only [ag,beq_eq_false_iff_ne];intro h0;have:=congrArg (·.testBit p) h0;rw [Nat.testBit_and,Nat.testBit_two_pow] at this;simp [hb] at this
def q9 (pairs:List (ℕ×ℕ)) (w:ℕ):ℕ :=
 a0z (motive:=fun _=>ℕ) 0 (fun pq _ ih=>a0a (motive:=fun _=>ℕ) (Nat.add 1 (a1z 2 ih)) (a1z 2 ih) (beq (land w (a14 2 pq.1)) 0)) pairs
def q8 (pairs:List (ℕ×ℕ)) (w:ℕ):ℕ :=
 a0z (motive:=fun _=>ℕ) 0 (fun pq _ ih=>a0a (motive:=fun _=>ℕ) (Nat.add 1 (a1z 2 ih)) (a1z 2 ih) (beq (land w (a14 2 pq.2)) 0)) pairs
lemma aU (pairs:List (ℕ×ℕ)) (w:ℕ):q9 pairs w=v5 (pairs.map fun pq=>w.testBit pq.1):=by
 induction pairs with
 | nil=>rfl
 | cons pq tl ih =>
  change a0a (motive:=fun _=>ℕ) (Nat.add 1 (a1z 2 (q9 tl w))) (a1z 2 (q9 tl w)) (beq (land w (a14 2 pq.1)) 0)=_;rw [P1,ih,a04,v5];cases w.testBit pq.1 <;> simp
lemma aT (pairs:List (ℕ×ℕ)) (w:ℕ):q8 pairs w=v5 (pairs.map fun pq=>w.testBit pq.2):=by
 induction pairs with
 | nil=>rfl
 | cons pq tl ih =>
  change a0a (motive:=fun _=>ℕ) (Nat.add 1 (a1z 2 (q8 tl w))) (a1z 2 (q8 tl w)) (beq (land w (a14 2 pq.2)) 0)=_;rw [P1,ih,a04,v5];cases w.testBit pq.2 <;> simp
lemma Dv {α:Type} (l:List α) (f:α->Bool) (r:ℕ) :
  (l.map f).getD r false=if h:r < l.length then f l[r] else false:=by
 simp only [a05,a27];by_cases h:r < l.length <;> simp [h]
lemma q0 (pairs:List (ℕ×ℕ)) (w r:ℕ) :
  (q9 pairs w).testBit r=if h:r < pairs.length then w.testBit pairs[r].1 else false:=by
 rw [aU,W2,Dv]
lemma p9 (pairs:List (ℕ×ℕ)) (w r:ℕ) :
  (q8 pairs w).testBit r=if h:r < pairs.length then w.testBit pairs[r].2 else false:=by
 rw [aT,W2,Dv]
lemma Xw (pairs:List (ℕ×ℕ)) (a b:ℕ):q9 pairs (a&&&b)=q9 pairs a&&&q9 pairs b:=by
 apply ar;intro r;rw [ap,q0,q0,q0]
 split_ifs <;> simp
lemma Yv (pairs:List (ℕ×ℕ)) (a b:ℕ):q9 pairs (a|||b)=q9 pairs a|||q9 pairs b:=by
 apply ar;intro r;rw [aq,q0,q0,q0]
 split_ifs <;> simp
lemma Xu (pairs:List (ℕ×ℕ)) (a b:ℕ):q8 pairs (a&&&b)=q8 pairs a&&&q8 pairs b:=by
 apply ar;intro r;rw [ap,p9,p9,p9]
 split_ifs <;> simp
lemma Yc (pairs:List (ℕ×ℕ)) (a b:ℕ):q8 pairs (a|||b)=q8 pairs a|||q8 pairs b:=by
 apply ar;intro r;rw [aq,p9,p9,p9]
 split_ifs <;> simp
lemma Xx {M:ℕ} {pairs:List (ℕ×ℕ)} (hM:∀ pq ∈ pairs,M.testBit pq.1=true) (a:ℕ) :
  q9 pairs (M^^^a)=(2^pairs.length - 1)^^^q9 pairs a:=by
 apply ar;intro r;rw [a0p,au,q0,q0]
 by_cases hr:r < pairs.length
 . simp [hr,a0p,hM _ (a01 hr)]
 . simp [hr]
lemma Xv {M:ℕ} {pairs:List (ℕ×ℕ)} (hM:∀ pq ∈ pairs,M.testBit pq.2=true) (a:ℕ) :
  q8 pairs (M^^^a)=(2^pairs.length - 1)^^^q8 pairs a:=by
 apply ar;intro r;rw [a0p,au,p9,p9]
 by_cases hr:r < pairs.length
 . simp [hr,a0p,hM _ (a01 hr)]
 . simp [hr]
def H4 (M target:ℕ) (cells:List ℕ):List (ℕ×ℕ) :=
 (cells.filter fun b=>M.testBit b&&target.testBit b).flatMap fun p =>
  (cells.filter fun b=>M.testBit b&&!target.testBit b).map fun q=>(p,q)
def W4 (pq:ℕ×ℕ):Bool :=
 beq (pq.1/6) (pq.2/6)||beq (pq.1 % 6) (pq.2 % 6)
def t9 (M target:ℕ) (cells:List ℕ):List (ℕ×ℕ) :=
 let pos:=cells.filter fun b=>M.testBit b&&target.testBit b
 let neg:=cells.filter fun b=>M.testBit b&&!target.testBit b
 (pos.flatMap fun p=>(neg.filter fun q=>W4 (p,q)).map fun q=>(p,q)) ++
 (pos.flatMap fun p=>(neg.filter fun q=>!W4 (p,q)).map fun q=>(p,q))
lemma U8 (M target:ℕ) (cells:List ℕ) (pq:ℕ×ℕ) :
  pq ∈ t9 M target cells<->pq ∈ H4 M target cells:=by
 simp only [t9,H4,a1e,a2c,a0i,a1f];constructor
 . rintro (⟨p,hp,q,⟨hq,_⟩,rfl⟩ | ⟨p,hp,q,⟨hq,_⟩,rfl⟩)
   . exact ⟨p,hp,q,hq,rfl⟩
   . exact ⟨p,hp,q,hq,rfl⟩
 . rintro ⟨p,hp,q,hq,rfl⟩
   cases ha:W4 (p,q)
   . right;exact ⟨p,hp,q,⟨hq,by simp [ha]⟩,rfl⟩
   . left;exact ⟨p,hp,q,⟨hq,ha⟩,rfl⟩
lemma V7 (M target:ℕ) (cells:List ℕ) :
  ∀ pq ∈ t9 M target cells,
   M.testBit pq.1=true/\target.testBit pq.1=true /\
   M.testBit pq.2=true/\target.testBit pq.2=false:=by
 intro pq e;rw [U8] at e;simp only [H4,a2c,a0i,a1f,af,a06] at e;rcases e with ⟨p,⟨_,j,h⟩,q,⟨_,i,f⟩,rfl⟩;exact ⟨j,h,i,f⟩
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
 ws:List J
 deriving DecidableEq
inductive m1 where
 | nil:m1
 | cons:J->ℕ->m1->m1
inductive d9 where
 | nil:d9
 | cons:J->ℕ->ℕ->d9->d9
section FastEval
def e1 (n:ℕ) (f:ℕ->Bool):Bool:=f n
def M1 {α:Type} (n:ℕ) (f:ℕ->α):α:=f n
theorem a8 (n:ℕ) (f:ℕ->Bool):e1 n f=f n:=rfl
theorem A4 {α:Type} (n:ℕ) (f:ℕ->α):M1 n f=f n:=rfl
def b8 (x y:Bool):Bool:=a0a (motive:=fun _=>Bool) y true x
theorem d6 (x y:Bool):b8 x y=(x||y):=by cases x <;> rfl
lemma f7 {c t:Bool} (h:a0a (motive:=fun _=>Bool) false t c=true) :
 c=true/\t=true:=by cases c <;> simp_all
lemma g9 {c t:Bool} (hc:c=true) (ht:t=true) :
 a0a (motive:=fun _=>Bool) false t c=true:=by rw [hc];exact ht
def h8 (ls a b s:ℕ):Bool :=
 a0a (motive:=fun _=>Bool)
  (a0a (motive:=fun _=>Bool)
   (a0a (motive:=fun _=>Bool)
    (a0a (motive:=fun _=>Bool) true false (ble s ls))
    true (beq b ls))
   true (beq a ls))
  true (beq ls 0)
def A3 (ls a s:ℕ):Bool :=
 a0a (motive:=fun _=>Bool)
  (a0a (motive:=fun _=>Bool)
   (a0a (motive:=fun _=>Bool) true false (ble s ls))
   true (beq a ls))
  true (beq ls 0)
theorem Xy (ls a b s:ℕ) (h:ls=0\/ls=a\/ls=b\/ls < s):h8 ls a b s=true:=by
 unfold h8;simp only [d7];rcases h with rfl | h | h | hlt
 . simp
 . subst h;simp [a0e]
 . subst h;simp [a0e]
 . have hble:ble s ls=false:=by
    cases hb:ble s ls
    . rfl
    . have:=a0h.mp hb;omega
   split_ifs <;> simp_all
theorem Xk (ls a s:ℕ) (h:ls=0\/ls=a\/ls < s):A3 ls a s=true:=by
 unfold A3;simp only [d7];rcases h with rfl | h | hlt
 . simp
 . subst h;simp [a0e]
 . have hble:ble s ls=false:=by
    cases hb:ble s ls
    . rfl
    . have:=a0h.mp hb;omega
   split_ifs <;> simp_all
theorem m9 (ls a b s:ℕ):h8 ls a b s=true<->ls=0\/a=ls\/b=ls\/ls < s:=by
 unfold h8;simp only [d7]
 by_cases h0:beq ls 0=true
 . simp [h0,a0e.mp h0]
 . simp only [h0,ac,↓reduceIte];have h0':ls≠0:=fun he=>h0 (a0e.mpr he)
   by_cases ha:beq a ls=true
   . simp [ha,a0e.mp ha]
   . simp only [ha,ac,↓reduceIte];have ha':a≠ls:=fun he=>ha (a0e.mpr he)
     by_cases hb:beq b ls=true
     . simp [hb,a0e.mp hb]
     . simp only [hb,ac,↓reduceIte];have hb':b≠ls:=fun he=>hb (a0e.mpr he)
       cases e:ble s ls
       . have f:ls < s:=by
          by_contra hge
          have:ble s ls=true:=a0h.mpr (by omega);rw [this] at e;cases e
         simp [h0',ha',hb',f]
       . have hle:s <= ls:=a0h.mp e;simp [h0',ha',hb',show ¬ ls < s by omega]
def e2 (d:Bool) (w:J):ℕ:=a0a (motive:=fun _=>ℕ) w.s0 w.s1 d
def b7 (d:Bool) (ws:List J):ℕ :=
 a0z (motive:=fun _=>ℕ) 0 (fun w _ ih=>lor (e2 d w) ih) ws
theorem z8 (d:Bool):b7 d []=0:=rfl
theorem m3 (d:Bool) (w:J) (ws:List J):b7 d (w::ws)=(e2 d w)|||b7 d ws:=rfl
theorem y9 (d:Bool) (l1 l2:List J):b7 d (l1++l2)=b7 d l1|||b7 d l2:=by
 induction l1 with
 | nil=>simp [z8]
 | cons x xs ih=>simp [m3,ih,a1b]
theorem V3 (d:Bool) (l:List J):b7 d l.reverse=b7 d l:=by
 induction l with
 | nil=>rfl
 | cons x xs ih=>rw [a0t,y9,ih,m3,m3,z8,a1r,a0o]
theorem l3 (d:Bool) (ws:List J) (r:ℕ) :
  (b7 d ws).testBit r=ws.any (fun w=>(e2 d w).testBit r):=by
 induction ws with
 | nil=>simp [z8]
 | cons w ws ih=>simp [m3,ih]
def b5 (ws:List J):ℕ :=
 a0z (motive:=fun _=>ℕ) 0 (fun w _ ih=>lor w.s0 ih) ws
def b3 (ws:List J):ℕ :=
 a0z (motive:=fun _=>ℕ) 0 (fun w _ ih=>lor w.s1 ih) ws
def E6 (d:Bool):List J->List ℕ
 | []=>[]
 | _::tl =>
  let e:=E6 d tl
  match tl,e with
  | [],_=>[0]
  | w2::_,i4::_=>lor (e2 d w2) i4::e
  | _,[]=>[0]
theorem Wl (d:Bool):∀ ws:List J,
  E6 d ws=match ws with | []=>[] | _::tl=>b7 d tl::E6 d tl:=by
 intro ws;induction ws with
 | nil=>rfl
 | cons _ tl ih =>
  cases tl with
  | nil=>rfl
  | cons w2 tl2 =>
   conv_lhs=>unfold E6
   simp only [ih];rfl
theorem l9 (ws:List J):b5 ws=b7 false ws:=by
 induction ws with
 | nil=>rfl
 | cons w ws ih=>change lor w.s0 (b5 ws)=lor w.s0 (b7 false ws);rw [ih]
theorem k5 (ws:List J):b3 ws=b7 true ws:=by
 induction ws with
 | nil=>rfl
 | cons w ws ih=>change lor w.s1 (b3 ws)=lor w.s1 (b7 true ws);rw [ih]
def q7:List J->m1
 | []=>.nil
 | w::tl=>.cons w (b5 tl) (q7 tl)
def e5:List J->d9
 | []=>.nil
 | w::tl=>.cons w (b3 tl) (b5 tl) (e5 tl)
noncomputable def E1 (l:m1):List J :=
 m1.rec (motive:=fun _=>List J) [] (fun w _ _ ih=>w::ih) l
noncomputable def f0 (l:d9):List J :=
 d9.rec (motive:=fun _=>List J) [] (fun w _ _ _ ih=>w::ih) l
theorem U7 (ws:List J):E1 (q7 ws)=ws:=by
 induction ws with
 | nil=>rfl
 | cons w tl ih=>change w::E1 (q7 tl)=w::tl;rw [ih]
theorem i7 (ws:List J):f0 (e5 ws)=ws:=by
 induction ws with
 | nil=>rfl
 | cons w tl ih=>change w::f0 (e5 tl)=w::tl;rw [ih]
def O8 (ws:List J) (k:ℕ->d9->Bool):Bool :=
 a0z (motive:=fun _=>(ℕ->ℕ->d9->Bool)->Bool)
  (fun k=>k 0 0 .nil)
  (fun w _ ih k =>
   ih fun suf0 suf1 tl =>
    let nsuf0:=lor w.s0 suf0;
    let nsuf1:=lor w.s1 suf1;
     k nsuf0 nsuf1 (.cons w suf1 suf0 tl))
  ws (fun suf0 _ l2=>k suf0 l2)
theorem El (ws:List J) (k:ℕ->d9->Bool) :
  O8 ws k=k (b5 ws) (e5 ws):=by
 have go:∀ (l:List J) (k2:ℕ->ℕ->d9->Bool),
   a0z (motive:=fun _=>(ℕ->ℕ->d9->Bool)->Bool)
    (fun k=>k 0 0 .nil)
    (fun w _ ih k =>
     ih fun suf0 suf1 tl =>
      let nsuf0:=lor w.s0 suf0;
      let nsuf1:=lor w.s1 suf1;
       k nsuf0 nsuf1 (.cons w suf1 suf0 tl))
    l k2=k2 (b5 l) (b3 l) (e5 l):=by
  intro l;induction l with
  | nil=>intro _;rfl
  | cons w tl ih =>
   intro k2;change _=_;rw [ih];simp only [a8];rfl
 exact go ws (fun suf0 _ l2=>k suf0 l2)
def O7 (ws:List J) (k:ℕ->m1->Bool):Bool :=
 a0z (motive:=fun _=>(ℕ->m1->Bool)->Bool)
  (fun k=>k 0 .nil)
  (fun w _ ih k=>ih fun suf0 tl=>let ns:=lor w.s0 suf0;k ns (.cons w suf0 tl))
  ws k
theorem O3 (ws:List J):∀ k,O7 ws k=k (b5 ws) (q7 ws):=by
 induction ws with
 | nil=>intro _;rfl
 | cons w tl ih=>intro k;change O7 tl _=_;rw [ih];simp only [a8];rfl
def f4:List J->ℕ
 | []=>0
 | w::tl=>w.s1|||f4 tl
def f8:List J->ℕ
 | []=>0
 | w::tl=>(w.s1&&&f4 tl)|||f8 tl
lemma N6 (l1 l2:List J):f4 (l1++l2)=f4 l1|||f4 l2:=by
 induction l1 with
 | nil=>simp [f4]
 | cons w tl ih=>simp [f4,ih,a1b]
lemma W1 (l1 l2:List J):f8 (l1++l2)=(f4 l1&&&f4 l2)|||f8 l1|||f8 l2:=by
 induction l1 with
 | nil=>simp [f4,f8]
 | cons w tl ih =>
  simp only [a2d,f8,f4,N6,ih];apply ar;intro r;simp only [aq,ap]
  cases w.s1.testBit r <;> cases (f4 tl).testBit r <;> cases (f4 l2).testBit r <;> cases (f8 tl).testBit r <;> cases (f8 l2).testBit r <;> rfl
lemma V8 (l:List J):f4 l.reverse=f4 l:=by
 induction l with
 | nil=>rfl
 | cons w tl ih=>rw [a0t,N6,ih];simp [f4,a0o]
lemma Ed (l:List J):f8 l.reverse=f8 l:=by
 induction l with
 | nil=>rfl
 | cons w tl ih =>
  rw [a0t,W1,V8,ih];simp only [f4,f8,a1r,Nat.and_zero];rw [a0y,a0o]
lemma Ee (ws:List J) (r:ℕ) :
  (f4 ws).testBit r=ws.any (fun w=>w.s1.testBit r):=by
 induction ws with
 | nil=>simp [f4]
 | cons w tl ih=>simp [f4,ih]
lemma M6 (ws:List J) (r:ℕ) :
  (f8 ws).testBit r=false ->
   ∀ w1 ∈ ws,∀ w2 ∈ ws,w1.s1.testBit r=true->w2.s1.testBit r=true->w1=w2:=by
 induction ws with
 | nil=>intro _ _ h;cases h
 | cons w tl ih =>
  intro h w1 f w2 e h1 h2;simp only [f8,aq,ap,Bool.or_eq_false_iff,Bool.and_eq_false_iff] at h;rcases a0l.mp f with rfl | hw1' <;> rcases a0l.mp e with rfl | hw2'
  . rfl
  . exfalso
    have hs:(f4 tl).testBit r=true:=by
     rw [Ee,a0w];exact ⟨w2,hw2',h2⟩
    rcases h.1 with ha | hb
    . rw [h1] at ha;cases ha
    . rw [hs] at hb;cases hb
  . exfalso
    have hs:(f4 tl).testBit r=true:=by
     rw [Ee,a0w];exact ⟨w1,hw1',h1⟩
    rcases h.1 with ha | hb
    . rw [h2] at ha;cases ha
    . rw [hs] at hb;cases hb
  . exact ih h.2 w1 hw1' w2 hw2' h1 h2
def x0 (ws:List J) (s d:ℕ) (k:ℕ->ℕ->Bool):Bool :=
 a0z (motive:=fun _=>ℕ->ℕ->Bool) (fun s d=>k s d)
  (fun w _ ih s d=>ih (lor s w.s1) (lor d (land s w.s1)))
  ws s d
lemma B4 (ws:List J):∀ s d k,
  x0 ws s d k=k (s|||f4 ws) (d|||(s&&&f4 ws)|||f8 ws):=by
 induction ws with
 | nil=>intro s d k;simp [x0,f4,f8]
 | cons w tl ih =>
  intro s d k;change x0 tl (lor s w.s1) (lor d (land s w.s1)) k=_;rw [ih];congr 1
  . simp only [f4,h7,a1b]
  . simp only [f4,f8,h7,i2];apply ar;intro r;simp only [aq,ap]
    cases s.testBit r <;> cases w.s1.testBit r <;> cases d.testBit r <;> cases (f4 tl).testBit r <;> cases (f8 tl).testBit r <;> rfl
noncomputable def W3 (ws:d9) (s d:ℕ) (k:ℕ->ℕ->Bool):Bool :=
 d9.rec (motive:=fun _=>ℕ->ℕ->Bool) (fun s d=>k s d)
  (fun w _ _ _ ih s d=>ih (lor s w.s1) (lor d (land s w.s1)))
  ws s d
lemma Ec (ws:d9):∀ s d k,W3 ws s d k=x0 (f0 ws) s d k:=by
 induction ws with
 | nil=>intro _ _ _;rfl
 | cons w _ _ tl ih=>intro s d k;exact ih _ _ k
def E5 (once:ℕ) (w:J):Bool :=
 beq (land once w.s0) 0||beq (land once w.a0) 0
def x2 (once:ℕ) (w:J):ℕ :=
 if beq (land once w.s0) 0 then
  (if beq (land once w.a0) 0 then w.s1 else w.a0)
 else w.s0
def m4 (once:ℕ):List J->ℕ
 | []=>0
 | w::tl=>x2 once w|||m4 once tl
lemma V0 (once:ℕ) (l1 l2:List J) :
  m4 once (l1++l2)=m4 once l1|||m4 once l2:=by
 induction l1 with
 | nil=>simp [m4]
 | cons w tl ih=>simp [m4,ih,a1b]
lemma Dl (once:ℕ) (l:List J):m4 once l.reverse=m4 once l:=by
 induction l with
 | nil=>rfl
 | cons w tl ih=>rw [a0t,V0,ih];simp [m4,a0o]
lemma Vf (once:ℕ) (ws:List J) (r:ℕ) :
  (m4 once ws).testBit r=ws.any (fun w=>(x2 once w).testBit r):=by
 induction ws with
 | nil=>simp [m4]
 | cons w tl ih=>simp [m4,ih]
def q4 (once:ℕ) (ws:List J) (cov:ℕ) (k:ℕ->Bool):Bool :=
 a0z (motive:=fun _=>ℕ->Bool) k
  (fun w _ ih cov =>
   a0a (motive:=fun _=>Bool)
    (a0a (motive:=fun _=>Bool) false (ih (lor cov w.s0)) (beq (land once w.a0) 0))
    (a0a (motive:=fun _=>Bool) (ih (lor cov w.a0)) (ih (lor cov w.s1)) (beq (land once w.a0) 0))
    (beq (land once w.s0) 0))
  ws cov
lemma V9 (once:ℕ) (ws:List J):∀ cov k,
  q4 once ws cov k=(ws.all (E5 once)&&k (cov|||m4 once ws)):=by
 induction ws with
 | nil=>intro cov k;simp [q4,m4]
 | cons w tl ih =>
  intro cov k
  change a0a (motive:=fun _=>Bool)
   (a0a (motive:=fun _=>Bool) false (q4 once tl (lor cov w.s0) k) (beq (land once w.a0) 0))
   (a0a (motive:=fun _=>Bool) (q4 once tl (lor cov w.a0) k) (q4 once tl (lor cov w.s1) k) (beq (land once w.a0) 0))
   (beq (land once w.s0) 0)=_
  simp only [d7,ih,List.all_cons,E5,x2,m4,h7,a1b]
  cases beq (land once w.s0) 0 <;> cases beq (land once w.a0) 0 <;> simp
noncomputable def z7 (once:ℕ) (ws:d9) (cov:ℕ) (k:ℕ->Bool):Bool :=
 d9.rec (motive:=fun _=>ℕ->Bool) k
  (fun w _ _ _ ih cov =>
   a0a (motive:=fun _=>Bool)
    (a0a (motive:=fun _=>Bool) false (ih (lor cov w.s0)) (beq (land once w.a0) 0))
    (a0a (motive:=fun _=>Bool) (ih (lor cov w.a0)) (ih (lor cov w.s1)) (beq (land once w.a0) 0))
    (beq (land once w.s0) 0))
  ws cov
lemma Eb (once:ℕ) (ws:d9):∀ cov k,z7 once ws cov k=q4 once (f0 ws) cov k:=by
 induction ws with
 | nil=>intro _ _;rfl
 | cons w _ _ tl ih =>
  intro cov k
  change a0a (motive:=fun _=>Bool)
   (a0a (motive:=fun _=>Bool) false (z7 once tl (lor cov w.s0) k) (beq (land once w.a0) 0))
   (a0a (motive:=fun _=>Bool) (z7 once tl (lor cov w.a0) k) (z7 once tl (lor cov w.s1) k) (beq (land once w.a0) 0))
   (beq (land once w.s0) 0)=_
  simp only [ih];rfl
def q5 (m60:ℕ) (ws:List J):Bool :=
 x0 ws 0 0 fun _ d =>
  let once:=xor m60 d;
   q4 once ws 0 fun cov=>beq cov m60
lemma W0 (m60:ℕ) (ws:List J) :
  q5 m60 ws=(ws.all (E5 (m60^^^f8 ws))&&beq (m4 (m60^^^f8 ws) ws) m60):=by
 unfold q5;rw [B4,V9];simp [r5]
noncomputable def D5 (m60 zs0 zs1 za0:ℕ) (e:J) (h i:List J) (f:d9):Bool :=
 x0 h (lor zs1 e.s1) (land zs1 e.s1) fun s1 d1 =>
 x0 i s1 d1 fun i4 d2 =>
 W3 f i4 d2 fun _ d3 =>
 let once:=xor m60 d3;
  let go (cov0:ℕ):Bool :=
   a0a (motive:=fun _=>Bool)
    (a0a (motive:=fun _=>Bool) false
     (q4 once h (lor cov0 e.s0) fun c1 =>
      q4 once i c1 fun c2 =>
      z7 once f c2 fun c3=>beq c3 m60)
     (beq (land once e.a0) 0))
    (a0a (motive:=fun _=>Bool)
     (q4 once h (lor cov0 e.a0) fun c1 =>
      q4 once i c1 fun c2 =>
      z7 once f c2 fun c3=>beq c3 m60)
     (q4 once h (lor cov0 e.s1) fun c1 =>
      q4 once i c1 fun c2 =>
      z7 once f c2 fun c3=>beq c3 m60)
     (beq (land once e.a0) 0))
    (beq (land once e.s0) 0)
  a0a (motive:=fun _=>Bool)
   (a0a (motive:=fun _=>Bool) false (go zs0) (beq (land once za0) 0))
   (a0a (motive:=fun _=>Bool) (go za0) (go zs1) (beq (land once za0) 0))
   (beq (land once zs0) 0)
noncomputable def N1 (m60 zs0 zs1 za0:ℕ) (f h:List J) (e:d9):Bool :=
 x0 f zs1 0 fun s1 d1 =>
 x0 h s1 d1 fun i4 d2 =>
 W3 e i4 d2 fun _ d3 =>
  let once:=xor m60 d3;
   let go (cov0:ℕ):Bool :=
    q4 once f cov0 fun c1 =>
    q4 once h c1 fun c2 =>
    z7 once e c2 fun c3=>beq c3 m60
   a0a (motive:=fun _=>Bool)
    (a0a (motive:=fun _=>Bool) false (go zs0) (beq (land once za0) 0))
    (a0a (motive:=fun _=>Bool) (go za0) (go zs1) (beq (land once za0) 0))
    (beq (land once zs0) 0)
def v8 (m60 e zs0 za0 ks0 ka0:ℕ):Bool :=
 let T4:=lor e zs0;
  b8 (beq (lor T4 ks0) m60)
  (b8 (beq (lor T4 ka0) m60)
   (let o1:=lor e za0;
    b8 (beq (lor o1 ks0) m60)
      (beq (lor o1 ka0) m60)))
def g3 (f h e:List J):List J:=f.reverse++(h.reverse++e)
lemma y4 (m60:ℕ) (nw e:J) (h i:List J) (f:d9) :
  D5 m60 nw.s0 nw.s1 nw.a0 e h i f =
   q5 m60 (nw::e::g3 h i (f0 f)):=by
 unfold D5;rw [B4,B4,Ec,B4,W0]
 have j :
   ((((land nw.s1 e.s1|||(lor nw.s1 e.s1&&&f4 h)|||f8 h) |||
    ((lor nw.s1 e.s1|||f4 h)&&&f4 i)|||f8 i) |||
    (((lor nw.s1 e.s1|||f4 h)|||f4 i)&&&f4 (f0 f))|||f8 (f0 f))) =
   f8 (nw::e::g3 h i (f0 f)):=by
  simp only [g3,f8,f4,W1,N6,Ed,V8,i2,h7];apply ar;intro r;simp only [aq,ap]
  cases nw.s1.testBit r <;> cases e.s1.testBit r <;> cases (f4 h).testBit r <;>
  cases (f8 h).testBit r <;> cases (f4 i).testBit r <;> cases (f8 i).testBit r <;>
  cases (f4 (f0 f)).testBit r <;> cases (f8 (f0 f)).testBit r <;> rfl
 rw [show xor m60 _=m60^^^f8 (nw::e::g3 h i (f0 f)) from congrArg (m60^^^·) j]
 set once:=m60^^^f8 (nw::e::g3 h i (f0 f))
 simp only [d7,Eb,V9,g3,List.all_cons,a2k,List.all_reverse,
  E5,x2,m4,V0,Dl,h7,a1b,a2r]
 cases beq (land once nw.s0) 0 <;> cases beq (land once nw.a0) 0 <;>
 cases beq (land once e.s0) 0 <;> cases beq (land once e.a0) 0 <;>
 simp [a1b]
lemma M7 (m60:ℕ) (nw:J) (f h:List J) (e:d9) :
  N1 m60 nw.s0 nw.s1 nw.a0 f h e =
   q5 m60 (nw::g3 f h (f0 e)):=by
 unfold N1;rw [B4,B4,Ec,B4,W0]
 have i :
   ((((0|||(nw.s1&&&f4 f)|||f8 f) |||
    ((nw.s1|||f4 f)&&&f4 h)|||f8 h) |||
    (((nw.s1|||f4 f)|||f4 h)&&&f4 (f0 e))|||f8 (f0 e))) =
   f8 (nw::g3 f h (f0 e)):=by
  simp only [g3,f8,f4,W1,N6,Ed,V8,i2,h7];apply ar;intro r;simp only [aq,ap,a15]
  cases nw.s1.testBit r <;> cases (f4 f).testBit r <;> cases (f8 f).testBit r <;>
  cases (f4 h).testBit r <;> cases (f8 h).testBit r <;>
  cases (f4 (f0 e)).testBit r <;> cases (f8 (f0 e)).testBit r <;> rfl
 rw [show xor m60 _=m60^^^f8 (nw::g3 f h (f0 e)) from congrArg (m60^^^·) i]
 set once:=m60^^^f8 (nw::g3 f h (f0 e))
 simp only [d7,Eb,V9,g3,List.all_cons,a2k,List.all_reverse,
  E5,x2,m4,V0,Dl,h7,a1b,a2r]
 cases beq (land once nw.s0) 0 <;> cases beq (land once nw.a0) 0 <;>
 simp [a1b]
def B8 (z:ℕ) (ws:List J):Bool :=
 a0z (motive:=fun _=>Bool) false
  (fun x _ ih=>a0a (motive:=fun _=>Bool) ih true (beq z x.tt))
  ws
theorem Yw (z:ℕ) (ws:List J):B8 z ws=(ws.map J.tt).contains z:=by
 induction ws with
 | nil=>rfl
 | cons x xs ih =>
  change a0a (motive:=fun _=>Bool) (B8 z xs) true (beq z x.tt)=_;rw [d7,ih,a04,List.contains_cons];have hq:beq z x.tt=(z==x.tt):=rfl;rw [hq];cases z==x.tt <;> simp
def r9 (e z:ℕ) (ws:List J):Bool :=
 a0a (motive:=fun _=>Bool)
  (a0a (motive:=fun _=>Bool)
   (a0a (motive:=fun _=>Bool) true false (B8 z ws))
   false (beq z e))
  false (beq z 0)
def j7 (z:ℕ) (ws:List J):Bool :=
 a0a (motive:=fun _=>Bool)
  (a0a (motive:=fun _=>Bool) true false (B8 z ws))
  false (beq z 0)
def j8 (e z:ℕ) (ws:List J):Bool :=
 a0a (motive:=fun _=>Bool)
  (a0a (motive:=fun _=>Bool) true false (B8 z ws))
  false (beq z e)
theorem Dw {e z:ℕ} {ws:List J} (h0:z≠0) (h1:z≠e) (hm:z ∉ ws.map J.tt) :
  r9 e z ws=true:=by
 unfold r9;simp only [d7,Yw]
 have b0:beq z 0=false:=by
  cases h:beq z 0
  . rfl
  . exact absurd (a0e.mp h) h0
 have b1:beq z e=false:=by
  cases h:beq z e
  . rfl
  . exact absurd (a0e.mp h) h1
 have bm:(ws.map J.tt).contains z=false:=by
  cases h:(ws.map J.tt).contains z
  . rfl
  . exact absurd (a1c.mp h) hm
 simp only [b0,b1,bm,ac,↓reduceIte]
theorem Ty {e z:ℕ} {ws:List J} (h:r9 e z ws=true) :
  j7 z ws=true:=by
 unfold r9 at h;unfold j7;simp only [d7] at h ⊢
 cases h0:beq z 0 <;> cases h1:beq z e <;> cases hm:B8 z ws <;> simp_all
theorem Ue {e z:ℕ} {ws:List J} (h:r9 e z ws=true) :
  j8 e z ws=true:=by
 unfold r9 at h;unfold j8;simp only [d7] at h ⊢
 cases h0:beq z 0 <;> cases h1:beq z e <;> cases hm:B8 z ws <;> simp_all
def d8 (xs acc:List J) (k:List J->Bool):Bool :=
 a0z (motive:=fun _=>List J->Bool) (fun acc=>k acc)
  (fun x _ ih acc=>ih (x::acc)) xs acc
theorem j6 (xs:List J):∀ acc k,d8 xs acc k=k (xs.reverse++acc):=by
 induction xs with
 | nil=>intro _ _;rfl
 | cons x xs ih=>intro acc k;change d8 xs (x::acc) k=_;rw [ih];simp
def t8 (target:ℕ) (ws:List J):Bool :=
 a0z (motive:=fun _=>Bool) false
  (fun a t _=>a0z (motive:=fun _=>Bool) (beq a.tt target) (fun _ _ _=>false) t) ws
theorem Eh (target:ℕ) (ws:List J):t8 target ws=(ws.map J.tt==[target]):=by
 cases ws with
 | nil=>rfl
 | cons a t =>
  cases t with
  | nil=>simp [t8];rfl
  | cons _ _=>simp [t8]
def u0 (nb:Bool) (target e:ℕ) (ws:List J):Bool :=
 a0z (motive:=fun _=>Bool) false
  (fun a t _=>a0z (motive:=fun _=>Bool)
   (b8 (beq a.tt target) (a0a (motive:=fun _=>Bool) false (beq a.tt e) nb))
   (fun b t2 _=>a0z (motive:=fun _=>Bool)
    (b8 (beq (land a.tt b.tt) target) (beq (lor a.tt b.tt) target))
    (fun _ _ _=>false) t2)
   t)
  ws
def x4 (nb:Bool) (f target e:ℕ) (ws:List J):Bool :=
 a0z (motive:=fun _=>Bool) false
  (fun a t _=>a0z (motive:=fun _=>Bool)
   (b8 (beq a.tt target) (a0a (motive:=fun _=>Bool) false (beq a.tt e) nb))
   (fun b t2 _=>a0z (motive:=fun _=>Bool)
    (let ab:=land a.tt b.tt;
     let aob:=lor a.tt b.tt;
      b8 (beq a.tt target)
      (b8 (beq b.tt target)
      (b8 (beq ab target)
      (b8 (beq aob target)
       (a0a (motive:=fun _=>Bool) false
        (b8 (beq ab e)
        (b8 (beq aob e)
         (let na:=xor f a.tt;
         let nbw:=xor f b.tt;
          b8 (beq (land na b.tt) target)
          (b8 (beq (lor na b.tt) target)
          (b8 (beq (land a.tt nbw) target)
             (beq (lor a.tt nbw) target))))))
        nb)))))
    (fun c t3 _=>a0z (motive:=fun _=>Bool)
     (let ab:=land a.tt b.tt;
      let aob:=lor a.tt b.tt;
       b8 (beq a.tt target)
       (b8 (beq b.tt target)
       (b8 (beq c.tt target)
       (b8 (beq (land ab c.tt) target)
       (b8 (beq (lor aob c.tt) target)
       (b8 (beq (lor ab c.tt) target)
       (b8 (beq (land aob c.tt) target)
       (b8 (beq (lor (land a.tt c.tt) b.tt) target)
       (b8 (beq (land (lor a.tt c.tt) b.tt) target)
       (b8 (beq (lor (land b.tt c.tt) a.tt) target)
         (beq (land (lor b.tt c.tt) a.tt) target)))))))))))
     (fun _ _ _=>false) t3)
    t2)
   t)
  ws
def f9 (ws:List J):ℕ :=
 a0z (motive:=fun _=>ℕ) 0 (fun _ _ ih=>a0b ih) ws
theorem v3 (ws:List J):f9 ws=ws.length:=by
 induction ws with
 | nil=>rfl
 | cons _ _ ih=>change f9 _+1=_+1;rw [ih]
def g6 (e tt zlo zhi zs0 zs1 za0:ℕ) (a b:J) (k:J->Bool):Bool :=
 let x:=lor a.a b.a;
 let y:=land a.b b.b;
 let zc:=lor x y;
 let znc:=xor e zc;
  k ⟨tt,zlo,zhi,zs0,zs1,za0,x,y,zc,znc⟩
def g7 (e tt zlo zhi zs0 zs1 za0:ℕ) (a b:J) (k:J->Bool):Bool :=
 let x:=land a.a b.a;
 let y:=lor a.b b.b;
 let zc:=lor x y;
 let znc:=xor e zc;
  k ⟨tt,zlo,zhi,zs0,zs1,za0,x,y,zc,znc⟩
def B6 (k m60 e i ls pz:ℕ) (allowKeep:Bool) (h:ℕ->ℕ->List J->Bool) (ws:List J) :
  List J->List J->Bool :=
 fun rem f =>
  a0z (motive:=fun _=>List J->Bool) (fun _=>false)
   (fun a j ih f =>
    b8
     (a0a (motive:=fun _=>Bool) false
      (let tt:=xor k a.tt;
       a0a (motive:=fun _=>Bool) false
        (let pz0:=a0f pz a.c;
         a0a (motive:=fun _=>Bool) false
          (a0a (motive:=fun _=>Bool) false
           (let baseZ0:=lor (lor (b5 f) (b5 j)) a.a0;
            let zlo:=xor m60 a.lo;
            let zhi:=xor m60 a.hi;
             d8 f j fun r =>
              let nw:J:=⟨tt,zlo,zhi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩
              b8
               (a0a (motive:=fun _=>Bool) false (h tt pz0 (nw::r)) (beq baseZ0 m60))
               (a0a (motive:=fun _=>Bool) false
                (let pza:=a0f pz0 a.c;
                 a0a (motive:=fun _=>Bool) false
                  (a0a (motive:=fun _=>Bool) false (h tt pza (nw::a::r)) (beq (lor baseZ0 a.s0) m60))
                  (beq (land pza e) e))
                allowKeep))
           (r9 k tt ws))
          (beq (land pz0 e) e))
        (A3 ls a.tt tt))
      (beq (lor i a.s1) m60))
     (ih (a::f)))
   rem f
noncomputable def G9 (m60 f e pz:ℕ) (i:ℕ->ℕ->List J->Bool) (ws:List J)
  (a b:J) (pm0 suf0:ℕ) (j k:List J) (h:m1) (tt:ℕ):Bool :=
 let pz0:=a0f pz (lor (land a.a b.nc) (land b.a a.nc));
  a0a (motive:=fun _=>Bool) false
   (let zlo:=land a.lo b.lo;
    let zhi:=land a.hi b.hi;
    let zs1:=xor zlo zhi;
    let zs0:=land zlo zs1;
     a0a (motive:=fun _=>Bool) false
      (a0a (motive:=fun _=>Bool) false
       (let za0:=xor zs1 zs0;
        g6 e tt zlo zhi zs0 zs1 za0 a b fun nw =>
         d8 k (E1 h) fun m=>d8 j m fun r=>i tt pz0 (nw::r))
       (j7 tt ws))
      (beq (lor (lor pm0 suf0) zs0) m60))
   (beq (land pz0 f) f)
noncomputable def H2 (j m60 f e pz:ℕ) (i:ℕ->ℕ->List J->Bool) (ws:List J)
  (a b:J) (pm0 suf0:ℕ) (k l:List J) (h:m1) (tt:ℕ):Bool :=
 let pz0:=a0f pz (lor (land a.b b.nc) (land b.b a.nc));
  a0a (motive:=fun _=>Bool) false
   (let zlo:=lor a.lo b.lo;
    let zhi:=lor a.hi b.hi;
    let zs1:=xor zlo zhi;
    let zs0:=land zlo zs1;
     a0a (motive:=fun _=>Bool) false
      (a0a (motive:=fun _=>Bool) false
       (let za0:=xor zs1 zs0;
        g7 e tt zlo zhi zs0 zs1 za0 a b fun nw =>
         d8 l (E1 h) fun m=>d8 k m fun r=>i tt pz0 (nw::r))
       (j8 j tt ws))
      (beq (lor (lor pm0 suf0) zs0) m60))
   (beq (land pz0 f) f)
noncomputable def H3 (m m60 h e ls pz:ℕ) (j:ℕ->ℕ->List J->Bool) (ws:List J)
  (rem:m1) (f:List J) (pre0:ℕ):Bool :=
 m1.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false)
  (fun a _ l ih f pre0 =>
   b8
    (m1.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false)
     (fun b suf0 i ih2 k pm0 =>
      b8 (let tt:=land a.tt b.tt;a0a (motive:=fun _=>Bool) false (G9 m60 h e pz j ws a b pm0 suf0 f k i tt) (h8 ls a.tt b.tt tt))
      (b8 (let tt:=lor a.tt b.tt;a0a (motive:=fun _=>Bool) false (H2 m m60 h e pz j ws a b pm0 suf0 f k i tt) (h8 ls a.tt b.tt tt))
       (ih2 (b::k) (lor pm0 b.s0))))
     l [] pre0)
    (ih (a::f) (lor pre0 a.s0)))
  rem f pre0
noncomputable def D9 (q m60 e f j sz pz:ℕ) (i:ℕ->ℕ->List J->Bool) (ws:List J)
  (n:Bool) (a b:J) (pm0 suf0:ℕ) (o p:List J) (l:m1) (tt pz0 zlo zhi:ℕ):Bool :=
 let zs1:=xor zlo zhi;
 let zs0:=land zlo zs1;
 let h:=lor (lor pm0 suf0) zs0;
  let mkC (k:J->List J->Bool):Bool :=
   a0a (motive:=fun _=>Bool) false
    (let za0:=xor zs1 zs0;
     a0a (motive:=fun _=>Bool)
      (g6 f tt zlo zhi zs0 zs1 za0 a b fun nw =>
       d8 p (E1 l) fun m=>d8 o m fun r=>k nw r)
      (g7 f tt zlo zhi zs0 zs1 za0 a b fun nw =>
       d8 p (E1 l) fun m=>d8 o m fun r=>k nw r)
      n)
    (a0a (motive:=fun _=>Bool) (j7 tt ws) (j8 q tt ws) n)
  b8 (a0a (motive:=fun _=>Bool) false (mkC fun nw r=>i tt pz0 (nw::r)) (beq h m60))
  (b8
   (a0a (motive:=fun _=>Bool) false
    (let pza:=a0f pz0 a.c;
     a0a (motive:=fun _=>Bool) false (mkC fun nw r=>i tt pza (nw::a::r)) (beq (land pza e) e))
    (beq (lor h a.s0) m60))
  (b8
   (a0a (motive:=fun _=>Bool) false
    (let pzb:=a0f pz0 b.c;
     a0a (motive:=fun _=>Bool) false (mkC fun nw r=>i tt pzb (nw::b::r)) (beq (land pzb e) e))
    (beq (lor h b.s0) m60))
   (a0a (motive:=fun _=>Bool) false
    (let pzab:=a0f (a0f pz0 a.c) b.c;
     a0a (motive:=fun _=>Bool) false (mkC fun nw r=>i tt pzab (nw::a::b::r)) (beq (land pzab e) e))
    (ble (a0b sz) j))))
noncomputable def N8 (l m60 e f h sz ls pz:ℕ) (k:ℕ->ℕ->List J->Bool) (ws:List J)
  (rem:m1) (i:List J) (pre0:ℕ):Bool :=
 m1.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false)
  (fun a _ n ih i pre0 =>
   b8
    (m1.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false)
     (fun b suf0 j ih2 m pm0 =>
      b8
       (let tt:=land a.tt b.tt;
        a0a (motive:=fun _=>Bool) false
         (let pz0:=a0f pz (lor (land a.a b.nc) (land b.a a.nc));
          a0a (motive:=fun _=>Bool) false
           (let zlo:=land a.lo b.lo;let zhi:=land a.hi b.hi;
            D9 l m60 e f h sz pz k ws false a b pm0 suf0 i m j tt pz0 zlo zhi)
           (beq (land pz0 e) e))
         (h8 ls a.tt b.tt tt))
      (b8
       (let tt:=lor a.tt b.tt;
        a0a (motive:=fun _=>Bool) false
         (let pz0:=a0f pz (lor (land a.b b.nc) (land b.b a.nc));
          a0a (motive:=fun _=>Bool) false
           (let zlo:=lor a.lo b.lo;let zhi:=lor a.hi b.hi;
            D9 l m60 e f h sz pz k ws true a b pm0 suf0 i m j tt pz0 zlo zhi)
           (beq (land pz0 e) e))
         (h8 ls a.tt b.tt tt))
       (ih2 (b::m) (lor pm0 b.s0))))
     n [] pre0)
    (ih (a::i) (lor pre0 a.s0)))
  rem i pre0
noncomputable def B5 (ls:ℕ)
  (j k:J->J->ℕ->ℕ->ℕ->ℕ->List J->List J->d9->ℕ->Bool)
  (l2:d9):Bool :=
 let inFree (a:J) (e:List J) (rem:d9) (pre1 pre0:ℕ):Bool :=
  d9.rec (motive:=fun _=>List J->ℕ->ℕ->Bool) (fun _ _ _=>false)
   (fun b suf1 suf0 f ih h pm1 pm0 =>
    b8 (let tt:=land a.tt b.tt;j a b pm1 suf1 pm0 suf0 e h f tt)
    (b8 (let tt:=lor a.tt b.tt;k a b pm1 suf1 pm0 suf0 e h f tt)
     (ih (b::h) (lor pm1 b.s1) (lor pm0 b.s0))))
   rem [] pre1 pre0
 let inLt (a:J) (e:List J) (rem:d9) (pre1 pre0:ℕ):Bool :=
  d9.rec (motive:=fun _=>List J->ℕ->ℕ->Bool) (fun _ _ _=>false)
   (fun b suf1 suf0 f ih h pm1 pm0 =>
    b8
     (a0a (motive:=fun _=>Bool)
      (let tt:=lor a.tt b.tt;
       a0a (motive:=fun _=>Bool) (k a b pm1 suf1 pm0 suf0 e h f tt) false (ble tt ls))
      (b8 (let tt:=land a.tt b.tt;j a b pm1 suf1 pm0 suf0 e h f tt)
         (let tt:=lor a.tt b.tt;k a b pm1 suf1 pm0 suf0 e h f tt))
      (beq b.tt ls))
     (ih (b::h) (lor pm1 b.s1) (lor pm0 b.s0)))
   rem [] pre1 pre0
 let inGt (a:J) (e:List J) (rem:d9) (pre1 pre0:ℕ):Bool :=
  d9.rec (motive:=fun _=>List J->ℕ->ℕ->Bool) (fun _ _ _=>false)
   (fun b suf1 suf0 f ih h pm1 pm0 =>
    b8
     (a0a (motive:=fun _=>Bool)
      (a0a (motive:=fun _=>Bool)
       (let tt:=land a.tt b.tt;
        a0a (motive:=fun _=>Bool) (j a b pm1 suf1 pm0 suf0 e h f tt) false (ble tt ls))
       false (ble b.tt ls))
      (let tt:=land a.tt b.tt;j a b pm1 suf1 pm0 suf0 e h f tt)
      (beq b.tt ls))
    (b8 (let tt:=lor a.tt b.tt;k a b pm1 suf1 pm0 suf0 e h f tt)
     (ih (b::h) (lor pm1 b.s1) (lor pm0 b.s0))))
   rem [] pre1 pre0
 let inLtNE (a:J) (e:List J) (rem:d9) (pre1 pre0:ℕ):Bool :=
  d9.rec (motive:=fun _=>List J->ℕ->ℕ->Bool) (fun _ _ _=>false)
   (fun b suf1 suf0 f ih h pm1 pm0 =>
    b8
     (let tt:=lor a.tt b.tt;
      a0a (motive:=fun _=>Bool) (k a b pm1 suf1 pm0 suf0 e h f tt) false (ble tt ls))
     (ih (b::h) (lor pm1 b.s1) (lor pm0 b.s0)))
   rem [] pre1 pre0
 let inGtNE (a:J) (e:List J) (rem:d9) (pre1 pre0:ℕ):Bool :=
  d9.rec (motive:=fun _=>List J->ℕ->ℕ->Bool) (fun _ _ _=>false)
   (fun b suf1 suf0 f ih h pm1 pm0 =>
    b8
     (a0a (motive:=fun _=>Bool)
      (let tt:=land a.tt b.tt;
       a0a (motive:=fun _=>Bool) (j a b pm1 suf1 pm0 suf0 e h f tt) false (ble tt ls))
      false (ble b.tt ls))
    (b8 (let tt:=lor a.tt b.tt;k a b pm1 suf1 pm0 suf0 e h f tt)
     (ih (b::h) (lor pm1 b.s1) (lor pm0 b.s0))))
   rem [] pre1 pre0
 a0a (motive:=fun _=>Bool)
  (d9.rec (motive:=fun _=>Bool) false
   (fun a _ _ i _ =>
    a0a (motive:=fun _=>Bool)
     (d9.rec (motive:=fun _=>List J->ℕ->ℕ->Bool) (fun _ _ _=>false)
      (fun a _ _ i ih e pre1 pre0 =>
       b8
        (a0a (motive:=fun _=>Bool)
         (a0a (motive:=fun _=>Bool)
          (inGt a e i pre1 pre0) (inLt a e i pre1 pre0) (ble a.tt ls))
         (inFree a e i pre1 pre0)
         (beq a.tt ls))
        (ih (a::e) (lor pre1 a.s1) (lor pre0 a.s0)))
      l2 [] 0 0)
     (b8 (inFree a [] i 0 0)
      (d9.rec (motive:=fun _=>List J->ℕ->ℕ->Bool) (fun _ _ _=>false)
       (fun a2 _ _ l ih e pre1 pre0 =>
        b8
         (a0a (motive:=fun _=>Bool)
          (inGtNE a2 e l pre1 pre0) (inLtNE a2 e l pre1 pre0) (ble a2.tt ls))
         (ih (a2::e) (lor pre1 a2.s1) (lor pre0 a2.s0)))
       i [a] a.s1 a.s0))
     (beq a.tt ls))
   l2)
  (d9.rec (motive:=fun _=>List J->ℕ->ℕ->Bool) (fun _ _ _=>false)
   (fun a _ _ i ih e pre1 pre0 =>
    b8 (inFree a e i pre1 pre0) (ih (a::e) (lor pre1 a.s1) (lor pre0 a.s0)))
   l2 [] 0 0)
  (beq ls 0)
noncomputable def I2 (q m60 h e p ls pz:ℕ) (k:ℕ->ℕ->List J->Bool) (ws:List J) (l2:d9):Bool :=
 let bOneG (l:Bool) (a b:J) (pm1 suf1:ℕ) (i j:List J) (f:d9) (tt pz0 zlo zhi:ℕ):Bool :=
  let zs1:=xor zlo zhi;
  let n:=lor pm1 suf1;
  let o:=lor n zs1;
   b8
    (a0a (motive:=fun _=>Bool) false
     (a0a (motive:=fun _=>Bool) false
      (let zs0:=land zlo zs1;
       let za0:=xor zs1 zs0;
        a0a (motive:=fun _=>Bool)
         (g6 e tt zlo zhi zs0 zs1 za0 a b fun nw =>
          d8 j (f0 f) fun m=>d8 i m fun r=>k tt pz0 (nw::r))
         (g7 e tt zlo zhi zs0 zs1 za0 a b fun nw =>
          d8 j (f0 f) fun m=>d8 i m fun r=>k tt pz0 (nw::r))
         l)
      (a0a (motive:=fun _=>Bool) (j7 tt ws) (j8 q tt ws) l))
     (beq o m60))
   (b8
    (a0a (motive:=fun _=>Bool) false
     (let pza:=a0f pz0 a.c;
      a0a (motive:=fun _=>Bool) false
       (let zs0:=land zlo zs1;
        let za0:=xor zs1 zs0;
         a0a (motive:=fun _=>Bool) false
          (a0a (motive:=fun _=>Bool) false
           (a0a (motive:=fun _=>Bool) false
            (a0a (motive:=fun _=>Bool)
             (g6 e tt zlo zhi zs0 zs1 za0 a b fun nw =>
              d8 j (f0 f) fun m=>d8 i m fun r=>k tt pza (nw::a::r))
             (g7 e tt zlo zhi zs0 zs1 za0 a b fun nw =>
              d8 j (f0 f) fun m=>d8 i m fun r=>k tt pza (nw::a::r))
             l)
            (a0a (motive:=fun _=>Bool) (j7 tt ws) (j8 q tt ws) l))
           (D5 m60 zs0 zs1 za0 a i j f))
          (v8 m60 n zs0 za0 a.s0 a.a0))
       (beq (land pza h) h))
     (beq (lor o a.s1) m60))
   (b8
    (a0a (motive:=fun _=>Bool) false
     (let pzb:=a0f pz0 b.c;
      a0a (motive:=fun _=>Bool) false
       (let zs0:=land zlo zs1;
        let za0:=xor zs1 zs0;
         a0a (motive:=fun _=>Bool) false
          (a0a (motive:=fun _=>Bool) false
           (a0a (motive:=fun _=>Bool) false
            (a0a (motive:=fun _=>Bool)
             (g6 e tt zlo zhi zs0 zs1 za0 a b fun nw =>
              d8 j (f0 f) fun m=>d8 i m fun r=>k tt pzb (nw::b::r))
             (g7 e tt zlo zhi zs0 zs1 za0 a b fun nw =>
              d8 j (f0 f) fun m=>d8 i m fun r=>k tt pzb (nw::b::r))
             l)
            (a0a (motive:=fun _=>Bool) (j7 tt ws) (j8 q tt ws) l))
           (D5 m60 zs0 zs1 za0 b i j f))
          (v8 m60 n zs0 za0 b.s0 b.a0))
       (beq (land pzb h) h))
     (beq (lor o b.s1) m60))
    (a0a (motive:=fun _=>Bool) false
     (let zs0:=land zlo zs1;
      a0a (motive:=fun _=>Bool) false
       (let pzab:=a0f (a0f pz0 a.c) b.c;
        a0a (motive:=fun _=>Bool) false
         (a0a (motive:=fun _=>Bool) false
          (let za0:=xor zs1 zs0;
           a0a (motive:=fun _=>Bool)
            (g6 e tt zlo zhi zs0 zs1 za0 a b fun nw =>
             d8 j (f0 f) fun m=>d8 i m fun r=>k tt pzab (nw::a::b::r))
            (g7 e tt zlo zhi zs0 zs1 za0 a b fun nw =>
             d8 j (f0 f) fun m=>d8 i m fun r=>k tt pzab (nw::a::b::r))
            l)
          (a0a (motive:=fun _=>Bool) (j7 tt ws) (j8 q tt ws) l))
         (beq (land pzab h) h))
       (beq (lor p zs0) m60))
     (beq (lor p zs1) m60))))
 let s (a b:J) (pm1 suf1 _ _:ℕ) (i j:List J) (f:d9) (tt:ℕ):Bool :=
  let pz0:=a0f pz (lor (land a.a b.nc) (land b.a a.nc));
   a0a (motive:=fun _=>Bool) false
    (let zlo:=land a.lo b.lo;
     let zhi:=land a.hi b.hi;
      bOneG false a b pm1 suf1 i j f tt pz0 zlo zhi)
    (beq (land pz0 h) h)
 let t (a b:J) (pm1 suf1 _ _:ℕ) (i j:List J) (f:d9) (tt:ℕ):Bool :=
  let pz0:=a0f pz (lor (land a.b b.nc) (land b.b a.nc));
   a0a (motive:=fun _=>Bool) false
    (let zlo:=lor a.lo b.lo;
     let zhi:=lor a.hi b.hi;
      bOneG true a b pm1 suf1 i j f tt pz0 zlo zhi)
    (beq (land pz0 h) h)
 B5 ls s t l2
noncomputable def I1 (o m60 h e ls pz:ℕ) (k:ℕ->ℕ->List J->Bool) (ws:List J) (l2:d9):Bool :=
 let bOneG (l:Bool) (a b:J) (pm1 suf1 pm0 suf0:ℕ) (i j:List J) (f:d9) (tt pz0 zlo zhi:ℕ):Bool :=
  let zs1:=xor zlo zhi;
  let zs0:=land zlo zs1;
  let base0:=lor (lor pm0 suf0) zs0;
   b8
    (let n:=lor pm1 suf1;
     a0a (motive:=fun _=>Bool) false
      (let za0:=xor zs1 zs0;
       a0a (motive:=fun _=>Bool) false
        (a0a (motive:=fun _=>Bool) false
         (a0a (motive:=fun _=>Bool) false
          (a0a (motive:=fun _=>Bool)
           (g6 e tt zlo zhi zs0 zs1 za0 a b fun nw =>
            d8 j (f0 f) fun m=>d8 i m fun r=>k tt pz0 (nw::r))
           (g7 e tt zlo zhi zs0 zs1 za0 a b fun nw =>
            d8 j (f0 f) fun m=>d8 i m fun r=>k tt pz0 (nw::r))
           l)
          (a0a (motive:=fun _=>Bool) (j7 tt ws) (j8 o tt ws) l))
         (N1 m60 zs0 zs1 za0 i j f))
        (b8 (beq (lor n zs0) m60) (beq (lor n za0) m60)))
      (beq (lor n zs1) m60))
   (b8
    (a0a (motive:=fun _=>Bool) false
     (let pza:=a0f pz0 a.c;
      a0a (motive:=fun _=>Bool) false
       (a0a (motive:=fun _=>Bool) false
        (let za0:=xor zs1 zs0;
         a0a (motive:=fun _=>Bool)
          (g6 e tt zlo zhi zs0 zs1 za0 a b fun nw =>
           d8 j (f0 f) fun m=>d8 i m fun r=>k tt pza (nw::a::r))
          (g7 e tt zlo zhi zs0 zs1 za0 a b fun nw =>
           d8 j (f0 f) fun m=>d8 i m fun r=>k tt pza (nw::a::r))
          l)
        (a0a (motive:=fun _=>Bool) (j7 tt ws) (j8 o tt ws) l))
       (beq (land pza h) h))
     (beq (lor base0 a.s0) m60))
    (a0a (motive:=fun _=>Bool) false
     (let pzb:=a0f pz0 b.c;
      a0a (motive:=fun _=>Bool) false
       (a0a (motive:=fun _=>Bool) false
        (let za0:=xor zs1 zs0;
         a0a (motive:=fun _=>Bool)
          (g6 e tt zlo zhi zs0 zs1 za0 a b fun nw =>
           d8 j (f0 f) fun m=>d8 i m fun r=>k tt pzb (nw::b::r))
          (g7 e tt zlo zhi zs0 zs1 za0 a b fun nw =>
           d8 j (f0 f) fun m=>d8 i m fun r=>k tt pzb (nw::b::r))
          l)
        (a0a (motive:=fun _=>Bool) (j7 tt ws) (j8 o tt ws) l))
       (beq (land pzb h) h))
     (beq (lor base0 b.s0) m60)))
 let p (a b:J) (pm1 suf1 pm0 suf0:ℕ) (i j:List J) (f:d9) (tt:ℕ):Bool :=
  let pz0:=a0f pz (lor (land a.a b.nc) (land b.a a.nc));
   a0a (motive:=fun _=>Bool) false
    (let zlo:=land a.lo b.lo;let zhi:=land a.hi b.hi;
     bOneG false a b pm1 suf1 pm0 suf0 i j f tt pz0 zlo zhi)
    (beq (land pz0 h) h)
 let q (a b:J) (pm1 suf1 pm0 suf0:ℕ) (i j:List J) (f:d9) (tt:ℕ):Bool :=
  let pz0:=a0f pz (lor (land a.b b.nc) (land b.b a.nc));
   a0a (motive:=fun _=>Bool) false
    (let zlo:=lor a.lo b.lo;let zhi:=lor a.hi b.hi;
     bOneG true a b pm1 suf1 pm0 suf0 i j f tt pz0 zlo zhi)
    (beq (land pz0 h) h)
 B5 ls p q l2
noncomputable def I3 (s m60 e h ls pz:ℕ) (chkS4:Bool) (i:ℕ->ℕ->List J->Bool) (ws:List J) (l2:d9):Bool :=
 let bOneG (o:Bool) (a b:J) (pm1 suf1:ℕ) (l n:List J) (f:d9) (tt pz0 zlo zhi:ℕ):Bool :=
  let zs1:=xor zlo zhi;
  let j:=lor (lor pm1 suf1) zs1;
   let mkC (k:J->List J->Bool):Bool :=
    a0a (motive:=fun _=>Bool) false
     (let zs0:=land zlo zs1;
      let za0:=xor zs1 zs0;
       a0a (motive:=fun _=>Bool)
        (g6 h tt zlo zhi zs0 zs1 za0 a b fun nw =>
         d8 n (f0 f) fun m=>d8 l m fun r=>k nw r)
        (g7 h tt zlo zhi zs0 zs1 za0 a b fun nw =>
         d8 n (f0 f) fun m=>d8 l m fun r=>k nw r)
        o)
     (a0a (motive:=fun _=>Bool) (j7 tt ws) (j8 s tt ws) o)
   b8 (a0a (motive:=fun _=>Bool) false (mkC fun nw r=>i tt pz0 (nw::r)) (beq j m60))
   (b8
    (a0a (motive:=fun _=>Bool) false
     (let pza:=a0f pz0 a.c;
      a0a (motive:=fun _=>Bool) false (mkC fun nw r=>i tt pza (nw::a::r)) (beq (land pza e) e))
     (beq (lor j a.s1) m60))
   (b8
    (a0a (motive:=fun _=>Bool) false
     (let pzb:=a0f pz0 b.c;
      a0a (motive:=fun _=>Bool) false (mkC fun nw r=>i tt pzb (nw::b::r)) (beq (land pzb e) e))
     (beq (lor j b.s1) m60))
    (let pzab:=a0f (a0f pz0 a.c) b.c;
     a0a (motive:=fun _=>Bool) false
      (mkC fun nw r =>
       a0a (motive:=fun _=>Bool)
        (i tt pzab (nw::a::b::r))
        (a0a (motive:=fun _=>Bool) false (i tt pzab (nw::a::b::r)) (q5 m60 (nw::a::b::r)))
        chkS4)
      (beq (land pzab e) e))))
 let p (a b:J) (pm1 suf1 _ _:ℕ) (l n:List J) (f:d9) (tt:ℕ):Bool :=
  let pz0:=a0f pz (lor (land a.a b.nc) (land b.a a.nc));
   a0a (motive:=fun _=>Bool) false
    (let zlo:=land a.lo b.lo;let zhi:=land a.hi b.hi;
     bOneG false a b pm1 suf1 l n f tt pz0 zlo zhi)
    (beq (land pz0 e) e)
 let q (a b:J) (pm1 suf1 _ _:ℕ) (l n:List J) (f:d9) (tt:ℕ):Bool :=
  let pz0:=a0f pz (lor (land a.b b.nc) (land b.b a.nc));
   a0a (motive:=fun _=>Bool) false
    (let zlo:=lor a.lo b.lo;let zhi:=lor a.hi b.hi;
     bOneG true a b pm1 suf1 l n f tt pz0 zlo zhi)
    (beq (land pz0 e) e)
 B5 ls p q l2
noncomputable def O1 (k target m60 i f nk:ℕ)
  (h:ℕ->ℕ->List J->Bool) (ls pz:ℕ) (ws:List J):Bool :=
 let sz:=f9 ws;
  let e:=a0b nk;
   b8 (t8 target ws)
    (a0a (motive:=fun _=>Bool) false
     (O7 ws fun j l0 =>
      a0a (motive:=fun _=>Bool) false
       (a0a (motive:=fun _=>Bool)
        (N8 k m60 i f e sz ls pz h ws l0 [] 0)
        (H3 k m60 i f ls pz h ws l0 [] 0)
        (beq sz (a0b e)))
       (beq j m60))
     (ble sz (a0b e)))
noncomputable def O4 (j target m60 i h nk:ℕ)
  (k next1:ℕ->ℕ->List J->Bool) (ls pz:ℕ) (ws:List J):Bool :=
 let sz:=f9 ws;
  let f:=a0b nk;
   b8 (t8 target ws)
    (a0a (motive:=fun _=>Bool) false
     (a0a (motive:=fun _=>Bool)
      (a0a (motive:=fun _=>Bool)
       (a0a (motive:=fun _=>Bool)
        (O8 ws fun e l2 =>
         b8 (I3 j m60 i h ls pz (beq (a0b (a0b sz)) f) next1 ws l2)
           (B6 j m60 i e ls pz true k ws ws []))
        (O8 ws fun e l2 =>
         b8 (I2 j m60 i h e ls pz next1 ws l2)
           (B6 j m60 i e ls pz true k ws ws []))
        (beq (a0b sz) f))
       (O8 ws fun e l2 =>
        b8 (I1 j m60 i h ls pz next1 ws l2)
          (B6 j m60 i e ls pz false k ws ws []))
       (beq sz f))
      (O7 ws fun e l0 =>
       a0a (motive:=fun _=>Bool) false
        (H3 j m60 i h ls pz k ws l0 [] 0)
        (beq e m60))
      (beq sz (a0b f)))
     (ble sz (a0b f)))
noncomputable def v0 (i target f m60 h:ℕ) :
  ℕ->(ℕ->ℕ->List J->Bool)×(ℕ->ℕ->List J->Bool) :=
 let e:=shiftRight h 5;
  Nat.rec (motive:=fun _=>(ℕ->ℕ->List J->Bool)×(ℕ->ℕ->List J->Bool))
   (fun _ _ ws=>t8 target ws,fun _ _ ws=>t8 target ws)
   (fun k ih =>
    Nat.rec (motive:=fun _=>(ℕ->ℕ->List J->Bool)×(ℕ->ℕ->List J->Bool))
     (fun _ _ ws=>u0 false target f ws,fun _ _ ws=>u0 true target f ws)
     (fun k1 _ =>
      Nat.rec (motive:=fun _=>(ℕ->ℕ->List J->Bool)×(ℕ->ℕ->List J->Bool))
       (fun _ _ ws=>x4 false i target f ws,fun _ _ ws=>x4 true i target f ws)
       (fun k2 _ =>
        Prod.rec (motive:=fun _=>(ℕ->ℕ->List J->Bool)×(ℕ->ℕ->List J->Bool))
         (fun ih0 ih1 =>
          (O1 i target m60 h e (a0b (a0b k2)) ih0,
           O4 i target m60 h e (a0b (a0b k2)) ih0 ih1))
         ih)
       k1)
     k)
noncomputable def i8 (h target e m60 f:ℕ) (k:ℕ) (nb:Bool) (ls pz:ℕ) (ws:List J):Bool :=
 if nb then (v0 h target e m60 f k).2 ls pz ws
 else (v0 h target e m60 f k).1 ls pz ws
theorem M9 (f target h m60 e k:ℕ) :
  v0 f target h m60 e (k+3) =
   (O1 f target m60 e (shiftRight e 5) (k+2)
    (v0 f target h m60 e (k+2)).1,
    O4 f target m60 e (shiftRight e 5) (k+2)
    (v0 f target h m60 e (k+2)).1
    (v0 f target h m60 e (k+2)).2):=by
 rfl
def A0 (m60:ℕ) (chkT chkS:Bool) (ls pz:ℕ) (c:List J):List g8 :=
 if chkT then (if beq (b7 false c) m60 then [⟨ls,pz,c⟩] else [])
 else if chkS then (if q5 m60 c then [⟨ls,pz,c⟩] else [])
 else [⟨ls,pz,c⟩]
def j1 (l m60 f:ℕ) (d:Bool) (e sz ls pz:ℕ) (ws:List J)
  (a b:J) (sa sb pmCut:ℕ) (r k:List J) (h:Bool):List g8 :=
 let tt:=if h then lor a.tt b.tt else land a.tt b.tt
 if !h8 ls a.tt b.tt tt then [] else
 let pz0:=if h then a0f pz (lor (land a.b b.nc) (land b.b a.nc))
       else a0f pz (lor (land a.a b.nc) (land b.a a.nc))
 if !beq (land pz0 f) f then [] else
 if !(if h then j8 l tt ws else j7 tt ws) then [] else
 let x:=if h then land a.a b.a else lor a.a b.a
 let y:=if h then lor a.b b.b else land a.b b.b
 let zc:=lor x y
 let j:=shiftRight f 5
 let znc:=xor j zc
 let zlo:=if h then lor a.lo b.lo else land a.lo b.lo
 let zhi:=if h then lor a.hi b.hi else land a.hi b.hi
 let zs1:=xor zlo zhi
 let zs0:=land zlo zs1
 let za0:=xor zs1 zs0
 let nw:J:=⟨tt,zlo,zhi,zs0,zs1,za0,x,y,zc,znc⟩
 let other:=lor pmCut (b7 d k)
 let i:=lor other (if d then zs1 else zs0)
 (if ble (a0f sz 1) e&&beq i m60 &&
   (!(d&&beq sz e)||(beq (lor other zs0) m60||beq (lor other za0) m60))
  then A0 m60 false (d&&beq sz e) tt pz0 (nw::r) else []) ++
 (let pza:=a0f pz0 a.c
  if ble sz e&&beq (land pza f) f &&
   ((d&&beq sz e)||beq (lor i sa) m60) &&
   (!(d&&beq (a0b sz) e)||v8 m60 other zs0 za0 a.s0 a.a0)
  then A0 m60 (d&&beq sz e) (d&&beq (a0b sz) e) tt pza (nw::a::r) else []) ++
 (let pzb:=a0f pz0 b.c
  if ble sz e&&beq (land pzb f) f &&
   ((d&&beq sz e)||beq (lor i sb) m60) &&
   (!(d&&beq (a0b sz) e)||v8 m60 other zs0 za0 b.s0 b.a0)
  then A0 m60 (d&&beq sz e) (d&&beq (a0b sz) e) tt pzb (nw::b::r) else []) ++
 (let pzab:=a0f (a0f pz0 a.c) b.c
  if ble (a0b sz) e&&beq (land pzab f) f
  then A0 m60 (d&&beq (a0b sz) e) (d&&beq (a0b (a0b sz)) e) tt pzab (nw::a::b::r) else [])
def j3 (i m60 f:ℕ) (d:Bool) (e sz ls pz:ℕ) (ws:List J) (a:J) (sa:ℕ) (j:List J) :
  List J->List J->ℕ->List g8
 | [],_,_=>[]
 | b::h,k,pmCut =>
  let sb:=e2 d b
  let r:=g3 j k h
  j1 i m60 f d e sz ls pz ws a b sa sb pmCut r h false ++
  j1 i m60 f d e sz ls pz ws a b sa sb pmCut r h true ++
  j3 i m60 f d e sz ls pz ws a sa j h (b::k) (lor pmCut sb)
def i0 (h m60 f:ℕ) (d:Bool) (e sz ls pz:ℕ) (ws:List J):List J->List J->ℕ->List g8
 | [],_,_=>[]
 | a::rest,i,preCut =>
  let sa:=e2 d a
  j3 h m60 f d e sz ls pz ws a sa i rest [] preCut ++
  i0 h m60 f d e sz ls pz ws rest (a::i) (lor preCut sa)
def D8 (i m60 e:ℕ) (f sz ls pz:ℕ) (ws:List J) (a:J) (h:ℕ) (r j:List J):List g8 :=
 let tt:=xor i a.tt
 if !A3 ls a.tt tt then [] else
 let pz0:=a0f pz a.c
 if !beq (land pz0 e) e then [] else
 if !r9 i tt ws then [] else
 let zlo:=xor m60 a.lo
 let zhi:=xor m60 a.hi
 let nw:J:=⟨tt,zlo,zhi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩
 let baseZ0:=lor (lor h (b7 false j)) a.a0
 (if ble sz f&&beq baseZ0 m60 then [⟨tt,pz0,nw::r⟩] else []) ++
 (let pza:=a0f pz0 a.c
  if ble (a0b sz) f&&beq (land pza e) e&&beq (lor baseZ0 a.s0) m60
  then [⟨tt,pza,nw::a::r⟩] else [])
def u3 (i m60 h:ℕ) (f sz ls pz:ℕ) (ws:List J):List J->List J->ℕ->List g8
 | [],_,_=>[]
 | a::post,j,e =>
  D8 i m60 h f sz ls pz ws a e (j.reverse++post) post ++
  u3 i m60 h f sz ls pz ws post (a::j) (lor e a.s0)
def m5 (h m60 f nk:ℕ) (p:Bool×g8):List (Bool×g8) :=
 let sz:=f9 p.2.ws
 let e:=a0b nk
 if !p.1||beq sz (a0b e) then
  if beq (b7 false p.2.ws) m60 then
   (i0 h m60 f false e sz p.2.ls p.2.pz p.2.ws p.2.ws [] 0).map (fun s=>(false,s))
  else []
 else
  (i0 h m60 f true e sz p.2.ls p.2.pz p.2.ws p.2.ws [] 0).map (fun s=>(true,s)) ++
  (u3 h m60 f e sz p.2.ls p.2.pz p.2.ws p.2.ws [] 0).map (fun s=>(false,s))
lemma k0 {α:Type} (c:Bool) (l:List α) (f:α->Bool) :
  (if c=true then l else []).any f=(c&&l.any f):=by
 cases c <;> simp
lemma k3 (m60:ℕ) (chkT chkS:Bool) (ls pz:ℕ) (c:List J) (f:g8->Bool) :
  (A0 m60 chkT chkS ls pz c).any f =
   if chkT then (beq (b7 false c) m60&&f ⟨ls,pz,c⟩)
   else if chkS then (q5 m60 c&&f ⟨ls,pz,c⟩)
   else f ⟨ls,pz,c⟩:=by
 unfold A0;cases chkT <;> cases chkS <;> cases beq (b7 false c) m60 <;> cases q5 m60 c <;> simp
lemma M3 (nw a b:J) (f h e:List J) :
  b7 false (nw::a::b::g3 f h e) =
   lor (b5 (f.reverse++a::(h.reverse++b::e))) nw.s0:=by
 simp only [g3,l9,m3,y9,V3,e2,d7,h7];apply ar;intro r;simp only [aq]
 cases nw.s0.testBit r <;> cases a.s0.testBit r <;> cases b.s0.testBit r <;>
 cases (b7 false f).testBit r <;> cases (b7 false h).testBit r <;> cases (b7 false e).testBit r <;> rfl
lemma y6 (nw a:J) (f h e:List J) :
  b7 false (nw::a::g3 f h e) =
   lor (lor (lor (lor (b5 f) (b5 h)) (b5 e)) nw.s0) a.s0:=by
 simp only [g3,l9,m3,y9,V3,e2,d7,h7];apply ar;intro r;simp only [aq]
 cases nw.s0.testBit r <;> cases a.s0.testBit r <;>
 cases (b7 false f).testBit r <;> cases (b7 false h).testBit r <;> cases (b7 false e).testBit r <;> rfl
theorem Va (p m60 f e ls pz:ℕ) (m:ℕ->ℕ->List J->Bool)
  (ws:List J) (a b:J) (pm0:ℕ) (n o i:List J) :
  (a0a (motive:=fun _=>Bool) false
   (G9 m60 f (shiftRight f 5) pz m ws a b pm0 (b5 i) n o (q7 i) (land a.tt b.tt))
   (h8 ls a.tt b.tt (land a.tt b.tt))) =
  (j1 p m60 f false e (a0b e) ls pz ws a b a.s0 b.s0 pm0 (g3 n o i) i false).any
   (fun s=>m s.ls s.pz s.ws):=by
 unfold G9 g6 j1 g3;simp only [a8,d7,j6,U7,l9,k3,aj,ac,↓reduceIte];have l:ble (a0f (a0b e) 1) e=true:=a0h.mpr (by change e.succ - 1 <= e;omega)
 have k:ble (a0b e) e=false:=by
  cases h:ble (a0b e) e
  . rfl
  . have:=a0h.mp h;omega
 have j:ble (a0b (a0b e)) e=false:=by
  cases h:ble (a0b (a0b e)) e
  . rfl
  . have:=a0h.mp h;omega
 cases h8 ls a.tt b.tt (land a.tt b.tt)
 . simp
 . simp only [↓reduceIte,ag,ac]
   cases beq (land (a0f pz (lor (land a.a b.nc) (land b.a a.nc))) f) f
   . simp
   . simp only [↓reduceIte,ag,ac]
     cases j7 (land a.tt b.tt) ws
     . simp [l,k,j]
     . simp only [↓reduceIte,ag,ac,l,k,j,
        ai,aj,ah,ak,al,an,
        ao,a0q,a1s,k0,k3]
       cases beq (lor (lor pm0 (b7 false i)) (land (land a.lo b.lo) (xor (land a.lo b.lo) (land a.hi b.hi)))) m60 <;> simp
theorem Vh (m m60 f e ls pz:ℕ) (n:ℕ->ℕ->List J->Bool)
  (ws:List J) (a b:J) (pm0:ℕ) (o p i:List J) :
  (a0a (motive:=fun _=>Bool) false
   (H2 m m60 f (shiftRight f 5) pz n ws a b pm0 (b5 i) o p (q7 i) (lor a.tt b.tt))
   (h8 ls a.tt b.tt (lor a.tt b.tt))) =
  (j1 m m60 f false e (a0b e) ls pz ws a b a.s0 b.s0 pm0 (g3 o p i) i true).any
   (fun s=>n s.ls s.pz s.ws):=by
 unfold H2 g7 j1 g3;simp only [a8,d7,j6,U7,l9,k3,aj,ac,↓reduceIte];have l:ble (a0f (a0b e) 1) e=true:=a0h.mpr (by change e.succ - 1 <= e;omega)
 have k:ble (a0b e) e=false:=by
  cases h:ble (a0b e) e
  . rfl
  . have:=a0h.mp h;omega
 have j:ble (a0b (a0b e)) e=false:=by
  cases h:ble (a0b (a0b e)) e
  . rfl
  . have:=a0h.mp h;omega
 cases h8 ls a.tt b.tt (lor a.tt b.tt)
 . simp
 . simp only [↓reduceIte,ag,ac]
   cases beq (land (a0f pz (lor (land a.b b.nc) (land b.b a.nc))) f) f
   . simp
   . simp only [↓reduceIte,ag,ac]
     cases j8 m (lor a.tt b.tt) ws
     . simp [l,k,j]
     . simp only [↓reduceIte,ag,ac,l,k,j,
        ai,aj,ah,ak,al,an,
        ao,a0q,a1s,k0,k3]
       cases beq (lor (lor pm0 (b7 false i)) (land (lor a.lo b.lo) (xor (lor a.lo b.lo) (lor a.hi b.hi)))) m60 <;> simp
theorem N0 (k m60 e f ls pz:ℕ) (h:ℕ->ℕ->List J->Bool) (ws:List J) :
  ∀ rem i pre0,
   H3 k m60 e (shiftRight e 5) ls pz h ws (q7 rem) i pre0 =
    (i0 k m60 e false f (a0b f) ls pz ws rem i pre0).any (fun s=>h s.ls s.pz s.ws):=by
 have m:∀ a i rem l pm0,
   m1.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false)
    (fun b suf0 j ih2 l pm0 =>
     b8 (e1 (land a.tt b.tt) fun tt=>a0a (motive:=fun _=>Bool) false (G9 m60 e (shiftRight e 5) pz h ws a b pm0 suf0 i l j tt) (h8 ls a.tt b.tt tt))
     (b8 (e1 (lor a.tt b.tt) fun tt=>a0a (motive:=fun _=>Bool) false (H2 k m60 e (shiftRight e 5) pz h ws a b pm0 suf0 i l j tt) (h8 ls a.tt b.tt tt))
      (ih2 (b::l) (lor pm0 b.s0))))
    (q7 rem) l pm0 =
   (j3 k m60 e false f (a0b f) ls pz ws a a.s0 i rem l pm0).any (fun s=>h s.ls s.pz s.ws):=by
  intro a i rem;induction rem with
  | nil=>intro _ _;rfl
  | cons b j ih =>
   intro l pm0
   change b8 (e1 (land a.tt b.tt) fun tt=>a0a false (G9 m60 e (shiftRight e 5) pz h ws a b pm0 (b5 j) i l (q7 j) tt) (h8 ls a.tt b.tt tt))
    (b8 (e1 (lor a.tt b.tt) fun tt=>a0a false (H2 k m60 e (shiftRight e 5) pz h ws a b pm0 (b5 j) i l (q7 j) tt) (h8 ls a.tt b.tt tt))
     _)=_
   rw [d6,d6,ih];simp only [j3,e2,ao];rw [Bool.or_assoc];congr 1
   . rw [a8];simpa only [g3,a0s] using Va k m60 e f ls pz h ws a b pm0 i l j
   . congr 1;rw [a8];simpa only [g3,a0s] using Vh k m60 e f ls pz h ws a b pm0 i l j
 intro rem;induction rem with
 | nil=>intro _ _;rfl
 | cons a n ih =>
  intro i pre0
  conv_lhs=>unfold H3
  change b8 _ (H3 k m60 e (shiftRight e 5) ls pz h ws (q7 n) (a::i) (lor pre0 a.s0))=_;rw [d6,ih];simp only [i0,e2,ao];congr 1;exact m a i n [] pre0
theorem Du (j m60 e f sz ls pz:ℕ) (m:ℕ->ℕ->List J->Bool) (ws:List J)
  (r:sz <= f) :
  ∀ rem k pre0,
   N8 j m60 e (shiftRight e 5) f sz ls pz m ws (q7 rem) k pre0 =
    (i0 j m60 e false f sz ls pz ws rem k pre0).any (fun s=>m s.ls s.pz s.ws):=by
 have q:ble (a0f sz 1) f=true:=a0h.mpr (by change sz - 1 <= f;omega);have p:ble sz f=true:=a0h.mpr r
 have o:∀ (i:Bool) (a b:J) (pm0:ℕ) (k l h:List J),
   (a0a (motive:=fun _=>Bool) false
    (e1 (a0f pz (if i then lor (land a.b b.nc) (land b.b a.nc) else lor (land a.a b.nc) (land b.a a.nc))) fun pz0 =>
     a0a (motive:=fun _=>Bool) false
      (e1 (if i then lor a.lo b.lo else land a.lo b.lo) fun zlo =>
       e1 (if i then lor a.hi b.hi else land a.hi b.hi) fun zhi =>
        D9 j m60 e (shiftRight e 5) f sz pz m ws i a b pm0 (b5 h) k l (q7 h)
         (if i then lor a.tt b.tt else land a.tt b.tt) pz0 zlo zhi)
      (beq (land pz0 e) e))
    (h8 ls a.tt b.tt (if i then lor a.tt b.tt else land a.tt b.tt))) =
   (j1 j m60 e false f sz ls pz ws a b a.s0 b.s0 pm0 (g3 k l h) h i).any (fun s=>m s.ls s.pz s.ws):=by
  intro i a b pm0 k l h;unfold D9 g6 g7 j1 g3
  simp only [a8,d7,j6,d6,U7,l9,q,p,
   aj,ai,ah,ak,al,an]
  cases i <;> simp only [↓reduceIte,ac]
  . cases h8 ls a.tt b.tt (land a.tt b.tt)
    . simp
    . simp only [↓reduceIte,ag,ac]
      cases beq (land (a0f pz (lor (land a.a b.nc) (land b.a a.nc))) e) e
      . simp
      . simp only [↓reduceIte,ag,ac]
        cases j7 (land a.tt b.tt) ws
        . simp
        . simp only [↓reduceIte,ag,ac,ao,k0,k3,Bool.or_assoc];have hd:∀ (b1 c:Bool),(if b1=true then c else false)=(b1&&c):=by intro b1 c;cases b1 <;> simp
          simp only [hd,a2r];congr 1;congr 1
          . rw [a2s]
          . congr 1
            . rw [a2s]
  . cases h8 ls a.tt b.tt (lor a.tt b.tt)
    . simp
    . simp only [↓reduceIte,ag,ac]
      cases beq (land (a0f pz (lor (land a.b b.nc) (land b.b a.nc))) e) e
      . simp
      . simp only [↓reduceIte,ag,ac]
        cases j8 j (lor a.tt b.tt) ws
        . simp
        . simp only [↓reduceIte,ag,ac,ao,k0,k3,Bool.or_assoc];have hd:∀ (b1 c:Bool),(if b1=true then c else false)=(b1&&c):=by intro b1 c;cases b1 <;> simp
          simp only [hd,a2r];congr 1;congr 1
          . rw [a2s]
          . congr 1
            . rw [a2s]
 intro rem;induction rem with
 | nil=>intro _ _;rfl
 | cons a n ih =>
  intro k pre0
  conv_lhs=>unfold N8
  change b8 _ (N8 j m60 e (shiftRight e 5) f sz ls pz m ws (q7 n) (a::k) (lor pre0 a.s0))=_;rw [d6,ih];simp only [i0,e2,ao];congr 1;clear ih
  have t:∀ rem2 l pm0,
    m1.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false)
     (fun b suf0 h ih2 l pm0 =>
      b8
       (e1 (land a.tt b.tt) fun tt =>
        a0a (motive:=fun _=>Bool) false
         (e1 (a0f pz (lor (land a.a b.nc) (land b.a a.nc))) fun pz0 =>
          a0a (motive:=fun _=>Bool) false
           (e1 (land a.lo b.lo) fun zlo=>e1 (land a.hi b.hi) fun zhi =>
            D9 j m60 e (shiftRight e 5) f sz pz m ws false a b pm0 suf0 k l h tt pz0 zlo zhi)
           (beq (land pz0 e) e))
         (h8 ls a.tt b.tt tt))
      (b8
       (e1 (lor a.tt b.tt) fun tt =>
        a0a (motive:=fun _=>Bool) false
         (e1 (a0f pz (lor (land a.b b.nc) (land b.b a.nc))) fun pz0 =>
          a0a (motive:=fun _=>Bool) false
           (e1 (lor a.lo b.lo) fun zlo=>e1 (lor a.hi b.hi) fun zhi =>
            D9 j m60 e (shiftRight e 5) f sz pz m ws true a b pm0 suf0 k l h tt pz0 zlo zhi)
           (beq (land pz0 e) e))
         (h8 ls a.tt b.tt tt))
       (ih2 (b::l) (lor pm0 b.s0))))
     (q7 rem2) l pm0 =
    (j3 j m60 e false f sz ls pz ws a a.s0 k rem2 l pm0).any (fun s=>m s.ls s.pz s.ws):=by
   intro rem2;induction rem2 with
   | nil=>intro _ _;rfl
   | cons b h ih2 =>
    intro l pm0;change b8 (e1 (land a.tt b.tt) _) (b8 (e1 (lor a.tt b.tt) _) _)=_;rw [d6,d6,ih2];simp only [j3,e2,ao,a0s];congr 1
    . rw [a8];have hF:=o false a b pm0 k l h;simp only [ac,↓reduceIte,g3,a0s] at hF;exact hF
    . congr 1;rw [a8];have hT:=o true a b pm0 k l h;simp only [ac,↓reduceIte,g3,a0s] at hT;exact hT
  exact t n [] pre0
theorem V6 (j m60 e k f sz ls pz:ℕ) (allowKeep:Bool)
  (l:ℕ->ℕ->List J->Bool) (ws:List J)
  (r:sz <= f) (t:allowKeep=ble (a0b sz) f) :
  ∀ rem i,
   B6 j m60 e k ls pz allowKeep l ws rem i=true ->
    (u3 j m60 e f sz ls pz ws rem i (b5 i)).any (fun s=>l s.ls s.pz s.ws)=true:=by
 have o:ble sz f=true:=a0h.mpr r;intro rem;induction rem with
 | nil=>intro _ h;cases h
 | cons a m ih =>
  intro i h;change b8 _ (B6 j m60 e k ls pz allowKeep l ws m (a::i))=true at h;rw [d6,ad] at h;simp only [u3,ao,ad];rcases h with h1 | h2
  . left;unfold D8;simp only [a8,d7,j6,d6,l9] at h1
    by_cases hw:beq (lor k a.s1) m60=true
    . simp only [hw,↓reduceIte,a8,d7] at h1
      by_cases hp:A3 ls a.tt (xor j a.tt)=true
      . simp only [hp,↓reduceIte,a8,d7] at h1
        by_cases hg:beq (land (a0f pz a.c) e) e=true
        . simp only [hg,↓reduceIte,a8,d7] at h1
          by_cases hf:r9 j (xor j a.tt) ws=true
          . simp only [hf,↓reduceIte,a8,d7,j6,d6,l9,ad] at h1
            simp only [hp,hg,hf,ag,ac,↓reduceIte,ao,
             k0,List.any_cons,a0q,a1s,o,ai,
             <- t,l9,ad]
            rcases h1 with hd | hk
            . left
              by_cases hb:beq (lor (lor (b7 false i) (b7 false m)) a.a0) m60=true
              . simp only [hb,↓reduceIte] at hd;exact ae.mpr ⟨hb,hd⟩
              . simp only [hb,↓reduceIte] at hd;cases hd
            . right
              by_cases ha:allowKeep=true
              . simp only [ha,↓reduceIte,a8,d7] at hk
                by_cases n:beq (land (a0f (a0f pz a.c) a.c) e) e=true
                . simp only [n,↓reduceIte,a8,d7] at hk
                  by_cases p:beq (lor (lor (lor (b7 false i) (b7 false m)) a.a0) a.s0) m60=true
                  . simp only [p,↓reduceIte] at hk;exact ae.mpr ⟨ae.mpr ⟨ae.mpr ⟨ha,n⟩,p⟩,hk⟩
                  . simp only [p,↓reduceIte] at hk;cases hk
                . simp only [n,↓reduceIte] at hk;cases hk
              . simp only [ha,↓reduceIte] at hk;cases hk
          . simp only [hf,↓reduceIte] at h1;cases h1
        . simp only [hg,↓reduceIte] at h1;cases h1
      . simp only [hp,↓reduceIte] at h1;cases h1
    . simp only [hw,↓reduceIte] at h1;cases h1
  . right
    have q:b5 (a::i)=lor (b5 i) a.s0:=by
     change a.s0|||b5 i=b5 i|||a.s0;exact a0o _ _
    rw [<- q];exact ih (a::i) h2
noncomputable abbrev S1 (h j:J->J->ℕ->ℕ->ℕ->ℕ->List J->List J->d9->ℕ->Bool) (a:J) (i:List J) (l:d9) (e:List J) (pm1 pm0:ℕ):Bool :=
 d9.rec (motive:=fun _=>List J->ℕ->ℕ->Bool) (fun _ _ _=>false)
  (fun b suf1 suf0 f ih e pm1 pm0 =>
   b8 (e1 (land a.tt b.tt) fun tt=>h a b pm1 suf1 pm0 suf0 i e f tt)
   (b8 (e1 (lor a.tt b.tt) fun tt=>j a b pm1 suf1 pm0 suf0 i e f tt) (ih (b::e) (lor pm1 b.s1) (lor pm0 b.s0)))) l e pm1 pm0
noncomputable abbrev Bz (ls:ℕ) (j h:J->J->ℕ->ℕ->ℕ->ℕ->List J->List J->d9->ℕ->Bool) (a:J) (i:List J) (l:d9) (e:List J) (pm1 pm0:ℕ):Bool :=
 d9.rec (motive:=fun _=>List J->ℕ->ℕ->Bool) (fun _ _ _=>false)
  (fun b suf1 suf0 f ih e pm1 pm0 =>
   b8 (a0a (motive:=fun _=>Bool)
    (e1 (lor a.tt b.tt) fun tt=>a0a (motive:=fun _=>Bool) (h a b pm1 suf1 pm0 suf0 i e f tt) false (ble tt ls))
    (b8 (e1 (land a.tt b.tt) fun tt=>j a b pm1 suf1 pm0 suf0 i e f tt) (e1 (lor a.tt b.tt) fun tt=>h a b pm1 suf1 pm0 suf0 i e f tt))
    (beq b.tt ls)) (ih (b::e) (lor pm1 b.s1) (lor pm0 b.s0))) l e pm1 pm0
noncomputable abbrev By (ls:ℕ) (h j:J->J->ℕ->ℕ->ℕ->ℕ->List J->List J->d9->ℕ->Bool) (a:J) (i:List J) (l:d9) (e:List J) (pm1 pm0:ℕ):Bool :=
 d9.rec (motive:=fun _=>List J->ℕ->ℕ->Bool) (fun _ _ _=>false)
  (fun b suf1 suf0 f ih e pm1 pm0 =>
   b8 (a0a (motive:=fun _=>Bool)
    (a0a (motive:=fun _=>Bool) (e1 (land a.tt b.tt) fun tt=>a0a (motive:=fun _=>Bool) (h a b pm1 suf1 pm0 suf0 i e f tt) false (ble tt ls)) false (ble b.tt ls))
    (e1 (land a.tt b.tt) fun tt=>h a b pm1 suf1 pm0 suf0 i e f tt) (beq b.tt ls))
   (b8 (e1 (lor a.tt b.tt) fun tt=>j a b pm1 suf1 pm0 suf0 i e f tt) (ih (b::e) (lor pm1 b.s1) (lor pm0 b.s0)))) l e pm1 pm0
noncomputable abbrev Y0 (ls:ℕ) (h:J->J->ℕ->ℕ->ℕ->ℕ->List J->List J->d9->ℕ->Bool) (a:J) (i:List J) (l:d9) (e:List J) (pm1 pm0:ℕ):Bool :=
 d9.rec (motive:=fun _=>List J->ℕ->ℕ->Bool) (fun _ _ _=>false)
  (fun b suf1 suf0 f ih e pm1 pm0 =>
   b8 (e1 (lor a.tt b.tt) fun tt=>a0a (motive:=fun _=>Bool) (h a b pm1 suf1 pm0 suf0 i e f tt) false (ble tt ls))
   (ih (b::e) (lor pm1 b.s1) (lor pm0 b.s0))) l e pm1 pm0
noncomputable abbrev X9 (ls:ℕ) (h j:J->J->ℕ->ℕ->ℕ->ℕ->List J->List J->d9->ℕ->Bool) (a:J) (i:List J) (l:d9) (e:List J) (pm1 pm0:ℕ):Bool :=
 d9.rec (motive:=fun _=>List J->ℕ->ℕ->Bool) (fun _ _ _=>false)
  (fun b suf1 suf0 f ih e pm1 pm0 =>
   b8 (a0a (motive:=fun _=>Bool) (e1 (land a.tt b.tt) fun tt=>a0a (motive:=fun _=>Bool) (h a b pm1 suf1 pm0 suf0 i e f tt) false (ble tt ls)) false (ble b.tt ls))
   (b8 (e1 (lor a.tt b.tt) fun tt=>j a b pm1 suf1 pm0 suf0 i e f tt) (ih (b::e) (lor pm1 b.s1) (lor pm0 b.s0)))) l e pm1 pm0
noncomputable abbrev Mn (f i:J->J->ℕ->ℕ->ℕ->ℕ->List J->List J->d9->ℕ->Bool) (l:d9) (e:List J) (pre1 pre0:ℕ):Bool :=
 d9.rec (motive:=fun _=>List J->ℕ->ℕ->Bool) (fun _ _ _=>false)
  (fun a _ _ h ih e pre1 pre0=>b8 (S1 f i a e h [] pre1 pre0) (ih (a::e) (lor pre1 a.s1) (lor pre0 a.s0))) l e pre1 pre0
noncomputable abbrev Mo (ls:ℕ) (e i:J->J->ℕ->ℕ->ℕ->ℕ->List J->List J->d9->ℕ->Bool) (l:d9) (f:List J) (pre1 pre0:ℕ):Bool :=
 d9.rec (motive:=fun _=>List J->ℕ->ℕ->Bool) (fun _ _ _=>false)
  (fun a _ _ h ih f pre1 pre0 =>
   b8 (a0a (motive:=fun _=>Bool)
    (a0a (motive:=fun _=>Bool) (By ls e i a f h [] pre1 pre0) (Bz ls e i a f h [] pre1 pre0) (ble a.tt ls))
    (S1 e i a f h [] pre1 pre0) (beq a.tt ls)) (ih (a::f) (lor pre1 a.s1) (lor pre0 a.s0))) l f pre1 pre0
noncomputable abbrev Mp (ls:ℕ) (i h:J->J->ℕ->ℕ->ℕ->ℕ->List J->List J->d9->ℕ->Bool) (l:d9) (f:List J) (pre1 pre0:ℕ):Bool :=
 d9.rec (motive:=fun _=>List J->ℕ->ℕ->Bool) (fun _ _ _=>false)
  (fun a2 _ _ e ih f pre1 pre0 =>
   b8 (a0a (motive:=fun _=>Bool) (X9 ls i h a2 f e [] pre1 pre0) (Y0 ls h a2 f e [] pre1 pre0) (ble a2.tt ls))
   (ih (a2::f) (lor pre1 a2.s1) (lor pre0 a2.s0))) l f pre1 pre0
theorem V5 (z m60 p l sz ls pz:ℕ) (t:ℕ->ℕ->List J->Bool) (ws:List J)
  (q v:J->J->ℕ->ℕ->ℕ->ℕ->List J->List J->d9->ℕ->Bool)
  (z2:∀ a b e f i,
   ws=e.reverse++a::(f.reverse++b::i) ->
   h8 ls a.tt b.tt (land a.tt b.tt)=true ->
   q a b (lor (b3 e) (b3 f)) (b3 i) (lor (b5 e) (b5 f)) (b5 i) e f (e5 i) (land a.tt b.tt)=true ->
   (j1 z m60 p true l sz ls pz ws a b a.s1 b.s1 (lor (b3 e) (b3 f)) (g3 e f i) i false).any (fun s=>t s.ls s.pz s.ws)=true)
  (zg:∀ a b e f i,
   ws=e.reverse++a::(f.reverse++b::i) ->
   h8 ls a.tt b.tt (lor a.tt b.tt)=true ->
   v a b (lor (b3 e) (b3 f)) (b3 i) (lor (b5 e) (b5 f)) (b5 i) e f (e5 i) (lor a.tt b.tt)=true ->
   (j1 z m60 p true l sz ls pz ws a b a.s1 b.s1 (lor (b3 e) (b3 f)) (g3 e f i) i true).any (fun s=>t s.ls s.pz s.ws)=true) :
  B5 ls q v (e5 ws)=true ->
   (i0 z m60 p true l sz ls pz ws ws [] 0).any (fun s=>t s.ls s.pz s.ws)=true:=by
 have n:∀ (x:J) (xs:List J),lor (b3 xs) x.s1=b3 (x::xs):=fun x xs=>by
  change b3 xs|||x.s1=x.s1|||b3 xs;exact a0o _ _
 have u:∀ (x:J) (xs:List J),lor (b5 xs) x.s0=b5 (x::xs):=fun x xs=>by
  change b5 xs|||x.s0=x.s0|||b5 xs;exact a0o _ _
 have k:∀ (e f:List J) (b:J),lor (lor (b3 e) (b3 f)) b.s1=lor (b3 e) (b3 (b::f)):=fun e f b=>by
  change (b3 e|||b3 f)|||b.s1=b3 e|||(b.s1|||b3 f);rw [a1b,a0o (b3 f) b.s1]
 have r:∀ (e f:List J) (b:J),lor (lor (b5 e) (b5 f)) b.s0=lor (b5 e) (b5 (b::f)):=fun e f b=>by
  change (b5 e|||b5 f)|||b.s0=b5 e|||(b.s0|||b5 f);rw [a1b,a0o (b5 f) b.s0]
 have j:∀ x y:ℕ,ble x y=false->y < x:=by
  intro x y h;by_contra zs;have:=a0h.mpr (a1i zs);rw [this] at h;cases h
 unfold B5;dsimp only
 have ze:∀ a e rem f,
   ws=e.reverse++a::(f.reverse++rem) ->
   (ls=0\/a.tt=ls) ->
   S1 q v a e (e5 rem) f (lor (b3 e) (b3 f)) (lor (b5 e) (b5 f))=true ->
   (j3 z m60 p true l sz ls pz ws a a.s1 e rem f (lor (b3 e) (b3 f))).any (fun s=>t s.ls s.pz s.ws)=true:=by
  intro a e rem;induction rem with
  | nil=>intro _ _ _ h;cases h
  | cons b i ih =>
   intro f m zm h
   change b8 (e1 (land a.tt b.tt) fun tt=>q a b (lor (b3 e) (b3 f)) (b3 i) (lor (b5 e) (b5 f)) (b5 i) e f (e5 i) tt)
    (b8 (e1 (lor a.tt b.tt) fun tt=>v a b (lor (b3 e) (b3 f)) (b3 i) (lor (b5 e) (b5 f)) (b5 i) e f (e5 i) tt) _)=true at h
   rw [d6,d6,a8,a8,ad,ad] at h;simp only [j3,e2,d7,ao,ad];rcases h with h1 | h2 | h3
   . left;left;exact z2 a b e f i m (m9 _ _ _ _ |>.mpr (by tauto)) h1
   . left;right;exact zg a b e f i m (m9 _ _ _ _ |>.mpr (by tauto)) h2
   . right;rw [k,r] at h3;rw [k];exact ih (b::f) (by simpa [a0t,a0s] using m) zm h3
 have zt:∀ a e rem f,
   ws=e.reverse++a::(f.reverse++rem) ->
   Bz ls q v a e (e5 rem) f (lor (b3 e) (b3 f)) (lor (b5 e) (b5 f))=true ->
   (j3 z m60 p true l sz ls pz ws a a.s1 e rem f (lor (b3 e) (b3 f))).any (fun s=>t s.ls s.pz s.ws)=true:=by
  intro a e rem;induction rem with
  | nil=>intro _ _ h;cases h
  | cons b i ih =>
   intro f m h;change b8 _ _=true at h;rw [d6,ad] at h;simp only [j3,e2,d7,ao,ad];rcases h with h1 | h2
   . simp only [d6,a8,d7] at h1
     by_cases zb:beq b.tt ls=true
     . simp only [zb,↓reduceIte,a8,ad] at h1;have zq:b.tt=ls:=a0e.mp zb;rcases h1 with ha1 | ho1
       . left;left;exact z2 a b e f i m (m9 _ _ _ _ |>.mpr (a0c (a0c (a0d zq)))) ha1
       . left;right;exact zg a b e f i m (m9 _ _ _ _ |>.mpr (a0c (a0c (a0d zq)))) ho1
     . simp only [zb,ac,↓reduceIte,a8,d7] at h1
       cases o:ble (lor a.tt b.tt) ls
       . simp only [o,ac,↓reduceIte,a8,d7] at h1;left;right;exact zg a b e f i m (m9 _ _ _ _ |>.mpr (a0c (a0c (a0c (j _ _ o))))) h1
       . simp only [o,↓reduceIte] at h1;cases h1
   . right;rw [k,r] at h2;rw [k];exact ih (b::f) (by simpa [a0t,a0s] using m) h2
 have zu:∀ a e rem f,
   ws=e.reverse++a::(f.reverse++rem) ->
   ls < a.tt ->
   By ls q v a e (e5 rem) f (lor (b3 e) (b3 f)) (lor (b5 e) (b5 f))=true ->
   (j3 z m60 p true l sz ls pz ws a a.s1 e rem f (lor (b3 e) (b3 f))).any (fun s=>t s.ls s.pz s.ws)=true:=by
  intro a e rem;induction rem with
  | nil=>intro _ _ _ h;cases h
  | cons b i ih =>
   intro f m zi h;change b8 _ (b8 _ _)=true at h;rw [d6,d6,ad,ad] at h;simp only [j3,e2,d7,ao,ad];rcases h with h1 | h2 | h3
   . left;left;simp only [d6,a8,d7] at h1
     by_cases zb:beq b.tt ls=true
     . simp only [zb,↓reduceIte,a8] at h1;exact z2 a b e f i m (m9 _ _ _ _ |>.mpr (a0c (a0c (a0d (a0e.mp zb))))) h1
     . simp only [zb,ac,↓reduceIte,a8,d7] at h1
       cases zj:ble b.tt ls
       . simp only [zj,ac,↓reduceIte] at h1
         cases zc:ble (land a.tt b.tt) ls
         . simp only [zc,ac,↓reduceIte] at h1;exact z2 a b e f i m (m9 _ _ _ _ |>.mpr (a0c (a0c (a0c (j _ _ zc))))) h1
         . simp only [zc,↓reduceIte] at h1;cases h1
       . simp only [zj,↓reduceIte] at h1;cases h1
   . left;right;rw [a8] at h2;have z1:ls < lor a.tt b.tt:=lt_of_lt_of_le zi (V2 a.tt b.tt);exact zg a b e f i m (m9 _ _ _ _ |>.mpr (a0c (a0c (a0c z1)))) h2
   . right;rw [k,r] at h3;rw [k];exact ih (b::f) (by simpa [a0t,a0s] using m) zi h3
 have zo:∀ a e rem f,
   ws=e.reverse++a::(f.reverse++rem) ->
   Y0 ls v a e (e5 rem) f (lor (b3 e) (b3 f)) (lor (b5 e) (b5 f))=true ->
   (j3 z m60 p true l sz ls pz ws a a.s1 e rem f (lor (b3 e) (b3 f))).any (fun s=>t s.ls s.pz s.ws)=true:=by
  intro a e rem;induction rem with
  | nil=>intro _ _ h;cases h
  | cons b i ih =>
   intro f m h;change b8 _ _=true at h;rw [d6,ad] at h;simp only [j3,e2,d7,ao,ad];rcases h with h1 | h2
   . simp only [d6,a8,d7] at h1
     cases o:ble (lor a.tt b.tt) ls
     . simp only [o,ac,↓reduceIte,a8,d7] at h1;left;right;exact zg a b e f i m (m9 _ _ _ _ |>.mpr (a0c (a0c (a0c (j _ _ o))))) h1
     . simp only [o,↓reduceIte] at h1;cases h1
   . right;rw [k,r] at h2;rw [k];exact ih (b::f) (by simpa [a0t,a0s] using m) h2
 have zp:∀ a e rem f,
   ws=e.reverse++a::(f.reverse++rem) ->
   ls < a.tt ->
   X9 ls q v a e (e5 rem) f (lor (b3 e) (b3 f)) (lor (b5 e) (b5 f))=true ->
   (j3 z m60 p true l sz ls pz ws a a.s1 e rem f (lor (b3 e) (b3 f))).any (fun s=>t s.ls s.pz s.ws)=true:=by
  intro a e rem;induction rem with
  | nil=>intro _ _ _ h;cases h
  | cons b i ih =>
   intro f m zi h;change b8 _ (b8 _ _)=true at h;rw [d6,d6,ad,ad] at h;simp only [j3,e2,d7,ao,ad];rcases h with h1 | h2 | h3
   . left;left;simp only [d6,a8,d7] at h1
     cases zj:ble b.tt ls
     . simp only [zj,ac,↓reduceIte,a8,d7] at h1
       cases zc:ble (land a.tt b.tt) ls
       . simp only [zc,ac,↓reduceIte] at h1;exact z2 a b e f i m (m9 _ _ _ _ |>.mpr (a0c (a0c (a0c (j _ _ zc))))) h1
       . simp only [zc,↓reduceIte] at h1;cases h1
     . simp only [zj,↓reduceIte] at h1;cases h1
   . left;right;rw [a8] at h2;have z1:ls < lor a.tt b.tt:=lt_of_lt_of_le zi (V2 a.tt b.tt);exact zg a b e f i m (m9 _ _ _ _ |>.mpr (a0c (a0c (a0c z1)))) h2
   . right;rw [k,r] at h3;rw [k];exact ih (b::f) (by simpa [a0t,a0s] using m) zi h3
 have zf:∀ rem e,
   ws=e.reverse++rem ->
   ls=0 ->
   Mn q v (e5 rem) e (b3 e) (b5 e)=true ->
   (i0 z m60 p true l sz ls pz ws rem e (b3 e)).any (fun s=>t s.ls s.pz s.ws)=true:=by
  intro rem;induction rem with
  | nil=>intro _ _ _ h;cases h
  | cons a z0 ih =>
   intro e m zm h;change b8 _ _=true at h;rw [d6,ad] at h;simp only [i0,e2,d7,ao,ad];rcases h with h1 | h2
   . left;have za:b3 e=lor (b3 e) (b3 []):=by change b3 e=b3 e|||0;simp
     have zl:b5 e=lor (b5 e) (b5 []):=by change b5 e=b5 e|||0;simp
     rw [za,zl] at h1;rw [za];exact ze a e z0 [] (by simpa using m) (a0d zm) h1
   . right;rw [n,u] at h2;rw [n];exact ih (a::e) (by simpa [a0t,a0s] using m) zm h2
 have zk:∀ rem e,
   ws=e.reverse++rem ->
   Mo ls q v (e5 rem) e (b3 e) (b5 e)=true ->
   (i0 z m60 p true l sz ls pz ws rem e (b3 e)).any (fun s=>t s.ls s.pz s.ws)=true:=by
  intro rem;induction rem with
  | nil=>intro _ _ h;cases h
  | cons a z0 ih =>
   intro e m h;change b8 _ _=true at h;rw [d6,ad] at h;simp only [i0,e2,d7,ao,ad];rcases h with h1 | h2
   . left;have za:b3 e=lor (b3 e) (b3 []):=by change b3 e=b3 e|||0;simp
     have zl:b5 e=lor (b5 e) (b5 []):=by change b5 e=b5 e|||0;simp
     rw [za,zl] at h1;rw [za];rw [d7] at h1
     by_cases zd:beq a.tt ls=true
     . simp only [zd,↓reduceIte] at h1;exact ze a e z0 [] (by simpa using m) (a0c (a0e.mp zd)) h1
     . simp only [zd,ac,↓reduceIte] at h1;rw [d7] at h1
       cases o:ble a.tt ls
       . simp only [o,ac,↓reduceIte] at h1;exact zu a e z0 [] (by simpa using m) (j _ _ o) h1
       . simp only [o,↓reduceIte] at h1;exact zt a e z0 [] (by simpa using m) h1
   . right;rw [n,u] at h2;rw [n];exact ih (a::e) (by simpa [a0t,a0s] using m) h2
 have zn:∀ rem e,
   ws=e.reverse++rem ->
   Mp ls q v (e5 rem) e (b3 e) (b5 e)=true ->
   (i0 z m60 p true l sz ls pz ws rem e (b3 e)).any (fun s=>t s.ls s.pz s.ws)=true:=by
  intro rem;induction rem with
  | nil=>intro _ _ h;cases h
  | cons a2 zh ih =>
   intro e m h;change b8 _ _=true at h;rw [d6,ad] at h;simp only [i0,e2,d7,ao,ad];rcases h with h1 | h2
   . left;have za:b3 e=lor (b3 e) (b3 []):=by change b3 e=b3 e|||0;simp
     have zl:b5 e=lor (b5 e) (b5 []):=by change b5 e=b5 e|||0;simp
     rw [za,zl] at h1;rw [za];rw [d7] at h1
     cases o:ble a2.tt ls
     . simp only [o,ac,↓reduceIte] at h1;exact zp a2 e zh [] (by simpa using m) (j _ _ o) h1
     . simp only [o,↓reduceIte] at h1;exact zo a2 e zh [] (by simpa using m) h1
   . right;rw [n,u] at h2;rw [n];exact ih (a2::e) (by simpa [a0t,a0s] using m) h2
 intro h;rw [d7] at h
 by_cases h0:beq ls 0=true
 . simp only [h0,↓reduceIte] at h;exact zf ws [] rfl (a0e.mp h0) h
 . simp only [h0,ac,↓reduceIte] at h
   cases ws with
   | nil=>cases h
   | cons a z0 =>
    change a0a (motive:=fun _=>Bool) _ _ (beq a.tt ls)=true at h;rw [d7] at h
    by_cases zd:beq a.tt ls=true
    . simp only [zd,↓reduceIte] at h;rw [d6,ad] at h;simp only [i0,e2,d7,ao,ad];rcases h with h1 | h2
      . left;exact ze a [] z0 [] rfl (a0c (a0e.mp zd)) h1
      . right;have zv:b3 [a]=a.s1:=by change a.s1|||0=a.s1;simp
        have zw:b5 [a]=a.s0:=by change a.s0|||0=a.s0;simp
        have zr:lor 0 a.s1=b3 [a]:=by change 0|||a.s1=a.s1|||0;simp
        rw [<- zv,<- zw] at h2;rw [zr];exact zn z0 [a] rfl h2
    . simp only [zd,ac,↓reduceIte] at h;exact zk (a::z0) [] rfl h
theorem U2 (z1 m60 q m sz ls pz:ℕ) (v:ℕ->ℕ->List J->Bool) (ws:List J)
  (zz:(ws.map J.tt).Nodup)
  (r z0:J->J->ℕ->ℕ->ℕ->ℕ->List J->List J->d9->ℕ->Bool)
  (zh:∀ a b e f i,
   ws=e.reverse++a::(f.reverse++b::i) ->
   (j1 z1 m60 q true m sz ls pz ws a b a.s1 b.s1 (lor (b3 e) (b3 f)) (g3 e f i) i false).any (fun s=>v s.ls s.pz s.ws)=true ->
   h8 ls a.tt b.tt (land a.tt b.tt)=true /\
   r a b (lor (b3 e) (b3 f)) (b3 i) (lor (b5 e) (b5 f)) (b5 i) e f (e5 i) (land a.tt b.tt)=true)
  (zs:∀ a b e f i,
   ws=e.reverse++a::(f.reverse++b::i) ->
   (j1 z1 m60 q true m sz ls pz ws a b a.s1 b.s1 (lor (b3 e) (b3 f)) (g3 e f i) i true).any (fun s=>v s.ls s.pz s.ws)=true ->
   h8 ls a.tt b.tt (lor a.tt b.tt)=true /\
   z0 a b (lor (b3 e) (b3 f)) (b3 i) (lor (b5 e) (b5 f)) (b5 i) e f (e5 i) (lor a.tt b.tt)=true) :
  (i0 z1 m60 q true m sz ls pz ws ws [] 0).any (fun s=>v s.ls s.pz s.ws)=true ->
   B5 ls r z0 (e5 ws)=true:=by
 have o:∀ (x:J) (xs:List J),lor (b3 xs) x.s1=b3 (x::xs):=fun x xs=>by
  change b3 xs|||x.s1=x.s1|||b3 xs;exact a0o _ _
 have z:∀ (x:J) (xs:List J),lor (b5 xs) x.s0=b5 (x::xs):=fun x xs=>by
  change b5 xs|||x.s0=x.s0|||b5 xs;exact a0o _ _
 have k:∀ (e f:List J) (b:J),lor (lor (b3 e) (b3 f)) b.s1=lor (b3 e) (b3 (b::f)):=fun e f b=>by
  change (b3 e|||b3 f)|||b.s1=b3 e|||(b.s1|||b3 f);rw [a1b,a0o (b3 f) b.s1]
 have t:∀ (e f:List J) (b:J),lor (lor (b5 e) (b5 f)) b.s0=lor (b5 e) (b5 (b::f)):=fun e f b=>by
  change (b5 e|||b5 f)|||b.s0=b5 e|||(b.s0|||b5 f);rw [a1b,a0o (b5 f) b.s0]
 have j:∀ x y:ℕ,y < x->ble x y=false:=by
  intro x y h;cases hb:ble x y
  . rfl
  . have:=a0h.mp hb;omega
 unfold B5;dsimp only
 have zm:∀ a e rem f,
   ws=e.reverse++a::(f.reverse++rem) ->
   (j3 z1 m60 q true m sz ls pz ws a a.s1 e rem f (lor (b3 e) (b3 f))).any (fun s=>v s.ls s.pz s.ws)=true ->
   S1 r z0 a e (e5 rem) f (lor (b3 e) (b3 f)) (lor (b5 e) (b5 f))=true:=by
  intro a e rem;induction rem with
  | nil=>intro _ _ h;cases h
  | cons b i ih =>
   intro f n h;simp only [j3,e2,d7,ao,ad] at h
   change b8 (e1 (land a.tt b.tt) fun tt=>r a b (lor (b3 e) (b3 f)) (b3 i) (lor (b5 e) (b5 f)) (b5 i) e f (e5 i) tt)
    (b8 (e1 (lor a.tt b.tt) fun tt=>z0 a b (lor (b3 e) (b3 f)) (b3 i) (lor (b5 e) (b5 f)) (b5 i) e f (e5 i) tt) _)=true
   rw [d6,d6,a8,a8,ad,ad];rcases h with (h1 | h2) | h3
   . left;exact (zh a b e f i n h1).2
   . right;left;simpa only [a8] using (zs a b e f i n h2).2
   . right;right;rw [k] at h3;rw [k,t];exact ih (b::f) (by simpa [a0t,a0s] using n) h3
 have xb:∀ a e rem f,
   ws=e.reverse++a::(f.reverse++rem) ->
   ls≠0->a.tt≠ls->a.tt <= ls ->
   (j3 z1 m60 q true m sz ls pz ws a a.s1 e rem f (lor (b3 e) (b3 f))).any (fun s=>v s.ls s.pz s.ws)=true ->
   Bz ls r z0 a e (e5 rem) f (lor (b3 e) (b3 f)) (lor (b5 e) (b5 f))=true:=by
  intro a e rem;induction rem with
  | nil=>intro _ _ _ _ _ h;cases h
  | cons b i ih =>
   intro f n l p zg h;simp only [j3,e2,d7,ao,ad] at h;change b8 _ _=true;rw [d6,ad];rcases h with (h1 | h2) | h3
   . left;simp only [d6,a8,d7];have ⟨z2,zb⟩:=zh a b e f i n h1;have hpor':=(m9 _ _ _ _).mp z2;have zo:land a.tt b.tt <= ls:=le_trans (U9 a.tt b.tt) zg;have xa:b.tt=ls:=by rcases hpor' with h | h | h | h <;> first | exact absurd h l | exact absurd h p | exact h | omega
     simp only [a0e.mpr xa,↓reduceIte,ac,ad,a8,zb,true_or,or_true]
   . left;simp only [d6,a8,d7];have ⟨z2,zb⟩:=zs a b e f i n h2
     by_cases zk:beq b.tt ls=true
     . simp only [zk,↓reduceIte,ac,ad,a8,zb,true_or,or_true]
     . have za:b.tt≠ls:=fun he=>zk (a0e.mpr he);have hpor':=(m9 _ _ _ _).mp z2;have zd:ls < lor a.tt b.tt:=by rcases hpor' with h | h | h | h <;> first | exact absurd h l | exact absurd h p | exact absurd h za | exact h
       simp only [zk,j _ _ zd,↓reduceIte,ac,ad,a8,d7,zb,true_or,or_true]
   . right;rw [k] at h3;rw [k,t];exact ih (b::f) (by simpa [a0t,a0s] using n) l p zg h3
 have xc:∀ a e rem f,
   ws=e.reverse++a::(f.reverse++rem) ->
   ls≠0->a.tt≠ls ->
   (j3 z1 m60 q true m sz ls pz ws a a.s1 e rem f (lor (b3 e) (b3 f))).any (fun s=>v s.ls s.pz s.ws)=true ->
   By ls r z0 a e (e5 rem) f (lor (b3 e) (b3 f)) (lor (b5 e) (b5 f))=true:=by
  intro a e rem;induction rem with
  | nil=>intro _ _ _ _ h;cases h
  | cons b i ih =>
   intro f n l p h;simp only [j3,e2,d7,ao,ad] at h;change b8 _ (b8 _ _)=true;rw [d6,d6,ad,ad];rcases h with (h1 | h2) | h3
   . left;simp only [d6,a8,d7];have ⟨z2,zb⟩:=zh a b e f i n h1
     by_cases zk:beq b.tt ls=true
     . simp only [zk,↓reduceIte,ac,ad,a8,zb,true_or,or_true]
     . have za:b.tt≠ls:=fun he=>zk (a0e.mpr he);have hpor':=(m9 _ _ _ _).mp z2;have zd:ls < land a.tt b.tt:=by rcases hpor' with h | h | h | h <;> first | exact absurd h l | exact absurd h p | exact absurd h za | exact h
       have zp:ls < b.tt:=lt_of_lt_of_le zd (Di a.tt b.tt);simp only [zk,j _ _ zp,j _ _ zd,↓reduceIte,ac,ad,a8,d7,zb,true_or,or_true]
   . right;left;simpa only [a8] using (zs a b e f i n h2).2
   . right;right;rw [k] at h3;rw [k,t];exact ih (b::f) (by simpa [a0t,a0s] using n) l p h3
 have zw:∀ a e rem f,
   ws=e.reverse++a::(f.reverse++rem) ->
   ls≠0->a.tt≠ls->a.tt <= ls->(∀ b ∈ rem,b.tt≠ls) ->
   (j3 z1 m60 q true m sz ls pz ws a a.s1 e rem f (lor (b3 e) (b3 f))).any (fun s=>v s.ls s.pz s.ws)=true ->
   Y0 ls z0 a e (e5 rem) f (lor (b3 e) (b3 f)) (lor (b5 e) (b5 f))=true:=by
  intro a e rem;induction rem with
  | nil=>intro _ _ _ _ _ _ h;cases h
  | cons b i ih =>
   intro f n l p zg zf h;have za:b.tt≠ls:=zf b (by simp);simp only [j3,e2,d7,ao,ad] at h;change b8 _ _=true;rw [d6,ad];rcases h with (h1 | h2) | h3
   . exfalso;have hpor':=(m9 _ _ _ _).mp (zh a b e f i n h1).1;have zo:land a.tt b.tt <= ls:=le_trans (U9 a.tt b.tt) zg;rcases hpor' with h | h | h | h <;> first | exact l h | exact p h | exact za h | omega
   . left;simp only [d6,a8,d7];have ⟨z2,zb⟩:=zs a b e f i n h2;have hpor':=(m9 _ _ _ _).mp z2;have zd:ls < lor a.tt b.tt:=by rcases hpor' with h | h | h | h <;> first | exact absurd h l | exact absurd h p | exact absurd h za | exact h
     simp only [j _ _ zd,↓reduceIte,ac,ad,a8,d7,zb,true_or,or_true]
   . right;rw [k] at h3;rw [k,t];exact ih (b::f) (by simpa [a0t,a0s] using n) l p zg (fun x hx=>zf x (by simp [hx])) h3
 have zx:∀ a e rem f,
   ws=e.reverse++a::(f.reverse++rem) ->
   ls≠0->a.tt≠ls->(∀ b ∈ rem,b.tt≠ls) ->
   (j3 z1 m60 q true m sz ls pz ws a a.s1 e rem f (lor (b3 e) (b3 f))).any (fun s=>v s.ls s.pz s.ws)=true ->
   X9 ls r z0 a e (e5 rem) f (lor (b3 e) (b3 f)) (lor (b5 e) (b5 f))=true:=by
  intro a e rem;induction rem with
  | nil=>intro _ _ _ _ _ h;cases h
  | cons b i ih =>
   intro f n l p zf h;have za:b.tt≠ls:=zf b (by simp);simp only [j3,e2,d7,ao,ad] at h;change b8 _ (b8 _ _)=true;rw [d6,d6,ad,ad];rcases h with (h1 | h2) | h3
   . left;simp only [d6,a8,d7];have ⟨z2,zb⟩:=zh a b e f i n h1;have hpor':=(m9 _ _ _ _).mp z2;have zd:ls < land a.tt b.tt:=by rcases hpor' with h | h | h | h <;> first | exact absurd h l | exact absurd h p | exact absurd h za | exact h
     have zp:ls < b.tt:=lt_of_lt_of_le zd (Di a.tt b.tt);simp only [j _ _ zp,j _ _ zd,↓reduceIte,ac,ad,a8,d7,zb,true_or,or_true]
   . right;left;simpa only [a8] using (zs a b e f i n h2).2
   . right;right;rw [k] at h3;rw [k,t];exact ih (b::f) (by simpa [a0t,a0s] using n) l p (fun x hx=>zf x (by simp [hx])) h3
 have zn:∀ rem e,
   ws=e.reverse++rem ->
   (i0 z1 m60 q true m sz ls pz ws rem e (b3 e)).any (fun s=>v s.ls s.pz s.ws)=true ->
   Mn r z0 (e5 rem) e (b3 e) (b5 e)=true:=by
  intro rem;induction rem with
  | nil=>intro _ _ h;cases h
  | cons a u ih =>
   intro e n h;simp only [i0,e2,d7,ao,ad] at h;change b8 _ _=true;rw [d6,ad];rcases h with h1 | h2
   . left;have zi:b3 e=lor (b3 e) (b3 []):=by change b3 e=b3 e|||0;simp
     have zt:b5 e=lor (b5 e) (b5 []):=by change b5 e=b5 e|||0;simp
     rw [zi] at h1;rw [zi,zt];exact zm a e u [] (by simpa using n) h1
   . right;rw [o] at h2;rw [o,z];exact ih (a::e) (by simpa [a0t,a0s] using n) h2
 have zr:∀ rem e,
   ws=e.reverse++rem ->
   ls≠0 ->
   (i0 z1 m60 q true m sz ls pz ws rem e (b3 e)).any (fun s=>v s.ls s.pz s.ws)=true ->
   Mo ls r z0 (e5 rem) e (b3 e) (b5 e)=true:=by
  intro rem;induction rem with
  | nil=>intro _ _ _ h;cases h
  | cons a u ih =>
   intro e n l h;simp only [i0,e2,d7,ao,ad] at h;change b8 _ _=true;rw [d6,ad];rcases h with h1 | h2
   . left;have zi:b3 e=lor (b3 e) (b3 []):=by change b3 e=b3 e|||0;simp
     have zt:b5 e=lor (b5 e) (b5 []):=by change b5 e=b5 e|||0;simp
     rw [zi] at h1;rw [zi,zt];rw [d7]
     by_cases zl:beq a.tt ls=true
     . simp only [zl,↓reduceIte];exact zm a e u [] (by simpa using n) h1
     . simp only [zl,ac,↓reduceIte];have p:a.tt≠ls:=fun he=>zl (a0e.mpr he)
       cases zc:ble a.tt ls
       . simp only [zc,ac,↓reduceIte];exact xc a e u [] (by simpa using n) l p h1
       . simp only [zc,↓reduceIte];exact xb a e u [] (by simpa using n) l p (a0h.mp zc) h1
   . right;rw [o] at h2;rw [o,z];exact ih (a::e) (by simpa [a0t,a0s] using n) l h2
 have zu:∀ rem e,
   ws=e.reverse++rem ->
   ls≠0->(∀ x ∈ rem,x.tt≠ls) ->
   (i0 z1 m60 q true m sz ls pz ws rem e (b3 e)).any (fun s=>v s.ls s.pz s.ws)=true ->
   Mp ls r z0 (e5 rem) e (b3 e) (b5 e)=true:=by
  intro rem;induction rem with
  | nil=>intro _ _ _ _ h;cases h
  | cons a2 zj ih =>
   intro e n l zf h;have zq:a2.tt≠ls:=zf a2 (by simp);have ze:∀ x ∈ zj,x.tt≠ls:=fun x hx=>zf x (by simp [hx]);simp only [i0,e2,d7,ao,ad] at h;change b8 _ _=true;rw [d6,ad];rcases h with h1 | h2
   . left;have zi:b3 e=lor (b3 e) (b3 []):=by change b3 e=b3 e|||0;simp
     have zt:b5 e=lor (b5 e) (b5 []):=by change b5 e=b5 e|||0;simp
     rw [zi] at h1;rw [zi,zt]
     cases zc:ble a2.tt ls
     . simp only [zc,ac,↓reduceIte];exact zx a2 e zj [] (by simpa using n) l zq ze h1
     . simp only [zc,↓reduceIte];exact zw a2 e zj [] (by simpa using n) l zq (a0h.mp zc) ze h1
   . right;rw [o] at h2;rw [o,z];exact ih (a2::e) (by simpa [a0t,a0s] using n) l ze h2
 intro h;rw [d7]
 by_cases h0:beq ls 0=true
 . simp only [h0,↓reduceIte];exact zn ws [] rfl h
 . simp only [h0,ac,↓reduceIte];have l:ls≠0:=fun he=>h0 (a0e.mpr he)
   cases ws with
   | nil=>cases h
   | cons a u =>
    change a0a (motive:=fun _=>Bool) _ _ (beq a.tt ls)=true;rw [d7]
    by_cases zl:beq a.tt ls=true
    . simp only [zl,↓reduceIte];rw [d6,ad];simp only [i0,e2,d7,ao,ad] at h;rcases h with h1 | h2
      . left;exact zm a [] u [] rfl h1
      . right;have xd:b3 [a]=a.s1:=by change a.s1|||0=a.s1;simp
        have xe:b5 [a]=a.s0:=by change a.s0|||0=a.s0;simp
        have zy:lor 0 a.s1=b3 [a]:=by change 0|||a.s1=a.s1|||0;simp
        have zv:a.tt ∉ u.map J.tt:=(a0u.mp zz).1
        have ze:∀ x ∈ u,x.tt≠ls:=fun x hx he =>
         zv (a0i.mpr ⟨x,hx,he.trans (a0e.mp zl).symm⟩)
        rw [zy] at h2;rw [<- xd,<- xe];exact zu u [a] rfl l ze h2
    . simp only [zl,ac,↓reduceIte];exact zr (a::u) [] rfl l h
abbrev f3 (guard:ℕ) (isOr:Bool) (a b:J):J :=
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
noncomputable abbrev z5 (o m60 e pz:ℕ) (i:ℕ->ℕ->List J->Bool) (ws:List J) (f:Bool) (a b:J) (j k h:List J):Bool :=
 e1 (a0f pz (if f then lor (land a.b b.nc) (land b.b a.nc) else lor (land a.a b.nc) (land b.a a.nc))) fun pz0 =>
  a0a (motive:=fun _=>Bool) false
   (e1 (if f then lor a.lo b.lo else land a.lo b.lo) fun zlo =>
    e1 (if f then lor a.hi b.hi else land a.hi b.hi) fun zhi =>
    e1 (xor zlo zhi) fun zs1 =>
    e1 (lor (lor (b3 j) (b3 k)) (b3 h)) fun l =>
    e1 (lor l zs1) fun n =>
     let tt:=if f then lor a.tt b.tt else land a.tt b.tt
     b8 (a0a (motive:=fun _=>Bool) false (a0a (motive:=fun _=>Bool) false (e1 (land zlo zs1) fun zs0=>e1 (xor zs1 zs0) fun za0=>a0a (motive:=fun _=>Bool) (g6 (shiftRight e 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>d8 k (f0 (e5 h)) fun m=>d8 j m fun r=>i tt pz0 (nw::r)) (g7 (shiftRight e 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>d8 k (f0 (e5 h)) fun m=>d8 j m fun r=>i tt pz0 (nw::r)) f) (a0a (motive:=fun _=>Bool) (j7 tt ws) (j8 o tt ws) f)) (beq n m60))
     (b8 (a0a (motive:=fun _=>Bool) false (e1 (a0f pz0 a.c) fun pza=>a0a (motive:=fun _=>Bool) false (e1 (land zlo zs1) fun zs0=>e1 (xor zs1 zs0) fun za0=>a0a (motive:=fun _=>Bool) false (a0a (motive:=fun _=>Bool) false (a0a (motive:=fun _=>Bool) false (a0a (motive:=fun _=>Bool) (g6 (shiftRight e 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>d8 k (f0 (e5 h)) fun m=>d8 j m fun r=>i tt pza (nw::a::r)) (g7 (shiftRight e 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>d8 k (f0 (e5 h)) fun m=>d8 j m fun r=>i tt pza (nw::a::r)) f) (a0a (motive:=fun _=>Bool) (j7 tt ws) (j8 o tt ws) f)) (D5 m60 zs0 zs1 za0 a j k (e5 h))) (v8 m60 l zs0 za0 a.s0 a.a0)) (beq (land pza e) e)) (beq (lor n a.s1) m60))
     (b8 (a0a (motive:=fun _=>Bool) false (e1 (a0f pz0 b.c) fun pzb=>a0a (motive:=fun _=>Bool) false (e1 (land zlo zs1) fun zs0=>e1 (xor zs1 zs0) fun za0=>a0a (motive:=fun _=>Bool) false (a0a (motive:=fun _=>Bool) false (a0a (motive:=fun _=>Bool) false (a0a (motive:=fun _=>Bool) (g6 (shiftRight e 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>d8 k (f0 (e5 h)) fun m=>d8 j m fun r=>i tt pzb (nw::b::r)) (g7 (shiftRight e 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>d8 k (f0 (e5 h)) fun m=>d8 j m fun r=>i tt pzb (nw::b::r)) f) (a0a (motive:=fun _=>Bool) (j7 tt ws) (j8 o tt ws) f)) (D5 m60 zs0 zs1 za0 b j k (e5 h))) (v8 m60 l zs0 za0 b.s0 b.a0)) (beq (land pzb e) e)) (beq (lor n b.s1) m60))
      (a0a (motive:=fun _=>Bool) false (e1 (land zlo zs1) fun zs0=>a0a (motive:=fun _=>Bool) false (e1 (a0f (a0f pz0 a.c) b.c) fun pzab=>a0a (motive:=fun _=>Bool) false (a0a (motive:=fun _=>Bool) false (e1 (xor zs1 zs0) fun za0=>a0a (motive:=fun _=>Bool) (g6 (shiftRight e 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>d8 k (f0 (e5 h)) fun m=>d8 j m fun r=>i tt pzab (nw::a::b::r)) (g7 (shiftRight e 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>d8 k (f0 (e5 h)) fun m=>d8 j m fun r=>i tt pzab (nw::a::b::r)) f) (a0a (motive:=fun _=>Bool) (j7 tt ws) (j8 o tt ws) f)) (beq (land pzab e) e)) (beq (lor (b5 ws) zs0) m60)) (beq (lor (b5 ws) zs1) m60)))))
   (beq (land pz0 e) e)
noncomputable abbrev z4 (n m60 e pz:ℕ) (i:ℕ->ℕ->List J->Bool) (ws:List J) (f:Bool) (a b:J) (j l h:List J):Bool :=
 e1 (a0f pz (if f then lor (land a.b b.nc) (land b.b a.nc) else lor (land a.a b.nc) (land b.a a.nc))) fun pz0 =>
  a0a (motive:=fun _=>Bool) false
   (e1 (if f then lor a.lo b.lo else land a.lo b.lo) fun zlo =>
    e1 (if f then lor a.hi b.hi else land a.hi b.hi) fun zhi =>
    e1 (xor zlo zhi) fun zs1 =>
    e1 (land zlo zs1) fun zs0 =>
    e1 (lor (lor (lor (b5 j) (b5 l)) (b5 h)) zs0) fun base0 =>
     let tt:=if f then lor a.tt b.tt else land a.tt b.tt
     b8 (e1 (lor (lor (b3 j) (b3 l)) (b3 h)) fun k=>a0a (motive:=fun _=>Bool) false (e1 (xor zs1 zs0) fun za0=>a0a (motive:=fun _=>Bool) false (a0a (motive:=fun _=>Bool) false (a0a (motive:=fun _=>Bool) false (a0a (motive:=fun _=>Bool) (g6 (shiftRight e 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>d8 l (f0 (e5 h)) fun m=>d8 j m fun r=>i tt pz0 (nw::r)) (g7 (shiftRight e 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>d8 l (f0 (e5 h)) fun m=>d8 j m fun r=>i tt pz0 (nw::r)) f) (a0a (motive:=fun _=>Bool) (j7 tt ws) (j8 n tt ws) f)) (N1 m60 zs0 zs1 za0 j l (e5 h))) (b8 (beq (lor k zs0) m60) (beq (lor k za0) m60))) (beq (lor k zs1) m60))
     (b8 (a0a (motive:=fun _=>Bool) false (e1 (a0f pz0 a.c) fun pza=>a0a (motive:=fun _=>Bool) false (a0a (motive:=fun _=>Bool) false (e1 (xor zs1 zs0) fun za0=>a0a (motive:=fun _=>Bool) (g6 (shiftRight e 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>d8 l (f0 (e5 h)) fun m=>d8 j m fun r=>i tt pza (nw::a::r)) (g7 (shiftRight e 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>d8 l (f0 (e5 h)) fun m=>d8 j m fun r=>i tt pza (nw::a::r)) f) (a0a (motive:=fun _=>Bool) (j7 tt ws) (j8 n tt ws) f)) (beq (land pza e) e)) (beq (lor base0 a.s0) m60))
      (a0a (motive:=fun _=>Bool) false (e1 (a0f pz0 b.c) fun pzb=>a0a (motive:=fun _=>Bool) false (a0a (motive:=fun _=>Bool) false (e1 (xor zs1 zs0) fun za0=>a0a (motive:=fun _=>Bool) (g6 (shiftRight e 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>d8 l (f0 (e5 h)) fun m=>d8 j m fun r=>i tt pzb (nw::b::r)) (g7 (shiftRight e 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>d8 l (f0 (e5 h)) fun m=>d8 j m fun r=>i tt pzb (nw::b::r)) f) (a0a (motive:=fun _=>Bool) (j7 tt ws) (j8 n tt ws) f)) (beq (land pzb e) e)) (beq (lor base0 b.s0) m60))))
   (beq (land pz0 e) e)
noncomputable abbrev z6 (p m60 e l sz pz:ℕ) (h:ℕ->ℕ->List J->Bool) (ws:List J) (f:Bool) (a b:J) (n o j:List J):Bool :=
 e1 (a0f pz (if f then lor (land a.b b.nc) (land b.b a.nc) else lor (land a.a b.nc) (land b.a a.nc))) fun pz0 =>
  a0a (motive:=fun _=>Bool) false
   (e1 (if f then lor a.lo b.lo else land a.lo b.lo) fun zlo =>
    e1 (if f then lor a.hi b.hi else land a.hi b.hi) fun zhi =>
    e1 (xor zlo zhi) fun zs1 =>
    e1 (lor (lor (lor (b3 n) (b3 o)) (b3 j)) zs1) fun i =>
     let tt:=if f then lor a.tt b.tt else land a.tt b.tt
     let mkC (k:J->List J->Bool):Bool :=
      a0a (motive:=fun _=>Bool) false (e1 (land zlo zs1) fun zs0=>e1 (xor zs1 zs0) fun za0=>a0a (motive:=fun _=>Bool) (g6 (shiftRight e 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>d8 o (f0 (e5 j)) fun m=>d8 n m fun r=>k nw r) (g7 (shiftRight e 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>d8 o (f0 (e5 j)) fun m=>d8 n m fun r=>k nw r) f) (a0a (motive:=fun _=>Bool) (j7 tt ws) (j8 p tt ws) f)
     b8 (a0a (motive:=fun _=>Bool) false (mkC fun nw r=>h tt pz0 (nw::r)) (beq i m60))
     (b8 (a0a (motive:=fun _=>Bool) false (e1 (a0f pz0 a.c) fun pza=>a0a (motive:=fun _=>Bool) false (mkC fun nw r=>h tt pza (nw::a::r)) (beq (land pza e) e)) (beq (lor i a.s1) m60))
     (b8 (a0a (motive:=fun _=>Bool) false (e1 (a0f pz0 b.c) fun pzb=>a0a (motive:=fun _=>Bool) false (mkC fun nw r=>h tt pzb (nw::b::r)) (beq (land pzb e) e)) (beq (lor i b.s1) m60))
      (e1 (a0f (a0f pz0 a.c) b.c) fun pzab=>a0a (motive:=fun _=>Bool) false (mkC fun nw r=>a0a (motive:=fun _=>Bool) (h tt pzab (nw::a::b::r)) (a0a (motive:=fun _=>Bool) false (h tt pzab (nw::a::b::r)) (q5 m60 (nw::a::b::r))) (beq (a0b (a0b sz)) l)) (beq (land pzab e) e)))))
   (beq (land pz0 e) e)
theorem Xm (o m60 f e sz ls pz:ℕ) (m:ℕ->ℕ->List J->Bool) (ws:List J)
  (zc:a0b sz=e) :
  I2 o m60 f (shiftRight f 5) (b5 ws) ls pz m ws (e5 ws)=true ->
   (i0 o m60 f true e sz ls pz ws ws [] 0).any (fun s=>m s.ls s.pz s.ws)=true:=by
 have y:ble (a0f sz 1) e=true:=a0h.mpr (by change sz - 1 <= e;omega);have x:ble sz e=true:=a0h.mpr (by omega);have v:ble (a0b sz) e=true:=a0h.mpr (by omega);have z1:beq sz e=false:=by cases h:beq sz e with | false=>rfl | true=>have:=a0e.mp h;omega
 have z0:beq (a0b sz) e=true:=a0e.mpr zc;have z:beq (a0b (a0b sz)) e=false:=by cases h:beq (a0b (a0b sz)) e with | false=>rfl | true=>have:=a0e.mp h;omega
 have t:∀ (n:Bool) a b j k i,
   ws=j.reverse++a::(k.reverse++b::i) ->
   h8 ls a.tt b.tt (if n then lor a.tt b.tt else land a.tt b.tt)=true ->
   z5 o m60 f pz m ws n a b j k i=true ->
   (j1 o m60 f true e sz ls pz ws a b a.s1 b.s1 (lor (b3 j) (b3 k)) (g3 j k i) i n).any (fun s=>m s.ls s.pz s.ws)=true:=by
  intro n a b j k i q l h
  cases n <;> (
   simp only [z5,ac,↓reduceIte] at l h;rw [a8] at h;obtain ⟨zd,h⟩:=f7 h;rw [a8,a8,a8,a8,a8,d6,d6,d6,ad,ad,ad] at h;unfold j1
   simp only [ac,↓reduceIte,l,zd,ag,y,x,v,z1,z0,z,
    ah,ai,aj,ak,al,an,
    k5,ao,k0,k3,ad]
   rcases h with h1 | h2 | h3 | h4
   . obtain ⟨hb,h1⟩:=f7 h1;obtain ⟨hf,h1⟩:=f7 h1;simp only [k5] at hb;rw [a8,a8] at h1
     (first | unfold g6 at h1 | unfold g7 at h1)
     simp only [a8,j6,i7] at h1;simp only [hf,ag,ac,↓reduceIte,ao,k0,k3,ad];left;left;left;exact ae.mpr ⟨hb,h1⟩
   . obtain ⟨hb,h2⟩:=f7 h2;simp only [k5] at hb;rw [a8] at h2;obtain ⟨zb,h2⟩:=f7 h2;rw [a8,a8] at h2;obtain ⟨r,h2⟩:=f7 h2;simp only [k5] at r;obtain ⟨p,h2⟩:=f7 h2;obtain ⟨hf,h2⟩:=f7 h2
     (first | unfold g6 at h2 | unfold g7 at h2);simp only [a8,j6,i7] at h2
     simp only [hf,ag,ac,↓reduceIte,ao,k0,k3,ad]
     first
     | (have hd:=y4 m60 (f3 f false a b) a j k (e5 i);simp only [f3,ac,↓reduceIte,i7] at hd;rw [hd] at p)
     | (have hd:=y4 m60 (f3 f true a b) a j k (e5 i);simp only [f3,ac,↓reduceIte,i7] at hd;rw [hd] at p)
     left;left;right;exact ae.mpr ⟨ae.mpr ⟨ae.mpr ⟨zb,hb⟩,r⟩,ae.mpr ⟨p,h2⟩⟩
   . obtain ⟨hb,h3⟩:=f7 h3;simp only [k5] at hb;rw [a8] at h3;obtain ⟨za,h3⟩:=f7 h3;rw [a8,a8] at h3;obtain ⟨r,h3⟩:=f7 h3;simp only [k5] at r;obtain ⟨p,h3⟩:=f7 h3;obtain ⟨hf,h3⟩:=f7 h3
     (first | unfold g6 at h3 | unfold g7 at h3);simp only [a8,j6,i7] at h3
     simp only [hf,ag,ac,↓reduceIte,ao,k0,k3,ad]
     first
     | (have hd:=y4 m60 (f3 f false a b) b j k (e5 i);simp only [f3,ac,↓reduceIte,i7] at hd;rw [hd] at p)
     | (have hd:=y4 m60 (f3 f true a b) b j k (e5 i);simp only [f3,ac,↓reduceIte,i7] at hd;rw [hd] at p)
     left;right;exact ae.mpr ⟨ae.mpr ⟨ae.mpr ⟨za,hb⟩,r⟩,ae.mpr ⟨p,h3⟩⟩
   . obtain ⟨_,h4⟩:=f7 h4;rw [a8] at h4;obtain ⟨z2,h4⟩:=f7 h4;rw [a8] at h4;obtain ⟨u,h4⟩:=f7 h4;obtain ⟨hf,h4⟩:=f7 h4;rw [a8] at h4;(first | unfold g6 at h4 | unfold g7 at h4);simp only [a8,j6,i7] at h4;simp only [hf,ag,ac,↓reduceIte,ao,k0,k3,ad]
     first
     | (have hc:=(M3 (f3 f false a b) a b j k i).symm;simp only [f3,ac,↓reduceIte] at hc;rw [<- q] at hc;rw [hc] at z2)
     | (have hc:=(M3 (f3 f true a b) a b j k i).symm;simp only [f3,ac,↓reduceIte] at hc;rw [<- q] at hc;rw [hc] at z2)
     right;exact ae.mpr ⟨u,ae.mpr ⟨z2,h4⟩⟩)
 unfold I2
 exact V5 o m60 f e sz ls pz m ws _ _
  (fun a b j k i q l h=>t false a b j k i q l (by simpa only [z5,a8,ac,↓reduceIte] using h))
  (fun a b j k i q l h=>t true a b j k i q l (by simpa only [z5,a8,↓reduceIte] using h))
theorem Xl (o m60 f e ls pz:ℕ) (m:ℕ->ℕ->List J->Bool) (ws:List J) :
  I1 o m60 f (shiftRight f 5) ls pz m ws (e5 ws)=true ->
   (i0 o m60 f true e e ls pz ws ws [] 0).any (fun s=>m s.ls s.pz s.ws)=true:=by
 have y:ble (a0f e 1) e=true:=a0h.mpr (by change e - 1 <= e;omega);have x:ble e e=true:=a0h.mpr (le_refl _);have v:ble (a0b e) e=false:=by cases h:ble (a0b e) e with | false=>rfl | true=>have:=a0h.mp h;omega
 have z0:beq e e=true:=a0e.mpr rfl;have z:beq (a0b e) e=false:=by cases h:beq (a0b e) e with | false=>rfl | true=>have:=a0e.mp h;omega
 have q:∀ (n:Bool) a b j k i,
   ws=j.reverse++a::(k.reverse++b::i) ->
   h8 ls a.tt b.tt (if n then lor a.tt b.tt else land a.tt b.tt)=true ->
   z4 o m60 f pz m ws n a b j k i=true ->
   (j1 o m60 f true e e ls pz ws a b a.s1 b.s1 (lor (b3 j) (b3 k)) (g3 j k i) i n).any (fun s=>m s.ls s.pz s.ws)=true:=by
  intro n a b j k i _ l h
  cases n <;> (
   simp only [z4,ac,↓reduceIte] at l h;rw [a8] at h;obtain ⟨za,h⟩:=f7 h;rw [a8,a8,a8,a8,a8,d6,d6,ad,ad] at h;unfold j1
   simp only [ac,↓reduceIte,l,za,ag,y,x,v,z0,z,
    ah,ai,aj,ak,al,an,
    k5,ao,a0q,k0,k3,ad]
   rcases h with h1 | h2 | h3
   . rw [a8] at h1;obtain ⟨hb,h1⟩:=f7 h1;simp only [k5] at hb;rw [a8] at h1;obtain ⟨t,h1⟩:=f7 h1;simp only [k5] at t;obtain ⟨u,h1⟩:=f7 h1;obtain ⟨hf,h1⟩:=f7 h1
     (first | unfold g6 at h1 | unfold g7 at h1);simp only [a8,j6,i7] at h1
     simp only [hf,ag,ac,↓reduceIte,ao,a0q,k0,k3,ad,a1s]
     first
     | (have hd:=M7 m60 (f3 f false a b) j k (e5 i);simp only [f3,ac,↓reduceIte,i7] at hd;rw [hd] at u)
     | (have hd:=M7 m60 (f3 f true a b) j k (e5 i);simp only [f3,ac,↓reduceIte,i7] at hd;rw [hd] at u)
     rw [d6] at t;left;left;exact ae.mpr ⟨ae.mpr ⟨hb,t⟩,ae.mpr ⟨u,h1⟩⟩
   . obtain ⟨p,h2⟩:=f7 h2;rw [a8] at h2;obtain ⟨z2,h2⟩:=f7 h2;obtain ⟨hf,h2⟩:=f7 h2;rw [a8] at h2;(first | unfold g6 at h2 | unfold g7 at h2);simp only [a8,j6,i7] at h2;simp only [hf,ag,ac,↓reduceIte,ao,a0q,k0,k3,ad,a1s]
     first
     | (have hc:=(y6 (f3 f false a b) a j k i).symm;simp only [f3,ac,↓reduceIte] at hc;rw [hc] at p)
     | (have hc:=(y6 (f3 f true a b) a j k i).symm;simp only [f3,ac,↓reduceIte] at hc;rw [hc] at p)
     left;right;exact ae.mpr ⟨z2,ae.mpr ⟨p,h2⟩⟩
   . obtain ⟨p,h3⟩:=f7 h3;rw [a8] at h3;obtain ⟨z1,h3⟩:=f7 h3;obtain ⟨hf,h3⟩:=f7 h3;rw [a8] at h3;(first | unfold g6 at h3 | unfold g7 at h3);simp only [a8,j6,i7] at h3;simp only [hf,ag,ac,↓reduceIte,ao,a0q,k0,k3,ad,a1s]
     first
     | (have hc:=(y6 (f3 f false a b) b j k i).symm;simp only [f3,ac,↓reduceIte] at hc;rw [hc] at p)
     | (have hc:=(y6 (f3 f true a b) b j k i).symm;simp only [f3,ac,↓reduceIte] at hc;rw [hc] at p)
     right;exact ae.mpr ⟨z1,ae.mpr ⟨p,h3⟩⟩)
 unfold I1
 exact V5 o m60 f e e ls pz m ws _ _
  (fun a b j k i r l h=>q false a b j k i r l (by simpa only [z4,a8,ac,↓reduceIte] using h))
  (fun a b j k i r l h=>q true a b j k i r l (by simpa only [z4,a8,↓reduceIte] using h))
theorem Xn (o m60 i e sz ls pz:ℕ) (m:ℕ->ℕ->List J->Bool) (ws:List J)
  (hsz:a0b sz < e) :
  I3 o m60 i (shiftRight i 5) ls pz (beq (a0b (a0b sz)) e) m ws (e5 ws)=true ->
   (i0 o m60 i true e sz ls pz ws ws [] 0).any (fun s=>m s.ls s.pz s.ws)=true:=by
 have v:ble (a0f sz 1) e=true:=a0h.mpr (by change sz - 1 <= e;omega);have u:ble sz e=true:=a0h.mpr (by omega);have t:ble (a0b sz) e=true:=a0h.mpr (by omega);have y:beq sz e=false:=by cases h:beq sz e with | false=>rfl | true=>have:=a0e.mp h;omega
 have x:beq (a0b sz) e=false:=by cases h:beq (a0b sz) e with | false=>rfl | true=>have:=a0e.mp h;omega
 have p:∀ (n:Bool) a b k l f,
   ws=k.reverse++a::(l.reverse++b::f) ->
   h8 ls a.tt b.tt (if n then lor a.tt b.tt else land a.tt b.tt)=true ->
   z6 o m60 i e sz pz m ws n a b k l f=true ->
   (j1 o m60 i true e sz ls pz ws a b a.s1 b.s1 (lor (b3 k) (b3 l)) (g3 k l f) f n).any (fun s=>m s.ls s.pz s.ws)=true:=by
  intro n a b k l f _ j h
  cases n <;> (
   simp only [z6,ac,↓reduceIte] at j h;rw [a8] at h;obtain ⟨z1,h⟩:=f7 h;rw [a8,a8,a8,a8,d6,d6,d6,ad,ad,ad] at h;unfold j1
   simp only [ac,↓reduceIte,j,z1,ag,v,u,t,y,x,
    ah,ai,aj,ak,al,an,
    k5,ao,k0,k3,ad]
   rcases h with h1 | h2 | h3 | h4
   . obtain ⟨hb,h1⟩:=f7 h1;obtain ⟨hf,h1⟩:=f7 h1;simp only [k5] at hb;rw [a8,a8] at h1;(first | unfold g6 at h1 | unfold g7 at h1);simp only [a8,j6,i7] at h1;simp only [hf,ag,ac,↓reduceIte,ao,k0,k3,ad];left;left;left;exact ae.mpr ⟨hb,h1⟩
   . obtain ⟨hb,h2⟩:=f7 h2;simp only [k5] at hb;rw [a8] at h2;obtain ⟨z0,h2⟩:=f7 h2;obtain ⟨hf,h2⟩:=f7 h2;rw [a8,a8] at h2;(first | unfold g6 at h2 | unfold g7 at h2);simp only [a8,j6,i7] at h2;simp only [hf,ag,ac,↓reduceIte,ao,k0,k3,ad];left;left;right;exact ae.mpr ⟨ae.mpr ⟨z0,hb⟩,h2⟩
   . obtain ⟨hb,h3⟩:=f7 h3;simp only [k5] at hb;rw [a8] at h3;obtain ⟨z,h3⟩:=f7 h3;obtain ⟨hf,h3⟩:=f7 h3;rw [a8,a8] at h3;(first | unfold g6 at h3 | unfold g7 at h3);simp only [a8,j6,i7] at h3;simp only [hf,ag,ac,↓reduceIte,ao,k0,k3,ad];left;right;exact ae.mpr ⟨ae.mpr ⟨z,hb⟩,h3⟩
   . rw [a8] at h4;obtain ⟨r,h4⟩:=f7 h4;obtain ⟨hf,h4⟩:=f7 h4;rw [a8,a8] at h4;(first | unfold g6 at h4 | unfold g7 at h4);simp only [a8,j6,i7] at h4;simp only [hf,ag,ac,↓reduceIte,ao,k0,k3,ad];right;rw [af];refine ⟨r,?_⟩
     cases hc:beq (a0b (a0b sz)) e
     . simp only [hc,ac,↓reduceIte] at h4 ⊢;exact h4
     . simp only [hc,↓reduceIte] at h4 ⊢;obtain ⟨z2,h4⟩:=f7 h4;exact ae.mpr ⟨z2,h4⟩)
 unfold I3
 exact V5 o m60 i e sz ls pz m ws _ _
  (fun a b k l f q j h=>p false a b k l f q j (by simpa only [z6,a8,ac,↓reduceIte] using h))
  (fun a b k l f q j h=>p true a b k l f q j (by simpa only [z6,a8,↓reduceIte] using h))
theorem Wz (i target m m60 f k2:ℕ) (p:Bool×g8) :
  i8 i target m m60 f (a0b (a0b (a0b k2))) p.1 p.2.ls p.2.pz p.2.ws=true ->
   (t8 target p.2.ws||(m5 i m60 f (a0b (a0b k2)) p).any
    (fun q=>i8 i target m m60 f (a0b (a0b k2)) q.1 q.2.ls q.2.pz q.2.ws))=true:=by
 cases s:p.1
 . unfold i8 m5;simp only [s,ac,↓reduceIte,ah,ak,M9];unfold O1;simp only [a8,d6,O3,l9,ad];intro h;rcases h with hg | e
   . exact a0d hg
   . right;obtain ⟨r,e⟩:=f7 e;obtain ⟨o,e⟩:=f7 e;simp only [o,↓reduceIte,a10,a11]
     cases n:beq (f9 p.2.ws) (a0b (a0b (a0b (a0b k2))))
     . rw [n] at e
       have x:f9 p.2.ws <= a0b (a0b (a0b k2)):=by
        have h1:=a0h.mp r
        have hne:f9 p.2.ws≠a0b (a0b (a0b (a0b k2))):=fun he=>by
         rw [a0e.mpr he] at n;cases n
        omega
       rw [Du i m60 f (a0b (a0b (a0b k2))) (f9 p.2.ws) p.2.ls p.2.pz _ p.2.ws x] at e;exact e
     . rw [n] at e;rw [a0e.mp n];rw [N0 i m60 f (a0b (a0b (a0b k2))) p.2.ls p.2.pz _ p.2.ws] at e;exact e
 . unfold i8 m5;simp only [s,↓reduceIte,ag,al,M9];unfold O4;simp only [a8,d6,O3,El,l9,ad];intro h;rcases h with hg | e
   . exact a0d hg
   . right;obtain ⟨r,e⟩:=f7 e;have hle_all:f9 p.2.ws <= a0b (a0b (a0b (a0b k2))):=a0h.mp r
     cases j:beq (f9 p.2.ws) (a0b (a0b (a0b (a0b k2))))
     . rw [j] at e;simp only [j,↓reduceIte,ac,ao,a10,a11,ad]
       have hneT:f9 p.2.ws≠a0b (a0b (a0b (a0b k2))):=fun he=>by
        rw [a0e.mpr he] at j;cases j
       cases l:beq (f9 p.2.ws) (a0b (a0b (a0b k2)))
       . rw [l] at e
         have hne0:f9 p.2.ws≠a0b (a0b (a0b k2)):=fun he=>by
          rw [a0e.mpr he] at l;cases l
         cases k:beq (a0b (f9 p.2.ws)) (a0b (a0b (a0b k2)))
         . rw [k] at e;rw [ad] at e
           have hne1:a0b (f9 p.2.ws)≠a0b (a0b (a0b k2)):=fun he=>by
            rw [a0e.mpr he] at k;cases k
           have v:a0b (f9 p.2.ws) < a0b (a0b (a0b k2)):=by omega
           rcases e with hb | hu
           . left;exact Xn i m60 f (a0b (a0b (a0b k2))) (f9 p.2.ws) p.2.ls p.2.pz _ p.2.ws v hb
           . right;exact V6 i m60 f (b7 false p.2.ws) (a0b (a0b (a0b k2))) (f9 p.2.ws) p.2.ls p.2.pz true _ p.2.ws (by omega) (a0h.mpr (by omega)).symm p.2.ws [] hu
         . rw [k] at e;rw [ad] at e;have t:a0b (f9 p.2.ws)=a0b (a0b (a0b k2)):=a0e.mp k;rcases e with hb | hu
           . left;exact Xm i m60 f (a0b (a0b (a0b k2))) (f9 p.2.ws) p.2.ls p.2.pz _ p.2.ws t (by simpa [l9] using hb)
           . right;exact V6 i m60 f (b7 false p.2.ws) (a0b (a0b (a0b k2))) (f9 p.2.ws) p.2.ls p.2.pz true _ p.2.ws (by omega) (a0h.mpr (by omega)).symm p.2.ws [] hu
       . rw [l] at e;rw [ad] at e;have u:f9 p.2.ws=a0b (a0b (a0b k2)):=a0e.mp l;rcases e with hb | hu
         . left;rw [u];exact Xl i m60 f (a0b (a0b (a0b k2))) p.2.ls p.2.pz _ p.2.ws hb
         . right
           have z:false=ble (a0b (f9 p.2.ws)) (a0b (a0b (a0b k2))):=by
            cases y:ble (a0b (f9 p.2.ws)) (a0b (a0b (a0b k2))) with
            | false=>rfl
            | true=>have:=a0h.mp y;omega
           exact V6 i m60 f (b7 false p.2.ws) (a0b (a0b (a0b k2))) (f9 p.2.ws) p.2.ls p.2.pz false _ p.2.ws (by omega) z p.2.ws [] hu
     . rw [j] at e;obtain ⟨o,e⟩:=f7 e;simp only [j,o,↓reduceIte,a10,a11];rw [a0e.mp j];rw [N0 i m60 f (a0b (a0b (a0b k2))) p.2.ls p.2.pz _ p.2.ws] at e;exact e
theorem G6 (f target i m60 e k2:ℕ) (ps:List (Bool×g8))
  (k:ps.all (fun p=>!t8 target p.2.ws)=true)
  (j:(ps.flatMap (m5 f m60 e (a0b (a0b k2)))).all
   (fun q=>!i8 f target i m60 e (a0b (a0b k2)) q.1 q.2.ls q.2.pz q.2.ws)=true) :
  ps.all (fun p=>!i8 f target i m60 e (a0b (a0b (a0b k2))) p.1 p.2.ls p.2.pz p.2.ws)=true:=by
 rw [a08] at k j ⊢;intro p hp;have hg:t8 target p.2.ws=false:=by simpa using k p hp
 rw [a06]
 cases h:i8 f target i m60 e (a0b (a0b (a0b k2))) p.1 p.2.ls p.2.pz p.2.ws
 . rfl
 . exfalso;have l:=Wz f target i m60 e k2 p h;rw [hg,al,a0w] at l;obtain ⟨q,hq,m⟩:=l;have hm:q ∈ ps.flatMap (m5 f m60 e (a0b (a0b k2))):=a2c.mpr ⟨p,hp,hq⟩;have:=j q hm;simp [m] at this
theorem M4 (h target f m60 e k2:ℕ) (rs:List g8)
  (j:rs.all (fun s=>!t8 target s.ws)=true)
  (i:(rs.flatMap (fun s=>m5 h m60 e (a0b (a0b k2)) (true,s))).all
   (fun q=>!i8 h target f m60 e (a0b (a0b k2)) q.1 q.2.ls q.2.pz q.2.ws)=true) :
  rs.all (fun s=>!i8 h target f m60 e (a0b (a0b (a0b k2))) true s.ls s.pz s.ws)=true:=by
 have h1:=G6 h target f m60 e k2 (rs.map (fun s=>(true,s)))
  (by simpa [List.all_map,Function.comp] using j)
  (by simpa [List.flatMap_map,Function.comp] using i)
 simpa [List.all_map,Function.comp] using h1
def e9 (ws:List J):ℕ :=
 a0z (motive:=fun _=>ℕ) 0 (fun x _ ih=>Nat.add x.c ih) ws
def u4 (m60 e f k:ℕ) (l:List J):Bool :=
 !l.isEmpty&&ble l.length (k+1) &&
 beq (land (a0f f (e9 l)) e) e &&
 beq (b7 (!beq l.length (k+1)) l) m60 &&
 (if beq l.length k then q5 m60 l else true)
end FastEval
section Soundness
def H6 (x L:ℕ) (P:ℕ->Prop):Prop :=
 x < 64^L/\∀ l < L,b6 x l <= 1/\(b6 x l=1->P l)
structure d5 (M:ℕ) (pairs:List (ℕ×ℕ)) (lanes:List (ℕ×ℕ)) (w:J):Prop where
 sub:w.tt&&&M=w.tt
 hlo:w.lo=q9 pairs w.tt
 hhi:w.hi=q8 pairs w.tt
 hs1:w.s1=w.lo^^^w.hi
 hs0:w.s0=w.lo&&&w.s1
 ha0:w.a0=w.s1^^^w.s0
 ha:H6 w.a lanes.length (fun l=>w.tt&&&(lanes.getD l (0,0)).1=0)
 hb:H6 w.b lanes.length (fun l=>w.tt&&&(lanes.getD l (0,0)).1=(lanes.getD l (0,0)).1)
 hc:w.c=w.a|||w.b
 hnc:w.nc=m2 lanes.length^^^w.c
lemma p8 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:J}
  (hw:d5 M pairs lanes w) :
  H6 w.c lanes.length (fun l=>f1 (lanes.getD l (0,0)).1 w.tt=true):=by
 refine ⟨hw.hc ▸ r7 hw.ha.1 hw.hb.1,fun l hl=>?_⟩;rw [hw.hc,q1];have ⟨i,h⟩:=hw.ha.2 l hl;have ⟨f,e⟩:=hw.hb.2 l hl;obtain ⟨h1,h2⟩:=W9 i f;refine ⟨h1,fun he=>(t6 _ _).mpr ?_⟩;rcases h2 he with ha | hb
 . exact a0d (h ha)
 . exact a0c (e hb)
lemma l7 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:J}
  (hw:d5 M pairs lanes w) (r:ℕ) :
  w.s0.testBit r=if h:r < pairs.length then (w.tt.testBit pairs[r].1&&!w.tt.testBit pairs[r].2) else false:=by
 rw [hw.hs0,hw.hs1,hw.hlo,hw.hhi,ap,a0p,q0,p9]
 split_ifs with hr
 . cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
 . rfl
lemma l8 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:J}
  (hw:d5 M pairs lanes w) (r:ℕ) :
  w.s1.testBit r=if h:r < pairs.length then (w.tt.testBit pairs[r].1 != w.tt.testBit pairs[r].2) else false:=by
 rw [hw.hs1,hw.hlo,hw.hhi,a0p,q0,p9]
 split_ifs with hr
 . cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
 . rfl
lemma u7 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:J}
  (hw:d5 M pairs lanes w) (r:ℕ) :
  w.a0.testBit r=if h:r < pairs.length then (!w.tt.testBit pairs[r].1&&w.tt.testBit pairs[r].2) else false:=by
 rw [hw.ha0,hw.hs0,hw.hs1,hw.hlo,hw.hhi,a0p,ap,a0p,q0,p9]
 split_ifs with hr
 . cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
 . rfl
lemma Vu {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:J}
  (hw:d5 M pairs lanes w):w.s0|||w.a0=w.s1:=by
 rw [hw.ha0,hw.hs0];apply ar;intro r;simp only [aq,a0p,ap]
 cases w.lo.testBit r <;> cases w.s1.testBit r <;> rfl
lemma Ya {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {a b:J}
  (ha:d5 M pairs lanes a) (hb:d5 M pairs lanes b) :
  let tt:=a.tt&&&b.tt
  let lo:=a.lo&&&b.lo
  let hi:=a.hi&&&b.hi
  let s1:=lo^^^hi
  let s0:=lo&&&s1
  let a0:=s1^^^s0
  let xa:=a.a|||b.a
  let xb:=a.b&&&b.b
  let xc:=xa|||xb
  d5 M pairs lanes ⟨tt,lo,hi,s0,s1,a0,xa,xb,xc,m2 lanes.length^^^xc⟩:=by
 refine ⟨?_,?_,?_,rfl,rfl,rfl,?_,?_,rfl,rfl⟩
 . rw [r3,ha.sub,hb.sub]
 . rw [ha.hlo,hb.hlo,Xw]
 . rw [ha.hhi,hb.hhi,Xu]
 . refine ⟨r7 ha.ha.1 hb.ha.1,fun l hl=>?_⟩;rw [q1];have ⟨u1,uP⟩:=ha.ha.2 l hl;have ⟨v1,vP⟩:=hb.ha.2 l hl;obtain ⟨h1,h2⟩:=W9 u1 v1;refine ⟨h1,fun he=>?_⟩;dsimp only;rw [r3];rcases h2 he with h | h
   . rw [uP h,Nat.zero_and]
   . rw [vP h,Nat.and_zero]
 . refine ⟨t5 ha.hb.1,fun l hl=>?_⟩;rw [u8];have ⟨u1,uP⟩:=ha.hb.2 l hl;have ⟨v1,vP⟩:=hb.hb.2 l hl;obtain ⟨h1,h2⟩:=O2 u1 v1;refine ⟨h1,fun he=>?_⟩;dsimp only;rw [r3,uP (h2 he).1,vP (h2 he).2,a07]
lemma Yx {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {a b:J}
  (ha:d5 M pairs lanes a) (hb:d5 M pairs lanes b) :
  let tt:=a.tt|||b.tt
  let lo:=a.lo|||b.lo
  let hi:=a.hi|||b.hi
  let s1:=lo^^^hi
  let s0:=lo&&&s1
  let a0:=s1^^^s0
  let xa:=a.a&&&b.a
  let xb:=a.b|||b.b
  let xc:=xa|||xb
  d5 M pairs lanes ⟨tt,lo,hi,s0,s1,a0,xa,xb,xc,m2 lanes.length^^^xc⟩:=by
 refine ⟨?_,?_,?_,rfl,rfl,rfl,?_,?_,rfl,rfl⟩
 . rw [r8,ha.sub,hb.sub]
 . rw [ha.hlo,hb.hlo,Yv]
 . rw [ha.hhi,hb.hhi,Yc]
 . refine ⟨t5 ha.ha.1,fun l hl=>?_⟩;rw [u8];have ⟨u1,uP⟩:=ha.ha.2 l hl;have ⟨v1,vP⟩:=hb.ha.2 l hl;obtain ⟨h1,h2⟩:=O2 u1 v1;refine ⟨h1,fun he=>?_⟩;dsimp only;rw [r8,uP (h2 he).1,vP (h2 he).2];rfl
 . refine ⟨r7 ha.hb.1 hb.hb.1,fun l hl=>?_⟩;rw [q1];have ⟨u1,uP⟩:=ha.hb.2 l hl;have ⟨v1,vP⟩:=hb.hb.2 l hl;obtain ⟨h1,h2⟩:=W9 u1 v1;refine ⟨h1,fun he=>?_⟩;dsimp only;rw [r8];rcases h2 he with h | h
   . rw [uP h,a0o,y8 (by rw [a03,a07])]
   . rw [vP h,y8 (by rw [a03,a07])]
lemma Yb {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {a:J}
  (j:∀ pq ∈ pairs,M.testBit pq.1=true/\M.testBit pq.2=true)
  (e:∀ p ∈ lanes,p.1&&&M=p.1)
  (ha:d5 M pairs lanes a) :
  let m60:=2^pairs.length - 1
  let lo:=m60^^^a.lo
  let hi:=m60^^^a.hi
  d5 M pairs lanes ⟨M^^^a.tt,lo,hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 . apply ar;intro r;have i:=congrArg (fun n=>n.testBit r) ha.sub;simp only [ap,a0p] at i ⊢;revert i;cases M.testBit r <;> cases a.tt.testBit r <;> simp
 . rw [ha.hlo,Xx (fun pq h=>(j pq h).1)]
 . rw [ha.hhi,Xv (fun pq h=>(j pq h).2)]
 . rw [ha.hs1];apply ar;intro r;simp only [a0p]
   cases (2^pairs.length - 1).testBit r <;> cases a.lo.testBit r <;> cases a.hi.testBit r <;> rfl
 . rw [ha.ha0,ha.hs0,ha.hs1,ha.hlo,ha.hhi];apply ar;intro r;simp only [ap,a0p,au,q0,p9]
   by_cases hr:r < pairs.length
   . simp only [hr,↓reduceDIte,decide_true]
     cases a.tt.testBit pairs[r].1 <;> cases a.tt.testBit pairs[r].2 <;> rfl
   . simp [hr]
 . rw [ha.ha0];apply ar;intro r;simp only [a0p]
   cases a.s1.testBit r <;> cases a.s0.testBit r <;> rfl
 . refine ⟨ha.hb.1,fun l hl=>?_⟩;obtain ⟨h1,hP⟩:=ha.hb.2 l hl;refine ⟨h1,fun he=>?_⟩
   have f:lanes.getD l (0,0) ∈ lanes:=by
    rw [a05,a1g hl];exact a01 hl
   dsimp only;rw [H1 (e _ f),hP he,Nat.xor_self]
 . refine ⟨ha.ha.1,fun l hl=>?_⟩;obtain ⟨h1,hP⟩:=ha.ha.2 l hl;refine ⟨h1,fun he=>?_⟩
   have f:lanes.getD l (0,0) ∈ lanes:=by
    rw [a05,a1g hl];exact a01 hl
   dsimp only;rw [H1 (e _ f),hP he,Nat.xor_zero]
 . rw [ha.hc,a0o]
 . exact ha.hnc
lemma Wj {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {a b:J} {pz:ℕ}
  (z:∀ p ∈ lanes,p.1≠0)
  (ha:d5 M pairs lanes a) (hb:d5 M pairs lanes b)
  (m:pz < 64^lanes.length)
  (f:∀ l < lanes.length,32 <= b6 pz l)
  (u:∀ l < lanes.length,b6 pz l <= 62)
  (q:Bool) :
  (if q then a0f pz (lor (land a.b b.nc) (land b.b a.nc))
   else a0f pz (lor (land a.a b.nc) (land b.a a.nc))) =
  (pz+(a.c&&&b.c)) - ((if q then a.a&&&b.a else a.a|||b.a)|||(if q then a.b|||b.b else a.b&&&b.b)):=by
 have n:∀ (w:J),d5 M pairs lanes w->∀ l < lanes.length,¬(b6 w.a l=1/\b6 w.b l=1):=by
  intro w hw l hl ⟨h1,h2⟩
  have z0:lanes.getD l (0,0) ∈ lanes:=by
   rw [a05,a1g hl];exact a01 hl
  have h0:=(hw.ha.2 l hl).2 h1;have hM:=(hw.hb.2 l hl).2 h2;exact z _ z0 (hM.symm.trans h0)
 have hnc_lt_a:a.nc < 64^lanes.length:=ha.hnc ▸ Dx (Do _) (p8 ha).1;have hnc_lt_b:b.nc < 64^lanes.length:=hb.hnc ▸ Dx (Do _) (p8 hb).1;have v:a.c < 64^lanes.length:=(p8 ha).1;have hbc_lt:b.c < 64^lanes.length:=(p8 hb).1
 have j:=U0 lanes.length pz (a.c&&&b.c) m (t5 v) (fun l hl=>by
  rw [u8];have:=u l hl;have:=((p8 ha).2 l hl).1;have:=((p8 hb).2 l hl).1;have:=(O2 (by omega:b6 a.c l <= 1) (by omega:b6 b.c l <= 1)).1;omega)
 cases q <;> simp only [↓reduceIte,ac,i2,h7]
 . set d:=(a.a&&&b.nc)|||(b.a&&&a.nc)
   set zc:=(a.a|||b.a)|||(a.b&&&b.b)
   have o:d < 64^lanes.length:=r7 (t5 ha.ha.1) (t5 hb.ha.1);have k:zc < 64^lanes.length:=r7 (r7 ha.ha.1 hb.ha.1) (t5 ha.hb.1)
   have e:∀ l < lanes.length,b6 d l <= 1/\b6 d l+b6 (a.c&&&b.c) l=b6 zc l:=by
    intro l hl;have h1:=(ha.ha.2 l hl).1;have h2:=(ha.hb.2 l hl).1;have h3:=(hb.ha.2 l hl).1;have h4:=(hb.hb.2 l hl).1;have h5:=n a ha l hl;have h6:=n b hb l hl;have t:=Vw h1 h2 h3 h4 h5 h6
    have s:b6 a.nc l=1^^^(b6 a.a l|||b6 a.b l):=by
     rw [ha.hnc,ha.hc,N7,M2 _ _ hl,q1]
    have r:b6 b.nc l=1^^^(b6 b.a l|||b6 b.b l):=by
     rw [hb.hnc,hb.hc,N7,M2 _ _ hl,q1]
    have y:b6 a.c l=b6 a.a l|||b6 a.b l:=by rw [ha.hc,q1]
    have x:b6 b.c l=b6 b.a l|||b6 b.b l:=by rw [hb.hc,q1]
    simpa [d,zc,q1,u8,s,r,y,x] using t
   have i:=k9 lanes.length pz d m o (fun l hl=>by
    have:=f l hl;have:=(e l hl).1;omega)
   have h:=k9 lanes.length (pz+(a.c&&&b.c)) zc j.1 k (fun l hl=>by
    rw [j.2 l hl];have:=f l hl;have:=(e l hl).1;have:=(e l hl).2;omega)
   exact Dh lanes.length _ _ i.1 h.1 (fun l hl=>by
    change b6 (pz - d) l=b6 (pz+(a.c&&&b.c) - zc) l;rw [i.2 l hl,h.2 l hl,j.2 l hl];have:=f l hl;have:=(e l hl).1;have:=(e l hl).2;omega)
 . set d:=(a.b&&&b.nc)|||(b.b&&&a.nc)
   set zc:=(a.a&&&b.a)|||(a.b|||b.b)
   have o:d < 64^lanes.length:=r7 (t5 ha.hb.1) (t5 hb.hb.1);have k:zc < 64^lanes.length:=r7 (t5 ha.ha.1) (r7 ha.hb.1 hb.hb.1)
   have e:∀ l < lanes.length,b6 d l <= 1/\b6 d l+b6 (a.c&&&b.c) l=b6 zc l:=by
    intro l hl;have h1:=(ha.ha.2 l hl).1;have h2:=(ha.hb.2 l hl).1;have h3:=(hb.ha.2 l hl).1;have h4:=(hb.hb.2 l hl).1;have h5:=n a ha l hl;have h6:=n b hb l hl;have t:=Wd h1 h2 h3 h4 h5 h6
    have s:b6 a.nc l=1^^^(b6 a.a l|||b6 a.b l):=by
     rw [ha.hnc,ha.hc,N7,M2 _ _ hl,q1]
    have r:b6 b.nc l=1^^^(b6 b.a l|||b6 b.b l):=by
     rw [hb.hnc,hb.hc,N7,M2 _ _ hl,q1]
    have y:b6 a.c l=b6 a.a l|||b6 a.b l:=by rw [ha.hc,q1]
    have x:b6 b.c l=b6 b.a l|||b6 b.b l:=by rw [hb.hc,q1]
    simpa [d,zc,q1,u8,s,r,y,x] using t
   have i:=k9 lanes.length pz d m o (fun l hl=>by
    have:=f l hl;have:=(e l hl).1;omega)
   have h:=k9 lanes.length (pz+(a.c&&&b.c)) zc j.1 k (fun l hl=>by
    rw [j.2 l hl];have:=f l hl;have:=(e l hl).1;have:=(e l hl).2;omega)
   exact Dh lanes.length _ _ i.1 h.1 (fun l hl=>by
    change b6 (pz - d) l=b6 (pz+(a.c&&&b.c) - zc) l;rw [i.2 l hl,h.2 l hl,j.2 l hl];have:=f l hl;have:=(e l hl).1;have:=(e l hl).2;omega)
lemma Uc {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {a b:J}
  (ha:d5 M pairs lanes a) (hb:d5 M pairs lanes b) (e:Bool) :
  ∀ l < lanes.length,
   let za:=if e then a.a&&&b.a else a.a|||b.a
   let zb:=if e then a.b|||b.b else a.b&&&b.b
   let zc:=za|||zb
   b6 (a.c&&&b.c) l <= b6 zc l:=by
 intro l hl;have h1:=(ha.ha.2 l hl).1;have h2:=(ha.hb.2 l hl).1;have h3:=(hb.ha.2 l hl).1;have h4:=(hb.hb.2 l hl).1;rw [ha.hc,hb.hc]
 cases e <;> simp only [↓reduceIte,ac,u8,q1]
 . exact Ur h1 h2 h3 h4
 . exact Vb h1 h2 h3 h4
lemma Xr (M p q a b z:ℕ) (hz:z ∈ e7 M a b)
  (hd:z.testBit p≠z.testBit q) :
  a.testBit p≠a.testBit q\/b.testBit p≠b.testBit q:=by
 simp only [e7,a0k,a0g,a0m] at hz
 rcases hz.1 with rfl | rfl <;> revert hd <;>
  simp only [ap,aq] <;>
  cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp
lemma Xz (M p q:ℕ) (hp:M.testBit p=true) (hq:M.testBit q=true)
  (a z:ℕ) (hz:z ∈ f2 M a) (hd:z.testBit p≠z.testBit q) :
  a.testBit p≠a.testBit q:=by
 simp only [f2,a0k,a0m] at hz;rcases hz with ⟨rfl,_⟩;revert hd;simp only [a0p,hp,hq]
 cases a.testBit p <;> cases a.testBit q <;> simp
lemma E0 (M p q a b z:ℕ) (hz:z ∈ e7 M a b)
  (hd:z.testBit p=true/\z.testBit q=false) :
  (a.testBit p=true/\a.testBit q=false)\/(b.testBit p=true/\b.testBit q=false):=by
 simp only [e7,a0k,a0g,a0m] at hz
 rcases hz.1 with rfl | rfl <;> revert hd <;>
  simp only [ap,aq] <;>
  cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp
lemma Xg (M p q a b z:ℕ) (hz:z ∈ e7 M a b)
  (hd:z.testBit p=false/\z.testBit q=true) :
  (a.testBit p=false/\a.testBit q=true)\/(b.testBit p=false/\b.testBit q=true):=by
 simp only [e7,a0k,a0g,a0m] at hz
 rcases hz.1 with rfl | rfl <;> revert hd <;>
  simp only [ap,aq] <;>
  cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp
lemma D4 {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  {nu:ℕ} {zs:List ℕ} {ws:List J} (i:∀ w ∈ ws,d5 M pairs lanes w)
  (h:i1 (e7 M) (f2 M) target nu zs (ws.map J.tt).toFinset) :
  b7 true ws=2^pairs.length - 1:=by
 apply ar;intro r;rw [l3,au]
 by_cases hr:r < pairs.length
 . simp only [hr,decide_true,a0w];have e:=hp _ (a01 hr);have j:target.testBit pairs[r].1≠target.testBit pairs[r].2:=by simp [e.2.1,e.2.2.2]
   obtain ⟨t,ht,hd⟩:=Tu (fun w=>w.testBit pairs[r].1≠w.testBit pairs[r].2)
    j (Xr M pairs[r].1 pairs[r].2) (Xz M pairs[r].1 pairs[r].2 e.1 e.2.2.1) h
   obtain ⟨w,hw,rfl⟩:=a0i.mp (a0j.mp ht);refine ⟨w,hw,?_⟩;change w.s1.testBit r=true;rw [l8 (i w hw)];simp [hr,hd]
 . simp only [hr,decide_false]
   cases h1:ws.any (fun w=>(e2 true w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,hw,f⟩:=a0w.mp h1;change w.s1.testBit r=true at f;rw [l8 (i w hw)] at f;simp [hr] at f
lemma U5 {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  {zs:List ℕ} {ws:List J} (f:∀ w ∈ ws,d5 M pairs lanes w)
  (h:i1 (e7 M) (f2 M) target 0 zs (ws.map J.tt).toFinset) :
  b7 false ws=2^pairs.length - 1:=by
 apply ar;intro r;rw [l3,au]
 by_cases hr:r < pairs.length
 . simp only [hr,decide_true,a0w];have i:=hp _ (a01 hr);have j:target.testBit pairs[r].1=true/\target.testBit pairs[r].2=false:=⟨i.2.1,i.2.2.2⟩
   obtain ⟨t,ht,hd⟩:=Tv (fun w=>w.testBit pairs[r].1=true/\w.testBit pairs[r].2=false)
    j (E0 M pairs[r].1 pairs[r].2) h
   obtain ⟨w,hw,rfl⟩:=a0i.mp (a0j.mp ht);refine ⟨w,hw,?_⟩;change w.s0.testBit r=true;rw [l7 (f w hw)];simp [hr,hd.1,hd.2]
 . simp only [hr,decide_false]
   cases h1:ws.any (fun w=>(e2 false w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,hw,e⟩:=a0w.mp h1;change w.s0.testBit r=true at e;rw [l7 (f w hw)] at e;simp [hr] at e
lemma B2 {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  {k nu:ℕ} {zs:List ℕ} {ws:List J} (m:(ws.map J.tt).Nodup)
  (j:∀ w ∈ ws,d5 M pairs lanes w)
  (h:i1 (e7 M) (f2 M) target nu zs (ws.map J.tt).toFinset)
  (hle:zs.length <= k) (hc:ws.length=k+1) :
  b7 false ws=2^pairs.length - 1:=by
 have e:=m8 h;rw [a00 m,a02,hc] at e;have i:zs.length=k:=by omega
 apply ar;intro r;rw [l3,au]
 by_cases hr:r < pairs.length
 . simp only [hr,decide_true,a0w];have l:=hp _ (a01 hr);have n:target.testBit pairs[r].1=true/\target.testBit pairs[r].2=false:=⟨l.2.1,l.2.2.2⟩
   obtain ⟨t,ht,hd⟩:=U4 (fun w=>w.testBit pairs[r].1=true/\w.testBit pairs[r].2=false)
    n (E0 M pairs[r].1 pairs[r].2) h (by rw [a00 m,a02,hc,i])
   obtain ⟨w,hw,rfl⟩:=a0i.mp (a0j.mp ht);refine ⟨w,hw,?_⟩;change w.s0.testBit r=true;rw [l7 (j w hw)];simp [hr,hd.1,hd.2]
 . simp only [hr,decide_false]
   cases h1:ws.any (fun w=>(e2 false w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,hw,f⟩:=a0w.mp h1;change w.s0.testBit r=true at f;rw [l7 (j w hw)] at f;simp [hr] at f
theorem T7 {M target:ℕ} {pairs:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false) :
  ∀ (zs:List ℕ) (nu:ℕ) (s:Finset ℕ),i1 (e7 M) (f2 M) target nu zs s->s.card=zs.length ->
  ∃ R S:Finset ℕ,R ⊆ s/\S ⊆ s/\Disjoint R S /\
   ∀ r (hr:r < pairs.length),
    (∃ w ∈ R,w.testBit pairs[r].1=true/\w.testBit pairs[r].2=false) \/
    (∃ w ∈ S,w.testBit pairs[r].1=false/\w.testBit pairs[r].2=true):=by
 intro zs;induction zs with
 | nil=>intro nu s h hc;change s={target} at h;simp [h] at hc
 | cons z zs ih =>
  intro nu s zj hc
  rcases zj with ⟨s',⟨⟨A,e,⟨a,b,zl,rfl,hz⟩,y,hs,rfl⟩,t⟩ |
            ⟨_,⟨A,e,⟨a,rfl,hz⟩,y,hs,rfl⟩,t⟩⟩
  . have q:z ∉ e:=fun hm=>y (hs ▸ a0v _ hm);have l:=m8 t;rw [a0n q] at l;have hs':s=insert a (insert b e):=by rw [hs];ext x;simp
    by_cases m:a ∈ e\/b ∈ e
    . have hrc:e.card >= zs.length:=by
       rw [hs'] at hc;simp only [a0r] at hc;rcases m with ha' | hb'
       . rw [a21,a2a ha'] at hc;have:=a1o b e;omega
       . rw [a2a hb'] at hc;have:=a1o a e;omega
      have k:(insert z e).card=zs.length+1:=by
       rw [a0n q];omega
      refine ⟨s,∅,a16 _,a2t _,a2u _,fun r hr=>?_⟩;have o:=hp _ (a01 hr)
      obtain ⟨w,hw,hd⟩:=U4 (fun w=>w.testBit pairs[r].1=true/\w.testBit pairs[r].2=false)
       ⟨o.2.1,o.2.2.2⟩ (E0 M pairs[r].1 pairs[r].2) t k
      rcases a0g.mp hw with rfl | hw'
      . rcases E0 M pairs[r].1 pairs[r].2 a b w hz hd with h1 | h2
        . exact a0d ⟨a,hs' ▸ by simp,h1⟩
        . exact a0d ⟨b,hs' ▸ by simp,h2⟩
      . exact a0d ⟨w,hs' ▸ by simp [hw'],hd⟩
    . push Not at m;obtain ⟨j,p⟩:=m
      have zk:s.card=e.card+2:=by
       rw [hs',a0n (by simp [zl,j]),a0n p]
      have k:(insert z e).card=zs.length:=by
       rw [a0n q];simp only [a0r] at hc;omega
      obtain ⟨R',S',hR',hS',n,z0⟩:=ih nu (insert z e) t k
      have zh:R'.erase z ⊆ e:=fun u hu =>
       (a0g.mp (hR' (a1w.mp hu).2)).resolve_left (a1w.mp hu).1
      have zg:S'.erase z ⊆ e:=fun u hu =>
       (a0g.mp (hS' (a1w.mp hu).2)).resolve_left (a1w.mp hu).1
      by_cases zb:z ∈ R'
      . have za:z ∉ S':=a1q.mp n zb;have f:S' ⊆ e:=fun u hu=>(a0g.mp (hS' hu)).resolve_left (fun he=>za (he ▸ hu))
        refine ⟨insert a (insert b (R'.erase z)),S',
         hs' ▸ a1h a (a1h b zh),
         f.trans (fun u hu=>hs' ▸ by simp [hu]),?_,fun r hr=>?_⟩
        . rw [a1q];intro u hu zc;rcases a0g.mp hu with rfl | zf
          . exact j (f zc)
          . rcases a0g.mp zf with rfl | ze
            . exact p (f zc)
            . exact a1q.mp n (a1w.mp ze).2 zc
        . rcases z0 r hr with ⟨w,hw,z2⟩ | ⟨w,hw,z1⟩
          . by_cases v:w=z
            . subst v;rcases E0 M pairs[r].1 pairs[r].2 a b w hz z2 with h1 | h2
              . exact a0d ⟨a,by simp,h1⟩
              . exact a0d ⟨b,by simp,h2⟩
            . exact a0d ⟨w,by simp [v,hw],z2⟩
          . exact a0c ⟨w,hw,z1⟩
      . by_cases za:z ∈ S'
        . have i:R' ⊆ e:=fun u hu=>(a0g.mp (hR' hu)).resolve_left (fun he=>zb (he ▸ hu))
          refine ⟨R',insert a (insert b (S'.erase z)),
           i.trans (fun u hu=>hs' ▸ by simp [hu]),
           hs' ▸ a1h a (a1h b zg),?_,fun r hr=>?_⟩
          . rw [a28];intro u hu zd;rcases a0g.mp hu with rfl | zf
            . exact j (i zd)
            . rcases a0g.mp zf with rfl | ze
              . exact p (i zd)
              . exact a28.mp n (a1w.mp ze).2 zd
          . rcases z0 r hr with ⟨w,hw,z2⟩ | ⟨w,hw,z1⟩
            . exact a0d ⟨w,hw,z2⟩
            . by_cases v:w=z
              . subst v;rcases Xg M pairs[r].1 pairs[r].2 a b w hz z1 with h1 | h2
                . exact a0c ⟨a,by simp,h1⟩
                . exact a0c ⟨b,by simp,h2⟩
              . exact a0c ⟨w,by simp [v,hw],z1⟩
        . have i:R' ⊆ e:=fun u hu=>(a0g.mp (hR' hu)).resolve_left (fun he=>zb (he ▸ hu));have f:S' ⊆ e:=fun u hu=>(a0g.mp (hS' hu)).resolve_left (fun he=>za (he ▸ hu));exact ⟨R',S',i.trans (fun u hu=>hs' ▸ by simp [hu]),f.trans (fun u hu=>hs' ▸ by simp [hu]),n,z0⟩
  . have q:z ∉ e:=fun hm=>y (hs ▸ a0v _ hm);have l:=m8 t;rw [a0n q] at l;have hs':s=insert a e:=by rw [hs];ext x;simp
    have j:a ∉ e:=by
     intro hm;rw [hs',a2a hm] at hc;simp only [a0r] at hc;omega
    have zk:s.card=e.card+1:=by rw [hs',a0n j]
    have k:(insert z e).card=zs.length+1:=by
     rw [a0n q];simp only [a0r] at hc;omega
    have zi:z=M^^^a:=a0m.mp (a0k.mp hz).1
    refine ⟨e,{a},fun u hu=>hs' ▸ by simp [hu],a2g.mpr (hs' ▸ by simp),
     Finset.disjoint_singleton_right.mpr j,fun r hr=>?_⟩
    have o:=hp _ (a01 hr)
    obtain ⟨w,hw,hd⟩:=U4 (fun w=>w.testBit pairs[r].1=true/\w.testBit pairs[r].2=false)
     ⟨o.2.1,o.2.2.2⟩ (E0 M pairs[r].1 pairs[r].2) t k
    rcases a0g.mp hw with rfl | hw'
    . right;refine ⟨a,a19 _,?_⟩;rw [zi,a0p,a0p,o.1,o.2.2.1] at hd
      cases ha1:a.testBit pairs[r].1 <;> cases ha2:a.testBit pairs[r].2 <;> simp_all
    . exact a0d ⟨w,hw',hd⟩
lemma Db {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (ws:List J) (h:∀ w ∈ ws,d5 M pairs lanes w)
  (R S:Finset ℕ)
  (hR:R ⊆ (ws.map J.tt).toFinset) (hS:S ⊆ (ws.map J.tt).toFinset) (q:Disjoint R S)
  (z:∀ r (hr:r < pairs.length),
   (∃ u ∈ R,u.testBit pairs[r].1=true/\u.testBit pairs[r].2=false) \/
   (∃ u ∈ S,u.testBit pairs[r].1=false/\u.testBit pairs[r].2=true)) :
  q5 (2^pairs.length - 1) ws=true:=by
 rw [W0,af]
 set m60:=2^pairs.length - 1
 set once:=m60^^^f8 ws
 have y:∀ w ∈ ws,land once w.s0≠0->w.tt ∈ R:=by
  intro w hw o
  have z0:∃ r,(once&&&w.s0).testBit r=true:=by
   by_contra v;push Not at v
   apply o;apply ar;intro r;have h0:(once&&&w.s0).testBit r=false:=by cases hb:(once&&&w.s0).testBit r with | false=>rfl | true=>exact absurd hb (v r)
   rw [i2,a15,h0]
  obtain ⟨r,e⟩:=z0;rw [ap,af] at e;have l:=e.2;rw [l7 (h w hw)] at l
  split_ifs at l with hr
  rw [af,a06] at l;have j:w.s1.testBit r=true:=by rw [l8 (h w hw)];simp [hr,l.1,l.2]
  have k:(f8 ws).testBit r=false:=by
   have ho:=e.1;simp only [once,m60,a0p,au,hr,decide_true] at ho
   cases hd:(f8 ws).testBit r <;> simp [hd] at ho ⊢
  rcases z r hr with ⟨u,hu,f,i⟩ | ⟨u,hu,f,i⟩
  . obtain ⟨w',hw',rfl⟩:=a0i.mp (a0j.mp (hR hu));have hw'_s1:w'.s1.testBit r=true:=by rw [l8 (h w' hw')];simp [hr,f,i]
    have p:=M6 ws r k w hw w' hw' j hw'_s1;exact p ▸ hu
  . exfalso;obtain ⟨w',hw',rfl⟩:=a0i.mp (a0j.mp (hS hu));have hw'_s1:w'.s1.testBit r=true:=by rw [l8 (h w' hw')];simp [hr,f,i]
    have p:=M6 ws r k w hw w' hw' j hw'_s1;rw [<- p,l.1] at f;cases f
 have x:∀ w ∈ ws,land once w.a0≠0->w.tt ∈ S:=by
  intro w hw o
  have z0:∃ r,(once&&&w.a0).testBit r=true:=by
   by_contra v;push Not at v
   apply o;apply ar;intro r;have h0:(once&&&w.a0).testBit r=false:=by cases hb:(once&&&w.a0).testBit r with | false=>rfl | true=>exact absurd hb (v r)
   rw [i2,a15,h0]
  obtain ⟨r,e⟩:=z0;rw [ap,af] at e;have m:=e.2;rw [u7 (h w hw)] at m
  split_ifs at m with hr
  rw [af,a06] at m;have j:w.s1.testBit r=true:=by rw [l8 (h w hw)];simp [hr,m.1,m.2]
  have k:(f8 ws).testBit r=false:=by
   have ho:=e.1;simp only [once,m60,a0p,au,hr,decide_true] at ho
   cases hd:(f8 ws).testBit r <;> simp [hd] at ho ⊢
  rcases z r hr with ⟨u,hu,f,i⟩ | ⟨u,hu,f,i⟩
  . exfalso;obtain ⟨w',hw',rfl⟩:=a0i.mp (a0j.mp (hR hu));have hw'_s1:w'.s1.testBit r=true:=by rw [l8 (h w' hw')];simp [hr,f,i]
    have p:=M6 ws r k w hw w' hw' j hw'_s1;rw [<- p,m.1] at f;cases f
  . obtain ⟨w',hw',rfl⟩:=a0i.mp (a0j.mp (hS hu));have hw'_s1:w'.s1.testBit r=true:=by rw [l8 (h w' hw')];simp [hr,f,i]
    have p:=M6 ws r k w hw w' hw' j hw'_s1;exact p ▸ hu
 constructor
 . rw [a08];intro w hw;unfold E5;rw [ad]
   by_cases h1:land once w.s0=0
   . exact a0d (a0e.mpr h1)
   . right;apply a0e.mpr
     by_contra h2
     exact a1q.mp q (y w hw h1) (x w hw h2)
 . rw [a0e];apply ar;intro r;rw [Vf,au]
   by_cases hr:r < pairs.length
   . simp only [hr,decide_true,a0w];rcases z r hr with ⟨u,hu,f,i⟩ | ⟨u,hu,f,i⟩
     . obtain ⟨w,hw,rfl⟩:=a0i.mp (a0j.mp (hR hu));refine ⟨w,hw,?_⟩
       have s:beq (land once w.a0) 0=true:=a0e.mpr (by
        by_contra o;exact a1q.mp q hu (x w hw o))
       unfold x2;simp only [s,↓reduceIte]
       by_cases t:beq (land once w.s0) 0=true
       . simp only [t,↓reduceIte];rw [l8 (h w hw)];simp [hr,f,i]
       . simp only [t,ac,↓reduceIte];rw [l7 (h w hw)];simp [hr,f,i]
     . obtain ⟨w,hw,rfl⟩:=a0i.mp (a0j.mp (hS hu));refine ⟨w,hw,?_⟩
       have t:beq (land once w.s0) 0=true:=a0e.mpr (by
        by_contra o;exact a28.mp q hu (y w hw o))
       unfold x2;simp only [t,↓reduceIte]
       by_cases s:beq (land once w.a0) 0=true
       . simp only [s,↓reduceIte];rw [l8 (h w hw)];simp [hr,f,i]
       . simp only [s,ac,↓reduceIte];rw [u7 (h w hw)];simp [hr,f,i]
   . simp only [hr,decide_false]
     cases ha:ws.any (fun w=>(x2 once w).testBit r)
     . rfl
     . exfalso;obtain ⟨w,hw,n⟩:=a0w.mp ha;unfold x2 at n
       split_ifs at n
       . rw [l8 (h w hw)] at n;simp [hr] at n
       . rw [u7 (h w hw)] at n;simp [hr] at n
       . rw [l7 (h w hw)] at n;simp [hr] at n
lemma U1 {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  {k nu:ℕ} {zs:List ℕ} {ws:List J} (l:(ws.map J.tt).Nodup)
  (j:∀ w ∈ ws,d5 M pairs lanes w)
  (h:i1 (e7 M) (f2 M) target nu zs (ws.map J.tt).toFinset)
  (hle:zs.length <= k) (hc:ws.length=k) :
  q5 (2^pairs.length - 1) ws=true:=by
 have f:=m8 h;rw [a00 l,a02,hc] at f
 by_cases htight:zs.length+1=k
 . have n:=B2 hp l j h (Nat.le_refl _) (by omega);refine Db ws j (ws.map J.tt).toFinset ∅ (a16 _) (a2t _) (a2u _) (fun r hr=>?_);left;have i:=congrArg (fun x=>x.testBit r) n;rw [l3,au] at i;simp only [hr,decide_true,a0w] at i;obtain ⟨w,hw,e⟩:=i;change w.s0.testBit r=true at e;rw [l7 (j w hw)] at e;simp only [hr,↓reduceDIte,af,a06] at e;exact ⟨w.tt,a0j.mpr (a0i.mpr ⟨w,hw,rfl⟩),e.1,e.2⟩
 . have o:zs.length=k:=by omega
   obtain ⟨R,S,hR,hS,m,p⟩ :=
    T7 hp zs nu (ws.map J.tt).toFinset h (by rw [a00 l,a02,hc,o])
   exact Db ws j R S hR hS m p
lemma Vg {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  {k nu:ℕ} {zs:List ℕ} {nw:J} {r:List J} (z:((nw::r).map J.tt).Nodup)
  (q:∀ w ∈ nw::r,d5 M pairs lanes w)
  (h:i1 (e7 M) (f2 M) target nu zs ((nw::r).map J.tt).toFinset)
  (hle:zs.length <= k) (hc:(nw::r).length=k) :
  (beq (lor (b7 true r) nw.s0) (2^pairs.length - 1) ||
   beq (lor (b7 true r) nw.a0) (2^pairs.length - 1))=true:=by
 have o:=m8 h;rw [a00 z,a02,hc] at o
 have s:∃ R S:Finset ℕ,R ⊆ ((nw::r).map J.tt).toFinset/\S ⊆ ((nw::r).map J.tt).toFinset/\Disjoint R S /\
   ∀ i (hi:i < pairs.length),
    (∃ u ∈ R,u.testBit pairs[i].1=true/\u.testBit pairs[i].2=false) \/
    (∃ u ∈ S,u.testBit pairs[i].1=false/\u.testBit pairs[i].2=true):=by
  by_cases htight:zs.length+1=k
  . have z1:=B2 hp z q h (Nat.le_refl _) (by omega);refine ⟨((nw::r).map J.tt).toFinset,∅,a16 _,a2t _,a2u _,fun i hi=>?_⟩;left;have p:=congrArg (fun x=>x.testBit i) z1;rw [l3,au] at p;simp only [hi,decide_true,a0w] at p;obtain ⟨w,hw,n⟩:=p;change w.s0.testBit i=true at n;rw [l7 (q w hw)] at n;simp only [hi,↓reduceDIte,af,a06] at n;exact ⟨w.tt,a0j.mpr (a0i.mpr ⟨w,hw,rfl⟩),n.1,n.2⟩
  . exact T7 hp zs nu _ h (by rw [a00 z,a02,hc];omega)
 obtain ⟨R,S,hR,hS,z0,y⟩:=s;have e:=q nw (by simp);have j:∀ w ∈ r,d5 M pairs lanes w:=fun w hw=>q w (by simp [hw])
 have v:∀ i,pairs.length <= i->(b7 true r).testBit i=false:=fun i hi=>by
  rw [l3];simp only [a2e];intro w hw;change ¬ w.s1.testBit i=true;rw [l8 (j w hw)];simp [show ¬ i < pairs.length by omega]
 rw [ad,a0e,a0e]
 by_cases t:nw.tt ∈ R
 . left;apply ar;intro i;rw [h7,aq,au]
   by_cases hi:i < pairs.length
   . simp only [hi,decide_true,ad];rcases y i hi with ⟨u,hu,m,l⟩ | ⟨u,hu,m,l⟩
     . obtain ⟨w,hw,rfl⟩:=a0i.mp (a0j.mp (hR hu));rcases a0l.mp hw with rfl | f
       . right;rw [l7 e];simp [hi,m,l]
       . left;rw [l3,a0w];refine ⟨w,f,?_⟩;change w.s1.testBit i=true;rw [l8 (j w f)];simp [hi,m,l]
     . obtain ⟨w,hw,rfl⟩:=a0i.mp (a0j.mp (hS hu));rcases a0l.mp hw with rfl | f
       . exact absurd hu (a1q.mp z0 t)
       . left;rw [l3,a0w];refine ⟨w,f,?_⟩;change w.s1.testBit i=true;rw [l8 (j w f)];simp [hi,m,l]
   . simp only [hi,decide_false,v i (a1i hi),al];rw [l7 e];simp [hi]
 . right;apply ar;intro i;rw [h7,aq,au]
   by_cases hi:i < pairs.length
   . simp only [hi,decide_true,ad];rcases y i hi with ⟨u,hu,m,l⟩ | ⟨u,hu,m,l⟩
     . obtain ⟨w,hw,rfl⟩:=a0i.mp (a0j.mp (hR hu));rcases a0l.mp hw with rfl | f
       . exact absurd hu t
       . left;rw [l3,a0w];refine ⟨w,f,?_⟩;change w.s1.testBit i=true;rw [l8 (j w f)];simp [hi,m,l]
     . obtain ⟨w,hw,rfl⟩:=a0i.mp (a0j.mp (hS hu));rcases a0l.mp hw with rfl | f
       . right;rw [u7 e];simp [hi,m,l]
       . left;rw [l3,a0w];refine ⟨w,f,?_⟩;change w.s1.testBit i=true;rw [l8 (j w f)];simp [hi,m,l]
   . simp only [hi,decide_false,v i (a1i hi),al];rw [u7 e];simp [hi]
lemma Dq {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  {k nu:ℕ} {zs:List ℕ} {nw kw:J} {r:List J} (z1:((nw::kw::r).map J.tt).Nodup)
  (t:∀ w ∈ nw::kw::r,d5 M pairs lanes w)
  (h:i1 (e7 M) (f2 M) target nu zs ((nw::kw::r).map J.tt).toFinset)
  (hle:zs.length <= k) (hc:(nw::kw::r).length=k) :
  v8 (2^pairs.length - 1) (b7 true r) nw.s0 nw.a0 kw.s0 kw.a0=true:=by
 have q:=m8 h;rw [a00 z1,a02,hc] at q
 have y:∃ R S:Finset ℕ,R ⊆ ((nw::kw::r).map J.tt).toFinset/\S ⊆ ((nw::kw::r).map J.tt).toFinset/\Disjoint R S /\
   ∀ i (hi:i < pairs.length),
    (∃ u ∈ R,u.testBit pairs[i].1=true/\u.testBit pairs[i].2=false) \/
    (∃ u ∈ S,u.testBit pairs[i].1=false/\u.testBit pairs[i].2=true):=by
  by_cases htight:zs.length+1=k
  . have z2:=B2 hp z1 t h (Nat.le_refl _) (by omega);refine ⟨((nw::kw::r).map J.tt).toFinset,∅,a16 _,a2t _,a2u _,fun i hi=>?_⟩;left;have v:=congrArg (fun x=>x.testBit i) z2;rw [l3,au] at v;simp only [hi,decide_true,a0w] at v;obtain ⟨w,hw,m⟩:=v;change w.s0.testBit i=true at m;rw [l7 (t w hw)] at m;simp only [hi,↓reduceDIte,af,a06] at m;exact ⟨w.tt,a0j.mpr (a0i.mpr ⟨w,hw,rfl⟩),m.1,m.2⟩
  . exact T7 hp zs nu _ h (by rw [a00 z1,a02,hc];omega)
 obtain ⟨R,S,hR,hS,l,zb⟩:=y;have e:=t nw (by simp);have f:=t kw (by simp);have n:∀ w ∈ r,d5 M pairs lanes w:=fun w hw=>t w (by simp [hw])
 have za:∀ i,pairs.length <= i->(b7 true r).testBit i=false:=fun i hi=>by
  rw [l3];simp only [a2e];intro w hw;change ¬ w.s1.testBit i=true;rw [l8 (n w hw)];simp [show ¬ i < pairs.length by omega]
 have j:∀ (b1 b2:Bool),
   (b1=true->nw.tt ∉ S)->(b1=false->nw.tt ∉ R) ->
   (b2=true->kw.tt ∉ S)->(b2=false->kw.tt ∉ R) ->
   lor (lor (b7 true r) (if b1 then nw.s0 else nw.a0)) (if b2 then kw.s0 else kw.a0)=2^pairs.length - 1:=by
  intro b1 b2 zc zd ze zf;apply ar;intro i;rw [h7,h7,aq,aq,au]
  by_cases hi:i < pairs.length
  . simp only [hi,decide_true,ad];rcases zb i hi with ⟨u,hu,p,o⟩ | ⟨u,hu,p,o⟩
    . obtain ⟨w,hw,rfl⟩:=a0i.mp (a0j.mp (hR hu));rcases a0l.mp hw with rfl | hw'
      . cases b1;· exact absurd hu (zd rfl)
        . left;right;simp only [↓reduceIte,ac];rw [l7 e];simp [hi,p,o]
      . rcases a0l.mp hw' with rfl | s
        . cases b2;· exact absurd hu (zf rfl)
          . right;simp only [↓reduceIte,ac];rw [l7 f];simp [hi,p,o]
        . left;left;rw [l3,a0w];refine ⟨w,s,?_⟩;change w.s1.testBit i=true;rw [l8 (n w s)];simp [hi,p,o]
    . obtain ⟨w,hw,rfl⟩:=a0i.mp (a0j.mp (hS hu));rcases a0l.mp hw with rfl | hw'
      . cases b1;· left;right;simp only [↓reduceIte,ac];rw [u7 e];simp [hi,p,o]
        . exact absurd hu (zc rfl)
      . rcases a0l.mp hw' with rfl | s
        . cases b2;· right;simp only [↓reduceIte,ac];rw [u7 f];simp [hi,p,o]
          . exact absurd hu (ze rfl)
        . left;left;rw [l3,a0w];refine ⟨w,s,?_⟩;change w.s1.testBit i=true;rw [l8 (n w s)];simp [hi,p,o]
  . simp only [hi,decide_false,za i (a1i hi),al]
    cases b1 <;> cases b2 <;> simp only [↓reduceIte,ac]
    . rw [u7 e,u7 f];simp [hi]
    . rw [u7 e,l7 f];simp [hi]
    . rw [l7 e,u7 f];simp [hi]
    . rw [l7 e,l7 f];simp [hi]
 unfold v8;simp only [a8,d6,ad,a0e]
 by_cases z:nw.tt ∈ R <;> by_cases z0:kw.tt ∈ R
 . left;exact j true true (fun _=>a1q.mp l z) (by simp) (fun _=>a1q.mp l z0) (by simp)
 . right;left;exact j true false (fun _=>a1q.mp l z) (by simp) (by simp) (fun _=>z0)
 . right;right;left;exact j false true (by simp) (fun _=>z) (fun _=>a1q.mp l z0) (by simp)
 . right;right;right;exact j false false (by simp) (fun _=>z) (by simp) (fun _=>z0)
lemma U6 {M target:ℕ} {nb:Bool} {zs:List ℕ} {ws:List J}
  (k:(ws.map J.tt).Nodup)
  (h:i1 (e7 M) (f2 M) target nb.toNat zs (ws.map J.tt).toFinset) (t:zs.length <= 1) :
  u0 nb target (M^^^target) ws=true:=by
 cases zs with
 | nil =>
  obtain ⟨a,rfl,ha⟩:=M5 k h;simp [u0,d6,ha]
 | cons z zs =>
  have q:zs=[]:=a2h (by simp only [a0r] at t;omega);subst q
  rcases h with ⟨s',⟨⟨A,e,⟨a,b,v,rfl,hz⟩,j,hs,rfl⟩,f⟩ |
            ⟨o,⟨A,e,⟨a,rfl,hz⟩,j,hs,rfl⟩,f⟩⟩
  . change insert z e={target} at f;have l:z ∉ e:=fun hm=>j (hs ▸ a0v _ hm)
    have n:e=∅:=by
     have hc:=congrArg Finset.card f;rw [a0n l,a1d] at hc;exact a29.mp (by omega)
    subst n;have m:z=target:=a3a (by simpa using f);subst m;have hs':(ws.map J.tt).toFinset={a,b}:=by simpa using hs
    have p:ws.length=2:=by
     rw [<- a02 J.tt,<- a00 k,hs',a3b v]
    match ws,p,hs' with
    | [x,y],_,hs' =>
     have i:({x.tt,y.tt}:Finset ℕ)={a,b}:=by simpa using hs'
     have r:(x.tt=a/\y.tt=b)\/(x.tt=b/\y.tt=a):=by
      have hx:x.tt ∈ ({a,b}:Finset ℕ):=i ▸ by simp
      have hy:y.tt ∈ ({a,b}:Finset ℕ):=i ▸ by simp
      simp only [a0g,a0m] at hx hy;have s:x.tt≠y.tt:=by simpa using (a0u.mp k).1
      rcases hx with h1 | h1 <;> rcases hy with h2 | h2 <;>
       first | exact absurd (h1.trans h2.symm) s | exact a0d ⟨h1,h2⟩ | exact a0c ⟨h1,h2⟩
     simp only [e7,a0k,a0g,a0m] at hz;rcases r with ⟨h1,h2⟩ | ⟨h1,h2⟩
     . rcases hz.1 with he | he <;> simp [u0,d6,h1,h2,<- he]
     . rcases hz.1 with he | he
       . simp only [u0,d6,ad,a0e,i2];left;rw [h1,h2,a0y,<- he]
       . simp only [u0,d6,ad,a0e,h7];right;rw [h1,h2,a0o,<- he]
  . cases nb with
    | false=>simp at o
    | true =>
     change insert z e={target} at f;have l:z ∉ e:=fun hm=>j (hs ▸ a0v _ hm)
     have n:e=∅:=by
      have hc:=congrArg Finset.card f;rw [a0n l,a1d] at hc;exact a29.mp (by omega)
     subst n;have m:z=target:=a3a (by simpa using f);subst m;have hs':(ws.map J.tt).toFinset={a}:=by simpa using hs
     obtain ⟨x,rfl,hx⟩:=M5 k hs';simp only [f2,a0k,a0m] at hz
     have u:a=M^^^z:=by
      have:=congrArg (M^^^·) hz.1;simpa [<- a2q] using this.symm
     simp [u0,d6,hx,u]
lemma Dj {M target:ℕ} {nb:Bool} {zs:List ℕ} {ws:List J}
  (xd:(ws.map J.tt).Nodup) (zr:∀ w ∈ ws,w.tt&&&M=w.tt) (xb:target≠0) (xa:target≠M)
  (h:i1 (e7 M) (f2 M) target nb.toNat zs (ws.map J.tt).toFinset) (hle:zs.length <= 2) :
  x4 nb M target (M^^^target) ws=true:=by
 have j:∀ a:ℕ,a&&&M=a->(M^^^a)&&&a=0/\(M^^^a)|||a=M:=by
  intro a ha;constructor
  . apply ar;intro r;have hr:=congrArg (fun n=>n.testBit r) ha;simp only [ap,a0p,a15] at hr ⊢;revert hr;cases M.testBit r <;> cases a.testBit r <;> simp
  . apply ar;intro r;have hr:=congrArg (fun n=>n.testBit r) ha;simp only [ap,aq,a0p] at hr ⊢;revert hr;cases M.testBit r <;> cases a.testBit r <;> simp
 by_cases h1:zs.length <= 1
 . have zu:=U6 xd h h1
   cases ws with
   | nil=>simp [u0] at zu
   | cons a t =>
    cases t with
    | nil=>simpa [x4,u0] using zu
    | cons b t2 =>
     cases t2 with
     | nil =>
      simp only [u0,d6,ad,a0e] at zu;simp only [x4,a8,d6,ad,a0e];rcases zu with h | h
      . right;right;left;exact h
      . right;right;right;left;exact h
     | cons _ _=>simp [u0] at zu
 . have zw:zs.length=2:=by omega
   have zc:=m8 h;rw [a00 xd,a02,zw] at zc
   match zs,zw with
   | [z1,z2],_ =>
    have xv:∃ isU1 isU2 s1 i4,
      isU1.toNat+isU2.toNat <= nb.toNat /\
      q2 (e7 M) (f2 M) isU1 (ws.map J.tt).toFinset z1 s1 /\
      q2 (e7 M) (f2 M) isU2 s1 z2 i4/\i4={target}:=by
     rcases h with ⟨s1,⟨hs1,⟨i4,⟨zh,zb⟩ | ⟨xu,zh,zb⟩⟩⟩ | ⟨xw,hs1,⟨i4,⟨zh,zb⟩ | ⟨xu,zh,zb⟩⟩⟩⟩
     . exact ⟨false,false,s1,i4,by simp,hs1,zh,zb⟩
     . exact ⟨false,true,s1,i4,by simp;omega,hs1,zh,zb⟩
     . exact ⟨true,false,s1,i4,by simp;omega,hs1,zh,zb⟩
     . exact ⟨true,true,s1,i4,by cases nb <;> simp at xw xu,hs1,zh,zb⟩
    obtain ⟨isU1,isU2,s1,i4,zf,⟨A1,rest1,s,xk,hs0,rfl⟩,⟨A2,zp,o,xj,hs1,rfl⟩,zb⟩:=xv;have xr:z2 ∉ zp:=fun hm=>xj (hs1 ▸ a0v _ hm)
    have xt:zp=∅:=by
     have hc:=congrArg Finset.card zb;rw [a0n xr,a1d] at hc;exact a29.mp (by omega)
    subst xt;have hz2g:z2=target:=a3a (by simpa using zb);subst z2;have hs1':insert z1 rest1=A2:=by simpa using hs1
    have zj:z1 ∉ rest1:=fun hm=>xk (hs0 ▸ a0v _ hm)
    have zz:ws≠[]:=by
     intro he;subst he;simp only [List.map_nil,List.toFinset_nil] at hs0
     cases isU1
     . rcases s with ⟨a,_,_,rfl,_⟩;exact absurd (hs0 ▸ a0x _ (by simp):a ∈ (∅:Finset ℕ)) (a26 a)
     . rcases s with ⟨a,rfl,_⟩;exact absurd (hs0 ▸ a0x _ (by simp):a ∈ (∅:Finset ℕ)) (a26 a)
    match ws,zc,zz with
    | [x],_,_ =>
     have zm:({x.tt}:Finset ℕ)=A1 ∪ rest1:=by simpa using hs0
     cases isU1 with
     | false =>
      exfalso;rcases s with ⟨a,b,zy,rfl,_⟩;have ha:a ∈ ({x.tt}:Finset ℕ):=zm ▸ a0x _ (by simp);have hb:b ∈ ({x.tt}:Finset ℕ):=zm ▸ a0x _ (by simp);simp only [a0m] at ha hb;exact zy (ha.trans hb.symm)
     | true =>
      rcases s with ⟨a,rfl,za⟩;have xs:x.tt=a:=(a0m.mp (zm ▸ a0x _ (by simp))).symm;have e:z1=M^^^a:=a0m.mp (a0k.mp za).1
      have zt:rest1 ⊆ {a}:=fun u hu=>by
       have:u ∈ ({x.tt}:Finset ℕ):=zm ▸ a0v _ hu;simpa [xs] using this
      cases isU2 with
      | false =>
       exfalso;rcases o with ⟨u,v,z,rfl,l⟩;have zq:({u,v}:Finset ℕ) ⊆ {z1,a}:=hs1' ▸ a1h z1 zt;have hu:u=z1\/u=a:=by simpa using zq (by simp)
       have hv:v=z1\/v=a:=by simpa using zq (by simp)
       have m:(u=z1/\v=a)\/(u=a/\v=z1):=by
        rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
         first | exact absurd rfl z | exact a0d ⟨rfl,rfl⟩ | exact a0c ⟨rfl,rfl⟩
       have z0:=j a (xs ▸ zr x (by simp));simp only [e7,a0k,a0g,a0m] at l;rcases m with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
       . rcases l.1 with h | h
         . exact xb (h.trans (e ▸ z0.1))
         . exact xa (h.trans (e ▸ z0.2))
       . rcases l.1 with h | h
         . exact xb (h.trans (a0y _ _ ▸ e ▸ z0.1))
         . exact xa (h.trans (a0o _ _ ▸ e ▸ z0.2))
      | true =>
       cases nb <;> simp at zf
    | [x,y],_,_ =>
     have hndxy:x.tt≠y.tt:=by simpa using (a0u.mp xd).1
     have xh:({x.tt,y.tt}:Finset ℕ)=A1 ∪ rest1:=by simpa using hs0
     have i:∀ u,u ∈ A1 ∪ rest1->u=x.tt\/u=y.tt:=fun u hu=>by
      rw [<- xh] at hu;simpa only [a0g,a0m] using hu
     cases isU1 with
     | false =>
      rcases s with ⟨a,b,zy,rfl,za⟩
      have xf:(a=x.tt/\b=y.tt)\/(a=y.tt/\b=x.tt):=by
       have ha:=i a (a0x _ (by simp));have hb:=i b (a0x _ (by simp))
       rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
        first | exact absurd rfl zy | exact a0d ⟨rfl,rfl⟩ | exact a0c ⟨rfl,rfl⟩
      have zl:z1=x.tt&&&y.tt\/z1=x.tt|||y.tt:=by
       simp only [e7,a0k,a0g,a0m] at za;rcases xf with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
       . exact za.1
       . rcases za.1 with h | h
         . left;rw [h,a0y]
         . right;rw [h,a0o]
      cases isU2 with
      | false =>
       rcases o with ⟨u,v,z,rfl,l⟩
       have zd:z1=u\/z1=v:=by
        have:z1 ∈ ({u,v}:Finset ℕ):=hs1' ▸ a1l _ _;simpa using this
       have ze:∃ w,(w=x.tt\/w=y.tt)/\((u=z1/\v=w)\/(u=w/\v=z1)):=by
        rcases zd with rfl | rfl
        . have hv:v ∈ rest1:=(a0g.mp (hs1'.symm ▸ (by simp:v ∈ ({z1,v}:Finset ℕ)))).resolve_left z.symm;exact ⟨v,i v (a0v _ hv),a0d ⟨rfl,rfl⟩⟩
        . have hu:u ∈ rest1:=(a0g.mp (hs1'.symm ▸ (by simp:u ∈ ({u,z1}:Finset ℕ)))).resolve_left z;exact ⟨u,i u (a0v _ hu),a0c ⟨rfl,rfl⟩⟩
       obtain ⟨w,hw,zi⟩:=ze;simp only [e7,a0k,a0g,a0m] at l
       have zg:target=z1&&&w\/target=z1|||w:=by
        rcases zi with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        . exact l.1
        . rcases l.1 with h | h
          . left;rw [h,a0y]
          . right;rw [h,a0o]
       have f:∀ p q:ℕ,(p&&&q)&&&p=p&&&q/\(p&&&q)|||p=p /\
         (p|||q)&&&p=p/\(p|||q)|||p=p|||q:=fun p q=>by
        refine ⟨?_,?_,?_,?_⟩ <;> (apply ar;intro r;simp only [ap,aq];cases p.testBit r <;> cases q.testBit r <;> rfl)
       simp only [x4,a8,d6,ad,a0e,i2,h7];rcases zl with rfl | rfl <;> rcases hw with rfl | rfl <;> rcases zg with h | h
       . right;right;left;rw [h,(f x.tt y.tt).1]
       . left;rw [h,(f x.tt y.tt).2.1]
       . right;right;left;rw [h,a0y x.tt y.tt,(f y.tt x.tt).1,a0y]
       . right;left;rw [h,a0y x.tt y.tt,(f y.tt x.tt).2.1]
       . left;rw [h,(f x.tt y.tt).2.2.1]
       . right;right;right;left;rw [h,(f x.tt y.tt).2.2.2]
       . right;left;rw [h,a0o x.tt y.tt,(f y.tt x.tt).2.2.1]
       . right;right;right;left;rw [h,a0o x.tt y.tt,(f y.tt x.tt).2.2.2,a0o]
      | true =>
       cases nb with
       | false=>simp at zf
       | true =>
        rcases o with ⟨u,rfl,l⟩;have xi:z1=u:=a0m.mp (hs1' ▸ a1l z1 rest1)
        have zk:z1=M^^^target:=by
         have h1:=a0m.mp (a0k.mp l).1;rw [<- xi] at h1;have:=congrArg (M^^^·) h1;simpa [<- a2q] using this.symm
        simp only [x4,a8,d6,ad,a0e,i2,h7,r5];rcases zl with he | he
        . right;right;right;right;left;exact he.symm.trans zk
        . right;right;right;right;right;left;exact he.symm.trans zk
     | true =>
      cases nb with
      | false=>simp at zf
      | true =>
       cases isU2 with
       | true=>simp at zf
       | false =>
        rcases s with ⟨a,rfl,za⟩;rcases o with ⟨u,v,z,rfl,l⟩;have xp:a=x.tt\/a=y.tt:=i a (a0x _ (by simp));have e:z1=M^^^a:=a0m.mp (a0k.mp za).1
        have zd:z1=u\/z1=v:=by
         have:z1 ∈ ({u,v}:Finset ℕ):=hs1' ▸ a1l _ _;simpa using this
        have ze:∃ w,(w=x.tt\/w=y.tt)/\((u=z1/\v=w)\/(u=w/\v=z1)):=by
         rcases zd with rfl | rfl
         . have hv:v ∈ rest1:=(a0g.mp (hs1'.symm ▸ (by simp:v ∈ ({z1,v}:Finset ℕ)))).resolve_left z.symm;exact ⟨v,i v (a0v _ hv),a0d ⟨rfl,rfl⟩⟩
         . have hu:u ∈ rest1:=(a0g.mp (hs1'.symm ▸ (by simp:u ∈ ({u,z1}:Finset ℕ)))).resolve_left z;exact ⟨u,i u (a0v _ hu),a0c ⟨rfl,rfl⟩⟩
        obtain ⟨w,hw,zi⟩:=ze;simp only [e7,a0k,a0g,a0m] at l
        have zg:target=z1&&&w\/target=z1|||w:=by
         rcases zi with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
         . exact l.1
         . rcases l.1 with h | h
           . left;rw [h,a0y]
           . right;rw [h,a0o]
        simp only [x4,a8,d6,ad,a0e,i2,h7,r5];rcases xp with rfl | rfl <;> rcases hw with rfl | rfl
        . exfalso;have z0:=j x.tt (zr x (by simp));rcases zg with h | h
          . exact xb (h.trans (e ▸ z0.1))
          . exact xa (h.trans (e ▸ z0.2))
        . rcases zg with h | h
          . right;right;right;right;right;right;left;exact (e ▸ h).symm
          . right;right;right;right;right;right;right;left;exact (e ▸ h).symm
        . rcases zg with h | h
          . right;right;right;right;right;right;right;right;left;rw [a0y];exact (e ▸ h).symm
          . right;right;right;right;right;right;right;right;right;rw [a0o];exact (e ▸ h).symm
        . exfalso;have z0:=j y.tt (zr y (by simp));rcases zg with h | h
          . exact xb (h.trans (e ▸ z0.1))
          . exact xa (h.trans (e ▸ z0.2))
    | [x,y,w],_,_ =>
     have zv:x.tt≠y.tt/\x.tt≠w.tt/\y.tt≠w.tt:=by
      have h1:=a0u.mp xd;have h2:=a0u.mp h1.2;exact ⟨fun he=>h1.1 (by simp [he]),fun he=>h1.1 (by simp [he]),fun he=>h2.1 (by simp [he])⟩
     have xg:({x.tt,y.tt,w.tt}:Finset ℕ)=A1 ∪ rest1:=by simpa using hs0
     have zo:(A1 ∪ rest1).card=3:=by
      rw [<- xg,a0n (by simp [zv.1,zv.2.1]),
        a0n (by simp [zv.2.2]),a1d]
     cases isU1 with
     | true =>
      exfalso;rcases s with ⟨a,rfl,_⟩
      have zn:rest1.card <= 1:=by
       cases isU2
       . rcases o with ⟨u,v,z,rfl,_⟩;have xm:(insert z1 rest1).card=2:=by rw [hs1',a3b z]
         rw [a0n zj] at xm;omega
       . rcases o with ⟨u,rfl,_⟩;have xn:(insert z1 rest1).card=1:=by rw [hs1',a1d]
         rw [a0n zj] at xn;omega
      have hu:=a1k ({a}:Finset ℕ) rest1;rw [a1d] at hu;omega
     | false =>
      rcases s with ⟨a,b,zy,rfl,za⟩
      cases isU2 with
      | true =>
       exfalso;rcases o with ⟨u,rfl,_⟩;have xn:(insert z1 rest1).card=1:=by rw [hs1',a1d]
       rw [a0n zj] at xn;have hr0:rest1.card=0:=by omega
       have hu:=a1k ({a,b}:Finset ℕ) rest1;have h2:=a1o a {b};simp at h2;omega
      | false =>
       rcases o with ⟨u,v,z,rfl,l⟩
       have zn:rest1.card=1:=by
        have xm:(insert z1 rest1).card=2:=by rw [hs1',a3b z]
        rw [a0n zj] at xm;omega
       obtain ⟨c,xl⟩:=Finset.card_eq_one.mp zn;subst xl
       have m:(u=z1/\v=c)\/(u=c/\v=z1):=by
        have h1:u ∈ ({z1,c}:Finset ℕ):=hs1' ▸ by simp
        have h2:v ∈ ({z1,c}:Finset ℕ):=hs1' ▸ by simp
        simp only [a0g,a0m] at h1 h2
        rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;>
         first | exact absurd rfl z | exact a0d ⟨rfl,rfl⟩ | exact a0c ⟨rfl,rfl⟩
       have zx:({a,b,c}:Finset ℕ)={x.tt,y.tt,w.tt}:=by
        rw [xg];ext q;simp only [a12,a0g,a0m];tauto
       have xq:a≠c:=by
        intro he;subst he;have:({a,b}:Finset ℕ) ∪ {a}={a,b}:=by ext q;simp
        rw [this] at zo;have:=a1o a {b};simp at this;omega
       have xo:b≠c:=by
        intro he;subst he;have:({a,b}:Finset ℕ) ∪ {b}={a,b}:=by ext q;simp
        rw [this] at zo;have:=a1o a {b};simp at this;omega
       have xc:(c=w.tt/\((a=x.tt/\b=y.tt)\/(a=y.tt/\b=x.tt))) \/
              (c=y.tt/\((a=x.tt/\b=w.tt)\/(a=w.tt/\b=x.tt))) \/
              (c=x.tt/\((a=y.tt/\b=w.tt)\/(a=w.tt/\b=y.tt))):=by
        have ha:a ∈ ({x.tt,y.tt,w.tt}:Finset ℕ):=zx ▸ by simp
        have hb:b ∈ ({x.tt,y.tt,w.tt}:Finset ℕ):=zx ▸ by simp
        have hc':c ∈ ({x.tt,y.tt,w.tt}:Finset ℕ):=zx ▸ by simp
        simp only [a0g,a0m] at ha hb hc'
        rcases hc' with rfl | rfl | rfl <;> rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
         first
         | exact absurd rfl zy
         | exact absurd rfl xq
         | exact absurd rfl xo
         | exact a0d ⟨rfl,a0d ⟨rfl,rfl⟩⟩
         | exact a0d ⟨rfl,a0c ⟨rfl,rfl⟩⟩
         | exact a0c (a0d ⟨rfl,a0d ⟨rfl,rfl⟩⟩)
         | exact a0c (a0d ⟨rfl,a0c ⟨rfl,rfl⟩⟩)
         | exact a0c (a0c ⟨rfl,a0d ⟨rfl,rfl⟩⟩)
         | exact a0c (a0c ⟨rfl,a0c ⟨rfl,rfl⟩⟩)
       simp only [e7,a0k,a0g,a0m] at za l
       have zg:target=z1&&&c\/target=z1|||c:=by
        rcases m with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        . exact l.1
        . rcases l.1 with h | h
          . left;rw [h,a0y]
          . right;rw [h,a0o]
       simp only [x4,a8,d6,ad,a0e,i2,h7]
       have xe:∀ p q r:ℕ,(p&&&q)&&&r=(q&&&p)&&&r/\(p|||q)|||r=(q|||p)|||r /\
         (p&&&r)&&&q=(p&&&q)&&&r/\(q&&&r)&&&p=(p&&&q)&&&r /\
         (p|||r)|||q=(p|||q)|||r/\(q|||r)|||p=(p|||q)|||r:=fun p q r=>by
        refine ⟨?_,?_,?_,?_,?_,?_⟩ <;>
         (apply ar;intro k;simp only [ap,aq];
          cases p.testBit k <;> cases q.testBit k <;> cases r.testBit k <;> rfl)
       rcases xc with ⟨rfl,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ | ⟨rfl,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ | ⟨rfl,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ <;>
        rcases za.1 with rfl | rfl <;> rcases zg with h | h
       all_goals
        try (rw [a0y y.tt x.tt] at h)
        try (rw [a0o y.tt x.tt] at h)
        try (rw [a0y w.tt x.tt] at h)
        try (rw [a0o w.tt x.tt] at h)
        try (rw [a0y w.tt y.tt] at h)
        try (rw [a0o w.tt y.tt] at h)
        try (rw [(xe x.tt y.tt w.tt).2.2.1] at h)
        try (rw [(xe x.tt y.tt w.tt).2.2.2.1] at h)
        try (rw [(xe x.tt y.tt w.tt).2.2.2.2.1] at h)
        try (rw [(xe x.tt y.tt w.tt).2.2.2.2.2] at h)
        simp [<- h]
    | _::_::_::_::_,hc,_=>simp only [a0r] at hc;omega
def g2 (ws:List J) (l:ℕ):ℕ:=(ws.map fun w=>b6 w.c l).sum
lemma Uj {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  {ws:List J} (k:(ws.map J.tt).Nodup) (i:∀ w ∈ ws,d5 M pairs lanes w)
  {l:ℕ} (hl:l < lanes.length) :
  g2 ws l <= ((ws.map J.tt).toFinset.filter (fun t=>f1 (lanes.getD l (0,0)).1 t=true)).card:=by
 induction ws with
 | nil=>simp [g2]
 | cons w e ih =>
  have hnd':=a0u.mp k;have f:=i w (by simp);have h:∀ x ∈ e,d5 M pairs lanes x:=fun x hx=>i x (a1x _ hx);have iht:=ih hnd'.2 h;have ⟨hc1,m⟩:=(p8 f).2 l hl;simp only [g2,a04,a1t,a17,a2p]
  have j:w.tt ∉ (e.map J.tt).toFinset.filter (fun t=>f1 (lanes.getD l (0,0)).1 t=true) :=
   fun hm=>hnd'.1 (a0j.mp (a0k.mp hm).1)
  by_cases hf:f1 (lanes.getD l (0,0)).1 w.tt=true
  . simp only [hf,↓reduceIte,a0n j];unfold g2 at iht;omega
  . have n:b6 w.c l=0:=by
     by_contra hne;exact hf (m (by omega))
    simp only [hf,n,Nat.zero_add];exact iht
def q3 (avM_fn:ℕ->Finset ℕ) (lanes:List (ℕ×ℕ)) (k nu pz:ℕ) (ws:List J):Prop :=
 pz < 64^lanes.length /\
 ∀ l < lanes.length,
  let M_l:=(lanes.getD l (0,0)).1
  let lb_l:=(lanes.getD l (0,0)).2
  b6 pz l <= 62 /\
  ∃ u un:ℕ,∃ av:Finset ℕ,
   un+nu <= 1 /\
   l4 (e7 M_l) (f2 M_l) u un (avM_fn M_l) av /\
   (∀ w ∈ ws,j0 M_l av (w.tt&&&M_l)) /\
   b6 pz l+lb_l+g2 ws l=32+u+k
lemma Us {avM_fn:ℕ->Finset ℕ} {lanes:List (ℕ×ℕ)} {k nu1 nu2 pz:ℕ} {ws:List J}
  (h:q3 avM_fn lanes k nu2 pz ws) (hle:nu1 <= nu2) :
  q3 avM_fn lanes k nu1 pz ws:=by
 refine ⟨h.1,fun l hl=>?_⟩;obtain ⟨i,u,un,av,hun,hr,f,e⟩:=h.2 l hl;exact ⟨i,u,un,av,by omega,hr,f,e⟩
lemma G8 {M target:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (r:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1 <= p.2/\¬ j4 (e7 p.1) (f2 p.1) (target&&&p.1) (p.2 - 1) 1 (avM_fn p.1))
  {k nu pz:ℕ} {zs:List ℕ} {ws:List J}
  (z1:(ws.map J.tt).Nodup) (x:∀ w ∈ ws,d5 M pairs lanes w)
  (j:q3 avM_fn lanes k nu pz ws)
  (z:i1 (e7 M) (f2 M) target nu zs (ws.map J.tt).toFinset) (hle:zs.length <= k) :
  pz&&&g1 lanes.length=g1 lanes.length:=by
 rw [y5 lanes.length pz j.1];intro l hl
 have s:lanes.getD l (0,0) ∈ lanes:=by
  rw [a05,a1g hl];exact a01 hl
 obtain ⟨e,o,n,hlb1,z0⟩:=r _ s;obtain ⟨_,u,un,av,y,q,h,heq⟩:=j.2 l hl
 have i:∀ t ∈ (ws.map J.tt).toFinset,j0 (lanes.getD l (0,0)).1 av (t&&&(lanes.getD l (0,0)).1):=by
  intro t ht;obtain ⟨w,hw,rfl⟩:=a0i.mp (a0j.mp ht);exact h w hw
 obtain ⟨m,hm_le,v⟩:=Cr e o n zs nu (ws.map J.tt).toFinset av z i;have f:=Dp q v
 have hge_lb:(lanes.getD l (0,0)).2 <= u+m:=by
  by_contra hlt
  exact z0 (N5 f (by omega) y)
 have hfc:=Uj z1 x hl;omega
lemma Uf {j m60 i:ℕ} {d:Bool} {f sz ls pz:ℕ} {ws k:List J} {a b:J} :
  ∀ (l1 acc:List J) (accCut:ℕ) (e:List J) (c:g8),
   (c ∈ j1 j m60 i d f sz ls pz ws a b (e2 d a) (e2 d b)
      (lor accCut (b7 d l1)) (g3 k (l1.reverse++acc) e) e false \/
    c ∈ j1 j m60 i d f sz ls pz ws a b (e2 d a) (e2 d b)
      (lor accCut (b7 d l1)) (g3 k (l1.reverse++acc) e) e true) ->
   c ∈ j3 j m60 i d f sz ls pz ws a (e2 d a) k (l1++(b::e)) acc accCut:=by
 intro l1;induction l1 with
 | nil =>
  intro acc accCut e c hc;simp only [a2i,j3,a1e,a3c,z8,h7,a1r] at hc ⊢;rcases hc with h | h
  . exact a0d (a0d h)
  . exact a0d (a0c h)
 | cons y ys ih =>
  intro acc accCut e c hc;simp only [a2d,j3,a1e];right;apply ih (y::acc) (lor accCut (e2 d y)) e c;simpa [a0t,a0s,m3,h7,a1b] using hc
lemma Ug {i m60 h:ℕ} {d:Bool} {f sz ls pz:ℕ} {ws:List J} {a b:J} :
  ∀ (l0 acc:List J) (accCut:ℕ) (l1 e:List J) (c:g8),
   (c ∈ j1 i m60 h d f sz ls pz ws a b (e2 d a) (e2 d b)
      (lor (lor accCut (b7 d l0)) (b7 d l1)) (g3 (l0.reverse++acc) l1.reverse e) e false \/
    c ∈ j1 i m60 h d f sz ls pz ws a b (e2 d a) (e2 d b)
      (lor (lor accCut (b7 d l0)) (b7 d l1)) (g3 (l0.reverse++acc) l1.reverse e) e true) ->
   c ∈ i0 i m60 h d f sz ls pz ws (l0++(a::(l1++(b::e)))) acc accCut:=by
 intro l0;induction l0 with
 | nil =>
  intro acc accCut l1 e c hc;simp only [a2i,i0,a1e,a3c,z8,h7,a1r] at hc ⊢;left;exact Uf l1 [] accCut e c (by simpa using hc)
 | cons y ys ih =>
  intro acc accCut l1 e c hc;simp only [a2d,i0,a1e];right;apply ih (y::acc) (lor accCut (e2 d y)) l1 e c;simpa [a0t,a0s,m3,h7,a1b] using hc
lemma Vl {i m60 h:ℕ} {f sz ls pz:ℕ} {ws:List J} {a:J} :
  ∀ (l0 acc:List J) (accCut:ℕ) (e:List J) (c:g8),
   c ∈ D8 i m60 h f sz ls pz ws a (lor accCut (b7 false l0)) ((l0.reverse++acc).reverse++e) e ->
   c ∈ u3 i m60 h f sz ls pz ws (l0++(a::e)) acc accCut:=by
 intro l0;induction l0 with
 | nil =>
  intro acc accCut e c hc;simp only [a2i,u3,a1e,a3c,z8,h7,a1r] at hc ⊢;left;exact hc
 | cons y ys ih =>
  intro acc accCut e c hc;simp only [a2d,u3,a1e];right;apply ih (y::acc) (lor accCut y.s0) e c;simpa [a0t,a0s,m3,e2,h7,a1b] using hc
lemma Dy {l1 l2:List J} (hp:l1.Perm l2) (l:ℕ):g2 l1 l=g2 l2 l :=
 (hp.map _).sum_eq
lemma Tt {M:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  {k nu pz:ℕ} {ws r:List J} {a b nw:J} (n:Bool)
  (m:d5 M pairs lanes a) (o:d5 M pairs lanes b)
  (t:nw.tt=if n then a.tt|||b.tt else a.tt&&&b.tt)
  (za:nw.c=(if n then a.a&&&b.a else a.a|||b.a)|||(if n then a.b|||b.b else a.b&&&b.b))
  (zl:nw.tt ∈ e7 M a.tt b.tt)
  (y:ws.Perm (a::b::r))
  (zb:q3 avM_fn lanes (k+1) nu pz ws)
  (zh:∀ l < lanes.length,32 <= b6 pz l)
  (keepA keepB:Bool) :
  let pz0:=(pz+(a.c&&&b.c)) - nw.c
  let pz':=match keepA,keepB with
   | false,false=>pz0
   | true,false=>pz0 - a.c
   | false,true=>pz0 - b.c
   | true,true=>(pz0 - a.c) - b.c
  let cws:=match keepA,keepB with
   | false,false=>nw::r
   | true,false=>nw::a::r
   | false,true=>nw::b::r
   | true,true=>nw::a::b::r
  q3 avM_fn lanes k nu pz' cws /\
  (pz0 < 64^lanes.length/\∀ l < lanes.length,b6 pz0 l <= 62 /\
   b6 pz0 l+b6 nw.c l=b6 pz l+b6 (a.c&&&b.c) l):=by
 have h:=p8 m;have i:=p8 o;have zj:a.c&&&b.c < 64^lanes.length:=t5 h.1
 have zk:nw.c < 64^lanes.length:=by
  rw [za];cases n <;> simp only [↓reduceIte,ac]
  . exact r7 (r7 m.ha.1 o.ha.1) (t5 m.hb.1)
  . exact r7 (t5 m.ha.1) (r7 m.hb.1 o.hb.1)
 have z:∀ l < lanes.length,b6 nw.c l <= 1:=by
  intro l hl;rw [za];have h1:=(m.ha.2 l hl).1;have h2:=(m.hb.2 l hl).1;have h3:=(o.ha.2 l hl).1;have h4:=(o.hb.2 l hl).1
  cases n <;> simp only [↓reduceIte,ac,u8,q1]
  . exact Vq h1 h2 h3 h4
  . exact Vv h1 h2 h3 h4
 have zd:∀ l < lanes.length,b6 (a.c&&&b.c) l <= 1:=by
  intro l hl;rw [u8];have h1:=(h.2 l hl).1;have h2:=(i.2 l hl).1;exact (O2 h1 h2).1
 have zi:=U0 lanes.length pz (a.c&&&b.c) zb.1 zj (fun l hl=>by
  have:=(zb.2 l hl).1;have:=zd l hl;omega)
 have p:=k9 lanes.length (pz+(a.c&&&b.c)) nw.c zi.1 zk (fun l hl=>by
  rw [zi.2 l hl];have:=zh l hl;have:=z l hl;omega)
 have zx:=Uc m o n
 have e:∀ l < lanes.length,b6 ((pz+(a.c&&&b.c)) - nw.c) l <= 62 /\
   31 <= b6 ((pz+(a.c&&&b.c)) - nw.c) l /\
   b6 ((pz+(a.c&&&b.c)) - nw.c) l+b6 nw.c l=b6 pz l+b6 (a.c&&&b.c) l:=by
  intro l hl;rw [p.2 l hl,zi.2 l hl];have zr:=(zb.2 l hl).1;have h32:=zh l hl;have hcz:=z l hl;have hle_cz:b6 (a.c&&&b.c) l <= b6 nw.c l:=by rw [za];exact zx l hl
  omega
 have j:∀ l (hl:l < lanes.length),
   let M_l:=(lanes.getD l (0,0)).1;let lb_l:=(lanes.getD l (0,0)).2
   ∃ u' un':ℕ,∃ av':Finset ℕ,
    un'+nu <= 1 /\
    l4 (e7 M_l) (f2 M_l) u' un' (avM_fn M_l) av' /\
    (∀ w ∈ (nw::a::b::r),j0 M_l av' (w.tt&&&M_l)) /\
    b6 ((pz+(a.c&&&b.c)) - nw.c) l+lb_l+g2 (nw::r) l=32+u'+k:=by
  intro l hl;obtain ⟨_,u,un,av,zo,z2,f,heq⟩:=zb.2 l hl;have s:a ∈ ws:=y.mem_iff.mpr (by simp);have q:b ∈ ws:=y.mem_iff.mpr (by simp);have z1:∀ x ∈ r,x ∈ ws:=fun x hx=>y.mem_iff.mpr (by simp [hx])
  have hsum_ws:g2 ws l=b6 a.c l+b6 b.c l+g2 r l:=by
   rw [Dy y l];simp only [g2,a04,a1t];omega
  have hsum_nwr:g2 (nw::r) l=b6 nw.c l+g2 r l:=by
   simp only [g2,a04,a1t]
  have ⟨_,_,zg⟩:=e l hl;have zu:=(h.2 l hl).1;have zt:=(i.2 l hl).1
  by_cases v:b6 a.c l=0/\b6 b.c l=0
  . rcases Df av (f a s) (f b q) zl with z0 | ⟨a',ha',b',hb',hab',hz'⟩
    . refine ⟨u+1,un,av,zo,Da z2,?_,?_⟩
      . intro w hw;simp only [a0l] at hw;rcases hw with rfl | hwa | hwb | zf
        . exact z0
        . rw [hwa];exact f a s
        . rw [hwb];exact f b q
        . exact f w (z1 w zf)
      . have zv:b6 (a.c&&&b.c) l=0:=by rw [u8,v.1,v.2];rfl
        omega
    . refine ⟨u+1,un,insert (nw.tt&&&(lanes.getD l (0,0)).1) av,zo,Dd z2 ha' hb' hab' hz',?_,?_⟩
      . intro w hw;simp only [a0l] at hw;rcases hw with rfl | hwa | hwb | zf
        . exact a0c (a0c (a1l _ _))
        . rw [hwa];rcases f a s with h0 | h1 | hm
          . exact a0d h0
          . exact a0c (a0d h1)
          . exact a0c (a0c (a1p hm))
        . rw [hwb];rcases f b q with h0 | h1 | hm
          . exact a0d h0
          . exact a0c (a0d h1)
          . exact a0c (a0c (a1p hm))
        . rcases f w (z1 w zf) with h0 | h1 | hm
          . exact a0d h0
          . exact a0c (a0d h1)
          . exact a0c (a0c (a1p hm))
      . have zv:b6 (a.c&&&b.c) l=0:=by rw [u8,v.1,v.2];rfl
        omega
  . have zn:b6 a.c l=1\/b6 b.c l=1:=by omega
    have z0:j0 (lanes.getD l (0,0)).1 av (nw.tt&&&(lanes.getD l (0,0)).1):=by
     rcases zn with zq | zp
     . rcases (t6 _ _).mp ((h.2 l hl).2 zq) with h0 | h1
       . rw [t];cases n <;> simp only [↓reduceIte,ac]
         . rw [r3,h0];left;simp
         . rw [r8,h0,Nat.zero_or];exact f b q
       . rw [t];cases n <;> simp only [↓reduceIte,ac]
         . rw [r3,h1,a0y,a03,a07];exact f b q
         . rw [r8,h1,a0o,y8 (by rw [a03,a07])];right;left;rfl
     . rcases (t6 _ _).mp ((i.2 l hl).2 zp) with h0 | h1
       . rw [t];cases n <;> simp only [↓reduceIte,ac]
         . rw [r3,h0];left;simp
         . rw [r8,h0,a1r];exact f a s
       . rw [t];cases n <;> simp only [↓reduceIte,ac]
         . rw [r3,h1,a03,a07];exact f a s
         . rw [r8,h1,y8 (by rw [a03,a07])];right;left;rfl
    refine ⟨u,un,av,zo,z2,?_,?_⟩
    . intro w hw;simp only [a0l] at hw;rcases hw with rfl | hwa | hwb | zf
      . exact z0
      . rw [hwa];exact f a s
      . rw [hwb];exact f b q
      . exact f w (z1 w zf)
    . have hrel:=(Vp zu zt).2 zn;rw [u8] at zg;omega
 refine ⟨?_,p.1,fun l hl=>⟨(e l hl).1,(e l hl).2.2⟩⟩
 cases keepA <;> cases keepB
 . refine ⟨p.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=j l hl;exact ⟨(e l hl).1,u',un',av',hun',hr',fun w hw=>hav' w (by simp only [a0l] at hw ⊢;tauto),heq'⟩
 . have zs:=k9 lanes.length ((pz+(a.c&&&b.c)) - nw.c) b.c p.1 i.1
    (fun l hl=>by have:=(e l hl).2.1;have:=(i.2 l hl).1;omega)
   refine ⟨zs.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=j l hl;have zr:=(e l hl).1;have zw:=(e l hl).2.1;have zp:=(i.2 l hl).1;rw [zs.2 l hl];refine ⟨by omega,u',un',av',hun',hr',fun w hw=>hav' w (by simp only [a0l] at hw ⊢;tauto),?_⟩
   have ze:g2 (nw::b::r) l=b6 b.c l+g2 (nw::r) l:=by
    simp only [g2,a04,a1t];omega
   dsimp only at heq' ⊢;rw [ze];omega
 . have zc:=k9 lanes.length ((pz+(a.c&&&b.c)) - nw.c) a.c p.1 h.1
    (fun l hl=>by have:=(e l hl).2.1;have:=(h.2 l hl).1;omega)
   refine ⟨zc.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=j l hl;have zr:=(e l hl).1;have zw:=(e l hl).2.1;have zq:=(h.2 l hl).1;rw [zc.2 l hl];refine ⟨by omega,u',un',av',hun',hr',fun w hw=>hav' w (by simp only [a0l] at hw ⊢;tauto),?_⟩
   have ze:g2 (nw::a::r) l=b6 a.c l+g2 (nw::r) l:=by
    simp only [g2,a04,a1t];omega
   dsimp only at heq' ⊢;rw [ze];omega
 . have zc:=k9 lanes.length ((pz+(a.c&&&b.c)) - nw.c) a.c p.1 h.1
    (fun l hl=>by have:=(e l hl).2.1;have:=(h.2 l hl).1;omega)
   have zm:=k9 lanes.length (((pz+(a.c&&&b.c)) - nw.c) - a.c) b.c zc.1 i.1
    (fun l hl=>by rw [zc.2 l hl];have:=(e l hl).2.1;have:=(h.2 l hl).1;have:=(i.2 l hl).1;omega)
   refine ⟨zm.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=j l hl;have zr:=(e l hl).1;have zw:=(e l hl).2.1;have zq:=(h.2 l hl).1;have zp:=(i.2 l hl).1;rw [zm.2 l hl,zc.2 l hl];refine ⟨by omega,u',un',av',hun',hr',hav',?_⟩
   have ze:g2 (nw::a::b::r) l=b6 a.c l+b6 b.c l+g2 (nw::r) l:=by
    simp only [g2,a04,a1t];omega
   dsimp only at heq' ⊢;rw [ze];omega
lemma Tz {M:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (v:∀ p ∈ lanes,p.1&&&M=p.1)
  {k pz:ℕ} {ws r:List J} {a nw:J}
  (z2:d5 M pairs lanes a)
  (z0:nw.tt=M^^^a.tt) (za:nw.c=a.c)
  (z:nw.tt ∈ f2 M a.tt)
  (t:ws.Perm (a::r))
  (n:q3 avM_fn lanes (k+1) 1 pz ws)
  (j:∀ l < lanes.length,32 <= b6 pz l)
  (keepA:Bool) :
  let pz0:=pz - a.c
  let pz':=if keepA then pz0 - a.c else pz0
  let cws:=if keepA then nw::a::r else nw::r
  q3 avM_fn lanes k 0 pz' cws /\
  (pz0 < 64^lanes.length/\∀ l < lanes.length,b6 pz0 l <= 62/\b6 pz0 l=b6 pz l - b6 a.c l):=by
 have h:=p8 z2
 have e:=k9 lanes.length pz a.c n.1 h.1 (fun l hl=>by
  have:=j l hl;have:=(h.2 l hl).1;omega)
 have i:∀ l (hl:l < lanes.length),
   let M_l:=(lanes.getD l (0,0)).1;let lb_l:=(lanes.getD l (0,0)).2
   ∃ u' un':ℕ,∃ av':Finset ℕ,
    un'+0 <= 1 /\
    l4 (e7 M_l) (f2 M_l) u' un' (avM_fn M_l) av' /\
    (∀ w ∈ (nw::a::r),j0 M_l av' (w.tt&&&M_l)) /\
    b6 (pz - a.c) l+lb_l+g2 (nw::r) l=32+u'+k:=by
  intro l hl
  have z1:lanes.getD l (0,0) ∈ lanes:=by
   rw [a05,a1g hl];exact a01 hl
  obtain ⟨_,u,un,av,hun,s,f,heq⟩:=n.2 l hl;have m:a ∈ ws:=t.mem_iff.mpr (by simp);have q:∀ x ∈ r,x ∈ ws:=fun x hx=>t.mem_iff.mpr (by simp [hx])
  have hsum_ws:g2 ws l=b6 a.c l+g2 r l:=by
   rw [Dy t l];simp only [g2,a04,a1t]
  have hsum_nwr:g2 (nw::r) l=b6 a.c l+g2 r l:=by
   simp only [g2,a04,a1t,za]
  have hca1:=(h.2 l hl).1;have zc:=j l hl;rw [e.2 l hl]
  by_cases hca0:b6 a.c l=0
  . rcases Dg (v _ z1) av (f a m) z with o | ⟨a',ha',hz'⟩
    . refine ⟨u+1,un,av,by omega,Da s,?_,by omega⟩;intro w hw;simp only [a0l] at hw;rcases hw with rfl | hwa | y
      . exact o
      . rw [hwa];exact f a m
      . exact f w (q w y)
    . refine ⟨u+1,un+1,insert (nw.tt&&&(lanes.getD l (0,0)).1) av,by omega,De s ha' hz',?_,by omega⟩;intro w hw;simp only [a0l] at hw;rcases hw with rfl | hwa | y
      . exact a0c (a0c (a1l _ _))
      . rw [hwa];rcases f a m with h0 | h1 | hm
        . exact a0d h0
        . exact a0c (a0d h1)
        . exact a0c (a0c (a1p hm))
      . rcases f w (q w y) with h0 | h1 | hm
        . exact a0d h0
        . exact a0c (a0d h1)
        . exact a0c (a0c (a1p hm))
  . have hca1':b6 a.c l=1:=by omega
    have o:j0 (lanes.getD l (0,0)).1 av (nw.tt&&&(lanes.getD l (0,0)).1):=by
     rw [z0,H1 (v _ z1)];rcases (t6 _ _).mp ((h.2 l hl).2 hca1') with h0 | h1
     . right;left;rw [h0,Nat.xor_zero]
     . left;rw [h1,Nat.xor_self]
    refine ⟨u,un,av,by omega,s,?_,by omega⟩;intro w hw;simp only [a0l] at hw;rcases hw with rfl | hwa | y
    . exact o
    . rw [hwa];exact f a m
    . exact f w (q w y)
 refine ⟨?_,e.1,fun l hl=>⟨by rw [e.2 l hl];have:=(n.2 l hl).1;omega,e.2 l hl⟩⟩
 cases keepA <;> simp only [↓reduceIte,ac]
 . refine ⟨e.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=i l hl
   exact ⟨by rw [e.2 l hl];have:=(n.2 l hl).1;omega,u',un',av',hun',hr',
    fun w hw=>hav' w (by simp only [a0l] at hw ⊢;tauto),heq'⟩
 . have zb:=k9 lanes.length (pz - a.c) a.c e.1 h.1
    (fun l hl=>by rw [e.2 l hl];have:=j l hl;have:=(h.2 l hl).1;omega)
   refine ⟨zb.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=i l hl;have h62:=(n.2 l hl).1;have zc:=j l hl;have hca:=(h.2 l hl).1;rw [zb.2 l hl,e.2 l hl];refine ⟨by omega,u',un',av',hun',hr',hav',?_⟩
   have hsc:g2 (nw::a::r) l=b6 a.c l+g2 (nw::r) l:=by
    simp only [g2,a04,a1t];omega
   rw [e.2 l hl] at heq';omega
lemma Dr {M:ℕ} {pairs lanes:List (ℕ×ℕ)} {ws:List J} {zlo zhi:ℕ}
  (e:∀ w ∈ ws,d5 M pairs lanes w)
  (hlo:∀ r,pairs.length <= r->zlo.testBit r=false)
  (hhi:∀ r,pairs.length <= r->zhi.testBit r=false)
  (h:lor (b5 ws) (land zlo (xor zlo zhi))=2^pairs.length - 1) :
  lor (b5 ws) (xor zlo zhi)=2^pairs.length - 1:=by
 apply ar;intro r;rw [h7,aq,au]
 by_cases hr:r < pairs.length
 . simp only [hr,decide_true,ad];have hb:=congrArg (fun x=>x.testBit r) h;rw [h7,i2,aq,ap,au] at hb;simp only [hr,decide_true,ad,af] at hb;rcases hb with h1 | ⟨_,h2⟩
   . exact a0d h1
   . exact a0c h2
 . simp only [hr,decide_false]
   have h1:(b5 ws).testBit r=false:=by
    rw [l9,l3];simp only [a2e];intro w hw;change ¬ w.s0.testBit r=true;rw [l7 (e w hw)];simp [hr]
   have h2:(xor zlo zhi).testBit r=false:=by
    rw [r5,a0p,hlo r (a1i hr),hhi r (a1i hr)];rfl
   rw [h1,h2];rfl
theorem U3 {M:ℕ} {pairs lanes:List (ℕ×ℕ)}
  (i f sz ls pz:ℕ) (allowKeep:Bool) (l:ℕ->ℕ->List J->Bool) (ws:List J)
  (z:∀ w ∈ ws,d5 M pairs lanes w)
  (z2:sz <= f) (zc:allowKeep=ble (a0b sz) f) :
  ∀ rem e,
   ws=e.reverse++rem ->
   (u3 M (2^pairs.length - 1) i f sz ls pz ws rem e (b5 e)).any (fun s=>l s.ls s.pz s.ws)=true ->
    B6 M (2^pairs.length - 1) i (b5 ws) ls pz allowKeep l ws rem e=true:=by
 have v:ble sz f=true:=a0h.mpr z2;intro rem;induction rem with
 | nil=>intro _ _ h;cases h
 | cons a m ih =>
  intro e u h;simp only [u3,ao,ad] at h;change b8 _ (B6 M (2^pairs.length - 1) i (b5 ws) ls pz allowKeep l ws m (a::e))=true;rw [d6,ad];rcases h with h1 | h2
  . left;unfold D8 at h1
    cases hp':A3 ls a.tt (xor M a.tt)
    . simp only [hp',ah,↓reduceIte,a0q,ac] at h1
    cases hg':beq (land (a0f pz a.c) i) i
    . simp only [hp',hg',ag,ah,ac,↓reduceIte,a0q] at h1
    cases hf':r9 M (xor M a.tt) ws
    . simp only [hp',hg',hf',ag,ah,ac,↓reduceIte,a0q] at h1
    simp only [hp',hg',hf',ag,ac,↓reduceIte,ao,k0,List.any_cons,a0q,a1s,v,ai,<- zc,l9,ad] at h1;simp only [a8,d7,j6,d6,l9]
    have o:beq (lor (b7 false ws) a.s1) (2^pairs.length - 1)=true:=by
     have y:a ∈ ws:=u ▸ by simp
     have n:=z a y
     have za:∀ r,pairs.length <= r->(b7 false ws|||a.s1).testBit r=false:=fun r hr=>by
      rw [aq,l3,l8 n]
      have h1:ws.any (fun w=>(e2 false w).testBit r)=false:=by
       simp only [a2e];intro w hw;change ¬ w.s0.testBit r=true;rw [l7 (z w hw)];simp [show ¬ r < pairs.length by omega]
      simp [h1,show ¬ r < pairs.length by omega]
     have k:∀ (x:ℕ),lor (lor (b7 false e) (b7 false m)) a.a0=x ->
       (x=2^pairs.length - 1\/lor x a.s0=2^pairs.length - 1) ->
       lor (b7 false ws) a.s1=2^pairs.length - 1:=by
      intro x hx t;apply ar;intro r;rw [h7,au]
      by_cases hr:r < pairs.length
      . simp only [hr,decide_true]
        have q:(x|||a.s0).testBit r=true:=by
         rcases t with rfl | t
         . rw [aq,au];simp [hr]
         . rw [<- h7,t,au];simp [hr]
        rw [<- hx] at q
        have p:b7 false ws|||a.s1=((b7 false e|||b7 false m)|||a.a0)|||a.s0:=by
         rw [u,y9,V3,m3,<- Vu n];apply ar;intro j;simp only [aq,e2,d7]
         cases (b7 false e).testBit j <;> cases (b7 false m).testBit j <;> cases a.s0.testBit j <;> cases a.a0.testBit j <;> rfl
        rw [p];exact q
      . simp only [hr,decide_false];exact za r (a1i hr)
     apply a0e.mpr;rcases h1 with hd | hk
     . have hb:=(ae.mp hd).1;exact k _ rfl (a0d (a0e.mp hb))
     . have hb:=(ae.mp (ae.mp hk).1).2;exact k _ rfl (a0c (a0e.mp hb))
    simp only [o,hp',hg',hf',↓reduceIte];rw [ad];rcases h1 with hd | hk
    . left;obtain ⟨hb,hn⟩:=ae.mp hd;simp only [hb,hn,↓reduceIte]
    . right;obtain ⟨h1',hn⟩:=ae.mp hk;obtain ⟨h2',zb⟩:=ae.mp h1';obtain ⟨ha,z0⟩:=ae.mp h2';simp only [ha,z0,zb,hn,↓reduceIte]
  . right
    have z1:b5 (a::e)=lor (b5 e) a.s0:=by
     change a.s0|||b5 e=b5 e|||a.s0;exact a0o _ _
    rw [<- z1] at h2;exact ih (a::e) (by simpa [a0t,a0s] using u) h2
theorem Vs {M:ℕ} {pairs lanes:List (ℕ×ℕ)} (f e sz ls pz:ℕ)
  (o:ℕ->ℕ->List J->Bool) (ws:List J)
  (zi:(ws.map J.tt).Nodup) (z:∀ w ∈ ws,d5 M pairs lanes w) (zh:a0b sz=e) :
  (i0 M (2^pairs.length - 1) f true e sz ls pz ws ws [] 0).any (fun s=>o s.ls s.pz s.ws)=true ->
   I2 M (2^pairs.length - 1) f (shiftRight f 5) (b5 ws) ls pz o ws (e5 ws)=true:=by
 have za:ble (a0f sz 1) e=true:=a0h.mpr (by change sz - 1 <= e;omega);have z2:ble sz e=true:=a0h.mpr (by omega);have z1:ble (a0b sz) e=true:=a0h.mpr (by omega);have zd:beq sz e=false:=by cases h:beq sz e with | false=>rfl | true=>have:=a0e.mp h;omega
 have zc:beq (a0b sz) e=true:=a0e.mpr zh;have zb:beq (a0b (a0b sz)) e=false:=by cases h:beq (a0b (a0b sz)) e with | false=>rfl | true=>have:=a0e.mp h;omega
 have x:∀ (p:Bool) a b k l i,
   ws=k.reverse++a::(l.reverse++b::i) ->
   (j1 M (2^pairs.length - 1) f true e sz ls pz ws a b a.s1 b.s1 (lor (b3 k) (b3 l)) (g3 k l i) i p).any (fun s=>o s.ls s.pz s.ws)=true ->
   h8 ls a.tt b.tt (if p then lor a.tt b.tt else land a.tt b.tt)=true /\
   z5 M (2^pairs.length - 1) f pz o ws p a b k l i=true:=by
  intro p a b k l i q h;have n:d5 M pairs lanes a:=z a (q ▸ by simp)
  have m:d5 M pairs lanes b:=z b (q ▸ by simp)
  cases p <;> (
   unfold j1 at h
   simp only [ac,↓reduceIte,za,z2,z1,zd,zc,zb,
    ah,ai,aj,ak,al,an,k5] at h
   first
   | (
    cases j:h8 ls a.tt b.tt (land a.tt b.tt)
    . simp only [j,ah,↓reduceIte,a0q,ac] at h
    cases t:beq (land (a0f pz (lor (land a.a b.nc) (land b.a a.nc))) f) f
    . simp only [j,t,ag,ah,ac,↓reduceIte,a0q] at h
    cases hf:j7 (land a.tt b.tt) ws
    . simp only [j,t,hf,ag,ah,ac,↓reduceIte,a0q] at h
    simp only [j,t,hf,ag,ac,↓reduceIte,ao,k0,k3,ad] at h)
   | (
    cases j:h8 ls a.tt b.tt (lor a.tt b.tt)
    . simp only [j,ah,↓reduceIte,a0q,ac] at h
    cases t:beq (land (a0f pz (lor (land a.b b.nc) (land b.b a.nc))) f) f
    . simp only [j,t,ag,ah,ac,↓reduceIte,a0q] at h
    cases hf:j8 M (lor a.tt b.tt) ws
    . simp only [j,t,hf,ag,ah,ac,↓reduceIte,a0q] at h
    simp only [j,t,hf,ag,ac,↓reduceIte,ao,k0,k3,ad] at h)
   refine ⟨j,?_⟩;simp only [z5,ac,↓reduceIte];rw [a8];apply g9 t;rw [a8,a8,a8,a8,a8,d6,d6,d6,ad,ad,ad];rcases h with ((h1 | h2) | h3) | h4
   . left;obtain ⟨hb,hn⟩:=ae.mp h1;simp only [<- k5] at hb;apply g9 hb;apply g9 hf;rw [a8,a8]
     (first | unfold g6 | unfold g7);simp only [a8,j6,i7];exact hn
   . right;left;obtain ⟨h1',h2'⟩:=ae.mp h2;obtain ⟨h1'',v⟩:=ae.mp h1';obtain ⟨zg,hb⟩:=ae.mp h1'';obtain ⟨u,hn⟩:=ae.mp h2';simp only [<- k5] at hb;apply g9 hb;rw [a8];apply g9 zg;rw [a8,a8];simp only [<- k5] at v;apply g9 v
     first
     | (have hd:=y4 (2^pairs.length - 1) (f3 f false a b) a k l (e5 i);simp only [f3,ac,↓reduceIte,i7] at hd;rw [<- hd] at u)
     | (have hd:=y4 (2^pairs.length - 1) (f3 f true a b) a k l (e5 i);simp only [f3,ac,↓reduceIte,i7] at hd;rw [<- hd] at u)
     apply g9 u;apply g9 hf;(first | unfold g6 | unfold g7);simp only [a8,j6,i7];exact hn
   . right;right;left;obtain ⟨h1',h2'⟩:=ae.mp h3;obtain ⟨h1'',v⟩:=ae.mp h1';obtain ⟨zf,hb⟩:=ae.mp h1'';obtain ⟨u,hn⟩:=ae.mp h2';simp only [<- k5] at hb;apply g9 hb;rw [a8];apply g9 zf;rw [a8,a8];simp only [<- k5] at v;apply g9 v
     first
     | (have hd:=y4 (2^pairs.length - 1) (f3 f false a b) b k l (e5 i);simp only [f3,ac,↓reduceIte,i7] at hd;rw [<- hd] at u)
     | (have hd:=y4 (2^pairs.length - 1) (f3 f true a b) b k l (e5 i);simp only [f3,ac,↓reduceIte,i7] at hd;rw [<- hd] at u)
     apply g9 u;apply g9 hf;(first | unfold g6 | unfold g7);simp only [a8,j6,i7];exact hn
   . right;right;right;obtain ⟨z0,h2'⟩:=ae.mp h4;obtain ⟨y,hn⟩:=ae.mp h2'
     first
     | (
      have hc:=(M3 (f3 f false a b) a b k l i).symm;simp only [f3,ac,↓reduceIte] at hc;rw [<- q] at hc;rw [<- hc] at y
      have ze:beq (lor (b5 ws) (xor (land a.lo b.lo) (land a.hi b.hi))) (2^pairs.length - 1)=true :=
       a0e.mpr (Dr z
        (fun r hr=>by have hn':¬ r < pairs.length:=(by omega);simp only [i2,ap,n.hlo,m.hlo,q0,hn',↓reduceDIte];rfl)
        (fun r hr=>by have hn':¬ r < pairs.length:=(by omega);simp only [i2,ap,n.hhi,m.hhi,p9,hn',↓reduceDIte];rfl)
        (a0e.mp y))
      apply g9 ze)
     | (
      have hc:=(M3 (f3 f true a b) a b k l i).symm;simp only [f3,ac,↓reduceIte] at hc;rw [<- q] at hc;rw [<- hc] at y
      have ze:beq (lor (b5 ws) (xor (lor a.lo b.lo) (lor a.hi b.hi))) (2^pairs.length - 1)=true :=
       a0e.mpr (Dr z
        (fun r hr=>by have hn':¬ r < pairs.length:=(by omega);simp only [h7,aq,n.hlo,m.hlo,q0,hn',↓reduceDIte];rfl)
        (fun r hr=>by have hn':¬ r < pairs.length:=(by omega);simp only [h7,aq,n.hhi,m.hhi,p9,hn',↓reduceDIte];rfl)
        (a0e.mp y))
      apply g9 ze)
     rw [a8];apply g9 y;rw [a8];apply g9 z0;apply g9 hf;rw [a8];(first | unfold g6 | unfold g7);simp only [a8,j6,i7];exact hn)
 unfold I2
 exact U2 M (2^pairs.length - 1) f e sz ls pz o ws zi _ _
  (fun a b k l i q h=>by
   have ⟨hp,hd⟩:=x false a b k l i q h;exact ⟨hp,by simpa only [z5,a8,ac,↓reduceIte] using hd⟩)
  (fun a b k l i q h=>by
   have ⟨hp,hd⟩:=x true a b k l i q h;exact ⟨hp,by simpa only [z5,a8,↓reduceIte] using hd⟩)
theorem Vr (m m60 f e ls pz:ℕ) (n:ℕ->ℕ->List J->Bool) (ws:List J)
  (zb:(ws.map J.tt).Nodup) :
  (i0 m m60 f true e e ls pz ws ws [] 0).any (fun s=>n s.ls s.pz s.ws)=true ->
   I1 m m60 f (shiftRight f 5) ls pz n ws (e5 ws)=true:=by
 have z:ble (a0f e 1) e=true:=a0h.mpr (by change e - 1 <= e;omega);have y:ble e e=true:=a0h.mpr (le_refl _);have x:ble (a0b e) e=false:=by cases h:ble (a0b e) e with | false=>rfl | true=>have:=a0h.mp h;omega
 have z1:beq e e=true:=a0e.mpr rfl;have z0:beq (a0b e) e=false:=by cases h:beq (a0b e) e with | false=>rfl | true=>have:=a0e.mp h;omega
 have r:∀ (o:Bool) a b k l i,
   ws=k.reverse++a::(l.reverse++b::i) ->
   (j1 m m60 f true e e ls pz ws a b a.s1 b.s1 (lor (b3 k) (b3 l)) (g3 k l i) i o).any (fun s=>n s.ls s.pz s.ws)=true ->
   h8 ls a.tt b.tt (if o then lor a.tt b.tt else land a.tt b.tt)=true /\
   z4 m m60 f pz n ws o a b k l i=true:=by
  intro o a b k l i _ h
  cases o <;> (
   unfold j1 at h
   simp only [ac,↓reduceIte,z,y,x,z1,z0,
    ah,ai,aj,ak,al,an,k5] at h
   first
   | (
    cases j:h8 ls a.tt b.tt (land a.tt b.tt)
    . simp only [j,ah,↓reduceIte,a0q,ac] at h
    cases p:beq (land (a0f pz (lor (land a.a b.nc) (land b.a a.nc))) f) f
    . simp only [j,p,ag,ah,ac,↓reduceIte,a0q] at h
    cases hf:j7 (land a.tt b.tt) ws
    . simp only [j,p,hf,ag,ah,ac,↓reduceIte,a0q] at h
    simp only [j,p,hf,ag,ac,↓reduceIte,ao,a0q,k0,k3,ad,a1s] at h)
   | (
    cases j:h8 ls a.tt b.tt (lor a.tt b.tt)
    . simp only [j,ah,↓reduceIte,a0q,ac] at h
    cases p:beq (land (a0f pz (lor (land a.b b.nc) (land b.b a.nc))) f) f
    . simp only [j,p,ag,ah,ac,↓reduceIte,a0q] at h
    cases hf:j8 m (lor a.tt b.tt) ws
    . simp only [j,p,hf,ag,ah,ac,↓reduceIte,a0q] at h
    simp only [j,p,hf,ag,ac,↓reduceIte,ao,a0q,k0,k3,ad,a1s] at h)
   refine ⟨j,?_⟩;simp only [z4,ac,↓reduceIte];rw [a8];apply g9 p;rw [a8,a8,a8,a8,a8,d6,d6,ad,ad];rcases h with (h1 | h2) | h3
   . left;obtain ⟨h1',h2'⟩:=ae.mp h1;obtain ⟨hb,u⟩:=ae.mp h1';obtain ⟨v,hn⟩:=ae.mp h2';rw [a8];simp only [<- k5] at hb;apply g9 hb;rw [a8];simp only [<- k5] at u;rw [<- d6] at u;apply g9 u
     first
     | (have hd:=M7 m60 (f3 f false a b) k l (e5 i);simp only [f3,ac,↓reduceIte,i7] at hd;rw [<- hd] at v)
     | (have hd:=M7 m60 (f3 f true a b) k l (e5 i);simp only [f3,ac,↓reduceIte,i7] at hd;rw [<- hd] at v)
     apply g9 v;apply g9 hf;(first | unfold g6 | unfold g7);simp only [a8,j6,i7];exact hn
   . right;left;obtain ⟨za,h2'⟩:=ae.mp h2;obtain ⟨q,hn⟩:=ae.mp h2'
     first
     | (have hc:=(y6 (f3 f false a b) a k l i).symm;simp only [f3,ac,↓reduceIte] at hc;rw [<- hc] at q)
     | (have hc:=(y6 (f3 f true a b) a k l i).symm;simp only [f3,ac,↓reduceIte] at hc;rw [<- hc] at q)
     apply g9 q;rw [a8];apply g9 za;apply g9 hf;rw [a8]
     (first | unfold g6 | unfold g7);simp only [a8,j6,i7];exact hn
   . right;right;obtain ⟨z2,h2'⟩:=ae.mp h3;obtain ⟨q,hn⟩:=ae.mp h2'
     first
     | (have hc:=(y6 (f3 f false a b) b k l i).symm;simp only [f3,ac,↓reduceIte] at hc;rw [<- hc] at q)
     | (have hc:=(y6 (f3 f true a b) b k l i).symm;simp only [f3,ac,↓reduceIte] at hc;rw [<- hc] at q)
     apply g9 q;rw [a8];apply g9 z2;apply g9 hf;rw [a8]
     (first | unfold g6 | unfold g7);simp only [a8,j6,i7];exact hn)
 unfold I1
 exact U2 m m60 f e e ls pz n ws zb _ _
  (fun a b k l i t h=>by
   have ⟨hp,hd⟩:=r false a b k l i t h;exact ⟨hp,by simpa only [z4,a8,ac,↓reduceIte] using hd⟩)
  (fun a b k l i t h=>by
   have ⟨hp,hd⟩:=r true a b k l i t h;exact ⟨hp,by simpa only [z4,a8,↓reduceIte] using hd⟩)
theorem Vt (k m60 f e sz ls pz:ℕ) (n:ℕ->ℕ->List J->Bool) (ws:List J)
  (z2:(ws.map J.tt).Nodup) (hsz:a0b sz < e) :
  (i0 k m60 f true e sz ls pz ws ws [] 0).any (fun s=>n s.ls s.pz s.ws)=true ->
   I3 k m60 f (shiftRight f 5) ls pz (beq (a0b (a0b sz)) e) n ws (e5 ws)=true:=by
 have x:ble (a0f sz 1) e=true:=a0h.mpr (by change sz - 1 <= e;omega);have v:ble sz e=true:=a0h.mpr (by omega);have u:ble (a0b sz) e=true:=a0h.mpr (by omega);have z:beq sz e=false:=by cases h:beq sz e with | false=>rfl | true=>have:=a0e.mp h;omega
 have y:beq (a0b sz) e=false:=by cases h:beq (a0b sz) e with | false=>rfl | true=>have:=a0e.mp h;omega
 have q:∀ (o:Bool) a b l m j,
   ws=l.reverse++a::(m.reverse++b::j) ->
   (j1 k m60 f true e sz ls pz ws a b a.s1 b.s1 (lor (b3 l) (b3 m)) (g3 l m j) j o).any (fun s=>n s.ls s.pz s.ws)=true ->
   h8 ls a.tt b.tt (if o then lor a.tt b.tt else land a.tt b.tt)=true /\
   z6 k m60 f e sz pz n ws o a b l m j=true:=by
  intro o a b l m j _ h
  cases o <;> (
   unfold j1 at h
   simp only [ac,↓reduceIte,x,v,u,z,y,
    ah,ai,aj,ak,al,an,k5] at h
   first
   | (
    cases i:h8 ls a.tt b.tt (land a.tt b.tt)
    . simp only [i,ah,↓reduceIte,a0q,ac] at h
    cases p:beq (land (a0f pz (lor (land a.a b.nc) (land b.a a.nc))) f) f
    . simp only [i,p,ag,ah,ac,↓reduceIte,a0q] at h
    cases hf:j7 (land a.tt b.tt) ws
    . simp only [i,p,hf,ag,ah,ac,↓reduceIte,a0q] at h
    simp only [i,p,hf,ag,ac,↓reduceIte,ao,k0,k3,ad] at h)
   | (
    cases i:h8 ls a.tt b.tt (lor a.tt b.tt)
    . simp only [i,ah,↓reduceIte,a0q,ac] at h
    cases p:beq (land (a0f pz (lor (land a.b b.nc) (land b.b a.nc))) f) f
    . simp only [i,p,ag,ah,ac,↓reduceIte,a0q] at h
    cases hf:j8 k (lor a.tt b.tt) ws
    . simp only [i,p,hf,ag,ah,ac,↓reduceIte,a0q] at h
    simp only [i,p,hf,ag,ac,↓reduceIte,ao,k0,k3,ad] at h)
   refine ⟨i,?_⟩;simp only [z6,ac,↓reduceIte];rw [a8];apply g9 p;rw [a8,a8,a8,a8,d6,d6,d6,ad,ad,ad];rcases h with ((h1 | h2) | h3) | h4
   . left;obtain ⟨hb,hn⟩:=ae.mp h1;simp only [<- k5] at hb;apply g9 hb;apply g9 hf;rw [a8,a8]
     (first | unfold g6 | unfold g7);simp only [a8,j6,i7];exact hn
   . right;left;obtain ⟨h1',hn⟩:=ae.mp h2;obtain ⟨z1,hb⟩:=ae.mp h1';simp only [<- k5] at hb;apply g9 hb;rw [a8];apply g9 z1;apply g9 hf;rw [a8,a8]
     (first | unfold g6 | unfold g7);simp only [a8,j6,i7];exact hn
   . right;right;left;obtain ⟨h1',hn⟩:=ae.mp h3;obtain ⟨z0,hb⟩:=ae.mp h1';simp only [<- k5] at hb;apply g9 hb;rw [a8];apply g9 z0;apply g9 hf;rw [a8,a8]
     (first | unfold g6 | unfold g7);simp only [a8,j6,i7];exact hn
   . right;right;right;obtain ⟨t,h2'⟩:=ae.mp h4;rw [a8];apply g9 t;apply g9 hf;rw [a8,a8]
     (first | unfold g6 | unfold g7);simp only [a8,j6,i7]
     cases hc:beq (a0b (a0b sz)) e
     . simp only [hc,ac,↓reduceIte] at h2' ⊢;exact h2'
     . simp only [hc,↓reduceIte] at h2' ⊢;obtain ⟨za,hn⟩:=ae.mp h2';exact g9 za hn)
 unfold I3
 exact U2 k m60 f e sz ls pz n ws z2 _ _
  (fun a b l m j r h=>by
   have ⟨hp,hd⟩:=q false a b l m j r h;exact ⟨hp,by simpa only [z6,a8,ac,↓reduceIte] using hd⟩)
  (fun a b l m j r h=>by
   have ⟨hp,hd⟩:=q true a b l m j r h;exact ⟨hp,by simpa only [z6,a8,↓reduceIte] using hd⟩)
theorem Vo {M target:ℕ} {pairs lanes:List (ℕ×ℕ)} (m k:ℕ) (nb:Bool) (st0:g8)
  (p:(st0.ws.map J.tt).Nodup) (n:∀ w ∈ st0.ws,d5 M pairs lanes w)
  (s:st0.ws.length <= k+4) :
  (t8 target st0.ws||(m5 M (2^pairs.length - 1) (g1 lanes.length) (k+2) (nb,st0)).any
   (fun q=>i8 M target m (2^pairs.length - 1) (g1 lanes.length) (k+2) q.1 q.2.ls q.2.pz q.2.ws))=true ->
   i8 M target m (2^pairs.length - 1) (g1 lanes.length) (k+3) nb st0.ls st0.pz st0.ws=true:=by
 have o:ble (f9 st0.ws) (a0b (a0b (k+2)))=true:=by
  rw [v3];exact a0h.mpr s
 cases nb
 . unfold i8 m5;simp only [ac,↓reduceIte,ah,ak,M9];unfold O1;simp only [a8,d6,d7,O3,l9,o,↓reduceIte,ad];intro h;rcases h with hg | e
   . exact a0d hg
   . right
     cases hc:beq (b7 false st0.ws) (2^pairs.length - 1)
     . simp [hc] at e
     . simp only [hc,↓reduceIte,a10,a11,ac] at e ⊢
       cases l:beq (f9 st0.ws) (a0b (a0b (k+2)))
       . simp only [l,↓reduceIte,ac]
         have x:f9 st0.ws <= a0b (k+2):=by
          rw [v3] at l ⊢;have hne:st0.ws.length≠k+4:=fun he=>by rw [a0e.mpr he] at l;cases l
          omega
         rw [Du M (2^pairs.length - 1) (g1 lanes.length) (a0b (k+2)) (f9 st0.ws) st0.ls st0.pz _ st0.ws x];exact e
       . simp only [l,↓reduceIte];rw [a0e.mp l] at e;rw [N0 M (2^pairs.length - 1) (g1 lanes.length) (a0b (k+2)) st0.ls st0.pz _ st0.ws];exact e
 . unfold i8 m5;simp only [↓reduceIte,ag,al,M9];unfold O4;simp only [a8,d6,d7,O3,El,l9,o,↓reduceIte,ad];intro h;rcases h with hg | e
   . exact a0d hg
   . right
     cases f:beq (f9 st0.ws) (a0b (a0b (k+2)))
     . simp only [f,↓reduceIte,ac,ao,a10,a11,ad] at e ⊢;have r:f9 st0.ws≠k+4:=fun he=>by rw [a0e.mpr he] at f;cases f
       rw [v3] at r
       cases j:beq (f9 st0.ws) (a0b (k+2))
       . simp only [j,↓reduceIte,ac];have hne0:st0.ws.length≠k+3:=fun he=>by rw [v3,a0e.mpr he] at j;cases j
         cases i:beq (a0b (f9 st0.ws)) (a0b (k+2))
         . simp only [i,↓reduceIte,ac,ad];have hne1:a0b st0.ws.length≠k+3:=fun he=>by rw [v3,a0e.mpr he] at i;cases i
           have v:a0b (f9 st0.ws) < a0b (k+2):=by rw [v3];omega
           rcases e with hb | hu
           . left;exact Vt M (2^pairs.length - 1) (g1 lanes.length) (a0b (k+2)) (f9 st0.ws) st0.ls st0.pz _ st0.ws p v hb
           . right;rw [<- l9];exact U3 (g1 lanes.length) (a0b (k+2)) (f9 st0.ws) st0.ls st0.pz true _ st0.ws n (by rw [v3];omega) (a0h.mpr (by rw [v3];omega)).symm st0.ws [] rfl hu
         . simp only [i,↓reduceIte,ad];have t:a0b (f9 st0.ws)=a0b (k+2):=a0e.mp i;rcases e with hb | hu
           . left;rw [<- l9];exact Vs (g1 lanes.length) (a0b (k+2)) (f9 st0.ws) st0.ls st0.pz _ st0.ws p n t hb
           . right;rw [<- l9];exact U3 (g1 lanes.length) (a0b (k+2)) (f9 st0.ws) st0.ls st0.pz true _ st0.ws n (by rw [v3];omega) (a0h.mpr (by rw [v3];omega)).symm st0.ws [] rfl hu
       . simp only [j,↓reduceIte,ad];have u:f9 st0.ws=a0b (k+2):=a0e.mp j;rcases e with hb | hu
         . left;rw [u] at hb;exact Vr M (2^pairs.length - 1) (g1 lanes.length) (a0b (k+2)) st0.ls st0.pz _ st0.ws p hb
         . right
           have z:false=ble (a0b (f9 st0.ws)) (a0b (k+2)):=by
            cases y:ble (a0b (f9 st0.ws)) (a0b (k+2))
            . rfl
            . have:=a0h.mp y;omega
           rw [<- l9];exact U3 (g1 lanes.length) (a0b (k+2)) (f9 st0.ws) st0.ls st0.pz false _ st0.ws n (by omega) z st0.ws [] rfl hu
     . simp only [f,↓reduceIte] at e ⊢
       cases hc:beq (b7 false st0.ws) (2^pairs.length - 1)
       . simp [hc] at e
       . simp only [hc,↓reduceIte,a10,a11,ac] at e ⊢;rw [a0e.mp f] at e;rw [N0 M (2^pairs.length - 1) (g1 lanes.length) (a0b (k+2)) st0.ls st0.pz _ st0.ws];exact e
lemma Wm {M target:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  (xg:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1 <= p.2/\¬ j4 (e7 p.1) (f2 p.1) (target&&&p.1) (p.2 - 1) 1 (avM_fn p.1))
  {k ls pz:ℕ} {nb:Bool} {zs:List ℕ} {ws:List J}
  (xz:(ws.map J.tt).Nodup) (xw:∀ w ∈ ws,d5 M pairs lanes w)
  (xq:q3 avM_fn lanes (k+3) nb.toNat pz ws)
  (yy:m0 (e7 M) (f2 M) target nb.toNat ls zs (ws.map J.tt).toFinset)
  (uu:zs.length <= k+3) (vd:ws.map J.tt≠[target]) :
  ∃ (c:g8) (nb':Bool),
   (if !nb||beq ws.length (k+4) then
     b7 false ws=2^pairs.length - 1/\nb'=false /\
     c ∈ i0 M (2^pairs.length - 1) (g1 lanes.length) false (k+3) ws.length ls pz ws ws [] 0
    else
     (nb'=true/\c ∈ i0 M (2^pairs.length - 1) (g1 lanes.length) true (k+3) ws.length ls pz ws ws [] 0) \/
     (nb'=false/\c ∈ u3 M (2^pairs.length - 1) (g1 lanes.length) (k+3) ws.length ls pz ws ws [] 0)) /\
   ∃ zs',zs'.length <= k+2 /\
    (c.ws.map J.tt).Nodup/\(∀ w ∈ c.ws,d5 M pairs lanes w) /\
    q3 avM_fn lanes (k+2) nb'.toNat c.pz c.ws /\
    m0 (e7 M) (f2 M) target nb'.toNat c.ls zs' (c.ws.map J.tt).toFinset:=by
 have ur:=m7 yy
 cases zs with
 | nil =>
  obtain ⟨x,rfl,hx⟩:=M5 xz yy;exact absurd (by simp [hx]) vd
 | cons z zs' =>
  let m60:=2^pairs.length - 1;let gd:=g1 lanes.length
  have xo:∀ l < lanes.length,32 <= b6 pz l :=
   (y5 lanes.length pz xq.1).mp (G8 xg xz xw xq ur uu)
  have hle':zs'.length <= k+2:=by simp only [a0r] at uu;omega
  have zt:∀ (nu_c:ℕ) (f:Finset ℕ) (zo:i1 (e7 M) (f2 M) target nu_c zs' (insert z f))
    (chkT chkS:Bool) (cls cpz:ℕ) (cws:List J),
    (cws.map J.tt).Nodup->(∀ w ∈ cws,d5 M pairs lanes w) ->
    (cws.map J.tt).toFinset=insert z f ->
    (chkT=true->cws.length=k+3)->(chkS=true->cws.length=k+2) ->
    ⟨cls,cpz,cws⟩ ∈ A0 m60 chkT chkS cls cpz cws:=by
   intro nu_c f zo chkT chkS cls cpz cws hnc q z1 hT hS;unfold A0;cases chkT
   . simp only [ac,↓reduceIte]
     cases chkS
     . simp
     . have hd:=U1 hp hnc q (z1 ▸ zo) hle' (hS rfl);simp [hd,m60]
   . have h0:=B2 hp hnc q (z1 ▸ zo) hle' (hT rfl);simp [h0,m60]
  rcases yy with ⟨s',⟨⟨A,f,⟨a_tt,b_tt,ul,rfl,hz⟩,xt,xh,hs,rfl⟩,ze⟩ |
            ⟨va,⟨A,f,⟨a_tt,rfl,hz⟩,xt,xh,hs,rfl⟩,ze⟩⟩
  . have zo:=m7 ze;have xk:z ∉ f:=fun hm=>xh (hs ▸ a0v _ hm);have xc:=m8 zo;rw [a0n xk] at xc;have xv:a_tt ∈ ws.map J.tt:=a0j.mp (hs ▸ a0x _ (by simp));have uk:b_tt ∈ ws.map J.tt:=a0j.mp (hs ▸ a0x _ (by simp));obtain ⟨wa,yi,rfl⟩:=a0i.mp xv;obtain ⟨wb,yh,rfl⟩:=a0i.mp uk;have un:wa≠wb:=fun he=>ul (congrArg J.tt he)
    have go:∀ {d:Bool} {nu_out:ℕ} {a b:J} {l0 l1 o:List J},
      nu_out <= nb.toNat ->
      ws=l0++(a::(l1++(b::o))) ->
      (ws.map J.tt).toFinset=({a.tt,b.tt}:Finset ℕ) ∪ f ->
      z ∈ e7 M a.tt b.tt ->
      (ls=0\/ls=a.tt\/ls=b.tt\/ls < z) ->
      m0 (e7 M) (f2 M) target nu_out z zs' (insert z f) ->
      (∀ cws:List J,(cws.map J.tt).Nodup->(∀ w ∈ cws,d5 M pairs lanes w) ->
       (cws.map J.tt).toFinset=insert z f->b7 d cws=m60) ->
      ∃ c ∈ i0 M m60 gd d (k+3) ws.length ls pz ws ws [] 0,
       ∃ zs',zs'.length <= k+2 /\
        (c.ws.map J.tt).Nodup/\(∀ w ∈ c.ws,d5 M pairs lanes w) /\
        q3 avM_fn lanes (k+2) nu_out c.pz c.ws /\
        m0 (e7 M) (f2 M) target nu_out c.ls zs' (c.ws.map J.tt).toFinset:=by
     intro d nu_out a b l0 l1 o ug xb yu hz' yx zz uj;have m:=m7 zz;let r:=l0++l1++o
     have u:ws.Perm (a::b::r):=by
      rw [xb];have p1:(l0++(a::(l1++(b::o)))).Perm (a::(l0++(l1++(b::o)))):=a3d
      have p2:(l0++(l1++(b::o))).Perm (b::(l0++l1++o)):=by
       simpa [a0s] using (a3d (l₁:=l0++l1) (a:=b) (l₂:=o))
      exact p1.trans (p2.cons a)
     have xa:((a::b::r).map J.tt).Nodup:=(u.map J.tt).nodup_iff.mp xz;have xf:a.tt ∉ r.map J.tt:=fun hm=>(a0u.mp xa).1 (a1x _ hm);have yf:b.tt ∉ r.map J.tt:=(a0u.mp (a0u.mp xa).2).1;have zx:(r.map J.tt).Nodup:=(a0u.mp (a0u.mp xa).2).2;have hab':a.tt≠b.tt:=fun he=>(a0u.mp xa).1 (by simp [he]);have ud:ws.length=r.length+2:=by simpa using u.length_eq
     have z0:d5 M pairs lanes a:=xw a (u.mem_iff.mpr (by simp));have zw:d5 M pairs lanes b:=xw b (u.mem_iff.mpr (by simp));have zv:∀ w ∈ r,d5 M pairs lanes w:=fun w hw=>xw w (u.mem_iff.mpr (by simp [hw]));have t:=a0k.mp hz'
     have ui:r9 M z ws=true :=
      Dw t.2.1 t.2.2 (fun hm=>xh (a0j.mpr hm))
     have uf:h8 ls a.tt b.tt z=true:=Xy ls a.tt b.tt z yx
     have up:∃ e:Bool,z=if e then a.tt|||b.tt else a.tt&&&b.tt:=by
      simp only [a0g,a0m] at t;rcases t.1 with h | h
      . exact ⟨false,h⟩
      . exact ⟨true,h⟩
     obtain ⟨e,zn⟩:=up;let zlo:=if e then a.lo|||b.lo else a.lo&&&b.lo;let zhi:=if e then a.hi|||b.hi else a.hi&&&b.hi;let zs1:=zlo^^^zhi;let zs0:=zlo&&&zs1;let za:=if e then a.a&&&b.a else a.a|||b.a;let zb:=if e then a.b|||b.b else a.b&&&b.b;let zc:=za|||zb;let za0:=zs1^^^zs0;let znc:=m2 lanes.length^^^zc;let nw:J:=⟨z,zlo,zhi,zs0,zs1,za0,za,zb,zc,znc⟩
     have zk:d5 M pairs lanes nw:=by
      cases e <;> simp only [↓reduceIte,ac] at zn zlo zhi zs1 zs0 za zb zc nw ⊢
      . subst zn;exact Ya z0 zw
      . subst zn;exact Yx z0 zw
     have zp:∀ v,v ∈ r.map J.tt<->v ∈ f/\v≠a.tt/\v≠b.tt:=by
      intro v
      have ye:(ws.map J.tt).toFinset=insert a.tt (insert b.tt (r.map J.tt).toFinset):=by
       ext x;simp [(u.map J.tt).mem_iff]
      have he:v ∈ insert a.tt (insert b.tt (r.map J.tt).toFinset)<->v ∈ ({a.tt,b.tt}:Finset ℕ) ∪ f:=by
       rw [<- ye,<- yu]
      simp only [a0g,a12,a0m,a0j] at he;constructor
      . intro hv;have h1:v≠a.tt:=fun h=>xf (h ▸ hv);have h2:v≠b.tt:=fun h=>yf (h ▸ hv);rcases he.mp (a0c (a0c hv)) with (h | h) | hr
        . exact absurd h h1
        . exact absurd h h2
        . exact ⟨hr,h1,h2⟩
      . rintro ⟨hv,h1,h2⟩
        rcases he.mpr (a0c hv) with h | h | hr
        . exact absurd h h1
        . exact absurd h h2
        . exact hr
     let keepA:Bool:=decide (a.tt ∈ f);let keepB:Bool:=decide (b.tt ∈ f);let pz0:=(pz+(a.c&&&b.c)) - nw.c;have ya:=Tt (nw:=nw) e z0 zw zn rfl hz' u (Us xq ug) xo keepA keepB;have zf:=ya.1;have zg:=ya.2.1
     have yg:∃ cws cpz,
       cws=(match keepA,keepB with | false,false=>nw::r | true,false=>nw::a::r | false,true=>nw::b::r | true,true=>nw::a::b::r) /\
       cpz=(match keepA,keepB with | false,false=>pz0 | true,false=>pz0 - a.c | false,true=>pz0 - b.c | true,true=>(pz0 - a.c) - b.c) /\
       (cws.map J.tt).Nodup/\(∀ w ∈ cws,d5 M pairs lanes w) /\
       (cws.map J.tt).toFinset=insert z f/\cws.length <= k+3:=by
      have zu:z ∉ r.map J.tt:=fun hm=>xk (zp z |>.mp hm).1;have xr:z≠a.tt:=fun he=>xh (yu ▸ by simp [he])
      have yr:z≠b.tt:=fun he=>xh (yu ▸ by simp [he])
      cases zr:keepA <;> cases ym:keepB
      . have ha':a.tt ∉ f:=by simpa [keepA] using zr
        have hb':b.tt ∉ f:=by simpa [keepB] using ym
        have s:((nw::r).map J.tt).Nodup:=a0u.mpr ⟨zu,zx⟩
        have zi:((nw::r).map J.tt).toFinset=insert z f:=by
         ext v;simp only [a04,a17,a0g,a0j,zp,nw];constructor
         . rintro (rfl | ⟨hv,_,_⟩);exact a0d rfl;exact a0c hv
         . rintro (rfl | hv);exact a0d rfl
           exact a0c ⟨hv,fun h=>ha' (h ▸ hv),fun h=>hb' (h ▸ hv)⟩
        have n:(nw::r).length <= k+3:=by
         rw [<- a02 J.tt,<- a00 s,zi,a0n xk];omega
        exact ⟨nw::r,pz0,rfl,rfl,s,fun w hw=>by rcases a0l.mp hw with rfl | hw;exact zk;exact zv w hw,zi,n⟩
      . have ha':a.tt ∉ f:=by simpa [keepA] using zr
        have hb':b.tt ∈ f:=by simpa [keepB] using ym
        have s:((nw::b::r).map J.tt).Nodup :=
         a0u.mpr ⟨by simp [nw,yr,zu],a0u.mpr ⟨yf,zx⟩⟩
        have zi:((nw::b::r).map J.tt).toFinset=insert z f:=by
         ext v;simp only [a04,a17,a0g,a0j,zp,nw];constructor
         . rintro (rfl | rfl | ⟨hv,_,_⟩);exact a0d rfl;exact a0c hb';exact a0c hv
         . rintro (rfl | hv);exact a0d rfl
           by_cases h2:v=b.tt
           . exact a0c (a0d h2)
           . exact a0c (a0c ⟨hv,fun h=>ha' (h ▸ hv),h2⟩)
        have n:(nw::b::r).length <= k+3:=by
         rw [<- a02 J.tt,<- a00 s,zi,a0n xk];omega
        exact ⟨nw::b::r,pz0 - b.c,rfl,rfl,s,fun w hw=>by rcases a0l.mp hw with rfl | hw;exact zk;rcases a0l.mp hw with rfl | hw;exact zw;exact zv w hw,zi,n⟩
      . have ha':a.tt ∈ f:=by simpa [keepA] using zr
        have hb':b.tt ∉ f:=by simpa [keepB] using ym
        have s:((nw::a::r).map J.tt).Nodup :=
         a0u.mpr ⟨by simp [nw,xr,zu],a0u.mpr ⟨xf,zx⟩⟩
        have zi:((nw::a::r).map J.tt).toFinset=insert z f:=by
         ext v;simp only [a04,a17,a0g,a0j,zp,nw];constructor
         . rintro (rfl | rfl | ⟨hv,_,_⟩);exact a0d rfl;exact a0c ha';exact a0c hv
         . rintro (rfl | hv);exact a0d rfl
           by_cases h1:v=a.tt
           . exact a0c (a0d h1)
           . exact a0c (a0c ⟨hv,h1,fun h=>hb' (h ▸ hv)⟩)
        have n:(nw::a::r).length <= k+3:=by
         rw [<- a02 J.tt,<- a00 s,zi,a0n xk];omega
        exact ⟨nw::a::r,pz0 - a.c,rfl,rfl,s,fun w hw=>by rcases a0l.mp hw with rfl | hw;exact zk;rcases a0l.mp hw with rfl | hw;exact z0;exact zv w hw,zi,n⟩
      . have ha':a.tt ∈ f:=by simpa [keepA] using zr
        have hb':b.tt ∈ f:=by simpa [keepB] using ym
        have s:((nw::a::b::r).map J.tt).Nodup :=
         a0u.mpr ⟨by simp [nw,xr,yr,zu],a0u.mpr ⟨by simp [hab',xf],a0u.mpr ⟨yf,zx⟩⟩⟩
        have zi:((nw::a::b::r).map J.tt).toFinset=insert z f:=by
         ext v;simp only [a04,a17,a0g,a0j,zp,nw];constructor
         . rintro (rfl | rfl | rfl | ⟨hv,_,_⟩);exact a0d rfl;exact a0c ha';exact a0c hb';exact a0c hv
         . rintro (rfl | hv);exact a0d rfl
           by_cases h1:v=a.tt
           . exact a0c (a0d h1)
           . by_cases h2:v=b.tt
             . exact a0c (a0c (a0d h2))
             . exact a0c (a0c (a0c ⟨hv,h1,h2⟩))
        have n:(nw::a::b::r).length <= k+3:=by
         rw [<- a02 J.tt,<- a00 s,zi,a0n xk];omega
        exact ⟨nw::a::b::r,(pz0 - a.c) - b.c,rfl,rfl,s,fun w hw=>by rcases a0l.mp hw with rfl | hw;exact zk;rcases a0l.mp hw with rfl | hw;exact z0;rcases a0l.mp hw with rfl | hw;exact zw;exact zv w hw,zi,n⟩
     obtain ⟨cws,cpz,zm,zj,hnc,q,z1,n⟩:=yg;have hstep_inv':q3 avM_fn lanes (k+2) nu_out cpz cws:=by rw [zm,zj];exact zf
     have y:cpz&&&gd=gd:=G8 xg hnc q hstep_inv' (z1 ▸ m) hle'
     have xm:pz0&&&gd=gd:=by
      rw [y5 lanes.length pz0 zg];intro l hl;have yk:=(y5 lanes.length cpz hstep_inv'.1).mp y l hl
      have hsub_le:b6 cpz l <= b6 pz0 l:=by
       rw [zj];have zl:=p8 z0;have xj:=p8 zw
       have um:∀ j < lanes.length,31 <= b6 pz0 j:=by
        intro j hj;have hq:b6 pz0 j+b6 nw.c j=b6 pz j+b6 (a.c&&&b.c) j:=(ya.2.2 j hj).2;have:=xo j hj;have:=(p8 zk).2 j hj |>.1;omega
       cases keepA <;> cases keepB
       . exact le_refl _
       . rw [(k9 lanes.length pz0 b.c zg xj.1 (fun j hj=>by
          have:=um j hj;have:=(xj.2 j hj).1;omega)).2 l hl];omega
       . rw [(k9 lanes.length pz0 a.c zg zl.1 (fun j hj=>by
          have:=um j hj;have:=(zl.2 j hj).1;omega)).2 l hl];omega
       . have yv:=k9 lanes.length pz0 a.c zg zl.1 (fun j hj=>by
          have:=um j hj;have:=(zl.2 j hj).1;omega)
         have uz:=k9 lanes.length (pz0 - a.c) b.c yv.1 xj.1 (fun j hj=>by
          rw [yv.2 j hj];have:=um j hj;have:=(zl.2 j hj).1;have:=(xj.2 j hj).1;omega)
         rw [uz.2 l hl,yv.2 l hl];omega
      omega
     have u2:b7 d cws=m60:=uj cws hnc q z1
     have zq:lor (lor (lor 0 (b7 d l0)) (b7 d l1)) (b7 d o)=b7 d r:=by
      simp [r,y9,a1b]
     have uo:⟨z,cpz,cws⟩ ∈ j1 M m60 gd d (k+3) ws.length ls pz ws a b (e2 d a) (e2 d b)
       (lor (lor 0 (b7 d l0)) (b7 d l1)) r o e:=by
      unfold j1
      have hpor':h8 ls a.tt b.tt (if e then lor a.tt b.tt else land a.tt b.tt)=true:=by
       cases e <;> simp only [↓reduceIte,ac] at zn ⊢ <;> simpa [i2,h7,<- zn] using uf
      have hfr':(if e then j8 M z ws else j7 z ws)=true:=by
       cases e <;> simp only [↓reduceIte,ac]
       . exact Ty ui
       . exact Ue ui
      have uw:∀ p ∈ lanes,p.1≠0:=fun p hp h0=>(xg p hp).2.1 (by rw [h0,Nat.and_zero])
      have yw:(if e then a0f pz (lor (land a.b b.nc) (land b.b a.nc))
        else a0f pz (lor (land a.a b.nc) (land b.a a.nc)))=pz0:=by
       have h1:=Wj uw z0 zw xq.1 xo (fun l hl=>(xq.2 l hl).1) e;simpa [pz0,nw,zc,za,zb] using h1
      have yd:beq (land pz0 gd) gd=true:=a0e.mpr xm;simp only [hpor',yw,yd,ag,ac,↓reduceIte]
      have xe:lor (lor (lor (lor 0 (b7 d l0)) (b7 d l1)) (b7 d o)) (if d then zs1 else zs0) =
        e2 d nw|||b7 d r:=by
       rw [zq,h7,a0o];cases d <;> rfl
      have xu:(⟨if e then lor a.tt b.tt else land a.tt b.tt,
        if e then lor a.lo b.lo else land a.lo b.lo,
        if e then lor a.hi b.hi else land a.hi b.hi,
        land (if e then lor a.lo b.lo else land a.lo b.lo) (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi)),
        xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi),
        xor (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi)) (land (if e then lor a.lo b.lo else land a.lo b.lo) (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi))),
        if e then land a.a b.a else lor a.a b.a,
        if e then lor a.b b.b else land a.b b.b,
        lor (if e then land a.a b.a else lor a.a b.a) (if e then lor a.b b.b else land a.b b.b),
        xor (shiftRight gd 5) (lor (if e then land a.a b.a else lor a.a b.a) (if e then lor a.b b.b else land a.b b.b))⟩:J)=nw:=by
       have uy:gd>>>5=m2 lanes.length:=Ut lanes.length
       cases e <;> simp only [↓reduceIte,ac] at zn ⊢ <;> simp [nw,zn,zlo,zhi,zs1,zs0,za0,za,zb,zc,znc,uy,i2,h7,r5]
      have uq:(if e then lor a.tt b.tt else land a.tt b.tt)=z:=by
       cases e <;> simp [zn]
      have yp:land (if e then lor a.lo b.lo else land a.lo b.lo)
        (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi))=nw.s0:=by
       cases e <;> rfl
      have yq:xor (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi))
        (land (if e then lor a.lo b.lo else land a.lo b.lo) (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi)))=nw.a0:=by
       cases e <;> rfl
      have yo:lor (lor (lor (lor 0 (b7 d l0)) (b7 d l1)) (b7 d o))
        (if d then xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi)
         else land (if e then lor a.lo b.lo else land a.lo b.lo) (xor (if e then lor a.lo b.lo else land a.lo b.lo) (if e then lor a.hi b.hi else land a.hi b.hi))) =
        e2 d nw|||b7 d r:=by
       cases e <;> simpa [zlo,zhi,zs1,zs0,i2,h7,r5] using xe
      rw [xu,uq,yo,zq,yq,yp];simp only [hfr',ag,ac,↓reduceIte,a1e]
      cases zr:keepA <;> cases ym:keepB <;> simp only [zr,ym] at zm zj
      . subst zm;subst zj;left;left;left;have zh:ble (a0f ws.length 1) (k+3)=true:=a0h.mpr (by change ws.length - 1 <= k+3;simp at n;omega);have z2:beq (e2 d nw|||b7 d r) m60=true:=by simpa [a0e,m3] using u2
        have ux:(!(d&&beq ws.length (k+3))||(beq (lor (b7 d r) nw.s0) m60||beq (lor (b7 d r) nw.a0) m60))=true:=by
         cases ua:d&&beq ws.length (k+3)
         . simp
         . simp only [ag,al];obtain ⟨rfl,ut⟩:=ae.mp ua;have hlen0':=a0e.mp ut;exact Vg hp hnc q (z1 ▸ m) hle' (by simp;omega)
        simp only [zh,z2,ux,a2f,↓reduceIte]
        exact zt nu_out f m false (d&&beq ws.length (k+3)) z pz0 (nw::r) hnc q z1 (by simp)
         (fun h=>by have yn:=a0e.mp (ae.mp h).2;simp;omega)
      . subst zm;subst zj;left;right;have zh:ble ws.length (k+3)=true:=a0h.mpr (by simp at n;omega);have zy:beq (land (a0f pz0 b.c) gd) gd=true:=a0e.mpr y
        have z2:beq (lor (e2 d nw|||b7 d r) (e2 d b)) m60=true:=by
         rw [a0e,h7,<- u2,m3,m3];apply ar;intro i;simp only [aq]
         cases (e2 d nw).testBit i <;> cases (b7 d r).testBit i <;> cases (e2 d b).testBit i <;> rfl
        have ys:(!(d&&beq (a0b ws.length) (k+3))||v8 m60 (b7 d r) nw.s0 nw.a0 b.s0 b.a0)=true:=by
         cases ua:d&&beq (a0b ws.length) (k+3)
         . simp
         . simp only [ag,al];obtain ⟨rfl,yb⟩:=ae.mp ua;have hlen1':=a0e.mp yb;exact Dq hp hnc q (z1 ▸ m) hle' (by simp;omega)
        simp only [zh,zy,z2,ys,a2v,a2f,↓reduceIte]
        exact zt nu_out f m (d&&beq ws.length (k+3)) (d&&beq (a0b ws.length) (k+3)) z (pz0 - b.c) (nw::b::r) hnc q z1
         (fun h=>by have yn:=a0e.mp (ae.mp h).2;simp;omega)
         (fun h=>by have yn:=a0e.mp (ae.mp h).2;simp;omega)
      . subst zm;subst zj;left;left;right;have zh:ble ws.length (k+3)=true:=a0h.mpr (by simp at n;omega);have zy:beq (land (a0f pz0 a.c) gd) gd=true:=a0e.mpr y
        have z2:beq (lor (e2 d nw|||b7 d r) (e2 d a)) m60=true:=by
         rw [a0e,h7,<- u2,m3,m3];apply ar;intro i;simp only [aq]
         cases (e2 d nw).testBit i <;> cases (b7 d r).testBit i <;> cases (e2 d a).testBit i <;> rfl
        have ys:(!(d&&beq (a0b ws.length) (k+3))||v8 m60 (b7 d r) nw.s0 nw.a0 a.s0 a.a0)=true:=by
         cases ua:d&&beq (a0b ws.length) (k+3)
         . simp
         . simp only [ag,al];obtain ⟨rfl,yb⟩:=ae.mp ua;have hlen1':=a0e.mp yb;exact Dq hp hnc q (z1 ▸ m) hle' (by simp;omega)
        simp only [zh,zy,z2,ys,a2v,a2f,↓reduceIte]
        exact zt nu_out f m (d&&beq ws.length (k+3)) (d&&beq (a0b ws.length) (k+3)) z (pz0 - a.c) (nw::a::r) hnc q z1
         (fun h=>by have yn:=a0e.mp (ae.mp h).2;simp;omega)
         (fun h=>by have yn:=a0e.mp (ae.mp h).2;simp;omega)
      . subst zm;subst zj;right;have zh:ble (a0b ws.length) (k+3)=true:=a0h.mpr (by simp at n;omega);have zy:beq (land (a0f (a0f pz0 a.c) b.c) gd) gd=true:=a0e.mpr y;simp only [zh,zy,a2f,↓reduceIte]
        exact zt nu_out f m (d&&beq (a0b ws.length) (k+3)) (d&&beq (a0b (a0b ws.length)) (k+3)) z ((pz0 - a.c) - b.c) (nw::a::b::r) hnc q z1
         (fun h=>by have yn:=a0e.mp (ae.mp h).2;simp;omega)
         (fun h=>by have yn:=a0e.mp (ae.mp h).2;simp;omega)
     have yl:⟨z,cpz,cws⟩ ∈ i0 M m60 gd d (k+3) ws.length ls pz ws ws [] 0:=by
      have yt:⟨z,cpz,cws⟩ ∈ i0 M m60 gd d (k+3) ws.length ls pz ws (l0++(a::(l1++(b::o)))) [] 0:=by
       apply Ug l0 [] 0 l1 o ⟨z,cpz,cws⟩;have v1:g3 (l0.reverse++[]) l1.reverse o=r:=by simp [g3,r]
       rw [v1]
       cases e
       . exact a0d uo
       . exact a0c uo
      rwa [<- xb] at yt
     exact ⟨⟨z,cpz,cws⟩,yl,zs',hle',hnc,q,hstep_inv',z1 ▸ zz⟩
    have xn:ls=0\/ls=wa.tt\/ls=wb.tt\/ls < z:=by
     rcases xt with h0 | hm | us
     . exact a0d h0
     . simp only [a0g,a0m] at hm;rcases hm with h | h
       . exact a0c (a0d h)
       . exact a0c (a0c (a0d h))
     . exact a0c (a0c (a0c us))
    by_cases xd:(!nb||beq ws.length (k+4))=true
    . have xy:b7 false ws=m60:=by
       rcases Bool.or_eq_true_iff.mp xd with hnb0 | xs
       . cases nb with
         | false=>exact U5 hp xw ur
         | true=>simp at hnb0
       . exact B2 hp xz xw ur uu (a0e.mp xs)
      have zd:m0 (e7 M) (f2 M) target 0 z zs' (insert z f):=by
       rcases Bool.or_eq_true_iff.mp xd with hnb0 | xs
       . cases nb with
         | false=>simpa using ze
         | true=>simp at hnb0
       . have hlen_t:ws.length=k+4:=a0e.mp xs
         have hwr:ws.length <= f.card+2:=by
          rw [<- a02 J.tt,<- a00 xz,hs];have h1:=a1k ({wa.tt,wb.tt}:Finset ℕ) f;have h2:=a1o wa.tt {wb.tt};simp at h2;omega
         have uv:(insert z f).card=zs'.length+1:=by
          rw [a0n xk];omega
         exact Ub ze uv
      have xi:∀ (cws:List J),(cws.map J.tt).Nodup->(∀ w ∈ cws,d5 M pairs lanes w) ->
        (cws.map J.tt).toFinset=insert z f->b7 false cws=m60:=fun cws _ q z1 =>
       U5 hp q (z1 ▸ m7 zd)
      obtain ⟨l0,l1,o,xb | xb⟩:=Em yi yh un
      . obtain ⟨c,hc,rest_ex⟩:=go (d:=false) (nu_out:=0) (Nat.zero_le _) xb hs hz xn zd xi;exact ⟨c,false,by simp [xd,xy,hc,m60,gd],rest_ex⟩
      . obtain ⟨c,hc,rest_ex⟩:=go (d:=false) (nu_out:=0) (Nat.zero_le _) xb (by rw [hs,a25]) (Ej M wa.tt wb.tt ▸ hz) (by tauto) zd xi;exact ⟨c,false,by simp [xd,xy,hc,m60,gd],rest_ex⟩
    . have vb:nb=true:=by
       cases nb with
       | false=>simp at xd
       | true=>rfl
      subst vb
      have xx:beq ws.length (k+4)=false:=by
       cases hb:beq ws.length (k+4)
       . rfl
       . exfalso;exact xd (by simp [hb])
      obtain ⟨l0,l1,o,xb | xb⟩:=Em yi yh un
      . obtain ⟨c,hc,rest_ex⟩:=go (d:=true) (nu_out:=1) (le_refl _) xb hs hz xn ze (fun _ _ q z1=>D4 hp q (z1 ▸ zo));exact ⟨c,true,by simp [xx,hc,m60,gd],rest_ex⟩
      . obtain ⟨c,hc,rest_ex⟩:=go (d:=true) (nu_out:=1) (le_refl _) xb (by rw [hs,a25]) (Ej M wa.tt wb.tt ▸ hz) (by tauto) ze (fun _ _ q z1=>D4 hp q (z1 ▸ zo));exact ⟨c,true,by simp [xx,hc,m60,gd],rest_ex⟩
  . cases nb with
    | false=>simp at va
    | true =>
     have zd:m0 (e7 M) (f2 M) target 0 z zs' (insert z f):=by simpa using ze
     have xl:=m7 zd;have xk:z ∉ f:=fun hm=>xh (hs ▸ a0v _ hm);have xc:=m8 xl;rw [a0n xk] at xc;have xv:a_tt ∈ ws.map J.tt:=a0j.mp (hs ▸ a0x _ (by simp));obtain ⟨a,ub,rfl⟩:=a0i.mp xv;have t:=a0k.mp hz;have xp:z=M^^^a.tt:=a0m.mp t.1
     have uc:ws.length <= k+3:=by
      rw [<- a02 J.tt,<- a00 xz,hs];have:=a1k ({a.tt}:Finset ℕ) f;rw [a1d] at this;omega
     have ui:r9 M z ws=true :=
      Dw t.2.1 t.2.2 (fun hm=>xh (a0j.mpr hm))
     have ue:A3 ls a.tt z=true:=Xk ls a.tt z (by
      rcases xt with h0 | hm | us
      . exact a0d h0
      . exact a0c (a0d (a0m.mp hm))
      . exact a0c (a0c us))
     obtain ⟨l0,o,xb⟩:=a23 ub;let r:=l0++o;have u:ws.Perm (a::r):=by rw [xb];exact a3d
     have yj:((a::r).map J.tt).Nodup:=(u.map J.tt).nodup_iff.mp xz;have xf:a.tt ∉ r.map J.tt:=(a0u.mp yj).1;have zx:(r.map J.tt).Nodup:=(a0u.mp yj).2;have ud:ws.length=r.length+1:=by simpa using u.length_eq
     have z0:d5 M pairs lanes a:=xw a ub;have zv:∀ w ∈ r,d5 M pairs lanes w:=fun w hw=>xw w (u.mem_iff.mpr (by simp [hw]));let nw:J:=⟨z,m60^^^a.lo,m60^^^a.hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩
     have zk:d5 M pairs lanes nw:=by
      subst xp;exact Yb (fun pq h=>⟨(hp pq h).1,(hp pq h).2.2.1⟩) (fun p h=>(xg p h).1) z0
     have zp:∀ v,v ∈ r.map J.tt<->v ∈ f/\v≠a.tt:=by
      intro v
      have ye:(ws.map J.tt).toFinset=insert a.tt (r.map J.tt).toFinset:=by
       ext x;simp [(u.map J.tt).mem_iff]
      have he:v ∈ insert a.tt (r.map J.tt).toFinset<->v ∈ ({a.tt}:Finset ℕ) ∪ f:=by rw [<- ye,<- hs]
      simp only [a0g,a12,a0m,a0j] at he;constructor
      . intro hv;have uh:v≠a.tt:=fun h=>xf (h ▸ hv);rcases he.mp (a0c hv) with h1 | hr
        . exact absurd h1 uh
        . exact ⟨hr,uh⟩
      . rintro ⟨hv,uh⟩
        rcases he.mpr (a0c hv) with h1 | hr
        . exact absurd h1 uh
        . exact hr
     let keepA:Bool:=decide (a.tt ∈ f);have ya:=Tz (nw:=nw) (fun p h=>(xg p h).1) z0 xp rfl hz u xq xo keepA;have zf:=ya.1;have zg:=ya.2.1;have zu:z ∉ r.map J.tt:=fun hm=>xk (zp z |>.mp hm).1;have xr:z≠a.tt:=fun he=>xh (hs ▸ by simp [he])
     let cws:=if keepA then nw::a::r else nw::r;let cpz:=if keepA then (pz - a.c) - a.c else pz - a.c
     have s:(cws.map J.tt).Nodup:=by
      cases zr:keepA <;> simp only [cws,zr,↓reduceIte,ac]
      . exact a0u.mpr ⟨zu,zx⟩
      . exact a0u.mpr ⟨by simp [nw,xr,zu],a0u.mpr ⟨xf,zx⟩⟩
     have q:∀ w ∈ cws,d5 M pairs lanes w:=by
      cases zr:keepA <;> simp only [cws,zr,↓reduceIte,ac]
      . intro w hw;rcases a0l.mp hw with rfl | hw;exact zk;exact zv w hw
      . intro w hw;rcases a0l.mp hw with rfl | hw;exact zk;rcases a0l.mp hw with rfl | hw;exact z0;exact zv w hw
     have z1:(cws.map J.tt).toFinset=insert z f:=by
      cases zr:keepA <;> simp only [cws,zr,↓reduceIte,ac]
      . have ha':a.tt ∉ f:=by simpa [keepA] using zr
        ext v;simp only [a04,a17,a0g,a0j,zp,nw];constructor
        . rintro (rfl | ⟨hv,_⟩);exact a0d rfl;exact a0c hv
        . rintro (rfl | hv);exact a0d rfl;exact a0c ⟨hv,fun h=>ha' (h ▸ hv)⟩
      . have ha':a.tt ∈ f:=by simpa [keepA] using zr
        ext v;simp only [a04,a17,a0g,a0j,zp,nw];constructor
        . rintro (rfl | rfl | ⟨hv,_⟩);exact a0d rfl;exact a0c ha';exact a0c hv
        . rintro (rfl | hv);exact a0d rfl
          by_cases h1:v=a.tt
          . exact a0c (a0d h1)
          . exact a0c (a0c ⟨hv,h1⟩)
     have n:cws.length <= k+3:=by
      rw [<- a02 J.tt,<- a00 s,z1,a0n xk];omega
     have y:cpz&&&gd=gd:=G8 xg s q zf (z1 ▸ xl) hle'
     have xm:(pz - a.c)&&&gd=gd:=by
      rw [y5 lanes.length (pz - a.c) zg];intro l hl;have yk:=(y5 lanes.length cpz zf.1).mp y l hl
      cases zr:keepA <;> simp only [cpz,zr,↓reduceIte,ac] at yk
      . exact yk
      . have zl:=p8 z0
        have yv:=k9 lanes.length (pz - a.c) a.c zg zl.1
         (fun j hj=>by rw [(ya.2.2 j hj).2];have:=xo j hj;have:=(zl.2 j hj).1;omega)
        rw [yv.2 l hl] at yk;omega
     have yc:b7 false cws=m60:=U5 hp q (z1 ▸ xl)
     have zq:lor (lor 0 (b7 false l0)) (b7 false o)=b7 false r:=by
      simp [r,y9]
     have vc:⟨z,cpz,cws⟩ ∈ D8 M m60 gd (k+3) ws.length ls pz ws a (lor 0 (b7 false l0)) r o:=by
      unfold D8;have hpor':A3 ls a.tt (xor M a.tt)=true:=by simpa [r5,<- xp] using ue
      have hpz0':beq (land (a0f pz a.c) gd) gd=true:=a0e.mpr xm;have hfr':r9 M (xor M a.tt) ws=true:=by simpa [r5,<- xp] using ui
      simp only [hpor',ag,ac,↓reduceIte,hpz0',hfr',a1e]
      have xu:(⟨xor M a.tt,xor m60 a.lo,xor m60 a.hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩:J)=nw:=by
       simp [nw,xp,r5]
      have xe:lor (lor (lor 0 (b7 false l0)) (b7 false o)) a.a0 =
        e2 false nw|||b7 false r:=by
       rw [zq,h7,a0o];rfl
      rw [xu,xe,show xor M a.tt=z from xp.symm]
      cases zr:keepA <;> simp only [cws,cpz,zr,↓reduceIte,ac] at s q z1 n y yc ⊢
      . left;have zh:ble ws.length (k+3)=true:=a0h.mpr uc;have z2:beq (e2 false nw|||b7 false r) m60=true:=by simpa [a0e,m3] using yc
        simp [zh,z2]
      . right;have zh:ble (a0b ws.length) (k+3)=true:=a0h.mpr (by simp at n;omega);have zy:beq (land (a0f (a0f pz a.c) a.c) gd) gd=true:=a0e.mpr y
        have z2:beq (lor (e2 false nw|||b7 false r) a.s0) m60=true:=by
         rw [a0e,h7,<- yc,m3,m3];apply ar;intro i;simp only [aq]
         change ((e2 false nw).testBit i||(b7 false r).testBit i||(e2 false a).testBit i) =
             ((e2 false nw).testBit i||((e2 false a).testBit i||(b7 false r).testBit i))
         cases (e2 false nw).testBit i <;> cases (b7 false r).testBit i <;> cases (e2 false a).testBit i <;> rfl
        simp only [zh,zy,z2,a2f,↓reduceIte,List.mem_singleton];rfl
     have u1:⟨z,cpz,cws⟩ ∈ u3 M m60 gd (k+3) ws.length ls pz ws ws [] 0:=by
      have yt:⟨z,cpz,cws⟩ ∈ u3 M m60 gd (k+3) ws.length ls pz ws (l0++(a::o)) [] 0:=by
       apply Vl l0 [] 0 o ⟨z,cpz,cws⟩;simpa [r] using vc
      rwa [<- xb] at yt
     have yz:beq ws.length (k+4)=false:=by
      cases hb:beq ws.length (k+4)
      . rfl
      . have:=a0e.mp hb;omega
     exact ⟨⟨z,cpz,cws⟩,false,by simp [yz,u1,m60,gd],zs',hle',s,q,zf,z1 ▸ zd⟩
theorem Dn {M target:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (y:target≠0) (v:target≠M)
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  (u:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1 <= p.2/\¬ j4 (e7 p.1) (f2 p.1) (target&&&p.1) (p.2 - 1) 1 (avM_fn p.1)) :
  ∀ (k:ℕ) (nb:Bool) (ls pz:ℕ) (zs:List ℕ) (ws:List J),
   (ws.map J.tt).Nodup->(∀ w ∈ ws,d5 M pairs lanes w) ->
   q3 avM_fn lanes k nb.toNat pz ws ->
   m0 (e7 M) (f2 M) target nb.toNat ls zs (ws.map J.tt).toFinset ->
   zs.length <= k ->
   i8 M target (M^^^target) (2^pairs.length - 1) (g1 lanes.length) k nb ls pz ws=true:=by
 intro k;induction k with
 | zero =>
  intro nb ls pz zs ws f _ _ e h;have z0:zs=[]:=a2h (by omega);subst z0;obtain ⟨x,rfl,hx⟩:=M5 f e
  cases nb <;> simp [i8,v0,A4,Eh,hx]
 | succ k ih =>
  cases k with
  | zero =>
   intro nb ls pz zs ws f _ _ e h
   cases nb
   . unfold i8 v0;simp only [A4,ac,↓reduceIte];exact U6 f (m7 e) h
   . unfold i8 v0;simp only [A4,↓reduceIte];exact U6 f (m7 e) h
  | succ k =>
   cases k with
   | zero =>
    intro nb ls pz zs ws f o _ e h
    cases nb
    . unfold i8 v0;simp only [A4,ac,↓reduceIte];exact Dj f (fun w hw=>(o w hw).sub) y v (m7 e) h
    . unfold i8 v0;simp only [A4,↓reduceIte];exact Dj f (fun w hw=>(o w hw).sub) y v (m7 e) h
   | succ k =>
    intro nb ls pz zs ws f o z e h
    have m:ws.length <= k+4:=by
     have hc:=m8 (m7 e);rw [a00 f,a02] at hc;omega
    apply Vo (M:=M) (target:=target) (pairs:=pairs) (lanes:=lanes) (M^^^target) k nb ⟨ls,pz,ws⟩
     f o m
    rw [ad]
    by_cases hg:ws.map J.tt=[target]
    . left;simp [Eh,hg]
    . right;obtain ⟨c,nb',l,zs',hle',hnc,n,j,i⟩:=Wm hp u f o z e h hg;unfold m5;simp only [v3]
      by_cases q:(!nb||beq ws.length (k+4))=true
      . simp only [q,↓reduceIte] at l ⊢;obtain ⟨r,rfl,t⟩:=l;have s:beq (b7 false ws) (2^pairs.length - 1)=true:=a0e.mpr r;simp only [s,↓reduceIte,a10,a11,a0w];exact ⟨c,t,ih false c.ls c.pz zs' c.ws hnc n j i hle'⟩
      . simp only [q,ac,↓reduceIte,ao,a10,a11,ad,a0w] at l ⊢;rcases l with ⟨rfl,t⟩ | ⟨rfl,z1⟩
        . left;exact ⟨c,t,ih true c.ls c.pz zs' c.ws hnc n j i hle'⟩
        . right;exact ⟨c,z1,ih false c.ls c.pz zs' c.ws hnc n j i hle'⟩
def w8 (tt:ℕ):List (ℕ×ℕ)->ℕ
 | []=>0
 | (m,_)::rest=>(if beq (land tt m) 0 then 1 else 0)+64*w8 tt rest
def w9 (tt:ℕ):List (ℕ×ℕ)->ℕ
 | []=>0
 | (m,_)::rest=>(if beq (land tt m) m then 1 else 0)+64*w9 tt rest
lemma Um (tt:ℕ) (lanes:List (ℕ×ℕ)) :
  H6 (w8 tt lanes) lanes.length (fun l=>tt&&&(lanes.getD l (0,0)).1=0):=by
 induction lanes with
 | nil=>exact ⟨by simp [w8],fun l hl=>by simp at hl⟩
 | cons p e ih =>
  unfold w8;have f:(if beq (land tt p.1) 0 then 1 else 0) <= 1:=by split_ifs <;> decide
  refine ⟨?_,fun l hl=>?_⟩
  . simp only [a0r,a09,a1a];have:=ih.1;omega
  . cases l with
    | zero =>
     rw [n4];simp only [a2n]
     have hm:((if beq (land tt p.1) 0 then 1 else 0)+64*w8 tt e) % 64 =
       (if beq (land tt p.1) 0 then 1 else 0):=by omega
     rw [hm];refine ⟨f,fun he=>?_⟩;simpa [a0e,i2] using he
    | succ l =>
     rw [n3]
     have hd:((if beq (land tt p.1) 0 then 1 else 0)+64*w8 tt e)/64 =
       w8 tt e:=by omega
     rw [hd];simpa [a2o] using ih.2 l (a13 hl)
lemma Un (tt:ℕ) (lanes:List (ℕ×ℕ)) :
  H6 (w9 tt lanes) lanes.length (fun l=>tt&&&(lanes.getD l (0,0)).1=(lanes.getD l (0,0)).1):=by
 induction lanes with
 | nil=>exact ⟨by simp [w9],fun l hl=>by simp at hl⟩
 | cons p e ih =>
  unfold w9;have f:(if beq (land tt p.1) p.1 then 1 else 0) <= 1:=by split_ifs <;> decide
  refine ⟨?_,fun l hl=>?_⟩
  . simp only [a0r,a09,a1a];have:=ih.1;omega
  . cases l with
    | zero =>
     rw [n4];simp only [a2n]
     have hm:((if beq (land tt p.1) p.1 then 1 else 0)+64*w9 tt e) % 64 =
       (if beq (land tt p.1) p.1 then 1 else 0):=by omega
     rw [hm];refine ⟨f,fun he=>?_⟩;simpa [a0e,i2] using he
    | succ l =>
     rw [n3]
     have hd:((if beq (land tt p.1) p.1 then 1 else 0)+64*w9 tt e)/64 =
       w9 tt e:=by omega
     rw [hd];simpa [a2o] using ih.2 l (a13 hl)
lemma H5 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  {ws:List J} (o:∀ w ∈ ws,d5 M pairs lanes w) (i:ws.length <= 63) :
  e9 ws < 64^lanes.length /\
  ∀ l < lanes.length,b6 (e9 ws) l=g2 ws l/\g2 ws l <= ws.length:=by
 induction ws with
 | nil =>
  exact ⟨Nat.pos_of_ne_zero (by positivity),fun l _=>⟨by simp [e9,g2,O0],by simp [g2]⟩⟩
 | cons w e ih =>
  have k:=o w (by simp);have m:∀ x ∈ e,d5 M pairs lanes x:=fun x hx=>o x (a1x _ hx);have ⟨n,h⟩:=ih m (by simp only [a0r] at i;omega);have f:=p8 k
  have j:=U0 lanes.length w.c (e9 e) f.1 n (fun l hl=>by
   have:=(f.2 l hl).1;have:=(h l hl).1;have:=(h l hl).2;simp only [a0r] at i;omega)
  refine ⟨j.1,fun l hl=>?_⟩
  change b6 (w.c+e9 e) l=b6 w.c l+g2 e l /\
   b6 w.c l+g2 e l <= e.length+1
  rw [j.2 l hl,(h l hl).1];have:=(f.2 l hl).1;have:=(h l hl).2;exact ⟨rfl,by omega⟩
end Soundness
section CircP
def i3:ℕ:=36
def b4:ℕ:=68719476735
def h9:ℕ:=58062372361
lemma Xh:b4=2^i3 - 1:=by decide +kernel
lemma z3 (r:ℕ):b4.testBit r=decide (r < i3):=by
 rw [Xh,au]
def En:List (Fin 6×Fin 6):=[(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,0),(1,1),(1,2),(1,3),(1,4),(1,5),(2,0),(2,1),(2,2),(2,3),(2,4),(2,5),(3,0),(3,1),(3,2),(3,3),(3,4),(3,5),(4,0),(4,1),(4,2),(4,3),(4,4),(4,5),(5,0),(5,1),(5,2),(5,3),(5,4),(5,5)]
def Zx (p:Fin 6×Fin 6):List Bool:=PEqualNP.Represents.oneEach p.1 p.2
def x5:List (List Bool):=En.map Zx
def V:List ℕ:=[63,4032,258048,16515072,1056964608,67645734912,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040]
def G0 (M:ℕ):Finset ℕ:=(V.map (·&&&M)).toFinset.filter (fun w=>w≠0/\w≠M)
def a7 (M k:ℕ):Prop:=¬ j4 (e7 M) (f2 M) (h9&&&M) k 1 (G0 M)
def E4 (M:ℕ) (pairs:List (ℕ×ℕ)) (lanes:List (ℕ×ℕ)) (w:J):Bool :=
 beq (land w.tt M) w.tt&&!beq w.tt 0&&!beq w.tt M &&
 beq w.lo (q9 pairs w.tt)&&beq w.hi (q8 pairs w.tt) &&
 beq w.s1 (xor w.lo w.hi)&&beq w.s0 (land w.lo w.s1) &&
 beq w.a0 (xor w.s1 w.s0) &&
 beq w.a (w8 w.tt lanes)&&beq w.b (w9 w.tt lanes) &&
 beq w.c (lor w.a w.b)&&beq w.nc (xor (m2 lanes.length) w.c)
def G1 (pairs:List (ℕ×ℕ)) (lanes:List (ℕ×ℕ)) (w:ℕ):J :=
 let lo:=q9 pairs w
 let hi:=q8 pairs w
 let s1:=xor lo hi
 let s0:=land lo s1
 let a0:=xor s1 s0
 let a:=w8 w lanes
 let b:=w9 w lanes
 let c:=lor a b
 let nc:=xor (m2 lanes.length) c
 ⟨w,lo,hi,s0,s1,a0,a,b,c,nc⟩
def t7:List ℕ->List ℕ->List ℕ
 | [],acc=>acc.reverse
 | x::xs,acc=>if acc.contains x then t7 xs acc else t7 xs (x::acc)
lemma N9 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:J}
  (h:E4 M pairs lanes w=true):d5 M pairs lanes w:=by
 unfold E4 at h;simp only [af,a06,a0e,i2,h7,r5] at h;obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨e,_⟩,_⟩,hlo⟩,hhi⟩,hs1⟩,hs0⟩,ha0⟩,ha⟩,hb⟩,hc⟩,hnc⟩:=h;refine ⟨e,hlo,hhi,hs1,hs0,ha0,?_,?_,hc,hnc⟩
 . rw [ha];exact Um w.tt lanes
 . rw [hb];exact Un w.tt lanes
def step (w:List Bool) (g:Gate):List Bool :=
 w++[g.op.eval (g.inputs.map fun i=>w.getD i false)]
def f5 (J:List (List Bool)) (i:ℕ):ℕ:=v5 (J.map fun w=>w.getD i false)
theorem Vx (J:List (List Bool)) (i r:ℕ) :
  (J.map fun w=>w.getD i false).getD r false=(J.getD r []).getD i false:=by
 simp only [a05,a27];cases J[r]? <;> simp
theorem u9 (J:List (List Bool)) (i r:ℕ) :
  (f5 J i).testBit r=(J.getD r []).getD i false:=by
 rw [f5,W2,Vx]
theorem W8 {J:List (List Bool)} {r:ℕ} (h:r < J.length):J.getD r [] ∈ J:=by
 simp only [a05,a1g h,Option.getD_some];exact a01 h
theorem W7 {J:List (List Bool)} {r:ℕ} (h:J.length <= r):J.getD r []=[]:=by
 simp [a05,a3e h]
theorem Vz {w:List Bool} {g:Gate} {i:ℕ} (hi:i≠w.length) :
  (step w g).getD i false=w.getD i false:=by
 simp only [step,a05];rcases Nat.lt_or_gt_of_ne hi with h | h
 . rw [List.getElem?_append_left h]
 . rw [a3e (by simp;omega),a3e (by omega)]
theorem Vy {w:List Bool} {g:Gate} :
  (step w g).getD w.length false=g.op.eval (g.inputs.map fun i=>w.getD i false):=by
 simp [step,a05]
theorem Ef (J:List (List Bool)) (g:Gate) (r:ℕ) :
  (J.map (fun w=>step w g)).getD r []=if r < J.length then step (J.getD r []) g else []:=by
 simp only [a05,a27]
 by_cases h:r < J.length
 . simp [h]
 . simp [h]
theorem X2 {J:List (List Bool)} {L:ℕ} (hl:∀ w ∈ J,w.length=L) (g:Gate) {i:ℕ}
  (hi:i≠L):f5 (J.map (fun w=>step w g)) i=f5 J i:=by
 apply ar;intro r;rw [u9,u9,Ef]
 by_cases h:r < J.length
 . simp only [h,↓reduceIte];rw [Vz (by rw [hl _ (W8 h)];exact hi)]
 . simp only [h,↓reduceIte];rw [W7 (a1i h)]
theorem Wo {J:List (List Bool)} {L:ℕ} (hl:∀ w ∈ J,w.length=L) {i:ℕ}
  (hi:L <= i):f5 J i=0:=by
 apply ar;intro r;rw [u9,a15]
 by_cases h:r < J.length
 . exact List.getD_eq_default _ _ (by rw [hl _ (W8 h)];exact hi)
 . rw [W7 (a1i h)];rfl
theorem Xq {J:List (List Bool)} (hN:J.length=i3) (i r:ℕ) (hr:i3 <= r) :
  (f5 J i).testBit r=false:=by
 rw [u9,W7 (by omega)];rfl
lemma Ek {x:ℕ} (hx:∀ r,i3 <= r->x.testBit r=false):x&&&b4=x:=by
 apply ar;intro r;rw [ap,z3]
 by_cases h:r < i3 <;> simp [h];exact hx r (a1i h)
lemma Eo {x:ℕ} (hx:∀ r,i3 <= r->x.testBit r=false):x|||b4=b4:=by
 apply ar;intro r;rw [aq,z3]
 by_cases h:r < i3 <;> simp [h];exact hx r (a1i h)
def X4 (g:Gate):Prop :=
 g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)/\g.inputs.length <= 2
theorem x1 {J:List (List Bool)} {L:ℕ} (hl:∀ w ∈ J,w.length=L)
  (hN:J.length=i3) (g:Gate) (z:ℕ)
  (hz:∀ r,(r < i3->z.testBit r =
    g.op.eval (g.inputs.map fun i=>(J.getD r []).getD i false)) /\
   (i3 <= r->z.testBit r=false)) :
  f5 (J.map (fun w=>step w g)) L=z:=by
 apply ar;intro r;rw [u9,Ef]
 by_cases h:r < J.length
 . simp only [h,↓reduceIte];have:=Vy (w:=J.getD r []) (g:=g);rw [hl _ (W8 h)] at this;rw [this,(hz r).1 (hN ▸ h)]
 . simp only [h,↓reduceIte];rw [(hz r).2 (by omega)];rfl
def Eq:GateOp->Bool
 | GateOp.not=>true
 | _=>false
def v2 (gs:List Gate):ℕ :=
 (gs.filter fun g=>Eq g.op).length
lemma Tr (C:Circuit):v2 C.gates=PEqualNP.NotBracket.notCount C:=by
 unfold v2 PEqualNP.NotBracket.notCount;congr 1;apply List.filter_congr;intro g _
 cases g.op <;> rfl
theorem Wq {J:List (List Bool)} {L:ℕ} (hl:∀ w ∈ J,w.length=L)
  (hN:J.length=i3) (av:Finset ℕ) (e:∀ i,j0 b4 av (f5 J i))
  (g:Gate) (hg:X4 g) :
  ∃ z,(j0 b4 av z\/(∃ a ∈ av,∃ b ∈ av,a≠b/\z ∈ e7 b4 a b) \/
    (g.op=GateOp.not/\∃ a ∈ av,z ∈ f2 b4 a)) /\
   f5 (J.map (fun w=>step w g)) L=z:=by
 obtain ⟨op,inputs⟩:=g;obtain ⟨m,o⟩:=hg;simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at m;simp only at o;have hi:=Xq hN;have n:∀ r,i3 <= r->b4.testBit r=false:=fun r hr=>by rw [z3];simp;omega
 have hmk':∀ r,r < i3->b4.testBit r=true:=fun r hr=>by rw [z3];simp;omega
 match inputs,o with
 | [],_ =>
  rcases m with rfl | rfl | rfl
  . refine ⟨b4,a0d (a0c (a0d rfl)),x1 hl hN _ _ ?_⟩;intro r;exact ⟨fun hr=>by simp [hmk' r hr,GateOp.eval],n r⟩
  . refine ⟨0,a0d (a0d rfl),x1 hl hN _ _ ?_⟩;intro r;exact ⟨fun _=>by simp [GateOp.eval],fun _=>by simp⟩
  . refine ⟨b4,a0d (a0c (a0d rfl)),x1 hl hN _ _ ?_⟩;intro r;exact ⟨fun hr=>by simp [hmk' r hr,GateOp.eval],n r⟩
 | [i],_ =>
  rcases m with rfl | rfl | rfl
  . refine ⟨f5 J i,a0d (e i),x1 hl hN _ _ ?_⟩;intro r;exact ⟨fun _=>by simp [u9,GateOp.eval],hi i r⟩
  . refine ⟨f5 J i,a0d (e i),x1 hl hN _ _ ?_⟩;intro r;exact ⟨fun _=>by simp [u9,GateOp.eval],hi i r⟩
  . refine ⟨b4^^^f5 J i,?_,x1 hl hN _ _ ?_⟩
    . rcases e i with h0 | h1 | l
      . left;right;left;simp [h0]
      . left;left;simp [h1]
      . by_cases k:b4^^^f5 J i=0
        . exact a0d (a0d k)
        . by_cases f:b4^^^f5 J i=b4
          . exact a0d (a0c (a0d f))
          . exact a0c (a0c ⟨rfl,f5 J i,l,a0k.mpr ⟨a19 _,k,f⟩⟩)
    . intro r;exact ⟨fun hr=>by simp [a0p,hmk' r hr,u9,GateOp.eval],
       fun hr=>by simp [a0p,n r hr,hi i r hr]⟩
 | [i,j],_ =>
  rcases m with rfl | rfl | rfl
  . refine ⟨f5 J i&&&f5 J j,?_,x1 hl hN _ _ ?_⟩
    . by_cases k:f5 J i&&&f5 J j=0
      . exact a0d (a0d k)
      . by_cases f:f5 J i&&&f5 J j=b4
        . exact a0d (a0c (a0d f))
        . rcases e i with hi0 | hi1 | q
          . simp [hi0] at k
          . left;rw [hi1,a0y,Ek (hi j)];exact e j
          . rcases e j with hj0 | hj1 | p
            . simp [hj0] at k
            . left;rw [hj1,Ek (hi i)];exact e i
            . by_cases he:f5 J i=f5 J j
              . left;rw [he,a07];exact e j
              . exact a0c (a0d ⟨_,q,_,p,he,a0k.mpr ⟨by simp,k,f⟩⟩)
    . intro r;exact ⟨fun _=>by simp [u9,GateOp.eval],fun hr=>by simp [hi i r hr]⟩
  . refine ⟨f5 J i|||f5 J j,?_,x1 hl hN _ _ ?_⟩
    . by_cases k:f5 J i|||f5 J j=0
      . exact a0d (a0d k)
      . by_cases f:f5 J i|||f5 J j=b4
        . exact a0d (a0c (a0d f))
        . rcases e i with hi0 | hi1 | q
          . left;rw [hi0,Nat.zero_or];exact e j
          . rw [hi1,a0o,Eo (hi j)] at f;exact absurd rfl f
          . rcases e j with hj0 | hj1 | p
            . left;rw [hj0,a1r];exact e i
            . rw [hj1,Eo (hi i)] at f;exact absurd rfl f
            . by_cases he:f5 J i=f5 J j
              . left;rw [he,Nat.or_self];exact e j
              . exact a0c (a0d ⟨_,q,_,p,he,a0k.mpr ⟨by simp,k,f⟩⟩)
    . intro r;exact ⟨fun _=>by simp [u9,GateOp.eval],fun hr=>by simp [hi i r hr,hi j r hr]⟩
  . refine ⟨b4^^^f5 J i,?_,x1 hl hN _ _ ?_⟩
    . rcases e i with h0 | h1 | l
      . left;right;left;simp [h0]
      . left;left;simp [h1]
      . by_cases k:b4^^^f5 J i=0
        . exact a0d (a0d k)
        . by_cases f:b4^^^f5 J i=b4
          . exact a0d (a0c (a0d f))
          . exact a0c (a0c ⟨rfl,f5 J i,l,a0k.mpr ⟨a19 _,k,f⟩⟩)
    . intro r;exact ⟨fun hr=>by simp [a0p,hmk' r hr,u9,GateOp.eval],
       fun hr=>by simp [a0p,n r hr,hi i r hr]⟩
 | _::_::_::_,h=>simp at h
def H7 (gs:List Gate) (J:List (List Bool)):List (List Bool) :=
 gs.foldl (fun J g=>J.map (fun w=>step w g)) J
theorem Xa (gs:List Gate) :
  ∀ J,H7 gs J=J.map (fun w=>gs.foldl step w):=by
 induction gs with
 | nil=>intro J;simp [H7]
 | cons g gs ih=>intro J;show H7 gs (J.map (fun w=>step w g))=_;rw [ih,List.map_map];rfl
theorem Xb (tgt:ℕ) (gs:List Gate) (hg:∀ g ∈ gs,X4 g)
  (n:tgt≠0) (m:tgt≠b4) :
  ∀ (L:ℕ) (J:List (List Bool)) (av:Finset ℕ),(∀ w ∈ J,w.length=L)->J.length=i3 ->
   (∀ i,j0 b4 av (f5 J i))->∀ o,f5 (H7 gs J) o=tgt ->
   j4 (e7 b4) (f2 b4) tgt gs.length (v2 gs) av:=by
 induction gs with
 | nil =>
  intro L J av _ _ e o ho;rcases (ho ▸ e o) with h0 | h1 | hmem
  . exact absurd h0 n
  . exact absurd h1 m
  . exact hmem
 | cons g gs ih =>
  intro L J av hl hN e o ho;obtain ⟨z,hz,h⟩:=Wq hl hN av e g (hg g (by simp))
  have hl':∀ w ∈ J.map (fun w=>step w g),w.length=L+1:=by
   intro w hw;obtain ⟨w0,l,rfl⟩:=a0i.mp hw;simp [step,hl w0 l]
  have hN':(J.map (fun w=>step w g)).length=i3:=by simp [hN]
  have f:v2 gs <= v2 (g::gs):=by
   unfold v2;rw [List.filter_cons];split_ifs <;> simp
  rw [a0r];rcases hz with hin | ⟨a,ha,b,hb,p,hz⟩ | ⟨k,a,ha,hz⟩
  . have hinv':∀ i,j0 b4 av (f5 (J.map (fun w=>step w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw [h];exact hin
     . rw [X2 hl g hi];exact e i
    exact a0d (B3 (ih (fun g hg'=>hg g (a1x _ hg')) (L+1) _ av hl' hN' hinv' o ho) f)
  . have hinv':∀ i,j0 b4 (insert z av) (f5 (J.map (fun w=>step w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw [h];exact a0c (a0c (a1l _ _))
     . rw [X2 hl g hi];rcases e i with h0 | h1 | hm
       . exact a0d h0
       . exact a0c (a0d h1)
       . exact a0c (a0c (a1p hm))
    exact a0c (a0d ⟨a,ha,b,hb,p,z,hz,
     B3 (ih (fun g hg'=>hg g (a1x _ hg')) (L+1) _ (insert z av) hl' hN' hinv' o ho) f⟩)
  . have hinv':∀ i,j0 b4 (insert z av) (f5 (J.map (fun w=>step w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw [h];exact a0c (a0c (a1l _ _))
     . rw [X2 hl g hi];rcases e i with h0 | h1 | hm
       . exact a0d h0
       . exact a0c (a0d h1)
       . exact a0c (a0c (a1p hm))
    have hnc_succ:v2 (g::gs)=v2 gs+1:=by
     unfold v2;rw [List.filter_cons,if_pos (by simp [Eq,k])];simp
    have j:v2 (g::gs) - 1=v2 gs:=by omega
    exact a0c (a0c ⟨by omega,a,ha,z,hz,
     j.symm ▸ ih (fun g hg'=>hg g (a1x _ hg')) (L+1) _ (insert z av) hl' hN' hinv' o ho⟩)
lemma Yy:x5.length=i3:=by decide +kernel
lemma Ep:∀ w ∈ x5,w.length=12:=by decide +kernel
lemma Ds:h9≠0/\h9≠b4/\h9&&&b4=h9:=by decide +kernel
lemma Xt:(a1j 12).all (fun i =>
 let x:=f5 x5 i
 beq x 0||beq x b4||(V.map (fun u=>land u b4)).contains x)=true:=by decide +kernel
def N4 (i j w:Nat):Nat :=
 M1 (a14 2 i) fun pi=>M1 (a14 2 j) fun pj =>
  a0a (motive:=fun _=>Nat) (xor w (lor pi pj)) w (Bool.beq (beq (land w pi) 0) (beq (land w pj) 0))
lemma q1L (i j w:Nat):N4 i j w=if w.testBit i=w.testBit j then w else w^^^((2^i)|||(2^j)):=by
 unfold N4;rw [A4,A4,P1,P1];cases w.testBit i <;> cases w.testBit j <;> rfl
theorem Ux (i j w k:Nat) :
  (N4 i j w).testBit k=w.testBit (Equiv.swap i j k):=by
 rw [q1L]
 by_cases eqij:i=j
 . subst j;simp
 by_cases ki:k=i
 . subst k;simp only [Equiv.swap_apply_left]
   by_cases h:w.testBit i=w.testBit j
   . simpa only [if_pos h] using h
   . simp only [if_neg h,a0p,aq,Nat.testBit_two_pow_self,ak]
     cases a:w.testBit i <;> cases b:w.testBit j <;> simp_all
 by_cases kj:k=j
 . subst k;simp only [Equiv.swap_apply_right]
   by_cases h:w.testBit i=w.testBit j
   . simpa only [if_pos h] using h.symm
   . simp only [if_neg h,a0p,aq,
      Nat.testBit_two_pow_self,a2v]
     cases a:w.testBit i <;> cases b:w.testBit j <;> simp_all
 . rw [Equiv.swap_apply_of_ne_of_ne ki kj]
   split
   . rfl
   . simp [a0p,aq,Nat.testBit_two_pow_of_ne (Ne.symm ki),
      Nat.testBit_two_pow_of_ne (Ne.symm kj)]
def k7:List (Nat×Nat)->Nat->Nat
 | [],w=>w
 | (i,j)::xs,w=>N4 i j (k7 xs w)
def V4:List (Nat×Nat)->Equiv.Perm Nat
 | []=>Equiv.refl _
 | (i,j)::xs=>(Equiv.swap i j).trans (V4 xs)
theorem G7 (xs:List (Nat×Nat)) (w k:Nat) :
  (k7 xs w).testBit k=w.testBit (V4 xs k):=by
 induction xs generalizing k with
 | nil=>rfl
 | cons p tail ih =>
  rcases p with ⟨i,j⟩;exact (Ux i j _ k).trans (ih _)
theorem Uv (xs:List (Nat×Nat)):Function.Injective (k7 xs):=by
 intro x y eq;apply ar;intro k;obtain ⟨j,rfl⟩:=(V4 xs).surjective k;simpa only [G7] using congrArg (fun z:Nat=>z.testBit j) eq
theorem Uu (xs:List (Nat×Nat)) (a b:Nat) :
  k7 xs (a&&&b)=k7 xs a&&&k7 xs b:=by
 apply ar;intro j;simp only [G7,ap]
theorem Vd (xs:List (Nat×Nat)) (a b:Nat) :
  k7 xs (a|||b)=k7 xs a|||k7 xs b:=by
 apply ar;intro j;simp only [G7,aq]
theorem Uw (xs:List (Nat×Nat)) (a b:Nat) :
  k7 xs (a^^^b)=k7 xs a^^^k7 xs b:=by
 apply ar;intro j;simp only [G7,a0p]
theorem Uo (xs:List (Nat×Nat)):k7 xs 0=0:=by
 apply ar;intro j;simp [G7]
theorem Cv (xs:List (Nat×Nat)) (m g:Nat) (k nu:Nat) (s:Finset Nat) :
  j4 (e7 m) (f2 m) g k nu s ->
  j4 (e7 (k7 xs m)) (f2 (k7 xs m))
   (k7 xs g) k nu (s.image (k7 xs)):=by
 let f:=k7 xs;have fi:Function.Injective f:=Uv xs;have z0:f 0=0:=Uo xs
 have proper {x:Nat} (hn:x≠0/\x≠m):f x≠0/\f x≠f m :=
  ⟨fun eq=>hn.1 (fi (eq.trans z0.symm)),fun eq=>hn.2 (fi eq)⟩
 induction k generalizing nu s with
 | zero =>
  intro h;exact a2w f h
 | succ k ih =>
  rintro (skip | ⟨a,ha,b,hb,ne,z,hz,i⟩ | ⟨j,a,ha,z,hz,i⟩)
  . exact a0d (ih nu s skip)
  . obtain ⟨member,pr⟩:=a0k.mp hz
    refine a0c (a0d ⟨f a,a2w f ha,f b,a2w f hb,
     fun e=>ne (fi e),f z,a0k.mpr ⟨?_,proper pr⟩,?_⟩)
    . rcases a0g.mp member with rfl | h
      . exact a0g.mpr (a0d (Uu xs a b))
      . rcases a0m.mp h with rfl;exact a0g.mpr (a0c (a0m.mpr (Vd xs a b)))
    . simpa only [Finset.image_insert] using ih nu _ i
  . obtain ⟨member,pr⟩:=a0k.mp hz
    refine a0c (a0c ⟨j,f a,a2w f ha,f z,a0k.mpr
     ⟨?_,proper pr⟩,?_⟩)
    . rcases a0m.mp member with rfl;exact a0m.mpr (Uw xs m a)
    . simpa only [Finset.image_insert] using ih (nu - 1) _ i
def j9 (M:ℕ) (A:List ℕ):Finset ℕ:=(A.map (·&&&M)).toFinset.filter (fun w=>w≠0/\w≠M)
def X (M:ℕ) (A:List ℕ) (k:ℕ):Prop :=
 ¬ j4 (e7 M) (f2 M) (h9&&&M) k 1 (j9 M A)
def z9:List ℕ->ℕ->List ℕ
 | [],_=>[]
 | x::xs,am=>if am % 2=1 then x::z9 xs (am/2) else z9 xs (am/2)
def B (am:ℕ):List ℕ:=z9 V am
theorem Uq {M k:ℕ} (h:a7 M k):X M V k:=h
theorem Dk {M k:ℕ} (h:X M V k):a7 M k:=h
theorem Xe {M:ℕ} {A A':List ℕ} (h:∀ a ∈ A,a ∈ A'):j9 M A ⊆ j9 M A':=by
 intro x hx;simp only [j9,a0k,a0j,a0i] at hx ⊢;obtain ⟨⟨a,ha,rfl⟩,h0,h1⟩:=hx;exact ⟨⟨a,h a ha,rfl⟩,h0,h1⟩
theorem Cx {M k:ℕ} {A A':List ℕ} (h:∀ a ∈ A,a ∈ A')
  (h':X M A' k):X M A k :=
 fun hb=>h' (D6 hb (Xe h))
theorem Uh {M k:ℕ} {A A':List ℕ} (h:A.all (fun a=>A'.contains a)=true)
  (h':X M A' k):X M A k :=
 Cx (fun a ha=>a1c.mp (a08.mp h a ha)) h'
theorem N3 (L:List ℕ):∀ (am a:ℕ),a ∈ z9 L am->a ∈ L:=by
 induction L with
 | nil=>intro am a ha;simp [z9] at ha
 | cons x xs ih =>
  intro am a ha;simp only [z9] at ha
  split_ifs at ha
  . rcases a0l.mp ha with rfl | h'
    . exact a0l.mpr (a0d rfl)
    . exact a0l.mpr (a0c (ih _ _ h'))
  . exact a0l.mpr (a0c (ih _ _ ha))
theorem Ts (am:ℕ) {M k:ℕ} (h:a7 M k):X M (B am) k :=
 Cx (fun a ha=>N3 V am a ha) h
def Z (M:ℕ) (A:List ℕ) (K:ℕ) (req:List ℕ):Prop :=
 ∀ (zs:List ℕ) (S:Finset ℕ),zs.length <= K->S ⊆ j9 M A->(∀ r ∈ req,r&&&M ∈ S) ->
  ¬ m0 (e7 M) (f2 M) (h9&&&M) 1 0 zs S
theorem T6 {M K:ℕ} {A:List ℕ} (h:Z M A K []) :
  X M A K:=by
 intro hb;obtain ⟨zs,f,S,hS,e⟩:=Vc hb;exact h zs S f hS (fun _ hr=>nomatch hr) e
theorem Vn (w:ℕ) {M K:ℕ} {A A' req:List ℕ}
  (hA:A.all (fun a=>a==w||A'.contains a)=true)
  (h1:Z M A' K req) (h2:Z M A K (w::req)):Z M A K req:=by
 intro zs S i hS e f
 by_cases hw:w&&&M ∈ S
 . refine h2 zs S i hS ?_ f;intro r hr;rcases a0l.mp hr with rfl | hr'
   . exact hw
   . exact e r hr'
 . refine h1 zs S i ?_ e f;intro x hx;have h:=hS hx;simp only [j9,a0k,a0j,a0i] at h ⊢;obtain ⟨⟨a,ha,rfl⟩,h0,h1'⟩:=h;refine ⟨⟨a,?_,rfl⟩,h0,h1'⟩;have hb:=a08.mp hA a ha;simp only [ad,beq_iff_eq,a1c] at hb;rcases hb with rfl | hmem
   . exact absurd hx hw
   . exact hmem
def I0 (M:ℕ) (req:List ℕ) (l:List J):Bool :=
 req.all (fun r=>(l.map J.tt).contains (land r M))
def j2 (M target:ℕ) (lanes:List (ℕ×ℕ)) (A:List ℕ):List J :=
 let pairs:=t9 M target (a1j i3)
 let raw:=(A.map (fun x=>land x M)).filter (fun y=>!beq y 0&&!beq y M)
 (t7 raw []).map (G1 pairs lanes)
def w7 (M target f m60 h i K:ℕ) (lanes:List (ℕ×ℕ)) (e:List J)
  (A:List ℕ):Bool :=
 let pairs:=t9 M target (a1j i3)
 beq (land M b4) M &&
 beq target (land h9 M)&&!beq target 0&&!beq target M &&
 beq f (xor M target) &&
 beq m60 (2^pairs.length - 1) &&
 beq h (g1 lanes.length) &&
 beq i (k4 K lanes) &&
 ble K 15 &&
 lanes.all (fun p=>beq (land p.1 M) p.1 &&
  !beq (land h9 p.1) 0&&!beq (land h9 p.1) p.1 &&
  ble 1 p.2&&ble p.2 (16+K)) &&
 decide (e.map J.tt).Nodup &&
 e.all (E4 M pairs lanes) &&
 A.all (fun x=>let y:=land x M;beq y 0||beq y M||(e.map J.tt).contains y) &&
 e.all (fun w=>(A.map (fun x=>land x M)).contains w.tt)
def a3 (M target e m60 f h K:ℕ) (lanes:List (ℕ×ℕ)):Bool :=
 let pairs:=t9 M target (a1j i3)
 beq (land M b4) M &&
 beq target (land h9 M)&&!beq target 0&&!beq target M &&
 beq e (xor M target) &&
 beq m60 (2^pairs.length - 1) &&
 beq f (g1 lanes.length) &&
 beq h (k4 K lanes) &&
 ble K 15 &&
 lanes.all (fun p=>beq (land p.1 M) p.1 &&
  !beq (land h9 p.1) 0&&!beq (land h9 p.1) p.1 &&
  ble 1 p.2&&ble p.2 (16+K))
theorem Vi (M target f m60 h i K:ℕ) (lanes:List (ℕ×ℕ)) (e:List J)
  (A:List ℕ) :
  w7 M target f m60 h i K lanes e A =
   (a3 M target f m60 h i K lanes &&
   decide (e.map J.tt).Nodup &&
   e.all (E4 M (t9 M target (a1j i3)) lanes) &&
   A.all (fun x=>let y:=land x M;beq y 0||beq y M||(e.map J.tt).contains y) &&
   e.all (fun w=>(A.map (fun x=>land x M)).contains w.tt)):=rfl
theorem Ea:∀ (xs acc:List ℕ) (y:ℕ),y ∈ t7 xs acc<->y ∈ xs\/y ∈ acc:=by
 intro xs
 induction xs with
 | nil=>intro acc y;simp [t7]
 | cons x xs ih =>
  intro acc y
  by_cases hc:acc.contains x=true
  . have hx:x ∈ acc:=a1c.mp hc;rw [t7,if_pos hc,ih,a0l];constructor
    . rintro (h | h)
      . exact a0d (a0c h)
      . exact a0c h
    . rintro ((rfl | h) | h)
      . exact a0c hx
      . exact a0d h
      . exact a0c h
  . rw [t7,if_neg hc,ih,a0l,a0l]
    tauto
theorem Vj:∀ (xs acc:List ℕ),acc.Nodup->(t7 xs acc).Nodup:=by
 intro xs
 induction xs with
 | nil=>intro acc h;rw [t7];exact List.nodup_reverse.mpr h
 | cons x xs ih =>
  intro acc h
  by_cases hc:acc.contains x=true
  . rw [t7,if_pos hc];exact ih acc h
  . rw [t7,if_neg hc];exact ih _ (a0u.mpr ⟨fun hx=>hc (a1c.mpr hx),h⟩)
theorem Zw (pairs lanes:List (ℕ×ℕ)) (w:ℕ):(G1 pairs lanes w).tt=w:=rfl
theorem Wx (pairs lanes:List (ℕ×ℕ)) :
  ∀ L:List ℕ,(L.map (G1 pairs lanes)).map J.tt=L:=by
 intro L
 induction L with
 | nil=>rfl
 | cons x L ih=>simp only [a04,ih,Zw]
theorem Ei (M target:ℕ) (lanes:List (ℕ×ℕ)) (A:List ℕ) :
  (j2 M target lanes A).map J.tt =
   t7 ((A.map (fun x=>land x M)).filter (fun y=>!beq y 0&&!beq y M)) [] :=
 Wx _ _ _
theorem Wp {M:ℕ} {pairs lanes:List (ℕ×ℕ)} {y:ℕ} (hy:land y M=y)
  (h0:beq y 0=false) (h1:beq y M=false) :
  E4 M pairs lanes (G1 pairs lanes y)=true:=by
 unfold E4 G1;simp only [hy,h0,h1,ah,Nat.beq_refl,an]
theorem Eg {M target:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ} {w:J}
  (hw:w ∈ j2 M target lanes A) :
  ∃ x ∈ A,w=G1 (t9 M target (a1j i3)) lanes (land x M) /\
   beq (land x M) 0=false/\beq (land x M) M=false:=by
 simp only [j2,a0i] at hw;obtain ⟨y,hy,rfl⟩:=hw;have h:=(Ea _ [] y).mp hy
 simp only [List.not_mem_nil,or_false,a1f,a0i,af,
  a06] at h
 obtain ⟨⟨x,hx,rfl⟩,h0,h1⟩:=h;exact ⟨x,hx,rfl,h0,h1⟩
theorem N2 {M target e m60 f i K:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ}
  (h:a3 M target e m60 f i K lanes=true) :
  w7 M target e m60 f i K lanes (j2 M target lanes A) A=true:=by
 rw [Vi,h,ai];simp only [af,decide_eq_true_eq,a08];refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩
 . rw [Ei];exact Vj _ _ List.nodup_nil
 . intro w hw;obtain ⟨x,_,rfl,h0,h1⟩:=Eg hw;exact Wp (by rw [i2,i2,a03,a07]) h0 h1
 . intro x hx
   show (beq (land x M) 0||beq (land x M) M ||
    ((j2 M target lanes A).map J.tt).contains (land x M))=true
   rw [Ei]
   cases h0:beq (land x M) 0
   . cases h1:beq (land x M) M
     . simp only [al];apply a1c.mpr;apply (Ea _ _ _).mpr;left;simp only [a1f,a0i,af,a06];exact ⟨⟨x,hx,rfl⟩,h0,h1⟩
     . simp
   . simp
 . intro w hw;obtain ⟨x,hx,rfl,_,_⟩:=Eg hw;exact a1c.mpr (a0i.mpr ⟨x,hx,rfl⟩)
theorem E {α:Type} {P:α->Prop} {a:α} {l:List α} (ha:P a) (hl:∀ x ∈ l,P x) :
 ∀ x ∈ a::l,P x:=Xf ha hl
theorem Up {M K:ℕ} {A req req':List ℕ}
  (e:req'.all (fun r=>req.contains r)=true) (h:Z M A K req'):Z M A K req :=
 fun zs S j hS f i =>
  h zs S j hS (fun r hr=>f r (a1c.mp (a08.mp e r hr))) i
theorem Tn {M K:ℕ} {A:List ℕ} (req:List ℕ) (h:X M A K) :
  Z M A K req:=by
 intro zs S f hS _ e;exact h (D6 (N5 (Ct (m7 e)) f (le_refl 1)) hS)
theorem Dz {M target xc m60 j k K:ℕ} {lanes:List (ℕ×ℕ)} {v:List J}
  {A req:List ℕ}
  (zp:w7 M target xc m60 j k K lanes v A=true)
  (hL:∀ p ∈ lanes,X p.1 A (p.2 - 1))
  (zz:∀ l ∈ v.sublists.filter (fun l=>I0 M req l&&u4 m60 j k K l),
   ∀ zs:List ℕ,zs.length <= K->¬ m0 (e7 M) (f2 M) target 1 0 zs (l.map J.tt).toFinset) :
  Z M A K req:=by
 unfold w7 at zp
 simp only [af,a06,a0e,a0h,i2,r5,
  decide_eq_true_eq,a08,ad,a1c] at zp
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨zf,i⟩,xg⟩,xf⟩,hngoal⟩,xb⟩,zw⟩,zx⟩,hK15⟩,zg⟩,
  zi⟩,zh⟩,zd⟩,zc⟩:=zp
 have ya:target≠0:=fun he=>by simp [he] at xg
 have xz:target≠M:=fun he=>by simp [he] at xf
 let pairs:=t9 M target (a1j i3)
 have s:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
   M.testBit pq.2=true/\target.testBit pq.2=false:=V7 M target (a1j i3)
 have z:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1 <= p.2/\¬ j4 (e7 p.1) (f2 p.1) (target&&&p.1) (p.2 - 1) 1 (j9 p.1 A):=by
  intro p hp;obtain ⟨⟨⟨⟨ze,xo⟩,xn⟩,xi⟩,_⟩:=zg p hp
  have z0:target&&&p.1=h9&&&p.1:=by
   rw [i,a03,a0y M p.1,ze]
  refine ⟨ze,?_,?_,xi,?_⟩
  . rw [z0];intro he;simp [he] at xo
  . rw [z0];intro he;simp [he] at xn
  . rw [z0];exact hL p hp
 have t:∀ p ∈ lanes,1 <= p.2/\p.2 <= 16+K:=by
  intro p hp;have hc:=zg p hp;exact ⟨hc.1.2,hc.2⟩
 intro zs S o zy xp xa;rw [<- i] at xa;let l:=v.filter (fun w=>decide (w.tt ∈ S));have zu:l ∈ v.sublists:=a3f.mpr List.filter_sublist
 have z1:(l.map J.tt).Nodup:=by
  have xh:(l.map J.tt).Sublist (v.map J.tt):=a2x.map J.tt List.filter_sublist;exact zi.sublist xh
 have f:∀ w ∈ l,d5 M pairs lanes w:=fun w hw =>
  N9 (zh w (a1f.mp hw).1)
 have zo:(l.map J.tt).toFinset=S:=by
  ext x;simp only [l,a0j,a0i,a1f,decide_eq_true_eq];constructor
  . rintro ⟨w,⟨_,xx⟩,rfl⟩;exact xx
  . intro xm;have zj:=zy xm;simp only [j9,a0k,a0j,a0i] at zj;rcases zj with ⟨⟨u,zb,rfl⟩,xv,xu⟩;rcases zd u zb with (h0 | h1) | m
    . exact absurd h0 xv
    . exact absurd h1 xu
    . obtain ⟨w,xd,zk⟩:=a0i.mp m;exact ⟨w,⟨xd,zk.symm ▸ xm⟩,zk⟩
 have hpor':m0 (e7 M) (f2 M) target 1 0 zs (l.map J.tt).toFinset:=zo ▸ xa;have htr':=m7 hpor'
 have zq:l.length <= K+1:=by
  have:=m8 htr';rw [a00 z1,a02] at this;omega
 have xl:=M8 K lanes (by omega)
  (fun p hp=>⟨(t p hp).1,by have:=(t p hp).2;omega⟩)
 have zm:=H5 f (by omega)
 have z2:=k9 lanes.length (k4 K lanes) (e9 l) xl.1 zm.1 (fun idx e=>by
  have m:lanes.getD idx (0,0) ∈ lanes:=by
   rw [a05,a1g e];exact a01 e
  have:=t _ m;rw [xl.2 idx e,(zm.2 idx e).1];have:=(zm.2 idx e).2;omega)
 have zv:q3 (fun M'=>j9 M' A) lanes K 1 (k - e9 l) l:=by
  rw [zx];refine ⟨z2.1,fun idx e=>?_⟩
  have m:lanes.getD idx (0,0) ∈ lanes:=by
   rw [a05,a1g e];exact a01 e
  have yi:=z _ m;have hlb:=t _ m;rw [z2.2 idx e,xl.2 idx e,(zm.2 idx e).1];have hsl:=(zm.2 idx e).2;refine ⟨by omega,0,0,j9 (lanes.getD idx (0,0)).1 A,by omega,a16 _,?_,by omega⟩;intro w hw;have zl:w ∈ v:=(a1f.mp hw).1;obtain ⟨u,zb,xe⟩:=a0i.mp (zc w zl)
  have xw:w.tt&&&(lanes.getD idx (0,0)).1=u&&&(lanes.getD idx (0,0)).1:=by
   rw [<- xe,a03,a0y M _,yi.1]
  rw [xw]
  by_cases h0:u&&&(lanes.getD idx (0,0)).1=0
  . exact a0d h0
  . by_cases h1:u&&&(lanes.getD idx (0,0)).1=(lanes.getD idx (0,0)).1
    . exact a0c (a0d h1)
    . exact a0c (a0c (a0k.mpr ⟨a0j.mpr (a0i.mpr ⟨u,zb,rfl⟩),h0,h1⟩))
 have xk:(k - e9 l)&&&j=j:=by
  rw [zw];exact G8 (avM_fn:=fun M'=>j9 M' A) z z1 f zv htr' o
 have yh:l.isEmpty=false:=by
  cases hl:l
  . exfalso;have h1:=D4 s f htr';rw [hl,z8] at h1
    have zt:0 < pairs.length:=by
     have xr:∃ b < i3,M.testBit b=true/\target.testBit b=true:=by
      by_contra za;push Not at za
      apply ya;apply ar;intro b;rw [a15]
      by_cases hb':b < i3
      . by_cases y:M.testBit b=true
        . exact a1n.mpr (za b hb' y)
        . have xj:M.testBit b=false:=a1n.mpr y;rw [i,ap,xj,a1u]
      . have y:M.testBit b=false:=by
         have:=congrArg (fun n=>n.testBit b) zf;rw [ap,z3] at this;simp [hb'] at this;exact this
        rw [i,ap,y,a1u]
     have xs:∃ b < i3,M.testBit b=true/\target.testBit b=false:=by
      by_contra za;push Not at za
      apply xz;apply ar;intro b
      by_cases hb':b < i3
      . by_cases y:M.testBit b=true
        . have xy:target.testBit b=true:=by
           cases h:target.testBit b
           . exact absurd h (za b hb' y)
           . rfl
          rw [xy,y]
        . have xj:M.testBit b=false:=a1n.mpr y;rw [i,ap,xj,a1u]
      . have y:M.testBit b=false:=by
         have:=congrArg (fun n=>n.testBit b) zf;rw [ap,z3] at this;simp [hb'] at this;exact this
        rw [i,ap,y,a1u]
     obtain ⟨p,xi,yf,ye⟩:=xr;obtain ⟨q,yd,yc,yb⟩:=xs
     have m:(p,q) ∈ pairs:=by
      simp only [pairs,U8,H4,a2c,a0i,a1f,List.mem_range,
       af,a06]
      exact ⟨p,⟨xi,yf,ye⟩,q,⟨yd,yc,yb⟩,rfl⟩
     exact List.length_pos_of_mem m
    have hpow:1 < 2^pairs.length:=Nat.one_lt_pow (Nat.ne_of_gt zt) (by decide);omega
  . rfl
 have yg:u4 m60 j k K l=true:=by
  unfold u4;simp only [yh,ah,ai,af,a0h,a0e,i2];refine ⟨⟨⟨zq,xk⟩,?_⟩,?_⟩
  . rw [xb]
    cases xt:beq l.length (K+1)
    . simp only [ah];exact D4 s f htr'
    . simp only [ag];exact B2 s z1 f htr' o (a0e.mp xt)
  . split_ifs with h
    . rw [xb];exact U1 s z1 f htr' o h
    . rfl
 have zr:I0 M req l=true:=by
  simp only [I0,a08,i2,a1c];intro r hr;have xq:=xp r hr;rw [<- zo] at xq;exact a0j.mp xq
 have zn:l ∈ v.sublists.filter (fun l=>I0 M req l&&u4 m60 j k K l) :=
  a1f.mpr ⟨zu,by simp [zr,yg]⟩
 exact zz l zn zs o hpor'
theorem Cw {M target zc m60 m j K:ℕ} {lanes:List (ℕ×ℕ)} {e:List J}
  {A:List ℕ}
  (zp:w7 M target zc m60 m j K lanes e A=true)
  (hL:∀ p ∈ lanes,X p.1 A (p.2 - 1))
  (zr:u4 m60 m j K e=true ->
   !i8 M target zc m60 m K true 0 (a0f j (e9 e)) e=true) :
  Z M A K A:=by
 unfold w7 at zp
 simp only [af,a06,a0e,a0h,i2,r5,
  decide_eq_true_eq,a08,ad,a1c] at zp
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨zi,r⟩,xa⟩,zz⟩,zu⟩,zo⟩,zh⟩,zv⟩,hK15⟩,zj⟩,
  f⟩,zk⟩,ze⟩,z0⟩:=zp
 have xl:target≠0:=fun he=>by simp [he] at xa
 have xk:target≠M:=fun he=>by simp [he] at zz
 let pairs:=t9 M target (a1j i3)
 have o:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
   M.testBit pq.2=true/\target.testBit pq.2=false:=V7 M target (a1j i3)
 have s:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1 <= p.2/\¬ j4 (e7 p.1) (f2 p.1) (target&&&p.1) (p.2 - 1) 1 (j9 p.1 A):=by
  intro p hp;obtain ⟨⟨⟨⟨zf,xj⟩,xi⟩,xb⟩,_⟩:=zj p hp
  have z2:target&&&p.1=h9&&&p.1:=by
   rw [r,a03,a0y M p.1,zf]
  refine ⟨zf,?_,?_,xb,?_⟩
  . rw [z2];intro he;simp [he] at xj
  . rw [z2];intro he;simp [he] at xi
  . rw [z2];exact hL p hp
 have y:∀ p ∈ lanes,1 <= p.2/\p.2 <= 16+K:=by
  intro p hp;have hc:=zj p hp;exact ⟨hc.1.2,hc.2⟩
 intro zs S v zw xn zx;rw [<- r] at zx;let l:=e.filter (fun w=>decide (w.tt ∈ S))
 have xe:l=e:=by
  apply List.filter_eq_self.mpr;intro w hw;obtain ⟨u,z,zd⟩:=a0i.mp (z0 w hw);have xm:=xn u z;rw [zd] at xm;exact decide_eq_true xm
 have k:∀ w ∈ e,d5 M pairs lanes w:=fun w hw=>N9 (zk w hw)
 have xd:(e.map J.tt).toFinset=S:=by
  rw [<- xe];ext x;simp only [l,a0j,a0i,a1f,decide_eq_true_eq];constructor
  . rintro ⟨w,⟨_,xu⟩,rfl⟩;exact xu
  . intro xh;have zl:=zw xh;simp only [j9,a0k,a0j,a0i] at zl;rcases zl with ⟨⟨u,z,rfl⟩,xs,xr⟩;rcases ze u z with (h0 | h1) | t
    . exact absurd h0 xs
    . exact absurd h1 xr
    . obtain ⟨w,zy,zm⟩:=a0i.mp t;exact ⟨w,⟨zy,zm.symm ▸ xh⟩,zm⟩
 have hpor':m0 (e7 M) (f2 M) target 1 0 zs (e.map J.tt).toFinset:=xd ▸ zx;have htr':=m7 hpor'
 have zq:e.length <= K+1:=by
  have:=m8 htr';rw [a00 f,a02] at this;omega
 have xg:=M8 K lanes (by omega)
  (fun p hp=>⟨(y p hp).1,by have:=(y p hp).2;omega⟩)
 have zn:=H5 k (by omega)
 have za:=k9 lanes.length (k4 K lanes) (e9 e) xg.1 zn.1 (fun idx i=>by
  have t:lanes.getD idx (0,0) ∈ lanes:=by
   rw [a05,a1g i];exact a01 i
  have:=y _ t;rw [xg.2 idx i,(zn.2 idx i).1];have:=(zn.2 idx i).2;omega)
 have zg:q3 (fun M'=>j9 M' A) lanes K 1 (j - e9 e) e:=by
  rw [zv];refine ⟨za.1,fun idx i=>?_⟩
  have t:lanes.getD idx (0,0) ∈ lanes:=by
   rw [a05,a1g i];exact a01 i
  have yd:=s _ t;have hlb:=y _ t;rw [za.2 idx i,xg.2 idx i,(zn.2 idx i).1];have hsl:=(zn.2 idx i).2;refine ⟨by omega,0,0,j9 (lanes.getD idx (0,0)).1 A,by omega,a16 _,?_,by omega⟩;intro w hw;obtain ⟨u,z,zd⟩:=a0i.mp (z0 w hw)
  have xt:w.tt&&&(lanes.getD idx (0,0)).1=u&&&(lanes.getD idx (0,0)).1:=by
   rw [<- zd,a03,a0y M _,yd.1]
  rw [xt]
  by_cases h0:u&&&(lanes.getD idx (0,0)).1=0
  . exact a0d h0
  . by_cases h1:u&&&(lanes.getD idx (0,0)).1=(lanes.getD idx (0,0)).1
    . exact a0c (a0d h1)
    . exact a0c (a0c (a0k.mpr ⟨a0j.mpr (a0i.mpr ⟨u,z,rfl⟩),h0,h1⟩))
 have xf:(j - e9 e)&&&m=m:=by
  rw [zh];exact G8 (avM_fn:=fun M'=>j9 M' A) s f k zg htr' v
 have yc:e.isEmpty=false:=by
  cases hl:e
  . exfalso;have h1:=D4 o k htr';rw [hl,z8] at h1
    have zt:0 < pairs.length:=by
     have xo:∃ b < i3,M.testBit b=true/\target.testBit b=true:=by
      by_contra zb;push Not at zb
      apply xl;apply ar;intro b;rw [a15]
      by_cases hb':b < i3
      . by_cases z1:M.testBit b=true
        . exact a1n.mpr (zb b hb' z1)
        . have xc:M.testBit b=false:=a1n.mpr z1;rw [r,ap,xc,a1u]
      . have z1:M.testBit b=false:=by
         have:=congrArg (fun n=>n.testBit b) zi;rw [ap,z3] at this;simp [hb'] at this;exact this
        rw [r,ap,z1,a1u]
     have xp:∃ b < i3,M.testBit b=true/\target.testBit b=false:=by
      by_contra zb;push Not at zb
      apply xk;apply ar;intro b
      by_cases hb':b < i3
      . by_cases z1:M.testBit b=true
        . have xv:target.testBit b=true:=by
           cases h:target.testBit b
           . exact absurd h (zb b hb' z1)
           . rfl
          rw [xv,z1]
        . have xc:M.testBit b=false:=a1n.mpr z1;rw [r,ap,xc,a1u]
      . have z1:M.testBit b=false:=by
         have:=congrArg (fun n=>n.testBit b) zi;rw [ap,z3] at this;simp [hb'] at this;exact this
        rw [r,ap,z1,a1u]
     obtain ⟨p,xb,ya,xz⟩:=xo;obtain ⟨q,xy,xx,xw⟩:=xp
     have t:(p,q) ∈ pairs:=by
      simp only [pairs,U8,H4,a2c,a0i,a1f,List.mem_range,
       af,a06]
      exact ⟨p,⟨xb,ya,xz⟩,q,⟨xy,xx,xw⟩,rfl⟩
     exact List.length_pos_of_mem t
    have hpow:1 < 2^pairs.length:=Nat.one_lt_pow (Nat.ne_of_gt zt) (by decide);omega
  . rfl
 have yb:u4 m60 m j K e=true:=by
  unfold u4;simp only [yc,ah,ai,af,a0h,a0e,i2];refine ⟨⟨⟨zq,xf⟩,?_⟩,?_⟩
  . rw [zo]
    cases xq:beq e.length (K+1)
    . simp only [ah];exact D4 o k htr'
    . simp only [ag];exact B2 o f k htr' v (a0e.mp xq)
  . split_ifs with h
    . rw [zo];exact U1 o f k htr' v h
    . rfl
 have h1:=Dn (avM_fn:=fun M'=>j9 M' A) xl xk o s K true 0
  (j - e9 e) zs e f k zg hpor' v
 rw [<- zu,<- zo,<- zh] at h1;have h2:=zr yb;change !i8 M target zc m60 m K true 0 (j - e9 e) e=true at h2;rw [h1] at h2;exact a3g h2
theorem Tw {M target j m60 f i K:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ}
  (k:a3 M target j m60 f i K lanes=true)
  (hL:∀ p ∈ lanes,X p.1 A (p.2 - 1))
  (e:!u4 m60 f i K (j2 M target lanes A)=true) :
  Z M A K A :=
 Cw (N2 k) hL (fun h=>by rw [h] at e;exact a3g e)
theorem G5 {M target e m60 f h K:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ}
  (j:a3 M target e m60 f h K lanes=true)
  (hL:∀ p ∈ lanes,X p.1 A (p.2 - 1))
  (i:([⟨0,a0f h (e9 (j2 M target lanes A)),j2 M target lanes A⟩]:List g8).all
   (fun s=>!i8 M target e m60 f K true s.ls s.pz s.ws)=true) :
  Z M A K A :=
 Cw (N2 j) hL (fun _=>by simpa using i)
theorem Ud {K m:ℕ}
  (e:V.all (fun x=>(land x b4==x)&&(x != 0)&&(x != b4))=true)
  (h:Z b4 (B m) K (B m)) (zs:List ℕ) (hk:zs.length <= K) :
  ¬ m0 (e7 b4) (f2 b4) h9 1 0 zs (B m).toFinset:=by
 have valid {x:ℕ} (hx:x ∈ B m):x&&&b4=x/\x≠0/\x≠b4:=by
  have hp:=a08.mp e x (N3 V m x hx);simpa [af,i2,and_assoc] using hp
 have ht:h9&&&b4=h9:=Ds.2.2;rw [<- ht];apply h zs (B m).toFinset hk
 . intro x hx;have hm:=a0j.mp hx;have hp:=valid hm;exact a0k.mpr ⟨a0j.mpr (a0i.mpr ⟨x,hm,hp.1⟩),hp.2⟩
 . intro x hx;rw [(valid hx).1];exact a0j.mpr hx
theorem a4 {M k:ℕ} {A A':List ℕ} (h:A.all (fun a=>A'.contains a)=true) (h':X M A' k):X M A k:=Uh h h'
theorem Y (am:ℕ) {M k:ℕ} (h:a7 M k):X M (B am) k:=Ts am h
theorem a1 {M k:ℕ} (h:a7 M k):X M V k:=h
theorem a9 {M k:ℕ} (h:X M V k):a7 M k:=h
theorem c9 (w:ℕ) {M K:ℕ} {A A' req:List ℕ}
 (hA:A.all (fun a=>a==w||A'.contains a)=true) (h1:Z M A' K req) (h2:Z M A K (w::req)):Z M A K req:=Vn w hA h1 h2
theorem c8 {M K:ℕ} {A req req':List ℕ} (e:req'.all (fun r=>req.contains r)=true) (h:Z M A K req'):Z M A K req:=Up e h
theorem jB {M K:ℕ} {A:List ℕ} (req:List ℕ) (h:X M A K):Z M A K req:=Tn req h
theorem k6 {M K:ℕ} {A:List ℕ} (h:Z M A K []):X M A K:=T6 h
theorem p7 {a b:Bool} (h:(a&&b)=true):a=true:=(af a b ▸ h).1
theorem r6 {a b:Bool} (h:(a&&b)=true):b=true:=(af a b ▸ h).2
theorem H {a b c d:Bool} (h:(((a&&b)&&c)&&d)=true):a=true:=p7 (p7 (p7 h))
theorem F {a b c d:Bool} (h:(((a&&b)&&c)&&d)=true):b=true:=r6 (p7 (p7 h))
theorem I {a b c d:Bool} (h:(((a&&b)&&c)&&d)=true):c=true:=r6 (p7 h)
theorem G {a b c d:Bool} (h:(((a&&b)&&c)&&d)=true):d=true:=r6 h
def O6 (M:ℕ) (A:List ℕ):List ℕ :=
 (A.map (fun a=>land a M)).filter (fun y=>!beq y 0&&!beq y M)
lemma Cq {M:ℕ} {A:List ℕ} {x:ℕ} :
  x ∈ O6 M A<->x ∈ j9 M A:=by
 simp only [O6,j9,a1f,a0i,a0k,a0j,
  af,a06,a0e,i2]
 constructor
 . rintro ⟨⟨a,ha,rfl⟩,h0,h1⟩
   exact ⟨⟨a,ha,rfl⟩,fun h=>by simp [h] at h0,fun h=>by simp [h] at h1⟩
 . rintro ⟨⟨a,ha,rfl⟩,h0,h1⟩
   exact ⟨⟨a,ha,rfl⟩,a1n.mpr (fun h=>h0 (a0e.mp h)),a1n.mpr (fun h=>h1 (a0e.mp h))⟩
def O (n:ℕ):List (ℕ×ℕ) :=
 if h:n=0 then [] else (n % 64,(n/64) % 64)::O (n/4096)
def N (xs:List (ℕ×ℕ)) (M M':ℕ) (A A':List ℕ):Bool :=
 beq (k7 xs M) M' &&
 beq (k7 xs (land h9 M)) (land h9 M') &&
 (O6 M A).all (fun x=>(O6 M' A').contains (k7 xs x))
theorem U {xs:List (ℕ×ℕ)} {M M' k:ℕ} {A A':List ℕ}
  (e:N xs M M' A A'=true)
  (h:X M' A' k):X M A k:=by
 unfold N at e;simp only [af,a0e,i2,a08,a1c] at e;obtain ⟨⟨hM,hT⟩,f⟩:=e;intro hb;have hb':=Cv xs M (h9&&&M) k 1 (j9 M A) hb;rw [hM,hT] at hb';apply h;apply D6 hb';intro y hy;obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hy;exact Cq.mp (f x (Cq.mpr hx))
lemma V1:∀ (xs:List ℕ) (m:ℕ),xs.Nodup->(z9 xs m).Nodup
 | [],_,_=>List.nodup_nil
 | x::xs,m,e=>by
  rw [a0u] at e
  unfold z9
  split_ifs
  . rw [a0u]
    exact ⟨fun f=>e.1 (N3 xs (m/2) x f),V1 xs (m/2) e.2⟩
  . exact V1 xs (m/2) e.2
def f6 (M_sub K_sub K:ℕ) (A:List ℕ):Bool :=
 beq (land M_sub b4) M_sub &&
 !beq (land h9 M_sub) 0 &&
 !beq (land h9 M_sub) M_sub &&
 ble K ((A.filter (fun u=>f1 M_sub u)).length+K_sub)
theorem g4 {M_sub K_sub K m:ℕ}
  (r:V.all (fun x=>(land x b4==x)&&(x != 0)&&(x != b4))=true)
  (za:V.Nodup)
  (e:f6 M_sub K_sub K (B m)=true)
  (hL:X M_sub (B m) K_sub) :
  Z b4 (B m) K (B m):=by
 unfold f6 at e;simp only [af,a06,a0e,a0h,i2] at e;obtain ⟨⟨⟨l,q⟩,p⟩,hlen_ge⟩:=e;have z2:h9&&&M_sub≠0:=fun h=>by simp [h] at q
 have z1:h9&&&M_sub≠M_sub:=fun h=>by simp [h] at p
 have ht:h9&&&b4=h9:=Ds.2.2
 have valid {x:ℕ} (hx:x ∈ B m):x&&&b4=x/\x≠0/\x≠b4:=by
  have hp:=a08.mp r x (N3 V m x hx);simpa [af,i2,and_assoc] using hp
 intro zs S hzs_le k y n;rw [ht] at n
 have v:S=(B m).toFinset:=by
  ext x;constructor
  . intro hx;have z:=k hx;simp only [j9,a0k,a0j,a0i] at z;rcases z with ⟨⟨u,hu,rfl⟩,_,_⟩;rw [(valid hu).1];exact a0j.mpr hu
  . intro hx;have hu:=a0j.mp hx;have hr:=y x hu
    rwa [(valid hu).1] at hr
 subst v;have z0:=m7 n
 have j:∀ t ∈ (B m).toFinset,j0 M_sub (j9 M_sub (B m)) (t&&&M_sub):=by
  intro t o;have hu:=a0j.mp o
  by_cases h0:t&&&M_sub=0
  . exact a0d h0
  . by_cases h1:t&&&M_sub=M_sub
    . exact a0c (a0d h1)
    . exact a0c (a0c (a0k.mpr ⟨a0j.mpr (a0i.mpr ⟨t,hu,rfl⟩),h0,h1⟩))
 obtain ⟨mc,hmc_le,zb⟩:=Cr l z2 z1 zs 1 (B m).toFinset (j9 M_sub (B m)) z0 j;have s:(B m).Nodup:=V1 V m za
 have i:((B m).toFinset.filter (fun w=>f1 M_sub w=true)) =
   ((B m).filter (fun w=>f1 M_sub w)).toFinset:=by
  ext x;simp
 have hflt_card:((B m).toFinset.filter (fun w=>f1 M_sub w=true)).card =
   ((B m).filter (fun w=>f1 M_sub w)).length:=by
  rw [i,a00 (s.filter _)]
 have f:mc <= K_sub:=by omega
 exact hL (N5 zb f (le_refl 1))
def D7 (m60 e K:ℕ) (req:List ℕ) (M:ℕ) :
  List J->List ℕ->ℕ->ℕ->ℕ->List J->List g8
 | [],_,len,pz,cut1,acc =>
   a0a (motive:=fun _=>List g8) []
    (let l:=acc.reverse
     a0a (motive:=fun _=>List g8) [] [⟨0,pz,l⟩]
      (a0a (motive:=fun _=>Bool)
       (a0a (motive:=fun _=>Bool) true (q5 m60 l) (beq len K))
       (beq (b7 false l) m60)
       (beq len (K+1))))
    (!acc.isEmpty&&beq cut1 m60)
 | w::ws,sufs,len,pz,cut1,acc =>
   a0z (motive:=fun _=>List g8) []
    (fun suf sufsTl _ =>
     let om :=
      a0a (motive:=fun _=>List g8)
       (a0a (motive:=fun _=>List g8) []
        (D7 m60 e K req M ws sufsTl len pz cut1 acc)
        (beq (lor cut1 suf) m60))
       []
       (req.any (fun r=>beq (land r M) w.tt))
     let incl :=
      a0a (motive:=fun _=>List g8) []
       (M1 (a0f pz w.c) fun pz' =>
        a0a (motive:=fun _=>List g8) []
         (M1 (lor cut1 w.s1) fun cut1' =>
          a0a (motive:=fun _=>List g8) []
           (D7 m60 e K req M ws sufsTl (a0b len) pz' cut1' (w::acc))
           (beq (lor cut1' suf) m60))
         (beq (land pz' e) e))
       (ble (a0b len) (K+1))
     om++incl)
    sufs
def q6 (m60 f h K:ℕ) (req:List ℕ) (M:ℕ) (e:List J):List g8 :=
 D7 m60 f K req M e (E6 true e) 0 h 0 []
lemma Wn (l1 l2:List J):e9 (l1++l2)=e9 l1+e9 l2:=by
 induction l1 with
 | nil=>simp [e9]
 | cons w ws ih=>change w.c+e9 (ws++l2)=(w.c+e9 ws)+e9 l2;omega
lemma Xc {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:J}
  (hw:d5 M pairs lanes w) (r:ℕ) (hr:pairs.length <= r):w.s1.testBit r=false:=by
 rw [hw.hs1,hw.hlo,hw.hhi,a0p,q0,p9];have hn:¬ r < pairs.length:=by omega
 simp [hn]
lemma T8 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {d:Bool}
  {ws:List J} (e:∀ w ∈ ws,d5 M pairs lanes w) (r:ℕ) (hr:pairs.length <= r) :
  (b7 d ws).testBit r=false:=by
 rw [l3];simp only [a2e];intro w hw;have h1:=Xc (e w hw) r hr
 cases d
 . change ¬ (w.s0.testBit r=true);rw [(e w hw).hs0,ap,h1,a1u];decide
 . change ¬ (w.s1.testBit r=true);rw [h1];decide
lemma Cu {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  {ws:List J} (f:∀ w ∈ ws,d5 M pairs lanes w) (h:b7 false ws=2^pairs.length - 1) :
  b7 true ws=2^pairs.length - 1:=by
 apply ar;intro r
 by_cases hr:r < pairs.length
 . have hm:(2^pairs.length - 1).testBit r=true:=by rw [au];simpa using hr
   rw [hm];have hf:=congrArg (fun x=>x.testBit r) h;rw [hm,l3,a0w] at hf;obtain ⟨w,hw,e⟩:=hf;rw [l3,a0w];refine ⟨w,hw,?_⟩;change w.s0.testBit r=true at e;rw [(f w hw).hs0,ap,af] at e;exact e.2
 . have i:pairs.length <= r:=by omega
   rw [T8 f r i,au];simp [hr]
lemma Co {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  {l1 l2 ws:List J} (i:l2.Sublist ws)
  (h:∀ w ∈ l1,d5 M pairs lanes w) (f:∀ w ∈ ws,d5 M pairs lanes w)
  (e:b7 true (l1++l2)=2^pairs.length - 1) :
  lor (b7 true l1) (b7 true ws)=2^pairs.length - 1:=by
 apply ar;intro r;change ((b7 true l1)|||(b7 true ws)).testBit r=_;rw [aq]
 by_cases hr:r < pairs.length
 . have hm:(2^pairs.length - 1).testBit r=true:=by rw [au];simpa using hr
   rw [hm];have hf:=congrArg (fun x=>x.testBit r) e;rw [hm,y9,aq,ad] at hf;rcases hf with h1 | h2
   . rw [h1,ak]
   . rw [l3,a0w] at h2;obtain ⟨w,hw,l⟩:=h2
     have k:(b7 true ws).testBit r=true:=by
      rw [l3,a0w];exact ⟨w,i.subset hw,l⟩
     rw [k,a2v]
 . have j:pairs.length <= r:=by omega
   rw [T8 h r j,T8 f r j,au];simp [hr]
lemma Ul {M K:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hK15:K <= 15) (h:∀ p ∈ lanes,1 <= p.2/\p.2 <= 16+K)
  {p q:List J} (l:∀ w ∈ p,d5 M pairs lanes w) (n:∀ w ∈ q,d5 M pairs lanes w)
  (s:(p++q).length <= K+1)
  (hg:(k4 K lanes - e9 (p++q))&&&g1 lanes.length=g1 lanes.length) :
  (k4 K lanes - e9 p)&&&g1 lanes.length=g1 lanes.length:=by
 have t:=M8 K lanes (by omega)
  (fun r hr=>⟨(h r hr).1,by have:=(h r hr).2;omega⟩)
 have m:∀ w ∈ p++q,d5 M pairs lanes w:=fun w hw=>by
  rcases a1e.mp hw with hp | hq
  . exact l w hp
  . exact n w hq
 have f:=H5 m (by omega);have j:=H5 l (by simp at s;omega)
 have i:=k9 lanes.length (k4 K lanes) (e9 (p++q)) t.1 f.1 (fun idx e=>by
  have o:lanes.getD idx (0,0) ∈ lanes:=by
   rw [a05,a1g e];exact a01 e
  have:=h _ o;rw [t.2 idx e,(f.2 idx e).1];have:=(f.2 idx e).2;omega)
 have k:=k9 lanes.length (k4 K lanes) (e9 p) t.1 j.1 (fun idx e=>by
  have o:lanes.getD idx (0,0) ∈ lanes:=by
   rw [a05,a1g e];exact a01 e
  have:=h _ o;rw [t.2 idx e,(j.2 idx e).1];have:=(j.2 idx e).2;simp at s;omega)
 rw [y5 lanes.length _ i.1] at hg;rw [y5 lanes.length _ k.1];intro idx e;have h1:=hg idx e;rw [i.2 idx e,(f.2 idx e).1] at h1;rw [k.2 idx e,(j.2 idx e).1]
 have hle_sl:g2 p idx <= g2 (p++q) idx:=by
  clear h1 i k f j t hg m l n s
  induction p with
  | nil=>simp [g2]
  | cons w ws ih=>simp only [a2d,g2];exact Nat.add_le_add_left ih _
 omega
lemma Cp {M K:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {req:List ℕ}
  (zt:K <= 15) (zi:∀ p ∈ lanes,1 <= p.2/\p.2 <= 16+K) :
  ∀ (ws acc l2:List J),
   l2.Sublist ws ->
   ((acc.reverse++ws).map J.tt).Nodup ->
   (∀ w ∈ acc.reverse++ws,d5 M pairs lanes w) ->
   I0 M req (acc.reverse++l2)=true ->
   u4 (2^pairs.length - 1) (g1 lanes.length) (k4 K lanes) K (acc.reverse++l2)=true ->
   (⟨0,k4 K lanes - e9 (acc.reverse++l2),acc.reverse++l2⟩:g8) ∈
    D7 (2^pairs.length - 1) (g1 lanes.length) K req M ws (E6 true ws)
     acc.length (k4 K lanes - e9 acc.reverse) (b7 true acc.reverse) acc:=by
 intro ws;induction ws with
 | nil =>
  intro acc l2 t _ o _ q
  cases t
  simp only [List.append_nil] at o q ⊢;unfold u4 at q;simp only [af,a06,a0h,a0e,i2] at q;obtain ⟨⟨⟨⟨zv,hlen⟩,hgd⟩,hnc⟩,zr⟩:=q
  have z2:(!acc.isEmpty)=true:=by
   cases acc with
   | nil=>simp at zv
   | cons _ _=>rfl
  have zp:b7 true acc.reverse=2^pairs.length - 1:=by
   cases e:acc.length.beq (K+1)
   . simp [e] at hnc;exact hnc
   . simp [e] at hnc;exact Cu o hnc
  unfold D7
  have zh:(!acc.isEmpty&&beq (b7 true acc.reverse) (2^pairs.length - 1))=true:=by
   simp [z2,zp]
  have zg:a0a (motive:=fun _=>Bool)
    (a0a (motive:=fun _=>Bool) true (q5 (2^pairs.length - 1) acc.reverse) (beq acc.length K))
    (beq (b7 false acc.reverse) (2^pairs.length - 1))
    (beq acc.length (K+1))=true:=by
   cases h1:acc.length.beq (K+1)
   . simp only [d7,ac,↓reduceIte]
     cases h2:acc.length.beq K
     . rfl
     . simp only [d7,↓reduceIte];have zs:acc.length=K:=a0e.mp h2;simp [zs] at zr;exact zr
   . simp only [d7,↓reduceIte];simp [h1] at hnc;exact a0e.mpr hnc
  rw [zh]
  change (⟨0,k4 K lanes - e9 acc.reverse,acc.reverse⟩:g8) ∈
   a0a (motive:=fun _=>List g8) [] [⟨0,k4 K lanes - e9 acc.reverse,acc.reverse⟩]
    (a0a (motive:=fun _=>Bool)
     (a0a (motive:=fun _=>Bool) true (q5 (2^pairs.length - 1) acc.reverse) (beq acc.length K))
     (beq (b7 false acc.reverse) (2^pairs.length - 1))
     (beq acc.length (K+1)))
  rw [zg];exact List.mem_singleton_self _
 | cons w ws ih =>
  intro acc l2 t zf o z1 q;have h:∀ x ∈ acc.reverse,d5 M pairs lanes x:=fun x hx=>o x (List.mem_append_left _ hx);have zk:d5 M pairs lanes w:=o w (a3h _ (List.mem_cons_self));have j:∀ x ∈ ws,d5 M pairs lanes x:=fun x hx=>o x (a3h _ (a1x _ hx))
  have zl:∀ x ∈ acc.reverse++l2,d5 M pairs lanes x:=fun x hx=>by
   rcases a1e.mp hx with ha | hl
   . exact h x ha
   . exact o x (a3h _ (t.subset hl))
  have i:=q;unfold u4 at i;simp only [af,a06,a0h,a0e,i2] at i
  have l:b7 true (acc.reverse++l2)=2^pairs.length - 1:=by
   have hnc:=i.1.2
   cases e:(acc.length+l2.length).beq (K+1)
   . simp [e] at hnc;exact hnc
   . simp [e] at hnc;exact Cu zl hnc
  rw [Wl true (w::ws)];unfold D7;simp only [a1e]
  cases t with
  | cons _ hsub' =>
   left
   have v:req.any (fun r=>beq (land r M) w.tt)=false:=by
    cases zd:req.any (fun r=>beq (land r M) w.tt)
    . rfl
    . exfalso;obtain ⟨r,zm,zn⟩:=a0w.mp zd;have f:=a08.mp z1 r zm;rw [a1c] at f;have zb:land r M=w.tt:=a0e.mp zn;rw [zb] at f;rw [List.map_append,List.nodup_append] at zf;obtain ⟨hnd1,zj,zo⟩:=zf;rw [a04,a0u] at zj;rw [List.map_append,a1e] at f;rcases f with z0 | za
      . exact zo w.tt z0 w.tt (List.mem_cons_self) rfl
      . exact zj.1 ((a2x.map J.tt hsub').subset za)
   have k:lor (b7 true acc.reverse) (b7 true ws)=2^pairs.length - 1 :=
    Co hsub' h j l
   simp only [v,k,Nat.beq_refl,d7,ac,↓reduceIte]
   have hnd':((acc.reverse++ws).map J.tt).Nodup:=by
    have u:(acc.reverse++ws).Sublist (acc.reverse++(w::ws)) :=
     a2x.append (a2x.refl _) (List.sublist_cons_self w ws)
    exact zf.sublist (u.map J.tt)
   have hwf':∀ x ∈ acc.reverse++ws,d5 M pairs lanes x:=fun x hx=>by
    rcases a1e.mp hx with ha | zu
    . exact h x ha
    . exact j x zu
   exact ih acc l2 hsub' hnd' hwf' z1 q
  | cons_cons _ hsub' =>
   rename_i l2'
   right
   have s:ble (a0b acc.length) (K+1)=true:=by
    apply a0h.mpr;have hl:=i.1.1.1.2;simp only [a22,List.length_reverse,a0r] at hl;omega
   have n:(w::acc).reverse++l2'=acc.reverse++(w::l2'):=by simp
   have zc:e9 (w::acc).reverse=e9 acc.reverse+w.c:=by
    rw [a0t,Wn];change e9 acc.reverse+(w.c+0)=_;omega
   have ze:a0f (k4 K lanes - e9 acc.reverse) w.c =
     k4 K lanes - e9 (w::acc).reverse:=by
    rw [zc];exact Nat.sub_sub _ _ _
   have m:∀ x ∈ (w::acc).reverse,d5 M pairs lanes x:=fun x hx=>by
    rw [a0t,a1e,List.mem_singleton] at hx;rcases hx with ha | rfl
    . exact h x ha
    . exact zk
   have hwf_l2':∀ x ∈ l2',d5 M pairs lanes x:=fun x hx=>j x (hsub'.subset hx)
   have y:(k4 K lanes - e9 (w::acc).reverse)&&&g1 lanes.length =
     g1 lanes.length:=by
    apply Ul zt zi m hwf_l2'
    . rw [n];exact i.1.1.1.2
    . rw [n];exact i.1.1.2
   have z:lor (b7 true acc.reverse) w.s1=b7 true (w::acc).reverse:=by
    rw [a0t,y9];change (b7 true acc.reverse)|||w.s1=(b7 true acc.reverse)|||(w.s1|||0);simp
   have k:lor (b7 true (w::acc).reverse) (b7 true ws)=2^pairs.length - 1:=by
    apply Co hsub' m j;rw [n];exact l
   simp only [s,d7,↓reduceIte,A4,ze,i2,y,Nat.beq_refl,z,k]
   have hnd':(((w::acc).reverse++ws).map J.tt).Nodup:=by
    simpa [a0t,a0s] using zf
   have hwf':∀ x ∈ (w::acc).reverse++ws,d5 M pairs lanes x:=by
    simpa [a0t,a0s] using o
   have zq:=ih (w::acc) l2' hsub' hnd' hwf' (by rw [n];exact z1) (by rw [n];exact q);simpa [n] using zq
theorem Ve {M target z m60 j f K:ℕ} {lanes:List (ℕ×ℕ)} {k:List J}
  {A req:List ℕ}
  (za:w7 M target z m60 j f K lanes k A=true)
  (hL:∀ p ∈ lanes,X p.1 A (p.2 - 1))
  (zn:(q6 m60 j f K req M k).all
   (fun s=>!i8 M target z m60 j K true s.ls s.pz s.ws)=true) :
  Z M A K req:=by
 have zv:=za;unfold w7 at za
 simp only [af,a06,a0e,a0h,i2,r5,
  decide_eq_true_eq,a08,ad,a1c] at za
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub,zq⟩,zt⟩,zr⟩,zl⟩,zf⟩,q⟩,r⟩,zz⟩,t⟩,
  m⟩,zb⟩,hcov_inpw⟩,z0⟩:=za
 have xc:target≠0:=fun he=>by simp [he] at zt
 have xb:target≠M:=fun he=>by simp [he] at zr
 let pairs:=t9 M target (a1j i3)
 have zk:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
   M.testBit pq.2=true/\target.testBit pq.2=false:=V7 M target (a1j i3)
 have n:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1 <= p.2/\¬ j4 (e7 p.1) (f2 p.1) (target&&&p.1) (p.2 - 1) 1 (j9 p.1 A):=by
  intro p hp;obtain ⟨⟨⟨⟨z1,zy⟩,zx⟩,xd⟩,_⟩:=t p hp
  have o:target&&&p.1=h9&&&p.1:=by
   rw [zq,a03,a0y M p.1,z1]
  refine ⟨z1,?_,?_,xd,?_⟩
  . rw [o];intro he;simp [he] at zy
  . rw [o];intro he;simp [he] at zx
  . rw [o];exact hL p hp
 have h:∀ p ∈ lanes,1 <= p.2/\p.2 <= 16+K:=fun p hp=>⟨(t p hp).1.2,(t p hp).2⟩;have v:∀ w ∈ k,d5 M pairs lanes w:=fun w hw=>N9 (zb w hw);apply Dz zv hL;intro l hl zs zi hpor';obtain ⟨y,zh⟩:=a1f.mp hl;have i:l.Sublist k:=a3f.mp y;obtain ⟨zj,zu⟩:=af _ _ ▸ zh
 have zc:(⟨0,f - e9 l,l⟩:g8) ∈ q6 m60 j f K req M k:=by
  unfold q6;rw [zf,q,r]
  have h1:=Cp zz h k [] l i
   (by simpa using m) (by simpa using v)
   (by simpa using zj) (by simpa [zf,q,r] using zu)
  simpa [e9,b7] using h1
 have zd:∀ w ∈ l,d5 M pairs lanes w:=fun w hw=>v w (i.subset hw);have zg:(l.map J.tt).Nodup:=m.sublist (i.map J.tt);have htr':=m7 hpor'
 have hcard_l:l.length <= K+1:=by
  have:=m8 htr';rw [a00 zg,a02] at this;omega
 have zw:=M8 K lanes (by omega)
  (fun p hp=>⟨(h p hp).1,by have:=(h p hp).2;omega⟩)
 have ze:=H5 zd (by omega)
 have x:=k9 lanes.length (k4 K lanes) (e9 l) zw.1 ze.1 (fun idx e=>by
  have z2:lanes.getD idx (0,0) ∈ lanes:=by
   rw [a05,a1g e];exact a01 e
  have:=h _ z2;rw [zw.2 idx e,(ze.2 idx e).1];have:=(ze.2 idx e).2;omega)
 have zm:q3 (fun M'=>j9 M' A) lanes K 1 (f - e9 l) l:=by
  rw [r];refine ⟨x.1,fun idx e=>?_⟩
  have z2:lanes.getD idx (0,0) ∈ lanes:=by
   rw [a05,a1g e];exact a01 e
  have xe:=n _ z2;have hlb:=h _ z2;rw [x.2 idx e,zw.2 idx e,(ze.2 idx e).1];have hsl:=(ze.2 idx e).2;refine ⟨by omega,0,0,j9 (lanes.getD idx (0,0)).1 A,by omega,a16 _,?_,by omega⟩;intro w hw;obtain ⟨u,zo,zp⟩:=a0i.mp (z0 w (i.subset hw))
  have xa:w.tt&&&(lanes.getD idx (0,0)).1=u&&&(lanes.getD idx (0,0)).1:=by
   rw [<- zp,a03,a0y M _,xe.1]
  rw [xa]
  by_cases h0:u&&&(lanes.getD idx (0,0)).1=0
  . exact a0d h0
  . by_cases h1:u&&&(lanes.getD idx (0,0)).1=(lanes.getD idx (0,0)).1
    . exact a0c (a0d h1)
    . exact a0c (a0c (a0k.mpr ⟨a0j.mpr (a0i.mpr ⟨u,zo,rfl⟩),h0,h1⟩))
 have h1:=Dn (avM_fn:=fun M'=>j9 M' A) xc xb zk n K true 0
  (f - e9 l) zs l zg zd zm hpor' zi
 rw [<- zl,<- zf,<- q] at h1;have h2:=a08.mp zn ⟨0,f - e9 l,l⟩ zc;change !i8 M target z m60 j K true 0 (f - e9 l) l=true at h2;rw [h1] at h2;exact a3g h2
theorem b9 {M target f m60 e h K:ℕ} {lanes:List (ℕ×ℕ)} {A req:List ℕ}
  (j:a3 M target f m60 e h K lanes=true)
  (hL:∀ p ∈ lanes,X p.1 A (p.2 - 1))
  (i:(q6 m60 e h K req M (j2 M target lanes A)).all
   (fun s=>!i8 M target f m60 e K true s.ls s.pz s.ws)=true) :
  Z M A K req :=
 Ve (N2 j) hL i
theorem d4 {M target f m60 e h K:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ}
  (j:a3 M target f m60 e h K lanes=true)
  (hL:∀ p ∈ lanes,X p.1 A (p.2 - 1))
  (i:(q6 m60 e h K [] M (j2 M target lanes A)).all
   (fun s=>!i8 M target f m60 e K true s.ls s.pz s.ws)=true) :
  X M A K :=
 T6 (b9 j hL i)
theorem n2 {M target f m60 e h K:ℕ} {lanes:List (ℕ×ℕ)}
  (j:a3 M target f m60 e h K lanes=true)
  (hL:∀ p ∈ lanes,a7 p.1 (p.2 - 1))
  (i:(q6 m60 e h K [] M (j2 M target lanes V)).all
   (fun s=>!i8 M target f m60 e K true s.ls s.pz s.ws)=true) :
  a7 M K :=
 Dk (d4 j (fun p hp=>Uq (hL p hp)) i)
theorem Cs {M target e m60 h i K:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ} {f:List J}
  (hI:f=j2 M target lanes A)
  (k:a3 M target e m60 h i K lanes=true)
  (hL:∀ p ∈ lanes,X p.1 A (p.2 - 1))
  (j:([⟨0,a0f i (e9 f),f⟩]:List g8).all
   (fun s=>!i8 M target e m60 h K true s.ls s.pz s.ws)=true) :
  Z M A K A:=by
 subst hI;exact G5 k hL j
theorem Dc {M target f m60 e h K:ℕ} {lanes:List (ℕ×ℕ)} {A req:List ℕ} {j:List J}
  (hI:j=j2 M target lanes A)
  (k:a3 M target f m60 e h K lanes=true)
  (hL:∀ p ∈ lanes,X p.1 A (p.2 - 1))
  (i:(q6 m60 e h K req M j).all
   (fun s=>!i8 M target f m60 e K true s.ls s.pz s.ws)=true) :
  Z M A K req:=by
 subst hI;exact b9 k hL i
noncomputable abbrev v7 (h target e m60 f k:ℕ) (s:g8):Bool :=
 !i8 h target e m60 f k true s.ls s.pz s.ws
noncomputable abbrev E3 (h target e m60 f k:ℕ) (q:Bool×g8):Bool :=
 !i8 h target e m60 f k q.1 q.2.ls q.2.pz q.2.ws
noncomputable abbrev a6 (M T NG M60 GD BI K:ℕ) (req:List ℕ) (L:List (ℕ×ℕ)) (A:List ℕ):Bool :=
 (q6 M60 GD BI K req M (j2 M T L A)).all (v7 M T NG M60 GD K)
theorem We {K m60 u:ℕ} {masks:List ℕ}
  (z1:a3 b4 h9 u m60 0 0 K []=true)
  (v:V.all (fun x=>(land x b4==x)&&(x != 0)&&(x != b4))=true)
  (z0:(q6 m60 0 0 K [] b4 (j2 b4 h9 [] V)).all
   (fun s=>masks.any (fun m=>s.ws.map J.tt==B m))=true)
  (every:∀ m ∈ masks,Z b4 (B m) K (B m)) :
  a7 b4 K:=by
 have f:=N2 (A:=V) z1;have z:=f;unfold w7 at f
 simp only [af,a06,a0e,a0h,i2,r5,
  decide_eq_true_eq,a08,ad,a1c] at f
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_,_⟩,_⟩,_⟩,_⟩,t⟩,hguard⟩,hbinit⟩,z2⟩,_⟩,
  k⟩,j⟩,_⟩,_⟩:=f
 let pairs:=t9 b4 h9 (a1j i3)
 have o:∀ w ∈ j2 b4 h9 [] V,d5 b4 pairs [] w :=
  fun w hw=>N9 (j w hw)
 apply Dk;apply T6;apply Dz z a5;intro l hl zs hz hp;obtain ⟨i,p⟩:=a1f.mp hl;have r:l.Sublist (j2 b4 h9 [] V):=a3f.mp i;obtain ⟨q,y⟩:=af _ _ ▸ p
 have n:(⟨0,0 - e9 l,l⟩:g8) ∈
   q6 m60 0 0 K [] b4 (j2 b4 h9 [] V):=by
  unfold q6
  have h1:=Cp (lanes:=[]) z2 (fun _ h=>by cases h)
   (j2 b4 h9 [] V) [] l r
   (by simpa using k) (by simpa using o)
   (by simpa using q) (by simpa [t,g1,k4] using y)
  rw [t];simpa [e9,b7,g1,k4] using h1
 have h:=a08.mp z0 ⟨0,0 - e9 l,l⟩ n;obtain ⟨m,hm,he⟩:=a0w.mp h;have e:=beq_iff_eq.mp he;rw [e] at hp;exact Ud v (every m hm) zs hz hp
abbrev aw:=[(2929355,9)]
abbrev ax:=[(255651855,10),(255591375,10)]
abbrev ay:=B 3839
abbrev az:=B 4031
abbrev aF:=B 3071
abbrev aN:=B 2047
abbrev bc:=B 4079
abbrev bd:=B 4091
abbrev be:=B 3967
abbrev bf:=B 4063
abbrev bg:=B 4087
abbrev bh:=B 3055
abbrev bi:=B 3583
abbrev bj:=B 3807
abbrev bk:=B 4094
abbrev bl:=B 4093
abbrev bn:=B 3063
abbrev bo:=B 2043
abbrev bp:=B 3935
abbrev bq:=B 3835
abbrev br:=B 3579
abbrev bs:=B 3039
abbrev bt:=B 2031
abbrev bu:=B 3831
abbrev bv:=B 4015
abbrev bw:=B 3951
abbrev bx:=B 2039
abbrev bz:=B 4023
abbrev bL:=B 3069
abbrev bR:=B 3823
abbrev ca:=B 3551
abbrev cb:=B 3067
abbrev cc:=B 4029
abbrev cd:=B 2046
abbrev ce:=B 2045
abbrev cf:=B 3999
abbrev cg:=B 3966
abbrev ch:=B 3959
abbrev ci:=B 3567
abbrev cj:=B 2015
abbrev ck:=B 4030
abbrev cl:=B 4027
abbrev cm:=B 3575
abbrev cn:=B 3837
abbrev co:=0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
abbrev cp:=8726282760
abbrev cq:=0xfffffffffffffffffffffffff
abbrev cr:=0xffffffffffffffffffffffff
abbrev cs:=34905131040
abbrev ct:=4363141380
abbrev cu:=0x7fffffffffffffff
abbrev cv:=1090785345
abbrev cw:=67645734912
abbrev cx:=2181570690
abbrev cy:=258048
abbrev cz:=50478382016
abbrev da:=0x820820820820820820820820820820820820820820820820820820820820820820
abbrev db:=16515072
abbrev dc:=1056964608
abbrev dd:=0x3fffffffffffffffffffffffffffffffffffff
abbrev de:=17452565520
abbrev df:=0x7ffffffffffffffffffffffff
abbrev dg:=255652815
abbrev dh:=0x3ffffffffffffffffffffffffffffffffffffff
abbrev di:=0x7ffffffff
abbrev dj:=31625172829
abbrev dk:=0x820820820
abbrev dl:=40811133440
abbrev dm:=0xffffffffffffffff
abbrev dn:=0x20820820
abbrev dp:=22548579669
abbrev dq:=0x820820820820820820
abbrev dr:=9667248576
abbrev ds:=30534534912
abbrev dt:=0x20820820820820820820820820820820
abbrev du:=369100160
abbrev dv:=784001966
abbrev dw:=494260253
abbrev dx:=374867328
abbrev dy:=58062372361
abbrev dz:=49404373888
abbrev ea:=0x820820820820
abbrev eb:=0x820820820820820
abbrev ec:=801045487
abbrev ed:=187990470
abbrev ee:=0x2142200882566dc5620ca8443d00d36d925f8475413cd8526d80de5462403cc2d72e314b
abbrev ef:=21815623680
abbrev eg:=10657104374
abbrev eh:=12516335
abbrev ei:=0x20820820820820820820820820820
abbrev ej:=0xfffffffffffffff
abbrev ek:=0x820820820820820820820820820820820820820
abbrev el:=67662345
abbrev em:=0xfffffffff
abbrev en:=0x5d6451d134b7e34d70da6c224e3c886055411c29001818c
abbrev eo:=0x820820
abbrev ep:=511182720
abbrev er:=0x20820820820820
abbrev es:=30064772864
abbrev et:=21542032905
abbrev eu:=10083139924
abbrev ev:=937393655
abbrev ew:=0x20820820820
abbrev ex:=48318569280
abbrev ey:=637692288
abbrev ez:=0x20820820820820820820
abbrev fa:=511182750
abbrev fb:=0x5064985c04d258c55e38a59c4443563e251a2c21d42601cb4dd4c56573516e34c10df55b543
abbrev fc:=46171077355
abbrev fd:=30534534940
abbrev fe:=11451115
abbrev ff:=255591375
abbrev fg:=31625054016
abbrev fh:=31138633565
abbrev fj:=0x820820820820820820820820820
abbrev fk:=707953062
abbrev fl:=647653760
abbrev fm:=374865920
abbrev fo:=65431392000
abbrev fp:=32220120960
abbrev fq:=31625054045
abbrev fr:=21810382080
abbrev fs:=0xffffffffffffff
abbrev ft:=0x59a4e04885425ce4d689c7e278a8448d07d96076c174d7982402cc85b14f8dd
abbrev fu:=0x1d425a2a01822ce7d685c7848d05594815cd5526d885e2466c074c0db14f15d
abbrev fv:=12250030
abbrev fw:=0x20609868051238c81e11c15d0590db
abbrev fx:=391906775
abbrev fy:=48330362925
abbrev fz:=41886316992
abbrev ga:=76048904
abbrev gb:=12249984
abbrev gc:=11451072
abbrev gf:=221564941
abbrev gg:=23997187456
abbrev gh:=16240701
abbrev gi:=0x6dd0c53d124b86355761900130d18779f49361c00431018a7a2496
abbrev gj:=0x5d675c8e22ca1444505d27588de2c614044c
abbrev gk:=0x48649858a59c50851a5cb5dd4c74d954955b
abbrev gl:=0x3a038242240435f34131e3003e13c3463445
abbrev gm:=0x5d6451d134b4e37d70da6c224e3c856085411c2905a201818c49e
abbrev gn:=749734656
abbrev gp:=0xfffff
abbrev gq:=48330362880
abbrev gr:=48318569325
abbrev gu:=46171077312
abbrev gv:=13958644557
abbrev gw:=886259712
abbrev gx:=477103900
abbrev gy:=11717376
abbrev gz:=1056698240
abbrev ia:=0x49401a62018878230e11c12205905f79801e0db0e115d163
abbrev ib:=70737
abbrev ic:=0x8467988008d288c7de24a85c2042d62501e26c87da7c275484e6600cb65d7c57d76d10635470597d30cd3c955b843
abbrev ie:=0x5da5a04884c254e55645c42230a3443d05d375945f6077416cd5528d83de3c644084c5d515b16144974374f2dd163
abbrev ig:=0x2142da2a01881c224e25645c42230a3443d02d375945f6077416cd1925d825e2c054c5d515b1612c974374f8dd445
abbrev ii:=755161965
abbrev ij:=724992486
abbrev ik:=422871060
abbrev il:=340869120
abbrev im:=218157901
abbrev io:=40349356032
abbrev ip:=39738298368
abbrev iq:=30064772892
abbrev ir:=2929355
abbrev it:=12247086
abbrev iu:=0x71459a2a010888240e6d655c2620ca8443d06d355985f2470c13cd5526d825e0c68403cc6d50e10c97572e314b
abbrev iv:=0x70668075264c6de2042d61d026215404e0e04d15633df
abbrev iw:=0x65435a4e01c87c204e75645c5e22ca8c415035305905f34145215875e2c65c08cc6d53db3e13c31578dd463445
abbrev ix:=0x59a4e04885425ce66260a6c47507878418cd2402cc14f
abbrev iy:=0xffffffff
abbrev iz:=0x7948da8887c284e31645c86240a3443d04935d979f30748154d6127588de4465c06cc4552db3c92c315d44b
abbrev ja:=0x1550c908f12100305b8d610a8107847dc14b5114854dd51208638c81e3803584d404868e7e034265a64704d
abbrev jb:=0x20820820820820820
abbrev jc:=83906565
abbrev jd:=76053001
abbrev je:=477102080
abbrev jf:=469763868
abbrev jg:=340788480
abbrev jh:=0x7545da8e04482c214e5d675c8e214a4442d07535d98df2c714144d6d255885e3c62400cc0c93c344b445
abbrev ji:=0x9411601361979f18748130d15575b8e12c95c344f
abbrev jj:=32220120990
abbrev jk:=31146116957
abbrev jl:=22554083349
abbrev jm:=11811205824
abbrev jn:=0x7ffffffffffffff006003000c006000c0030008006003000800801000e67380000000008000408080
abbrev jo:=0x7fffffffffffffc000000000000000000000000000000000000000003ffff80000000000000000000
abbrev jp:=0x7fffffffffffffc000000000000000000000000000000000000000000e67380000000000000000000
abbrev jq:=0x7fff02120448110227ffc884222100420108044047ffc8144184108230000403800110810e0000808
abbrev jr:=0x7ffe00000000000007ffc000000000000000000007ffc000000000003e000007e00000003f0000000
abbrev js:=0x7ffe00000000000007ffc000000000000000000007ffc0000000000030000003800000000e0000000
abbrev jt:=0x7801e003e00f003ff9e00f003c01e003e00f007801e00f00780780f00840203c10820104208204040
abbrev ju:=0x7801e003e00f000001e00f003c01e003e00f007801e00f00780780f0084027c410820104208204040
abbrev jv:=0x7801e003e00f000001e00f003c01e003e00f007801e00f00780780f00840200410820104208204040
abbrev jw:=0x248091009202882904902440890490089022809404922488ffffff292110810208408840800070f00
abbrev jx:=0x24809100920288290490244089049008902280940492248800000129211081020840884080078f000
abbrev jy:=0x248091009202882904902440890490089022809404922488000001292110810208408840800000000
abbrev jz:=0x10224044411fffc088444211fff84110447fff0888404201101104104000c080007000c0042020101
abbrev ka:=0x1022404441100000884442110000411044400008884042011011041040003880008c0130042020101
abbrev kb:=0x102240444110000088444211000041104440000888404201101104104000008000000000042020101
abbrev kc:=0x91024202881221442221108444224842a1128fffa2411208a08a3ffd08840408210000182101000f
abbrev kd:=0x91024202881221442221108444224842a112800022411208a08a200108840408210000e4210100f0
abbrev ke:=0x91024202881221442221108444224842a112800022411208a08a2001088404082100000021010000
abbrev kf:=0x7001c001800e00c07fffffffff81c001800e006001c00e00600600c00040024718c2002000102020
abbrev kg:=0x7001c001800e00c0000000000001c001800e006001c00e00600600c000400238e702002000102020
abbrev kh:=0x7001c001800e00c0000000000001c001800e006001c00e00600600c0004002000002002000102020
abbrev kk:=0x244088bfff0447ff808802200880a2fffc051031008804204204804801807c104201800084040202
abbrev kl:=0x2440888000044400008802200880a200000510310088042042048048007003904202600084040202
abbrev km:=0x2440888000044400008802200880a200000510310088042042048048000000104200000084040202
abbrev kn:=0x80030006001803001000c00307fffffffffffff802001801001003040000004002673e500081000
abbrev ko:=0x80030006001803001000c00300000000000000000200180100100304000000400198c1900081000
abbrev kp:=0x80030006001803001000c0030000000000000000020018010010030400000040000000100081000
abbrev kq:=0x7000e001800600c00e003800c003800600180187fffffffff00e00c002101000080420718f80010
abbrev kr:=0x7000e001800600c00e003800c00380060018018000000000000e00c0021010000804204e7070010
abbrev ks:=0x7000e001800600c00e003800c00380060018018000000000000e00c002101000080420400000010
abbrev kt:=71389193
abbrev ku:=10119552
abbrev kv:=0xe001c007001c03801c0070038007001c007007801c00700ffffffc22108082104421001080f0f0
abbrev kx:=0xe001c007001c03801c0070038007001c007007801c00700f000000221080821044210010800f0f
abbrev ky:=0xe001c007001c03801c0070038007001c007007801c00700f000000221080821044210010800000
abbrev kz:=0x20820820820820820820820820
abbrev la:=0x102120448110220000884222100420108044040000814418410820e00040460011081310000808
abbrev lc:=0x102120448110220000884222100420108044040000814418410820000040000011081000000808
abbrev ld:=920350080
abbrev lf:=857080310
abbrev lg:=477103872
abbrev lh:=374957440
abbrev li:=357826560
abbrev lj:=335627520
abbrev lk:=255651855
abbrev ll:=0x544da6601c87c234e0d655c6e224a8443d001349961f18778130d61279801e8550db15715d163
abbrev lm:=0x7467006d268c65e8ca65c8848568107e24488023d43605cb6dd8455573d14e38477c10d3549
abbrev ln:=0x20820
abbrev lp:=0x3fff0003ff80000000000000fffc000000000000000000000001f07f800003e00000000000
abbrev lq:=0x3fff0003ff80000000000000fffc000000000000000000000001807c000001800000000000
abbrev lr:=48330365805
abbrev lu:=47244823296
abbrev lv:=31625172800
abbrev lw:=14909496
abbrev lx:=13958696973
abbrev ly:=0x7542da8e04481425ce6561dc7e234a0444d01d33596d225885e3c60c054c2553db2d745d
abbrev lz:=0x51d68521138b0a381781a5025596c124d3c70df85385b54359c5842905a249848018c49e
abbrev ma:=0x4d665c7e21ca044350
abbrev mb:=0x3a008838249661c32200a78419049361919f78730100d01e3063003e10c93c346314b445
abbrev md:=872631552
abbrev me:=783999022
abbrev mf:=6555225
abbrev mg:=620910949
abbrev mh:=469876764
abbrev mi:=4526097
abbrev mj:=392000983
abbrev ml:=0xfffc000000000fff80000003fff0000000000000000000000f80000fc01f0000000000
abbrev mm:=0xfffc000000000fff80000003fff0000000000000000000000c000007000c0000000000
abbrev mo:=0x7fffffffffffff
abbrev mq:=0x3fffffffffffff
abbrev mr:=0x3ff800000000000000000000000000000000000000000007f800000000000000000
abbrev ms:=0x3ff8000000000000000000000000000000000000000000003800000000000000000
abbrev mt:=0x3006003000c006000c0030008006003000800801003198c00000000008000408080
abbrev mu:=0x3006003000c006000c0030008006003000800801000000000000000008000408080
abbrev mv:=80313345
abbrev mw:=0xa28a28a288e59e49679e38e3a259659659659669a69a69a69a69a69a68e38e4924
abbrev mx:=0x81481a38889689c40a8d35d975f4471412cd8525586de3c60c024c6d585b7578dd
abbrev my:=7079643
abbrev mz:=6657625
abbrev nd:=6656025
abbrev nf:=0x41040041001001041040001001041040000040041001001000041001000040040
abbrev ng:=0x41001041000000041000040040000001040001041000000000000000000040000
abbrev nh:=0x41000041000001040040000001000041000000000000000001041000000000000
abbrev ni:=0x40040000040040040001040041041040040041040000040001000000000001000
abbrev nj:=0x40001041001040000040000000000001041001001040001041041041041001041
abbrev nl:=0x40001000000040000000000000000000000001000040000041040040000001001
abbrev nm:=5368729605
abbrev nn:=0x7fffffffff8000000000000000000000000000000000007fffc0000000000000
abbrev np:=0x7fffffffff8000000000000000000000000000000000004718c0000000000000
abbrev nq:=0x1041000001000001000001000040000000000041041001040040041000040041
abbrev nr:=0x1040040040000000040000041040000000000000000040000001040001000000
abbrev nt:=0x1000041000000001000000040001000001001000041000000000000000000000
abbrev nv:=903303221
abbrev nx:=889412981
abbrev ny:=56922427392
abbrev nz:=56720834560
abbrev oa:=469878556
abbrev ob:=443025050
abbrev oc:=439353750
abbrev od:=40811129344
abbrev oe:=38664290304
abbrev og:=37581109475
abbrev oh:=30072111132
abbrev oi:=22900901205
abbrev oj:=218157069
abbrev ol:=21541946880
abbrev oo:=15036056448
abbrev oq:=0x74668071264c6de2ca75c2042d61d026214815404e0e05cb4d15634c73df549
abbrev os:=0x41000040000000001040000001001001000041041041041001041041001041
abbrev ot:=0x41000001040001040000040000000000040000000041040000000040000000
abbrev ou:=0x79401a4a018860230e89611c49361979f18700130d7920188550db8d715d
abbrev ov:=0x70629858011240c89e68a21c50409639082268850274b5c56474c16c9543
abbrev ow:=0x5540da2603c86c284e11c2a240a0591df34701819e3063e13c915d2e344b
abbrev ox:=0x2142d675c8e25ca1444502536d985f5470c13cd5d27588de2c614044c2d7
abbrev oy:=0x10629858071240c89e58a11c08809a50214b15d5c50470594c10c90db543
abbrev oz:=0x1000041000001001040000040041040000001040000000001000000000
abbrev o0:=8593244544
abbrev o3:=664537575
abbrev o5:=528349120
abbrev o7:=352322880
abbrev o8:=238609280
abbrev o9:=238608398
abbrev pa:=218157888
abbrev pb:=1022611200
abbrev pc:=71829000
abbrev pd:=49404185472
abbrev pe:=47256177408
abbrev pf:=41886317031
abbrev pg:=39728601408
abbrev ph:=26843648025
abbrev pk:=23997186048
abbrev pl:=16110121920
abbrev pm:=13958644544
abbrev pn:=13958643725
abbrev po:=11274987
abbrev pp:=11012736
abbrev pt:=10119590
abbrev pu:=0x7fffffffffffff800000000000000000000000003ffffc00000000
abbrev pv:=0x7fffffffffffff800000000000000000000000002673e400000000
abbrev pw:=0x5d675c8e22ca1444505d37598df2c714144d5d27588de2c614044c
abbrev px:=0x5d675c8e22ca1444505d27588de2c614044c5d575b8e12c914344f
abbrev py:=203840
abbrev ra:=0x208e3924924921862
abbrev rb:=3728256
abbrev rc:=2929344
abbrev rd:=783813504
abbrev re:=647498112
abbrev rf:=620757029
abbrev rg:=486659933
abbrev rh:=469762076
abbrev ri:=357826581
abbrev rj:=320078294
abbrev rk:=234939264
abbrev rl:=218104653
abbrev rm:=203889
abbrev rn:=183084
abbrev ro:=15711936
abbrev rp:=13844480
abbrev rq:=120669
abbrev rr:=11184810
abbrev rt:=11184768
abbrev ru:=11182122
abbrev rv:=0x2142962536d985f5470c13cd5526d885e2460c03cc2552d7
abbrev rx:=0x8849661c7a200a18431049361979f18700130d0060c914b
abbrev ry:=0x8120738d7928137d48558968d77987d981a85b89c8dd81f
abbrev rz:=8944137
abbrev sc:=6657600
abbrev sd:=6553625
abbrev se:=55901769216
abbrev sf:=47256357632
abbrev sg:=47256174636
abbrev sh:=40812308864
abbrev si:=40359055397
abbrev sj:=39728599040
abbrev sk:=38663114761
abbrev sl:=3572198
abbrev sn:=30534533148
abbrev so:=2884299
abbrev sp:=24702092759
abbrev sq:=22906404885
abbrev sr:=22554083328
abbrev ss:=21474924041
abbrev su:=0x3ffff
abbrev sv:=178923
abbrev sw:=153957
abbrev sx:=0xfff8000000000001ffc00000000000000fc000000ff
abbrev sy:=0xfff8000000000001ffc00000000000000180000000f
abbrev s2:=738200364
abbrev s3:=664694823
abbrev s4:=647651366
abbrev s5:=637536640
abbrev s6:=620910912
abbrev s7:=469878528
abbrev s8:=357912597
abbrev s9:=352321557
abbrev ta:=335545620
abbrev tb:=13581555
abbrev tc:=13581504
abbrev td:=13045809
abbrev te:=11980845
abbrev tf:=11448363
abbrev tg:=0x4c04815025c35845451c62c934c44f65875b7de8e1
abbrev th:=0x3003c13823434044454865475084c958a5cb6d985f
abbrev ti:=9667248164
abbrev tj:=9663709524
abbrev tk:=9529622784
abbrev tm:=5059795
abbrev tn:=2928651
abbrev tp:=174762
abbrev tq:=116480
abbrev tr:=0x7fffffffff0000000000000000000003ffff0000
abbrev ts:=0x7fffffffff000000000000000000000318f80000
abbrev tu:=45771
abbrev tv:=0x9659659a69a69a79e79e79e38e38e29658a28e3
abbrev tw:=0x41041000000000000000000000001000000000
abbrev tx:=0x41000000000001001001040000000041041041
abbrev ty:=0x40000001001040001041040000040041000001
abbrev tz:=0x1000040040001040001040001000041000040
abbrev ua:=65431392060
abbrev ub:=48330365760
abbrev uc:=47244820524
abbrev ud:=39738298405
abbrev ue:=30541874972
abbrev uf:=23991420288
abbrev ug:=22906404864
abbrev uh:=22900899861
abbrev ui:=15179328
abbrev uj:=11717420
abbrev uk:=116508
abbrev ul:=0x5d675c8e22ca1444505d575b8e12c914344f
abbrev um:=0x4d61ca3507e204465c4d71cb3517e304565d
abbrev uo:=0x4d465a7e01c804234e4d665c7e21ca044350
abbrev uq:=9177315
abbrev ur:=872631604
abbrev ut:=784001920
abbrev uu:=783813550
abbrev uv:=766955565
abbrev uw:=7190208
abbrev ux:=715655850
abbrev uy:=698616425
abbrev uz:=688030052
abbrev va:=664697319
abbrev vb:=630607909
abbrev vc:=613416996
abbrev vd:=5768598
abbrev ve:=486541149
abbrev vf:=3727374
abbrev vg:=303038848
abbrev vh:=218104640
abbrev vi:=218103821
abbrev vj:=102260736
abbrev vk:=0x41000041000041041001041040000000000
abbrev vl:=0x40041040001041040001000000000040000
abbrev vm:=0x1000001041041041040040000000001000
abbrev vn:=0xfffffe0000000000000000000007fff00
abbrev vo:=0xfffffe000000000000000000000070f00
abbrev vp:=1022607420
abbrev vq:=0x41040040000040040000000001000001
abbrev vr:=0x41001041040000000000000040000040
abbrev vs:=0x27968a659659659a69a69a78a38e4925
abbrev vt:=0x258e9a28a28a69a699659a78e3924925
abbrev vu:=0x1041040000041000000000040000000
abbrev vv:=0x1040040040001001000001040040041
abbrev vw:=0x1001041040041001041041000000001
abbrev vx:=0x1000040000001000001041000000001
abbrev vy:=0x1000000001000000041040000040000
abbrev vz:=9850917
abbrev wc:=9320640
abbrev wd:=7454748
abbrev we:=7340060
abbrev wf:=71828992
abbrev wg:=67131913
abbrev wh:=6389784
abbrev wi:=4981971
abbrev wj:=15974460
abbrev wk:=13045760
abbrev wl:=12668937
abbrev wm:=12513327
abbrev wn:=0xfffffc00000000000000000000ffff
abbrev wo:=0xfffffc00000000000000000000f0f0
abbrev wp:=0x8269a58e49249249249249218618a2
abbrev wq:=0x820820820820820820820820820820
abbrev wr:=0x60668a21c08451639082274b6476c9
abbrev wt:=0x10671828059240c89e08814b0470c9
abbrev wu:=0x41041001040041001001001001041
abbrev wv:=0x41000000000001000000000000040
abbrev ww:=0x269a58e49249249249249218618a2
abbrev wx:=0x209a38e39249249249248618a28a2
abbrev wy:=903303168
abbrev wz:=822287473
abbrev xd:=749734700
abbrev xe:=732695275
abbrev xf:=528222175
abbrev xg:=511305600
abbrev xh:=494262080
abbrev xi:=460175040
abbrev xj:=426088000
abbrev xk:=426086425
abbrev xl:=419534400
abbrev xm:=340787220
abbrev xn:=119275520
abbrev xo:=117440519
abbrev xp:=0x1041040000000001040001000000
abbrev xq:=0x1041000001041040000000000000
abbrev xr:=0x1040041000040040041000041041
abbrev xt:=0x1000040040000040001000000001
abbrev xu:=0x1000000000040040001000001000
abbrev xv:=65447116860
abbrev xw:=64424759040
abbrev xx:=61203517497
abbrev xy:=56908537205
abbrev xz:=55848419328
abbrev ya:=53261
abbrev yc:=49404185518
abbrev yd:=49073544045
abbrev ye:=47256354860
abbrev yf:=45801974442
abbrev yg:=45097331370
abbrev yh:=40812306432
abbrev yi:=31146233885
abbrev yj:=31138633536
abbrev yk:=31138514781
abbrev yl:=30541874944
abbrev ym:=30534649600
abbrev yn:=26843649625
abbrev yo:=26172456984
abbrev yp:=25081939415
abbrev yq:=23694148608
abbrev yr:=23628088726
abbrev yu:=23627040264
abbrev yv:=22906490901
abbrev yw:=22900987221
abbrev yx:=21546139648
abbrev yy:=21542032896
abbrev yz:=21479032329
abbrev zd:=13958697805
abbrev ze:=13958697792
abbrev zf:=11811160779
abbrev zg:=10083139904
abbrev zh:=10083107136
abbrev zi:=0xa68a689a69a69e38e38e4924924
abbrev zj:=0xa289e39659a69a78e38e4924924
abbrev zk:=0x9659a69a69a69a38e4924861862
abbrev zl:=0x41001040040001040001001000
abbrev zm:=0x40001000040000040040000040
abbrev zn:=0x219249249249249249218628a2
abbrev zo:=0x209249249249249249218628a2
abbrev zp:=9318400
abbrev zq:=7989150
abbrev zr:=5505045
abbrev zt:=4457553
abbrev zu:=4265481
abbrev zv:=3670030
abbrev zw:=3571764
abbrev zx:=2392144
abbrev zy:=0x1040000041040000001000000
abbrev zz:=0x1000001001001000000000000
abbrev L0:=99864
abbrev L3:=9667084628
abbrev L5:=8992588032
abbrev L7:=8593080726
abbrev L8:=7633633735
abbrev L9:=7633633287
abbrev St:=7518028224
abbrev aa0:=15978240
abbrev aa1:=15445632
abbrev aa2:=10918505
abbrev aa3:=1075183616
abbrev aa4:=1039650877
abbrev aa5:=1006882620
abbrev aa6:=0x8e38e38e38e3861861861861
abbrev aa7:=0x820820820820820820820820
abbrev aa8:=0x238a28a2
abbrev aa9:=0x228a38e3
abbrev ab0:=0x7ffffffffffffffffffffff
abbrev ab1:=0x249249249249249218628a2
abbrev ab2:=0x20820820820820820820820
abbrev ab3:=0x1040000000000000000000
abbrev ab4:=0x1001040001041040040040
abbrev ab5:=976388480
abbrev ab6:=872418560
abbrev ab7:=852176000
abbrev ab8:=840040832
abbrev ab9:=766774125
abbrev ac0:=754977645
abbrev ac1:=749731840
abbrev ac2:=688036457
abbrev ac3:=647653798
abbrev ac4:=54093
abbrev ac5:=528222144
abbrev ac6:=503318430
abbrev ac7:=477216768
abbrev ac8:=460064448
abbrev ac9:=456425920
abbrev ad0:=453097179
abbrev ad1:=443025024
abbrev ad2:=439353728
abbrev ad3:=419463508
abbrev ad4:=405799188
abbrev ad5:=385877463
abbrev ad6:=385877440
abbrev ad7:=357912576
abbrev ad8:=357827925
abbrev ad9:=323749056
abbrev ae0:=303038464
abbrev ae1:=301990272
abbrev ae2:=289669137
abbrev ae3:=286523412
abbrev ae4:=269484032
abbrev ae5:=251720655
abbrev ae6:=238608384
abbrev ae7:=238551040
abbrev ae8:=234881920
abbrev ae9:=221564928
abbrev af0:=201327372
abbrev af1:=187478016
abbrev af2:=119304199
abbrev af3:=119275975
abbrev af4:=117469191
abbrev af5:=102236544
abbrev af6:=0x9a49e59a69a68e49218a2
abbrev af7:=0x820820820820820820820
abbrev af8:=0x7ffffff
abbrev af9:=7866270
abbrev ag0:=7720989
abbrev ag1:=6817434
abbrev ag2:=6293016
abbrev ag3:=3994575
abbrev ag4:=3670912
abbrev ag5:=237177
abbrev ag6:=170601
abbrev ag7:=102425
abbrev ag8:=0x40001040001040001001
abbrev ag9:=0x269a69a4924921861862
abbrev ah0:=0x268e39249249248a28a2
abbrev ah1:=0x249249259659628a28a0
abbrev ah2:=0x249248e48618a28a28a2
abbrev ah3:=(gc,8)
abbrev ah4:=(rc,6)
abbrev ah5:=(rb,6)
abbrev ah6:=(mi,5)
abbrev ah7:=(je,5)
abbrev ah8:=(jc,5)
abbrev ah9:=(im,8)
abbrev ai0:=(fr,5)
abbrev ai1:=(fv,10)
abbrev ai2:=(ff,10)
abbrev ai3:=(ya,5)
abbrev ai4:=(lj,5)
abbrev ai5:=(li,5)
abbrev ai6:=(il,5)
abbrev ai7:=(gw,7)
abbrev ai8:=(gb,8)
abbrev ai9:=(fl,8)
abbrev aj0:=(dx,6)
abbrev aj1:=(37449,5)
abbrev aj2:=(cz,11)
abbrev aj3:=(tq,5)
abbrev aj4:=(ru,6)
abbrev aj5:=(nm,5)
abbrev aj6:=(nd,7)
abbrev aj7:=(me,9)
abbrev aj8:=(lx,7)
abbrev aj9:=(ib,5)
abbrev ak0:=(du,5)
abbrev ak1:=(2665,5)
abbrev ak2:=(1625,5)
lemma g0:V.all (fun x=>(Nat.land x b4==x)&&(x != 0)&&(x != b4))=true:=by decide +kernel
lemma g5:V.Nodup:=by decide +kernel
abbrev Tg:List (ℕ×ℕ):=[]
abbrev Th:List (ℕ×ℕ):=[]
abbrev Ti:=[(L0,5),aj3]
abbrev Tj:List (ℕ×ℕ):=[]
abbrev Tk:List (ℕ×ℕ):=[]
abbrev Tl:=[ak0,(fm,5)]
abbrev Rv:List (ℕ×ℕ):=[]
abbrev Rw:List (ℕ×ℕ):=[]
abbrev Rx:=[(jf,7),(ta,5),ai0,(sn,6)]
abbrev Ry:List (ℕ×ℕ):=[]
abbrev Rz:=[(so,6),(mf,6),(ag1,6),(wi,6)]
abbrev Sa:=[(wc,8),(rr,9),(tf,9),(aa2,8),(sv,8),(145600,5)]
abbrev Sb:=[(pn,5),(pm,5)]
abbrev Sc:List (ℕ×ℕ):=[]
abbrev Sd:List (ℕ×ℕ):=[]
abbrev Se:=[(oe,5)]
abbrev Sf:=[(lu,7),(pg,7),(pm,5)]
abbrev Sl:List (ℕ×ℕ):=[]
abbrev Sg:=[(zf,8),(og,9),(gu,9),(37581107235,7),(yg,8),(45097156650,4),(36507363456,5)]
abbrev Sh:=[ai7,(rp,5),(wk,5),ai6,ai5]
abbrev Si:List (ℕ×ℕ):=[]
abbrev Sj:=[aj6,(we,5),(zr,5),ah6,(7454720,4),(sd,5)]
abbrev Sk:=[ah7,ak0,(lg,6),aj0]
abbrev Sm:=[(14110773,9),(ag0,9),(td,7),aj6,(wj,8),(zr,5),(we,5),(rp,5),(sd,5),(wk,5),(lw,6),(wh,4)]
abbrev Sn:List (ℕ×ℕ):=[]
abbrev So:=[(sj,4)]
abbrev Hy:=[(L0,5),ak2,aj9]
abbrev Lo:=[aj6,(mf,7),(L0,5),(ag7,5),(ag2,5),ak2,aj9,ah6,(sc,6),(104025,8)]
abbrev Lp:=[aj6,(mf,7),(L0,5),(ag7,5),(ag2,5),ak2,aj9,ah6,(sc,6)]
abbrev Ey:List (ℕ×ℕ):=[]
abbrev Ez:=[(30072112896,6),(27924104832,5)]
abbrev Fa:List (ℕ×ℕ):=[]
abbrev Fb:=[(208000,4)]
abbrev Fc:=[(sc,6),(xl,5)]
abbrev Fd:=[(ds,7),(yj,8),(es,5),ai0,(26843648000,4),(26843547200,4),(26843649600,6)]
abbrev Fe:=[(yn,9),(fd,9),(lv,10),(ph,7),(iq,7),(oi,8),(yo,5),(18253680657,5),(18538823697,5),ai0,(dp,6),(25769902104,4),(26843547225,7),(25769805336,5)]
abbrev Ld:=[aj6,(wj,8),(ag7,5),(sd,5),(we,5),ah6,(zr,5),(ag0,9)]
abbrev Le:=[aj6,(wj,8),(ag7,5),(sd,5),(we,5),ah6,(zr,5)]
abbrev Ff:=[(aa2,8),(rr,8),(9320675,8),(sv,8),(tf,8),ah3,(po,8),(ir,8),(10915881,6),(uq,6),ah4,(so,6),(10918464,6),(tp,6),(145635,6),aj4]
abbrev Fg:=[ai7,(oe,5),(39268122624,5),(ef,5)]
abbrev Fh:=[(lu,7),(47982840576,7),(s7,7),(ds,7),(56707206400,8),(183040,5)]
abbrev Fi:=[(oj,7)]
abbrev Fj:=[(fz,10),(44023585344,7),(gy,7),(gq,8),(3195648,5),ah4]
abbrev Fk:=[(gy,7)]
abbrev Fl:=[(ta,5)]
abbrev Fm:List (ℕ×ℕ):=[]
abbrev Fn:=[(jm,7),(pd,8),(13962105664,8),(49404370944,7)]
abbrev Fo:=[(ds,7)]
abbrev Fp:=[ak0]
abbrev Fq:=[(37581109440,7),(sh,8),(gq,8),(pe,6)]
abbrev Fr:=[(ex,9)]
abbrev Fs:=[(gu,9)]
abbrev Ft:=[(ex,9)]
abbrev Fu:=[(ip,6),(52626395136,5)]
abbrev Fv:=[aj0]
abbrev Fw:=[ai9,(md,6),(gw,6),aj0,(14380416,7),(lh,7),(jg,4),(13847808,5)]
abbrev Fx:=[ai0,ai4]
abbrev Lq:=[ai4,ai0,(xw,7),(ym,7),(ds,7)]
abbrev Lr:=[ai4,ai0,(xw,7)]
abbrev Fy:=[(gu,8),(ex,8),(dz,9),(fz,9),(sj,5),(45097159296,5),(pe,6)]
abbrev Fz:=[(gb,9)]
abbrev Ga:=[(gc,9)]
abbrev Gb:=[ak0]
abbrev Gc:=[(oe,5)]
abbrev Gd:=[ah3,(dz,9),(fz,9),(3933120,6),ah4,(oo,6),(pp,5),(zp,5),(10117120,5)]
abbrev Ge:=[(sf,9)]
abbrev Gf:=[(rn,8)]
abbrev Gg:=[(sf,9)]
abbrev Gh:=[(dx,7),(uf,6)]
abbrev Gi:=[(md,7),ai7,(re,7),ai9,(lh,8),(216320,5),(rp,5),(ab6,5)]
abbrev Gj:=[(jf,7),ai4,(mh,6),(ta,5)]
abbrev Gk:=[(gb,9)]
abbrev Gl:=[(lu,7),(gy,7),(47244643072,5),(oe,5),(38654855424,5),ah5]
abbrev Gm:=[(dz,10)]
abbrev Gn:List (ℕ×ℕ):=[]
abbrev Go:=[(ds,6),(27262977600,4)]
abbrev Ls:=[(yk,8),(mf,6),(oh,6),(jl,6),(7604061,7),(sd,4),(jl,7)]
abbrev Lt:=[(yk,8),(mf,6),(oh,6),(jl,6),(7604061,7)]
abbrev Gp:=[(20401095891,7),(dp,7),(wi,7),(7518027783,7),(jl,7),(4980755,5)]
abbrev Kv:=[ah3,ai8,(ub,9),(zp,5),(pp,5),(yh,6),ah4,(oo,6),(gq,7),ah5,(gy,6),(pl,10)]
abbrev Kw:=[ah3,ai8,(ub,9),(zp,5),(pp,5),(yh,6),(gq,7),ah5,(gy,6)]
abbrev Gq:=[(dz,10),(pl,10)]
abbrev Gr:=[(fz,10)]
abbrev Gs:=[(pl,10)]
abbrev Gt:=[(gu,8),ah3,ai8,(fz,9),(11811160768,5),ah4,(oo,6),(jm,6)]
abbrev Ko:=[(gu,8),(ex,8),ah3,ai8,(ub,9),(dz,9),(lu,6),(pg,6),(gy,6),(wc,6),(ip,6),(jm,6),ah5,(oo,6),(sh,7),(gq,7),(pd,7),(St,4),(dz,10)]
abbrev Kp:=[(gu,8),(ex,8),ah3,ai8,(lu,6),(pg,6),(wc,6),(ip,6),(jm,6),(oo,6),(gq,7),(pd,7),(St,4)]
abbrev Gu:=[(ag6,7),(rm,7),aj1,(104000,5),ak1,ak2,(py,5),aj9]
abbrev Gv:=[(ag5,9),(td,7),(aa2,8),(ui,8),ah6,(mf,6)]
abbrev Gw:=[(rq,9),(mh,7),(pa,7),(rh,5),(vh,5)]
abbrev Gx:=[(fh,10),(rg,10)]
abbrev Li:=[(lg,7),ah7,(xm,5)]
abbrev Lj:=[(jf,7),(lg,7),(rh,5),ah7,(af0,4)]
abbrev Gy:=[(sq,9),(22900985877,8),(22554169365,8),ah8,ah6]
abbrev Gz:=[(yw,10)]
abbrev Ha:=[(ku,7)]
abbrev Lk:=[(ag6,7),(ac2,8),ah9,aj1,ak1,(rf,5),(2405,5),ah8,(sw,6),(s6,6),(ac0,9)]
abbrev Hd:=[(lg,7),(dx,7),(ae8,5),(ae7,5),ah7,ak0]
abbrev Me:=[(ag6,7),(ac2,8),ah9,aj1,ak1,(rf,5),(2405,5),ah8,(sw,6),(s6,6),(mg,9)]
abbrev Mf:=[(ag6,7),ah9,aj1,ak1,(rf,5),(2405,5),ah8,(sw,6),(s6,6)]
abbrev Hb:=[(yj,8),(o7,5),(ds,6)]
abbrev Hc:=[(fq,10),(ph,7),(oa,8),(lv,9),aj9,ai4]
abbrev He:=[(ve,9),(gv,7),(ds,7),(pn,5),ai0,(uh,6)]
abbrev Hf:=[(fq,10),aj8,(oj,7),(s7,7),aj5,ai4]
abbrev Lf:=[(tp,7),(rt,7),(it,8),(9054336,5),(pp,5),(zv,5),(ag4,5),aj4,ah5,(pt,7),(it,9)]
abbrev Lg:=[(tp,7),(rt,7),(it,8),(9054336,5),(pp,5),(zv,5),(ag4,5),aj4,ah5]
abbrev Hg:=[(fq,10)]
abbrev Hh:=[(ve,9)]
abbrev Hi:=[(rq,9)]
abbrev Hj:=[(rg,10)]
abbrev Hk:=[(fq,10)]
abbrev Hl:=[(vd,4)]
abbrev Lm:=[(iq,6),(ag1,6),(oh,6),(fp,8)]
abbrev Ln:=[(27917289114,6),(iq,6),(ag1,6),(15036055566,6),(oh,6),(oo,6),(af9,7),(fp,7),(15032386432,4),(yr,5),(6815770,4),(10740039690,4),(10737418890,4)]
abbrev Hm:=[(zd,8),(fd,8),(oa,8),ah9,(31625170973,9),(ph,6),(sn,6),(iq,6),(pa,6),(uh,6),(dp,6),(xl,5)]
abbrev Hn:=[(40349358437,10),(si,10),(47994374956,10),(47256357676,10),(fc,10),(pf,11),aj2,(dj,11),(ua,11),(45097159338,7),(15270936590,8),(oi,8),(sq,8),(ye,8),(sn,6),(10905190410,5),(45097328682,6),(yo,5)]
abbrev Ho:=[(ac4,8)]
abbrev Hp:=[(tu,8)]
abbrev Hq:=[(uj,9),(pt,9),(tf,9),(gb,9),(sv,8)]
abbrev Hr:=[(10750569,8),(sv,9),(it,9),(vz,7),(uq,7),(ku,7)]
abbrev Ll:=[aj8,(ud,8),(13962104845,8),(180268,5),(oe,5),(11714560,5),ai3,(pn,5),aj5,(sg,6),(uc,6),(te,9)]
abbrev Mg:=[aj8,(pn,5),aj5,(sg,6),(ip,7),(ye,8)]
abbrev Mh:=[aj8,(ud,8),(180268,5),(oe,5),(11714560,5),ai3,(pn,5),aj5,(sg,6),(uc,6)]
abbrev Hs:=[(sw,8),(po,9),ai1,ah3]
abbrev Ht:=[(vz,8),(gc,9),ai1,(po,8),(pp,5)]
abbrev Hu:=[(rn,7),(s2,7),(s7,7),(jf,7),(ur,8),(180268,5),(183040,5),(rh,5)]
abbrev Hv:=[(te,9),(fe,10),ai1,(10385895,10),(sw,7),(vz,7),(ku,7),ah3,(po,8),(145600,5),(153920,5),(10915840,5),(9850880,5),ak1,(2275,5),(9699365,5),(gy,6),(10918464,6)]
abbrev Hw:=[(md,7),(gy,7),ai7,(gn,7),(s7,7),(lg,7)]
abbrev Hx:=[(ep,9),(s7,7),(lh,8),aj3,(vj,5),ai6,ah5]
abbrev Kx:=[(rd,9),(pb,10),(ld,10),(xg,10),ai7,(gn,7),ah7,(gb,9)]
abbrev Ky:=[(rd,9),(ut,10),(pb,10),(ld,10),(xg,10),(md,7),(gy,7),ai7,(gn,7),(216320,5),(rp,5),(ab6,5),ah7]
abbrev Hz:=[(104025,8),(mf,7),(L0,5),(ag2,5),ak2,aj9,(sc,6),(zt,4)]
abbrev Ia:=[(gh,11)]
abbrev Ib:=[(vb,9),(td,7),ai7,(wk,5),(rp,5),ah6,(ae2,5),ai6,(xm,5)]
abbrev Ic:=[(xo,5),(xn,5)]
abbrev Id:=[(s9,5),(o7,5),ai5,(jg,4)]
abbrev Kr:=[(dx,7),(xo,5),(s9,5),(o7,5),(xn,5),ai5,(fm,5),(ta,5),(85196805,5),(af5,5)]
abbrev Ks:=[(dx,7),(xo,5),(s9,5),(o7,5),(xn,5),ai5,ak0,(fm,5),(af3,7),(ad8,7)]
abbrev Lh:=[(jf,6),(lg,6),aj0,(ob,7),(af9,7),(af0,4),(2622090,4),(6815770,4),(fm,4),(ep,9)]
abbrev Mb:=[aj0,(ob,7),(fm,4),(zv,5),(ag4,5)]
abbrev Mj:=[(jf,6),(ob,7),(we,5),(ep,8)]
abbrev Mk:=[(jf,6),(lg,6),aj0,(ob,7),(af9,7),(2622090,4)]
abbrev Jo:=[(o9,9),(o8,9)]
abbrev Jp:=aw
abbrev Jq:=aw
abbrev Jr:=aw
abbrev Js:=[(im,9)]
abbrev Jt:=aw
abbrev Lc:=[(oj,6),(mh,6),(nd,6),(wd,6),(xk,7),(gf,7),(vi,4),(sd,4),(ac7,5),(gf,8)]
abbrev Ma:=[(mh,6),ai5,aj6]
abbrev Mi:=[(xk,7),(gf,7),ah6,ah8]
abbrev Ml:=[(wd,6),(xk,7),(gf,7),(mh,7)]
abbrev Mm:=[(oj,6),(mh,6),(nd,6),(wd,6),(ac7,5)]
abbrev Ju:=[ah9,(ir,8),(lk,9),aj1,ah8,(798723,5),(so,6),(rl,6)]
abbrev Ji:=[(352407573,6),(5591061,6),(ad7,6)]
abbrev Kz:=[(oj,7),ai3,ah8,ai6,(wd,6),(s8,8)]
abbrev La:=[(oj,7),(gf,8),ai3,(vi,5),(rh,5),ah7,ah8,(s9,5),ai5,ai6,(mh,6),(wd,6)]
abbrev Jv:=ax
abbrev Jw:=ax
abbrev Jx:=[(o9,9)]
abbrev Jy:=[(o8,9)]
abbrev Jz:=[ai2]
abbrev Kn:=[ah9,(ir,8),(ae5,9),(ag3,9),(lk,9),(tu,6),(ac4,6),(tn,6),(vf,6),(pa,6),(rk,6),ah4,ah5,(rl,6),(so,6),(gf,7),(ae6,5),(af1,4),(ae9,4),ai2]
abbrev Lw:=[ah9,(ir,8),ah4,(af2,8),(af4,6)]
abbrev Lx:=[ah9,(ir,8),(ae5,9),(ag3,9),(lk,9),(tu,6),(ac4,6),(tn,6),(vf,6),(pa,6),(rk,6),ah4,ah5,(rl,6),(so,6),(gf,7),(ae6,5),(af1,4),(ae9,4)]
abbrev Ie:=[(te,9),ai2,ai1,(fe,10),aj2,(pf,11),(td,7),ah3,(vp,9),(ab9,9),(ae2,5),(wk,5),(xm,5),(zp,5),(uq,6),(vf,6),ah4,(oh,6),(vc,5),(va,11),(lk,9)]
abbrev If:=[ai5]
abbrev Ig:=[ah7,ai0,(jg,5),(ef,5)]
abbrev Ih:=[(477102108,8),(fd,9),(yl,9),(ta,5),(ef,5)]
abbrev Ii:=[(352322901,8)]
abbrev Ij:=[(gx,9)]
abbrev Ik:=[(6817408,4)]
abbrev Il:=[(ad1,6)]
abbrev Im:=[(L9,6)]
abbrev In:List (ℕ×ℕ):=[]
abbrev Io:=[(uy,8),(ux,8),(596379875,7),(596379840,5)]
abbrev Ip:=[(xd,9),(654313959,9),(uv,10),(732871360,10),(ac1,5)]
abbrev Iq:=[(xd,9),(o9,9),(o8,9),(721599211,10),ai2]
abbrev Ir:=[(238551054,8),(238551936,8),(119275527,8),(rl,7),(so,7)]
abbrev Is:=[(o3,11)]
abbrev It:=[(ff,11)]
abbrev Iu:=[(ep,9)]
abbrev Iv:=[(788532207,10),(o3,10),(lk,10),(s2,7),(gf,8),aj7,(rf,5),(vh,5),(ae8,5),(ae7,5),(ey,6),(gn,8)]
abbrev Iw:=[(ac0,9),(rd,9),(o3,10),ai2,(s2,7),(gn,7),(fe,10),(uv,9),aj7,(s3,9),(lk,9),(603982116,5),(vc,5),ah8,(85196805,5),(vj,5),(af5,5),(s6,6),(630607872,6),(234938382,6),(pa,6),(rk,6),(596520995,7),(187478027,7),(ux,7),(uy,7)]
abbrev Ix:=[(112347,10)]
abbrev Iy:=[ai3,aj3,(uk,6),(ac4,6)]
abbrev Lb:=[aj8,(gv,7),(rq,8),ai3,aj3,(pm,5),(es,5),aj5,(iq,6),(dp,6),(ze,6),(gv,8)]
abbrev Mc:=[aj8,(gv,7),(rq,8),ai3,aj3,(pm,5),(es,5),aj5,(iq,6),(dp,6),(ze,6),(rq,9)]
abbrev Md:=[aj8,(gv,7),(rq,8),ai3,aj3,(pm,5),(es,5),aj5,(iq,6),(dp,6)]
abbrev Iz:=[ai2]
abbrev Ja:=[(s9,5),ak0,ai0,(dp,6),(L9,6)]
abbrev Jb:=[(wm,10),(fc,10),(28991141595,10),ai1,(fe,10),(800852975,11),(pf,11),aj2,(11811205131,7),(it,8),(po,8),(gu,8),(255652800,9),(yc,9),(xf,11),(gg,7),(jm,6),aj4]
abbrev Jc:=[(gx,9),(ep,9),(nx,10),(fo,10),(dw,10),ai2,aj2,ai7,(gz,12)]
abbrev Jd:List (ℕ×ℕ):=[]
abbrev Je:=[(uw,8),(xj,7),(436315776,5),(ac8,6),(xl,5)]
abbrev Jf:=[ai6,ai4,(7456512,6),(lg,6),(xj,7)]
abbrev Kt:=[(7989120,8),(xi,9),(xh,9),ai6,aj3,(lh,8)]
abbrev Ku:=[(7989120,8),(ep,8),(xi,9),(xh,9),ah7,(o7,5),ai5,ai4,ai6,(7456512,6)]
abbrev Jg:=[(nv,10),(s3,10)]
abbrev Jh:=[(mg,9),(tb,10)]
abbrev Jj:=[(lh,8),(s8,8),(352408917,8),(af2,8),(tm,8),(369190272,6),(ad7,6),(352408896,6),(af4,6),(5591061,6),(87381,6),(79059,6)]
abbrev Jk:=[(mj,11),(9320675,8),(vb,8),(mg,8),ai9]
abbrev Jl:=[(fx,10)]
abbrev Jm:=[(mj,11),(uq,7),(s3,9),(nx,9),(sw,6),ai9,(ur,7)]
abbrev Jn:=[(fx,10),(o3,10)]
abbrev Ka:=[(va,11),(nx,9),(tb,9),(nv,9),(ld,9),(rm,6),(md,6),(wi,6),aj0,(tc,7),(14380416,7),(tm,7),(lh,7)]
abbrev Kb:=[(mz,9),(dw,10),(fq,10),(o5,11),(ua,11),(ev,12),(mf,7),(28991141568,8),(61203521088,8),(fp,8),(wj,8),(fd,8),(tb,9),(xy,9),(lv,9),(zq,9),(64424759100,9),aj9,(jl,6),(nv,9),(tc,7)]
abbrev Kc:=[(ag5,9),(40358903845,9),(yw,10),(sp,10),(va,11),aj2,(po,8),(xx,8)]
abbrev Kd:=[(yg,8),(45801974400,7),(45801802410,7)]
abbrev Ke:=[ai1,(ey,7),(715827882,9),aj7,(s5,5),(ac1,5)]
abbrev Kf:=[(it,9),(o8,9)]
abbrev Kg:=[(ut,10),(tp,7),(ac3,9),aj7,(uu,9),(zv,5)]
abbrev Kh:=[(uj,9),(rd,9)]
abbrev Ki:=[(uj,9)]
abbrev Kj:=[(it,9)]
abbrev Kk:=[(xd,9)]
abbrev Kq:=[(rr,8),ai9,ai8,aj7,(uu,9),(tp,6),(rn,6),aj4,(ey,6),(rt,6),(gy,6),(ku,6),(gn,6),(re,6),(vf,6),(rk,6),(o8,9)]
abbrev Ly:=[(rr,8),ai9,ai8,aj7,(uu,9),(tp,6),(rn,6),aj4,(ey,6),(rt,6),(gy,6),(ku,6),(gn,6),(re,6),(vf,6),(rk,6),ai1]
abbrev Lz:=[(rr,8),ai9,ai8,aj7,(uu,9),(tp,6),(rn,6),aj4,(ey,6),(rt,6),(ku,6),(gn,6),(re,6),(vf,6),(rk,6)]
abbrev Lu:=[ah3,(aa1,7),(ui,7),(tc,7),(uw,7),(uw,8)]
abbrev Lv:=[ah3,(aa1,7),(ui,7),(tc,7),(uw,7)]
abbrev Kl:=[(vp,9),(sn,6),(uc,6),(sg,6),(60129771576,6),(nz,7),(56720621568,5)]
abbrev Km:=[(fc,10),(gr,10),(fe,10),(dj,11),(pf,11),aj2,(47244823340,8),(og,8),(ud,8),(xx,8),(tf,8),(gu,8),(ex,8),ai9,(47982840620,8),(46170901227,8),(zd,8),ah9,(my,8),(pb,9),(yc,9),(zq,9),(16110120975,9),(vp,9),(ab9,9),(nx,9),(nv,9),aj0,(ua,11),(dg,11),(dv,11),(ny,7),(fg,7),(dw,9),(xv,10),(aa1,7),(65498505024,9),(va,11),(oh,6),(jl,6),(jm,6),(s6,6),(uh,6),(nd,6)]
lemma c0:((((((((((N (O 0x20669808051280c39e89024b6dd0c55578513e32476d90c15533cd85f84f) es py ay az)&&(N (O 0x39435a4203c830244e3d61dc2a224a1842d04534593df5474815cd5d245855e6c644074c7555db5e10c944314f2d715d463) L0 es bd ay))&&(N (O 0x3d439a42034830244e25635c2a21ca1842d05533d925f5474815cd6d24585de3c644074c8552db5c38cf445) tq ef bd ay))&&(br.all (fun a=>bd.contains a)))&&((((N (O 0x61479a02048818230e6567dc0624ca1c435079301919f60748130d19219819e0067558db1615c92c344f8d715d2e314b) wc uk bo br)&&(N (O ou) dp dx az ay))&&(N (O iv) jf dp bc az))&&(N (O iv) ta 1365 bc az)))&&((((N (O 0x65461a6207086c274e7d679c62260a8448d049949f4875415cd5520186de8460c014c85b0c92cf15d16314b) fr es bc ay)&&(N (O 0x51538920f82168309b40a7044d734b1d17e364505d51220638c81e0806984d41c834e7e004265a347641) dx lw V V))&&(N (O ou) dp dx V V))&&(N (O 0x7461582c05d28cc45e68a09c2045168103a264805a1c24d47ce36014b15d7cd6c90db84f) ey dp V V)))&&((((N (O 0x6dd3c58510cb26355738280e80871940188d10729f59384324f88429030078c786) sn ey V V)&&(bh.all (fun a=>bc.contains a)))&&(N (O 0x65435a4e01c80427ce75645c5e22ca1448d03537d94528d875e2c61405cc6d53db3e18d78dd463) rr fd bo bh))&&(N (O 0x5da4e048854258e45c36230a3c45d375975f6076c144d5d28d875e74684044c15b1611492dd) tf fd bo bh)))&&(((((((N (O ll) so dx V V)&&(N (O iu) mf ds V V))&&(N (O 0x55425a0e03c86c284e49619c02230a6047905533d96df8472410cd31831e30630085b2610c93c32dd16344b445) tu ds V V))&&(N (O 0x2801c11822432042c520628858c4cd48e54f5105d151259471871a89e8a0) ag1 tu V V))&&((((N (O ia) wi dx V V)&&(N (O 0x8d489a7a07c878284e5d65dc4a24ca8c45502d32d919f18124d7525d85de2c67406cc45545b4614431578dd) fl my V V))&&(N (O 0x45d3853d134b42331735a20224e1c82a01942591c10cd11f0133db72161541c284796318180) sv fl V V))&&(N (O 0x2405416c28443c548760878a30b5cd74e8d06547d681c) aa2 sv V V)))&&((((N (O 0x4542da5e07488c214e3561dc4e264a7c405031319949f60778100d15275845e2c65c08cc4552db5e17498c314f157463) 145600 fm aN ay)&&(bo.all (fun a=>aN.contains a)))&&(N (O 0x29459a72010840288e1d64dc66204a3447d02d35d975f1474418cd8d245815e7465c02cc7558db4615c92c314f) gr fe ca bo))&&(f6 gr 10 14 ca)))&&((((N (O 0x9481a0a008801679c4a260a1843100d385955f6c72413cd19219801e00625525b0e10c91578dd16314b) pn fm ay ay)&&(N (O 0x81a55685c6e224a0c43d049379961f18700130d5526d885e2460c03cc8dd) pm du ay ay))&&(bj.all (fun a=>ay.contains a)))&&(N (O uo) zf gv bp bj))))&&(((((((N (O 0x49401a32018860278e11c42249361979f18700130d01831e5d515b4612c97438cf) rm ds az ay)&&(N (O 0x4467582c01525cc8de34a65c1c40564d07e25c875a4422d414e8e014b5c54574c73413c93c33d5) ku rm aN az))&&(N (O 0x69d08521138b5238176da0c224e3c85608546d90c124d3c755f8532905a218c49e) lu ku ay aN))&&(N (O 0x50621838069280c09e5ca2dc4447568d016268851a80280e74b5dd8c58d14c74d93417cd54955b3c384f) oe ib ay az))&&((((N (O 0x21421a29629c1d31d919219825525b2d72dd) pg ip bj bj)&&(N (O 0x81489a7e07888428ce7d67dc4e248a5445d07d96076c174d7927982402cc85585b14f8d78dd) og ex bp bj))&&(N (O uo) gu ex bp bj))&&(N (O 0x15d0850510cb12301701a5024ce5485a04940594c13c741f31349b00330f48972161501c60431048a4a219618049e) tn ku bk aN)))&&((((N (O 0x7c07818028c38448851c62c92ca34c44f4507927d38148958d68577d879981a85b89c8dd8e18e2) 37581107235 tn bf bk)&&(N (O gm) yg fl V V))&&(N (O 0x49530918f7a100361b40a49718b3117a300561d306388347) zt wh V V))&&(N (O 0x10609815204c0de21c2d61d026275464e6e04d15633df) 3185 zt V V)))&&((((N (O 0xc00c11038467878088897ca8cb88c84d80e7cf7908d17d28938147958568d77987d981a85b89c8dd85e85f8a1) 45097156650 3185 V V)&&(N (O 0x1c66583400527cc4de2ca75c4441568d05e21c865a7c23544ce0608c54574c17d37cd3c33d584f) 36507363456 ib be az))&&(bp.all (fun a=>bf.contains a)))&&(bp.all (fun a=>be.contains a)))))&&(((((((f6 fc 10 14 bp)&&(N (O fb) gw rm bg az))&&(N (O fb) rp ib bg az))&&(N (O 0x4865185c04d258c55e58a39c4443563e24c84da2c21d434e2601cb4dd4c56573516e36474c10df54955b543) wk ib bg az))&&((((N (O fb) il py bg az)&&(N (O ov) li 1365 aF az))&&(bn.all (fun a=>bg.contains a)))&&(bn.all (fun a=>aF.contains a))))&&((((N (O fw) 14110773 wy bn bn)&&(N (O 0x71459a42010888228e61649c32200a78419061349901f30718178d6d53e10c93c375746314b445) nd ds aF ay))&&(N (O 0x71459a8a010828240e6d655c8620ca2443d06d355985f0c72413cd5526d885e2460c03cc6d50c975714b) we du aF ay))&&(N (O oy) zr 1365 aF az)))&&((((N (O oy) mi ib aF az)&&(N (O 0x2466d80c055284c3de89080e24b6dd0c55573d18632476d90c155384d3df) 7454720 sr bn bn))&&(N (O 0x11459a72088828240e01649c62278a1843100d35596df8472413cd79219801e0062550db2610c915715d16314b) sd fm aF ay))&&(N (O 0x5804814c25c35045452862872882c940c40d40e44f51259371871971a75b89e89f8a08e1) td tn bg bk))))=true:=by decide +kernel
lemma c5:((((((((((N (O 0x5d42da8e074814244e5d675c8e22ca1444501d95d22d88de74614044c5d575b8e12c914344f2dd) s5 du aN ay)&&(N (O 0x71d10541158b2a38975085206d90c13cd54725f85371b10340f8895a129558a5a248649e) je s5 aF aN))&&(N (O 0x59429a8a070810240e1d919825b2dd) du du aF ay))&&(N (O rv) lg dx V V))&&((((N (O 0x5540da6e03c884224e11c12240a5d315975f4478c12cd5d28d815e2c674044c85b0e144b) wj ep aF aF)&&(N (O ja) si gh cj bn))&&(f6 si 10 14 cj))&&(N (O 0x8120738d51369981f) gr fc bj bp)))&&((((f6 gr 10 14 bj)&&(N (O iu) mf ds aF ay))&&(N (O 0x10671840059228c89e0ca6dc3c45562508622486da0c25543ce8600cb6dd3c55572518633c76d92415530cd85f) L0 ib aF az))&&(N (O 0x10629870059240c89e70a11c08809a0cb25d6c55573d18636c70d92415533cd85f) ag7 py aF az)))&&((((N (O 0x11459a2a070888240e0d655c2626ca8443d025385955f0c76c13cd6d22580de8465403cc15715d2e314b) ag2 ef aF ay)&&(N (O 0x59471a2a010888240e5566dc2620ca8443d05536d985f2470c13cd5526d825e0c68403cc0e10c92e314b) 1625 es aF ay))&&(N (O wt) ib ib aF az))&&(N (O iz) sj ef V V)))&&(((((((N (O 0x71459a2a088810240e6531df61219e7555db2e18c914344f) sc io aF ay)&&(bL.all (fun a=>aF.contains a)))&&(aF.all (fun a=>a==4032||bL.contains a)))&&([4032].all (fun r=>(4032::[]).contains r)))&&((((N (O 0x7928968148d77d3855) yn mz aF aF)&&(N (O 0x7d479a8a08488c288e4d649c4e254a5c47d03533193c744131231e6c674045575b5e10c91438cf8d746314b) fd ex bs bj))&&(N (O 0x71459a8a010840228e6564dc7e204a3441d061349979f00730118d6d255885e0c63c024c7555db8e11494432cf) ds ip bs bj))&&(N (O 0x84f8908d151220680c39e0806987cd) 30072112896 sc aF aF)))&&((((N (O 0x1d425a2a01822ce4d655c4e21ca4845d07d38597818cd8526d855e2466c074c0db14f8d715d) 27924104832 pk V V)&&(N (O 0x79449a32018860200e89689c42240431379901f18748160d01231831e30085585b3e13c38d78dd463445) yj fp aF aF))&&(N (O ic) es ib bf az))&&(N (O 0x71429a8a058810240e29629c6531d96121986d525b7572dd) fr ef aF ay)))&&((((N (O 0x3403013824034443c51c62892ca44f4504d25955d665871b75c7de8a18e2) 208000 1625 V V)&&(N (O 0x6406016827437046c51c62c934c44f6126536946d571675765875b7de8e1) xl 208050 V V))&&(N (O 0x2466d80c085254c3de8968902486da0c23d484e56024b6dd0c55573d18632476d90c185354d3df3d584f) 26843648000 sr bs bn))&&(N (O 0x60601848079270a11c5848966c80da5428543ce2600cb55d8452573d16e35478592416d33cd0df84985b843855) 26843547200 sr bs bn))))&&(((((((N (O 0x20669808051280c39e2ca75c1445d68d04627cd84f) pe sc aN aF)&&(N (O 0x71d10559140b2a38976da0c254e3c826085471910188d58741f29361b00348f3091a179561c00419078a4a231678c486) 26843649600 pe aF aN))&&(bs.all (fun a=>aF.contains a)))&&(bs.all (fun a=>bf.contains a)))&&((((N (O 0x59489a42010870228e49679c32200a60419049319901f78730160d01801e30630085b3e10c93c38dd46314b445) ph ds aF ay)&&(N (O 0x7d481a8a08487828ce1d685c2a224a1842d07d91df5474815cd55225885e6c624074c85b0c914f8dd2e314b) iq ds bf ay))&&(N (O 0x9401a0601080c214e05679c7e27ca8448d001361961f7876c174d0d20d801e6c65405cc8550c92cf15715d16314b) oi ep bf aF))&&(N (O 0x81489a7e08487828ce79611c0620ca00415005301901f6c760174d0127985465cc8550db0e12cf8d715d163) yo du bf ay)))&&((((N (O 0x7868188c07d288c85e88a39c4443563e284885a2c21d43ce2608cb8dd0570e32478590c18533cd6df6c9855) 18253680657 py bf az)&&(N (O 0x7868188808d27cc85e88a09c1560500e280875464e6e084b6dd0c58571d12632476d90c185384d55f54984f) 18538823697 1365 bf az))&&(N (O 0x3d53c984f41640a89045744b8d131230678c39438880e3533477cd) 25769902104 wh V V))&&(N (O 0x71d40511188b5a329761a30200e7884a01946d93c10cd84755f25371b10340f5892a189561c00431048a1a2796) 26843547225 ku aF aN)))&&((((N (O ic) 25769805336 py bf az)&&(f6 dj 11 14 bs))&&(N (O 0x2c02011c22432841858cc80d7ce84f8907917927d38148558968d78d88197da85b89c79d) gr fe cf bo))&&(f6 gr 10 14 cf))))&&(((((((aF.all (fun a=>a==db||bn.contains a))&&([db].all (fun r=>(db::[]).contains r)))&&(N (O 0x1550c908f12100305b8d610a8107847dc2d700b2117a31851dd21208638c81e3803581d404868e7e034265a653347) 40349358437 gh bf aF))&&(N (O ja) si gh bf aF))&&((((N (O 0x9510914f02105b81688a8d07a20047dc6977cb75162304565d2127867cc1d880868e4da64d) 47994374956 gh bf aF)&&(N (O ft) 47256357676 gh bf aF))&&(N (O en) rr fl V V))&&(N (O 0x15d01a60230e1887a049405961b00330f1897a149501c60431018a7a2496) 9320675 fl V V)))&&((((N (O th) tf sv V V)&&(N (O tg) gc sv V V))&&(N (O 0x5d675c8e22ca144450) po my V V))&&(N (O 0x6547206086c274e35675c42230a3c445035f4875415cd31e2402cc3e114f463) ir my V V)))&&((((N (O 0x1552c944f8e15c375b01618a3107a248461c094053) 10915881 lw V V)&&(N (O 0x31278c2ca75c1444568d05e21c865a0423547ce4e08d78d17d37cd3d584f) uq dp V V))&&(N (O 0x5466d82400d284c3de4ca65c1c40567d03620c86da5422543ce86004b65d4c51d73517e32476d90c155384d3df) rc dp V V))&&(N (O 0x48630031278c5ca75c4441568d02e25486da3c20d484e26014b8c54578d10c76d98413d324d55f3c93c385584f) 10918464 dp V V))))=true:=by decide +kernel
lemma e3:((((((((((N (O en) tp ey V V)&&(N (O 0x1467582c05d28cc45e2ca75c1445d64508e204865a1c24d47ce36014b8d10c984f) 145635 dp V V))&&(N (O 0x4d61ca3507e204465c4d21c634c7de0406584d41c834e7e004265a) ru lw V V))&&(N (O 0x7928968148d77d3855) fc fe V V))&&((((N (O pw) 47982840576 ds ay ay)&&(N (O gl) s7 ds ay ay))&&(N (O 0x50621868009238c81e58a59c58408851a5cb5dd5c54c74d94c154955b543) gw rm ay az))&&(N (O 0x5d675c8e22ca1444505d37598df2c714144d5d27588de2c614044c5d575b8e12c914344f) 39268122624 ef ay ay)))&&((((N (O 0x2142961d31922552d7) 56707206400 nz ay ay)&&(N (O 0x21439a2203883822563dc5626ca8440d02d34595df7478c114d6d20d825e3c654084c75515b2e14495c38cf8d72dd16314b445) 183040 fm ay ay))&&(N (O lm) fz fo bd ay))&&(N (O 0x45431a3a03c840234e2d619c3e224a2441d08d379935f8473c15d25d845e5462c08cc7555db8e15c974344f1572dd) 44023585344 dx bd ay)))&&((((N (O 0x45439a4203c834230e2d63dc2a224a1c41905d34592df5475c148d7523183de6c64408d52612c3157) gy dx bd ay)&&(N (O mb) oj ds ay ay))&&(N (O 0x3d431a4203484426d661c62264a74431025319919f2c18527988c085b5c38dd) gq gf bd ay))&&(N (O 0x41439a3603c830244e2963dc1e224a1842d02532d925f5474815cd3d24582de6c644074c5db2612c38cf445) 3195648 du bd ay)))&&(((((((N (O 0x3d425a5608486c20ce3561dc4e27ca64405031319949f78760100d0d28583de5462406cc8550db2610c93c34572dd46344b445) jm dx bi ay)&&(N (O 0x4542da5e07488c214e15675c4622ca5c48d03531d935f3418d22d815e7464405cc5d575b8e12c914344f4572dd463445) ey dx aN ay))&&(N (O lz) gy ey ay aN))&&(N (O 0x5546da0e08483c224e5d675c1628ca4442d05d375945f1472c18cd01e0063003e10c92e344b445) pd aa0 bi ay))&&((((N (O 0x29425a1e01822ce89685c7e21ca7848d07d35594815cd8526d855e2466c074c8d53db5e12c974344f8d7445) 13962105664 ac6 ca bh)&&(N (O 0x6546da7206c860274e7d685c84a7848d05595474815cd55225885e6c66c02cc0db14f15d14b) 49404370944 ab7 ca bh))&&(ca.all (fun a=>bi.contains a)))&&(N (O 0x5e361a00230e1884a07944df61b00330f1897a149561c00431018a4a2796) 37581109440 ku aN aN)))&&((((N (O 0x4542da8e07481425ce3561dc7e264a0444d03121983d525b) sh nz aN ay)&&(N (O jh) gq fg aN ay))&&(N (O 0x89481a8e08487c278e29685c2e224a1c41902532d95df54724148d8528d875e6c62c08cc5db1610c92cf463) pe uf bf ay))&&(cj.all (fun a=>aN.contains a))))&&((((cj.all (fun a=>bf.contains a))&&(N (O 0x41431a3a04483c234e89679c3628ca8447d03534995c754179231e7466c08d575b4612c92c35cf45746314b) ex fd cf bh))&&(N (O 0x7c07818028c38848451c62c934c44f7927d38148558968d77d879981a8db89c85d) gu sv V V))&&(N (O 0x3dd34530b42339725a1c230e1882a01948597c140d78789f29384360972161588400a796486) ex fl V V))))&&(((((((N (O 0x3a038242240435f34131e3005d575b4612c98c314f163445) md ds V V)&&(N (O 0x48648058a5845085025cb5c54c74c1549543) gw md V V))&&(N (O 0x51580920f0a138369b5d68ca2d016244475c51708b8113a320569d78678c01e7c77cd05f) ip mf V V))&&(N (O 0x45431a4203883423ce5d649c5e244a4c45508d37995df5475c184d75275e3067406cc2d54613c92c315744b) 52626395136 pk V V))&&((((N (O 0x1d465a4e07c804234e2962a27d31df19219e2552612d72e3) tc ny V V)&&(N (O 0x8020638c51269881e) 14380416 tc V V))&&(N (O 0x49401a32018860278e11c42205935f0db3e115d463) tm gg V V))&&(N (O 0x6806416026c370474520638c51281e) lh tm V V)))&&((((N (O fw) jg zt V V)&&(N (O 0x45439a4203483023ce5d645c5e24ca4845502d33592df18124d7523d845e2463c06cc8d58db5e12c94435cf1578dd) 13847808 pk V V))&&(N (O fu) dz ld V V))&&(N (O 0x70611828059240c89e68a09c20451639082274b15d6470596c90db) lj ib aF az)))&&((((N (O 0x31548918f7a100361b41640a39750b21182308569d192306214388353347) xw ny V V)&&(aF.all (fun a=>a==cw||bs.contains a)))&&([cw].all (fun r=>(cw::[]).contains r)))&&(N (O lm) fz fo bf aF))))&&(((((((N (O iz) sj ef bf ay)&&(N (O 0x8547da8e08c888278e2561dc2e28ca8c41905535595df84724148d6d255875e5c684054c0d525b1612c98c314f1572dd463) 45097159296 ef bf ay))&&(bf.all (fun a=>a==ct||bj.contains a)))&&([cy,cv,cx,ct,cp,cs].all (fun r=>(ct::[cy,cv,cx,cp,cs]).contains r)))&&((((bf.all (fun a=>a==cx||bp.contains a))&&([cy,cv,cx,cp,cs].all (fun r=>(cx::[cy,cv,cp,cs]).contains r)))&&(bf.all (fun a=>a==cv||cf.contains a)))&&([cy,cv,cp,cs].all (fun r=>(cv::[cy,cp,cs]).contains r))))&&((((bf.all (fun a=>a==cs||cj.contains a))&&([cy,cp,cs].all (fun r=>(cs::[cy,cp]).contains r)))&&(bf.all (fun a=>a==cp||ca.contains a)))&&([cy,cp].all (fun r=>(cp::[cy]).contains r))))&&((((N (O 0x3805016838042053c65476886c984a6cb34c4cd50e64f7d05514d26157966577d879981a71b89c85d7de8e2) gb og bx bp)&&(N (O 0x39431a3604483c240e41649c4e25ca54431361961f7476c148d7988c68404558db7612c92c35cf14b) gc fd bz bh))&&(N (O 0x2408415426c43c578748860a30b8cd5ce750813696899) fz fz be bf))&&(N (O 0x6544da7e01c804234e6d655c86224a0c43d0612757) 3933120 ad6 be ay))))=true:=by decide +kernel
lemma c4:((((((((((N (O ft) yh xz bg ay)&&(N (O 0x5466d82400d23cc85e4ca65c1c40563507e25085020cb6dd5452573d18630474c1) oo dp V V))&&(N (O 0x5544da5e054858248e2561dc2e254a5441906d375f6c76c160d8527588de5c62c08cc0d51612cf2d746314b) pp ef bg ay))&&(N (O 0x4865985c05124cc55e4ca41c4443963503e25084da2c21ce2601cb35d3454d76516e34c73410df5493db3c3) zp ib bg az))&&((((N (O 0x5064985c05924cc55e38a4dc4444163503e251a2c23941ce2601cb35d3454d76516e34d93410df55b5433d5) 10117120 ib bg az)&&(ch.all (fun a=>be.contains a)))&&(ch.all (fun a=>bg.contains a)))&&(N (O 0x21425a2a01c81822ce29685c7ca7848d02536d985f6c760174d6d255885e2466c05cc2550db14f2d715d14b) sf wy bj bn)))&&((((N (O 0x2c02011822431c42852862872c82ca5cc50d48e54f4d05917526936146d56567178d881979a85b7dc89d81e89f8a08e2) rn zf bq bp)&&(N (O 0x7466c071268c65e8ca65c8448968107e24483c28143605cb65d5457d73514e35476d90c18533cd0df0c9855) sf 249660 bq bq))&&(N (O fw) md rm ay az))&&(N (O px) re dx ay ay)))&&((((N (O gl) lh gg ay ay)&&(N (O 0x20669808051238c81e) 216320 py ay az))&&(N (O 0x69481a3a038838271689c42240a4046537d935f34734161279831e3063007558db4615c92c314f8d745d16344b) rp es ay ay))&&(N (O 0x2142202962a22d37595df8c714144d8d27582de5c614044c5d575b8e12c914344f2d72e3) ab6 fm ay ay)))&&(((((((N (O fu) dz ld bl ay)&&(cn.all (fun a=>bl.contains a)))&&(N (O 0x6c62580c055284c3de68a21c0845168103a224b6dd0c55573d18636c72590c155384d3df) mh dp V V))&&(bh.all (fun a=>aF.contains a)))&&((((N (O 0x7466986c069264c71e5ca51c5446964d06a244839a3c265434e4e014b3dd0c56d70515635474d98417cd0c985b3d5) gb oa bu bh)&&(N (O pw) 47244643072 es ay ay))&&(N (O 0x20669838009280c51e2ca75c4441568d05e28023948c54573413537cd3c33d584f) 38654855424 ib ay az))&&(N (O 0x5466d82400d284c3de4ca65c1c40567d036250850280e0cb6dd5452573d18630474c184f) rb dp V V)))&&((((ay.all (fun a=>a==db||bu.contains a))&&([4032,cy,db,cw].all (fun r=>(db::[4032,cy,cw]).contains r)))&&(ay.all (fun a=>a==4032||cn.contains a)))&&([4032,cy,cw].all (fun r=>(4032::[cy,cw]).contains r))))&&((((ay.all (fun a=>a==cy||bq.contains a))&&([cy,cw].all (fun r=>(cy::[cw]).contains r)))&&(ay.all (fun a=>a==cw||bj.contains a)))&&(bu.all (fun a=>ay.contains a)))))&&(((((((N (O 0x3dd40538b32335725a2821a01d455958149f703621022) gb fl V V)&&(N (O 0x7d44da6601c804234e89689c6537d979279885585b8d78dd) yk my V V))&&(N (O 0x85584f89689081720b5113a308569d39220680c51e0806987d37cd) oh lw V V))&&(N (O gk) jl dp V V))&&((((N (O 0x19449a02078860230e29629c12210a2535590df8476c13cd79219819e00685525b2610c92d72dd16314b) 27262977600 vd V V)&&(N (O 0x71459a2a010888240e6d655c2620ca8443d06531df0476d255885e2460c03cc2610c97572e314b) 7604061 fg V V))&&(N (O 0x5c948f5215834db14a0100a205c1912231dd39e3587da) sd wh V V))&&(N (O gk) jl dp az az)))&&((((V.all (fun a=>a==cv||az.contains a))&&([cv].all (fun r=>(cv::[]).contains r)))&&(N (O 0x5546da2608483c20ce5d675c2e28ca4441505d37598df2c714144d19e3002e3445) ub jk V V))&&(N (O jh) gq fg V V)))&&((((N (O lz) gy ey V V)&&(N (O 0x1c865a0424d434e7e01cb65d0454d73517e3) 20401095891 dp az az))&&(N (O ia) wi dx az ay))&&(N (O 0x4864984ca1dc0446563507e250851a64b4dd0451d73517e354955b) 7518027783 dp az az))))&&(((((((N (O 0x49401a62078818230e11c12210a05905f04719801e0db0e10c915d16314b) 4980755 fm az ay)&&(N (O 0x79461a32048818200e7d665c3624ca1c405031361901f78748118d8526d83de5462400cc8d746344b445) pl sp bi az))&&(cm.all (fun a=>bg.contains a)))&&(cm.all (fun a=>bi.contains a)))&&((((bg.all (fun a=>a==cp||cm.contains a))&&([cy,cw,cv,cx,ct,cp,cs].all (fun r=>(cp::[cy,cw,cv,cx,ct,cs]).contains r)))&&(bg.all (fun a=>a==ct||bu.contains a)))&&([cy,cw,cv,cx,ct,cs].all (fun r=>(ct::[cy,cw,cv,cx,cs]).contains r))))&&((((bg.all (fun a=>a==cx||ch.contains a))&&([cy,cw,cv,cx,cs].all (fun r=>(cx::[cy,cw,cv,cs]).contains r)))&&(bg.all (fun a=>a==cv||bz.contains a)))&&([cy,cw,cv,cs].all (fun r=>(cv::[cy,cw,cs]).contains r))))&&((((bg.all (fun a=>a==cs||bx.contains a))&&([cy,cw,cs].all (fun r=>(cs::[cy,cw]).contains r)))&&(N (O 0x59a4e04885425ce5d641c36230a3c44503597878418cd3182402cc5d545b8e12c944374f445) pl sp bl az))&&(N (O ly) fz fo aN ay))))=true:=by decide +kernel
lemma c6:((((((((((N (O 0x4d47da6601c804234e55685c6e224a0c43d049379961f18700130d7988dd) 11811160768 du be ay)&&(N (O 0x85d6c53d124b0e35577da64234e1c80604d479960130d18701f4930db84361c00431018a7a2496798780) jm ey V V))&&(N (O 0x39a3825d645c8e22ca7441505d31598df2c744174d5d27588de2c614044c3db3c345d445) lu ds V V))&&(N (O 0x8007817c28c38448852062072c92ca38c38d44f4507d28137948958d68577987d981a85b89c8dd81e81f8e18e2) pg tu V V))&&((((N (O 0x4c04815025c35445851c62c92ca34c44f4505955d665875b75c7de8e18e2) wc tu V V)&&(N (O ft) sh ny V V))&&(N (O 0x1d425a2e028218e7d685c8e22ca8c47905595df5c148d5526d875e2468406cc5d50db1612c98c314f15d463) pd gg V V))&&(N (O 0x79461a02048818230e7d665c0624ca1c435001361919f78748130d8550e10c98d716314b) St vd V V)))&&((((V.all (fun a=>a==ct||ay.contains a))&&([4032,cy,db,cw,cx,ct,cp,cs].all (fun r=>(ct::[4032,cy,db,cw,cx,cp,cs]).contains r)))&&(V.all (fun a=>a==cx||be.contains a)))&&([4032,cy,db,cw,cx,cp,cs].all (fun r=>(cx::[4032,cy,db,cw,cp,cs]).contains r))))&&((((V.all (fun a=>a==cp||bi.contains a))&&([4032,cy,db,cw,cp,cs].all (fun r=>(cp::[4032,cy,db,cw,cs]).contains r)))&&(V.all (fun a=>a==cs||aN.contains a)))&&([4032,cy,db,cw,cs].all (fun r=>(cs::[4032,cy,db,cw]).contains r))))&&(((((((V.all (fun a=>a==4032||bl.contains a))&&([4032,cy,db,cw].all (fun r=>(4032::[cy,db,cw]).contains r)))&&(V.all (fun a=>a==db||bg.contains a)))&&([cy,db,cw].all (fun r=>(db::[cy,cw]).contains r)))&&((((V.all (fun a=>a==cw||bf.contains a))&&([cy,cw].all (fun r=>(cw::[cy]).contains r)))&&(V.all (fun a=>a==cy||bd.contains a)))&&([cy].all (fun r=>(cy::[]).contains r))))&&((((N (O ix) pf cz V V)&&(N (O 0x30024a6dc3c45560d08622486da0c25543ce8604452476d93c15530cd85f) ag6 rm az az))&&(N (O 0x30024a6dc3c45560d08622486da0c25543ce86024b6dd3c55570d18632476d90c15533cd85f3c3) 37449 ib az az))&&(N (O 0x24b6dd0c55573d18632476d90c15533cd85f) 104000 py az az)))&&((((N (O 0x48031224a6dc5443d60d08622486da3c20d454e8605c54572476d90c15533cd85f5433d5) 2665 py az az)&&(N (O 0x49461a02018878230e5566dc0e224a8443d049361979f18700130d01e163) 1625 es az ay))&&(N (O gk) td rm az az))&&(N (O 0x49461a7a018800230e49361979f18700130d) ui aa0 az ay))))&&(((((((N (O gk) mi ib az az)&&(N (O 0x3c66d80c085224c55e40a89644875a1428d42ce5e03477d3) fh 15179385 bi az))&&(N (O 0x3c66d82405520cc85e0ca6dc3c455625086244875a2c25d414e8e014b445347341) rq ag5 bi az))&&(N (O 0x6dd2453d10cb86355720271928140d10789f593180) mh ey bi aN))&&((((N (O gi) pa ey bi aN)&&(N (O 0x6dd3c52510cb86355738220e71940128d10789f59324324f28429030018c) rh s5 bi aN))&&(N (O gi) vh s5 bi aN))&&(N (O ee) jf dx ay ay)))&&((((N (O rv) lg dx ay ay)&&(N (O 0x885566dc8620ca2443d05536d985f2470c13cd5526d885e0c62403cc14b) rh du ay ay))&&(N (O 0x8142208962a28536d925f5470c13cd2526d855e8460c03cc8d72e3) je du ay ay))&&(N (O 0x4d459a4a04c85425ce65662264a6c47500536d901f5470c114d0120068408cc0c92cf15714b) xm du bg ay)))&&((((bu.all (fun a=>bg.contains a))&&(N (O ee) af0 jg V V))&&(N (O 0x49401a1a078860230e11c2a20591df5520d825e8466c03cc0db26115d2e3) sq gx az ay))&&(N (O 0x79401a32060848218e31649c1a200a78461019379961f48730100d61231801e0068550db3e10c93c38d715d46314b445) 22900985877 gg az ay))))&&(((((((N (O 0x79401a32048860218e89611c42240a31361919f78700148d19201819e3068550db3e13c98d715d46344b) 22554169365 gg az ay)&&(N (O wr) jc ib az az))&&(N (O 0x2552962d71922141d3) yw yv az az))&&(N (O 0x79d60519130b4a301749a78230e1880206148596c124d3c755f0d301b48318f30962179579c60419030a4a2016498780) ac2 pt az aN))&&((((N (O 0x6dd8453d124b5630d780252061978130d18749f01354356161c48431018a022796) im fl V V)&&(N (O 0x60668a21c0845163908227482da1425d444e8e074b6476c9) rf 1365 az az))&&(N (O 0x2ca75c1445d64508e2) 2405 1365 az az))&&(N (O 0x1467582c05d28cc45e2ca75c1445d64508e208880e14b8d10477cd0c984f) sw dp V V)))&&((((N (O 0x61900130d18779f49361b00330f1897a149561c00431018a7a2496) s6 ey V V)&&(N (O 0x1540da12004800e5d655c5e24ca1444907536d955f6c70c160d8d28585de5461405cc4553db8e18c91435cf2d78dd) it gx bk ay))&&(N (O 0x5c04411422c38c47454c63474483497ca64b48c48d5ce4cf7906115125d375461581669769975b85c81e81f8e08e1) mg it aN bk))&&(N (O 0x61d18579100b32349720280e61900130d18779f49361b18378f00932149561c00431018a7a249618078c) oi mg az aN)))&&((((N (O oq) ac0 oi bc az)&&(bv.all (fun a=>az.contains a)))&&(bv.all (fun a=>bc.contains a)))&&(N (O 0x5566dc86224a0c43d05526d885e2460c03cc) ae8 du ay ay))))=true:=by decide +kernel
lemma d0:((((((((((N (O 0x8142207d665c1e24ca0443508536d925f5470c13cd5526d885e2460c03cc8552618d72e3) ae7 du ay ay)&&(N (O ig) mg ep bl ay))&&(cc.all (fun a=>az.contains a)))&&(cc.all (fun a=>bl.contains a)))&&((((az.all (fun a=>a==4032||cc.contains a))&&([4032,dc].all (fun r=>(4032::[dc]).contains r)))&&(az.all (fun a=>a==dc||bv.contains a)))&&([dc].all (fun r=>(dc::[]).contains r))))&&((((N (O 0x10671828059288c41e14a75c2c45d68d046208880e14b8d10477cd0c984f) fq ii aF az)&&(N (O 0x6dd8453d10cb56325780280852071988140d10759f29354384958488a78078649e) oa fl V V))&&(N (O 0x59429a8a070810240e49319979f60700130d25b2dd) o7 du aF ay))&&(N (O ee) ve ep ay ay)))&&((((N (O 0x9481a0a00d685c56224a6c43d001379949f18760130d6d25580de2468403cc1578dd163) gv dx ay ay)&&(N (O 0x2142961d31922552d7) fr ef ay ay))&&(N (O wr) uh dp V V))&&(N (O 0x81a3a008838249679c32200a60419049331919f60778100d19801e00630085b3e10c93c38dd46314b445) lx ds ay ay)))&&(((((((N (O 0x8621880069238c51e80a09c5042163906a250881a80281414b15d8c58d70470597c17d30c90db843855) nm ib ay az)&&(N (O fw) lj ib ay az))&&(N (O en) tp ey be aN))&&(N (O iw) rt ds be ay))&&((((N (O 0x5540da6e03c884224e4d605c66234a7c41d05d315975f4478c12cd5d27588de4461402cc85b0e115d163) it ep be aF)&&(N (O 0x1d435a4e06487c204e2d645c5e274a8c41506530591df3477521582de4465c08cc4558db7611492c35cf15715d46344b) 9054336 ef be ay))&&(N (O 0x6547da4e01c804234e7568dc5e22ca1444507d37d98d25d875e2c614044c6d585b) pp es be ay))&&(N (O 0x6544da7e00481c234e6d655c8620ca2443d05526d885e2460c03cc6d50c975714b) zv du be ay)))&&((((N (O 0x6544da7e01c804234e6d655c86224a0c43d05526d885e2460c03cc6d5757) ag4 du be ay)&&(N (O 0x5945da4e058848254e41645c36254a3043d03538d934778184d3121583060cc45575b8e15c914374f4572dd) s4 fg V V))&&(N (O 0x15d8cb5e301a60230e7884a019411970140d88759f29361b00330f4891a179558a5a2018) wz s4 V V))&&(N (O 0x4461582c07525cc8de34a05c1c46564d07e25c82da44215474e8e074b45d5c54574c74d93413533c90db3c33d5) pt wz V V)))&&((((cg.all (fun a=>be.contains a))&&(cg.all (fun a=>bk.contains a)))&&(be.all (fun a=>a==63||cg.contains a)))&&([63].all (fun r=>(63::[]).contains r)))))&&(((((((N (O 0x71465a7606c860264e4dc5e254a4844d05d37d98df84778174d5d275845e3c63008cc5d545b1610c98c374f15d2e3) fq fv bf be)&&(N (O iv) ve oi bc az))&&(N (O 0x6c571160b6a365784288e7887d454158d48710f00930a) rq yn bd aF))&&(N (O 0x2062182802d224c1de50a2dc5845d65504e208851a5c21540ce06014b5dd6d16630c72595416d33cd3df5490db84f) fq ii bl az))&&((((N (O 0x59a4e04885425ce5d641c36230a3c44503597878418cd3182402cc3db14f45d) zd my V V)&&(N (O 0x4da4a05885425ce4967dc7a278a8448d061f6076c174d5526d801e8460c014c0c92cf16314b) fd my V V))&&(N (O 0x5540da2608486c23ce11c2a25536d985f2470c13cd01819e0db26115d2e3) 27917289114 ds V V))&&(N (O 0x5540da2608486c23ce11c2a20591df01819e15d2e3) iq ds V V)))&&((((N (O 0x5462580c06d23cc85e4ca1dc0446563507e250851a6cb55d0c52573d18636474d9) 15036055566 dp V V)&&(N (O 0x6d40da2605488423ce71611c2a210a61301919f48778130d0d285855e6c62403cc25525b0e10c975715d2e314b) af9 fg V V))&&(N (O fu) fp gg V V))&&(N (O 0x21425a2a01c81822ce29685c7ca7848d01d35594815cd2526d885e5466c074c0db14f2d715d) 15032386432 jg V V)))&&((((N (O 0x1140da0a004800214e55c1224ca4845d05536d90df6c760174d85801e0c68cc25b2cf2dd163) 6815770 jg V V)&&(N (O 0xc02413c26c35448452463486494ca7cb6cc64d6ce60f4907916126536d46956d681769871b89d85e8608a1) 10740039690 3185 V V))&&(N (O 0x7461582c04525cc8de68a09c2043965108221482da7425d444e8e074b15d6470593536c90db3d5) 604129536 zt V V))&&(N (O 0x5d6451d17cb3634d70da6c224e8483e05547cd7c784f84911c29088a01818c786) 10737418890 604129536 V V))))&&(((((((V.all (fun a=>a==de||aF.contains a))&&([de].all (fun r=>(de::[]).contains r)))&&(N (O 0x3a042235f31e3e1463) zq jj V V))&&(N (O 0x2408415423c46c578748830a60b88d58e7118136977987d981a85b89c7dd8df) yi zq V V))&&((((N (O 0x6d56c969650a39082208421c75774b612606214688653647) 31625170973 yi V V)&&(N (O 0x79530948f1a100361b89640a8908d744b8d119278c81438880e7d33477cd) ph mf V V))&&(N (O gi) pa ey V V))&&([4032,cy,dc,cw,cv,ct,cp,de].all (fun r=>(4032::[cy,dc,cw,cv,ct,cp,de]).contains r))))&&(((([cy,dc,cw,cv,ct,cp,de].all (fun r=>(cy::[dc,cw,cv,ct,cp,de]).contains r))&&(V.all (fun a=>a==dc||bc.contains a)))&&([dc,cw,cv,ct,cp,de].all (fun r=>(dc::[cw,cv,ct,cp,de]).contains r)))&&([cw,cv,ct,cp,de].all (fun r=>(cw::[cv,ct,cp,de]).contains r))))&&(((([cv,ct,cp,de].all (fun r=>(ct::[cv,cp,de]).contains r))&&([cv,cp,de].all (fun r=>(de::[cv,cp]).contains r)))&&([cv,cp].all (fun r=>(cv::[cp]).contains r)))&&([cp].all (fun r=>(cp::[]).contains r)))))=true:=by decide +kernel
lemma e4:((((((((((N (O 0x6c65580c03d224c85e54a3dc0c42566d08627485da1424542ce8e05cb45d3c72590c16d354d85f) ua pf V V)&&(N (O 0x8467987c08928cc81e24a85c1c42562d02226c881a64285474e0cb7dd0451d70516635476d94c125354d85f3c9543) 45097159338 rm bf az))&&(N (O 0x540da12008800214e7d685c10a7848d05590474815cd2580062cc0c974f14b) 15270936590 ep bf aF))&&(N (O 0x11401a0600880c214e89679c7e204a8448d07d34998475415cd55219885e0c62402cc8550db74f8d72dd14b) sq ep bf aF))&&((((N (O 0x1540da12008804200e8d685c10a7c47905d35598df1475c148d7526d885e0c65406cc4553db4497432d745d) ye ep bf aF)&&(N (O 0x8467987c089280c8de0ca7dc0440560901626c88da6427d48ce76024b85d1c50d76d12635475594c17cd0df3c985b) 10905190410 1365 bf az))&&(N (O 0x3c62580c06d254c85e34a1dc0446564d07e24482da1427545ce8e054b3dd0c52576d18634c7359) 45097328682 dp V V))&&(N (O 0x540da12008800214e3563dc42214a30445055935f0474815cd5d285845e3064408cc3e10c93c374f16344b) o9 ep bk ay)))&&((((N (O 0x3003c14423833444056066c774868964a70b60c68d70e74f6d06516127136d465575669785f8e08e18e2) uj o9 bd bk)&&(N (O rx) ac4 uk br br))&&(N (O ji) pt 3461965 bo br))&&(N (O 0x4d465a7e00481c234e49661c7a200a1843100c914b) tu uk br br)))&&((((N (O 0x6d471a62070864274e85689c7a260a7c48d025361919f7877812cd55285855e6c62405cc3d58db5e17492c344f2d78dd445) gb ir bo br)&&(bo.all (fun a=>bd.contains a)))&&(N (O 0x61479a32018848200e6d685c3e224a5440d079331901f18760148d8523d80de2466c054c7558db4612c95c314f7578dd463445) 10750569 uk cd br))&&(N (O 0x6067586407126cc69e64a15c0440560d00a27482da1c265424e76014b5dd4c50575516634c77c184d6c955b843855) sv oa cd bh)))&&(((((((N (O 0x1462d85c07528cc45e5ca15c7442d64508e208809a50280e74b5dd5c58d10470594c17cd0c90db54384f) vz dp aN az)&&(N (O 0x15401a0a00481020ce5d649c1624ca5c45502d319905f2c124d75201e7406cc8d575b5e12c91435cf457163) uq dx bk ay))&&(cd.all (fun a=>bk.contains a)))&&(cd.all (fun a=>aN.contains a)))&&((((N (O 0x5d475a2e01484428ce2a210a4041df0473415d275815e4468c02cc5d575b4618c92c314f) sw gv ce bj)&&(N (O 0x1813026037844853486497ca4cb60c64d3ce6cf8505516126536d46958166d77987d985a71b89c81d8608e2) po og ce bp))&&(N (O 0x75471a6607086026ce8d689c7e264a7848505d38d95df74748154d15279815e1460cc45585b4614492d78dd) ud my V V))&&(N (O 0x81a89c7d979885b8dd) 13962104845 gf ay ay)))&&((((N (O 0x39a3a00883825563dc6e20ca8442505d345975f1478c12cd5522583de8466c00cc5d52db4618c974314f) 180268 du ay ay)&&(N (O 0x69439a38838275645c8e25ca2c41506d33d985f5472410cd4521588de7465c02cc3d50db0c93c31572dd44b445) 11714560 du ay ay))&&(N (O mb) ya es ay ay))&&(N (O 0x85584f8d62ca5d046214475c81720b5113a308569d51220638c81e08069881480e7d37cd) sg lw V V)))&&((((N (O 0x85584981650a39022208469c8d78cb21280638c51e0806987d37c7) uc lw V V)&&(N (O tg) te it bg bk))&&(bj.all (fun a=>bf.contains a)))&&([db,cw].all (fun r=>(cw::[db]).contains r)))))&&(((((((N (O 0x15475a2e08c84425ce1162a240401361919f78730148d31230045575b8e12c95c314f2e3) fv fy aN ay)&&(ce.all (fun a=>aN.contains a)))&&(N (O 0x40629810071258c89e34a1dc0446564d07e24482da1427545ce8e05cb45d3c72590c16d354d85f) vz rn bx bq))&&(N (O 0x7548da5e04481422ce8d65dc7622ca1444505d37598df4471412cd6d285855e3c60c024c85585b7578dd) gc ex bx bj))&&((((bx.all (fun a=>aN.contains a))&&(bx.all (fun a=>bg.contains a)))&&(N (O 0x1545da7604488c22ce01649c62230a7841900d35596df3c784124d7920188d515b5e12c974344f) te ep aN ay))&&(N (O 0x8669838051280c21e0ca6dc3c455685026214875a4425d48ce2e08cb8c58d13c76d984155324d0df84984384f) rn dp ay az)))&&((((N (O 0x9d38521168b8235170da3c224e6c88605542596c10cd3c785f55311c40429001830018c) s2 ey ay aN)&&(N (O 0x940a008805665c4e27ca1c435001361949f78718130d79219e00615575b5e18c92c344f2d7163) ur gf ay ay))&&(N (O ly) 10385895 aa5 aN ay))&&(N (O 0x15d01a60230e1887a049461900130d18779f49301b60330f1897a149561c00431018a7a2496018) sw ey aN aN)))&&((((N (O 0x4542da5e07488c214e15675c4622ca5c48d031319949f60778100d8d22d815e7464405cc4552db5e17498c314f157463) 153920 fm aN ay)&&(N (O 0x7545da8e04482c214e61649c7a230a1840106d355985f3c72410cd5d27588de1464402cc5d575b8e14492c314f) 10915840 du aN ay))&&(N (O 0x4545da7608c82c214e15645c5e274a8c42d031349961f78718100d2d215845e5c67408cc7558db2e11494435cf) 9850880 fm aN ay))&&(N (O 0x5d475a2e01488c244e5566dc2620ca8443d05d375915f8c72c144d5526d80de8462403cc) 2665 es aN ay))))&&(((((((N (O 0x1467582c05d244c8de2ca75c1445d64508e204865a1c24d434e7e014b0c9) 2275 1365 aN az)&&(N (O 0x7545da8e01482c244e61649c7a200a1843105d37598df2c714144d7555db8e11492c344f) 9699365 du aN ay))&&(aN.all (fun a=>a==db||bx.contains a)))&&([63,4032,cy,db].all (fun r=>(db::[63,4032,cy]).contains r)))&&((((aN.all (fun a=>a==4032||ce.contains a))&&([63,4032,cy].all (fun r=>(4032::[63,cy]).contains r)))&&(aN.all (fun a=>a==63||cd.contains a)))&&([63,cy].all (fun r=>(63::[cy]).contains r))))&&((((aN.all (fun a=>a==cy||bo.contains a))&&(N (O ji) eh eh bi aN))&&(f6 eh 11 14 br))&&(br.all (fun a=>bi.contains a))))&&((((N (O 0x3a008842210a35f0475d275845e1462c08cc3e10c9) fc fc (B 3963) bp)&&(f6 fc 10 14 (B 3963)))&&(f6 fe 10 14 bo))&&(N (O gj) rd ep ay ay))))=true:=by decide +kernel
lemma c7:((((((((((N (O 0x8143a03883827d665c3624ca1c405035305f0473418526d83de5462400cc8d575b4615c92c314f1572e344b445) ut fq ay ay)&&(N (O ox) gn dx ay ay))&&(N (O gl) tq es ay ay))&&(N (O 0x50621868009238c81e4ca1dc6440563507e208851a04b4dd1c56573517e36470594c154955b543) vj ib ay az))&&((((N (O 0x3a038838242240a40435f34734131e3063003e13c93c346344b445) il ef ay ay)&&(f6 gz 11 14 bq))&&(bq.all (fun a=>ay.contains a)))&&(N (O 0xc05416c22433c48453c658770828940a88b40c48d60e7915526545957d76d871b81d85e8a1) 112347 mz cb bL)))&&((((f6 112347 9 14 cb)&&(N (O ix) lr eh bd aN))&&(f6 lr 11 14 cl))&&(cl.all (fun a=>bd.contains a))))&&((((f6 lr 11 14 bd)&&(f6 eh 11 14 cm))&&(N (O 0x4d61ca3507e204465c) wm gh ch bn))&&(f6 wm 10 14 ch)))&&(((((((f6 eh 11 14 bx)&&(f6 gz 11 14 bu))&&(f6 aa4 11 14 bn))&&(N (O 0x39408841610a3530474527588de1462c05cc3d50c9) fe fe bz bo))&&((((f6 fe 10 14 bz)&&(N (O ie) vb ep bg ay))&&(N (O 0x4da5a04885425ce5d635c42230a3c445035f6076c174d5d275845e4468408cc3e13c914f44b) mi es bg ay))&&(N (O 0x59a4e04885425ce55611c06200a0c41505530d90df6076c174d5526d80de0c68408cc85b0c92cf15d16314b) ae2 du bg ay)))&&((((N (O 0x8849661c7a200a1843100470c914b) xo du ay ay)&&(N (O rx) s9 du ay ay))&&(N (O 0x49361979f18700130d) o7 du ay ay))&&(N (O 0x8142207d665c1e24ca04435079361919f48700130d8552618d72e3) xn du ay ay)))&&((((N (O 0x8142208962a279361919f48700130d19219e8552618d72e3) li du ay ay)&&(N (O 0x7146606086c274e1166dc06200a0c41500d36d90df4875415cd5526d80de0c68408cc8550c92cf15716314b) 85196805 du bc ay))&&(N (O 0x7146206486c274e4a24ca5445d019f2412cd8408cc14f) af5 du bc ay))&&(bR.all (fun a=>ay.contains a)))))&&(((((((bR.all (fun a=>bc.contains a))&&(ay.all (fun a=>a==dc||bR.contains a)))&&(N (O 0x5544da5a04885425ce0d605c12200a5441502531d901f1874812cd6d21986de24074c85525b8cf8d72dd163) ff fx bg ay))&&(N (O ix) fv fy bg ay))&&((((N (O ee) jf dx V V)&&(N (O 0x4da5a05484825ce5561dc2a224a1842d05537d925f8477818cd55225885e6c624074c85b0c914f8dd2e314b) ob fg V V))&&(N (O 0x1d44da6600487c234e25655c6e20ca8443d00531d905f0470d225855e8466c03cc8550db2610c92d72dd2e314b) 2622090 jg V V))&&(N (O 0x7146206486c274e4a24ca5445d049361979f7878418cd19e2402cc26114f2e3) fm jg V V)))&&(((([cx,ct,de].all (fun r=>(de::[cx,ct]).contains r))&&([cx,ct].all (fun r=>(cx::[ct]).contains r)))&&([ct].all (fun r=>(ct::[]).contains r)))&&(N (O 0x5540da8603c86c224e4d605c7e234a6441d05d31598df4477412cd5d21588de4467402cc) me fa V V)))&&((((N (O 0x71910140d28789f593) vp me V V)&&(N (O 0x940d66dc86224a5443d001361979f18748130d5526d885e2460c03cc15575b8e12c95c344f157) ab9 fa V V))&&(N (O 0x3d53561ca4d07e204465c39720b51182308569d4d21c634c7de040658353) vf lw V V))&&(N (O 0x5064985c05924cc55e68a59c7446506e20885da14275404e0e014b1d12630474d93df0c955b) vc 1365 bg az))))&&(((((((N (O 0x5540da8603c86c224e4d605c7e234a6441d001830615d44b) o9 gx bi ay)&&(N (O 0x55425a8603c86c20ce4d61dc7e234a6440503590471983063003db0c92dd44b445) o8 gx bi ay))&&(N (O 0x9411a0200481420ce11662264a7446d001361979f7878c184d8d219e2c024c15575b8e12c95c314f2e3445) ir ex ck bj))&&(N (O 0x39441a3203c844234e4166226ca74465031361979f8478c178d7925465c03d53e12c3457463) ir ex cl bj))&&((((N (O 0x6d425a0e03c854284e61619c02230a4847902533d955f8476c10cd19231819e3003d585b0c97572dd16344b445) ir fd cc bh)&&(N (O wt) im oa bv bh))&&(N (O 0x6544da3600481c27ce61649c32200a1847906d53e10c975746314b) ir fd bz bh))&&(N (O 0x3003c13423834044456066c764868970a74b38d3ce6126936d465571675785f860) oj tu V V)))&&((((N (O 0x49530918f7a100361b40a44b388347) nd mf V V)&&(N (O 0x3d541639720b51182308569d51220638c81e080698394353) wd lw V V))&&(N (O 0x940da02010804214e1563dc32240a34445001385979f3077818cd0d26d86de3c684074c6d50e11495cf8d715d44b) xk fg V V))&&(N (O 0x1140da02008804214e4163dc32214a34445031385979f0077818cd45255845e8c63005cc3d53e10c93c374f15744b) gf fg V V)))&&((((N (O 0x6147206c864274e01665c1220ca04415049361901f5474815cd7928468cc8550e12cf8d7163) vi jg V V)&&(N (O 0x48118230378460550738980a68b78c58d80e40f8907115957d66577987d981a89b85c89d8e2) ug 208050 V V))&&(N (O 0x3a038838242240a40435f3473415526d83de8462400cc0e13c946344b445) ac7 ug V V))&&([cv,ct,cp,de].all (fun r=>(cp::[cv,ct,de]).contains r)))))=true:=by decide +kernel
lemma e8:(((((((((([cv,ct,de].all (fun r=>(cv::[ct,de]).contains r))&&([ct,de].all (fun r=>(de::[ct]).contains r)))&&(N (O ma) lk dw V V))&&(N (O 0x49401a32060878218e4d605c36264a7c41d049379919f00730160d19801e3063000db3e10c93c315d46314b445) 798723 ef az ay))&&((((N (O 0x940a00d66dc56224a8443d001361949f18778130d8526d80de2465403cc0d50e1157163) rl dx V V)&&(az.all (fun a=>a==db||bz.contains a)))&&([63,4032,cy,db,dc,cp].all (fun r=>(db::[63,4032,cy,dc,cp]).contains r)))&&([63,4032,cy,dc,cp].all (fun r=>(dc::[63,4032,cy,cp]).contains r))))&&(((([63,4032,cy,cp].all (fun r=>(4032::[63,cy,cp]).contains r))&&(az.all (fun a=>a==cy||cl.contains a)))&&([63,cy,cp].all (fun r=>(cy::[63,cp]).contains r)))&&(az.all (fun a=>a==63||ck.contains a))))&&(((([63,cp].all (fun r=>(63::[cp]).contains r))&&(N (O 0x8621868051238c81e68a09c20451639082214b15d0470590c90db) jc ib ay az))&&(N (O 0x35441a3203c84424d64dc4a254a5c43507d349979f8478c130d7986c674085585b2c38d78dd) 352407573 io bd ay))&&(N (O 0x35439a3203c844240e65641c6226ca7447d331979f8478c160d7925465c08553db2c38d745d) 5591061 io bd ay)))&&(((((((N (O 0x35431a3a03c844240e7d679c42284a8c41d31993df2472c184d25225885e5465c03cc2d55db4610c91438cf2d715d) ad7 io bd ay)&&(bq.all (fun a=>bd.contains a)))&&(N (O 0x940a008801661c4a278a1843100d36d955f8472413cd19201e2550e115716314b) vi fm ay ay))&&(N (O 0x71459a8a028810240e6536126d5757) dw dw aF ay))&&((((N (O um) lk dw be aF)&&(N (O 0x544da7e01c864234e0d655c86224a6c43d001349979f18760130d6d50db15715d) ff fx be ay))&&(N (O ma) lk dw ay ay))&&(N (O 0x940d66dc86224a5443d001361979f18748130d157) ff fx ay ay)))&&((((N (O 0x1d425a2a01822ce3563dc4222ca30445055935f4815cd5d285845e2c64408cc3e13c374f445) o8 ep bl ay)&&(N (O 0x6d472060864274e0d665c12200a04415025361901f1871812cd5526d80de5462405cc8550c98cf8d716314b) ff fx bc ay))&&(N (O 0x59a4e04885425ce5d641c36230a3c44505d345945f6076c174d31831e2402cc3db3e114f463) ag3 jk V V))&&(N (O 0x8120738d6126936546d571675781f) ae5 ag3 V V)))&&((((N (O 0x8120738d51369981f) ac4 tu V V)&&(N (O th) tn tu V V))&&(N (O 0x6dd0c53d124b863557) rk ey V V))&&(N (O 0x3a03883824d665c3627ca1c405005f3475526d83de8462400cc0e13c946344b445) ae6 ug V V))))&&(((((((N (O 0x3d485a2605486c20ce3567dc1e24ca64405031379919f48760100d0d225855e3c68406cc2550db0e10c93c34578dd2e344b445) af1 vd V V)&&(N (O 0x3d485a2606c85420ce0d625c6e284a3c455031379919f60748100d5526d885e2460c03cc0d525b2613c34578dd2e3445) ae9 vd V V))&&(N (O ma) af2 s8 bd bd))&&(N (O 0x41435a3203c84424dc4a254a5c44937d979f8478c130d7986c674085b2c38dd) af4 io bd ay))&&(((([63,4032,cy,db,dc,cv,cx,ct,cp].all (fun r=>(cy::[63,4032,db,dc,cv,cx,ct,cp]).contains r))&&([63,4032,db,dc,cv,cx,ct,cp].all (fun r=>(db::[63,4032,dc,cv,cx,ct,cp]).contains r)))&&([63,4032,dc,cv,cx,ct,cp].all (fun r=>(dc::[63,4032,cv,cx,ct,cp]).contains r)))&&([63,4032,cv,cx,ct,cp].all (fun r=>(4032::[63,cv,cx,ct,cp]).contains r))))&&((((V.all (fun a=>a==63||bk.contains a))&&([63,cv,cx,ct,cp].all (fun r=>(63::[cv,cx,ct,cp]).contains r)))&&([cv,cx,ct,cp].all (fun r=>(ct::[cv,cx,cp]).contains r)))&&([cv,cx,cp].all (fun r=>(cx::[cv,cp]).contains r))))&&((((N (O 0x1552c944f8e15c375b5d62ca4508e214475c1570521c634c7de4c0658094) va dg V V)&&(f6 eh 11 14 (B 3582)))&&((B 3582).all (fun a=>bi.contains a)))&&(N (O 0x39438838241640a40431361979f48718100d3d26d885e5462400cc45575b8e15c92c314f) fe fe cg bo))))&&(((((((f6 fe 10 14 cg)&&(f6 eh 11 14 cd))&&(N (O 0x55459a4e04885425ce6d666260a6c47502536191df1874812cd85219e2408cc3d575b2e18c95c344f2e3445) lr eh bk aN))&&(f6 lr 11 14 (B 3838)))&&(((((B 3838).all (fun a=>bk.contains a))&&(N (O 0x5526d885e2460c03cc) 477102108 ri bh bh))&&(N (O 0x7146606086c274e4e248a5445d04936191df1872412cd19e8408cc26114f2e3) jg fm bc ay))&&(N (O 0x65461a6207086c274e7d679c62260a8448d01d319979f6072412cd2520186de8460c014c0d525b5cf2d715d16314b) ef es bc ay)))&&((((N (O ow) 477218588 ue (B 3070) bh)&&(f6 477218588 10 14 (B 3070)))&&(f6 lr 11 14 ck))&&(ck.all (fun a=>bk.contains a))))&&((((f6 lr 11 14 bk)&&(N (O 0x6006c17426836447053063c744838934a40b38d40e44f4506126937147556d665775975a71b75c85f8e08e18e2) xd o9 bc bk))&&(N (O 0x2142202962a21d31df19219e2552612d72e3) 352322901 ri bh bh))&&(N (O ul) 654313959 ad5 bt bh))))=true:=by decide +kernel
lemma e0:((((((((((N (O 0x1545da8e04487422ce01649c7a230a6041900d355985f3c76c124d61201875515b8e12c95c344f15715d) uv fa aN ay)&&(N (O 0x7545da8e04481422ce5d675c8e22ca1444507535d98df4471412cd6d255885e3c60c024c) uy gf aN ay))&&(N (O 0x5544da5a05484825ce2561dc2a254a1842d06d31df6c760174d8526d855e2465408cc0d526114f1572e314b) 6817408 ef V V))&&(N (O gj) ux ob bt bh))&&((((N (O 0x79401a4a060818230e49619c7a200a6043107d30590477928550db0c98d715d14b) L9 dx V V)&&(N (O 0x8d42da5e074814244e5d675c8e22ca1444507d31d97921988d52db5e174914344f) 596379875 L8 aN ay))&&(N (O ul) 596379840 ad9 bt bh))&&(bt.all (fun a=>aN.contains a))))&&((((N (O 0x2143822964042536d985f5473c10cd1923002d7445) 732871360 xe bt bt)&&(N (O 0x5cb5e35085206d90c13cd54725f85384956158a5a248649e) ac1 s5 aN aN))&&(bt.all (fun a=>bc.contains a)))&&(N (O 0x3404413823034043c54463c738834940a30b4cc5cd50e48f59055165875975b7de8df8e1) 721599211 xe ci bt)))&&((((ci.all (fun a=>bc.contains a))&&(ci.all (fun a=>bi.contains a)))&&(N (O 0x4d665c7e21ca0443505526d885e2460c03cc) 238551054 ri bw bh))&&(N (O 0x884d665c7e204a1c43505526d885e0c62403cc14b) 238551936 ri bw bh)))&&(((((((N (O ma) 119275527 ri bw bh)&&(N (O 0x60671868075264c6de68a11c0841560500e20882d41ce26074b15d4d15636470593df6c90db) rl dp bc az))&&(N (O ll) so dx be ay))&&(bw.all (fun a=>bc.contains a)))&&((((bw.all (fun a=>be.contains a))&&(N (O ji) o3 ff bv bw))&&(N (O 0x2142200882566dc5620ca8443d02d37595df1478c144d1527582de8c65c044c8d575b1615c92c344f2d72e314b) 788532207 ac5 ay ay))&&(N (O 0x7547206486026ce5d675c5e24ca4845502d32df18124d15215e0cc8d575b5e12c91435cf457) o3 fx bc ay)))&&((((N (O 0x1848031211c58441609a50239424b0dd5453d76d18630594c135355b3c3) gn rn bR bq)&&(N (O 0x8849661c7a200a1843105d37598df1472c144d5d575b8e12c914344f14b) rf du ay ay))&&(N (O 0x5566dc86224a0c43d049361979f18700130d5526d885e2460c03cc) vh du ay ay))&&(N (O 0x6547207486c260e4d665c4e25ca5444907d38c784178d8526d855e1460c00cc8d575b5e12c92c314f8d744b) rd gx bc ay)))&&((((N (O oq) s2 dp bc az)&&(N (O 0x6c668071264c75e24a6dc2042561d02e25486da5022544ce5e00cb6dd2455570512633c74c13d33df849543) gn dp bc az))&&(N (O 0x6dd5453d124b8630d750261948130d18779f01361c00431018a7a2496480) uv me V V))&&(N (O 0x1555c944f8e12c375b01648a3107a218461c2d714b192006094088053047) nx dw V V))))&&(((((((N (O 0x5cb5e35085206d90c13cd54725f85371b10340f5892a189548649e) s3 nx V V)&&(N (O 0x7146607486026ce29675c1e22ca18425019361905f1470010cd2d275819e5c62c054c15575b2e18c95c32cf8d744b) 603982116 du bc ay))&&(N (O 0x74668071264c6de5ca5044d056214804e0e01d12633df) vc 1365 bc az))&&(N (O 0x60671874065268c6de68a41c4443563903e23882c21d426074b45d0570e364735955f6c93db) jc py bc az))&&((((N (O 0x64670075268c6de34a69c4044563903e21c865a3422d41ce2604cb4454d15630470df0c93c3) vj py bc az)&&(N (O 0x7462d85c01528cc45e68a21c5040968103a22c875a1425d444e8e06474c17cd6c954384f) 630607872 dp V V))&&(N (O 0x6dd2453d10cb8635572021c1284180) 234938382 ey V V))&&(N (O 0x5da4e048858254e55645c36230a4043d08d978734184d5d27588de7464406cc15b4493c32dd) 596520995 fg V V)))&&((((N (O 0x466584c01d234c7de4ca65c1c40563507e21c865a0424d434e7e00cb6dd5452573d18630474c1549543) 187478027 wz V V)&&(N (O en) ux s4 V V))&&(N (O 0x1467585c04522cc8de0ca6dc5443d62508625486da3c22540ce8605cb4453c76d92410d354d85f) uy wz V V))&&(bc.all (fun a=>a==ct||bR.contains a))))&&(((([cv,cx,ct,cp,cs].all (fun r=>(ct::[cv,cx,cp,cs]).contains r))&&(bc.all (fun a=>a==cx||bw.contains a)))&&([cv,cx,cp,cs].all (fun r=>(cx::[cv,cp,cs]).contains r)))&&(bc.all (fun a=>a==cv||bv.contains a)))))&&((((((([cv,cp,cs].all (fun r=>(cv::[cp,cs]).contains r))&&(bc.all (fun a=>a==cp||ci.contains a)))&&([cp,cs].all (fun r=>(cp::[cs]).contains r)))&&(bc.all (fun a=>a==cs||bt.contains a)))&&(((([cs].all (fun r=>(cs::[]).contains r))&&(f6 ec 12 14 ci))&&(f6 ff 10 14 bw))&&(f6 ec 12 14 bt)))&&((((f6 gz 11 14 bR)&&(f6 ue 10 14 bh))&&(f6 o3 10 14 bv))&&(f6 ec 12 14 bc)))&&((((f6 eh 11 14 (B 3581))&&((B 3581).all (fun a=>bi.contains a)))&&(N (O mx) fc fe (B 3965) bo))&&(f6 fc 10 14 (B 3965)))))=true:=by decide +kernel
lemma e6:((((((((((f6 eh 11 14 ce)&&(f6 gz 11 14 cn))&&(cn.all (fun a=>ay.contains a)))&&(N (O 0x38840a5d37598df4471412cd5526d885e3c60c024c) 956538489 ad0 bL cb))&&((((f6 956538489 10 14 bL)&&(N (O 0x75471a6606c860270e5d65dc4e254a4847508d38d98477818cd4527588de3c63005cc15545b8e10c95c374f2d715d) yd eh bl aN))&&(f6 yd 11 14 cc))&&(f6 yd 11 14 bl)))&&((((f6 eh 11 14 bi)&&(N (O 0x4d61ca3507e204465c) wm gh be aF))&&(N (O ow) uk ds V V))&&(N (O 0x8466d82400d254c3de80a69c2040965103a23c86da8422540ce5600cb6dd5453d78512632476d90c15533cd85f84984385584f) ze dp V V)))&&((((N (O 0x4d465a7e01c804234e) 28991141595 fh be ay)&&(N (O 0x5d62ca4508e214475c) 800852975 xf be be))&&(N (O 0x3401c27c34c464538680950a68b78f4906117927d38148558566d77987d981a89b85c85d8e1) 11811205131 tn be bk))&&(N (O 0x7d44da3606481c204e3567dc0624ca6441d079349931f60718100d8525583de6c62400cc6d525b2610c93c38d78dd46344b445) 255652800 yp be ay)))&&(((((((N (O gj) yc jj V V)&&(f6 eh 11 14 aN))&&(N (O 0x940a008801661c4a278a18431005305f04719201e15575b5e18c92c344f2d7163) nx dw ay ay))&&(N (O gl) 7989120 fp aF aF))&&((((N (O 0x49461a32018878200e42240435f34101e3003e13c3463445) uw fp aF aF)&&(N (O 0x1d425a2a01822ce3563dc4222ca30445055935f4815cd5526d83de2466c074c5d585b4612c93c38cf8dd445) 436315776 ug V V))&&(N (O ov) il ib aF az))&&(N (O 0x20669808051238c81e) 7456512 sc aF aF)))&&((((N (O 0x1d419a2a02422ce35631c4222ca3c445049935f5415cd5d279845e2c68408cc5d545b8e12c944374f8dd445) lh fp bd aF)&&(cb.all (fun a=>aF.contains a)))&&(cb.all (fun a=>bd.contains a)))&&(aF.all (fun a=>a==cy||cb.contains a))))&&((((N (O ma) s3 nv bg bg)&&(N (O 0x6066986c065274c71e70a81c8447d68d06882421d42ce74b3c53576475416c9) tb dz bl ay))&&(N (O 0x2552962d71922141d3) 352408917 s8 bd bd))&&(N (O 0x1d421a2a01882422ce3562dc42230a3c44501d935f4875415cd1982de6c074c25b3e114f463) tm fp bd aF))))&&(((((((N (O 0x31435a4203c84424964dc4a254a5c43107937d949f8478c130d6126c67407558db5e10c914344f8d78dd14b) 369190272 io bd ay)&&(N (O 0x19528920f2a12c31db31640a39022244435c49730b5111a34854dd61234668c1de4c06581d480e3427da641) 352408896 sc bd aF))&&(N (O 0x35439a3203c844240e4d635c4a254a5c44d065361f6c77416d23d819e2462c054c3d53db2618c375745d2e3) 87381 io bd ay))&&(N (O 0x39435a3203c844240e4164dc4a254a5c435361f6c77413d26d819e2462c054c2618c34572e3) 79059 io bd ay))&&((((N (O ie) vb ep bd aF)&&(N (O ig) mg ep bd aF))&&(N (O 0x7146e064860274e5624ca4845d025f1812cd0de14c8cf) fx fx bc ay))&&(N (O 0x49401a7a018860230e11c0590db15d) mj mj bk bc)))&&((((N (O 0x8cb5e380852071910140d88759f29371b10340f5892a189578649e) ur s4 V V)&&(N (O ia) tb ld V V))&&(N (O 0x48658a5085cb4c7549) nv nx V V))&&(N (O fw) rm md V V)))&&(((([63,4032,cy,db,dc].all (fun r=>(dc::[63,4032,cy,db]).contains r))&&([63,4032,cy,db].all (fun r=>(63::[4032,cy,db]).contains r)))&&([4032,cy,db].all (fun r=>(cy::[4032,db]).contains r)))&&([4032,db].all (fun r=>(4032::[db]).contains r)))))&&(((((((N (O 0x79449a32018860200e89689c4224047d37d935f34131279801e30085585b3e13c38d78dd463445) 28991141568 fp aF aF)&&(N (O 0x85455a2603c86c20ce89689c2a240a4048d35d92df44774114d2528583de0c65406cc3d525b0e12d78dd46314b) 61203521088 fp aF aF))&&(N (O ry) xy tb V V))&&(N (O 0x3c66d80c055224c85e40a44875a1425d42ce8e02476d90c15533cd85f3c9) 64424759100 xy V V))&&((((N (O 0x61d48579100b32319750280e5084c17cd4c754384f54958489058a180486) 40358903845 mg az aN)&&(N (O mx) xx my V V))&&(N (O 0x7928961c865a0427d434e4e08d7855) gr fe V V))&&(N (O 0x3dd6c58510cb56325735a6427ce0484e01d48593c154d6c725f0d325b54354f84941c40489088a5a231830078c78649e) 45801974400 s4 V V)))&&((((N (O gm) 45801802410 s4 V V)&&(N (O gm) ac3 yf be aN))&&(N (O 0x5540da8603c86c224e5566dc86224a0c43d05d31598df4477412cd5520d885e3c66c024c) 715827882 ac3 aN be))&&(N (O 0x6dd3c555124b8630d76da5420ce2488603d471940158d28789f11361c30449018a7a2016) it te bi aN)))&&((((N (O en) ut fv be aN)&&(N (O gj) uu fa V V))&&(N (O 0x68020138380450560660768830978a48b6cc6cd8505517527538d66587dc7de) uj it ay bk))&&(N (O 0x9d68521138b8235170da6c224e3c88605540d96c124d3c785f55311c29001818c) rn ey V V))))=true:=by decide +kernel
lemma k8:(((((((N (O iw) rt ds V V)&&((N (O 0x4c05014825c35445851c62072c92ca34c38d44f4505125135955d665869975b75c7de81f8e18e2) ku tu V V)&&(N (O ox) gn dx V V)))&&(N (O px) re dx V V))&&(([63,4032,cy,db,dc,cx,ct,cp,cs].all (fun r=>(db::[63,4032,cy,dc,cx,ct,cp,cs]).contains r))&&([63,4032,cy,dc,cx,ct,cp,cs].all (fun r=>(4032::[63,cy,dc,cx,ct,cp,cs]).contains r))))&&(((([63,cy,dc,cx,ct,cp,cs].all (fun r=>(dc::[63,cy,cx,ct,cp,cs]).contains r))&&(([63,cy,cx,ct,cp,cs].all (fun r=>(63::[cy,cx,ct,cp,cs]).contains r))&&([cy,cx,ct,cp,cs].all (fun r=>(cy::[cx,ct,cp,cs]).contains r))))&&([cx,ct,cp,cs].all (fun r=>(ct::[cx,cp,cs]).contains r)))&&(([cx,cp,cs].all (fun r=>(cx::[cp,cs]).contains r))&&(N (O 0x6dd3c58510cb56325738280e8085206d984154d3c725f0d354324f84956140489088a5a230078c78649e) 47982840620 fl V V))))&&((((N (O 0xc01410c23c644730838940a34b38c3ce5525d35546d87596da85e8df860) aa1 tc V V)&&((N (O 0x3004813026031847853c65476086c96ca84b40c58d3ce70f6d08918925d37947558568d78588d989a8db75c7dd7de8e08a1) ui tm V V)&&(N (O 0x2405410c26c33c484548724860930a78b58d3ce70f8915546557d76da81d860) uw tm V V)))&&(N (O 0x85584989688a8d78cb7927868148087d37c7) 60129771576 lw V V))&&((N (O 0x45435a4203083c28d67dc78a8442d31d979f18724130d7521986c015525b2dd) nz ny V V)&&(N (O 0x5d37598df2c714144d5d27588de2c614044c5d575b8e12c914344f) 56720621568 pk V V))))&&((((N (O 0x9d68521138b5238170da6c224e3c85608540d96c124d3c755f85311c2905a201818c49e) 47244823340 fl V V)&&((N (O 0x5d45da5a04c848254e8d68dc7ca7848502d32d918124d1521580cc45545b757) og my V V)&&(N (O 0x81481a8d65dc7622ca1444507d37d979279885585b7578dd) 46170901227 my V V)))&&(N (O 0x6007416c26837046453064473c838940a34b5d35548df860) pb zq V V))&&((N (O um) 16110120975 yi V V)&&(N (O ry) 65498505024 ro V V))))=true:=by decide +kernel
lemma n8:(((((((a3 py 72704 131136 255 0 0 4 Tg)&&(a3 ef yx ae4 255 0 0 4 Th))&&(a3 uk 83464 33044 gp 2080 2210 7 Ti))&&(a3 du 67109888 ae1 255 0 0 4 Tj))&&((((a3 fm 71827456 ae0 511 0 0 4 Tk)&&(a3 dx 71828480 vg gp 2080 2145 6 Tl))&&(a3 1365 1025 340 255 0 0 4 Rv))&&(a3 lw 12648456 2261040 gp 0 0 5 Rw)))&&((((a3 fd 21541946888 8992588052 em eo 0x8a38e1 8 Rx)&&(a3 ds ol L5 gp 0 0 5 Ry))&&(a3 my 4720137 2359506 em eo 0x861861 7 Rz))&&(a3 fe 8927753 2523362 dm dk 0x9628a1862 10 Sa)))&&((((a3 gv 4294967817 9663676740 gp 2080 2210 7 Sb)&&(a3 ds ol L5 gp 0 0 6 Sc))&&(a3 ib 70657 80 255 0 0 4 Sd))&&(a3 ip 38663114752 aa3 gp 32 33 6 Se)))=true:=by decide +kernel
lemma n9:(((((((a3 ex 38654728704 9663840576 em ln 0x23861 8 Sf)&&(a3 wh 4259848 2129936 511 0 0 3 Sl))&&(a3 fc 36507236873 9663840482 dm ew 0x259a28e1862 10 Sg))&&(a3 wy 79777792 823525376 em dn 0x238e38e1 8 Sh))&&((((a3 sr 21479030784 1075052544 511 0 0 3 Si)&&(a3 ag0 4280329 3440660 em dk 0x8e48e38e1 8 Sj))&&(a3 ep wf ad2 di eo 0x8618a2 7 Sk))&&(a3 gh wl zw fs dq 0x9a49659659628e3861 10 Sm)))&&((((a3 ef yx ae4 255 0 0 3 Sn)&&(a3 io 38721835008 1627521024 gp 32 33 5 So))&&(a3 104025 71177 32848 su ln 0x228a2 7 Hy))&&(a3 mz zu zx di eb 0x8228e38e38e3861 8 Lo)))&&((((a3 mz zu zx di er 0x228e38e38e3861 8 Lp)&&(a3 pk 23694147584 ae0 su 0 0 4 Ey))&&(a3 fp 23627040256 8593080704 di 2080 2209 7 Ez))&&(a3 1625 1545 80 255 0 0 3 Fa)))=true:=by decide +kernel
lemma o2:(((((((a3 208050 76800 131250 gp 32 32 4 Fb)&&(a3 xj 4265472 421822528 di 2080 2144 6 Fc))&&(a3 lv yy zg dm ew 0x23965924862 9 Fd))&&(a3 dj et eu cq af7 af6 11 Fe))&&((((a3 gh wl zw fs ea 0x824924924862 9 Ld)&&(a3 gh wl zw fs ew 0x24924924862 9 Le))&&(a3 fe 8927753 2523362 dm aa7 aa6 9 Ff))&&(a3 nz 55914348544 806486016 iy eo 0x8a28a0 7 Fg)))&&((((a3 fo se tk cu dk 0x9218a28a2 9 Fh)&&(a3 gf 67129353 154435588 di 32 32 7 Fi))&&(a3 cz dl dr cq dk 0x9258a38e0 10 Fj))&&(a3 aa0 12668416 3309824 di 32 32 7 Fk)))&&((((a3 ac6 67110408 436208022 iy 32 34 7 Fl)&&(a3 ab7 13184000 838992000 di 0 0 6 Fm))&&(a3 cz dl dr cq eo 0x8e28a3 10 Fn))&&(a3 fg ol zh di 32 32 7 Fo)))=true:=by decide +kernel
lemma o4:(((((((a3 uf 23689430016 ae1 gp 32 32 5 Fp)&&(a3 cz dl dr cq eo 0x9228a3 10 Fq))&&(a3 cz dl dr cq 32 33 10 Fr))&&(a3 cz dl dr cq 32 33 10 Fs))&&((((a3 cz dl dr cq 32 33 10 Ft)&&(a3 ny 55847243776 aa3 iy 2080 2144 6 Fu))&&(a3 gg yq vg di 32 32 6 Fv))&&(a3 ld 80309248 ab8 cu ea 0x8e48618a28a0 8 Fw)))&&((((a3 ym 21542028800 8992620800 di 2080 2145 6 Fx)&&(a3 fo se tk cu dn 0x218618e3 8 Lq))&&(a3 fo se tk cu ln 0x218e3 8 Lr))&&(a3 cz dl dr cq ew 0x249658618a2 10 Fy)))&&((((a3 cz dl dr cq 32 33 10 Fz)&&(a3 cz dl dr cq 32 33 10 Ga))&&(a3 ad6 67109888 318767552 4095 32 32 5 Gb))&&(a3 xz 55847239680 1179648 16383 32 32 5 Gc)))=true:=by decide +kernel
lemma o6:(((((((a3 cz dl dr cq er 0x25965924921862 10 Gd)&&(a3 dz od o0 cu 32 32 9 Ge))&&(a3 249660 85512 164148 em 32 32 8 Gf))&&(a3 dz od o0 cu 32 32 9 Gg))&&((((a3 gg yq vg di 2080 2144 7 Gh)&&(a3 ld 80309248 ab8 cu ea 0x9249218628a2 9 Gi))&&(a3 oa 67192328 402686228 em eo 0x8e28e1 8 Gj))&&(a3 dz od o0 cu 32 32 9 Gk)))&&((((a3 dz od o0 cu dk 0x8e49248a2 9 Gl)&&(a3 cz dl dr cq 32 32 10 Gm))&&(a3 vd 4719616 1048982 su 0 0 3 Gn))&&(a3 fg ol zh di 2080 2208 6 Go)))&&((((a3 jk yz L3 cu ew 0x219218a28a0 8 Ls)&&(a3 jk yz L3 cu dn 0x218a28a0 8 Lt))&&(a3 sp 23627039745 1075053014 cu dk 0x9228a28a2 9 Gp))&&(a3 cz dl dr cq dq 0x8249239249259618a2 10 Kv)))=true:=by decide +kernel
lemma p0:(((((((a3 cz dl dr cq er 0x249239259618a2 10 Kw)&&(a3 cz dl dr cq 2080 2080 10 Gq))&&(a3 cz dl dr cq 32 32 10 Gr))&&(a3 cz dl dr cq 32 32 10 Gs))&&((((a3 cz dl dr cq ea 0x9249258628a2 10 Gt)&&(a3 cz dl dr cq ei wx 10 Ko))&&(a3 cz dl dr cq ez ah0 10 Kp))&&(a3 ag5 73225 163952 di ea 0x8e38e38e3861 8 Gu)))&&((((a3 15179385 12656137 2523248 cu dk 0x8e48618a0 9 Gv)&&(a3 rg 67196425 ad3 dm dn 0x249228a0 9 Gw))&&(a3 dj et eu cq 2080 2080 10 Gx))&&(a3 gx 71304712 ad4 di ln 0x238e1 8 Li)))&&((((a3 gx 71304712 ad4 di dn 0x248e3861 8 Lj)&&(a3 yv 21546225665 1360265236 fs dn 0x24921860 9 Gy))&&(a3 dj et eu cq 32 32 10 Gz))&&(a3 pt 8939520 1180070 di 32 32 7 Ha)))=true:=by decide +kernel
lemma p3:(((((((a3 ii wg uz cu jb ra 9 Lk)&&(a3 ep wf ad2 di dk 0x8e38e3861 8 Hd))&&(a3 ii wg uz cu jb ra 9 Me))&&(a3 ii wg uz cu er 0x238e4924924862 9 Mf))&&((((a3 lv yy zg dm ln 0x228e0 8 Hb)&&(a3 dj et eu cq dk 0x9658628e0 10 Hc))&&(a3 fq 21541946889 10083107156 cu dk 0x8e49228a0 9 He))&&(a3 dj et eu cq dk 0x9658e38e0 10 Hf)))&&((((a3 fv 8940040 3309990 cu jb 0x208a38e49249218a2 9 Lf)&&(a3 fv 8940040 3309990 cu er 0x238e49249218a2 9 Lg))&&(a3 dj et eu cq 32 32 10 Hg))&&(a3 dj et eu cq 32 33 10 Hh)))&&((((a3 rg 67196425 ad3 dm 32 32 9 Hi)&&(a3 dj et eu cq 32 32 10 Hj))&&(a3 dj et eu cq 32 32 10 Hk))&&(a3 yr 23627039744 1048982 em 32 32 4 Hl)))=true:=by decide +kernel
lemma p4:(((((((a3 jj yu L7 dm eo 0x8228a2 8 Lm)&&(a3 jj yu L7 dm ez ah2 8 Ln))&&(a3 dj et eu cq dq 0x9649249249218a28a2 10 Hm))&&(a3 b4 dy eg co fj zi 14 Hn))&&((((a3 3461965 21001 3440964 di 32 32 8 Ho)&&(a3 ir 537097 2392258 em 32 32 8 Hp))&&(a3 eh rz sl df dn aa8 11 Hq))&&(a3 eh rz sl df dk 0x9249228a3 11 Hr)))&&((((a3 fy sk ti cu dq 0x8238e4924924921862 9 Ll)&&(a3 fy sk ti cu dk 0x8628e4922 9 Mg))&&(a3 fy sk ti cu eb 0x8e3924924924862 9 Mh))&&(a3 eh rz sl df eo 0x8e18a3 11 Hs)))&&((((a3 eh rz sl df dn 0x268e18a3 11 Ht)&&(a3 aa5 67194376 939688244 cu ea 0x9249218a28a2 9 Hu))&&(a3 eh rz sl df fj zk 11 Hv))&&(a3 pb 79777280 942833920 dm dk 0x8a28a28a2 9 Hw)))=true:=by decide +kernel
lemma p5:(((((((a3 xg 71919104 439386496 dm ew 0x239249218a0 9 Hx)&&(a3 gz 80309760 ab5 cq ea 0x8a6924861862 11 Kx))&&(a3 gz 80309760 ab5 cq ez ag9 11 Ky))&&(a3 mz zu zx di ea 0x9639249248a1 9 Hz))&&((((a3 aa4 79777801 959873076 cr 32 32 11 Ia)&&(a3 nv 79777793 823525428 cu er 0x249249249228a0 9 Ib))&&(a3 af3 67633153 51642822 af8 2080 2145 6 Ic))&&(a3 ad8 71304193 286523732 iy eo 0x8a1861 6 Id)))&&((((a3 fx 71828481 rj mo eb 0x924924924924922 9 Kr)&&(a3 fx 71828481 rj mo eb 0x8a2924924924922 9 Ks))&&(a3 fa pc oc ej eb 0x7e49249218628a2 8 Lh))&&(a3 fa pc oc ej dn 0x238e4862 8 Mb)))&&((((a3 fa pc oc ej eo 0x823862 8 Mj)&&(a3 fa pc oc ej dk 0x9218628a2 8 Mk))&&(a3 dg el ed cr 2080 2145 10 Jo))&&(a3 dg el ed cr 32 33 10 Jp)))=true:=by decide +kernel
lemma p6:(((((((a3 dg el ed cr 32 33 10 Jq)&&(a3 dg el ed cr 32 33 10 Jr))&&(a3 dg el ed cr 32 33 10 Js))&&(a3 dg el ed cr 32 33 10 Jt))&&((((a3 dw kt ik cu eb 0x8239248618a28a2 8 Lc)&&(a3 dw kt ik cu ln 0x218e2 8 Ma))&&(a3 dw kt ik cu eo 0x8e3861 8 Mi))&&(a3 dw kt ik cu eo 0x861862 8 Ml)))&&((((a3 dw kt ik cu dn aa8 8 Mm)&&(a3 dg el ed cr ea 0x9249659618a2 10 Ju))&&(a3 s8 71389185 ae3 em ln 0x21861 7 Ji))&&(a3 dw kt ik cu dk 0x863924922 9 Kz)))&&((((a3 dw kt ik cu dq 0x8e3924924924924862 9 La)&&(a3 dg el ed cr 2080 2080 10 Jv))&&(a3 dg el ed cr 2080 2080 10 Jw))&&(a3 dg el ed cr 32 33 10 Jx)))=true:=by decide +kernel
lemma n5:(((((((a3 dg el ed cr 32 33 10 Jy)&&(a3 dg el ed cr 32 32 10 Jz))&&(a3 dg el ed cr wq wp 10 Kn))&&(a3 dg el ed cr dn 0x248a48a2 10 Lw))&&((((a3 dg el ed cr ei ww 10 Lx)&&(a3 b4 dy eg co dt vt 14 Ie))&&(a3 ri 71303169 ae3 su 32 34 7 If))&&(a3 yl 21546141184 8995733760 em eo 0x8e38e3 8 Ig)))&&((((a3 ue 21546141192 8995733780 fs dn 0x25961862 10 Ih)&&(a3 ad5 67109889 318767574 af8 32 32 8 Ii))&&(a3 fa pc oc ej 32 32 9 Ij))&&(a3 ad1 4720128 438304896 gp 32 33 5 Ik)))&&((((a3 ob 4720136 438304914 di 32 33 7 Il)&&(a3 L8 6509559809 1124073926 iy 32 32 6 Im))&&(a3 ad9 4719616 319029440 su 0 0 4 In))&&(a3 xe 8915465 723779810 ej eo 0x922861 9 Io)))=true:=by decide +kernel
lemma n6:(((((((a3 ec jd ij dd dn 0x278a28e3 12 Ip)&&(a3 ec jd ij dd dn aa9 12 Iq))&&(a3 ff 67633673 187957702 mo dn 0x238e28a2 10 Ir))&&(a3 ec jd ij dd 32 33 12 Is))&&((((a3 ec jd ij dd 32 33 12 It)&&(a3 ac5 wf 456393152 0x3ffffffffffff 32 32 9 Iu))&&(a3 ec jd ij dd dq 0x9269e79e78e49628a2 12 Iv))&&(a3 ec jd ij dd ek tv 12 Iw)))&&((((a3 ad0 79369 453017810 cu 32 32 10 Ix)&&(a3 rq 87561 33108 di eo 0x8618a2 7 Iy))&&(a3 fh ss tj cu dq 0x8638e39249249218a2 9 Lb))&&(a3 fh ss tj cu dq 0x8238e39249249218a2 9 Mc)))&&((((a3 fh ss tj cu eb 0x8e39249249218a2 9 Md)&&(a3 xf 71829001 456393174 ab0 32 32 10 Iz))&&(a3 yp 23689430017 1392509398 ej dn aa9 8 Ja))&&(a3 b4 dy eg co fj zj 14 Jb)))=true:=by decide +kernel
lemma n7:(((((((a3 b4 dy eg co er 0x229e3924924965 14 Jc)&&(a3 ac8 4720128 455344320 iy 0 0 5 Jd))&&(a3 xi 4797952 455377088 cu dn 0x238a3860 8 Je))&&(a3 xh 71390720 422871360 cu dn 0x218a28e3 8 Jf))&&((((a3 o5 71923200 ac9 df dk 0x8a5961862 10 Kt)&&(a3 o5 71923200 ac9 df eb 0x9259659658618a2 10 Ku))&&(a3 ev mv lf dh 2080 2145 11 Jg))&&(a3 ev mv lf dh 2080 2146 11 Jh)))&&((((a3 mj 71922689 rj df dq 0x9249249249228a28a2 10 Jj)&&(a3 ev mv lf dh dn 0x238e38e0 11 Jk))&&(a3 mj 71922689 rj df 32 32 10 Jl))&&(a3 ev mv lf dh ew 0x248e58a2920 11 Jm)))&&((((a3 ev mv lf dh 2080 2145 11 Jn)&&(a3 ev mv lf dh ez ah1 11 Ka))&&(a3 b4 dy eg co dt vs 14 Kb))&&(a3 b4 dy eg co ea 0x9a68e3924965 14 Kc)))=true:=by decide +kernel
lemma r0:(((((a3 yf 36507232776 9294741666 mq ln 0x21860 8 Kd)&&((a3 dv ga fk cr dk 0x9658618e0 10 Ke)&&(a3 dv ga fk cr 2080 2145 10 Kf)))&&((((a3 dv ga fk cr dk 0x9618618e0 10 Kg)&&(a3 dv ga fk cr 2080 2145 10 Kh))&&(a3 dv ga fk cr 32 33 10 Ki))&&(a3 dv ga fk cr 32 33 10 Kj)))&&((((a3 dv ga fk cr 32 33 10 Kk)&&(a3 dv ga fk cr kz zn 10 Kq))&&(a3 dv ga fk cr kz zo 10 Ly))&&(a3 dv ga fk cr ab2 ab1 10 Lz)))&&((((a3 ro 13188608 2523328 mq dk 0x821861860 8 Lu)&&(a3 ro 13188608 2523328 mq dn 0x21861860 8 Lv))&&(a3 xv 55914348552 9532768308 df ew 0x248a38e38e0 9 Kl))&&(a3 b4 dy eg co da mw 14 Km)))=true:=by decide +kernel
lemma q1M:(!u4 co er 0x229e3924924965 14 (j2 b4 dy Jc ay))=true:=by decide +kernel
lemma T4:a6 py 72704 131136 255 0 0 4 [] Tg az=true:=by decide +kernel
lemma s0:X py az 4:=d4 (H (H n8)) a5 T4
lemma s1:X es ay 4:=U (H (H (H c0))) s0
lemma i4:X L0 bd 4:=U (F (H (H c0))) s1
lemma q2n:a6 ef yx ae4 255 0 0 4 [] Th ay=true:=by decide +kernel
lemma u6:X ef ay 4:=d4 (F (H n8)) a5 q2n
lemma Tm:X tq bd 4:=U (I (H (H c0))) u6
lemma q2o:a6 uk 83464 33044 gp 2080 2210 7 [] Ti br=true:=by decide +kernel
lemma T5:X uk br 7:=d4 (I (H n8)) (E (a4 (G (H (H c0))) i4) (E (a4 (G (H (H c0))) Tm) a5)) q2o
lemma q2s:X wc bo 7:=U (H (F (H c0))) T5
lemma q2p:a6 du 67109888 ae1 255 0 0 4 [] Tj ay=true:=by decide +kernel
lemma i5:X du ay 4:=d4 (G (H n8)) a5 q2p
lemma q2q:a6 fm 71827456 ae0 511 0 0 4 [] Tk ay=true:=by decide +kernel
lemma t4:X fm ay 4:=d4 (H (F n8)) a5 q2q
lemma q2r:a6 dx 71828480 vg gp 2080 2145 6 [] Tl ay=true:=by decide +kernel
lemma n1:X dx ay 6:=d4 (F (F n8)) (E i5 (E t4 a5)) q2r
lemma v9:X dp az 6:=U (F (F (H c0))) n1
lemma Sp:X jf bc 6:=U (I (F (H c0))) v9
lemma q1N:a6 1365 1025 340 255 0 0 4 [] Rv az=true:=by decide +kernel
lemma w3:X 1365 az 4:=d4 (I (F n8)) a5 q1N
lemma K8:X ta bc 4:=U (G (F (H c0))) w3
lemma Sq:X fr bc 4:=U (H (I (H c0))) s1
lemma q1O:a6 lw 12648456 2261040 gp 0 0 5 [] Rw V=true:=by decide +kernel
lemma w4:a7 lw 5:=n2 (G (F n8)) a5 q1O
lemma n0:a7 dx 5:=a9 (U (F (I (H c0))) (a1 w4))
lemma l5:a7 dp 5:=a9 (U (I (I (H c0))) (a1 n0))
lemma t0:a7 ey 5:=a9 (U (G (I (H c0))) (a1 l5))
lemma S2:a7 sn 5:=a9 (U (H (G (H c0))) (a1 t0))
lemma q1P:a6 fd 21541946888 8992588052 em eo 0x8a38e1 8 [] Rx bh=true:=by decide +kernel
lemma C8:X fd bh 8:=d4 (H (I n8)) (E (a4 (F (G (H c0))) Sp) (E (a4 (F (G (H c0))) K8) (E (a4 (F (G (H c0))) Sq) (E (Y 3055 S2) a5)))) q1P
lemma q27:X rr bo 8:=U (I (G (H c0))) C8
lemma Sr:X tf bo 8:=U (G (G (H c0))) C8
lemma K9:a7 so 5:=a9 (U (H (H (F c0))) (a1 n0))
lemma q1Q:a6 ds ol L5 gp 0 0 5 [] Ry V=true:=by decide +kernel
lemma w5:a7 ds 5:=n2 (F (I n8)) a5 q1Q
lemma C9:a7 mf 5:=a9 (U (F (H (F c0))) (a1 w5))
lemma y2:a7 tu 5:=a9 (U (I (H (F c0))) (a1 w5))
lemma Ca:a7 ag1 5:=a9 (U (G (H (F c0))) (a1 y2))
lemma Ss:a7 wi 5:=a9 (U (H (F (F c0))) (a1 n0))
lemma q1R:a6 my 4720137 2359506 em eo 0x861861 7 [] Rz V=true:=by decide +kernel
lemma v6:a7 my 7:=n2 (I (I n8)) (E K9 (E C9 (E Ca (E Ss a5)))) q1R
lemma m6:a7 fl 7:=a9 (U (F (F (F c0))) (a1 v6))
lemma D0:a7 sv 7:=a9 (U (I (F (F c0))) (a1 m6))
lemma Cb:a7 aa2 7:=a9 (U (G (F (F c0))) (a1 D0))
lemma Su:X 145600 aN 4:=U (H (I (F c0))) t4
lemma q1S:a6 fe 8927753 2523362 dm dk 0x9628a1862 10 [] Sa bo=true:=by decide +kernel
lemma G2:X fe bo 10:=d4 (G (I n8)) (E q2s (E q27 (E Sr (E (Y 2043 Cb) (E (Y 2043 D0) (E (a4 (F (I (F c0))) Su) a5)))))) q1S
lemma q28:X gr ca 10:=U (I (I (F c0))) G2
lemma q29:Z b4 ca 14 ca:=g4 g0 g5 (G (I (F c0))) q28
lemma L1:X pn ay 4:=U (H (G (F c0))) t4
lemma L2:X pm ay 4:=U (F (G (F c0))) i5
lemma q1T:a6 gv 4294967817 9663676740 gp 2080 2210 7 [] Sb bj=true:=by decide +kernel
lemma Cc:X gv bj 7:=d4 (H (G n8)) (E (a4 (I (G (F c0))) L1) (E (a4 (I (G (F c0))) L2) a5)) q1T
lemma Sv:X zf bp 7:=U (G (G (F c0))) Cc
lemma q1U:a6 ds ol L5 gp 0 0 6 [] Sc ay=true:=by decide +kernel
lemma t1:X ds ay 6:=d4 (F (G n8)) a5 q1U
lemma A9:X rm az 6:=U (H (H (I c0))) t1
lemma D1:X ku aN 6:=U (F (H (I c0))) A9
lemma Cd:X lu ay 6:=U (I (H (I c0))) D1
lemma q1V:a6 ib 70657 80 255 0 0 4 [] Sd az=true:=by decide +kernel
lemma l6:X ib az 4:=d4 (I (G n8)) a5 q1V
lemma G3:X oe ay 4:=U (G (H (I c0))) l6
lemma q1W:a6 ip 38663114752 aa3 gp 32 33 6 [] Se bj=true:=by decide +kernel
lemma Ce:X ip bj 6:=d4 (G (G n8)) (E (a4 (I (G (F c0))) G3) a5) q1W
lemma q2a:X pg bj 6:=U (H (F (I c0))) Ce
lemma q1X:a6 ex 38654728704 9663840576 em ln 0x23861 8 [] Sf bj=true:=by decide +kernel
lemma D2:X ex bj 8:=d4 (H (H n9)) (E (a4 (I (G (F c0))) Cd) (E q2a (E (a4 (I (G (F c0))) L2) a5))) q1X
lemma Cf:X og bp 8:=U (F (F (I c0))) D2
lemma Sw:X gu bp 8:=U (I (F (I c0))) D2
lemma Cg:X tn bk 6:=U (G (F (I c0))) D1
lemma q2b:X 37581107235 bf 6:=U (H (I (I c0))) Cg
lemma Sx:a7 yg 7:=a9 (U (F (I (I c0))) (a1 m6))
lemma q23:a6 wh 4259848 2129936 511 0 0 3 [] Sl V=true:=by decide +kernel
lemma S9:a7 wh 3:=n2 (F (H n9)) a5 q23
lemma Q0:a7 zt 3:=a9 (U (I (I (I c0))) (a1 S9))
lemma Ru:a7 3185 3:=a9 (U (G (I (I c0))) (a1 Q0))
lemma zS:a7 45097156650 3:=a9 (U (H (G (I c0))) (a1 Ru))
lemma zT:X 36507363456 be 4:=U (F (G (I c0))) l6
lemma q1Y:a6 fc 36507236873 9663840482 dm ew 0x259a28e1862 10 [] Sg bp=true:=by decide +kernel
lemma Ch:X fc bp 10:=d4 (I (H n9)) (E Sv (E Cf (E Sw (E (a4 (I (G (I c0))) q2b) (E (Y 3935 Sx) (E (Y 3935 zS) (E (a4 (G (G (I c0))) zT) a5))))))) q1Y
lemma q2c:Z b4 bp 14 bp:=g4 g0 g5 (H (H (G c0))) Ch
lemma Sy:X gw bg 6:=U (F (H (G c0))) A9
lemma Ci:X rp bg 4:=U (I (H (G c0))) l6
lemma S3:X wk bg 4:=U (G (H (G c0))) l6
lemma Sz:X il bg 4:=U (H (F (G c0))) s0
lemma S4:X li aF 4:=U (F (F (G c0))) w3
lemma q1Z:a6 wy 79777792 823525376 em dn 0x238e38e1 8 [] Sh bn=true:=by decide +kernel
lemma Ta:X wy bn 8:=d4 (G (H n9)) (E (a4 (I (F (G c0))) Sy) (E (a4 (I (F (G c0))) Ci) (E (a4 (I (F (G c0))) S3) (E (a4 (I (F (G c0))) Sz) (E (a4 (G (F (G c0))) S4) a5))))) q1Z
lemma q2d:X 14110773 bn 8:=U (H (I (G c0))) Ta
lemma D3:X nd aF 6:=U (F (I (G c0))) t1
lemma L4:X we aF 4:=U (I (I (G c0))) i5
lemma S5:X zr aF 4:=U (G (I (G c0))) w3
lemma L6:X mi aF 4:=U (H (G (G c0))) l6
lemma q20:a6 sr 21479030784 1075052544 511 0 0 3 [] Si bn=true:=by decide +kernel
lemma Cj:X sr bn 3:=d4 (H (F n9)) a5 q20
lemma q2e:X 7454720 bn 3:=U (F (G (G c0))) Cj
lemma S8:X sd aF 4:=U (I (G (G c0))) t4
lemma q21:a6 ag0 4280329 3440660 em dk 0x8e48e38e1 8 [] Sj bn=true:=by decide +kernel
lemma Tb:X ag0 bn 8:=d4 (F (F n9)) (E (a4 (G (F (G c0))) D3) (E (a4 (G (F (G c0))) L4) (E (a4 (G (F (G c0))) S5) (E (a4 (G (F (G c0))) L6) (E q2e (E (a4 (G (F (G c0))) S8) a5)))))) q21
lemma Ck:X td bg 6:=U (G (G (G c0))) Cg
lemma M0:X s5 aN 4:=U (H (H (H c5))) i5
lemma Cl:X je aF 4:=U (F (H (H c5))) M0
lemma q2f:X du aF 4:=U (I (H (H c5))) i5
lemma S6:a7 lg 5:=a9 (U (G (H (H c5))) (a1 n0))
lemma q22:a6 ep wf ad2 di eo 0x8618a2 7 [] Sk aF=true:=by decide +kernel
lemma w6:X ep aF 7:=d4 (I (F n9)) (E Cl (E q2f (E (Y 3071 S6) (E (Y 3071 n0) a5)))) q22
lemma S7:X wj aF 7:=U (H (F (H c5))) w6
set_option maxHeartbeats 0 in
lemma q24:a6 gh wl zw fs dq 0x9a49659659628e3861 10 [] Sm bn=true:=by decide +kernel
lemma Cm:X gh bn 10:=d4 (G (F n9)) (E q2d (E Tb (E (a4 (I (F (G c0))) Ck) (E (a4 (G (F (G c0))) D3) (E (a4 (G (F (G c0))) S7) (E (a4 (G (F (G c0))) S5) (E (a4 (G (F (G c0))) L4) (E (a4 (I (F (G c0))) Ci) (E (a4 (G (F (G c0))) S8) (E (a4 (I (F (G c0))) S3) (E (Y 3063 w4) (E (Y 3063 S9) a5)))))))))))) q24
lemma q2g:X si cj 10:=U (F (F (H c5))) Cm
lemma q2h:Z b4 cj 14 cj:=g4 g0 g5 (I (F (H c5))) q2g
lemma q2i:X gr bj 10:=U (G (F (H c5))) Ch
lemma q2j:Z b4 bj 14 bj:=g4 g0 g5 (H (I (H c5))) q2i
lemma T0:X mf aF 6:=U (F (I (H c5))) t1
lemma T1:X L0 aF 4:=U (I (I (H c5))) l6
lemma T2:X ag7 aF 4:=U (G (I (H c5))) s0
lemma Cn:X ag2 aF 4:=U (H (G (H c5))) u6
lemma T3:X 1625 aF 4:=U (F (G (H c5))) s1
lemma G4:X ib aF 4:=U (I (G (H c5))) l6
lemma q25:a6 ef yx ae4 255 0 0 3 [] Sn V=true:=by decide +kernel
lemma Tc:a7 ef 3:=n2 (H (I n9)) a5 q25
lemma q2k:a7 sj 3:=a9 (U (G (G (H c5))) (a1 Tc))
lemma q26:a6 io 38721835008 1627521024 gp 32 33 5 [] So ay=true:=by decide +kernel
lemma B0:X io ay 5:=d4 (F (I n9)) (E (Y 3839 q2k) a5) q26
lemma B1:X sc aF 5:=U (H (H (F c5))) B0
lemma dX:a6 104025 71177 32848 su ln 0x228a2 7 [] Hy bL=true:=by decide +kernel
lemma Pm:X 104025 bL 7:=d4 (I (I n9)) (E (a4 (F (H (F c5))) T1) (E (a4 (F (H (F c5))) T3) (E (a4 (F (H (F c5))) G4) a5))) dX
lemma hY:a6 mz zu zx di eb 0x8228e38e38e3861 8 [] Lo bL=true:=by decide +kernel
lemma q1f:Z mz bL 8 []:=b9 (G (I n9)) (E (a4 (F (H (F c5))) D3) (E (a4 (F (H (F c5))) T0) (E (a4 (F (H (F c5))) T1) (E (a4 (F (H (F c5))) T2) (E (a4 (F (H (F c5))) Cn) (E (a4 (F (H (F c5))) T3) (E (a4 (F (H (F c5))) G4) (E (a4 (F (H (F c5))) L6) (E (a4 (F (H (F c5))) B1) (E Pm a5)))))))))) hY
lemma hZ:a6 mz zu zx di er 0x228e38e38e3861 8 [4032] Lp aF=true:=by decide +kernel
lemma q1g:Z mz aF 8 [4032]:=b9 (H (G n9)) (E D3 (E T0 (E T1 (E T2 (E Cn (E T3 (E G4 (E L6 (E B1 a5))))))))) hZ
lemma q1h:Z mz aF 8 []:=c9 4032 (I (H (F c5))) q1f (c8 (G (H (F c5))) q1g)
lemma Td:X mz aF 8:=k6 q1h
lemma Te:X yn aF 8:=U (H (F (F c5))) Td
lemma q2l:X fd bs 8:=U (F (F (F c5))) D2
lemma Tf:X ds bs 6:=U (I (F (F c5))) Ce
lemma q2m:X 30072112896 aF 5:=U (G (F (F c5))) B1
lemma aV:a6 pk 23694147584 ae0 su 0 0 4 [] Ey V=true:=by decide +kernel
lemma P2:a7 pk 4:=n2 (F (G n9)) a5 aV
lemma jC:a7 27924104832 4:=a9 (U (H (I (F c5))) (a1 P2))
lemma aW:a6 fp 23627040256 8593080704 di 2080 2209 7 [] Ez aF=true:=by decide +kernel
lemma x6:X fp aF 7:=d4 (I (G n9)) (E q2m (E (Y 3071 jC) a5)) aW
lemma Mq:X yj aF 7:=U (F (I (F c5))) x6
lemma jD:X es bf 4:=U (I (I (F c5))) l6
lemma I5:X fr aF 4:=U (G (I (F c5))) u6
lemma aX:a6 1625 1545 80 255 0 0 3 [] Fa V=true:=by decide +kernel
lemma jE:a7 1625 3:=n2 (G (G n9)) a5 aX
lemma jF:a7 208000 3:=a9 (U (H (G (F c5))) (a1 jE))
lemma aY:a6 208050 76800 131250 gp 32 32 4 [] Fb V=true:=by decide +kernel
lemma Mr:a7 208050 4:=n2 (H (H o2)) (E jF a5) aY
lemma Y6:a7 xl 4:=a9 (U (F (G (F c5))) (a1 Mr))
lemma aZ:a6 xj 4265472 421822528 di 2080 2144 6 [] Fc aF=true:=by decide +kernel
lemma Ms:X xj aF 6:=d4 (F (H o2)) (E B1 (E (Y 3071 Y6) a5)) aZ
lemma jG:X 26843648000 bs 3:=U (I (G (F c5))) Cj
lemma jH:X 26843547200 bs 3:=U (G (G (F c5))) Cj
lemma zG:X pe aN 5:=U (H (H (I c5))) B1
lemma zH:X 26843649600 aF 5:=U (F (H (I c5))) zG
set_option maxHeartbeats 0 in
lemma bA:a6 lv yy zg dm ew 0x23965924862 9 [] Fd bs=true:=by decide +kernel
lemma jI:X lv bs 9:=d4 (I (H o2)) (E Tf (E (a4 (I (H (I c5))) Mq) (E (a4 (G (H (I c5))) jD) (E (a4 (I (H (I c5))) I5) (E jG (E jH (E (a4 (I (H (I c5))) zH) a5))))))) bA
lemma Mt:X ph aF 6:=U (H (F (I c5))) t1
lemma jJ:X iq bf 6:=U (F (F (I c5))) t1
lemma Mu:X oi bf 7:=U (I (F (I c5))) w6
lemma Mv:X yo bf 4:=U (G (F (I c5))) i5
lemma jK:X 18253680657 bf 4:=U (H (I (I c5))) s0
lemma jL:X 18538823697 bf 4:=U (F (I (I c5))) w3
lemma jM:a7 25769902104 3:=a9 (U (I (I (I c5))) (a1 S9))
lemma zI:X 26843547225 aF 6:=U (G (I (I c5))) D1
lemma zJ:X 25769805336 bf 4:=U (H (G (I c5))) s0
set_option maxHeartbeats 0 in
lemma bB:a6 dj et eu cq af7 af6 11 [] Fe bs=true:=by decide +kernel
lemma jN:X dj bs 11:=d4 (G (H o2)) (E (a4 (I (H (I c5))) Te) (E q2l (E jI (E (a4 (I (H (I c5))) Mt) (E (a4 (G (H (I c5))) jJ) (E (a4 (G (H (I c5))) Mu) (E (a4 (G (H (I c5))) Mv) (E (a4 (G (H (I c5))) jK) (E (a4 (G (H (I c5))) jL) (E (a4 (I (H (I c5))) I5) (E (Y 3039 l5) (E (Y 3039 jM) (E (a4 (I (H (I c5))) zI) (E (a4 (G (H (I c5))) zJ) a5)))))))))))))) bB
lemma jO:Z b4 bs 14 bs:=g4 g0 g5 (F (G (I c5))) jN
lemma jP:X gr cf 10:=U (I (G (I c5))) G2
lemma jQ:Z b4 cf 14 cf:=g4 g0 g5 (G (G (I c5))) jP
lemma hC:a6 gh wl zw fs ea 0x824924924862 9 [] Ld bn=true:=by decide +kernel
lemma qu:Z gh bn 9 []:=b9 (H (F o2)) (E (a4 (G (F (G c0))) D3) (E (a4 (G (F (G c0))) S7) (E (a4 (G (F (G c0))) T2) (E (a4 (G (F (G c0))) S8) (E (a4 (G (F (G c0))) L4) (E (a4 (G (F (G c0))) L6) (E (a4 (G (F (G c0))) S5) (E Tb a5)))))))) hC
set_option maxHeartbeats 0 in
lemma hE:a6 gh wl zw fs ew 0x24924924862 9 [db] Le aF=true:=by decide +kernel
lemma qv:Z gh aF 9 [db]:=b9 (F (F o2)) (E D3 (E S7 (E T2 (E S8 (E L4 (E L6 (E S5 a5))))))) hE
lemma qw:Z gh aF 9 []:=c9 db (H (H (G c5))) qu (c8 (F (H (G c5))) qv)
lemma I6:X gh aF 9:=k6 qw
lemma jR:X 40349358437 bf 9:=U (I (H (G c5))) I6
lemma jS:X si bf 9:=U (G (H (G c5))) I6
lemma jT:X 47994374956 bf 9:=U (H (F (G c5))) I6
lemma jU:X 47256357676 bf 9:=U (F (F (G c5))) I6
lemma P3:a7 rr 7:=a9 (U (I (F (G c5))) (a1 m6))
lemma Mw:a7 9320675 7:=a9 (U (G (F (G c5))) (a1 m6))
lemma Mx:a7 tf 7:=a9 (U (H (I (G c5))) (a1 D0))
lemma u5:a7 gc 7:=a9 (U (F (I (G c5))) (a1 D0))
lemma I7:a7 po 7:=a9 (U (I (I (G c5))) (a1 v6))
lemma I8:a7 ir 7:=a9 (U (G (I (G c5))) (a1 v6))
lemma jV:a7 10915881 5:=a9 (U (H (G (G c5))) (a1 w4))
lemma My:a7 uq 5:=a9 (U (F (G (G c5))) (a1 l5))
lemma x7:a7 rc 5:=a9 (U (I (G (G c5))) (a1 l5))
lemma Rs:a7 10918464 5:=a9 (U (G (G (G c5))) (a1 l5))
lemma S0:a7 tp 5:=a9 (U (H (H (H e3))) (a1 t0))
lemma zR:a7 145635 5:=a9 (U (F (H (H e3))) (a1 l5))
lemma C7:a7 ru 5:=a9 (U (I (H (H e3))) (a1 w4))
lemma bC:a6 fe 8927753 2523362 dm aa7 aa6 9 [] Ff V=true:=by decide +kernel
lemma B9:a7 fe 9:=n2 (I (F o2)) (E Cb (E P3 (E Mw (E D0 (E Mx (E u5 (E I7 (E I8 (E jV (E My (E x7 (E K9 (E Rs (E S0 (E zR (E C7 a5)))))))))))))))) bC
lemma Y7:a7 fc 9:=a9 (U (G (H (H e3))) (a1 B9))
lemma jW:X 47982840576 ay 6:=U (H (F (H e3))) t1
lemma I9:X s7 ay 6:=U (F (F (H e3))) t1
lemma E7:X gw ay 6:=U (I (F (H e3))) A9
lemma jX:X 39268122624 ay 4:=U (G (F (H e3))) u6
lemma bD:a6 nz 55914348544 806486016 iy eo 0x8a28a0 7 [] Fg ay=true:=by decide +kernel
lemma Mz:X nz ay 7:=d4 (G (F o2)) (E E7 (E G3 (E jX (E u6 a5)))) bD
lemma jY:X 56707206400 ay 7:=U (H (I (H e3))) Mz
lemma Na:X 183040 ay 4:=U (F (I (H e3))) t4
lemma bE:a6 fo se tk cu dk 0x9218a28a2 9 [] Fh ay=true:=by decide +kernel
lemma Y8:X fo ay 9:=d4 (H (I o2)) (E Cd (E jW (E I9 (E t1 (E jY (E Na a5)))))) bE
lemma jZ:X fz bd 9:=U (I (I (H e3))) Y8
lemma kA:X 44023585344 bd 6:=U (G (I (H e3))) n1
lemma kB:X gy bd 6:=U (H (G (H e3))) n1
lemma P4:X oj ay 6:=U (F (G (H e3))) t1
lemma bF:a6 gf 67129353 154435588 di 32 32 7 [] Fi ay=true:=by decide +kernel
lemma C0:X gf ay 7:=d4 (F (I o2)) (E P4 a5) bF
lemma kC:X gq bd 7:=U (I (G (H e3))) C0
lemma kD:X 3195648 bd 4:=U (G (G (H e3))) i5
lemma bG:a6 cz dl dr cq dk 0x9258a38e0 10 [] Fj bd=true:=by decide +kernel
lemma kE:Z cz bd 10 []:=b9 (I (I o2)) (E jZ (E kA (E kB (E kC (E kD (E (Y 4091 x7) a5)))))) bG
lemma kF:X jm bi 6:=U (H (H (F e3))) n1
lemma C1:X ey aN 6:=U (F (H (F e3))) n1
lemma P5:X gy ay 6:=U (I (H (F e3))) C1
lemma bH:a6 aa0 12668416 3309824 di 32 32 7 [] Fk ay=true:=by decide +kernel
lemma Nb:X aa0 ay 7:=d4 (G (I o2)) (E P5 a5) bH
lemma kG:X pd bi 7:=U (G (H (F e3))) Nb
lemma bI:a6 ac6 67110408 436208022 iy 32 34 7 [] Fl bh=true:=by decide +kernel
lemma kH:X ac6 bh 7:=d4 (H (G o2)) (E (a4 (F (G (H c0))) K8) a5) bI
lemma kI:X 13962105664 ca 7:=U (H (F (F e3))) kH
lemma bJ:a6 ab7 13184000 838992000 di 0 0 6 [] Fm bh=true:=by decide +kernel
lemma kJ:X ab7 bh 6:=d4 (F (G o2)) a5 bJ
lemma kK:X 49404370944 ca 6:=U (F (F (F e3))) kJ
lemma bK:a6 cz dl dr cq eo 0x8e28a3 10 [cy] Fn ca=true:=by decide +kernel
lemma kL:Z cz ca 10 [cy]:=b9 (I (G o2)) (E (a4 (I (F (F e3))) kF) (E (a4 (I (F (F e3))) kG) (E kI (E kK a5)))) bK
lemma kM:X 37581109440 aN 6:=U (G (F (F e3))) D1
lemma kN:X sh aN 7:=U (H (I (F e3))) Mz
lemma bM:a6 fg ol zh di 32 32 7 [] Fo ay=true:=by decide +kernel
lemma kO:X fg ay 7:=d4 (G (G o2)) (E t1 a5) bM
lemma kP:X gq aN 7:=U (F (I (F e3))) kO
lemma bN:a6 uf 23689430016 ae1 gp 32 32 5 [] Fp ay=true:=by decide +kernel
lemma Nc:X uf ay 5:=d4 (H (H o4)) (E i5 a5) bN
lemma Nd:X pe bf 5:=U (I (I (F e3))) Nc
lemma bO:a6 cz dl dr cq eo 0x9228a3 10 [cy,cp] Fq cj=true:=by decide +kernel
lemma kQ:Z cz cj 10 [cy,cp]:=b9 (F (H o4)) (E (a4 (G (I (F e3))) kM) (E (a4 (G (I (F e3))) kN) (E (a4 (G (I (F e3))) kP) (E (a4 (H (G (F e3))) Nd) a5)))) bO
lemma kR:X ex cf 8:=U (F (G (F e3))) C8
lemma bP:a6 cz dl dr cq 32 33 10 [cy,cp,cs] Fr cf=true:=by decide +kernel
lemma kS:Z cz cf 10 [cy,cp,cs]:=b9 (I (H o4)) (E kR a5) bP
lemma bQ:a6 cz dl dr cq 32 33 10 [cy,cv,cp,cs] Fs bp=true:=by decide +kernel
lemma kT:Z cz bp 10 [cy,cv,cp,cs]:=b9 (G (H o4)) (E Sw a5) bQ
lemma bS:a6 cz dl dr cq 32 33 10 [cy,cv,cx,cp,cs] Ft bj=true:=by decide +kernel
lemma kU:Z cz bj 10 [cy,cv,cx,cp,cs]:=b9 (H (F o4)) (E D2 a5) bS
lemma E8:a7 gu 7:=a9 (U (I (G (F e3))) (a1 D0))
lemma P6:a7 ex 7:=a9 (U (G (G (F e3))) (a1 m6))
lemma P7:a7 md 5:=a9 (U (H (H (I e3))) (a1 w5))
lemma kV:a7 gw 5:=a9 (U (F (H (I e3))) (a1 P7))
lemma Y9:a7 ip 5:=a9 (U (I (H (I e3))) (a1 C9))
lemma kW:a7 52626395136 4:=a9 (U (G (H (I e3))) (a1 P2))
lemma bT:a6 ny 55847243776 aa3 iy 2080 2144 6 [] Fu V=true:=by decide +kernel
lemma J0:a7 ny 6:=n2 (F (F o4)) (E Y9 (E kW a5)) bT
lemma E9:a7 tc 6:=a9 (U (H (F (I e3))) (a1 J0))
lemma Nf:a7 14380416 6:=a9 (U (F (F (I e3))) (a1 E9))
lemma bU:a6 gg yq vg di 32 32 6 [] Fv V=true:=by decide +kernel
lemma P8:a7 gg 6:=n2 (I (F o4)) (E n0 a5) bU
lemma P9:a7 tm 6:=a9 (U (I (F (I e3))) (a1 P8))
lemma Ng:a7 lh 6:=a9 (U (G (F (I e3))) (a1 P9))
lemma A5:a7 jg 3:=a9 (U (H (I (I e3))) (a1 Q0))
lemma kX:a7 13847808 4:=a9 (U (F (I (I e3))) (a1 P2))
lemma bV:a6 ld 80309248 ab8 cu ea 0x8e48618a28a0 8 [] Fw V=true:=by decide +kernel
lemma Z0:a7 ld 8:=n2 (G (F o4)) (E m6 (E P7 (E kV (E n0 (E Nf (E Ng (E A5 (E kX a5)))))))) bV
lemma Z1:a7 dz 8:=a9 (U (I (I (I e3))) (a1 Z0))
lemma C2:X lj aF 4:=U (G (I (I e3))) l6
lemma Nh:a7 xw 6:=a9 (U (H (G (I e3))) (a1 J0))
lemma bW:a6 ym 21542028800 8992620800 di 2080 2145 6 [] Fx aF=true:=by decide +kernel
lemma kY:X ym aF 6:=d4 (H (I o4)) (E I5 (E C2 a5)) bW
lemma iA:a6 fo se tk cu dn 0x218618e3 8 [] Lq bs=true:=by decide +kernel
lemma q1i:Z fo bs 8 []:=b9 (F (I o4)) (E (a4 (I (H (I c5))) C2) (E (a4 (I (H (I c5))) I5) (E (Y 3039 Nh) (E (a4 (I (H (I c5))) kY) (E Tf a5))))) iA
lemma iB:a6 fo se tk cu ln 0x218e3 8 [cw] Lr aF=true:=by decide +kernel
lemma q1j:Z fo aF 8 [cw]:=b9 (I (I o4)) (E C2 (E I5 (E (Y 3071 Nh) a5))) iB
lemma q1k:Z fo aF 8 []:=c9 cw (F (G (I e3))) q1i (c8 (I (G (I e3))) q1j)
lemma kZ:X fo aF 8:=k6 q1k
lemma Ni:X fz bf 8:=U (G (G (I e3))) kZ
lemma lA:X sj bf 4:=U (H (H (G e3))) u6
lemma lB:X 45097159296 bf 4:=U (F (H (G e3))) u6
set_option maxHeartbeats 0 in
lemma bX:a6 cz dl dr cq ew 0x249658618a2 10 [cy,cv,cx,ct,cp,cs] Fy bf=true:=by decide +kernel
lemma lC:Z cz bf 10 [cy,cv,cx,ct,cp,cs]:=b9 (G (I o4)) (E (Y 4063 E8) (E (Y 4063 P6) (E (Y 4063 Z1) (E Ni (E lA (E lB (E Nd a5))))))) bX
lemma lD:Z cz bf 10 [cy,cv,cx,cp,cs]:=c9 ct (I (H (G e3))) kU (c8 (G (H (G e3))) lC)
lemma lE:Z cz bf 10 [cy,cv,cp,cs]:=c9 cx (H (F (G e3))) kT (c8 (F (F (G e3))) lD)
lemma lF:Z cz bf 10 [cy,cp,cs]:=c9 cv (I (F (G e3))) kS (c8 (G (F (G e3))) lE)
lemma lG:Z cz bf 10 [cy,cp]:=c9 cs (H (I (G e3))) kQ (c8 (F (I (G e3))) lF)
lemma lH:Z cz bf 10 [cy]:=c9 cp (I (I (G e3))) kL (c8 (G (I (G e3))) lG)
lemma lI:X gb bx 8:=U (H (G (G e3))) Cf
lemma bY:a6 cz dl dr cq 32 33 10 [cy,cw] Fz bx=true:=by decide +kernel
lemma lJ:Z cz bx 10 [cy,cw]:=b9 (H (G o4)) (E lI a5) bY
lemma lK:X gc bz 8:=U (F (G (G e3))) C8
lemma bZ:a6 cz dl dr cq 32 33 10 [cy,cw,cs] Ga bz=true:=by decide +kernel
lemma lL:Z cz bz 10 [cy,cw,cs]:=b9 (F (G o4)) (E lK a5) bZ
lemma Nj:X fz be 8:=U (I (G (G e3))) Ni
lemma cA:a6 ad6 67109888 318767552 4095 32 32 5 [] Gb ay=true:=by decide +kernel
lemma lM:X ad6 ay 5:=d4 (I (G o4)) (E i5 a5) cA
lemma lN:X 3933120 be 5:=U (G (G (G e3))) lM
lemma cB:a6 xz 55847239680 1179648 16383 32 32 5 [] Gc ay=true:=by decide +kernel
lemma lO:X xz ay 5:=d4 (G (G o4)) (E G3 a5) cB
lemma Nk:X yh bg 5:=U (H (H (H c4))) lO
lemma F0:a7 oo 5:=a9 (U (F (H (H c4))) (a1 l5))
lemma Q3:X pp bg 4:=U (I (H (H c4))) u6
lemma Q2:X zp bg 4:=U (G (H (H c4))) l6
lemma zN:X 10117120 bg 4:=U (H (F (H c4))) l6
set_option maxHeartbeats 0 in
lemma cC:a6 cz dl dr cq er 0x25965924921862 10 [cy,cw,cv,cs] Gd ch=true:=by decide +kernel
lemma lP:Z cz ch 10 [cy,cw,cv,cs]:=b9 (H (H o6)) (E (Y 3959 u5) (E (Y 3959 Z1) (E (a4 (F (F (H c4))) Nj) (E (a4 (F (F (H c4))) lN) (E (Y 3959 x7) (E (Y 3959 F0) (E (a4 (I (F (H c4))) Q3) (E (a4 (I (F (H c4))) Q2) (E (a4 (I (F (H c4))) zN) a5))))))))) cC
lemma lQ:X sf bj 8:=U (G (F (H c4))) Ta
lemma cD:a6 dz od o0 cu 32 32 9 [] Ge bj=true:=by decide +kernel
lemma lR:Z dz bj 9 []:=b9 (F (H o6)) (E lQ a5) cD
lemma Z2:X rn bq 7:=U (H (I (H c4))) Sv
lemma cE:a6 249660 85512 164148 em 32 32 8 [] Gf bq=true:=by decide +kernel
lemma lS:X 249660 bq 8:=d4 (I (H o6)) (E Z2 a5) cE
lemma lT:X sf bq 8:=U (F (I (H c4))) lS
lemma cF:a6 dz od o0 cu 32 32 9 [cw] Gg bq=true:=by decide +kernel
lemma lU:Z dz bq 9 [cw]:=b9 (G (H o6)) (E lT a5) cF
lemma Z3:X md ay 6:=U (I (I (H c4))) A9
lemma lV:X re ay 6:=U (G (I (H c4))) n1
lemma cG:a6 gg yq vg di 2080 2144 7 [] Gh ay=true:=by decide +kernel
lemma Z4:X gg ay 7:=d4 (H (F o6)) (E n1 (E Nc a5)) cG
lemma Nl:X lh ay 7:=U (H (G (H c4))) Z4
lemma Nm:X 216320 ay 4:=U (F (G (H c4))) s0
lemma Nn:X rp ay 4:=U (I (G (H c4))) s1
lemma No:X ab6 ay 4:=U (G (G (H c4))) t4
lemma cH:a6 ld 80309248 ab8 cu ea 0x9249218628a2 9 [] Gi ay=true:=by decide +kernel
lemma Z5:X ld ay 9:=d4 (F (F o6)) (E Z3 (E E7 (E lV (E (Y 3839 m6) (E Nl (E Nm (E Nn (E No a5)))))))) cH
lemma Np:X dz bl 9:=U (H (H (F c4))) Z5
lemma lW:Z dz cn 9 [cy,cw]:=jB [cy,cw] (a4 (F (H (F c4))) Np)
lemma K2:a7 mh 5:=a9 (U (I (H (F c4))) (a1 l5))
lemma cI:a6 oa 67192328 402686228 em eo 0x8e28e1 8 [] Gj bh=true:=by decide +kernel
lemma Z6:X oa bh 8:=d4 (I (F o6)) (E (a4 (F (G (H c0))) Sp) (E (a4 (G (H (F c4))) C2) (E (Y 3055 K2) (E (a4 (F (G (H c0))) K8) a5)))) cI
lemma Nq:X gb bu 8:=U (H (F (F c4))) Z6
lemma cJ:a6 dz od o0 cu 32 32 9 [4032,cy,cw] Gk bu=true:=by decide +kernel
lemma lX:Z dz bu 9 [4032,cy,cw]:=b9 (G (F o6)) (E Nq a5) cJ
lemma lY:X 47244643072 ay 4:=U (F (F (F c4))) s1
lemma lZ:X 38654855424 ay 4:=U (I (F (F c4))) l6
lemma x8:a7 rb 5:=a9 (U (G (F (F c4))) (a1 l5))
lemma cK:a6 dz od o0 cu dk 0x8e49248a2 9 [4032,cy,db,cw] Gl ay=true:=by decide +kernel
lemma mA:Z dz ay 9 [4032,cy,db,cw]:=b9 (H (I o6)) (E Cd (E P5 (E lY (E G3 (E lZ (E (Y 3839 x8) a5)))))) cK
lemma mB:Z dz ay 9 [4032,cy,cw]:=c9 db (H (I (F c4))) lX (c8 (F (I (F c4))) mA)
lemma mC:Z dz ay 9 [cy,cw]:=c9 4032 (I (I (F c4))) lW (c8 (G (I (F c4))) mB)
lemma mD:Z dz ay 9 [cw]:=c9 cy (H (G (F c4))) lU (c8 (F (G (F c4))) mC)
lemma mE:Z dz ay 9 []:=c9 cw (I (G (F c4))) lR (c8 (I (G (I e3))) mD)
lemma Z7:X dz ay 9:=k6 mE
lemma cL:a6 cz dl dr cq 32 32 10 [cy,cw,cv,cx,cs] Gm bu=true:=by decide +kernel
lemma mF:Z cz bu 10 [cy,cw,cv,cx,cs]:=b9 (F (I o6)) (E (a4 (G (G (F c4))) Z7) a5) cL
lemma A6:a7 gb 7:=a9 (U (H (H (I c4))) (a1 m6))
lemma Nr:a7 yk 7:=a9 (U (F (H (I c4))) (a1 v6))
lemma F1:a7 oh 5:=a9 (U (I (H (I c4))) (a1 w4))
lemma Q1:a7 jl 5:=a9 (U (G (H (I c4))) (a1 l5))
lemma cM:a6 vd 4719616 1048982 su 0 0 3 [] Gn V=true:=by decide +kernel
lemma J1:a7 vd 3:=n2 (I (I o6)) a5 cM
lemma mG:a7 27262977600 3:=a9 (U (H (F (I c4))) (a1 J1))
lemma cN:a6 fg ol zh di 2080 2208 6 [] Go V=true:=by decide +kernel
lemma x9:a7 fg 6:=n2 (G (I o6)) (E w5 (E mG a5)) cN
lemma Ns:a7 7604061 6:=a9 (U (F (F (I c4))) (a1 x9))
lemma Nt:a7 sd 3:=a9 (U (I (F (I c4))) (a1 S9))
lemma Nv:X jl az 6:=U (G (F (I c4))) v9
lemma iC:a6 jk yz L3 cu ew 0x219218a28a0 8 [] Ls az=true:=by decide +kernel
lemma q1l:Z jk az 8 []:=b9 (H (G o6)) (E (Y 4031 Nr) (E (Y 4031 C9) (E (Y 4031 F1) (E (Y 4031 Q1) (E (Y 4031 Ns) (E (Y 4031 Nt) (E Nv a5))))))) iC
lemma iD:a6 jk yz L3 cu dn 0x218a28a0 8 [cv] Lt V=true:=by decide +kernel
lemma q1m:Z jk V 8 [cv]:=b9 (F (G o6)) (E (a1 Nr) (E (a1 C9) (E (a1 F1) (E (a1 Q1) (E (a1 Ns) a5))))) iD
lemma q1n:Z jk V 8 []:=c9 cv (H (I (I c4))) q1l (c8 (F (I (I c4))) q1m)
lemma Nu:a7 jk 8:=a9 (k6 q1n)
lemma Z8:a7 ub 8:=a9 (U (I (I (I c4))) (a1 Nu))
lemma Q4:a7 gq 6:=a9 (U (G (I (I c4))) (a1 x9))
lemma F2:a7 gy 5:=a9 (U (H (G (I c4))) (a1 t0))
lemma mM:X 20401095891 az 6:=U (F (G (I c4))) v9
lemma mN:X wi az 6:=U (I (G (I c4))) n1
lemma mO:X 7518027783 az 6:=U (G (G (I c4))) v9
lemma mP:X 4980755 az 4:=U (H (H (G c4))) t4
lemma cO:a6 sp 23627039745 1075053014 cu dk 0x9228a28a2 9 [] Gp az=true:=by decide +kernel
lemma Z9:X sp az 9:=d4 (I (G o6)) (E mM (E v9 (E mN (E mO (E Nv (E mP a5)))))) cO
lemma Nw:X pl bi 9:=U (F (H (G c4))) Z9
lemma gT:a6 cz dl dr cq dq 0x8249239249259618a2 10 [cy,cw,cv,cx,ct,cs] Kv cm=true:=by decide +kernel
lemma qg:Z cz cm 10 [cy,cw,cv,cx,ct,cs]:=b9 (G (G o6)) (E (Y 3575 u5) (E (Y 3575 A6) (E (Y 3575 Z8) (E (a4 (I (H (G c4))) Q2) (E (a4 (I (H (G c4))) Q3) (E (a4 (I (H (G c4))) Nk) (E (Y 3575 x7) (E (Y 3575 F0) (E (Y 3575 Q4) (E (Y 3575 x8) (E (Y 3575 F2) (E (a4 (G (H (G c4))) Nw) a5)))))))))))) gT
set_option maxHeartbeats 0 in
lemma gU:a6 cz dl dr cq er 0x249239259618a2 10 [cy,cw,cv,cx,ct,cp,cs] Kw bg=true:=by decide +kernel
lemma qh:Z cz bg 10 [cy,cw,cv,cx,ct,cp,cs]:=b9 (H (H p0)) (E (Y 4087 u5) (E (Y 4087 A6) (E (Y 4087 Z8) (E Q2 (E Q3 (E Nk (E (Y 4087 Q4) (E (Y 4087 x8) (E (Y 4087 F2) a5))))))))) gU
lemma mH:Z cz bg 10 [cy,cw,cv,cx,ct,cs]:=c9 cp (H (F (G c4))) qg (c8 (F (F (G c4))) qh)
lemma mI:Z cz bg 10 [cy,cw,cv,cx,cs]:=c9 ct (I (F (G c4))) mF (c8 (G (F (G c4))) mH)
lemma mJ:Z cz bg 10 [cy,cw,cv,cs]:=c9 cx (H (I (G c4))) lP (c8 (F (I (G c4))) mI)
lemma mK:Z cz bg 10 [cy,cw,cs]:=c9 cv (I (I (G c4))) lL (c8 (G (I (G c4))) mJ)
lemma mL:Z cz bg 10 [cy,cw]:=c9 cs (H (G (G c4))) lJ (c8 (F (G (G c4))) mK)
lemma mQ:X pl bl 9:=U (I (G (G c4))) Z9
lemma cP:a6 cz dl dr cq 2080 2080 10 [cy,db,cw] Gq bl=true:=by decide +kernel
lemma mR:Z cz bl 10 [cy,db,cw]:=b9 (F (H p0)) (E Np (E mQ a5)) cP
lemma mS:X fz aN 9:=U (G (G (G c4))) Y8
lemma cQ:a6 cz dl dr cq 32 32 10 [4032,cy,db,cw] Gr aN=true:=by decide +kernel
lemma mT:Z cz aN 10 [4032,cy,db,cw]:=b9 (I (H p0)) (E mS a5) cQ
lemma cR:a6 cz dl dr cq 32 32 10 [4032,cy,db,cw,cs] Gs bi=true:=by decide +kernel
lemma mU:Z cz bi 10 [4032,cy,db,cw,cs]:=b9 (G (H p0)) (E Nw a5) cR
lemma mV:X 11811160768 be 4:=U (H (H (H c6))) i5
lemma J2:a7 jm 5:=a9 (U (F (H (H c6))) (a1 t0))
lemma cS:a6 cz dl dr cq ea 0x9249258628a2 10 [4032,cy,db,cw,cp,cs] Gt be=true:=by decide +kernel
lemma mW:Z cz be 10 [4032,cy,db,cw,cp,cs]:=b9 (H (F p0)) (E (Y 3967 E8) (E (Y 3967 u5) (E (Y 3967 A6) (E Nj (E mV (E (Y 3967 x7) (E (Y 3967 F0) (E (Y 3967 J2) a5)))))))) cS
lemma Nx:a7 lu 5:=a9 (U (I (H (H c6))) (a1 w5))
lemma Ny:a7 pg 5:=a9 (U (G (H (H c6))) (a1 y2))
lemma Nz:a7 wc 5:=a9 (U (H (F (H c6))) (a1 y2))
lemma mX:a7 sh 6:=a9 (U (F (F (H c6))) (a1 J0))
lemma Oa:a7 pd 6:=a9 (U (I (F (H c6))) (a1 P8))
lemma Ob:a7 St 3:=a9 (U (G (F (H c6))) (a1 J1))
lemma gM:a6 cz dl dr cq ei wx 10 [4032,cy,db,cw,cx,cp,cs] Ko ay=true:=by decide +kernel
lemma zW:Z cz ay 10 [4032,cy,db,cw,cx,cp,cs]:=b9 (F (F p0)) (E (Y 3839 E8) (E (Y 3839 P6) (E (Y 3839 u5) (E (Y 3839 A6) (E (Y 3839 Z8) (E (Y 3839 Z1) (E (Y 3839 Nx) (E (Y 3839 Ny) (E (Y 3839 F2) (E (Y 3839 Nz) (E (Y 3839 Y9) (E (Y 3839 J2) (E (Y 3839 x8) (E (Y 3839 F0) (E (Y 3839 mX) (E (Y 3839 Q4) (E (Y 3839 Oa) (E (Y 3839 Ob) (E Z7 a5))))))))))))))))))) gM
abbrev aJ:=j2 cz dl Kp V
noncomputable abbrev X8:=v7 cz dl dr cq ez
abbrev Y4:=q6 cq ez ah0 10 [4032,cy,db,cw,cx,ct,cp,cs] cz aJ
set_option maxHeartbeats 0 in
lemma Zr:(Y4.take 1).all (X8 10)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Zs:(Y4.drop 1).all (X8 10)=true:=by decide +kernel
lemma gN:Y4.all (X8 10)=true:=y3 Zr Zs
lemma zX:Z cz V 10 [4032,cy,db,cw,cx,ct,cp,cs]:=b9 (I (F p0)) (E (a1 E8) (E (a1 P6) (E (a1 u5) (E (a1 A6) (E (a1 Nx) (E (a1 Ny) (E (a1 Nz) (E (a1 Y9) (E (a1 J2) (E (a1 F0) (E (a1 Q4) (E (a1 Oa) (E (a1 Ob) a5))))))))))))) gN
lemma mY:Z cz V 10 [4032,cy,db,cw,cx,cp,cs]:=c9 ct (H (I (H c6))) zW (c8 (F (I (H c6))) zX)
lemma mZ:Z cz V 10 [4032,cy,db,cw,cp,cs]:=c9 cx (I (I (H c6))) mW (c8 (G (I (H c6))) mY)
lemma nA:Z cz V 10 [4032,cy,db,cw,cs]:=c9 cp (H (G (H c6))) mU (c8 (F (G (H c6))) mZ)
lemma nB:Z cz V 10 [4032,cy,db,cw]:=c9 cs (I (G (H c6))) mT (c8 (G (G (H c6))) nA)
lemma nC:Z cz V 10 [cy,db,cw]:=c9 4032 (H (H (F c6))) mR (c8 (F (H (F c6))) nB)
lemma nD:Z cz V 10 [cy,cw]:=c9 db (I (H (F c6))) mL (c8 (G (H (F c6))) nC)
lemma nE:Z cz V 10 [cy]:=c9 cw (H (F (F c6))) lH (c8 (F (F (F c6))) nD)
lemma nF:Z cz V 10 []:=c9 cy (I (F (F c6))) kE (c8 (G (F (F c6))) nE)
lemma C3:a7 cz 10:=a9 (k6 nF)
lemma J3:a7 pf 10:=a9 (U (H (I (F c6))) (a1 C3))
lemma Q5:X ag6 az 6:=U (F (I (F c6))) A9
lemma J4:X 37449 az 4:=U (I (I (F c6))) l6
lemma nG:X 104000 az 4:=U (G (I (F c6))) s0
lemma Q6:X 2665 az 4:=U (H (G (F c6))) s0
lemma nH:X 1625 az 4:=U (F (G (F c6))) s1
lemma cT:a6 ag5 73225 163952 di ea 0x8e38e38e3861 8 [] Gu az=true:=by decide +kernel
lemma Aa:X ag5 az 8:=d4 (G (F p0)) (E Q5 (E A9 (E J4 (E nG (E Q6 (E nH (E s0 (E l6 a5)))))))) cT
lemma nI:X td az 6:=U (I (G (F c6))) A9
lemma nJ:X ui az 7:=U (G (G (F c6))) Nb
lemma Ab:X mi az 4:=U (H (H (I c6))) l6
lemma cU:a6 15179385 12656137 2523248 cu dk 0x8e48618a0 9 [] Gv az=true:=by decide +kernel
lemma nK:X 15179385 az 9:=d4 (H (I p0)) (E Aa (E nI (E (Y 4031 Cb) (E nJ (E Ab (E (Y 4031 C9) a5)))))) cU
lemma nL:X fh bi 9:=U (F (H (I c6))) nK
lemma nM:X rq bi 8:=U (I (H (I c6))) Aa
lemma Oc:X mh bi 6:=U (G (H (I c6))) C1
lemma nN:X pa bi 6:=U (H (F (I c6))) C1
lemma nO:X rh bi 4:=U (F (F (I c6))) M0
lemma nP:X vh bi 4:=U (I (F (I c6))) M0
lemma cV:a6 rg 67196425 ad3 dm dn 0x249228a0 9 [] Gw bi=true:=by decide +kernel
lemma nQ:X rg bi 9:=d4 (F (I p0)) (E nM (E Oc (E nN (E nO (E nP a5))))) cV
lemma cW:a6 dj et eu cq 2080 2080 10 [] Gx bi=true:=by decide +kernel
lemma nR:Z dj bi 10 []:=b9 (I (I p0)) (E nL (E nQ a5)) cW
lemma Od:X jf ay 6:=U (G (F (I c6))) n1
lemma Q7:X lg ay 6:=U (H (I (I c6))) n1
lemma Ac:X rh ay 4:=U (F (I (I c6))) i5
lemma F3:X je ay 4:=U (I (I (I c6))) i5
lemma Ar:X xm bg 4:=U (G (I (I c6))) i5
lemma hO:a6 gx 71304712 ad4 di ln 0x238e1 8 [] Li bu=true:=by decide +kernel
lemma q13:Z gx bu 8 []:=b9 (G (I p0)) (E (a4 (G (G (F c4))) Q7) (E (a4 (G (G (F c4))) F3) (E (a4 (H (G (I c6))) Ar) a5))) hO
lemma Pu:a7 af0 3:=a9 (U (F (G (I c6))) (a1 A5))
set_option maxHeartbeats 0 in
lemma hQ:a6 gx 71304712 ad4 di dn 0x248e3861 8 [db] Lj ay=true:=by decide +kernel
lemma q14:Z gx ay 8 [db]:=b9 (H (G p0)) (E Od (E Q7 (E Ac (E F3 (E (Y 3839 Pu) a5))))) hQ
lemma q15:Z gx ay 8 []:=c9 db (H (I (F c4))) q13 (c8 (F (H (G c5))) q14)
lemma C4:X gx ay 8:=k6 q15
lemma nS:X sq az 8:=U (I (G (I c6))) C4
lemma nT:X 22900985877 az 7:=U (G (G (I c6))) Z4
lemma nU:X 22554169365 az 7:=U (H (H (G c6))) Z4
lemma F4:X jc az 4:=U (F (H (G c6))) l6
lemma cX:a6 yv 21546225665 1360265236 fs dn 0x24921860 9 [] Gy az=true:=by decide +kernel
lemma nV:X yv az 9:=d4 (F (G p0)) (E nS (E nT (E nU (E F4 (E Ab a5))))) cX
lemma Oe:X yw az 9:=U (I (H (G c6))) nV
lemma cY:a6 dj et eu cq 32 32 10 [cp] Gz az=true:=by decide +kernel
lemma nW:Z dj az 10 [cp]:=b9 (I (G p0)) (E Oe a5) cY
lemma cZ:a6 pt 8939520 1180070 di 32 32 7 [] Ha aN=true:=by decide +kernel
lemma nX:X pt aN 7:=d4 (G (G p0)) (E D1 a5) cZ
lemma Of:X ac2 az 7:=U (G (H (G c6))) nX
lemma y0:a7 im 7:=a9 (U (H (F (G c6))) (a1 m6))
lemma Ad:X rf az 4:=U (F (F (G c6))) w3
lemma Ae:X 2405 az 4:=U (I (F (G c6))) w3
lemma Q8:a7 sw 5:=a9 (U (G (F (G c6))) (a1 l5))
lemma J5:a7 s6 5:=a9 (U (H (I (G c6))) (a1 t0))
lemma F5:X it bk 8:=U (F (I (G c6))) C4
lemma Ou:X mg aN 8:=U (I (I (G c6))) F5
lemma Ov:X oi az 8:=U (G (I (G c6))) Ou
lemma Qi:X ac0 bc 8:=U (H (G (G c6))) Ov
lemma hU:a6 ii wg uz cu jb ra 9 [] Lk bv=true:=by decide +kernel
lemma q16:Z ii bv 9 []:=b9 (H (H p3)) (E (a4 (F (G (G c6))) Q5) (E (a4 (F (G (G c6))) Of) (E (Y 4015 y0) (E (a4 (F (G (G c6))) J4) (E (a4 (F (G (G c6))) Q6) (E (a4 (F (G (G c6))) Ad) (E (a4 (F (G (G c6))) Ae) (E (a4 (F (G (G c6))) F4) (E (Y 4015 Q8) (E (Y 4015 J5) (E (a4 (I (G (G c6))) Qi) a5))))))))))) hU
lemma Ol:X ae8 ay 4:=U (G (G (G c6))) i5
lemma Om:X ae7 ay 4:=U (H (H (H d0))) i5
lemma dC:a6 ep wf ad2 di dk 0x8e38e3861 8 [] Hd ay=true:=by decide +kernel
lemma v4:X ep ay 8:=d4 (F (H p3)) (E Q7 (E n1 (E Ol (E Om (E F3 (E i5 a5)))))) dC
lemma Ra:X mg bl 8:=U (F (H (H d0))) v4
lemma iO:a6 ii wg uz cu jb ra 9 [dc] Me cc=true:=by decide +kernel
lemma q1B:Z ii cc 9 [dc]:=b9 (I (H p3)) (E (a4 (I (H (H d0))) Q5) (E (a4 (I (H (H d0))) Of) (E (Y 4029 y0) (E (a4 (I (H (H d0))) J4) (E (a4 (I (H (H d0))) Q6) (E (a4 (I (H (H d0))) Ad) (E (a4 (I (H (H d0))) Ae) (E (a4 (I (H (H d0))) F4) (E (Y 4029 Q8) (E (Y 4029 J5) (E (a4 (G (H (H d0))) Ra) a5))))))))))) iO
set_option maxHeartbeats 0 in
lemma iP:a6 ii wg uz cu er 0x238e4924924862 9 [4032,dc] Mf az=true:=by decide +kernel
lemma q1C:Z ii az 9 [4032,dc]:=b9 (G (H p3)) (E Q5 (E (Y 4031 y0) (E J4 (E Q6 (E Ad (E Ae (E F4 (E (Y 4031 Q8) (E (Y 4031 J5) a5))))))))) iP
lemma q17:Z ii az 9 [dc]:=c9 4032 (H (F (H d0))) q1B (c8 (F (F (H d0))) q1C)
lemma q18:Z ii az 9 []:=c9 dc (I (F (H d0))) q16 (c8 (G (F (H d0))) q17)
lemma Og:X ii az 9:=k6 q18
lemma Oh:X fq aF 9:=U (H (I (H d0))) Og
lemma Oi:a7 oa 7:=a9 (U (F (I (H d0))) (a1 m6))
lemma Oj:X o7 aF 4:=U (I (I (H d0))) i5
lemma dA:a6 lv yy zg dm ln 0x228e0 8 [] Hb aF=true:=by decide +kernel
lemma Ok:X lv aF 8:=d4 (H (F p3)) (E Mq (E Oj (E (Y 3071 w5) a5))) dA
lemma dB:a6 dj et eu cq dk 0x9658628e0 10 [cv,cp] Hc aF=true:=by decide +kernel
lemma nY:Z dj aF 10 [cv,cp]:=b9 (F (F p3)) (E Oh (E Mt (E (Y 3071 Oi) (E Ok (E G4 (E C2 a5)))))) dB
lemma nZ:X ve ay 8:=U (G (I (H d0))) v4
lemma Q9:X gv ay 6:=U (H (G (H d0))) n1
lemma On:X fr ay 4:=U (F (G (H d0))) u6
lemma Af:a7 uh 5:=a9 (U (I (G (H d0))) (a1 l5))
lemma dD:a6 fq 21541946889 10083107156 cu dk 0x8e49228a0 9 [] He ay=true:=by decide +kernel
lemma Oo:X fq ay 9:=d4 (I (F p3)) (E nZ (E Q9 (E t1 (E L1 (E On (E (Y 3839 Af) a5)))))) dD
lemma C5:X lx ay 6:=U (G (G (H d0))) t1
lemma C6:X nm ay 4:=U (H (H (F d0))) l6
lemma oA:X lj ay 4:=U (F (H (F d0))) l6
lemma dE:a6 dj et eu cq dk 0x9658e38e0 10 [cv,cp,de] Hf ay=true:=by decide +kernel
lemma oB:Z dj ay 10 [cv,cp,de]:=b9 (G (F p3)) (E Oo (E C5 (E P4 (E I9 (E C6 (E oA a5)))))) dE
lemma Ag:X tp be 6:=U (I (H (F d0))) C1
lemma Op:X rt be 6:=U (G (H (F d0))) t1
lemma Ah:X it be 7:=U (H (F (F d0))) w6
lemma Oq:X 9054336 be 4:=U (F (F (F d0))) u6
lemma Os:X pp be 4:=U (I (F (F d0))) s1
lemma R0:X zv be 4:=U (G (F (F d0))) i5
lemma Ai:X ag4 be 4:=U (H (I (F d0))) i5
lemma K7:a7 s4 6:=a9 (U (F (I (F d0))) (a1 x9))
lemma Bx:a7 wz 6:=a9 (U (I (I (F d0))) (a1 K7))
lemma zM:a7 pt 6:=a9 (U (G (I (F d0))) (a1 Bx))
lemma hG:a6 fv 8940040 3309990 cu jb 0x208a38e49249218a2 9 [] Lf cg=true:=by decide +kernel
lemma qx:Z fv cg 9 []:=b9 (H (I p3)) (E (a4 (H (G (F d0))) Ag) (E (a4 (H (G (F d0))) Op) (E (a4 (H (G (F d0))) Ah) (E (a4 (H (G (F d0))) Oq) (E (a4 (H (G (F d0))) Os) (E (a4 (H (G (F d0))) R0) (E (a4 (H (G (F d0))) Ai) (E (Y 3966 C7) (E (Y 3966 x8) (E (Y 3966 zM) (E (a4 (F (G (F d0))) F5) a5))))))))))) hG
set_option maxHeartbeats 0 in
lemma hH:a6 fv 8940040 3309990 cu er 0x238e49249218a2 9 [63] Lg be=true:=by decide +kernel
lemma qy:Z fv be 9 [63]:=b9 (F (I p3)) (E Ag (E Op (E Ah (E Oq (E Os (E R0 (E Ai (E (Y 3967 C7) (E (Y 3967 x8) a5))))))))) hH
lemma qz:Z fv be 9 []:=c9 63 (I (G (F d0))) qx (c8 (G (G (F d0))) qy)
lemma Ot:X fv be 9:=k6 qz
lemma oC:X fq bf 9:=U (H (H (I d0))) Ot
lemma dF:a6 dj et eu cq 32 32 10 [cv,ct,cp,de] Hg bf=true:=by decide +kernel
lemma oD:Z dj bf 10 [cv,ct,cp,de]:=b9 (I (I p3)) (E oC a5) dF
lemma oE:X ve bc 8:=U (F (H (I d0))) Ov
lemma dG:a6 dj et eu cq 32 33 10 [cw,cv,ct,cp,de] Hh bc=true:=by decide +kernel
lemma oF:Z dj bc 10 [cw,cv,ct,cp,de]:=b9 (G (I p3)) (E oE a5) dG
lemma Ow:X rq bd 8:=U (I (H (I d0))) Te
lemma dH:a6 rg 67196425 ad3 dm 32 32 9 [] Hi bd=true:=by decide +kernel
lemma oG:X rg bd 9:=d4 (H (G p3)) (E Ow a5) dH
lemma dI:a6 dj et eu cq 32 32 10 [dc,cw,cv,ct,cp,de] Hj bd=true:=by decide +kernel
lemma oH:Z dj bd 10 [dc,cw,cv,ct,cp,de]:=b9 (F (G p3)) (E oG a5) dI
lemma oI:X fq bl 9:=U (G (H (I d0))) Og
lemma dJ:a6 dj et eu cq 32 32 10 [cy,dc,cw,cv,ct,cp,de] Hk bl=true:=by decide +kernel
lemma oJ:Z dj bl 10 [cy,dc,cw,cv,ct,cp,de]:=b9 (I (G p3)) (E oI a5) dJ
lemma Ox:a7 zd 7:=a9 (U (H (F (I d0))) (a1 v6))
lemma Oy:a7 fd 7:=a9 (U (F (F (I d0))) (a1 v6))
lemma oK:a7 27917289114 5:=a9 (U (I (F (I d0))) (a1 w5))
lemma F6:a7 iq 5:=a9 (U (G (F (I d0))) (a1 w5))
lemma oL:a7 15036055566 5:=a9 (U (H (I (I d0))) (a1 l5))
lemma Aj:a7 af9 6:=a9 (U (F (I (I d0))) (a1 x9))
lemma oM:a7 fp 6:=a9 (U (I (I (I d0))) (a1 P8))
lemma oN:a7 15032386432 3:=a9 (U (G (I (I d0))) (a1 A5))
lemma dK:a6 yr 23627039744 1048982 em 32 32 4 [] Hl V=true:=by decide +kernel
lemma oO:a7 yr 4:=n2 (G (G p3)) (E J1 a5) dK
lemma hW:a6 jj yu L7 dm eo 0x8228a2 8 [] Lm aF=true:=by decide +kernel
lemma q1c:Z jj aF 8 []:=b9 (H (H p4)) (E (Y 3071 F6) (E (Y 3071 Ca) (E (Y 3071 F1) (E x6 a5)))) hW
lemma Pw:a7 6815770 3:=a9 (U (H (G (I d0))) (a1 A5))
lemma zO:a7 10740039690 3:=a9 (U (F (G (I d0))) (a1 Ru))
lemma zP:a7 604129536 3:=a9 (U (I (G (I d0))) (a1 Q0))
lemma zQ:a7 10737418890 3:=a9 (U (G (G (I d0))) (a1 zP))
lemma hX:a6 jj yu L7 dm ez ah2 8 [de] Ln V=true:=by decide +kernel
lemma q1d:Z jj V 8 [de]:=b9 (F (H p4)) (E (a1 oK) (E (a1 F6) (E (a1 Ca) (E (a1 oL) (E (a1 F1) (E (a1 F0) (E (a1 Aj) (E (a1 oM) (E (a1 oN) (E (a1 oO) (E (a1 Pw) (E (a1 zO) (E (a1 zQ) a5))))))))))))) hX
lemma q1e:Z jj V 8 []:=c9 de (H (H (G d0))) q1c (c8 (F (H (G d0))) q1d)
lemma Oz:a7 jj 8:=a9 (k6 q1e)
lemma R1:a7 zq 8:=a9 (U (I (H (G d0))) (a1 Oz))
lemma Pa:a7 yi 8:=a9 (U (G (H (G d0))) (a1 R1))
lemma oP:a7 31625170973 8:=a9 (U (H (F (G d0))) (a1 Pa))
lemma oQ:a7 ph 5:=a9 (U (F (F (G d0))) (a1 C9))
lemma R2:a7 pa 5:=a9 (U (I (F (G d0))) (a1 t0))
set_option maxHeartbeats 0 in
lemma dL:a6 dj et eu cq dq 0x9649249249218a28a2 10 [4032,cy,dc,cw,cv,ct,cp,de] Hm V=true:=by decide +kernel
lemma oR:Z dj V 10 [4032,cy,dc,cw,cv,ct,cp,de]:=b9 (I (H p4)) (E (a1 Ox) (E (a1 Oy) (E (a1 Oi) (E (a1 y0) (E (a1 oP) (E (a1 oQ) (E (a1 S2) (E (a1 F6) (E (a1 R2) (E (a1 Af) (E (a1 l5) (E (a1 Y6) a5)))))))))))) dL
lemma oS:Z dj V 10 [cy,dc,cw,cv,ct,cp,de]:=c9 4032 (H (H (F c6))) oJ (c8 (G (F (G d0))) oR)
lemma oT:Z dj V 10 [dc,cw,cv,ct,cp,de]:=c9 cy (I (F (F c6))) oH (c8 (H (I (G d0))) oS)
lemma oU:Z dj V 10 [cw,cv,ct,cp,de]:=c9 dc (F (I (G d0))) oF (c8 (I (I (G d0))) oT)
lemma oV:Z dj V 10 [cv,ct,cp,de]:=c9 cw (H (F (F c6))) oD (c8 (G (I (G d0))) oU)
lemma oW:Z dj V 10 [cv,cp,de]:=c9 ct (H (I (H c6))) oB (c8 (H (G (G d0))) oV)
lemma oX:Z dj V 10 [cv,cp]:=c9 de (H (H (G d0))) nY (c8 (F (G (G d0))) oW)
lemma oY:Z dj V 10 [cp]:=c9 cv (H (I (I c4))) nW (c8 (I (G (G d0))) oX)
lemma oZ:Z dj V 10 []:=c9 cp (H (G (H c6))) nR (c8 (G (G (G d0))) oY)
lemma Pb:a7 dj 10:=a9 (k6 oZ)
lemma Ak:a7 ua 10:=a9 (U (H (H (H e4))) (a1 J3))
lemma pA:X 45097159338 bf 6:=U (F (H (H e4))) A9
lemma pB:X 15270936590 bf 7:=U (I (H (H e4))) w6
lemma pC:X sq bf 7:=U (G (H (H e4))) w6
lemma Pc:X ye bf 7:=U (H (F (H e4))) w6
lemma zK:X 10905190410 bf 4:=U (F (F (H e4))) w3
lemma zL:a7 45097328682 5:=a9 (U (I (F (H e4))) (a1 l5))
abbrev Es:=j2 b4 dy Hn bf
noncomputable abbrev aK:=v7 b4 dy eg co fj
abbrev iX:List g8:=[⟨0,a0f zi (e9 Es),Es⟩]
set_option maxHeartbeats 0 in
lemma dM:iX.all (aK 14)=true:=by decide +kernel
lemma pD:Z b4 bf 14 bf:=G5 (G (H p4)) (E jR (E jS (E jT (E jU (E (Y 4063 Y7) (E (Y 4063 J3) (E (Y 4063 C3) (E (Y 4063 Pb) (E (Y 4063 Ak) (E pA (E pB (E Mu (E pC (E Pc (E (Y 4063 S2) (E zK (E (Y 4063 zL) (E Mv a5)))))))))))))))))) dM
lemma Al:X o9 bk 8:=U (G (F (H e4))) v4
lemma Pd:X uj bd 8:=U (H (I (H e4))) Al
lemma pE:X ac4 br 7:=U (F (I (H e4))) T5
lemma dN:a6 3461965 21001 3440964 di 32 32 8 [] Ho br=true:=by decide +kernel
lemma pF:X 3461965 br 8:=d4 (H (F p4)) (E pE a5) dN
lemma pG:X pt bo 8:=U (I (I (H e4))) pF
lemma pH:X tu br 7:=U (G (I (H e4))) T5
lemma dO:a6 ir 537097 2392258 em 32 32 8 [] Hp br=true:=by decide +kernel
lemma pI:X ir br 8:=d4 (F (F p4)) (E pH a5) dO
lemma pJ:X gb bo 8:=U (H (G (H e4))) pI
lemma dP:a6 eh rz sl df dn aa8 11 [] Hq bo=true:=by decide +kernel
lemma pK:Z eh bo 11 []:=b9 (I (F p4)) (E (a4 (F (G (H e4))) Pd) (E pG (E Sr (E pJ (E (Y 2043 D0) a5))))) dP
lemma pL:X 10750569 cd 7:=U (I (G (H e4))) T5
lemma pM:X sv cd 8:=U (G (G (H e4))) Z6
lemma Pe:X vz aN 6:=U (H (H (F e4))) v9
lemma Pf:X uq bk 6:=U (F (H (F e4))) n1
lemma dQ:a6 eh rz sl df dk 0x9249228a3 11 [cy] Hr cd=true:=by decide +kernel
lemma pN:Z eh cd 11 [cy]:=b9 (G (F p4)) (E pL (E pM (E (a4 (I (H (F e4))) F5) (E (a4 (G (H (F e4))) Pe) (E (a4 (I (H (F e4))) Pf) (E (a4 (G (H (F e4))) D1) a5)))))) dQ
lemma pO:X sw ce 7:=U (H (F (F e4))) Cc
lemma pP:X po ce 8:=U (F (F (F e4))) Cf
lemma Am:a7 ud 7:=a9 (U (I (F (F e4))) (a1 v6))
lemma pQ:X 13962104845 ay 7:=U (G (F (F e4))) C0
lemma An:X 180268 ay 4:=U (H (I (F e4))) i5
lemma Pg:X 11714560 ay 4:=U (F (I (F e4))) i5
lemma A7:X ya ay 4:=U (I (I (F e4))) s1
lemma R3:a7 sg 5:=a9 (U (G (I (F e4))) (a1 w4))
lemma Bw:a7 uc 5:=a9 (U (H (G (F e4))) (a1 w4))
lemma Pp:X te bg 8:=U (F (G (F e4))) F5
lemma hV:a6 fy sk ti cu dq 0x8238e4924924921862 9 [] Ll bu=true:=by decide +kernel
lemma q19:Z fy bu 9 []:=b9 (H (I p4)) (E (a4 (G (G (F c4))) C5) (E (Y 3831 Am) (E (a4 (G (G (F c4))) pQ) (E (a4 (G (G (F c4))) An) (E (a4 (G (G (F c4))) G3) (E (a4 (G (G (F c4))) Pg) (E (a4 (G (G (F c4))) A7) (E (a4 (G (G (F c4))) L1) (E (a4 (G (G (F c4))) C6) (E (Y 3831 R3) (E (Y 3831 Bw) (E (a4 (H (G (I c6))) Pp) a5)))))))))))) hV
lemma iQ:a6 fy sk ti cu dk 0x8628e4922 9 [db] Mg bj=true:=by decide +kernel
lemma q1D:Z fy bj 9 [db]:=b9 (F (I p4)) (E (a4 (I (G (F c0))) C5) (E (a4 (I (G (F c0))) L1) (E (a4 (I (G (F c0))) C6) (E (Y 3807 R3) (E Ce (E (a4 (I (G (F e4))) Pc) a5)))))) iQ
lemma iR:a6 fy sk ti cu eb 0x8e3924924924862 9 [db,cw] Mh ay=true:=by decide +kernel
lemma q1E:Z fy ay 9 [db,cw]:=b9 (I (I p4)) (E C5 (E (Y 3839 Am) (E An (E G3 (E Pg (E A7 (E L1 (E C6 (E (Y 3839 R3) (E (Y 3839 Bw) a5)))))))))) iR
lemma q1a:Z fy ay 9 [db]:=c9 cw (I (G (F c4))) q1D (c8 (G (G (F e4))) q1E)
lemma q1b:Z fy ay 9 []:=c9 db (H (I (F c4))) q19 (c8 (F (H (G c5))) q1a)
lemma Ph:X fy ay 9:=k6 q1b
lemma J6:X fv aN 9:=U (H (H (I e4))) Ph
lemma dR:a6 eh rz sl df eo 0x8e18a3 11 [63,cy] Hs ce=true:=by decide +kernel
lemma pR:Z eh ce 11 [63,cy]:=b9 (G (I p4)) (E pO (E pP (E (a4 (F (H (I e4))) J6) (E (Y 2045 u5) a5)))) dR
lemma pS:X vz bx 7:=U (I (H (I e4))) Z2
lemma pT:X gc bx 8:=U (G (H (I e4))) D2
lemma dS:a6 eh rz sl df dn 0x268e18a3 11 [63,4032,cy] Ht bx=true:=by decide +kernel
lemma pU:Z eh bx 11 [63,4032,cy]:=b9 (H (G p4)) (E pS (E pT (E (a4 (H (F (I e4))) J6) (E (Y 2039 I7) (E (a4 (F (F (I e4))) Q3) a5))))) dS
lemma Pi:X te aN 8:=U (I (F (I e4))) v4
lemma pV:X rn ay 6:=U (G (F (I e4))) v9
lemma Pj:X s2 ay 6:=U (H (I (I e4))) C1
lemma pW:X ur ay 7:=U (F (I (I e4))) C0
lemma dT:a6 aa5 67194376 939688244 cu ea 0x9249218a28a2 9 [] Hu ay=true:=by decide +kernel
lemma pX:X aa5 ay 9:=d4 (F (G p4)) (E pV (E Pj (E I9 (E Od (E pW (E An (E Na (E Ac a5)))))))) dT
lemma pY:X 10385895 aN 9:=U (I (I (I e4))) pX
lemma pZ:X sw aN 6:=U (G (I (I e4))) C1
lemma qA:X 153920 aN 4:=U (H (G (I e4))) t4
lemma qB:X 10915840 aN 4:=U (F (G (I e4))) i5
lemma qC:X 9850880 aN 4:=U (I (G (I e4))) t4
lemma qD:X 2665 aN 4:=U (G (G (I e4))) s1
lemma qE:X 2275 aN 4:=U (H (H (G e4))) w3
lemma qF:X 9699365 aN 4:=U (F (H (G e4))) i5
set_option maxHeartbeats 0 in
lemma dU:a6 eh rz sl df fj zk 11 [63,4032,cy,db] Hv aN=true:=by decide +kernel
lemma qG:Z eh aN 11 [63,4032,cy,db]:=b9 (I (G p4)) (E Pi (E (Y 2047 B9) (E J6 (E pY (E pZ (E Pe (E D1 (E (Y 2047 u5) (E (Y 2047 I7) (E Su (E qA (E qB (E qC (E qD (E qE (E qF (E (Y 2047 F2) (E (Y 2047 Rs) a5)))))))))))))))))) dU
lemma qH:Z eh aN 11 [63,4032,cy]:=c9 db (I (H (G e4))) pU (c8 (G (H (G e4))) qG)
lemma qI:Z eh aN 11 [63,cy]:=c9 4032 (H (F (G e4))) pR (c8 (F (F (G e4))) qH)
lemma qJ:Z eh aN 11 [cy]:=c9 63 (I (F (G e4))) pN (c8 (G (F (G e4))) qI)
lemma qK:Z eh aN 11 []:=c9 cy (H (I (G e4))) pK (c8 (G (F (F c6))) qJ)
lemma A8:X eh aN 11:=k6 qK
lemma J7:X eh bi 11:=U (F (I (G e4))) A8
lemma qL:Z b4 br 14 br:=g4 g0 g5 (I (I (G e4))) (a4 (G (I (G e4))) J7)
lemma qM:X fc (B 3963) 10:=U (H (G (G e4))) Ch
lemma qN:Z b4 (B 3963) 14 (B 3963):=g4 g0 g5 (F (G (G e4))) qM
lemma qO:Z b4 bo 14 bo:=g4 g0 g5 (I (G (G e4))) G2
lemma Ao:X rd ay 8:=U (G (G (G e4))) v4
lemma qP:X ut ay 9:=U (H (H (H c7))) Oo
lemma Ap:X gn ay 6:=U (F (H (H c7))) n1
lemma dV:a6 pb 79777280 942833920 dm dk 0x8a28a28a2 9 [] Hw ay=true:=by decide +kernel
lemma Pk:X pb ay 9:=d4 (G (G p4)) (E Z3 (E P5 (E E7 (E Ap (E I9 (E Q7 a5)))))) dV
lemma J8:X tq ay 4:=U (I (H (H c7))) s1
lemma qQ:X vj ay 4:=U (G (H (H c7))) l6
lemma Aq:X il ay 4:=U (H (F (H c7))) u6
lemma dW:a6 xg 71919104 439386496 dm ew 0x239249218a0 9 [] Hx ay=true:=by decide +kernel
lemma Pl:X xg ay 9:=d4 (H (H p5)) (E v4 (E I9 (E Nl (E J8 (E qQ (E Aq (E (Y 3839 x8) a5))))))) dW
lemma gV:a6 gz 80309760 ab5 cq ea 0x8a6924861862 11 [] Kx bu=true:=by decide +kernel
lemma qi:Z gz bu 11 []:=b9 (F (H p5)) (E (a4 (G (G (F c4))) Ao) (E (a4 (G (G (F c4))) Pk) (E (a4 (G (G (F c4))) Z5) (E (a4 (G (G (F c4))) Pl) (E (a4 (G (G (F c4))) E7) (E (a4 (G (G (F c4))) Ap) (E (a4 (G (G (F c4))) F3) (E Nq a5)))))))) gV
set_option maxHeartbeats 0 in
lemma gW:a6 gz 80309760 ab5 cq ez ag9 11 [db] Ky ay=true:=by decide +kernel
lemma qj:Z gz ay 11 [db]:=b9 (I (H p5)) (E Ao (E qP (E Pk (E Z5 (E Pl (E Z3 (E P5 (E E7 (E Ap (E Nm (E Nn (E No (E F3 a5))))))))))))) gW
lemma qk:Z gz ay 11 []:=c9 db (H (I (F c4))) qi (c8 (F (H (G c5))) qj)
lemma J9:X gz ay 11:=k6 qk
lemma qR:Z b4 bq 14 bq:=g4 g0 g5 (F (F (H c7))) (a4 (I (F (H c7))) J9)
set_option maxHeartbeats 0 in
lemma dY:a6 mz zu zx di ea 0x9639249248a1 9 [] Hz bL=true:=by decide +kernel
lemma qS:X mz bL 9:=d4 (G (H p5)) (E Pm (E (a4 (F (H (F c5))) T0) (E (a4 (F (H (F c5))) T1) (E (a4 (F (H (F c5))) Cn) (E (a4 (F (H (F c5))) T3) (E (a4 (F (H (F c5))) G4) (E (a4 (F (H (F c5))) B1) (E (Y 3069 Q0) a5)))))))) dY
lemma Pn:X 112347 cb 9:=U (G (F (H c7))) qS
lemma qT:Z b4 cb 14 cb:=g4 g0 g5 (H (I (H c7))) Pn
lemma Po:X lr bd 11:=U (F (I (H c7))) A8
lemma qU:Z b4 cl 14 cl:=g4 g0 g5 (I (I (H c7))) (a4 (G (I (H c7))) Po)
lemma qV:Z b4 bd 14 bd:=g4 g0 g5 (H (G (H c7))) Po
lemma qW:Z b4 cm 14 cm:=g4 g0 g5 (F (G (H c7))) (a4 (G (H (G c4))) J7)
lemma qX:X wm ch 10:=U (I (G (H c7))) Cm
lemma qY:Z b4 ch 14 ch:=g4 g0 g5 (G (G (H c7))) qX
lemma qZ:Z b4 bx 14 bx:=g4 g0 g5 (H (H (F c7))) (a4 (H (F (I e4))) A8)
lemma rA:Z b4 bu 14 bu:=g4 g0 g5 (F (H (F c7))) (a4 (G (G (F c4))) J9)
lemma dZ:a6 aa4 79777801 959873076 cr 32 32 11 [] Ia bn=true:=by decide +kernel
lemma rB:X aa4 bn 11:=d4 (H (F p5)) (E Cm a5) dZ
lemma rC:Z b4 bn 14 bn:=g4 g0 g5 (I (H (F c7))) rB
lemma rD:X fe bz 10:=U (G (H (F c7))) G2
lemma rE:Z b4 bz 14 bz:=g4 g0 g5 (H (F (F c7))) rD
lemma rF:X vb bg 8:=U (F (F (F c7))) v4
lemma rG:X mi bg 4:=U (I (F (F c7))) s1
lemma Pq:X ae2 bg 4:=U (G (F (F c7))) i5
lemma eA:a6 nv 79777793 823525428 cu er 0x249249249228a0 9 [] Ib bg=true:=by decide +kernel
lemma Pr:X nv bg 9:=d4 (F (F p5)) (E rF (E Ck (E Sy (E S3 (E Ci (E rG (E Pq (E Sz (E Ar a5))))))))) eA
lemma As:X xo ay 4:=U (H (I (F c7))) i5
lemma K0:X s9 ay 4:=U (F (I (F c7))) i5
lemma At:X o7 ay 4:=U (I (I (F c7))) i5
lemma Au:X xn ay 4:=U (G (I (F c7))) i5
lemma R4:X li ay 4:=U (H (G (F c7))) i5
lemma eB:a6 af3 67633153 51642822 af8 2080 2145 6 [] Ic ay=true:=by decide +kernel
lemma rH:X af3 ay 6:=d4 (I (F p5)) (E As (E Au a5)) eB
lemma eC:a6 ad8 71304193 286523732 iy eo 0x8a1861 6 [] Id ay=true:=by decide +kernel
lemma rI:X ad8 ay 6:=d4 (G (F p5)) (E K0 (E At (E R4 (E (Y 3839 A5) a5)))) eC
lemma Qm:X 85196805 bc 4:=U (F (G (F c7))) i5
lemma Qn:X af5 bc 4:=U (I (G (F c7))) i5
lemma gP:a6 fx 71828481 rj mo eb 0x924924924924922 9 [] Kr bR=true:=by decide +kernel
lemma qa:Z fx bR 9 []:=b9 (H (I p5)) (E (a4 (G (G (F c7))) n1) (E (a4 (G (G (F c7))) As) (E (a4 (G (G (F c7))) K0) (E (a4 (G (G (F c7))) At) (E (a4 (G (G (F c7))) Au) (E (a4 (G (G (F c7))) R4) (E (a4 (G (G (F c7))) t4) (E (a4 (H (H (I c7))) K8) (E (a4 (H (H (I c7))) Qm) (E (a4 (H (H (I c7))) Qn) a5)))))))))) gP
set_option maxHeartbeats 0 in
lemma gQ:a6 fx 71828481 rj mo eb 0x8a2924924924922 9 [dc] Ks ay=true:=by decide +kernel
lemma qb:Z fx ay 9 [dc]:=b9 (F (I p5)) (E n1 (E As (E K0 (E At (E Au (E R4 (E i5 (E t4 (E rH (E rI a5)))))))))) gQ
lemma qc:Z fx ay 9 []:=c9 dc (F (H (I c7))) qa (c8 (G (F (H d0))) qb)
lemma F7:X fx ay 9:=k6 qc
lemma Ps:X ff bg 9:=U (I (H (I c7))) F7
lemma Pt:X fv bg 9:=U (G (H (I c7))) Ph
lemma Av:a7 jf 5:=a9 (U (H (F (I c7))) (a1 n0))
lemma R5:a7 ob 6:=a9 (U (F (F (I c7))) (a1 x9))
lemma Pv:a7 2622090 3:=a9 (U (I (F (I c7))) (a1 A5))
lemma Px:a7 fm 3:=a9 (U (G (F (I c7))) (a1 A5))
lemma hJ:a6 fa pc oc ej eb 0x7e49249218628a2 8 [] Lh ay=true:=by decide +kernel
lemma q10:Z fa ay 8 []:=b9 (I (I p5)) (E (Y 3839 Av) (E (Y 3839 S6) (E (Y 3839 n0) (E (Y 3839 R5) (E (Y 3839 Aj) (E (Y 3839 Pu) (E (Y 3839 Pv) (E (Y 3839 Pw) (E (Y 3839 Px) (E v4 a5)))))))))) hJ
lemma iL:a6 fa pc oc ej dn 0x238e4862 8 [ct] Mb be=true:=by decide +kernel
lemma q1x:Z fa be 8 [ct]:=b9 (G (I p5)) (E (Y 3967 n0) (E (Y 3967 R5) (E (Y 3967 Px) (E R0 (E Ai a5))))) iL
lemma iT:a6 fa pc oc ej eo 0x823862 8 [cx,ct] Mj aF=true:=by decide +kernel
lemma q1H:Z fa aF 8 [cx,ct]:=b9 (H (G p5)) (E (Y 3071 Av) (E (Y 3071 R5) (E L4 (E w6 a5)))) iT
lemma iU:a6 fa pc oc ej dk 0x9218628a2 8 [cx,ct,de] Mk V=true:=by decide +kernel
lemma q1I:Z fa V 8 [cx,ct,de]:=b9 (F (G p5)) (E (a1 Av) (E (a1 S6) (E (a1 n0) (E (a1 R5) (E (a1 Aj) (E (a1 Pv) a5)))))) iU
lemma q1y:Z fa V 8 [cx,ct]:=c9 de (H (H (G d0))) q1H (c8 (H (I (I c7))) q1I)
lemma q11:Z fa V 8 [ct]:=c9 cx (I (I (H c6))) q1x (c8 (F (I (I c7))) q1y)
lemma q12:Z fa V 8 []:=c9 ct (H (I (H c6))) q10 (c8 (I (I (I c7))) q11)
lemma Aw:a7 fa 8:=a9 (k6 q12)
lemma y1:a7 me 8:=a9 (U (G (I (I c7))) (a1 Aw))
lemma Ax:a7 vp 8:=a9 (U (H (G (I c7))) (a1 y1))
lemma Py:a7 ab9 8:=a9 (U (F (G (I c7))) (a1 Aw))
lemma F9:a7 vf 5:=a9 (U (I (G (I c7))) (a1 w4))
lemma zF:X vc bg 4:=U (G (G (I c7))) w3
lemma Qe:X o9 bi 8:=U (H (H (G c7))) C4
lemma Ba:X o8 bi 8:=U (F (H (G c7))) C4
lemma fM:a6 dg el ed cr 2080 2145 10 [] Jo bi=true:=by decide +kernel
lemma vX:Z dg bi 10 []:=b9 (I (G p5)) (E Qe (E Ba a5)) fM
lemma vY:X ir ck 8:=U (I (H (G c7))) D2
lemma fN:a6 dg el ed cr 32 33 10 [cp] Jp ck=true:=by decide +kernel
lemma vZ:Z dg ck 10 [cp]:=b9 (G (G p5)) (E vY a5) fN
lemma wA:X ir cl 8:=U (G (H (G c7))) D2
lemma fO:a6 dg el ed cr 32 33 10 [63,cp] Jq cl=true:=by decide +kernel
lemma wB:Z dg cl 10 [63,cp]:=b9 (H (H p6)) (E wA a5) fO
lemma wC:X ir cc 8:=U (H (F (G c7))) C8
lemma fP:a6 dg el ed cr 32 33 10 [63,cy,cp] Jr cc=true:=by decide +kernel
lemma wD:Z dg cc 10 [63,cy,cp]:=b9 (F (H p6)) (E wC a5) fP
lemma wE:X im bv 8:=U (F (F (G c7))) Z6
lemma fQ:a6 dg el ed cr 32 33 10 [63,4032,cy,cp] Js bv=true:=by decide +kernel
lemma wF:Z dg bv 10 [63,4032,cy,cp]:=b9 (I (H p6)) (E wE a5) fQ
lemma wG:X ir bz 8:=U (I (F (G c7))) C8
lemma fR:a6 dg el ed cr 32 33 10 [63,4032,cy,dc,cp] Jt bz=true:=by decide +kernel
lemma wH:Z dg bz 10 [63,4032,cy,dc,cp]:=b9 (G (H p6)) (E wG a5) fR
lemma Qj:a7 oj 5:=a9 (U (G (F (G c7))) (a1 y2))
lemma Be:a7 nd 5:=a9 (U (H (I (G c7))) (a1 C9))
lemma K3:a7 wd 5:=a9 (U (F (I (G c7))) (a1 w4))
lemma Bf:a7 xk 6:=a9 (U (I (I (G c7))) (a1 x9))
lemma K4:a7 gf 6:=a9 (U (G (I (G c7))) (a1 x9))
lemma tG:a7 vi 3:=a9 (U (H (G (G c7))) (a1 A5))
lemma Bg:a7 ug 4:=a9 (U (F (G (G c7))) (a1 Mr))
lemma Qk:a7 ac7 4:=a9 (U (I (G (G c7))) (a1 Bg))
lemma hB:a6 dw kt ik cu eb 0x8239248618a28a2 8 [] Lc ay=true:=by decide +kernel
lemma qr:Z dw ay 8 []:=b9 (H (F p6)) (E (Y 3839 Qj) (E (Y 3839 K2) (E (Y 3839 Be) (E (Y 3839 K3) (E (Y 3839 Bf) (E (Y 3839 K4) (E (Y 3839 tG) (E (Y 3839 Nt) (E (Y 3839 Qk) (E C0 a5)))))))))) hB
lemma iK:a6 dw kt ik cu ln 0x218e2 8 [ct] Ma aF=true:=by decide +kernel
lemma q1v:Z dw aF 8 [ct]:=b9 (F (F p6)) (E (Y 3071 K2) (E S4 (E D3 a5))) iK
lemma iS:a6 dw kt ik cu eo 0x8e3861 8 [ct,de] Mi az=true:=by decide +kernel
lemma q1F:Z dw az 8 [ct,de]:=b9 (I (F p6)) (E (Y 4031 Bf) (E (Y 4031 K4) (E Ab (E F4 a5)))) iS
lemma iV:a6 dw kt ik cu eo 0x861862 8 [cv,ct,de] Ml bi=true:=by decide +kernel
lemma q1J:Z dw bi 8 [cv,ct,de]:=b9 (G (F p6)) (E (Y 3583 K3) (E (Y 3583 Bf) (E (Y 3583 K4) (E Oc a5)))) iV
lemma iW:a6 dw kt ik cu dn aa8 8 [cv,ct,cp,de] Mm V=true:=by decide +kernel
lemma q1K:Z dw V 8 [cv,ct,cp,de]:=b9 (H (I p6)) (E (a1 Qj) (E (a1 K2) (E (a1 Be) (E (a1 K3) (E (a1 Qk) a5))))) iW
lemma q1G:Z dw V 8 [cv,ct,de]:=c9 cp (H (G (H c6))) q1J (c8 (G (G (G c7))) q1K)
lemma q1w:Z dw V 8 [ct,de]:=c9 cv (H (I (I c4))) q1F (c8 (H (H (H e8))) q1G)
lemma qs:Z dw V 8 [ct]:=c9 de (H (H (G d0))) q1v (c8 (F (H (H e8))) q1w)
lemma qt:Z dw V 8 []:=c9 ct (H (I (H c6))) qr (c8 (I (I (I c7))) qs)
lemma Bh:a7 dw 8:=a9 (k6 qt)
lemma K6:a7 lk 8:=a9 (U (I (H (H e8))) (a1 Bh))
lemma wI:X 798723 az 4:=U (G (H (H e8))) u6
lemma Bn:a7 rl 5:=a9 (U (H (F (H e8))) (a1 n0))
set_option maxHeartbeats 0 in
lemma fS:a6 dg el ed cr ea 0x9249659618a2 10 [63,4032,cy,db,dc,cp] Ju az=true:=by decide +kernel
lemma wJ:Z dg az 10 [63,4032,cy,db,dc,cp]:=b9 (F (I p6)) (E (Y 4031 y0) (E (Y 4031 I8) (E (Y 4031 K6) (E J4 (E F4 (E wI (E (Y 4031 K9) (E (Y 4031 Bn) a5)))))))) fS
lemma wK:Z dg az 10 [63,4032,cy,dc,cp]:=c9 db (F (F (H e8))) wH (c8 (I (F (H e8))) wJ)
lemma wL:Z dg az 10 [63,4032,cy,cp]:=c9 dc (I (F (H d0))) wF (c8 (G (F (H e8))) wK)
lemma wM:Z dg az 10 [63,cy,cp]:=c9 4032 (H (F (H d0))) wD (c8 (H (I (H e8))) wL)
lemma wN:Z dg az 10 [63,cp]:=c9 cy (F (I (H e8))) wB (c8 (I (I (H e8))) wM)
lemma wO:Z dg az 10 [cp]:=c9 63 (G (I (H e8))) vZ (c8 (H (G (H e8))) wN)
lemma Qg:X jc ay 4:=U (F (G (H e8))) l6
lemma vG:X 352407573 bd 5:=U (I (G (H e8))) B0
lemma Rc:X 5591061 bd 5:=U (G (G (H e8))) B0
lemma Rd:X ad7 bd 5:=U (H (H (F e8))) B0
lemma fG:a6 s8 71389185 ae3 em ln 0x21861 7 [] Ji bd=true:=by decide +kernel
lemma R7:X s8 bd 7:=d4 (I (I p6)) (E vG (E Rc (E Rd a5))) fG
lemma gX:a6 dw kt ik cu dk 0x863924922 9 [] Kz bq=true:=by decide +kernel
lemma ql:Z dw bq 9 []:=b9 (G (I p6)) (E (a4 (I (F (H c7))) P4) (E (a4 (I (F (H c7))) A7) (E (a4 (I (F (H c7))) Qg) (E (a4 (I (F (H c7))) Aq) (E (Y 3835 K3) (E (a4 (F (H (F e8))) R7) a5)))))) gX
lemma sX:X vi ay 4:=U (I (H (F e8))) t4
set_option maxHeartbeats 0 in
lemma gY:a6 dw kt ik cu dq 0x8e3924924924924862 9 [cy] La ay=true:=by decide +kernel
lemma qm:Z dw ay 9 [cy]:=b9 (H (G p6)) (E P4 (E C0 (E A7 (E sX (E Ac (E F3 (E Qg (E K0 (E R4 (E Aq (E (Y 3839 K2) (E (Y 3839 K3) a5)))))))))))) gY
lemma qn:Z dw ay 9 []:=c9 cy (H (G (F c4))) ql (c8 (G (F (F c6))) qm)
lemma R6:X dw ay 9:=k6 qn
lemma Qu:X dw aF 9:=U (G (H (F e8))) R6
lemma wP:X lk be 9:=U (H (F (F e8))) Qu
lemma Qp:X ff be 9:=U (F (F (F e8))) F7
lemma fT:a6 dg el ed cr 2080 2080 10 [cv,cp] Jv be=true:=by decide +kernel
lemma wQ:Z dg be 10 [cv,cp]:=b9 (F (G p6)) (E wP (E Qp a5)) fT
lemma Qh:X lk ay 9:=U (I (F (F e8))) R6
lemma Qt:X ff ay 9:=U (G (F (F e8))) F7
lemma fU:a6 dg el ed cr 2080 2080 10 [cv,cx,cp] Jw ay=true:=by decide +kernel
lemma wR:Z dg ay 10 [cv,cx,cp]:=b9 (I (G p6)) (E Qh (E Qt a5)) fU
lemma fV:a6 dg el ed cr 32 33 10 [cv,cx,ct,cp] Jx bk=true:=by decide +kernel
lemma wS:Z dg bk 10 [cv,cx,ct,cp]:=b9 (G (G p6)) (E Al a5) fV
lemma Rh:X o8 bl 8:=U (H (I (F e8))) v4
lemma fW:a6 dg el ed cr 32 33 10 [63,cv,cx,ct,cp] Jy bl=true:=by decide +kernel
lemma wT:Z dg bl 10 [63,cv,cx,ct,cp]:=b9 (H (H n5)) (E Rh a5) fW
lemma Bb:X ff bc 9:=U (F (I (F e8))) F7
lemma fX:a6 dg el ed cr 32 32 10 [63,4032,cv,cx,ct,cp] Jz bc=true:=by decide +kernel
lemma wU:Z dg bc 10 [63,4032,cv,cx,ct,cp]:=b9 (F (H n5)) (E Bb a5) fX
lemma Bl:a7 ag3 8:=a9 (U (I (I (F e8))) (a1 Nu))
lemma Qr:a7 ae5 8:=a9 (U (G (I (F e8))) (a1 Bl))
lemma Bj:a7 ac4 5:=a9 (U (H (G (F e8))) (a1 y2))
lemma Ri:a7 tn 5:=a9 (U (F (G (F e8))) (a1 y2))
lemma F8:a7 rk 5:=a9 (U (I (G (F e8))) (a1 t0))
lemma Rj:a7 ae6 4:=a9 (U (G (G (F e8))) (a1 Bg))
lemma Rk:a7 af1 3:=a9 (U (H (H (I e8))) (a1 J1))
lemma Rl:a7 ae9 3:=a9 (U (F (H (I e8))) (a1 J1))
lemma gL:a6 dg el ed cr wq wp 10 [63,4032,dc,cv,cx,ct,cp] Kn bg=true:=by decide +kernel
lemma zU:Z dg bg 10 [63,4032,dc,cv,cx,ct,cp]:=b9 (I (H n5)) (E (Y 4087 y0) (E (Y 4087 I8) (E (Y 4087 Qr) (E (Y 4087 Bl) (E (Y 4087 K6) (E (Y 4087 y2) (E (Y 4087 Bj) (E (Y 4087 Ri) (E (Y 4087 F9) (E (Y 4087 R2) (E (Y 4087 F8) (E (Y 4087 x7) (E (Y 4087 x8) (E (Y 4087 Bn) (E (Y 4087 K9) (E (Y 4087 K4) (E (Y 4087 Rj) (E (Y 4087 Rk) (E (Y 4087 Rl) (E Ps a5)))))))))))))))))))) gL
lemma Re:X af2 bd 7:=U (I (H (I e8))) R7
lemma Rf:X af4 bd 5:=U (G (H (I e8))) B0
lemma iG:a6 dg el ed cr dn 0x248a48a2 10 [63,4032,db,dc,cv,cx,ct,cp] Lw bd=true:=by decide +kernel
lemma q1r:Z dg bd 10 [63,4032,db,dc,cv,cx,ct,cp]:=b9 (G (H n5)) (E (Y 4091 y0) (E (Y 4091 I8) (E (Y 4091 x7) (E Re (E Rf a5))))) iG
def Ex:List J:=[⟨15,0x3fff00000003ff,0x410101030c0000411100063,0x3fff000000039c,0x410101030ffff041110039c,0x410101030c0000411100000,xq,0,xq,0x41040000001041041041041⟩,⟨960,0xfc000000000fc00,0x18606060c003830822211c04,0xfc000000000e000,0x18606060cfc383082221e004,0x18606060c003830822210004,xp,0,xp,0x1041041040001040041041⟩,⟨61440,0xffffff00000000fff0000,0x208000000000040004422080,0xffffff00000000bbd0000,0x208ffffff00004000bbd2080,0x208000000000040000002080,ab3,0,ab3,0x1041040001041041041041041041⟩,⟨0x3c0000,0x3f0000000000003f0000000,0xc0018383030c1811c8044108,0x3f000000000000230000000,0xc3f18383030c181238044108,0xc0018383030c181008044108,ag8,0,ag8,0x1041041001040001040001040040⟩,⟨0xf000000,0xfc000000000000fc00000000,0x30e0c0c0c3060e200888210,0xfc0000000000001c00000000,0xff0e0c0c0c30601e00888210,0x30e0c0c0c30600200888210,ab4,0,ab4,0x1041040040001040000001001001⟩,⟨0x1041041,0xff0007f00000f001f,0x4922a4a005148020400d041c,0xff0007f0000020003,0x4922a4aff514ff2040020403,0x4922a4a00514802040000400,zz,0,zz,0x1040041040040040041041041041⟩,⟨0x2082082,0x3f00ff000000003f0f00000,0x140450045861214230b00821,0x3f00ff000000001c0400000,0x17f45ff458612141c0400821,0x140450045861214000000821,xt,0,xt,0x41001001041001040041041040⟩,⟨0x4104104,0xfc0ff000000000fc0f000000,0x500151a28a0a1c8b001042,0xfc0ff000000000e004000000,0xfc5ff151a28a0ae084001042,0x500151a28a0a0080001042,zm,0,zm,0x1001040041001041001001041001⟩,⟨0x8208208,0xfff80000000ffe0,0xa2890a0a000054810442e380,0xfff800000001c60,0xa2890a0a0fffd48104421c60,0xa2890a0a0000548104420000,0,0,0,0x1041041041041041041041041041⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxRecDepth 100000 in
lemma aC:Ex=j2 dg el Lx V:=by rfl
noncomputable abbrev aS:=v7 dg el ed cr ei
abbrev Y5:=q6 cr ei ww 10 [63,4032,cy,db,dc,cv,cx,ct,cp] dg Ex
abbrev P0:=Y5.flatMap (fun s=>m5 dg cr ei 9 (true,s))
noncomputable abbrev O9:=E3 dg el ed cr ei 9
set_option maxHeartbeats 0 in
lemma Zt:(P0.take 15).all (O9)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Zu:((P0.drop 15).take 23).all (O9)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Zv:(P0.drop 38).all (O9)=true:=by decide +kernel
lemma aI:P0.all (O9)=true:=y3 Zt (i9 Zu Zv)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma iH:Y5.all (aS 10)=true:=M4 dg el ed cr ei 7 Y5 (by decide +kernel) aI
lemma q1s:Z dg V 10 [63,4032,cy,db,dc,cv,cx,ct,cp]:=Dc aC (H (F n5)) (E (a1 y0) (E (a1 I8) (E (a1 Qr) (E (a1 Bl) (E (a1 K6) (E (a1 y2) (E (a1 Bj) (E (a1 Ri) (E (a1 F9) (E (a1 R2) (E (a1 F8) (E (a1 x7) (E (a1 x8) (E (a1 Bn) (E (a1 K9) (E (a1 K4) (E (a1 Rj) (E (a1 Rk) (E (a1 Rl) a5))))))))))))))))))) iH
lemma zV:Z dg V 10 [63,4032,db,dc,cv,cx,ct,cp]:=c9 cy (I (F (F c6))) q1r (c8 (H (F (I e8))) q1s)
lemma wV:Z dg V 10 [63,4032,dc,cv,cx,ct,cp]:=c9 db (I (H (F c6))) zU (c8 (F (F (I e8))) zV)
lemma wW:Z dg V 10 [63,4032,cv,cx,ct,cp]:=c9 dc (F (I (G d0))) wU (c8 (I (F (I e8))) wV)
lemma wX:Z dg V 10 [63,cv,cx,ct,cp]:=c9 4032 (H (H (F c6))) wT (c8 (G (F (I e8))) wW)
lemma wY:Z dg V 10 [cv,cx,ct,cp]:=c9 63 (H (I (I e8))) wS (c8 (F (I (I e8))) wX)
lemma wZ:Z dg V 10 [cv,cx,cp]:=c9 ct (H (I (H c6))) wR (c8 (I (I (I e8))) wY)
lemma xA:Z dg V 10 [cv,cp]:=c9 cx (I (I (H c6))) wQ (c8 (G (I (I e8))) wZ)
lemma xB:Z dg V 10 [cp]:=c9 cv (H (I (I c4))) wO (c8 (I (G (G d0))) xA)
lemma xC:Z dg V 10 []:=c9 cp (H (G (H c6))) vX (c8 (G (G (G d0))) xB)
lemma Rm:a7 dg 10:=a9 (k6 xC)
lemma R8:a7 va 10:=a9 (U (H (G (I e8))) (a1 Rm))
abbrev Et:=j2 b4 dy Ie bg
noncomputable abbrev aL:=v7 b4 dy eg co dt
abbrev iY:List g8:=[⟨0,a0f vt (e9 Et),Et⟩]
set_option maxHeartbeats 0 in
lemma eD:iY.all (aL 14)=true:=by decide +kernel
lemma rJ:Z b4 bg 14 bg:=G5 (F (F n5)) (E Pp (E Ps (E Pt (E (Y 4087 B9) (E (Y 4087 C3) (E (Y 4087 J3) (E Ck (E (Y 4087 u5) (E (Y 4087 Ax) (E (Y 4087 Py) (E Pq (E S3 (E Ar (E Q2 (E (Y 4087 My) (E (Y 4087 F9) (E (Y 4087 x7) (E (Y 4087 F1) (E zF (E (Y 4087 R8) (E (Y 4087 K6) a5))))))))))))))))))))) eD
lemma rK:Z b4 (B 3582) 14 (B 3582):=g4 g0 g5 (F (G (I e8))) (a4 (I (G (I e8))) J7)
lemma rL:X fe cg 10:=U (G (G (I e8))) G2
lemma rM:Z b4 cg 14 cg:=g4 g0 g5 (H (H (G e8))) rL
lemma rN:Z b4 cd 14 cd:=g4 g0 g5 (F (H (G e8))) (a4 (G (H (F e4))) A8)
lemma Ay:X lr bk 11:=U (I (H (G e8))) A8
lemma rO:Z b4 (B 3838) 14 (B 3838):=g4 g0 g5 (G (H (G e8))) (a4 (H (F (G e8))) Ay)
lemma eE:a6 ri 71303169 ae3 su 32 34 7 [] If bh=true:=by decide +kernel
lemma K1:X ri bh 7:=d4 (I (F n5)) (E (a4 (G (H (F c4))) S4) a5) eE
lemma rP:X 477102108 bh 7:=U (F (F (G e8))) K1
lemma rQ:X jg bc 4:=U (I (F (G e8))) t4
lemma Pz:X ef bc 4:=U (G (F (G e8))) s1
lemma eF:a6 yl 21546141184 8995733760 em eo 0x8e38e3 8 [] Ig bh=true:=by decide +kernel
lemma rR:X yl bh 8:=d4 (G (F n5)) (E (a4 (G (H (F c4))) Cl) (E (a4 (F (G (H c0))) Sq) (E (a4 (F (G (H c0))) rQ) (E (a4 (F (G (H c0))) Pz) a5)))) eF
lemma eG:a6 ue 21546141192 8995733780 fs dn 0x25961862 10 [] Ih bh=true:=by decide +kernel
lemma Qa:X ue bh 10:=d4 (H (I n5)) (E rP (E C8 (E rR (E (a4 (F (G (H c0))) K8) (E (a4 (F (G (H c0))) Pz) a5))))) eG
lemma rS:X 477218588 (B 3070) 10:=U (H (I (G e8))) Qa
lemma rT:Z b4 (B 3070) 14 (B 3070):=g4 g0 g5 (F (I (G e8))) rS
lemma rU:Z b4 ck 14 ck:=g4 g0 g5 (I (I (G e8))) (a4 (G (I (G e8))) Ay)
lemma rV:Z b4 bk 14 bk:=g4 g0 g5 (H (G (G e8))) Ay
lemma Az:X xd bc 8:=U (F (G (G e8))) Al
lemma rW:X 352322901 bh 7:=U (I (G (G e8))) K1
lemma eH:a6 ad5 67109889 318767574 af8 32 32 8 [] Ii bh=true:=by decide +kernel
lemma rX:X ad5 bh 8:=d4 (F (I n5)) (E rW a5) eH
lemma rY:X 654313959 bt 8:=U (G (G (G e8))) rX
lemma eI:a6 fa pc oc ej 32 32 9 [] Ij ay=true:=by decide +kernel
lemma rZ:X fa ay 9:=d4 (I (I n5)) (E C4 a5) eI
lemma sA:X uv aN 9:=U (H (H (H e0))) rZ
lemma sB:X uy aN 7:=U (F (H (H e0))) C0
lemma sC:a7 6817408 3:=a9 (U (I (H (H e0))) (a1 Tc))
lemma eJ:a6 ad1 4720128 438304896 gp 32 33 5 [] Ik bh=true:=by decide +kernel
lemma sD:X ad1 bh 5:=d4 (G (I n5)) (E (Y 3055 sC) a5) eJ
lemma eK:a6 ob 4720136 438304914 di 32 33 7 [] Il bh=true:=by decide +kernel
lemma sE:X ob bh 7:=d4 (H (G n5)) (E sD a5) eK
lemma sF:X ux bt 7:=U (G (H (H e0))) sE
lemma Qb:a7 L9 5:=a9 (U (H (F (H e0))) (a1 n0))
lemma eL:a6 L8 6509559809 1124073926 iy 32 32 6 [] Im ay=true:=by decide +kernel
lemma sG:X L8 ay 6:=d4 (F (G n5)) (E (Y 3839 Qb) a5) eL
lemma sH:X 596379875 aN 6:=U (F (F (H e0))) sG
lemma eM:a6 ad9 4719616 319029440 su 0 0 4 [] In bh=true:=by decide +kernel
lemma sI:X ad9 bh 4:=d4 (I (G n5)) a5 eM
lemma sJ:X 596379840 bt 4:=U (I (F (H e0))) sI
lemma eN:a6 xe 8915465 723779810 ej eo 0x922861 9 [] Io bt=true:=by decide +kernel
lemma Qc:X xe bt 9:=d4 (G (G n5)) (E (a4 (G (F (H e0))) sB) (E sF (E (a4 (G (F (H e0))) sH) (E sJ a5)))) eN
lemma sK:X 732871360 bt 9:=U (H (I (H e0))) Qc
lemma Qd:X ac1 aN 4:=U (F (I (H e0))) M0
lemma eO:a6 ec jd ij dd dn 0x278a28e3 12 [] Ip bt=true:=by decide +kernel
lemma sL:Z ec bt 12 []:=b9 (H (H n6)) (E (a4 (I (I (H e0))) Az) (E rY (E (a4 (G (F (H e0))) sA) (E sK (E (a4 (G (F (H e0))) Qd) a5))))) eO
lemma sM:X 721599211 ci 9:=U (G (I (H e0))) Qc
lemma eP:a6 ec jd ij dd dn aa9 12 [cs] Iq ci=true:=by decide +kernel
lemma sN:Z ec ci 12 [cs]:=b9 (F (H n6)) (E (a4 (H (G (H e0))) Az) (E (a4 (F (G (H e0))) Qe) (E (a4 (F (G (H e0))) Ba) (E sM (E (a4 (H (G (H e0))) Bb) a5))))) eP
lemma sO:X 238551054 bw 7:=U (I (G (H e0))) K1
lemma sP:X 238551936 bw 7:=U (G (G (H e0))) K1
lemma sQ:X 119275527 bw 7:=U (H (H (F e0))) K1
lemma sR:X rl bc 6:=U (F (H (F e0))) v9
lemma sS:X so be 6:=U (I (H (F e0))) n1
lemma eQ:a6 ff 67633673 187957702 mo dn 0x238e28a2 10 [] Ir bw=true:=by decide +kernel
lemma Bc:X ff bw 10:=d4 (I (H n6)) (E sO (E sP (E sQ (E (a4 (G (H (F e0))) sR) (E (a4 (H (F (F e0))) sS) a5))))) eQ
lemma Qf:X o3 bv 10:=U (F (F (F e0))) Bc
lemma eR:a6 ec jd ij dd 32 33 12 [cp,cs] Is bv=true:=by decide +kernel
lemma sT:Z ec bv 12 [cp,cs]:=b9 (G (H n6)) (E Qf a5) eR
lemma eS:a6 ec jd ij dd 32 33 12 [cv,cp,cs] It bw=true:=by decide +kernel
lemma sU:Z ec bw 12 [cv,cp,cs]:=b9 (H (F n6)) (E Bc a5) eS
lemma eT:a6 ac5 wf 456393152 0x3ffffffffffff 32 32 9 [] Iu ay=true:=by decide +kernel
lemma sV:X ac5 ay 9:=d4 (F (F n6)) (E v4 a5) eT
lemma sW:X 788532207 ay 9:=U (I (F (F e0))) sV
lemma Bd:X o3 bc 9:=U (G (F (F e0))) F7
lemma sY:X gn bR 7:=U (H (I (F e0))) Z2
lemma sZ:X rf ay 4:=U (F (I (F e0))) i5
lemma tA:X vh ay 4:=U (I (I (F e0))) i5
lemma eU:a6 ec jd ij dd dq 0x9269e79e78e49628a2 12 [cv,cx,cp,cs] Iv bR=true:=by decide +kernel
lemma tB:Z ec bR 12 [cv,cx,cp,cs]:=b9 (I (F n6)) (E (a4 (G (G (F c7))) sW) (E (a4 (H (H (I c7))) Bd) (E (a4 (G (G (F c7))) Qh) (E (a4 (G (G (F c7))) Pj) (E (a4 (G (G (F c7))) C0) (E (Y 3823 y1) (E (a4 (G (G (F c7))) sZ) (E (a4 (G (G (F c7))) tA) (E (a4 (G (G (F c7))) Ol) (E (a4 (G (G (F c7))) Om) (E (Y 3823 t0) (E sY a5)))))))))))) eU
lemma tC:X rd bc 8:=U (G (I (F e0))) C4
lemma tD:X s2 bc 6:=U (H (G (F e0))) v9
lemma tE:X gn bc 6:=U (F (G (F e0))) v9
lemma tF:a7 uv 8:=a9 (U (I (G (F e0))) (a1 y1))
lemma K5:a7 nx 8:=a9 (U (G (G (F e0))) (a1 Bh))
lemma Ql:a7 s3 8:=a9 (U (H (H (I e0))) (a1 K5))
lemma tH:X 603982116 bc 4:=U (F (H (I e0))) i5
lemma tI:X vc bc 4:=U (I (H (I e0))) w3
lemma tJ:X jc bc 4:=U (G (H (I e0))) s0
lemma tK:X vj bc 4:=U (H (F (I e0))) s0
lemma tL:a7 630607872 5:=a9 (U (F (F (I e0))) (a1 l5))
lemma tM:a7 234938382 5:=a9 (U (I (F (I e0))) (a1 t0))
lemma tN:a7 596520995 6:=a9 (U (G (F (I e0))) (a1 x9))
lemma zC:a7 187478027 6:=a9 (U (H (I (I e0))) (a1 Bx))
lemma zD:a7 ux 6:=a9 (U (F (I (I e0))) (a1 K7))
lemma zE:a7 uy 6:=a9 (U (I (I (I e0))) (a1 Bx))
def Eu:List J:=[⟨47,0xffffc00000000000fff,0xc060300c0301c060700000082084200401c7,0xffffc00000000000e38,0xc060300c0301c0607ffffc08208420040e38,0xc060300c0301c06070000008208420040000,vr,0,vr,0x41041000040000001041041041041001041001⟩,⟨3008,0x3ffff0000000000000fff000,0x30380c0300c06000000380c10010841387008,0x3ffff0000000000000c78000,0x30380c0300c063ffff0380c10010841c78008,0x30380c0300c06000000380c10010841000008,vk,0,vk,0x41000041000041000000040000001041041041⟩,⟨0x2f000,0xfffffffc00000000000007fff000000,0xc040300000000008080403000403186408200,0xfffffffc00000000000004e79000000,0xc04030fffffffc08080403000404e79408200,0xc040300000000008080403000400000408200,tx,0,tx,0x41041041040040040001041041000000000⟩,⟨0xbc0000,0x3ffff0000000000000000007ff8000000000,0x30000000c0701807030180c0238e4008010410,0x3ffff0000000000000000004718000000000,0x303ffff0c0701807030180c02471c008010410,0x30000000c0701807030180c020004008010410,vq,0,vq,0x41041000001001041001001041041040041040⟩,⟨0x1041041,0xffc0000007fc0000001f00003f,0x11088441509400090502880040820019081038,0xffc0000007fc00000006000007,0x110884415094ffc905028ffc40820006081007,0x11088441509400090502880040820000081000,tz,0,tz,0x40041001001040001040001040041000041001⟩,⟨0x2082082,0x1ff003ff000000000000001f83e0000000,0x2512002240022502814110480118260102041,0x1ff003ff000000000000000e0180000000,0x2513ff227ff225028141104800e0180102041,0x2512002240022502814110480000000102041,ty,0,ty,0x1041040040001040000001041001000041040⟩,⟨0x4104104,0x3fc0000ffc00000000000003f8007c00000000,0x2409000290c824221204839044c00204082,0x3fc0000ffc00000000000003c0003000000000,0x3fc2409ffc290c824221204bc1043000204082,0x2409000290c824221204801040000204082,tw,0,tw,0x41041041041041041041040041041041⟩,⟨0x8208208,0x1ffff8000000000003ffc0,0x24240904814050248000029102081082038e00,0x1ffff800000000000071c0,0x24240904814050249ffffa91020810820071c0,0x24240904814050248000029102081082000000,vm,0,vm,0x41040041040000000000001001041041040041⟩,⟨dn,0x3fe0000000003fe000000007e00000fc0000,0x88012280a02810010c8442204602104c40104,0x3fe0000000003fe000000003800000380000,0x8bff2280a02813ff0c8442203802104380104,0x88012280a02810010c8442200002104000104,vl,0,vl,0x41001000001040000001040041041041001041⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxRecDepth 100000 in
lemma Zz:Eu=j2 ec jd Iw bc:=by rfl
noncomputable abbrev aM:=v7 ec jd ij dd ek
abbrev Y1:=q6 dd ek tv 12 [cv,cx,ct,cp,cs] ec Eu
abbrev I4:=Y1.flatMap (fun s=>m5 ec dd ek 11 (true,s))
noncomputable abbrev H8:=E3 ec jd ij dd ek 11
set_option maxHeartbeats 0 in
lemma Yz:(I4.take 4).all (H8)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Za:((I4.drop 4).take 6).all (H8)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Zb:((I4.drop 10).take 9).all (H8)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Zc:(I4.drop 19).all (H8)=true:=by decide +kernel
lemma aE:I4.all (H8)=true:=y3 Yz (i9 Za (i9 Zb Zc))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma eV:Y1.all (aM 12)=true:=M4 ec jd ij dd ek 9 Y1 (by decide +kernel) aE
lemma tO:Z ec bc 12 [cv,cx,ct,cp,cs]:=Dc Zz (G (F n6)) (E Qi (E tC (E Bd (E Bb (E tD (E tE (E (Y 4079 B9) (E (Y 4079 tF) (E (Y 4079 y1) (E (Y 4079 Ql) (E (Y 4079 K6) (E tH (E tI (E tJ (E Qm (E tK (E Qn (E (Y 4079 J5) (E (Y 4079 tL) (E (Y 4079 tM) (E (Y 4079 R2) (E (Y 4079 F8) (E (Y 4079 tN) (E (Y 4079 zC) (E (Y 4079 zD) (E (Y 4079 zE) a5)))))))))))))))))))))))))) eV
lemma tP:Z ec bc 12 [cv,cx,cp,cs]:=c9 ct (G (I (I e0))) tB (c8 (H (G (I e0))) tO)
lemma tQ:Z ec bc 12 [cv,cp,cs]:=c9 cx (F (G (I e0))) sU (c8 (I (G (I e0))) tP)
lemma tR:Z ec bc 12 [cp,cs]:=c9 cv (G (G (I e0))) sT (c8 (H (H (G e0))) tQ)
lemma tS:Z ec bc 12 [cs]:=c9 cp (F (H (G e0))) sN (c8 (I (H (G e0))) tR)
lemma tT:Z ec bc 12 []:=c9 cs (G (H (G e0))) sL (c8 (H (F (G e0))) tS)
lemma Bi:X ec bc 12:=k6 tT
lemma tU:Z b4 ci 14 ci:=g4 g0 g5 (F (F (G e0))) (a4 (H (G (H e0))) Bi)
lemma tV:Z b4 bw 14 bw:=g4 g0 g5 (I (F (G e0))) Bc
lemma tW:Z b4 bt 14 bt:=g4 g0 g5 (G (F (G e0))) (a4 (I (I (H e0))) Bi)
lemma tX:Z b4 bR 14 bR:=g4 g0 g5 (H (I (G e0))) (a4 (G (G (F c7))) J9)
lemma tY:Z b4 bh 14 bh:=g4 g0 g5 (F (I (G e0))) Qa
lemma tZ:Z b4 bv 14 bv:=g4 g0 g5 (I (I (G e0))) Qf
lemma uA:Z b4 bc 14 bc:=g4 g0 g5 (G (I (G e0))) Bi
lemma uB:Z b4 (B 3581) 14 (B 3581):=g4 g0 g5 (H (G (G e0))) (a4 (F (G (G e0))) J7)
lemma uC:X fc (B 3965) 10:=U (I (G (G e0))) G2
lemma uD:Z b4 (B 3965) 14 (B 3965):=g4 g0 g5 (G (G (G e0))) uC
lemma uE:Z b4 ce 14 ce:=g4 g0 g5 (H (H (H e6))) (a4 (F (H (I e4))) A8)
lemma uF:Z b4 cn 14 cn:=g4 g0 g5 (F (H (H e6))) (a4 (I (H (H e6))) J9)
lemma eW:a6 ad0 79369 453017810 cu 32 32 10 [] Ix cb=true:=by decide +kernel
lemma uG:X ad0 cb 10:=d4 (H (I n6)) (E Pn a5) eW
lemma uH:X 956538489 bL 10:=U (G (H (H e6))) uG
lemma uI:Z b4 bL 14 bL:=g4 g0 g5 (H (F (H e6))) uH
lemma Qo:X yd bl 11:=U (F (F (H e6))) A8
lemma uJ:Z b4 cc 14 cc:=g4 g0 g5 (I (F (H e6))) (a4 (G (H (H d0))) Qo)
lemma uK:Z b4 bl 14 bl:=g4 g0 g5 (G (F (H e6))) Qo
lemma uL:Z b4 bi 14 bi:=g4 g0 g5 (H (I (H e6))) J7
lemma uM:X wm be 9:=U (F (I (H e6))) I6
lemma uN:a7 uk 5:=a9 (U (I (I (H e6))) (a1 w5))
lemma eX:a6 rq 87561 33108 di eo 0x8618a2 7 [] Iy ay=true:=by decide +kernel
lemma Bk:X rq ay 7:=d4 (F (I n6)) (E A7 (E J8 (E (Y 3839 uN) (E (Y 3839 Bj) a5)))) eX
lemma Rt:a7 ze 5:=a9 (U (G (I (H e6))) (a1 l5))
lemma gZ:a6 fh ss tj cu dq 0x8638e39249249218a2 9 [] Lb bj=true:=by decide +kernel
lemma qo:Z fh bj 9 []:=b9 (I (I n6)) (E (a4 (I (G (F c0))) C5) (E (a4 (I (G (F c0))) Q9) (E (a4 (I (G (F c0))) Bk) (E (a4 (I (G (F c0))) A7) (E (a4 (I (G (F c0))) J8) (E (a4 (I (G (F c0))) L2) (E (a4 (I (G (F c0))) s1) (E (a4 (I (G (F c0))) C6) (E (Y 3807 F6) (E (Y 3807 l5) (E (Y 3807 Rt) (E Cc a5)))))))))))) gZ
lemma iM:a6 fh ss tj cu dq 0x8238e39249249218a2 9 [cw] Mc bq=true:=by decide +kernel
lemma q1z:Z fh bq 9 [cw]:=b9 (G (I n6)) (E (a4 (I (F (H c7))) C5) (E (a4 (I (F (H c7))) Q9) (E (a4 (I (F (H c7))) Bk) (E (a4 (I (F (H c7))) A7) (E (a4 (I (F (H c7))) J8) (E (a4 (I (F (H c7))) L2) (E (a4 (I (F (H c7))) s1) (E (a4 (I (F (H c7))) C6) (E (Y 3835 F6) (E (Y 3835 l5) (E (Y 3835 Rt) (E (a4 (F (H (F e8))) Ow) a5)))))))))))) iM
set_option maxHeartbeats 0 in
lemma iN:a6 fh ss tj cu eb 0x8e39249249218a2 9 [cy,cw] Md ay=true:=by decide +kernel
lemma q1A:Z fh ay 9 [cy,cw]:=b9 (H (G n6)) (E C5 (E Q9 (E Bk (E A7 (E J8 (E L2 (E s1 (E C6 (E (Y 3839 F6) (E (Y 3839 l5) a5)))))))))) iN
lemma qp:Z fh ay 9 [cw]:=c9 cy (H (G (F c4))) q1z (c8 (F (G (F c4))) q1A)
lemma qq:Z fh ay 9 []:=c9 cw (I (G (F c4))) qo (c8 (I (G (I e3))) qp)
lemma uO:X fh ay 9:=k6 qq
lemma uQ:X 28991141595 be 9:=U (H (G (H e6))) uO
lemma eY:a6 xf 71829001 456393174 ab0 32 32 10 [] Iz be=true:=by decide +kernel
lemma Qq:X xf be 10:=d4 (F (G n6)) (E Qp a5) eY
lemma uR:X 800852975 be 10:=U (F (G (H e6))) Qq
lemma uS:X 11811205131 be 6:=U (I (G (H e6))) Cg
lemma eZ:a6 yp 23689430017 1392509398 ej dn aa9 8 [] Ja ay=true:=by decide +kernel
lemma uT:X yp ay 8:=d4 (I (G n6)) (E K0 (E i5 (E On (E (Y 3839 l5) (E (Y 3839 Qb) a5))))) eZ
lemma uU:X 255652800 be 8:=U (G (G (H e6))) uT
lemma Qs:a7 yc 8:=a9 (U (H (H (F e6))) (a1 Oz))
abbrev Ev:=j2 b4 dy Jb be
noncomputable abbrev aO:=v7 b4 dy eg co fj
abbrev iZ:List g8:=[⟨0,a0f zj (e9 Ev),Ev⟩]
set_option maxHeartbeats 0 in
lemma fA:iZ.all (aO 14)=true:=by decide +kernel
lemma uV:Z b4 be 14 be:=G5 (G (G n6)) (E uM (E (Y 3967 Y7) (E uQ (E Ot (E (Y 3967 B9) (E uR (E (Y 3967 J3) (E (Y 3967 C3) (E uS (E Ah (E (Y 3967 I7) (E (Y 3967 E8) (E uU (E (Y 3967 Qs) (E Qq (E (Y 3967 P8) (E (Y 3967 J2) (E (Y 3967 C7) a5)))))))))))))))))) fA
lemma uW:Z b4 aN 14 aN:=g4 g0 g5 (F (H (F e6))) A8
lemma uX:X nx ay 9:=U (I (H (F e6))) R6
lemma uY:Z b4 ay 14 ay:=Tw (H (H n7)) (E C4 (E v4 (E uX (E Y8 (E R6 (E Qt (E (Y 3839 C3) (E E7 (E J9 a5))))))))) q1M
lemma Qv:X 7989120 aF 7:=U (G (H (F e6))) x6
lemma Qw:X uw aF 7:=U (H (F (F e6))) x6
lemma uZ:a7 436315776 4:=a9 (U (F (F (F e6))) (a1 Bg))
lemma fB:a6 ac8 4720128 455344320 iy 0 0 5 [] Jd aF=true:=by decide +kernel
lemma vA:X ac8 aF 5:=d4 (F (H n7)) a5 fB
lemma fC:a6 xi 4797952 455377088 cu dn 0x238a3860 8 [] Je aF=true:=by decide +kernel
lemma Qx:X xi aF 8:=d4 (I (H n7)) (E Qw (E Ms (E (Y 3071 uZ) (E vA (E (Y 3071 Y6) a5))))) fC
lemma Bm:X il aF 4:=U (I (F (F e6))) l6
lemma Qy:X 7456512 aF 5:=U (G (F (F e6))) B1
lemma fD:a6 xh 71390720 422871360 cu dn 0x218a28e3 8 [] Jf aF=true:=by decide +kernel
lemma Qz:X xh aF 8:=d4 (G (H n7)) (E Bm (E C2 (E Qy (E (Y 3071 S6) (E Ms a5))))) fD
lemma Rb:X lh bd 7:=U (H (I (F e6))) x6
lemma gR:a6 o5 71923200 ac9 df dk 0x8a5961862 10 [] Kt cb=true:=by decide +kernel
lemma qd:Z o5 cb 10 []:=b9 (H (F n7)) (E (a4 (F (I (F e6))) Qv) (E (a4 (F (I (F e6))) Qx) (E (a4 (F (I (F e6))) Qz) (E (a4 (F (I (F e6))) Bm) (E (a4 (I (I (F e6))) Tm) (E (a4 (I (I (F e6))) Rb) a5)))))) gR
set_option maxHeartbeats 0 in
lemma gS:a6 o5 71923200 ac9 df eb 0x9259659658618a2 10 [cy] Ku aF=true:=by decide +kernel
lemma qe:Z o5 aF 10 [cy]:=b9 (F (F n7)) (E Qv (E w6 (E Qx (E Qz (E Cl (E Oj (E S4 (E C2 (E Bm (E Qy a5)))))))))) gS
lemma qf:Z o5 aF 10 []:=c9 cy (G (I (F e6))) qd (c8 (G (F (F c6))) qe)
lemma vB:X o5 aF 10:=k6 qf
lemma vC:X s3 bg 9:=U (H (G (F e6))) Pr
lemma fE:a6 ev mv lf dh 2080 2145 11 [] Jg bg=true:=by decide +kernel
lemma vD:Z ev bg 11 []:=b9 (I (F n7)) (E Pr (E vC a5)) fE
lemma vE:X tb bl 9:=U (F (G (F e6))) Z7
lemma fF:a6 ev mv lf dh 2080 2146 11 [db] Jh bl=true:=by decide +kernel
lemma vF:Z ev bl 11 [db]:=b9 (G (F n7)) (E Ra (E vE a5)) fF
lemma vH:X 352408917 bd 7:=U (I (G (F e6))) R7
lemma vI:X tm bd 7:=U (G (G (F e6))) x6
lemma vJ:X 369190272 bd 5:=U (H (H (I e6))) B0
lemma vK:X 352408896 bd 5:=U (F (H (I e6))) B1
lemma vL:X 87381 bd 5:=U (I (H (I e6))) B0
lemma vM:X 79059 bd 5:=U (G (H (I e6))) B0
lemma fH:a6 mj 71922689 rj df dq 0x9249249249228a28a2 10 [] Jj bd=true:=by decide +kernel
lemma vN:X mj bd 10:=d4 (H (I n7)) (E Rb (E R7 (E vH (E Re (E vI (E vJ (E Rd (E vK (E Rf (E Rc (E vL (E vM a5)))))))))))) fH
lemma vO:X vb bd 7:=U (H (F (I e6))) w6
lemma vQ:X mg bd 7:=U (F (F (I e6))) w6
lemma fI:a6 ev mv lf dh dn 0x238e38e0 11 [4032,db] Jk bd=true:=by decide +kernel
lemma vR:Z ev bd 11 [4032,db]:=b9 (F (I n7)) (E vN (E (Y 4091 Mw) (E vO (E vQ (E (Y 4091 m6) a5))))) fI
lemma Rg:X fx bc 9:=U (I (F (I e6))) F7
lemma fJ:a6 mj 71922689 rj df 32 32 10 [] Jl bc=true:=by decide +kernel
lemma vS:X mj bc 10:=d4 (I (I n7)) (E Rg a5) fJ
lemma vT:X mj bk 10:=U (G (F (I e6))) vS
lemma vU:a7 ur 6:=a9 (U (H (I (I e6))) (a1 K7))
lemma fK:a6 ev mv lf dh ew 0x248e58a2920 11 [4032,cy,db] Jm bk=true:=by decide +kernel
lemma vV:Z ev bk 11 [4032,cy,db]:=b9 (G (I n7)) (E vT (E Pf (E (Y 4094 Ql) (E (Y 4094 K5) (E (Y 4094 Q8) (E (Y 4094 m6) (E (Y 4094 vU) a5))))))) fK
lemma fL:a6 ev mv lf dh 2080 2145 11 [63,4032,cy,db] Jn bc=true:=by decide +kernel
lemma vW:Z ev bc 11 [63,4032,cy,db]:=b9 (H (G n7)) (E Rg (E Bd a5)) fL
lemma Bo:a7 tb 8:=a9 (U (F (I (I e6))) (a1 Z0))
lemma Bp:a7 nv 8:=a9 (U (I (I (I e6))) (a1 K5))
lemma xD:a7 rm 5:=a9 (U (G (I (I e6))) (a1 P7))
set_option maxHeartbeats 0 in
lemma fY:a6 ev mv lf dh ez ah1 11 [63,4032,cy,db,dc] Ka V=true:=by decide +kernel
lemma xE:Z ev V 11 [63,4032,cy,db,dc]:=b9 (F (G n7)) (E (a1 R8) (E (a1 K5) (E (a1 Bo) (E (a1 Bp) (E (a1 Z0) (E (a1 xD) (E (a1 P7) (E (a1 Ss) (E (a1 n0) (E (a1 E9) (E (a1 Nf) (E (a1 P9) (E (a1 Ng) a5))))))))))))) fY
lemma xF:Z ev V 11 [63,4032,cy,db]:=c9 dc (F (I (G d0))) vW (c8 (H (G (I e6))) xE)
lemma xG:Z ev V 11 [4032,cy,db]:=c9 63 (H (I (I e8))) vV (c8 (F (G (I e6))) xF)
lemma xH:Z ev V 11 [4032,db]:=c9 cy (I (F (F c6))) vR (c8 (I (G (I e6))) xG)
lemma xI:Z ev V 11 [db]:=c9 4032 (H (H (F c6))) vF (c8 (G (G (I e6))) xH)
lemma xJ:Z ev V 11 []:=c9 db (I (H (F c6))) vD (c8 (F (H (G c5))) xI)
lemma xK:a7 ev 11:=a9 (k6 xJ)
lemma xL:X 28991141568 aF 7:=U (H (H (G e6))) x6
lemma xM:X 61203521088 aF 7:=U (F (H (G e6))) x6
lemma Rn:a7 xy 8:=a9 (U (I (H (G e6))) (a1 Bo))
lemma xN:a7 64424759100 8:=a9 (U (G (H (G e6))) (a1 Rn))
def X6:List J:=[⟨63,wn,kx,wo,kv,ky,vy,0,vy,0x41041040041041000001041001041⟩,⟨4032,tr,kr,ts,kq,ks,wv,0,wv,0x1000041041041040041041041041001⟩,⟨0x3f000,pu,ko,pv,kn,kp,xu,0,xu,0x1040041041041001001040041040041⟩,⟨0xfc0000,nn,kg,np,kf,kh,zl,0,zl,0x1041000040001001040001040040041⟩,⟨0x3f000000,mr,ju,ms,jt,jv,vw,0,vw,0x40000001000040000000041041040⟩,⟨0xfc0000000,jo,mt,jp,jn,mu,vv,0,vv,0x1001001040040041040001001000⟩,⟨0x41041041,sx,kd,sy,kc,ke,zy,0,zy,0x1041040001041000001041040041041⟩,⟨0x82082082,ml,ka,mm,jz,kb,wu,0,wu,0x1000000040001000040040040040000⟩,⟨0x104104104,lp,kl,lq,kk,km,vx,0,vx,0x41001041040041040000041041040⟩,⟨0x208208208,vn,jx,vo,jw,jy,vu,0,vu,0x1041000041041041001041041⟩,⟨dk,jr,la,js,jq,lc,xr,0,xr,0x1040001000041001001000041000000⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxRecDepth 100000 in
lemma aA:X6=j2 b4 dy Kb aF:=by rfl
noncomputable abbrev aP:=v7 b4 dy eg co dt
abbrev Y2:List g8:=[⟨0,a0f vs (e9 X6),X6⟩]
abbrev B7:=Y2.flatMap (fun s=>m5 b4 co dt 13 (true,s))
noncomputable abbrev H9:=E3 b4 dy eg co dt 13
noncomputable abbrev X3:=E3 b4 dy eg co dt 12
set_option maxHeartbeats 0 in
lemma Zd:(B7.take 5).all (H9)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Ze:((B7.drop 5).take 5).all (H9)=true:=by decide +kernel
abbrev X0:=((B7.drop 10).take 1).flatMap (m5 b4 co dt 12)
set_option maxHeartbeats 0 in
lemma Wr:(X0.take 11).all (X3)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Ws:(X0.drop 11).all (X3)=true:=by decide +kernel
lemma Xi:X0.all (X3)=true:=y3 Wr Ws
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Zf:((B7.drop 10).take 1).all (H9)=true:=G6 b4 dy eg co dt 10 ((B7.drop 10).take 1) (by decide +kernel) Xi
set_option maxHeartbeats 0 in
lemma Zg:(B7.drop 11).all (H9)=true:=by decide +kernel
lemma aG:B7.all (H9)=true:=y3 Zd (i9 Ze (i9 Zf Zg))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fZ:Y2.all (aP 14)=true:=M4 b4 dy eg co dt 11 Y2 (by decide +kernel) aG
lemma xO:Z b4 aF 14 aF:=Cs aA (I (G n7)) (E Td (E Qu (E Oh (E vB (E (Y 3071 Ak) (E (Y 3071 xK) (E T0 (E xL (E xM (E x6 (E S7 (E (Y 3071 Oy) (E (Y 3071 Bo) (E (Y 3071 Rn) (E Ok (E (Y 3071 R1) (E (Y 3071 xN) (E G4 (E (Y 3071 Q1) (E (Y 3071 Bp) (E (Y 3071 E9) a5))))))))))))))))))))) fZ
lemma xP:X 40358903845 az 8:=U (H (F (G e6))) Ou
lemma Rr:a7 xx 7:=a9 (U (F (F (G e6))) (a1 v6))
abbrev Ew:=j2 b4 dy Kc az
noncomputable abbrev aQ:=v7 b4 dy eg co ea
abbrev jA:List g8:=[⟨0,a0f 0x9a68e3924965 (e9 Ew),Ew⟩]
lemma gA:jA.all (aQ 14)=true:=by decide +kernel
lemma xQ:Z b4 az 14 az:=G5 (G (G n7)) (E Aa (E xP (E Oe (E Z9 (E (Y 4031 R8) (E (Y 4031 C3) (E (Y 4031 I7) (E (Y 4031 Rr) a5)))))))) gA
lemma xR:a7 gr 9:=a9 (U (I (F (G e6))) (a1 B9))
lemma xS:a7 45801974400 6:=a9 (U (G (F (G e6))) (a1 K7))
lemma xT:a7 45801802410 6:=a9 (U (H (I (G e6))) (a1 K7))
lemma gB:a6 yf 36507232776 9294741666 mq ln 0x21860 8 [] Kd aN=true:=by decide +kernel
lemma xU:X yf aN 8:=d4 (p7 (H r0)) (E (Y 2047 Sx) (E (Y 2047 xS) (E (Y 2047 xT) a5))) gB
lemma Ro:X ac3 be 8:=U (F (I (G e6))) xU
lemma xV:X 715827882 aN 8:=U (I (I (G e6))) Ro
lemma gC:a6 dv ga fk cr dk 0x9658618e0 10 [] Ke aN=true:=by decide +kernel
lemma xW:Z dv aN 10 []:=b9 (p7 (r6 (H r0))) (E J6 (E C1 (E xV (E (Y 2047 y1) (E M0 (E Qd a5)))))) gC
lemma xX:X it bi 8:=U (G (I (G e6))) Pi
lemma gD:a6 dv ga fk cr 2080 2145 10 [cs] Kf bi=true:=by decide +kernel
lemma xY:Z dv bi 10 [cs]:=b9 (r6 (r6 (H r0))) (E xX (E Ba a5)) gD
lemma xZ:X ut be 9:=U (H (G (G e6))) J6
lemma R9:a7 uu 8:=a9 (U (F (G (G e6))) (a1 Aw))
lemma gE:a6 dv ga fk cr dk 0x9618618e0 10 [cp,cs] Kg be=true:=by decide +kernel
lemma yA:Z dv be 10 [cp,cs]:=b9 (H (F r0)) (E xZ (E Ag (E Ro (E (Y 3967 y1) (E (Y 3967 R9) (E R0 a5)))))) gE
lemma yB:X uj ay 8:=U (I (G (G e6))) F5
lemma gF:a6 dv ga fk cr 2080 2145 10 [cx,cp,cs] Kh ay=true:=by decide +kernel
lemma yC:Z dv ay 10 [cx,cp,cs]:=b9 (F (F r0)) (E yB (E Ao a5)) gF
lemma gG:a6 dv ga fk cr 32 33 10 [cx,ct,cp,cs] Ki bd=true:=by decide +kernel
lemma yD:Z dv bd 10 [cx,ct,cp,cs]:=b9 (I (F r0)) (E Pd a5) gG
lemma gH:a6 dv ga fk cr 32 33 10 [cy,cx,ct,cp,cs] Kj bk=true:=by decide +kernel
lemma yE:Z dv bk 10 [cy,cx,ct,cp,cs]:=b9 (G (F r0)) (E F5 a5) gH
lemma gI:a6 dv ga fk cr 32 33 10 [63,cy,cx,ct,cp,cs] Kk bc=true:=by decide +kernel
lemma yF:Z dv bc 10 [63,cy,cx,ct,cp,cs]:=b9 (H (I r0)) (E Az a5) gI
lemma Bq:a7 rn 5:=a9 (U (G (G (G e6))) (a1 t0))
lemma Br:a7 rt 5:=a9 (U (H (H k8)) (a1 w5))
lemma Bs:a7 ku 5:=a9 (U (p7 (F (H k8))) (a1 y2))
lemma Bt:a7 gn 5:=a9 (U (r6 (F (H k8))) (a1 n0))
lemma Bu:a7 re 5:=a9 (U (I (H k8)) (a1 n0))
lemma gO:a6 dv ga fk cr kz zn 10 [63,cy,dc,cx,ct,cp,cs] Kq bl=true:=by decide +kernel
lemma zY:Z dv bl 10 [63,cy,dc,cx,ct,cp,cs]:=b9 (F (I r0)) (E (Y 4093 P3) (E (Y 4093 m6) (E (Y 4093 A6) (E (Y 4093 y1) (E (Y 4093 R9) (E (Y 4093 S0) (E (Y 4093 Bq) (E (Y 4093 C7) (E (Y 4093 t0) (E (Y 4093 Br) (E (Y 4093 F2) (E (Y 4093 Bs) (E (Y 4093 Bt) (E (Y 4093 Bu) (E (Y 4093 F9) (E (Y 4093 F8) (E Rh a5))))))))))))))))) gO
lemma iI:a6 dv ga fk cr kz zo 10 [63,4032,cy,dc,cx,ct,cp,cs] Ly bg=true:=by decide +kernel
lemma q1t:Z dv bg 10 [63,4032,cy,dc,cx,ct,cp,cs]:=b9 (I (I r0)) (E (Y 4087 P3) (E (Y 4087 m6) (E (Y 4087 A6) (E (Y 4087 y1) (E (Y 4087 R9) (E (Y 4087 S0) (E (Y 4087 Bq) (E (Y 4087 C7) (E (Y 4087 t0) (E (Y 4087 Br) (E (Y 4087 F2) (E (Y 4087 Bs) (E (Y 4087 Bt) (E (Y 4087 Bu) (E (Y 4087 F9) (E (Y 4087 F8) (E Pt a5))))))))))))))))) iI
set_option maxHeartbeats 0 in
lemma iJ:a6 dv ga fk cr ab2 ab1 10 [63,4032,cy,db,dc,cx,ct,cp,cs] Lz V=true:=by decide +kernel
lemma q1u:Z dv V 10 [63,4032,cy,db,dc,cx,ct,cp,cs]:=b9 (G (I r0)) (E (a1 P3) (E (a1 m6) (E (a1 A6) (E (a1 y1) (E (a1 R9) (E (a1 S0) (E (a1 Bq) (E (a1 C7) (E (a1 t0) (E (a1 Br) (E (a1 Bs) (E (a1 Bt) (E (a1 Bu) (E (a1 F9) (E (a1 F8) a5))))))))))))))) iJ
lemma zZ:Z dv V 10 [63,4032,cy,dc,cx,ct,cp,cs]:=c9 db (I (H (F c6))) q1t (c8 (p7 (G (H k8))) q1u)
lemma yG:Z dv V 10 [63,cy,dc,cx,ct,cp,cs]:=c9 4032 (H (H (F c6))) zY (c8 (r6 (G (H k8))) zZ)
lemma yH:Z dv V 10 [63,cy,cx,ct,cp,cs]:=c9 dc (F (I (G d0))) yF (c8 (H (F k8)) yG)
lemma yI:Z dv V 10 [cy,cx,ct,cp,cs]:=c9 63 (H (I (I e8))) yE (c8 (p7 (F (F k8))) yH)
lemma yJ:Z dv V 10 [cx,ct,cp,cs]:=c9 cy (I (F (F c6))) yD (c8 (r6 (F (F k8))) yI)
lemma yK:Z dv V 10 [cx,cp,cs]:=c9 ct (H (I (H c6))) yC (c8 (I (F k8)) yJ)
lemma yL:Z dv V 10 [cp,cs]:=c9 cx (I (I (H c6))) yA (c8 (p7 (G (F k8))) yK)
lemma yM:Z dv V 10 [cs]:=c9 cp (H (G (H c6))) xY (c8 (I (H (G e0))) yL)
lemma yN:Z dv V 10 []:=c9 cs (I (G (H c6))) xW (c8 (H (F (G e0))) yM)
lemma yO:a7 dv 10:=a9 (k6 yN)
lemma yP:a7 47982840620 7:=a9 (U (r6 (G (F k8))) (a1 m6))
lemma Bv:a7 aa1 6:=a9 (U (H (I k8)) (a1 E9))
lemma Rp:a7 ui 6:=a9 (U (p7 (F (I k8))) (a1 P9))
lemma Rq:a7 uw 6:=a9 (U (r6 (F (I k8))) (a1 P9))
lemma iE:a6 ro 13188608 2523328 mq dk 0x821861860 8 [] Lu aF=true:=by decide +kernel
lemma q1o:Z ro aF 8 []:=b9 (H (G r0)) (E (Y 3071 u5) (E (Y 3071 Bv) (E (Y 3071 Rp) (E (Y 3071 E9) (E (Y 3071 Rq) (E Qw a5)))))) iE
lemma iF:a6 ro 13188608 2523328 mq dn 0x21861860 8 [de] Lv V=true:=by decide +kernel
lemma q1p:Z ro V 8 [de]:=b9 (F (G r0)) (E (a1 u5) (E (a1 Bv) (E (a1 Rp) (E (a1 E9) (E (a1 Rq) a5))))) iF
lemma q1q:Z ro V 8 []:=c9 de (H (H (G d0))) q1o (c8 (F (H (G d0))) q1p)
lemma yQ:a7 ro 8:=a9 (k6 q1q)
lemma yR:a7 60129771576 5:=a9 (U (I (I k8)) (a1 w4))
lemma yS:a7 nz 6:=a9 (U (p7 (G (I k8))) (a1 J0))
lemma yT:a7 56720621568 4:=a9 (U (r6 (G (I k8))) (a1 P2))
lemma gJ:a6 xv 55914348552 9532768308 df ew 0x248a38e38e0 9 [] Kl V=true:=by decide +kernel
lemma yU:a7 xv 9:=n2 (I (G r0)) (E Ax (E S2 (E Bw (E R3 (E yR (E yS (E yT a5))))))) gJ
lemma yV:a7 47244823340 7:=a9 (U (H (G k8)) (a1 m6))
lemma yW:a7 og 7:=a9 (U (p7 (F (G k8))) (a1 v6))
lemma yX:a7 46170901227 7:=a9 (U (r6 (F (G k8))) (a1 v6))
lemma yY:a7 pb 8:=a9 (U (I (G k8)) (a1 R1))
lemma yZ:a7 16110120975 8:=a9 (U (p7 (G (G k8))) (a1 Pa))
lemma zB:a7 65498505024 8:=a9 (U (r6 (G (G k8))) (a1 yQ))
def X7:List J:=[⟨63,wn,kx,wo,kv,ky,ot,0,ot,0x41000041040001040001041001041041041001041041000001041041001041041⟩,⟨4032,tr,kr,ts,kq,ks,nh,0,nh,0x41000041040001001041040041000041041041041041040000041041041041⟩,⟨0x3f000,pu,ko,pv,kn,kp,nt,0,nt,0x40041000041041040041041001040041040040041000041041041041041041041⟩,⟨0xfc0000,nn,kg,np,kf,kh,nq,0,nq,0x40000041040041040041040041001041041041000000040001001000041001000⟩,⟨0x3f000000,mr,ju,ms,jt,jv,nj,0,nj,0x1040000040001041001041041041040000040040001040000000000000040000⟩,⟨0xfc0000000,jo,mt,jp,jn,mu,ni,0,ni,0x1001041001001001040001000000001001000001041001040041041041040041⟩,⟨0x41041041,sx,kd,sy,kc,ke,oz,0,oz,0x41041040041000041040040001041001000001041040001041041040041041041⟩,⟨0x82082082,ml,ka,mm,jz,kb,nf,0,nf,0x1000040040000001040040000001041001000040040041000040041001001⟩,⟨0x104104104,lp,kl,lq,kk,km,nl,0,nl,0x1040041041001041041041041041041041040041001041000001001041040040⟩,⟨0x208208208,vn,jx,vo,jw,jy,nr,0,nr,0x40001001001041041001041000001041041041041041001041040001040041041⟩,⟨0x410410410,0x1fffc0000000000003fff0007fff00000000000003fff0000000001e000001f03c00000f800000,0x400800010024008011010000101000010084022021010000204200400060020011024000008800404,0x1fffc0000000000003fff0007fff00000000000003fff00000000018000000e018000007000000,0x4009fffd0024008011013fff1017fff10084022021013fff20420040018002000e018000007000404,0x400800010024008011010000101000010084022021010000204200400000020000000000000000404,os,0,os,0x41000041001041041040001041040040040041000000000000040000000040000⟩,⟨dk,jr,la,js,jq,lc,ng,0,ng,0x40000041041000041001001041040001040000041041041041041041001041⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option maxRecDepth 100000 in
lemma aB:X7=j2 b4 dy Km (B 4095):=by rfl
noncomputable abbrev aR:=v7 b4 dy eg co da
abbrev Y3:List g8:=[⟨0,a0f mw (e9 X7),X7⟩]
abbrev i6:=Y3.flatMap (fun s=>m5 b4 co da 13 (true,s))
noncomputable abbrev j5:=E3 b4 dy eg co da 13
noncomputable abbrev x3:=E3 b4 dy eg co da 12
set_option maxHeartbeats 0 in
lemma Zh:(i6.take 1).all (j5)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Zi:((i6.drop 1).take 1).all (j5)=true:=by decide +kernel
abbrev X1:=((i6.drop 2).take 1).flatMap (m5 b4 co da 12)
set_option maxHeartbeats 0 in
lemma Wv:(X1.take 22).all (x3)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Ww:(X1.drop 22).all (x3)=true:=by decide +kernel
lemma Xj:X1.all (x3)=true:=y3 Wv Ww
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Zj:((i6.drop 2).take 1).all (j5)=true:=G6 b4 dy eg co da 10 ((i6.drop 2).take 1) (by decide +kernel) Xj
set_option maxHeartbeats 0 in
lemma Zk:((i6.drop 3).take 1).all (j5)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Zl:((i6.drop 4).take 3).all (j5)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Zm:((i6.drop 7).take 2).all (j5)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Zn:((i6.drop 9).take 1).all (j5)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Zo:((i6.drop 10).take 1).all (j5)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Zp:((i6.drop 11).take 1).all (j5)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Zq:((i6.drop 12).take 2).all (j5)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Yd:((i6.drop 14).take 1).all (j5)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Ye:((i6.drop 15).take 1).all (j5)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Yf:((i6.drop 16).take 2).all (j5)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Yg:((i6.drop 18).take 8).all (j5)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Yh:((i6.drop 26).take 1).all (j5)=true:=by decide +kernel
abbrev W5:=((i6.drop 27).take 1).flatMap (m5 b4 co da 12)
set_option maxHeartbeats 0 in
lemma Wf:(W5.take 21).all (x3)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Wg:(W5.drop 21).all (x3)=true:=by decide +kernel
lemma Wt:W5.all (x3)=true:=y3 Wf Wg
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Yi:((i6.drop 27).take 1).all (j5)=true:=G6 b4 dy eg co da 10 ((i6.drop 27).take 1) (by decide +kernel) Wt
set_option maxHeartbeats 0 in
lemma Yj:((i6.drop 28).take 2).all (j5)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Yk:((i6.drop 30).take 1).all (j5)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Yl:((i6.drop 31).take 1).all (j5)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Ym:((i6.drop 32).take 1).all (j5)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Yn:((i6.drop 33).take 2).all (j5)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Yo:((i6.drop 35).take 6).all (j5)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Yp:((i6.drop 41).take 1).all (j5)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Yq:((i6.drop 42).take 2).all (j5)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Yr:((i6.drop 44).take 3).all (j5)=true:=by decide +kernel
abbrev W6:=((i6.drop 47).take 1).flatMap (m5 b4 co da 12)
set_option maxHeartbeats 0 in
lemma Wh:(W6.take 16).all (x3)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Wi:(W6.drop 16).all (x3)=true:=by decide +kernel
lemma Wu:W6.all (x3)=true:=y3 Wh Wi
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Ys:((i6.drop 47).take 1).all (j5)=true:=G6 b4 dy eg co da 10 ((i6.drop 47).take 1) (by decide +kernel) Wu
set_option maxHeartbeats 0 in
lemma Yt:((i6.drop 48).take 5).all (j5)=true:=by decide +kernel
set_option maxHeartbeats 0 in
lemma Yu:(i6.drop 53).all (j5)=true:=by decide +kernel
lemma aH:i6.all (j5)=true:=y3 Zh (i9 Zi (i9 Zj (i9 Zk (i9 Zl (i9 Zm (i9 Zn (i9 Zo (i9 Zp (i9 Zq (i9 Yd (i9 Ye (i9 Yf (i9 Yg (i9 Yh (i9 Yi (i9 Yj (i9 Yk (i9 Yl (i9 Ym (i9 Yn (i9 Yo (i9 Yp (i9 Yq (i9 Yr (i9 Ys (i9 Yt Yu))))))))))))))))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gK:Y3.all (aR 14)=true:=M4 b4 dy eg co da 11 Y3 (by decide +kernel) aH
lemma zA:Z b4 (B 4095) 14 (B 4095):=Cs aB (G (G r0)) (E (Y 4095 Y7) (E (Y 4095 xR) (E (Y 4095 B9) (E (Y 4095 Pb) (E (Y 4095 J3) (E (Y 4095 C3) (E (Y 4095 yV) (E (Y 4095 yW) (E (Y 4095 Am) (E (Y 4095 Rr) (E (Y 4095 Mx) (E (Y 4095 E8) (E (Y 4095 P6) (E (Y 4095 m6) (E (Y 4095 yP) (E (Y 4095 yX) (E (Y 4095 Ox) (E (Y 4095 y0) (E (Y 4095 v6) (E (Y 4095 yY) (E (Y 4095 Qs) (E (Y 4095 R1) (E (Y 4095 yZ) (E (Y 4095 Ax) (E (Y 4095 Py) (E (Y 4095 K5) (E (Y 4095 Bp) (E (Y 4095 n0) (E (Y 4095 Ak) (E (Y 4095 Rm) (E (Y 4095 yO) (E (Y 4095 J0) (E (Y 4095 x9) (E (Y 4095 Bh) (E (Y 4095 yU) (E (Y 4095 Bv) (E (Y 4095 zB) (E (Y 4095 R8) (E (Y 4095 F1) (E (Y 4095 Q1) (E (Y 4095 J2) (E (Y 4095 J5) (E (Y 4095 Af) (E (Y 4095 Be) a5)))))))))))))))))))))))))))))))))))))))))))) gK
abbrev Xo:List ℕ:=[3551,3935,2015,3807,3039,3999,4063,3579,3963,2043,3835,3067,4027,4091,3575,3959,2039,3831,3063,4023,4087,3582,3966,2046,3838,3070,4030,4094,3567,3951,2031,3823,3055,4015,4079,3581,3965,2045,3837,3069,4029,4093,3583,3967,2047,3839,3071,4031,4095]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Xs:a3 b4 h9 eg co 0 0 14 []=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Wc:(q6 co 0 0 14 [] b4 (j2 b4 h9 [] V)).all (fun s=>Xo.any (fun m=>s.ws.map J.tt==B m))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Wk:a7 b4 14:=We Xs g0 Wc (E q29 (E q2c (E q2h (E q2j (E jO (E jQ (E pD (E qL (E qN (E qO (E qR (E qT (E qU (E qV (E qW (E qY (E qZ (E rA (E rC (E rE (E rJ (E rK (E rM (E rN (E rO (E rT (E rU (E rV (E tU (E tV (E tW (E tX (E tY (E tZ (E uA (E uB (E uD (E uE (E uF (E uI (E uJ (E uK (E uL (E uV (E uW (E uY (E xO (E xQ (E zA a5)))))))))))))))))))))))))))))))))))))))))))))))))
abbrev O5:List (Nat×Nat):=[(33,21),(15,3),(15,9),(27,31),(27,19),(13,1),(1,7),(21,35),(9,17),(21,23),(15,5),(19,29),(3,11),(17,32),(15,20),(14,2),(13,26),(11,34),(2,16),(9,22),(8,4),(7,28),(2,10),(5,30),(4,12),(3,18),(2,0),(1,24),(0,6)]
abbrev y7:Nat:=6319189588
lemma Dt:y7≠0/\y7≠b4:=by decide +kernel
lemma Vm:v5 (En.map (fun p=>(y7:ℕ).testBit (6*p.1.val+p.2.val)))=y7:=by decide +kernel
lemma Wy:k7 O5 b4=b4:=by decide +kernel
lemma Wb:k7 O5 y7=h9&&&b4:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Wa:(G0 b4).image (k7 O5)=G0 b4:=by decide +kernel
theorem refute_core (C:Circuit) (hF:∀ g ∈ C.gates,X4 g)
  (hN:PEqualNP.NotBracket.notCount C ≤ 1) (hs:C.size ≤ 14)
  (hrep:PEqualNP.Represents.Represents (fun (u:Fin 6) (v:Fin 6)=>(6319189588:ℕ).testBit (6*u.val+v.val)) C):False:=by
 have hinv:∀ i,j0 b4 (G0 b4) (f5 x5 i):=by
  intro i;by_cases h:i < 12
  . have hm:=a08.mp Xt i (List.mem_range.mpr h)
    simp only [Bool.or_eq_true,a0e,a1c] at hm
    rcases hm with (h0 | h1) | hmem
    . exact a0d h0
    . exact a0c (a0d h1)
    . by_cases hx0:f5 x5 i=0
      . exact a0d hx0
      . by_cases hx1:f5 x5 i=b4
        . exact a0c (a0d hx1)
        . obtain ⟨u,hu,heq⟩:=a0i.mp hmem
          exact a0c (a0c (a0k.mpr ⟨a0j.mpr (a0i.mpr ⟨u,hu,heq⟩),hx0,hx1⟩))
  . exact a0d (Wo Ep (a1i h))
 have hfin:f5 (H7 C.gates x5) C.output=y7:=by
  rw [← Vm,f5,Xa,List.map_map]
  congr 1;unfold x5;rw [List.map_map]
  apply List.map_congr_left;intro p _;exact hrep p.1 p.2
 have hb:=N5 (nu2:=1) (Xb y7 C.gates hF Dt.1 Dt.2 12 x5 (G0 b4) Ep Yy hinv C.output hfin) hs (by rw [Tr];exact hN)
 have moved:=Cv O5 b4 y7 14 1 (G0 b4) hb
 rw [Wy,Wb,Wa] at moved
 exact Wk moved
end CircP
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity in
theorem aD (C:Circuit) (hf:FanInTwo C)
  (_:NestedCover.ReadsBack 12 C)
  (hn:PEqualNP.NotBracket.notCount C ≤ 1)
  (hr:PEqualNP.Represents.Represents (fun (u v:Fin 6) =>
   (6319189588:ℕ).testBit (6*u.val+v.val)) C):15 ≤ C.size:=by
 by_contra h
 exact PEqualNP.Outside.V_meta_124803__k15_aux.refute_core C
  (fun g hg=>⟨(hf g hg).1,(hf g hg).2⟩) hn (by omega) hr
def X5:PEqualNP.CircuitLowerBounds.Circuit:=⟨[⟨.or,[3,6]⟩,⟨.or,[4,5]⟩,⟨.or,[0,7]⟩,⟨.and,[6,13]⟩,⟨.or,[12,14]⟩,⟨.or,[10,15]⟩,⟨.or,[9,16]⟩,⟨.or,[2,17]⟩,⟨.and,[18,19]⟩,⟨.or,[5,14]⟩,⟨.or,[8,20]⟩,⟨.or,[21,22]⟩,⟨.not,[23]⟩,⟨.and,[21,22]⟩,⟨.or,[24,25]⟩],26⟩
theorem Zy:PEqualNP.MetaComplexity.FanInTwo X5:=by
 intro g hg
 simp only [X5,a0l,List.not_mem_nil,or_false] at hg
 rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
end PEqualNP.Outside.V_meta_124803__k15_aux
open PEqualNP.Outside.V_meta_124803__k15_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_124803__k15 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 6319189588 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.NotBracket.notCount C ≤ 1 →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 6319189588 (6 * i.val + j.val)) C →
  15 ≤ C.size) := by
  refine ⟨⟨X5, Zy, ?_, ?_, ?_, ?_⟩, fun C hb hrb hn hr => aD C hb hrb hn hr⟩
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · unfold PEqualNP.NotBracket.notCount
    decide +kernel
  · decide +kernel
  · unfold PEqualNP.Represents.Represents
    decide +kernel
