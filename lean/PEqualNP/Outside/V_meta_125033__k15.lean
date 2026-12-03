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
namespace PEqualNP.Outside.V_meta_125033__k15_aux
open Bool renaming rec -> AA
open Bool renaming false_eq_true -> AB, or_eq_true -> AF, not_true -> AN, and_eq_true -> AW, not_false -> AZ, not_eq_true' -> BL, false_or -> BX, true_and -> CC, false_and -> CP, true_or -> CQ, and_true -> CW, and_false -> CY, rec -> DB, or_false -> DD, and_left_comm -> DW, and_self -> EA, toNat_true -> EC, and_assoc -> EJ, or_true -> EV, or_assoc -> FI
open Nat renaming lor -> AC, land -> AD, beq -> AE, succ -> AG, eq_of_testBit_eq -> AH, testBit_land -> AK, testBit_two_pow_sub_one -> AO, testBit_lor -> AQ, ble -> AT, shiftRight -> AV, sub -> AX, xor -> BA, testBit_xor -> BB, or_comm -> BH, beq_eq -> BP, and_comm -> BQ, and_assoc -> BU, div_lt_of_lt_mul -> BY, le_of_not_lt -> CA, and_self -> CB, pow_succ -> CE, mul_comm -> CF, or_assoc -> CG, lt_of_succ_lt_succ -> CM, zero_lt_succ -> CU, zero_testBit -> DF, testBit_mod_two_pow -> DH, testBit_div_two_pow -> DI, or_zero -> DK, ble_eq -> DP, succ_lt_succ -> DR, testBit_shiftRight -> DX, shiftRight_eq_div_pow -> EK, testBit_two_pow_of_ne -> EL, le_succ_of_le -> EM, xor_assoc -> EN, testBit_two_pow_self -> EO, mul -> EU, le_refl -> EZ, zero_or -> FA, pow -> FB, add_comm -> FL, and_zero -> FM, beq_refl -> FO, pow_mul -> FP, add -> FR
open Or renaming inr -> AI, inl -> AL
open Finset renaming card_insert_of_notMem -> AJ, mem_union_right -> AR, mem_singleton -> AS, mem_union_left -> AU, mem_insert -> AY, mem_filter -> BF, insert_subset_insert -> BG, card_singleton -> BN, mem_insert_self -> BS, mem_insert_of_mem -> BT, card_union_le -> BW, card_insert_le -> BZ, subset_union_right -> CN, mem_singleton_self -> CO, insert_eq_of_mem -> CZ, disjoint_empty_right -> DC, union_subset_union_right -> DG, mem_image_of_mem -> DJ, filter_insert -> DN, singleton_injective -> DO, mem_union -> DQ, empty_subset -> DV, insert_erase -> EE, notMem_empty -> EF, insert_comm -> EG, pair_comm -> EP, filter_singleton -> EQ, card_pair -> ER, union_subset -> FC, union_insert -> FD, filter_union -> FE, image_insert -> FF, card -> FQ
open List renaming any_append -> AM, toFinset_card_of_nodup -> AP, append_assoc -> BC, reverse_cons -> BD, length_cons -> BE, any_nil -> BJ, any_eq_true -> BK, getElem_mem -> BM, length_map -> BO, mem_toFinset -> BR, map_cons -> BV, contains_iff_mem -> CD, mem_cons -> CH, mem_append -> CI, rec -> CJ, mem_map -> CK, mem_cons_of_mem -> CL, all_eq_true -> CR, mem_filter -> CT, toFinset_cons -> CV, eq_nil_of_length_eq_zero -> CX, range -> DA, sum_cons -> DE, any_map -> DL, any_eq_false -> DM, cons_append -> DS, getD_cons_zero -> DT, getD_cons_succ -> DU, mem_append_right -> DY, mem_flatMap -> DZ, nil_append -> EB, all_append -> ED, length_append -> EH, append_of_mem -> EI, reverse_nil -> ES, perm_middle -> ET, length_pos_of_mem -> EW, nodup_cons -> EX, take_append_drop -> EY, filter_sublist -> FG, all_cons -> FH, map_map -> FN
open Function renaming comp_def -> CS, comp -> FJ, Injective -> FK
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
section Live
variable {α:Type} [DecidableEq α] (bop:α->α->Finset α) (uop:α->Finset α) (goal:α)
def j7:ℕ->ℕ->Finset α->Prop
 | 0,_,av=>goal ∈ av
 | k+1,nu,av=>j7 k nu av \/
   (∃ a ∈ av,∃ b ∈ av,a≠b/\∃ z ∈ bop a b,j7 k nu (insert z av)) \/
   (0 < nu/\∃ a ∈ av,∃ z ∈ uop a,j7 k (nu - 1) (insert z av))
def l8:ℕ->ℕ->Finset α->Finset α->Prop
 | 0,_,av0,av=>av ⊆ av0
 | u+1,un,av0,av=>l8 u un av0 av \/
   (∃ a ∈ av0,∃ b ∈ av0,a≠b/\∃ z ∈ bop a b,l8 u un (insert z av0) av) \/
   (0 < un/\∃ a ∈ av0,∃ z ∈ uop a,l8 u (un - 1) (insert z av0) av)
def Df (e:Bool) (A:Finset α) (z:α):Prop :=
 match e with
 | false=>∃ a b,a≠b/\A={a,b}/\z ∈ bop a b
 | true=>∃ a,A={a}/\z ∈ uop a
def r8 (e:Bool) (s:Finset α) (z:α) (s':Finset α):Prop :=
 ∃ A rest:Finset α,Df bop uop e A z/\z ∉ s/\s=A ∪ rest/\s'=insert z rest
def i4:ℕ->List α->Finset α->Prop
 | _,[],s=>s={goal}
 | nu,z::zs,s=>∃ s',
   (r8 bop uop false s z s'/\i4 nu zs s') \/
   (0 < nu/\r8 bop uop true s z s'/\i4 (nu - 1) zs s')
variable {bop uop goal}
theorem B5 {k e nu2:ℕ} {av:Finset α} (h:j7 bop uop goal k e av) (f:e ≤ nu2) :
  j7 bop uop goal k nu2 av:=by
 induction k generalizing e nu2 av with
 | zero=>exact h
 | succ k ih =>
  rcases h with skip | ⟨a,ha,b,hb,i,z,hz,tail⟩ | ⟨hpos,a,ha,z,hz,tail⟩
  . exact AL (ih skip f)
  . exact AI (AL ⟨a,ha,b,hb,i,z,hz,ih tail f⟩)
  . exact AI (AI ⟨by omega,a,ha,z,hz,ih tail (by omega)⟩)
theorem J3 {k n e nu2:ℕ} {av:Finset α} (h:j7 bop uop goal k e av)
  (i:k ≤ n) (f:e ≤ nu2):j7 bop uop goal n nu2 av:=by
 have h1:j7 bop uop goal k nu2 av:=B5 h f
 induction i with
 | refl=>exact h1
 | step _ ih=>exact AL ih
theorem D1 {k nu:ℕ} {f av2:Finset α} (h:j7 bop uop goal k nu f) (e:f ⊆ av2) :
  j7 bop uop goal k nu av2:=by
 induction k generalizing nu f av2 with
 | zero=>exact e h
 | succ k ih =>
  rcases h with skip | ⟨a,ha,b,hb,j,z,hz,tail⟩ | ⟨i,a,ha,z,hz,tail⟩
  . exact AL (ih skip e)
  . exact AI (AL ⟨a,e ha,b,e hb,j,z,hz,ih tail (BG z e)⟩)
  . exact AI (AI ⟨i,a,e ha,z,hz,ih tail (BG z e)⟩)
theorem Q7 {u un:ℕ} {e j av2:Finset α}
  (h:l8 bop uop u un e j) (f:av2 ⊆ j):l8 bop uop u un e av2:=by
 induction u generalizing un e with
 | zero=>exact f.trans h
 | succ u ih =>
  rcases h with skip | ⟨a,ha,b,hb,k,z,hz,tail⟩ | ⟨i,a,ha,z,hz,tail⟩
  . exact AL (ih skip)
  . exact AI (AL ⟨a,ha,b,hb,k,z,hz,ih tail⟩)
  . exact AI (AI ⟨i,a,ha,z,hz,ih tail⟩)
theorem Cf {u un m mn:ℕ} {av0 av:Finset α}
  (hr:l8 bop uop u un av0 av) (hb:j7 bop uop goal m mn av) :
  j7 bop uop goal (u+m) (un+mn) av0:=by
 induction u generalizing un av0 with
 | zero=>simpa using B5 (D1 hb hr) (Nat.le_add_left mn un)
 | succ u ih =>
  rw [Nat.succ_add]
  rcases hr with skip | ⟨a,ha,b,hb',f,z,hz,tail⟩ | ⟨hpos,a,ha,z,hz,tail⟩
  . exact AL (ih skip)
  . exact AI (AL ⟨a,ha,b,hb',f,z,hz,ih tail⟩)
  . have e:un - 1+mn=un+mn - 1:=by omega
    exact AI (AI ⟨by omega,a,ha,z,hz,e ▸ ih tail⟩)
theorem Bq {u un:ℕ} {e av:Finset α} (h:l8 bop uop u un e av) :
 l8 bop uop (u+1) un e av:=AL h
theorem Bt {u un:ℕ} {e av:Finset α} (h:l8 bop uop u un e av)
  {a b z:α} (ha:a ∈ av) (hb:b ∈ av) (j:a≠b) (hz:z ∈ bop a b) :
  l8 bop uop (u+1) un e (insert z av):=by
 induction u generalizing un e with
 | zero =>
  exact AI (AL ⟨a,h ha,b,h hb,j,z,hz,BG z h⟩)
 | succ u ih =>
  rcases h with skip | ⟨x,hx,y,hy,i,w,hw,tail⟩ | ⟨f,x,hx,w,hw,tail⟩
  . exact AL (ih skip)
  . exact AI (AL ⟨x,hx,y,hy,i,w,hw,ih tail⟩)
  . exact AI (AI ⟨f,x,hx,w,hw,ih tail⟩)
theorem Bu {u un:ℕ} {e av:Finset α} (h:l8 bop uop u un e av)
  {a z:α} (ha:a ∈ av) (hz:z ∈ uop a) :
  l8 bop uop (u+1) (un+1) e (insert z av):=by
 induction u generalizing un e with
 | zero =>
  exact AI (AI ⟨CU un,a,h ha,z,hz,BG z h⟩)
 | succ u ih =>
  rcases h with skip | ⟨x,hx,y,hy,f,w,hw,tail⟩ | ⟨hpos,x,hx,w,hw,tail⟩
  . exact AL (ih skip)
  . exact AI (AL ⟨x,hx,y,hy,f,w,hw,ih tail⟩)
  . have i:(un - 1)+1=un:=by omega
    exact AI (AI ⟨CU un,x,hx,w,hw,by simpa [i] using ih tail⟩)
theorem Bo {u un:ℕ} {j s s':Finset α} {z:α} {h:Bool}
  (hr:l8 bop uop u un j s) (hs:r8 bop uop h s z s') :
  l8 bop uop (u+1) (un+h.toNat) j s':=by
 rcases hs with ⟨A,rest,i,_,e,rfl⟩
 have f:rest ⊆ s:=e ▸ CN
 cases h with
 | false =>
  rcases i with ⟨a,b,k,rfl,hz⟩
  have ha:a ∈ s:=e ▸ AU _ (by simp)
  have hb:b ∈ s:=e ▸ AU _ (by simp)
  simpa using Q7 (Bt hr ha hb k hz) (BG z f)
 | true =>
  rcases i with ⟨a,rfl,hz⟩
  have ha:a ∈ s:=e ▸ AU _ (by simp)
  simpa using Q7 (Bu hr ha hz) (BG z f)
theorem Bp {e nu2:ℕ} {zs:List α} {s:Finset α}
  (h:i4 bop uop goal e zs s) (j:e ≤ nu2) :
  i4 bop uop goal nu2 zs s:=by
 induction zs generalizing e nu2 s with
 | nil=>exact h
 | cons z zs ih =>
  rcases h with ⟨s',⟨i,f⟩ | ⟨hpos,i,f⟩⟩
  . exact ⟨s',AL ⟨i,ih f j⟩⟩
  . exact ⟨s',AI ⟨by omega,i,ih f (by omega)⟩⟩
theorem Cc {k nu:ℕ} {av:Finset α} (h:j7 bop uop goal k nu av) :
  ∃ zs:List α,zs.length ≤ k/\∃ s ⊆ av,i4 bop uop goal nu zs s:=by
 induction k generalizing nu av with
 | zero=>exact ⟨[],EZ 0,{goal},Finset.singleton_subset_iff.mpr h,rfl⟩
 | succ k ih =>
  rcases h with skip | ⟨a,ha,b,hb,n,z,hz,tail⟩ | ⟨m,a,ha,z,hz,tail⟩
  . obtain ⟨zs,e,s,hs,l⟩:=ih skip
    exact ⟨zs,EM e,s,hs,l⟩
  . obtain ⟨zs,e,t,ht,l⟩:=ih tail
    by_cases sub:t ⊆ av
    . exact ⟨zs,EM e,t,sub,l⟩
    . have i:z ∈ t:=by
       by_contra hn;apply sub;intro u hu
       rcases Finset.mem_insert.mp (ht hu) with rfl | ok
       . exact False.elim (hn hu)
       . exact ok
      have f:z ∉ av:=fun hh=>sub ((CZ hh) ▸ ht)
      let rest:=t.erase z
      have j:rest ⊆ av:=by
       intro u hu;have hu':=Finset.mem_erase.mp hu;exact (Finset.mem_insert.mp (ht hu'.2)).resolve_left hu'.1
      let s:Finset α:=({a,b}:Finset α) ∪ rest
      have hs:s ⊆ av:=FC (Finset.insert_subset ha (Finset.singleton_subset_iff.mpr hb)) j;refine ⟨z::zs,Nat.succ_le_succ e,s,hs,insert z rest,
       AL ⟨⟨{a,b},rest,⟨a,b,n,rfl,hz⟩,fun hm=>f (hs hm),rfl,rfl⟩,?_⟩⟩
      simpa [rest,EE i] using l
  . obtain ⟨zs,e,t,ht,l⟩:=ih tail
    by_cases sub:t ⊆ av
    . exact ⟨zs,EM e,t,sub,Bp l (by omega)⟩
    . have i:z ∈ t:=by
       by_contra hn;apply sub;intro u hu
       rcases Finset.mem_insert.mp (ht hu) with rfl | ok
       . exact False.elim (hn hu)
       . exact ok
      have f:z ∉ av:=fun hh=>sub ((CZ hh) ▸ ht)
      let rest:=t.erase z
      have j:rest ⊆ av:=by
       intro u hu;have hu':=Finset.mem_erase.mp hu;exact (Finset.mem_insert.mp (ht hu'.2)).resolve_left hu'.1
      let s:Finset α:={a} ∪ rest
      have hs:s ⊆ av:=FC (Finset.singleton_subset_iff.mpr ha) j;refine ⟨z::zs,Nat.succ_le_succ e,s,hs,insert z rest,
       AI ⟨m,⟨{a},rest,⟨a,rfl,hz⟩,fun hm=>f (hs hm),rfl,rfl⟩,?_⟩⟩
      simpa [rest,EE i] using l
theorem Bl {nu:ℕ} {zs:List α} {s:Finset α} (h:i4 bop uop goal nu zs s) :
  j7 bop uop goal zs.length nu s:=by
 induction zs generalizing nu s with
 | nil=>change s={goal} at h;rw [h];exact CO goal
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,rest,j,_,e,rfl⟩,i⟩ | ⟨k,⟨A,rest,j,_,e,rfl⟩,i⟩⟩
  . have hb:=ih i
    have f:insert z rest ⊆ insert z s:=BG z (e ▸ CN)
    rcases j with ⟨a,b,l,rfl,hz⟩
    exact AI (AL ⟨a,e ▸ AU _ (by simp),
     b,e ▸ AU _ (by simp),l,z,hz,D1 hb f⟩)
  . have hb:=ih i
    have f:insert z rest ⊆ insert z s:=BG z (e ▸ CN)
    rcases j with ⟨a,rfl,hz⟩
    exact AI (AI ⟨k,a,e ▸ AU _ (by simp),z,hz,D1 hb f⟩)
theorem n3 {nu:ℕ} {zs:List α} {s:Finset α} (h:i4 bop uop goal nu zs s) :
  s.card ≤ zs.length+1:=by
 induction zs generalizing nu s with
 | nil=>change s={goal} at h;simp [h]
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,rest,⟨a,b,_,rfl,_⟩,e,rfl,rfl⟩,i⟩ |
            ⟨_,⟨A,rest,⟨a,rfl,_⟩,e,rfl,rfl⟩,i⟩⟩
  . have f:z ∉ rest:=fun hm=>e (AR _ hm)
    have ht:=ih i;rw [AJ f] at ht;have hu:=BW ({a,b}:Finset α) rest;have h1:=BZ a {b};simp only [BN] at h1;simp only [BE];omega
  . have f:z ∉ rest:=fun hm=>e (AR _ hm)
    have ht:=ih i;rw [AJ f] at ht;have hu:=BW ({a}:Finset α) rest;simp only [BN,BE] at hu ⊢;omega
theorem Xk (D:α->Prop) (hd:D goal)
  (i:∀ a b,∀ z ∈ bop a b,D z->D a\/D b)
  (f:∀ a,∀ z ∈ uop a,D z->D a)
  {nu:ℕ} {zs:List α} {s:Finset α} (h:i4 bop uop goal nu zs s):∃ w ∈ s,D w:=by
 induction zs generalizing nu s with
 | nil=>change s={goal} at h;exact ⟨goal,by simp [h],hd⟩
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,rest,⟨a,b,_,rfl,hz⟩,_,rfl,rfl⟩,e⟩ |
            ⟨_,⟨A,rest,⟨a,rfl,hz⟩,_,rfl,rfl⟩,e⟩⟩
  . obtain ⟨w,hw,hD⟩:=ih e
    rcases Finset.mem_insert.mp hw with rfl | hw
    . rcases i a b w hz hD with ha | hb
      . exact ⟨a,AU _ (by simp),ha⟩
      . exact ⟨b,AU _ (by simp),hb⟩
    . exact ⟨w,AR _ hw,hD⟩
  . obtain ⟨w,hw,hD⟩:=ih e
    rcases Finset.mem_insert.mp hw with rfl | hw
    . exact ⟨a,AU _ (by simp),f a w hz hD⟩
    . exact ⟨w,AR _ hw,hD⟩
theorem Xl (D:α->Prop) (hd:D goal)
  (f:∀ a b,∀ z ∈ bop a b,D z->D a\/D b)
  {zs:List α} {s:Finset α} (h:i4 bop uop goal 0 zs s):∃ w ∈ s,D w:=by
 induction zs generalizing s with
 | nil=>change s={goal} at h;exact ⟨goal,by simp [h],hd⟩
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,rest,⟨a,b,_,rfl,hz⟩,_,rfl,rfl⟩,i⟩ | ⟨e,_,_⟩⟩
  . obtain ⟨w,hw,hD⟩:=ih i
    rcases Finset.mem_insert.mp hw with rfl | hw
    . rcases f a b w hz hD with ha | hb
      . exact ⟨a,AU _ (by simp),ha⟩
      . exact ⟨b,AU _ (by simp),hb⟩
    . exact ⟨w,AR _ hw,hD⟩
  . exact absurd e (Nat.not_lt_zero 0)
theorem R4 (D:α->Prop) (hd:D goal)
  (k:∀ a b,∀ z ∈ bop a b,D z->D a\/D b)
  {nu:ℕ} {zs:List α} {s:Finset α} (h:i4 bop uop goal nu zs s) (hc:s.card=zs.length+1) :
  ∃ w ∈ s,D w:=by
 induction zs generalizing nu s with
 | nil=>change s={goal} at h;exact ⟨goal,by simp [h],hd⟩
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,rest,⟨a,b,_,rfl,hz⟩,e,rfl,rfl⟩,j⟩ |
            ⟨_,⟨A,rest,⟨a,rfl,_⟩,e,rfl,rfl⟩,j⟩⟩
  . have i:z ∉ rest:=fun hm=>e (AR _ hm)
    have ht:=n3 j;rw [AJ i] at ht;have hu:=BW ({a,b}:Finset α) rest;have h1:=BZ a {b};simp only [BN] at h1;have hcard':(insert z rest).card=zs.length+1:=by
     rw [AJ i];simp only [BE] at hc;omega
    obtain ⟨w,hw,hD⟩:=ih j hcard'
    rcases Finset.mem_insert.mp hw with rfl | hw
    . rcases k a b w hz hD with ha | hb
      . exact ⟨a,AU _ (by simp),ha⟩
      . exact ⟨b,AU _ (by simp),hb⟩
    . exact ⟨w,AR _ hw,hD⟩
  . have i:z ∉ rest:=fun hm=>e (AR _ hm)
    have ht:=n3 j;rw [AJ i] at ht;have hu:=BW ({a}:Finset α) rest;simp only [BN,BE] at hu hc;omega
end Live
section Por
variable (bop:ℕ->ℕ->Finset ℕ) (uop:ℕ->Finset ℕ) (goal:ℕ)
def G1 (e:Bool) (ls:ℕ) (s:Finset ℕ) (z:ℕ) (s':Finset ℕ):Prop :=
 ∃ A rest:Finset ℕ,Df bop uop e A z/\(ls=0\/ls ∈ A\/ls < z) /\
  z ∉ s/\s=A ∪ rest/\s'=insert z rest
def m4:ℕ->ℕ->List ℕ->Finset ℕ->Prop
 | _,_,[],s=>s={goal}
 | nu,ls,z::zs,s=>∃ s',
   (G1 bop uop false ls s z s'/\m4 nu z zs s') \/
   (0 < nu/\G1 bop uop true ls s z s'/\m4 (nu - 1) z zs s')
variable {bop uop goal}
theorem n2 {nu ls:ℕ} {zs:List ℕ} {s:Finset ℕ} (h:m4 bop uop goal nu ls zs s) :
  i4 bop uop goal nu zs s:=by
 induction zs generalizing nu ls s with
 | nil=>exact h
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,rest,f,_,hz,hs,hs'⟩,e⟩ | ⟨i,⟨A,rest,f,_,hz,hs,hs'⟩,e⟩⟩
  . exact ⟨s',AL ⟨⟨A,rest,f,hz,hs,hs'⟩,ih e⟩⟩
  . exact ⟨s',AI ⟨i,⟨A,rest,f,hz,hs,hs'⟩,ih e⟩⟩
theorem Xq {nu ls:ℕ} {zs:List ℕ} {s:Finset ℕ}
  (h:m4 bop uop goal nu ls zs s) (hc:s.card=zs.length+1) :
  m4 bop uop goal 0 ls zs s:=by
 induction zs generalizing nu ls s with
 | nil=>exact h
 | cons z zs ih =>
  rcases h with ⟨s',⟨⟨A,rest,k,l,e,hs,rfl⟩,j⟩ | ⟨_,⟨A,rest,k,_,e,hs,rfl⟩,j⟩⟩
  . have i:z ∉ rest:=fun hm=>e (hs ▸ AR _ hm)
    have ht:=n3 (n2 j);rw [AJ i] at ht
    rcases k with ⟨a,b,m,rfl,hz⟩
    have hu:=BW ({a,b}:Finset ℕ) rest;have h1:=BZ a {b};simp only [BN] at h1;have hcard':(insert z rest).card=zs.length+1:=by
     rw [AJ i];rw [hs] at hc;simp only [BE] at hc;omega
    exact ⟨insert z rest,AL ⟨⟨{a,b},rest,⟨a,b,m,rfl,hz⟩,l,e,hs,rfl⟩,ih j hcard'⟩⟩
  . have i:z ∉ rest:=fun hm=>e (hs ▸ AR _ hm)
    have ht:=n3 (n2 j);rw [AJ i] at ht
    rcases k with ⟨a,rfl,_⟩
    have hu:=BW ({a}:Finset ℕ) rest;rw [hs] at hc;simp only [BN,BE] at hu hc;omega
lemma Yp {q p:Bool} {s0 s1 i7:Finset ℕ} {z1 z2:ℕ}
  (h1:r8 bop uop q s0 z1 s1) (h2:r8 bop uop p s1 z2 i7)
  (a2:¬ G1 bop uop p z1 s1 z2 i7) :
  (∃ s' ⊆ s0,r8 bop uop q s' z1 i7) \/
  (z2 < z1/\∃ sm,r8 bop uop p s0 z2 sm/\r8 bop uop q sm z1 i7):=by
 rcases h1 with ⟨A1,r1,y,k,hs0,hs1⟩
 rcases h2 with ⟨A2,r2,v,j,hs1',z⟩
 have ab:z1≠z2:=fun he=>j (hs1 ▸ he ▸ BS _ _);have o:¬ (z1=0\/z1 ∈ A2\/z1 < z2):=fun hc =>
  a2 ⟨A2,r2,v,hc,j,hs1',z⟩
 have i:z1 ∉ A2:=fun hm=>o (AI (AL hm));have ac:z2 < z1:=by
  have hle:z2 ≤ z1:=CA (fun h=>o (AI (AI h)));omega
 have t:z1 ∈ r2:=by
  have hm:z1 ∈ A2 ∪ r2:=hs1' ▸ hs1 ▸ BS _ _;exact (Finset.mem_union.mp hm).resolve_left i
 let Q:=r2.erase z1
 have u:z1 ∉ Q:=Finset.notMem_erase z1 r2;have f:r2=insert z1 Q:=(EE t).symm;have m:z1 ∉ r1:=fun hm=>k (hs0 ▸ AR _ hm);have e:r1=A2 ∪ Q:=by
  ext x
  have aa:x ∈ insert z1 r1<->x ∈ insert z1 (A2 ∪ Q):=by
   have:insert z1 r1=A2 ∪ insert z1 Q:=by rw [← hs1,hs1',← f]
   rw [this,FD]
  by_cases hx:x=z1
  . subst hx;simp [m,i,u]
  . simpa [AY,hx] using aa
 by_cases n:z2 ∈ s0
 . left
   have l:z2 ∉ r1:=fun hm=>j (hs1 ▸ BT hm);have r:z2 ∈ A1:=(Finset.mem_union.mp (hs0 ▸ n)).resolve_right l;refine ⟨A1 ∪ Q,?_,A1,insert z2 Q,y,?_,?_,?_⟩
   . rw [hs0,e];exact DG CN
   . intro hm;exact k (hs0 ▸ (DG (e ▸ CN)) hm)
   . ext x;simp only [DQ,AY]
     constructor
     . rintro (h | h)
       . exact AL h
       . exact AI (AI h)
     . rintro (h | rfl | h)
       . exact AL h
       . exact AL r
       . exact AI h
   . rw [z,f,EG]
 . right
   refine ⟨ac,insert z2 (A1 ∪ Q),
    ⟨A2,A1 ∪ Q,v,n,?_,rfl⟩,
    ⟨A1,insert z2 Q,y,?_,?_,?_⟩⟩
   . rw [hs0,e];ext x;simp only [DQ];tauto
   . intro hm;rcases Finset.mem_insert.mp hm with he | hm'
     . exact ab he
     . exact k (hs0 ▸ (DG (e ▸ CN)) hm')
   . rw [FD]
   . rw [z,f,EG]
def D7:List ℕ->List ℕ->Prop
 | [],[]=>False
 | a::xs,b::ys=>a < b\/(a=b/\D7 xs ys)
 | _,_=>False
lemma Xp (e:List ℕ) {xs ys:List ℕ} (h:D7 xs ys) :
  D7 (e++xs) (e++ys):=by
 induction e with
 | nil=>exact h
 | cons a e ih=>exact AI ⟨rfl,ih⟩
lemma Zb:∀ (t:ℕ) (P:List ℕ->Prop),
  (∃ xs,xs.length=t/\P xs) ->
  ∃ xs,xs.length=t/\P xs/\∀ ys,ys.length=t->P ys->¬ D7 ys xs:=by
 intro t;induction t with
 | zero =>
  intro P ⟨xs,f,hP⟩;have hx:xs=[]:=CX f;subst hx;exact ⟨[],rfl,hP,fun ys k _=>by rw [CX k];exact id⟩
 | succ t ih =>
  intro P hex
  classical
  have e:∃ a:ℕ,∃ tl:List ℕ,tl.length=t/\P (a::tl):=by
   rcases hex with ⟨xs,f,hP⟩
   cases xs with
   | nil=>simp at f
   | cons a tl=>exact ⟨a,tl,Nat.succ.inj f,hP⟩
  let a0:=Nat.find e
  have ha0:∃ tl:List ℕ,tl.length=t/\P (a0::tl):=Nat.find_spec e;obtain ⟨tl0,i,l,h⟩:=ih (fun tl=>P (a0::tl)) ha0;refine ⟨a0::tl0,by simp [i],l,fun ys k m j=>?_⟩
  cases ys with
  | nil=>simp at k
  | cons b yt =>
   rcases j with n | ⟨rfl,hlex'⟩
   . exact Nat.find_min e n ⟨yt,Nat.succ.inj k,m⟩
   . exact h yt (Nat.succ.inj k) m hlex'
def u3 (f:ℕ->ℕ->Finset ℕ) (e:ℕ->Finset ℕ):ℕ->List ℕ->Finset ℕ->Finset ℕ->Prop
 | un,[],s0,s=>un=0/\s=s0
 | un,z::zs,s0,s=>∃ sm,
   (r8 f e false s0 z sm/\u3 f e un zs sm s) \/
   (0 < un/\r8 f e true s0 z sm/\u3 f e (un - 1) zs sm s)
lemma Yb {u1 u2:ℕ} {p q:List ℕ} {s0 s1 i7:Finset ℕ}
  (h1:u3 bop uop u1 p s0 s1) (h2:u3 bop uop u2 q s1 i7) :
  u3 bop uop (u1+u2) (p++q) s0 i7:=by
 induction p generalizing u1 s0 with
 | nil=>rcases h1 with ⟨rfl,rfl⟩;simpa using h2
 | cons z p ih =>
  rcases h1 with ⟨sm,⟨hs,e⟩ | ⟨hpos,hs,e⟩⟩
  . exact ⟨sm,AL ⟨hs,ih e⟩⟩
  . have f:(u1 - 1)+u2=(u1+u2) - 1:=by omega
    exact ⟨sm,AI ⟨by omega,hs,f ▸ ih e⟩⟩
lemma Yq {un:ℕ} {e:Bool} {p:List ℕ} {s0 s1 i7:Finset ℕ} {z:ℕ}
  (h1:u3 bop uop un p s0 s1) (h2:r8 bop uop e s1 z i7) :
  u3 bop uop (un+e.toNat) (p++[z]) s0 i7:=by
 apply Yb h1
 cases e with
 | false=>exact ⟨i7,AL ⟨h2,rfl,rfl⟩⟩
 | true=>exact ⟨i7,AI ⟨Nat.zero_lt_one,h2,rfl,rfl⟩⟩
lemma Xd {u1 u2:ℕ} {p q:List ℕ} {s0 s1:Finset ℕ}
  (h1:u3 bop uop u1 p s0 s1) (h2:i4 bop uop goal u2 q s1) :
  i4 bop uop goal (u1+u2) (p++q) s0:=by
 induction p generalizing u1 s0 with
 | nil=>rcases h1 with ⟨rfl,rfl⟩;simpa using h2
 | cons z p ih =>
  rcases h1 with ⟨sm,⟨hs,e⟩ | ⟨hpos,hs,e⟩⟩
  . exact ⟨sm,AL ⟨hs,ih e⟩⟩
  . have f:(u1 - 1)+u2=(u1+u2) - 1:=by omega
    exact ⟨sm,AI ⟨by omega,hs,f ▸ ih e⟩⟩
lemma Xm {un:ℕ} {p:List ℕ} {f s0 s:Finset ℕ}
  (l:s0 ⊆ f) (h:u3 bop uop un p s0 s) :
  l8 bop uop p.length un f s:=by
 have go:∀ (p:List ℕ) (u e un1:ℕ) (s1 i7:Finset ℕ),
   l8 bop uop u e f s1->u3 bop uop un1 p s1 i7 ->
   l8 bop uop (u+p.length) (e+un1) f i7:=by
  intro p;induction p with
  | nil =>
   intro u e un1 s1 i7 hr i
   rcases i with ⟨rfl,rfl⟩;simpa using hr
  | cons z p ih =>
   intro u e un1 s1 i7 hr i
   rcases i with ⟨sm,⟨k,j⟩ | ⟨hpos,k,j⟩⟩
   . have hr':=Bo hr k
     have res:=ih (u+1) e un1 sm i7 (by simpa using hr') j
     simpa [BE,Nat.add_assoc,FL,Nat.add_left_comm] using res
   . have hr':=Bo hr k
     have res:=ih (u+1) (e+1) (un1 - 1) sm i7 (by simpa using hr') j
     have m:(e+1)+(un1 - 1)=e+un1:=by omega
     rw [m] at res;simpa [BE,Nat.add_assoc,FL,Nat.add_left_comm] using res
 simpa using go p 0 0 un s0 s l h
lemma Xf:∀ (L:List ℕ) (un:ℕ) (z1:ℕ) (h s:Finset ℕ),
  u3 bop uop un (L++[z1]) h s ->
  ∃ (i:Bool) (e:ℕ) (f:Finset ℕ),
   e+i.toNat=un/\u3 bop uop e L h f/\r8 bop uop i f z1 s:=by
 intro L;induction L with
 | nil =>
  intro un z1 h s hr;simp only [EB] at hr
  rcases hr with ⟨sm,⟨hs1,rfl,rfl⟩ | ⟨o,hs1,h0,rfl⟩⟩
  . exact ⟨false,0,h,rfl,⟨rfl,rfl⟩,hs1⟩
  . exact ⟨true,0,h,by simp only [EC];omega,⟨rfl,rfl⟩,hs1⟩
 | cons u us ihp =>
  intro un z1 h s hr
  rcases hr with ⟨sm,⟨n,j⟩ | ⟨o,n,j⟩⟩
  . obtain ⟨i,e,f,l,k,m⟩:=ihp un z1 sm s j
    exact ⟨i,e,f,l,⟨sm,AL ⟨n,k⟩⟩,m⟩
  . obtain ⟨i,e,f,l,k,m⟩:=ihp (un - 1) z1 sm s j
    exact ⟨i,e+1,f,by omega,⟨sm,AI ⟨CU _,n,by simpa using k⟩⟩,m⟩
lemma Xz {k t:ℕ} {av0 s0:Finset ℕ} {full_zs:List ℕ} (hs0:s0 ⊆ av0)
  (aa:∀ zs,zs.length < t->∀ s ⊆ av0,¬ i4 bop uop goal k zs s)
  (a2:∀ ys,ys.length=t->(∃ s' ⊆ av0,i4 bop uop goal k ys s')->¬ D7 ys full_zs) :
  ∀ (o:List ℕ) (p:List ℕ) (h f:ℕ) (s:Finset ℕ),
   h+f ≤ k ->
   p++o=full_zs ->
   full_zs.length=t ->
   u3 bop uop h p s0 s ->
   i4 bop uop goal f o s ->
   m4 bop uop goal f (p.getLastD 0) o s:=by
 intro o;induction o with
 | nil=>intro p h f s _ _ _ _ am;exact am
 | cons z2 o ih =>
  intro p h f s hsum j x n am;have r:∀ (m:Bool) (i:ℕ) (s_next:Finset ℕ),
    m.toNat+i ≤ f ->
    r8 bop uop m s z2 s_next ->
    i4 bop uop goal i o s_next ->
    G1 bop uop m (p.getLastD 0) s z2 s_next /\
    m4 bop uop goal i z2 o s_next:=by
   intro m i s_next hnu2 q e;have aj:G1 bop uop m (p.getLastD 0) s z2 s_next:=by
    cases hpeq:p.reverse with
    | nil =>
     have hp:p=[]:=List.reverse_eq_nil_iff.mp hpeq;subst hp
     rcases q with ⟨A,rest,av,hz,hs,hs'⟩
     exact ⟨A,rest,av,AL rfl,hz,hs,hs'⟩
    | cons z1 prev_rev =>
     have hp:p=prev_rev.reverse++[z1]:=by
      have:=congrArg List.reverse hpeq;simpa using this
     have y:p.getLastD 0=z1:=by rw [hp];simp
     rw [y]
     by_contra hnot
     obtain ⟨isU1,u_prev,s_prev,hu_eq,u,ap⟩ :=
      Xf prev_rev.reverse h z1 s0 s (hp ▸ n)
     rcases Yp ap q hnot with ⟨s',hs'sub,l⟩ | ⟨aw,sm,ad,ac⟩
     . have ai:l8 bop uop prev_rev.reverse.length u_prev av0 s' :=
        Q7 (Xm hs0 u) hs'sub
       have v:i4 bop uop goal (isU1.toNat+i) (z1::o) s':=by
        cases isU1 with
        | false=>exact ⟨s_next,AL ⟨l,by simpa using e⟩⟩
        | true=>exact ⟨s_next,AI ⟨by simp only [EC];omega,l,by simpa using e⟩⟩
       have al:j7 bop uop goal (1+o.length) (isU1.toNat+i) s':=by
        simpa [FL] using Bl v
       have ag:j7 bop uop goal (prev_rev.reverse.length+(1+o.length)) k av0 :=
        B5 (Cf ai al) (by omega)
       obtain ⟨zs',hzs'_le,s_w,aq,ah⟩:=Cc ag;have ak:zs'.length < t:=by
        rw [← j,hp] at x;simp only [EH,BE,List.length_nil] at x;omega
       exact aa zs' ak s_w aq ah
     . let ys:=prev_rev.reverse++(z2::z1::o)
       have z:i4 bop uop goal (m.toNat+(isU1.toNat+i)) (z2::z1::o) s_prev:=by
        have h1:i4 bop uop goal (isU1.toNat+i) (z1::o) sm:=by
         cases isU1 with
         | false=>exact ⟨s_next,AL ⟨ac,by simpa using e⟩⟩
         | true=>exact ⟨s_next,AI ⟨by simp only [EC];omega,ac,by simpa using e⟩⟩
        cases m with
        | false=>exact ⟨sm,AL ⟨ad,by simpa using h1⟩⟩
        | true=>exact ⟨sm,AI ⟨by simp only [EC];omega,ad,by simpa using h1⟩⟩
       have af:i4 bop uop goal k ys s0 :=
        Bp (Xd u z) (by omega)
       have ab:ys.length=t:=by
        rw [← j,hp] at x;simp only [ys,EH,BE,List.length_nil] at x ⊢;omega
       have au:D7 ys full_zs:=by
        have ao:full_zs=prev_rev.reverse++(z1::z2::o):=by rw [← j,hp];simp
        rw [ao];exact Xp prev_rev.reverse (AL aw)
       exact a2 ys ab ⟨s0,hs0,af⟩ au
   have hreach':u3 bop uop (h+m.toNat) (p++[z2]) s0 s_next:=Yq n q;have heq':(p++[z2])++o=full_zs:=by simpa [BC] using j
   have hlast':(p++[z2]).getLastD 0=z2:=by simp
   have htl_por:=ih (p++[z2]) (h+m.toNat) i s_next (by omega) heq' x hreach' e
   rw [hlast'] at htl_por;exact ⟨aj,htl_por⟩
  rcases am with ⟨s_next,⟨q,e⟩ | ⟨ar,q,e⟩⟩
  . obtain ⟨an,ae⟩:=r false f s_next (by simp) q e
    exact ⟨s_next,AL ⟨an,ae⟩⟩
  . obtain ⟨an,ae⟩:=r true (f - 1) s_next (by simp;omega) q e
    exact ⟨s_next,AI ⟨ar,an,ae⟩⟩
theorem Yt {k nu:ℕ} {j:Finset ℕ} (h:j7 bop uop goal k nu j) :
  ∃ zs:List ℕ,zs.length ≤ k/\∃ s ⊆ j,m4 bop uop goal nu 0 zs s:=by
 classical
 obtain ⟨zs0,p,s0,hs0,l⟩:=Cc h;have n:∃ t:ℕ,∃ zs:List ℕ,zs.length=t/\∃ s ⊆ j,i4 bop uop goal nu zs s :=
  ⟨zs0.length,zs0,rfl,s0,hs0,l⟩
 let t:=Nat.find n
 have m:t ≤ k:=le_trans (Nat.find_min' n ⟨zs0,rfl,s0,hs0,l⟩) p;have i:∃ zs:List ℕ,zs.length=t/\∃ s ⊆ j,i4 bop uop goal nu zs s:=Nat.find_spec n;have f:∀ zs,zs.length < t->∀ s ⊆ j,¬ i4 bop uop goal nu zs s:=by
  intro zs q s hs o;exact Nat.find_min n q ⟨zs,rfl,s,hs,o⟩
 obtain ⟨zs,e,⟨s,hs,o⟩,hlex_min⟩ :=
  Zb t (fun xs=>∃ s ⊆ j,i4 bop uop goal nu xs s) i
 refine ⟨zs,e ▸ m,s,hs,?_⟩;have hpor:=Xz hs f hlex_min zs [] 0 nu s (by omega) rfl e ⟨rfl,rfl⟩ o
 simpa using hpor
end Por
section Lists
theorem aP {β:Type} (L:List β) (f:β->Bool) (c:ℕ)
  (h1:(L.take c).all f=true) (h2:(L.drop c).all f=true):L.all f=true:=by
 rw [← EY c L,ED,h1,h2];rfl
theorem aZ {β:Type} (L:List β) (f:β->Bool) (s c:ℕ)
  (h1:((L.drop s).take c).all f=true) (h2:(L.drop (s+c)).all f=true) :
  (L.drop s).all f=true:=by
 have h2':((L.drop s).drop c).all f=true:=by rwa [List.drop_drop]
 rw [← EY c (L.drop s),ED,h1,h2'];rfl
theorem B2 {β:Type} {L:List β} {f:β->Bool} {c:ℕ}
  (h1:(L.take c).all f=true) (h2:(L.drop c).all f=true):L.all f=true :=
 aP L f c h1 h2
theorem n1 {β:Type} {L:List β} {f:β->Bool} {s c:ℕ}
  (h1:((L.drop s).take c).all f=true) (h2:(L.drop (s+c)).all f=true) :
  (L.drop s).all f=true :=
 aZ L f s c h1 h2
theorem a1 {α:Type} {P:α->Prop}:∀ x ∈ ([]:List α),P x:=fun _ h=>nomatch h
theorem aR {α:Type} {P:α->Prop} {a:α} {l:List α} (ha:P a) (hl:∀ x ∈ l,P x) :
 ∀ x ∈ a::l,P x:=fun _ h=>(List.mem_cons.mp h).elim (fun e=>e ▸ ha) (hl _)
theorem I4 {α:Type} {f:α->ℕ} {goal:ℕ} {ws:List α}
  (hn:(ws.map f).Nodup) (hs:(ws.map f).toFinset={goal}) :
  ∃ a,ws=[a]/\f a=goal:=by
 have hc:=AP hn;rw [hs] at hc
 cases ws with
 | nil=>simp at hc
 | cons w ws =>
  cases ws with
  | nil=>exact ⟨w,rfl,by simpa using hs⟩
  | cons=>simp at hc
lemma Da {α:Type} {a b:α} {ws:List α} (ha:a ∈ ws) (hb:b ∈ ws) (e:a≠b) :
  ∃ l0 l1 post,ws=l0++(a::(l1++(b::post)))\/ws=l0++(b::(l1++(a::post))):=by
 induction ws with
 | nil=>simp at ha
 | cons x xs ih =>
  simp only [CH] at ha hb
  rcases ha with rfl | ha'
  . rcases hb with rfl | hb'
    . exact absurd rfl e
    . obtain ⟨l1,post,rfl⟩:=EI hb'
      exact ⟨[],l1,post,AL rfl⟩
  . rcases hb with rfl | hb'
    . obtain ⟨l1,post,rfl⟩:=EI ha'
      exact ⟨[],l1,post,AI rfl⟩
    . obtain ⟨l0,l1,post,h | h⟩:=ih ha' hb'
      . exact ⟨x::l0,l1,post,AL (by simp [h])⟩
      . exact ⟨x::l0,l1,post,AI (by simp [h])⟩
end Lists
section BitPacked
lemma i5 (a b:ℕ):AD a b=a&&&b:=rfl
lemma i1 (a b:ℕ):AC a b=a|||b:=rfl
lemma u4 (a b:ℕ):BA a b=a^^^b:=rfl
theorem d9 {α:Type} (f t:α) (c:Bool) :
  (DB (motive:=fun _=>α) f t c)=if c=true then t else f:=by
 cases c <;> rfl
def b9 (x l:ℕ):ℕ:=(x>>>(6*l))&&&63
lemma J8 (x l:ℕ):b9 x l=(x/64^l) % 64:=by
 unfold b9;have f:(63:ℕ)=2^6 - 1:=by decide
 have e:(64:ℕ)^l=2^(6*l):=by
  have:(64:ℕ)=2^6:=by decide
  rw [this,← FP]
 rw [EK,f,Nat.and_two_pow_sub_one_eq_mod,e]
lemma n7 (x:ℕ):b9 x 0=x % 64:=by rw [J8];simp
lemma n6 (x l:ℕ):b9 x (l+1)=b9 (x/64) l:=by
 rw [J8,J8,Nat.div_div_eq_div_mul,CE,CF]
lemma w3 (x y l:ℕ):b9 (x&&&y) l=b9 x l&&&b9 y l:=by
 unfold b9;apply AH;intro r;simp only [AK,DX]
 cases x.testBit (6*l+r) <;> cases y.testBit (6*l+r) <;> cases (63:ℕ).testBit r <;> rfl
lemma r7 (x y l:ℕ):b9 (x|||y) l=b9 x l|||b9 y l:=by
 unfold b9;apply AH;intro r;simp only [AK,AQ,DX]
 cases x.testBit (6*l+r) <;> cases y.testBit (6*l+r) <;> cases (63:ℕ).testBit r <;> rfl
lemma Q9:∀ (L x y:ℕ),x < 64^L->y < 64^L ->
  (∀ l < L,b9 x l+b9 y l < 64) ->
  x+y < 64^L/\∀ l < L,b9 (x+y) l=b9 x l+b9 y l:=by
 intro L;induction L with
 | zero =>
  intro x y hx hy _;have m:x=0:=by simp at hx;omega
  have k:y=0:=by simp at hy;omega
  subst m k;exact ⟨by decide,fun l hl=>by omega⟩
 | succ L ih =>
  intro x y hx hy e;have hx':x/64 < 64^L:=BY (by simpa [CE,CF] using hx)
  have hy':y/64 < 64^L:=BY (by simpa [CE,CF] using hy)
  have h0:x % 64+y % 64 < 64:=by simpa [n7] using e 0 (CU L)
  have f:∀ l < L,b9 (x/64) l+b9 (y/64) l < 64:=fun l hl=>by
   simpa [n6] using e (l+1) (DR hl)
  obtain ⟨hlt',h⟩:=ih (x/64) (y/64) hx' hy' f;have j:(x+y)/64=x/64+y/64:=by omega
  have i:(x+y) % 64=x % 64+y % 64:=by omega
  refine ⟨?_,fun l hl=>?_⟩
  . have:64^(L+1)=64*64^L:=by rw [CE,CF]
    omega
  . cases l with
    | zero=>rw [n7,n7,n7,i]
    | succ l=>rw [n6,n6,n6,j];exact h l (CM hl)
lemma l5:∀ (L x y:ℕ),x < 64^L->y < 64^L ->
  (∀ l < L,b9 y l ≤ b9 x l) ->
  x - y < 64^L/\∀ l < L,b9 (x - y) l=b9 x l - b9 y l:=by
 intro L;induction L with
 | zero =>
  intro x y hx hy _;have p:x=0:=by simp at hx;omega
  have o:y=0:=by simp at hy;omega
  subst p o;exact ⟨by decide,fun l hl=>by omega⟩
 | succ L ih =>
  intro x y hx hy n;have hx':x/64 < 64^L:=BY (by simpa [CE,CF] using hx)
  have hy':y/64 < 64^L:=BY (by simpa [CE,CF] using hy)
  have h0:y % 64 ≤ x % 64:=by simpa [n7] using n 0 (CU L)
  have e:∀ l < L,b9 (y/64) l ≤ b9 (x/64) l:=fun l hl=>by
   simpa [n6] using n (l+1) (DR hl)
  obtain ⟨hlt',f⟩:=ih (x/64) (y/64) hx' hy' e;have hge_div:y/64 ≤ x/64:=by
   by_contra m
   have q:x/64 < y/64:=Nat.lt_of_not_le m
   have:∀ (k a b:ℕ),a < 64^k->b < 64^k->(∀ l < k,b9 b l ≤ b9 a l)->b ≤ a:=by
    intro k;induction k with
    | zero=>intro a b ha hb _;simp at ha hb;omega
    | succ k ihk =>
     intro a b ha hb h;have ha':a/64 < 64^k:=BY (by simpa [CE,CF] using ha)
     have hb':b/64 < 64^k:=BY (by simpa [CE,CF] using hb)
     have hhd:b % 64 ≤ a % 64:=by simpa [n7] using h 0 (CU k)
     have htl:=ihk (a/64) (b/64) ha' hb' (fun l hl=>by simpa [n6] using h (l+1) (DR hl))
     omega
   exact absurd (this L (x/64) (y/64) hx' hy' e) (Nat.not_le_of_gt q)
  have j:(x - y)/64=x/64 - y/64:=by omega
  have i:(x - y) % 64=x % 64 - y % 64:=by omega
  refine ⟨lt_of_le_of_lt (Nat.sub_le x y) hx,fun l hl=>?_⟩
  cases l with
  | zero=>rw [n7,n7,n7,i]
  | succ l=>rw [n6,n6,n6,j];exact f l (CM hl)
def g7:ℕ->ℕ
 | 0=>0
 | L+1=>32+64*g7 L
def k8 (K:ℕ):List (ℕ×ℕ)->ℕ
 | []=>0
 | (_,lb)::rest=>(32+K - lb)+64*k8 K rest
lemma y9:∀ (L x:ℕ),x < 64^L ->
  (x&&&g7 L=g7 L<->∀ l < L,32 ≤ b9 x l):=by
 intro L;induction L with
 | zero =>
  intro x hx;have j:x=0:=by simp at hx;omega
  subst j;simp [g7]
 | succ L ih =>
  intro x hx;have hx':x/64 < 64^L:=BY (by simpa [CE,CF] using hx)
  have f:∀ a b:ℕ,(a&&&b=b)<->(a % 64&&&b % 64=b % 64/\(a/64)&&&(b/64)=b/64):=by
   intro a b;constructor
   . intro h;constructor
     . apply AH;intro r
       have e:(64:ℕ)=2^6:=by decide
       rw [AK,e,DH,DH]
       by_cases hr:r < 6
       . simp only [hr,decide_true,CC];rw [← AK,h]
       . simp [hr]
     . apply AH;intro r
       have e:(64:ℕ)=2^6:=by decide
       rw [AK,e,DI,DI,← AK,h]
   . rintro ⟨hlo,hhi⟩
     apply AH;intro r
     by_cases hr:r < 6
     . have e:(64:ℕ)=2^6:=by decide
       have h1:=congrArg (fun n=>n.testBit r) hlo;rw [AK,e,DH,DH] at h1;simp only [hr,decide_true,CC] at h1;rw [AK];exact h1
     . have e:(64:ℕ)=2^6:=by decide
       have hr':r=(r - 6)+6:=by omega
       have h1:=congrArg (fun n=>n.testBit (r - 6)) hhi;rw [AK,e,DI,DI] at h1;rw [hr',AK];exact h1
  rw [f];unfold g7;have hm:(32+64*g7 L) % 64=32:=by omega
  have hd:(32+64*g7 L)/64=g7 L:=by omega
  rw [hm,hd,ih (x/64) hx'];have i:∀ v < 64,(v&&&32=32<->32 ≤ v):=by decide
  rw [i (x % 64) (Nat.mod_lt x (by decide))]
  constructor
  . rintro ⟨h0,k⟩ l hl
    cases l with
    | zero=>rw [n7];exact h0
    | succ l=>rw [n6];exact k l (CM hl)
  . intro h;exact ⟨by simpa [n7] using h 0 (CU L),
     fun l hl=>by simpa [n6] using h (l+1) (DR hl)⟩
lemma I7 (K:ℕ) (lanes:List (ℕ×ℕ))
  (hK:K ≤ 30) (h:∀ p ∈ lanes,1 ≤ p.2/\p.2 ≤ 19+K) :
  k8 K lanes < 64^lanes.length /\
  ∀ l < lanes.length,b9 (k8 K lanes) l=32+K - (lanes.getD l (0,0)).2:=by
 induction lanes with
 | nil=>exact ⟨by simp [k8],fun l hl=>by simp at hl⟩
 | cons p rest ih =>
  have hp:=h p (by simp)
  obtain ⟨hlt,e⟩:=ih (fun q hq=>h q (CL _ hq));have hval:32+K - p.2 < 64:=by omega
  unfold k8;refine ⟨?_,fun l hl=>?_⟩
  . simp only [BE,CE,CF];omega
  . cases l with
    | zero=>rw [n7];simp only [DT];omega
    | succ l =>
     rw [n6];have f:((32+K - p.2)+64*k8 K rest)/64=k8 K rest:=by omega
     rw [f];simpa [DU] using e l (CM hl)
lemma v0 {x y L:ℕ} (hx:x < 64^L):x&&&y < 64^L :=
 lt_of_le_of_lt Nat.and_le_left hx
lemma T9 {u v:ℕ} (hu:u ≤ 1) (hv:v ≤ 1):(u|||v) ≤ 1/\((u|||v)=1->u=1\/v=1):=by
 rcases (by omega:u=0\/u=1) with rfl | rfl <;> rcases (by omega:v=0\/v=1) with rfl | rfl <;> decide
lemma K0 {u v:ℕ} (hu:u ≤ 1) (hv:v ≤ 1):(u&&&v) ≤ 1/\((u&&&v)=1->u=1/\v=1):=by
 rcases (by omega:u=0\/u=1) with rfl | rfl <;> rcases (by omega:v=0\/v=1) with rfl | rfl <;> decide
lemma Zf {x y:ℕ} (hx:x ≤ 1) (hy:y ≤ 1) :
  (x=0/\y=0->(x&&&y)=0/\x+y=0) /\
  (x=1\/y=1->x+y=(x&&&y)+1):=by
 rcases (by omega:x=0\/x=1) with rfl | rfl <;> rcases (by omega:y=0\/y=1) with rfl | rfl <;> decide
lemma Yi {aa ab ba bb:ℕ} (h1:aa ≤ 1) (h2:ab ≤ 1) (h3:ba ≤ 1) (h4:bb ≤ 1) :
  ((aa|||ab)&&&(ba|||bb)) ≤ ((aa|||ba)|||(ab&&&bb)):=by
 rcases (by omega:aa=0\/aa=1) with rfl | rfl <;> rcases (by omega:ab=0\/ab=1) with rfl | rfl <;>
 rcases (by omega:ba=0\/ba=1) with rfl | rfl <;> rcases (by omega:bb=0\/bb=1) with rfl | rfl <;> decide
lemma Ys {aa ab ba bb:ℕ} (h1:aa ≤ 1) (h2:ab ≤ 1) (h3:ba ≤ 1) (h4:bb ≤ 1) :
  ((aa|||ab)&&&(ba|||bb)) ≤ ((aa&&&ba)|||(ab|||bb)):=by
 rcases (by omega:aa=0\/aa=1) with rfl | rfl <;> rcases (by omega:ab=0\/ab=1) with rfl | rfl <;>
 rcases (by omega:ba=0\/ba=1) with rfl | rfl <;> rcases (by omega:bb=0\/bb=1) with rfl | rfl <;> decide
lemma Zg {u v x y:ℕ} (h1:u ≤ 1) (h2:v ≤ 1) (h3:x ≤ 1) (h4:y ≤ 1) :
  ((u|||x)|||(v&&&y)) ≤ 1:=by
 rcases (by omega:u=0\/u=1) with rfl | rfl <;> rcases (by omega:v=0\/v=1) with rfl | rfl <;>
 rcases (by omega:x=0\/x=1) with rfl | rfl <;> rcases (by omega:y=0\/y=1) with rfl | rfl <;> decide
lemma Zl {u v x y:ℕ} (h1:u ≤ 1) (h2:v ≤ 1) (h3:x ≤ 1) (h4:y ≤ 1) :
  ((u&&&x)|||(v|||y)) ≤ 1:=by
 rcases (by omega:u=0\/u=1) with rfl | rfl <;> rcases (by omega:v=0\/v=1) with rfl | rfl <;>
 rcases (by omega:x=0\/x=1) with rfl | rfl <;> rcases (by omega:y=0\/y=1) with rfl | rfl <;> decide
lemma u5 {x y L:ℕ} (hx:x < 64^L) (hy:y < 64^L):x|||y < 64^L:=by
 have e:(64:ℕ)^L=2^(6*L):=by
  have:(64:ℕ)=2^6:=by decide
  rw [this,← FP]
 rw [e] at hx hy ⊢;exact Nat.or_lt_two_pow hx hy
def m7:ℕ->ℕ
 | 0=>0
 | n+1=>1+64*m7 n
lemma Ce (L:ℕ):m7 L < 64^L:=by
 induction L with
 | zero=>decide
 | succ L ih =>
  unfold m7;rw [CE,CF];omega
lemma I2 (L l:ℕ) (hl:l < L):b9 (m7 L) l=1:=by
 induction L generalizing l with
 | zero=>omega
 | succ L ih =>
  unfold m7
  cases l with
  | zero=>rw [n7];omega
  | succ l =>
   rw [n6];have e:(1+64*m7 L)/64=m7 L:=by omega
   rw [e];exact ih l (CM hl)
lemma Xe (L:ℕ):g7 L=32*m7 L:=by
 induction L with
 | zero=>rfl
 | succ L ih =>
  unfold g7 m7;rw [ih];omega
lemma Yk (L:ℕ):AV (g7 L) 5=m7 L:=by
 change (g7 L)>>>5=m7 L;rw [EK,Xe];have e:(2:ℕ)^5=32:=by decide
 rw [e,Nat.mul_div_cancel_left _ (by decide)]
lemma J5 (x y l:ℕ):b9 (x^^^y) l=b9 x l^^^b9 y l:=by
 unfold b9;apply AH;intro r;simp only [AK,BB,DX]
 cases x.testBit (6*l+r) <;> cases y.testBit (6*l+r) <;> cases (63:ℕ).testBit r <;> rfl
lemma Cl {x y L:ℕ} (hx:x < 64^L) (hy:y < 64^L):x^^^y < 64^L:=by
 have e:64^L=2^(6*L):=by
  have:(64:ℕ)=2^6:=by decide
  rw [this,← FP]
 rw [e] at hx hy ⊢;exact Nat.xor_lt_two_pow hx hy
lemma Bx:∀ (L x y:ℕ),x < 64^L->y < 64^L ->
  (∀ l < L,b9 x l=b9 y l)->x=y:=by
 intro L;induction L with
 | zero =>
  intro x y hx hy _;simp at hx hy;omega
 | succ L ih =>
  intro x y hx hy e;have hx':x/64 < 64^L:=BY (by simpa [CE,CF] using hx)
  have hy':y/64 < 64^L:=BY (by simpa [CE,CF] using hy)
  have h0:x % 64=y % 64:=by simpa [n7] using e 0 (CU L)
  have hdiv:x/64=y/64:=ih (x/64) (y/64) hx' hy' (fun l hl=>by
   simpa [n6] using e (l+1) (DR hl))
  omega
lemma Zm {aa ab ba bb:ℕ} (h1:aa ≤ 1) (h2:ab ≤ 1) (h3:ba ≤ 1) (h4:bb ≤ 1)
  (ha:¬(aa=1/\ab=1)) (hb:¬(ba=1/\bb=1)) :
  let d:=(aa&&&(1^^^(ba|||bb)))|||(ba&&&(1^^^(aa|||ab)))
  d ≤ 1/\d+((aa|||ab)&&&(ba|||bb))=(aa|||ba)|||(ab&&&bb):=by
 rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h1 with rfl | rfl <;>
 rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h2 with rfl | rfl <;>
 rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h3 with rfl | rfl <;>
 rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h4 with rfl | rfl <;>
 first | exact False.elim (ha ⟨rfl,rfl⟩) | exact False.elim (hb ⟨rfl,rfl⟩) | decide
lemma Zr {aa ab ba bb:ℕ} (h1:aa ≤ 1) (h2:ab ≤ 1) (h3:ba ≤ 1) (h4:bb ≤ 1)
  (ha:¬(aa=1/\ab=1)) (hb:¬(ba=1/\bb=1)) :
  let d:=(ab&&&(1^^^(ba|||bb)))|||(bb&&&(1^^^(aa|||ab)))
  d ≤ 1/\d+((aa|||ab)&&&(ba|||bb))=(aa&&&ba)|||(ab|||bb):=by
 rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h1 with rfl | rfl <;>
 rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h2 with rfl | rfl <;>
 rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h3 with rfl | rfl <;>
 rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h4 with rfl | rfl <;>
 first | exact False.elim (ha ⟨rfl,rfl⟩) | exact False.elim (hb ⟨rfl,rfl⟩) | decide
lemma S2 (a b:ℕ):a ≤ a|||b:=by
 have go:∀ k x y:ℕ,x < 2^k->y < 2^k->(x|||y)=x+(y&&&(x^^^(x|||y))):=by
  intro k;induction k with
  | zero=>intro x y hx hy;simp at hx hy;subst hx hy;rfl
  | succ k ih =>
   intro x y hx hy;have hx':x/2 < 2^k:=BY (by simpa [CE,CF] using hx)
   have hy':y/2 < 2^k:=BY (by simpa [CE,CF] using hy)
   have hih:=ih (x/2) (y/2) hx' hy';have hd1:(x|||y)/2=(x/2)|||(y/2):=by
    apply AH;intro r;simp only [Nat.testBit_div_two,AQ]
   have hd2:(y&&&(x^^^(x|||y)))/2=(y/2)&&&((x/2)^^^((x/2)|||(y/2))):=by
    apply AH;intro r;simp only [Nat.testBit_div_two,AK,BB,AQ]
   have h1:∀ n:ℕ,n % 2=(n.testBit 0).toNat:=by
    intro n;rw [Nat.testBit_zero]
    rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h]
   have hm:(x|||y) % 2=x % 2+(y&&&(x^^^(x|||y))) % 2:=by
    rw [h1,h1,h1,AQ,AK,BB,AQ]
    cases x.testBit 0 <;> cases y.testBit 0 <;> decide
   omega
 have e:max a b < 2^(max a b+1) :=
  Nat.lt_trans (Nat.lt_succ_self (max a b)) (Nat.lt_two_pow_self)
 have h:=go (max a b+1) a b
  (lt_of_le_of_lt (le_max_left a b) e)
  (lt_of_le_of_lt (le_max_right a b) e)
 omega
lemma R9 (a b:ℕ):a&&&b ≤ a:=by
 have h:a=(a&&&b)|||a:=by
  apply AH;intro r;simp only [AQ,AK]
  cases a.testBit r <;> cases b.testBit r <;> rfl
 conv_rhs=>rw [h]
 exact S2 (a&&&b) a
lemma By (a b:ℕ):a&&&b ≤ b:=by
 rw [BQ];exact R9 b a
end BitPacked
section MaskOps
def e6 (M a b:ℕ):Finset ℕ:=({a&&&b,a|||b}:Finset ℕ).filter (fun z=>z≠0/\z≠M)
def f4 (M a:ℕ):Finset ℕ:=({M^^^a}:Finset ℕ).filter (fun z=>z≠0/\z≠M)
def j2 (M:ℕ) (av:Finset ℕ) (x:ℕ):Prop:=x=0\/x=M\/x ∈ av
lemma Cx (M a b:ℕ):e6 M a b=e6 M b a:=by
 simp [e6,BQ,BH,EP]
lemma u0 (M a b:ℕ):(a&&&b)&&&M=(a&&&M)&&&(b&&&M):=by
 apply AH;intro r;simp only [AK]
 cases a.testBit r <;> cases b.testBit r <;> cases M.testBit r <;> rfl
lemma u6 (M a b:ℕ):(a|||b)&&&M=(a&&&M)|||(b&&&M):=by
 apply AH;intro r;simp only [AK,AQ]
 cases a.testBit r <;> cases b.testBit r <;> cases M.testBit r <;> rfl
lemma G2 {M M':ℕ} (e:M'&&&M=M') (a:ℕ):(M^^^a)&&&M'=M'^^^(a&&&M'):=by
 apply AH;intro r;have hm:=congrArg (fun n=>n.testBit r) e;simp only [AK,BB] at hm ⊢;revert hm;cases M'.testBit r <;> cases M.testBit r <;> cases a.testBit r <;> simp
lemma z4 {M x:ℕ} (h:x&&&M=x):x|||M=M:=by
 apply AH;intro r;have hm:=congrArg (fun n=>n.testBit r) h;simp only [AK,AQ] at hm ⊢;revert hm;cases x.testBit r <;> cases M.testBit r <;> simp
lemma Bv {M M':ℕ} (av:Finset ℕ) {a b z:ℕ}
  (ha:j2 M' av (a&&&M')) (hb:j2 M' av (b&&&M'))
  (hz:z ∈ e6 M a b) :
  j2 M' av (z&&&M') \/
  (∃ a' ∈ av,∃ b' ∈ av,a'≠b'/\(z&&&M') ∈ e6 M' a' b'):=by
 simp only [e6,BF,AY,AS] at hz
 by_cases h0:z&&&M'=0
 . exact AL (AL h0)
 . by_cases h1:z&&&M'=M'
   . exact AL (AI (AL h1))
   . rcases hz.1 with rfl | rfl
     . rw [u0] at h0 h1 ⊢
       rcases ha with ha0 | j | f
       . simp [ha0] at h0
       . left;rw [j,BQ,u0];simpa [CB] using hb
       . rcases hb with i | h | e
         . simp [i] at h0
         . left;rw [h,BU,CB];exact AI (AI f)
         . by_cases he:a&&&M'=b&&&M'
           . left;rw [he,CB];exact AI (AI e)
           . exact AI ⟨a&&&M',f,b&&&M',e,he,
              Finset.mem_filter.mpr ⟨by simp,h0,h1⟩⟩
     . rw [u6] at h0 h1 ⊢
       rcases ha with ha0 | j | f
       . left;rw [ha0,FA];exact hb
       . rw [j,BH,z4 (by rw [BU,CB])] at h1
         exact absurd rfl h1
       . rcases hb with i | h | e
         . left;rw [i,DK];exact AI (AI f)
         . rw [h,z4 (by rw [BU,CB])] at h1
           exact absurd rfl h1
         . by_cases he:a&&&M'=b&&&M'
           . left;rw [he,Nat.or_self];exact AI (AI e)
           . exact AI ⟨a&&&M',f,b&&&M',e,he,
              Finset.mem_filter.mpr ⟨by simp,h0,h1⟩⟩
lemma Bw {M M':ℕ} (e:M'&&&M=M') (av:Finset ℕ) {a z:ℕ}
  (ha:j2 M' av (a&&&M')) (hz:z ∈ f4 M a) :
  j2 M' av (z&&&M')\/(∃ a' ∈ av,(z&&&M') ∈ f4 M' a'):=by
 simp only [f4,BF,AS] at hz
 rcases hz with ⟨rfl,_⟩
 rw [G2 e]
 rcases ha with ha0 | h | f
 . left;right;left;simp [ha0]
 . left;left;simp [h]
 . by_cases h0:M'^^^(a&&&M')=0
   . exact AL (AL h0)
   . by_cases h1:M'^^^(a&&&M')=M'
     . exact AL (AI (AL h1))
     . exact AI ⟨a&&&M',f,Finset.mem_filter.mpr ⟨CO _,h0,h1⟩⟩
def f3 (M' w:ℕ):Bool:=decide (w&&&M'=0\/w&&&M'=M')
lemma v2 (M' w:ℕ):f3 M' w=true<->(w&&&M'=0\/w&&&M'=M'):=by
 unfold f3;simp
theorem Bk {M M' target:ℕ} (v:M'&&&M=M')
  (ae:target&&&M'≠0) (ad:target&&&M'≠M') :
  ∀ (zs:List ℕ) (nu:ℕ) (s:Finset ℕ) (av:Finset ℕ),
   i4 (e6 M) (f4 M) target nu zs s ->
   (∀ w ∈ s,j2 M' av (w&&&M')) ->
   ∃ m,m+(s.filter (fun w=>f3 M' w=true)).card ≤ zs.length /\
    j7 (e6 M') (f4 M') (target&&&M') m nu av:=by
 intro zs;induction zs with
 | nil =>
  intro nu s av y i;change s={target} at y;subst y;have ag:f3 M' target=false:=by
   cases h:f3 M' target
   . rfl
   . rcases (v2 M' target).mp h with h0 | h1
     . exact absurd h0 ae
     . exact absurd h1 ad
  have ah:({target}:Finset ℕ).filter (fun w=>f3 M' w=true)=∅:=by
   ext x;simp only [BF,AS,EF,iff_false,not_and]
   rintro rfl;simp [ag]
  refine ⟨0,by simp [ah],?_⟩
  rcases i target (CO _) with h0 | h1 | hm
  . exact absurd h0 ae
  . exact absurd h1 ad
  . exact hm
 | cons z zs ih =>
  intro nu s av y i
  rcases y with ⟨s',⟨⟨A,rest,⟨a,b,af,rfl,hz⟩,t,hs,rfl⟩,r⟩ |
            ⟨ac,⟨A,rest,⟨a,rfl,hz⟩,t,hs,rfl⟩,r⟩⟩
  . have a2:z ∉ rest:=fun hm=>t (hs ▸ AR _ hm)
    have f:∀ w ∈ rest,j2 M' av (w&&&M'):=fun w hw =>
     i w (hs ▸ AR _ hw)
    have o:a ∈ s:=hs ▸ AU _ (by simp)
    have u:b ∈ s:=hs ▸ AU _ (by simp)
    have ha_inv:=i a o;have hb_inv:=i b u;have e:(s.filter (fun w=>f3 M' w=true)).card ≤
      (rest.filter (fun w=>f3 M' w=true)).card +
      (if f3 M' a=true then 1 else 0)+(if f3 M' b=true then 1 else 0):=by
     rw [hs,FE];have hu:=BW (({a,b}:Finset ℕ).filter (fun w=>f3 M' w=true))
      (rest.filter (fun w=>f3 M' w=true))
     have hpair:(({a,b}:Finset ℕ).filter (fun w=>f3 M' w=true)).card ≤
       (if f3 M' a=true then 1 else 0)+(if f3 M' b=true then 1 else 0):=by
      rw [DN,EQ];split_ifs
      . exact le_trans (BZ _ _) (by simp)
      . simp
      . simp
      . simp
     omega
    have hcard_s':((insert z rest).filter (fun w=>f3 M' w=true)).card =
      (rest.filter (fun w=>f3 M' w=true)).card+(if f3 M' z=true then 1 else 0):=by
     rw [DN];split_ifs with hf
     . rw [AJ (fun hm=>a2 (Finset.mem_filter.mp hm).1)]
     . simp
    have p:f3 M' a=true->f3 M' b=true->f3 M' z=true:=by
     intro k n;rw [v2] at k n ⊢;simp only [e6,BF,AY,AS] at hz
     rcases hz.1 with rfl | rfl
     . rw [u0]
       rcases k with h1 | h1 <;> rcases n with h2 | h2 <;> simp [h1,h2]
     . rw [u6]
       rcases k with h1 | h1 <;> rcases n with h2 | h2 <;> simp [h1,h2]
    by_cases q:f3 M' a=true\/f3 M' b=true\/f3 M' z=true
    . have j:j2 M' av (z&&&M'):=by
       rcases q with k | n | hfz
       . rcases (v2 M' a).mp k with h0 | h1
         . simp only [e6,BF,AY,AS] at hz
           rcases hz.1 with rfl | rfl
           . rw [u0,h0];left;simp
           . rw [u6,h0,FA];exact hb_inv
         . simp only [e6,BF,AY,AS] at hz
           rcases hz.1 with rfl | rfl
           . rw [u0,h1,BQ,BU,CB];exact hb_inv
           . rw [u6,h1,BH,z4 (by rw [BU,CB])];right;left;rfl
       . rcases (v2 M' b).mp n with h0 | h1
         . simp only [e6,BF,AY,AS] at hz
           rcases hz.1 with rfl | rfl
           . rw [u0,h0];left;simp
           . rw [u6,h0,DK];exact ha_inv
         . simp only [e6,BF,AY,AS] at hz
           rcases hz.1 with rfl | rfl
           . rw [u0,h1,BU,CB];exact ha_inv
           . rw [u6,h1,z4 (by rw [BU,CB])];right;left;rfl
       . rcases (v2 M' z).mp hfz with h0 | h1
         . exact AL h0
         . exact AI (AL h1)
      have hinv':∀ w ∈ insert z rest,j2 M' av (w&&&M'):=fun w hw =>
       (Finset.mem_insert.mp hw).elim (fun he=>he ▸ j) (f w)
      obtain ⟨m',hm',hb'⟩:=ih nu (insert z rest) av r hinv';refine ⟨m',?_,hb'⟩;simp only [BE]
      cases k:f3 M' a <;> cases n:f3 M' b
      . simp only [k,n,AB,↓reduceIte] at e hcard_s';omega
      . simp only [k,n,AB,↓reduceIte] at e hcard_s';omega
      . simp only [k,n,AB,↓reduceIte] at e hcard_s';omega
      . have hfz:=p k n
        simp only [k,n,hfz,↓reduceIte] at e hcard_s';omega
    . push Not at q
      obtain ⟨k,n,hfz⟩:=q;have hfa':f3 M' a=false:=Bool.eq_false_iff.mpr k;have hfb':f3 M' b=false:=Bool.eq_false_iff.mpr n;have hfz':f3 M' z=false:=Bool.eq_false_iff.mpr hfz
      simp only [hfa',hfb',hfz',AB,↓reduceIte,Nat.add_zero] at e hcard_s'
      rcases Bv av ha_inv hb_inv hz with j | ⟨a',ha',b',hb',hab',hz'⟩
      . have hinv':∀ w ∈ insert z rest,j2 M' av (w&&&M'):=fun w hw =>
         (Finset.mem_insert.mp hw).elim (fun he=>he ▸ j) (f w)
        obtain ⟨m',hm',hbm'⟩:=ih nu (insert z rest) av r hinv';exact ⟨m',by simp only [BE];omega,hbm'⟩
      . have hinv':∀ w ∈ insert z rest,j2 M' (insert (z&&&M') av) (w&&&M'):=by
         intro w hw;rcases Finset.mem_insert.mp hw with rfl | hw'
         . exact AI (AI (BS _ _))
         . rcases f w hw' with h0 | h1 | hm
           . exact AL h0
           . exact AI (AL h1)
           . exact AI (AI (BT hm))
        obtain ⟨m',hm',hbm'⟩:=ih nu (insert z rest) (insert (z&&&M') av) r hinv';exact ⟨m'+1,by simp only [BE];omega,
         AI (AL ⟨a',ha',b',hb',hab',z&&&M',hz',hbm'⟩)⟩
  . have a2:z ∉ rest:=fun hm=>t (hs ▸ AR _ hm)
    have f:∀ w ∈ rest,j2 M' av (w&&&M'):=fun w hw =>
     i w (hs ▸ AR _ hw)
    have o:a ∈ s:=hs ▸ AU _ (by simp)
    have ha_inv:=i a o;have ab:z=M^^^a:=(Finset.mem_singleton.mp (Finset.mem_filter.mp hz).1);have l:f3 M' z=f3 M' a:=by
     rw [ab,Bool.eq_iff_iff,v2,v2,G2 v];constructor
     . rintro (h0 | h1)
       . right;have:=congrArg (M'^^^·) h0;simpa [← EN] using this
       . left;have:=congrArg (M'^^^·) h1;simpa [← EN] using this
     . rintro (h0 | h1)
       . right;simp [h0]
       . left;simp [h1]
    have e:(s.filter (fun w=>f3 M' w=true)).card ≤
      (rest.filter (fun w=>f3 M' w=true)).card+(if f3 M' a=true then 1 else 0):=by
     rw [hs,FE,EQ];have hu:=BW (if f3 M' a=true then {a} else ∅)
      (rest.filter (fun w=>f3 M' w=true))
     split_ifs at hu ⊢ <;> simp only [BN,Finset.card_empty] at hu <;> omega
    have hcard_s':((insert z rest).filter (fun w=>f3 M' w=true)).card =
      (rest.filter (fun w=>f3 M' w=true)).card+(if f3 M' a=true then 1 else 0):=by
     rw [DN,l];split_ifs with hf
     . rw [AJ (fun hm=>a2 (Finset.mem_filter.mp hm).1)]
     . simp
    by_cases k:f3 M' a=true
    . have j:j2 M' av (z&&&M'):=by
       rcases (v2 M' z).mp (l ▸ k) with h0 | h1
       . exact AL h0
       . exact AI (AL h1)
      have hinv':∀ w ∈ insert z rest,j2 M' av (w&&&M'):=fun w hw =>
       (Finset.mem_insert.mp hw).elim (fun he=>he ▸ j) (f w)
      obtain ⟨m',hm',hb'⟩:=ih (nu - 1) (insert z rest) av r hinv';exact ⟨m',by simp only [BE];omega,B5 hb' (by omega)⟩
    . rcases Bw v av ha_inv hz with j | ⟨a',ha',hz'⟩
      . have hinv':∀ w ∈ insert z rest,j2 M' av (w&&&M'):=fun w hw =>
         (Finset.mem_insert.mp hw).elim (fun he=>he ▸ j) (f w)
        obtain ⟨m',hm',hb'⟩:=ih (nu - 1) (insert z rest) av r hinv';exact ⟨m',by simp only [BE];omega,B5 hb' (by omega)⟩
      . have hinv':∀ w ∈ insert z rest,j2 M' (insert (z&&&M') av) (w&&&M'):=by
         intro w hw;rcases Finset.mem_insert.mp hw with rfl | hw'
         . exact AI (AI (BS _ _))
         . rcases f w hw' with h0 | h1 | hm
           . exact AL h0
           . exact AI (AL h1)
           . exact AI (AI (BT hm))
        obtain ⟨m',hm',hb'⟩:=ih (nu - 1) (insert z rest) (insert (z&&&M') av) r hinv';exact ⟨m'+1,by simp only [BE];omega,
         AI (AI ⟨ac,a',ha',z&&&M',hz',hb'⟩)⟩
end MaskOps
section Encoding
def w9:List Bool->ℕ
 | []=>0
 | b::l=>b.toNat+2*w9 l
theorem T3 (l:List Bool) (i:ℕ):(w9 l).testBit i=l.getD i false:=by
 induction l generalizing i with
 | nil=>simp [w9]
 | cons b l ih =>
  cases i with
  | zero=>simp only [w9,Nat.testBit_zero,DT];cases b <;> simp
  | succ i =>
   rw [Nat.testBit_add_one,DU,← ih i]
   congr 1;simp only [w9];cases b
   . simp
   . simp;omega
lemma L6 (w p:ℕ):AE (AD w (FB 2 p)) 0=!w.testBit p:=by
 change (w&&&2^p==0)=!w.testBit p;cases hb:w.testBit p
 . simp only [AZ,beq_iff_eq];apply AH;intro k
   rw [Nat.testBit_and,Nat.testBit_two_pow];by_cases hk:p=k
   . subst hk;simp [hb]
   . simp [hk]
 . simp only [AN,beq_eq_false_iff_ne];intro h0
   have:=congrArg (·.testBit p) h0;rw [Nat.testBit_and,Nat.testBit_two_pow] at this;simp [hb] at this
def t7 (pairs:List (ℕ×ℕ)) (w:ℕ):ℕ :=
 CJ (motive:=fun _=>ℕ) 0 (fun pq _ ih=>DB (motive:=fun _=>ℕ) (FR 1 (EU 2 ih)) (EU 2 ih) (AE (AD w (FB 2 pq.1)) 0)) pairs
def t6 (pairs:List (ℕ×ℕ)) (w:ℕ):ℕ :=
 CJ (motive:=fun _=>ℕ) 0 (fun pq _ ih=>DB (motive:=fun _=>ℕ) (FR 1 (EU 2 ih)) (EU 2 ih) (AE (AD w (FB 2 pq.2)) 0)) pairs
lemma mS (pairs:List (ℕ×ℕ)) (w:ℕ):t7 pairs w=w9 (pairs.map fun pq=>w.testBit pq.1):=by
 induction pairs with
 | nil=>rfl
 | cons pq tl ih =>
  change DB (motive:=fun _=>ℕ) (FR 1 (EU 2 (t7 tl w))) (EU 2 (t7 tl w)) (AE (AD w (FB 2 pq.1)) 0)=_;rw [L6,ih,BV,w9];cases w.testBit pq.1 <;> simp
lemma mR (pairs:List (ℕ×ℕ)) (w:ℕ):t6 pairs w=w9 (pairs.map fun pq=>w.testBit pq.2):=by
 induction pairs with
 | nil=>rfl
 | cons pq tl ih =>
  change DB (motive:=fun _=>ℕ) (FR 1 (EU 2 (t6 tl w))) (EU 2 (t6 tl w)) (AE (AD w (FB 2 pq.2)) 0)=_;rw [L6,ih,BV,w9];cases w.testBit pq.2 <;> simp
lemma Cj {α:Type} (l:List α) (f:α->Bool) (r:ℕ) :
  (l.map f).getD r false=if h:r < l.length then f l[r] else false:=by
 simp only [List.getD_eq_getElem?_getD,List.getElem?_map];by_cases h:r < l.length <;> simp [h]
lemma r6 (pairs:List (ℕ×ℕ)) (w r:ℕ) :
  (t7 pairs w).testBit r=if h:r < pairs.length then w.testBit pairs[r].1 else false:=by
 rw [mS,T3,Cj]
lemma r5 (pairs:List (ℕ×ℕ)) (w r:ℕ) :
  (t6 pairs w).testBit r=if h:r < pairs.length then w.testBit pairs[r].2 else false:=by
 rw [mR,T3,Cj]
lemma bP (pairs:List (ℕ×ℕ)) (a b:ℕ):t7 pairs (a&&&b)=t7 pairs a&&&t7 pairs b:=by
 apply AH;intro r;rw [AK,r6,r6,r6];split_ifs <;> simp
lemma cK (pairs:List (ℕ×ℕ)) (a b:ℕ):t7 pairs (a|||b)=t7 pairs a|||t7 pairs b:=by
 apply AH;intro r;rw [AQ,r6,r6,r6];split_ifs <;> simp
lemma bF (pairs:List (ℕ×ℕ)) (a b:ℕ):t6 pairs (a&&&b)=t6 pairs a&&&t6 pairs b:=by
 apply AH;intro r;rw [AK,r5,r5,r5];split_ifs <;> simp
lemma bW (pairs:List (ℕ×ℕ)) (a b:ℕ):t6 pairs (a|||b)=t6 pairs a|||t6 pairs b:=by
 apply AH;intro r;rw [AQ,r5,r5,r5];split_ifs <;> simp
lemma bQ {M:ℕ} {pairs:List (ℕ×ℕ)} (hM:∀ pq ∈ pairs,M.testBit pq.1=true) (a:ℕ) :
  t7 pairs (M^^^a)=(2^pairs.length - 1)^^^t7 pairs a:=by
 apply AH;intro r;rw [BB,AO,r6,r6]
 by_cases hr:r < pairs.length
 . simp [hr,BB,hM _ (BM hr)]
 . simp [hr]
lemma bG {M:ℕ} {pairs:List (ℕ×ℕ)} (hM:∀ pq ∈ pairs,M.testBit pq.2=true) (a:ℕ) :
  t6 pairs (M^^^a)=(2^pairs.length - 1)^^^t6 pairs a:=by
 apply AH;intro r;rw [BB,AO,r5,r5]
 by_cases hr:r < pairs.length
 . simp [hr,BB,hM _ (BM hr)]
 . simp [hr]
def G5 (M target:ℕ) (e:List ℕ):List (ℕ×ℕ) :=
 (e.filter fun b=>M.testBit b&&target.testBit b).flatMap fun p =>
  (e.filter fun b=>M.testBit b&&!target.testBit b).map fun q=>(p,q)
def T5 (pq:ℕ×ℕ):Bool :=
 AE (pq.1/6) (pq.2/6)||AE (pq.1 % 6) (pq.2 % 6)
def v5 (M target:ℕ) (e:List ℕ):List (ℕ×ℕ) :=
 let pos:=e.filter fun b=>M.testBit b&&target.testBit b
 let neg:=e.filter fun b=>M.testBit b&&!target.testBit b
 (pos.flatMap fun p=>(neg.filter fun q=>T5 (p,q)).map fun q=>(p,q)) ++
 (pos.flatMap fun p=>(neg.filter fun q=>!T5 (p,q)).map fun q=>(p,q))
lemma R8 (M target:ℕ) (e:List ℕ) (pq:ℕ×ℕ) :
  pq ∈ v5 M target e<->pq ∈ G5 M target e:=by
 simp only [v5,G5,CI,DZ,CK,CT];constructor
 . rintro (⟨p,hp,q,⟨hq,_⟩,rfl⟩ | ⟨p,hp,q,⟨hq,_⟩,rfl⟩)
   . exact ⟨p,hp,q,hq,rfl⟩
   . exact ⟨p,hp,q,hq,rfl⟩
 . rintro ⟨p,hp,q,hq,rfl⟩
   cases ha:T5 (p,q)
   . right;exact ⟨p,hp,q,⟨hq,by simp [ha]⟩,rfl⟩
   . left;exact ⟨p,hp,q,⟨hq,ha⟩,rfl⟩
lemma S8 (M target:ℕ) (e:List ℕ) :
  ∀ pq ∈ v5 M target e,
   M.testBit pq.1=true/\target.testBit pq.1=true /\
   M.testBit pq.2=true/\target.testBit pq.2=false:=by
 intro pq f;rw [R8] at f;simp only [G5,DZ,CK,CT,AW,BL] at f
 rcases f with ⟨p,⟨_,k,i⟩,q,⟨_,j,h⟩,rfl⟩
 exact ⟨k,i,j,h⟩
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
structure h9 where
 ls:ℕ
 pz:ℕ
 ws:List J
 deriving DecidableEq
inductive m6 where
 | nil:m6
 | cons:J->ℕ->m6->m6
inductive e1 where
 | nil:e1
 | cons:J->ℕ->ℕ->e1->e1
section FastEval
def e2 (n:ℕ) (f:ℕ->Bool):Bool:=f n
def I1 {α:Type} (n:ℕ) (f:ℕ->α):α:=f n
theorem a6 (n:ℕ) (f:ℕ->Bool):e2 n f=f n:=rfl
theorem A7 {α:Type} (n:ℕ) (f:ℕ->α):I1 n f=f n:=rfl
def c5 (x y:Bool):Bool:=AA (motive:=fun _=>Bool)  y true x
theorem d7 (x y:Bool):c5 x y=(x||y):=by cases x <;> rfl
lemma g1 {c t:Bool} (h:AA (motive:=fun _=>Bool)  false t c=true) :
 c=true/\t=true:=by cases c <;> simp_all
lemma i0 {c t:Bool} (hc:c=true) (ht:t=true) :
 AA (motive:=fun _=>Bool)  false t c=true:=by rw [hc];exact ht
def i2 (ls a b s:ℕ):Bool :=
 AA (motive:=fun _=>Bool) 
  (AA (motive:=fun _=>Bool) 
   (AA (motive:=fun _=>Bool) 
    (AA (motive:=fun _=>Bool)  true false (AT s ls))
    true (AE b ls))
   true (AE a ls))
  true (AE ls 0)
def A6 (ls a s:ℕ):Bool :=
 AA (motive:=fun _=>Bool) 
  (AA (motive:=fun _=>Bool) 
   (AA (motive:=fun _=>Bool)  true false (AT s ls))
   true (AE a ls))
  true (AE ls 0)
theorem bS (ls a b s:ℕ) (h:ls=0\/ls=a\/ls=b\/ls < s):i2 ls a b s=true:=by
 unfold i2;simp only [d9]
 rcases h with rfl | h | h | hlt
 . simp
 . subst h;simp [BP]
 . subst h;simp [BP]
 . have hble:AT s ls=false:=by
    cases hb:AT s ls
    . rfl
    . have:=Nat.ble_eq.mp hb;omega
   split_ifs <;> simp_all
theorem aU (ls a s:ℕ) (h:ls=0\/ls=a\/ls < s):A6 ls a s=true:=by
 unfold A6;simp only [d9]
 rcases h with rfl | h | hlt
 . simp
 . subst h;simp [BP]
 . have hble:AT s ls=false:=by
    cases hb:AT s ls
    . rfl
    . have:=Nat.ble_eq.mp hb;omega
   split_ifs <;> simp_all
theorem n4 (ls a b s:ℕ):i2 ls a b s=true<->ls=0\/a=ls\/b=ls\/ls < s:=by
 unfold i2;simp only [d9]
 by_cases h0:AE ls 0=true
 . simp [Nat.beq_eq.mp h0]
 . simp only [h0,AB,↓reduceIte]
   have h0':ls≠0:=fun he=>h0 (Nat.beq_eq.mpr he)
   by_cases ha:AE a ls=true
   . simp [Nat.beq_eq.mp ha]
   . simp only [ha,AB,↓reduceIte]
     have ha':a≠ls:=fun he=>ha (Nat.beq_eq.mpr he)
     by_cases hb:AE b ls=true
     . simp [Nat.beq_eq.mp hb]
     . simp only [hb,AB,↓reduceIte]
       have hb':b≠ls:=fun he=>hb (Nat.beq_eq.mpr he)
       cases hble:AT s ls
       . have e:ls < s:=by
          by_contra hge
          have:AT s ls=true:=Nat.ble_eq.mpr (by omega)
          rw [this] at hble;cases hble
         simp [h0',ha',hb',e]
       . have hle:s ≤ ls:=Nat.ble_eq.mp hble
         simp [h0',ha',hb',show ¬ ls < s by omega]
def e4 (d:Bool) (w:J):ℕ:=DB (motive:=fun _=>ℕ) w.s0 w.s1 d
def c0 (d:Bool) (ws:List J):ℕ :=
 CJ (motive:=fun _=>ℕ) 0 (fun w _ ih=>AC (e4 d w) ih) ws
theorem A3 (d:Bool):c0 d []=0:=rfl
theorem m8 (d:Bool) (w:J) (ws:List J):c0 d (w::ws)=(e4 d w)|||c0 d ws:=rfl
theorem z5 (d:Bool) (l1 l2:List J):c0 d (l1++l2)=c0 d l1|||c0 d l2:=by
 induction l1 with
 | nil=>simp [A3]
 | cons x xs ih=>simp [m8,ih,CG]
theorem S4 (d:Bool) (l:List J):c0 d l.reverse=c0 d l:=by
 induction l with
 | nil=>rfl
 | cons x xs ih=>rw [BD,z5,ih,m8,m8,A3,DK,BH]
theorem l6 (d:Bool) (ws:List J) (r:ℕ) :
  (c0 d ws).testBit r=ws.any (fun w=>(e4 d w).testBit r):=by
 induction ws with
 | nil=>simp [A3]
 | cons w ws ih=>simp [m8,ih]
def b6 (ws:List J):ℕ :=
 CJ (motive:=fun _=>ℕ) 0 (fun w _ ih=>AC w.s0 ih) ws
def a7 (ws:List J):ℕ :=
 CJ (motive:=fun _=>ℕ) 0 (fun w _ ih=>AC w.s1 ih) ws
def E0 (d:Bool):List J->List ℕ
 | []=>[]
 | _::tl =>
  let rest:=E0 d tl
  match tl,rest with
  | [],_=>[0]
  | w2::_,i7::_=>AC (e4 d w2) i7::rest
  | _,[]=>[0]
theorem aA (d:Bool):∀ ws:List J,
  E0 d ws=match ws with | []=>[] | _::tl=>c0 d tl::E0 d tl:=by
 intro ws;induction ws with
 | nil=>rfl
 | cons _ tl ih =>
  cases tl with
  | nil=>rfl
  | cons w2 tl2 =>
   conv_lhs=>unfold E0
   simp only [ih];rfl
theorem m3 (ws:List J):b6 ws=c0 false ws:=by
 induction ws with
 | nil=>rfl
 | cons w ws ih=>change AC w.s0 (b6 ws)=AC w.s0 (c0 false ws);rw [ih]
theorem k9 (ws:List J):a7 ws=c0 true ws:=by
 induction ws with
 | nil=>rfl
 | cons w ws ih=>change AC w.s1 (a7 ws)=AC w.s1 (c0 true ws);rw [ih]
def t5:List J->m6
 | []=>.nil
 | w::tl=>.cons w (b6 tl) (t5 tl)
def e5:List J->e1
 | []=>.nil
 | w::tl=>.cons w (a7 tl) (b6 tl) (e5 tl)
noncomputable def D6 (l:m6):List J :=
 m6.rec (motive:=fun _=>List J) [] (fun w _ _ ih=>w::ih) l
noncomputable def f2 (l:e1):List J :=
 e1.rec (motive:=fun _=>List J) [] (fun w _ _ _ ih=>w::ih) l
theorem R7 (ws:List J):D6 (t5 ws)=ws:=by
 induction ws with
 | nil=>rfl
 | cons w tl ih=>change w::D6 (t5 tl)=w::tl;rw [ih]
theorem i9 (ws:List J):f2 (e5 ws)=ws:=by
 induction ws with
 | nil=>rfl
 | cons w tl ih=>change w::f2 (e5 tl)=w::tl;rw [ih]
def K8 (ws:List J) (k:ℕ->e1->Bool):Bool :=
 CJ (motive:=fun _=>(ℕ->ℕ->e1->Bool)->Bool)
  (fun k=>k 0 0 .nil)
  (fun w _ ih k =>
   ih fun suf0 suf1 tl =>
    let nsuf0:=AC w.s0 suf0;
    let nsuf1:=AC w.s1 suf1;
     k nsuf0 nsuf1 (.cons w suf1 suf0 tl))
  ws (fun suf0 _ l2=>k suf0 l2)
theorem Cz (ws:List J) (k:ℕ->e1->Bool) :
  K8 ws k=k (b6 ws) (e5 ws):=by
 have go:∀ (l:List J) (k2:ℕ->ℕ->e1->Bool),
   CJ (motive:=fun _=>(ℕ->ℕ->e1->Bool)->Bool)
    (fun k=>k 0 0 .nil)
    (fun w _ ih k =>
     ih fun suf0 suf1 tl =>
      let f:=AC w.s0 suf0;
      let e:=AC w.s1 suf1;
       k f e (.cons w suf1 suf0 tl))
    l k2=k2 (b6 l) (a7 l) (e5 l):=by
  intro l;induction l with
  | nil=>intro _;rfl
  | cons w tl ih =>
   intro k2;rw [ih];simp only [];rfl
 exact go ws (fun suf0 _ l2=>k suf0 l2)
def K7 (ws:List J) (k:ℕ->m6->Bool):Bool :=
 CJ (motive:=fun _=>(ℕ->m6->Bool)->Bool)
  (fun k=>k 0 .nil)
  (fun w _ ih k=>ih fun suf0 tl=>let ns:=AC w.s0 suf0;k ns (.cons w suf0 tl))
  ws k
theorem K2 (ws:List J):∀ k,K7 ws k=k (b6 ws) (t5 ws):=by
 induction ws with
 | nil=>intro _;rfl
 | cons w tl ih=>intro k;change K7 tl _=_;rw [ih];simp only [];rfl
def f7:List J->ℕ
 | []=>0
 | w::tl=>w.s1|||f7 tl
def g2:List J->ℕ
 | []=>0
 | w::tl=>(w.s1&&&f7 tl)|||g2 tl
lemma J4 (l1 l2:List J):f7 (l1++l2)=f7 l1|||f7 l2:=by
 induction l1 with
 | nil=>simp [f7]
 | cons w tl ih=>simp [f7,ih,CG]
lemma T2 (l1 l2:List J):g2 (l1++l2)=(f7 l1&&&f7 l2)|||g2 l1|||g2 l2:=by
 induction l1 with
 | nil=>simp [f7,g2]
 | cons w tl ih =>
  simp only [DS,g2,f7,J4,ih];apply AH;intro r;simp only [AQ,AK]
  cases w.s1.testBit r <;> cases (f7 tl).testBit r <;> cases (f7 l2).testBit r <;> cases (g2 tl).testBit r <;> cases (g2 l2).testBit r <;> rfl
lemma S9 (l:List J):f7 l.reverse=f7 l:=by
 induction l with
 | nil=>rfl
 | cons w tl ih=>rw [BD,J4,ih];simp [f7,BH]
lemma Cr (l:List J):g2 l.reverse=g2 l:=by
 induction l with
 | nil=>rfl
 | cons w tl ih =>
  rw [BD,T2,S9,ih];simp only [f7,g2,DK,FM];rw [BQ,BH]
lemma Cs (ws:List J) (r:ℕ) :
  (f7 ws).testBit r=ws.any (fun w=>w.s1.testBit r):=by
 induction ws with
 | nil=>simp [f7]
 | cons w tl ih=>simp [f7,ih]
lemma I5 (ws:List J) (r:ℕ) :
  (g2 ws).testBit r=false ->
   ∀ w1 ∈ ws,∀ w2 ∈ ws,w1.s1.testBit r=true->w2.s1.testBit r=true->w1=w2:=by
 induction ws with
 | nil=>intro _ _ h;cases h
 | cons w tl ih =>
  intro h w1 f w2 e h1 h2;simp only [g2,AQ,AK,Bool.or_eq_false_iff,Bool.and_eq_false_iff] at h
  rcases List.mem_cons.mp f with rfl | hw1' <;> rcases List.mem_cons.mp e with rfl | hw2'
  . rfl
  . exfalso
    have hs:(f7 tl).testBit r=true:=by
     rw [Cs,BK];exact ⟨w2,hw2',h2⟩
    rcases h.1 with ha | hb
    . rw [h1] at ha;cases ha
    . rw [hs] at hb;cases hb
  . exfalso
    have hs:(f7 tl).testBit r=true:=by
     rw [Cs,BK];exact ⟨w1,hw1',h1⟩
    rcases h.1 with ha | hb
    . rw [h2] at ha;cases ha
    . rw [hs] at hb;cases hb
  . exact ih h.2 w1 hw1' w2 hw2' h1 h2
def x6 (ws:List J) (s d:ℕ) (k:ℕ->ℕ->Bool):Bool :=
 CJ (motive:=fun _=>ℕ->ℕ->Bool) (fun s d=>k s d)
  (fun w _ ih s d=>ih (AC s w.s1) (AC d (AD s w.s1)))
  ws s d
lemma B6 (ws:List J):∀ s d k,
  x6 ws s d k=k (s|||f7 ws) (d|||(s&&&f7 ws)|||g2 ws):=by
 induction ws with
 | nil=>intro s d k;simp [x6,f7,g2]
 | cons w tl ih =>
  intro s d k;change x6 tl (AC s w.s1) (AC d (AD s w.s1)) k=_;rw [ih]
  congr 1
  . simp only [f7,i1,CG]
  . simp only [f7,g2,i1,i5]
    apply AH;intro r;simp only [AQ,AK]
    cases s.testBit r <;> cases w.s1.testBit r <;> cases d.testBit r <;> cases (f7 tl).testBit r <;> cases (g2 tl).testBit r <;> rfl
noncomputable def T4 (ws:e1) (s d:ℕ) (k:ℕ->ℕ->Bool):Bool :=
 e1.rec (motive:=fun _=>ℕ->ℕ->Bool) (fun s d=>k s d)
  (fun w _ _ _ ih s d=>ih (AC s w.s1) (AC d (AD s w.s1)))
  ws s d
lemma Cq (ws:e1):∀ s d k,T4 ws s d k=x6 (f2 ws) s d k:=by
 induction ws with
 | nil=>intro _ _ _;rfl
 | cons w _ _ tl ih=>intro s d k;exact ih _ _ k
def D9 (e:ℕ) (w:J):Bool :=
 AE (AD e w.s0) 0||AE (AD e w.a0) 0
def x8 (e:ℕ) (w:J):ℕ :=
 if AE (AD e w.s0) 0 then
  (if AE (AD e w.a0) 0 then w.s1 else w.a0)
 else w.s0
def m9 (e:ℕ):List J->ℕ
 | []=>0
 | w::tl=>x8 e w|||m9 e tl
lemma S0 (e:ℕ) (l1 l2:List J) :
  m9 e (l1++l2)=m9 e l1|||m9 e l2:=by
 induction l1 with
 | nil=>simp [m9]
 | cons w tl ih=>simp [m9,ih,CG]
lemma Cb (e:ℕ) (l:List J):m9 e l.reverse=m9 e l:=by
 induction l with
 | nil=>rfl
 | cons w tl ih=>rw [BD,S0,ih];simp [m9,BH]
lemma Yw (e:ℕ) (ws:List J) (r:ℕ) :
  (m9 e ws).testBit r=ws.any (fun w=>(x8 e w).testBit r):=by
 induction ws with
 | nil=>simp [m9]
 | cons w tl ih=>simp [m9,ih]
def t0 (e:ℕ) (ws:List J) (f:ℕ) (k:ℕ->Bool):Bool :=
 CJ (motive:=fun _=>ℕ->Bool) k
  (fun w _ ih f =>
   AA (motive:=fun _=>Bool) 
    (AA (motive:=fun _=>Bool)  false (ih (AC f w.s0)) (AE (AD e w.a0) 0))
    (AA (motive:=fun _=>Bool)  (ih (AC f w.a0)) (ih (AC f w.s1)) (AE (AD e w.a0) 0))
    (AE (AD e w.s0) 0))
  ws f
lemma T0 (e:ℕ) (ws:List J):∀ f k,
  t0 e ws f k=(ws.all (D9 e)&&k (f|||m9 e ws)):=by
 induction ws with
 | nil=>intro f k;simp [t0,m9]
 | cons w tl ih =>
  intro f k;change AA (motive:=fun _=>Bool) 
   (AA (motive:=fun _=>Bool)  false (t0 e tl (AC f w.s0) k) (AE (AD e w.a0) 0))
   (AA (motive:=fun _=>Bool)  (t0 e tl (AC f w.a0) k) (t0 e tl (AC f w.s1) k) (AE (AD e w.a0) 0))
   (AE (AD e w.s0) 0)=_
  simp only [d9,ih,FH,D9,x8,m9,i1,CG]
  cases AE (AD e w.s0) 0 <;> cases AE (AD e w.a0) 0 <;> simp
noncomputable def A0 (e:ℕ) (ws:e1) (f:ℕ) (k:ℕ->Bool):Bool :=
 e1.rec (motive:=fun _=>ℕ->Bool) k
  (fun w _ _ _ ih f =>
   AA (motive:=fun _=>Bool) 
    (AA (motive:=fun _=>Bool)  false (ih (AC f w.s0)) (AE (AD e w.a0) 0))
    (AA (motive:=fun _=>Bool)  (ih (AC f w.a0)) (ih (AC f w.s1)) (AE (AD e w.a0) 0))
    (AE (AD e w.s0) 0))
  ws f
lemma Cp (e:ℕ) (ws:e1):∀ f k,A0 e ws f k=t0 e (f2 ws) f k:=by
 induction ws with
 | nil=>intro _ _;rfl
 | cons w _ _ tl ih =>
  intro f k;change AA (motive:=fun _=>Bool) 
   (AA (motive:=fun _=>Bool)  false (A0 e tl (AC f w.s0) k) (AE (AD e w.a0) 0))
   (AA (motive:=fun _=>Bool)  (A0 e tl (AC f w.a0) k) (A0 e tl (AC f w.s1) k) (AE (AD e w.a0) 0))
   (AE (AD e w.s0) 0)=_
  simp only [ih];rfl
def t1 (e:ℕ) (ws:List J):Bool :=
 x6 ws 0 0 fun _ d =>
  let once:=BA e d;
   t0 once ws 0 fun cov=>AE cov e
lemma T1 (e:ℕ) (ws:List J) :
  t1 e ws=(ws.all (D9 (e^^^g2 ws))&&AE (m9 (e^^^g2 ws) ws) e):=by
 unfold t1;rw [B6,T0];simp []
noncomputable def D0 (j m k l:ℕ) (e:J) (h i:List J) (f:e1):Bool :=
 x6 h (AC k e.s1) (AD k e.s1) fun s1 d1 =>
 x6 i s1 d1 fun i7 d2 =>
 T4 f i7 d2 fun _ d3 =>
 let once:=BA j d3;
  let go (cov0:ℕ):Bool :=
   AA (motive:=fun _=>Bool) 
    (AA (motive:=fun _=>Bool)  false
     (t0 once h (AC cov0 e.s0) fun c1 =>
      t0 once i c1 fun c2 =>
      A0 once f c2 fun c3=>AE c3 j)
     (AE (AD once e.a0) 0))
    (AA (motive:=fun _=>Bool) 
     (t0 once h (AC cov0 e.a0) fun c1 =>
      t0 once i c1 fun c2 =>
      A0 once f c2 fun c3=>AE c3 j)
     (t0 once h (AC cov0 e.s1) fun c1 =>
      t0 once i c1 fun c2 =>
      A0 once f c2 fun c3=>AE c3 j)
     (AE (AD once e.a0) 0))
    (AE (AD once e.s0) 0)
  AA (motive:=fun _=>Bool) 
   (AA (motive:=fun _=>Bool)  false (go m) (AE (AD once l) 0))
   (AA (motive:=fun _=>Bool)  (go l) (go k) (AE (AD once l) 0))
   (AE (AD once m) 0)
noncomputable def J0 (l i h f:ℕ) (j k:List J) (e:e1):Bool :=
 x6 j h 0 fun s1 d1 =>
 x6 k s1 d1 fun i7 d2 =>
 T4 e i7 d2 fun _ d3 =>
  let once:=BA l d3;
   let go (cov0:ℕ):Bool :=
    t0 once j cov0 fun c1 =>
    t0 once k c1 fun c2 =>
    A0 once e c2 fun c3=>AE c3 l
   AA (motive:=fun _=>Bool) 
    (AA (motive:=fun _=>Bool)  false (go i) (AE (AD once f) 0))
    (AA (motive:=fun _=>Bool)  (go f) (go h) (AE (AD once f) 0))
    (AE (AD once i) 0)
def x1 (f e j k h i:ℕ):Bool :=
 let Q3:=AC e j;
  c5 (AE (AC Q3 h) f)
  (c5 (AE (AC Q3 i) f)
   (let o1:=AC e k;
    c5 (AE (AC o1 h) f)
      (AE (AC o1 i) f)))
def g9 (f h e:List J):List J:=f.reverse++(h.reverse++e)
lemma y8 (j:ℕ) (nw e:J) (h i:List J) (f:e1) :
  D0 j nw.s0 nw.s1 nw.a0 e h i f =
   t1 j (nw::e::g9 h i (f2 f)):=by
 unfold D0;rw [B6,B6,Cq,B6,T1];have k :
   ((((AD nw.s1 e.s1|||(AC nw.s1 e.s1&&&f7 h)|||g2 h) |||
    ((AC nw.s1 e.s1|||f7 h)&&&f7 i)|||g2 i) |||
    (((AC nw.s1 e.s1|||f7 h)|||f7 i)&&&f7 (f2 f))|||g2 (f2 f))) =
   g2 (nw::e::g9 h i (f2 f)):=by
  simp only [g9,g2,f7,T2,J4,Cr,S9,i5,i1];apply AH;intro r;simp only [AQ,AK]
  cases nw.s1.testBit r <;> cases e.s1.testBit r <;> cases (f7 h).testBit r <;>
  cases (g2 h).testBit r <;> cases (f7 i).testBit r <;> cases (g2 i).testBit r <;>
  cases (f7 (f2 f)).testBit r <;> cases (g2 (f2 f)).testBit r <;> rfl
 rw [show BA j _=j^^^g2 (nw::e::g9 h i (f2 f)) from congrArg (j^^^·) k]
 set once:=j^^^g2 (nw::e::g9 h i (f2 f))
 simp only [d9,Cp,T0,g9,FH,ED,List.all_reverse,
  D9,x8,m9,S0,Cb,i1,CG,EJ]
 cases AE (AD once nw.s0) 0 <;> cases AE (AD once nw.a0) 0 <;>
 cases AE (AD once e.s0) 0 <;> cases AE (AD once e.a0) 0 <;>
 simp []
lemma I6 (i:ℕ) (nw:J) (f h:List J) (e:e1) :
  J0 i nw.s0 nw.s1 nw.a0 f h e =
   t1 i (nw::g9 f h (f2 e)):=by
 unfold J0;rw [B6,B6,Cq,B6,T1];have j :
   ((((0|||(nw.s1&&&f7 f)|||g2 f) |||
    ((nw.s1|||f7 f)&&&f7 h)|||g2 h) |||
    (((nw.s1|||f7 f)|||f7 h)&&&f7 (f2 e))|||g2 (f2 e))) =
   g2 (nw::g9 f h (f2 e)):=by
  simp only [g9,g2,T2,J4,Cr,S9,];apply AH;intro r;simp only [AQ,AK,DF]
  cases nw.s1.testBit r <;> cases (f7 f).testBit r <;> cases (g2 f).testBit r <;>
  cases (f7 h).testBit r <;> cases (g2 h).testBit r <;>
  cases (f7 (f2 e)).testBit r <;> cases (g2 (f2 e)).testBit r <;> rfl
 rw [show BA i _=i^^^g2 (nw::g9 f h (f2 e)) from congrArg (i^^^·) j]
 set once:=i^^^g2 (nw::g9 f h (f2 e))
 simp only [d9,Cp,T0,g9,FH,ED,List.all_reverse,
  D9,x8,m9,S0,Cb,CG,EJ]
 cases AE (AD once nw.s0) 0 <;> cases AE (AD once nw.a0) 0 <;>
 simp []
def C0 (z:ℕ) (ws:List J):Bool :=
 CJ (motive:=fun _=>Bool) false
  (fun x _ ih=>AA (motive:=fun _=>Bool)  ih true (AE z x.tt))
  ws
theorem cL (z:ℕ) (ws:List J):C0 z ws=(ws.map J.tt).contains z:=by
 induction ws with
 | nil=>rfl
 | cons x xs ih =>
  change AA (motive:=fun _=>Bool)  (C0 z xs) true (AE z x.tt)=_;rw [d9,ih,BV,List.contains_cons];have hq:AE z x.tt=(z==x.tt):=rfl;rw [hq];cases z==x.tt <;> simp
def u7 (e z:ℕ) (ws:List J):Bool :=
 AA (motive:=fun _=>Bool) 
  (AA (motive:=fun _=>Bool) 
   (AA (motive:=fun _=>Bool)  true false (C0 z ws))
   false (AE z e))
  false (AE z 0)
def j9 (z:ℕ) (ws:List J):Bool :=
 AA (motive:=fun _=>Bool) 
  (AA (motive:=fun _=>Bool)  true false (C0 z ws))
  false (AE z 0)
def k0 (e z:ℕ) (ws:List J):Bool :=
 AA (motive:=fun _=>Bool) 
  (AA (motive:=fun _=>Bool)  true false (C0 z ws))
  false (AE z e)
theorem Ck {e z:ℕ} {ws:List J} (h0:z≠0) (h1:z≠e) (hm:z ∉ ws.map J.tt) :
  u7 e z ws=true:=by
 unfold u7;simp only [d9,cL];have b0:AE z 0=false:=by
  cases h:AE z 0
  . rfl
  . exact absurd (Nat.beq_eq.mp h) h0
 have b1:AE z e=false:=by
  cases h:AE z e
  . rfl
  . exact absurd (Nat.beq_eq.mp h) h1
 have bm:(ws.map J.tt).contains z=false:=by
  cases h:(ws.map J.tt).contains z
  . rfl
  . exact absurd (List.contains_iff_mem.mp h) hm
 simp only [b0,b1,bm,AB,↓reduceIte]
theorem Xn {e z:ℕ} {ws:List J} (h:u7 e z ws=true) :
  j9 z ws=true:=by
 unfold u7 at h;unfold j9;simp only [d9] at h ⊢
 cases h0:AE z 0 <;> cases h1:AE z e <;> cases hm:C0 z ws <;> simp_all
theorem Xv {e z:ℕ} {ws:List J} (h:u7 e z ws=true) :
  k0 e z ws=true:=by
 unfold u7 at h;unfold k0;simp only [d9] at h ⊢
 cases h0:AE z 0 <;> cases h1:AE z e <;> cases hm:C0 z ws <;> simp_all
def e0 (xs e:List J) (k:List J->Bool):Bool :=
 CJ (motive:=fun _=>List J->Bool) (fun e=>k e)
  (fun x _ ih e=>ih (x::e)) xs e
theorem j8 (xs:List J):∀ e k,e0 xs e k=k (xs.reverse++e):=by
 induction xs with
 | nil=>intro _ _;rfl
 | cons x xs ih=>intro e k;change e0 xs (x::e) k=_;rw [ih];simp
def v4 (target:ℕ) (ws:List J):Bool :=
 CJ (motive:=fun _=>Bool) false
  (fun a t _=>CJ (motive:=fun _=>Bool) (AE a.tt target) (fun _ _ _=>false) t) ws
theorem Cv (target:ℕ) (ws:List J):v4 target ws=(ws.map J.tt==[target]):=by
 cases ws with
 | nil=>rfl
 | cons a t =>
  cases t with
  | nil=>simp [v4];rfl
  | cons _ _=>simp [v4]
def v6 (nb:Bool) (target e:ℕ) (ws:List J):Bool :=
 CJ (motive:=fun _=>Bool) false
  (fun a t _=>CJ (motive:=fun _=>Bool)
   (c5 (AE a.tt target) (AA (motive:=fun _=>Bool)  false (AE a.tt e) nb))
   (fun b t2 _=>CJ (motive:=fun _=>Bool)
    (c5 (AE (AD a.tt b.tt) target) (AE (AC a.tt b.tt) target))
    (fun _ _ _=>false) t2)
   t)
  ws
def x9 (nb:Bool) (f target e:ℕ) (ws:List J):Bool :=
 CJ (motive:=fun _=>Bool) false
  (fun a t _=>CJ (motive:=fun _=>Bool)
   (c5 (AE a.tt target) (AA (motive:=fun _=>Bool)  false (AE a.tt e) nb))
   (fun b t2 _=>CJ (motive:=fun _=>Bool)
    (let ab:=AD a.tt b.tt;
     let aob:=AC a.tt b.tt;
      c5 (AE a.tt target)
      (c5 (AE b.tt target)
      (c5 (AE ab target)
      (c5 (AE aob target)
       (AA (motive:=fun _=>Bool)  false
        (c5 (AE ab e)
        (c5 (AE aob e)
         (let na:=BA f a.tt;
         let nbw:=BA f b.tt;
          c5 (AE (AD na b.tt) target)
          (c5 (AE (AC na b.tt) target)
          (c5 (AE (AD a.tt nbw) target)
             (AE (AC a.tt nbw) target))))))
        nb)))))
    (fun c t3 _=>CJ (motive:=fun _=>Bool)
     (let ab:=AD a.tt b.tt;
      let aob:=AC a.tt b.tt;
       c5 (AE a.tt target)
       (c5 (AE b.tt target)
       (c5 (AE c.tt target)
       (c5 (AE (AD ab c.tt) target)
       (c5 (AE (AC aob c.tt) target)
       (c5 (AE (AC ab c.tt) target)
       (c5 (AE (AD aob c.tt) target)
       (c5 (AE (AC (AD a.tt c.tt) b.tt) target)
       (c5 (AE (AD (AC a.tt c.tt) b.tt) target)
       (c5 (AE (AC (AD b.tt c.tt) a.tt) target)
         (AE (AD (AC b.tt c.tt) a.tt) target)))))))))))
     (fun _ _ _=>false) t3)
    t2)
   t)
  ws
def g3 (ws:List J):ℕ :=
 CJ (motive:=fun _=>ℕ) 0 (fun _ _ ih=>AG ih) ws
theorem w7 (ws:List J):g3 ws=ws.length:=by
 induction ws with
 | nil=>rfl
 | cons _ _ ih=>change g3 _+1=_+1;rw [ih]
def h7 (e tt i j h f l:ℕ) (a b:J) (k:J->Bool):Bool :=
 let x:=AC a.a b.a;
 let y:=AD a.b b.b;
 let zc:=AC x y;
 let znc:=BA e zc;
  k ⟨tt,i,j,h,f,l,x,y,zc,znc⟩
def h8 (e tt i j h f l:ℕ) (a b:J) (k:J->Bool):Bool :=
 let x:=AD a.a b.a;
 let y:=AC a.b b.b;
 let zc:=AC x y;
 let znc:=BA e zc;
  k ⟨tt,i,j,h,f,l,x,y,zc,znc⟩
def B8 (k j e i ls pz:ℕ) (f:Bool) (h:ℕ->ℕ->List J->Bool) (ws:List J) :
  List J->List J->Bool :=
 fun rem pre =>
  CJ (motive:=fun _=>List J->Bool) (fun _=>false)
   (fun a post ih pre =>
    c5
     (AA (motive:=fun _=>Bool)  false
      (let tt:=BA k a.tt;
       AA (motive:=fun _=>Bool)  false
        (let pz0:=AX pz a.c;
         AA (motive:=fun _=>Bool)  false
          (AA (motive:=fun _=>Bool)  false
           (let baseZ0:=AC (AC (b6 pre) (b6 post)) a.a0;
            let zlo:=BA j a.lo;
            let zhi:=BA j a.hi;
             e0 pre post fun r =>
              let nw:J:=⟨tt,zlo,zhi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩
              c5
               (AA (motive:=fun _=>Bool)  false (h tt pz0 (nw::r)) (AE baseZ0 j))
               (AA (motive:=fun _=>Bool)  false
                (let pza:=AX pz0 a.c;
                 AA (motive:=fun _=>Bool)  false
                  (AA (motive:=fun _=>Bool)  false (h tt pza (nw::a::r)) (AE (AC baseZ0 a.s0) j))
                  (AE (AD pza e) e))
                f))
           (u7 k tt ws))
          (AE (AD pz0 e) e))
        (A6 ls a.tt tt))
      (AE (AC i a.s1) j))
     (ih (a::pre)))
   rem pre
noncomputable def G0 (o f e pz:ℕ) (j:ℕ->ℕ->List J->Bool) (ws:List J)
  (a b:J) (l h:ℕ) (k n:List J) (i:m6) (tt:ℕ):Bool :=
 let pz0:=AX pz (AC (AD a.a b.nc) (AD b.a a.nc));
  AA (motive:=fun _=>Bool)  false
   (let zlo:=AD a.lo b.lo;
    let zhi:=AD a.hi b.hi;
    let zs1:=BA zlo zhi;
    let zs0:=AD zlo zs1;
     AA (motive:=fun _=>Bool)  false
      (AA (motive:=fun _=>Bool)  false
       (let za0:=BA zs1 zs0;
        h7 e tt zlo zhi zs0 zs1 za0 a b fun nw =>
         e0 n (D6 i) fun m=>e0 k m fun r=>j tt pz0 (nw::r))
       (j9 tt ws))
      (AE (AC (AC l h) zs0) o))
   (AE (AD pz0 f) f)
noncomputable def G3 (k p f e pz:ℕ) (j:ℕ->ℕ->List J->Bool) (ws:List J)
  (a b:J) (n h:ℕ) (l o:List J) (i:m6) (tt:ℕ):Bool :=
 let pz0:=AX pz (AC (AD a.b b.nc) (AD b.b a.nc));
  AA (motive:=fun _=>Bool)  false
   (let zlo:=AC a.lo b.lo;
    let zhi:=AC a.hi b.hi;
    let zs1:=BA zlo zhi;
    let zs0:=AD zlo zs1;
     AA (motive:=fun _=>Bool)  false
      (AA (motive:=fun _=>Bool)  false
       (let za0:=BA zs1 zs0;
        h8 e tt zlo zhi zs0 zs1 za0 a b fun nw =>
         e0 o (D6 i) fun m=>e0 l m fun r=>j tt pz0 (nw::r))
       (k0 k tt ws))
      (AE (AC (AC n h) zs0) p))
   (AE (AD pz0 f) f)
noncomputable def G4 (k l h e ls pz:ℕ) (j:ℕ->ℕ->List J->Bool) (ws:List J)
  (m:m6) (i:List J) (f:ℕ):Bool :=
 m6.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false)
  (fun a _ rest ih i f =>
   c5
    (m6.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false)
     (fun b suf0 post ih2 mid pm0 =>
      c5 (let tt:=AD a.tt b.tt;AA (motive:=fun _=>Bool)  false (G0 l h e pz j ws a b pm0 suf0 i mid post tt) (i2 ls a.tt b.tt tt))
      (c5 (let tt:=AC a.tt b.tt;AA (motive:=fun _=>Bool)  false (G3 k l h e pz j ws a b pm0 suf0 i mid post tt) (i2 ls a.tt b.tt tt))
       (ih2 (b::mid) (AC pm0 b.s0))))
     rest [] f)
    (ih (a::i) (AC f a.s0)))
  m i f
noncomputable def D4 (t q e f i sz _pz:ℕ) (h:ℕ->ℕ->List J->Bool) (ws:List J)
  (l:Bool) (a b:J) (x s:ℕ) (u v:List J) (j:m6) (tt o n p:ℕ):Bool :=
 let zs1:=BA n p;
 let zs0:=AD n zs1;
 let baseZ:=AC (AC x s) zs0;
  let mkC (k:J->List J->Bool):Bool :=
   AA (motive:=fun _=>Bool)  false
    (let za0:=BA zs1 zs0;
     AA (motive:=fun _=>Bool) 
      (h7 f tt n p zs0 zs1 za0 a b fun nw =>
       e0 v (D6 j) fun m=>e0 u m fun r=>k nw r)
      (h8 f tt n p zs0 zs1 za0 a b fun nw =>
       e0 v (D6 j) fun m=>e0 u m fun r=>k nw r)
      l)
    (AA (motive:=fun _=>Bool)  (j9 tt ws) (k0 t tt ws) l)
  c5 (AA (motive:=fun _=>Bool)  false (mkC fun nw r=>h tt o (nw::r)) (AE baseZ q))
  (c5
   (AA (motive:=fun _=>Bool)  false
    (let pza:=AX o a.c;
     AA (motive:=fun _=>Bool)  false (mkC fun nw r=>h tt pza (nw::a::r)) (AE (AD pza e) e))
    (AE (AC baseZ a.s0) q))
  (c5
   (AA (motive:=fun _=>Bool)  false
    (let pzb:=AX o b.c;
     AA (motive:=fun _=>Bool)  false (mkC fun nw r=>h tt pzb (nw::b::r)) (AE (AD pzb e) e))
    (AE (AC baseZ b.s0) q))
   (AA (motive:=fun _=>Bool)  false
    (let pzab:=AX (AX o a.c) b.c;
     AA (motive:=fun _=>Bool)  false (mkC fun nw r=>h tt pzab (nw::a::b::r)) (AE (AD pzab e) e))
    (AT (AG sz) i))))
noncomputable def J6 (l m e f h sz ls pz:ℕ) (k:ℕ->ℕ->List J->Bool) (ws:List J)
  (n:m6) (j:List J) (i:ℕ):Bool :=
 m6.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false)
  (fun a _ rest ih j i =>
   c5
    (m6.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false)
     (fun b suf0 post ih2 mid pm0 =>
      c5
       (let tt:=AD a.tt b.tt;
        AA (motive:=fun _=>Bool)  false
         (let pz0:=AX pz (AC (AD a.a b.nc) (AD b.a a.nc));
          AA (motive:=fun _=>Bool)  false
           (let zlo:=AD a.lo b.lo;let zhi:=AD a.hi b.hi;
            D4 l m e f h sz pz k ws false a b pm0 suf0 j mid post tt pz0 zlo zhi)
           (AE (AD pz0 e) e))
         (i2 ls a.tt b.tt tt))
      (c5
       (let tt:=AC a.tt b.tt;
        AA (motive:=fun _=>Bool)  false
         (let pz0:=AX pz (AC (AD a.b b.nc) (AD b.b a.nc));
          AA (motive:=fun _=>Bool)  false
           (let zlo:=AC a.lo b.lo;let zhi:=AC a.hi b.hi;
            D4 l m e f h sz pz k ws true a b pm0 suf0 j mid post tt pz0 zlo zhi)
           (AE (AD pz0 e) e))
         (i2 ls a.tt b.tt tt))
       (ih2 (b::mid) (AC pm0 b.s0))))
     rest [] i)
    (ih (a::j) (AC i a.s0)))
  n j i
noncomputable def B7 (ls:ℕ)
  (e f:J->J->ℕ->ℕ->ℕ->ℕ->List J->List J->e1->ℕ->Bool)
  (l2:e1):Bool :=
 let inFree (a:J) (pre:List J) (rem:e1) (pre1 pre0:ℕ):Bool :=
  e1.rec (motive:=fun _=>List J->ℕ->ℕ->Bool) (fun _ _ _=>false)
   (fun b suf1 suf0 post ih mid pm1 pm0 =>
    c5 (let tt:=AD a.tt b.tt;e a b pm1 suf1 pm0 suf0 pre mid post tt)
    (c5 (let tt:=AC a.tt b.tt;f a b pm1 suf1 pm0 suf0 pre mid post tt)
     (ih (b::mid) (AC pm1 b.s1) (AC pm0 b.s0))))
   rem [] pre1 pre0
 let inLt (a:J) (pre:List J) (rem:e1) (pre1 pre0:ℕ):Bool :=
  e1.rec (motive:=fun _=>List J->ℕ->ℕ->Bool) (fun _ _ _=>false)
   (fun b suf1 suf0 post ih mid pm1 pm0 =>
    c5
     (AA (motive:=fun _=>Bool) 
      (let tt:=AC a.tt b.tt;
       AA (motive:=fun _=>Bool)  (f a b pm1 suf1 pm0 suf0 pre mid post tt) false (AT tt ls))
      (c5 (let tt:=AD a.tt b.tt;e a b pm1 suf1 pm0 suf0 pre mid post tt)
         (let tt:=AC a.tt b.tt;f a b pm1 suf1 pm0 suf0 pre mid post tt))
      (AE b.tt ls))
     (ih (b::mid) (AC pm1 b.s1) (AC pm0 b.s0)))
   rem [] pre1 pre0
 let inGt (a:J) (pre:List J) (rem:e1) (pre1 pre0:ℕ):Bool :=
  e1.rec (motive:=fun _=>List J->ℕ->ℕ->Bool) (fun _ _ _=>false)
   (fun b suf1 suf0 post ih mid pm1 pm0 =>
    c5
     (AA (motive:=fun _=>Bool) 
      (AA (motive:=fun _=>Bool) 
       (let tt:=AD a.tt b.tt;
        AA (motive:=fun _=>Bool)  (e a b pm1 suf1 pm0 suf0 pre mid post tt) false (AT tt ls))
       false (AT b.tt ls))
      (let tt:=AD a.tt b.tt;e a b pm1 suf1 pm0 suf0 pre mid post tt)
      (AE b.tt ls))
    (c5 (let tt:=AC a.tt b.tt;f a b pm1 suf1 pm0 suf0 pre mid post tt)
     (ih (b::mid) (AC pm1 b.s1) (AC pm0 b.s0))))
   rem [] pre1 pre0
 let inLtNE (a:J) (pre:List J) (rem:e1) (pre1 pre0:ℕ):Bool :=
  e1.rec (motive:=fun _=>List J->ℕ->ℕ->Bool) (fun _ _ _=>false)
   (fun b suf1 suf0 post ih mid pm1 pm0 =>
    c5
     (let tt:=AC a.tt b.tt;
      AA (motive:=fun _=>Bool)  (f a b pm1 suf1 pm0 suf0 pre mid post tt) false (AT tt ls))
     (ih (b::mid) (AC pm1 b.s1) (AC pm0 b.s0)))
   rem [] pre1 pre0
 let inGtNE (a:J) (pre:List J) (rem:e1) (pre1 pre0:ℕ):Bool :=
  e1.rec (motive:=fun _=>List J->ℕ->ℕ->Bool) (fun _ _ _=>false)
   (fun b suf1 suf0 post ih mid pm1 pm0 =>
    c5
     (AA (motive:=fun _=>Bool) 
      (let tt:=AD a.tt b.tt;
       AA (motive:=fun _=>Bool)  (e a b pm1 suf1 pm0 suf0 pre mid post tt) false (AT tt ls))
      false (AT b.tt ls))
    (c5 (let tt:=AC a.tt b.tt;f a b pm1 suf1 pm0 suf0 pre mid post tt)
     (ih (b::mid) (AC pm1 b.s1) (AC pm0 b.s0))))
   rem [] pre1 pre0
 AA (motive:=fun _=>Bool) 
  (e1.rec (motive:=fun _=>Bool) false
   (fun a _ _ rest _ =>
    AA (motive:=fun _=>Bool) 
     (e1.rec (motive:=fun _=>List J->ℕ->ℕ->Bool) (fun _ _ _=>false)
      (fun a _ _ rest ih pre pre1 pre0 =>
       c5
        (AA (motive:=fun _=>Bool) 
         (AA (motive:=fun _=>Bool) 
          (inGt a pre rest pre1 pre0) (inLt a pre rest pre1 pre0) (AT a.tt ls))
         (inFree a pre rest pre1 pre0)
         (AE a.tt ls))
        (ih (a::pre) (AC pre1 a.s1) (AC pre0 a.s0)))
      l2 [] 0 0)
     (c5 (inFree a [] rest 0 0)
      (e1.rec (motive:=fun _=>List J->ℕ->ℕ->Bool) (fun _ _ _=>false)
       (fun a2 _ _ rest2 ih pre pre1 pre0 =>
        c5
         (AA (motive:=fun _=>Bool) 
          (inGtNE a2 pre rest2 pre1 pre0) (inLtNE a2 pre rest2 pre1 pre0) (AT a2.tt ls))
         (ih (a2::pre) (AC pre1 a2.s1) (AC pre0 a2.s0)))
       rest [a] a.s1 a.s0))
     (AE a.tt ls))
   l2)
  (e1.rec (motive:=fun _=>List J->ℕ->ℕ->Bool) (fun _ _ _=>false)
   (fun a _ _ rest ih pre pre1 pre0 =>
    c5 (inFree a pre rest pre1 pre0) (ih (a::pre) (AC pre1 a.s1) (AC pre0 a.s0)))
   l2 [] 0 0)
  (AE ls 0)
noncomputable def H1 (k j f e i ls pz:ℕ) (h:ℕ->ℕ->List J->Bool) (ws:List J) (l2:e1):Bool :=
 let bOneG (isOr:Bool) (a b:J) (pm1 suf1:ℕ) (pre mid:List J) (post:e1) (tt pz0 zlo zhi:ℕ):Bool :=
  let zs1:=BA zlo zhi;
  let other1:=AC pm1 suf1;
  let baseZ:=AC other1 zs1;
   c5
    (AA (motive:=fun _=>Bool)  false
     (AA (motive:=fun _=>Bool)  false
      (let zs0:=AD zlo zs1;
       let za0:=BA zs1 zs0;
        AA (motive:=fun _=>Bool) 
         (h7 e tt zlo zhi zs0 zs1 za0 a b fun nw =>
          e0 mid (f2 post) fun m=>e0 pre m fun r=>h tt pz0 (nw::r))
         (h8 e tt zlo zhi zs0 zs1 za0 a b fun nw =>
          e0 mid (f2 post) fun m=>e0 pre m fun r=>h tt pz0 (nw::r))
         isOr)
      (AA (motive:=fun _=>Bool)  (j9 tt ws) (k0 k tt ws) isOr))
     (AE baseZ j))
   (c5
    (AA (motive:=fun _=>Bool)  false
     (let pza:=AX pz0 a.c;
      AA (motive:=fun _=>Bool)  false
       (let zs0:=AD zlo zs1;
        let za0:=BA zs1 zs0;
         AA (motive:=fun _=>Bool)  false
          (AA (motive:=fun _=>Bool)  false
           (AA (motive:=fun _=>Bool)  false
            (AA (motive:=fun _=>Bool) 
             (h7 e tt zlo zhi zs0 zs1 za0 a b fun nw =>
              e0 mid (f2 post) fun m=>e0 pre m fun r=>h tt pza (nw::a::r))
             (h8 e tt zlo zhi zs0 zs1 za0 a b fun nw =>
              e0 mid (f2 post) fun m=>e0 pre m fun r=>h tt pza (nw::a::r))
             isOr)
            (AA (motive:=fun _=>Bool)  (j9 tt ws) (k0 k tt ws) isOr))
           (D0 j zs0 zs1 za0 a pre mid post))
          (x1 j other1 zs0 za0 a.s0 a.a0))
       (AE (AD pza f) f))
     (AE (AC baseZ a.s1) j))
   (c5
    (AA (motive:=fun _=>Bool)  false
     (let pzb:=AX pz0 b.c;
      AA (motive:=fun _=>Bool)  false
       (let zs0:=AD zlo zs1;
        let za0:=BA zs1 zs0;
         AA (motive:=fun _=>Bool)  false
          (AA (motive:=fun _=>Bool)  false
           (AA (motive:=fun _=>Bool)  false
            (AA (motive:=fun _=>Bool) 
             (h7 e tt zlo zhi zs0 zs1 za0 a b fun nw =>
              e0 mid (f2 post) fun m=>e0 pre m fun r=>h tt pzb (nw::b::r))
             (h8 e tt zlo zhi zs0 zs1 za0 a b fun nw =>
              e0 mid (f2 post) fun m=>e0 pre m fun r=>h tt pzb (nw::b::r))
             isOr)
            (AA (motive:=fun _=>Bool)  (j9 tt ws) (k0 k tt ws) isOr))
           (D0 j zs0 zs1 za0 b pre mid post))
          (x1 j other1 zs0 za0 b.s0 b.a0))
       (AE (AD pzb f) f))
     (AE (AC baseZ b.s1) j))
    (AA (motive:=fun _=>Bool)  false
     (let zs0:=AD zlo zs1;
      AA (motive:=fun _=>Bool)  false
       (let pzab:=AX (AX pz0 a.c) b.c;
        AA (motive:=fun _=>Bool)  false
         (AA (motive:=fun _=>Bool)  false
          (let za0:=BA zs1 zs0;
           AA (motive:=fun _=>Bool) 
            (h7 e tt zlo zhi zs0 zs1 za0 a b fun nw =>
             e0 mid (f2 post) fun m=>e0 pre m fun r=>h tt pzab (nw::a::b::r))
            (h8 e tt zlo zhi zs0 zs1 za0 a b fun nw =>
             e0 mid (f2 post) fun m=>e0 pre m fun r=>h tt pzab (nw::a::b::r))
            isOr)
          (AA (motive:=fun _=>Bool)  (j9 tt ws) (k0 k tt ws) isOr))
         (AE (AD pzab f) f))
       (AE (AC i zs0) j))
     (AE (AC i zs1) j))))
 let doAnd (a b:J) (pm1 suf1 _ _:ℕ) (pre mid:List J) (post:e1) (tt:ℕ):Bool :=
  let pz0:=AX pz (AC (AD a.a b.nc) (AD b.a a.nc));
   AA (motive:=fun _=>Bool)  false
    (let zlo:=AD a.lo b.lo;
     let zhi:=AD a.hi b.hi;
      bOneG false a b pm1 suf1 pre mid post tt pz0 zlo zhi)
    (AE (AD pz0 f) f)
 let doOr (a b:J) (pm1 suf1 _ _:ℕ) (pre mid:List J) (post:e1) (tt:ℕ):Bool :=
  let pz0:=AX pz (AC (AD a.b b.nc) (AD b.b a.nc));
   AA (motive:=fun _=>Bool)  false
    (let zlo:=AC a.lo b.lo;
     let zhi:=AC a.hi b.hi;
      bOneG true a b pm1 suf1 pre mid post tt pz0 zlo zhi)
    (AE (AD pz0 f) f)
 B7 ls doAnd doOr l2
noncomputable def H0 (i j f e ls pz:ℕ) (h:ℕ->ℕ->List J->Bool) (ws:List J) (l2:e1):Bool :=
 let bOneG (isOr:Bool) (a b:J) (pm1 suf1 pm0 suf0:ℕ) (pre mid:List J) (post:e1) (tt pz0 zlo zhi:ℕ):Bool :=
  let zs1:=BA zlo zhi;
  let zs0:=AD zlo zs1;
  let base0:=AC (AC pm0 suf0) zs0;
   c5
    (let other1:=AC pm1 suf1;
     AA (motive:=fun _=>Bool)  false
      (let za0:=BA zs1 zs0;
       AA (motive:=fun _=>Bool)  false
        (AA (motive:=fun _=>Bool)  false
         (AA (motive:=fun _=>Bool)  false
          (AA (motive:=fun _=>Bool) 
           (h7 e tt zlo zhi zs0 zs1 za0 a b fun nw =>
            e0 mid (f2 post) fun m=>e0 pre m fun r=>h tt pz0 (nw::r))
           (h8 e tt zlo zhi zs0 zs1 za0 a b fun nw =>
            e0 mid (f2 post) fun m=>e0 pre m fun r=>h tt pz0 (nw::r))
           isOr)
          (AA (motive:=fun _=>Bool)  (j9 tt ws) (k0 i tt ws) isOr))
         (J0 j zs0 zs1 za0 pre mid post))
        (c5 (AE (AC other1 zs0) j) (AE (AC other1 za0) j)))
      (AE (AC other1 zs1) j))
   (c5
    (AA (motive:=fun _=>Bool)  false
     (let pza:=AX pz0 a.c;
      AA (motive:=fun _=>Bool)  false
       (AA (motive:=fun _=>Bool)  false
        (let za0:=BA zs1 zs0;
         AA (motive:=fun _=>Bool) 
          (h7 e tt zlo zhi zs0 zs1 za0 a b fun nw =>
           e0 mid (f2 post) fun m=>e0 pre m fun r=>h tt pza (nw::a::r))
          (h8 e tt zlo zhi zs0 zs1 za0 a b fun nw =>
           e0 mid (f2 post) fun m=>e0 pre m fun r=>h tt pza (nw::a::r))
          isOr)
        (AA (motive:=fun _=>Bool)  (j9 tt ws) (k0 i tt ws) isOr))
       (AE (AD pza f) f))
     (AE (AC base0 a.s0) j))
    (AA (motive:=fun _=>Bool)  false
     (let pzb:=AX pz0 b.c;
      AA (motive:=fun _=>Bool)  false
       (AA (motive:=fun _=>Bool)  false
        (let za0:=BA zs1 zs0;
         AA (motive:=fun _=>Bool) 
          (h7 e tt zlo zhi zs0 zs1 za0 a b fun nw =>
           e0 mid (f2 post) fun m=>e0 pre m fun r=>h tt pzb (nw::b::r))
          (h8 e tt zlo zhi zs0 zs1 za0 a b fun nw =>
           e0 mid (f2 post) fun m=>e0 pre m fun r=>h tt pzb (nw::b::r))
          isOr)
        (AA (motive:=fun _=>Bool)  (j9 tt ws) (k0 i tt ws) isOr))
       (AE (AD pzb f) f))
     (AE (AC base0 b.s0) j)))
 let doAnd (a b:J) (pm1 suf1 pm0 suf0:ℕ) (pre mid:List J) (post:e1) (tt:ℕ):Bool :=
  let pz0:=AX pz (AC (AD a.a b.nc) (AD b.a a.nc));
   AA (motive:=fun _=>Bool)  false
    (let zlo:=AD a.lo b.lo;let zhi:=AD a.hi b.hi;
     bOneG false a b pm1 suf1 pm0 suf0 pre mid post tt pz0 zlo zhi)
    (AE (AD pz0 f) f)
 let doOr (a b:J) (pm1 suf1 pm0 suf0:ℕ) (pre mid:List J) (post:e1) (tt:ℕ):Bool :=
  let pz0:=AX pz (AC (AD a.b b.nc) (AD b.b a.nc));
   AA (motive:=fun _=>Bool)  false
    (let zlo:=AC a.lo b.lo;let zhi:=AC a.hi b.hi;
     bOneG true a b pm1 suf1 pm0 suf0 pre mid post tt pz0 zlo zhi)
    (AE (AD pz0 f) f)
 B7 ls doAnd doOr l2
noncomputable def H2 (l j e f ls pz:ℕ) (i:Bool) (h:ℕ->ℕ->List J->Bool) (ws:List J) (l2:e1):Bool :=
 let bOneG (isOr:Bool) (a b:J) (pm1 suf1:ℕ) (pre mid:List J) (post:e1) (tt pz0 zlo zhi:ℕ):Bool :=
  let zs1:=BA zlo zhi;
  let baseZ:=AC (AC pm1 suf1) zs1;
   let mkC (k:J->List J->Bool):Bool :=
    AA (motive:=fun _=>Bool)  false
     (let zs0:=AD zlo zs1;
      let za0:=BA zs1 zs0;
       AA (motive:=fun _=>Bool) 
        (h7 f tt zlo zhi zs0 zs1 za0 a b fun nw =>
         e0 mid (f2 post) fun m=>e0 pre m fun r=>k nw r)
        (h8 f tt zlo zhi zs0 zs1 za0 a b fun nw =>
         e0 mid (f2 post) fun m=>e0 pre m fun r=>k nw r)
        isOr)
     (AA (motive:=fun _=>Bool)  (j9 tt ws) (k0 l tt ws) isOr)
   c5 (AA (motive:=fun _=>Bool)  false (mkC fun nw r=>h tt pz0 (nw::r)) (AE baseZ j))
   (c5
    (AA (motive:=fun _=>Bool)  false
     (let pza:=AX pz0 a.c;
      AA (motive:=fun _=>Bool)  false (mkC fun nw r=>h tt pza (nw::a::r)) (AE (AD pza e) e))
     (AE (AC baseZ a.s1) j))
   (c5
    (AA (motive:=fun _=>Bool)  false
     (let pzb:=AX pz0 b.c;
      AA (motive:=fun _=>Bool)  false (mkC fun nw r=>h tt pzb (nw::b::r)) (AE (AD pzb e) e))
     (AE (AC baseZ b.s1) j))
    (let pzab:=AX (AX pz0 a.c) b.c;
     AA (motive:=fun _=>Bool)  false
      (mkC fun nw r =>
       AA (motive:=fun _=>Bool) 
        (h tt pzab (nw::a::b::r))
        (AA (motive:=fun _=>Bool)  false (h tt pzab (nw::a::b::r)) (t1 j (nw::a::b::r)))
        i)
      (AE (AD pzab e) e))))
 let doAnd (a b:J) (pm1 suf1 _ _:ℕ) (pre mid:List J) (post:e1) (tt:ℕ):Bool :=
  let pz0:=AX pz (AC (AD a.a b.nc) (AD b.a a.nc));
   AA (motive:=fun _=>Bool)  false
    (let zlo:=AD a.lo b.lo;let zhi:=AD a.hi b.hi;
     bOneG false a b pm1 suf1 pre mid post tt pz0 zlo zhi)
    (AE (AD pz0 e) e)
 let doOr (a b:J) (pm1 suf1 _ _:ℕ) (pre mid:List J) (post:e1) (tt:ℕ):Bool :=
  let pz0:=AX pz (AC (AD a.b b.nc) (AD b.b a.nc));
   AA (motive:=fun _=>Bool)  false
    (let zlo:=AC a.lo b.lo;let zhi:=AC a.hi b.hi;
     bOneG true a b pm1 suf1 pre mid post tt pz0 zlo zhi)
    (AE (AD pz0 e) e)
 B7 ls doAnd doOr l2
noncomputable def J9 (i target j h e nk:ℕ)
  (f:ℕ->ℕ->List J->Bool) (ls pz:ℕ) (ws:List J):Bool :=
 let sz:=g3 ws;
  let maxNext:=AG nk;
   c5 (v4 target ws)
    (AA (motive:=fun _=>Bool)  false
     (K7 ws fun wsCut0 l0 =>
      AA (motive:=fun _=>Bool)  false
       (AA (motive:=fun _=>Bool) 
        (J6 i j h e maxNext sz ls pz f ws l0 [] 0)
        (G4 i j h e ls pz f ws l0 [] 0)
        (AE sz (AG maxNext)))
       (AE wsCut0 j))
     (AT sz (AG maxNext)))
noncomputable def K3 (h target k f e nk:ℕ)
  (i j:ℕ->ℕ->List J->Bool) (ls pz:ℕ) (ws:List J):Bool :=
 let sz:=g3 ws;
  let maxNext:=AG nk;
   c5 (v4 target ws)
    (AA (motive:=fun _=>Bool)  false
     (AA (motive:=fun _=>Bool) 
      (AA (motive:=fun _=>Bool) 
       (AA (motive:=fun _=>Bool) 
        (K8 ws fun wsCut0 l2 =>
         c5 (H2 h k f e ls pz (AE (AG (AG sz)) maxNext) j ws l2)
           (B8 h k f wsCut0 ls pz true i ws ws []))
        (K8 ws fun wsCut0 l2 =>
         c5 (H1 h k f e wsCut0 ls pz j ws l2)
           (B8 h k f wsCut0 ls pz true i ws ws []))
        (AE (AG sz) maxNext))
       (K8 ws fun wsCut0 l2 =>
        c5 (H0 h k f e ls pz j ws l2)
          (B8 h k f wsCut0 ls pz false i ws ws []))
       (AE sz maxNext))
      (K7 ws fun wsCut0 l0 =>
       AA (motive:=fun _=>Bool)  false
        (G4 h k f e ls pz i ws l0 [] 0)
        (AE wsCut0 k))
      (AE sz (AG maxNext)))
     (AT sz (AG maxNext)))
noncomputable def w5 (h target e i f:ℕ) :
  ℕ->(ℕ->ℕ->List J->Bool)×(ℕ->ℕ->List J->Bool) :=
 let laneOnes:=AV f 5;
  Nat.rec (motive:=fun _=>(ℕ->ℕ->List J->Bool)×(ℕ->ℕ->List J->Bool))
   (fun _ _ ws=>v4 target ws,fun _ _ ws=>v4 target ws)
   (fun k ih =>
    Nat.rec (motive:=fun _=>(ℕ->ℕ->List J->Bool)×(ℕ->ℕ->List J->Bool))
     (fun _ _ ws=>v6 false target e ws,fun _ _ ws=>v6 true target e ws)
     (fun k1 _ =>
      Nat.rec (motive:=fun _=>(ℕ->ℕ->List J->Bool)×(ℕ->ℕ->List J->Bool))
       (fun _ _ ws=>x9 false h target e ws,fun _ _ ws=>x9 true h target e ws)
       (fun k2 _ =>
        Prod.rec (motive:=fun _=>(ℕ->ℕ->List J->Bool)×(ℕ->ℕ->List J->Bool))
         (fun ih0 ih1 =>
          (J9 h target i f laneOnes (AG (AG k2)) ih0,
           K3 h target i f laneOnes (AG (AG k2)) ih0 ih1))
         ih)
       k1)
     k)
noncomputable def j1 (h target e i f:ℕ) (k:ℕ) (nb:Bool) (ls pz:ℕ) (ws:List J):Bool :=
 if nb then (w5 h target e i f k).2 ls pz ws
 else (w5 h target e i f k).1 ls pz ws
theorem I8 (h target f i e k:ℕ) :
  w5 h target f i e (k+3) =
   (J9 h target i e (AV e 5) (k+2)
    (w5 h target f i e (k+2)).1,
    K3 h target i e (AV e 5) (k+2)
    (w5 h target f i e (k+2)).1
    (w5 h target f i e (k+2)).2):=by
 rfl
def A5 (h:ℕ) (e f:Bool) (ls pz:ℕ) (c:List J):List h9 :=
 if e then (if AE (c0 false c) h then [⟨ls,pz,c⟩] else [])
 else if f then (if t1 h c then [⟨ls,pz,c⟩] else [])
 else [⟨ls,pz,c⟩]
def j3 (l i f:ℕ) (d:Bool) (e sz ls pz:ℕ) (ws:List J)
  (a b:J) (sa sb j:ℕ) (r k:List J) (h:Bool):List h9 :=
 let tt:=if h then AC a.tt b.tt else AD a.tt b.tt
 if !i2 ls a.tt b.tt tt then [] else
 let pz0:=if h then AX pz (AC (AD a.b b.nc) (AD b.b a.nc))
       else AX pz (AC (AD a.a b.nc) (AD b.a a.nc))
 if !AE (AD pz0 f) f then [] else
 if !(if h then k0 l tt ws else j9 tt ws) then [] else
 let x:=if h then AD a.a b.a else AC a.a b.a
 let y:=if h then AC a.b b.b else AD a.b b.b
 let zc:=AC x y
 let laneOnes:=AV f 5
 let znc:=BA laneOnes zc
 let zlo:=if h then AC a.lo b.lo else AD a.lo b.lo
 let zhi:=if h then AC a.hi b.hi else AD a.hi b.hi
 let zs1:=BA zlo zhi
 let zs0:=AD zlo zs1
 let za0:=BA zs1 zs0
 let nw:J:=⟨tt,zlo,zhi,zs0,zs1,za0,x,y,zc,znc⟩
 let other:=AC j (c0 d k)
 let baseZ:=AC other (if d then zs1 else zs0)
 (if AT (AX sz 1) e&&AE baseZ i &&
   (!(d&&AE sz e)||(AE (AC other zs0) i||AE (AC other za0) i))
  then A5 i false (d&&AE sz e) tt pz0 (nw::r) else []) ++
 (let pza:=AX pz0 a.c
  if AT sz e&&AE (AD pza f) f &&
   ((d&&AE sz e)||AE (AC baseZ sa) i) &&
   (!(d&&AE (AG sz) e)||x1 i other zs0 za0 a.s0 a.a0)
  then A5 i (d&&AE sz e) (d&&AE (AG sz) e) tt pza (nw::a::r) else []) ++
 (let pzb:=AX pz0 b.c
  if AT sz e&&AE (AD pzb f) f &&
   ((d&&AE sz e)||AE (AC baseZ sb) i) &&
   (!(d&&AE (AG sz) e)||x1 i other zs0 za0 b.s0 b.a0)
  then A5 i (d&&AE sz e) (d&&AE (AG sz) e) tt pzb (nw::b::r) else []) ++
 (let pzab:=AX (AX pz0 a.c) b.c
  if AT (AG sz) e&&AE (AD pzab f) f
  then A5 i (d&&AE (AG sz) e) (d&&AE (AG (AG sz)) e) tt pzab (nw::a::b::r) else [])
def j6 (h i f:ℕ) (d:Bool) (e sz ls pz:ℕ) (ws:List J) (a:J) (sa:ℕ) (j:List J) :
  List J->List J->ℕ->List h9
 | [],_,_=>[]
 | b::post,mid,pmCut =>
  let sb:=e4 d b
  let r:=g9 j mid post
  j3 h i f d e sz ls pz ws a b sa sb pmCut r post false ++
  j3 h i f d e sz ls pz ws a b sa sb pmCut r post true ++
  j6 h i f d e sz ls pz ws a sa j post (b::mid) (AC pmCut sb)
def i3 (h i f:ℕ) (d:Bool) (e sz ls pz:ℕ) (ws:List J):List J->List J->ℕ->List h9
 | [],_,_=>[]
 | a::rest,pre,preCut =>
  let sa:=e4 d a
  j6 h i f d e sz ls pz ws a sa pre rest [] preCut ++
  i3 h i f d e sz ls pz ws rest (a::pre) (AC preCut sa)
def D3 (i j e:ℕ) (f sz ls pz:ℕ) (ws:List J) (a:J) (h:ℕ) (r k:List J):List h9 :=
 let tt:=BA i a.tt
 if !A6 ls a.tt tt then [] else
 let pz0:=AX pz a.c
 if !AE (AD pz0 e) e then [] else
 if !u7 i tt ws then [] else
 let zlo:=BA j a.lo
 let zhi:=BA j a.hi
 let nw:J:=⟨tt,zlo,zhi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩
 let baseZ0:=AC (AC h (c0 false k)) a.a0
 (if AT sz f&&AE baseZ0 j then [⟨tt,pz0,nw::r⟩] else []) ++
 (let pza:=AX pz0 a.c
  if AT (AG sz) f&&AE (AD pza e) e&&AE (AC baseZ0 a.s0) j
  then [⟨tt,pza,nw::a::r⟩] else [])
def v7 (h i f:ℕ) (e sz ls pz:ℕ) (ws:List J):List J->List J->ℕ->List h9
 | [],_,_=>[]
 | a::post,pre,preCut0 =>
  D3 h i f e sz ls pz ws a preCut0 (pre.reverse++post) post ++
  v7 h i f e sz ls pz ws post (a::pre) (AC preCut0 a.s0)
def t4 (f h e nk:ℕ) (p:Bool×h9):List (Bool×h9) :=
 let sz:=g3 p.2.ws
 let maxNext:=AG nk
 if !p.1||AE sz (AG maxNext) then
  if AE (c0 false p.2.ws) h then
   (i3 f h e false maxNext sz p.2.ls p.2.pz p.2.ws p.2.ws [] 0).map (fun s=>(false,s))
  else []
 else
  (i3 f h e true maxNext sz p.2.ls p.2.pz p.2.ws p.2.ws [] 0).map (fun s=>(true,s)) ++
  (v7 f h e maxNext sz p.2.ls p.2.pz p.2.ws p.2.ws [] 0).map (fun s=>(false,s))
lemma k6 {α:Type} (c:Bool) (l:List α) (f:α->Bool) :
  (if c=true then l else []).any f=(c&&l.any f):=by
 cases c <;> simp
lemma k7 (i:ℕ) (e h:Bool) (ls pz:ℕ) (c:List J) (f:h9->Bool) :
  (A5 i e h ls pz c).any f =
   if e then (AE (c0 false c) i&&f ⟨ls,pz,c⟩)
   else if h then (t1 i c&&f ⟨ls,pz,c⟩)
   else f ⟨ls,pz,c⟩:=by
 unfold A5;cases e <;> cases h <;> cases AE (c0 false c) i <;> cases t1 i c <;> simp
lemma I3 (nw a b:J) (f h e:List J) :
  c0 false (nw::a::b::g9 f h e) =
   AC (b6 (f.reverse++a::(h.reverse++b::e))) nw.s0:=by
 simp only [g9,m3,m8,z5,S4,e4,i1];apply AH;intro r;simp only [AQ]
 cases nw.s0.testBit r <;> cases a.s0.testBit r <;> cases b.s0.testBit r <;>
 cases (c0 false f).testBit r <;> cases (c0 false h).testBit r <;> cases (c0 false e).testBit r <;> rfl
lemma z3 (nw a:J) (f h e:List J) :
  c0 false (nw::a::g9 f h e) =
   AC (AC (AC (AC (b6 f) (b6 h)) (b6 e)) nw.s0) a.s0:=by
 simp only [g9,m3,m8,z5,S4,e4,i1];apply AH;intro r;simp only [AQ]
 cases nw.s0.testBit r <;> cases a.s0.testBit r <;>
 cases (c0 false f).testBit r <;> cases (c0 false h).testBit r <;> cases (c0 false e).testBit r <;> rfl
theorem Yr (p o f e ls pz:ℕ) (m:ℕ->ℕ->List J->Bool)
  (ws:List J) (a b:J) (n:ℕ) (q r i:List J) :
  (AA (motive:=fun _=>Bool)  false
   (G0 o f (AV f 5) pz m ws a b n (b6 i) q r (t5 i) (AD a.tt b.tt))
   (i2 ls a.tt b.tt (AD a.tt b.tt))) =
  (j3 p o f false e (AG e) ls pz ws a b a.s0 b.s0 n (g9 q r i) i false).any
   (fun s=>m s.ls s.pz s.ws):=by
 unfold G0 h7 j3 g9;simp only [d9,j8,R7,m3,CP,AB,↓reduceIte];have l:AT (AX (AG e) 1) e=true:=Nat.ble_eq.mpr (by change e.succ - 1 ≤ e;omega)
 have k:AT (AG e) e=false:=by
  cases h:AT (AG e) e
  . rfl
  . have:=Nat.ble_eq.mp h;omega
 have j:AT (AG (AG e)) e=false:=by
  cases h:AT (AG (AG e)) e
  . rfl
  . have:=Nat.ble_eq.mp h;omega
 cases i2 ls a.tt b.tt (AD a.tt b.tt)
 . simp
 . simp only [↓reduceIte,AN,AB]
   cases AE (AD (AX pz (AC (AD a.a b.nc) (AD b.a a.nc))) f) f
   . simp
   . simp only [↓reduceIte,AN,AB]
     cases j9 (AD a.tt b.tt) ws
     . simp []
     . simp only [↓reduceIte,AN,AB,l,k,j,
        CC,CP,AZ,CQ,BX,CW,
        AM,BJ,DD,k6,k7]
       cases AE (AC (AC n (c0 false i)) (AD (AD a.lo b.lo) (BA (AD a.lo b.lo) (AD a.hi b.hi)))) o <;> simp
theorem Yy (m p f e ls pz:ℕ) (n:ℕ->ℕ->List J->Bool)
  (ws:List J) (a b:J) (o:ℕ) (q r i:List J) :
  (AA (motive:=fun _=>Bool)  false
   (G3 m p f (AV f 5) pz n ws a b o (b6 i) q r (t5 i) (AC a.tt b.tt))
   (i2 ls a.tt b.tt (AC a.tt b.tt))) =
  (j3 m p f false e (AG e) ls pz ws a b a.s0 b.s0 o (g9 q r i) i true).any
   (fun s=>n s.ls s.pz s.ws):=by
 unfold G3 h8 j3 g9;simp only [d9,j8,R7,m3,CP,AB,↓reduceIte];have l:AT (AX (AG e) 1) e=true:=Nat.ble_eq.mpr (by change e.succ - 1 ≤ e;omega)
 have k:AT (AG e) e=false:=by
  cases h:AT (AG e) e
  . rfl
  . have:=Nat.ble_eq.mp h;omega
 have j:AT (AG (AG e)) e=false:=by
  cases h:AT (AG (AG e)) e
  . rfl
  . have:=Nat.ble_eq.mp h;omega
 cases i2 ls a.tt b.tt (AC a.tt b.tt)
 . simp
 . simp only [↓reduceIte,AN,AB]
   cases AE (AD (AX pz (AC (AD a.b b.nc) (AD b.b a.nc))) f) f
   . simp
   . simp only [↓reduceIte,AN,AB]
     cases k0 m (AC a.tt b.tt) ws
     . simp []
     . simp only [↓reduceIte,AN,AB,l,k,j,
        CC,CP,AZ,CQ,BX,CW,
        AM,BJ,DD,k6,k7]
       cases AE (AC (AC o (c0 false i)) (AD (AC a.lo b.lo) (BA (AC a.lo b.lo) (AC a.hi b.hi)))) p <;> simp
theorem I9 (i n e f ls pz:ℕ) (h:ℕ->ℕ->List J->Bool) (ws:List J) :
  ∀ o j m,
   G4 i n e (AV e 5) ls pz h ws (t5 o) j m =
    (i3 i n e false f (AG f) ls pz ws o j m).any (fun s=>h s.ls s.pz s.ws):=by
 have p:∀ a j o l k,
   m6.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false)
    (fun b suf0 post ih2 l k =>
     c5 (e2 (AD a.tt b.tt) fun tt=>AA (motive:=fun _=>Bool)  false (G0 n e (AV e 5) pz h ws a b k suf0 j l post tt) (i2 ls a.tt b.tt tt))
     (c5 (e2 (AC a.tt b.tt) fun tt=>AA (motive:=fun _=>Bool)  false (G3 i n e (AV e 5) pz h ws a b k suf0 j l post tt) (i2 ls a.tt b.tt tt))
      (ih2 (b::l) (AC k b.s0))))
    (t5 o) l k =
   (j6 i n e false f (AG f) ls pz ws a a.s0 j o l k).any (fun s=>h s.ls s.pz s.ws):=by
  intro a j o;induction o with
  | nil=>intro _ _;rfl
  | cons b post ih =>
   intro l k;change c5 (e2 (AD a.tt b.tt) fun tt=>DB false (G0 n e (AV e 5) pz h ws a b k (b6 post) j l (t5 post) tt) (i2 ls a.tt b.tt tt))
    (c5 (e2 (AC a.tt b.tt) fun tt=>DB false (G3 i n e (AV e 5) pz h ws a b k (b6 post) j l (t5 post) tt) (i2 ls a.tt b.tt tt))
     _)=_
   rw [d7,d7,ih];simp only [j6,e4,AM];rw [FI]
   congr 1
   . rw [a6];simpa only [g9,BC] using Yr i n e f ls pz h ws a b k j l post
   . congr 1
     rw [a6];simpa only [g9,BC] using Yy i n e f ls pz h ws a b k j l post
 intro o;induction o with
 | nil=>intro _ _;rfl
 | cons a rest ih =>
  intro j m
  conv_lhs=>unfold G4
  change c5 _ (G4 i n e (AV e 5) ls pz h ws (t5 rest) (a::j) (AC m a.s0))=_;rw [d7,ih];simp only [i3,e4,AM]
  congr 1
  exact p a j rest [] m
theorem Ci (j q e f sz ls pz:ℕ) (k:ℕ->ℕ->List J->Bool) (ws:List J)
  (x:sz ≤ f) :
  ∀ v l o,
   J6 j q e (AV e 5) f sz ls pz k ws (t5 v) l o =
    (i3 j q e false f sz ls pz ws v l o).any (fun s=>k s.ls s.pz s.ws):=by
 have u:AT (AX sz 1) f=true:=Nat.ble_eq.mpr (by change sz - 1 ≤ f;omega)
 have t:AT sz f=true:=Nat.ble_eq.mpr x;have r:∀ (i:Bool) (a b:J) (m:ℕ) (l n h:List J),
   (AA (motive:=fun _=>Bool)  false
    (e2 (AX pz (if i then AC (AD a.b b.nc) (AD b.b a.nc) else AC (AD a.a b.nc) (AD b.a a.nc))) fun pz0 =>
     AA (motive:=fun _=>Bool)  false
      (e2 (if i then AC a.lo b.lo else AD a.lo b.lo) fun zlo =>
       e2 (if i then AC a.hi b.hi else AD a.hi b.hi) fun zhi =>
        D4 j q e (AV e 5) f sz pz k ws i a b m (b6 h) l n (t5 h)
         (if i then AC a.tt b.tt else AD a.tt b.tt) pz0 zlo zhi)
      (AE (AD pz0 e) e))
    (i2 ls a.tt b.tt (if i then AC a.tt b.tt else AD a.tt b.tt))) =
   (j3 j q e false f sz ls pz ws a b a.s0 b.s0 m (g9 l n h) h i).any (fun s=>k s.ls s.pz s.ws):=by
  intro i a b m l n h;unfold D4 h7 h8 j3 g9;simp only [a6,d9,j8,d7,R7,m3,u,t,
   CP,CC,AZ,CQ,BX,CW]
  cases i <;> simp only [↓reduceIte,AB]
  . cases i2 ls a.tt b.tt (AD a.tt b.tt)
    . simp
    . simp only [↓reduceIte,AN,AB]
      cases AE (AD (AX pz (AC (AD a.a b.nc) (AD b.a a.nc))) e) e
      . simp
      . simp only [↓reduceIte,AN,AB]
        cases j9 (AD a.tt b.tt) ws
        . simp
        . simp only [↓reduceIte,AN,AB,AM,k6,k7,FI]
          have hd:∀ (b1 c:Bool),(if b1=true then c else false)=(b1&&c):=by intro b1 c;cases b1 <;> simp
          simp only [hd,EJ]
          congr 1;congr 1
          . rw [DW]
          . congr 1
            . rw [DW]
  . cases i2 ls a.tt b.tt (AC a.tt b.tt)
    . simp
    . simp only [↓reduceIte,AN,AB]
      cases AE (AD (AX pz (AC (AD a.b b.nc) (AD b.b a.nc))) e) e
      . simp
      . simp only [↓reduceIte,AN,AB]
        cases k0 j (AC a.tt b.tt) ws
        . simp
        . simp only [↓reduceIte,AN,AB,AM,k6,k7,FI]
          have hd:∀ (b1 c:Bool),(if b1=true then c else false)=(b1&&c):=by intro b1 c;cases b1 <;> simp
          simp only [hd,EJ]
          congr 1;congr 1
          . rw [DW]
          . congr 1
            . rw [DW]
 intro v;induction v with
 | nil=>intro _ _;rfl
 | cons a rest ih =>
  intro l o
  conv_lhs=>unfold J6
  change c5 _ (J6 j q e (AV e 5) f sz ls pz k ws (t5 rest) (a::l) (AC o a.s0))=_;rw [d7,ih];simp only [i3,e4,AM]
  congr 1
  clear ih;have y:∀ p n m,
    m6.rec (motive:=fun _=>List J->ℕ->Bool) (fun _ _=>false)
     (fun b suf0 h ih2 n m =>
      c5
       (e2 (AD a.tt b.tt) fun tt =>
        AA (motive:=fun _=>Bool)  false
         (e2 (AX pz (AC (AD a.a b.nc) (AD b.a a.nc))) fun pz0 =>
          AA (motive:=fun _=>Bool)  false
           (e2 (AD a.lo b.lo) fun zlo=>e2 (AD a.hi b.hi) fun zhi =>
            D4 j q e (AV e 5) f sz pz k ws false a b m suf0 l n h tt pz0 zlo zhi)
           (AE (AD pz0 e) e))
         (i2 ls a.tt b.tt tt))
      (c5
       (e2 (AC a.tt b.tt) fun tt =>
        AA (motive:=fun _=>Bool)  false
         (e2 (AX pz (AC (AD a.b b.nc) (AD b.b a.nc))) fun pz0 =>
          AA (motive:=fun _=>Bool)  false
           (e2 (AC a.lo b.lo) fun zlo=>e2 (AC a.hi b.hi) fun zhi =>
            D4 j q e (AV e 5) f sz pz k ws true a b m suf0 l n h tt pz0 zlo zhi)
           (AE (AD pz0 e) e))
         (i2 ls a.tt b.tt tt))
       (ih2 (b::n) (AC m b.s0))))
     (t5 p) n m =
    (j6 j q e false f sz ls pz ws a a.s0 l p n m).any (fun s=>k s.ls s.pz s.ws):=by
   intro p;induction p with
   | nil=>intro _ _;rfl
   | cons b h ih2 =>
    intro n m;change c5 (e2 (AD a.tt b.tt) _) (c5 (e2 (AC a.tt b.tt) _) _)=_;rw [d7,d7,ih2];simp only [j6,e4,AM,BC]
    congr 1
    . rw [a6]
      have hF:=r false a b m l n h;simp only [AB,↓reduceIte,g9] at hF;exact hF
    . congr 1
      rw [a6];have hT:=r true a b m l n h;simp only [↓reduceIte,g9] at hT;exact hT
  exact y rest [] o
theorem S7 (k o i j f sz ls pz:ℕ) (e:Bool)
  (m:ℕ->ℕ->List J->Bool) (ws:List J)
  (u:sz ≤ f) (v:e=AT (AG sz) f) :
  ∀ q l,
   B8 k o i j ls pz e m ws q l=true ->
    (v7 k o i f sz ls pz ws q l (b6 l)).any (fun s=>m s.ls s.pz s.ws)=true:=by
 have p:AT sz f=true:=Nat.ble_eq.mpr u;intro q;induction q with
 | nil=>intro _ h;cases h
 | cons a post ih =>
  intro l h;change c5 _ (B8 k o i j ls pz e m ws post (a::l))=true at h;rw [d7,AF] at h;simp only [v7,AM,AF]
  rcases h with h1 | h2
  . left
    unfold D3;simp only [d9,j8,d7,m3] at h1
    by_cases hw:AE (AC j a.s1) o=true
    . simp only [hw,↓reduceIte,] at h1
      by_cases hp:A6 ls a.tt (BA k a.tt)=true
      . simp only [hp,↓reduceIte,] at h1
        by_cases hg:AE (AD (AX pz a.c) i) i=true
        . simp only [hg,↓reduceIte,] at h1
          by_cases hf:u7 k (BA k a.tt) ws=true
          . simp only [hf,↓reduceIte,AF] at h1
            simp only [hp,hg,hf,AN,AB,↓reduceIte,AM,
             k6,List.any_cons,BJ,DD,p,CC,
             ← v,m3,AF]
            rcases h1 with hd | hk
            . left
              by_cases hb:AE (AC (AC (c0 false l) (c0 false post)) a.a0) o=true
              . simp only [hb,↓reduceIte] at hd;exact Bool.and_eq_true_iff.mpr ⟨hb,hd⟩
              . simp only [hb] at hd;cases hd
            . right
              by_cases ha:e=true
              . simp only [ha,↓reduceIte,] at hk
                by_cases n:AE (AD (AX (AX pz a.c) a.c) i) i=true
                . simp only [n,↓reduceIte,] at hk
                  by_cases r:AE (AC (AC (AC (c0 false l) (c0 false post)) a.a0) a.s0) o=true
                  . simp only [r,↓reduceIte] at hk
                    exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨ha,n⟩,r⟩,hk⟩
                  . simp only [r] at hk;cases hk
                . simp only [n] at hk;cases hk
              . simp only [ha] at hk;cases hk
          . simp only [hf] at h1;cases h1
        . simp only [hg] at h1;cases h1
      . simp only [hp] at h1;cases h1
    . simp only [hw] at h1;cases h1
  . right
    have t:b6 (a::l)=AC (b6 l) a.s0:=by
     change a.s0|||b6 l=b6 l|||a.s0;exact BH _ _
    rw [← t];exact ih (a::l) h2
noncomputable abbrev P3 (doAnd doOr:J->J->ℕ->ℕ->ℕ->ℕ->List J->List J->e1->ℕ->Bool) (a:J) (pre:List J) (l:e1) (mid:List J) (pm1 pm0:ℕ):Bool :=
 e1.rec (motive:=fun _=>List J->ℕ->ℕ->Bool) (fun _ _ _=>false)
  (fun b suf1 suf0 post ih mid pm1 pm0 =>
   c5 (e2 (AD a.tt b.tt) fun tt=>doAnd a b pm1 suf1 pm0 suf0 pre mid post tt)
   (c5 (e2 (AC a.tt b.tt) fun tt=>doOr a b pm1 suf1 pm0 suf0 pre mid post tt) (ih (b::mid) (AC pm1 b.s1) (AC pm0 b.s0)))) l mid pm1 pm0
noncomputable abbrev Ba (ls:ℕ) (doAnd doOr:J->J->ℕ->ℕ->ℕ->ℕ->List J->List J->e1->ℕ->Bool) (a:J) (pre:List J) (l:e1) (mid:List J) (pm1 pm0:ℕ):Bool :=
 e1.rec (motive:=fun _=>List J->ℕ->ℕ->Bool) (fun _ _ _=>false)
  (fun b suf1 suf0 post ih mid pm1 pm0 =>
   c5 (AA (motive:=fun _=>Bool) 
    (e2 (AC a.tt b.tt) fun tt=>AA (motive:=fun _=>Bool)  (doOr a b pm1 suf1 pm0 suf0 pre mid post tt) false (AT tt ls))
    (c5 (e2 (AD a.tt b.tt) fun tt=>doAnd a b pm1 suf1 pm0 suf0 pre mid post tt) (e2 (AC a.tt b.tt) fun tt=>doOr a b pm1 suf1 pm0 suf0 pre mid post tt))
    (AE b.tt ls)) (ih (b::mid) (AC pm1 b.s1) (AC pm0 b.s0))) l mid pm1 pm0
noncomputable abbrev Az (ls:ℕ) (doAnd doOr:J->J->ℕ->ℕ->ℕ->ℕ->List J->List J->e1->ℕ->Bool) (a:J) (pre:List J) (l:e1) (mid:List J) (pm1 pm0:ℕ):Bool :=
 e1.rec (motive:=fun _=>List J->ℕ->ℕ->Bool) (fun _ _ _=>false)
  (fun b suf1 suf0 post ih mid pm1 pm0 =>
   c5 (AA (motive:=fun _=>Bool) 
    (AA (motive:=fun _=>Bool)  (e2 (AD a.tt b.tt) fun tt=>AA (motive:=fun _=>Bool)  (doAnd a b pm1 suf1 pm0 suf0 pre mid post tt) false (AT tt ls)) false (AT b.tt ls))
    (e2 (AD a.tt b.tt) fun tt=>doAnd a b pm1 suf1 pm0 suf0 pre mid post tt) (AE b.tt ls))
   (c5 (e2 (AC a.tt b.tt) fun tt=>doOr a b pm1 suf1 pm0 suf0 pre mid post tt) (ih (b::mid) (AC pm1 b.s1) (AC pm0 b.s0)))) l mid pm1 pm0
noncomputable abbrev V1 (ls:ℕ) (doOr:J->J->ℕ->ℕ->ℕ->ℕ->List J->List J->e1->ℕ->Bool) (a:J) (pre:List J) (l:e1) (mid:List J) (pm1 pm0:ℕ):Bool :=
 e1.rec (motive:=fun _=>List J->ℕ->ℕ->Bool) (fun _ _ _=>false)
  (fun b suf1 suf0 post ih mid pm1 pm0 =>
   c5 (e2 (AC a.tt b.tt) fun tt=>AA (motive:=fun _=>Bool)  (doOr a b pm1 suf1 pm0 suf0 pre mid post tt) false (AT tt ls))
   (ih (b::mid) (AC pm1 b.s1) (AC pm0 b.s0))) l mid pm1 pm0
noncomputable abbrev V0 (ls:ℕ) (doAnd doOr:J->J->ℕ->ℕ->ℕ->ℕ->List J->List J->e1->ℕ->Bool) (a:J) (pre:List J) (l:e1) (mid:List J) (pm1 pm0:ℕ):Bool :=
 e1.rec (motive:=fun _=>List J->ℕ->ℕ->Bool) (fun _ _ _=>false)
  (fun b suf1 suf0 post ih mid pm1 pm0 =>
   c5 (AA (motive:=fun _=>Bool)  (e2 (AD a.tt b.tt) fun tt=>AA (motive:=fun _=>Bool)  (doAnd a b pm1 suf1 pm0 suf0 pre mid post tt) false (AT tt ls)) false (AT b.tt ls))
   (c5 (e2 (AC a.tt b.tt) fun tt=>doOr a b pm1 suf1 pm0 suf0 pre mid post tt) (ih (b::mid) (AC pm1 b.s1) (AC pm0 b.s0)))) l mid pm1 pm0
noncomputable abbrev Oz (doAnd doOr:J->J->ℕ->ℕ->ℕ->ℕ->List J->List J->e1->ℕ->Bool) (l:e1) (pre:List J) (pre1 pre0:ℕ):Bool :=
 e1.rec (motive:=fun _=>List J->ℕ->ℕ->Bool) (fun _ _ _=>false)
  (fun a _ _ rest ih pre pre1 pre0=>c5 (P3 doAnd doOr a pre rest [] pre1 pre0) (ih (a::pre) (AC pre1 a.s1) (AC pre0 a.s0))) l pre pre1 pre0
noncomputable abbrev Pa (ls:ℕ) (doAnd doOr:J->J->ℕ->ℕ->ℕ->ℕ->List J->List J->e1->ℕ->Bool) (l:e1) (pre:List J) (pre1 pre0:ℕ):Bool :=
 e1.rec (motive:=fun _=>List J->ℕ->ℕ->Bool) (fun _ _ _=>false)
  (fun a _ _ rest ih pre pre1 pre0 =>
   c5 (AA (motive:=fun _=>Bool) 
    (AA (motive:=fun _=>Bool)  (Az ls doAnd doOr a pre rest [] pre1 pre0) (Ba ls doAnd doOr a pre rest [] pre1 pre0) (AT a.tt ls))
    (P3 doAnd doOr a pre rest [] pre1 pre0) (AE a.tt ls)) (ih (a::pre) (AC pre1 a.s1) (AC pre0 a.s0))) l pre pre1 pre0
noncomputable abbrev Pb (ls:ℕ) (doAnd doOr:J->J->ℕ->ℕ->ℕ->ℕ->List J->List J->e1->ℕ->Bool) (l:e1) (pre:List J) (pre1 pre0:ℕ):Bool :=
 e1.rec (motive:=fun _=>List J->ℕ->ℕ->Bool) (fun _ _ _=>false)
  (fun a2 _ _ rest2 ih pre pre1 pre0 =>
   c5 (AA (motive:=fun _=>Bool)  (V0 ls doAnd doOr a2 pre rest2 [] pre1 pre0) (V1 ls doOr a2 pre rest2 [] pre1 pre0) (AT a2.tt ls))
   (ih (a2::pre) (AC pre1 a2.s1) (AC pre0 a2.s0))) l pre pre1 pre0
theorem S6 (v aa n k sz ls pz:ℕ) (t:ℕ->ℕ->List J->Bool) (ws:List J)
  (q u:J->J->ℕ->ℕ->ℕ->ℕ->List J->List J->e1->ℕ->Bool)
  (ab:∀ a b e f post,
   ws=e.reverse++a::(f.reverse++b::post) ->
   i2 ls a.tt b.tt (AD a.tt b.tt)=true ->
   q a b (AC (a7 e) (a7 f)) (a7 post) (AC (b6 e) (b6 f)) (b6 post) e f (e5 post) (AD a.tt b.tt)=true ->
   (j3 v aa n true k sz ls pz ws a b a.s1 b.s1 (AC (a7 e) (a7 f)) (g9 e f post) post false).any (fun s=>t s.ls s.pz s.ws)=true)
  (aj:∀ a b e f post,
   ws=e.reverse++a::(f.reverse++b::post) ->
   i2 ls a.tt b.tt (AC a.tt b.tt)=true ->
   u a b (AC (a7 e) (a7 f)) (a7 post) (AC (b6 e) (b6 f)) (b6 post) e f (e5 post) (AC a.tt b.tt)=true ->
   (j3 v aa n true k sz ls pz ws a b a.s1 b.s1 (AC (a7 e) (a7 f)) (g9 e f post) post true).any (fun s=>t s.ls s.pz s.ws)=true) :
  B7 ls q u (e5 ws)=true ->
   (i3 v aa n true k sz ls pz ws ws [] 0).any (fun s=>t s.ls s.pz s.ws)=true:=by
 have l:∀ (x:J) (xs:List J),AC (a7 xs) x.s1=a7 (x::xs):=fun x xs=>by
  change a7 xs|||x.s1=x.s1|||a7 xs;exact BH _ _
 have r:∀ (x:J) (xs:List J),AC (b6 xs) x.s0=b6 (x::xs):=fun x xs=>by
  change b6 xs|||x.s0=x.s0|||b6 xs;exact BH _ _
 have j:∀ (e f:List J) (b:J),AC (AC (a7 e) (a7 f)) b.s1=AC (a7 e) (a7 (b::f)):=fun e f b=>by
  change (a7 e|||a7 f)|||b.s1=a7 e|||(b.s1|||a7 f);rw [CG,BH (a7 f) b.s1]
 have o:∀ (e f:List J) (b:J),AC (AC (b6 e) (b6 f)) b.s0=AC (b6 e) (b6 (b::f)):=fun e f b=>by
  change (b6 e|||b6 f)|||b.s0=b6 e|||(b.s0|||b6 f);rw [CG,BH (b6 f) b.s0]
 have i:∀ x y:ℕ,AT x y=false->y < x:=by
  intro x y h;by_contra hle;have:=Nat.ble_eq.mpr (CA hle);rw [this] at h;cases h
 unfold B7;dsimp only;have ac:∀ a e m f,
   ws=e.reverse++a::(f.reverse++m) ->
   (ls=0\/a.tt=ls) ->
   P3 q u a e (e5 m) f (AC (a7 e) (a7 f)) (AC (b6 e) (b6 f))=true ->
   (j6 v aa n true k sz ls pz ws a a.s1 e m f (AC (a7 e) (a7 f))).any (fun s=>t s.ls s.pz s.ws)=true:=by
  intro a e m;induction m with
  | nil=>intro _ _ _ h;cases h
  | cons b post ih =>
   intro f p ao h;change c5 (e2 (AD a.tt b.tt) fun tt=>q a b (AC (a7 e) (a7 f)) (a7 post) (AC (b6 e) (b6 f)) (b6 post) e f (e5 post) tt)
    (c5 (e2 (AC a.tt b.tt) fun tt=>u a b (AC (a7 e) (a7 f)) (a7 post) (AC (b6 e) (b6 f)) (b6 post) e f (e5 post) tt) _)=true at h
   rw [d7,d7,a6,a6,AF,AF] at h;simp only [j6,e4,AM,AF]
   rcases h with h1 | h2 | h3
   . left;left;exact ab a b e f post p (n4 _ _ _ _ |>.mpr (by tauto)) h1
   . left;right;exact aj a b e f post p (n4 _ _ _ _ |>.mpr (by tauto)) h2
   . right;rw [j,o] at h3;rw [j]
     exact ih (b::f) (by simpa [BD,BC] using p) ao h3
 have av:∀ a e m f,
   ws=e.reverse++a::(f.reverse++m) ->
   Ba ls q u a e (e5 m) f (AC (a7 e) (a7 f)) (AC (b6 e) (b6 f))=true ->
   (j6 v aa n true k sz ls pz ws a a.s1 e m f (AC (a7 e) (a7 f))).any (fun s=>t s.ls s.pz s.ws)=true:=by
  intro a e m;induction m with
  | nil=>intro _ _ h;cases h
  | cons b post ih =>
   intro f p h;change c5 _ _=true at h;rw [d7,AF] at h;simp only [j6,e4,AM,AF]
   rcases h with h1 | h2
   . simp only [d7,a6,d9] at h1
     by_cases ag:AE b.tt ls=true
     . simp only [ag,↓reduceIte,AF] at h1
       have aq:b.tt=ls:=Nat.beq_eq.mp ag
       rcases h1 with au | ar
       . left;left;exact ab a b e f post p (n4 _ _ _ _ |>.mpr (AI (AI (AL aq)))) au
       . left;right;exact aj a b e f post p (n4 _ _ _ _ |>.mpr (AI (AI (AL aq)))) ar
     . simp only [ag,AB,↓reduceIte,] at h1
       cases hble:AT (AC a.tt b.tt) ls
       . simp only [hble,AB,↓reduceIte,] at h1
         left;right;exact aj a b e f post p (n4 _ _ _ _ |>.mpr (AI (AI (AI (i _ _ hble))))) h1
       . simp only [hble,↓reduceIte] at h1;cases h1
   . right;rw [j,o] at h2;rw [j]
     exact ih (b::f) (by simpa [BD,BC] using p) h2
 have aw:∀ a e m f,
   ws=e.reverse++a::(f.reverse++m) ->
   ls < a.tt ->
   Az ls q u a e (e5 m) f (AC (a7 e) (a7 f)) (AC (b6 e) (b6 f))=true ->
   (j6 v aa n true k sz ls pz ws a a.s1 e m f (AC (a7 e) (a7 f))).any (fun s=>t s.ls s.pz s.ws)=true:=by
  intro a e m;induction m with
  | nil=>intro _ _ _ h;cases h
  | cons b post ih =>
   intro f p ak h;change c5 _ (c5 _ _)=true at h;rw [d7,d7,AF,AF] at h;simp only [j6,e4,AM,AF]
   rcases h with h1 | h2 | h3
   . left;left
     simp only [a6,d9] at h1
     by_cases ag:AE b.tt ls=true
     . simp only [ag,↓reduceIte] at h1
       exact ab a b e f post p (n4 _ _ _ _ |>.mpr (AI (AI (AL (Nat.beq_eq.mp ag))))) h1
     . simp only [ag,AB,↓reduceIte,] at h1
       cases hb1:AT b.tt ls
       . simp only [hb1,AB,↓reduceIte] at h1
         cases hb2:AT (AD a.tt b.tt) ls
         . simp only [hb2,AB,↓reduceIte] at h1
           exact ab a b e f post p (n4 _ _ _ _ |>.mpr (AI (AI (AI (i _ _ hb2))))) h1
         . simp only [hb2,↓reduceIte] at h1;cases h1
       . simp only [hb1,↓reduceIte] at h1;cases h1
   . left;right
     rw [a6] at h2;have z:ls < AC a.tt b.tt:=lt_of_lt_of_le ak (S2 a.tt b.tt);exact aj a b e f post p (n4 _ _ _ _ |>.mpr (AI (AI (AI z)))) h2
   . right;rw [j,o] at h3;rw [j]
     exact ih (b::f) (by simpa [BD,BC] using p) ak h3
 have am:∀ a e m f,
   ws=e.reverse++a::(f.reverse++m) ->
   V1 ls u a e (e5 m) f (AC (a7 e) (a7 f)) (AC (b6 e) (b6 f))=true ->
   (j6 v aa n true k sz ls pz ws a a.s1 e m f (AC (a7 e) (a7 f))).any (fun s=>t s.ls s.pz s.ws)=true:=by
  intro a e m;induction m with
  | nil=>intro _ _ h;cases h
  | cons b post ih =>
   intro f p h;change c5 _ _=true at h;rw [d7,AF] at h;simp only [j6,e4,AM,AF]
   rcases h with h1 | h2
   . simp only [a6,d9] at h1
     cases hble:AT (AC a.tt b.tt) ls
     . simp only [hble,AB,↓reduceIte,] at h1
       left;right;exact aj a b e f post p (n4 _ _ _ _ |>.mpr (AI (AI (AI (i _ _ hble))))) h1
     . simp only [hble,↓reduceIte] at h1;cases h1
   . right;rw [j,o] at h2;rw [j]
     exact ih (b::f) (by simpa [BD,BC] using p) h2
 have an:∀ a e m f,
   ws=e.reverse++a::(f.reverse++m) ->
   ls < a.tt ->
   V0 ls q u a e (e5 m) f (AC (a7 e) (a7 f)) (AC (b6 e) (b6 f))=true ->
   (j6 v aa n true k sz ls pz ws a a.s1 e m f (AC (a7 e) (a7 f))).any (fun s=>t s.ls s.pz s.ws)=true:=by
  intro a e m;induction m with
  | nil=>intro _ _ _ h;cases h
  | cons b post ih =>
   intro f p ak h;change c5 _ (c5 _ _)=true at h;rw [d7,d7,AF,AF] at h;simp only [j6,e4,AM,AF]
   rcases h with h1 | h2 | h3
   . left;left
     simp only [a6,d9] at h1
     cases hb1:AT b.tt ls
     . simp only [hb1,AB,↓reduceIte,] at h1
       cases hb2:AT (AD a.tt b.tt) ls
       . simp only [hb2,AB,↓reduceIte] at h1
         exact ab a b e f post p (n4 _ _ _ _ |>.mpr (AI (AI (AI (i _ _ hb2))))) h1
       . simp only [hb2,↓reduceIte] at h1;cases h1
     . simp only [hb1,↓reduceIte] at h1;cases h1
   . left;right
     rw [a6] at h2;have z:ls < AC a.tt b.tt:=lt_of_lt_of_le ak (S2 a.tt b.tt);exact aj a b e f post p (n4 _ _ _ _ |>.mpr (AI (AI (AI z)))) h2
   . right;rw [j,o] at h3;rw [j]
     exact ih (b::f) (by simpa [BD,BC] using p) ak h3
 have ad:∀ m e,
   ws=e.reverse++m ->
   ls=0 ->
   Oz q u (e5 m) e (a7 e) (b6 e)=true ->
   (i3 v aa n true k sz ls pz ws m e (a7 e)).any (fun s=>t s.ls s.pz s.ws)=true:=by
  intro m;induction m with
  | nil=>intro _ _ _ h;cases h
  | cons a rest ih =>
   intro e p ao h;change c5 _ _=true at h;rw [d7,AF] at h;simp only [i3,e4,AM,AF]
   rcases h with h1 | h2
   . left
     have af:a7 e=AC (a7 e) (a7 []):=by change a7 e=a7 e|||0;simp
     have al:b6 e=AC (b6 e) (b6 []):=by change b6 e=b6 e|||0;simp
     rw [af,al] at h1;rw [af];exact ac a e rest [] (by simpa using p) (AL ao) h1
   . right;rw [l,r] at h2;rw [l]
     exact ih (a::e) (by simpa [BD,BC] using p) ao h2
 have ae:∀ m e,
   ws=e.reverse++m ->
   Pa ls q u (e5 m) e (a7 e) (b6 e)=true ->
   (i3 v aa n true k sz ls pz ws m e (a7 e)).any (fun s=>t s.ls s.pz s.ws)=true:=by
  intro m;induction m with
  | nil=>intro _ _ h;cases h
  | cons a rest ih =>
   intro e p h;change c5 _ _=true at h;rw [d7,AF] at h;simp only [i3,e4,AM,AF]
   rcases h with h1 | h2
   . left
     have af:a7 e=AC (a7 e) (a7 []):=by change a7 e=a7 e|||0;simp
     have al:b6 e=AC (b6 e) (b6 []):=by change b6 e=b6 e|||0;simp
     rw [af,al] at h1;rw [af];rw [d9] at h1
     by_cases ah:AE a.tt ls=true
     . simp only [ah,↓reduceIte] at h1
       exact ac a e rest [] (by simpa using p) (AI (Nat.beq_eq.mp ah)) h1
     . simp only [ah,AB,↓reduceIte] at h1
       rw [d9] at h1
       cases hble:AT a.tt ls
       . simp only [hble,AB,↓reduceIte] at h1
         exact aw a e rest [] (by simpa using p) (i _ _ hble) h1
       . simp only [hble,↓reduceIte] at h1
         exact av a e rest [] (by simpa using p) h1
   . right;rw [l,r] at h2;rw [l]
     exact ih (a::e) (by simpa [BD,BC] using p) h2
 have ai:∀ m e,
   ws=e.reverse++m ->
   Pb ls q u (e5 m) e (a7 e) (b6 e)=true ->
   (i3 v aa n true k sz ls pz ws m e (a7 e)).any (fun s=>t s.ls s.pz s.ws)=true:=by
  intro m;induction m with
  | nil=>intro _ _ h;cases h
  | cons a2 rest2 ih =>
   intro e p h;change c5 _ _=true at h;rw [d7,AF] at h;simp only [i3,e4,AM,AF]
   rcases h with h1 | h2
   . left
     have af:a7 e=AC (a7 e) (a7 []):=by change a7 e=a7 e|||0;simp
     have al:b6 e=AC (b6 e) (b6 []):=by change b6 e=b6 e|||0;simp
     rw [af,al] at h1;rw [af];rw [d9] at h1
     cases hble:AT a2.tt ls
     . simp only [hble,AB,↓reduceIte] at h1
       exact an a2 e rest2 [] (by simpa using p) (i _ _ hble) h1
     . simp only [hble,↓reduceIte] at h1
       exact am a2 e rest2 [] (by simpa using p) h1
   . right;rw [l,r] at h2;rw [l]
     exact ih (a2::e) (by simpa [BD,BC] using p) h2
 intro h;rw [d9] at h
 by_cases h0:AE ls 0=true
 . simp only [h0,↓reduceIte] at h
   exact ad ws [] rfl (Nat.beq_eq.mp h0) h
 . simp only [h0,AB,↓reduceIte] at h
   cases ws with
   | nil=>cases h
   | cons a rest =>
    change AA (motive:=fun _=>Bool)  _ _ (AE a.tt ls)=true at h;rw [d9] at h
    by_cases ah:AE a.tt ls=true
    . simp only [ah,↓reduceIte] at h;rw [d7,AF] at h
      simp only [i3,e4,AM,AF]
      rcases h with h1 | h2
      . left
        exact ac a [] rest [] rfl (AI (Nat.beq_eq.mp ah)) h1
      . right
        have ax:a7 [a]=a.s1:=by change a.s1|||0=a.s1;simp
        have ay:b6 [a]=a.s0:=by change a.s0|||0=a.s0;simp
        have ap:AC 0 a.s1=a7 [a]:=by change 0|||a.s1=a.s1|||0;simp
        rw [← ax,← ay] at h2;rw [ap];exact ai rest [a] rfl h2
    . simp only [ah,AB,↓reduceIte] at h
      exact ae (a::rest) [] rfl h
theorem R2 (ab ad p k sz ls pz:ℕ) (z:ℕ->ℕ->List J->Bool) (ws:List J)
  (b2:(ws.map J.tt).Nodup)
  (t aa:J->J->ℕ->ℕ->ℕ->ℕ->List J->List J->e1->ℕ->Bool)
  (ah:∀ a b e f post,
   ws=e.reverse++a::(f.reverse++b::post) ->
   (j3 ab ad p true k sz ls pz ws a b a.s1 b.s1 (AC (a7 e) (a7 f)) (g9 e f post) post false).any (fun s=>z s.ls s.pz s.ws)=true ->
   i2 ls a.tt b.tt (AD a.tt b.tt)=true /\
   t a b (AC (a7 e) (a7 f)) (a7 post) (AC (b6 e) (b6 f)) (b6 post) e f (e5 post) (AD a.tt b.tt)=true)
  (aw:∀ a b e f post,
   ws=e.reverse++a::(f.reverse++b::post) ->
   (j3 ab ad p true k sz ls pz ws a b a.s1 b.s1 (AC (a7 e) (a7 f)) (g9 e f post) post true).any (fun s=>z s.ls s.pz s.ws)=true ->
   i2 ls a.tt b.tt (AC a.tt b.tt)=true /\
   aa a b (AC (a7 e) (a7 f)) (a7 post) (AC (b6 e) (b6 f)) (b6 post) e f (e5 post) (AC a.tt b.tt)=true) :
  (i3 ab ad p true k sz ls pz ws ws [] 0).any (fun s=>z s.ls s.pz s.ws)=true ->
   B7 ls t aa (e5 ws)=true:=by
 have l:∀ (x:J) (xs:List J),AC (a7 xs) x.s1=a7 (x::xs):=fun x xs=>by
  change a7 xs|||x.s1=x.s1|||a7 xs;exact BH _ _
 have v:∀ (x:J) (xs:List J),AC (b6 xs) x.s0=b6 (x::xs):=fun x xs=>by
  change b6 xs|||x.s0=x.s0|||b6 xs;exact BH _ _
 have j:∀ (e f:List J) (b:J),AC (AC (a7 e) (a7 f)) b.s1=AC (a7 e) (a7 (b::f)):=fun e f b=>by
  change (a7 e|||a7 f)|||b.s1=a7 e|||(b.s1|||a7 f);rw [CG,BH (a7 f) b.s1]
 have q:∀ (e f:List J) (b:J),AC (AC (b6 e) (b6 f)) b.s0=AC (b6 e) (b6 (b::f)):=fun e f b=>by
  change (b6 e|||b6 f)|||b.s0=b6 e|||(b.s0|||b6 f);rw [CG,BH (b6 f) b.s0]
 have i:∀ x y:ℕ,y < x->AT x y=false:=by
  intro x y h;cases hb:AT x y
  . rfl
  . have:=Nat.ble_eq.mp hb;omega
 unfold B7;dsimp only;have ai:∀ a e m f,
   ws=e.reverse++a::(f.reverse++m) ->
   (j6 ab ad p true k sz ls pz ws a a.s1 e m f (AC (a7 e) (a7 f))).any (fun s=>z s.ls s.pz s.ws)=true ->
   P3 t aa a e (e5 m) f (AC (a7 e) (a7 f)) (AC (b6 e) (b6 f))=true:=by
  intro a e m;induction m with
  | nil=>intro _ _ h;cases h
  | cons b post ih =>
   intro f u h;simp only [j6,e4,AM,AF] at h;change c5 (e2 (AD a.tt b.tt) fun tt=>t a b (AC (a7 e) (a7 f)) (a7 post) (AC (b6 e) (b6 f)) (b6 post) e f (e5 post) tt)
    (c5 (e2 (AC a.tt b.tt) fun tt=>aa a b (AC (a7 e) (a7 f)) (a7 post) (AC (b6 e) (b6 f)) (b6 post) e f (e5 post) tt) _)=true
   rw [d7,d7,a6,a6,AF,AF]
   rcases h with (h1 | h2) | h3
   . left;exact (ah a b e f post u h1).2
   . right;left;simpa only [a6] using (aw a b e f post u h2).2
   . right;right;rw [j] at h3;rw [j,q]
     exact ih (b::f) (by simpa [BD,BC] using u) h3
 have bb:∀ a e m f,
   ws=e.reverse++a::(f.reverse++m) ->
   ls≠0->a.tt≠ls->a.tt ≤ ls ->
   (j6 ab ad p true k sz ls pz ws a a.s1 e m f (AC (a7 e) (a7 f))).any (fun s=>z s.ls s.pz s.ws)=true ->
   Ba ls t aa a e (e5 m) f (AC (a7 e) (a7 f)) (AC (b6 e) (b6 f))=true:=by
  intro a e m;induction m with
  | nil=>intro _ _ _ _ _ h;cases h
  | cons b post ih =>
   intro f u n r ag h;simp only [j6,e4,AM,AF] at h;change c5 _ _=true;rw [d7,AF]
   rcases h with (h1 | h2) | h3
   . left
     simp only [d7,a6,d9];have ⟨o,ae⟩:=ah a b e f post u h1;have hpor':=(n4 _ _ _ _).mp o;have al:AD a.tt b.tt ≤ ls:=le_trans (R9 a.tt b.tt) ag
     have ba:b.tt=ls:=by rcases hpor' with h | h | h | h <;> first | exact absurd h n | exact absurd h r | exact h | omega
     simp only [Nat.beq_eq.mpr ba,↓reduceIte,AF,ae,true_or]
   . left
     simp only [d7,a6,d9];have ⟨o,ae⟩:=aw a b e f post u h2
     by_cases aq:AE b.tt ls=true
     . simp only [aq,↓reduceIte,AF,ae,or_true]
     . have ac:b.tt≠ls:=fun he=>aq (Nat.beq_eq.mpr he)
       have hpor':=(n4 _ _ _ _).mp o;have ak:ls < AC a.tt b.tt:=by rcases hpor' with h | h | h | h <;> first | exact absurd h n | exact absurd h r | exact absurd h ac | exact h
       simp only [aq,i _ _ ak,↓reduceIte,AB,ae,]
   . right;rw [j] at h3;rw [j,q]
     exact ih (b::f) (by simpa [BD,BC] using u) n r ag h3
 have bc:∀ a e m f,
   ws=e.reverse++a::(f.reverse++m) ->
   ls≠0->a.tt≠ls ->
   (j6 ab ad p true k sz ls pz ws a a.s1 e m f (AC (a7 e) (a7 f))).any (fun s=>z s.ls s.pz s.ws)=true ->
   Az ls t aa a e (e5 m) f (AC (a7 e) (a7 f)) (AC (b6 e) (b6 f))=true:=by
  intro a e m;induction m with
  | nil=>intro _ _ _ _ h;cases h
  | cons b post ih =>
   intro f u n r h;simp only [j6,e4,AM,AF] at h;change c5 _ (c5 _ _)=true;rw [d7,d7,AF,AF]
   rcases h with (h1 | h2) | h3
   . left
     simp only [a6,d9];have ⟨o,ae⟩:=ah a b e f post u h1
     by_cases aq:AE b.tt ls=true
     . simp only [aq,↓reduceIte,ae,]
     . have ac:b.tt≠ls:=fun he=>aq (Nat.beq_eq.mpr he)
       have hpor':=(n4 _ _ _ _).mp o;have ak:ls < AD a.tt b.tt:=by rcases hpor' with h | h | h | h <;> first | exact absurd h n | exact absurd h r | exact absurd h ac | exact h
       have au:ls < b.tt:=lt_of_lt_of_le ak (By a.tt b.tt);simp only [aq,i _ _ au,i _ _ ak,↓reduceIte,AB,ae,]
   . right;left;simpa only [a6] using (aw a b e f post u h2).2
   . right;right;rw [j] at h3;rw [j,q]
     exact ih (b::f) (by simpa [BD,BC] using u) n r h3
 have az:∀ a e m f,
   ws=e.reverse++a::(f.reverse++m) ->
   ls≠0->a.tt≠ls->a.tt ≤ ls->(∀ b ∈ m,b.tt≠ls) ->
   (j6 ab ad p true k sz ls pz ws a a.s1 e m f (AC (a7 e) (a7 f))).any (fun s=>z s.ls s.pz s.ws)=true ->
   V1 ls aa a e (e5 m) f (AC (a7 e) (a7 f)) (AC (b6 e) (b6 f))=true:=by
  intro a e m;induction m with
  | nil=>intro _ _ _ _ _ _ h;cases h
  | cons b post ih =>
   intro f u n r ag an h;have ac:b.tt≠ls:=an b (by simp)
   simp only [j6,e4,AM,AF] at h;change c5 _ _=true;rw [d7,AF]
   rcases h with (h1 | h2) | h3
   . exfalso
     have hpor':=(n4 _ _ _ _).mp (ah a b e f post u h1).1;have al:AD a.tt b.tt ≤ ls:=le_trans (R9 a.tt b.tt) ag
     rcases hpor' with h | h | h | h <;> first | exact n h | exact r h | exact ac h | omega
   . left
     simp only [a6,d9];have ⟨o,ae⟩:=aw a b e f post u h2;have hpor':=(n4 _ _ _ _).mp o;have ak:ls < AC a.tt b.tt:=by rcases hpor' with h | h | h | h <;> first | exact absurd h n | exact absurd h r | exact absurd h ac | exact h
     simp only [i _ _ ak,↓reduceIte,AB,ae,]
   . right;rw [j] at h3;rw [j,q]
     exact ih (b::f) (by simpa [BD,BC] using u) n r ag (fun x hx=>an x (by simp [hx])) h3
 have b0:∀ a e m f,
   ws=e.reverse++a::(f.reverse++m) ->
   ls≠0->a.tt≠ls->(∀ b ∈ m,b.tt≠ls) ->
   (j6 ab ad p true k sz ls pz ws a a.s1 e m f (AC (a7 e) (a7 f))).any (fun s=>z s.ls s.pz s.ws)=true ->
   V0 ls t aa a e (e5 m) f (AC (a7 e) (a7 f)) (AC (b6 e) (b6 f))=true:=by
  intro a e m;induction m with
  | nil=>intro _ _ _ _ _ h;cases h
  | cons b post ih =>
   intro f u n r an h;have ac:b.tt≠ls:=an b (by simp)
   simp only [j6,e4,AM,AF] at h;change c5 _ (c5 _ _)=true;rw [d7,d7,AF,AF]
   rcases h with (h1 | h2) | h3
   . left
     simp only [a6,d9];have ⟨o,ae⟩:=ah a b e f post u h1;have hpor':=(n4 _ _ _ _).mp o;have ak:ls < AD a.tt b.tt:=by rcases hpor' with h | h | h | h <;> first | exact absurd h n | exact absurd h r | exact absurd h ac | exact h
     have au:ls < b.tt:=lt_of_lt_of_le ak (By a.tt b.tt);simp only [i _ _ au,i _ _ ak,↓reduceIte,AB,ae,]
   . right;left;simpa only [a6] using (aw a b e f post u h2).2
   . right;right;rw [j] at h3;rw [j,q]
     exact ih (b::f) (by simpa [BD,BC] using u) n r (fun x hx=>an x (by simp [hx])) h3
 have aj:∀ m e,
   ws=e.reverse++m ->
   (i3 ab ad p true k sz ls pz ws m e (a7 e)).any (fun s=>z s.ls s.pz s.ws)=true ->
   Oz t aa (e5 m) e (a7 e) (b6 e)=true:=by
  intro m;induction m with
  | nil=>intro _ _ h;cases h
  | cons a rest ih =>
   intro e u h;simp only [i3,e4,AM,AF] at h;change c5 _ _=true;rw [d7,AF]
   rcases h with h1 | h2
   . left
     have ao:a7 e=AC (a7 e) (a7 []):=by change a7 e=a7 e|||0;simp
     have ax:b6 e=AC (b6 e) (b6 []):=by change b6 e=b6 e|||0;simp
     rw [ao] at h1;rw [ao,ax];exact ai a e rest [] (by simpa using u) h1
   . right;rw [l] at h2;rw [l,v]
     exact ih (a::e) (by simpa [BD,BC] using u) h2
 have am:∀ m e,
   ws=e.reverse++m ->
   ls≠0 ->
   (i3 ab ad p true k sz ls pz ws m e (a7 e)).any (fun s=>z s.ls s.pz s.ws)=true ->
   Pa ls t aa (e5 m) e (a7 e) (b6 e)=true:=by
  intro m;induction m with
  | nil=>intro _ _ _ h;cases h
  | cons a rest ih =>
   intro e u n h;simp only [i3,e4,AM,AF] at h;change c5 _ _=true;rw [d7,AF]
   rcases h with h1 | h2
   . left
     have ao:a7 e=AC (a7 e) (a7 []):=by change a7 e=a7 e|||0;simp
     have ax:b6 e=AC (b6 e) (b6 []):=by change b6 e=b6 e|||0;simp
     rw [ao] at h1;rw [ao,ax];rw [d9]
     by_cases ar:AE a.tt ls=true
     . simp only [ar,↓reduceIte]
       exact ai a e rest [] (by simpa using u) h1
     . simp only [ar,AB,↓reduceIte]
       have r:a.tt≠ls:=fun he=>ar (Nat.beq_eq.mpr he)
       cases hble:AT a.tt ls
       . simp only []
         exact bc a e rest [] (by simpa using u) n r h1
       . simp only []
         exact bb a e rest [] (by simpa using u) n r (Nat.ble_eq.mp hble) h1
   . right;rw [l] at h2;rw [l,v]
     exact ih (a::e) (by simpa [BD,BC] using u) n h2
 have av:∀ m e,
   ws=e.reverse++m ->
   ls≠0->(∀ x ∈ m,x.tt≠ls) ->
   (i3 ab ad p true k sz ls pz ws m e (a7 e)).any (fun s=>z s.ls s.pz s.ws)=true ->
   Pb ls t aa (e5 m) e (a7 e) (b6 e)=true:=by
  intro m;induction m with
  | nil=>intro _ _ _ _ h;cases h
  | cons a2 rest2 ih =>
   intro e u n an h;have ap:a2.tt≠ls:=an a2 (by simp)
   have af:∀ x ∈ rest2,x.tt≠ls:=fun x hx=>an x (by simp [hx])
   simp only [i3,e4,AM,AF] at h;change c5 _ _=true;rw [d7,AF]
   rcases h with h1 | h2
   . left
     have ao:a7 e=AC (a7 e) (a7 []):=by change a7 e=a7 e|||0;simp
     have ax:b6 e=AC (b6 e) (b6 []):=by change b6 e=b6 e|||0;simp
     rw [ao] at h1;rw [ao,ax]
     cases hble:AT a2.tt ls
     . simp only []
       exact b0 a2 e rest2 [] (by simpa using u) n ap af h1
     . simp only []
       exact az a2 e rest2 [] (by simpa using u) n ap (Nat.ble_eq.mp hble) af h1
   . right;rw [l] at h2;rw [l,v]
     exact ih (a2::e) (by simpa [BD,BC] using u) n af h2
 intro h;rw [d9]
 by_cases h0:AE ls 0=true
 . simp only [h0,↓reduceIte]
   exact aj ws [] rfl h
 . simp only [h0,AB,↓reduceIte]
   have n:ls≠0:=fun he=>h0 (Nat.beq_eq.mpr he)
   cases ws with
   | nil=>cases h
   | cons a rest =>
    change AA (motive:=fun _=>Bool)  _ _ (AE a.tt ls)=true;rw [d9]
    by_cases ar:AE a.tt ls=true
    . simp only [ar,↓reduceIte];rw [d7,AF]
      simp only [i3,e4,AM,AF] at h
      rcases h with h1 | h2
      . left
        exact ai a [] rest [] rfl h1
      . right
        have bd:a7 [a]=a.s1:=by change a.s1|||0=a.s1;simp
        have be:b6 [a]=a.s0:=by change a.s0|||0=a.s0;simp
        have b1:AC 0 a.s1=a7 [a]:=by change 0|||a.s1=a.s1|||0;simp
        have ay:a.tt ∉ rest.map J.tt:=(List.nodup_cons.mp b2).1;have af:∀ x ∈ rest,x.tt≠ls:=fun x hx he =>
         ay (List.mem_map.mpr ⟨x,hx,he.trans (Nat.beq_eq.mp ar).symm⟩)
        rw [b1] at h2;rw [← bd,← be];exact av rest [a] rfl n af h2
    . simp only [ar,AB,↓reduceIte]
      exact am (a::rest) [] rfl n h
abbrev f6 (guard:ℕ) (isOr:Bool) (a b:J):J :=
 let tt:=if isOr then AC a.tt b.tt else AD a.tt b.tt
 let lo:=if isOr then AC a.lo b.lo else AD a.lo b.lo
 let hi:=if isOr then AC a.hi b.hi else AD a.hi b.hi
 let s1:=BA lo hi
 let s0:=AD lo s1
 let a0:=BA s1 s0
 let xa:=if isOr then AD a.a b.a else AC a.a b.a
 let yb:=if isOr then AC a.b b.b else AD a.b b.b
 let zc:=AC xa yb
 ⟨tt,lo,hi,s0,s1,a0,xa,yb,zc,BA (AV guard 5) zc⟩
noncomputable abbrev z8 (cell m60 guard pz:ℕ) (next:ℕ->ℕ->List J->Bool) (ws:List J) (isOr:Bool) (a b:J) (pre mid post:List J):Bool :=
 e2 (AX pz (if isOr then AC (AD a.b b.nc) (AD b.b a.nc) else AC (AD a.a b.nc) (AD b.a a.nc))) fun pz0 =>
  AA (motive:=fun _=>Bool)  false
   (e2 (if isOr then AC a.lo b.lo else AD a.lo b.lo) fun zlo =>
    e2 (if isOr then AC a.hi b.hi else AD a.hi b.hi) fun zhi =>
    e2 (BA zlo zhi) fun zs1 =>
    e2 (AC (AC (a7 pre) (a7 mid)) (a7 post)) fun other1 =>
    e2 (AC other1 zs1) fun baseZ =>
     let tt:=if isOr then AC a.tt b.tt else AD a.tt b.tt
     c5 (AA (motive:=fun _=>Bool)  false (AA (motive:=fun _=>Bool)  false (e2 (AD zlo zs1) fun zs0=>e2 (BA zs1 zs0) fun za0=>AA (motive:=fun _=>Bool)  (h7 (AV guard 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>e0 mid (f2 (e5 post)) fun m=>e0 pre m fun r=>next tt pz0 (nw::r)) (h8 (AV guard 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>e0 mid (f2 (e5 post)) fun m=>e0 pre m fun r=>next tt pz0 (nw::r)) isOr) (AA (motive:=fun _=>Bool)  (j9 tt ws) (k0 cell tt ws) isOr)) (AE baseZ m60))
     (c5 (AA (motive:=fun _=>Bool)  false (e2 (AX pz0 a.c) fun pza=>AA (motive:=fun _=>Bool)  false (e2 (AD zlo zs1) fun zs0=>e2 (BA zs1 zs0) fun za0=>AA (motive:=fun _=>Bool)  false (AA (motive:=fun _=>Bool)  false (AA (motive:=fun _=>Bool)  false (AA (motive:=fun _=>Bool)  (h7 (AV guard 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>e0 mid (f2 (e5 post)) fun m=>e0 pre m fun r=>next tt pza (nw::a::r)) (h8 (AV guard 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>e0 mid (f2 (e5 post)) fun m=>e0 pre m fun r=>next tt pza (nw::a::r)) isOr) (AA (motive:=fun _=>Bool)  (j9 tt ws) (k0 cell tt ws) isOr)) (D0 m60 zs0 zs1 za0 a pre mid (e5 post))) (x1 m60 other1 zs0 za0 a.s0 a.a0)) (AE (AD pza guard) guard)) (AE (AC baseZ a.s1) m60))
     (c5 (AA (motive:=fun _=>Bool)  false (e2 (AX pz0 b.c) fun pzb=>AA (motive:=fun _=>Bool)  false (e2 (AD zlo zs1) fun zs0=>e2 (BA zs1 zs0) fun za0=>AA (motive:=fun _=>Bool)  false (AA (motive:=fun _=>Bool)  false (AA (motive:=fun _=>Bool)  false (AA (motive:=fun _=>Bool)  (h7 (AV guard 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>e0 mid (f2 (e5 post)) fun m=>e0 pre m fun r=>next tt pzb (nw::b::r)) (h8 (AV guard 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>e0 mid (f2 (e5 post)) fun m=>e0 pre m fun r=>next tt pzb (nw::b::r)) isOr) (AA (motive:=fun _=>Bool)  (j9 tt ws) (k0 cell tt ws) isOr)) (D0 m60 zs0 zs1 za0 b pre mid (e5 post))) (x1 m60 other1 zs0 za0 b.s0 b.a0)) (AE (AD pzb guard) guard)) (AE (AC baseZ b.s1) m60))
      (AA (motive:=fun _=>Bool)  false (e2 (AD zlo zs1) fun zs0=>AA (motive:=fun _=>Bool)  false (e2 (AX (AX pz0 a.c) b.c) fun pzab=>AA (motive:=fun _=>Bool)  false (AA (motive:=fun _=>Bool)  false (e2 (BA zs1 zs0) fun za0=>AA (motive:=fun _=>Bool)  (h7 (AV guard 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>e0 mid (f2 (e5 post)) fun m=>e0 pre m fun r=>next tt pzab (nw::a::b::r)) (h8 (AV guard 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>e0 mid (f2 (e5 post)) fun m=>e0 pre m fun r=>next tt pzab (nw::a::b::r)) isOr) (AA (motive:=fun _=>Bool)  (j9 tt ws) (k0 cell tt ws) isOr)) (AE (AD pzab guard) guard)) (AE (AC (b6 ws) zs0) m60)) (AE (AC (b6 ws) zs1) m60)))))
   (AE (AD pz0 guard) guard)
noncomputable abbrev z7 (cell m60 guard pz:ℕ) (next:ℕ->ℕ->List J->Bool) (ws:List J) (isOr:Bool) (a b:J) (pre mid post:List J):Bool :=
 e2 (AX pz (if isOr then AC (AD a.b b.nc) (AD b.b a.nc) else AC (AD a.a b.nc) (AD b.a a.nc))) fun pz0 =>
  AA (motive:=fun _=>Bool)  false
   (e2 (if isOr then AC a.lo b.lo else AD a.lo b.lo) fun zlo =>
    e2 (if isOr then AC a.hi b.hi else AD a.hi b.hi) fun zhi =>
    e2 (BA zlo zhi) fun zs1 =>
    e2 (AD zlo zs1) fun zs0 =>
    e2 (AC (AC (AC (b6 pre) (b6 mid)) (b6 post)) zs0) fun base0 =>
     let tt:=if isOr then AC a.tt b.tt else AD a.tt b.tt
     c5 (e2 (AC (AC (a7 pre) (a7 mid)) (a7 post)) fun other1=>AA (motive:=fun _=>Bool)  false (e2 (BA zs1 zs0) fun za0=>AA (motive:=fun _=>Bool)  false (AA (motive:=fun _=>Bool)  false (AA (motive:=fun _=>Bool)  false (AA (motive:=fun _=>Bool)  (h7 (AV guard 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>e0 mid (f2 (e5 post)) fun m=>e0 pre m fun r=>next tt pz0 (nw::r)) (h8 (AV guard 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>e0 mid (f2 (e5 post)) fun m=>e0 pre m fun r=>next tt pz0 (nw::r)) isOr) (AA (motive:=fun _=>Bool)  (j9 tt ws) (k0 cell tt ws) isOr)) (J0 m60 zs0 zs1 za0 pre mid (e5 post))) (c5 (AE (AC other1 zs0) m60) (AE (AC other1 za0) m60))) (AE (AC other1 zs1) m60))
     (c5 (AA (motive:=fun _=>Bool)  false (e2 (AX pz0 a.c) fun pza=>AA (motive:=fun _=>Bool)  false (AA (motive:=fun _=>Bool)  false (e2 (BA zs1 zs0) fun za0=>AA (motive:=fun _=>Bool)  (h7 (AV guard 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>e0 mid (f2 (e5 post)) fun m=>e0 pre m fun r=>next tt pza (nw::a::r)) (h8 (AV guard 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>e0 mid (f2 (e5 post)) fun m=>e0 pre m fun r=>next tt pza (nw::a::r)) isOr) (AA (motive:=fun _=>Bool)  (j9 tt ws) (k0 cell tt ws) isOr)) (AE (AD pza guard) guard)) (AE (AC base0 a.s0) m60))
      (AA (motive:=fun _=>Bool)  false (e2 (AX pz0 b.c) fun pzb=>AA (motive:=fun _=>Bool)  false (AA (motive:=fun _=>Bool)  false (e2 (BA zs1 zs0) fun za0=>AA (motive:=fun _=>Bool)  (h7 (AV guard 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>e0 mid (f2 (e5 post)) fun m=>e0 pre m fun r=>next tt pzb (nw::b::r)) (h8 (AV guard 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>e0 mid (f2 (e5 post)) fun m=>e0 pre m fun r=>next tt pzb (nw::b::r)) isOr) (AA (motive:=fun _=>Bool)  (j9 tt ws) (k0 cell tt ws) isOr)) (AE (AD pzb guard) guard)) (AE (AC base0 b.s0) m60))))
   (AE (AD pz0 guard) guard)
noncomputable abbrev z9 (cell m60 guard maxNext sz pz:ℕ) (next:ℕ->ℕ->List J->Bool) (ws:List J) (isOr:Bool) (a b:J) (pre mid post:List J):Bool :=
 e2 (AX pz (if isOr then AC (AD a.b b.nc) (AD b.b a.nc) else AC (AD a.a b.nc) (AD b.a a.nc))) fun pz0 =>
  AA (motive:=fun _=>Bool)  false
   (e2 (if isOr then AC a.lo b.lo else AD a.lo b.lo) fun zlo =>
    e2 (if isOr then AC a.hi b.hi else AD a.hi b.hi) fun zhi =>
    e2 (BA zlo zhi) fun zs1 =>
    e2 (AC (AC (AC (a7 pre) (a7 mid)) (a7 post)) zs1) fun baseZ =>
     let tt:=if isOr then AC a.tt b.tt else AD a.tt b.tt
     let mkC (k:J->List J->Bool):Bool :=
      AA (motive:=fun _=>Bool)  false (e2 (AD zlo zs1) fun zs0=>e2 (BA zs1 zs0) fun za0=>AA (motive:=fun _=>Bool)  (h7 (AV guard 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>e0 mid (f2 (e5 post)) fun m=>e0 pre m fun r=>k nw r) (h8 (AV guard 5) tt zlo zhi zs0 zs1 za0 a b fun nw=>e0 mid (f2 (e5 post)) fun m=>e0 pre m fun r=>k nw r) isOr) (AA (motive:=fun _=>Bool)  (j9 tt ws) (k0 cell tt ws) isOr)
     c5 (AA (motive:=fun _=>Bool)  false (mkC fun nw r=>next tt pz0 (nw::r)) (AE baseZ m60))
     (c5 (AA (motive:=fun _=>Bool)  false (e2 (AX pz0 a.c) fun pza=>AA (motive:=fun _=>Bool)  false (mkC fun nw r=>next tt pza (nw::a::r)) (AE (AD pza guard) guard)) (AE (AC baseZ a.s1) m60))
     (c5 (AA (motive:=fun _=>Bool)  false (e2 (AX pz0 b.c) fun pzb=>AA (motive:=fun _=>Bool)  false (mkC fun nw r=>next tt pzb (nw::b::r)) (AE (AD pzb guard) guard)) (AE (AC baseZ b.s1) m60))
      (e2 (AX (AX pz0 a.c) b.c) fun pzab=>AA (motive:=fun _=>Bool)  false (mkC fun nw r=>AA (motive:=fun _=>Bool)  (next tt pzab (nw::a::b::r)) (AA (motive:=fun _=>Bool)  false (next tt pzab (nw::a::b::r)) (t1 m60 (nw::a::b::r))) (AE (AG (AG sz)) maxNext)) (AE (AD pzab guard) guard)))))
   (AE (AD pz0 guard) guard)
theorem aW (o p f e sz ls pz:ℕ) (m:ℕ->ℕ->List J->Bool) (ws:List J)
  (af:AG sz=e) :
  H1 o p f (AV f 5) (b6 ws) ls pz m ws (e5 ws)=true ->
   (i3 o p f true e sz ls pz ws ws [] 0).any (fun s=>m s.ls s.pz s.ws)=true:=by
 have z:AT (AX sz 1) e=true:=Nat.ble_eq.mpr (by change sz - 1 ≤ e;omega)
 have y:AT sz e=true:=Nat.ble_eq.mpr (by omega)
 have x:AT (AG sz) e=true:=Nat.ble_eq.mpr (by omega)
 have ab:AE sz e=false:=by cases h:AE sz e with | false=>rfl | true=>have:=Nat.beq_eq.mp h;omega
 have aa:AE (AG sz) e=true:=Nat.beq_eq.mpr af;have a2:AE (AG (AG sz)) e=false:=by cases h:AE (AG (AG sz)) e with | false=>rfl | true=>have:=Nat.beq_eq.mp h;omega
 have q:∀ (n:Bool) a b j k i,
   ws=j.reverse++a::(k.reverse++b::i) ->
   i2 ls a.tt b.tt (if n then AC a.tt b.tt else AD a.tt b.tt)=true ->
   z8 o p f pz m ws n a b j k i=true ->
   (j3 o p f true e sz ls pz ws a b a.s1 b.s1 (AC (a7 j) (a7 k)) (g9 j k i) i n).any (fun s=>m s.ls s.pz s.ws)=true:=by
  intro n a b j k i t l h
  cases n <;> (
   simp only [z8,AB,↓reduceIte] at l h;rw [a6] at h;obtain ⟨ag,h⟩:=g1 h;rw [a6,a6,a6,a6,a6,d7,d7,d7,AF,AF,AF] at h;unfold j3
   simp only [AB,↓reduceIte,l,ag,AN,z,y,x,ab,aa,a2,
    AZ,CC,CQ,BX,CW,
    k9,]
   rcases h with h1 | h2 | h3 | h4
   . obtain ⟨hb,h1⟩:=g1 h1;obtain ⟨hf,h1⟩:=g1 h1
     simp only [k9] at hb;rw [a6,a6] at h1
     delta h7 h8 at h1
     simp only [j8,i9] at h1;simp only [hf,AN,AB,↓reduceIte,AM,k6,k7,AF];left;left;left;exact Bool.and_eq_true_iff.mpr ⟨hb,h1⟩
   . obtain ⟨hb,h2⟩:=g1 h2;simp only [k9] at hb;rw [a6] at h2
     obtain ⟨ae,h2⟩:=g1 h2;rw [a6,a6] at h2;obtain ⟨u,h2⟩:=g1 h2;simp only [k9] at u;obtain ⟨r,h2⟩:=g1 h2;obtain ⟨hf,h2⟩:=g1 h2
     delta h7 h8 at h2;simp only [j8,i9] at h2
     simp only [hf,AN,AB,↓reduceIte,AM,k6,k7,AF]
     first
     | (have hd:=y8 p (f6 f false a b) a j k (e5 i);simp only [f6,AB,↓reduceIte,i9] at hd;rw [hd] at r)
     | (have hd:=y8 p (f6 f true a b) a j k (e5 i);simp only [f6,↓reduceIte,i9] at hd;rw [hd] at r)
     left;left;right;exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨ae,hb⟩,u⟩,Bool.and_eq_true_iff.mpr ⟨r,h2⟩⟩
   . obtain ⟨hb,h3⟩:=g1 h3;simp only [k9] at hb;rw [a6] at h3
     obtain ⟨ad,h3⟩:=g1 h3;rw [a6,a6] at h3;obtain ⟨u,h3⟩:=g1 h3;simp only [k9] at u;obtain ⟨r,h3⟩:=g1 h3;obtain ⟨hf,h3⟩:=g1 h3
     delta h7 h8 at h3;simp only [j8,i9] at h3
     simp only [hf,AN,AB,↓reduceIte,AM,k6,k7,AF]
     first
     | (have hd:=y8 p (f6 f false a b) b j k (e5 i);simp only [f6,AB,↓reduceIte,i9] at hd;rw [hd] at r)
     | (have hd:=y8 p (f6 f true a b) b j k (e5 i);simp only [f6,↓reduceIte,i9] at hd;rw [hd] at r)
     left;right;exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨ad,hb⟩,u⟩,Bool.and_eq_true_iff.mpr ⟨r,h3⟩⟩
   . obtain ⟨_,h4⟩:=g1 h4;rw [a6] at h4
     obtain ⟨ac,h4⟩:=g1 h4;rw [a6] at h4;obtain ⟨v,h4⟩:=g1 h4;obtain ⟨hf,h4⟩:=g1 h4;rw [a6] at h4;delta h7 h8 at h4;simp only [j8,i9] at h4
     simp only [hf,AN,AB,↓reduceIte,AM,k6,k7,AF]
     first
     | (have hc:=(I3 (f6 f false a b) a b j k i).symm;simp only [f6,AB,↓reduceIte] at hc;rw [← t] at hc;rw [hc] at ac)
     | (have hc:=(I3 (f6 f true a b) a b j k i).symm;simp only [f6,↓reduceIte] at hc;rw [← t] at hc;rw [hc] at ac)
     right;exact Bool.and_eq_true_iff.mpr ⟨v,Bool.and_eq_true_iff.mpr ⟨ac,h4⟩⟩)
 unfold H1;exact S6 o p f e sz ls pz m ws _ _
  (fun a b j k i t l h=>q false a b j k i t l (by simpa only [z8,a6,AB,↓reduceIte] using h))
  (fun a b j k i t l h=>q true a b j k i t l (by simpa only [z8,a6,↓reduceIte] using h))
theorem aV (o q f e ls pz:ℕ) (m:ℕ->ℕ->List J->Bool) (ws:List J) :
  H0 o q f (AV f 5) ls pz m ws (e5 ws)=true ->
   (i3 o q f true e e ls pz ws ws [] 0).any (fun s=>m s.ls s.pz s.ws)=true:=by
 have v:AT (AX e 1) e=true:=Nat.ble_eq.mpr (by change e - 1 ≤ e;omega)
 have u:AT e e=true:=Nat.ble_eq.mpr (le_refl _);have t:AT (AG e) e=false:=by cases h:AT (AG e) e with | false=>rfl | true=>have:=Nat.ble_eq.mp h;omega
 have y:AE e e=true:=Nat.beq_eq.mpr rfl;have x:AE (AG e) e=false:=by cases h:AE (AG e) e with | false=>rfl | true=>have:=Nat.beq_eq.mp h;omega
 have p:∀ (n:Bool) a b j k i,
   ws=j.reverse++a::(k.reverse++b::i) ->
   i2 ls a.tt b.tt (if n then AC a.tt b.tt else AD a.tt b.tt)=true ->
   z7 o q f pz m ws n a b j k i=true ->
   (j3 o q f true e e ls pz ws a b a.s1 b.s1 (AC (a7 j) (a7 k)) (g9 j k i) i n).any (fun s=>m s.ls s.pz s.ws)=true:=by
  intro n a b j k i _ l h
  cases n <;> (
   simp only [z7,AB,↓reduceIte] at l h;rw [a6] at h;obtain ⟨ac,h⟩:=g1 h;rw [a6,a6,a6,a6,a6,d7,d7,AF,AF] at h;unfold j3;simp only [AB,↓reduceIte,l,ac,AN,v,u,t,y,x,
    AZ,CC,CP,CQ,BX,CW,
    k9,]
   rcases h with h1 | h2 | h3
   . rw [a6] at h1;obtain ⟨hb,h1⟩:=g1 h1;simp only [k9] at hb;rw [a6] at h1
     obtain ⟨z,h1⟩:=g1 h1;simp only [k9] at z;obtain ⟨a2,h1⟩:=g1 h1;obtain ⟨hf,h1⟩:=g1 h1
     delta h7 h8 at h1;simp only [j8,i9] at h1
     simp only [hf,AN,AB,↓reduceIte,AM,BJ,k6,k7,AF,DD]
     first
     | (have hd:=I6 q (f6 f false a b) j k (e5 i);simp only [f6,AB,↓reduceIte,i9] at hd;rw [hd] at a2)
     | (have hd:=I6 q (f6 f true a b) j k (e5 i);simp only [f6,↓reduceIte,i9] at hd;rw [hd] at a2)
     rw [d7] at z;left;left;exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨hb,z⟩,Bool.and_eq_true_iff.mpr ⟨a2,h1⟩⟩
   . obtain ⟨r,h2⟩:=g1 h2;rw [a6] at h2
     obtain ⟨ab,h2⟩:=g1 h2;obtain ⟨hf,h2⟩:=g1 h2;rw [a6] at h2;delta h7 h8 at h2;simp only [j8,i9] at h2
     simp only [hf,AN,AB,↓reduceIte,AM,BJ,k6,k7,AF,DD]
     first
     | (have hc:=(z3 (f6 f false a b) a j k i).symm;simp only [f6,AB,↓reduceIte] at hc;rw [hc] at r)
     | (have hc:=(z3 (f6 f true a b) a j k i).symm;simp only [f6,↓reduceIte] at hc;rw [hc] at r)
     left;right;exact Bool.and_eq_true_iff.mpr ⟨ab,Bool.and_eq_true_iff.mpr ⟨r,h2⟩⟩
   . obtain ⟨r,h3⟩:=g1 h3;rw [a6] at h3
     obtain ⟨aa,h3⟩:=g1 h3;obtain ⟨hf,h3⟩:=g1 h3;rw [a6] at h3;delta h7 h8 at h3;simp only [j8,i9] at h3
     simp only [hf,AN,AB,↓reduceIte,AM,BJ,k6,k7,AF,DD]
     first
     | (have hc:=(z3 (f6 f false a b) b j k i).symm;simp only [f6,AB,↓reduceIte] at hc;rw [hc] at r)
     | (have hc:=(z3 (f6 f true a b) b j k i).symm;simp only [f6,↓reduceIte] at hc;rw [hc] at r)
     right;exact Bool.and_eq_true_iff.mpr ⟨aa,Bool.and_eq_true_iff.mpr ⟨r,h3⟩⟩)
 unfold H0;exact S6 o q f e e ls pz m ws _ _
  (fun a b j k i hws l h=>p false a b j k i hws l (by simpa only [z7,a6,AB,↓reduceIte] using h))
  (fun a b j k i hws l h=>p true a b j k i hws l (by simpa only [z7,a6,↓reduceIte] using h))
theorem aX (m q f e sz ls pz:ℕ) (k:ℕ->ℕ->List J->Bool) (ws:List J)
  (hsz:AG sz < e) :
  H2 m q f (AV f 5) ls pz (AE (AG (AG sz)) e) k ws (e5 ws)=true ->
   (i3 m q f true e sz ls pz ws ws [] 0).any (fun s=>k s.ls s.pz s.ws)=true:=by
 have v:AT (AX sz 1) e=true:=Nat.ble_eq.mpr (by change sz - 1 ≤ e;omega)
 have u:AT sz e=true:=Nat.ble_eq.mpr (by omega)
 have t:AT (AG sz) e=true:=Nat.ble_eq.mpr (by omega)
 have y:AE sz e=false:=by cases h:AE sz e with | false=>rfl | true=>have:=Nat.beq_eq.mp h;omega
 have x:AE (AG sz) e=false:=by cases h:AE (AG sz) e with | false=>rfl | true=>have:=Nat.beq_eq.mp h;omega
 have p:∀ (l:Bool) a b n o i,
   ws=n.reverse++a::(o.reverse++b::i) ->
   i2 ls a.tt b.tt (if l then AC a.tt b.tt else AD a.tt b.tt)=true ->
   z9 m q f e sz pz k ws l a b n o i=true ->
   (j3 m q f true e sz ls pz ws a b a.s1 b.s1 (AC (a7 n) (a7 o)) (g9 n o i) i l).any (fun s=>k s.ls s.pz s.ws)=true:=by
  intro l a b n o i _ j h
  cases l <;> (
   simp only [z9,AB,↓reduceIte] at j h;rw [a6] at h;obtain ⟨aa,h⟩:=g1 h;rw [a6,a6,a6,a6,d7,d7,d7,AF,AF,AF] at h;unfold j3
   simp only [AB,↓reduceIte,j,aa,AN,v,u,t,y,x,
    AZ,CC,CQ,BX,CW,
    k9,]
   rcases h with h1 | h2 | h3 | h4
   . obtain ⟨hb,h1⟩:=g1 h1;obtain ⟨hf,h1⟩:=g1 h1
     simp only [k9] at hb;rw [a6,a6] at h1;delta h7 h8 at h1;simp only [j8,i9] at h1;simp only [hf,AN,AB,↓reduceIte,AM,k6,k7,AF]
     left;left;left;exact Bool.and_eq_true_iff.mpr ⟨hb,h1⟩
   . obtain ⟨hb,h2⟩:=g1 h2;simp only [k9] at hb;rw [a6] at h2;obtain ⟨a2,h2⟩:=g1 h2;obtain ⟨hf,h2⟩:=g1 h2
     rw [a6,a6] at h2;delta h7 h8 at h2;simp only [j8,i9] at h2;simp only [hf,AN,AB,↓reduceIte,AM,k6,k7,AF]
     left;left;right;exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨a2,hb⟩,h2⟩
   . obtain ⟨hb,h3⟩:=g1 h3;simp only [k9] at hb;rw [a6] at h3;obtain ⟨z,h3⟩:=g1 h3;obtain ⟨hf,h3⟩:=g1 h3
     rw [a6,a6] at h3;delta h7 h8 at h3;simp only [j8,i9] at h3;simp only [hf,AN,AB,↓reduceIte,AM,k6,k7,AF]
     left;right;exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨z,hb⟩,h3⟩
   . rw [a6] at h4;obtain ⟨r,h4⟩:=g1 h4;obtain ⟨hf,h4⟩:=g1 h4
     rw [a6,a6] at h4;delta h7 h8 at h4;simp only [j8,i9] at h4;simp only [hf,AN,AB,↓reduceIte,AM,k6,k7,AF];right;rw [AW];refine ⟨r,?_⟩
     cases hc:AE (AG (AG sz)) e
     . simp only [hc,AB,↓reduceIte] at h4 ⊢;exact h4
     . simp only [hc,↓reduceIte] at h4 ⊢;obtain ⟨ab,h4⟩:=g1 h4;exact Bool.and_eq_true_iff.mpr ⟨ab,h4⟩)
 unfold H2;exact S6 m q f e sz ls pz k ws _ _
  (fun a b n o i hws j h=>p false a b n o i hws j (by simpa only [z9,a6,AB,↓reduceIte] using h))
  (fun a b n o i hws j h=>p true a b n o i hws j (by simpa only [z9,a6,↓reduceIte] using h))
theorem aK (i target k j f k2:ℕ) (p:Bool×h9) :
  j1 i target k j f (AG (AG (AG k2))) p.1 p.2.ls p.2.pz p.2.ws=true ->
   (v4 target p.2.ws||(t4 i j f (AG (AG k2)) p).any
    (fun q=>j1 i target k j f (AG (AG k2)) q.1 q.2.ls q.2.pz q.2.ws))=true:=by
 cases hnb:p.1
 . unfold j1 t4
   simp only [hnb,AB,↓reduceIte,AZ,CQ,I8];unfold J9;simp only [d7,K2,m3,AF];intro h
   rcases h with hg | e
   . exact AL hg
   . right
     obtain ⟨m,e⟩:=g1 e;obtain ⟨l,e⟩:=g1 e;simp only [l,↓reduceIte,DL,CS]
     cases hsz:AE (g3 p.2.ws) (AG (AG (AG (AG k2))))
     . rw [hsz] at e
       have s:g3 p.2.ws ≤ AG (AG (AG k2)):=by
        have h1:=Nat.ble_eq.mp m;have hne:g3 p.2.ws≠AG (AG (AG (AG k2))):=fun he=>by
         rw [Nat.beq_eq.mpr he] at hsz;cases hsz
        omega
       rw [Ci i j f (AG (AG (AG k2))) (g3 p.2.ws) p.2.ls p.2.pz _ p.2.ws s] at e;exact e
     . rw [hsz] at e
       rw [Nat.beq_eq.mp hsz];rw [I9 i j f (AG (AG (AG k2))) p.2.ls p.2.pz _ p.2.ws] at e;exact e
 . unfold j1 t4
   simp only [hnb,↓reduceIte,AN,BX,I8];unfold K3;simp only [d7,K2,Cz,m3,AF];intro h
   rcases h with hg | e
   . exact AL hg
   . right
     obtain ⟨m,e⟩:=g1 e;have hle_all:g3 p.2.ws ≤ AG (AG (AG (AG k2))):=Nat.ble_eq.mp m
     cases hszT:AE (g3 p.2.ws) (AG (AG (AG (AG k2))))
     . rw [hszT] at e
       simp only [↓reduceIte,AB,AM,DL,CS,AF];have hneT:g3 p.2.ws≠AG (AG (AG (AG k2))):=fun he=>by
        rw [Nat.beq_eq.mpr he] at hszT;cases hszT
       cases hsz0:AE (g3 p.2.ws) (AG (AG (AG k2)))
       . rw [hsz0] at e
         have hne0:g3 p.2.ws≠AG (AG (AG k2)):=fun he=>by
          rw [Nat.beq_eq.mpr he] at hsz0;cases hsz0
         cases hsz1:AE (AG (g3 p.2.ws)) (AG (AG (AG k2)))
         . rw [hsz1] at e
           rw [AF] at e;have hne1:AG (g3 p.2.ws)≠AG (AG (AG k2)):=fun he=>by
            rw [Nat.beq_eq.mpr he] at hsz1;cases hsz1
           have r:AG (g3 p.2.ws) < AG (AG (AG k2)):=by omega
           rcases e with hb | hu
           . left;exact aX i j f (AG (AG (AG k2))) (g3 p.2.ws) p.2.ls p.2.pz _ p.2.ws r hb
           . right;exact S7 i j f (c0 false p.2.ws) (AG (AG (AG k2))) (g3 p.2.ws) p.2.ls p.2.pz true _ p.2.ws (by omega) (Nat.ble_eq.mpr (by omega)).symm p.2.ws [] hu
         . rw [hsz1] at e
           rw [AF] at e;have n:AG (g3 p.2.ws)=AG (AG (AG k2)):=Nat.beq_eq.mp hsz1
           rcases e with hb | hu
           . left;exact aW i j f (AG (AG (AG k2))) (g3 p.2.ws) p.2.ls p.2.pz _ p.2.ws n (by simpa [m3] using hb)
           . right;exact S7 i j f (c0 false p.2.ws) (AG (AG (AG k2))) (g3 p.2.ws) p.2.ls p.2.pz true _ p.2.ws (by omega) (Nat.ble_eq.mpr (by omega)).symm p.2.ws [] hu
       . rw [hsz0] at e
         rw [AF] at e;have o:g3 p.2.ws=AG (AG (AG k2)):=Nat.beq_eq.mp hsz0
         rcases e with hb | hu
         . left;rw [o];exact aV i j f (AG (AG (AG k2))) p.2.ls p.2.pz _ p.2.ws hb
         . right
           have t:false=AT (AG (g3 p.2.ws)) (AG (AG (AG k2))):=by
            cases hb2:AT (AG (g3 p.2.ws)) (AG (AG (AG k2))) with
            | false=>rfl
            | true=>have:=Nat.ble_eq.mp hb2;omega
           exact S7 i j f (c0 false p.2.ws) (AG (AG (AG k2))) (g3 p.2.ws) p.2.ls p.2.pz false _ p.2.ws (by omega) t p.2.ws [] hu
     . rw [hszT] at e
       obtain ⟨l,e⟩:=g1 e;simp only [l,↓reduceIte,DL,CS];rw [Nat.beq_eq.mp hszT];rw [I9 i j f (AG (AG (AG k2))) p.2.ls p.2.pz _ p.2.ws] at e;exact e
theorem Q8 (i target f l e k2:ℕ) (ps:List (Bool×h9))
  (k:ps.all (fun p=>!v4 target p.2.ws)=true)
  (j:(ps.flatMap (t4 i l e (AG (AG k2)))).all
   (fun q=>!j1 i target f l e (AG (AG k2)) q.1 q.2.ls q.2.pz q.2.ws)=true) :
  ps.all (fun p=>!j1 i target f l e (AG (AG (AG k2))) p.1 p.2.ls p.2.pz p.2.ws)=true:=by
 rw [CR] at k j ⊢;intro p hp;have hg:v4 target p.2.ws=false:=by simpa using k p hp
 rw [BL]
 cases h:j1 i target f l e (AG (AG (AG k2))) p.1 p.2.ls p.2.pz p.2.ws
 . rfl
 . exfalso
   have m:=aK i target f l e k2 p h;rw [hg,BX,BK] at m;obtain ⟨q,hq,n⟩:=m;have hm:q ∈ ps.flatMap (t4 i l e (AG (AG k2))):=List.mem_flatMap.mpr ⟨p,hp,hq⟩
   have:=j q hm
   simp [n] at this
theorem R0 (h target f k e k2:ℕ) (rs:List h9)
  (j:rs.all (fun s=>!v4 target s.ws)=true)
  (i:(rs.flatMap (fun s=>t4 h k e (AG (AG k2)) (true,s))).all
   (fun q=>!j1 h target f k e (AG (AG k2)) q.1 q.2.ls q.2.pz q.2.ws)=true) :
  rs.all (fun s=>!j1 h target f k e (AG (AG (AG k2))) true s.ls s.pz s.ws)=true:=by
 have h1:=Q8 h target f k e k2 (rs.map (fun s=>(true,s)))
  (by simpa [List.all_map,FJ] using j)
  (by simpa [List.flatMap_map,FJ] using i)
 simpa [List.all_map,FJ] using h1
def f1 (ws:List J):ℕ :=
 CJ (motive:=fun _=>ℕ) 0 (fun x _ ih=>FR x.c ih) ws
def x0 (h e f k:ℕ) (l:List J):Bool :=
 !l.isEmpty&&AT l.length (k+1) &&
 AE (AD (AX f (f1 l)) e) e &&
 AE (c0 (!AE l.length (k+1)) l) h &&
 (if AE l.length k then t1 h l else true)
end FastEval
section Soundness
def G7 (x L:ℕ) (P:ℕ->Prop):Prop :=
 x < 64^L/\∀ l < L,b9 x l ≤ 1/\(b9 x l=1->P l)
structure d6 (M:ℕ) (pairs:List (ℕ×ℕ)) (lanes:List (ℕ×ℕ)) (w:J):Prop where
 sub:w.tt&&&M=w.tt
 hlo:w.lo=t7 pairs w.tt
 hhi:w.hi=t6 pairs w.tt
 hs1:w.s1=w.lo^^^w.hi
 hs0:w.s0=w.lo&&&w.s1
 ha0:w.a0=w.s1^^^w.s0
 ha:G7 w.a lanes.length (fun l=>w.tt&&&(lanes.getD l (0,0)).1=0)
 hb:G7 w.b lanes.length (fun l=>w.tt&&&(lanes.getD l (0,0)).1=(lanes.getD l (0,0)).1)
 hc:w.c=w.a|||w.b
 hnc:w.nc=m7 lanes.length^^^w.c
lemma r4 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:J}
  (hw:d6 M pairs lanes w) :
  G7 w.c lanes.length (fun l=>f3 (lanes.getD l (0,0)).1 w.tt=true):=by
 refine ⟨hw.hc ▸ u5 hw.ha.1 hw.hb.1,fun l hl=>?_⟩;rw [hw.hc,r7];have ⟨i,h⟩:=hw.ha.2 l hl;have ⟨f,e⟩:=hw.hb.2 l hl;obtain ⟨h1,h2⟩:=T9 i f;refine ⟨h1,fun he=>(v2 _ _).mpr ?_⟩
 rcases h2 he with ha | hb
 . exact AL (h ha)
 . exact AI (e hb)
lemma m1 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:J}
  (hw:d6 M pairs lanes w) (r:ℕ) :
  w.s0.testBit r=if h:r < pairs.length then (w.tt.testBit pairs[r].1&&!w.tt.testBit pairs[r].2) else false:=by
 rw [hw.hs0,hw.hs1,hw.hlo,hw.hhi,AK,BB,r6,r5];split_ifs with hr
 . cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
 . rfl
lemma m2 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:J}
  (hw:d6 M pairs lanes w) (r:ℕ) :
  w.s1.testBit r=if h:r < pairs.length then (w.tt.testBit pairs[r].1 != w.tt.testBit pairs[r].2) else false:=by
 rw [hw.hs1,hw.hlo,hw.hhi,BB,r6,r5];split_ifs with hr
 . cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
 . rfl
lemma v9 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:J}
  (hw:d6 M pairs lanes w) (r:ℕ) :
  w.a0.testBit r=if h:r < pairs.length then (!w.tt.testBit pairs[r].1&&w.tt.testBit pairs[r].2) else false:=by
 rw [hw.ha0,hw.hs0,hw.hs1,hw.hlo,hw.hhi,BB,AK,BB,r6,r5];split_ifs with hr
 . cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
 . rfl
lemma Zk {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:J}
  (hw:d6 M pairs lanes w):w.s0|||w.a0=w.s1:=by
 rw [hw.ha0,hw.hs0];apply AH;intro r;simp only [AQ,BB,AK]
 cases w.lo.testBit r <;> cases w.s1.testBit r <;> rfl
lemma bU {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {a b:J}
  (ha:d6 M pairs lanes a) (hb:d6 M pairs lanes b) :
  let tt:=a.tt&&&b.tt
  let lo:=a.lo&&&b.lo
  let hi:=a.hi&&&b.hi
  let s1:=lo^^^hi
  let s0:=lo&&&s1
  let a0:=s1^^^s0
  let xa:=a.a|||b.a
  let xb:=a.b&&&b.b
  let xc:=xa|||xb
  d6 M pairs lanes ⟨tt,lo,hi,s0,s1,a0,xa,xb,xc,m7 lanes.length^^^xc⟩:=by
 refine ⟨?_,?_,?_,rfl,rfl,rfl,?_,?_,rfl,rfl⟩
 . rw [u0,ha.sub,hb.sub]
 . rw [ha.hlo,hb.hlo,bP]
 . rw [ha.hhi,hb.hhi,bF]
 . refine ⟨u5 ha.ha.1 hb.ha.1,fun l hl=>?_⟩
   rw [r7];have ⟨u1,uP⟩:=ha.ha.2 l hl;have ⟨v1,vP⟩:=hb.ha.2 l hl;obtain ⟨h1,h2⟩:=T9 u1 v1;refine ⟨h1,fun he=>?_⟩;dsimp only;rw [u0]
   rcases h2 he with h | h
   . rw [uP h,Nat.zero_and]
   . rw [vP h,FM]
 . refine ⟨v0 ha.hb.1,fun l hl=>?_⟩
   rw [w3];have ⟨u1,uP⟩:=ha.hb.2 l hl;have ⟨v1,vP⟩:=hb.hb.2 l hl;obtain ⟨h1,h2⟩:=K0 u1 v1;refine ⟨h1,fun he=>?_⟩;dsimp only;rw [u0,uP (h2 he).1,vP (h2 he).2,CB]
lemma cM {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {a b:J}
  (ha:d6 M pairs lanes a) (hb:d6 M pairs lanes b) :
  let tt:=a.tt|||b.tt
  let lo:=a.lo|||b.lo
  let hi:=a.hi|||b.hi
  let s1:=lo^^^hi
  let s0:=lo&&&s1
  let a0:=s1^^^s0
  let xa:=a.a&&&b.a
  let xb:=a.b|||b.b
  let xc:=xa|||xb
  d6 M pairs lanes ⟨tt,lo,hi,s0,s1,a0,xa,xb,xc,m7 lanes.length^^^xc⟩:=by
 refine ⟨?_,?_,?_,rfl,rfl,rfl,?_,?_,rfl,rfl⟩
 . rw [u6,ha.sub,hb.sub]
 . rw [ha.hlo,hb.hlo,cK]
 . rw [ha.hhi,hb.hhi,bW]
 . refine ⟨v0 ha.ha.1,fun l hl=>?_⟩
   rw [w3];have ⟨u1,uP⟩:=ha.ha.2 l hl;have ⟨v1,vP⟩:=hb.ha.2 l hl;obtain ⟨h1,h2⟩:=K0 u1 v1;refine ⟨h1,fun he=>?_⟩;dsimp only;rw [u6,uP (h2 he).1,vP (h2 he).2];rfl
 . refine ⟨u5 ha.hb.1 hb.hb.1,fun l hl=>?_⟩
   rw [r7];have ⟨u1,uP⟩:=ha.hb.2 l hl;have ⟨v1,vP⟩:=hb.hb.2 l hl;obtain ⟨h1,h2⟩:=T9 u1 v1;refine ⟨h1,fun he=>?_⟩;dsimp only;rw [u6]
   rcases h2 he with h | h
   . rw [uP h,BH,z4 (by rw [BU,CB])]
   . rw [vP h,z4 (by rw [BU,CB])]
lemma bV {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {a:J}
  (i:∀ pq ∈ pairs,M.testBit pq.1=true/\M.testBit pq.2=true)
  (e:∀ p ∈ lanes,p.1&&&M=p.1)
  (ha:d6 M pairs lanes a) :
  let m60:=2^pairs.length - 1
  let lo:=m60^^^a.lo
  let hi:=m60^^^a.hi
  d6 M pairs lanes ⟨M^^^a.tt,lo,hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 . apply AH;intro r
   have hsub:=congrArg (fun n=>n.testBit r) ha.sub;simp only [AK,BB] at hsub ⊢;revert hsub;cases M.testBit r <;> cases a.tt.testBit r <;> simp
 . rw [ha.hlo,bQ (fun pq h=>(i pq h).1)]
 . rw [ha.hhi,bG (fun pq h=>(i pq h).2)]
 . rw [ha.hs1]
   apply AH;intro r;simp only [BB]
   cases (2^pairs.length - 1).testBit r <;> cases a.lo.testBit r <;> cases a.hi.testBit r <;> rfl
 . rw [ha.ha0,ha.hs0,ha.hs1,ha.hlo,ha.hhi]
   apply AH;intro r;simp only [AK,BB,AO,r6,r5]
   by_cases hr:r < pairs.length
   . simp only [hr,↓reduceDIte,decide_true]
     cases a.tt.testBit pairs[r].1 <;> cases a.tt.testBit pairs[r].2 <;> rfl
   . simp [hr]
 . rw [ha.ha0]
   apply AH;intro r;simp only [BB]
   cases a.s1.testBit r <;> cases a.s0.testBit r <;> rfl
 . refine ⟨ha.hb.1,fun l hl=>?_⟩
   obtain ⟨h1,hP⟩:=ha.hb.2 l hl;refine ⟨h1,fun he=>?_⟩;have f:lanes.getD l (0,0) ∈ lanes:=by
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl];exact BM hl
   dsimp only;rw [G2 (e _ f),hP he,Nat.xor_self]
 . refine ⟨ha.ha.1,fun l hl=>?_⟩
   obtain ⟨h1,hP⟩:=ha.ha.2 l hl;refine ⟨h1,fun he=>?_⟩;have f:lanes.getD l (0,0) ∈ lanes:=by
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl];exact BM hl
   dsimp only;rw [G2 (e _ f),hP he,Nat.xor_zero]
 . rw [ha.hc,BH]
 . exact ha.hnc
lemma Zy {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {a b:J} {pz:ℕ}
  (s:∀ p ∈ lanes,p.1≠0)
  (ha:d6 M pairs lanes a) (hb:d6 M pairs lanes b)
  (i:pz < 64^lanes.length)
  (f:∀ l < lanes.length,32 ≤ b9 pz l)
  (q:∀ l < lanes.length,b9 pz l ≤ 62)
  (m:Bool) :
  (if m then AX pz (AC (AD a.b b.nc) (AD b.b a.nc))
   else AX pz (AC (AD a.a b.nc) (AD b.a a.nc))) =
  (pz+(a.c&&&b.c)) - ((if m then a.a&&&b.a else a.a|||b.a)|||(if m then a.b|||b.b else a.b&&&b.b)):=by
 have j:∀ (w:J),d6 M pairs lanes w->∀ l < lanes.length,¬(b9 w.a l=1/\b9 w.b l=1):=by
  intro w hw l hl ⟨h1,h2⟩;have v:lanes.getD l (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl];exact BM hl
  have h0:=(hw.ha.2 l hl).2 h1;have hM:=(hw.hb.2 l hl).2 h2;exact s _ v (hM.symm.trans h0)
 have hnc_lt_a:a.nc < 64^lanes.length:=ha.hnc ▸ Cl (Ce _) (r4 ha).1;have hnc_lt_b:b.nc < 64^lanes.length:=hb.hnc ▸ Cl (Ce _) (r4 hb).1;have r:a.c < 64^lanes.length:=(r4 ha).1;have hbc_lt:b.c < 64^lanes.length:=(r4 hb).1
 have hadd:=Q9 lanes.length pz (a.c&&&b.c) i (v0 r) (fun l hl=>by
  rw [w3];have:=q l hl;have:=((r4 ha).2 l hl).1;have:=((r4 hb).2 l hl).1
  have:=(K0 (by omega:b9 a.c l ≤ 1) (by omega:b9 b.c l ≤ 1)).1;omega)
 cases m <;> simp only [↓reduceIte,AB,i5,i1]
 . set d:=(a.a&&&b.nc)|||(b.a&&&a.nc)
   set zc:=(a.a|||b.a)|||(a.b&&&b.b)
   have k:d < 64^lanes.length:=u5 (v0 ha.ha.1) (v0 hb.ha.1);have h:zc < 64^lanes.length:=u5 (u5 ha.ha.1 hb.ha.1) (v0 ha.hb.1);have e:∀ l < lanes.length,b9 d l ≤ 1/\b9 d l+b9 (a.c&&&b.c) l=b9 zc l:=by
    intro l hl;have h1:=(ha.ha.2 l hl).1;have h2:=(ha.hb.2 l hl).1;have h3:=(hb.ha.2 l hl).1;have h4:=(hb.hb.2 l hl).1;have h5:=j a ha l hl;have h6:=j b hb l hl;have hbit:=Zm h1 h2 h3 h4 h5 h6;have o:b9 a.nc l=1^^^(b9 a.a l|||b9 a.b l):=by
     rw [ha.hnc,ha.hc,J5,I2 _ _ hl,r7]
    have n:b9 b.nc l=1^^^(b9 b.a l|||b9 b.b l):=by
     rw [hb.hnc,hb.hc,J5,I2 _ _ hl,r7]
    have u:b9 a.c l=b9 a.a l|||b9 a.b l:=by rw [ha.hc,r7]
    have t:b9 b.c l=b9 b.a l|||b9 b.b l:=by rw [hb.hc,r7]
    simpa [d,zc,r7,w3,o,n,u,t] using hbit
   have hsub1:=l5 lanes.length pz d i k (fun l hl=>by
    have:=f l hl;have:=(e l hl).1;omega)
   have hsub2:=l5 lanes.length (pz+(a.c&&&b.c)) zc hadd.1 h (fun l hl=>by
    rw [hadd.2 l hl];have:=f l hl;have:=(e l hl).1;have:=(e l hl).2;omega)
   exact Bx lanes.length _ _ hsub1.1 hsub2.1 (fun l hl=>by
    change b9 (pz - d) l=b9 (pz+(a.c&&&b.c) - zc) l;rw [hsub1.2 l hl,hsub2.2 l hl,hadd.2 l hl]
    have:=f l hl;have:=(e l hl).1;have:=(e l hl).2;omega)
 . set d:=(a.b&&&b.nc)|||(b.b&&&a.nc)
   set zc:=(a.a&&&b.a)|||(a.b|||b.b)
   have k:d < 64^lanes.length:=u5 (v0 ha.hb.1) (v0 hb.hb.1);have h:zc < 64^lanes.length:=u5 (v0 ha.ha.1) (u5 ha.hb.1 hb.hb.1);have e:∀ l < lanes.length,b9 d l ≤ 1/\b9 d l+b9 (a.c&&&b.c) l=b9 zc l:=by
    intro l hl;have h1:=(ha.ha.2 l hl).1;have h2:=(ha.hb.2 l hl).1;have h3:=(hb.ha.2 l hl).1;have h4:=(hb.hb.2 l hl).1;have h5:=j a ha l hl;have h6:=j b hb l hl;have hbit:=Zr h1 h2 h3 h4 h5 h6;have o:b9 a.nc l=1^^^(b9 a.a l|||b9 a.b l):=by
     rw [ha.hnc,ha.hc,J5,I2 _ _ hl,r7]
    have n:b9 b.nc l=1^^^(b9 b.a l|||b9 b.b l):=by
     rw [hb.hnc,hb.hc,J5,I2 _ _ hl,r7]
    have u:b9 a.c l=b9 a.a l|||b9 a.b l:=by rw [ha.hc,r7]
    have t:b9 b.c l=b9 b.a l|||b9 b.b l:=by rw [hb.hc,r7]
    simpa [d,zc,r7,w3,o,n,u,t] using hbit
   have hsub1:=l5 lanes.length pz d i k (fun l hl=>by
    have:=f l hl;have:=(e l hl).1;omega)
   have hsub2:=l5 lanes.length (pz+(a.c&&&b.c)) zc hadd.1 h (fun l hl=>by
    rw [hadd.2 l hl];have:=f l hl;have:=(e l hl).1;have:=(e l hl).2;omega)
   exact Bx lanes.length _ _ hsub1.1 hsub2.1 (fun l hl=>by
    change b9 (pz - d) l=b9 (pz+(a.c&&&b.c) - zc) l;rw [hsub1.2 l hl,hsub2.2 l hl,hadd.2 l hl]
    have:=f l hl;have:=(e l hl).1;have:=(e l hl).2;omega)
lemma Xt {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {a b:J}
  (ha:d6 M pairs lanes a) (hb:d6 M pairs lanes b) (e:Bool) :
  ∀ l < lanes.length,
   let za:=if e then a.a&&&b.a else a.a|||b.a
   let zb:=if e then a.b|||b.b else a.b&&&b.b
   let zc:=za|||zb
   b9 (a.c&&&b.c) l ≤ b9 zc l:=by
 intro l hl;have h1:=(ha.ha.2 l hl).1;have h2:=(ha.hb.2 l hl).1;have h3:=(hb.ha.2 l hl).1;have h4:=(hb.hb.2 l hl).1;rw [ha.hc,hb.hc]
 cases e <;> simp only [↓reduceIte,AB,w3,r7]
 . exact Yi h1 h2 h3 h4
 . exact Ys h1 h2 h3 h4
lemma bB (M p q a b z:ℕ) (hz:z ∈ e6 M a b)
  (hd:z.testBit p≠z.testBit q) :
  a.testBit p≠a.testBit q\/b.testBit p≠b.testBit q:=by
 simp only [e6,BF,AY,AS] at hz
 rcases hz.1 with rfl | rfl <;> revert hd <;>
  simp only [AK,AQ] <;>
  cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp
lemma bT (M p q:ℕ) (hp:M.testBit p=true) (hq:M.testBit q=true)
  (a z:ℕ) (hz:z ∈ f4 M a) (hd:z.testBit p≠z.testBit q) :
  a.testBit p≠a.testBit q:=by
 simp only [f4,BF,AS] at hz
 rcases hz with ⟨rfl,_⟩
 revert hd;simp only [BB,hp,hq]
 cases a.testBit p <;> cases a.testBit q <;> simp
lemma D5 (M p q a b z:ℕ) (hz:z ∈ e6 M a b)
  (hd:z.testBit p=true/\z.testBit q=false) :
  (a.testBit p=true/\a.testBit q=false)\/(b.testBit p=true/\b.testBit q=false):=by
 simp only [e6,BF,AY,AS] at hz
 rcases hz.1 with rfl | rfl <;> revert hd <;>
  simp only [AK,AQ] <;>
  cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp
lemma aS (M p q a b z:ℕ) (hz:z ∈ e6 M a b)
  (hd:z.testBit p=false/\z.testBit q=true) :
  (a.testBit p=false/\a.testBit q=true)\/(b.testBit p=false/\b.testBit q=true):=by
 simp only [e6,BF,AY,AS] at hz
 rcases hz.1 with rfl | rfl <;> revert hd <;>
  simp only [AK,AQ] <;>
  cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp
lemma C9 {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  {nu:ℕ} {zs:List ℕ} {ws:List J} (f:∀ w ∈ ws,d6 M pairs lanes w)
  (h:i4 (e6 M) (f4 M) target nu zs (ws.map J.tt).toFinset) :
  c0 true ws=2^pairs.length - 1:=by
 apply AH;intro r;rw [l6,AO]
 by_cases hr:r < pairs.length
 . simp only [hr,decide_true,BK]
   have hpr:=hp _ (BM hr);have i:target.testBit pairs[r].1≠target.testBit pairs[r].2:=by simp [hpr.2.1,hpr.2.2.2]
   obtain ⟨t,ht,hd⟩:=Xk (fun w=>w.testBit pairs[r].1≠w.testBit pairs[r].2)
    i (bB M pairs[r].1 pairs[r].2) (bT M pairs[r].1 pairs[r].2 hpr.1 hpr.2.2.1) h
   obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp ht);refine ⟨w,hw,?_⟩;change w.s1.testBit r=true;rw [m2 (f w hw)];simp [hr,hd]
 . simp only [hr,decide_false]
   cases h1:ws.any (fun w=>(e4 true w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,hw,e⟩:=List.any_eq_true.mp h1
     change w.s1.testBit r=true at e;rw [m2 (f w hw)] at e;simp [hr] at e
lemma R5 {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  {zs:List ℕ} {ws:List J} (f:∀ w ∈ ws,d6 M pairs lanes w)
  (h:i4 (e6 M) (f4 M) target 0 zs (ws.map J.tt).toFinset) :
  c0 false ws=2^pairs.length - 1:=by
 apply AH;intro r;rw [l6,AO]
 by_cases hr:r < pairs.length
 . simp only [hr,decide_true,BK]
   have hpr:=hp _ (BM hr);have i:target.testBit pairs[r].1=true/\target.testBit pairs[r].2=false:=⟨hpr.2.1,hpr.2.2.2⟩;obtain ⟨t,ht,hd⟩:=Xl (fun w=>w.testBit pairs[r].1=true/\w.testBit pairs[r].2=false)
    i (D5 M pairs[r].1 pairs[r].2) h
   obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp ht);refine ⟨w,hw,?_⟩;change w.s0.testBit r=true;rw [m1 (f w hw)];simp [hr,hd.1,hd.2]
 . simp only [hr,decide_false]
   cases h1:ws.any (fun w=>(e4 false w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,hw,e⟩:=List.any_eq_true.mp h1
     change w.s0.testBit r=true at e;rw [m1 (f w hw)] at e;simp [hr] at e
lemma B4 {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  {k nu:ℕ} {zs:List ℕ} {ws:List J} (j:(ws.map J.tt).Nodup)
  (i:∀ w ∈ ws,d6 M pairs lanes w)
  (h:i4 (e6 M) (f4 M) target nu zs (ws.map J.tt).toFinset)
  (hle:zs.length ≤ k) (hc:ws.length=k+1) :
  c0 false ws=2^pairs.length - 1:=by
 have hcard_le:=n3 h;rw [AP j,BO,hc] at hcard_le;have f:zs.length=k:=by omega
 apply AH;intro r;rw [l6,AO]
 by_cases hr:r < pairs.length
 . simp only [hr,decide_true,BK]
   have hpr:=hp _ (BM hr);have l:target.testBit pairs[r].1=true/\target.testBit pairs[r].2=false:=⟨hpr.2.1,hpr.2.2.2⟩;obtain ⟨t,ht,hd⟩:=R4 (fun w=>w.testBit pairs[r].1=true/\w.testBit pairs[r].2=false)
    l (D5 M pairs[r].1 pairs[r].2) h (by rw [AP j,BO,hc,f])
   obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp ht);refine ⟨w,hw,?_⟩;change w.s0.testBit r=true;rw [m1 (i w hw)];simp [hr,hd.1,hd.2]
 . simp only [hr,decide_false]
   cases h1:ws.any (fun w=>(e4 false w).testBit r)
   . rfl
   . exfalso;obtain ⟨w,hw,e⟩:=List.any_eq_true.mp h1
     change w.s0.testBit r=true at e;rw [m1 (i w hw)] at e;simp [hr] at e
theorem Q5 {M target:ℕ} {pairs:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false) :
  ∀ (zs:List ℕ) (nu:ℕ) (s:Finset ℕ),i4 (e6 M) (f4 M) target nu zs s->s.card=zs.length ->
  ∃ R S:Finset ℕ,R ⊆ s/\S ⊆ s/\Disjoint R S /\
   ∀ r (hr:r < pairs.length),
    (∃ w ∈ R,w.testBit pairs[r].1=true/\w.testBit pairs[r].2=false) \/
    (∃ w ∈ S,w.testBit pairs[r].1=false/\w.testBit pairs[r].2=true):=by
 intro zs;induction zs with
 | nil=>intro nu s h hc;change s={target} at h;simp [h] at hc
 | cons z zs ih =>
  intro nu s ai hc
  rcases ai with ⟨s',⟨⟨A,rest,⟨a,b,ak,rfl,hz⟩,n,hs,rfl⟩,q⟩ |
            ⟨_,⟨A,rest,⟨a,rfl,hz⟩,n,hs,rfl⟩,q⟩⟩
  . have p:z ∉ rest:=fun hm=>n (hs ▸ AR _ hm)
    have htcard:=n3 q;rw [AJ p] at htcard;have hs':s=insert a (insert b rest):=by rw [hs];ext x;simp
    by_cases k:a ∈ rest\/b ∈ rest
    . have hrc:rest.card ≥ zs.length:=by
       rw [hs'] at hc;simp only [BE] at hc
       rcases k with ha' | hb'
       . rw [EG,CZ ha'] at hc
         have:=BZ b rest;omega
       . rw [CZ hb'] at hc
         have:=BZ a rest;omega
      have j:(insert z rest).card=zs.length+1:=by
       rw [AJ p];omega
      refine ⟨s,∅,Finset.Subset.refl _,DV _,DC _,fun r hr=>?_⟩;have hpr:=hp _ (BM hr);obtain ⟨w,hw,hd⟩:=R4 (fun w=>w.testBit pairs[r].1=true/\w.testBit pairs[r].2=false)
       ⟨hpr.2.1,hpr.2.2.2⟩ (D5 M pairs[r].1 pairs[r].2) q j
      rcases Finset.mem_insert.mp hw with rfl | hw'
      . rcases D5 M pairs[r].1 pairs[r].2 a b w hz hd with h1 | h2
        . exact AL ⟨a,hs' ▸ by simp,h1⟩
        . exact AL ⟨b,hs' ▸ by simp,h2⟩
      . exact AL ⟨w,hs' ▸ by simp [hw'],hd⟩
    . push Not at k;obtain ⟨i,m⟩:=k
      have aj:s.card=rest.card+2:=by
       rw [hs',AJ (by simp [ak,i]),AJ m]
      have j:(insert z rest).card=zs.length:=by
       rw [AJ p];simp only [BE] at hc;omega
      obtain ⟨R',S',hR',hS',l,o⟩:=ih nu (insert z rest) q j;have y:R'.erase z ⊆ rest:=fun u hu =>
       (Finset.mem_insert.mp (hR' (Finset.mem_erase.mp hu).2)).resolve_left (Finset.mem_erase.mp hu).1
      have v:S'.erase z ⊆ rest:=fun u hu =>
       (Finset.mem_insert.mp (hS' (Finset.mem_erase.mp hu).2)).resolve_left (Finset.mem_erase.mp hu).1
      by_cases ac:z ∈ R'
      . have ab:z ∉ S':=Finset.disjoint_left.mp l ac
        have e:S' ⊆ rest:=fun u hu=>(Finset.mem_insert.mp (hS' hu)).resolve_left (fun he=>ab (he ▸ hu));refine ⟨insert a (insert b (R'.erase z)),S',
         hs' ▸ BG a (BG b y),
         e.trans (fun u hu=>hs' ▸ by simp [hu]),?_,fun r hr=>?_⟩
        . rw [Finset.disjoint_left];intro u hu ad
          rcases Finset.mem_insert.mp hu with rfl | ag
          . exact i (e ad)
          . rcases Finset.mem_insert.mp ag with rfl | af
            . exact m (e ad)
            . exact Finset.disjoint_left.mp l (Finset.mem_erase.mp af).2 ad
        . rcases o r hr with ⟨w,hw,aa⟩ | ⟨w,hw,a2⟩
          . by_cases t:w=z
            . subst t
              rcases D5 M pairs[r].1 pairs[r].2 a b w hz aa with h1 | h2
              . exact AL ⟨a,by simp,h1⟩
              . exact AL ⟨b,by simp,h2⟩
            . exact AL ⟨w,by simp [t,hw],aa⟩
          . exact AI ⟨w,hw,a2⟩
      . by_cases ab:z ∈ S'
        . have f:R' ⊆ rest:=fun u hu=>(Finset.mem_insert.mp (hR' hu)).resolve_left (fun he=>ac (he ▸ hu))
          refine ⟨R',insert a (insert b (S'.erase z)),
           f.trans (fun u hu=>hs' ▸ by simp [hu]),
           hs' ▸ BG a (BG b v),?_,fun r hr=>?_⟩
          . rw [Finset.disjoint_right];intro u hu ae
            rcases Finset.mem_insert.mp hu with rfl | ag
            . exact i (f ae)
            . rcases Finset.mem_insert.mp ag with rfl | af
              . exact m (f ae)
              . exact Finset.disjoint_right.mp l (Finset.mem_erase.mp af).2 ae
          . rcases o r hr with ⟨w,hw,aa⟩ | ⟨w,hw,a2⟩
            . exact AL ⟨w,hw,aa⟩
            . by_cases t:w=z
              . subst t
                rcases aS M pairs[r].1 pairs[r].2 a b w hz a2 with h1 | h2
                . exact AI ⟨a,by simp,h1⟩
                . exact AI ⟨b,by simp,h2⟩
              . exact AI ⟨w,by simp [t,hw],a2⟩
        . have f:R' ⊆ rest:=fun u hu=>(Finset.mem_insert.mp (hR' hu)).resolve_left (fun he=>ac (he ▸ hu))
          have e:S' ⊆ rest:=fun u hu=>(Finset.mem_insert.mp (hS' hu)).resolve_left (fun he=>ab (he ▸ hu));exact ⟨R',S',f.trans (fun u hu=>hs' ▸ by simp [hu]),e.trans (fun u hu=>hs' ▸ by simp [hu]),l,o⟩
  . have p:z ∉ rest:=fun hm=>n (hs ▸ AR _ hm)
    have htcard:=n3 q;rw [AJ p] at htcard;have hs':s=insert a rest:=by rw [hs];ext x;simp
    have i:a ∉ rest:=by
     intro hm;rw [hs',CZ hm] at hc;simp only [BE] at hc;omega
    have aj:s.card=rest.card+1:=by rw [hs',AJ i]
    have j:(insert z rest).card=zs.length+1:=by
     rw [AJ p];simp only [BE] at hc;omega
    have ah:z=M^^^a:=Finset.mem_singleton.mp (Finset.mem_filter.mp hz).1;refine ⟨rest,{a},fun u hu=>hs' ▸ by simp [hu],Finset.singleton_subset_iff.mpr (hs' ▸ by simp),
     Finset.disjoint_singleton_right.mpr i,fun r hr=>?_⟩
    have hpr:=hp _ (BM hr);obtain ⟨w,hw,hd⟩:=R4 (fun w=>w.testBit pairs[r].1=true/\w.testBit pairs[r].2=false)
     ⟨hpr.2.1,hpr.2.2.2⟩ (D5 M pairs[r].1 pairs[r].2) q j
    rcases Finset.mem_insert.mp hw with rfl | hw'
    . right;refine ⟨a,CO _,?_⟩
      rw [ah,BB,BB,hpr.1,hpr.2.2.1] at hd
      cases ha1:a.testBit pairs[r].1 <;> cases ha2:a.testBit pairs[r].2 <;> simp_all
    . exact AL ⟨w,hw',hd⟩
lemma Br {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (ws:List J) (j:∀ w ∈ ws,d6 M pairs lanes w)
  (R S:Finset ℕ)
  (hR:R ⊆ (ws.map J.tt).toFinset) (hS:S ⊆ (ws.map J.tt).toFinset) (l:Disjoint R S)
  (t:∀ r (hr:r < pairs.length),
   (∃ u ∈ R,u.testBit pairs[r].1=true/\u.testBit pairs[r].2=false) \/
   (∃ u ∈ S,u.testBit pairs[r].1=false/\u.testBit pairs[r].2=true)) :
  t1 (2^pairs.length - 1) ws=true:=by
 rw [T1,AW]
 set m60:=2^pairs.length - 1
 set once:=m60^^^g2 ws
 have q:∀ w ∈ ws,AD once w.s0≠0->w.tt ∈ R:=by
  intro w hw s;have v:∃ r,(once&&&w.s0).testBit r=true:=by
   by_contra hno;push Not at hno
   apply s;apply AH;intro r;have h0:(once&&&w.s0).testBit r=false:=by cases hb:(once&&&w.s0).testBit r with | false=>rfl | true=>exact absurd hb (hno r)
   rw [i5,DF,h0]
  obtain ⟨r,e⟩:=v;rw [AK,AW] at e;have hws0:=e.2;rw [m1 (j w hw)] at hws0;split_ifs at hws0 with hr;rw [AW,BL] at hws0
  have h:w.s1.testBit r=true:=by rw [m2 (j w hw)];simp [hr,hws0.1,hws0.2]
  have i:(g2 ws).testBit r=false:=by
   have ho:=e.1;simp only [once,m60,BB,AO,hr,decide_true] at ho
   cases hd:(g2 ws).testBit r <;> simp [hd] at ho ⊢
  rcases t r hr with ⟨u,hu,f,k⟩ | ⟨u,hu,f,k⟩
  . obtain ⟨w',hw',rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp (hR hu))
    have hw'_s1:w'.s1.testBit r=true:=by rw [m2 (j w' hw')];simp [hr,f,k]
    have heq:=I5 ws r i w hw w' hw' h hw'_s1;exact heq ▸ hu
  . exfalso
    obtain ⟨w',hw',rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp (hS hu));have hw'_s1:w'.s1.testBit r=true:=by rw [m2 (j w' hw')];simp [hr,f,k]
    have heq:=I5 ws r i w hw w' hw' h hw'_s1;rw [← heq,hws0.1] at f;cases f
 have p:∀ w ∈ ws,AD once w.a0≠0->w.tt ∈ S:=by
  intro w hw s;have v:∃ r,(once&&&w.a0).testBit r=true:=by
   by_contra hno;push Not at hno
   apply s;apply AH;intro r;have h0:(once&&&w.a0).testBit r=false:=by cases hb:(once&&&w.a0).testBit r with | false=>rfl | true=>exact absurd hb (hno r)
   rw [i5,DF,h0]
  obtain ⟨r,e⟩:=v;rw [AK,AW] at e;have hwa0:=e.2;rw [v9 (j w hw)] at hwa0;split_ifs at hwa0 with hr;rw [AW,BL] at hwa0
  have h:w.s1.testBit r=true:=by rw [m2 (j w hw)];simp [hr,hwa0.1,hwa0.2]
  have i:(g2 ws).testBit r=false:=by
   have ho:=e.1;simp only [once,m60,BB,AO,hr,decide_true] at ho
   cases hd:(g2 ws).testBit r <;> simp [hd] at ho ⊢
  rcases t r hr with ⟨u,hu,f,k⟩ | ⟨u,hu,f,k⟩
  . exfalso
    obtain ⟨w',hw',rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp (hR hu));have hw'_s1:w'.s1.testBit r=true:=by rw [m2 (j w' hw')];simp [hr,f,k]
    have heq:=I5 ws r i w hw w' hw' h hw'_s1;rw [← heq,hwa0.1] at f;cases f
  . obtain ⟨w',hw',rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp (hS hu))
    have hw'_s1:w'.s1.testBit r=true:=by rw [m2 (j w' hw')];simp [hr,f,k]
    have heq:=I5 ws r i w hw w' hw' h hw'_s1;exact heq ▸ hu
 constructor
 . rw [CR];intro w hw
   unfold D9;rw [AF]
   by_cases h1:AD once w.s0=0
   . exact AL (Nat.beq_eq.mpr h1)
   . right;apply Nat.beq_eq.mpr
     by_contra h2
     exact Finset.disjoint_left.mp l (q w hw h1) (p w hw h2)
 . rw [BP];apply AH;intro r
   rw [Yw,AO]
   by_cases hr:r < pairs.length
   . simp only [hr,decide_true,BK]
     rcases t r hr with ⟨u,hu,f,k⟩ | ⟨u,hu,f,k⟩
     . obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp (hR hu))
       refine ⟨w,hw,?_⟩;have m:AE (AD once w.a0) 0=true:=Nat.beq_eq.mpr (by
        by_contra s;exact Finset.disjoint_left.mp l hu (p w hw s))
       unfold x8;simp only [m,↓reduceIte]
       by_cases n:AE (AD once w.s0) 0=true
       . simp only [n,↓reduceIte];rw [m2 (j w hw)];simp [hr,f,k]
       . simp only [n,AB,↓reduceIte];rw [m1 (j w hw)];simp [hr,f,k]
     . obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp (hS hu))
       refine ⟨w,hw,?_⟩;have n:AE (AD once w.s0) 0=true:=Nat.beq_eq.mpr (by
        by_contra s;exact Finset.disjoint_right.mp l hu (q w hw s))
       unfold x8;simp only [n,↓reduceIte]
       by_cases m:AE (AD once w.a0) 0=true
       . simp only [m,↓reduceIte];rw [m2 (j w hw)];simp [hr,f,k]
       . simp only [m,AB,↓reduceIte];rw [v9 (j w hw)];simp [hr,f,k]
   . simp only [hr,decide_false]
     cases ha:ws.any (fun w=>(x8 once w).testBit r)
     . rfl
     . exfalso;obtain ⟨w,hw,o⟩:=List.any_eq_true.mp ha
       unfold x8 at o;split_ifs at o
       . rw [m2 (j w hw)] at o;simp [hr] at o
       . rw [v9 (j w hw)] at o;simp [hr] at o
       . rw [m1 (j w hw)] at o;simp [hr] at o
lemma R1 {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  {k nu:ℕ} {zs:List ℕ} {ws:List J} (j:(ws.map J.tt).Nodup)
  (i:∀ w ∈ ws,d6 M pairs lanes w)
  (h:i4 (e6 M) (f4 M) target nu zs (ws.map J.tt).toFinset)
  (hle:zs.length ≤ k) (hc:ws.length=k) :
  t1 (2^pairs.length - 1) ws=true:=by
 have hcard_le:=n3 h;rw [AP j,BO,hc] at hcard_le
 by_cases htight:zs.length+1=k
 . have hcut0:=B4 hp j i h (EZ _) (by omega)
   refine Br ws i (ws.map J.tt).toFinset ∅ (Finset.Subset.refl _) (DV _) (DC _) (fun r hr=>?_);left;have hbit:=congrArg (fun x=>x.testBit r) hcut0;rw [l6,AO] at hbit
   simp only [hr,decide_true,BK] at hbit;obtain ⟨w,hw,e⟩:=hbit;change w.s0.testBit r=true at e;rw [m1 (i w hw)] at e;simp only [hr,↓reduceDIte,AW,BL] at e
   exact ⟨w.tt,List.mem_toFinset.mpr (List.mem_map.mpr ⟨w,hw,rfl⟩),e.1,e.2⟩
 . have l:zs.length=k:=by omega
   obtain ⟨R,S,hR,hS,f,m⟩ :=
    Q5 hp zs nu (ws.map J.tt).toFinset h (by rw [AP j,BO,hc,l])
   exact Br ws i R S hR hS f m
lemma Yx {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  {k nu:ℕ} {zs:List ℕ} {nw:J} {r:List J} (v:((nw::r).map J.tt).Nodup)
  (t:∀ w ∈ nw::r,d6 M pairs lanes w)
  (h:i4 (e6 M) (f4 M) target nu zs ((nw::r).map J.tt).toFinset)
  (hle:zs.length ≤ k) (hc:(nw::r).length=k) :
  (AE (AC (c0 true r) nw.s0) (2^pairs.length - 1) ||
   AE (AC (c0 true r) nw.a0) (2^pairs.length - 1))=true:=by
 have hcard_le:=n3 h;rw [AP v,BO,hc] at hcard_le;have n:∃ R S:Finset ℕ,R ⊆ ((nw::r).map J.tt).toFinset/\S ⊆ ((nw::r).map J.tt).toFinset/\Disjoint R S /\
   ∀ i (hi:i < pairs.length),
    (∃ u ∈ R,u.testBit pairs[i].1=true/\u.testBit pairs[i].2=false) \/
    (∃ u ∈ S,u.testBit pairs[i].1=false/\u.testBit pairs[i].2=true):=by
  by_cases htight:zs.length+1=k
  . have hcut0:=B4 hp v t h (EZ _) (by omega)
    refine ⟨((nw::r).map J.tt).toFinset,∅,Finset.Subset.refl _,DV _,DC _,fun i hi=>?_⟩;left;have hbit:=congrArg (fun x=>x.testBit i) hcut0;rw [l6,AO] at hbit
    simp only [hi,decide_true,BK] at hbit;obtain ⟨w,hw,j⟩:=hbit;change w.s0.testBit i=true at j;rw [m1 (t w hw)] at j;simp only [hi,↓reduceDIte,AW,BL] at j
    exact ⟨w.tt,List.mem_toFinset.mpr (List.mem_map.mpr ⟨w,hw,rfl⟩),j.1,j.2⟩
  . exact Q5 hp zs nu _ h (by rw [AP v,BO,hc];omega)
 obtain ⟨R,S,hR,hS,s,q⟩:=n;have hwf_nw:=t nw (by simp)
 have e:∀ w ∈ r,d6 M pairs lanes w:=fun w hw=>t w (by simp [hw])
 have p:∀ i,pairs.length ≤ i->(c0 true r).testBit i=false:=fun i hi=>by
  rw [l6];simp only [DM];intro w hw;change ¬ w.s1.testBit i=true;rw [m2 (e w hw)];simp [show ¬ i < pairs.length by omega]
 rw [AF,BP,BP]
 by_cases o:nw.tt ∈ R
 . left;apply AH;intro i
   rw [i1,AQ,AO]
   by_cases hi:i < pairs.length
   . simp only [hi,decide_true,AF]
     rcases q i hi with ⟨u,hu,m,l⟩ | ⟨u,hu,m,l⟩
     . obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp (hR hu))
       rcases List.mem_cons.mp hw with rfl | f
       . right;rw [m1 hwf_nw];simp [hi,m,l]
       . left;rw [l6,BK];refine ⟨w,f,?_⟩
         change w.s1.testBit i=true;rw [m2 (e w f)];simp [hi,m,l]
     . obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp (hS hu))
       rcases List.mem_cons.mp hw with rfl | f
       . exact absurd hu (Finset.disjoint_left.mp s o)
       . left;rw [l6,BK];refine ⟨w,f,?_⟩
         change w.s1.testBit i=true;rw [m2 (e w f)];simp [hi,m,l]
   . simp only [hi,decide_false,p i (CA hi),BX]
     rw [m1 hwf_nw];simp [hi]
 . right;apply AH;intro i
   rw [i1,AQ,AO]
   by_cases hi:i < pairs.length
   . simp only [hi,decide_true,AF]
     rcases q i hi with ⟨u,hu,m,l⟩ | ⟨u,hu,m,l⟩
     . obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp (hR hu))
       rcases List.mem_cons.mp hw with rfl | f
       . exact absurd hu o
       . left;rw [l6,BK];refine ⟨w,f,?_⟩
         change w.s1.testBit i=true;rw [m2 (e w f)];simp [hi,m,l]
     . obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp (hS hu))
       rcases List.mem_cons.mp hw with rfl | f
       . right;rw [v9 hwf_nw];simp [hi,m,l]
       . left;rw [l6,BK];refine ⟨w,f,?_⟩
         change w.s1.testBit i=true;rw [m2 (e w f)];simp [hi,m,l]
   . simp only [hi,decide_false,p i (CA hi),BX]
     rw [v9 hwf_nw];simp [hi]
lemma Cg {M target:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  {k nu:ℕ} {zs:List ℕ} {nw kw:J} {r:List J} (v:((nw::kw::r).map J.tt).Nodup)
  (q:∀ w ∈ nw::kw::r,d6 M pairs lanes w)
  (h:i4 (e6 M) (f4 M) target nu zs ((nw::kw::r).map J.tt).toFinset)
  (hle:zs.length ≤ k) (hc:(nw::kw::r).length=k) :
  x1 (2^pairs.length - 1) (c0 true r) nw.s0 nw.a0 kw.s0 kw.a0=true:=by
 have hcard_le:=n3 h;rw [AP v,BO,hc] at hcard_le;have o:∃ R S:Finset ℕ,R ⊆ ((nw::kw::r).map J.tt).toFinset/\S ⊆ ((nw::kw::r).map J.tt).toFinset/\Disjoint R S /\
   ∀ i (hi:i < pairs.length),
    (∃ u ∈ R,u.testBit pairs[i].1=true/\u.testBit pairs[i].2=false) \/
    (∃ u ∈ S,u.testBit pairs[i].1=false/\u.testBit pairs[i].2=true):=by
  by_cases htight:zs.length+1=k
  . have hcut0:=B4 hp v q h (EZ _) (by omega)
    refine ⟨((nw::kw::r).map J.tt).toFinset,∅,Finset.Subset.refl _,DV _,DC _,fun i hi=>?_⟩;left;have hbit:=congrArg (fun x=>x.testBit i) hcut0;rw [l6,AO] at hbit
    simp only [hi,decide_true,BK] at hbit;obtain ⟨w,hw,j⟩:=hbit;change w.s0.testBit i=true at j;rw [m1 (q w hw)] at j;simp only [hi,↓reduceDIte,AW,BL] at j
    exact ⟨w.tt,List.mem_toFinset.mpr (List.mem_map.mpr ⟨w,hw,rfl⟩),j.1,j.2⟩
  . exact Q5 hp zs nu _ h (by rw [AP v,BO,hc];omega)
 obtain ⟨R,S,hR,hS,f,z⟩:=o;have hwf_nw:=q nw (by simp)
 have hwf_kw:=q kw (by simp)
 have l:∀ w ∈ r,d6 M pairs lanes w:=fun w hw=>q w (by simp [hw])
 have y:∀ i,pairs.length ≤ i->(c0 true r).testBit i=false:=fun i hi=>by
  rw [l6];simp only [DM];intro w hw;change ¬ w.s1.testBit i=true;rw [m2 (l w hw)];simp [show ¬ i < pairs.length by omega]
 have e:∀ (b1 b2:Bool),
   (b1=true->nw.tt ∉ S)->(b1=false->nw.tt ∉ R) ->
   (b2=true->kw.tt ∉ S)->(b2=false->kw.tt ∉ R) ->
   AC (AC (c0 true r) (if b1 then nw.s0 else nw.a0)) (if b2 then kw.s0 else kw.a0)=2^pairs.length - 1:=by
  intro b1 b2 a2 aa ab ac;apply AH;intro i;rw [i1,i1,AQ,AQ,AO]
  by_cases hi:i < pairs.length
  . simp only [hi,decide_true,AF]
    rcases z i hi with ⟨u,hu,n,m⟩ | ⟨u,hu,n,m⟩
    . obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp (hR hu))
      rcases List.mem_cons.mp hw with rfl | hw'
      . cases b1;· exact absurd hu (aa rfl)
        . left;right;simp only [↓reduceIte];rw [m1 hwf_nw];simp [hi,n,m]
      . rcases List.mem_cons.mp hw' with rfl | p
        . cases b2;· exact absurd hu (ac rfl)
          . right;simp only [↓reduceIte];rw [m1 hwf_kw];simp [hi,n,m]
        . left;left;rw [l6,BK];refine ⟨w,p,?_⟩
          change w.s1.testBit i=true;rw [m2 (l w p)];simp [hi,n,m]
    . obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp (hS hu))
      rcases List.mem_cons.mp hw with rfl | hw'
      . cases b1;· left;right;simp only [↓reduceIte,AB];rw [v9 hwf_nw];simp [hi,n,m]
        . exact absurd hu (a2 rfl)
      . rcases List.mem_cons.mp hw' with rfl | p
        . cases b2;· right;simp only [↓reduceIte,AB];rw [v9 hwf_kw];simp [hi,n,m]
          . exact absurd hu (ab rfl)
        . left;left;rw [l6,BK];refine ⟨w,p,?_⟩
          change w.s1.testBit i=true;rw [m2 (l w p)];simp [hi,n,m]
  . simp only [hi,decide_false,y i (CA hi),BX]
    cases b1 <;> cases b2 <;> simp only [↓reduceIte,AB]
    . rw [v9 hwf_nw,v9 hwf_kw];simp [hi]
    . rw [v9 hwf_nw,m1 hwf_kw];simp [hi]
    . rw [m1 hwf_nw,v9 hwf_kw];simp [hi]
    . rw [m1 hwf_nw,m1 hwf_kw];simp [hi]
 unfold x1;simp only [d7,AF,BP]
 by_cases s:nw.tt ∈ R <;> by_cases t:kw.tt ∈ R
 . left;exact e true true (fun _=>Finset.disjoint_left.mp f s) (by simp) (fun _=>Finset.disjoint_left.mp f t) (by simp)
 . right;left;exact e true false (fun _=>Finset.disjoint_left.mp f s) (by simp) (by simp) (fun _=>t)
 . right;right;left;exact e false true (by simp) (fun _=>s) (fun _=>Finset.disjoint_left.mp f t) (by simp)
 . right;right;right;exact e false false (by simp) (fun _=>s) (by simp) (fun _=>t)
lemma R6 {M target:ℕ} {nb:Bool} {zs:List ℕ} {ws:List J}
  (j:(ws.map J.tt).Nodup)
  (h:i4 (e6 M) (f4 M) target nb.toNat zs (ws.map J.tt).toFinset) (t:zs.length ≤ 1) :
  v6 nb target (M^^^target) ws=true:=by
 cases zs with
 | nil =>
  obtain ⟨a,rfl,ha⟩:=I4 j h;simp [v6,d7,ha]
 | cons z zs =>
  have p:zs=[]:=CX (by simp only [BE] at t;omega)
  subst p
  rcases h with ⟨s',⟨⟨A,rest,⟨a,b,v,rfl,hz⟩,i,hs,rfl⟩,f⟩ |
            ⟨n,⟨A,rest,⟨a,rfl,hz⟩,i,hs,rfl⟩,f⟩⟩
  . change insert z rest={target} at f
    have k:z ∉ rest:=fun hm=>i (hs ▸ AR _ hm);have m:rest=∅:=by
     have hc:=congrArg FQ f;rw [AJ k,BN] at hc;exact Finset.card_eq_zero.mp (by omega)
    subst m;have l:z=target:=DO (by simpa using f)
    subst l;have hs':(ws.map J.tt).toFinset={a,b}:=by simpa using hs
    have o:ws.length=2:=by
     rw [← BO J.tt,← AP j,hs',ER v]
    match ws,o,hs' with
    | [x,y],_,hs' =>
     have e:({x.tt,y.tt}:Finset ℕ)={a,b}:=by simpa using hs'
     have q:(x.tt=a/\y.tt=b)\/(x.tt=b/\y.tt=a):=by
      have hx:x.tt ∈ ({a,b}:Finset ℕ):=e ▸ by simp
      have hy:y.tt ∈ ({a,b}:Finset ℕ):=e ▸ by simp
      simp only [AY,AS] at hx hy;have r:x.tt≠y.tt:=by simpa using (List.nodup_cons.mp j).1
      rcases hx with h1 | h1 <;> rcases hy with h2 | h2 <;>
       first | exact absurd (h1.trans h2.symm) r | exact AL ⟨h1,h2⟩ | exact AI ⟨h1,h2⟩
     simp only [e6,BF,AY,AS] at hz
     rcases q with ⟨h1,h2⟩ | ⟨h1,h2⟩
     . rcases hz.1 with he | he <;> simp [v6,d7,h1,h2,← he]
     . rcases hz.1 with he | he
       . simp only [v6,d7,AF,BP,i5];left;rw [h1,h2,BQ,← he]
       . simp only [v6,d7,AF,BP,i1];right;rw [h1,h2,BH,← he]
  . cases nb with
    | false=>simp at n
    | true =>
     change insert z rest={target} at f;have k:z ∉ rest:=fun hm=>i (hs ▸ AR _ hm);have m:rest=∅:=by
      have hc:=congrArg FQ f;rw [AJ k,BN] at hc;exact Finset.card_eq_zero.mp (by omega)
     subst m;have l:z=target:=DO (by simpa using f)
     subst l;have hs':(ws.map J.tt).toFinset={a}:=by simpa using hs
     obtain ⟨x,rfl,hx⟩:=I4 j hs';simp only [f4,BF,AS] at hz;have u:a=M^^^z:=by
      have:=congrArg (M^^^·) hz.1;simpa [← EN] using this.symm
     simp [v6,d7,hx,u]
lemma Bz {M target:ℕ} {nb:Bool} {zs:List ℕ} {ws:List J}
  (bh:(ws.map J.tt).Nodup) (aq:∀ w ∈ ws,w.tt&&&M=w.tt) (bg:target≠0) (bf:target≠M)
  (h:i4 (e6 M) (f4 M) target nb.toNat zs (ws.map J.tt).toFinset) (hle:zs.length ≤ 2) :
  x9 nb M target (M^^^target) ws=true:=by
 have j:∀ a:ℕ,a&&&M=a->(M^^^a)&&&a=0/\(M^^^a)|||a=M:=by
  intro a ha;constructor
  . apply AH;intro r
    have hr:=congrArg (fun n=>n.testBit r) ha;simp only [AK,BB,DF] at hr ⊢;revert hr;cases M.testBit r <;> cases a.testBit r <;> simp
  . apply AH;intro r
    have hr:=congrArg (fun n=>n.testBit r) ha;simp only [AK,AQ,BB] at hr ⊢;revert hr;cases M.testBit r <;> cases a.testBit r <;> simp
 by_cases h1:zs.length ≤ 1
 . have hr1:=R6 bh h h1
   cases ws with
   | nil=>simp [v6] at hr1
   | cons a t =>
    cases t with
    | nil=>simpa [x9,v6] using hr1
    | cons b t2 =>
     cases t2 with
     | nil =>
      simp only [v6,d7,AF,BP] at hr1;simp only [x9,d7,AF,BP]
      rcases hr1 with h | h
      . right;right;left;exact h
      . right;right;right;left;exact h
     | cons _ _=>simp [v6] at hr1
 . have ao:zs.length=2:=by omega
   have hcard_ws:=n3 h;rw [AP bh,BO,ao] at hcard_ws
   match zs,ao with
   | [z1,z2],_ =>
    have bn:∃ isU1 isU2 s1 i7,
      isU1.toNat+isU2.toNat ≤ nb.toNat /\
      r8 (e6 M) (f4 M) isU1 (ws.map J.tt).toFinset z1 s1 /\
      r8 (e6 M) (f4 M) isU2 s1 z2 i7/\i7={target}:=by
     rcases h with ⟨s1,⟨hs1,⟨i7,⟨ap,ai⟩ | ⟨bp,ap,ai⟩⟩⟩ | ⟨bq,hs1,⟨i7,⟨ap,ai⟩ | ⟨bp,ap,ai⟩⟩⟩⟩
     . exact ⟨false,false,s1,i7,by simp,hs1,ap,ai⟩
     . exact ⟨false,true,s1,i7,by simp;omega,hs1,ap,ai⟩
     . exact ⟨true,false,s1,i7,by simp;omega,hs1,ap,ai⟩
     . exact ⟨true,true,s1,i7,by cases nb <;> simp at bq bp,hs1,ap,ai⟩
    obtain ⟨isU1,isU2,s1,i7,aa,⟨A1,rest1,s,ba,hs0,rfl⟩,⟨A2,rest2,o,b2,hs1,rfl⟩,ai⟩:=bn;have bl:z2 ∉ rest2:=fun hm=>b2 (hs1 ▸ AR _ hm);have bm:rest2=∅:=by
     have hc:=congrArg FQ ai;rw [AJ bl,BN] at hc;exact Finset.card_eq_zero.mp (by omega)
    subst bm;have hz2g:z2=target:=DO (by simpa using ai)
    subst z2;have hs1':insert z1 rest1=A2:=by simpa using hs1
    have aj:z1 ∉ rest1:=fun hm=>ba (hs0 ▸ AR _ hm);have av:ws≠[]:=by
     intro he;subst he;simp only [List.map_nil,List.toFinset_nil] at hs0
     cases isU1
     . rcases s with ⟨a,_,_,rfl,_⟩
       exact absurd (hs0 ▸ AU _ (by simp):a ∈ (∅:Finset ℕ)) (EF a)
     . rcases s with ⟨a,rfl,_⟩
       exact absurd (hs0 ▸ AU _ (by simp):a ∈ (∅:Finset ℕ)) (EF a)
    match ws,hcard_ws,av with
    | [x],_,_ =>
     have ak:({x.tt}:Finset ℕ)=A1 ∪ rest1:=by simpa using hs0
     cases isU1 with
     | false =>
      exfalso;rcases s with ⟨a,b,ay,rfl,_⟩;have ha:a ∈ ({x.tt}:Finset ℕ):=ak ▸ AU _ (by simp)
      have hb:b ∈ ({x.tt}:Finset ℕ):=ak ▸ AU _ (by simp)
      simp only [AS] at ha hb;exact ay (ha.trans hb.symm)
     | true =>
      rcases s with ⟨a,rfl,ah⟩
      have bo:x.tt=a:=(Finset.mem_singleton.mp (ak ▸ AU _ (by simp))).symm
      have e:z1=M^^^a:=Finset.mem_singleton.mp (Finset.mem_filter.mp ah).1;have al:rest1 ⊆ {a}:=fun u hu=>by
       have:u ∈ ({x.tt}:Finset ℕ):=ak ▸ AR _ hu
       simpa [bo] using this
      cases isU2 with
      | false =>
       exfalso;rcases o with ⟨u,v,ab,rfl,m⟩;have an:({u,v}:Finset ℕ) ⊆ {z1,a}:=hs1' ▸ BG z1 al;have hu:u=z1\/u=a:=by simpa using an (by simp)
       have hv:v=z1\/v=a:=by simpa using an (by simp)
       have l:(u=z1/\v=a)\/(u=a/\v=z1):=by
        rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
         first | exact absurd rfl ab | exact AL ⟨rfl,rfl⟩ | exact AI ⟨rfl,rfl⟩
       have hza:=j a (bo ▸ aq x (by simp))
       simp only [e6,BF,AY,AS] at m
       rcases l with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
       . rcases m.1 with h | h
         . exact bg (h.trans (e ▸ hza.1))
         . exact bf (h.trans (e ▸ hza.2))
       . rcases m.1 with h | h
         . exact bg (h.trans (BQ _ _ ▸ e ▸ hza.1))
         . exact bf (h.trans (BH _ _ ▸ e ▸ hza.2))
      | true =>
       cases nb <;> simp at aa
    | [x,y],_,_ =>
     have hndxy:x.tt≠y.tt:=by simpa using (List.nodup_cons.mp bh).1
     have b0:({x.tt,y.tt}:Finset ℕ)=A1 ∪ rest1:=by simpa using hs0
     have i:∀ u,u ∈ A1 ∪ rest1->u=x.tt\/u=y.tt:=fun u hu=>by
      rw [← b0] at hu;simpa only [AY,AS] using hu
     cases isU1 with
     | false =>
      rcases s with ⟨a,b,ay,rfl,ah⟩
      have ax:(a=x.tt/\b=y.tt)\/(a=y.tt/\b=x.tt):=by
       have ha:=i a (AU _ (by simp))
       have hb:=i b (AU _ (by simp))
       rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
        first | exact absurd rfl ay | exact AL ⟨rfl,rfl⟩ | exact AI ⟨rfl,rfl⟩
      have ae:z1=x.tt&&&y.tt\/z1=x.tt|||y.tt:=by
       simp only [e6,BF,AY,AS] at ah
       rcases ax with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
       . exact ah.1
       . rcases ah.1 with h | h
         . left;rw [h,BQ]
         . right;rw [h,BH]
      cases isU2 with
      | false =>
       rcases o with ⟨u,v,ab,rfl,m⟩
       have z:z1=u\/z1=v:=by
        have:z1 ∈ ({u,v}:Finset ℕ):=hs1' ▸ BS _ _
        simpa using this
       have a2:∃ w,(w=x.tt\/w=y.tt)/\((u=z1/\v=w)\/(u=w/\v=z1)):=by
        rcases z with rfl | rfl
        . have hv:v ∈ rest1:=(Finset.mem_insert.mp (hs1'.symm ▸ (by simp:v ∈ ({z1,v}:Finset ℕ)))).resolve_left ab.symm
          exact ⟨v,i v (AR _ hv),AL ⟨rfl,rfl⟩⟩
        . have hu:u ∈ rest1:=(Finset.mem_insert.mp (hs1'.symm ▸ (by simp:u ∈ ({u,z1}:Finset ℕ)))).resolve_left ab
          exact ⟨u,i u (AR _ hu),AI ⟨rfl,rfl⟩⟩
       obtain ⟨w,hw,ac⟩:=a2;simp only [e6,BF,AY,AS] at m;have am:target=z1&&&w\/target=z1|||w:=by
        rcases ac with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        . exact m.1
        . rcases m.1 with h | h
          . left;rw [h,BQ]
          . right;rw [h,BH]
       have f:∀ p q:ℕ,(p&&&q)&&&p=p&&&q/\(p&&&q)|||p=p /\
         (p|||q)&&&p=p/\(p|||q)|||p=p|||q:=fun p q=>by
        refine ⟨?_,?_,?_,?_⟩ <;> (apply AH;intro r;simp only [AK,AQ];cases p.testBit r <;> cases q.testBit r <;> rfl)
       simp only [x9,d7,AF,BP,i5,i1]
       rcases ae with rfl | rfl <;> rcases hw with rfl | rfl <;> rcases am with h | h
       . right;right;left;rw [h,(f x.tt y.tt).1]
       . left;rw [h,(f x.tt y.tt).2.1]
       . right;right;left;rw [h,BQ x.tt y.tt,(f y.tt x.tt).1,BQ]
       . right;left;rw [h,BQ x.tt y.tt,(f y.tt x.tt).2.1]
       . left;rw [h,(f x.tt y.tt).2.2.1]
       . right;right;right;left;rw [h,(f x.tt y.tt).2.2.2]
       . right;left;rw [h,BH x.tt y.tt,(f y.tt x.tt).2.2.1]
       . right;right;right;left;rw [h,BH x.tt y.tt,(f y.tt x.tt).2.2.2,BH]
      | true =>
       cases nb with
       | false=>simp at aa
       | true =>
        rcases o with ⟨u,rfl,m⟩
        have b1:z1=u:=Finset.mem_singleton.mp (hs1' ▸ BS z1 rest1);have ad:z1=M^^^target:=by
         have h1:=Finset.mem_singleton.mp (Finset.mem_filter.mp m).1;rw [← b1] at h1
         have:=congrArg (M^^^·) h1;simpa [← EN] using this.symm
        simp only [x9,d7,AF,BP,i5,i1,u4]
        rcases ae with he | he
        . right;right;right;right;left;exact he.symm.trans ad
        . right;right;right;right;right;left;exact he.symm.trans ad
     | true =>
      cases nb with
      | false=>simp at aa
      | true =>
       cases isU2 with
       | true=>simp at aa
       | false =>
        rcases s with ⟨a,rfl,ah⟩
        rcases o with ⟨u,v,ab,rfl,m⟩
        have bd:a=x.tt\/a=y.tt:=i a (AU _ (by simp))
        have e:z1=M^^^a:=Finset.mem_singleton.mp (Finset.mem_filter.mp ah).1;have z:z1=u\/z1=v:=by
         have:z1 ∈ ({u,v}:Finset ℕ):=hs1' ▸ BS _ _
         simpa using this
        have a2:∃ w,(w=x.tt\/w=y.tt)/\((u=z1/\v=w)\/(u=w/\v=z1)):=by
         rcases z with rfl | rfl
         . have hv:v ∈ rest1:=(Finset.mem_insert.mp (hs1'.symm ▸ (by simp:v ∈ ({z1,v}:Finset ℕ)))).resolve_left ab.symm
           exact ⟨v,i v (AR _ hv),AL ⟨rfl,rfl⟩⟩
         . have hu:u ∈ rest1:=(Finset.mem_insert.mp (hs1'.symm ▸ (by simp:u ∈ ({u,z1}:Finset ℕ)))).resolve_left ab
           exact ⟨u,i u (AR _ hu),AI ⟨rfl,rfl⟩⟩
        obtain ⟨w,hw,ac⟩:=a2;simp only [e6,BF,AY,AS] at m;have am:target=z1&&&w\/target=z1|||w:=by
         rcases ac with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
         . exact m.1
         . rcases m.1 with h | h
           . left;rw [h,BQ]
           . right;rw [h,BH]
        simp only [x9,d7,AF,BP,i5,i1,u4]
        rcases bd with rfl | rfl <;> rcases hw with rfl | rfl
        . exfalso
          have hza:=j x.tt (aq x (by simp))
          rcases am with h | h
          . exact bg (h.trans (e ▸ hza.1))
          . exact bf (h.trans (e ▸ hza.2))
        . rcases am with h | h
          . right;right;right;right;right;right;left;exact (e ▸ h).symm
          . right;right;right;right;right;right;right;left;exact (e ▸ h).symm
        . rcases am with h | h
          . right;right;right;right;right;right;right;right;left;rw [BQ];exact (e ▸ h).symm
          . right;right;right;right;right;right;right;right;right;rw [BH];exact (e ▸ h).symm
        . exfalso
          have hza:=j y.tt (aq y (by simp))
          rcases am with h | h
          . exact bg (h.trans (e ▸ hza.1))
          . exact bf (h.trans (e ▸ hza.2))
    | [x,y,w],_,_ =>
     have ar:x.tt≠y.tt/\x.tt≠w.tt/\y.tt≠w.tt:=by
      have h1:=List.nodup_cons.mp bh;have h2:=List.nodup_cons.mp h1.2;exact ⟨fun he=>h1.1 (by simp [he]),fun he=>h1.1 (by simp [he]),fun he=>h2.1 (by simp [he])⟩
     have az:({x.tt,y.tt,w.tt}:Finset ℕ)=A1 ∪ rest1:=by simpa using hs0
     have ag:(A1 ∪ rest1).card=3:=by
      rw [← az,AJ (by simp [ar.1,ar.2.1]),
        AJ (by simp [ar.2.2]),BN]
     cases isU1 with
     | true =>
      exfalso;rcases s with ⟨a,rfl,_⟩;have af:rest1.card ≤ 1:=by
       cases isU2
       . rcases o with ⟨u,v,ab,rfl,_⟩
         have bj:(insert z1 rest1).card=2:=by rw [hs1',ER ab]
         rw [AJ aj] at bj;omega
       . rcases o with ⟨u,rfl,_⟩
         have bk:(insert z1 rest1).card=1:=by rw [hs1',BN]
         rw [AJ aj] at bk;omega
      have hu:=BW ({a}:Finset ℕ) rest1;rw [BN] at hu;omega
     | false =>
      rcases s with ⟨a,b,ay,rfl,ah⟩
      cases isU2 with
      | true =>
       exfalso;rcases o with ⟨u,rfl,_⟩;have bk:(insert z1 rest1).card=1:=by rw [hs1',BN]
       rw [AJ aj] at bk;have hr0:rest1.card=0:=by omega
       have hu:=BW ({a,b}:Finset ℕ) rest1;have h2:=BZ a {b};simp at h2;omega
      | false =>
       rcases o with ⟨u,v,ab,rfl,m⟩
       have af:rest1.card=1:=by
        have bj:(insert z1 rest1).card=2:=by rw [hs1',ER ab]
        rw [AJ aj] at bj;omega
       obtain ⟨c,bb⟩:=Finset.card_eq_one.mp af;subst bb;have l:(u=z1/\v=c)\/(u=c/\v=z1):=by
        have h1:u ∈ ({z1,c}:Finset ℕ):=hs1' ▸ by simp
        have h2:v ∈ ({z1,c}:Finset ℕ):=hs1' ▸ by simp
        simp only [AY,AS] at h1 h2
        rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;>
         first | exact absurd rfl ab | exact AL ⟨rfl,rfl⟩ | exact AI ⟨rfl,rfl⟩
       have au:({a,b,c}:Finset ℕ)={x.tt,y.tt,w.tt}:=by
        rw [az];ext q;simp only [DQ,AY,AS];tauto
       have be:a≠c:=by
        intro he;subst he
        have:({a,b}:Finset ℕ) ∪ {a}={a,b}:=by ext q;simp
        rw [this] at ag;have:=BZ a {b};simp at this;omega
       have bc:b≠c:=by
        intro he;subst he
        have:({a,b}:Finset ℕ) ∪ {b}={a,b}:=by ext q;simp
        rw [this] at ag;have:=BZ a {b};simp at this;omega
       have aw:(c=w.tt/\((a=x.tt/\b=y.tt)\/(a=y.tt/\b=x.tt))) \/
              (c=y.tt/\((a=x.tt/\b=w.tt)\/(a=w.tt/\b=x.tt))) \/
              (c=x.tt/\((a=y.tt/\b=w.tt)\/(a=w.tt/\b=y.tt))):=by
        have ha:a ∈ ({x.tt,y.tt,w.tt}:Finset ℕ):=au ▸ by simp
        have hb:b ∈ ({x.tt,y.tt,w.tt}:Finset ℕ):=au ▸ by simp
        have hc':c ∈ ({x.tt,y.tt,w.tt}:Finset ℕ):=au ▸ by simp
        simp only [AY,AS] at ha hb hc'
        rcases hc' with rfl | rfl | rfl <;> rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
         first
         | exact absurd rfl ay
         | exact absurd rfl be
         | exact absurd rfl bc
         | exact AL ⟨rfl,AL ⟨rfl,rfl⟩⟩
         | exact AL ⟨rfl,AI ⟨rfl,rfl⟩⟩
         | exact AI (AL ⟨rfl,AL ⟨rfl,rfl⟩⟩)
         | exact AI (AL ⟨rfl,AI ⟨rfl,rfl⟩⟩)
         | exact AI (AI ⟨rfl,AL ⟨rfl,rfl⟩⟩)
         | exact AI (AI ⟨rfl,AI ⟨rfl,rfl⟩⟩)
       simp only [e6,BF,AY,AS] at ah m;have am:target=z1&&&c\/target=z1|||c:=by
        rcases l with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        . exact m.1
        . rcases m.1 with h | h
          . left;rw [h,BQ]
          . right;rw [h,BH]
       simp only [x9,d7,AF,BP,i5,i1];have bi:∀ p q r:ℕ,(p&&&q)&&&r=(q&&&p)&&&r/\(p|||q)|||r=(q|||p)|||r /\
         (p&&&r)&&&q=(p&&&q)&&&r/\(q&&&r)&&&p=(p&&&q)&&&r /\
         (p|||r)|||q=(p|||q)|||r/\(q|||r)|||p=(p|||q)|||r:=fun p q r=>by
        refine ⟨?_,?_,?_,?_,?_,?_⟩ <;>
         (apply AH;intro k;simp only [AK,AQ];
          cases p.testBit k <;> cases q.testBit k <;> cases r.testBit k <;> rfl)
       rcases aw with ⟨rfl,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ | ⟨rfl,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ | ⟨rfl,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ <;>
        rcases ah.1 with rfl | rfl <;> rcases am with h | h
       all_goals
        try (rw [BQ y.tt x.tt] at h)
        try (rw [BH y.tt x.tt] at h)
        try (rw [BQ w.tt x.tt] at h)
        try (rw [BH w.tt x.tt] at h)
        try (rw [BQ w.tt y.tt] at h)
        try (rw [BH w.tt y.tt] at h)
        try (rw [(bi x.tt y.tt w.tt).2.2.1] at h)
        try (rw [(bi x.tt y.tt w.tt).2.2.2.1] at h)
        try (rw [(bi x.tt y.tt w.tt).2.2.2.2.1] at h)
        try (rw [(bi x.tt y.tt w.tt).2.2.2.2.2] at h)
        simp [← h]
    | _::_::_::_::_,hc,_=>simp only [BE] at hc;omega
def g8 (ws:List J) (l:ℕ):ℕ:=(ws.map fun w=>b9 w.c l).sum
lemma Ya {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  {ws:List J} (f:(ws.map J.tt).Nodup) (h:∀ w ∈ ws,d6 M pairs lanes w)
  {l:ℕ} (hl:l < lanes.length) :
  g8 ws l ≤ ((ws.map J.tt).toFinset.filter (fun t=>f3 (lanes.getD l (0,0)).1 t=true)).card:=by
 induction ws with
 | nil=>simp [g8]
 | cons w rest ih =>
  have hnd':=List.nodup_cons.mp f;have hwf_w:=h w (by simp)
  have e:∀ x ∈ rest,d6 M pairs lanes x:=fun x hx=>h x (CL _ hx);have iht:=ih hnd'.2 e;have ⟨hc1,j⟩:=(r4 hwf_w).2 l hl;simp only [g8,BV,DE,CV,DN]
  have i:w.tt ∉ (rest.map J.tt).toFinset.filter (fun t=>f3 (lanes.getD l (0,0)).1 t=true) :=
   fun hm=>hnd'.1 (List.mem_toFinset.mp (Finset.mem_filter.mp hm).1)
  by_cases hf:f3 (lanes.getD l (0,0)).1 w.tt=true
  . simp only [hf,↓reduceIte,AJ i];unfold g8 at iht;omega
  . have k:b9 w.c l=0:=by
     by_contra hne;exact hf (j (by omega))
    simp only [hf,k,Nat.zero_add];exact iht
def r9 (avM_fn:ℕ->Finset ℕ) (lanes:List (ℕ×ℕ)) (k nu pz:ℕ) (ws:List J):Prop :=
 pz < 64^lanes.length /\
 ∀ l < lanes.length,
  let M_l:=(lanes.getD l (0,0)).1
  let lb_l:=(lanes.getD l (0,0)).2
  b9 pz l ≤ 62 /\
  ∃ u un:ℕ,∃ av:Finset ℕ,
   un+nu ≤ 1 /\
   l8 (e6 M_l) (f4 M_l) u un (avM_fn M_l) av /\
   (∀ w ∈ ws,j2 M_l av (w.tt&&&M_l)) /\
   b9 pz l+lb_l+g8 ws l=32+u+k
lemma Yj {avM_fn:ℕ->Finset ℕ} {lanes:List (ℕ×ℕ)} {k e nu2 pz:ℕ} {ws:List J}
  (h:r9 avM_fn lanes k nu2 pz ws) (hle:e ≤ nu2) :
  r9 avM_fn lanes k e pz ws:=by
 refine ⟨h.1,fun l hl=>?_⟩;obtain ⟨j,u,un,av,hun,hr,i,f⟩:=h.2 l hl;exact ⟨j,u,un,av,by omega,hr,i,f⟩
lemma F9 {M target:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (q:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1 ≤ p.2/\¬ j7 (e6 p.1) (f4 p.1) (target&&&p.1) (p.2 - 1) 1 (avM_fn p.1))
  {k nu pz:ℕ} {zs:List ℕ} {ws:List J}
  (a2:(ws.map J.tt).Nodup) (v:∀ w ∈ ws,d6 M pairs lanes w)
  (i:r9 avM_fn lanes k nu pz ws)
  (y:i4 (e6 M) (f4 M) target nu zs (ws.map J.tt).toFinset) (hle:zs.length ≤ k) :
  pz&&&g7 lanes.length=g7 lanes.length:=by
 rw [y9 lanes.length pz i.1];intro l hl;have r:lanes.getD l (0,0) ∈ lanes:=by
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl];exact BM hl
 obtain ⟨e,n,j,hlb1,z⟩:=q _ r;obtain ⟨_,u,un,av,x,o,f,heq⟩:=i.2 l hl;have h:∀ t ∈ (ws.map J.tt).toFinset,j2 (lanes.getD l (0,0)).1 av (t&&&(lanes.getD l (0,0)).1):=by
  intro t ht;obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp ht);exact f w hw
 obtain ⟨m,hm_le,s⟩:=Bk e n j zs nu (ws.map J.tt).toFinset av y h;have hb_all:=Cf o s;have hge_lb:(lanes.getD l (0,0)).2 ≤ u+m:=by
  by_contra hlt
  exact z (J3 hb_all (by omega) x)
 have hfc:=Ya a2 v hl;omega
lemma Xw {j m i:ℕ} {d:Bool} {e sz ls pz:ℕ} {ws l:List J} {a b:J} :
  ∀ (l1 k:List J) (accCut:ℕ) (f:List J) (c:h9),
   (c ∈ j3 j m i d e sz ls pz ws a b (e4 d a) (e4 d b)
      (AC accCut (c0 d l1)) (g9 l (l1.reverse++k) f) f false \/
    c ∈ j3 j m i d e sz ls pz ws a b (e4 d a) (e4 d b)
      (AC accCut (c0 d l1)) (g9 l (l1.reverse++k) f) f true) ->
   c ∈ j6 j m i d e sz ls pz ws a (e4 d a) l (l1++(b::f)) k accCut:=by
 intro l1;induction l1 with
 | nil =>
  intro k accCut f c hc;simp only [EB,j6,CI,ES,A3,i1,DK] at hc ⊢
  rcases hc with h | h
  . exact AL (AL h)
  . exact AL (AI h)
 | cons y ys ih =>
  intro k accCut f c hc;simp only [DS,j6,CI];right;apply ih (y::k) (AC accCut (e4 d y)) f c;simpa [BD,BC,m8,i1,CG] using hc
lemma Xx {i k h:ℕ} {d:Bool} {f sz ls pz:ℕ} {ws:List J} {a b:J} :
  ∀ (l0 j:List J) (accCut:ℕ) (l1 e:List J) (c:h9),
   (c ∈ j3 i k h d f sz ls pz ws a b (e4 d a) (e4 d b)
      (AC (AC accCut (c0 d l0)) (c0 d l1)) (g9 (l0.reverse++j) l1.reverse e) e false \/
    c ∈ j3 i k h d f sz ls pz ws a b (e4 d a) (e4 d b)
      (AC (AC accCut (c0 d l0)) (c0 d l1)) (g9 (l0.reverse++j) l1.reverse e) e true) ->
   c ∈ i3 i k h d f sz ls pz ws (l0++(a::(l1++(b::e)))) j accCut:=by
 intro l0;induction l0 with
 | nil =>
  intro j accCut l1 e c hc;simp only [EB,i3,CI,ES,A3,i1,DK] at hc ⊢;left;exact Xw l1 [] accCut e c (by simpa using hc)
 | cons y ys ih =>
  intro j accCut l1 e c hc;simp only [DS,i3,CI];right;apply ih (y::j) (AC accCut (e4 d y)) l1 e c;simpa [BD,BC,m8,i1,CG] using hc
lemma Zc {j k h:ℕ} {e sz ls pz:ℕ} {ws:List J} {a:J} :
  ∀ (l0 i:List J) (accCut:ℕ) (f:List J) (c:h9),
   c ∈ D3 j k h e sz ls pz ws a (AC accCut (c0 false l0)) ((l0.reverse++i).reverse++f) f ->
   c ∈ v7 j k h e sz ls pz ws (l0++(a::f)) i accCut:=by
 intro l0;induction l0 with
 | nil =>
  intro i accCut f c hc;simp only [EB,v7,CI,ES,A3,i1,DK] at hc ⊢;left;exact hc
 | cons y ys ih =>
  intro i accCut f c hc;simp only [DS,v7,CI];right;apply ih (y::i) (AC accCut y.s0) f c;simpa [BD,BC,m8,e4,i1,CG] using hc
lemma Cm {l1 l2:List J} (hp:l1.Perm l2) (l:ℕ):g8 l1 l=g8 l2 l :=
 (hp.map _).sum_eq
lemma Xj {M:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  {k nu pz:ℕ} {ws r:List J} {a b nw:J} (j:Bool)
  (i:d6 M pairs lanes a) (m:d6 M pairs lanes b)
  (p:nw.tt=if j then a.tt|||b.tt else a.tt&&&b.tt)
  (ac:nw.c=(if j then a.a&&&b.a else a.a|||b.a)|||(if j then a.b|||b.b else a.b&&&b.b))
  (al:nw.tt ∈ e6 M a.tt b.tt)
  (s:ws.Perm (a::b::r))
  (ae:r9 avM_fn lanes (k+1) nu pz ws)
  (ai:∀ l < lanes.length,32 ≤ b9 pz l)
  (z y:Bool) :
  let pz0:=(pz+(a.c&&&b.c)) - nw.c
  let pz':=match z,y with
   | false,false=>pz0
   | true,false=>pz0 - a.c
   | false,true=>pz0 - b.c
   | true,true=>(pz0 - a.c) - b.c
  let cws:=match z,y with
   | false,false=>nw::r
   | true,false=>nw::a::r
   | false,true=>nw::b::r
   | true,true=>nw::a::b::r
  r9 avM_fn lanes k nu pz' cws /\
  (pz0 < 64^lanes.length/\∀ l < lanes.length,b9 pz0 l ≤ 62 /\
   b9 pz0 l+b9 nw.c l=b9 pz l+b9 (a.c&&&b.c) l):=by
 have hac_bl:=r4 i;have hbc_bl:=r4 m;have ag:a.c&&&b.c < 64^lanes.length:=v0 hac_bl.1;have ak:nw.c < 64^lanes.length:=by
  rw [ac];cases j <;> simp only [↓reduceIte,AB]
  . exact u5 (u5 i.ha.1 m.ha.1) (v0 i.hb.1)
  . exact u5 (v0 i.ha.1) (u5 i.hb.1 m.hb.1)
 have t:∀ l < lanes.length,b9 nw.c l ≤ 1:=by
  intro l hl;rw [ac];have h1:=(i.ha.2 l hl).1;have h2:=(i.hb.2 l hl).1;have h3:=(m.ha.2 l hl).1;have h4:=(m.hb.2 l hl).1
  cases j <;> simp only [↓reduceIte,AB,w3,r7]
  . exact Zg h1 h2 h3 h4
  . exact Zl h1 h2 h3 h4
 have ad:∀ l < lanes.length,b9 (a.c&&&b.c) l ≤ 1:=by
  intro l hl;rw [w3];have h1:=(hac_bl.2 l hl).1;have h2:=(hbc_bl.2 l hl).1;exact (K0 h1 h2).1
 have hadd:=Q9 lanes.length pz (a.c&&&b.c) ae.1 ag (fun l hl=>by
  have:=(ae.2 l hl).1;have:=ad l hl;omega)
 have hsub0:=l5 lanes.length (pz+(a.c&&&b.c)) nw.c hadd.1 ak (fun l hl=>by
  rw [hadd.2 l hl];have:=ai l hl;have:=t l hl;omega)
 have hcl:=Xt i m j;have e:∀ l < lanes.length,b9 ((pz+(a.c&&&b.c)) - nw.c) l ≤ 62 /\
   31 ≤ b9 ((pz+(a.c&&&b.c)) - nw.c) l /\
   b9 ((pz+(a.c&&&b.c)) - nw.c) l+b9 nw.c l=b9 pz l+b9 (a.c&&&b.c) l:=by
  intro l hl;rw [hsub0.2 l hl,hadd.2 l hl];have h62:=(ae.2 l hl).1;have h32:=ai l hl;have hcz:=t l hl;have hle_cz:b9 (a.c&&&b.c) l ≤ b9 nw.c l:=by rw [ac];exact hcl l hl
  omega
 have h:∀ l (hl:l < lanes.length),
   let M_l:=(lanes.getD l (0,0)).1
   let lb_l:=(lanes.getD l (0,0)).2
   ∃ u' un':ℕ,∃ av':Finset ℕ,
    un'+nu ≤ 1 /\
    l8 (e6 M_l) (f4 M_l) u' un' (avM_fn M_l) av' /\
    (∀ w ∈ (nw::a::b::r),j2 M_l av' (w.tt&&&M_l)) /\
    b9 ((pz+(a.c&&&b.c)) - nw.c) l+lb_l+g8 (nw::r) l=32+u'+k:=by
  intro l hl;obtain ⟨_,u,un,av,v,ab,f,ah⟩:=ae.2 l hl;have o:a ∈ ws:=s.mem_iff.mpr (by simp)
  have n:b ∈ ws:=s.mem_iff.mpr (by simp)
  have aa:∀ x ∈ r,x ∈ ws:=fun x hx=>s.mem_iff.mpr (by simp [hx])
  have hsum_ws:g8 ws l=b9 a.c l+b9 b.c l+g8 r l:=by
   rw [Cm s l];simp only [g8,BV,DE];omega
  have hsum_nwr:g8 (nw::r) l=b9 nw.c l+g8 r l:=by
   simp only [g8,BV,DE]
  have ⟨_,_,af⟩:=e l hl;have hca1:=(hac_bl.2 l hl).1;have hcb1:=(hbc_bl.2 l hl).1
  by_cases q:b9 a.c l=0/\b9 b.c l=0
  . rcases Bv av (f a o) (f b n) al with a2 | ⟨a',ha',b',hb',hab',hz'⟩
    . refine ⟨u+1,un,av,v,Bq ab,?_,?_⟩
      . intro w hw;simp only [CH] at hw
        rcases hw with rfl | an | am | ap
        . exact a2
        . rw [an];exact f a o
        . rw [am];exact f b n
        . exact f w (aa w ap)
      . have ar:b9 (a.c&&&b.c) l=0:=by rw [w3,q.1,q.2];rfl
        omega
    . refine ⟨u+1,un,insert (nw.tt&&&(lanes.getD l (0,0)).1) av,v,Bt ab ha' hb' hab' hz',?_,?_⟩
      . intro w hw;simp only [CH] at hw
        rcases hw with rfl | an | am | ap
        . exact AI (AI (BS _ _))
        . rw [an];rcases f a o with h0 | h1 | hm
          . exact AL h0
          . exact AI (AL h1)
          . exact AI (AI (BT hm))
        . rw [am];rcases f b n with h0 | h1 | hm
          . exact AL h0
          . exact AI (AL h1)
          . exact AI (AI (BT hm))
        . rcases f w (aa w ap) with h0 | h1 | hm
          . exact AL h0
          . exact AI (AL h1)
          . exact AI (AI (BT hm))
      . have ar:b9 (a.c&&&b.c) l=0:=by rw [w3,q.1,q.2];rfl
        omega
  . have aq:b9 a.c l=1\/b9 b.c l=1:=by omega
    have a2:j2 (lanes.getD l (0,0)).1 av (nw.tt&&&(lanes.getD l (0,0)).1):=by
     rcases aq with hca | hcb
     . rcases (v2 _ _).mp ((hac_bl.2 l hl).2 hca) with h0 | h1
       . rw [p];cases j <;> simp only [↓reduceIte,AB]
         . rw [u0,h0];left;simp
         . rw [u6,h0,FA];exact f b n
       . rw [p];cases j <;> simp only [↓reduceIte,AB]
         . rw [u0,h1,BQ,BU,CB];exact f b n
         . rw [u6,h1,BH,z4 (by rw [BU,CB])];right;left;rfl
     . rcases (v2 _ _).mp ((hbc_bl.2 l hl).2 hcb) with h0 | h1
       . rw [p];cases j <;> simp only [↓reduceIte,AB]
         . rw [u0,h0];left;simp
         . rw [u6,h0,DK];exact f a o
       . rw [p];cases j <;> simp only [↓reduceIte,AB]
         . rw [u0,h1,BU,CB];exact f a o
         . rw [u6,h1,z4 (by rw [BU,CB])];right;left;rfl
    refine ⟨u,un,av,v,ab,?_,?_⟩
    . intro w hw;simp only [CH] at hw
      rcases hw with rfl | an | am | ap
      . exact a2
      . rw [an];exact f a o
      . rw [am];exact f b n
      . exact f w (aa w ap)
    . have hrel:=(Zf hca1 hcb1).2 aq
      rw [w3] at af;omega
 refine ⟨?_,hsub0.1,fun l hl=>⟨(e l hl).1,(e l hl).2.2⟩⟩
 cases z <;> cases y
 . refine ⟨hsub0.1,fun l hl=>?_⟩
   obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=h l hl;exact ⟨(e l hl).1,u',un',av',hun',hr',fun w hw=>hav' w (by simp only [CH] at hw ⊢;tauto),heq'⟩
 . have hsb:=l5 lanes.length ((pz+(a.c&&&b.c)) - nw.c) b.c hsub0.1 hbc_bl.1
    (fun l hl=>by have:=(e l hl).2.1;have:=(hbc_bl.2 l hl).1;omega)
   refine ⟨hsb.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=h l hl;have h62:=(e l hl).1;have h31:=(e l hl).2.1;have hcb:=(hbc_bl.2 l hl).1;rw [hsb.2 l hl]
   refine ⟨by omega,u',un',av',hun',hr',fun w hw=>hav' w (by simp only [CH] at hw ⊢;tauto),?_⟩
   have ao:g8 (nw::b::r) l=b9 b.c l+g8 (nw::r) l:=by
    simp only [g8,BV,DE];omega
   dsimp only at heq' ⊢;rw [ao];omega
 . have hsa:=l5 lanes.length ((pz+(a.c&&&b.c)) - nw.c) a.c hsub0.1 hac_bl.1
    (fun l hl=>by have:=(e l hl).2.1;have:=(hac_bl.2 l hl).1;omega)
   refine ⟨hsa.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=h l hl;have h62:=(e l hl).1;have h31:=(e l hl).2.1;have hca:=(hac_bl.2 l hl).1;rw [hsa.2 l hl]
   refine ⟨by omega,u',un',av',hun',hr',fun w hw=>hav' w (by simp only [CH] at hw ⊢;tauto),?_⟩
   have ao:g8 (nw::a::r) l=b9 a.c l+g8 (nw::r) l:=by
    simp only [g8,BV,DE];omega
   dsimp only at heq' ⊢;rw [ao];omega
 . have hsa:=l5 lanes.length ((pz+(a.c&&&b.c)) - nw.c) a.c hsub0.1 hac_bl.1
    (fun l hl=>by have:=(e l hl).2.1;have:=(hac_bl.2 l hl).1;omega)
   have hsab:=l5 lanes.length (((pz+(a.c&&&b.c)) - nw.c) - a.c) b.c hsa.1 hbc_bl.1
    (fun l hl=>by rw [hsa.2 l hl];have:=(e l hl).2.1;have:=(hac_bl.2 l hl).1;have:=(hbc_bl.2 l hl).1;omega)
   refine ⟨hsab.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=h l hl;have h62:=(e l hl).1;have h31:=(e l hl).2.1;have hca:=(hac_bl.2 l hl).1;have hcb:=(hbc_bl.2 l hl).1;rw [hsab.2 l hl,hsa.2 l hl]
   refine ⟨by omega,u',un',av',hun',hr',hav',?_⟩
   have ao:g8 (nw::a::b::r) l=b9 a.c l+b9 b.c l+g8 (nw::r) l:=by
    simp only [g8,BV,DE];omega
   dsimp only at heq' ⊢;rw [ao];omega
lemma Xo {M:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (t:∀ p ∈ lanes,p.1&&&M=p.1)
  {k pz:ℕ} {ws r:List J} {a nw:J}
  (ab:d6 M pairs lanes a)
  (y:nw.tt=M^^^a.tt) (ac:nw.c=a.c)
  (v:nw.tt ∈ f4 M a.tt)
  (s:ws.Perm (a::r))
  (j:r9 avM_fn lanes (k+1) 1 pz ws)
  (h:∀ l < lanes.length,32 ≤ b9 pz l)
  (m:Bool) :
  let pz0:=pz - a.c
  let pz':=if m then pz0 - a.c else pz0
  let cws:=if m then nw::a::r else nw::r
  r9 avM_fn lanes k 0 pz' cws /\
  (pz0 < 64^lanes.length/\∀ l < lanes.length,b9 pz0 l ≤ 62/\b9 pz0 l=b9 pz l - b9 a.c l):=by
 have hac_bl:=r4 ab;have hsub0:=l5 lanes.length pz a.c j.1 hac_bl.1 (fun l hl=>by
  have:=h l hl;have:=(hac_bl.2 l hl).1;omega)
 have f:∀ l (hl:l < lanes.length),
   let M_l:=(lanes.getD l (0,0)).1
   let lb_l:=(lanes.getD l (0,0)).2
   ∃ u' un':ℕ,∃ av':Finset ℕ,
    un'+0 ≤ 1 /\
    l8 (e6 M_l) (f4 M_l) u' un' (avM_fn M_l) av' /\
    (∀ w ∈ (nw::a::r),j2 M_l av' (w.tt&&&M_l)) /\
    b9 (pz - a.c) l+lb_l+g8 (nw::r) l=32+u'+k:=by
  intro l hl;have aa:lanes.getD l (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl];exact BM hl
  obtain ⟨_,u,un,av,ad,q,e,ae⟩:=j.2 l hl;have i:a ∈ ws:=s.mem_iff.mpr (by simp)
  have o:∀ x ∈ r,x ∈ ws:=fun x hx=>s.mem_iff.mpr (by simp [hx])
  have hsum_ws:g8 ws l=b9 a.c l+g8 r l:=by
   rw [Cm s l];simp only [g8,BV,DE]
  have hsum_nwr:g8 (nw::r) l=b9 a.c l+g8 r l:=by
   simp only [g8,BV,DE,ac]
  have hca1:=(hac_bl.2 l hl).1;have h32:=h l hl;rw [hsub0.2 l hl]
  by_cases hca0:b9 a.c l=0
  . rcases Bw (t _ aa) av (e a i) v with n | ⟨a',ha',hz'⟩
    . refine ⟨u+1,un,av,by omega,Bq q,?_,by omega⟩
      intro w hw;simp only [CH] at hw
      rcases hw with rfl | z | a2
      . exact n
      . rw [z];exact e a i
      . exact e w (o w a2)
    . refine ⟨u+1,un+1,insert (nw.tt&&&(lanes.getD l (0,0)).1) av,by omega,Bu q ha' hz',?_,by omega⟩
      intro w hw;simp only [CH] at hw
      rcases hw with rfl | z | a2
      . exact AI (AI (BS _ _))
      . rw [z];rcases e a i with h0 | h1 | hm
        . exact AL h0
        . exact AI (AL h1)
        . exact AI (AI (BT hm))
      . rcases e w (o w a2) with h0 | h1 | hm
        . exact AL h0
        . exact AI (AL h1)
        . exact AI (AI (BT hm))
  . have hca1':b9 a.c l=1:=by omega
    have n:j2 (lanes.getD l (0,0)).1 av (nw.tt&&&(lanes.getD l (0,0)).1):=by
     rw [y,G2 (t _ aa)]
     rcases (v2 _ _).mp ((hac_bl.2 l hl).2 hca1') with h0 | h1
     . right;left;rw [h0,Nat.xor_zero]
     . left;rw [h1,Nat.xor_self]
    refine ⟨u,un,av,by omega,q,?_,by omega⟩
    intro w hw;simp only [CH] at hw
    rcases hw with rfl | z | a2
    . exact n
    . rw [z];exact e a i
    . exact e w (o w a2)
 refine ⟨?_,hsub0.1,fun l hl=>⟨by rw [hsub0.2 l hl];have:=(j.2 l hl).1;omega,hsub0.2 l hl⟩⟩
 cases m <;> simp only [↓reduceIte,AB]
 . refine ⟨hsub0.1,fun l hl=>?_⟩
   obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=f l hl;exact ⟨by rw [hsub0.2 l hl];have:=(j.2 l hl).1;omega,u',un',av',hun',hr',
    fun w hw=>hav' w (by simp only [CH] at hw ⊢;tauto),heq'⟩
 . have hsa:=l5 lanes.length (pz - a.c) a.c hsub0.1 hac_bl.1
    (fun l hl=>by rw [hsub0.2 l hl];have:=h l hl;have:=(hac_bl.2 l hl).1;omega)
   refine ⟨hsa.1,fun l hl=>?_⟩;obtain ⟨u',un',av',hun',hr',hav',heq'⟩:=f l hl;have h62:=(j.2 l hl).1;have h32:=h l hl;have hca:=(hac_bl.2 l hl).1;rw [hsa.2 l hl,hsub0.2 l hl];refine ⟨by omega,u',un',av',hun',hr',hav',?_⟩
   have hsc:g8 (nw::a::r) l=b9 a.c l+g8 (nw::r) l:=by
    simp only [g8,BV,DE];omega
   rw [hsub0.2 l hl] at heq';omega
lemma Ch {M:ℕ} {pairs lanes:List (ℕ×ℕ)} {ws:List J} {e f:ℕ}
  (i:∀ w ∈ ws,d6 M pairs lanes w)
  (hlo:∀ r,pairs.length ≤ r->e.testBit r=false)
  (hhi:∀ r,pairs.length ≤ r->f.testBit r=false)
  (h:AC (b6 ws) (AD e (BA e f))=2^pairs.length - 1) :
  AC (b6 ws) (BA e f)=2^pairs.length - 1:=by
 apply AH;intro r;rw [i1,AQ,AO]
 by_cases hr:r < pairs.length
 . simp only [hr,decide_true,AF]
   have hb:=congrArg (fun x=>x.testBit r) h;rw [i1,i5,AQ,AK,AO] at hb;simp only [hr,decide_true,AF,AW] at hb
   rcases hb with h1 | ⟨_,h2⟩
   . exact AL h1
   . exact AI h2
 . simp only [hr,decide_false]
   have h1:(b6 ws).testBit r=false:=by
    rw [m3,l6];simp only [DM];intro w hw;change ¬ w.s0.testBit r=true;rw [m1 (i w hw)];simp [hr]
   have h2:(BA e f).testBit r=false:=by
    rw [u4,BB,hlo r (CA hr),hhi r (CA hr)];rfl
   rw [h1,h2];rfl
theorem R3 {M:ℕ} {pairs lanes:List (ℕ×ℕ)}
  (i f sz ls pz:ℕ) (e:Bool) (m:ℕ->ℕ->List J->Bool) (ws:List J)
  (aa:∀ w ∈ ws,d6 M pairs lanes w)
  (ab:sz ≤ f) (ae:e=AT (AG sz) f) :
  ∀ p l,
   ws=l.reverse++p ->
   (v7 M (2^pairs.length - 1) i f sz ls pz ws p l (b6 l)).any (fun s=>m s.ls s.pz s.ws)=true ->
    B8 M (2^pairs.length - 1) i (b6 ws) ls pz e m ws p l=true:=by
 have t:AT sz f=true:=Nat.ble_eq.mpr ab;intro p;induction p with
 | nil=>intro _ _ h;cases h
 | cons a post ih =>
  intro l y h;simp only [v7,AM,AF] at h;change c5 _ (B8 M (2^pairs.length - 1) i (b6 ws) ls pz e m ws post (a::l))=true;rw [d7,AF]
  rcases h with h1 | h2
  . left
    unfold D3 at h1
    cases hp':A6 ls a.tt (BA M a.tt)
    . simp only [hp',AZ,↓reduceIte,BJ,AB] at h1
    cases hg':AE (AD (AX pz a.c) i) i
    . simp only [hp',hg',AN,AZ,AB,↓reduceIte,BJ] at h1
    cases hf':u7 M (BA M a.tt) ws
    . simp only [hp',hg',hf',AN,AZ,AB,↓reduceIte,BJ] at h1
    simp only [hp',hg',hf',AN,AB,↓reduceIte,AM,k6,List.any_cons,BJ,DD,t,CC,← ae,m3,AF] at h1;simp only [d9,j8,d7,m3]
    have n:AE (AC (c0 false ws) a.s1) (2^pairs.length - 1)=true:=by
     have u:a ∈ ws:=y ▸ by simp
     have hwf_a:=aa a u;have ac:∀ r,pairs.length ≤ r->(c0 false ws|||a.s1).testBit r=false:=fun r hr=>by
      rw [AQ,l6,m2 hwf_a];have h1:ws.any (fun w=>(e4 false w).testBit r)=false:=by
       simp only [DM];intro w hw;change ¬ w.s0.testBit r=true;rw [m1 (aa w hw)];simp [show ¬ r < pairs.length by omega]
      simp [h1,show ¬ r < pairs.length by omega]
     have k:∀ (x:ℕ),AC (AC (c0 false l) (c0 false post)) a.a0=x ->
       (x=2^pairs.length - 1\/AC x a.s0=2^pairs.length - 1) ->
       AC (c0 false ws) a.s1=2^pairs.length - 1:=by
      intro x hx v;apply AH;intro r;rw [i1,AO]
      by_cases hr:r < pairs.length
      . simp only [hr,decide_true]
        have q:(x|||a.s0).testBit r=true:=by
         rcases v with rfl | v
         . rw [AQ,AO];simp [hr]
         . rw [← i1,v,AO];simp [hr]
        rw [← hx] at q;have o:c0 false ws|||a.s1=((c0 false l|||c0 false post)|||a.a0)|||a.s0:=by
         rw [y,z5,S4,m8,← Zk hwf_a];apply AH;intro j;simp only [AQ,e4]
         cases (c0 false l).testBit j <;> cases (c0 false post).testBit j <;> cases a.s0.testBit j <;> cases a.a0.testBit j <;> rfl
        rw [o];exact q
      . simp only [hr,decide_false];exact ac r (CA hr)
     apply Nat.beq_eq.mpr
     rcases h1 with hd | hk
     . have hb:=(Bool.and_eq_true_iff.mp hd).1
       exact k _ rfl (AL (Nat.beq_eq.mp hb))
     . have hb:=(Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hk).1).2
       exact k _ rfl (AI (Nat.beq_eq.mp hb))
    simp only [n,hp',hg',hf',↓reduceIte];rw [AF]
    rcases h1 with hd | hk
    . left;obtain ⟨hb,hn⟩:=Bool.and_eq_true_iff.mp hd;simp only [hb,hn,↓reduceIte]
    . right
      obtain ⟨h1',hn⟩:=Bool.and_eq_true_iff.mp hk;obtain ⟨h2',ad⟩:=Bool.and_eq_true_iff.mp h1';obtain ⟨ha,z⟩:=Bool.and_eq_true_iff.mp h2';simp only [ha,z,ad,hn,↓reduceIte]
  . right
    have a2:b6 (a::l)=AC (b6 l) a.s0:=by
     change a.s0|||b6 l=b6 l|||a.s0;exact BH _ _
    rw [← a2] at h2;exact ih (a::l) (by simpa [BD,BC] using y) h2
theorem Zi {M:ℕ} {pairs lanes:List (ℕ×ℕ)} (f e sz ls pz:ℕ)
  (o:ℕ->ℕ->List J->Bool) (ws:List J)
  (aj:(ws.map J.tt).Nodup) (ae:∀ w ∈ ws,d6 M pairs lanes w) (ai:AG sz=e) :
  (i3 M (2^pairs.length - 1) f true e sz ls pz ws ws [] 0).any (fun s=>o s.ls s.pz s.ws)=true ->
   H1 M (2^pairs.length - 1) f (AV f 5) (b6 ws) ls pz o ws (e5 ws)=true:=by
 have aa:AT (AX sz 1) e=true:=Nat.ble_eq.mpr (by change sz - 1 ≤ e;omega)
 have a2:AT sz e=true:=Nat.ble_eq.mpr (by omega)
 have z:AT (AG sz) e=true:=Nat.ble_eq.mpr (by omega)
 have ad:AE sz e=false:=by cases h:AE sz e with | false=>rfl | true=>have:=Nat.beq_eq.mp h;omega
 have ac:AE (AG sz) e=true:=Nat.beq_eq.mpr ai;have ab:AE (AG (AG sz)) e=false:=by cases h:AE (AG (AG sz)) e with | false=>rfl | true=>have:=Nat.beq_eq.mp h;omega
 have t:∀ (p:Bool) a b k l i,
   ws=k.reverse++a::(l.reverse++b::i) ->
   (j3 M (2^pairs.length - 1) f true e sz ls pz ws a b a.s1 b.s1 (AC (a7 k) (a7 l)) (g9 k l i) i p).any (fun s=>o s.ls s.pz s.ws)=true ->
   i2 ls a.tt b.tt (if p then AC a.tt b.tt else AD a.tt b.tt)=true /\
   z8 M (2^pairs.length - 1) f pz o ws p a b k l i=true:=by
  intro p a b k l i q h;have n:d6 M pairs lanes a:=ae a (q ▸ by simp)
  have m:d6 M pairs lanes b:=ae b (q ▸ by simp)
  cases p <;> (
   unfold j3 at h;simp only [AB,↓reduceIte,aa,a2,z,ad,ac,ab,
    AZ,CC,CQ,BX,CW,k9] at h
   first
   | (
    cases j:i2 ls a.tt b.tt (AD a.tt b.tt)
    . simp only [j,AZ,↓reduceIte,BJ,AB] at h
    cases hgd:AE (AD (AX pz (AC (AD a.a b.nc) (AD b.a a.nc))) f) f
    . simp only [j,hgd,AN,AZ,AB,↓reduceIte,BJ] at h
    cases hf:j9 (AD a.tt b.tt) ws
    . simp only [j,hgd,hf,AN,AZ,AB,↓reduceIte,BJ] at h
    simp only [j,hgd,hf,AN,AB,↓reduceIte,AM,k6,k7,AF] at h)
   | (
    cases j:i2 ls a.tt b.tt (AC a.tt b.tt)
    . simp only [j,AZ,↓reduceIte,BJ,AB] at h
    cases hgd:AE (AD (AX pz (AC (AD a.b b.nc) (AD b.b a.nc))) f) f
    . simp only [j,hgd,AN,AZ,AB,↓reduceIte,BJ] at h
    cases hf:k0 M (AC a.tt b.tt) ws
    . simp only [j,hgd,hf,AN,AZ,AB,↓reduceIte,BJ] at h
    simp only [j,hgd,hf,AN,AB,↓reduceIte,AM,k6,k7,AF] at h)
   refine ⟨j,?_⟩;simp only [z8,AB,↓reduceIte];rw [a6];apply i0 hgd;rw [a6,a6,a6,a6,a6,d7,d7,d7,AF,AF,AF]
   rcases h with ((h1 | h2) | h3) | h4
   . left;obtain ⟨hb,hn⟩:=Bool.and_eq_true_iff.mp h1
     simp only [← k9] at hb;apply i0 hb;apply i0 hf;rw [a6,a6]
     delta h7 h8;simp only [j8,i9];exact hn
   . right;left
     obtain ⟨h1',h2'⟩:=Bool.and_eq_true_iff.mp h2;obtain ⟨h1'',v⟩:=Bool.and_eq_true_iff.mp h1';obtain ⟨ah,hb⟩:=Bool.and_eq_true_iff.mp h1'';obtain ⟨u,hn⟩:=Bool.and_eq_true_iff.mp h2'
     simp only [← k9] at hb;apply i0 hb;rw [a6];apply i0 ah;rw [a6,a6];simp only [← k9] at v;apply i0 v
     first
     | (have hd:=y8 (2^pairs.length - 1) (f6 f false a b) a k l (e5 i);simp only [f6,AB,↓reduceIte,i9] at hd;rw [← hd] at u)
     | (have hd:=y8 (2^pairs.length - 1) (f6 f true a b) a k l (e5 i);simp only [f6,↓reduceIte,i9] at hd;rw [← hd] at u)
     apply i0 u;apply i0 hf;delta h7 h8;simp only [j8,i9];exact hn
   . right;right;left
     obtain ⟨h1',h2'⟩:=Bool.and_eq_true_iff.mp h3;obtain ⟨h1'',v⟩:=Bool.and_eq_true_iff.mp h1';obtain ⟨ag,hb⟩:=Bool.and_eq_true_iff.mp h1'';obtain ⟨u,hn⟩:=Bool.and_eq_true_iff.mp h2'
     simp only [← k9] at hb;apply i0 hb;rw [a6];apply i0 ag;rw [a6,a6];simp only [← k9] at v;apply i0 v
     first
     | (have hd:=y8 (2^pairs.length - 1) (f6 f false a b) b k l (e5 i);simp only [f6,AB,↓reduceIte,i9] at hd;rw [← hd] at u)
     | (have hd:=y8 (2^pairs.length - 1) (f6 f true a b) b k l (e5 i);simp only [f6,↓reduceIte,i9] at hd;rw [← hd] at u)
     apply i0 u;apply i0 hf;delta h7 h8;simp only [j8,i9];exact hn
   . right;right;right
     obtain ⟨y,h2'⟩:=Bool.and_eq_true_iff.mp h4;obtain ⟨x,hn⟩:=Bool.and_eq_true_iff.mp h2'
     first
     | (
      have hc:=(I3 (f6 f false a b) a b k l i).symm;simp only [f6,AB,↓reduceIte] at hc;rw [← q] at hc;rw [← hc] at x
      have af:AE (AC (b6 ws) (BA (AD a.lo b.lo) (AD a.hi b.hi))) (2^pairs.length - 1)=true :=
       Nat.beq_eq.mpr (Ch ae
        (fun r hr=>by have hn':¬ r < pairs.length:=(by omega);simp only [i5,AK,n.hlo,m.hlo,r6,hn',↓reduceDIte];rfl)
        (fun r hr=>by have hn':¬ r < pairs.length:=(by omega);simp only [i5,AK,n.hhi,m.hhi,r5,hn',↓reduceDIte];rfl)
        (Nat.beq_eq.mp x))
      apply i0 af)
     | (
      have hc:=(I3 (f6 f true a b) a b k l i).symm;simp only [f6,↓reduceIte] at hc;rw [← q] at hc;rw [← hc] at x
      have af:AE (AC (b6 ws) (BA (AC a.lo b.lo) (AC a.hi b.hi))) (2^pairs.length - 1)=true :=
       Nat.beq_eq.mpr (Ch ae
        (fun r hr=>by have hn':¬ r < pairs.length:=(by omega);simp only [i1,AQ,n.hlo,m.hlo,r6,hn',↓reduceDIte];rfl)
        (fun r hr=>by have hn':¬ r < pairs.length:=(by omega);simp only [i1,AQ,n.hhi,m.hhi,r5,hn',↓reduceDIte];rfl)
        (Nat.beq_eq.mp x))
      apply i0 af)
     rw [a6];apply i0 x;rw [a6];apply i0 y;apply i0 hf;rw [a6];delta h7 h8;simp only [j8,i9];exact hn)
 unfold H1;exact R2 M (2^pairs.length - 1) f e sz ls pz o ws aj _ _
  (fun a b k l i q h=>by
   have ⟨hp,hd⟩:=t false a b k l i q h;exact ⟨hp,by simpa only [z8,a6,AB,↓reduceIte] using hd⟩)
  (fun a b k l i q h=>by
   have ⟨hp,hd⟩:=t true a b k l i q h;exact ⟨hp,by simpa only [z8,a6,↓reduceIte] using hd⟩)
theorem Zh (m q f e ls pz:ℕ) (n:ℕ->ℕ->List J->Bool) (ws:List J)
  (ac:(ws.map J.tt).Nodup) :
  (i3 m q f true e e ls pz ws ws [] 0).any (fun s=>n s.ls s.pz s.ws)=true ->
   H0 m q f (AV f 5) ls pz n ws (e5 ws)=true:=by
 have v:AT (AX e 1) e=true:=Nat.ble_eq.mpr (by change e - 1 ≤ e;omega)
 have u:AT e e=true:=Nat.ble_eq.mpr (le_refl _);have t:AT (AG e) e=false:=by cases h:AT (AG e) e with | false=>rfl | true=>have:=Nat.ble_eq.mp h;omega
 have y:AE e e=true:=Nat.beq_eq.mpr rfl;have x:AE (AG e) e=false:=by cases h:AE (AG e) e with | false=>rfl | true=>have:=Nat.beq_eq.mp h;omega
 have p:∀ (o:Bool) a b k l i,
   ws=k.reverse++a::(l.reverse++b::i) ->
   (j3 m q f true e e ls pz ws a b a.s1 b.s1 (AC (a7 k) (a7 l)) (g9 k l i) i o).any (fun s=>n s.ls s.pz s.ws)=true ->
   i2 ls a.tt b.tt (if o then AC a.tt b.tt else AD a.tt b.tt)=true /\
   z7 m q f pz n ws o a b k l i=true:=by
  intro o a b k l i _ h
  cases o <;> (
   unfold j3 at h;simp only [AB,↓reduceIte,v,u,t,y,x,
    AZ,CC,CP,CQ,CW,k9] at h
   first
   | (
    cases j:i2 ls a.tt b.tt (AD a.tt b.tt)
    . simp only [j,AZ,↓reduceIte,BJ,AB] at h
    cases hgd:AE (AD (AX pz (AC (AD a.a b.nc) (AD b.a a.nc))) f) f
    . simp only [j,hgd,AN,AZ,AB,↓reduceIte,BJ] at h
    cases hf:j9 (AD a.tt b.tt) ws
    . simp only [j,hgd,hf,AN,AZ,AB,↓reduceIte,BJ] at h
    simp only [j,hgd,hf,AN,AB,↓reduceIte,AM,BJ,k6,k7,AF,DD] at h)
   | (
    cases j:i2 ls a.tt b.tt (AC a.tt b.tt)
    . simp only [j,AZ,↓reduceIte,BJ,AB] at h
    cases hgd:AE (AD (AX pz (AC (AD a.b b.nc) (AD b.b a.nc))) f) f
    . simp only [j,hgd,AN,AZ,AB,↓reduceIte,BJ] at h
    cases hf:k0 m (AC a.tt b.tt) ws
    . simp only [j,hgd,hf,AN,AZ,AB,↓reduceIte,BJ] at h
    simp only [j,hgd,hf,AN,AB,↓reduceIte,AM,BJ,k6,k7,AF,DD] at h)
   refine ⟨j,?_⟩;simp only [z7,AB,↓reduceIte];rw [a6];apply i0 hgd;rw [a6,a6,a6,a6,a6,d7,d7,AF,AF]
   rcases h with (h1 | h2) | h3
   . left
     obtain ⟨h1',h2'⟩:=Bool.and_eq_true_iff.mp h1;obtain ⟨hb,z⟩:=Bool.and_eq_true_iff.mp h1';obtain ⟨a2,hn⟩:=Bool.and_eq_true_iff.mp h2';rw [a6];simp only [← k9] at hb;apply i0 hb;rw [a6];simp only [← k9] at z;rw [← d7] at z;apply i0 z
     first
     | (have hd:=I6 q (f6 f false a b) k l (e5 i);simp only [f6,AB,↓reduceIte,i9] at hd;rw [← hd] at a2)
     | (have hd:=I6 q (f6 f true a b) k l (e5 i);simp only [f6,↓reduceIte,i9] at hd;rw [← hd] at a2)
     apply i0 a2;apply i0 hf;delta h7 h8;simp only [j8,i9];exact hn
   . right;left
     obtain ⟨ab,h2'⟩:=Bool.and_eq_true_iff.mp h2;obtain ⟨r,hn⟩:=Bool.and_eq_true_iff.mp h2'
     first
     | (have hc:=(z3 (f6 f false a b) a k l i).symm;simp only [f6,AB,↓reduceIte] at hc;rw [← hc] at r)
     | (have hc:=(z3 (f6 f true a b) a k l i).symm;simp only [f6,↓reduceIte] at hc;rw [← hc] at r)
     apply i0 r;rw [a6];apply i0 ab;apply i0 hf;rw [a6]
     delta h7 h8;simp only [j8,i9];exact hn
   . right;right
     obtain ⟨aa,h2'⟩:=Bool.and_eq_true_iff.mp h3;obtain ⟨r,hn⟩:=Bool.and_eq_true_iff.mp h2'
     first
     | (have hc:=(z3 (f6 f false a b) b k l i).symm;simp only [f6,AB,↓reduceIte] at hc;rw [← hc] at r)
     | (have hc:=(z3 (f6 f true a b) b k l i).symm;simp only [f6,↓reduceIte] at hc;rw [← hc] at r)
     apply i0 r;rw [a6];apply i0 aa;apply i0 hf;rw [a6]
     delta h7 h8;simp only [j8,i9];exact hn)
 unfold H0;exact R2 m q f e e ls pz n ws ac _ _
  (fun a b k l i hws h=>by
   have ⟨hp,hd⟩:=p false a b k l i hws h;exact ⟨hp,by simpa only [z7,a6,AB,↓reduceIte] using hd⟩)
  (fun a b k l i hws h=>by
   have ⟨hp,hd⟩:=p true a b k l i hws h;exact ⟨hp,by simpa only [z7,a6,↓reduceIte] using hd⟩)
theorem Zj (k q f e sz ls pz:ℕ) (l:ℕ->ℕ->List J->Bool) (ws:List J)
  (aa:(ws.map J.tt).Nodup) (hsz:AG sz < e) :
  (i3 k q f true e sz ls pz ws ws [] 0).any (fun s=>l s.ls s.pz s.ws)=true ->
   H2 k q f (AV f 5) ls pz (AE (AG (AG sz)) e) l ws (e5 ws)=true:=by
 have v:AT (AX sz 1) e=true:=Nat.ble_eq.mpr (by change sz - 1 ≤ e;omega)
 have u:AT sz e=true:=Nat.ble_eq.mpr (by omega)
 have t:AT (AG sz) e=true:=Nat.ble_eq.mpr (by omega)
 have y:AE sz e=false:=by cases h:AE sz e with | false=>rfl | true=>have:=Nat.beq_eq.mp h;omega
 have x:AE (AG sz) e=false:=by cases h:AE (AG sz) e with | false=>rfl | true=>have:=Nat.beq_eq.mp h;omega
 have p:∀ (m:Bool) a b n o j,
   ws=n.reverse++a::(o.reverse++b::j) ->
   (j3 k q f true e sz ls pz ws a b a.s1 b.s1 (AC (a7 n) (a7 o)) (g9 n o j) j m).any (fun s=>l s.ls s.pz s.ws)=true ->
   i2 ls a.tt b.tt (if m then AC a.tt b.tt else AD a.tt b.tt)=true /\
   z9 k q f e sz pz l ws m a b n o j=true:=by
  intro m a b n o j _ h
  cases m <;> (
   unfold j3 at h;simp only [AB,↓reduceIte,v,u,t,y,x,
    AZ,CC,CQ,BX,CW,k9] at h
   first
   | (
    cases i:i2 ls a.tt b.tt (AD a.tt b.tt)
    . simp only [i,AZ,↓reduceIte,BJ,AB] at h
    cases hgd:AE (AD (AX pz (AC (AD a.a b.nc) (AD b.a a.nc))) f) f
    . simp only [i,hgd,AN,AZ,AB,↓reduceIte,BJ] at h
    cases hf:j9 (AD a.tt b.tt) ws
    . simp only [i,hgd,hf,AN,AZ,AB,↓reduceIte,BJ] at h
    simp only [i,hgd,hf,AN,AB,↓reduceIte,AM,k6,k7,AF] at h)
   | (
    cases i:i2 ls a.tt b.tt (AC a.tt b.tt)
    . simp only [i,AZ,↓reduceIte,BJ,AB] at h
    cases hgd:AE (AD (AX pz (AC (AD a.b b.nc) (AD b.b a.nc))) f) f
    . simp only [i,hgd,AN,AZ,AB,↓reduceIte,BJ] at h
    cases hf:k0 k (AC a.tt b.tt) ws
    . simp only [i,hgd,hf,AN,AZ,AB,↓reduceIte,BJ] at h
    simp only [i,hgd,hf,AN,AB,↓reduceIte,AM,k6,k7,AF] at h)
   refine ⟨i,?_⟩;simp only [z9,AB,↓reduceIte];rw [a6];apply i0 hgd;rw [a6,a6,a6,a6,d7,d7,d7,AF,AF,AF]
   rcases h with ((h1 | h2) | h3) | h4
   . left;obtain ⟨hb,hn⟩:=Bool.and_eq_true_iff.mp h1
     simp only [← k9] at hb;apply i0 hb;apply i0 hf;rw [a6,a6]
     delta h7 h8;simp only [j8,i9];exact hn
   . right;left;obtain ⟨h1',hn⟩:=Bool.and_eq_true_iff.mp h2;obtain ⟨a2,hb⟩:=Bool.and_eq_true_iff.mp h1'
     simp only [← k9] at hb;apply i0 hb;rw [a6];apply i0 a2;apply i0 hf;rw [a6,a6]
     delta h7 h8;simp only [j8,i9];exact hn
   . right;right;left;obtain ⟨h1',hn⟩:=Bool.and_eq_true_iff.mp h3;obtain ⟨z,hb⟩:=Bool.and_eq_true_iff.mp h1'
     simp only [← k9] at hb;apply i0 hb;rw [a6];apply i0 z;apply i0 hf;rw [a6,a6]
     delta h7 h8;simp only [j8,i9];exact hn
   . right;right;right;obtain ⟨r,h2'⟩:=Bool.and_eq_true_iff.mp h4
     rw [a6];apply i0 r;apply i0 hf;rw [a6,a6]
     delta h7 h8;simp only [j8,i9]
     cases hc:AE (AG (AG sz)) e
     . simp only [hc,AB,↓reduceIte] at h2' ⊢;exact h2'
     . simp only [hc,↓reduceIte] at h2' ⊢;obtain ⟨ab,hn⟩:=Bool.and_eq_true_iff.mp h2';exact i0 ab hn)
 unfold H2;exact R2 k q f e sz ls pz l ws aa _ _
  (fun a b n o j hws h=>by
   have ⟨hp,hd⟩:=p false a b n o j hws h;exact ⟨hp,by simpa only [z9,a6,AB,↓reduceIte] using hd⟩)
  (fun a b n o j hws h=>by
   have ⟨hp,hd⟩:=p true a b n o j hws h;exact ⟨hp,by simpa only [z9,a6,↓reduceIte] using hd⟩)
theorem Ze {M target:ℕ} {pairs lanes:List (ℕ×ℕ)} (i k:ℕ) (nb:Bool) (e:h9)
  (m:(e.ws.map J.tt).Nodup) (l:∀ w ∈ e.ws,d6 M pairs lanes w)
  (o:e.ws.length ≤ k+4) :
  (v4 target e.ws||(t4 M (2^pairs.length - 1) (g7 lanes.length) (k+2) (nb,e)).any
   (fun q=>j1 M target i (2^pairs.length - 1) (g7 lanes.length) (k+2) q.1 q.2.ls q.2.pz q.2.ws))=true ->
   j1 M target i (2^pairs.length - 1) (g7 lanes.length) (k+3) nb e.ls e.pz e.ws=true:=by
 have j:AT (g3 e.ws) (AG (AG (k+2)))=true:=by
  rw [w7];exact Nat.ble_eq.mpr o
 cases nb
 . unfold j1 t4
   simp only [AB,↓reduceIte,AZ,CQ,I8];unfold J9;simp only [d7,d9,K2,m3,j,AF];intro h
   rcases h with hg | f
   . exact AL hg
   . right
     cases hc:AE (c0 false e.ws) (2^pairs.length - 1)
     . simp [hc] at f
     . simp only [hc,↓reduceIte,DL,CS,AB] at f ⊢
       cases hsz:AE (g3 e.ws) (AG (AG (k+2)))
       . simp only [↓reduceIte,AB]
         have t:g3 e.ws ≤ AG (k+2):=by
          rw [w7] at hsz ⊢;have hne:e.ws.length≠k+4:=fun he=>by rw [Nat.beq_eq.mpr he] at hsz;cases hsz
          omega
         rw [Ci M (2^pairs.length - 1) (g7 lanes.length) (AG (k+2)) (g3 e.ws) e.ls e.pz _ e.ws t];exact f
       . simp only [↓reduceIte]
         rw [Nat.beq_eq.mp hsz] at f;rw [I9 M (2^pairs.length - 1) (g7 lanes.length) (AG (k+2)) e.ls e.pz _ e.ws];exact f
 . unfold j1 t4
   simp only [↓reduceIte,AN,BX,I8];unfold K3;simp only [d7,d9,K2,Cz,m3,j,AF];intro h
   rcases h with hg | f
   . exact AL hg
   . right
     cases hszT:AE (g3 e.ws) (AG (AG (k+2)))
     . simp only [hszT,↓reduceIte,AB,AM,DL,CS,AF] at f ⊢
       have n:g3 e.ws≠k+4:=fun he=>by rw [Nat.beq_eq.mpr he] at hszT;cases hszT
       rw [w7] at n
       cases hsz0:AE (g3 e.ws) (AG (k+2))
       . simp only [↓reduceIte,AB]
         have hne0:e.ws.length≠k+3:=fun he=>by rw [w7,Nat.beq_eq.mpr he] at hsz0;cases hsz0
         cases hsz1:AE (AG (g3 e.ws)) (AG (k+2))
         . simp only [↓reduceIte,AB,AF]
           have hne1:AG e.ws.length≠k+3:=fun he=>by rw [w7,Nat.beq_eq.mpr he] at hsz1;cases hsz1
           have s:AG (g3 e.ws) < AG (k+2):=by rw [w7];omega
           rcases f with hb | hu
           . left;exact Zj M (2^pairs.length - 1) (g7 lanes.length) (AG (k+2)) (g3 e.ws) e.ls e.pz _ e.ws m s hb
           . right;rw [← m3];exact R3 (g7 lanes.length) (AG (k+2)) (g3 e.ws) e.ls e.pz true _ e.ws l (by rw [w7];omega) (Nat.ble_eq.mpr (by rw [w7];omega)).symm e.ws [] rfl hu
         . simp only [↓reduceIte,AF]
           have p:AG (g3 e.ws)=AG (k+2):=Nat.beq_eq.mp hsz1
           rcases f with hb | hu
           . left;rw [← m3];exact Zi (g7 lanes.length) (AG (k+2)) (g3 e.ws) e.ls e.pz _ e.ws m l p hb
           . right;rw [← m3];exact R3 (g7 lanes.length) (AG (k+2)) (g3 e.ws) e.ls e.pz true _ e.ws l (by rw [w7];omega) (Nat.ble_eq.mpr (by rw [w7];omega)).symm e.ws [] rfl hu
       . simp only [↓reduceIte,AF]
         have r:g3 e.ws=AG (k+2):=Nat.beq_eq.mp hsz0
         rcases f with hb | hu
         . left;rw [r] at hb;exact Zh M (2^pairs.length - 1) (g7 lanes.length) (AG (k+2)) e.ls e.pz _ e.ws m hb
         . right
           have u:false=AT (AG (g3 e.ws)) (AG (k+2)):=by
            cases hb2:AT (AG (g3 e.ws)) (AG (k+2))
            . rfl
            . have:=Nat.ble_eq.mp hb2;omega
           rw [← m3];exact R3 (g7 lanes.length) (AG (k+2)) (g3 e.ws) e.ls e.pz false _ e.ws l (by omega) u e.ws [] rfl hu
     . simp only [hszT,↓reduceIte] at f ⊢
       cases hc:AE (c0 false e.ws) (2^pairs.length - 1)
       . simp [hc] at f
       . simp only [hc,↓reduceIte,DL,CS,AB] at f ⊢
         rw [Nat.beq_eq.mp hszT] at f;rw [I9 M (2^pairs.length - 1) (g7 lanes.length) (AG (k+2)) e.ls e.pz _ e.ws];exact f
lemma aB {M target:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  (ay:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1 ≤ p.2/\¬ j7 (e6 p.1) (f4 p.1) (target&&&p.1) (p.2 - 1) 1 (avM_fn p.1))
  {k ls pz:ℕ} {nb:Bool} {zs:List ℕ} {ws:List J}
  (cj:(ws.map J.tt).Nodup) (ce:∀ w ∈ ws,d6 M pairs lanes w)
  (bm:r9 avM_fn lanes (k+3) nb.toNat pz ws)
  (bb:m4 (e6 M) (f4 M) target nb.toNat ls zs (ws.map J.tt).toFinset)
  (bk:zs.length ≤ k+3) (dm:ws.map J.tt≠[target]) :
  ∃ (c:h9) (nb':Bool),
   (if !nb||AE ws.length (k+4) then
     c0 false ws=2^pairs.length - 1/\nb'=false /\
     c ∈ i3 M (2^pairs.length - 1) (g7 lanes.length) false (k+3) ws.length ls pz ws ws [] 0
    else
     (nb'=true/\c ∈ i3 M (2^pairs.length - 1) (g7 lanes.length) true (k+3) ws.length ls pz ws ws [] 0) \/
     (nb'=false/\c ∈ v7 M (2^pairs.length - 1) (g7 lanes.length) (k+3) ws.length ls pz ws ws [] 0)) /\
   ∃ zs',zs'.length ≤ k+2 /\
    (c.ws.map J.tt).Nodup/\(∀ w ∈ c.ws,d6 M pairs lanes w) /\
    r9 avM_fn lanes (k+2) nb'.toNat c.pz c.ws /\
    m4 (e6 M) (f4 M) target nb'.toNat c.ls zs' (c.ws.map J.tt).toFinset:=by
 have htr:=n2 bb
 cases zs with
 | nil =>
  obtain ⟨x,rfl,hx⟩:=I4 cj bb;exact absurd (by simp [hx]) dm
 | cons z zs' =>
  let m60:=2^pairs.length - 1
  let gd:=g7 lanes.length
  have ba:∀ l < lanes.length,32 ≤ b9 pz l :=
   (y9 lanes.length pz bm.1).mp (F9 ay cj ce bm htr bk)
  have hle':zs'.length ≤ k+2:=by simp only [BE] at bk;omega
  have aj:∀ (cx:ℕ) (rest:Finset ℕ) (htl_tr:i4 (e6 M) (f4 M) target cx zs' (insert z rest))
    (bz c1:Bool) (de cpz:ℕ) (cws:List J),
    (cws.map J.tt).Nodup->(∀ w ∈ cws,d6 M pairs lanes w) ->
    (cws.map J.tt).toFinset=insert z rest ->
    (bz=true->cws.length=k+3)->(c1=true->cws.length=k+2) ->
    ⟨de,cpz,cws⟩ ∈ A5 m60 bz c1 de cpz cws:=by
   intro cx rest htl_tr bz c1 de cpz cws hnc n al hT hS;unfold A5;cases bz
   . simp only [AB,↓reduceIte]
     cases c1
     . simp
     . have hd:=R1 hp hnc n (al ▸ htl_tr) hle' (hS rfl)
       simp [hd,m60]
   . have h0:=B4 hp hnc n (al ▸ htl_tr) hle' (hT rfl)
     simp [h0,m60]
  rcases bb with ⟨s',⟨⟨A,rest,⟨a_tt,b_tt,cw,rfl,hz⟩,bd,b1,hs,rfl⟩,y⟩ |
            ⟨dj,⟨A,rest,⟨a_tt,rfl,hz⟩,bd,b1,hs,rfl⟩,y⟩⟩
  . have htl_tr:=n2 y
    have bp:z ∉ rest:=fun hm=>b1 (hs ▸ AR _ hm);have htr_card:=n3 htl_tr;rw [AJ bp] at htr_card;have bf:a_tt ∈ ws.map J.tt:=List.mem_toFinset.mp (hs ▸ AU _ (by simp))
    have cv:b_tt ∈ ws.map J.tt:=List.mem_toFinset.mp (hs ▸ AU _ (by simp))
    obtain ⟨wa,bu,rfl⟩:=List.mem_map.mp bf;obtain ⟨wb,bt,rfl⟩:=List.mem_map.mp cv;have cy:wa≠wb:=fun he=>cw (congrArg J.tt he);have go:∀ {d:Bool} {nu_out:ℕ} {a b:J} {l0 l1 post:List J},
      nu_out ≤ nb.toNat ->
      ws=l0++(a::(l1++(b::post))) ->
      (ws.map J.tt).toFinset=({a.tt,b.tt}:Finset ℕ) ∪ rest ->
      z ∈ e6 M a.tt b.tt ->
      (ls=0\/ls=a.tt\/ls=b.tt\/ls < z) ->
      m4 (e6 M) (f4 M) target nu_out z zs' (insert z rest) ->
      (∀ cws:List J,(cws.map J.tt).Nodup->(∀ w ∈ cws,d6 M pairs lanes w) ->
       (cws.map J.tt).toFinset=insert z rest->c0 d cws=m60) ->
      ∃ c ∈ i3 M m60 gd d (k+3) ws.length ls pz ws ws [] 0,
       ∃ zs',zs'.length ≤ k+2 /\
        (c.ws.map J.tt).Nodup/\(∀ w ∈ c.ws,d6 M pairs lanes w) /\
        r9 avM_fn lanes (k+2) nu_out c.pz c.ws /\
        m4 (e6 M) (f4 M) target nu_out c.ls zs' (c.ws.map J.tt).toFinset:=by
     intro d nu_out a b l0 l1 post ct bj cm hz' cb ak cu;have htl_tr_out:=n2 ak
     let r:=l0++l1++post
     have q:ws.Perm (a::b::r):=by
      rw [bj];have p1:(l0++(a::(l1++(b::post)))).Perm (a::(l0++(l1++(b::post)))):=ET;have p2:(l0++(l1++(b::post))).Perm (b::(l0++l1++post)):=by
       simpa [BC] using (ET (l₁:=l0++l1) (a:=b) (l₂:=post))
      exact p1.trans (p2.cons a)
     have am:((a::b::r).map J.tt).Nodup:=(q.map J.tt).nodup_iff.mp cj;have ax:a.tt ∉ r.map J.tt:=fun hm=>(List.nodup_cons.mp am).1 (CL _ hm);have bs:b.tt ∉ r.map J.tt:=(List.nodup_cons.mp (List.nodup_cons.mp am).2).1
     have aq:(r.map J.tt).Nodup:=(List.nodup_cons.mp (List.nodup_cons.mp am).2).2;have hab':a.tt≠b.tt:=fun he=>(List.nodup_cons.mp am).1 (by simp [he])
     have cq:ws.length=r.length+2:=by simpa using q.length_eq
     have aa:d6 M pairs lanes a:=ce a (q.mem_iff.mpr (by simp))
     have ap:d6 M pairs lanes b:=ce b (q.mem_iff.mpr (by simp))
     have ao:∀ w ∈ r,d6 M pairs lanes w:=fun w hw=>ce w (q.mem_iff.mpr (by simp [hw]))
     have hz_props:=Finset.mem_filter.mp hz';have cf:u7 M z ws=true :=
      Ck hz_props.2.1 hz_props.2.2 (fun hm=>b1 (List.mem_toFinset.mpr hm))
     have cs:i2 ls a.tt b.tt z=true:=bS ls a.tt b.tt z cb;have d1:∃ isOr:Bool,z=if isOr then a.tt|||b.tt else a.tt&&&b.tt:=by
      simp only [AY,AS] at hz_props
      rcases hz_props.1 with h | h
      . exact ⟨false,h⟩
      . exact ⟨true,h⟩
     obtain ⟨isOr,ah⟩:=d1
     let zlo:=if isOr then a.lo|||b.lo else a.lo&&&b.lo
     let zhi:=if isOr then a.hi|||b.hi else a.hi&&&b.hi
     let zs1:=zlo^^^zhi
     let zs0:=zlo&&&zs1
     let za:=if isOr then a.a&&&b.a else a.a|||b.a
     let zb:=if isOr then a.b|||b.b else a.b&&&b.b
     let zc:=za|||zb
     let za0:=zs1^^^zs0
     let znc:=m7 lanes.length^^^zc
     let nw:J:=⟨z,zlo,zhi,zs0,zs1,za0,za,zb,zc,znc⟩
     have ad:d6 M pairs lanes nw:=by
      cases isOr <;> simp only [↓reduceIte,AB] at ah zlo zhi zs1 zs0 za zb zc nw ⊢
      . subst ah;exact bU aa ap
      . subst ah;exact cM aa ap
     have ai:∀ v,v ∈ r.map J.tt<->v ∈ rest/\v≠a.tt/\v≠b.tt:=by
      intro v;have br:(ws.map J.tt).toFinset=insert a.tt (insert b.tt (r.map J.tt).toFinset):=by
       ext x;simp [(q.map J.tt).mem_iff]
      have he:v ∈ insert a.tt (insert b.tt (r.map J.tt).toFinset)<->v ∈ ({a.tt,b.tt}:Finset ℕ) ∪ rest:=by
       rw [← br,← cm]
      simp only [AY,DQ,AS,BR] at he;constructor
      . intro hv
        have h1:v≠a.tt:=fun h=>ax (h ▸ hv);have h2:v≠b.tt:=fun h=>bs (h ▸ hv)
        rcases he.mp (AI (AI hv)) with (h | h) | hr
        . exact absurd h h1
        . exact absurd h h2
        . exact ⟨hr,h1,h2⟩
      . rintro ⟨hv,h1,h2⟩
        rcases he.mpr (AI hv) with h | h | hr
        . exact absurd h h1
        . exact absurd h h2
        . exact hr
     let e:Bool:=decide (a.tt ∈ rest)
     let ag:Bool:=decide (b.tt ∈ rest)
     let pz0:=(pz+(a.c&&&b.c)) - nw.c
     have hli:=Xj (nw:=nw) isOr aa ap ah rfl hz' q (Yj bm ct) ba e ag;have hstep_inv:=hli.1;have hpz0_lt:=hli.2.1;have bo:∃ cws cpz,
       cws=(match e,ag with | false,false=>nw::r | true,false=>nw::a::r | false,true=>nw::b::r | true,true=>nw::a::b::r) /\
       cpz=(match e,ag with | false,false=>pz0 | true,false=>pz0 - a.c | false,true=>pz0 - b.c | true,true=>(pz0 - a.c) - b.c) /\
       (cws.map J.tt).Nodup/\(∀ w ∈ cws,d6 M pairs lanes w) /\
       (cws.map J.tt).toFinset=insert z rest/\cws.length ≤ k+3:=by
      have an:z ∉ r.map J.tt:=fun hm=>bp (ai z |>.mp hm).1;have bg:z≠a.tt:=fun he=>b1 (cm ▸ by simp [he])
      have cg:z≠b.tt:=fun he=>b1 (cm ▸ by simp [he])
      cases hka:e <;> cases hkb:ag
      . have ha':a.tt ∉ rest:=by simpa [e] using hka
        have hb':b.tt ∉ rest:=by simpa [ag] using hkb
        have m:((nw::r).map J.tt).Nodup:=List.nodup_cons.mpr ⟨an,aq⟩;have ac:((nw::r).map J.tt).toFinset=insert z rest:=by
         ext v;simp only [BV,CV,AY,BR,ai,nw]
         constructor
         . rintro (rfl | ⟨hv,_,_⟩);exact AL rfl;exact AI hv
         . rintro (rfl | hv);exact AL rfl
           exact AI ⟨hv,fun h=>ha' (h ▸ hv),fun h=>hb' (h ▸ hv)⟩
        have f:(nw::r).length ≤ k+3:=by
         rw [← BO J.tt,← AP m,ac,AJ bp];omega
        exact ⟨nw::r,pz0,rfl,rfl,m,fun w hw=>by rcases List.mem_cons.mp hw with rfl | hw;exact ad;exact ao w hw,ac,f⟩
      . have ha':a.tt ∉ rest:=by simpa [e] using hka
        have hb':b.tt ∈ rest:=by simpa [ag] using hkb
        have m:((nw::b::r).map J.tt).Nodup :=
         List.nodup_cons.mpr ⟨by simp [nw,cg,an],List.nodup_cons.mpr ⟨bs,aq⟩⟩
        have ac:((nw::b::r).map J.tt).toFinset=insert z rest:=by
         ext v;simp only [BV,CV,AY,BR,ai,nw]
         constructor
         . rintro (rfl | rfl | ⟨hv,_,_⟩);exact AL rfl;exact AI hb';exact AI hv
         . rintro (rfl | hv);exact AL rfl
           by_cases h2:v=b.tt
           . exact AI (AL h2)
           . exact AI (AI ⟨hv,fun h=>ha' (h ▸ hv),h2⟩)
        have f:(nw::b::r).length ≤ k+3:=by
         rw [← BO J.tt,← AP m,ac,AJ bp];omega
        exact ⟨nw::b::r,pz0 - b.c,rfl,rfl,m,fun w hw=>by rcases List.mem_cons.mp hw with rfl | hw;exact ad;rcases List.mem_cons.mp hw with rfl | hw;exact ap;exact ao w hw,ac,f⟩
      . have ha':a.tt ∈ rest:=by simpa [e] using hka
        have hb':b.tt ∉ rest:=by simpa [ag] using hkb
        have m:((nw::a::r).map J.tt).Nodup :=
         List.nodup_cons.mpr ⟨by simp [nw,bg,an],List.nodup_cons.mpr ⟨ax,aq⟩⟩
        have ac:((nw::a::r).map J.tt).toFinset=insert z rest:=by
         ext v;simp only [BV,CV,AY,BR,ai,nw]
         constructor
         . rintro (rfl | rfl | ⟨hv,_,_⟩);exact AL rfl;exact AI ha';exact AI hv
         . rintro (rfl | hv);exact AL rfl
           by_cases h1:v=a.tt
           . exact AI (AL h1)
           . exact AI (AI ⟨hv,h1,fun h=>hb' (h ▸ hv)⟩)
        have f:(nw::a::r).length ≤ k+3:=by
         rw [← BO J.tt,← AP m,ac,AJ bp];omega
        exact ⟨nw::a::r,pz0 - a.c,rfl,rfl,m,fun w hw=>by rcases List.mem_cons.mp hw with rfl | hw;exact ad;rcases List.mem_cons.mp hw with rfl | hw;exact aa;exact ao w hw,ac,f⟩
      . have ha':a.tt ∈ rest:=by simpa [e] using hka
        have hb':b.tt ∈ rest:=by simpa [ag] using hkb
        have m:((nw::a::b::r).map J.tt).Nodup :=
         List.nodup_cons.mpr ⟨by simp [nw,bg,cg,an],List.nodup_cons.mpr ⟨by simp [hab',ax],List.nodup_cons.mpr ⟨bs,aq⟩⟩⟩
        have ac:((nw::a::b::r).map J.tt).toFinset=insert z rest:=by
         ext v;simp only [BV,CV,AY,BR,ai,nw]
         constructor
         . rintro (rfl | rfl | rfl | ⟨hv,_,_⟩);exact AL rfl;exact AI ha';exact AI hb';exact AI hv
         . rintro (rfl | hv);exact AL rfl
           by_cases h1:v=a.tt
           . exact AI (AL h1)
           . by_cases h2:v=b.tt
             . exact AI (AI (AL h2))
             . exact AI (AI (AI ⟨hv,h1,h2⟩))
        have f:(nw::a::b::r).length ≤ k+3:=by
         rw [← BO J.tt,← AP m,ac,AJ bp];omega
        exact ⟨nw::a::b::r,(pz0 - a.c) - b.c,rfl,rfl,m,fun w hw=>by rcases List.mem_cons.mp hw with rfl | hw;exact ad;rcases List.mem_cons.mp hw with rfl | hw;exact aa;rcases List.mem_cons.mp hw with rfl | hw;exact ap;exact ao w hw,ac,f⟩
     obtain ⟨cws,cpz,ae,a2,hnc,n,al,f⟩:=bo;have hstep_inv':r9 avM_fn lanes (k+2) nu_out cpz cws:=by rw [ae,a2];exact hstep_inv
     have o:cpz&&&gd=gd:=F9 ay hnc n hstep_inv' (al ▸ htl_tr_out) hle';have b0:pz0&&&gd=gd:=by
      rw [y9 lanes.length pz0 hpz0_lt];intro l hl;have h32c:=(y9 lanes.length cpz hstep_inv'.1).mp o l hl;have hsub_le:b9 cpz l ≤ b9 pz0 l:=by
       rw [a2];have hac_bl:=r4 aa;have hbc_bl:=r4 ap;have dc:∀ j < lanes.length,31 ≤ b9 pz0 j:=by
        intro j hj;have hq:b9 pz0 j+b9 nw.c j=b9 pz j+b9 (a.c&&&b.c) j:=(hli.2.2 j hj).2
        have:=ba j hj
        have:=(r4 ad).2 j hj |>.1
        omega
       cases e <;> cases ag
       . exact le_refl _
       . rw [(l5 lanes.length pz0 b.c hpz0_lt hbc_bl.1 (fun j hj=>by
          have:=dc j hj;have:=(hbc_bl.2 j hj).1;omega)).2 l hl];omega
       . rw [(l5 lanes.length pz0 a.c hpz0_lt hac_bl.1 (fun j hj=>by
          have:=dc j hj;have:=(hac_bl.2 j hj).1;omega)).2 l hl];omega
       . have hsa:=l5 lanes.length pz0 a.c hpz0_lt hac_bl.1 (fun j hj=>by
          have:=dc j hj;have:=(hac_bl.2 j hj).1;omega)
         have hsab:=l5 lanes.length (pz0 - a.c) b.c hsa.1 hbc_bl.1 (fun j hj=>by
          rw [hsa.2 j hj];have:=dc j hj;have:=(hac_bl.2 j hj).1;have:=(hbc_bl.2 j hj).1;omega)
         rw [hsab.2 l hl,hsa.2 l hl];omega
      omega
     have co:c0 d cws=m60:=cu cws hnc n al;have af:AC (AC (AC 0 (c0 d l0)) (c0 d l1)) (c0 d post)=c0 d r:=by
      simp [r,z5,CG]
     have cz:⟨z,cpz,cws⟩ ∈ j3 M m60 gd d (k+3) ws.length ls pz ws a b (e4 d a) (e4 d b)
       (AC (AC 0 (c0 d l0)) (c0 d l1)) r post isOr:=by
      unfold j3;have hpor':i2 ls a.tt b.tt (if isOr then AC a.tt b.tt else AD a.tt b.tt)=true:=by
       cases isOr <;> simp only [↓reduceIte,AB] at ah ⊢ <;> simpa [i5,i1,← ah] using cs
      have hfr':(if isOr then k0 M z ws else j9 z ws)=true:=by
       cases isOr <;> simp only [↓reduceIte,AB]
       . exact Xn cf
       . exact Xv cf
      have da:∀ p ∈ lanes,p.1≠0:=fun p hp h0=>(ay p hp).2.1 (by rw [h0,FM])
      have ca:(if isOr then AX pz (AC (AD a.b b.nc) (AD b.b a.nc))
        else AX pz (AC (AD a.a b.nc) (AD b.a a.nc)))=pz0:=by
       have h1:=Zy da aa ap bm.1 ba (fun l hl=>(bm.2 l hl).1) isOr;simpa [pz0,nw,zc,za,zb] using h1
      have bn:AE (AD pz0 gd) gd=true:=Nat.beq_eq.mpr b0;simp only [hpor',ca,bn,AN,AB,↓reduceIte]
      have au:AC (AC (AC (AC 0 (c0 d l0)) (c0 d l1)) (c0 d post)) (if d then zs1 else zs0) =
        e4 d nw|||c0 d r:=by
       rw [af,i1,BH];cases d <;> rfl
      have be:(⟨if isOr then AC a.tt b.tt else AD a.tt b.tt,
        if isOr then AC a.lo b.lo else AD a.lo b.lo,
        if isOr then AC a.hi b.hi else AD a.hi b.hi,
        AD (if isOr then AC a.lo b.lo else AD a.lo b.lo) (BA (if isOr then AC a.lo b.lo else AD a.lo b.lo) (if isOr then AC a.hi b.hi else AD a.hi b.hi)),
        BA (if isOr then AC a.lo b.lo else AD a.lo b.lo) (if isOr then AC a.hi b.hi else AD a.hi b.hi),
        BA (BA (if isOr then AC a.lo b.lo else AD a.lo b.lo) (if isOr then AC a.hi b.hi else AD a.hi b.hi)) (AD (if isOr then AC a.lo b.lo else AD a.lo b.lo) (BA (if isOr then AC a.lo b.lo else AD a.lo b.lo) (if isOr then AC a.hi b.hi else AD a.hi b.hi))),
        if isOr then AD a.a b.a else AC a.a b.a,
        if isOr then AC a.b b.b else AD a.b b.b,
        AC (if isOr then AD a.a b.a else AC a.a b.a) (if isOr then AC a.b b.b else AD a.b b.b),
        BA (AV gd 5) (AC (if isOr then AD a.a b.a else AC a.a b.a) (if isOr then AC a.b b.b else AD a.b b.b))⟩:J)=nw:=by
       have dg:gd>>>5=m7 lanes.length:=Yk lanes.length
       cases isOr <;> simp only [↓reduceIte,AB] at ah ⊢ <;> simp [nw,ah,zlo,zhi,zs1,zs0,za0,za,zb,zc,znc,dg,]
      have d2:(if isOr then AC a.tt b.tt else AD a.tt b.tt)=z:=by
       cases isOr <;> simp [ah]
      have c2:AD (if isOr then AC a.lo b.lo else AD a.lo b.lo)
        (BA (if isOr then AC a.lo b.lo else AD a.lo b.lo) (if isOr then AC a.hi b.hi else AD a.hi b.hi))=nw.s0:=by
       cases isOr <;> rfl
      have c3:BA (BA (if isOr then AC a.lo b.lo else AD a.lo b.lo) (if isOr then AC a.hi b.hi else AD a.hi b.hi))
        (AD (if isOr then AC a.lo b.lo else AD a.lo b.lo) (BA (if isOr then AC a.lo b.lo else AD a.lo b.lo) (if isOr then AC a.hi b.hi else AD a.hi b.hi)))=nw.a0:=by
       cases isOr <;> rfl
      have bx:AC (AC (AC (AC 0 (c0 d l0)) (c0 d l1)) (c0 d post))
        (if d then BA (if isOr then AC a.lo b.lo else AD a.lo b.lo) (if isOr then AC a.hi b.hi else AD a.hi b.hi)
         else AD (if isOr then AC a.lo b.lo else AD a.lo b.lo) (BA (if isOr then AC a.lo b.lo else AD a.lo b.lo) (if isOr then AC a.hi b.hi else AD a.hi b.hi))) =
        e4 d nw|||c0 d r:=by
       cases isOr <;> simpa [zlo,zhi,zs1,zs0,i5,i1,u4] using au
      rw [be,d2,bx,af,c3,c2];simp only [hfr',AN,AB,↓reduceIte,CI]
      cases hka:e <;> cases hkb:ag <;> simp only [hka,hkb] at ae a2
      . subst ae;subst a2
        left;left;left;have ab:AT (AX ws.length 1) (k+3)=true:=Nat.ble_eq.mpr (by change ws.length - 1 ≤ k+3;simp at f;omega)
        have u:AE (e4 d nw|||c0 d r) m60=true:=by simpa [BP,m8] using co
        have df:(!(d&&AE ws.length (k+3))||(AE (AC (c0 d r) nw.s0) m60||AE (AC (c0 d r) nw.a0) m60))=true:=by
         cases hcd:d&&AE ws.length (k+3)
         . simp
         . simp only [AN,BX]
           obtain ⟨rfl,ch⟩:=Bool.and_eq_true_iff.mp hcd;have hlen0':=Nat.beq_eq.mp ch;exact Yx hp hnc n (al ▸ htl_tr_out) hle' (by simp;omega)
        simp only [ab,u,df,EA,↓reduceIte];exact aj nu_out rest htl_tr_out false (d&&AE ws.length (k+3)) z pz0 (nw::r) hnc n al (by simp)
         (fun h=>by have heq:=Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2;simp;omega)
      . subst ae;subst a2
        left;right;have ab:AT ws.length (k+3)=true:=Nat.ble_eq.mpr (by simp at f;omega)
        have ar:AE (AD (AX pz0 b.c) gd) gd=true:=Nat.beq_eq.mpr o;have u:AE (AC (e4 d nw|||c0 d r) (e4 d b)) m60=true:=by
         rw [BP,i1,← co,m8,m8];apply AH;intro i;simp only [AQ]
         cases (e4 d nw).testBit i <;> cases (c0 d r).testBit i <;> cases (e4 d b).testBit i <;> rfl
        have ck:(!(d&&AE (AG ws.length) (k+3))||x1 m60 (c0 d r) nw.s0 nw.a0 b.s0 b.a0)=true:=by
         cases hcd:d&&AE (AG ws.length) (k+3)
         . simp
         . simp only [AN,BX]
           obtain ⟨rfl,b2⟩:=Bool.and_eq_true_iff.mp hcd;have hlen1':=Nat.beq_eq.mp b2;exact Cg hp hnc n (al ▸ htl_tr_out) hle' (by simp;omega)
        simp only [ab,ar,u,ck,EV,EA,↓reduceIte];exact aj nu_out rest htl_tr_out (d&&AE ws.length (k+3)) (d&&AE (AG ws.length) (k+3)) z (pz0 - b.c) (nw::b::r) hnc n al
         (fun h=>by have heq:=Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2;simp;omega)
         (fun h=>by have heq:=Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2;simp;omega)
      . subst ae;subst a2
        left;left;right;have ab:AT ws.length (k+3)=true:=Nat.ble_eq.mpr (by simp at f;omega)
        have ar:AE (AD (AX pz0 a.c) gd) gd=true:=Nat.beq_eq.mpr o;have u:AE (AC (e4 d nw|||c0 d r) (e4 d a)) m60=true:=by
         rw [BP,i1,← co,m8,m8];apply AH;intro i;simp only [AQ]
         cases (e4 d nw).testBit i <;> cases (c0 d r).testBit i <;> cases (e4 d a).testBit i <;> rfl
        have ck:(!(d&&AE (AG ws.length) (k+3))||x1 m60 (c0 d r) nw.s0 nw.a0 a.s0 a.a0)=true:=by
         cases hcd:d&&AE (AG ws.length) (k+3)
         . simp
         . simp only [AN,BX]
           obtain ⟨rfl,b2⟩:=Bool.and_eq_true_iff.mp hcd;have hlen1':=Nat.beq_eq.mp b2;exact Cg hp hnc n (al ▸ htl_tr_out) hle' (by simp;omega)
        simp only [ab,ar,u,ck,EV,EA,↓reduceIte];exact aj nu_out rest htl_tr_out (d&&AE ws.length (k+3)) (d&&AE (AG ws.length) (k+3)) z (pz0 - a.c) (nw::a::r) hnc n al
         (fun h=>by have heq:=Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2;simp;omega)
         (fun h=>by have heq:=Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2;simp;omega)
      . subst ae;subst a2
        right;have ab:AT (AG ws.length) (k+3)=true:=Nat.ble_eq.mpr (by simp at f;omega)
        have ar:AE (AD (AX (AX pz0 a.c) b.c) gd) gd=true:=Nat.beq_eq.mpr o;simp only [ab,ar,EA,↓reduceIte]
        exact aj nu_out rest htl_tr_out (d&&AE (AG ws.length) (k+3)) (d&&AE (AG (AG ws.length)) (k+3)) z ((pz0 - a.c) - b.c) (nw::a::b::r) hnc n al
         (fun h=>by have heq:=Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2;simp;omega)
         (fun h=>by have heq:=Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2;simp;omega)
     have bw:⟨z,cpz,cws⟩ ∈ i3 M m60 gd d (k+3) ws.length ls pz ws ws [] 0:=by
      have cl:⟨z,cpz,cws⟩ ∈ i3 M m60 gd d (k+3) ws.length ls pz ws (l0++(a::(l1++(b::post)))) [] 0:=by
       apply Xx l0 [] 0 l1 post ⟨z,cpz,cws⟩;have dh:g9 (l0.reverse++[]) l1.reverse post=r:=by simp [g9,r]
       rw [dh]
       cases isOr
       . exact AL cz
       . exact AI cz
      rwa [← bj] at cl
     exact ⟨⟨z,cpz,cws⟩,bw,zs',hle',hnc,n,hstep_inv',al ▸ ak⟩
    have az:ls=0\/ls=wa.tt\/ls=wb.tt\/ls < z:=by
     rcases bd with h0 | hm | dd
     . exact AL h0
     . simp only [AY,AS] at hm
       rcases hm with h | h
       . exact AI (AL h)
       . exact AI (AI (AL h))
     . exact AI (AI (AI dd))
    by_cases aw:(!nb||AE ws.length (k+4))=true
    . have bi:c0 false ws=m60:=by
       rcases Bool.or_eq_true_iff.mp aw with cn | bc
       . cases nb with
         | false=>exact R5 hp ce htr
         | true=>simp at cn
       . exact B4 hp cj ce htr bk (Nat.beq_eq.mp bc)
      have t:m4 (e6 M) (f4 M) target 0 z zs' (insert z rest):=by
       rcases Bool.or_eq_true_iff.mp aw with cn | bc
       . cases nb with
         | false=>simpa using y
         | true=>simp at cn
       . have hlen_t:ws.length=k+4:=Nat.beq_eq.mp bc
         have hwr:ws.length ≤ rest.card+2:=by
          rw [← BO J.tt,← AP cj,hs];have h1:=BW ({wa.tt,wb.tt}:Finset ℕ) rest;have h2:=BZ wa.tt {wb.tt};simp at h2;omega
         have d3:(insert z rest).card=zs'.length+1:=by
          rw [AJ bp];omega
         exact Xq y d3
      have av:∀ (cws:List J),(cws.map J.tt).Nodup->(∀ w ∈ cws,d6 M pairs lanes w) ->
        (cws.map J.tt).toFinset=insert z rest->c0 false cws=m60:=fun cws _ n al =>
       R5 hp n (al ▸ n2 t)
      obtain ⟨l0,l1,post,bj | bj⟩:=Da bu bt cy
      . obtain ⟨c,hc,rest_ex⟩:=go (d:=false) (nu_out:=0) (Nat.zero_le _) bj hs hz az t av
        exact ⟨c,false,by simp [aw,bi,hc,m60,gd],rest_ex⟩
      . obtain ⟨c,hc,rest_ex⟩:=go (d:=false) (nu_out:=0) (Nat.zero_le _) bj (by rw [hs,EP]) (Cx M wa.tt wb.tt ▸ hz) (by tauto) t av
        exact ⟨c,false,by simp [aw,bi,hc,m60,gd],rest_ex⟩
    . have dk:nb=true:=by
       cases nb with
       | false=>simp at aw
       | true=>rfl
      subst dk;have bh:AE ws.length (k+4)=false:=by
       cases hb:AE ws.length (k+4)
       . rfl
       . exfalso;exact aw (by simp [hb])
      obtain ⟨l0,l1,post,bj | bj⟩:=Da bu bt cy
      . obtain ⟨c,hc,rest_ex⟩:=go (d:=true) (nu_out:=1) (le_refl _) bj hs hz az y (fun _ _ n al=>C9 hp n (al ▸ htl_tr))
        exact ⟨c,true,by simp [bh,hc,m60,gd],rest_ex⟩
      . obtain ⟨c,hc,rest_ex⟩:=go (d:=true) (nu_out:=1) (le_refl _) bj (by rw [hs,EP]) (Cx M wa.tt wb.tt ▸ hz) (by tauto) y (fun _ _ n al=>C9 hp n (al ▸ htl_tr))
        exact ⟨c,true,by simp [bh,hc,m60,gd],rest_ex⟩
  . cases nb with
    | false=>simp at dj
    | true =>
     have t:m4 (e6 M) (f4 M) target 0 z zs' (insert z rest):=by simpa using y
     have htl_tr0:=n2 t;have bp:z ∉ rest:=fun hm=>b1 (hs ▸ AR _ hm);have htr_card:=n3 htl_tr0;rw [AJ bp] at htr_card
     have bf:a_tt ∈ ws.map J.tt:=List.mem_toFinset.mp (hs ▸ AU _ (by simp))
     obtain ⟨a,ci,rfl⟩:=List.mem_map.mp bf;have hz_props:=Finset.mem_filter.mp hz;have bl:z=M^^^a.tt:=Finset.mem_singleton.mp hz_props.1;have cp:ws.length ≤ k+3:=by
      rw [← BO J.tt,← AP cj,hs]
      have:=BW ({a.tt}:Finset ℕ) rest;rw [BN] at this;omega
     have cf:u7 M z ws=true :=
      Ck hz_props.2.1 hz_props.2.2 (fun hm=>b1 (List.mem_toFinset.mpr hm))
     have cr:A6 ls a.tt z=true:=aU ls a.tt z (by
      rcases bd with h0 | hm | dd
      . exact AL h0
      . exact AI (AL (Finset.mem_singleton.mp hm))
      . exact AI (AI dd))
     obtain ⟨l0,post,bj⟩:=EI ci
     let r:=l0++post
     have q:ws.Perm (a::r):=by rw [bj];exact ET
     have bv:((a::r).map J.tt).Nodup:=(q.map J.tt).nodup_iff.mp cj;have ax:a.tt ∉ r.map J.tt:=(List.nodup_cons.mp bv).1;have aq:(r.map J.tt).Nodup:=(List.nodup_cons.mp bv).2;have cq:ws.length=r.length+1:=by simpa using q.length_eq
     have aa:d6 M pairs lanes a:=ce a ci;have ao:∀ w ∈ r,d6 M pairs lanes w:=fun w hw=>ce w (q.mem_iff.mpr (by simp [hw]))
     let nw:J:=⟨z,m60^^^a.lo,m60^^^a.hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩
     have ad:d6 M pairs lanes nw:=by
      subst bl;exact bV (fun pq h=>⟨(hp pq h).1,(hp pq h).2.2.1⟩) (fun p h=>(ay p h).1) aa
     have ai:∀ v,v ∈ r.map J.tt<->v ∈ rest/\v≠a.tt:=by
      intro v;have br:(ws.map J.tt).toFinset=insert a.tt (r.map J.tt).toFinset:=by
       ext x;simp [(q.map J.tt).mem_iff]
      have he:v ∈ insert a.tt (r.map J.tt).toFinset<->v ∈ ({a.tt}:Finset ℕ) ∪ rest:=by rw [← br,← hs]
      simp only [AY,DQ,AS,BR] at he;constructor
      . intro hv;have db:v≠a.tt:=fun h=>ax (h ▸ hv)
        rcases he.mp (AI hv) with h1 | hr
        . exact absurd h1 db
        . exact ⟨hr,db⟩
      . rintro ⟨hv,db⟩
        rcases he.mpr (AI hv) with h1 | hr
        . exact absurd h1 db
        . exact hr
     let e:Bool:=decide (a.tt ∈ rest)
     have hli:=Xo (nw:=nw) (fun p h=>(ay p h).1) aa bl rfl hz q bm ba e;have hstep_inv:=hli.1;have hpz0_lt:=hli.2.1;have an:z ∉ r.map J.tt:=fun hm=>bp (ai z |>.mp hm).1;have bg:z≠a.tt:=fun he=>b1 (hs ▸ by simp [he])
     let cws:=if e then nw::a::r else nw::r
     let cpz:=if e then (pz - a.c) - a.c else pz - a.c
     have m:(cws.map J.tt).Nodup:=by
      cases hka:e <;> simp only [cws,hka,↓reduceIte,AB]
      . exact List.nodup_cons.mpr ⟨an,aq⟩
      . exact List.nodup_cons.mpr ⟨by simp [nw,bg,an],List.nodup_cons.mpr ⟨ax,aq⟩⟩
     have n:∀ w ∈ cws,d6 M pairs lanes w:=by
      cases hka:e <;> simp only [cws,hka,↓reduceIte,AB]
      . intro w hw;rcases List.mem_cons.mp hw with rfl | hw;exact ad;exact ao w hw
      . intro w hw;rcases List.mem_cons.mp hw with rfl | hw;exact ad;rcases List.mem_cons.mp hw with rfl | hw;exact aa;exact ao w hw
     have al:(cws.map J.tt).toFinset=insert z rest:=by
      cases hka:e <;> simp only [cws,hka,↓reduceIte,AB]
      . have ha':a.tt ∉ rest:=by simpa [e] using hka
        ext v;simp only [BV,CV,AY,BR,ai,nw]
        constructor
        . rintro (rfl | ⟨hv,_⟩);exact AL rfl;exact AI hv
        . rintro (rfl | hv);exact AL rfl;exact AI ⟨hv,fun h=>ha' (h ▸ hv)⟩
      . have ha':a.tt ∈ rest:=by simpa [e] using hka
        ext v;simp only [BV,CV,AY,BR,ai,nw]
        constructor
        . rintro (rfl | rfl | ⟨hv,_⟩);exact AL rfl;exact AI ha';exact AI hv
        . rintro (rfl | hv);exact AL rfl
          by_cases h1:v=a.tt
          . exact AI (AL h1)
          . exact AI (AI ⟨hv,h1⟩)
     have f:cws.length ≤ k+3:=by
      rw [← BO J.tt,← AP m,al,AJ bp];omega
     have o:cpz&&&gd=gd:=F9 ay m n hstep_inv (al ▸ htl_tr0) hle';have b0:(pz - a.c)&&&gd=gd:=by
      rw [y9 lanes.length (pz - a.c) hpz0_lt];intro l hl;have h32c:=(y9 lanes.length cpz hstep_inv.1).mp o l hl
      cases hka:e <;> simp only [cpz,hka,↓reduceIte,AB] at h32c
      . exact h32c
      . have hac_bl:=r4 aa
        have hsa:=l5 lanes.length (pz - a.c) a.c hpz0_lt hac_bl.1
         (fun j hj=>by rw [(hli.2.2 j hj).2];have:=ba j hj;have:=(hac_bl.2 j hj).1;omega)
        rw [hsa.2 l hl] at h32c;omega
     have bq:c0 false cws=m60:=R5 hp n (al ▸ htl_tr0);have af:AC (AC 0 (c0 false l0)) (c0 false post)=c0 false r:=by
      simp [r,z5]
     have dl:⟨z,cpz,cws⟩ ∈ D3 M m60 gd (k+3) ws.length ls pz ws a (AC 0 (c0 false l0)) r post:=by
      unfold D3;have hpor':A6 ls a.tt (BA M a.tt)=true:=by simpa [u4,← bl] using cr
      have hpz0':AE (AD (AX pz a.c) gd) gd=true:=Nat.beq_eq.mpr b0;have hfr':u7 M (BA M a.tt) ws=true:=by simpa [u4,← bl] using cf
      simp only [hpor',AN,AB,↓reduceIte,hpz0',hfr',CI];have be:(⟨BA M a.tt,BA m60 a.lo,BA m60 a.hi,a.a0,a.s1,a.s0,a.b,a.a,a.c,a.nc⟩:J)=nw:=by
       simp [nw,bl]
      have au:AC (AC (AC 0 (c0 false l0)) (c0 false post)) a.a0 =
        e4 false nw|||c0 false r:=by
       rw [af,i1,BH];rfl
      rw [be,au,show BA M a.tt=z from bl.symm]
      cases hka:e <;> simp only [cws,cpz,hka,↓reduceIte,AB] at m n al f o bq ⊢
      . left
        have ab:AT ws.length (k+3)=true:=Nat.ble_eq.mpr cp;have u:AE (e4 false nw|||c0 false r) m60=true:=by simpa [BP,m8] using bq
        simp [ab,u]
      . right
        have ab:AT (AG ws.length) (k+3)=true:=Nat.ble_eq.mpr (by simp at f;omega)
        have ar:AE (AD (AX (AX pz a.c) a.c) gd) gd=true:=Nat.beq_eq.mpr o;have u:AE (AC (e4 false nw|||c0 false r) a.s0) m60=true:=by
         rw [BP,i1,← bq,m8,m8];apply AH;intro i;simp only [AQ];change ((e4 false nw).testBit i||(c0 false r).testBit i||(e4 false a).testBit i) =
             ((e4 false nw).testBit i||((e4 false a).testBit i||(c0 false r).testBit i))
         cases (e4 false nw).testBit i <;> cases (c0 false r).testBit i <;> cases (e4 false a).testBit i <;> rfl
        simp only [ab,ar,u,EA,↓reduceIte,List.mem_singleton];rfl
     have cd:⟨z,cpz,cws⟩ ∈ v7 M m60 gd (k+3) ws.length ls pz ws ws [] 0:=by
      have cl:⟨z,cpz,cws⟩ ∈ v7 M m60 gd (k+3) ws.length ls pz ws (l0++(a::post)) [] 0:=by
       apply Zc l0 [] 0 post ⟨z,cpz,cws⟩;simpa [r] using dl
      rwa [← bj] at cl
     have cc:AE ws.length (k+4)=false:=by
      cases hb:AE ws.length (k+4)
      . rfl
      . have:=Nat.beq_eq.mp hb;omega
     exact ⟨⟨z,cpz,cws⟩,false,by simp [cc,cd,m60,gd],zs',hle',m,n,hstep_inv,al ▸ t⟩
theorem Cd {M target:ℕ} {avM_fn:ℕ->Finset ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (z:target≠0) (y:target≠M)
  (hp:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
            M.testBit pq.2=true/\target.testBit pq.2=false)
  (t:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1 ≤ p.2/\¬ j7 (e6 p.1) (f4 p.1) (target&&&p.1) (p.2 - 1) 1 (avM_fn p.1)) :
  ∀ (k:ℕ) (nb:Bool) (ls pz:ℕ) (zs:List ℕ) (ws:List J),
   (ws.map J.tt).Nodup->(∀ w ∈ ws,d6 M pairs lanes w) ->
   r9 avM_fn lanes k nb.toNat pz ws ->
   m4 (e6 M) (f4 M) target nb.toNat ls zs (ws.map J.tt).toFinset ->
   zs.length ≤ k ->
   j1 M target (M^^^target) (2^pairs.length - 1) (g7 lanes.length) k nb ls pz ws=true:=by
 intro k;induction k with
 | zero =>
  intro nb ls pz zs ws h _ _ e f;have a2:zs=[]:=CX (by omega)
  subst a2;obtain ⟨x,rfl,hx⟩:=I4 h e
  cases nb <;> simp [j1,w5,Cv,hx]
 | succ k ih =>
  cases k with
  | zero =>
   intro nb ls pz zs ws h _ _ e f
   cases nb
   . unfold j1 w5;simp only [AB,↓reduceIte];exact R6 h (n2 e) f
   . unfold j1 w5;simp only [↓reduceIte];exact R6 h (n2 e) f
  | succ k =>
   cases k with
   | zero =>
    intro nb ls pz zs ws h s _ e f
    cases nb
    . unfold j1 w5;simp only [AB,↓reduceIte];exact Bz h (fun w hw=>(s w hw).sub) z y (n2 e) f
    . unfold j1 w5;simp only [↓reduceIte];exact Bz h (fun w hw=>(s w hw).sub) z y (n2 e) f
   | succ k =>
    intro nb ls pz zs ws h s v e f;have m:ws.length ≤ k+4:=by
     have hc:=n3 (n2 e);rw [AP h,BO] at hc;omega
    apply Ze (M:=M) (target:=target) (pairs:=pairs) (lanes:=lanes) (M^^^target) k nb ⟨ls,pz,ws⟩
     h s m
    rw [AF]
    by_cases hg:ws.map J.tt=[target]
    . left;simp [Cv,hg]
    . right
      obtain ⟨c,nb',l,zs',hle',hnc,q,j,i⟩:=aB hp t h s v e f hg;unfold t4;simp only [w7]
      by_cases o:(!nb||AE ws.length (k+4))=true
      . simp only [o,↓reduceIte] at l ⊢
        obtain ⟨n,rfl,u⟩:=l;have r:AE (c0 false ws) (2^pairs.length - 1)=true:=Nat.beq_eq.mpr n;simp only [r,↓reduceIte,DL,CS,BK];exact ⟨c,u,ih false c.ls c.pz zs' c.ws hnc q j i hle'⟩
      . simp only [o,AB,↓reduceIte,AM,DL,CS,AF,BK] at l ⊢
        rcases l with ⟨rfl,u⟩ | ⟨rfl,aa⟩
        . left;exact ⟨c,u,ih true c.ls c.pz zs' c.ws hnc q j i hle'⟩
        . right;exact ⟨c,aa,ih false c.ls c.pz zs' c.ws hnc q j i hle'⟩
def x4 (tt:ℕ):List (ℕ×ℕ)->ℕ
 | []=>0
 | (m,_)::rest=>(if AE (AD tt m) 0 then 1 else 0)+64*x4 tt rest
def x5 (tt:ℕ):List (ℕ×ℕ)->ℕ
 | []=>0
 | (m,_)::rest=>(if AE (AD tt m) m then 1 else 0)+64*x5 tt rest
lemma Yd (tt:ℕ) (lanes:List (ℕ×ℕ)) :
  G7 (x4 tt lanes) lanes.length (fun l=>tt&&&(lanes.getD l (0,0)).1=0):=by
 induction lanes with
 | nil=>exact ⟨by simp [x4],fun l hl=>by simp at hl⟩
 | cons p rest ih =>
  unfold x4;have e:(if AE (AD tt p.1) 0 then 1 else 0) ≤ 1:=by split_ifs <;> decide
  refine ⟨?_,fun l hl=>?_⟩
  . simp only [BE,CE,CF];have:=ih.1;omega
  . cases l with
    | zero =>
     rw [n7];simp only [DT];have hm:((if AE (AD tt p.1) 0 then 1 else 0)+64*x4 tt rest) % 64 =
       (if AE (AD tt p.1) 0 then 1 else 0):=by omega
     rw [hm];refine ⟨e,fun he=>?_⟩;simpa [BP,i5] using he
    | succ l =>
     rw [n6];have hd:((if AE (AD tt p.1) 0 then 1 else 0)+64*x4 tt rest)/64 =
       x4 tt rest:=by omega
     rw [hd];simpa [DU] using ih.2 l (CM hl)
lemma Ye (tt:ℕ) (lanes:List (ℕ×ℕ)) :
  G7 (x5 tt lanes) lanes.length (fun l=>tt&&&(lanes.getD l (0,0)).1=(lanes.getD l (0,0)).1):=by
 induction lanes with
 | nil=>exact ⟨by simp [x5],fun l hl=>by simp at hl⟩
 | cons p rest ih =>
  unfold x5;have e:(if AE (AD tt p.1) p.1 then 1 else 0) ≤ 1:=by split_ifs <;> decide
  refine ⟨?_,fun l hl=>?_⟩
  . simp only [BE,CE,CF];have:=ih.1;omega
  . cases l with
    | zero =>
     rw [n7];simp only [DT];have hm:((if AE (AD tt p.1) p.1 then 1 else 0)+64*x5 tt rest) % 64 =
       (if AE (AD tt p.1) p.1 then 1 else 0):=by omega
     rw [hm];refine ⟨e,fun he=>?_⟩;simpa [BP,i5] using he
    | succ l =>
     rw [n6];have hd:((if AE (AD tt p.1) p.1 then 1 else 0)+64*x5 tt rest)/64 =
       x5 tt rest:=by omega
     rw [hd];simpa [DU] using ih.2 l (CM hl)
lemma G6 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  {ws:List J} (j:∀ w ∈ ws,d6 M pairs lanes w) (f:ws.length ≤ 63) :
  f1 ws < 64^lanes.length /\
  ∀ l < lanes.length,b9 (f1 ws) l=g8 ws l/\g8 ws l ≤ ws.length:=by
 induction ws with
 | nil =>
  exact ⟨Nat.pos_of_ne_zero (by positivity),fun l _=>⟨by simp [f1,g8,J8],by simp [g8]⟩⟩
 | cons w rest ih =>
  have hwf_w:=j w (by simp)
  have h:∀ x ∈ rest,d6 M pairs lanes x:=fun x hx=>j x (CL _ hx);have ⟨i,e⟩:=ih h (by simp only [BE] at f;omega)
  have hc_bl:=r4 hwf_w;have hadd:=Q9 lanes.length w.c (f1 rest) hc_bl.1 i (fun l hl=>by
   have:=(hc_bl.2 l hl).1;have:=(e l hl).1;have:=(e l hl).2
   simp only [BE] at f;omega)
  refine ⟨hadd.1,fun l hl=>?_⟩;change b9 (w.c+f1 rest) l=b9 w.c l+g8 rest l /\
   b9 w.c l+g8 rest l ≤ rest.length+1
  rw [hadd.2 l hl,(e l hl).1]
  have:=(hc_bl.2 l hl).1;have:=(e l hl).2
  exact ⟨rfl,by omega⟩
end Soundness
section CircP
def i6:ℕ:=36
def b5:ℕ:=68719476735
def g6:ℕ:=11848289465
lemma aT:b5=2^i6 - 1:=by decide +kernel
lemma z6 (r:ℕ):b5.testBit r=decide (r < i6):=by
 rw [aT,AO]
def Db:List (Fin 6×Fin 6):=[(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,0),(1,1),(1,2),(1,3),(1,4),(1,5),(2,0),(2,1),(2,2),(2,3),(2,4),(2,5),(3,0),(3,1),(3,2),(3,3),(3,4),(3,5),(4,0),(4,1),(4,2),(4,3),(4,4),(4,5),(5,0),(5,1),(5,2),(5,3),(5,4),(5,5)]
def dC (p:Fin 6×Fin 6):List Bool:=PEqualNP.Represents.oneEach p.1 p.2
def y0:List (List Bool):=Db.map dC
def X:List ℕ:=[63,4032,258048,16515072,1056964608,67645734912,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040]
def Ay (M:ℕ):Finset ℕ:=(X.map (·&&&M)).toFinset.filter (fun w=>w≠0/\w≠M)
def a5 (M k:ℕ):Prop:=¬ j7 (e6 M) (f4 M) (g6&&&M) k 1 (Ay M)
def D8 (M:ℕ) (pairs:List (ℕ×ℕ)) (lanes:List (ℕ×ℕ)) (w:J):Bool :=
 AE (AD w.tt M) w.tt&&!AE w.tt 0&&!AE w.tt M &&
 AE w.lo (t7 pairs w.tt)&&AE w.hi (t6 pairs w.tt) &&
 AE w.s1 (BA w.lo w.hi)&&AE w.s0 (AD w.lo w.s1) &&
 AE w.a0 (BA w.s1 w.s0) &&
 AE w.a (x4 w.tt lanes)&&AE w.b (x5 w.tt lanes) &&
 AE w.c (AC w.a w.b)&&AE w.nc (BA (m7 lanes.length) w.c)
def F0 (pairs:List (ℕ×ℕ)) (lanes:List (ℕ×ℕ)) (w:ℕ):J :=
 let lo:=t7 pairs w
 let hi:=t6 pairs w
 let s1:=BA lo hi
 let s0:=AD lo s1
 let a0:=BA s1 s0
 let a:=x4 w lanes
 let b:=x5 w lanes
 let c:=AC a b
 let nc:=BA (m7 lanes.length) c
 ⟨w,lo,hi,s0,s1,a0,a,b,c,nc⟩
def v3:List ℕ->List ℕ->List ℕ
 | [],acc=>acc.reverse
 | x::xs,acc=>if acc.contains x then v3 xs acc else v3 xs (x::acc)
lemma J7 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:J}
  (h:D8 M pairs lanes w=true):d6 M pairs lanes w:=by
 unfold D8 at h;simp only [AW,BL,BP,i5,i1,u4] at h;obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨e,_⟩,_⟩,hlo⟩,hhi⟩,hs1⟩,hs0⟩,ha0⟩,ha⟩,hb⟩,hc⟩,hnc⟩:=h;refine ⟨e,hlo,hhi,hs1,hs0,ha0,?_,?_,hc,hnc⟩
 . rw [ha];exact Yd w.tt lanes
 . rw [hb];exact Ye w.tt lanes
def step (w:List Bool) (g:Gate):List Bool :=
 w++[g.op.eval (g.inputs.map fun i=>w.getD i false)]
def f8 (J:List (List Bool)) (i:ℕ):ℕ:=w9 (J.map fun w=>w.getD i false)
theorem Zn (J:List (List Bool)) (i r:ℕ) :
  (J.map fun w=>w.getD i false).getD r false=(J.getD r []).getD i false:=by
 simp only [List.getD_eq_getElem?_getD,List.getElem?_map];cases J[r]? <;> simp
theorem w4 (J:List (List Bool)) (i r:ℕ) :
  (f8 J i).testBit r=(J.getD r []).getD i false:=by
 rw [f8,T3,Zn]
theorem T8 {J:List (List Bool)} {r:ℕ} (h:r < J.length):J.getD r [] ∈ J:=by
 simp only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h,Option.getD_some];exact BM h
theorem T7 {J:List (List Bool)} {r:ℕ} (h:J.length ≤ r):J.getD r []=[]:=by
 simp [List.getD_eq_getElem?_getD,List.getElem?_eq_none h]
theorem Zp {w:List Bool} {g:Gate} {i:ℕ} (hi:i≠w.length) :
  (step w g).getD i false=w.getD i false:=by
 simp only [step,List.getD_eq_getElem?_getD]
 rcases Nat.lt_or_gt_of_ne hi with h | h
 . rw [List.getElem?_append_left h]
 . rw [List.getElem?_eq_none (by simp;omega),List.getElem?_eq_none (by omega)]
theorem Zo {w:List Bool} {g:Gate} :
  (step w g).getD w.length false=g.op.eval (g.inputs.map fun i=>w.getD i false):=by
 simp [step,List.getD_eq_getElem?_getD]
theorem Ct (J:List (List Bool)) (g:Gate) (r:ℕ) :
  (J.map (fun w=>step w g)).getD r []=if r < J.length then step (J.getD r []) g else []:=by
 simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
 by_cases h:r < J.length
 . simp [h]
 . simp [h]
theorem U0 {J:List (List Bool)} {L:ℕ} (hl:∀ w ∈ J,w.length=L) (g:Gate) {i:ℕ}
  (hi:i≠L):f8 (J.map (fun w=>step w g)) i=f8 J i:=by
 apply AH;intro r;rw [w4,w4,Ct]
 by_cases h:r < J.length
 . simp only [h,↓reduceIte];rw [Zp (by rw [hl _ (T8 h)];exact hi)]
 . simp only [h,↓reduceIte];rw [T7 (CA h)]
theorem aD {J:List (List Bool)} {L:ℕ} (hl:∀ w ∈ J,w.length=L) {i:ℕ}
  (hi:L ≤ i):f8 J i=0:=by
 apply AH;intro r;rw [w4,DF]
 by_cases h:r < J.length
 . exact List.getD_eq_default _ _ (by rw [hl _ (T8 h)];exact hi)
 . rw [T7 (CA h)];rfl
theorem bA {J:List (List Bool)} (hN:J.length=i6) (i r:ℕ) (hr:i6 ≤ r) :
  (f8 J i).testBit r=false:=by
 rw [w4,T7 (by omega)];rfl
lemma Cy {x:ℕ} (hx:∀ r,i6 ≤ r->x.testBit r=false):x&&&b5=x:=by
 apply AH;intro r;rw [AK,z6]
 by_cases h:r < i6 <;> simp [h];exact hx r (CA h)
lemma Dc {x:ℕ} (hx:∀ r,i6 ≤ r->x.testBit r=false):x|||b5=b5:=by
 apply AH;intro r;rw [AQ,z6]
 by_cases h:r < i6 <;> simp [h];exact hx r (CA h)
def U1 (g:Gate):Prop :=
 g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)/\g.inputs.length ≤ 2
theorem x7 {J:List (List Bool)} {L:ℕ} (hl:∀ w ∈ J,w.length=L)
  (hN:J.length=i6) (g:Gate) (z:ℕ)
  (hz:∀ r,(r < i6->z.testBit r =
    g.op.eval (g.inputs.map fun i=>(J.getD r []).getD i false)) /\
   (i6 ≤ r->z.testBit r=false)) :
  f8 (J.map (fun w=>step w g)) L=z:=by
 apply AH;intro r;rw [w4,Ct]
 by_cases h:r < J.length
 . simp only [h,↓reduceIte]
   have:=Zo (w:=J.getD r []) (g:=g)
   rw [hl _ (T8 h)] at this;rw [this,(hz r).1 (hN ▸ h)]
 . simp only [h,↓reduceIte];rw [(hz r).2 (by omega)];rfl
def De:GateOp->Bool
 | GateOp.not=>true
 | _=>false
def w6 (gs:List Gate):ℕ :=
 (gs.filter fun g=>De g.op).length
lemma Xg (C:Circuit):w6 C.gates=PEqualNP.NotBracket.notCount C:=by
 unfold w6 PEqualNP.NotBracket.notCount
 congr 1
 apply List.filter_congr;intro g _
 cases g.op <;> rfl
theorem aG {J:List (List Bool)} {L:ℕ} (hl:∀ w ∈ J,w.length=L)
  (hN:J.length=i6) (av:Finset ℕ) (e:∀ i,j2 b5 av (f8 J i))
  (g:Gate) (hg:U1 g) :
  ∃ z,(j2 b5 av z\/(∃ a ∈ av,∃ b ∈ av,a≠b/\z ∈ e6 b5 a b) \/
    (g.op=GateOp.not/\∃ a ∈ av,z ∈ f4 b5 a)) /\
   f8 (J.map (fun w=>step w g)) L=z:=by
 obtain ⟨op,inputs⟩:=g;obtain ⟨o,n⟩:=hg;simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at o;simp only at n;have hi:=bA hN;have l:∀ r,i6 ≤ r->b5.testBit r=false:=fun r hr=>by rw [z6];simp;omega
 have hmk':∀ r,r < i6->b5.testBit r=true:=fun r hr=>by rw [z6];simp;omega
 match inputs,n with
 | [],_ =>
  rcases o with rfl | rfl | rfl
  . refine ⟨b5,AL (AI (AL rfl)),x7 hl hN _ _ ?_⟩
    intro r;exact ⟨fun hr=>by simp [hmk' r hr,GateOp.eval],l r⟩
  . refine ⟨0,AL (AL rfl),x7 hl hN _ _ ?_⟩
    intro r;exact ⟨fun _=>by simp [GateOp.eval],fun _=>by simp⟩
  . refine ⟨b5,AL (AI (AL rfl)),x7 hl hN _ _ ?_⟩
    intro r;exact ⟨fun hr=>by simp [hmk' r hr,GateOp.eval],l r⟩
 | [i],_ =>
  rcases o with rfl | rfl | rfl
  . refine ⟨f8 J i,AL (e i),x7 hl hN _ _ ?_⟩
    intro r;exact ⟨fun _=>by simp [w4,GateOp.eval],hi i r⟩
  . refine ⟨f8 J i,AL (e i),x7 hl hN _ _ ?_⟩
    intro r;exact ⟨fun _=>by simp [w4,GateOp.eval],hi i r⟩
  . refine ⟨b5^^^f8 J i,?_,x7 hl hN _ _ ?_⟩
    . rcases e i with h0 | h1 | m
      . left;right;left;simp [h0]
      . left;left;simp [h1]
      . by_cases k:b5^^^f8 J i=0
        . exact AL (AL k)
        . by_cases f:b5^^^f8 J i=b5
          . exact AL (AI (AL f))
          . exact AI (AI ⟨rfl,f8 J i,m,Finset.mem_filter.mpr ⟨CO _,k,f⟩⟩)
    . intro r;exact ⟨fun hr=>by simp [BB,hmk' r hr,w4,GateOp.eval],
       fun hr=>by simp [BB,l r hr,hi i r hr]⟩
 | [i,j],_ =>
  rcases o with rfl | rfl | rfl
  . refine ⟨f8 J i&&&f8 J j,?_,x7 hl hN _ _ ?_⟩
    . by_cases k:f8 J i&&&f8 J j=0
      . exact AL (AL k)
      . by_cases f:f8 J i&&&f8 J j=b5
        . exact AL (AI (AL f))
        . rcases e i with v | u | t
          . simp [v] at k
          . left;rw [u,BQ,Cy (hi j)];exact e j
          . rcases e j with s | q | p
            . simp [s] at k
            . left;rw [q,Cy (hi i)];exact e i
            . by_cases he:f8 J i=f8 J j
              . left;rw [he,CB];exact e j
              . exact AI (AL ⟨_,t,_,p,he,Finset.mem_filter.mpr ⟨by simp,k,f⟩⟩)
    . intro r;exact ⟨fun _=>by simp [w4,GateOp.eval],fun hr=>by simp [hi i r hr]⟩
  . refine ⟨f8 J i|||f8 J j,?_,x7 hl hN _ _ ?_⟩
    . by_cases k:f8 J i|||f8 J j=0
      . exact AL (AL k)
      . by_cases f:f8 J i|||f8 J j=b5
        . exact AL (AI (AL f))
        . rcases e i with v | u | t
          . left;rw [v,FA];exact e j
          . rw [u,BH,Dc (hi j)] at f;exact absurd rfl f
          . rcases e j with s | q | p
            . left;rw [s,DK];exact e i
            . rw [q,Dc (hi i)] at f;exact absurd rfl f
            . by_cases he:f8 J i=f8 J j
              . left;rw [he,Nat.or_self];exact e j
              . exact AI (AL ⟨_,t,_,p,he,Finset.mem_filter.mpr ⟨by simp,k,f⟩⟩)
    . intro r;exact ⟨fun _=>by simp [w4,GateOp.eval],fun hr=>by simp [hi i r hr,hi j r hr]⟩
  . refine ⟨b5^^^f8 J i,?_,x7 hl hN _ _ ?_⟩
    . rcases e i with h0 | h1 | m
      . left;right;left;simp [h0]
      . left;left;simp [h1]
      . by_cases k:b5^^^f8 J i=0
        . exact AL (AL k)
        . by_cases f:b5^^^f8 J i=b5
          . exact AL (AI (AL f))
          . exact AI (AI ⟨rfl,f8 J i,m,Finset.mem_filter.mpr ⟨CO _,k,f⟩⟩)
    . intro r;exact ⟨fun hr=>by simp [BB,hmk' r hr,w4,GateOp.eval],
       fun hr=>by simp [BB,l r hr,hi i r hr]⟩
 | _::_::_::_,h=>simp at h
def G8 (gs:List Gate) (J:List (List Bool)):List (List Bool) :=
 gs.foldl (fun J g=>J.map (fun w=>step w g)) J
theorem aL (gs:List Gate) :
  ∀ J,G8 gs J=J.map (fun w=>gs.foldl step w):=by
 induction gs with
 | nil=>intro J;simp [G8]
 | cons g gs ih=>intro J;show G8 gs (J.map (fun w=>step w g))=_;rw [ih,FN];rfl
theorem aM (gs:List Gate) (hg:∀ g ∈ gs,U1 g)
  (p:g6≠0) (n:g6≠b5) :
  ∀ (L:ℕ) (J:List (List Bool)) (av:Finset ℕ),(∀ w ∈ J,w.length=L)->J.length=i6 ->
   (∀ i,j2 b5 av (f8 J i))->∀ o,f8 (G8 gs J) o=g6 ->
   j7 (e6 b5) (f4 b5) g6 gs.length (w6 gs) av:=by
 induction gs with
 | nil =>
  intro L J av _ _ e o ho
  rcases (ho ▸ e o) with h0 | h1 | l
  . exact absurd h0 p
  . exact absurd h1 n
  . exact l
 | cons g gs ih =>
  intro L J av hl hN e o ho;obtain ⟨z,hz,h⟩:=aG hl hN av e g (hg g (by simp))
  have hl':∀ w ∈ J.map (fun w=>step w g),w.length=L+1:=by
   intro w hw;obtain ⟨w0,m,rfl⟩:=List.mem_map.mp hw;simp [step,hl w0 m]
  have hN':(J.map (fun w=>step w g)).length=i6:=by simp [hN]
  have f:w6 gs ≤ w6 (g::gs):=by
   unfold w6;rw [List.filter_cons];split_ifs <;> simp
  rw [BE]
  rcases hz with q | ⟨a,ha,b,hb,r,hz⟩ | ⟨k,a,ha,hz⟩
  . have hinv':∀ i,j2 b5 av (f8 (J.map (fun w=>step w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw [h];exact q
     . rw [U0 hl g hi];exact e i
    exact AL (B5 (ih (fun g hg'=>hg g (CL _ hg')) (L+1) _ av hl' hN' hinv' o ho) f)
  . have hinv':∀ i,j2 b5 (insert z av) (f8 (J.map (fun w=>step w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw [h];exact AI (AI (BS _ _))
     . rw [U0 hl g hi]
       rcases e i with h0 | h1 | hm
       . exact AL h0
       . exact AI (AL h1)
       . exact AI (AI (BT hm))
    exact AI (AL ⟨a,ha,b,hb,r,z,hz,
     B5 (ih (fun g hg'=>hg g (CL _ hg')) (L+1) _ (insert z av) hl' hN' hinv' o ho) f⟩)
  . have hinv':∀ i,j2 b5 (insert z av) (f8 (J.map (fun w=>step w g)) i):=by
     intro i;by_cases hi:i=L
     . subst hi;rw [h];exact AI (AI (BS _ _))
     . rw [U0 hl g hi]
       rcases e i with h0 | h1 | hm
       . exact AL h0
       . exact AI (AL h1)
       . exact AI (AI (BT hm))
    have hnc_succ:w6 (g::gs)=w6 gs+1:=by
     unfold w6;rw [List.filter_cons,ite_eq_left (by simp [De,k])];simp
    have j:w6 (g::gs) - 1=w6 gs:=by omega
    exact AI (AI ⟨by omega,a,ha,z,hz,
     j.symm ▸ ih (fun g hg'=>hg g (CL _ hg')) (L+1) _ (insert z av) hl' hN' hinv' o ho⟩)
lemma cP:y0.length=i6:=by decide +kernel
lemma Dd:∀ w ∈ y0,w.length=12:=by decide +kernel
lemma F8:g6≠0/\g6≠b5/\g6&&&b5=g6:=by decide +kernel
lemma bE:(DA 12).all (fun i =>
 let x:=f8 y0 i
 AE x 0||AE x b5||(X.map (fun u=>AD u b5)).contains x)=true:=by decide +kernel
lemma bD:w9 (Db.map (fun p=>(11848289465:ℕ).testBit (6*p.1.val+p.2.val)))=g6:=by decide +kernel
def J2 (i j w:Nat):Nat :=
 I1 (FB 2 i) fun pi=>I1 (FB 2 j) fun pj =>
  DB (motive:=fun _=>Nat) (BA w (AC pi pj)) w (Bool.beq (AE (AD w pi) 0) (AE (AD w pj) 0))
lemma q8N (i j w:Nat):J2 i j w=if w.testBit i=w.testBit j then w else w^^^((2^i)|||(2^j)):=by
 unfold J2;rw [A7,A7,L6,L6];cases w.testBit i <;> cases w.testBit j <;> rfl
theorem Yo (i j w k:Nat) :
  (J2 i j w).testBit k=w.testBit (Equiv.swap i j k):=by
 rw [q8N]
 by_cases eqij:i=j
 . subst j;simp
 by_cases ki:k=i
 . subst k;simp only [Equiv.swap_apply_left]
   by_cases h:w.testBit i=w.testBit j
   . simpa only [ite_eq_left h] using h
   . simp only [ite_eq_right h,BB,AQ,EO,CQ]
     cases a:w.testBit i <;> cases b:w.testBit j <;> simp_all
 by_cases kj:k=j
 . subst k
   simp only [Equiv.swap_apply_right]
   by_cases h:w.testBit i=w.testBit j
   . simpa only [ite_eq_left h] using h.symm
   . simp only [ite_eq_right h,BB,AQ,
      EO,EV]
     cases a:w.testBit i <;> cases b:w.testBit j <;> simp_all
 . rw [Equiv.swap_apply_of_ne_of_ne ki kj]
   split
   . rfl
   . simp [BB,EL (Ne.symm ki),
      EL (Ne.symm kj)]
def l7:List (Nat×Nat)->Nat->Nat
 | [],w=>w
 | (i,j)::xs,w=>J2 i j (l7 xs w)
def S5:List (Nat×Nat)->Equiv.Perm Nat
 | []=>Equiv.refl _
 | (i,j)::xs=>(Equiv.swap i j).trans (S5 xs)
theorem F7 (xs:List (Nat×Nat)) (w k:Nat) :
  (l7 xs w).testBit k=w.testBit (S5 xs k):=by
 induction xs generalizing k with
 | nil=>rfl
 | cons p tail ih =>
  rcases p with ⟨i,j⟩
  exact (Yo i j _ k).trans (ih _)
theorem Ym (xs:List (Nat×Nat)):FK (l7 xs):=by
 intro x y eq;apply AH;intro k;obtain ⟨j,rfl⟩:=(S5 xs).surjective k;simpa only [F7] using congrArg (fun z:Nat=>z.testBit j) eq
theorem Yl (xs:List (Nat×Nat)) (a b:Nat) :
  l7 xs (a&&&b)=l7 xs a&&&l7 xs b:=by
 apply AH;intro j;simp only [F7,AK]
theorem Yu (xs:List (Nat×Nat)) (a b:Nat) :
  l7 xs (a|||b)=l7 xs a|||l7 xs b:=by
 apply AH;intro j;simp only [F7,AQ]
theorem Yn (xs:List (Nat×Nat)) (a b:Nat) :
  l7 xs (a^^^b)=l7 xs a^^^l7 xs b:=by
 apply AH;intro j;simp only [F7,BB]
theorem Yf (xs:List (Nat×Nat)):l7 xs 0=0:=by
 apply AH;intro j;simp [F7]
theorem Xr (xs:List (Nat×Nat)) (m g:Nat) (k nu:Nat) (s:Finset Nat) :
  j7 (e6 m) (f4 m) g k nu s ->
  j7 (e6 (l7 xs m)) (f4 (l7 xs m))
   (l7 xs g) k nu (s.image (l7 xs)):=by
 let f:=l7 xs
 have fi:FK f:=Ym xs;have z0:f 0=0:=Yf xs;have i {x:Nat} (hn:x≠0/\x≠m):f x≠0/\f x≠f m :=
  ⟨fun eq=>hn.1 (fi (eq.trans z0.symm)),fun eq=>hn.2 (fi eq)⟩
 induction k generalizing nu s with
 | zero =>
  intro h;exact DJ f h
 | succ k ih =>
  rintro (skip | ⟨a,ha,b,hb,ne,z,hz,next⟩ | ⟨j,a,ha,z,hz,next⟩)
  . exact AL (ih nu s skip)
  . obtain ⟨member,pr⟩:=Finset.mem_filter.mp hz
    refine AI (AL ⟨f a,DJ f ha,f b,DJ f hb,
     fun e=>ne (fi e),f z,Finset.mem_filter.mpr ⟨?_,i pr⟩,?_⟩)
    . rcases Finset.mem_insert.mp member with rfl | h
      . exact Finset.mem_insert.mpr (AL (Yl xs a b))
      . rcases Finset.mem_singleton.mp h with rfl
        exact Finset.mem_insert.mpr (AI (Finset.mem_singleton.mpr (Yu xs a b)))
    . simpa only [FF] using ih nu _ next
  . obtain ⟨member,pr⟩:=Finset.mem_filter.mp hz
    refine AI (AI ⟨j,f a,DJ f ha,f z,Finset.mem_filter.mpr
     ⟨?_,i pr⟩,?_⟩)
    . rcases Finset.mem_singleton.mp member with rfl
      exact Finset.mem_singleton.mpr (Yn xs m a)
    . simpa only [FF] using ih (nu - 1) _ next
def k3 (M:ℕ) (A:List ℕ):Finset ℕ:=(A.map (·&&&M)).toFinset.filter (fun w=>w≠0/\w≠M)
def N (M:ℕ) (A:List ℕ) (k:ℕ):Prop :=
 ¬ j7 (e6 M) (f4 M) (g6&&&M) k 1 (k3 M A)
def A4:List ℕ->ℕ->List ℕ
 | [],_=>[]
 | x::xs,am=>if am % 2=1 then x::A4 xs (am/2) else A4 xs (am/2)
def B (am:ℕ):List ℕ:=A4 X am
theorem Yh {M k:ℕ} (h:a5 M k):N M X k:=h
theorem Ca {M k:ℕ} (h:N M X k):a5 M k:=h
theorem aQ {M:ℕ} {A A':List ℕ} (h:∀ a ∈ A,a ∈ A'):k3 M A ⊆ k3 M A':=by
 intro x hx;simp only [k3,BF,BR,CK] at hx ⊢;obtain ⟨⟨a,ha,rfl⟩,h0,h1⟩:=hx;exact ⟨⟨a,h a ha,rfl⟩,h0,h1⟩
theorem Bn {M k:ℕ} {A A':List ℕ} (h:∀ a ∈ A,a ∈ A')
  (h':N M A' k):N M A k :=
 fun hb=>h' (D1 hb (aQ h))
theorem Xy {M k:ℕ} {A A':List ℕ} (h:A.all (fun a=>A'.contains a)=true)
  (h':N M A' k):N M A k :=
 Bn (fun a ha=>List.contains_iff_mem.mp (List.all_eq_true.mp h a ha)) h'
theorem J1 (L:List ℕ):∀ (am a:ℕ),a ∈ A4 L am->a ∈ L:=by
 induction L with
 | nil=>intro am a ha;simp [A4] at ha
 | cons x xs ih =>
  intro am a ha;simp only [A4] at ha;split_ifs at ha
  . rcases List.mem_cons.mp ha with rfl | h'
    . exact List.mem_cons.mpr (AL rfl)
    . exact List.mem_cons.mpr (AI (ih _ _ h'))
  . exact List.mem_cons.mpr (AI (ih _ _ ha))
theorem Xi (am:ℕ) {M k:ℕ} (h:a5 M k):N M (B am) k :=
 Bn (fun a ha=>J1 X am a ha) h
def Y (M:ℕ) (A:List ℕ) (K:ℕ) (e:List ℕ):Prop :=
 ∀ (zs:List ℕ) (S:Finset ℕ),zs.length ≤ K->S ⊆ k3 M A->(∀ r ∈ e,r&&&M ∈ S) ->
  ¬ m4 (e6 M) (f4 M) (g6&&&M) 1 0 zs S
theorem Q4 {M K:ℕ} {A:List ℕ} (h:Y M A K []) :
  N M A K:=by
 intro hb;obtain ⟨zs,f,S,hS,e⟩:=Yt hb;exact h zs S f hS (fun _ hr=>nomatch hr) e
theorem Zd (w:ℕ) {M K:ℕ} {A A' req:List ℕ}
  (hA:A.all (fun a=>a==w||A'.contains a)=true)
  (h1:Y M A' K req) (h2:Y M A K (w::req)):Y M A K req:=by
 intro zs S i hS e f
 by_cases hw:w&&&M ∈ S
 . refine h2 zs S i hS ?_ f
   intro r hr
   rcases List.mem_cons.mp hr with rfl | hr'
   . exact hw
   . exact e r hr'
 . refine h1 zs S i ?_ e f
   intro x hx;have hxA:=hS hx;simp only [k3,BF,BR,CK] at hxA ⊢;obtain ⟨⟨a,ha,rfl⟩,h0,h1'⟩:=hxA;refine ⟨⟨a,?_,rfl⟩,h0,h1'⟩;have hb:=List.all_eq_true.mp hA a ha
   simp only [AF,beq_iff_eq,CD] at hb
   rcases hb with rfl | h
   . exact absurd hx hw
   . exact h
def G9 (M:ℕ) (e:List ℕ) (l:List J):Bool :=
 e.all (fun r=>(l.map J.tt).contains (AD r M))
def j4 (M target:ℕ) (lanes:List (ℕ×ℕ)) (A:List ℕ):List J :=
 let pairs:=v5 M target (DA i6)
 let raw:=(A.map (fun x=>AD x M)).filter (fun y=>!AE y 0&&!AE y M)
 (v3 raw []).map (F0 pairs lanes)
def x3 (M target ngoal m60 guard binit K:ℕ) (lanes:List (ℕ×ℕ)) (e:List J)
  (A:List ℕ):Bool :=
 let pairs:=v5 M target (DA i6)
 AE (AD M b5) M &&
 AE target (AD g6 M)&&!AE target 0&&!AE target M &&
 AE ngoal (BA M target) &&
 AE m60 (2^pairs.length - 1) &&
 AE guard (g7 lanes.length) &&
 AE binit (k8 K lanes) &&
 AT K 15 &&
 lanes.all (fun p=>AE (AD p.1 M) p.1 &&
  !AE (AD g6 p.1) 0&&!AE (AD g6 p.1) p.1 &&
  AT 1 p.2&&AT p.2 (16+K)) &&
 decide (e.map J.tt).Nodup &&
 e.all (D8 M pairs lanes) &&
 A.all (fun x=>let y:=AD x M;AE y 0||AE y M||(e.map J.tt).contains y) &&
 e.all (fun w=>(A.map (fun x=>AD x M)).contains w.tt)
def Z (M target ngoal m60 guard binit K:ℕ) (lanes:List (ℕ×ℕ)):Bool :=
 let pairs:=v5 M target (DA i6)
 AE (AD M b5) M &&
 AE target (AD g6 M)&&!AE target 0&&!AE target M &&
 AE ngoal (BA M target) &&
 AE m60 (2^pairs.length - 1) &&
 AE guard (g7 lanes.length) &&
 AE binit (k8 K lanes) &&
 AT K 15 &&
 lanes.all (fun p=>AE (AD p.1 M) p.1 &&
  !AE (AD g6 p.1) 0&&!AE (AD g6 p.1) p.1 &&
  AT 1 p.2&&AT p.2 (16+K))
theorem Yz (M target ngoal m60 guard binit K:ℕ) (lanes:List (ℕ×ℕ)) (e:List J)
  (A:List ℕ) :
  x3 M target ngoal m60 guard binit K lanes e A =
   (Z M target ngoal m60 guard binit K lanes &&
   decide (e.map J.tt).Nodup &&
   e.all (D8 M (v5 M target (DA i6)) lanes) &&
   A.all (fun x=>let y:=AD x M;AE y 0||AE y M||(e.map J.tt).contains y) &&
   e.all (fun w=>(A.map (fun x=>AD x M)).contains w.tt)):=rfl
theorem Co:∀ (xs e:List ℕ) (y:ℕ),y ∈ v3 xs e<->y ∈ xs\/y ∈ e:=by
 intro xs
 induction xs with
 | nil=>intro e y;simp [v3]
 | cons x xs ih =>
  intro e y
  by_cases hc:e.contains x=true
  . have hx:x ∈ e:=List.contains_iff_mem.mp hc
    rw [v3,ite_eq_left hc,ih,CH];constructor
    . rintro (h | h)
      . exact AL (AI h)
      . exact AI h
    . rintro ((rfl | h) | h)
      . exact AI hx
      . exact AL h
      . exact AI h
  . rw [v3,ite_eq_right hc,ih,CH,CH]
    tauto
theorem Za:∀ (xs e:List ℕ),e.Nodup->(v3 xs e).Nodup:=by
 intro xs
 induction xs with
 | nil=>intro e h;rw [v3];exact List.nodup_reverse.mpr h
 | cons x xs ih =>
  intro e h
  by_cases hc:e.contains x=true
  . rw [v3,ite_eq_left hc];exact ih e h
  . rw [v3,ite_eq_right hc]
    exact ih _ (List.nodup_cons.mpr ⟨fun hx=>hc (List.contains_iff_mem.mpr hx),h⟩)
theorem cZ (pairs lanes:List (ℕ×ℕ)) (w:ℕ):(F0 pairs lanes w).tt=w:=rfl
theorem aJ (pairs lanes:List (ℕ×ℕ)) :
  ∀ L:List ℕ,(L.map (F0 pairs lanes)).map J.tt=L:=by
 intro L
 induction L with
 | nil=>rfl
 | cons x L ih=>simp only [BV,ih,cZ]
theorem Cw (M target:ℕ) (lanes:List (ℕ×ℕ)) (A:List ℕ) :
  (j4 M target lanes A).map J.tt =
   v3 ((A.map (fun x=>AD x M)).filter (fun y=>!AE y 0&&!AE y M)) [] :=
 aJ _ _ _
theorem aE {M:ℕ} {pairs lanes:List (ℕ×ℕ)} {y:ℕ} (hy:AD y M=y)
  (h0:AE y 0=false) (h1:AE y M=false) :
  D8 M pairs lanes (F0 pairs lanes y)=true:=by
 unfold D8 F0;simp only [hy,h0,h1,AZ,FO,CW]
theorem Cu {M target:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ} {w:J}
  (hw:w ∈ j4 M target lanes A) :
  ∃ x ∈ A,w=F0 (v5 M target (DA i6)) lanes (AD x M) /\
   AE (AD x M) 0=false/\AE (AD x M) M=false:=by
 simp only [j4,CK] at hw;obtain ⟨y,hy,rfl⟩:=hw;have h:=(Co _ [] y).mp hy;simp only [List.not_mem_nil,or_false,CT,CK,AW,
  BL] at h
 obtain ⟨⟨x,hx,rfl⟩,h0,h1⟩:=h;exact ⟨x,hx,rfl,h0,h1⟩
theorem S3 {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ}
  (h:Z M target ngoal m60 guard binit K lanes=true) :
  x3 M target ngoal m60 guard binit K lanes (j4 M target lanes A) A=true:=by
 rw [Yz,h,CC];simp only [AW,decide_eq_true_eq,CR];refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩
 . rw [Cw];exact Za _ _ List.nodup_nil
 . intro w hw
   obtain ⟨x,_,rfl,h0,h1⟩:=Cu hw;exact aE (by rw [i5,i5,BU,CB]) h0 h1
 . intro x hx
   show (AE (AD x M) 0||AE (AD x M) M ||
    ((j4 M target lanes A).map J.tt).contains (AD x M))=true
   rw [Cw]
   cases h0:AE (AD x M) 0
   . cases h1:AE (AD x M) M
     . simp only [BX]
       apply List.contains_iff_mem.mpr;apply (Co _ _ _).mpr;left;simp only [CT,CK,AW,BL];exact ⟨⟨x,hx,rfl⟩,h0,h1⟩
     . simp
   . simp
 . intro w hw
   obtain ⟨x,hx,rfl,_,_⟩:=Cu hw;exact List.contains_iff_mem.mpr (List.mem_map.mpr ⟨x,hx,rfl⟩)
theorem E {α:Type} {P:α->Prop} {a:α} {l:List α} (ha:P a) (hl:∀ x ∈ l,P x) :
 ∀ x ∈ a::l,P x:=aR ha hl
theorem Yg {M K:ℕ} {A req req':List ℕ}
  (e:req'.all (fun r=>req.contains r)=true) (h:Y M A K req'):Y M A K req :=
 fun zs S hle hS hreq hpor =>
  h zs S hle hS (fun r hr=>hreq r (List.contains_iff_mem.mp (List.all_eq_true.mp e r hr))) hpor
theorem Xc {M K:ℕ} {A:List ℕ} (req:List ℕ) (h:N M A K) :
  Y M A K req:=by
 intro zs S f hS _ e;exact h (D1 (J3 (Bl (n2 e)) f (le_refl 1)) hS)
theorem Cn {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {inpw:List J}
  {A req:List ℕ}
  (ah:x3 M target ngoal m60 guard binit K lanes inpw A=true)
  (hL:∀ p ∈ lanes,N p.1 A (p.2 - 1))
  (an:∀ l ∈ inpw.sublists.filter (fun l=>G9 M req l&&x0 m60 guard binit K l),
   ∀ zs:List ℕ,zs.length ≤ K->¬ m4 (e6 M) (f4 M) target 1 0 zs (l.map J.tt).toFinset) :
  Y M A K req:=by
 unfold x3 at ah;simp only [AW,BL,BP,DP,i5,u4,
  decide_eq_true_eq,CR,AF,CD] at ah
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨aa,i⟩,ht0_b⟩,ht1_b⟩,hngoal⟩,hm60⟩,hguard⟩,hbinit⟩,hK15⟩,hL_chk⟩,
  hnd_inpw⟩,hwf_inpw⟩,hcov_inpw⟩,hsub_inpw⟩:=ah
 have bf:target≠0:=fun he=>by simp [he] at ht0_b
 have be:target≠M:=fun he=>by simp [he] at ht1_b
 let pairs:=v5 M target (DA i6)
 have k:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
   M.testBit pq.2=true/\target.testBit pq.2=false:=S8 M target (DA i6)
 have s:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1 ≤ p.2/\¬ j7 (e6 p.1) (f4 p.1) (target&&&p.1) (p.2 - 1) 1 (k3 p.1 A):=by
  intro p hp;obtain ⟨⟨⟨⟨a2,ax⟩,htp1⟩,av⟩,_⟩:=hL_chk p hp;have t:target&&&p.1=g6&&&p.1:=by
   rw [i,BU,BQ M p.1,a2]
  refine ⟨a2,?_,?_,av,?_⟩
  . rw [t];intro he;simp [he] at ax
  . rw [t];intro he;simp [he] at htp1
  . rw [t];exact hL p hp
 have m:∀ p ∈ lanes,1 ≤ p.2/\p.2 ≤ 16+K:=by
  intro p hp;have hc:=hL_chk p hp;exact ⟨hc.1.2,hc.2⟩
 intro zs S j am ay y;rw [← i] at y
 let l:=inpw.filter (fun w=>decide (w.tt ∈ S))
 have ak:l ∈ inpw.sublists:=List.mem_sublists.mpr FG;have v:(l.map J.tt).Nodup:=by
  have ar:(l.map J.tt).Sublist (inpw.map J.tt):=List.Sublist.map J.tt FG;exact hnd_inpw.sublist ar
 have f:∀ w ∈ l,d6 M pairs lanes w:=fun w hw =>
  J7 (hwf_inpw w (List.mem_filter.mp hw).1)
 have ag:(l.map J.tt).toFinset=S:=by
  ext x;simp only [l,BR,CK,CT,decide_eq_true_eq]
  constructor
  . rintro ⟨w,⟨_,bc⟩,rfl⟩;exact bc
  . intro b1
    have hx_av:=am b1;simp only [k3,BF,BR,CK] at hx_av
    rcases hx_av with ⟨⟨u,z,rfl⟩,ba,b2⟩
    rcases hcov_inpw u z with (h0 | h1) | o
    . exact absurd h0 ba
    . exact absurd h1 b2
    . obtain ⟨w,ap,af⟩:=List.mem_map.mp o
      exact ⟨w,⟨ap,af.symm ▸ b1⟩,af⟩
 have hpor':m4 (e6 M) (f4 M) target 1 0 zs (l.map J.tt).toFinset:=ag ▸ y;have htr':=n2 hpor';have ae:l.length ≤ K+1:=by
  have:=n3 htr'
  rw [AP v,BO] at this;omega
 have hbi:=I7 K lanes (by omega)
  (fun p hp=>⟨(m p hp).1,by have:=(m p hp).2;omega⟩)
 have hsc:=G6 f (by omega)
 have hsub_bi:=l5 lanes.length (k8 K lanes) (f1 l) hbi.1 hsc.1 (fun idx e=>by
  have o:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem e];exact BM e
  have:=m _ o
  rw [hbi.2 idx e,(hsc.2 idx e).1];have:=(hsc.2 idx e).2;omega)
 have al:r9 (fun M'=>k3 M' A) lanes K 1 (binit - f1 l) l:=by
  rw [hbinit];refine ⟨hsub_bi.1,fun idx e=>?_⟩;have o:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem e];exact BM e
  have hlp:=s _ o;have hlb:=m _ o;rw [hsub_bi.2 idx e,hbi.2 idx e,(hsc.2 idx e).1];have hsl:=(hsc.2 idx e).2;refine ⟨by omega,0,0,k3 (lanes.getD idx (0,0)).1 A,by omega,Finset.Subset.refl _,?_,by omega⟩
  intro w hw;have ac:w ∈ inpw:=(List.mem_filter.mp hw).1;obtain ⟨u,z,aq⟩:=List.mem_map.mp (hsub_inpw w ac);have bb:w.tt&&&(lanes.getD idx (0,0)).1=u&&&(lanes.getD idx (0,0)).1:=by
   rw [← aq,BU,BQ M _,hlp.1]
  rw [bb]
  by_cases h0:u&&&(lanes.getD idx (0,0)).1=0
  . exact AL h0
  . by_cases h1:u&&&(lanes.getD idx (0,0)).1=(lanes.getD idx (0,0)).1
    . exact AI (AL h1)
    . exact AI (AI (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u,z,rfl⟩),h0,h1⟩))
 have au:(binit - f1 l)&&&guard=guard:=by
  rw [hguard];exact F9 (avM_fn:=fun M'=>k3 M' A) s v f al htr' j
 have bm:l.isEmpty=false:=by
  cases hl:l
  . exfalso
    have h1:=C9 k f htr';rw [hl,A3] at h1;have aj:0 < pairs.length:=by
     have az:∃ b < i6,M.testBit b=true/\target.testBit b=true:=by
      by_contra hall;push Not at hall
      apply bf;apply AH;intro b;rw [DF]
      by_cases hb':b < i6
      . by_cases ab:M.testBit b=true
        . exact Bool.eq_false_iff.mpr (hall b hb' ab)
        . have aw:M.testBit b=false:=Bool.eq_false_iff.mpr ab
          rw [i,AK,aw,CY]
      . have ab:M.testBit b=false:=by
         have:=congrArg (fun n=>n.testBit b) aa
         rw [AK,z6] at this;simp [hb'] at this;exact this
        rw [i,AK,ab,CY]
     have b0:∃ b < i6,M.testBit b=true/\target.testBit b=false:=by
      by_contra hall;push Not at hall
      apply be;apply AH;intro b
      by_cases hb':b < i6
      . by_cases ab:M.testBit b=true
        . have bd:target.testBit b=true:=by
           cases h:target.testBit b
           . exact absurd h (hall b hb' ab)
           . rfl
          rw [bd,ab]
        . have aw:M.testBit b=false:=Bool.eq_false_iff.mpr ab
          rw [i,AK,aw,CY]
      . have ab:M.testBit b=false:=by
         have:=congrArg (fun n=>n.testBit b) aa
         rw [AK,z6] at this;simp [hb'] at this;exact this
        rw [i,AK,ab,CY]
     obtain ⟨p,av,bk,bj⟩:=az;obtain ⟨q,bi,bh,bg⟩:=b0;have o:(p,q) ∈ pairs:=by
      simp only [pairs,R8,G5,DZ,CK,CT,List.mem_range,
       AW,BL]
      exact ⟨p,⟨av,bk,bj⟩,q,⟨bi,bh,bg⟩,rfl⟩
     exact EW o
    have hpow:1 < 2^pairs.length:=Nat.one_lt_pow (Nat.ne_of_gt aj) (by decide)
    omega
  . rfl
 have bl:x0 m60 guard binit K l=true:=by
  unfold x0;simp only [bm,AZ,CC,AW,DP,BP,i5];refine ⟨⟨⟨ae,au⟩,?_⟩,?_⟩
  . rw [hm60]
    cases hlen:AE l.length (K+1)
    . simp only [AZ];exact C9 k f htr'
    . simp only [AN];exact B4 k v f htr' j (Nat.beq_eq.mp hlen)
  . split_ifs with h
    . rw [hm60];exact R1 k v f htr' j h
    . rfl
 have ai:G9 M req l=true:=by
  simp only [G9,CR,i5,CD];intro r hr;have hrS:=ay r hr;rw [← ag] at hrS;exact List.mem_toFinset.mp hrS
 have ad:l ∈ inpw.sublists.filter (fun l=>G9 M req l&&x0 m60 guard binit K l) :=
  List.mem_filter.mpr ⟨ak,by simp [ai,bl]⟩
 exact an l ad zs j hpor'
theorem Xs {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {inpw:List J}
  {A:List ℕ}
  (af:x3 M target ngoal m60 guard binit K lanes inpw A=true)
  (hL:∀ p ∈ lanes,N p.1 A (p.2 - 1))
  (ad:x0 m60 guard binit K inpw=true ->
   !j1 M target ngoal m60 guard K true 0 (AX binit (f1 inpw)) inpw=true) :
  Y M A K A:=by
 unfold x3 at af;simp only [AW,BL,BP,DP,i5,u4,
  decide_eq_true_eq,CR,AF,CD] at af
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨aa,k⟩,ht0_b⟩,ht1_b⟩,hngoal⟩,hm60⟩,hguard⟩,hbinit⟩,hK15⟩,hL_chk⟩,
  hnd_inpw⟩,hwf_inpw⟩,hcov_inpw⟩,hsub_inpw⟩:=af
 have ax:target≠0:=fun he=>by simp [he] at ht0_b
 have aw:target≠M:=fun he=>by simp [he] at ht1_b
 let pairs:=v5 M target (DA i6)
 have i:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
   M.testBit pq.2=true/\target.testBit pq.2=false:=S8 M target (DA i6)
 have j:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1 ≤ p.2/\¬ j7 (e6 p.1) (f4 p.1) (target&&&p.1) (p.2 - 1) 1 (k3 p.1 A):=by
  intro p hp;obtain ⟨⟨⟨⟨z,ap⟩,htp1⟩,an⟩,_⟩:=hL_chk p hp;have t:target&&&p.1=g6&&&p.1:=by
   rw [k,BU,BQ M p.1,z]
  refine ⟨z,?_,?_,an,?_⟩
  . rw [t];intro he;simp [he] at ap
  . rw [t];intro he;simp [he] at htp1
  . rw [t];exact hL p hp
 have o:∀ p ∈ lanes,1 ≤ p.2/\p.2 ≤ 16+K:=by
  intro p hp;have hc:=hL_chk p hp;exact ⟨hc.1.2,hc.2⟩
 intro zs S m ah aq v;rw [← k] at v
 let l:=inpw.filter (fun w=>decide (w.tt ∈ S))
 have al:l=inpw:=by
  apply List.filter_eq_self.mpr;intro w hw;obtain ⟨u,s,y⟩:=List.mem_map.mp (hsub_inpw w hw);have hru:=aq u s;rw [y] at hru;exact decide_eq_true hru
 have f:∀ w ∈ inpw,d6 M pairs lanes w:=fun w hw=>J7 (hwf_inpw w hw);have ak:(inpw.map J.tt).toFinset=S:=by
  rw [← al]
  ext x;simp only [l,BR,CK,CT,decide_eq_true_eq]
  constructor
  . rintro ⟨w,⟨_,b1⟩,rfl⟩;exact b1
  . intro av
    have hx_av:=ah av;simp only [k3,BF,BR,CK] at hx_av
    rcases hx_av with ⟨⟨u,s,rfl⟩,az,ay⟩
    rcases hcov_inpw u s with (h0 | h1) | r
    . exact absurd h0 az
    . exact absurd h1 ay
    . obtain ⟨w,aj,ae⟩:=List.mem_map.mp r
      exact ⟨w,⟨aj,ae.symm ▸ av⟩,ae⟩
 have hpor':m4 (e6 M) (f4 M) target 1 0 zs (inpw.map J.tt).toFinset:=ak ▸ v;have htr':=n2 hpor';have ac:inpw.length ≤ K+1:=by
  have:=n3 htr'
  rw [AP hnd_inpw,BO] at this;omega
 have hbi:=I7 K lanes (by omega)
  (fun p hp=>⟨(o p hp).1,by have:=(o p hp).2;omega⟩)
 have hsc:=G6 f (by omega)
 have hsub_bi:=l5 lanes.length (k8 K lanes) (f1 inpw) hbi.1 hsc.1 (fun idx e=>by
  have r:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem e];exact BM e
  have:=o _ r
  rw [hbi.2 idx e,(hsc.2 idx e).1];have:=(hsc.2 idx e).2;omega)
 have a2:r9 (fun M'=>k3 M' A) lanes K 1 (binit - f1 inpw) inpw:=by
  rw [hbinit];refine ⟨hsub_bi.1,fun idx e=>?_⟩;have r:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem e];exact BM e
  have hlp:=j _ r;have hlb:=o _ r;rw [hsub_bi.2 idx e,hbi.2 idx e,(hsc.2 idx e).1];have hsl:=(hsc.2 idx e).2;refine ⟨by omega,0,0,k3 (lanes.getD idx (0,0)).1 A,by omega,Finset.Subset.refl _,?_,by omega⟩
  intro w hw;obtain ⟨u,s,y⟩:=List.mem_map.mp (hsub_inpw w hw);have b0:w.tt&&&(lanes.getD idx (0,0)).1=u&&&(lanes.getD idx (0,0)).1:=by
   rw [← y,BU,BQ M _,hlp.1]
  rw [b0]
  by_cases h0:u&&&(lanes.getD idx (0,0)).1=0
  . exact AL h0
  . by_cases h1:u&&&(lanes.getD idx (0,0)).1=(lanes.getD idx (0,0)).1
    . exact AI (AL h1)
    . exact AI (AI (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u,s,rfl⟩),h0,h1⟩))
 have am:(binit - f1 inpw)&&&guard=guard:=by
  rw [hguard];exact F9 (avM_fn:=fun M'=>k3 M' A) j hnd_inpw f a2 htr' m
 have bg:inpw.isEmpty=false:=by
  cases hl:inpw
  . exfalso
    have h1:=C9 i f htr';rw [hl,A3] at h1;have ag:0 < pairs.length:=by
     have ar:∃ b < i6,M.testBit b=true/\target.testBit b=true:=by
      by_contra hall;push Not at hall
      apply ax;apply AH;intro b;rw [DF]
      by_cases hb':b < i6
      . by_cases ab:M.testBit b=true
        . exact Bool.eq_false_iff.mpr (hall b hb' ab)
        . have ao:M.testBit b=false:=Bool.eq_false_iff.mpr ab
          rw [k,AK,ao,CY]
      . have ab:M.testBit b=false:=by
         have:=congrArg (fun n=>n.testBit b) aa
         rw [AK,z6] at this;simp [hb'] at this;exact this
        rw [k,AK,ab,CY]
     have au:∃ b < i6,M.testBit b=true/\target.testBit b=false:=by
      by_contra hall;push Not at hall
      apply aw;apply AH;intro b
      by_cases hb':b < i6
      . by_cases ab:M.testBit b=true
        . have b2:target.testBit b=true:=by
           cases h:target.testBit b
           . exact absurd h (hall b hb' ab)
           . rfl
          rw [b2,ab]
        . have ao:M.testBit b=false:=Bool.eq_false_iff.mpr ab
          rw [k,AK,ao,CY]
      . have ab:M.testBit b=false:=by
         have:=congrArg (fun n=>n.testBit b) aa
         rw [AK,z6] at this;simp [hb'] at this;exact this
        rw [k,AK,ab,CY]
     obtain ⟨p,an,be,bd⟩:=ar;obtain ⟨q,bc,bb,ba⟩:=au;have r:(p,q) ∈ pairs:=by
      simp only [pairs,R8,G5,DZ,CK,CT,List.mem_range,
       AW,BL]
      exact ⟨p,⟨an,be,bd⟩,q,⟨bc,bb,ba⟩,rfl⟩
     exact EW r
    have hpow:1 < 2^pairs.length:=Nat.one_lt_pow (Nat.ne_of_gt ag) (by decide)
    omega
  . rfl
 have bf:x0 m60 guard binit K inpw=true:=by
  unfold x0;simp only [bg,AZ,CC,AW,DP,BP,i5];refine ⟨⟨⟨ac,am⟩,?_⟩,?_⟩
  . rw [hm60]
    cases hlen:AE inpw.length (K+1)
    . simp only [AZ];exact C9 i f htr'
    . simp only [AN];exact B4 i hnd_inpw f htr' m (Nat.beq_eq.mp hlen)
  . split_ifs with h
    . rw [hm60];exact R1 i hnd_inpw f htr' m h
    . rfl
 have h1:=Cd (avM_fn:=fun M'=>k3 M' A) ax aw i j K true 0
  (binit - f1 inpw) zs inpw hnd_inpw f a2 hpor' m
 rw [← hngoal,← hm60,← hguard] at h1;have h2:=ad bf;change !j1 M target ngoal m60 guard K true 0 (binit - f1 inpw) inpw=true at h2;rw [h1] at h2;exact Bool.noConfusion h2
theorem C8 {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ}
  (f:Z M target ngoal m60 guard binit K lanes=true)
  (hL:∀ p ∈ lanes,N p.1 A (p.2 - 1))
  (e:([⟨0,AX binit (f1 (j4 M target lanes A)),j4 M target lanes A⟩]:List h9).all
   (fun s=>!j1 M target ngoal m60 guard K true s.ls s.pz s.ws)=true) :
  Y M A K A :=
 Xs (S3 f) hL (fun _=>by simpa using e)
theorem Xu {K m:ℕ}
  (f:X.all (fun x=>(AD x b5==x)&&(x != 0)&&(x != b5))=true)
  (h:Y b5 (B m) K (B m)) (zs:List ℕ) (hk:zs.length ≤ K) :
  ¬ m4 (e6 b5) (f4 b5) g6 1 0 zs (B m).toFinset:=by
 have e {x:ℕ} (hx:x ∈ B m):x&&&b5=x/\x≠0/\x≠b5:=by
  have hp:=List.all_eq_true.mp f x (J1 X m x hx);simpa [AW,i5,and_assoc] using hp
 have ht:g6&&&b5=g6:=F8.2.2;rw [← ht];apply h zs (B m).toFinset hk
 . intro x hx
   have hm:=List.mem_toFinset.mp hx;have hp:=e hm;exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨x,hm,hp.1⟩),hp.2⟩
 . intro x hx
   rw [(e hx).1];exact List.mem_toFinset.mpr hx
theorem b8 {M k:ℕ} {A A':List ℕ} (h:A.all (fun a=>A'.contains a)=true) (h':N M A' k):N M A k:=Xy h h'
theorem a8 (am:ℕ) {M k:ℕ} (h:a5 M k):N M (B am) k:=Xi am h
theorem a4 {M k:ℕ} (h:a5 M k):N M X k:=h
theorem b7 {M k:ℕ} (h:N M X k):a5 M k:=h
theorem b4 (w:ℕ) {M K:ℕ} {A A' req:List ℕ}
 (hA:A.all (fun a=>a==w||A'.contains a)=true) (h1:Y M A' K req) (h2:Y M A K (w::req)):Y M A K req:=Zd w hA h1 h2
theorem b3 {M K:ℕ} {A req req':List ℕ} (e:req'.all (fun r=>req.contains r)=true) (h:Y M A K req'):Y M A K req:=Yg e h
theorem l9 {M K:ℕ} {A:List ℕ} (req:List ℕ) (h:N M A K):Y M A K req:=Xc req h
theorem j5 {M K:ℕ} {A:List ℕ} (h:Y M A K []):N M A K:=Q4 h
theorem F5 {a b:Bool} (h:(a&&b)=true):a=true:=(AW a b ▸ h).1
theorem Bg {a b:Bool} (h:(a&&b)=true):b=true:=(AW a b ▸ h).2
theorem G {a b c d:Bool} (h:(((a&&b)&&c)&&d)=true):a=true:=F5 (F5 (F5 h))
theorem F {a b c d:Bool} (h:(((a&&b)&&c)&&d)=true):b=true:=Bg (F5 (F5 h))
theorem I {a b c d:Bool} (h:(((a&&b)&&c)&&d)=true):c=true:=Bg (F5 h)
theorem H {a b c d:Bool} (h:(((a&&b)&&c)&&d)=true):d=true:=Bg h
def K5 (M:ℕ) (A:List ℕ):List ℕ :=
 (A.map (fun a=>AD a M)).filter (fun y=>!AE y 0&&!AE y M)
lemma Bj {M:ℕ} {A:List ℕ} {x:ℕ} :
  x ∈ K5 M A<->x ∈ k3 M A:=by
 simp only [K5,k3,CT,CK,BF,BR,
  AW,BL,i5]
 constructor
 . rintro ⟨⟨a,ha,rfl⟩,h0,h1⟩
   exact ⟨⟨a,ha,rfl⟩,fun h=>by simp [h] at h0,fun h=>by simp [h] at h1⟩
 . rintro ⟨⟨a,ha,rfl⟩,h0,h1⟩
   exact ⟨⟨a,ha,rfl⟩,Bool.eq_false_iff.mpr (fun h=>h0 (Nat.beq_eq.mp h)),Bool.eq_false_iff.mpr (fun h=>h1 (Nat.beq_eq.mp h))⟩
def U (n:ℕ):List (ℕ×ℕ) :=
 if h:n=0 then [] else (n % 64,(n/64) % 64)::U (n/4096)
def O (xs:List (ℕ×ℕ)) (M M':ℕ) (A A':List ℕ):Bool :=
 AE (l7 xs M) M' &&
 AE (l7 xs (AD g6 M)) (AD g6 M') &&
 (K5 M A).all (fun x=>(K5 M' A').contains (l7 xs x))
theorem V {xs:List (ℕ×ℕ)} {M M' k:ℕ} {A A':List ℕ}
  (e:O xs M M' A A'=true)
  (h:N M' A' k):N M A k:=by
 unfold O at e;simp only [AW,BP,i5,CR,CD] at e;obtain ⟨⟨hM,hT⟩,h12⟩:=e;intro hb;have hb':=Xr xs M (g6&&&M) k 1 (k3 M A) hb;rw [hM,hT] at hb';apply h;apply D1 hb';intro y hy
 obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hy;exact Bj.mp (h12 x (Bj.mpr hx))
lemma S1:∀ (xs:List ℕ) (m:ℕ),xs.Nodup->(A4 xs m).Nodup
 | [],_,_=>List.nodup_nil
 | x::xs,m,e=>by
  rw [EX] at e;unfold A4;split_ifs
  . rw [EX]
    exact ⟨fun f=>e.1 (J1 xs (m/2) x f),S1 xs (m/2) e.2⟩
  . exact S1 xs (m/2) e.2
def f9 (M_sub K_sub K:ℕ) (A:List ℕ):Bool :=
 AE (AD M_sub b5) M_sub &&
 !AE (AD g6 M_sub) 0 &&
 !AE (AD g6 M_sub) M_sub &&
 AT K ((A.filter (fun u=>f3 M_sub u)).length+K_sub)
theorem g4 {M_sub K_sub K m:ℕ}
  (r:X.all (fun x=>(AD x b5==x)&&(x != 0)&&(x != b5))=true)
  (aa:X.Nodup)
  (e:f9 M_sub K_sub K (B m)=true)
  (hL:N M_sub (B m) K_sub) :
  Y b5 (B m) K (B m):=by
 unfold f9 at e;simp only [AW,BL,BP,DP,i5] at e;obtain ⟨⟨⟨n,q⟩,ht1_b⟩,hlen_ge⟩:=e;have a2:g6&&&M_sub≠0:=fun h=>by simp [h] at q
 have z:g6&&&M_sub≠M_sub:=fun h=>by simp [h] at ht1_b
 have ht:g6&&&b5=g6:=F8.2.2;have j {x:ℕ} (hx:x ∈ B m):x&&&b5=x/\x≠0/\x≠b5:=by
  have hp:=List.all_eq_true.mp r x (J1 X m x hx);simpa [AW,i5,and_assoc] using hp
 intro zs S hzs_le l y o;rw [ht] at o;have v:S=(B m).toFinset:=by
  ext x
  constructor
  . intro hx
    have hav:=l hx;simp only [k3,BF,BR,CK] at hav
    rcases hav with ⟨⟨u,hu,rfl⟩,_,_⟩
    rw [(j hu).1];exact List.mem_toFinset.mpr hu
  . intro hx
    have hu:=List.mem_toFinset.mp hx;have hr:=y x hu
    rwa [(j hu).1] at hr
 subst v;have htr:=n2 o;have k:∀ t ∈ (B m).toFinset,j2 M_sub (k3 M_sub (B m)) (t&&&M_sub):=by
  intro t p;have hu:=List.mem_toFinset.mp p
  by_cases h0:t&&&M_sub=0
  . exact AL h0
  . by_cases h1:t&&&M_sub=M_sub
    . exact AI (AL h1)
    . exact AI (AI (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨t,hu,rfl⟩),h0,h1⟩))
 obtain ⟨mc,hmc_le,ab⟩:=Bk n a2 z zs 1 (B m).toFinset (k3 M_sub (B m)) htr k;have s:(B m).Nodup:=S1 X m aa;have i:((B m).toFinset.filter (fun w=>f3 M_sub w=true)) =
   ((B m).filter (fun w=>f3 M_sub w)).toFinset:=by
  ext x;simp
 have hflt_card:((B m).toFinset.filter (fun w=>f3 M_sub w=true)).card =
   ((B m).filter (fun w=>f3 M_sub w)).length:=by
  rw [i,AP (s.filter _)]
 have f:mc ≤ K_sub:=by omega
 exact hL (J3 ab f (le_refl 1))
def D2 (f e K:ℕ) (h:List ℕ) (M:ℕ) :
  List J->List ℕ->ℕ->ℕ->ℕ->List J->List h9
 | [],_,len,pz,cut1,acc =>
   DB (motive:=fun _=>List h9) []
    (let l:=acc.reverse
     DB (motive:=fun _=>List h9) [] [⟨0,pz,l⟩]
      (AA (motive:=fun _=>Bool) 
       (AA (motive:=fun _=>Bool)  true (t1 f l) (AE len K))
       (AE (c0 false l) f)
       (AE len (K+1))))
    (!acc.isEmpty&&AE cut1 f)
 | w::ws,sufs,len,pz,cut1,acc =>
   CJ (motive:=fun _=>List h9) []
    (fun suf sufsTl _ =>
     let om :=
      DB (motive:=fun _=>List h9)
       (DB (motive:=fun _=>List h9) []
        (D2 f e K h M ws sufsTl len pz cut1 acc)
        (AE (AC cut1 suf) f))
       []
       (h.any (fun r=>AE (AD r M) w.tt))
     let incl :=
      DB (motive:=fun _=>List h9) []
       (I1 (AX pz w.c) fun pz' =>
        DB (motive:=fun _=>List h9) []
         (I1 (AC cut1 w.s1) fun cut1' =>
          DB (motive:=fun _=>List h9) []
           (D2 f e K h M ws sufsTl (AG len) pz' cut1' (w::acc))
           (AE (AC cut1' suf) f))
         (AE (AD pz' e) e))
       (AT (AG len) (K+1))
     om++incl)
    sufs
def n5 (j f h K:ℕ) (i:List ℕ) (M:ℕ) (e:List J):List h9 :=
 D2 j f K i M e (E0 true e) 0 h 0 []
lemma aC (l1 l2:List J):f1 (l1++l2)=f1 l1+f1 l2:=by
 induction l1 with
 | nil=>simp [f1]
 | cons w ws ih=>change w.c+f1 (ws++l2)=(w.c+f1 ws)+f1 l2;omega
lemma aO {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {w:J}
  (hw:d6 M pairs lanes w) (r:ℕ) (hr:pairs.length ≤ r):w.s1.testBit r=false:=by
 rw [hw.hs1,hw.hlo,hw.hhi,BB,r6,r5];have hn:¬ r < pairs.length:=by omega
 simp [hn]
lemma Q6 {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {d:Bool}
  {ws:List J} (e:∀ w ∈ ws,d6 M pairs lanes w) (r:ℕ) (hr:pairs.length ≤ r) :
  (c0 d ws).testBit r=false:=by
 rw [l6];simp only [DM];intro w hw;have h1:=aO (e w hw) r hr
 cases d
 . change ¬ (w.s0.testBit r=true)
   rw [(e w hw).hs0,AK,h1,CY];decide
 . change ¬ (w.s1.testBit r=true)
   rw [h1];decide
lemma Bm {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  {ws:List J} (f:∀ w ∈ ws,d6 M pairs lanes w) (h:c0 false ws=2^pairs.length - 1) :
  c0 true ws=2^pairs.length - 1:=by
 apply AH;intro r
 by_cases hr:r < pairs.length
 . have hm:(2^pairs.length - 1).testBit r=true:=by rw [AO];simpa using hr
   rw [hm];have hf:=congrArg (fun x=>x.testBit r) h;rw [hm,l6,BK] at hf;obtain ⟨w,hw,e⟩:=hf;rw [l6,BK];refine ⟨w,hw,?_⟩;change w.s0.testBit r=true at e;rw [(f w hw).hs0,AK,AW] at e
   exact e.2
 . have i:pairs.length ≤ r:=by omega
   rw [Q6 f r i,AO];simp [hr]
lemma Bh {M:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  {l1 l2 ws:List J} (i:l2.Sublist ws)
  (h:∀ w ∈ l1,d6 M pairs lanes w) (f:∀ w ∈ ws,d6 M pairs lanes w)
  (e:c0 true (l1++l2)=2^pairs.length - 1) :
  AC (c0 true l1) (c0 true ws)=2^pairs.length - 1:=by
 apply AH;intro r;change ((c0 true l1)|||(c0 true ws)).testBit r=_;rw [AQ]
 by_cases hr:r < pairs.length
 . have hm:(2^pairs.length - 1).testBit r=true:=by rw [AO];simpa using hr
   rw [hm];have hf:=congrArg (fun x=>x.testBit r) e;rw [hm,z5,AQ,AF] at hf
   rcases hf with h1 | h2
   . rw [h1,CQ]
   . rw [l6,BK] at h2
     obtain ⟨w,hw,l⟩:=h2;have k:(c0 true ws).testBit r=true:=by
      rw [l6,BK];exact ⟨w,i.subset hw,l⟩
     rw [k,EV]
 . have j:pairs.length ≤ r:=by omega
   rw [Q6 h r j,Q6 f r j,AO];simp [hr]
lemma Yc {M K:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)}
  (hK15:K ≤ 15) (f:∀ p ∈ lanes,1 ≤ p.2/\p.2 ≤ 16+K)
  {p q:List J} (h:∀ w ∈ p,d6 M pairs lanes w) (j:∀ w ∈ q,d6 M pairs lanes w)
  (l:(p++q).length ≤ K+1)
  (hg:(k8 K lanes - f1 (p++q))&&&g7 lanes.length=g7 lanes.length) :
  (k8 K lanes - f1 p)&&&g7 lanes.length=g7 lanes.length:=by
 have hbi:=I7 K lanes (by omega)
  (fun r hr=>⟨(f r hr).1,by have:=(f r hr).2;omega⟩)
 have i:∀ w ∈ p++q,d6 M pairs lanes w:=fun w hw=>by
  rcases List.mem_append.mp hw with hp | hq
  . exact h w hp
  . exact j w hq
 have hsc_pq:=G6 i (by omega)
 have hsc_p:=G6 h (by simp at l;omega)
 have hsub_pq:=l5 lanes.length (k8 K lanes) (f1 (p++q)) hbi.1 hsc_pq.1 (fun idx e=>by
  have k:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem e];exact BM e
  have:=f _ k
  rw [hbi.2 idx e,(hsc_pq.2 idx e).1];have:=(hsc_pq.2 idx e).2;omega)
 have hsub_p:=l5 lanes.length (k8 K lanes) (f1 p) hbi.1 hsc_p.1 (fun idx e=>by
  have k:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem e];exact BM e
  have:=f _ k
  rw [hbi.2 idx e,(hsc_p.2 idx e).1];have:=(hsc_p.2 idx e).2;simp at l;omega)
 rw [y9 lanes.length _ hsub_pq.1] at hg;rw [y9 lanes.length _ hsub_p.1];intro idx e;have h1:=hg idx e;rw [hsub_pq.2 idx e,(hsc_pq.2 idx e).1] at h1;rw [hsub_p.2 idx e,(hsc_p.2 idx e).1];have hle_sl:g8 p idx ≤ g8 (p++q) idx:=by
  clear h1 hsub_pq hsub_p hsc_pq hsc_p hbi hg i h j l
  induction p with
  | nil=>simp [g8]
  | cons w ws ih=>simp only [DS,g8];exact Nat.add_le_add_left ih _
 omega
lemma Bi {M K:ℕ} {pairs:List (ℕ×ℕ)} {lanes:List (ℕ×ℕ)} {ap:List ℕ}
  (ar:K ≤ 15) (ah:∀ p ∈ lanes,1 ≤ p.2/\p.2 ≤ 16+K) :
  ∀ (ws acc l2:List J),
   l2.Sublist ws ->
   ((acc.reverse++ws).map J.tt).Nodup ->
   (∀ w ∈ acc.reverse++ws,d6 M pairs lanes w) ->
   G9 M ap (acc.reverse++l2)=true ->
   x0 (2^pairs.length - 1) (g7 lanes.length) (k8 K lanes) K (acc.reverse++l2)=true ->
   (⟨0,k8 K lanes - f1 (acc.reverse++l2),acc.reverse++l2⟩:h9) ∈
    D2 (2^pairs.length - 1) (g7 lanes.length) K ap M ws (E0 true ws)
     acc.length (k8 K lanes - f1 acc.reverse) (c0 true acc.reverse) acc:=by
 intro ws;induction ws with
 | nil =>
  intro acc l2 e _ n _ z
  cases e
  simp only [List.append_nil] at n z ⊢;unfold x0 at z;simp only [AW,BL,DP,BP,i5] at z;obtain ⟨⟨⟨⟨av,hlen⟩,hgd⟩,hnc⟩,hdj⟩:=z;have v:(!acc.isEmpty)=true:=by
   cases acc with
   | nil=>simp at av
   | cons _ _=>rfl
  have ao:c0 true acc.reverse=2^pairs.length - 1:=by
   cases hlen_eq:acc.length.beq (K+1)
   . simp [hlen_eq] at hnc;exact hnc
   . simp [hlen_eq] at hnc;exact Bm n hnc
  unfold D2;have ag:(!acc.isEmpty&&AE (c0 true acc.reverse) (2^pairs.length - 1))=true:=by
   simp [v,ao]
  have af:AA (motive:=fun _=>Bool) 
    (AA (motive:=fun _=>Bool)  true (t1 (2^pairs.length - 1) acc.reverse) (AE acc.length K))
    (AE (c0 false acc.reverse) (2^pairs.length - 1))
    (AE acc.length (K+1))=true:=by
   cases h1:acc.length.beq (K+1)
   . simp only [d9]
     cases h2:acc.length.beq K
     . rfl
     . simp only [↓reduceIte]
       have aq:acc.length=K:=Nat.beq_eq.mp h2;simp [aq] at hdj;exact hdj
   . simp only [];simp [h1] at hnc;exact Nat.beq_eq.mpr hnc
  rw [ag];change (⟨0,k8 K lanes - f1 acc.reverse,acc.reverse⟩:h9) ∈
   DB (motive:=fun _=>List h9) [] [⟨0,k8 K lanes - f1 acc.reverse,acc.reverse⟩]
    (AA (motive:=fun _=>Bool) 
     (AA (motive:=fun _=>Bool)  true (t1 (2^pairs.length - 1) acc.reverse) (AE acc.length K))
     (AE (c0 false acc.reverse) (2^pairs.length - 1))
     (AE acc.length (K+1)))
  rw [af];exact List.mem_singleton_self _
 | cons w ws ih =>
  intro acc l2 e a2 n aa z;have f:∀ x ∈ acc.reverse,d6 M pairs lanes x:=fun x hx=>n x (List.mem_append_left _ hx);have aj:d6 M pairs lanes w:=n w (DY _ (List.mem_cons_self))
  have i:∀ x ∈ ws,d6 M pairs lanes x:=fun x hx=>n x (DY _ (CL _ hx));have ak:∀ x ∈ acc.reverse++l2,d6 M pairs lanes x:=fun x hx=>by
   rcases List.mem_append.mp hx with ha | hl
   . exact f x ha
   . exact n x (DY _ (e.subset hl))
  have hok_u:=z;unfold x0 at hok_u;simp only [AW,BL,DP,BP,i5] at hok_u;have h:c0 true (acc.reverse++l2)=2^pairs.length - 1:=by
   have hnc:=hok_u.1.2
   cases hlen_eq:(acc.length+l2.length).beq (K+1)
   . simp [hlen_eq] at hnc;exact hnc
   . simp [hlen_eq] at hnc;exact Bm ak hnc
  rw [aA true (w::ws)];unfold D2;simp only [CI]
  cases e with
  | cons _ hsub' =>
   left;have q:ap.any (fun r=>AE (AD r M) w.tt)=false:=by
    cases hr_any:ap.any (fun r=>AE (AD r M) w.tt)
    . rfl
    . exfalso
      obtain ⟨r,al,am⟩:=List.any_eq_true.mp hr_any;have hreq_all:=List.all_eq_true.mp aa r al;rw [CD] at hreq_all;have ab:AD r M=w.tt:=Nat.beq_eq.mp am;rw [ab] at hreq_all
      rw [List.map_append,List.nodup_append] at a2;obtain ⟨hnd1,ai,an⟩:=a2;rw [BV,EX] at ai;rw [List.map_append,CI] at hreq_all
      rcases hreq_all with u | y
      . exact an w.tt u w.tt (List.mem_cons_self) rfl
      . exact ai.1 ((List.Sublist.map J.tt hsub').subset y)
   have j:AC (c0 true acc.reverse) (c0 true ws)=2^pairs.length - 1 :=
    Bh hsub' f i h
   simp only [q,j,FO,];have hnd':((acc.reverse++ws).map J.tt).Nodup:=by
    have o:(acc.reverse++ws).Sublist (acc.reverse++(w::ws)) :=
     List.Sublist.append (List.Sublist.refl _) (List.sublist_cons_self w ws)
    exact a2.sublist (o.map J.tt)
   have hwf':∀ x ∈ acc.reverse++ws,d6 M pairs lanes x:=fun x hx=>by
    rcases List.mem_append.mp hx with ha | au
    . exact f x ha
    . exact i x au
   exact ih acc l2 hsub' hnd' hwf' aa z
  | cons_cons _ hsub' =>
   rename_i l2';right;have m:AT (AG acc.length) (K+1)=true:=by
    apply Nat.ble_eq.mpr;have hl:=hok_u.1.1.1.2;simp only [EH,List.length_reverse,BE] at hl;omega
   have l:(w::acc).reverse++l2'=acc.reverse++(w::l2'):=by simp
   have ad:f1 (w::acc).reverse=f1 acc.reverse+w.c:=by
    rw [BD,aC];change f1 acc.reverse+(w.c+0)=_;omega
   have ae:AX (k8 K lanes - f1 acc.reverse) w.c =
     k8 K lanes - f1 (w::acc).reverse:=by
    rw [ad];exact Nat.sub_sub _ _ _
   have k:∀ x ∈ (w::acc).reverse,d6 M pairs lanes x:=fun x hx=>by
    rw [BD,CI,List.mem_singleton] at hx
    rcases hx with ha | rfl
    . exact f x ha
    . exact aj
   have hwf_l2':∀ x ∈ l2',d6 M pairs lanes x:=fun x hx=>i x (hsub'.subset hx);have s:(k8 K lanes - f1 (w::acc).reverse)&&&g7 lanes.length =
     g7 lanes.length:=by
    apply Yc ar ah k hwf_l2'
    . rw [l];exact hok_u.1.1.1.2
    . rw [l];exact hok_u.1.1.2
   have t:AC (c0 true acc.reverse) w.s1=c0 true (w::acc).reverse:=by
    rw [BD,z5];change (c0 true acc.reverse)|||w.s1=(c0 true acc.reverse)|||(w.s1|||0);simp
   have j:AC (c0 true (w::acc).reverse) (c0 true ws)=2^pairs.length - 1:=by
    apply Bh hsub' k i;rw [l];exact h
   simp only [m,d9,↓reduceIte,A7,ae,i5,s,FO,t,j];have hnd':(((w::acc).reverse++ws).map J.tt).Nodup:=by
    simpa [BD,BC] using a2
   have hwf':∀ x ∈ (w::acc).reverse++ws,d6 M pairs lanes x:=by
    simpa [BD,BC] using n
   have hres:=ih (w::acc) l2' hsub' hnd' hwf' (by rw [l];exact aa) (by rw [l];exact z)
   simpa [l] using hres
theorem Yv {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {inpw:List J}
  {A req:List ℕ}
  (t:x3 M target ngoal m60 guard binit K lanes inpw A=true)
  (hL:∀ p ∈ lanes,N p.1 A (p.2 - 1))
  (ac:(n5 m60 guard binit K req M inpw).all
   (fun s=>!j1 M target ngoal m60 guard K true s.ls s.pz s.ws)=true) :
  Y M A K req:=by
 have hchk0:=t;unfold x3 at t;simp only [AW,BL,BP,DP,i5,u4,
  decide_eq_true_eq,CR,AF,CD] at t
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub,af⟩,ht0_b⟩,ht1_b⟩,hngoal⟩,hm60⟩,hguard⟩,hbinit⟩,hK15⟩,k⟩,
  hnd_inpw⟩,hwf_inpw⟩,hcov_inpw⟩,hsub_inpw⟩:=t
 have al:target≠0:=fun he=>by simp [he] at ht0_b
 have ak:target≠M:=fun he=>by simp [he] at ht1_b
 let pairs:=v5 M target (DA i6)
 have aa:∀ pq ∈ pairs,M.testBit pq.1=true/\target.testBit pq.1=true /\
   M.testBit pq.2=true/\target.testBit pq.2=false:=S8 M target (DA i6)
 have i:∀ p ∈ lanes,p.1&&&M=p.1/\target&&&p.1≠0/\target&&&p.1≠p.1 /\
   1 ≤ p.2/\¬ j7 (e6 p.1) (f4 p.1) (target&&&p.1) (p.2 - 1) 1 (k3 p.1 A):=by
  intro p hp;obtain ⟨⟨⟨⟨o,ah⟩,htp1⟩,am⟩,_⟩:=k p hp;have j:target&&&p.1=g6&&&p.1:=by
   rw [af,BU,BQ M p.1,o]
  refine ⟨o,?_,?_,am,?_⟩
  . rw [j];intro he;simp [he] at ah
  . rw [j];intro he;simp [he] at htp1
  . rw [j];exact hL p hp
 have f:∀ p ∈ lanes,1 ≤ p.2/\p.2 ≤ 16+K:=fun p hp=>⟨(k p hp).1.2,(k p hp).2⟩;have n:∀ w ∈ inpw,d6 M pairs lanes w:=fun w hw=>J7 (hwf_inpw w hw);apply Cn hchk0 hL;intro l hl zs z hpor';obtain ⟨m,v⟩:=List.mem_filter.mp hl
 have h:l.Sublist inpw:=List.mem_sublists.mp m;obtain ⟨a2,ag⟩:=AW _ _ ▸ v;have q:(⟨0,binit - f1 l,l⟩:h9) ∈ n5 m60 guard binit K req M inpw:=by
  unfold n5;rw [hm60,hguard,hbinit];have h1:=Bi hK15 f inpw [] l h
   (by simpa using hnd_inpw) (by simpa using n)
   (by simpa using a2) (by simpa [hm60,hguard,hbinit] using ag)
  simpa [f1,c0] using h1
 have x:∀ w ∈ l,d6 M pairs lanes w:=fun w hw=>n w (h.subset hw);have y:(l.map J.tt).Nodup:=hnd_inpw.sublist (h.map J.tt);have htr':=n2 hpor';have hcard_l:l.length ≤ K+1:=by
  have:=n3 htr'
  rw [AP y,BO] at this;omega
 have hbi:=I7 K lanes (by omega)
  (fun p hp=>⟨(f p hp).1,by have:=(f p hp).2;omega⟩)
 have hsc:=G6 x (by omega)
 have hsub_bi:=l5 lanes.length (k8 K lanes) (f1 l) hbi.1 hsc.1 (fun idx e=>by
  have r:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem e];exact BM e
  have:=f _ r
  rw [hbi.2 idx e,(hsc.2 idx e).1];have:=(hsc.2 idx e).2;omega)
 have ab:r9 (fun M'=>k3 M' A) lanes K 1 (binit - f1 l) l:=by
  rw [hbinit];refine ⟨hsub_bi.1,fun idx e=>?_⟩;have r:lanes.getD idx (0,0) ∈ lanes:=by
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem e];exact BM e
  have hlp:=i _ r;have hlb:=f _ r;rw [hsub_bi.2 idx e,hbi.2 idx e,(hsc.2 idx e).1];have hsl:=(hsc.2 idx e).2;refine ⟨by omega,0,0,k3 (lanes.getD idx (0,0)).1 A,by omega,Finset.Subset.refl _,?_,by omega⟩
  intro w hw;obtain ⟨u,ad,ae⟩:=List.mem_map.mp (hsub_inpw w (h.subset hw));have ai:w.tt&&&(lanes.getD idx (0,0)).1=u&&&(lanes.getD idx (0,0)).1:=by
   rw [← ae,BU,BQ M _,hlp.1]
  rw [ai]
  by_cases h0:u&&&(lanes.getD idx (0,0)).1=0
  . exact AL h0
  . by_cases h1:u&&&(lanes.getD idx (0,0)).1=(lanes.getD idx (0,0)).1
    . exact AI (AL h1)
    . exact AI (AI (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u,ad,rfl⟩),h0,h1⟩))
 have h1:=Cd (avM_fn:=fun M'=>k3 M' A) al ak aa i K true 0
  (binit - f1 l) zs l y x ab hpor' z
 rw [← hngoal,← hm60,← hguard] at h1;have h2:=List.all_eq_true.mp ac ⟨0,binit - f1 l,l⟩ q;change !j1 M target ngoal m60 guard K true 0 (binit - f1 l) l=true at h2;rw [h1] at h2;exact Bool.noConfusion h2
theorem a9 {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {A req:List ℕ}
  (f:Z M target ngoal m60 guard binit K lanes=true)
  (hL:∀ p ∈ lanes,N p.1 A (p.2 - 1))
  (e:(n5 m60 guard binit K req M (j4 M target lanes A)).all
   (fun s=>!j1 M target ngoal m60 guard K true s.ls s.pz s.ws)=true) :
  Y M A K req :=
 Yv (S3 f) hL e
theorem c4 {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ}
  (f:Z M target ngoal m60 guard binit K lanes=true)
  (hL:∀ p ∈ lanes,N p.1 A (p.2 - 1))
  (e:(n5 m60 guard binit K [] M (j4 M target lanes A)).all
   (fun s=>!j1 M target ngoal m60 guard K true s.ls s.pz s.ws)=true) :
  N M A K :=
 Q4 (a9 f hL e)
theorem i8 {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)}
  (f:Z M target ngoal m60 guard binit K lanes=true)
  (hL:∀ p ∈ lanes,a5 p.1 (p.2 - 1))
  (e:(n5 m60 guard binit K [] M (j4 M target lanes X)).all
   (fun s=>!j1 M target ngoal m60 guard K true s.ls s.pz s.ws)=true) :
  a5 M K :=
 Ca (c4 f (fun p hp=>Yh (hL p hp)) e)
theorem Xh {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {A:List ℕ} {e:List J}
  (hI:e=j4 M target lanes A)
  (h:Z M target ngoal m60 guard binit K lanes=true)
  (hL:∀ p ∈ lanes,N p.1 A (p.2 - 1))
  (f:([⟨0,AX binit (f1 e),e⟩]:List h9).all
   (fun s=>!j1 M target ngoal m60 guard K true s.ls s.pz s.ws)=true) :
  Y M A K A:=by
 subst hI;exact C8 h hL f
theorem Bs {M target ngoal m60 guard binit K:ℕ} {lanes:List (ℕ×ℕ)} {A req:List ℕ} {f:List J}
  (hI:f=j4 M target lanes A)
  (h:Z M target ngoal m60 guard binit K lanes=true)
  (hL:∀ p ∈ lanes,N p.1 A (p.2 - 1))
  (e:(n5 m60 guard binit K req M f).all
   (fun s=>!j1 M target ngoal m60 guard K true s.ls s.pz s.ws)=true) :
  Y M A K req:=by
 subst hI;exact a9 h hL e
noncomputable abbrev v8 (cell target ngoal m60 guard k:ℕ) (s:h9):Bool :=
 !j1 cell target ngoal m60 guard k true s.ls s.pz s.ws
noncomputable abbrev K4 (cell target ngoal m60 guard k:ℕ) (q:Bool×h9):Bool :=
 !j1 cell target ngoal m60 guard k q.1 q.2.ls q.2.pz q.2.ws
noncomputable abbrev a3 (M T NG M60 GD BI K:ℕ) (req:List ℕ) (L:List (ℕ×ℕ)) (A:List ℕ):Bool :=
 (n5 M60 GD BI K req M (j4 M T L A)).all (v8 M T NG M60 GD K)
theorem Zs {K m60 ngoal:ℕ} {n:List ℕ}
  (v:Z b5 g6 ngoal m60 0 0 K []=true)
  (q:X.all (fun x=>(AD x b5==x)&&(x != 0)&&(x != b5))=true)
  (u:(n5 m60 0 0 K [] b5 (j4 b5 g6 [] X)).all
   (fun s=>n.any (fun m=>s.ws.map J.tt==B m))=true)
  (t:∀ m ∈ n,Y b5 (B m) K (B m)) :
  a5 b5 K:=by
 have hchkA:=S3 (A:=X) v;have hchk0:=hchkA;unfold x3 at hchkA;simp only [AW,BL,BP,DP,i5,u4,
  decide_eq_true_eq,CR,AF,CD] at hchkA
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_,_⟩,_⟩,_⟩,_⟩,hm60⟩,hguard⟩,hbinit⟩,hK15⟩,_⟩,
  hnd_inpw⟩,hwf_inpw⟩,_⟩,_⟩:=hchkA
 let pairs:=v5 b5 g6 (DA i6)
 have j:∀ w ∈ j4 b5 g6 [] X,d6 b5 pairs [] w :=
  fun w hw=>J7 (hwf_inpw w hw)
 apply Ca;apply Q4;apply Cn hchk0 a1;intro l hl zs hz hp;obtain ⟨f,k⟩:=List.mem_filter.mp hl;have p:l.Sublist (j4 b5 g6 [] X):=List.mem_sublists.mp f;obtain ⟨o,r⟩:=AW _ _ ▸ k;have i:(⟨0,0 - f1 l,l⟩:h9) ∈
   n5 m60 0 0 K [] b5 (j4 b5 g6 [] X):=by
  unfold n5;have h1:=Bi (lanes:=[]) hK15 (fun _ h=>by cases h)
   (j4 b5 g6 [] X) [] l p
   (by simpa using hnd_inpw) (by simpa using j)
   (by simpa using o) (by simpa [hm60,g7,k8] using r)
  rw [hm60];simpa [f1,c0,g7,k8] using h1
 have h:=List.all_eq_true.mp u ⟨0,0 - f1 l,l⟩ i;obtain ⟨m,hm,he⟩:=List.any_eq_true.mp h;have e:=beq_iff_eq.mp he;rw [e] at hp;exact Xu q (t m hm) zs hz hp
abbrev aF (x:ℕ):=O (U x)
abbrev aN:=2181570690
abbrev bL:=17452565520
abbrev bR:=34905131040
abbrev di:=0x7fffffffffffffff
abbrev dn:=4363141380
abbrev dp:=0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
abbrev dq:=8726282760
abbrev dr:=0x7ffffffffffffffffffffffff
abbrev ds:=0xfffffffffffffffffffffffff
abbrev dt:=1090785345
abbrev du:=16515072
abbrev dv:=67645734912
abbrev dw:=0xffffffffffffffffffffffffffffffffffff
abbrev dx:=0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffff
abbrev dy:=0xffffffffffffffffffffffff
abbrev dz:=0x3fffffffffffffffffffffffffffffffffffff
abbrev ea:=258048
abbrev eb:=24702092759
abbrev ec:=59993190455
abbrev ed:=1056964608
abbrev ee:=0xffffffffffffffff
abbrev ef:=0xfffffffffffffffffffffffffffffffffffffff
abbrev eg:=988524218
abbrev eh:=0xfffffffffffffff
abbrev ei:=0x20820820820820
abbrev ej:=54761045235
abbrev ek:=25087967255
abbrev el:=0x7ffffffff
abbrev em:=306708498
abbrev en:=0x41041041041041041041041041041041041
abbrev eo:=391906775
abbrev ep:=528349151
abbrev er:=63351013115
abbrev es:=0x820820820820820820820820820820820820
abbrev et:=0x20820820820
abbrev eu:=301991058
abbrev ev:=25087968704
abbrev ew:=0x820820820
abbrev ex:=67662512127
abbrev ey:=0x20820820
abbrev ez:=56736968710
abbrev fa:=318768339
abbrev fb:=0x41041041041041041041041041041
abbrev fc:=1005563963
abbrev fd:=0x820820820820
abbrev fe:=0x1041041041041041041041041041
abbrev ff:=3256221745
abbrev fg:=920346678
abbrev fh:=0xfffffffff
abbrev fj:=374865942
abbrev fk:=323747859
abbrev fl:=952705538
abbrev fm:=33294251999
abbrev fo:=54774414579
abbrev fp:=0x820820820820820820820820820820
abbrev fq:=0x7fffffffffffff
abbrev fr:=35818680
abbrev fs:=664694823
abbrev ft:=323749075
abbrev fu:=0x20820820820820820820820820820
abbrev fv:=11848289465
abbrev fw:=801042479
abbrev fx:=973319866
abbrev fy:=391905303
abbrev fz:=22554084672
abbrev ga:=1056694334
abbrev gb:=0xffffffffffffff
abbrev gc:=52613553216
abbrev gf:=46903769792
abbrev gg:=46892494891
abbrev gh:=28991141595
abbrev gi:=25087968727
abbrev gj:=45771
abbrev gk:=0x20820
abbrev gl:=0x820820
abbrev gm:=491352902
abbrev gn:=369100182
abbrev gp:=56871187270
abbrev gq:=51539685954
abbrev gr:=21831876614
abbrev gu:=21479555398
abbrev gv:=20406076627
abbrev gw:=11811327161
abbrev gx:=7518028224
abbrev gy:=0x820820820820820
abbrev gz:=374867328
abbrev ia:=46182349504
abbrev ib:=38177484800
abbrev ic:=36996249
abbrev ie:=3222537361
abbrev ig:=20401095872
abbrev ii:=11814735033
abbrev ij:=460175067
abbrev ik:=3256090641
abbrev il:=55847777094
abbrev im:=51539685442
abbrev io:=4981971
abbrev ip:=40812306432
abbrev iq:=20401173715
abbrev ir:=20401095891
abbrev it:=18253612113
abbrev iu:=3256091776
abbrev iv:=3221359793
abbrev iw:=0xffffffff
abbrev ix:=596379875
abbrev iy:=436315802
abbrev iz:=41886314535
abbrev ja:=21831876928
abbrev jb:=0xfffff
abbrev jc:=0x7ffffffffffffffffffffff
abbrev jd:=596523235
abbrev je:=42540625920
abbrev jf:=37581109475
abbrev jg:=37580966115
abbrev jh:=35433482337
abbrev ji:=24702091287
abbrev jj:=969486338
abbrev jk:=839065650
abbrev jl:=715653162
abbrev jm:=436314138
abbrev jn:=187478016
abbrev jo:=51118083
abbrev jp:=6030807
abbrev jq:=0x20820820820820820820
abbrev jr:=59070443575
abbrev js:=57996435510
abbrev jt:=51552792642
abbrev ju:=24696063447
abbrev jv:=21479650118
abbrev jw:=20406076608
abbrev jx:=11814601881
abbrev jy:=323749056
abbrev jz:=869216256
abbrev ka:=839068850
abbrev kb:=732871360
abbrev kc:=374867350
abbrev kd:=119275527
abbrev ke:=64440487680
abbrev kf:=62277267072
abbrev kg:=56908537152
abbrev kh:=54774414528
abbrev kk:=38168309760
abbrev kl:=36077625
abbrev km:=23628087318
abbrev kn:=20401094675
abbrev ko:=15445690
abbrev kp:=3221621937
abbrev kq:=9177315
abbrev kr:=732868608
abbrev ks:=596520995
abbrev kt:=436315776
abbrev ku:=37580963875
abbrev kv:=35056529984
abbrev kx:=27924104858
abbrev ky:=24702185495
abbrev kz:=23628088726
abbrev la:=21831876934
abbrev lc:=11847239808
abbrev ld:=0x820820820820820820820820820
abbrev lf:=34866321
abbrev lg:=885612550
abbrev lh:=839068800
abbrev li:=763916294
abbrev lj:=715655850
abbrev lk:=587345955
abbrev ll:=443023386
abbrev lm:=357040454
abbrev ln:=184594443
abbrev lp:=5505045
abbrev lq:=0x3ffff
abbrev lr:=63351013056
abbrev lu:=55616683200
abbrev lv:=53687296050
abbrev lw:=44023585344
abbrev lx:=41886314496
abbrev ly:=37590284480
abbrev lz:=37581107235
abbrev ma:=3256091793
abbrev mb:=3222012096
abbrev md:=24702092736
abbrev me:=1019830278
abbrev mf:=715827840
abbrev mg:=50331843
abbrev mh:=37126185
abbrev mi:=34734128
abbrev mj:=13581555
abbrev ml:=988524160
abbrev mm:=988520506
abbrev mo:=715825152
abbrev mq:=629698566
abbrev mr:=579338274
abbrev ms:=55630052544
abbrev mt:=50478379055
abbrev mu:=50175934510
abbrev mv:=45108341376
abbrev mw:=39738298368
abbrev mx:=385877463
abbrev my:=37590141155
abbrev mz:=37580966080
abbrev nd:=352322901
abbrev nf:=35047616514
abbrev ng:=34368664128
abbrev nh:=32212379550
abbrev ni:=22906406229
abbrev nj:=20719861779
abbrev nl:=11844878377
abbrev nm:=11813685376
abbrev nn:=9850917
abbrev np:=36864056
abbrev nq:=13048945
abbrev nr:=647651328
abbrev nt:=443025050
abbrev nv:=357827925
abbrev nx:=0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffff
abbrev ny:=9320640
abbrev nz:=64424759040
abbrev oa:=62292471482
abbrev ob:=56922427445
abbrev oc:=55630049331
abbrev od:=46892494848
abbrev oe:=45801802410
abbrev og:=45108169386
abbrev oh:=45097328640
abbrev oi:=44023585385
abbrev oj:=42949839360
abbrev ol:=41886316992
abbrev oo:=38168309795
abbrev oq:=36507363456
abbrev os:=35433615393
abbrev ot:=34996257
abbrev ou:=31146235712
abbrev ov:=27917395610
abbrev ow:=27917395584
abbrev ox:=23622321558
abbrev oy:=13844532
abbrev oz:=10737459840
abbrev o0:=0x280581702487608654
abbrev o3:=0x20820820820820820
abbrev o4:=4457553
abbrev o5:=3994575
abbrev o7:=939598338
abbrev o8:=906194358
abbrev o9:=783810606
abbrev pa:=732868651
abbrev pb:=579477504
abbrev pc:=562573378
abbrev pd:=511303710
abbrev pe:=460175040
abbrev pf:=424227394
abbrev pg:=323825683
abbrev ph:=302063634
abbrev pk:=7635468288
abbrev pl:=15978300
abbrev pm:=13048896
abbrev pn:=11451072
abbrev po:=62277263418
abbrev pp:=55847776262
abbrev pt:=55616679987
abbrev pu:=53687299200
abbrev pv:=52613553265
abbrev pw:=49404373888
abbrev px:=49404370944
abbrev py:=46171077355
abbrev ra:=45097159296
abbrev rb:=44023582720
abbrev rc:=42540466215
abbrev rd:=40812150822
abbrev re:=39738149221
abbrev rf:=39268270080
abbrev rg:=38177341475
abbrev rh:=37581109440
abbrev ri:=27917289088
abbrev rj:=26843649625
abbrev rk:=23628088704
abbrev rl:=22554084693
abbrev rm:=19629342738
abbrev rn:=19327354002
abbrev ro:=0x4805c14c25047928d37d481631845935a39c15f5e08e2
abbrev rp:=939757056
abbrev rq:=838864050
abbrev rr:=698781696
abbrev rt:=460173339
abbrev ru:=35947673
abbrev rv:=33949857
abbrev rx:=33721528
abbrev ry:=255651855
abbrev rz:=12848192
abbrev sc:=11983725
abbrev sd:=0x820820820820820820820
abbrev se:=0x5c654758850a2d22538d885989a81c45e3df4203a2
abbrev sf:=0x3fffffffffffff
abbrev sg:=9701733
abbrev sh:=6817434
abbrev si:=3271557123
abbrev sj:=3222667313
abbrev sk:=3222536209
abbrev sl:=3221226641
abbrev sn:=178923
abbrev so:=1005567739
abbrev sp:=0x3c03413024442462482ca5525545d66d86da75c
abbrev sq:=0x3464c864a3d22535546d64186da45e2df5e0762
abbrev sr:=50175937408
abbrev ss:=38664142884
abbrev su:=38177343715
abbrev sv:=33294251968
abbrev sw:=25087967232
abbrev sx:=20406075411
abbrev sy:=174720
abbrev s2:=14913024
abbrev s3:=14114165
abbrev s4:=14110773
abbrev s5:=11012778
abbrev s6:=108186
abbrev s7:=0x8a28e49238e29659659669a69a69a69a69a6
abbrev s8:=0x820820820820820820
abbrev s9:=0x7fffffffffffffffffffffffffffffffffff
abbrev ta:=0x1000810c558650748a54b40c38d3d1213257
abbrev tb:=9699365
abbrev tc:=956538432
abbrev td:=869216307
abbrev te:=8652897
abbrev tf:=852172850
abbrev tg:=783998976
abbrev th:=7722845
abbrev ti:=704645802
abbrev tj:=6657600
abbrev tk:=647495718
abbrev tm:=6391296
abbrev tn:=596377635
abbrev tp:=570566784
abbrev tq:=562434048
abbrev tr:=477102108
abbrev ts:=402753024
abbrev tu:=357826581
abbrev tv:=357040134
abbrev tw:=340788480
abbrev tx:=2929344
abbrev ty:=238608384
abbrev tz:=238551054
abbrev ua:=1835463
abbrev ub:=119275520
abbrev uc:=0x7fffffffffffffffffffffffffffffffff
abbrev ud:=7518027776
abbrev ue:=8785953
abbrev uf:=7456512
abbrev ug:=5506389
abbrev uh:=51130368
abbrev ui:=34865169
abbrev uj:=33688752
abbrev uk:=33688704
abbrev ul:=33555600
abbrev um:=13847808
abbrev uo:=13631540
abbrev uq:=11537196
abbrev ur:=10915881
abbrev ut:=0x9659e79e29a79e49e59e79628a28a3
abbrev uu:=0x8e38e39a8a28a28a28a289a39238e3
abbrev uv:=0x4600710a14b34c6526137167577de
abbrev uw:=0x239a69659659659659669a48a38e3
abbrev ux:=0x228a49a69a69a69a6963924861862
abbrev uy:=920350134
abbrev uz:=869219520
abbrev va:=855850176
abbrev vb:=822287473
abbrev vc:=306782226
abbrev vd:=289670208
abbrev ve:=232960
abbrev vf:=67628691390
abbrev vg:=66588500030
abbrev vh:=65514495808
abbrev vi:=64440487740
abbrev vj:=61203521088
abbrev vk:=60129775104
abbrev vl:=57811623285
abbrev vm:=56922430837
abbrev vn:=55847772166
abbrev vo:=55630049280
abbrev vp:=54760836339
abbrev vq:=53687299250
abbrev vr:=52374876224
abbrev vs:=50175937454
abbrev vt:=50163878830
abbrev vu:=48330365760
abbrev vv:=46903769835
abbrev vw:=46182346752
abbrev vx:=45812984448
abbrev vy:=45801971712
abbrev vz:=45097159338
abbrev wc:=42949839400
abbrev wd:=41875933671
abbrev we:=40358903845
abbrev wf:=39284404224
abbrev wg:=38663647238
abbrev wh:=37590282240
abbrev wi:=35987263488
abbrev wj:=35442266112
abbrev wk:=32220243870
abbrev wl:=32220120990
abbrev wm:=31146235741
abbrev wn:=31138633536
abbrev wo:=27924211354
abbrev wp:=25088062912
abbrev wq:=25081937943
abbrev wr:=23628177430
abbrev wt:=22906404885
abbrev wu:=22554083349
abbrev wv:=22548579669
abbrev ww:=21831352644
abbrev wx:=21479649286
abbrev wy:=21474836806
abbrev wz:=19332071442
abbrev xd:=16361779215
abbrev xe:=16361779200
abbrev xf:=15270936576
abbrev xg:=10905231360
abbrev xh:=0x8a28e28a59a59659259638a69a5
abbrev xi:=0x8659e79e79e69a59248e38e28a2
abbrev xj:=0x7d981a89c
abbrev xk:=0x7808c17c330644734960c74d64f
abbrev xl:=0x5c17424445476c83ca49961a31c
abbrev xm:=0x5005c148338644730980c8cd78f
abbrev xn:=0x2802412c44063c744a5985595dc
abbrev xo:=0x2802411c48868477ca4183d935c
abbrev xp:=0x2802411c34063c734970c6cd64f
abbrev xq:=0x1000c58867c778a84b40c3d1263
abbrev xr:=9961510
abbrev xt:=7866270
abbrev xu:=7190235
abbrev xv:=0x21861
abbrev xw:=7518056455
abbrev xx:=7518056448
abbrev xy:=7518028231
abbrev xz:=7518027783
abbrev ya:=7516193223
abbrev yc:=3256221696
abbrev yd:=3255176320
abbrev ye:=3221227681
abbrev yf:=11451115
abbrev yg:=1075186737
abbrev yh:=1075053585
abbrev yi:=1005567680
abbrev yj:=0x8618a69a69a69a69a49a4962
abbrev yk:=0x820820820820820820820820
abbrev yl:=0x5004c148320620908c4cd50f
abbrev ym:=0x218a38e2
abbrev yn:=0x1401437466476095cc4cd48f
abbrev yo:=0xc01442462ca5525d66d875c
abbrev yp:=956538489
abbrev yq:=956371520
abbrev yr:=954437120
abbrev yu:=937390135
abbrev yv:=886263040
abbrev yw:=872505606
abbrev yx:=869219571
abbrev yy:=855641331
abbrev yz:=852176000
abbrev zd:=766955565
abbrev ze:=749731884
abbrev zf:=715653120
abbrev zg:=630607909
abbrev zh:=596523200
abbrev zi:=570564642
abbrev zj:=570427554
abbrev zk:=511182750
abbrev zl:=474570758
abbrev zm:=453097179
abbrev zn:=424227392
abbrev zo:=392000983
abbrev zp:=352321860
abbrev zq:=340262918
abbrev zr:=289931330
abbrev zt:=268435458
abbrev zu:=234938368
abbrev zv:=0x8e39249259a49228a28a4
abbrev zw:=0x1407466476c95cc4cd54f
abbrev zx:=0x1007066476c958c4cd54f
abbrev zy:=0x10014370664774940c44f
abbrev zz:=9318400
abbrev L0:=7989150
abbrev L3:=5767190
abbrev L4:=5591061
abbrev L5:=233016
abbrev L7:=0x29a289a69a5965924924
abbrev L8:=0x23961862925924925961
abbrev L9:=0x238618a28a28a2924924
abbrev St:=B 4093
abbrev aa0:=B 4079
abbrev aa1:=B 4094
abbrev aa2:=B 4031
abbrev aa3:=B 4091
abbrev aa4:=B 3071
abbrev aa5:=B 3967
abbrev aa6:=B 2047
abbrev aa7:=B 4063
abbrev aa8:=B 2046
abbrev aa9:=B 3839
abbrev ab0:=B 4087
abbrev ab1:=B 3055
abbrev ab2:=B 3583
abbrev ab3:=B 3070
abbrev ab4:=B 3959
abbrev ab5:=B 4027
abbrev ab6:=B 3579
abbrev ab7:=B 3951
abbrev ab8:=B 3069
abbrev ab9:=B 3966
abbrev ac0:=B 3823
abbrev ac1:=B 4029
abbrev ac2:=B 3807
abbrev ac3:=B 2039
abbrev ac4:=B 3837
abbrev ac5:=B 3838
abbrev ac6:=B 3039
abbrev ac7:=B 4023
abbrev ac8:=B 2045
abbrev ac9:=B 3999
abbrev ad0:=B 3963
abbrev ad1:=B 3831
abbrev ad2:=B 3067
abbrev ad3:=B 2043
abbrev ad4:=B 4030
abbrev ad5:=B 3965
abbrev ad6:=B 2031
abbrev ad7:=B 3567
abbrev ad8:=B 3063
abbrev ad9:=B 3935
abbrev ae0:=B 4015
abbrev ae1:=B 3835
abbrev ae2:=B 3551
abbrev ae3:=B 3581
abbrev ae4:=B 2015
abbrev ae5:=[aN,dq]
abbrev ae6:=[aN,dn,bL]
abbrev ae7:=[aN,dq,bR]
abbrev ae8:=[dt,aN,dn,bL]
abbrev ae9:=[63,ea,du,ed,dt,aN,dn,dq,bL]
abbrev af0:=[63,ea,du,dv,dt,aN,dn,bL,bR]
abbrev af1:=[63,ea,du,ed,dt,aN,dn,dq]
abbrev af2:=[63,du,dv,dt,aN,dn,bL,bR]
abbrev af3:=[dn,bL]
abbrev af4:=[ea,du,aN,bR]
abbrev af5:=[aN,dn,dq,bR]
abbrev af6:=[63,4032,dv,aN,dq,bL,bR]
abbrev af7:=[du,dv,dt,aN,dn,bL,bR]
abbrev af8:=[aN,bR]
abbrev af9:=[63,ea,du,dt,aN,dn,dq]
abbrev ag0:=[aN,dq,bL,bR]
abbrev ag1:=[aN,dn,bL,bR]
abbrev ag2:=[63,ea,du,dv]
abbrev ag3:=[63,4032,dv,aN,dq,bR]
abbrev ag4:=[ea,du,ed,dv,aN,bR]
abbrev ag5:=[ea,du,dt,aN,dn,dq]
abbrev ag6:=[du,dt,aN,dn,bL,bR]
abbrev ag7:=[63,ea,aN,dq,bL,bR]
abbrev ag8:=[63,du,ed,aN,dq,bR]
abbrev ag9:=[63,du,dt,aN,dn,bL]
abbrev ah0:=[aN,dq,bL]
abbrev ah1:=[aN,bL,bR]
abbrev ah2:=[63,4032,ea,du,dv]
abbrev ah3:=[63,4032,ea,du,aN]
abbrev ah4:=[63,4032,dv,aN,dq]
abbrev ah5:=[aN,dn]
abbrev ah6:=[ea,du,dv]
abbrev ah7:=[ea,du,dv,aN,bR]
abbrev ah8:=[ea,dt,aN,dn,dq]
abbrev ah9:=[ea,aN,dq,bL,bR]
abbrev ai0:=[ea,aN,bR]
abbrev ai1:=[du,dt,aN,dn,bL]
abbrev ai2:=[dt,aN,dn,bL,bR]
abbrev ai3:=[aN,dn,dq,bL,bR]
abbrev ai4:=[63,ea,du,aN,bR]
abbrev ai5:=[63,du,ed,aN,dq]
abbrev ai6:=[63,4032,dv,aN]
abbrev ai7:=[dt,aN,dq,bR]
abbrev ai8:=[dt,aN,dn,dq]
abbrev ai9:=[63,ea,du,aN]
abbrev aj0:=[63,du,ed,aN]
abbrev aj1:=[aN,bL]
abbrev aj2:=[63,4032,dv]
abbrev aj3:=[ea,du]
abbrev aj4:=[ea,du,aN]
abbrev aj5:=[dt,aN,dn]
abbrev aj6:=[aN,dn,dq]
abbrev aj7:=[aN,dn,bR]
abbrev aj8:=[63,ea,dv]
abbrev aj9:=[63,du,ed]
abbrev ak0:=[63,du,dv]
abbrev ak1:=[63,dv]
abbrev aq1:=(2275,5)
abbrev aq2:=(ig,5)
abbrev aq3:=(lp,5)
abbrev aq4:=(kd,6)
abbrev aq5:=(jy,6)
abbrev aq6:=(fk,6)
abbrev aq7:=(fj,8)
abbrev aq8:=(eo,10)
abbrev aq9:=(eb,10)
abbrev ar0:=(1235,5)
abbrev ar1:=(gc,6)
abbrev ar2:=(kn,5)
abbrev ar3:=(jp,8)
abbrev ar4:=(jh,5)
abbrev ar5:=(it,5)
abbrev ar6:=(gz,6)
abbrev ar7:=(em,5)
abbrev ar8:=(sy,5)
abbrev ar9:=(nn,6)
abbrev as0:=(mr,5)
abbrev as1:=(ll,6)
abbrev as2:=(lk,6)
abbrev as3:=(jm,6)
abbrev as4:=(jk,6)
abbrev as5:=(gh,10)
abbrev as6:=(fz,7)
abbrev as7:=(fy,9)
abbrev as8:=(ej,10)
lemma g0:X.all (fun x=>(AD x b5==x)&&(x != 0)&&(x != b5))=true:=by decide +kernel
lemma g5:X.Nodup:=by decide +kernel
def j0 (tt lo hi a b allLanes:ℕ):J :=
  let s1:=BA lo hi
  let s0:=AD lo s1
  let c:=AC a b
  ⟨tt,lo,hi,s0,s1,BA s1 s0,a,b,c,BA allLanes c⟩
abbrev Wv:List (ℕ×ℕ):=[]
abbrev Ww:=[(ud,5),(mb,5)]
abbrev Wx:List (ℕ×ℕ):=[]
abbrev Wy:=[ar7]
abbrev Wz:=[ar7]
abbrev Xa:List (ℕ×ℕ):=[]
abbrev Xb:List (ℕ×ℕ):=[]
abbrev Uy:=[(fk,7),ar7,(eu,5),aq5]
abbrev Uz:=[(gx,8),(ip,8),(ly,9)]
abbrev Va:List (ℕ×ℕ):=[]
abbrev Vb:List (ℕ×ℕ):=[]
abbrev Vc:=[(5324820,5),aq3,(tb,5),(uo,5)]
abbrev Vd:=[(zf,5),(xf,8),(15036056448,8),(45812812416,9),(647498112,7)]
abbrev Ve:=[ar4]
abbrev Vf:=[(o4,5)]
abbrev Vg:List (ℕ×ℕ):=[]
abbrev Vh:=[(tp,4)]
abbrev Vi:List (ℕ×ℕ):=[]
abbrev Vj:=[(jg,8),(lz,7),(os,5),(ku,5),ar4,(145635,6),(36507361314,4),(36507224226,5),aq1]
abbrev Vk:=[(rd,8),(tk,8),(45801799722,8)]
abbrev Vl:List (ℕ×ℕ):=[]
abbrev Vm:=[(L5,6),ar8,(2730,5),(s6,7)]
abbrev Vn:=[(tm,5),(241338,8),(sh,7),(s2,7),(s5,7),(11184768,7)]
abbrev Vo:=[(vk,7),ar8,(oj,5),(oz,5),(ve,5),(ra,5),(ri,5),(ow,7),(pu,6)]
abbrev Vp:List (ℕ×ℕ):=[]
abbrev Vq:=[(838860850,4)]
abbrev Vr:=[(lh,6),(rq,5)]
abbrev Vs:=[(oj,5)]
abbrev Vt:=[(io,7),(o4,5),aq2,ar0,(mb,5),(3221225667,5),ar5,(jw,7)]
abbrev Vu:=[(ko,10),(s2,7),(kf,9),(vq,8),(oz,5),(10652200,6),(tm,5),(27924104832,7),(mv,9),(og,9),(kx,9)]
abbrev Vv:=[aq7]
abbrev Vw:=[aq7]
abbrev Gb:=[(fk,7),ar7,(102236166,5),(kd,7)]
abbrev Gc:=[(pb,5),(uh,5),(50343939,5),as0,(lk,7),(tn,7)]
abbrev Gd:=[(jn,7),(fk,7),(ln,7),(ll,7),(jm,7)]
abbrev Ge:=[(ks,9),(184594432,5),(184549387,5),(zf,5),(jl,7),(ln,7),(o9,9),(tg,9),(kr,9),(ry,10)]
abbrev Gf:=[aq7]
abbrev Gg:List (ℕ×ℕ):=[]
abbrev Gh:=[(ku,5),as0,(562298913,4),(36516134946,5),(37077647394,5)]
abbrev Gi:=[(20724842515,9)]
abbrev Gj:=[(oh,5),(11714560,5)]
abbrev Gk:=[(ji,9)]
abbrev Gl:=[(ji,9)]
abbrev Gm:=[(ji,9)]
abbrev Gn:=[as7]
abbrev Go:List (ℕ×ℕ):=[]
abbrev Gp:=[(5244180,4),(gn,5),(1573254,5),(tw,5)]
abbrev Gq:=[(xz,6),(sx,6),(wu,6)]
abbrev Gr:=[(3272343552,5),(si,5),(xz,6),(sx,6),(wu,6),(fy,8),(ji,8)]
abbrev Gs:=[aq6,(wz,5),ar7,aq3,ar2,aq4,(rm,5),(si,5),(nj,7)]
abbrev Gt:List (ℕ×ℕ):=[]
abbrev Gu:=[(io,6),(fa,6),aq6,aq5]
abbrev Gv:=[(pn,8),(tx,7),(gj,7),(10652200,6),(kq,7),(s5,7)]
abbrev Gw:=[(s6,8)]
abbrev Gx:List (ℕ×ℕ):=[]
abbrev Gy:=[as0,(587204835,7),(kq,7)]
abbrev Gz:=[(iy,9)]
abbrev Ha:=[(241338,8),(ve,5),(ka,8),(ti,7),(704817792,7)]
abbrev Hb:=[(s6,7),(ka,8),ar8,(ve,5),(kt,6),(1690,5)]
abbrev Hc:=[(kx,9),(50176122880,10),(pl,10),(og,9)]
abbrev Hd:=[(oe,10)]
abbrev He:=[(eu,4)]
abbrev Hf:List (ℕ×ℕ):=[]
abbrev Hg:=[(rr,6),(ze,6),(218157069,5)]
abbrev Hh:=[(tx,7),(ua,7),(gj,7),(786627,5),(3728256,7),(3670926,7)]
abbrev Hi:=[(ln,7),(kr,9),(ze,6),(rr,6),(zu,5),(zd,9),(ry,10),(o9,9),(234881038,5)]
abbrev Hj:=[(ph,5)]
abbrev Hk:=[(um,7)]
abbrev Hl:=[(ip,8),(596520960,8),(rf,6),(tq,5),(40359055360,8)]
abbrev Hm:=[(fs,11)]
abbrev Hn:=[(mw,7),(kk,7),(nr,8),(ip,8),(rf,6)]
abbrev Ho:=[(fs,11)]
abbrev Hp:=[(kr,9),(ks,9),(mo,7),(ln,7),(pb,5),(704815104,5),(jn,7)]
abbrev Hq:=[(pa,11)]
abbrev Hr:List (ℕ×ℕ):=[]
abbrev Hs:=[(fa,6),(nd,4)]
abbrev Ht:=[(kr,9),(ks,9),(o9,9),(ry,10),(zg,7),(ln,7),(lk,7),(zi,5),(jl,7)]
abbrev Hu:=[(km,8)]
abbrev Hv:=[(ss,5),ar4,(sg,7)]
abbrev Hw:=[(rl,9)]
abbrev Hx:=[ar3,(L3,5),aq3,(o4,5),aq2,(rn,5),ar5,as6]
abbrev Hy:=[(kz,9)]
abbrev Hz:=[(gv,9)]
abbrev Ia:=[(kz,9),ar3,(ug,7),(gx,7),(io,6),(ud,5),aq3]
abbrev Ib:List (ℕ×ℕ):=[]
abbrev Ic:=[(ir,6),(ox,5),(wv,5),(ya,5)]
abbrev Id:=[ar3,aq3,(ju,7),(wz,5),ar2,(rn,5),ar0]
abbrev Ie:=[(ju,7),as6,(ua,7),(kz,8),(gv,9)]
abbrev If:=[(fz,6),ar3,(md,8),(ju,7),(ir,6),(io,6),(jw,6),(ua,6),(wv,5),(ya,5),(ox,5),(rk,6)]
abbrev Ig:=[as7]
abbrev Ih:=[(ft,9)]
abbrev Ii:=[aq4,(io,6),aq6,ar7,aq3,(eu,5),(fa,7),ar3]
abbrev Ij:=[(ua,7),(io,7),(kc,8),(1573254,5),(o4,5),(vd,5),ar0,aq5]
abbrev Ik:=[(pl,10),(pw,10),(zk,10),(mu,10),(kx,9),(og,9),(ov,9),(kr,8),(md,8),(po,8),aq6,(kt,6),(zu,5)]
abbrev Il:=[ar4,(rg,9),(ix,9),(jg,8),as0,(zj,5)]
abbrev Im:=[(iz,11)]
abbrev In:=[(fx,10),(mm,10)]
abbrev Io:=[(mf,9)]
abbrev Ip:=[(md,9)]
abbrev Iq:=[(ml,10)]
abbrev Ir:=[(lj,9)]
abbrev Is:=[(mf,9)]
abbrev It:=[(lj,9)]
abbrev Iu:=[ar1]
abbrev Iv:=[ar1]
abbrev Iw:=[(lw,6),(44023417449,5)]
abbrev Ix:=[(15978240,8),(oy,6),(9439524,4),(uq,6),(7341852,6),(15974460,7),(14913080,7)]
abbrev Iy:=[ar0,(rq,5),aq1]
abbrev Iz:=[ar9,(sg,6),(11534380,5),(10918505,7),(11799405,7)]
abbrev Ja:=[(lj,8),(mf,8),(tf,7),(zj,5),(10488360,5),(fx,9),(ko,9)]
abbrev Jb:=[(iy,9)]
abbrev Jc:=[(nt,9)]
abbrev Jd:=[(iy,9)]
abbrev Je:=[(iy,9)]
abbrev Jf:=[aq5,(sw,7),(pk,6),(ub,4),ar6,(md,8)]
abbrev Jg:=[as3,as4,as1,(iy,8),(6293016,5),(eu,5),(ve,5),(nt,8),(ml,9)]
abbrev Jh:=[(vk,7)]
abbrev Ji:=[(sh,7),(3728256,7),(3670926,7),(5326080,5),(1597824,5),(tm,5),(uf,7),(124830,8)]
abbrev Jj:=[(ko,10),(ml,10)]
abbrev Jk:=[(od,9)]
abbrev Jl:=[(374865920,5),(tw,5)]
abbrev Jm:=[(kk,8)]
abbrev Jn:=[(od,9)]
abbrev Jo:=[(oo,9)]
abbrev Jp:=[as2,(wi,5),(xg,5),(oh,5),(kk,7),(vy,7)]
abbrev Jq:=[(fx,10)]
abbrev Jr:=[(iy,8),(lj,8),(nt,8),(ph,5),as0,as1,(jl,6),(ko,9)]
abbrev Js:=[(ko,10)]
abbrev Jt:=[(gj,6)]
abbrev Ju:=[(jl,6),(iy,8),(lj,8),(nt,8),(mf,8),as4,(ti,6),(13312050,4),(rp,5),(s2,6),(sh,6),(s5,6),(ka,7),(yr,7)]
abbrev Jv:List (ℕ×ℕ):=[]
abbrev Jw:List (ℕ×ℕ):=[]
abbrev Jx:=[(tc,7)]
abbrev Jy:=[(jn,6),aq6,(ur,6),(jz,7),(971477049,8),(jl,6),as1]
abbrev Jz:=[(lh,6)]
abbrev Ka:=[(pm,6),aq5,(yz,7),(zh,8)]
abbrev Kb:=[(td,9),as3,as1,(jl,6)]
abbrev Kc:=[(fk,7)]
abbrev Kd:=[(tf,8),(jn,7)]
abbrev Ke:=[(mo,7)]
abbrev Kf:=[(kr,8)]
abbrev Kg:=[(ts,5)]
abbrev Kh:=[as1,(5324820,5),(ph,5),(tr,6),(503439390,7)]
abbrev Ki:=[(td,9)]
abbrev Kj:=[(jn,6),as4,as2,(ur,6),(971476992,7),as3]
abbrev Kk:=[as3,(jn,6),as2,as1,(9318435,5),(rr,5)]
abbrev Kl:=[(ft,8),(ny,6),(pm,6),(ix,8),as4,as2]
abbrev Km:=[(15179328,8),(10918505,7),(14913080,7),(nq,7),(6657625,7)]
abbrev Kn:List (ℕ×ℕ):=[]
abbrev Ko:=[(822287424,4)]
abbrev Kp:=[(9701696,4),(5244180,4),(9586944,4),(rz,4),(um,6),ar9,(pm,6),(sg,6),(ug,6),(oy,6),(nq,7),(5592405,7),(220533,5)]
abbrev Kq:=[(ft,8),ar3,(nv,7),(mx,7),aq4,ar6]
abbrev Kr:=[(eg,11),(fc,10),(yx,10),(15179385,9),(zm,9),(xu,9),(kb,9),(pn,8),(ix,8)]
abbrev Ks:=[(lx,9),(jf,9),(pw,10),(nn,7),(so,12),(lw,7),(664537575,10),(sc,10)]
abbrev Kt:=[(238551040,4)]
abbrev Ku:=[(jm,8),(jk,8),(jl,8),(mo,8)]
abbrev Kv:=[(mm,11)]
abbrev Kw:List (ℕ×ℕ):=[]
abbrev Kx:=[(xx,5)]
abbrev Ky:=[(gj,7)]
abbrev Kz:=[(477216796,7),aq7,(jm,7),(ll,7),(511303680,7)]
abbrev La:=[(pd,11)]
abbrev Lb:=[aq7,(tk,8),(nr,8),(886259764,7),(906190902,7)]
abbrev Lc:=[(fg,11)]
abbrev Ld:List (ℕ×ℕ):=[]
abbrev Le:=[(mw,7),(wh,7),(ip,6)]
abbrev Lf:=[(jk,8)]
abbrev Lg:=[(nr,8)]
abbrev Lh:=[aq7]
abbrev Li:=[aq7]
abbrev Lj:=[(pb,5),as0,ar7,(zi,5),(ph,5),(jk,7),(920346624,7)]
abbrev Lk:=[(ka,7),as4,(91542,4),(872631552,4),(gn,5),(637692288,5)]
abbrev Ll:=[(mm,10),(tg,9),(o9,9),(fg,10),(1022607420,8),(jm,7),(511180830,9),(mo,7),(jl,7),(jk,7)]
abbrev Lm:=[(rd,8),(km,8),(oy,7),(lv,7),(ip,8)]
abbrev Ln:=[ar6,aq5,(fa,6),(ft,9),aq7,(nv,8),(369098774,5)]
abbrev Lo:=[(uy,12),(57996438966,12)]
abbrev Lp:=[(ox,6)]
abbrev Lq:=[(iq,9)]
abbrev Lr:=[(gc,8)]
abbrev Ls:=[(jg,8)]
abbrev Lt:=[(iq,9)]
abbrev Lu:=[(ir,8)]
abbrev Lv:=[(54761045184,9)]
abbrev Lw:=[aq2,ar4,aq1]
abbrev Lx:=[(mz,5),ar5,aq1,ar0,(pu,6),ar1,aq2,ar4,(vq,8),(vp,7)]
abbrev Ly:=[(iq,7),(rh,6),(lz,6),ar5,aq1,aq2,(mz,5),(gc,7)]
abbrev Lz:=[(gj,7),ar8,aq1]
abbrev Ma:=[(5059795,8),aq1,(zz,5),(te,5),(ue,5),(4981952,5),(rz,5),(ny,7),(kq,7),(nq,8)]
abbrev Mb:=[aq3,ar2,(wr,7)]
abbrev Mc:List (ℕ×ℕ):=[]
abbrev Md:=[(tu,5),(22900899861,4)]
abbrev Me:=[(sh,6),(2663040,4),(tm,4),(ow,6)]
abbrev Mf:=[(wr,7),(99864,5),(116480,5),(uf,7),(23622411670,7),(5858710,7),(wl,10),(wo,8),(ow,6)]
abbrev Mg:=[as5,(ou,10),(th,10),(xu,9),(ky,9),(iq,9),(md,8),(wn,8),as6,(7720989,6),(tj,6),(L3,5),aq2,(99864,5),ar2,(104000,5),(22554169365,7),(wk,11)]
abbrev Mh:=[(ud,5),(xf,8),(jn,7),(pk,8),(uh,5),(102260736,5),(10907811840,5),(ty,7),(ub,5)]
abbrev Mi:=[(xe,11)]
abbrev Mj:=[(wm,12)]
abbrev Mk:=[(sh,6),(o5,10),(io,6),(112347,9),(xt,9),(jp,9),(715,5)]
abbrev Ml:=[(sv,12)]
abbrev Mm:=[(oh,5),(rb,5),(10915840,5)]
abbrev Mn:=[ar0,ar2,ar5,(27917289114,8),(ir,8),(s6,7),(rj,9)]
abbrev Mo:=[(gh,11)]
abbrev Mp:=[(tb,5),(ss,5),(35987128353,4)]
abbrev Mq:=[(kq,7),(zz,5),(te,5),(rz,5),(pm,8),(ny,8),(o4,5),(io,7),(13578291,8)]
abbrev Mr:=[(th,11)]
abbrev Ms:=[(ky,9),(ou,10),(th,10),(wl,10),aq9,(uf,7),aq2,ar2,as6,aq3,(wn,8),(6293016,5),(104000,5),(rk,6),as5,(5506368,5),(26843547200,5),(ri,5),(30072112896,7),(tj,7)]
abbrev Mt:=[(iq,9),(gc,7),(wj,5),(37590282275,9),(kh,10),(mj,10)]
abbrev Mu:=[(mj,11)]
abbrev Mv:=[(my,10)]
abbrev Mw:=[(gv,10)]
abbrev Mx:=[(kh,11)]
abbrev My:=[(lh,6)]
abbrev Mz:=[ar1,(mz,5),aq2,(pu,6),(va,7)]
abbrev Na:=[(gv,9),(kh,10),(mj,10),as8,(ny,7),(gc,7),(nq,8),(sx,6),ar5,(te,5),(rz,5),(ue,5),(os,5),(13045760,5),(mb,5),(52613550080,5),(jw,7),(my,9),(54774411315,9)]
abbrev Nb:=[(kb,11)]
abbrev Nc:=[(mv,10)]
abbrev Nd:=[(vx,11)]
abbrev Nf:=[(kb,11)]
abbrev Ng:=[(mv,10)]
abbrev Nh:=[(ly,9)]
abbrev Ni:=[(pn,9)]
abbrev Nj:=[(lw,6),(pn,8),(oh,5),ar8,(rh,6),(oq,5),(ny,6),(wj,5),(wh,7)]
abbrev Nk:=[(ib,9),(ny,6),(vy,7),(wi,5),(kk,7),(pb,5),(xg,5),(oh,5),ar8,(oz,5),(oq,5),(tp,5),(tq,5),(45801974400,9),(kb,10),(ia,10)]
abbrev Nl:=[(gf,12)]
abbrev Nm:=[aq9,aq8]
abbrev Nn:=[aq9,aq8]
abbrev No:=[aq9,as7]
abbrev Np:=[(ek,10),aq9]
abbrev Nq:=[aq6,(rm,4),(6544687104,4),(pk,6),(nj,6),aq4,(wq,7),(sw,7),(tu,5)]
abbrev Nr:=[(ft,8),(ek,9),(ev,9),ar6,aq4,aq6,aq5,(nj,6),(fa,6),(nv,7),aq9]
abbrev Ns:=[as6,(gx,6),(gz,7)]
abbrev Nt:=[(jw,7),aq2,(rk,6),ar6,(gx,7)]
abbrev Nu:=[(fz,8)]
abbrev Nv:=[(gx,8)]
abbrev Nw:=[(20724843712,9)]
abbrev Nx:=[(jw,7),as6,(mb,5),aq2,(rk,6),ar6,(vd,5)]
abbrev Ny:=[(12516335,11),(kz,9),(kc,9),(fg,10),(so,12),(vs,11),(uq,7),(40812308864,9),(ke,10)]
abbrev Nz:=[(37590284515,11)]
abbrev Oa:=[(nh,11)]
abbrev Ob:=[(mt,12)]
abbrev Oc:=[(js,11)]
abbrev Od:=[(vg,12)]
abbrev Oe:=[(sv,12)]
abbrev Of:=[(my,10)]
abbrev Og:=[(kf,9),(lw,6),ar1,(mz,5),aq2,(26843649600,7)]
abbrev Oh:=[(ov,9),(32212379520,8),(124830,8),(32212256670,7)]
abbrev Oi:=[(pl,9),(ke,9)]
abbrev Oj:=[(lr,10),(pw,10),(js,10),(vu,9),(41876093415,10),(lv,7),(ku,5),(27917287450,5),(ra,5),ar4,(oj,5),(rb,5),ar5,(oq,5),(36516274176,5),(gc,7),(41886157287,10),(ol,10),as5,(vi,10)]
abbrev Ok:=[(587348195,9)]
abbrev Ol:=[(kq,8)]
abbrev Om:=[(ix,9)]
abbrev On:=[(zh,8),aq1,(kq,7),(798912,5),(786627,5),(te,5)]
abbrev Oo:=[ar1,(uz,9),(vd,5),(jw,7),(pu,6),(lu,9),(38177487040,10)]
abbrev Op:=[(gn,5),(ka,8),(906194304,7)]
abbrev Oq:=[(sg,6),(ug,6),(12848241,5),(uo,4),(13634816,4)]
abbrev Os:=[(s3,9),(ss,5),aq3,(oy,6),ar9,(sg,6),(21480079380,5),(13045809,6),(nq,8),(56908537205,9),(ob,9),(12848241,5),(13897077,7)]
abbrev Ot:=[(vm,11)]
abbrev Ou:=[as8,(ek,10),aq8,(eg,11),(oe,9),(rj,8),(rc,10),(oc,11),(vl,12)]
abbrev Ov:=[(46171074603,7),(sn,7),(11811205835,7),(oi,7),(jg,6),(vz,6),(lz,6),(rh,6),(lw,6),(45097331328,6)]
abbrev Ow:=[(79059,5)]
abbrev Ox:=[(lz,6),(rh,6),(jg,6),(ir,6),ar1,(lv,6),(212211,6),(iq,7),(pv,7)]
abbrev Oy:=[(lr,10)]
abbrev Dh:=[as8,as5]
abbrev Di:=[(lr,10)]
abbrev Dj:=[as8]
abbrev Dk:=[(ov,9)]
abbrev Dl:=[(jf,9)]
abbrev Dm:=[as5]
abbrev Dn:=[as8]
abbrev Do:=[(py,9),(gh,9),(ej,9),(vj,8),(gj,6),(lv,6),(vz,6),(62277267130,9)]
abbrev Dp:=[(ks,9),(pt,10)]
abbrev Dq:=[(ue,5),(os,5),(xr,5),(tb,5),(40802189350,5),(ku,5),(lz,7),(nn,7),(lx,9)]
abbrev Dr:=[(iz,10)]
abbrev Ds:=[(ib,9),(jr,11)]
abbrev Dt:=[(oy,6),(mw,7)]
abbrev Du:=[(nv,7),(fz,6)]
abbrev Dv:=[ar1,(pm,6),(ib,9),(lu,9),(kh,9),(20724921536,8),(jz,7)]
abbrev Dw:=[(oc,11)]
abbrev Dx:=[aq7]
abbrev Dy:=[(km,8)]
abbrev Dz:=[as7]
abbrev Ea:=[(rl,9)]
abbrev Eb:=[(20724920339,10)]
abbrev Ec:=[(ek,9),(L3,5),aq3,(sw,7),aq6,(23622320150,5),ar2,(ky,9),(pt,9)]
abbrev Ed:=[(fg,10)]
abbrev Ee:=[(js,10)]
abbrev Ef:=[(yu,11),(jr,11)]
abbrev Eg:=[(iz,10)]
abbrev Eh:=[(jr,11),(ek,10)]
abbrev Ei:=[(fg,10)]
abbrev Ej:=[(js,10)]
abbrev Ek:=[(oc,11)]
abbrev El:=[(ib,9)]
abbrev Em:=[as7]
abbrev En:=[(L4,5),(xx,5),(20401172499,5)]
abbrev Eo:=[(ks,9)]
abbrev Ep:=[ar9,(tb,5),aq4,(10117120,5),(647495680,5),(xr,5)]
abbrev Eq:=[as2,ar9,(zz,5),(664535079,8),(119304199,7)]
abbrev Er:=[(nn,7)]
abbrev Es:=[ar9,as2,aq4,(tn,6),(zg,7)]
abbrev Et:=[aq4,(tu,5),(9318435,5),(ek,9),(oo,8),(lv,6),as4,(wq,7),(oy,6),(nj,6),(kk,6),(L4,5),(mw,6),(iz,9),(rc,9),(ky,8),(fs,9),(je,9)]
abbrev Eu:=[as7,(o5,10)]
abbrev Ev:=[(ev,10)]
abbrev Ew:=[(520222687,11),(zk,10)]
abbrev Ex:=[(kt,6),aq5,(jn,7)]
abbrev Ey:=[(ml,9),aq5,(yr,7),(jz,7),(kr,9),(kt,6),(pe,9),(443025024,6)]
abbrev Ez:=[(511305630,11)]
abbrev Fa:=[(ib,8),(54774411264,7),(55616679936,7),(20724842496,5)]
abbrev Fb:=[(5592405,7),(jy,7),(pg,7),(1864135,7),aq8,(5059795,8),(391999511,9)]
abbrev Fc:=[(zo,11)]
abbrev Fd:=[(ke,10),(ou,10)]
abbrev Fe:=[(kt,8)]
abbrev Ff:=[(iy,9)]
abbrev Fg:=[(jy,7),(tx,6),(jn,6),(kt,7),(tj,6)]
abbrev Fh:=[(pe,10)]
abbrev Fi:=[(xu,9),(kt,7),as3,(gj,6),(ts,5),(99864,5),(7188507,5),(zm,9)]
abbrev Fj:=[(ij,11)]
abbrev Fk:=[(kc,9)]
abbrev Fl:=[aq8]
abbrev Fm:=[(rt,10)]
abbrev Fn:=[aq8]
abbrev Fo:=[aq8]
abbrev Fp:=[(nt,8),ar3,(iy,8),(xu,9),(nv,7),(L4,5),(tu,5),as3,(tx,6),(jn,6),(tj,6),aq6,ar6,aq4,(ln,6),(ty,6),(116508,5),(tr,5),(xt,8)]
abbrev Fq:=[(41886157248,8),(ft,8),(32220120960,8),(lj,8),(vj,8),(15179328,8),(15978240,8),(oo,8),(ly,8),(iy,8),(mf,8),(py,9),(gh,9),(vu,9),(63250341946,9),(32723435550,9),(so,12),(vs,11),(er,11),(pw,10),aq9,(12516335,11),(ec,12),(ep,12)]
lemma c8:((((((((((aF 0x7c08017844c650748a ud 1235 ab0 St)&&(aF 0x4801817844c67ca mb 1235 aa5 St))&&(ab4.all (fun a=>ab0.contains a)))&&(ab4.all (fun a=>aa5.contains a)))&&((((ab1.all (fun a=>aa0.contains a))&&(aF 0x8018c27c43934543564595da39c ip fj ab4 ab1))&&(aF 0x2462481ca0d20140563de320362 gj fz X X))&&(aF 0x2801811c35864874c970c60d64f jy gj X X)))&&((((aF 0x2c01811c48c67877ca4523133565d845931c ly ft ab4 ab1)&&(aF 0x2463c76c854b24c24d60e4913d225365425755e3df760263 kb ol ad0 ab4))&&(f9 kb 10 14 ad0))&&(aF 0x6c15447535d675c zf em aa5 aa0)))&&((((aF 0x6c664768855285e xf gx ab4 ab4)&&(aF 0x24655285e 15036056448 gx ab4 ab4))&&(aF 0x10008158650740c38d 5324820 12483 aa1 aa1))&&(aF 0x1c0181284 1235 1235 aa1 St)))&&(((((((aF 0x10008158650748a lp 1235 aa1 aa1)&&(aF 0x5c114448700a51909c tb eu aa9 aa0))&&(aF 0x1005811525d3098519 uo jo aa9 aa0))&&(ac5.all (fun a=>aa1.contains a)))&&((((ac5.all (fun a=>aa9.contains a))&&(aF 0x7c04c26441c58cc5ce7502d18525546d6257 45812812416 s4 ab4 ac5))&&(aF 0x1c02012c46526937566985195dc 647498112 fk ab0 aa0))&&(f9 sr 10 14 ab4)))&&((((aF 0x7801817848c62c714a jh 1235 aa6 St)&&(aa8.all (fun a=>aa6.contains a)))&&(aF 0x701644287 eu eu aa1 aa0))&&(aF 0x18128400749959c o4 eu St aa1)))&&((((aF 0x7803017848c644714a7d2353316 lz io aa6 St)&&(aF 0x7803017848c644714a os 1235 aa6 St))&&(aF 0x7c400778a1598dc ku eu aa6 aa0))&&(aF 0x3414442ca75c tp eu X X))))&&(((((((aF 0x14744a04d05015101931c19d 145635 lh aa6 St)&&(aF 0x7c08c13464478d8159 36507361314 mg X X))&&(aF 0x7c01c48c61472ca 36507224226 1235 aa6 St))&&(aF 0x1442ca 2275 1235 aa1 aa1))&&((((aa8.all (fun a=>aa1.contains a))&&(aF 0x8408c17c52462c76cc74d6510de oe jf ad9 aa8))&&(f9 oe 9 14 ad9))&&(aF 0x8c18027c45d35d615981a8dc rd fj ab9 ab1)))&&((((aF 0x7416826445d35d615975c tk fj ab9 ab1)&&(aF 0x6c66477480d205315485e8e0 45801799722 gx ab9 ab4))&&(f9 mu 10 14 ab9))&&(aF 0x5405813d2413258299 tm jo St aa0)))&&((((aF 0x3c03414442462ca sy 1235 St St)&&(aF 0xc01442462ca 2730 1235 St St))&&(aF 0x1c0181284652613716 fa io aa1 St))&&(aF 0xc01811c028424160d64f710 s6 fa St aa1))))&&(((((((aF 0xc01811c0284241613655716 sh fa St aa1)&&(aF xn s2 fa St aa1))&&(aF 0xc01442462ca5525d6 s5 io St St))&&(aF 0x3c03414442462ca5525d6 11184768 io St St))&&((((aF 0x2802412c44063c744a8988598dc vk fa St aa1)&&(aF 0x2412c43c744a8598dc oj eu St aa1))&&(aF 0x2411c48477ca3d935c oz eu St aa1))&&(aF 0x2802412c44063c744a ve 1235 St aa1)))&&((((aF 0x8408c17c42462c72ca ra 1235 St St)&&(aF 0x8408817c4246287 ri 1235 St St))&&(aF xo ow fa St aa1))&&(aF 0x7d989c8dd pu lh St St)))&&((((aF 0x100143706647749 838860850 715 X X)&&(aF 0x7d989c8dd vq ka St St))&&(aF 0x5615e3 10652200 wc St St))&&(aF 0x8408817c4246287552593 27924104832 io St St))))=true:=by decide +kernel
lemma d4:((((((((((aF 0x7808817c4287 ig 1235 St St)&&(aF 0x4c14847c778a7d919c mb eu St aa0))&&(aF 0x47c778a7d919c 3221225667 eu St aa0))&&(aF 0x88178478700a01919c it eu St aa0))&&((((aF 0x7808817c4287593 jw io St St)&&(aF 0x3c03414442462ca5525d685e8e2 mv gv St St))&&(aF 0xc01442462ca5525d685e8e2 og gv St St))&&(aF 0xc024655285e kx gv St St)))&&((((f9 oa 11 14 ad5)&&(ad5.all (fun a=>St.contains a)))&&(aF xj km fj ac6 ab1))&&(aF 0x4c158250465f7206a2 fj km ac0 ac6)))&&((((aF 0x4c150409669c 102236166 em aa0 aa0)&&(aF 0x4804c150409669c kd fk aa0 aa0))&&(aa0.all (fun a=>a==bL||ab1.contains a)))&&(af3.all (bL::[dn]).contains)))&&(((((((aa0.all (fun a=>a==dn||ac0.contains a))&&([dn].all (dn::[]).contains))&&(aF 0x6013024841527534545d635a75c ks fy aa5 aa0))&&(aF 0x6c13c461331635c 184594432 em aa5 aa0))&&((((aF 0x6010d26d3 184549387 jo aa5 aa0)&&(aF 0xc00c43d23533162581d919c gj fk St aa0))&&(aF 0x5406c14c66476c95cc74d14f jl gj aa5 St))&&(aF 0x3c06c13466476c960d ln gj aa5 St)))&&((((aF 0x3414445d675c pb em aa0 aa0)&&(aF 0x4c148435331661c uh em aa0 aa0))&&(aF 0x435331661c 50343939 em aa0 aa0))&&(aF 0x1445d675c mr em aa0 aa0)))&&((((aF 0x14360664774944f lk gj aa0 St)&&(aF yn tn gj aa0 St))&&(aF 0x5406c10c55cc74d0d15126930976986dd o9 ks aa5 aa0))&&(aF 0x7808c17c560c74d6515d3 ib ks aa3 aa0))))&&(((((((aF 0x34c4cd6516525d375739851969d3de55f6e3 tg ib aa5 aa3)&&(aF 0x60c30d78f4916513537d54d77578db kr ib aa5 aa3))&&(aF 0x5404c14843d23533166d86dc jn fk aa0 aa0))&&(aF 0x6066476c9 ln gj aa0 St))&&((((aF zx ll gj aa0 St)&&(aF 0x1007066476c940c jm gj aa0 St))&&(aF 0xc06c15433c408c68d50f3905526130966d869c ry rt aa5 aa0))&&(f9 fw 11 14 ab7)))&&((((ab7.all (fun a=>aa5.contains a))&&(f9 fw 11 14 aa5))&&(aF 0x4403413c58c67c784b5cc4cd55185e263 mv jf ab6 aa8))&&(f9 mv 9 14 ab6)))&&((((aF 0xc754a84b04d0cf4d07d111f5615a25a3 kx kf ab2 St)&&(aF 0x8018827c409311405651959a4dc fj km ac5 ac6))&&(aF 0x1401448c67c778a ku 1235 aa1 aa1))&&(aF 0x7416445d35d615975c mr em aa1 aa0))))&&(((((((aF 0x5c174248760800b 562298913 2470 aa8 aa8)&&(aF 0x8c17c45d35d61598dc 36516134946 em aa1 aa0))&&(aF 0x6407417d28d3758159 37077647394 jo aa1 aa0))&&(aF 0x10559771d8a3 20724842515 rg ab3 aa8))&&((((aF 0x4403413c48c67c784a oh 1235 aa3 aa1)&&(aF 0x5005c15443864473ca 11714560 1235 aa3 St))&&(ab6.all (fun a=>aa3.contains a)))&&(aF 0x4cd58e48f5110531140150978a07a18a3 ji px ac7 ab6)))&&((((aF 0x80d88e78f7d109311401505711f5a04a10a3 ji px ac9 ab6)&&(aF 0x4d08e00f1114955977a18a3 ji px ad4 ab6))&&(ae0.all (fun a=>aa0.contains a)))&&(aF 0x6404c17c460648778a 3272343552 1235 aa2 St)))&&((((aF 0x6407c460664778a si 1235 aa2 St)&&(aF 0x48700a78b4cd0507d151909c81d xz lh aa2 St))&&(aF 0x748a78b04d4d07d111959c89d sx lh aa2 St))&&(aF 0x778a48b08d81051111989c59d wu lh aa2 St))))=true:=by decide +kernel
lemma c6:((((((((((aF 0x500581086107218299 5244180 mg X X)&&(aF 0x6401c470668c08d210 gn 79059 X X))&&(aF 0x4c15040961d921c 1573254 em St aa0))&&(aF 0x58150471369629921c tw em St aa0))&&((((aF 0x8168250400760848a69365469671a fy kc aa2 St)&&(aa2.all (fun a=>a==ed||ae0.contains a)))&&([63,du,ed,dv].all (ed::ak0).contains))&&(aa2.all (fun a=>a==63||ad4.contains a))))&&((((ak0.all (63::[du,dv]).contains)&&(aa2.all (fun a=>a==dv||ac9.contains a)))&&([du,dv].all (dv::[du]).contains))&&(aa2.all (fun a=>a==du||ac7.contains a))))&&(((([du].all (du::[]).contains)&&(ad4.all (fun a=>aa2.contains a)))&&(aF 0x10010370664760958c4cd48f fk gj X X))&&(aF 0x8817c45937d989c wz em aa1 aa0)))&&(((((((aF 0x701644593 em em aa1 aa0)&&(aF 0x7c08817848867877ca kn 1235 aa1 St))&&(aF 0x5004c148368664760908c4cd50f kd gj X X))&&(aF 0x6407017d2893718119 rm jo aa1 aa0))&&((((aF 0x6016447877ca01961c si eu aa1 aa0)&&(aF 0x1008867c778a718 nj fa aa1 aa1))&&(aa1.all (fun a=>a==dt||ad4.contains a)))&&([dt,dn,bL].all (dt::af3).contains)))&&((((aa1.all (fun a=>a==bL||ab3.contains a))&&(aa1.all (fun a=>a==dn||ac5.contains a)))&&(aF 0x5404c15c25043d23534543966d875a75c85e8e08e2 50176122880 ek ab0 aa1))&&(aF 0x1c01812844d849959c io fa X X)))&&((((aF 0x28058148721851909c jp ft X X)&&(aF 0x3c03413024442462482ca5525545d6 pn jp X X))&&(aF 0x4804c1543 tx gj St St))&&(aF 0x1442ca5d6 kq io St St))))&&(((((((aF 0x4407411432c534664774964b40c70d10f2911126d3655757 fx yf aa5 St)&&(ad5.all (fun a=>aa5.contains a)))&&(aF 0x4063c73482922533d411e0df060 s6 gx ae3 ab4))&&(aF 0x1442ca75c 587204835 fa aa1 aa1))&&((((aF 0x1c02412852460c710b6526d37173583d941d iy ix ab8 aa8)&&(aF 0x1c02412c52460c76526d3757 ti kq ac8 aa8))&&(aF 0x1c02412c53463c744b6526d3757 704817792 kq ac8 aa8))&&(ac8.all (fun a=>St.contains a))))&&((((aF xp kt gj X X)&&(aF 0xc0246 1690 1235 St St))&&(St.all (fun a=>a==bR||ac8.contains a)))&&(ag0.all (bR::ah0).contains)))&&((((St.all (fun a=>a==bL||ab8.contains a))&&(ah0.all (bL::ae5).contains))&&(St.all (fun a=>a==dq||ae3.contains a)))&&(ae5.all (dq::[aN]).contains))))&&(((((((St.all (fun a=>a==aN||ad5.contains a))&&([aN].all (aN::[]).contains))&&(aF 0x5c12c34445473ca58d51921b39c09d pl fx ab2 St))&&(aF 0xc754a84b04d0cf4d07d115f5e2 og kf ab2 St))&&(((((B 3575).all (fun a=>ab2.contains a))&&((B 3575).all (fun a=>ab0.contains a)))&&(aF 0x2412021c328510b3d939a35b41d85f8a3 nh vt ae2 ad9))&&(f9 nh 10 14 ae2)))&&((((aF 0x1000c58867c784b58c4cd55129e263 kx jf (B 3582) aa8)&&(f9 kx 9 14 (B 3582)))&&(f9 oa 11 14 ae3))&&(ae3.all (fun a=>St.contains a))))&&((((aF 0x5404c15c24843d23534543166d875a6dc kr fy aa0 aa0)&&(aF 0x5c17421445476c80ca51975c ze gn ad7 ac4))&&(aF xl rr gn ad7 ac4))&&(aF 0x3416443936963d96dc zu em ab2 aa0))))=true:=by decide +kernel
lemma c9:((((((((((aF 0xc43063883ca6dc 218157069 nd ad7 ab1)&&(aF yl ua gj St St))&&(aF 0x1981d9 786627 jo St aa0))&&(aF 0x5004c154320638c 3728256 gj St St))&&((((aF 0x5004c154320608c4cd54f 3670926 gj St St)&&(aF 0x6066476886c9 ry o5 aa0 St))&&(aF 0x5404c15c25040d21545d66d875a75c o9 fy aa0 aa0))&&(aF 0x6440936960d96dc 234881038 em ab2 aa0)))&&((((ad7.all (fun a=>aa0.contains a))&&(ad7.all (fun a=>ab2.contains a)))&&(aF 0x3813424448137d48d67d981a5dc ip fj ac3 ab1))&&(aF 0x4c15c248435345431675a61c 596520960 fj ac3 ac5)))&&((((aF 0x353416 ph em aa0 aa0)&&(aF 0x38144480d8d06937565195dc rf vc ab0 aa0))&&(aF 0x3014446137564995dc tq em ab0 aa0))&&(aF 0x2c05c144429259341621851939c um fk aa9 aa0)))&&(((((((ac4.all (fun a=>aa9.contains a))&&(aF 0x5c850a48b8ce8107917948d631775a75c61d 40359055360 yv ac3 ac4))&&(ac3.all (fun a=>ab0.contains a)))&&(aF 0x4c4cd4ce6511525d365475709875a01e15f0600a3 fs je ad6 ac3))&&((((aF xm mw gj aa3 St)&&(aF xk kk gj aa3 St))&&(aF 0x5c14c250475365469645935a39c nr fj ae1 ab1))&&(aF 0x5c14c25048d37d481645935a39c ip fj ae1 ab1)))&&((((aF 0x5c15048cd81075369645939c rf vc aa3 aa0)&&(ae1.all (fun a=>aa3.contains a)))&&(aF 0x60c74d68e6515d301e15f0a0063 fs je ac0 ae1))&&(aF 0x3c06c15444527535d635875c mo fk aa5 aa0)))&&((((aF 0x7416445d35d645935c pb em aa3 aa0)&&(aF 0x4407413d26d3358 704815104 jo aa5 aa0))&&(aF 0x5406c13c461331635c jn fk aa5 aa0))&&(ad0.all (fun a=>aa5.contains a)))))&&(((((((ad0.all (fun a=>aa3.contains a))&&(aF 0x3c06c154560d491753 pa pa ae0 ad0))&&(aF 0x4405c174214430648760844a39851975c zg mx X X))&&(aF 0x140452353758 zi jo aa0 aa0))&&((((aF zw jl gj aa0 St)&&(aa0.all (fun a=>a==dt||ae0.contains a)))&&([dt,aN,dn,dq,bR].all (dt::af5).contains))&&(af5.all (dn::ae7).contains)))&&((((aa0.all (fun a=>a==bR||ad6.contains a))&&(ae7.all (bR::ae5).contains))&&(aa0.all (fun a=>a==dq||ad7.contains a)))&&(aa0.all (fun a=>a==aN||ab7.contains a))))&&((((f9 fw 11 14 ad7)&&(aF 0x5c15048d381615909c ss em aa1 aa0))&&(aF 0x4801814845c62c714a512213096 sg io aa6 St))&&(aF 0x10528b5978a3 rl re ab3 aa8))))&&(((((((aF 0x8150409309651909c L3 em aa4 aa0)&&(aF 0x58148700a51909c lp eu aa4 aa1))&&(aF 0x280581487 o4 1235 aa4 aa1))&&(aF 0x1817847ca7d989c ig eu aa4 aa0))&&((((aF 0x7c01c4886 rn 1235 aa4 St)&&(aF 0x78018178488628778a it 1235 aa4 St))&&(aF 0x48018178451221381681829989c fz fk aa4 aa0))&&(aa4.all (fun a=>a==63||ab3.contains a))))&&((((ak1.all (63::[dv]).contains)&&(aa4.all (fun a=>a==dv||ac6.contains a)))&&([dv].all (dv::[]).contains))&&(aF 0x2805818821d27d42187d981a89c kz fy aa9 aa0)))&&((((aF 0x7808818027c4287593 eb eb aa5 aa4)&&(aF 0x718948a78b04d00f4d07d111f4a15a25a3 gv kf aa2 St))&&(aF 0x4cc58d5117d289381705811909d1de29f223 kz ib ab0 aa3))&&(aF 0x10008158650748a213 ug io ab0 St))))=true:=by decide +kernel
lemma c7:((((((((((aF 0x7c08017844c650748a512213216 gx io ab0 St)&&(aF 0x50058148408648750a lp 1235 ab0 aa1))&&(ab9.all (fun a=>aa5.contains a)))&&(ab3.all (fun a=>aa4.contains a)))&&((((aF xj ox gn X X)&&(aF 0x88180278478780800a01981a19c wv gn X X))&&(aF 0x47c780878a7d981a19c ya gn X X))&&(aF 0x7d989c rn eu aa1 aa1)))&&((((ae8.all (dt::ae6).contains)&&(ae6.all (bL::ah5).contains))&&(ah5.all (dn::[aN]).contains))&&(aa1.all (fun a=>a==aN||ab9.contains a))))&&((((aF 0x48058150479289381619829921c fz fk St aa0)&&(aF xj kz kc St St))&&(aF 0x7808818027c4287593 md jp X X))&&(aF 0x2801811c48867877ca5984994dc jw fa X X)))&&(((((((aF yl ua gj X X)&&(aF 0x2802011c35865074c988c80d7cf rk gj X X))&&(X.all (fun a=>a==4032||St.contains a)))&&([63,4032,du,dt,aN,dn,bL].all (4032::ag9).contains))&&((((X.all (fun a=>a==63||aa1.contains a))&&(ag9.all (63::ai1).contains))&&(X.all (fun a=>a==du||ab0.contains a)))&&(ai1.all (du::ae8).contains)))&&((((X.all (fun a=>a==dt||aa2.contains a))&&(X.all (fun a=>a==aN||aa5.contains a)))&&(ae6.all (aN::af3).contains))&&(X.all (fun a=>a==dn||aa9.contains a))))&&((((af3.all (dn::[bL]).contains)&&(X.all (fun a=>a==bL||aa4.contains a)))&&([bL].all (bL::[]).contains))&&(aF 0x3c03413824442462ca5525d685e8e2 pw eb X X))))&&(((((((aF o0 eo eo aa9 aa0)&&(aF 0x10528b59771d ft ix ab3 aa8))&&(aF o0 eo eo aa4 aa1))&&(ab8.all (fun a=>aa4.contains a)))&&((((aF 0x58148471361629919c vd em St aa0)&&(St.all (fun a=>a==dn||ac4.contains a)))&&(aF 0x2805817022465476c80ca5526546d8 zk eo ab2 St))&&(aF ro iz ek aa2 aa2)))&&((((aF 0x8408018c27c56cc68d74e6510d28d37d481755e mu iz ab2 aa2)&&(aF 0xc73ca84b04d0cf0507d111f0e1062063 ov kf ab2 St))&&(aF 0x5c17424445476c83ca65435649961a31c kr kc ab2 St))&&(aF 0x8c14448473ca0cb88d7d989c8dd po ka ab2 St)))&&((((aF 0x6401c47461472ca zj 1235 aa6 St)&&(aF 0x3c03414452465526d885e vx su ad3 aa8))&&(f9 vx 10 14 ad3))&&(f9 je 10 14 ac3))))&&(((((((aF 0x5c14c24835058d37d479581745935a31b39d021 iz mu ac3 ab9)&&(aF 0x8138d7928137d48558d7 mt mt ae4 ac3))&&(f9 mt 11 14 ae4))&&(f9 jf 9 14 aa8))&&((((f9 oa 11 14 ac8)&&(f9 fs 10 14 ad6))&&(aF 0x5cc8cd5128133978187d98dd51e51f3a3 lx ib aa6 aa3))&&(aF 0x2c78c944a14b18d78f31001115f1611a2063 jf kf aa6 St)))&&((((aF 0x4803014845c644714a512393096 nn io aa6 St)&&(aF 0x3c06c154440c70d54f5904527531555d671875c mm rt aa5 aa0))&&(aF 0x3c03414452465526d8 mf ix ad3 aa8))&&(aF 0x1c04c17c448778a79259389621851981c md ft ac2 ab1)))&&((((aF sq ml ev ac3 ac2)&&(aF 0xc02465526d8 lj ix aa8 aa8))&&(aF 0x1c02412c53463c744b6526d37576d8559 mf ix ac8 aa8))&&(aF yo lj ft ad6 ab1))))=true:=by decide +kernel
lemma e3:((((((((((aF yo lj ft X X)&&(aF 0x3c03414442462ca5525d66d875c mf ft X X))&&(aF 0x8c688878a2d27948d645e420322 gc fz X X))&&(aF 0x7465c844a14b70c58e11165e4e0362063 tf kg aa6 St))&&((((aF 0x5402410c45c62c714a 10488360 1235 aa6 St)&&(aF 0x4403814023c45c650758854a2d2593554256 15978240 jp X X))&&(aF 0x5c658850a15211409645e4203a2 oy fz X X))&&(aF 0x5005c10861472182d9 9439524 mg X X)))&&((((aF 0x5005c15440861470ca2182d925c uq fa X X)&&(aF 0x5005815440865470ca2180d925c 7341852 fa X X))&&(aF 0x5403c40c55c644a0cb58c3d151e3a20a3 15974460 pv X X))&&(aF 0x7808c18443064473ca3182d925c lw fa X X)))&&((((aF 0x8c178484584700a0cb0d919c25d 44023417449 rq X X)&&(aF 0x1001435865c954b40c44f29e5615e3 14913080 oi X X))&&(aF 0x7422c34446c83ca70e6541d5356057 fx pl X X))&&(aF 0x5005c148408614750a39845931c nn fa X X)))&&(((((((aF 0x5005c148408614750a2182d909c sg fa X X)&&(aF 0x5005c15440861470ca 11534380 1235 aa1 St))&&(aF 0x49e5615e3 10918505 oi X X))&&(aF 0x1442ca 2275 1235 St St))&&((((aF 0x5005c148454508654750a0cb2180d909c25d 11799405 yy aa1 St)&&(aF 0x4405c21432c53464c80491cb40c58e10f2911125541d5057 ko sc aa6 aa1))&&(aa6.all (fun a=>a==ed||ad6.contains a)))&&([63,4032,ea,du,ed,aN].all (ed::ah3).contains)))&&((((aa6.all (fun a=>a==4032||ac8.contains a))&&(ah3.all (4032::ai9).contains))&&(aa6.all (fun a=>a==63||aa8.contains a)))&&(ai9.all (63::aj4).contains)))&&((((aa6.all (fun a=>a==du||ac3.contains a))&&(aj4.all (du::[ea,aN]).contains))&&(aa6.all (fun a=>a==ea||ad3.contains a)))&&([ea,aN].all (ea::[aN]).contains))))&&(((((((aF 0x1c02412842460c76526d37163583d941c iy ft ad2 ab1)&&(aF 0x1c02412842460c76526d37166d8559 nt ft ad8 ab1))&&(aF 0xc010524628b3d23534176d871d iy ix ab3 aa8))&&(aF 0x1007066476c940c jm gj X X))&&((((aF zy jk gj X X)&&(aF zx ll gj X X))&&(aF 0xc02463d23534166d8 iy ft X X))&&(aF 0x2805812465470ca 6293016 1235 aa4 aa1)))&&((((aF 0x6401c4706 eu 1235 aa4 St)&&(aF 0x2413c42c744a45941c ve eu aa4 aa0))&&(aF 0xc02465526d8 nt ft X X))&&(aF 0x5004c15824848067c788878a69871a sw mx X X)))&&((((aF 0x5004c14848067c778a69869c pk fa X X)&&(aF 0x4804c1503606647689 ub 715 X X))&&(aF 0x2802011c35865074c970c68d64f gz gj X X))&&(aF sq ml ev X X))))&&(((((((aa4.all (fun a=>a==4032||ab8.contains a))&&([63,4032,ea,du,aN,bR].all (4032::ai4).contains))&&(ai4.all (63::af4).contains))&&(aa4.all (fun a=>a==du||ad8.contains a)))&&((((af4.all (du::ai0).contains)&&(aa4.all (fun a=>a==ea||ad2.contains a)))&&(ai0.all (ea::af8).contains))&&(aF 0x5c12c34445473ca58d ko ko ab2 St)))&&((((aF 0x28020158650740c38d 5326080 12483 St aa1)&&(aF 0x1c02014c650734c38d 1597824 12483 St aa1))&&(aF 0x50058154320628738c40d uf gj St St))&&(aF 0x1ca1cb08e0cf0501110a00e1362063 124830 nz St St)))&&((((aF 0x4013823c34442872ca88d80e84f8d05935d6 ke L0 St St)&&(aF 0x6c854a3cb74e5d06541d54d63577201e14e2363 ml ke ab2 St))&&(aF 0x3c06c18453466476c97cb60d7917927538558d7 gg yf aa5 St))&&(aF 0x8406c23c58c674844b7d2654357620323 od re ab6 aa8))))=true:=by decide +kernel
lemma d0:((((((((((aF 0x4c164459371651969c 374865920 em aa9 aa0)&&(aF 0x201284693716519 tw em ab0 aa0))&&(ad1.all (fun a=>aa9.contains a)))&&(ad1.all (fun a=>ab0.contains a)))&&((((aF 0x7c78c878a35345431675a61c kk gz ad3 ad1)&&(aF 0x7c08c17848c61477ca65275361635845931c oo ft ab5 ab1))&&(aF 0x14360664774944f lk gj X X))&&(aF 0x8c178475361645931c wi em aa3 aa0)))&&((((aF 0x3413c47c784a6dc xg eu aa3 aa1)&&(aF 0x4403413c48c67c784a7586dc vy fa aa3 aa1))&&(aa3.all (fun a=>a==dt||ab5.contains a)))&&(ai7.all (dt::ae7).contains)))&&((((aa3.all (fun a=>a==bR||ad3.contains a))&&(aa3.all (fun a=>a==dq||ab6.contains a)))&&(aa3.all (fun a=>a==aN||ad0.contains a)))&&(aF 0x10014340c44f71875b29e1df2e1263 fx gg aa3 aa3)))&&(((((((aF 0x701644413356 ph em aa1 aa0)&&(aF zw jl gj X X))&&(aF 0x1000421435864c85c954b40c34e44f2921d4 ko sc aa1 aa1))&&(aF 0xc01442462ca6d875c ti fa X X))&&((((aF 0x10004214440634844a5984da5dc 13312050 nd X X)&&(aF 0x2416c23c42c774844a45971a41c rp gn X X))&&(aF xn s2 fa X X))&&(aF 0x1c02412842460c74d855959c sh fa X X)))&&((((aF 0x1c02412c42460c714a4d85595dc s5 fa X X)&&(aF 0x4407411432c534664774964b40c70d10f291 ka sn X X))&&(aF 0x5402416c23c45c62c774844a59845971a41c yr mx X X))&&([63,4032,ea,aN,dq,bL,bR].all (4032::ag7).contains)))&&((((ag7.all (63::ah9).contains)&&(X.all (fun a=>a==ea||aa3.contains a)))&&(ah9.all (ea::ag0).contains))&&(X.all (fun a=>a==dq||ab2.contains a)))))&&(((((((ag0.all (dq::ah1).contains)&&(ah1.all (bL::af8).contains))&&(X.all (fun a=>a==bR||aa6.contains a)))&&(af8.all (bR::[aN]).contains))&&((((aF 0x4804c15436066476c9 jn gj X X)&&(aF 0x1430045c948a54b44f310 ur L5 ab0 St))&&(aF 0x74c60d710651652753716617 jz jz ab0 aa0))&&(aF 0x1001435865c948a54b40c44f71875b 971477049 yp ab0 St)))&&((((aF 0x2801812c35864875c940c40d44f pm gj X X)&&(aF 0x3413024441882ca4945d661a75c zh kc St St))&&(aF 0x4614710a00b4cc5cd590491652753716617 td uz aa1 St))&&(aF 0x1405cc4cd590452758 tf pg aa0 aa0)))&&((((aF 0x4013c47136d629925c ts em St aa0)&&(aF 0x8910a0cb50f59055169b69d tr rp aa1 St))&&(aF 0x4608810a0cb34c3d165e6a07226e3 503439390 kg aa1 St))&&(aF 0x7415c214344470d58e44f61349401531661a75b td pd aa6 aa1))))&&(((((((aF 0x314400530944a3cb48f5d0551 ur L5 aa3 St)&&(aF 0x40630944a3cb58c48f5d055171871b75c 971476992 tc aa3 St))&&(aF 0x5c14c24841475c800a45935a31c 9318435 gn X X))&&(aF xl rr gn X X))&&(((([63,ea,du,ed,aN,dq,bR].all (ea::ag8).contains)&&(ag8.all (bR::ai5).contains))&&(ai5.all (dq::aj0).contains))&&(aj0.all (aN::aj9).contains)))&&((((X.all (fun a=>a==ed||aa0.contains a))&&(aj9.all (ed::[63,du]).contains))&&([63,du].all (63::[du]).contains))&&(aF 0x1c01812c34c64875c934c44f ny gj X X)))&&((((aF 0x1442ca5d675c ix ft X X)&&(aF 0x3c04013024442462872482ca5525935545d6 15179328 jp X X))&&(aF 0x49e5a25e3 nq pv X X))&&(aF 0x3c024154354540628758910b40d48f491 6657625 sn X X))))=true:=by decide +kernel
lemma e7:((((((((((aF 0x2460c76c83ca0d205365435625801925a31c3de11f320422 zm ev X X)&&(aF 0x4805c15032c7209 9701696 715 X X))&&(aF 0x5005c13864472182d9 9586944 mg X X))&&(aF 0x4801815c62c7598299 rz mg X X))&&((((aF 0x5c658850a2d245e4203a2 um fz X X)&&(aF 0x50058148408648750a21851909c ug fa X X))&&(aF 0x28058140248730831851939a41c 5592405 mx X X))&&(aF 0x2801822c370660874940c40e44f 822287424 54093 X X)))&&((((aF 0x4402c440639821c09d 220533 vb X X)&&(aF 0x1000420c55864c848a54b40c34e3d11d4257 xu s3 X X))&&(aF 0x280581702487608519 nv mx X X))&&(aF sp kb eo X X)))&&((((aF 0x2c08c14442468473ca25879931c lw fa aa6 aa1)&&(aF 0x2805817021444876082c06545c1742 664537575 eo aa6 aa1))&&(aF 0x2415433c45452c75c944a54b18d48f310011213515396097 sc ko aa6 St))&&(f9 je 10 14 ae1)))&&(((((((aF 0x5004c15436866476c9 238551040 715 X X)&&(aF 0x3414023c33531143d571a jm tz ab7 ab7))&&(aF 0x14704810a75365471645935a41c jk gz ab7 ad1))&&(aF 0x4c15c254315475a jl tz ab7 ab7))&&((((aF 0x4c15c25433534543d575a mo tz ab7 ab7)&&(aF 0x4c13427c448730878a51939a81c xx gn X X))&&(aF 0x3c03814026cc68d70e0d241311455e11f5a0 477216796 xw aa0 aa3))&&(aF 0x5004c15825436866477086c938c40e 511303680 62415 aa0 St)))&&((((ab1.all (fun a=>a==bR||(B 1007).contains a))&&(aF 0x4c15c25041545d665f7606a2 tk km ac0 ac6))&&(aF 0x4c15c250435345439665f7606a2 nr km ac0 ac6))&&(aF 0x4405c174214338650768874940c58d70e10f 886259764 62415 aa9 St)))&&((((aF 0x10014370664768874940c44f 906190902 62415 aa0 St)&&(ac0.all (fun a=>aa9.contains a)))&&(ac0.all (fun a=>aa0.contains a)))&&(aF 0x4403414023c37466477086c95cc4cd58e54f152114 mm o5 aa0 St))))&&(((((((aF 0x7c08c17833464473094cc5cd48f wh gj aa3 St)&&(aF 0x3413824445d67d981a8dc ip fj aa3 aa1))&&(aF 0x6cc68d74e6513d275365469755e65f6a0763 tg lx aa0 aa3))&&(aF 0x3413824445d675c nr fj ad6 ab1))&&((((aF zy jk gj aa0 St)&&(aF 0x38c512698 920346624 jz aa0 aa0))&&(ag1.all (bL::aj7).contains))&&(aj7.all (dn::af8).contains)))&&((((aF 0x1c020228334638840904c10f 91542 54093 X X)&&(aF 0x2802022c370668874940c44f 872631552 54093 X X))&&(aF 0x6403411c47464472ca68c38d210 637692288 79059 X X))&&(aF 0x5c17424445476c83ca0cb58d70e519 1022607420 o8 X X)))&&((((aF 0x6cc68d70e6510d209311405755e11f5a00a3 511180830 lx aa0 aa3)&&(aF 0x4403413c37466476c95cc4cd54f mo gj aa0 St))&&(ae6.all (dn::aj1).contains))&&(aj1.all (bL::[aN]).contains))))&&(((((((aF 0x5c17422c344458d70e28f6541d521b uy ga aa9 aa0)&&(f9 uy 11 14 ad1))&&(aF 0x4c15c25041545d67d98da81c rd fj ac2 ab1))&&(aF 0x4c15825047d989a81c km fj ac2 ab1))&&((((aF 0x1405c144445259341609851939c oy fk aa9 aa0)&&(aF 0x1404523534168d87d989c lv fk aa7 aa0))&&(aF 0x4c15c25043534543967d98da81c ip fj ac2 ab1))&&(ac2.all (fun a=>aa9.contains a))))&&((((ac2.all (fun a=>aa7.contains a))&&(f9 js 10 14 ac2))&&(aF 0x70858910b60e48f1900116a05217220a3 nv nz aa4 St))&&(aF 0x644093696 369098774 em aa4 aa0)))&&((((ab1.all (fun a=>aa4.contains a))&&(aF o0 eo eo ac5 ab1))&&(f9 eo 10 14 ac5))&&(f9 uy 11 14 ac4))))=true:=by decide +kernel
lemma d5:((((((((((f9 fs 10 14 ac0)&&(aF 0x5c18c22c344458d88e28f7d41d57d981a21b89c8dd 57996438966 ga aa9 aa0))&&(f9 vf 13 14 aa9))&&(aF xj ox gn ac4 ac4))&&((((aF 0x280881402787308360 iq ju ab5 ac4)&&(aF 0x2c71888d379489645931a41c gc gz ac9 ad1))&&(aF 0x7c03421c588610740828b3208a3 iq wd ad5 aa8))&&(aF 0x1c018128510b7de8a3 ir jg ab8 aa8)))&&((((aF 0x1c01822842c534c34e7d27948968d7 54761045184 s4 ac1 ac5)&&(aF 0x7808c17c42c72ca mz 1235 St St))&&(aF 0x8c178414700a2d919c jh eu St aa0))&&(St.all (fun a=>a==dt||ac1.contains a))))&&(((([dt,aN,bL].all (dt::aj1).contains)&&(aF 0x1c01812842c534c7de ej ej aa1 St))&&(ad4.all (fun a=>aa1.contains a)))&&(ac1.all (fun a=>St.contains a))))&&(((((((aF 0x1813027843487ca810 iq ju X X)&&(aF 0x7808c17c42c72ca31845935c rh fa X X))&&(aF 0x7c08c17848c61477ca35845931c lz fa X X))&&(aF 0x280881787 it 1235 aa2 St))&&((((aF 0x1c41472ca01919c 2275 eu aa2 aa0)&&(aF 0x1817847ca7d989c ig eu aa2 aa1))&&(aF 0x1817847ca2d98dc mz eu aa2 aa1))&&(aF 0x4408c12c330678730940c88d28f gc gj aa2 St)))&&((((aa2.all (fun a=>a==4032||ac1.contains a))&&([63,4032,ea,dv].all (4032::aj8).contains))&&(aj8.all (63::[ea,dv]).contains))&&([ea,dv].all (dv::[ea]).contains)))&&((((aa2.all (fun a=>a==ea||ab5.contains a))&&([ea].all (ea::[]).contains))&&(aF xq gh ej aa4 aa2))&&(aF 0x8402415433c480c20d50f39079219379581689829981b39c ou rt aa4 aa0))))&&(((((((aF 0x30818948a00b40e48f5901113601e14e2063 5059795 nz aa2 St)&&(aF 0x5c144435649931c zz em aa2 aa0))&&(aF 0x2c05c11444872ca te 1235 aa2 St))&&(aF 0x4803014845c644714a ue 1235 aa2 aa1))&&((((aF 0x2805811d21981d9 4981952 jo aa2 aa0)&&(aF 0x2805812d25d31982d9 rz jo aa2 aa0))&&(aF 0x4405c12c330648730934c4cd48f ny gj aa2 St))&&(aF 0x4801814845c62c714a4d82d95dc kq fa aa2 aa1)))&&((((aF 0x4405c12c330648730944b40c58d28f111 nq sn aa2 St)&&(aF ta th mj aa4 aa2))&&(aF 0x7c400778a7d989c kn eu aa4 aa0))&&(aF 0x60c74d7106515d3 jz jz aa3 aa0)))&&((((aF 0x88c58d1117d205781851939c09d wr jz aa4 aa3)&&(aF 0x7c088178404610700a34c40c iq iq ad2 ab5))&&(aF 0x8402413c480c20d39079219381689829939c wn pg aa4 aa0))&&(aF 0x48058154328740d tj gj X X))))&&(((((((aF 0x2412840c73d941c 99864 eu aa3 aa0)&&(aF 0x2413c419331629941c 104000 em aa4 aa0))&&(aF 0x8168250400760848a51971a59c tu gn X X))&&(aF 0x10088680878a718 22900899861 nd X X))&&((((aF 0x31839a41c 22554169365 wt aa3 aa0)&&(aF 0x2804012463c70ca 99864 1235 aa4 aa1))&&(aF 0x2413c421339629941c 116480 em aa4 aa0))&&(aF 0x3c024154340628758938c20d50f uf gj aa4 St)))&&((((aF 0x40688910a10b34c7cf0501d139881b09c21d 23622411670 tc aa4 St)&&(aF 0x58640810a10b4cc34e0501d151e3600a2063 5858710 kg aa4 St))&&(aF 0x8408818027c42462875525930de wl eb aa4 aa5))&&(aF 0x3c02415433464c9 2663040 715 X X)))&&((((aF 0x2802414063c7598559 tm mg X X)&&(aF xo ow fa X X))&&(ad2.all (fun a=>aa4.contains a)))&&(ad2.all (fun a=>aa3.contains a)))))=true:=by decide +kernel
lemma d8:((((((((((aF 0x606647688 pk gx ab4 ab4)&&(aF 0x60164431335649931c uh em ab0 aa0))&&(aF 0x5004c168664738c 102260736 12483 ab0 aa1))&&(aF 0x5406c18444c66477ca 10907811840 1235 aa5 St))&&((((aF 0x5406c13c451269339669835c ty fk aa5 aa0)&&(aF 0x480601512693698 ub jo aa5 aa0))&&(aF 0x78088180284340d59319829921a25b11f wm xd ad8 ab4))&&(aF 0x1813024833484c950f o5 o5 aa5 St)))&&((((aF 0x1000420c540c34e3d12921d4196257 112347 s4 ab9 ac5)&&(aF 0x5402410c45862870ca5122130962180d925c xt ft ab9 ab1))&&(aF 0x2c05c14442465473ca55235625855931c pn ft ab5 ab1))&&(aF 0x4c650758948b04c08d10f011512213295217 jp pn ab9 ab5)))&&((((aF 0x1810d22531981d9 715 jo aa5 aa0)&&(aF 0x7808818028437c428740d593 sv 8255455 ac6 ab9))&&(aF 0xc010524628b85e8a3 27917289114 jg ab3 aa8))&&(aF 0x10528b8a3 ir jg ab3 aa8)))&&(((((((aF 0xc010524628b3d2353417 s6 kq ab3 aa8)&&(aF 0x4403013c48c678784a rb 1235 aa3 aa1))&&(aF 0x4403013c45c648754a 10915840 1235 aa3 aa1))&&(aF 0x8cc88d84f7d17d241385589715e11f0e1063 po vw ae2 ab6))&&((((aF 0x2413c484518d00f31079129f021322323 rj po ab3 ae2)&&(ab3.all (fun a=>aa1.contains a)))&&(aF 0x2c71885d349445931a41c pm gz ac7 ad1))&&(aF 0x2c71882ca5d34945d645931a35c ny gz ac7 ad1)))&&((((aF 0x280581487 o4 1235 aa2 St)&&(aF 0x280581487 io io aa2 St))&&(aF 0x8150400748a1595dc tb eu aa6 aa0))&&(aF 0x8c174278760800b 35987128353 2470 aa8 aa8)))&&((((aF 0x30248545405835a4dd11e4205a3 13578291 we ac7 aa8)&&(ac7.all (fun a=>aa2.contains a)))&&(aF ta th mj ab8 ac7))&&(aF 0x480181512213598299 5506368 jo aa4 aa0))))&&(((((((aF 0x780181852253898299 26843547200 jo aa4 aa0)&&(aF 0x2418447ca7d989c ri eu aa4 aa0))&&(aF 0x54024184451221381681829989c 30072112896 fk aa4 aa0))&&(aF 0x3c024154340628758940d48f tj gj aa4 St))&&((((ah2.all (4032::ag2).contains)&&(ag2.all (63::ah6).contains))&&(ah6.all (dv::aj3).contains))&&(aj3.all (du::[ea]).contains)))&&((((f9 fm 12 14 ad2)&&(f9 wm 11 14 ad8))&&(f9 sv 11 14 ac6))&&(f9 gh 10 14 ab3)))&&((((f9 th 10 14 ab8)&&(f9 eo 10 14 ab1))&&(f9 fm 12 14 aa4))&&(aF 0x2c05c17424442465476c83ca55265435625855925a31c kb eo ab5 ab1))))&&(((((((f9 kb 10 14 ab5)&&(f9 mj 10 14 ac7))&&(aF 0x7c08c17858c67877cb4cc5cd491 my jf ac9 aa8))&&(f9 my 9 14 ac9))&&((((aF 0x1001058867c778b58c4cd49129e8a3 gv jf ad4 aa8)&&(f9 gv 9 14 ad4))&&(aF 0x2c75c88c944b19349479531729959a89b41d45f1a0461363 kh sr ac1 ab4))&&(f9 kh 10 14 ac1)))&&((((f9 pa 10 14 ae0)&&(aF 0x7808c15d3318459 wj jo aa3 aa0))&&(aF 0x30248478504c34e4d07d17927d45d68d7 37590282275 s4 ab5 ac5))&&(aF 0x4c13421c37c448730818978a58d40e78f8905d34542d58d6 kh L0 aa2 St)))&&((((ab5.all (fun a=>aa2.contains a))&&(ab5.all (fun a=>aa3.contains a)))&&(aF 0x7803017848c644714a os 1235 aa2 aa1))&&(aF 0x5c144459341649931c 13045760 em aa2 aa0))))=true:=by decide +kernel
lemma e9:((((((((((aF 0x1c04c17c448778a mb 1235 aa2 St)&&(aF 0x8c144489341679931c 52613550080 em aa2 aa0))&&(aF 0x4801817844c67ca5987d989c jw fa aa2 aa1))&&(aF 0x718948a78b04d00f4d07d115f7a15e2 my kf aa2 St))&&((((aF 0x30600748a78b34c04d4d07d14d811959c89d7de15f5e2 54774411315 lu aa2 St)&&(f9 fo 11 14 aa2))&&(aF 0x3c03414442462ca sy 1235 aa3 aa1))&&(aF 0x3413c47c784a7d925c oz eu aa3 aa1)))&&((((aF 0x8c17c42c72ca45935c oq eu aa3 aa0)&&(aF 0x3414442ca75c tp eu aa3 aa1))&&(aF 0x5c148475361645931c tq em aa3 aa0))&&(aF 0x1c02412c43463c744a6526d37567de85f8e2 45801974400 gv aa3 St)))&&((((aF sp kb eo aa3 aa1)&&(aF 0x7808c17c42c72ca5d35d631845935c ly ft ad0 ab1))&&([dt,aN,dq].all (dt::ae5).contains))&&(ae5.all (aN::[dq]).contains)))&&((((((([dq].all (dq::[]).contains)&&(f9 vv 12 14 aa3))&&(aF 0x2415433c45452c75c944a54b18d48f31001121351539609751921b19c09d 12516335 eg X X))&&(aF 0x4cc58d51165271369705811909d1de29f223 kc ib ab0 aa3))&&((((aF 0x8138d693654716757 fg fg ab0 aa0)&&(aF 0x4c4cd65111259371709851969d01e11f0a3 fy ib aa5 aa3))&&(aF 0x1008867c7718 rm mg X X))&&(aF 0x5004c18067c7698 6544687104 mg X X)))&&((((aF 0x1008867c778a718 nj fa X X)&&(aF 0x1008867c780878a718 wq mx X X))&&(aF 0xc01442462ca5525d66d875c85e8e2 vs gi X X))&&(aF 0x1400810c45c650754a2d2213256 uq io ab0 St)))&&((((aF 0x2c02011c58cc80d7d17d239381781851939d 40812308864 ks ab0 aa0)&&(aF 0x5004c14848067c778a2187d981c gx fa X X))&&(aF 0x1c04c164429259371621851969c gz fk aa9 aa0))&&(ac4.all (fun a=>St.contains a)))))&&(((((((aF 0x1c04c17c448778a21851981c gx fa aa5 aa1)&&(aF 0x48758850a19379989a81c fz gz ab8 ad1))&&(aF 0x6406017024c64875882947de8a0 20724843712 xy ac1 ab4))&&(ah5.all (aN::[dn]).contains))&&((((aF se ke ev ab0 St)&&(aF 0x7808c17c52c75d331845935d 37590284515 su ad9 aa8))&&(aF 0x8408817843d241331625829919c 26843649600 fk St aa0))&&(aF 0x8867c78c978a84b40c44f lr lr aa7 St)))&&((((aF 0x7d981a89c8dd js fg aa7 aa0)&&(aF 0x3c024284454530630878a48b38c8105115128d6 vu s3 X X))&&(aF 0xc02463d235341685e ov gv St St))&&(aF 0x1cb80e84f8907d1363 32212379520 nz St St)))&&((((aF 0x1000c48867c780884a85e262 32212256670 ju X X)&&(aF 0x1430047c78088c978a44f3102e11a2 41876093415 nh aa7 St))&&(aF 0x1401448c67c778a ku 1235 aa7 St))&&(aF 0x1000c48867c784a 27917287450 1235 aa7 St))))&&(((((((aF 0x2c02411c48c68477ca ra 1235 aa7 St)&&(aF 0x8c178414700a2d919c jh eu aa7 aa1))&&(aF 0x2412c43c744a8598dc oj eu aa7 aa0))&&(aF 0x4403013c48c678784a rb 1235 aa7 St))&&((((aF 0x88178478700a01919c it eu aa7 aa1)&&(aF 0x3414442ca7d98dc oq eu aa7 aa0))&&(aF 0x3414445d67d98dc 36516274176 em aa7 aa0))&&(aF 0x2c01812844523134168d879989c gc fk aa7 aa0)))&&((((aF 0x7808c18027c42c72ca5d35d615f8e2 41886157287 eb aa7 aa1)&&(aF 0x7808c18027c42c72ca5d35d631845939a35c ol eo aa7 aa1))&&(aF 0x7c08817848458867877ca0cb34c40d3d1263 gh ej aa1 St))&&(aF 0x7808818437c428740d gh gh aa7 aa1)))&&((((aF se ke ev X X)&&(aa7.all (fun a=>a==dt||ac9.contains a)))&&([dt,aN,dn,dq,bL,bR].all (dt::ai3).contains))&&(aa7.all (fun a=>a==bL||ac6.contains a)))))=true:=by decide +kernel
lemma e8:((((((((((ai3.all (bL::af5).contains)&&(aa7.all (fun a=>a==dn||ac2.contains a)))&&(aa7.all (fun a=>a==bR||ae4.contains a)))&&(aa7.all (fun a=>a==dq||ae2.contains a)))&&((((aa7.all (fun a=>a==aN||ad9.contains a))&&(f9 ex 13 14 aa7))&&(aF 0x1c02412c42460c714a6526d37567de85f8e2 oe gv aa1 St))&&(aF 0x88178484578700a0cb40d3103d101919c25d rj ka aa1 St)))&&((((aF 0x1445d675c8e2 rc ek aa1 aa1)&&(aF 0x2c01821c574660864b1d265405745e320363 587348195 re ad5 aa8))&&(aF 0x5c64874c82d25d32d415e01f060 kq gx ac1 ab4))&&(aF 0x1c01812c5652613757 ix ix ac8 aa8)))&&((((aF 0x4c14843533161d919c 798912 em St aa0)&&(aF 0x5c148414700a2d919c te eu St aa0))&&([dt,aN,bR].all (bR::[dt,aN]).contains))&&([dt,aN].all (dt::[aN]).contains)))&&(((((((aF 0x7808c17c52c760c74d6515d3 38177487040 jd St St)&&(aF uv oc ms aa1 St))&&(aF 0x58150489381651909c 21480079380 em aa1 aa0))&&(aF 0x14710a00b5cd59049149959c31d 13045809 lh aa1 St))&&((((aF 0x1812842c500730d49959c5dd nq ka aa1 St)&&(aF 0x20638c698 906194304 va St St))&&(aF 0x1812022842c500730d79981a89c8dd 56908537205 o8 aa1 St))&&(aF 0x8600710a14b38c38d81879989c8dd51e49f5a25e3 ob lu aa1 St)))&&((((aF 0x1812842c500749959c5dd 12848241 rq X X)&&(aF 0x1000811435865075c9 uo 715 X X))&&(aF 0x5002015c62c7598299 13634816 mg X X))&&(f9 oa 11 14 St)))&&((((f9 fw 11 14 aa0)&&(aF 0x7808c18027c42c72ca5d35d6 41886157248 jp X X))&&(aF 0x5402418444c67ca5122138168187d989c 32220120960 ft X X))&&(aF 0x3c04013024442462872482ca8528937948d6 vj jp X X))))&&(((((((aF 0x6013027846066473487ca1527534548d6 oo jp X X)&&(aF 0x1c04c13427c448730878a2d25d34548d6 ly jp X X))&&(aF 0x3c08453460497cb791 46171074603 oi X X))&&(aF 0x3c02418453467cb791 11811205835 sn X X))&&((((aF 0x1442ca8e2 jg ir X X)&&(aF 0xc01442462ca85e8e2 vz ir X X))&&(aF 0x1c02412c43463c744a7de85f8e2 45097331328 ir X X))&&(aF 0x1001438867c78c940c44f lv gj X X)))&&((((aF xq gh ej X X)&&(aF 0x8406c23c40c58c674844a0cb88c70e3d17d2654356057 63250341946 s3 X X))&&(aF 0xc05526d885e 32723435550 ek X X))&&(aF 0x1c01812842c534c7de ej ej aa5 aa2)))&&((((aF 0x1001438867c78c984b40c44f29e 62277267130 py X X)&&([63,4032,dv,dt,aN,dq,bL,bR].all (dt::af6).contains))&&(af6.all (bL::ag3).contains))&&(ag3.all (bR::ah4).contains))))&&(((((((ah4.all (dq::ai6).contains)&&(ai6.all (aN::aj2).contains))&&(aj2.all (4032::ak1).contains))&&(X.all (fun a=>a==dv||aa7.contains a)))&&((((aF 0x34804964a7cb30e00f6107917941557568d7620121722723 pt ke aa5 St)&&(aF 0x7803016024847d23536543568d845975a5dc ib fy aa6 aa0))&&(aF 0x4803014845c644714a ue 1235 aa6 St))&&(aF 0x815040930961595dc xr em aa6 aa0)))&&((((aF 0x7c40938161598dc 40802189350 em aa6 aa0)&&(aF 0x1c01822842c534c34e7d27948968d765e620722763 lu ob aa3 aa3))&&(aF 0x8c62c75c844a7928d379431689845931a41c7de2df8e0362 kh ev X X))&&(aF 0x7c08827844c658848a1d21d44d635841a31c65e320362 20724921536 ni X X)))&&((((aF uv oc ms aa3 aa3)&&(aF 0x81693654716 fj fj ad8 ab1))&&(aF 0x48058150579289381719829921d11f0a3 rl rg ad1 aa8))&&(aF 0x7808827c460670864a7927d405631841a35c0604e2 20724920339 ni ab3 ad1))))=true:=by decide +kernel
lemma f0:((((((((((aF 0x7c40938167d989c 23622320150 em aa4 aa0)&&(aF 0x8c614774844a7d205365435689811971a41c01f8a0322 pt ev X X))&&([63,ea,du,ed,dv,aN,bR].all (63::ag4).contains))&&(aa4.all (fun a=>a==ed||ab1.contains a)))&&((((ag4.all (ed::ah7).contains)&&(ah7.all (dv::af4).contains))&&(aF 0x5c174244458d70e654 fg fg aa9 aa0))&&(aF 0x8c15c244488d58e8137d981a89c8dd js fg aa9 ab0)))&&((((aF xk kk gj X X)&&(aF 0x8138250400730848a51941a59c L4 gn X X))&&(aF xm mw gj X X))&&(aF ro iz ek X X)))&&((((aF 0x1445d675c8e2 rc ek X X)&&(aF 0x3427c400730878a7d941a89c 20401172499 gn X X))&&(aF 0x5c144435651939c 10117120 em aa9 aa0))&&(aF 0x4c16445d375651969c 647495680 em aa9 aa0)))&&(((((((aF 0x5c11445d651909c xr em aa9 aa0)&&(aF 0x5c174214448760800a6545d675c 664535079 kc aa2 St))&&(aF 0x60630800a48b68c09051165e3600624e3 119304199 kg aa2 St))&&(aF yn tn gj X X))&&(((([dt,aN,dn,bR].all (bR::aj5).contains)&&(aj5.all (dt::ah5).contains))&&(aF 0x7808c18027c560c74d68e6515d3 je fs X X))&&([63,ea,du,ed,dv,dt,aN,dn,bL,bR].all (ed::af0).contains)))&&((((af0.all (ea::af2).contains)&&(af2.all (63::af7).contains))&&(af7.all (dv::ag6).contains))&&(ag6.all (du::ai2).contains)))&&((((ai2.all (dt::ag1).contains)&&(ag1.all (dn::ah1).contains))&&(aF 0x2460c76c83ca6cc08d68e6900d205365409625801925a6dc3de11f6e0262 520222687 wp ab2 St))&&(aF 0x2802411c35865474c970c6cd64f 443025024 gj X X))))&&(((((((aF 0x6c65473ca0cb70c58d11165205769851921b39c09d 511305630 yi aa9 aa0)&&(aF 0x1c04c164429259371619829919c jy fk aa2 aa0))&&(aF 0x60630848a00b70c40e59011165e3604e2063 pg kg aa2 St))&&(aF 0x30800a48b0905111de3600624e3 1864135 kg aa2 St))&&((((aF o0 eo eo aa2 St)&&(aF 0x4c15c24847c78c878a35345431675a61c ib kc aa7 St))&&(aF 0x8c68887ca78b5cc58e4d049149e4e03625e3 54774411264 kg aa7 St))&&(aF 0x8c688878a7cb74c70e61065165e620762363 55616679936 kg aa7 St)))&&((((aF 0x4c15824847c788878a71a61c 20724842496 gn X X)&&(aF 0x4cc04d05065151209339669739811905c05d51e01f0a23a3 391999511 vo aa2 aa7))&&(aF 0x78088180284328740d593 ou o5 St St))&&(aF 0x4c634804964a1cb58c40e10f7106515521140d56d60570de6e00216224e3 ij vh aa5 St)))&&((((aF 0x2483533d44166da kt gz ab6 ad1)&&(aF 0x4804c1543 tx gj X X))&&(aF xp kt gj aa3 St))&&(aF 0x2412846d37163d941c ts em aa3 aa0))))&&(((((((aF 0x3c05440c530648a3cb40c5905513584dc05d 7188507 vb X X)&&([dt,aN,dq,bL].all (dt::ah0).contains))&&(aa3.all (fun a=>a==bL||ad2.contains a)))&&(aF 0x6066476c9 ln gj X X))&&((((aF 0x5004c15436866476c938c ty gj X X)&&(aF 0x2412022840c73d939a41c 116508 gn X X))&&(aF 0x816825040c76c854a51971a59c tr gn X X))&&(aF 0xc0246552 xt jp X X)))&&(((([63,4032,ea,du,ed,dt,aN,dn,dq,bL].all (4032::ae9).contains)&&(ae9.all (bL::af1).contains))&&(af1.all (ed::af9).contains))&&(af9.all (63::ag5).contains)))&&((((ag5.all (du::ah8).contains)&&(ah8.all (ea::ai8).contains))&&(ai8.all (dt::aj6).contains))&&(aj6.all (dn::ae5).contains))))=true:=by decide +kernel
lemma q0:(((((((Z 1235 1169 66 255 0 0 4 Wv)&&(Z gx 3222536320 4295491904 jb 2080 2210 7 Ww))&&(Z em 33554448 273154050 255 0 0 4 Wx))&&(Z fj 34603024 zq lq 32 34 7 Wy))&&((((Z fk 33816593 289931266 jb 32 33 6 Wz)&&(Z eu ul zt 255 0 0 4 Xa))&&(Z fz 1075053568 21479031104 jb 0 0 5 Xb))&&(Z ft 33817745 zr fh gl 0x8a38e1 8 Uy)))&&((((Z ol 3222669440 38663647552 di gk 0x218a2 10 Uz)&&(Z 12483 129 12354 255 0 0 4 Va))&&(Z jo 33816577 17301506 511 0 0 4 Vb))&&(Z s4 1441841 12668932 fh gl 0x8e38e3 8 Vc)))&&((((Z sr 10774120576 39401816832 di ey 0x238628a5 10 Vd)&&(Z jg ye 34359738434 lq 32 34 7 Ve))&&(Z io 263313 4718658 jb 32 33 6 Vf))&&(Z eu ul zt 255 0 0 3 Vg)))=true:=by decide +kernel
lemma q1:(((((((Z lh uk 805380096 jb 32 33 5 Vh)&&(Z mg 33554561 16777282 511 0 0 3 Vi))&&(Z jf 3221358753 34359750722 el ei 0x249258e49248a1 9 Vj))&&(Z mu 10774118440 39401816070 di gk 0x228a2 10 Vk))&&((((Z L5 166968 66048 16383 0 0 5 Vl)&&(Z 241338 167096 74242 iw gl 0x8228a1 7 Vm))&&(Z ko 2264248 13181442 di ew 0x8a28a2864 9 Vn))&&(Z kf 10737585280 51539681792 el ei 0x228638e38e38e1 8 Vo)))&&((((Z 715 137 578 511 0 0 3 Vp)&&(Z rq 33557680 805306370 lq 32 32 4 Vq))&&(Z ka uj 805380098 el 2080 2209 7 Vr))&&(Z wc 8590100520 34359738880 4095 32 32 5 Vs)))&&((((Z gv 3221488785 17184587842 el fd 0x8638e38e38e1 8 Vt)&&(Z oa 10739682488 51552788994 dr o3 0x228a29269668e2921 11 Vu))&&(Z fy ui tv el 32 32 8 Vv))&&(Z fy ui tv el 32 32 8 Vw)))=true:=by decide +kernel
lemma q2:(((((((Z fy ui tv el gl 0x8638e1 8 Gb)&&(Z ks 33947681 562573314 el ew 0x8618e38e3 8 Gc))&&(Z rt 35946521 424226818 di ey 0x228a28a2 9 Gd))&&(Z fw mh li dr gy 0x8628a29249a69a2 11 Ge))&&((((Z ek ik gr di 32 33 9 Gf)&&(Z 2470 2208 262 511 0 0 3 Gg))&&(Z rg 3255042081 34922299394 fh ey 0x238e48e3 8 Gh))&&(Z ek ik gr di 32 32 9 Gi)))&&((((Z px 10740727808 38663643136 fh 2080 2275 8 Gj)&&(Z ek ik gr di 32 32 9 Gk))&&(Z ek ik gr di 32 32 9 Gl))&&(Z ek ik gr di 32 32 9 Gm)))&&((((Z ek ik gr di 32 32 9 Gn)&&(Z 79059 1169 77890 jb 0 0 4 Go))&&(Z kc 34604176 340263174 el gl 0x8a28a3 7 Gp))&&(Z ji sk 21479555078 fh gk xv 7 Gq)))=true:=by decide +kernel
lemma q3:(((((((Z ek ik gr di et 0x218638e3924 9 Gr)&&(Z ek ik gr di ei 0x229248e4924923 9 Gs))&&(Z fa 33555601 285212738 jb 0 0 5 Gt))&&(Z ft 33817745 zr fh gl 0x861861 7 Gu))&&((((Z yf 2525353 8925762 di ew 0x8a28e28a1 9 Gv)&&(Z fx rx o7 di 32 33 9 Gw))&&(Z kq 264353 8912962 jb 0 0 6 Gx))&&(Z ix 33818785 562561090 fh gk 0x21863 8 Gy)))&&((((Z fx rx o7 di 32 32 9 Gz)&&(Z fx rx o7 di ey 0x228a1921 9 Ha))&&(Z fx rx o7 di ew 0x923924862 9 Hb))&&(Z b5 fv gp dp gl 0x964925 14 Hc)))&&((((Z vt 10770974888 39392903942 di 32 32 10 Hd)&&(Z gn ul 335544582 jb 32 33 5 He))&&(Z nd 1041 zp lq 0 0 4 Hf))&&(Z zd 3571753 763383812 ee gk 0x238a2 8 Hg)))=true:=by decide +kernel
lemma q4:(((((((Z o5 3440777 553798 di ew 0x8a29228a2 9 Hh)&&(Z fw mh li dr ei 0x268a18a69658a4 11 Hi))&&(Z vc 33554448 273227778 4095 32 32 5 Hj))&&(Z yv 1182720 885080320 iw 32 32 7 Hk))&&((((Z je yc wf eh ey 0x229648a2 10 Hl)&&(Z fw mh li dr 32 32 11 Hm))&&(Z je yc wf eh ey 0x248a28e3 10 Hn))&&(Z fw mh li dr 32 32 11 Ho)))&&((((Z pa 36077609 696791042 ee et 0x239658e3861 10 Hp)&&(Z fw mh li dr 32 32 11 Hq))&&(Z nd 1041 zp lq 0 0 3 Hr))&&(Z mx 33555601 352321862 el 2080 2208 6 Hs)))&&((((Z fw mh li dr ei 0x249a49248628a2 11 Ht)&&(Z eb ie gu ee 32 33 9 Hu))&&(Z re 1075054625 38663094596 fh gk 0x218e3 8 Hv))&&(Z eb ie gu ee 32 32 9 Hw)))=true:=by decide +kernel
lemma q5:(((((((Z eb ie gu ee fd 0x8a4924924921 9 Hx)&&(Z eb ie gu ee 32 32 9 Hy))&&(Z eb ie gu ee 32 32 9 Hz))&&(Z eb ie gu ee et 0x249238a2860 9 Ia))&&((((Z ir sl 17179869250 lq 0 0 5 Ib)&&(Z ju sl wy fh gl 0x861860 6 Ic))&&(Z eb ie gu ee et 0x24924922921 9 Id))&&(Z eb ie gu ee ey 0x208628a2 9 Ie)))&&((((Z eb ie gu ee s8 0x8e49248e38e38a1863 9 If)&&(Z eo lf lm di 32 32 9 Ig))&&(Z eo lf lm di 32 32 9 Ih))&&(Z eo lf lm di fd 0x8629249238e3 9 Ii)))&&((((Z eo lf lm di fd 0x8e49249218a2 9 Ij)&&(Z b5 fv gp dp jq L7 14 Ik))&&(Z su 3255044257 34922299458 gb ew 0x9658a1865 10 Il))&&(Z mt 11814731817 wg dr 32 32 11 Im)))=true:=by decide +kernel
lemma q6:(((((((Z eg fr fl ds 2080 2080 10 In)&&(Z eg fr fl ds 32 33 10 Io))&&(Z ev iu ja di 32 32 9 Ip))&&(Z eg fr fl ds 32 32 10 Iq))&&((((Z eg fr fl ds 32 33 10 Ir)&&(Z eg fr fl ds 32 33 10 Is))&&(Z eg fr fl ds 32 33 10 It))&&(Z kg 1073875968 55834661184 iw 32 32 6 Iu)))&&((((Z pv 1073876017 51539677248 el 32 32 6 Iv)&&(Z oi 9663842345 34359743040 iw 2080 2144 6 Iw))&&(Z pl 3312696 12665604 di et 0x218628a48a0 8 Ix))&&(Z yy 33557681 822083650 el gk xv 6 Iy)))&&((((Z sc 3573801 8409924 di ey 0x218638a2 8 Iz)&&(Z eg fr fl ds et 0x218659638a2 10 Ja))&&(Z eg fr fl ds 32 33 10 Jb))&&(Z eg fr fl ds 32 33 10 Jc)))=true:=by decide +kernel
lemma q7:(((((((Z eg fr fl ds 32 33 10 Jd)&&(Z eg fr fl ds 32 33 10 Je))&&(Z ev iu ja di ew 0x822922862 8 Jf))&&(Z eg fr fl ds ei 0x218a59658a4924 10 Jg))&&((((Z nz 8590101504 55834657536 el 32 32 7 Jh)&&(Z L0 3179672 4809478 di fd 0x8629249228a2 9 Ji))&&(Z eg fr fl ds 2080 2080 10 Jj))&&(Z gg nl nf di 32 32 9 Jk)))&&((((Z gz 34604160 340263168 jb 2080 2210 7 Jl)&&(Z od 11844878336 35047616512 fh 32 32 8 Jm))&&(Z gg nl nf di 32 32 9 Jn))&&(Z gg nl nf di 32 32 9 Jo)))&&((((Z gg nl nf di ew 0x8a2924923 9 Jp)&&(Z eg fr fl ds 32 32 10 Jq))&&(Z eg fr fl ds fd 0x8649259628a2 10 Jr))&&(Z eg fr fl ds 32 32 10 Js)))=true:=by decide +kernel
lemma q8:(((((((Z sn 166057 12866 el 32 32 6 Jt)&&(Z eg fr fl ds sd zv 10 Ju))&&(Z jz 33947648 835268608 0x7ffffff 0 0 6 Jv))&&(Z tc 166912 yq iw 0 0 6 Jw))&&((((Z yp 166969 yq ee 32 32 7 Jx)&&(Z fc kl jj dr et 0x238e18a38e3 9 Jy))&&(Z yz uk 818487296 el 32 32 6 Jz))&&(Z uz 33950848 835268672 eh gl 0x8218a2 8 Ka)))&&((((Z fc kl jj dr gl 0x8e38e0 9 Kb)&&(Z pg 33816593 290009090 iw 32 32 7 Kc))&&(Z fc kl jj dr 2080 2209 9 Kd))&&(Z fc kl jj dr 32 34 9 Ke)))&&((((Z fc kl jj dr 32 33 9 Kf)&&(Z rp 166912 939590144 jb 32 32 5 Kg))&&(Z pd 36732952 zl eh ey ym 8 Kh))&&(Z fc kl jj dr 32 32 9 Ki)))=true:=by decide +kernel
lemma q9:(((((((Z fc kl jj dr ew 0x8e28e38e3 9 Kj)&&(Z fc kl jj dr ew 0x9248e38e3 9 Kk))&&(Z yx 33950897 835268674 dr ew 0x8e38638e1 9 Kl))&&(Z 15179385 2526265 12653120 eh ey 0x21861860 8 Km))&&((((Z 54093 32777 21316 lq 0 0 3 Kn)&&(Z vb 134193 822153280 fh 32 32 4 Ko))&&(Z s3 1444913 12669252 ee jq L9 8 Kp))&&(Z eo lf lm di ew 0x8a2861820 8 Kq)))&&((((Z so 36080825 969486914 ef ei 0x238e28a28a1860 11 Kr)&&(Z b5 fv gp dp fd 0x9249e29e4965 14 Ks))&&(Z tz 36700168 201850886 jb 32 35 7 Kt))&&(Z mm 35815480 952705026 di gl 0x8a28a2 10 Ku)))&&((((Z ga np me dy 32 32 11 Kv)&&(Z ga np me dy 0 0 11 Kw))&&(Z xw 3222536193 4295520262 el 32 33 6 Kx))&&(Z 62415 32905 29510 iw 32 31 6 Ky)))=true:=by decide +kernel
lemma n8:(((((((Z pd 36732952 zl eh ey 0x238e38a3 10 Kz)&&(Z ga np me dy 32 32 11 La))&&(Z fg mi lg fq ey 0x238e28a2 10 Lb))&&(Z ga np me dy 32 32 11 Lc))&&((((Z fj 34603024 zq lq 0 0 5 Ld)&&(Z lx 3222667264 38663647232 el gk 0x22861 8 Le))&&(Z fg mi lg fq 32 33 9 Lf))&&(Z fg mi lg fq 32 33 9 Lg)))&&((((Z fg mi lg fq 32 33 9 Lh)&&(Z fg mi lg fq 32 33 9 Li))&&(Z fg mi lg fq et 0x228a4924924 9 Lj))&&(Z o8 uj yw di ew 0x8a28e3860 7 Lk)))&&((((Z ga np me dy gy 0x9249229238628a1 11 Ll)&&(Z js 2148663344 vn fq ey 0x228e38a2 10 Lm))&&(Z eo lf lm di et 0x258a2864924 10 Ln))&&(Z vf 10774285496 56854405894 nx 2080 2145 13 Lo)))=true:=by decide +kernel
lemma n9:(((((((Z ju sl wy fh 32 34 8 Lp)&&(Z ej iv im di 32 32 9 Lq))&&(Z ej iv im di 32 33 9 Lr))&&(Z wd ye 38654705990 fh 32 32 8 Ls))&&((((Z ej iv im di 32 32 9 Lt)&&(Z ej iv im di 32 33 9 Lu))&&(Z ej iv im di 32 32 9 Lv))&&(Z vp 3221228721 51539607618 iw gk xv 6 Lw)))&&((((Z ej iv im di gy 0x8a19248e3924924 9 Lx)&&(Z ej iv im di fd 0x8a49249238e2 9 Ly))&&(Z sn 166057 12866 el gk 0x228a0 7 Lz))&&(Z mj 396465 13185090 ee gy 0x8628a4924924921 9 Ma)))&&((((Z ky sk wx eh gk 0x218e3 8 Mb)&&(Z 7720989 3440665 4280324 el 0 0 5 Mc))&&(Z wt 1075052561 21831352324 el 2080 2209 6 Md))&&(Z wo 10739549336 17184662018 gb gl 0x8638e1 7 Me)))=true:=by decide +kernel
lemma o2:(((((((Z wk 10740597912 21479645958 dr ei 0x248a08e38e5963 10 Mf)&&(Z fm jx jv ef ld xi 12 Mg))&&(Z xe 11848155136 4513624064 ee ei 0x258e59658a38a5 10 Mh))&&(Z xd 11848155145 4513624070 ds 32 32 11 Mi))&&((((Z fm jx jv ef 32 32 12 Mj)&&(Z 8255455 3441817 4813638 dr et 0x268a28a5865 11 Mk))&&(Z fm jx jv ef 32 32 12 Ml))&&(Z vw 11813683200 34368663552 el gk 0x238e3 8 Mm)))&&((((Z gh 11811194009 17179947586 di et 0x218e28a5965 10 Mn)&&(Z fm jx jv ef 32 33 12 Mo))&&(Z we 1075052577 39283851268 el gk 0x238a2 7 Mp))&&(Z mj 396465 13185090 ee ei 0x228e58a2965963 10 Mq)))&&((((Z fm jx jv ef 32 33 12 Mr)&&(Z fm jx jv ef fp ut 12 Ms))&&(Z fo kp jt ds ew 0x8618a6922 11 Mt))&&(Z fo kp jt ds 32 32 11 Mu)))=true:=by decide +kernel
lemma o6:(((((((Z fo kp jt ds 32 33 11 Mv)&&(Z fo kp jt ds 32 33 11 Mw))&&(Z fo kp jt ds 32 32 11 Mx))&&(Z va uk 822161472 el 32 32 6 My))&&((((Z lu 3254914176 52361769024 di ey ym 8 Mz)&&(Z fo kp jt ds fu ux 11 Na))&&(Z gf lc kv ds 32 32 11 Nb))&&(Z gf lc kv ds 32 33 11 Nc)))&&((((Z gf lc kv ds 32 32 11 Nd)&&(Z gf lc kv ds 32 32 11 Nf))&&(Z ia nm ng di 32 31 9 Ng))&&(Z ia nm ng di 32 32 9 Nh)))&&((((Z ia nm ng di 32 32 9 Ni)&&(Z ia nm ng di ei 0x22923923924863 9 Nj))&&(Z gf lc kv ds yk yj 11 Nk))&&(Z vv 11847239849 35056529986 s9 32 32 12 Nl)))=true:=by decide +kernel
lemma p0:(((((((Z gi ma la dr 2080 2080 10 Nm)&&(Z gi ma la dr 2080 2080 10 Nn))&&(Z gi ma la dr 2080 2144 10 No))&&(Z gi ma la dr 2080 2080 10 Np))&&((((Z ek ik gr di ei 0x238618a28a4922 8 Nq)&&(Z gi ma la dr o3 0x208e4924924921862 10 Nr))&&(Z ev iu ja di gk 0x228e2 9 Ns))&&(Z ev iu ja di ey 0x228e3922 9 Nt)))&&((((Z ev iu ja di 32 33 9 Nu)&&(Z xy 3222536321 4295491910 fh 32 32 8 Nv))&&(Z ev iu ja di 32 32 9 Nw))&&(Z ev iu ja di et 0x248e39248a2 9 Nx)))&&((((Z b5 fv gp dp ei 0x249678e2925963 14 Ny)&&(Z ex ii il dx 32 34 13 Nz))&&(Z ex ii il dx 32 34 13 Oa))&&(Z ex ii il dx 32 33 13 Ob)))=true:=by decide +kernel
lemma p3:(((((((Z vg 10740727864 vn dr 32 32 11 Oc)&&(Z ex ii il dx 32 33 13 Od))&&(Z ex ii il dx 32 33 13 Oe))&&(Z ex ii il dx 32 35 13 Of))&&((((Z lr 11811327104 51539685952 gb ew 0x8a49238e0 9 Og)&&(Z nh 10737452184 21474927366 di gl 0x8a1860 9 Oh))&&(Z vi 8593247288 55847240452 ds 2080 2080 9 Oi))&&(Z ex ii il dx fp uu 13 Oj)))&&((((Z jd rv pc gb 32 32 9 Ok)&&(Z jd rv pc gb 32 33 9 Ol))&&(Z jd rv pc gb 32 32 9 Om))&&(Z jd rv pc gb ew 0x924922921 9 On)))&&((((Z ms yd vr dy et 0x208648e5864 10 Oo)&&(Z o8 uj yw di gk 0x21823 8 Op))&&(Z 13897077 1313841 12583236 el ey 0x228a1820 6 Oq))&&(Z vm yg 55847244100 dr jq L8 10 Os)))=true:=by decide +kernel
lemma p4:(((((((Z vl yg 56736436548 uc 32 32 11 Ot)&&(Z b5 fv gp dp ei 0x228e49a58e4924 14 Ou))&&(Z py 11811326121 34359751234 eh gy 0x8a28a28a2861861 8 Ov))&&(Z 212211 134321 77890 el 32 32 5 Ow))&&((((Z ej iv im di ei 0x218628a28a28a2 8 Ox)&&(Z er gw gq dy 32 32 10 Oy))&&(Z er gw gq dy 2080 2080 10 Dh))&&(Z er gw gq dy 32 32 10 Di)))&&((((Z er gw gq dy 32 32 10 Dj)&&(Z er gw gq dy 32 33 10 Dk))&&(Z er gw gq dy 32 33 10 Dl))&&(Z er gw gq dy 32 32 10 Dm)))&&((((Z er gw gq dy 32 32 10 Dn)&&(Z er gw gq dy fd 0x8649248a1861 10 Do))&&(Z ec ff ez dw 2080 2146 11 Dp))&&(Z iz 3222667297 wg di ei 0x208a2924924924 9 Dq)))=true:=by decide +kernel
lemma p5:(((((((Z jr sj pp dy 32 32 10 Dr)&&(Z ec ff ez dw 2080 2082 11 Ds))&&(Z ob 1075183665 55847243780 di 2080 2146 8 Dt))&&(Z ni yh ww sf 2080 2144 7 Du))&&((((Z ms yd vr dy et 0x238a1861924 10 Dv)&&(Z ec ff ez dw 32 32 11 Dw))&&(Z ec ff ez dw 32 35 11 Dx))&&(Z ec ff ez dw 32 35 11 Dy)))&&((((Z ec ff ez dw 32 34 11 Dz)&&(Z ni yh ww sf 32 32 9 Ea))&&(Z ec ff ez dw 32 33 11 Eb))&&(Z ec ff ez dw ei 0x228a69a59269a2 11 Ec)))&&((((Z yu 34996273 902393862 jc 32 32 10 Ed)&&(Z jr sj pp dy 32 32 10 Ee))&&(Z ec ff ez dw 2080 2080 11 Ef))&&(Z jr sj pp dy 32 32 10 Eg)))=true:=by decide +kernel
lemma p6:(((((((Z ec ff ez dw 2080 2144 11 Eh)&&(Z ec ff ez dw 32 33 11 Ei))&&(Z ec ff ez dw 32 33 11 Ej))&&(Z ec ff ez dw 32 32 11 Ek))&&((((Z ec ff ez dw 32 34 11 El)&&(Z ec ff ez dw 32 34 11 Em))&&(Z ky sk wx eh gk 0x228a2 7 En))&&(Z fs ot mq eh 32 31 8 Eo)))&&((((Z fs ot mq eh ew 0x8e38e28e2 8 Ep)&&(Z fs ot mq eh ey 0x218238a2 8 Eq))&&(Z fs ot mq eh 32 33 8 Er))&&(Z fs ot mq eh ey 0x218a28a2 8 Es)))&&((((Z ec ff ez dw ld xh 11 Et)&&(Z ep ic gm dz 2080 2146 11 Eu))&&(Z wp iu 21831971136 jc 32 32 10 Ev))&&(Z ep ic gm dz 2080 2144 11 Ew)))=true:=by decide +kernel
lemma p7:(((((((Z pe 35947648 zn eh gk 0x218a2 8 Ex)&&(Z yi 36080768 969486912 dy fd 0x9219218e3921 10 Ey))&&(Z ep ic gm dz 32 32 11 Ez))&&(Z vo 3255173120 52374876160 fq gl 0x8e1860 8 Fa))&&((((Z zo lf 357134662 jc et 0x218a08e38e3 10 Fb)&&(Z ep ic gm dz 32 32 11 Fc))&&(Z vh 9667251200 55847244608 dr 2080 2080 10 Fd))&&(Z ij ru pf dr 32 34 10 Fe)))&&((((Z ij ru pf dr 32 33 10 Ff)&&(Z pe 35947648 zn eh ey 0x238a38e2 9 Fg))&&(Z ij ru pf dr 32 32 10 Fh))&&(Z ij ru pf dr fd 0x8659659248e1 10 Fi)))&&((((Z ep ic gm dz 32 32 11 Fj)&&(Z ep ic gm dz 32 34 11 Fk))&&(Z ep ic gm dz 32 33 11 Fl))&&(Z ep ic gm dz 32 33 11 Fm)))=true:=by decide +kernel
lemma M0:((((Z ep ic gm dz 32 33 11 Fn)&&(Z ep ic gm dz 32 33 11 Fo))&&(Z ep ic gm dz fu uw 11 Fp))&&(Z b5 fv gp dp es s7 14 Fq))=true:=by decide +kernel
lemma Q3:a3 1235 1169 66 255 0 0 4 [] Wv St=true:=by decide +kernel
lemma s0:N 1235 St 4:=c4 (G (G q0)) a1 Q3
abbrev ak8:=G (G c8)
lemma s1:N ud ab0 4:=V (G ak8) s0
lemma i7:N mb aa5 4:=V (F ak8) s0
lemma q9K:a3 gx 3222536320 4295491904 jb 2080 2210 7 [] Ww ab4=true:=by decide +kernel
lemma B3:N gx ab4 7:=c4 (F (G q0)) (E (b8 (I ak8) s1) (E (b8 (H ak8) i7) a1)) q9K
lemma q9L:a3 em 33554448 273154050 255 0 0 4 [] Wx aa0=true:=by decide +kernel
lemma f5:N em aa0 4:=c4 (I (G q0)) a1 q9L
lemma q9M:a3 fj 34603024 zq lq 32 34 7 [] Wy ab1=true:=by decide +kernel
abbrev ak9:=G (F (G c8))
lemma r3:N fj ab1 7:=c4 (H (G q0)) (E (b8 ak9 f5) a1) q9M
lemma q9Q:N ip ab4 7:=V (F (F (G c8))) r3
lemma q9N:a3 fk 33816593 289931266 jb 32 33 6 [] Wz aa0=true:=by decide +kernel
lemma m0:N fk aa0 6:=c4 (G (F q0)) (E f5 a1) q9N
lemma q9O:a3 eu ul zt 255 0 0 4 [] Xa aa0=true:=by decide +kernel
lemma m5:N eu aa0 4:=c4 (F (F q0)) a1 q9O
lemma q9P:a3 fz 1075053568 21479031104 jb 0 0 5 [] Xb X=true:=by decide +kernel
lemma F6:a5 fz 5:=i8 (I (F q0)) a1 q9P
lemma k5:a5 gj 5:=b7 (V (I (F (G c8))) (a4 F6))
lemma y5:a5 jy 5:=b7 (V (H (F (G c8))) (a4 k5))
lemma q8O:a3 ft 33817745 zr fh gl 0x8a38e1 8 [] Uy ab1=true:=by decide +kernel
lemma x2:N ft ab1 8:=c4 (H (F q0)) (E (b8 ak9 m0) (E (b8 ak9 f5) (E (b8 ak9 m5) (E (a8 3055 y5) a1)))) q8O
lemma q9d:N ly ab4 8:=V (G (I (G c8))) x2
lemma q8P:a3 ol 3222669440 38663647552 di gk 0x218a2 10 [] Uz ab4=true:=by decide +kernel
lemma q9e:N ol ab4 10:=c4 (G (I q0)) (E B3 (E q9Q (E q9d a1))) q8P
lemma Vx:N kb ad0 10:=V (F (I (G c8))) q9e
lemma q9f:Y b5 ad0 14 ad0:=g4 g0 g5 (I (I (G c8))) Vx
lemma Vy:N zf aa5 4:=V (H (I (G c8))) f5
lemma Vz:N xf ab4 7:=V (G (H (G c8))) B3
lemma q9g:N 15036056448 ab4 7:=V (F (H (G c8))) B3
lemma q8Q:a3 12483 129 12354 255 0 0 4 [] Va aa1=true:=by decide +kernel
lemma P4:N 12483 aa1 4:=c4 (F (I q0)) a1 q8Q
lemma Wa:N 5324820 aa1 4:=V (I (H (G c8))) P4
lemma r0:N 1235 aa1 4:=V (H (H (G c8))) s0
abbrev ao7:=G (F c8)
lemma I0:N lp aa1 4:=V (G ao7) r0
lemma Wb:N tb aa9 4:=V (F ao7) m5
lemma q8R:a3 jo 33816577 17301506 511 0 0 4 [] Vb aa0=true:=by decide +kernel
lemma t8:N jo aa0 4:=c4 (I (I q0)) a1 q8R
lemma q9h:N uo aa9 4:=V (I ao7) t8
lemma q8S:a3 s4 1441841 12668932 fh gl 0x8e38e3 8 [] Vc ac5=true:=by decide +kernel
abbrev an0:=F (F c8)
lemma P5:N s4 ac5 8:=c4 (H (I q0)) (E (b8 (H ao7) Wa) (E (b8 (H ao7) I0) (E (b8 (G an0) Wb) (E (b8 (G an0) q9h) a1)))) q8S
lemma q9i:N 45812812416 ab4 8:=V (F an0) P5
lemma q9j:N 647498112 ab0 6:=V (I an0) m0
lemma q8T:a3 sr 10774120576 39401816832 di ey 0x238628a5 10 [] Vd ab4=true:=by decide +kernel
lemma Wc:N sr ab4 10:=c4 (G (H q0)) (E (b8 (H ak8) Vy) (E Vz (E q9g (E q9i (E (b8 (I ak8) q9j) a1))))) q8T
lemma q9k:Y b5 ab4 14 ab4:=g4 g0 g5 (H an0) Wc
lemma P6:N jh aa6 4:=V (G (I (F c8))) s0
lemma q8U:a3 jg ye 34359738434 lq 32 34 7 [] Ve aa8=true:=by decide +kernel
abbrev ak4:=F (I (F c8))
lemma F1:N jg aa8 7:=c4 (F (H q0)) (E (b8 ak4 P6) a1) q8U
lemma u8:N eu aa1 4:=V (I (I (F c8))) m5
lemma Bb:N o4 St 4:=V (H (I (F c8))) u8
lemma q8V:a3 io 263313 4718658 jb 32 33 6 [] Vf St=true:=by decide +kernel
lemma t9:N io St 6:=c4 (I (H q0)) (E Bb a1) q8V
lemma Wd:N lz aa6 6:=V (G (H (F c8))) t9
lemma We:N os aa6 4:=V (F (H (F c8))) s0
lemma Wf:N ku aa6 4:=V (I (H (F c8))) m5
lemma q8W:a3 eu ul zt 255 0 0 3 [] Vg X=true:=by decide +kernel
lemma Wg:a5 eu 3:=i8 (H (H q0)) a1 q8W
lemma q9l:a5 tp 3:=b7 (V (H (H (F c8))) (a4 Wg))
lemma q8X:a3 lh uk 805380096 jb 32 33 5 [] Vh St=true:=by decide +kernel
lemma y6:N lh St 5:=c4 (G (G q1)) (E (a8 4093 q9l) a1) q8X
lemma q9m:N 145635 aa6 5:=V (G (G (I c8))) y6
lemma q8Y:a3 mg 33554561 16777282 511 0 0 3 [] Vi X=true:=by decide +kernel
lemma y7:a5 mg 3:=i8 (F (G q1)) a1 q8Y
lemma q9n:a5 36507361314 3:=b7 (V (F (G (I c8))) (a4 y7))
lemma q9o:N 36507224226 aa6 4:=V (I (G (I c8))) s0
lemma q9p:N 2275 aa1 4:=V (H (G (I c8))) r0
lemma q8Z:a3 jf 3221358753 34359750722 el ei 0x249258e49248a1 9 [] Vj aa8=true:=by decide +kernel
abbrev ak6:=G (F (I c8))
lemma F2:N jf aa8 9:=c4 (I (G q1)) (E F1 (E (b8 ak4 Wd) (E (b8 ak4 We) (E (b8 ak4 Wf) (E (b8 ak4 P6) (E (b8 ak4 q9m) (E (a8 2046 q9n) (E (b8 ak4 q9o) (E (b8 ak6 q9p) a1))))))))) q8Z
lemma Wh:N oe ad9 9:=V (F (F (I c8))) F2
lemma q9q:Y b5 ad9 14 ad9:=g4 g0 g5 (I (F (I c8))) Wh
lemma q9r:N rd ab9 7:=V (H (F (I c8))) r3
lemma q9s:N tk ab9 7:=V (G (I (I c8))) r3
lemma q9t:N 45801799722 ab9 7:=V (F (I (I c8))) B3
lemma q90:a3 mu 10774118440 39401816070 di gk 0x228a2 10 [] Vk ab9=true:=by decide +kernel
lemma Wi:N mu ab9 10:=c4 (H (G q1)) (E q9r (E q9s (E q9t a1))) q90
lemma q9u:Y b5 ab9 14 ab9:=g4 g0 g5 (I (I (I c8))) Wi
lemma Bc:N tm St 4:=V (H (I (I c8))) t8
lemma q91:a3 L5 166968 66048 16383 0 0 5 [] Vl St=true:=by decide +kernel
lemma Bd:N L5 St 5:=c4 (G (F q1)) a1 q91
lemma P7:N sy St 4:=V (G (H (I c8))) s0
lemma q9v:N 2730 St 4:=V (F (H (I c8))) s0
lemma u9:N fa aa1 6:=V (I (H (I c8))) t9
lemma Wj:N s6 St 6:=V (H (H (I c8))) u9
lemma q92:a3 241338 167096 74242 iw gl 0x8228a1 7 [] Vm St=true:=by decide +kernel
lemma Wk:N 241338 St 7:=c4 (F (F q1)) (E Bd (E P7 (E q9v (E Wj a1)))) q92
lemma Wl:N sh St 6:=V (G (G (H c8))) u9
lemma Wm:N s2 St 6:=V (F (G (H c8))) u9
lemma Wn:N s5 St 6:=V (I (G (H c8))) t9
lemma q9w:N 11184768 St 6:=V (H (G (H c8))) t9
lemma q93:a3 ko 2264248 13181442 di ew 0x8a28a2864 9 [] Vn St=true:=by decide +kernel
lemma P8:N ko St 9:=c4 (I (F q1)) (E Bc (E Wk (E Wl (E Wm (E Wn (E q9w a1)))))) q93
lemma Wo:N vk St 6:=V (G (F (H c8))) u9
lemma Wp:N oj St 4:=V (F (F (H c8))) u8
lemma Wq:N oz St 4:=V (I (F (H c8))) u8
lemma Be:N ve St 4:=V (H (F (H c8))) r0
lemma q9x:N ra St 4:=V (G (I (H c8))) s0
lemma q9y:N ri St 4:=V (F (I (H c8))) s0
lemma q9z:N ow St 6:=V (I (I (H c8))) u9
lemma P9:N pu St 5:=V (H (I (H c8))) y6
lemma q94:a3 kf 10737585280 51539681792 el ei 0x228638e38e38e1 8 [] Vo St=true:=by decide +kernel
lemma B1:N kf St 8:=c4 (H (F q1)) (E Wo (E P7 (E Wp (E Wq (E Be (E q9x (E q9y (E q9z (E P9 a1))))))))) q94
lemma q95:a3 715 137 578 511 0 0 3 [] Vp X=true:=by decide +kernel
lemma F3:a5 715 3:=i8 (G (I q1)) a1 q95
lemma q9A:a5 838860850 3:=b7 (V (G (H (H c8))) (a4 F3))
lemma q96:a3 rq 33557680 805306370 lq 32 32 4 [] Vq X=true:=by decide +kernel
lemma Q0:a5 rq 4:=i8 (F (I q1)) (E q9A a1) q96
lemma q97:a3 ka uj 805380098 el 2080 2209 7 [] Vr St=true:=by decide +kernel
lemma C5:N ka St 7:=c4 (I (I q1)) (E y6 (E (a8 4093 Q0) a1)) q97
lemma Wr:N vq St 7:=V (F (H (H c8))) C5
lemma q98:a3 wc 8590100520 34359738880 4095 32 32 5 [] Vs St=true:=by decide +kernel
lemma q9B:N wc St 5:=c4 (H (I q1)) (E Wp a1) q98
lemma Ws:N 10652200 St 5:=V (I (H (H c8))) q9B
lemma q9C:N 27924104832 St 6:=V (H (H (H c8))) t9
lemma C6:N ig St 4:=V (G (G (G d4))) s0
lemma Wt:N mb St 4:=V (F (G (G d4))) m5
lemma q9D:N 3221225667 St 4:=V (I (G (G d4))) m5
lemma Wu:N it St 4:=V (H (G (G d4))) m5
lemma Q1:N jw St 6:=V (G (F (G d4))) t9
lemma q99:a3 gv 3221488785 17184587842 el fd 0x8638e38e38e1 8 [] Vt St=true:=by decide +kernel
lemma C7:N gv St 8:=c4 (G (H q1)) (E t9 (E Bb (E C6 (E s0 (E Wt (E q9D (E Wu (E Q1 a1)))))))) q99
lemma q9E:N mv St 8:=V (F (F (G d4))) C7
lemma q9F:N og St 8:=V (I (F (G d4))) C7
lemma q9G:N kx St 8:=V (H (F (G d4))) C7
lemma q9a:a3 oa 10739682488 51552788994 dr o3 0x228a29269668e2921 11 [] Vu St=true:=by decide +kernel
lemma Q2:N oa St 11:=c4 (F (H q1)) (E P8 (E Wm (E B1 (E Wr (E Wq (E Ws (E Bc (E q9C (E q9E (E q9F (E q9G a1))))))))))) q9a
abbrev an8:=I (G d4)
lemma q9H:Y b5 ad5 14 ad5:=g4 g0 g5 (G an8) (b8 (F an8) Q2)
lemma F4:N km ac6 7:=V (I an8) r3
lemma Bf:N fj ac0 7:=V (H an8) F4
lemma q9b:a3 fy ui tv el 32 32 8 [] Vv ac0=true:=by decide +kernel
lemma q9I:Y fy ac0 8 []:=a9 (I (H q1)) (E Bf a1) q9b
lemma q9c:a3 fy ui tv el 32 32 8 [dn] Vw ab1=true:=by decide +kernel
lemma q9J:Y fy ab1 8 [dn]:=a9 (H (H q1)) (E r3 a1) q9c
abbrev al8:=H (G d4)
lemma vW:N 102236166 aa0 4:=V (G al8) f5
lemma vX:N kd aa0 6:=V (F al8) m0
lemma mT:a3 fy ui tv el gl 0x8638e1 8 af3 Gb aa0=true:=by decide +kernel
lemma vY:Y fy aa0 8 af3:=a9 (G (G q2)) (E m0 (E f5 (E vW (E vX a1)))) mT
lemma vZ:Y fy aa0 8 [dn]:=b4 bL (I al8) q9J (b3 (H al8) vY)
abbrev al3:=G (F d4)
lemma wA:Y fy aa0 8 []:=b4 dn (G al3) q9I (b3 (F al3) vZ)
lemma y1:N fy aa0 8:=j5 wA
lemma M1:N ks aa5 8:=V (I al3) y1
lemma wB:N 184594432 aa5 4:=V (H al3) f5
lemma wC:N 184549387 aa5 4:=V (G (F (F d4))) t8
lemma k4:N gj St 6:=V (F (F (F d4))) m0
lemma wD:N jl aa5 6:=V (I (F (F d4))) k4
lemma Pc:N ln aa5 6:=V (H (F (F d4))) k4
lemma Pd:N pb aa0 4:=V (G (I (F d4))) f5
lemma wE:N uh aa0 4:=V (F (I (F d4))) f5
lemma wF:N 50343939 aa0 4:=V (I (I (F d4))) f5
lemma Pe:N mr aa0 4:=V (H (I (F d4))) f5
lemma Pf:N lk aa0 6:=V (G (H (F d4))) k4
lemma wG:N tn aa0 6:=V (F (H (F d4))) k4
lemma mU:a3 ks 33947681 562573314 el ew 0x8618e38e3 8 [] Gc aa0=true:=by decide +kernel
lemma M2:N ks aa0 8:=c4 (F (G q2)) (E Pd (E wE (E wF (E Pe (E Pf (E wG a1)))))) mU
lemma wH:N o9 aa5 8:=V (I (H (F d4))) M2
lemma y2:N ib aa3 8:=V (H (H (F d4))) M2
lemma wI:N tg aa5 8:=V (G (G (I d4))) y2
lemma Pg:N kr aa5 8:=V (F (G (I d4))) y2
lemma V6:N jn aa0 6:=V (I (G (I d4))) m0
lemma V7:N ln aa0 6:=V (H (G (I d4))) k4
lemma Ph:N ll aa0 6:=V (G (F (I d4))) k4
lemma V8:N jm aa0 6:=V (F (F (I d4))) k4
lemma mV:a3 rt 35946521 424226818 di ey 0x228a28a2 9 [] Gd aa0=true:=by decide +kernel
lemma M3:N rt aa0 9:=c4 (I (G q2)) (E V6 (E m0 (E V7 (E Ph (E V8 a1))))) mV
lemma wJ:N ry aa5 9:=V (I (F (I d4))) M3
lemma mW:a3 fw mh li dr gy 0x8628a29249a69a2 11 [] Ge aa5=true:=by decide +kernel
lemma V9:N fw aa5 11:=c4 (H (G q2)) (E M1 (E wB (E wC (E Vy (E wD (E Pc (E wH (E wI (E Pg (E wJ a1)))))))))) mW
abbrev ao8:=I (I d4)
lemma wK:Y b5 ab7 14 ab7:=g4 g0 g5 (H (F (I d4))) (b8 (G ao8) V9)
lemma wL:Y b5 aa5 14 aa5:=g4 g0 g5 (F ao8) V9
lemma W0:N mv ab6 9:=V (I ao8) F2
lemma wM:Y b5 ab6 14 ab6:=g4 g0 g5 (H ao8) W0
lemma Pi:N kx ab2 8:=V (G (H (I d4))) B1
lemma Pj:N fj ac5 7:=V (F (H (I d4))) F4
lemma mX:a3 ek ik gr di 32 33 9 [] Gf ac5=true:=by decide +kernel
lemma wN:Y ek ac5 9 []:=a9 (G (F q2)) (E Pj a1) mX
lemma wO:N ku aa1 4:=V (I (H (I d4))) r0
lemma M4:N mr aa1 4:=V (H (H (I d4))) f5
lemma mY:a3 2470 2208 262 511 0 0 3 [] Gg aa8=true:=by decide +kernel
lemma Pk:N 2470 aa8 3:=c4 (F (F q2)) a1 mY
lemma wP:N 562298913 aa8 3:=V (G (G (H d4))) Pk
lemma wQ:N 36516134946 aa1 4:=V (F (G (H d4))) f5
lemma wR:N 37077647394 aa1 4:=V (I (G (H d4))) t8
lemma mZ:a3 rg 3255042081 34922299394 fh ey 0x238e48e3 8 [] Gh aa8=true:=by decide +kernel
lemma W1:N rg aa8 8:=c4 (I (F q2)) (E (b8 ak6 wO) (E (b8 ak6 M4) (E wP (E (b8 ak6 wQ) (E (b8 ak6 wR) a1))))) mZ
lemma wS:N 20724842515 ab3 8:=V (H (G (H d4))) W1
lemma nA:a3 ek ik gr di 32 32 9 [dn] Gi ab3=true:=by decide +kernel
lemma wT:Y ek ab3 9 [dn]:=a9 (H (F q2)) (E wS a1) nA
abbrev am2:=F (H d4)
lemma H3:N oh aa3 4:=V (G am2) r0
lemma wU:N 11714560 aa3 4:=V (F am2) s0
lemma nB:a3 px 10740727808 38663643136 fh 2080 2275 8 [] Gj ab6=true:=by decide +kernel
lemma W2:N px ab6 8:=c4 (G (I q2)) (E (b8 (I am2) H3) (E (b8 (I am2) wU) a1)) nB
lemma wV:N ji ac7 8:=V (H am2) W2
lemma nC:a3 ek ik gr di 32 32 9 [] Gk ac7=true:=by decide +kernel
lemma wW:Y ek ac7 9 []:=a9 (F (I q2)) (E wV a1) nC
lemma wX:N ji ac9 8:=V (G (I (H d4))) W2
lemma nD:a3 ek ik gr di 32 32 9 [du] Gl ac9=true:=by decide +kernel
lemma wY:Y ek ac9 9 [du]:=a9 (I (I q2)) (E wX a1) nD
lemma wZ:N ji ad4 8:=V (F (I (H d4))) W2
lemma nE:a3 ek ik gr di 32 32 9 [du,dv] Gm ad4=true:=by decide +kernel
lemma xA:Y ek ad4 9 [du,dv]:=a9 (H (I q2)) (E wZ a1) nE
lemma nF:a3 ek ik gr di 32 32 9 [] Gn aa0=true:=by decide +kernel
lemma xB:N ek aa0 9:=c4 (G (H q2)) (E y1 a1) nF
lemma xC:Y ek ae0 9 ak0:=l9 ak0 (b8 (I (I (H d4))) xB)
lemma xD:N 3272343552 aa2 4:=V (H (I (H d4))) s0
lemma xE:N si aa2 4:=V (G (H (H d4))) s0
lemma Pl:N xz aa2 5:=V (F (H (H d4))) y6
lemma W3:N sx aa2 5:=V (I (H (H d4))) y6
lemma Pm:N wu aa2 5:=V (H (H (H d4))) y6
lemma Pn:a5 5244180 3:=b7 (V (G (G (G c6))) (a4 y7))
lemma nG:a3 79059 1169 77890 jb 0 0 4 [] Go X=true:=by decide +kernel
lemma W4:a5 79059 4:=i8 (F (H q2)) a1 nG
lemma p8:a5 gn 4:=b7 (V (F (G (G c6))) (a4 W4))
lemma Po:N 1573254 St 4:=V (I (G (G c6))) f5
lemma xF:N tw St 4:=V (H (G (G c6))) f5
lemma nH:a3 kc 34604176 340263174 el gl 0x8a28a3 7 [] Gp St=true:=by decide +kernel
lemma C1:N kc St 7:=c4 (I (H q2)) (E (a8 4093 Pn) (E (a8 4093 p8) (E Po (E xF a1)))) nH
abbrev an9:=F (G c6)
lemma xG:N fy aa2 7:=V (G an9) C1
lemma nI:a3 ji sk 21479555078 fh gk xv 7 [] Gq aa2=true:=by decide +kernel
lemma xH:N ji aa2 7:=c4 (H (H q2)) (E Pl (E W3 (E Pm a1))) nI
lemma nJ:a3 ek ik gr di et 0x218638e3924 9 [63,du,ed,dv] Gr aa2=true:=by decide +kernel
lemma xI:Y ek aa2 9 [63,du,ed,dv]:=a9 (G (G q3)) (E xD (E xE (E Pl (E W3 (E Pm (E xG (E xH a1))))))) nJ
lemma xJ:Y ek aa2 9 ak0:=b4 ed (F an9) xC (b3 (I an9) xI)
abbrev an1:=I (G c6)
lemma xK:Y ek aa2 9 [du,dv]:=b4 63 (H an9) xA (b3 (G an1) xJ)
lemma xL:Y ek aa2 9 [du]:=b4 dv (F an1) wY (b3 (I an1) xK)
abbrev ao0:=H (G c6)
lemma xM:Y ek aa2 9 []:=b4 du (H an1) wW (b3 (G ao0) xL)
lemma M5:N ek aa2 9:=j5 xM
lemma xN:Y ek ad4 9 af3:=l9 af3 (b8 (F ao0) M5)
lemma y3:a5 fk 5:=b7 (V (I ao0) (a4 k5))
lemma Pp:N wz aa1 4:=V (H ao0) f5
lemma Pq:N em aa1 4:=V (G (G (F c6))) f5
lemma W5:N kn aa1 4:=V (F (G (F c6))) s0
lemma y4:a5 kd 5:=b7 (V (I (G (F c6))) (a4 k5))
lemma xO:N rm aa1 4:=V (H (G (F c6))) t8
abbrev ao9:=F (F c6)
lemma xP:N si aa1 4:=V (G ao9) m5
lemma xQ:N nj aa1 6:=V (F ao9) u9
lemma nK:a3 ek ik gr di ei 0x229248e4924923 9 [dt,dn,bL] Gs aa1=true:=by decide +kernel
lemma xR:Y ek aa1 9 [dt,dn,bL]:=a9 (F (G q3)) (E (a8 4094 y3) (E Pp (E Pq (E I0 (E W5 (E (a8 4094 y4) (E xO (E xP (E xQ a1))))))))) nK
lemma xS:Y ek aa1 9 af3:=b4 dt (I ao9) xN (b3 (H ao9) xR)
abbrev am3:=I (F c6)
lemma xT:Y ek aa1 9 [dn]:=b4 bL (G am3) wT (b3 (H al8) xS)
lemma xU:Y ek aa1 9 []:=b4 dn (F am3) wN (b3 (F al3) xT)
lemma W6:N ek aa1 9:=j5 xU
lemma xV:N 50176122880 ab0 9:=V (I am3) W6
lemma nL:a3 fa 33555601 285212738 jb 0 0 5 [] Gt X=true:=by decide +kernel
lemma l4:a5 fa 5:=i8 (I (G q3)) a1 nL
lemma H4:a5 io 5:=b7 (V (H am3) (a4 l4))
lemma nM:a3 ft 33817745 zr fh gl 0x861861 7 [] Gu X=true:=by decide +kernel
lemma w8:a5 ft 7:=i8 (H (G q3)) (E H4 (E l4 (E y3 (E y5 a1)))) nM
lemma p9:a5 jp 7:=b7 (V (G (H (F c6))) (a4 w8))
lemma W7:a5 pn 7:=b7 (V (F (H (F c6))) (a4 p9))
lemma Pr:N tx St 6:=V (I (H (F c6))) k4
lemma Ps:N kq St 6:=V (H (H (F c6))) t9
lemma nN:a3 yf 2525353 8925762 di ew 0x8a28e28a1 9 [] Gv St=true:=by decide +kernel
lemma Pt:N yf St 9:=c4 (G (F q3)) (E (a8 4093 W7) (E Pr (E k4 (E Ws (E Ps (E Wn a1)))))) nN
abbrev ap0:=G (I c6)
lemma Pu:N fx aa5 9:=V (G ap0) Pt
lemma xW:Y fx ad5 9 []:=l9 [] (b8 (F ap0) Pu)
lemma xX:N s6 ae3 7:=V (I ap0) B3
lemma nO:a3 fx rx o7 di 32 33 9 [aN] Gw ae3=true:=by decide +kernel
lemma xY:Y fx ae3 9 [aN]:=a9 (F (F q3)) (E xX a1) nO
lemma xZ:N 587204835 aa1 6:=V (H ap0) u9
lemma nP:a3 kq 264353 8912962 jb 0 0 6 [] Gx aa8=true:=by decide +kernel
lemma M6:N kq aa8 6:=c4 (I (F q3)) a1 nP
lemma nQ:a3 ix 33818785 562561090 fh gk 0x21863 8 [] Gy aa8=true:=by decide +kernel
lemma A8:N ix aa8 8:=c4 (H (F q3)) (E (b8 ak6 M4) (E (b8 ak6 xZ) (E M6 a1))) nQ
abbrev an2:=F (I c6)
lemma Pv:N iy ab8 8:=V (G an2) A8
lemma nR:a3 fx rx o7 di 32 32 9 ae5 Gz ab8=true:=by decide +kernel
lemma yA:Y fx ab8 9 ae5:=a9 (G (I q3)) (E Pv a1) nR
lemma yB:N ti ac8 6:=V (F an2) M6
lemma yC:N 704817792 ac8 6:=V (I an2) M6
lemma nS:a3 fx rx o7 di ey 0x228a1921 9 ah0 Ha ac8=true:=by decide +kernel
lemma yD:Y fx ac8 9 ah0:=a9 (F (I q3)) (E (b8 (H an2) Wk) (E (b8 (H an2) Be) (E (b8 (H an2) C5) (E yB (E yC a1))))) nS
abbrev ap1:=I (I c6)
lemma M7:a5 kt 5:=b7 (V (G ap1) (a4 k5))
lemma yE:N 1690 St 4:=V (F ap1) s0
lemma nT:a3 fx rx o7 di ew 0x923924862 9 ag0 Hb St=true:=by decide +kernel
lemma yF:Y fx St 9 ag0:=a9 (I (I q3)) (E Wj (E C5 (E P7 (E Be (E (a8 4093 M7) (E yE a1)))))) nT
lemma yG:Y fx St 9 ah0:=b4 bR (I ap1) yD (b3 (H ap1) yF)
abbrev ak7:=H (I c6)
lemma yH:Y fx St 9 ae5:=b4 bL (G ak7) yA (b3 (F ak7) yG)
lemma yI:Y fx St 9 [aN]:=b4 dq (I ak7) xY (b3 (H ak7) yH)
abbrev ak2:=F (G (H c6))
abbrev ao1:=G (H c6)
lemma yJ:Y fx St 9 []:=b4 aN (G ao1) xW (b3 ak2 yI)
lemma yK:N fx St 9:=j5 yJ
lemma Pw:N pl ab2 9:=V (I ao1) yK
lemma Px:N og ab2 8:=V (H ao1) B1
abbrev Fv:=j4 b5 fv Hc (B 3575)
noncomputable abbrev mL:=v8 b5 fv gp dp gl
abbrev vR:List h9:=[⟨0,AX 0x964925 (f1 Fv),Fv⟩]
lemma nU:vR.all (mL 14)=true:=by decide +kernel
abbrev ao2:=F (H c6)
lemma yL:Y b5 (B 3575) 14 (B 3575):=C8 (H (I q3)) (E (b8 (G ao2) Pi) (E (b8 (F ao2) xV) (E (b8 (G ao2) Pw) (E (b8 (G ao2) Px) a1)))) nU
lemma nV:a3 vt 10770974888 39392903942 di 32 32 10 [] Hd ad9=true:=by decide +kernel
lemma yM:N vt ad9 10:=c4 (G (H q3)) (E Wh a1) nV
lemma Py:N nh ae2 10:=V (I ao2) yM
lemma yN:Y b5 ae2 14 ae2:=g4 g0 g5 (H ao2) Py
lemma yO:N kx (B 3582) 9:=V (G (I (H c6))) F2
lemma yP:Y b5 (B 3582) 14 (B 3582):=g4 g0 g5 (F (I (H c6))) yO
lemma yQ:Y b5 ae3 14 ae3:=g4 g0 g5 (I (I (H c6))) (b8 (H (I (H c6))) Q2)
lemma yR:Y fw ab7 11 []:=l9 [] (b8 (G ao8) V9)
lemma W8:N kr aa0 8:=V (G (H (H c6))) y1
lemma nW:a3 gn ul 335544582 jb 32 33 5 [] He ac4=true:=by decide +kernel
lemma W9:N gn ac4 5:=c4 (F (H q3)) (E (a8 3837 Wg) a1) nW
lemma Pz:N ze ad7 5:=V (F (H (H c6))) W9
lemma Qa:N rr ad7 5:=V (I (H (H c6))) W9
lemma Qb:N zu ab2 4:=V (H (H (H c6))) f5
lemma nX:a3 nd 1041 zp lq 0 0 4 [] Hf ab1=true:=by decide +kernel
lemma yS:N nd ab1 4:=c4 (I (H q3)) a1 nX
lemma yT:N 218157069 ad7 4:=V (G (G (G c9))) yS
lemma nY:a3 zd 3571753 763383812 ee gk 0x238a2 8 [] Hg ad7=true:=by decide +kernel
lemma yU:N zd ad7 8:=c4 (H (H q3)) (E Qa (E Pz (E yT a1))) nY
lemma X0:N ua St 6:=V (F (G (G c9))) k4
lemma Qc:N 786627 St 4:=V (I (G (G c9))) t8
lemma Qd:N 3728256 St 6:=V (H (G (G c9))) k4
lemma Qe:N 3670926 St 6:=V (G (F (G c9))) k4
lemma nZ:a3 o5 3440777 553798 di ew 0x8a29228a2 9 [] Hh St=true:=by decide +kernel
lemma M8:N o5 St 9:=c4 (G (G q4)) (E Pr (E X0 (E k4 (E Qc (E Qd (E Qe a1)))))) nZ
lemma Qf:N ry aa0 9:=V (F (F (G c9))) M8
lemma X1:N o9 aa0 8:=V (I (F (G c9))) y1
lemma yV:N 234881038 ab2 4:=V (H (F (G c9))) f5
lemma oA:a3 fw mh li dr ei 0x268a18a69658a4 11 [aN] Hi ad7=true:=by decide +kernel
abbrev al9:=I (G c9)
lemma yW:Y fw ad7 11 [aN]:=a9 (F (G q4)) (E (b8 (G al9) V7) (E (b8 (G al9) W8) (E Pz (E Qa (E (b8 (F al9) Qb) (E yU (E (b8 (G al9) Qf) (E (b8 (G al9) X1) (E (b8 (F al9) yV) a1))))))))) oA
lemma yX:N ip ac3 7:=V (I al9) r3
lemma yY:N 596520960 ac3 7:=V (H al9) Pj
lemma Qg:N ph aa0 4:=V (G (H (G c9))) f5
lemma oB:a3 vc 33554448 273227778 4095 32 32 5 [] Hj aa0=true:=by decide +kernel
lemma Qh:N vc aa0 5:=c4 (I (G q4)) (E Qg a1) oB
lemma yZ:N rf ab0 5:=V (F (H (G c9))) Qh
lemma zA:N tq ab0 4:=V (I (H (G c9))) f5
lemma zB:N um aa9 6:=V (H (H (G c9))) m0
lemma oC:a3 yv 1182720 885080320 iw 32 32 7 [] Hk ac4=true:=by decide +kernel
abbrev am4:=G (F c9)
lemma zC:N yv ac4 7:=c4 (H (G q4)) (E (b8 (G am4) zB) a1) oC
lemma zD:N 40359055360 ac3 7:=V (F am4) zC
lemma oD:a3 je yc wf eh ey 0x229648a2 10 [] Hl ac3=true:=by decide +kernel
lemma Qi:N je ac3 10:=c4 (G (F q4)) (E yX (E yY (E (b8 (I am4) yZ) (E (b8 (I am4) zA) (E zD a1))))) oD
lemma Qj:N fs ad6 10:=V (H am4) Qi
lemma oE:a3 fw mh li dr 32 32 11 ae5 Hm ad6=true:=by decide +kernel
lemma zE:Y fw ad6 11 ae5:=a9 (F (F q4)) (E Qj a1) oE
lemma X2:N mw aa3 6:=V (G (F (F c9))) k4
lemma X3:N kk aa3 6:=V (F (F (F c9))) k4
lemma zF:N nr ae1 7:=V (I (F (F c9))) r3
lemma zG:N ip ae1 7:=V (H (F (F c9))) r3
abbrev ao3:=I (F c9)
lemma zH:N rf aa3 5:=V (G ao3) Qh
lemma oF:a3 je yc wf eh ey 0x248a28e3 10 [] Hn ae1=true:=by decide +kernel
lemma Qk:N je ae1 10:=c4 (I (F q4)) (E (b8 (F ao3) X2) (E (b8 (F ao3) X3) (E zF (E zG (E (b8 (F ao3) zH) a1))))) oF
lemma Ql:N fs ac0 10:=V (I ao3) Qk
lemma oG:a3 fw mh li dr 32 32 11 ae7 Ho ac0=true:=by decide +kernel
lemma zI:Y fw ac0 11 ae7:=a9 (H (F q4)) (E Ql a1) oG
lemma Qm:N mo aa5 6:=V (H ao3) m0
lemma Qn:N pb aa3 4:=V (G (H (F c9))) f5
lemma zJ:N 704815104 aa5 4:=V (F (H (F c9))) t8
lemma Qo:N jn aa5 6:=V (I (H (F c9))) m0
lemma oH:a3 pa 36077609 696791042 ee et 0x239658e3861 10 [] Hp ad0=true:=by decide +kernel
abbrev al2:=H (H (F c9))
lemma zK:N pa ad0 10:=c4 (G (I q4)) (E (b8 al2 Pg) (E (b8 al2 M1) (E (b8 al2 Qm) (E (b8 al2 Pc) (E (b8 (G (G (I c9))) Qn) (E (b8 al2 zJ) (E (b8 al2 Qo) a1))))))) oH
lemma Qp:N pa ae0 10:=V (F (G (I c9))) zK
lemma oI:a3 fw mh li dr 32 32 11 af5 Hq ae0=true:=by decide +kernel
lemma zL:Y fw ae0 11 af5:=a9 (F (I q4)) (E Qp a1) oI
lemma oJ:a3 nd 1041 zp lq 0 0 3 [] Hr X=true:=by decide +kernel
lemma X4:a5 nd 3:=i8 (I (I q4)) a1 oJ
lemma oK:a3 mx 33555601 352321862 el 2080 2208 6 [] Hs X=true:=by decide +kernel
lemma C2:a5 mx 6:=i8 (H (I q4)) (E l4 (E X4 a1)) oK
lemma Qq:a5 zg 6:=b7 (V (I (G (I c9))) (a4 C2))
lemma Qr:N zi aa0 4:=V (H (G (I c9))) t8
abbrev ap2:=F (I c9)
lemma Qs:N jl aa0 6:=V (G ap2) k4
lemma oL:a3 fw mh li dr ei 0x249a49248628a2 11 [dt,aN,dn,dq,bR] Ht aa0=true:=by decide +kernel
lemma zM:Y fw aa0 11 [dt,aN,dn,dq,bR]:=a9 (G (H q4)) (E W8 (E M2 (E X1 (E Qf (E (a8 4079 Qq) (E V7 (E Pf (E Qr (E Qs a1))))))))) oL
lemma zN:Y fw aa0 11 af5:=b4 dt (F ap2) zL (b3 (I ap2) zM)
lemma zO:Y fw aa0 11 ae7:=b4 dn (G al3) zI (b3 (H ap2) zN)
abbrev al6:=I (I c9)
lemma zP:Y fw aa0 11 ae5:=b4 bR (G al6) zE (b3 (F al6) zO)
lemma zQ:Y fw aa0 11 [aN]:=b4 dq (I al6) yW (b3 (H ak7) zP)
lemma zR:Y fw aa0 11 []:=b4 aN (H al6) yR (b3 ak2 zQ)
lemma Qt:N fw aa0 11:=j5 zR
lemma zS:Y b5 ad7 14 ad7:=g4 g0 g5 (G (H (I c9))) (b8 (G al9) Qt)
lemma oM:a3 eb ie gu ee 32 33 9 [] Hu ac6=true:=by decide +kernel
lemma zT:Y eb ac6 9 []:=a9 (F (H q4)) (E F4 a1) oM
lemma X5:N ss aa1 4:=V (F (H (I c9))) f5
lemma zU:N sg aa6 6:=V (I (H (I c9))) t9
lemma oN:a3 re 1075054625 38663094596 fh gk 0x218e3 8 [] Hv aa8=true:=by decide +kernel
lemma X6:N re aa8 8:=c4 (I (H q4)) (E (b8 ak6 X5) (E (b8 ak4 P6) (E (b8 ak4 zU) a1))) oN
lemma zV:N rl ab3 8:=V (H (H (I c9))) X6
lemma oO:a3 eb ie gu ee 32 32 9 [dv] Hw ab3=true:=by decide +kernel
lemma zW:Y eb ab3 9 [dv]:=a9 (H (H q4)) (E zV a1) oO
lemma X7:N L3 aa4 4:=V (G (G (H c9))) f5
lemma M9:N lp aa4 4:=V (F (G (H c9))) u8
lemma zX:N o4 aa4 4:=V (I (G (H c9))) r0
lemma X8:N ig aa4 4:=V (H (G (H c9))) m5
abbrev an3:=F (H c9)
lemma zY:N rn aa4 4:=V (G an3) s0
lemma Qu:N it aa4 4:=V (F an3) s0
lemma X9:N fz aa4 6:=V (I an3) m0
lemma oP:a3 eb ie gu ee fd 0x8a4924924921 9 ak1 Hx aa4=true:=by decide +kernel
lemma zZ:Y eb aa4 9 ak1:=a9 (G (G q5)) (E (a8 3071 p9) (E X7 (E M9 (E zX (E X8 (E zY (E Qu (E X9 a1)))))))) oP
abbrev am5:=I (H c9)
lemma qa:Y eb aa4 9 [dv]:=b4 63 (H an3) zW (b3 (G am5) zZ)
lemma Qv:Y eb aa4 9 []:=b4 dv (F am5) zT (b3 (I am5) qa)
lemma qb:N kz aa9 8:=V (H am5) y1
lemma oQ:a3 eb ie gu ee 32 32 9 [] Hy aa9=true:=by decide +kernel
lemma Y0:N eb aa9 9:=c4 (F (G q5)) (E qb a1) oQ
lemma qc:Y eb aa9 9 [bL]:=l9 [bL] Y0
lemma N0:N eb aa4 9:=j5 Qv
lemma N1:N eb aa5 9:=V (G (H (H c9))) N0
lemma qd:Y eb aa5 9 af3:=l9 af3 N1
lemma Qw:N gv aa2 8:=V (F (H (H c9))) B1
lemma oR:a3 eb ie gu ee 32 32 9 [] Hz aa2=true:=by decide +kernel
lemma Y1:N eb aa2 9:=c4 (I (G q5)) (E Qw a1) oR
lemma qe:Y eb aa2 9 ae6:=l9 ae6 Y1
lemma Qx:N kz ab0 8:=V (I (H (H c9))) y2
lemma qf:N ug ab0 6:=V (H (H (H c9))) t9
abbrev an4:=G (G c7)
lemma qg:N gx ab0 6:=V (G an4) t9
lemma qh:N lp ab0 4:=V (F an4) r0
lemma oS:a3 eb ie gu ee et 0x249238a2860 9 [] Ia ab0=true:=by decide +kernel
lemma qi:N eb ab0 9:=c4 (H (G q5)) (E Qx (E (a8 4087 p9) (E qf (E qg (E (a8 4087 H4) (E s1 (E qh a1))))))) oS
lemma qj:Y eb ab0 9 ae8:=l9 ae8 qi
lemma qk:Y eb ab9 9 []:=l9 [] (b8 (I an4) N1)
lemma ql:Y eb ac5 9 [aN]:=l9 [aN] (b8 (G an0) Y0)
lemma qm:Y eb ab3 9 ah5:=l9 ah5 (b8 (H an4) N0)
lemma qn:Y eb ad4 9 ae6:=l9 ae6 (b8 (F ao0) Y1)
lemma oT:a3 ir sl 17179869250 lq 0 0 5 [] Ib X=true:=by decide +kernel
lemma E1:a5 ir 5:=i8 (G (F q5)) a1 oT
lemma Qy:a5 ox 4:=b7 (V (G (F (G c7))) (a4 p8))
lemma Qz:a5 wv 4:=b7 (V (F (F (G c7))) (a4 p8))
lemma Ra:a5 ya 4:=b7 (V (I (F (G c7))) (a4 p8))
lemma oU:a3 ju sl wy fh gl 0x861860 6 [] Ic X=true:=by decide +kernel
lemma H5:a5 ju 6:=i8 (F (F q5)) (E E1 (E Qy (E Qz (E Ra a1)))) oU
lemma qo:N rn aa1 4:=V (H (F (G c7))) u8
lemma oV:a3 eb ie gu ee et 0x24924922921 9 ae8 Id aa1=true:=by decide +kernel
lemma qp:Y eb aa1 9 ae8:=a9 (I (F q5)) (E (a8 4094 p9) (E I0 (E (a8 4094 H5) (E Pp (E W5 (E qo (E r0 a1))))))) oV
abbrev am0:=I (G c7)
lemma qq:Y eb aa1 9 ae6:=b4 dt (I ao9) qn (b3 (G am0) qp)
lemma qr:Y eb aa1 9 ah5:=b4 bL (G am3) qm (b3 (F am0) qq)
lemma qs:Y eb aa1 9 [aN]:=b4 dn (F am3) ql (b3 (I am0) qr)
lemma qt:Y eb aa1 9 []:=b4 aN (H am0) qk (b3 ak2 qs)
lemma Rb:N eb aa1 9:=j5 qt
lemma qu:Y eb aa1 9 ai1:=l9 ai1 Rb
lemma Y2:N fz St 6:=V (G (H (G c7))) m0
lemma qv:N kz St 7:=V (F (H (G c7))) C1
lemma oW:a3 eb ie gu ee ey 0x208628a2 9 [] Ie St=true:=by decide +kernel
lemma qw:N eb St 9:=c4 (H (F q5)) (E (a8 4093 H5) (E Y2 (E X0 (E qv (E C7 a1))))) oW
lemma qx:Y eb St 9 ag9:=l9 ag9 qw
lemma N2:a5 md 7:=b7 (V (I (H (G c7))) (a4 p9))
lemma qy:a5 jw 5:=b7 (V (H (H (G c7))) (a4 l4))
abbrev an5:=G (F c7)
lemma qz:a5 ua 5:=b7 (V (G an5) (a4 k5))
lemma N3:a5 rk 5:=b7 (V (F an5) (a4 k5))
abbrev mI:=j4 eb ie If X
noncomputable abbrev U7:=v8 eb ie gu ee s8
abbrev V2:=n5 ee s8 0x8e49248e38e38a1863 9 [63,4032,du,dt,aN,dn,bL] eb mI
lemma cQ:(V2.take 1).all (U7 9)=true:=by decide +kernel
lemma cR:(V2.drop 1).all (U7 9)=true:=by decide +kernel
lemma oX:V2.all (U7 9)=true:=B2 cQ cR
lemma q10:Y eb X 9 [63,4032,du,dt,aN,dn,bL]:=a9 (G (I q5)) (E (a4 F6) (E (a4 p9) (E (a4 N2) (E (a4 H5) (E (a4 E1) (E (a4 H4) (E (a4 qy) (E (a4 qz) (E (a4 Qz) (E (a4 Ra) (E (a4 Qy) (E (a4 N3) a1)))))))))))) oX
lemma q11:Y eb X 9 ag9:=b4 4032 (I an5) qx (b3 (H an5) q10)
abbrev al0:=F (F c7)
lemma q12:Y eb X 9 ai1:=b4 63 (G al0) qu (b3 (F al0) q11)
lemma q13:Y eb X 9 ae8:=b4 du (I al0) qj (b3 (H al0) q12)
abbrev ak3:=I (F c7)
lemma q14:Y eb X 9 ae6:=b4 dt (G ak3) qe (b3 (G am0) q13)
lemma q15:Y eb X 9 af3:=b4 aN (F ak3) qd (b3 (I ak3) q14)
abbrev al4:=H (F c7)
lemma q16:Y eb X 9 [bL]:=b4 dn (H ak3) qc (b3 (G al4) q15)
lemma q17:Y eb X 9 []:=b4 bL (F al4) Qv (b3 (I al4) q16)
lemma Y3:a5 eb 9:=b7 (j5 q17)
lemma N4:a5 pw 9:=b7 (V (H al4) (a4 Y3))
lemma oY:a3 eo lf lm di 32 32 9 [] Ig aa0=true:=by decide +kernel
lemma q18:N eo aa0 9:=c4 (F (I q5)) (E y1 a1) oY
lemma Y4:N eo aa9 9:=V (G (G (I c7))) q18
lemma q19:Y eo ac4 9 []:=l9 [] (b8 (G am4) Y4)
lemma q1a:Y eo ac5 9 []:=l9 [] (b8 (G an0) Y4)
lemma q1b:N ft ab3 8:=V (F (G (I c7))) A8
lemma oZ:a3 eo lf lm di 32 32 9 [dn] Ih ab3=true:=by decide +kernel
lemma q1c:Y eo ab3 9 [dn]:=a9 (I (I q5)) (E q1b a1) oZ
lemma pA:a3 eo lf lm di fd 0x8629249238e3 9 af3 Ii aa1=true:=by decide +kernel
lemma q1d:Y eo aa1 9 af3:=a9 (H (I q5)) (E (a8 4094 y4) (E (a8 4094 H4) (E (a8 4094 y3) (E Pq (E I0 (E u8 (E u9 (E (a8 4094 p9) a1)))))))) pA
lemma q1e:Y eo aa1 9 [dn]:=b4 bL (G am3) q1c (b3 (H al8) q1d)
lemma q1f:Y eo aa1 9 []:=b4 dn (F am3) q1a (b3 (F al3) q1e)
lemma E2:N eo aa1 9:=j5 q1f
lemma Y5:N eo aa4 9:=V (I (G (I c7))) E2
lemma q1g:Y eo ab8 9 [dn]:=l9 [dn] (b8 (H (G (I c7))) Y5)
abbrev ap3:=F (I c7)
lemma Y6:N vd St 4:=V (G ap3) f5
lemma pB:a3 eo lf lm di fd 0x8e49249218a2 9 af3 Ij St=true:=by decide +kernel
lemma q1h:Y eo St 9 af3:=a9 (G (H q5)) (E X0 (E t9 (E C1 (E Po (E Bb (E Y6 (E s0 (E (a8 4093 y5) a1)))))))) pB
lemma q1i:Y eo St 9 [dn]:=b4 bL (G ak7) q1g (b3 (H al8) q1h)
lemma q1j:Y eo St 9 []:=b4 dn (F ap3) q19 (b3 (F al3) q1i)
lemma Y7:N eo St 9:=j5 q1j
lemma Rc:N zk ab2 9:=V (I ap3) Y7
lemma Rd:N iz aa2 9:=V (H ap3) M5
lemma q1k:N mu ab2 9:=V (G (I (I c7))) Rd
lemma Re:N ov ab2 8:=V (F (I (I c7))) B1
lemma Rf:N kr ab2 7:=V (I (I (I c7))) C1
lemma q1l:N po ab2 7:=V (H (I (I c7))) C5
abbrev Fw:=j4 b5 fv Ik ab2
noncomputable abbrev mM:=v8 b5 fv gp dp jq
abbrev vS:List h9:=[⟨0,AX L7 (f1 Fw),Fw⟩]
lemma pC:vS.all (mM 14)=true:=by decide +kernel
lemma q1m:Y b5 ab2 14 ab2:=C8 (F (H q5)) (E Pw (E (a8 3583 N4) (E Rc (E q1k (E Pi (E Px (E Re (E Rf (E (a8 3583 N2) (E q1l (E (a8 3583 y3) (E (a8 3583 M7) (E Qb a1))))))))))))) pC
lemma Rg:N zj aa6 4:=V (G (H (I c7))) s0
lemma pD:a3 su 3255044257 34922299458 gb ew 0x9658a1865 10 [] Il aa8=true:=by decide +kernel
lemma Rh:N su aa8 10:=c4 (I (H q5)) (E (b8 ak4 P6) (E W1 (E A8 (E F1 (E (b8 ak6 M4) (E (b8 ak4 Rg) a1)))))) pD
lemma Ri:N vx ad3 10:=V (F (H (I c7))) Rh
lemma q1n:Y b5 ad3 14 ad3:=g4 g0 g5 (I (H (I c7))) Ri
lemma q1o:Y b5 ac3 14 ac3:=g4 g0 g5 (H (H (I c7))) Qi
lemma q1p:N iz ac3 10:=V (G (G (H c7))) Wi
lemma pE:a3 mt 11814731817 wg dr 32 32 11 [] Im ac3=true:=by decide +kernel
lemma q1q:N mt ac3 11:=c4 (H (H q5)) (E q1p a1) pE
lemma Rj:N mt ae4 11:=V (F (G (H c7))) q1q
lemma q1r:Y b5 ae4 14 ae4:=g4 g0 g5 (I (G (H c7))) Rj
lemma q1s:Y b5 aa8 14 aa8:=g4 g0 g5 (H (G (H c7))) F2
lemma q1t:Y b5 ac8 14 ac8:=g4 g0 g5 (G (F (H c7))) (b8 (H an2) Q2)
lemma q1u:Y b5 ad6 14 ad6:=g4 g0 g5 (F (F (H c7))) Qj
lemma Rk:N lx aa6 8:=V (I (F (H c7))) y2
lemma Rl:N jf aa6 8:=V (H (F (H c7))) B1
lemma Y8:N nn aa6 6:=V (G (I (H c7))) t9
lemma q1v:N mm aa5 9:=V (F (I (H c7))) M3
lemma pF:a3 eg fr fl ds 2080 2080 10 [] In aa5=true:=by decide +kernel
lemma q1w:Y eg aa5 10 []:=a9 (G (G q6)) (E Pu (E q1v a1)) pF
lemma q1x:N mf ad3 8:=V (I (I (H c7))) A8
lemma pG:a3 eg fr fl ds 32 33 10 [aN] Io ad3=true:=by decide +kernel
lemma q1y:Y eg ad3 10 [aN]:=a9 (F (G q6)) (E q1x a1) pG
lemma q1z:N md ac2 8:=V (H (I (H c7))) x2
lemma pH:a3 ev iu ja di 32 32 9 [] Ip ac2=true:=by decide +kernel
lemma q1A:N ev ac2 9:=c4 (I (G q6)) (E q1z a1) pH
lemma q1B:N ml ac3 9:=V (G (H (H c7))) q1A
lemma pI:a3 eg fr fl ds 32 32 10 [ea,aN] Iq ac3=true:=by decide +kernel
lemma q1C:Y eg ac3 10 [ea,aN]:=a9 (H (G q6)) (E q1B a1) pI
lemma q1D:N lj aa8 8:=V (F (H (H c7))) A8
lemma pJ:a3 eg fr fl ds 32 33 10 aj4 Ir aa8=true:=by decide +kernel
lemma q1E:Y eg aa8 10 aj4:=a9 (G (F q6)) (E q1D a1) pJ
lemma q1F:N mf ac8 8:=V (I (H (H c7))) A8
lemma pK:a3 eg fr fl ds 32 33 10 ai9 Is ac8=true:=by decide +kernel
lemma q1G:Y eg ac8 10 ai9:=a9 (F (F q6)) (E q1F a1) pK
lemma q1H:N lj ad6 8:=V (H (H (H c7))) x2
lemma pL:a3 eg fr fl ds 32 33 10 ah3 It ad6=true:=by decide +kernel
lemma q1I:Y eg ad6 10 ah3:=a9 (I (F q6)) (E q1H a1) pL
lemma N5:a5 lj 7:=b7 (V (G (G (G e3))) (a4 w8))
lemma Y9:a5 mf 7:=b7 (V (F (G (G e3))) (a4 w8))
lemma A9:a5 gc 5:=b7 (V (I (G (G e3))) (a4 F6))
lemma pM:a3 kg 1073875968 55834661184 iw 32 32 6 [] Iu St=true:=by decide +kernel
abbrev ao4:=a8 4093 A9
lemma B0:N kg St 6:=c4 (H (F q6)) (E ao4 a1) pM
lemma q1J:N tf aa6 6:=V (H (G (G e3))) B0
lemma q1K:N 10488360 aa6 4:=V (G (F (G e3))) s0
lemma Rm:a5 15978240 7:=b7 (V (F (F (G e3))) (a4 p9))
lemma H6:a5 oy 5:=b7 (V (I (F (G e3))) (a4 F6))
lemma q1L:a5 9439524 3:=b7 (V (H (F (G e3))) (a4 y7))
lemma q1M:a5 uq 5:=b7 (V (G (I (G e3))) (a4 l4))
lemma q1N:a5 7341852 5:=b7 (V (F (I (G e3))) (a4 l4))
lemma pN:a3 pv 1073876017 51539677248 el 32 32 6 [] Iv X=true:=by decide +kernel
lemma Z0:a5 pv 6:=i8 (G (I q6)) (E A9 a1) pN
lemma q1O:a5 15974460 6:=b7 (V (I (I (G e3))) (a4 Z0))
lemma N6:a5 lw 5:=b7 (V (H (I (G e3))) (a4 l4))
lemma q1P:a5 44023417449 4:=b7 (V (G (H (G e3))) (a4 Q0))
lemma pO:a3 oi 9663842345 34359743040 iw 2080 2144 6 [] Iw X=true:=by decide +kernel
lemma N7:a5 oi 6:=i8 (F (I q6)) (E N6 (E q1P a1)) pO
lemma Rn:a5 14913080 6:=b7 (V (F (H (G e3))) (a4 N7))
lemma pP:a3 pl 3312696 12665604 di et 0x218628a48a0 8 [] Ix X=true:=by decide +kernel
lemma Ro:a5 pl 8:=i8 (I (I q6)) (E Rm (E H6 (E q1L (E q1M (E q1N (E q1O (E Rn a1))))))) pP
lemma q1Q:a5 fx 8:=b7 (V (I (H (G e3))) (a4 Ro))
lemma E3:a5 nn 5:=b7 (V (H (H (G e3))) (a4 l4))
lemma N8:a5 sg 5:=b7 (V (G (G (F e3))) (a4 l4))
lemma q1R:N 11534380 aa1 4:=V (F (G (F e3))) s0
lemma Rp:a5 10918505 6:=b7 (V (I (G (F e3))) (a4 N7))
lemma H7:N 2275 St 4:=V (H (G (F e3))) s0
lemma pQ:a3 yy 33557681 822083650 el gk xv 6 [] Iy St=true:=by decide +kernel
lemma q1S:N yy St 6:=c4 (H (I q6)) (E s0 (E (a8 4093 Q0) (E H7 a1))) pQ
lemma q1T:N 11799405 aa1 6:=V (G (F (F e3))) q1S
lemma pR:a3 sc 3573801 8409924 di ey 0x218638a2 8 [] Iz aa1=true:=by decide +kernel
lemma Rq:N sc aa1 8:=c4 (G (H q6)) (E (a8 4094 E3) (E (a8 4094 N8) (E q1R (E (a8 4094 Rp) (E q1T a1))))) pR
lemma q1U:N ko aa6 8:=V (F (F (F e3))) Rq
lemma pS:a3 eg fr fl ds et 0x218659638a2 10 [63,4032,ea,du,ed,aN] Ja aa6=true:=by decide +kernel
lemma q1V:Y eg aa6 10 [63,4032,ea,du,ed,aN]:=a9 (F (H q6)) (E (a8 2047 N5) (E (a8 2047 Y9) (E q1J (E Rg (E q1K (E (a8 2047 q1Q) (E q1U a1))))))) pS
lemma q1W:Y eg aa6 10 ah3:=b4 ed (I (F (F e3))) q1I (b3 (H (F (F e3))) q1V)
lemma q1X:Y eg aa6 10 ai9:=b4 4032 (G (I (F e3))) q1G (b3 (F (I (F e3))) q1W)
lemma q1Y:Y eg aa6 10 aj4:=b4 63 (I (I (F e3))) q1E (b3 (H (I (F e3))) q1X)
lemma q1Z:Y eg aa6 10 [ea,aN]:=b4 du (G (H (F e3))) q1C (b3 (F (H (F e3))) q1Y)
lemma q20:Y eg aa6 10 [aN]:=b4 ea (I (H (F e3))) q1y (b3 (H (H (F e3))) q1Z)
lemma Rr:N iy ad2 8:=V (G (G (I e3))) x2
lemma pT:a3 eg fr fl ds 32 33 10 af8 Jb ad2=true:=by decide +kernel
lemma q21:Y eg ad2 10 af8:=a9 (I (H q6)) (E Rr a1) pT
lemma q22:N nt ad8 8:=V (F (G (I e3))) x2
lemma pU:a3 eg fr fl ds 32 33 10 ai0 Jc ad8=true:=by decide +kernel
lemma q23:Y eg ad8 10 ai0:=a9 (H (H q6)) (E q22 a1) pU
lemma q24:N iy ab3 8:=V (I (G (I e3))) A8
lemma pV:a3 eg fr fl ds 32 33 10 af4 Jd ab3=true:=by decide +kernel
lemma q25:Y eg ab3 10 af4:=a9 (G (G q7)) (E q24 a1) pV
lemma pW:a3 eg fr fl ds 32 33 10 ai4 Je ab8=true:=by decide +kernel
lemma q26:Y eg ab8 10 ai4:=a9 (F (G q7)) (E Pv a1) pW
lemma E4:a5 jm 5:=b7 (V (H (G (I e3))) (a4 k5))
lemma E5:a5 jk 5:=b7 (V (G (F (I e3))) (a4 k5))
lemma E6:a5 ll 5:=b7 (V (F (F (I e3))) (a4 k5))
lemma H8:a5 iy 7:=b7 (V (I (F (I e3))) (a4 w8))
lemma Rs:N 6293016 aa4 4:=V (H (F (I e3))) r0
lemma q27:N eu aa4 4:=V (G (I (I e3))) s0
lemma q28:N ve aa4 4:=V (F (I (I e3))) m5
lemma N9:a5 nt 7:=b7 (V (I (I (I e3))) (a4 w8))
lemma Z1:a5 sw 6:=b7 (V (H (I (I e3))) (a4 C2))
lemma Rt:a5 pk 5:=b7 (V (G (H (I e3))) (a4 l4))
lemma q29:a5 ub 3:=b7 (V (F (H (I e3))) (a4 F3))
lemma C3:a5 gz 5:=b7 (V (I (H (I e3))) (a4 k5))
lemma pX:a3 ev iu ja di ew 0x822922862 8 [] Jf X=true:=by decide +kernel
lemma E7:a5 ev 8:=i8 (I (G q7)) (E y5 (E Z1 (E Rt (E q29 (E C3 (E N2 a1)))))) pX
lemma Ru:a5 ml 8:=b7 (V (H (H (I e3))) (a4 E7))
lemma pY:a3 eg fr fl ds ei 0x218a59658a4924 10 [63,4032,ea,du,aN,bR] Jg aa4=true:=by decide +kernel
lemma q2a:Y eg aa4 10 [63,4032,ea,du,aN,bR]:=a9 (H (G q7)) (E (a8 3071 E4) (E (a8 3071 E5) (E (a8 3071 E6) (E (a8 3071 H8) (E Rs (E q27 (E q28 (E (a8 3071 N9) (E (a8 3071 Ru) a1))))))))) pY
abbrev an6:=G (H e3)
lemma q2b:Y eg aa4 10 ai4:=b4 4032 (G an6) q26 (b3 (F an6) q2a)
lemma q2c:Y eg aa4 10 af4:=b4 63 (H an3) q25 (b3 (I an6) q2b)
abbrev am6:=F (H e3)
lemma q2d:Y eg aa4 10 ai0:=b4 du (H an6) q23 (b3 (G am6) q2c)
lemma q2e:Y eg aa4 10 af8:=b4 ea (F am6) q21 (b3 (I am6) q2d)
lemma q2f:N ko ab2 9:=V (H am6) P8
lemma q2g:N 5326080 St 4:=V (G (I (H e3))) P4
lemma q2h:N 1597824 St 4:=V (F (I (H e3))) P4
lemma q2i:N uf St 6:=V (I (I (H e3))) k4
lemma pZ:a3 nz 8590101504 55834657536 el 32 32 7 [] Jh St=true:=by decide +kernel
lemma O0:N nz St 7:=c4 (G (F q7)) (E Wo a1) pZ
lemma Rv:N 124830 St 7:=V (H (I (H e3))) O0
lemma qA:a3 L0 3179672 4809478 di fd 0x8629249228a2 9 [] Ji St=true:=by decide +kernel
lemma Rw:N L0 St 9:=c4 (F (F q7)) (E Wl (E Qd (E Qe (E q2g (E q2h (E Bc (E q2i (E Rv a1)))))))) qA
lemma Z2:N ke St 9:=V (G (H (H e3))) Rw
lemma q2j:N ml ab2 9:=V (F (H (H e3))) Z2
lemma qB:a3 eg fr fl ds 2080 2080 10 ah1 Jj ab2=true:=by decide +kernel
lemma q2k:Y eg ab2 10 ah1:=a9 (I (F q7)) (E q2f (E q2j a1)) qB
lemma q2l:N gg aa5 9:=V (I (H (H e3))) Pt
lemma q2m:Y gg ad0 9 []:=l9 [] (b8 al2 q2l)
lemma q2n:N od ab6 8:=V (H (H (H e3))) X6
lemma qC:a3 gg nl nf di 32 32 9 [aN] Jk ab6=true:=by decide +kernel
lemma q2o:Y gg ab6 9 [aN]:=a9 (H (F q7)) (E q2n a1) qC
abbrev ap4:=G (G d0)
lemma q2p:N 374865920 aa9 4:=V (G ap4) f5
lemma q2q:N tw ab0 4:=V (F ap4) f5
lemma qD:a3 gz 34604160 340263168 jb 2080 2210 7 [] Jl ad1=true:=by decide +kernel
lemma C4:N gz ad1 7:=c4 (G (I q7)) (E (b8 (I ap4) q2p) (E (b8 (H ap4) q2q) a1)) qD
lemma q2r:N kk ad3 7:=V (G (F (G d0))) C4
lemma qE:a3 od 11844878336 35047616512 fh 32 32 8 [] Jm ad3=true:=by decide +kernel
lemma q2s:N od ad3 8:=c4 (F (I q7)) (E q2r a1) qE
lemma qF:a3 gg nl nf di 32 32 9 ae5 Jn ad3=true:=by decide +kernel
lemma q2t:Y gg ad3 9 ae5:=a9 (I (I q7)) (E q2s a1) qF
lemma q2u:N oo ab5 8:=V (F (F (G d0))) x2
lemma qG:a3 gg nl nf di 32 32 9 ae7 Jo ab5=true:=by decide +kernel
lemma q2v:Y gg ab5 9 ae7:=a9 (H (I q7)) (E q2u a1) qG
lemma E8:a5 lk 5:=b7 (V (I (F (G d0))) (a4 k5))
lemma Rx:N wi aa3 4:=V (H (F (G d0))) f5
abbrev am7:=I (G d0)
lemma Ry:N xg aa3 4:=V (G am7) u8
lemma Rz:N vy aa3 6:=V (F am7) u9
lemma qH:a3 gg nl nf di ew 0x8a2924923 9 ai7 Jp aa3=true:=by decide +kernel
lemma q2w:Y gg aa3 9 ai7:=a9 (G (H q7)) (E (a8 4091 E8) (E Rx (E Ry (E H3 (E X3 (E Rz a1)))))) qH
lemma q2x:Y gg aa3 9 ae7:=b4 dt (I am7) q2v (b3 (H am7) q2w)
abbrev al5:=H (G d0)
lemma q2y:Y gg aa3 9 ae5:=b4 bR (G al5) q2t (b3 (F al6) q2x)
lemma q2z:Y gg aa3 9 [aN]:=b4 dq (F al5) q2o (b3 (H ak7) q2y)
lemma q2A:Y gg aa3 9 []:=b4 aN (I al5) q2m (b3 ak2 q2z)
lemma q2B:N gg aa3 9:=j5 q2A
lemma q2C:N fx aa3 9:=V (H al5) q2B
lemma qI:a3 eg fr fl ds 32 32 10 ag0 Jq aa3=true:=by decide +kernel
lemma q2D:Y eg aa3 10 ag0:=a9 (F (H q7)) (E q2C a1) qI
lemma Sa:N ph aa1 4:=V (G (G (F d0))) f5
lemma O1:a5 jl 5:=b7 (V (F (G (F d0))) (a4 k5))
lemma q2E:N ko aa1 8:=V (I (G (F d0))) Rq
lemma qJ:a3 eg fr fl ds fd 0x8649259628a2 10 ah9 Jr aa1=true:=by decide +kernel
lemma q2F:Y eg aa1 10 ah9:=a9 (I (H q7)) (E (a8 4094 H8) (E (a8 4094 N5) (E (a8 4094 N9) (E Sa (E M4 (E (a8 4094 E6) (E (a8 4094 O1) (E q2E a1)))))))) qJ
lemma qK:a3 eg fr fl ds 32 32 10 ag7 Js St=true:=by decide +kernel
lemma q2G:Y eg St 10 ag7:=a9 (H (H q7)) (E P8 a1) qK
lemma q2H:a5 ti 5:=b7 (V (H (G (F d0))) (a4 l4))
lemma q2I:a5 13312050 3:=b7 (V (G (F (F d0))) (a4 X4))
lemma q2J:a5 rp 4:=b7 (V (F (F (F d0))) (a4 p8))
lemma q2K:a5 s2 5:=b7 (V (I (F (F d0))) (a4 l4))
lemma Z3:a5 sh 5:=b7 (V (H (F (F d0))) (a4 l4))
lemma q2L:a5 s5 5:=b7 (V (G (I (F d0))) (a4 l4))
lemma qL:a3 sn 166057 12866 el 32 32 6 [] Jt X=true:=by decide +kernel
lemma O2:a5 sn 6:=i8 (G (G q8)) (E k5 a1) qL
lemma Sb:a5 ka 6:=b7 (V (F (I (F d0))) (a4 O2))
lemma Sc:a5 yr 6:=b7 (V (I (I (F d0))) (a4 C2))
abbrev mJ:=j4 eg fr Ju X
noncomputable abbrev U8:=v8 eg fr fl ds sd
abbrev V3:=n5 ds sd zv 10 [63,4032,ea,aN,dq,bL,bR] eg mJ
lemma cS:(V3.take 2).all (U8 10)=true:=by decide +kernel
lemma cT:(V3.drop 2).all (U8 10)=true:=by decide +kernel
lemma qM:V3.all (U8 10)=true:=B2 cS cT
lemma q2M:Y eg X 10 [63,4032,ea,aN,dq,bL,bR]:=a9 (F (G q8)) (E (a4 O1) (E (a4 H8) (E (a4 N5) (E (a4 N9) (E (a4 Y9) (E (a4 E5) (E (a4 q2H) (E (a4 q2I) (E (a4 q2J) (E (a4 q2K) (E (a4 Z3) (E (a4 q2L) (E (a4 Sb) (E (a4 Sc) a1)))))))))))))) qM
lemma q2N:Y eg X 10 ag7:=b4 4032 (I an5) q2G (b3 (H (I (F d0))) q2M)
abbrev al7:=H (F d0)
lemma q2O:Y eg X 10 ah9:=b4 63 (G al0) q2F (b3 (G al7) q2N)
lemma q2P:Y eg X 10 ag0:=b4 ea (F al7) q2D (b3 (I al7) q2O)
abbrev al1:=G (I d0)
lemma q2Q:Y eg X 10 ah1:=b4 dq (H al7) q2k (b3 (G al1) q2P)
lemma q2R:Y eg X 10 af8:=b4 bL (F al4) q2e (b3 (F al1) q2Q)
lemma q2S:Y eg X 10 [aN]:=b4 bR (I al1) q20 (b3 (H al1) q2R)
lemma q2T:Y eg X 10 []:=b4 aN (F ak3) q1w (b3 ak2 q2S)
lemma Z4:a5 eg 10:=b7 (j5 q2T)
lemma H9:a5 jn 5:=b7 (V (G (F (I d0))) (a4 k5))
lemma q2U:N ur ab0 5:=V (F (F (I d0))) Bd
lemma qN:a3 jz 33947648 835268608 0x7ffffff 0 0 6 [] Jv aa0=true:=by decide +kernel
lemma O3:N jz aa0 6:=c4 (I (G q8)) a1 qN
lemma q2V:N jz ab0 6:=V (I (F (I d0))) O3
lemma qO:a3 tc 166912 yq iw 0 0 6 [] Jw St=true:=by decide +kernel
lemma Z5:N tc St 6:=c4 (H (G q8)) a1 qO
lemma qP:a3 yp 166969 yq ee 32 32 7 [] Jx St=true:=by decide +kernel
lemma q2W:N yp St 7:=c4 (G (F q8)) (E Z5 a1) qP
lemma q2X:N 971477049 ab0 7:=V (H (F (I d0))) q2W
lemma qQ:a3 fc kl jj dr et 0x238e18a38e3 9 [] Jy ab0=true:=by decide +kernel
lemma q2Y:Y fc ab0 9 []:=a9 (F (F q8)) (E (a8 4087 H9) (E (a8 4087 y3) (E q2U (E q2V (E q2X (E (a8 4087 O1) (E (a8 4087 E6) a1))))))) qQ
lemma O4:a5 pm 5:=b7 (V (G (I (I d0))) (a4 k5))
lemma qR:a3 yz uk 818487296 el 32 32 6 [] Jz St=true:=by decide +kernel
lemma q2Z:N yz St 6:=c4 (I (F q8)) (E y6 a1) qR
lemma Sd:N zh St 7:=V (F (I (I d0))) C1
lemma qS:a3 uz 33950848 835268672 eh gl 0x8218a2 8 [] Ka St=true:=by decide +kernel
lemma Se:N uz St 8:=c4 (H (F q8)) (E (a8 4093 O4) (E (a8 4093 y5) (E q2Z (E Sd a1)))) qS
lemma q30:N td aa1 8:=V (I (I (I d0))) Se
lemma qT:a3 fc kl jj dr gl 0x8e38e0 9 [du] Kb aa1=true:=by decide +kernel
lemma q31:Y fc aa1 9 [du]:=a9 (G (I q8)) (E q30 (E (a8 4094 E4) (E (a8 4094 E6) (E (a8 4094 O1) a1)))) qT
lemma qU:a3 pg 33816593 290009090 iw 32 32 7 [] Kc aa0=true:=by decide +kernel
lemma Sf:N pg aa0 7:=c4 (F (I q8)) (E m0 a1) qU
lemma q32:N tf aa0 7:=V (H (I (I d0))) Sf
lemma qV:a3 fc kl jj dr 2080 2209 9 [63,du] Kd aa0=true:=by decide +kernel
lemma q33:Y fc aa0 9 [63,du]:=a9 (I (I q8)) (E q32 (E V6 a1)) qV
lemma qW:a3 fc kl jj dr 32 34 9 aj9 Ke aa5=true:=by decide +kernel
lemma q34:Y fc aa5 9 aj9:=a9 (H (I q8)) (E Qm a1) qW
lemma qX:a3 fc kl jj dr 32 33 9 aj0 Kf ab2=true:=by decide +kernel
lemma q35:Y fc ab2 9 aj0:=a9 (G (H q8)) (E Rf a1) qX
lemma q36:N ts St 4:=V (G (H (I d0))) f5
lemma qY:a3 rp 166912 939590144 jb 32 32 5 [] Kg St=true:=by decide +kernel
lemma q37:N rp St 5:=c4 (F (H q8)) (E q36 a1) qY
lemma q38:N tr aa1 5:=V (F (H (I d0))) q37
lemma q39:N 503439390 aa1 6:=V (I (H (I d0))) B0
lemma qZ:a3 pd 36732952 zl eh ey ym 8 [] Kh aa1=true:=by decide +kernel
lemma q3a:N pd aa1 8:=c4 (I (H q8)) (E (a8 4094 E6) (E Wa (E Sa (E q38 (E q39 a1))))) qZ
lemma q3b:N td aa6 8:=V (H (H (I d0))) q3a
lemma rA:a3 fc kl jj dr 32 32 9 ai5 Ki aa6=true:=by decide +kernel
lemma q3c:Y fc aa6 9 ai5:=a9 (H (H q8)) (E q3b a1) rA
lemma q3d:N ur aa3 5:=V (G (G (H d0))) Bd
lemma q3e:N 971476992 aa3 6:=V (F (G (H d0))) Z5
lemma rB:a3 fc kl jj dr ew 0x8e28e38e3 9 ag8 Kj aa3=true:=by decide +kernel
lemma q3f:Y fc aa3 9 ag8:=a9 (G (G q9)) (E (a8 4091 H9) (E (a8 4091 E5) (E (a8 4091 E8) (E q3d (E q3e (E (a8 4091 E4) a1)))))) rB
lemma Sg:a5 9318435 4:=b7 (V (I (G (H d0))) (a4 p8))
lemma q3g:a5 rr 4:=b7 (V (H (G (H d0))) (a4 p8))
lemma rC:a3 fc kl jj dr ew 0x9248e38e3 9 [63,ea,du,ed,aN,dq,bR] Kk X=true:=by decide +kernel
lemma q3h:Y fc X 9 [63,ea,du,ed,aN,dq,bR]:=a9 (F (G q9)) (E (a4 E4) (E (a4 H9) (E (a4 E8) (E (a4 E6) (E (a4 Sg) (E (a4 q3g) a1)))))) rC
lemma q3i:Y fc X 9 ag8:=b4 ea (F al7) q3f (b3 (G (F (H d0))) q3h)
lemma q3j:Y fc X 9 ai5:=b4 bR (I al1) q3c (b3 (F (F (H d0))) q3i)
lemma q3k:Y fc X 9 aj0:=b4 dq (H al7) q35 (b3 (I (F (H d0))) q3j)
lemma q3l:Y fc X 9 aj9:=b4 aN (F ak3) q34 (b3 (H (F (H d0))) q3k)
abbrev ao5:=I (H d0)
lemma q3m:Y fc X 9 [63,du]:=b4 ed (G ao5) q33 (b3 (F ao5) q3l)
lemma q3n:Y fc X 9 [du]:=b4 63 (G al0) q31 (b3 (I ao5) q3m)
lemma q3o:Y fc X 9 []:=b4 du (I al0) q2Y (b3 (G ao0) q3n)
lemma q3p:a5 fc 9:=b7 (j5 q3o)
lemma Z6:a5 ny 5:=b7 (V (H ao5) (a4 k5))
lemma Sh:a5 ix 7:=b7 (V (G (H (H d0))) (a4 w8))
lemma rD:a3 yx 33950897 835268674 dr ew 0x8e38638e1 9 [] Kl X=true:=by decide +kernel
lemma q3q:a5 yx 9:=i8 (I (G q9)) (E w8 (E Z6 (E O4 (E Sh (E E5 (E E8 a1)))))) rD
lemma Si:a5 15179328 7:=b7 (V (F (H (H d0))) (a4 p9))
lemma Sj:a5 nq 6:=b7 (V (I (H (H d0))) (a4 Z0))
lemma q3r:a5 6657625 6:=b7 (V (H (H (H d0))) (a4 O2))
lemma rE:a3 15179385 2526265 12653120 eh ey 0x21861860 8 [] Km X=true:=by decide +kernel
lemma q3s:a5 15179385 8:=i8 (H (G q9)) (E Si (E Rp (E Rn (E Sj (E q3r a1))))) rE
lemma Sk:a5 zm 8:=b7 (V (G (G (G e7))) (a4 E7))
lemma q3t:a5 9701696 3:=b7 (V (F (G (G e7))) (a4 F3))
lemma q3u:a5 9586944 3:=b7 (V (I (G (G e7))) (a4 y7))
lemma q3v:a5 rz 3:=b7 (V (H (G (G e7))) (a4 y7))
lemma q3w:a5 um 5:=b7 (V (G (F (G e7))) (a4 F6))
lemma Sl:a5 ug 5:=b7 (V (F (F (G e7))) (a4 l4))
lemma Sm:a5 5592405 6:=b7 (V (I (F (G e7))) (a4 C2))
lemma rF:a3 54093 32777 21316 lq 0 0 3 [] Kn X=true:=by decide +kernel
lemma Z7:a5 54093 3:=i8 (G (F q9)) a1 rF
lemma q3x:a5 822287424 3:=b7 (V (H (F (G e7))) (a4 Z7))
lemma rG:a3 vb 134193 822153280 fh 32 32 4 [] Ko X=true:=by decide +kernel
lemma Sn:a5 vb 4:=i8 (F (F q9)) (E q3x a1) rG
lemma q3y:a5 220533 4:=b7 (V (G (I (G e7))) (a4 Sn))
lemma rH:a3 s3 1444913 12669252 ee jq L9 8 [] Kp X=true:=by decide +kernel
lemma O5:a5 s3 8:=i8 (I (F q9)) (E q3t (E Pn (E q3u (E q3v (E q3w (E E3 (E O4 (E N8 (E Sl (E H6 (E Sj (E Sm (E q3y a1))))))))))))) rH
lemma O6:a5 xu 8:=b7 (V (F (I (G e7))) (a4 O5))
lemma O7:a5 nv 6:=b7 (V (I (I (G e7))) (a4 C2))
lemma rI:a3 eo lf lm di ew 0x8a2861820 8 [] Kq X=true:=by decide +kernel
lemma q3z:a5 eo 8:=i8 (H (F q9)) (E w8 (E p9 (E O7 (E C2 (E y4 (E C3 a1)))))) rI
lemma q3A:a5 kb 8:=b7 (V (H (I (G e7))) (a4 q3z))
lemma rJ:a3 so 36080825 969486914 ef ei 0x238e28a28a1860 11 [] Kr X=true:=by decide +kernel
lemma Z8:a5 so 11:=i8 (G (I q9)) (E Z4 (E q3p (E q3q (E q3s (E Sk (E O6 (E q3A (E W7 (E Sh a1))))))))) rJ
lemma q3B:N lw aa6 6:=V (G (H (G e7))) u9
lemma q3C:N 664537575 aa6 9:=V (F (H (G e7))) E2
lemma q3D:N sc aa6 9:=V (I (H (G e7))) P8
abbrev Fx:=j4 b5 fv Ks aa6
noncomputable abbrev mN:=v8 b5 fv gp dp fd
abbrev vT:List h9:=[⟨0,AX 0x9249e29e4965 (f1 Fx),Fx⟩]
lemma rK:vT.all (mN 14)=true:=by decide +kernel
lemma q3E:Y b5 aa6 14 aa6:=C8 (F (I q9)) (E Rk (E Rl (E (a8 2047 N4) (E Y8 (E (a8 2047 Z8) (E q3B (E q3C (E q3D a1)))))))) rK
lemma q3F:Y b5 ae1 14 ae1:=g4 g0 g5 (H (H (G e7))) Qk
lemma q3G:a5 238551040 3:=b7 (V (G (G (F e7))) (a4 F3))
lemma rL:a3 tz 36700168 201850886 jb 32 35 7 [] Kt ab7=true:=by decide +kernel
lemma Z9:N tz ab7 7:=c4 (I (I q9)) (E (a8 3951 q3G) a1) rL
lemma q3H:N jm ab7 7:=V (F (G (F e7))) Z9
lemma So:N jk ab7 7:=V (I (G (F e7))) C4
lemma q3I:N jl ab7 7:=V (H (G (F e7))) Z9
lemma q3J:N mo ab7 7:=V (G (F (F e7))) Z9
lemma rM:a3 mm 35815480 952705026 di gl 0x8a28a2 10 [] Ku ab7=true:=by decide +kernel
lemma q3K:N mm ab7 10:=c4 (H (I q9)) (E q3H (E So (E q3I (E q3J a1)))) rM
lemma rN:a3 ga np me dy 32 32 11 [] Kv ab7=true:=by decide +kernel
lemma q3L:Y ga ab7 11 []:=a9 (G (H q9)) (E q3K a1) rN
lemma rO:a3 ga np me dy 0 0 11 [aN] Kw (B 1007)=true:=by decide +kernel
lemma q3M:Y ga (B 1007) 11 [aN]:=a9 (F (H q9)) a1 rO
lemma Sp:a5 xx 4:=b7 (V (F (F (F e7))) (a4 p8))
lemma rP:a3 xw 3222536193 4295520262 el 32 33 6 [] Kx aa3=true:=by decide +kernel
lemma q3N:N xw aa3 6:=c4 (I (H q9)) (E (a8 4091 Sp) a1) rP
lemma q3O:N 477216796 aa0 6:=V (I (F (F e7))) q3N
lemma rQ:a3 62415 32905 29510 iw 32 31 6 [] Ky St=true:=by decide +kernel
lemma Aa:N 62415 St 6:=c4 (H (H q9)) (E k4 a1) rQ
lemma q3P:N 511303680 aa0 6:=V (H (F (F e7))) Aa
lemma rR:a3 pd 36732952 zl eh ey 0x238e38a3 10 [] Kz ab1=true:=by decide +kernel
lemma q3Q:N pd ab1 10:=c4 (G (G n8)) (E (b8 ak9 q3O) (E r3 (E (b8 ak9 V8) (E (b8 ak9 Ph) (E (b8 ak9 q3P) a1))))) rR
lemma rS:a3 ga np me dy 32 32 11 af8 La ab1=true:=by decide +kernel
lemma q3R:Y ga ab1 11 af8:=a9 (F (G n8)) (E q3Q a1) rS
lemma q3S:Y ga ab1 11 [aN]:=b4 bR (G (I (F e7))) q3M (b3 (H al1) q3R)
lemma q3T:N tk ac0 7:=V (F (I (F e7))) F4
lemma q3U:N nr ac0 7:=V (I (I (F e7))) F4
lemma q3V:N 886259764 aa9 6:=V (H (I (F e7))) Aa
lemma q3W:N 906190902 aa0 6:=V (G (H (F e7))) Aa
lemma rT:a3 fg mi lg fq ey 0x238e28a2 10 [] Lb ac0=true:=by decide +kernel
lemma q3X:N fg ac0 10:=c4 (I (G n8)) (E Bf (E q3T (E q3U (E (b8 (F (H (F e7))) q3V) (E (b8 (I (H (F e7))) q3W) a1))))) rT
lemma rU:a3 ga np me dy 32 32 11 aj1 Lc ac0=true:=by decide +kernel
lemma q3Y:Y ga ac0 11 aj1:=a9 (H (G n8)) (E q3X a1) rU
lemma q3Z:N mm aa0 9:=V (H (H (F e7))) M8
lemma Sq:N wh aa3 6:=V (G (G (I e7))) k4
lemma rV:a3 fj 34603024 zq lq 0 0 5 [] Ld aa1=true:=by decide +kernel
lemma q40:N fj aa1 5:=c4 (G (F n8)) a1 rV
lemma q41:N ip aa3 5:=V (F (G (I e7))) q40
lemma rW:a3 lx 3222667264 38663647232 el gk 0x22861 8 [] Le aa3=true:=by decide +kernel
lemma Sr:N lx aa3 8:=c4 (F (F n8)) (E X2 (E Sq (E q41 a1))) rW
lemma q42:N tg aa0 8:=V (I (G (I e7))) Sr
lemma rX:a3 fg mi lg fq 32 33 9 [] Lf ab7=true:=by decide +kernel
lemma q43:Y fg ab7 9 []:=a9 (I (F n8)) (E So a1) rX
lemma q44:N nr ad6 7:=V (H (G (I e7))) r3
lemma rY:a3 fg mi lg fq 32 33 9 [aN] Lg ad6=true:=by decide +kernel
lemma q45:Y fg ad6 9 [aN]:=a9 (H (F n8)) (E q44 a1) rY
lemma rZ:a3 fg mi lg fq 32 33 9 af8 Lh ac0=true:=by decide +kernel
lemma q46:Y fg ac0 9 af8:=a9 (G (I n8)) (E Bf a1) rZ
lemma sA:a3 fg mi lg fq 32 33 9 aj7 Li ab1=true:=by decide +kernel
lemma q47:Y fg ab1 9 aj7:=a9 (F (I n8)) (E r3 a1) sA
lemma Ss:N jk aa0 6:=V (G (F (I e7))) k4
lemma q48:N 920346624 aa0 6:=V (F (F (I e7))) O3
lemma sB:a3 fg mi lg fq et 0x228a4924924 9 ag1 Lj aa0=true:=by decide +kernel
lemma q49:Y fg aa0 9 ag1:=a9 (I (I n8)) (E Pd (E Pe (E f5 (E Qr (E Qg (E Ss (E q48 a1))))))) sB
lemma q4a:Y fg aa0 9 aj7:=b4 bL (I al8) q47 (b3 (I (F (I e7))) q49)
lemma q4b:Y fg aa0 9 af8:=b4 dn (G al3) q46 (b3 (H (F (I e7))) q4a)
lemma q4c:Y fg aa0 9 [aN]:=b4 bR (G al6) q45 (b3 (H al1) q4b)
lemma q4d:Y fg aa0 9 []:=b4 aN (H al6) q43 (b3 ak2 q4c)
lemma O8:N fg aa0 9:=j5 q4d
lemma q4e:a5 91542 3:=b7 (V (G (I (I e7))) (a4 Z7))
lemma q4f:a5 872631552 3:=b7 (V (F (I (I e7))) (a4 Z7))
lemma q4g:a5 637692288 4:=b7 (V (I (I (I e7))) (a4 W4))
lemma sC:a3 o8 uj yw di ew 0x8a28e3860 7 [] Lk X=true:=by decide +kernel
lemma q4h:a5 o8 7:=i8 (H (I n8)) (E Sb (E E5 (E q4e (E q4f (E p8 (E q4g a1)))))) sC
lemma q4i:a5 1022607420 7:=b7 (V (H (I (I e7))) (a4 q4h))
abbrev ap5:=H (I e7)
lemma q4j:N 511180830 aa0 8:=V (G ap5) Sr
lemma q4k:N mo aa0 6:=V (F ap5) k4
abbrev mK:=j4 ga np Ll aa0
noncomputable abbrev U9:=v8 ga np me dy gy
abbrev V4:=n5 dy gy 0x9249229238628a1 11 [aN,dn,bL] ga mK
lemma cU:(V4.take 2).all (U9 11)=true:=by decide +kernel
lemma cV:(V4.drop 2).all (U9 11)=true:=by decide +kernel
lemma sD:V4.all (U9 11)=true:=B2 cU cV
lemma q4l:Y ga aa0 11 ae6:=a9 (G (H n8)) (E q3Z (E q42 (E X1 (E O8 (E (a8 4079 q4i) (E V8 (E q4j (E q4k (E Qs (E Ss a1)))))))))) sD
lemma q4m:Y ga aa0 11 aj1:=b4 dn (G al3) q3Y (b3 (I ap5) q4l)
lemma q4n:Y ga aa0 11 [aN]:=b4 bL (I al8) q3S (b3 (H ap5) q4m)
lemma q4o:Y ga aa0 11 []:=b4 aN (H al6) q3L (b3 ak2 q4n)
lemma Su:N ga aa0 11:=j5 q4o
lemma Ab:N uy aa9 11:=V (G (G (H e7))) Su
lemma q4p:Y b5 ad1 14 ad1:=g4 g0 g5 (F (G (H e7))) (b8 (I ap4) Ab)
lemma q4q:N rd ac2 7:=V (I (G (H e7))) r3
lemma q4r:N km ac2 7:=V (H (G (H e7))) r3
lemma q4s:N oy aa9 6:=V (G (F (H e7))) m0
lemma Sv:N lv aa7 6:=V (F (F (H e7))) m0
lemma q4t:N ip ac2 7:=V (I (F (H e7))) r3
lemma sE:a3 js 2148663344 vn fq ey 0x228e38a2 10 [] Lm ac2=true:=by decide +kernel
lemma Sw:N js ac2 10:=c4 (F (H n8)) (E q4q (E q4r (E (b8 (H (F (H e7))) q4s) (E (b8 (G (I (H e7))) Sv) (E q4t a1))))) sE
lemma q4u:Y b5 ac2 14 ac2:=g4 g0 g5 (F (I (H e7))) Sw
lemma q4v:N nv aa4 7:=V (I (I (H e7))) O0
lemma q4w:N 369098774 aa4 4:=V (H (I (H e7))) f5
lemma sF:a3 eo lf lm di et 0x258a2864924 10 [] Ln ab1=true:=by decide +kernel
abbrev ap6:=H (H e7)
lemma Ac:N eo ab1 10:=c4 (I (H n8)) (E (a8 3055 C3) (E (a8 3055 y5) (E (a8 3055 l4) (E x2 (E r3 (E (b8 (G ap6) q4v) (E (b8 (G ap6) q4w) a1))))))) sF
lemma q4x:N eo ac5 10:=V (F ap6) Ac
lemma q4y:Y b5 ac5 14 ac5:=g4 g0 g5 (I ap6) q4x
lemma q4z:Y b5 ac4 14 ac4:=g4 g0 g5 (H ap6) (b8 (G am4) Ab)
lemma q4A:Y b5 ac0 14 ac0:=g4 g0 g5 (G (G (G d5))) Ql
lemma q4B:N 57996438966 aa9 11:=V (F (G (G d5))) Su
lemma sG:a3 vf 10774285496 56854405894 nx 2080 2145 13 [] Lo aa9=true:=by decide +kernel
lemma q4C:N vf aa9 13:=c4 (H (H n8)) (E Ab (E q4B a1)) sG
lemma q4D:Y b5 aa9 14 aa9:=g4 g0 g5 (I (G (G d5))) q4C
lemma q4E:N ox ac4 5:=V (H (G (G d5))) W9
lemma sH:a3 ju sl wy fh 32 34 8 [] Lp ac4=true:=by decide +kernel
lemma q4F:N ju ac4 8:=c4 (G (G n9)) (E q4E a1) sH
lemma Ad:N iq ab5 8:=V (G (F (G d5))) q4F
lemma sI:a3 ej iv im di 32 32 9 [] Lq ab5=true:=by decide +kernel
lemma q4G:Y ej ab5 9 []:=a9 (F (G n9)) (E Ad a1) sI
lemma q4H:N gc ac9 7:=V (F (F (G d5))) C4
lemma sJ:a3 ej iv im di 32 33 9 [ea] Lr ac9=true:=by decide +kernel
lemma q4I:Y ej ac9 9 [ea]:=a9 (I (G n9)) (E q4H a1) sJ
lemma sK:a3 wd ye 38654705990 fh 32 32 8 [] Ls aa8=true:=by decide +kernel
lemma q4J:N wd aa8 8:=c4 (H (G n9)) (E F1 a1) sK
lemma q4K:N iq ad5 8:=V (I (F (G d5))) q4J
lemma sL:a3 ej iv im di 32 32 9 [] Lt ad5=true:=by decide +kernel
lemma q4L:Y ej ad5 9 []:=a9 (G (F n9)) (E q4K a1) sL
lemma q4M:N ir ab8 7:=V (H (F (G d5))) F1
lemma sM:a3 ej iv im di 32 33 9 [aN] Lu ab8=true:=by decide +kernel
lemma q4N:Y ej ab8 9 [aN]:=a9 (F (F n9)) (E q4M a1) sM
abbrev ao6:=I (G d5)
lemma q4O:N 54761045184 ac1 8:=V (G ao6) P5
lemma sN:a3 ej iv im di 32 32 9 aj1 Lv ac1=true:=by decide +kernel
lemma q4P:Y ej ac1 9 aj1:=a9 (I (F n9)) (E q4O a1) sN
lemma Ae:N mz St 4:=V (F ao6) s0
lemma Sx:N jh St 4:=V (I ao6) m5
lemma sO:a3 vp 3221228721 51539607618 iw gk xv 6 [] Lw St=true:=by decide +kernel
lemma q4Q:N vp St 6:=c4 (H (F n9)) (E C6 (E Sx (E H7 a1))) sO
lemma sP:a3 ej iv im di gy 0x8a19248e3924924 9 [dt,aN,bL] Lx St=true:=by decide +kernel
lemma q4R:Y ej St 9 [dt,aN,bL]:=a9 (G (I n9)) (E Ae (E Wu (E H7 (E s0 (E P9 (E ao4 (E C6 (E Sx (E Wr (E q4Q a1)))))))))) sP
lemma q4S:Y ej St 9 aj1:=b4 dt (H ao6) q4P (b3 (G (H (G d5))) q4R)
lemma q4T:Y ej St 9 [aN]:=b4 bL (G ak7) q4N (b3 (H ap5) q4S)
lemma q4U:Y ej St 9 []:=b4 aN (G ao1) q4L (b3 ak2 q4T)
lemma Af:N ej St 9:=j5 q4U
lemma Ag:N ej aa1 9:=V (F (H (G d5))) Af
lemma q4V:Y ej ad4 9 [ea,dv]:=l9 [ea,dv] (b8 (I (H (G d5))) Ag)
lemma q4W:Y ej ac1 9 aj8:=l9 aj8 (b8 (H (H (G d5))) Af)
lemma Sy:a5 iq 6:=b7 (V (G (G (F d5))) (a4 H5))
lemma O9:a5 rh 5:=b7 (V (F (G (F d5))) (a4 l4))
lemma Ah:a5 lz 5:=b7 (V (I (G (F d5))) (a4 l4))
lemma Sz:N it aa2 4:=V (H (G (F d5))) s0
lemma Ta:N 2275 aa2 4:=V (G (F (F d5))) m5
lemma q4X:N ig aa2 4:=V (F (F (F d5))) u8
lemma q4Y:N mz aa2 4:=V (I (F (F d5))) u8
lemma Ai:N gc aa2 6:=V (H (F (F d5))) k4
lemma sQ:a3 ej iv im di fd 0x8a49249238e2 9 [63,4032,ea,dv] Ly aa2=true:=by decide +kernel
lemma q4Z:Y ej aa2 9 [63,4032,ea,dv]:=a9 (F (I n9)) (E (a8 4031 Sy) (E (a8 4031 O9) (E (a8 4031 Ah) (E Sz (E Ta (E q4X (E q4Y (E Ai a1)))))))) sQ
abbrev ap7:=I (F d5)
lemma q50:Y ej aa2 9 aj8:=b4 4032 (G ap7) q4W (b3 (F ap7) q4Z)
lemma q51:Y ej aa2 9 [ea,dv]:=b4 63 (H an9) q4V (b3 (I ap7) q50)
lemma q52:Y ej aa2 9 [ea]:=b4 dv (F an1) q4I (b3 (H ap7) q51)
abbrev an7:=H (F d5)
lemma q53:Y ej aa2 9 []:=b4 ea (G an7) q4G (b3 (F an7) q52)
lemma P0:N ej aa2 9:=j5 q53
lemma Aj:N gh aa4 9:=V (I an7) P0
lemma Tb:N ou aa4 9:=V (H an7) M3
lemma Tc:N 5059795 aa2 7:=V (G (G (I d5))) O0
lemma Ak:N zz aa2 4:=V (F (G (I d5))) f5
lemma Al:N te aa2 4:=V (I (G (I d5))) s0
lemma Td:N ue aa2 4:=V (H (G (I d5))) r0
lemma q54:N 4981952 aa2 4:=V (G (F (I d5))) t8
lemma Am:N rz aa2 4:=V (F (F (I d5))) t8
lemma Te:N ny aa2 6:=V (I (F (I d5))) k4
lemma Tf:N kq aa2 6:=V (H (F (I d5))) u9
lemma sR:a3 sn 166057 12866 el gk 0x228a0 7 [] Lz St=true:=by decide +kernel
lemma q55:N sn St 7:=c4 (I (I n9)) (E k4 (E P7 (E H7 a1))) sR
lemma Tg:N nq aa2 7:=V (G (I (I d5))) q55
lemma sS:a3 mj 396465 13185090 ee gy 0x8628a4924924921 9 [] Ma aa2=true:=by decide +kernel
lemma An:N mj aa2 9:=c4 (H (I n9)) (E Tc (E Ta (E Ak (E Al (E Td (E q54 (E Am (E Te (E Tf (E Tg a1)))))))))) sS
lemma Th:N th aa4 9:=V (F (I (I d5))) An
lemma P1:N kn aa4 4:=V (I (I (I d5))) m5
lemma Ti:N jz aa3 6:=V (H (I (I d5))) O3
lemma Tj:N wr aa4 6:=V (G (H (I d5))) Ti
lemma sT:a3 ky sk wx eh gk 0x218e3 8 [] Mb aa4=true:=by decide +kernel
lemma Ao:N ky aa4 8:=c4 (G (H n9)) (E M9 (E P1 (E Tj a1))) sT
lemma q56:N iq ad2 8:=V (F (H (I d5))) Ad
lemma Tk:N wn aa4 7:=V (I (H (I d5))) Sf
lemma sU:a3 7720989 3440665 4280324 el 0 0 5 [] Mc X=true:=by decide +kernel
lemma q57:a5 7720989 5:=i8 (F (H n9)) a1 sU
lemma Ap:a5 tj 5:=b7 (V (H (H (I d5))) (a4 k5))
lemma Tl:N 99864 aa3 4:=V (G (G (H d5))) m5
lemma Tm:N 104000 aa4 4:=V (F (G (H d5))) f5
lemma P2:a5 tu 4:=b7 (V (I (G (H d5))) (a4 p8))
lemma q58:a5 22900899861 3:=b7 (V (H (G (H d5))) (a4 X4))
lemma sV:a3 wt 1075052561 21831352324 el 2080 2209 6 [] Md aa0=true:=by decide +kernel
lemma q59:N wt aa0 6:=c4 (I (H n9)) (E (a8 4079 P2) (E (a8 4079 q58) a1)) sV
lemma q5a:N 22554169365 aa3 6:=V (G (F (H d5))) q59
lemma q5b:N 99864 aa4 4:=V (F (F (H d5))) r0
lemma q5c:N 116480 aa4 4:=V (I (F (H d5))) f5
lemma Tn:N uf aa4 6:=V (H (F (H d5))) k4
lemma q5d:N 23622411670 aa4 6:=V (G (I (H d5))) Z5
lemma q5e:N 5858710 aa4 6:=V (F (I (H d5))) B0
lemma To:N wl aa4 9:=V (I (I (H d5))) N1
lemma q5f:a5 2663040 3:=b7 (V (H (I (H d5))) (a4 F3))
abbrev ap8:=H (H d5)
lemma q5g:a5 tm 3:=b7 (V (G ap8) (a4 y7))
lemma Tp:a5 ow 5:=b7 (V (F ap8) (a4 l4))
lemma sW:a3 wo 10739549336 17184662018 gb gl 0x8638e1 7 [] Me X=true:=by decide +kernel
lemma q5h:a5 wo 7:=i8 (H (H n9)) (E Z3 (E q5f (E q5g (E Tp a1)))) sW
lemma sX:a3 wk 10740597912 21479645958 dr ei 0x248a08e38e5963 10 [] Mf aa4=true:=by decide +kernel
lemma q5i:N wk aa4 10:=c4 (G (G o2)) (E Tj (E q5b (E q5c (E Tn (E q5d (E q5e (E To (E (a8 3071 q5h) (E (a8 3071 Tp) a1))))))))) sX
lemma sY:a3 fm jx jv ef ld xi 12 [] Mg ad2=true:=by decide +kernel
abbrev ak5:=I (H (H d5))
lemma q5j:Y fm ad2 12 []:=a9 (F (G o2)) (E (b8 ak5 Aj) (E (b8 ak5 Tb) (E (b8 ak5 Th) (E (a8 3067 O6) (E (b8 ak5 Ao) (E q56 (E (a8 3067 N2) (E (b8 ak5 Tk) (E (b8 ak5 X9) (E (a8 3067 q57) (E (a8 3067 Ap) (E (b8 ak5 X7) (E (b8 ak5 X8) (E (b8 (H ap8) Tl) (E (b8 ak5 P1) (E (b8 ak5 Tm) (E (b8 (H ap8) q5a) (E (b8 ak5 q5i) a1)))))))))))))))))) sY
lemma q5k:N pk ab4 7:=V (G (G (G d8))) B3
lemma q5l:N uh ab0 4:=V (F (G (G d8))) f5
lemma q5m:N 102260736 ab0 4:=V (I (G (G d8))) P4
lemma q5n:N 10907811840 aa5 4:=V (H (G (G d8))) s0
lemma q5o:N ty aa5 6:=V (G (F (G d8))) m0
lemma q5p:N ub aa5 4:=V (F (F (G d8))) t8
lemma sZ:a3 xe 11848155136 4513624064 ee ei 0x258e59658a38a5 10 [] Mh ab4=true:=by decide +kernel
lemma q5q:N xe ab4 10:=c4 (I (G o2)) (E (b8 (I ak8) s1) (E Vz (E (b8 (H ak8) Qo) (E q5k (E (b8 (I ak8) q5l) (E (b8 (I ak8) q5m) (E (b8 (H ak8) q5n) (E (b8 (H ak8) q5o) (E (b8 (H ak8) q5p) a1))))))))) sZ
lemma tA:a3 xd 11848155145 4513624070 ds 32 32 11 [] Mi ab4=true:=by decide +kernel
lemma q5r:N xd ab4 11:=c4 (H (G o2)) (E q5q a1) tA
lemma Tq:N wm ad8 11:=V (I (F (G d8))) q5r
lemma tB:a3 fm jx jv ef 32 32 12 [ea] Mj ad8=true:=by decide +kernel
lemma q5s:Y fm ad8 12 [ea]:=a9 (G (F o2)) (E Tq a1) tB
lemma Tr:N o5 aa5 9:=V (H (F (G d8))) M8
lemma q5t:N 112347 ab9 8:=V (G (I (G d8))) P5
lemma q5u:N xt ab9 8:=V (F (I (G d8))) x2
lemma Ts:N pn ab5 8:=V (I (I (G d8))) x2
lemma q5v:N jp ab9 8:=V (H (I (G d8))) Ts
lemma q5w:N 715 aa5 4:=V (G (H (G d8))) t8
lemma tC:a3 8255455 3441817 4813638 dr et 0x268a28a5865 11 [] Mk ab9=true:=by decide +kernel
lemma q5x:N 8255455 ab9 11:=c4 (F (F o2)) (E (a8 3966 Z3) (E (b8 (I an4) Tr) (E (a8 3966 H4) (E q5t (E q5u (E q5v (E (b8 (I an4) q5w) a1))))))) tC
lemma Aq:N sv ac6 11:=V (F (H (G d8))) q5x
lemma tD:a3 fm jx jv ef 32 32 12 aj3 Ml ac6=true:=by decide +kernel
lemma q5y:Y fm ac6 12 aj3:=a9 (I (F o2)) (E Aq a1) tD
lemma q5z:N 27917289114 ab3 7:=V (I (H (G d8))) F1
lemma q5A:N ir ab3 7:=V (H (H (G d8))) F1
lemma q5B:N s6 ab3 6:=V (G (G (F d8))) M6
lemma q5C:N rb aa3 4:=V (F (G (F d8))) r0
lemma q5D:N 10915840 aa3 4:=V (I (G (F d8))) r0
lemma tE:a3 vw 11813683200 34368663552 el gk 0x238e3 8 [] Mm ab6=true:=by decide +kernel
lemma q5E:N vw ab6 8:=c4 (H (F o2)) (E (b8 (I am2) H3) (E (b8 (I am2) q5C) (E (b8 (I am2) q5D) a1))) tE
lemma q5F:N po ae2 8:=V (H (G (F d8))) q5E
abbrev ap9:=F (F d8)
lemma q5G:N rj ab3 8:=V (G ap9) q5F
lemma tF:a3 gh 11811194009 17179947586 di et 0x218e28a5965 10 [] Mn ab3=true:=by decide +kernel
lemma Tt:N gh ab3 10:=c4 (G (I o2)) (E (b8 (F ap9) r0) (E (b8 (F ap9) W5) (E (b8 (H an4) Qu) (E q5z (E q5A (E q5B (E q5G a1))))))) tF
lemma tG:a3 fm jx jv ef 32 33 12 ah6 Mo ab3=true:=by decide +kernel
lemma q5H:Y fm ab3 12 ah6:=a9 (F (I o2)) (E Tt a1) tG
lemma q5I:N pm ac7 7:=V (I ap9) C4
lemma q5J:N ny ac7 7:=V (H ap9) C4
lemma q5K:N o4 aa2 4:=V (G (I (F d8))) s0
lemma q5L:N io aa2 6:=V (F (I (F d8))) t9
lemma Tu:N tb aa6 4:=V (I (I (F d8))) m5
lemma q5M:N 35987128353 aa8 3:=V (H (I (F d8))) Pk
lemma tH:a3 we 1075052577 39283851268 el gk 0x238a2 7 [] Mp aa8=true:=by decide +kernel
lemma q5N:N we aa8 7:=c4 (I (I o2)) (E (b8 ak4 Tu) (E (b8 ak6 X5) (E q5M a1))) tH
abbrev am1:=H (F d8)
lemma q5O:N 13578291 ac7 7:=V (G am1) q5N
lemma tI:a3 mj 396465 13185090 ee ei 0x228e58a2965963 10 [] Mq ac7=true:=by decide +kernel
lemma Ar:N mj ac7 10:=c4 (H (I o2)) (E (b8 (F am1) Tf) (E (b8 (F am1) Ak) (E (b8 (F am1) Al) (E (b8 (F am1) Am) (E q5I (E q5J (E (b8 (F am1) q5K) (E (b8 (F am1) q5L) (E q5O a1))))))))) tI
lemma Tv:N th ab8 10:=V (I am1) Ar
lemma tJ:a3 fm jx jv ef 32 33 12 ag2 Mr ab8=true:=by decide +kernel
lemma q5P:Y fm ab8 12 ag2:=a9 (G (H o2)) (E Tv a1) tJ
lemma q5Q:N 5506368 aa4 4:=V (H am1) t8
lemma q5R:N 26843547200 aa4 4:=V (G (G (I d8))) t8
lemma q5S:N ri aa4 4:=V (F (G (I d8))) m5
lemma q5T:N 30072112896 aa4 6:=V (I (G (I d8))) m0
lemma q5U:N tj aa4 6:=V (H (G (I d8))) k4
lemma tK:a3 fm jx jv ef fp ut 12 ah2 Ms aa4=true:=by decide +kernel
lemma q5V:Y fm aa4 12 ah2:=a9 (F (H o2)) (E Ao (E Tb (E Th (E To (E N0 (E Tn (E X8 (E P1 (E X9 (E M9 (E Tk (E Rs (E Tm (E (a8 3071 N3) (E Aj (E q5Q (E q5R (E q5S (E q5T (E q5U a1)))))))))))))))))))) tK
abbrev am8:=F (I d8)
lemma q5W:Y fm aa4 12 ag2:=b4 4032 (G an6) q5P (b3 (G am8) q5V)
lemma q5X:Y fm aa4 12 ah6:=b4 63 (H an3) q5H (b3 (F am8) q5W)
lemma q5Y:Y fm aa4 12 aj3:=b4 dv (F am5) q5y (b3 (I am8) q5X)
lemma q5Z:Y fm aa4 12 [ea]:=b4 du (H an6) q5s (b3 (H am8) q5Y)
lemma q60:Y fm aa4 12 []:=b4 ea (F am6) q5j (b3 (F an7) q5Z)
lemma Tw:N fm aa4 12:=j5 q60
lemma q61:Y b5 ad2 14 ad2:=g4 g0 g5 (G (I (I d8))) (b8 ak5 Tw)
lemma q62:Y b5 ad8 14 ad8:=g4 g0 g5 (F (I (I d8))) Tq
lemma q63:Y b5 ac6 14 ac6:=g4 g0 g5 (I (I (I d8))) Aq
lemma q64:Y b5 ab3 14 ab3:=g4 g0 g5 (H (I (I d8))) Tt
lemma q65:Y b5 ab8 14 ab8:=g4 g0 g5 (G (H (I d8))) Tv
lemma q66:Y b5 ab1 14 ab1:=g4 g0 g5 (F (H (I d8))) Ac
lemma q67:Y b5 aa4 14 aa4:=g4 g0 g5 (I (H (I d8))) Tw
lemma Tx:N kb ab5 10:=V (H (H (I d8))) Ac
lemma q68:Y b5 ab5 14 ab5:=g4 g0 g5 (G (G (H d8))) Tx
lemma q69:Y b5 ac7 14 ac7:=g4 g0 g5 (F (G (H d8))) Ar
lemma As:N my ac9 9:=V (I (G (H d8))) F2
lemma q6a:Y b5 ac9 14 ac9:=g4 g0 g5 (H (G (H d8))) As
lemma Ty:N gv ad4 9:=V (G (F (H d8))) F2
lemma q6b:Y b5 ad4 14 ad4:=g4 g0 g5 (F (F (H d8))) Ty
lemma Tz:N kh ac1 10:=V (I (F (H d8))) Wc
lemma q6c:Y b5 ac1 14 ac1:=g4 g0 g5 (H (F (H d8))) Tz
lemma q6d:Y b5 ae0 14 ae0:=g4 g0 g5 (G (I (H d8))) Qp
lemma Ua:N wj aa3 4:=V (F (I (H d8))) t8
lemma q6e:N 37590282275 ab5 8:=V (I (I (H d8))) P5
lemma Ub:N kh aa2 9:=V (H (I (H d8))) Rw
lemma tL:a3 fo kp jt ds ew 0x8618a6922 11 [] Mt ab5=true:=by decide +kernel
abbrev am9:=H (H d8)
lemma q6f:Y fo ab5 11 []:=a9 (I (H o2)) (E Ad (E (b8 (G am9) Ai) (E (b8 (F am9) Ua) (E q6e (E (b8 (G am9) Ub) (E (b8 (G am9) An) a1)))))) tL
lemma tM:a3 fo kp jt ds 32 32 11 [ea] Mu ac7=true:=by decide +kernel
lemma q6g:Y fo ac7 11 [ea]:=a9 (H (H o2)) (E Ar a1) tM
lemma tN:a3 fo kp jt ds 32 33 11 aj3 Mv ac9=true:=by decide +kernel
lemma q6h:Y fo ac9 11 aj3:=a9 (G (G o6)) (E As a1) tN
lemma tO:a3 fo kp jt ds 32 33 11 ah6 Mw ad4=true:=by decide +kernel
lemma q6i:Y fo ad4 11 ah6:=a9 (F (G o6)) (E Ty a1) tO
lemma tP:a3 fo kp jt ds 32 32 11 ag2 Mx ac1=true:=by decide +kernel
lemma q6j:Y fo ac1 11 ag2:=a9 (I (G o6)) (E Tz a1) tP
lemma q6k:N os aa2 4:=V (I am9) r0
lemma q6l:N 13045760 aa2 4:=V (H am9) f5
lemma q6m:N mb aa2 4:=V (G (G (G e9))) s0
lemma q6n:N 52613550080 aa2 4:=V (F (G (G e9))) f5
lemma q6o:N jw aa2 6:=V (I (G (G e9))) u9
lemma q6p:N my aa2 8:=V (H (G (G e9))) B1
lemma tQ:a3 va uk 822161472 el 32 32 6 [] My St=true:=by decide +kernel
lemma Uc:N va St 6:=c4 (H (G o6)) (E y6 a1) tQ
lemma tR:a3 lu 3254914176 52361769024 di ey ym 8 [] Mz St=true:=by decide +kernel
lemma At:N lu St 8:=c4 (G (F o6)) (E ao4 (E Ae (E C6 (E P9 (E Uc a1))))) tR
lemma q6q:N 54774411315 aa2 8:=V (G (F (G e9))) At
lemma tS:a3 fo kp jt ds fu ux 11 ah2 Na aa2=true:=by decide +kernel
lemma q6r:Y fo aa2 11 ah2:=a9 (F (F o6)) (E Qw (E Ub (E An (E P0 (E Te (E Ai (E Tg (E W3 (E Sz (E Al (E Am (E Td (E q6k (E q6l (E q6m (E q6n (E q6o (E q6p (E q6q a1))))))))))))))))))) tS
lemma q6s:Y fo aa2 11 ag2:=b4 4032 (G ap7) q6j (b3 (G am8) q6r)
lemma q6t:Y fo aa2 11 ah6:=b4 63 (H an9) q6i (b3 (F am8) q6s)
lemma q6u:Y fo aa2 11 aj3:=b4 dv (F an1) q6h (b3 (I am8) q6t)
lemma q6v:Y fo aa2 11 [ea]:=b4 du (H an1) q6g (b3 (H am8) q6u)
lemma q6w:Y fo aa2 11 []:=b4 ea (G an7) q6f (b3 (F an7) q6v)
lemma q6x:N fo aa2 11:=j5 q6w
lemma q6y:Y b5 aa2 14 aa2:=g4 g0 g5 (F (F (G e9))) q6x
lemma tT:a3 gf lc kv ds 32 32 11 [] Nb ad0=true:=by decide +kernel
lemma q6z:Y gf ad0 11 []:=a9 (I (F o6)) (E Vx a1) tT
lemma tU:a3 gf lc kv ds 32 33 11 [aN] Nc ab6=true:=by decide +kernel
lemma q6A:Y gf ab6 11 [aN]:=a9 (H (F o6)) (E W0 a1) tU
lemma tV:a3 gf lc kv ds 32 32 11 ae5 Nd ad3=true:=by decide +kernel
lemma q6B:Y gf ad3 11 ae5:=a9 (G (I o6)) (E Ri a1) tV
lemma tW:a3 gf lc kv ds 32 32 11 ae7 Nf ab5=true:=by decide +kernel
lemma q6C:Y gf ab5 11 ae7:=a9 (F (I o6)) (E Tx a1) tW
lemma Ud:N sy aa3 4:=V (I (F (G e9))) r0
lemma q6D:N oz aa3 4:=V (H (F (G e9))) u8
lemma Ue:N oq aa3 4:=V (G (I (G e9))) m5
lemma q6E:N tp aa3 4:=V (F (I (G e9))) u8
lemma q6F:N tq aa3 4:=V (I (I (G e9))) f5
lemma q6G:N 45801974400 aa3 8:=V (H (I (G e9))) C7
lemma q6H:N kb aa3 9:=V (G (H (G e9))) E2
lemma tX:a3 ia nm ng di 32 31 9 [] Ng ab6=true:=by decide +kernel
lemma q6I:Y ia ab6 9 []:=a9 (I (I o6)) (E W0 a1) tX
lemma q6J:N ly ad0 8:=V (F (H (G e9))) x2
lemma tY:a3 ia nm ng di 32 32 9 [dq] Nh ad0=true:=by decide +kernel
lemma q6K:Y ia ad0 9 [dq]:=a9 (H (I o6)) (E q6J a1) tY
lemma tZ:a3 ia nm ng di 32 32 9 ae5 Ni ab5=true:=by decide +kernel
lemma q6L:Y ia ab5 9 ae5:=a9 (G (H o6)) (E Ts a1) tZ
lemma uA:a3 ia nm ng di ei 0x22923923924863 9 [dt,aN,dq] Nj aa3=true:=by decide +kernel
lemma q6M:Y ia aa3 9 [dt,aN,dq]:=a9 (F (H o6)) (E (a8 4091 N6) (E (a8 4091 W7) (E H3 (E Ud (E (a8 4091 O9) (E Ue (E (a8 4091 Z6) (E Ua (E Sq a1))))))))) uA
lemma q6N:Y ia aa3 9 ae5:=b4 dt (I am7) q6L (b3 (I (H (G e9))) q6M)
lemma q6O:Y ia aa3 9 [dq]:=b4 aN (I al5) q6K (b3 (H (H (G e9))) q6N)
lemma q6P:Y ia aa3 9 []:=b4 dq (F al5) q6I (b3 (G (G (F e9))) q6O)
lemma q6Q:N ia aa3 9:=j5 q6P
lemma uB:a3 gf lc kv ds yk yj 11 ai7 Nk aa3=true:=by decide +kernel
lemma q6R:Y gf aa3 11 ai7:=a9 (I (H o6)) (E y2 (E (a8 4091 Z6) (E Rz (E Rx (E X3 (E Qn (E Ry (E H3 (E Ud (E q6D (E Ue (E q6E (E q6F (E q6G (E q6H (E q6Q a1)))))))))))))))) uB
lemma q6S:Y gf aa3 11 ae7:=b4 dt (I am7) q6C (b3 (H am7) q6R)
lemma q6T:Y gf aa3 11 ae5:=b4 bR (G al5) q6B (b3 (F al6) q6S)
lemma q6U:Y gf aa3 11 [aN]:=b4 dq (F al5) q6A (b3 (H ak7) q6T)
lemma q6V:Y gf aa3 11 []:=b4 aN (I al5) q6z (b3 ak2 q6U)
lemma q6W:N gf aa3 11:=j5 q6V
lemma uC:a3 vv 11847239849 35056529986 s9 32 32 12 [] Nl aa3=true:=by decide +kernel
lemma q6X:N vv aa3 12:=c4 (H (H o6)) (E q6W a1) uC
lemma q6Y:Y b5 aa3 14 aa3:=g4 g0 g5 (F (G (F e9))) q6X
lemma Uf:a5 12516335 10:=b7 (V (I (G (F e9))) (a4 Z4))
lemma Ug:N kc ab0 8:=V (H (G (F e9))) y2
lemma Au:N fg ab0 9:=V (G (F (F e9))) O8
lemma uD:a3 gi ma la dr 2080 2080 10 [] Nm aa4=true:=by decide +kernel
lemma q6Z:Y gi aa4 10 []:=a9 (G (G p0)) (E N0 (E Y5 a1)) uD
lemma uE:a3 gi ma la dr 2080 2080 10 [bL] Nn aa9=true:=by decide +kernel
lemma q70:Y gi aa9 10 [bL]:=a9 (F (G p0)) (E Y0 (E Y4 a1)) uE
lemma Uh:N fy aa5 8:=V (F (F (F e9))) y2
lemma uF:a3 gi ma la dr 2080 2144 10 af3 No aa5=true:=by decide +kernel
lemma q71:Y gi aa5 10 af3:=a9 (I (G p0)) (E N1 (E Uh a1)) uF
lemma uG:a3 gi ma la dr 2080 2080 10 ae6 Np aa2=true:=by decide +kernel
lemma q72:Y gi aa2 10 ae6:=a9 (H (G p0)) (E M5 (E Y1 a1)) uG
lemma q73:a5 rm 3:=b7 (V (I (F (F e9))) (a4 y7))
lemma q74:a5 6544687104 3:=b7 (V (H (F (F e9))) (a4 y7))
lemma Av:a5 nj 5:=b7 (V (G (I (F e9))) (a4 l4))
lemma Ui:a5 wq 6:=b7 (V (F (I (F e9))) (a4 C2))
lemma uH:a3 ek ik gr di ei 0x238618a28a4922 8 [] Nq X=true:=by decide +kernel
lemma E9:a5 ek 8:=i8 (G (F p0)) (E y3 (E q73 (E q74 (E Rt (E Av (E y4 (E Ui (E Z1 (E P2 a1))))))))) uH
lemma uI:a3 gi ma la dr o3 0x208e4924924921862 10 ae8 Nr X=true:=by decide +kernel
lemma q75:Y gi X 10 ae8:=a9 (F (F p0)) (E (a4 w8) (E (a4 E9) (E (a4 E7) (E (a4 C3) (E (a4 y4) (E (a4 y3) (E (a4 y5) (E (a4 Av) (E (a4 l4) (E (a4 O7) (E (a4 Y3) a1))))))))))) uI
lemma q76:Y gi X 10 ae6:=b4 dt (G ak3) q72 (b3 (G am0) q75)
lemma q77:Y gi X 10 af3:=b4 aN (F ak3) q71 (b3 (I ak3) q76)
lemma q78:Y gi X 10 [bL]:=b4 dn (H ak3) q70 (b3 (G al4) q77)
lemma q79:Y gi X 10 []:=b4 bL (F al4) q6Z (b3 (I al4) q78)
lemma q7a:a5 gi 10:=b7 (j5 q79)
lemma Uj:a5 vs 10:=b7 (V (I (I (F e9))) (a4 q7a))
lemma q7b:N uq ab0 6:=V (H (I (F e9))) t9
lemma q7c:N 40812308864 ab0 8:=V (G (H (F e9))) M2
lemma q7d:a5 gx 5:=b7 (V (F (H (F e9))) (a4 l4))
lemma q7e:N gz aa9 6:=V (I (H (F e9))) m0
lemma uJ:a3 ev iu ja di gk 0x228e2 9 [] Ns ac4=true:=by decide +kernel
lemma q7f:Y ev ac4 9 []:=a9 (I (F p0)) (E (b8 (H (H (F e9))) Y2) (E (a8 3837 q7d) (E (b8 (G am4) q7e) a1))) uJ
lemma q7g:N gx aa5 6:=V (G (G (I e9))) u9
lemma uK:a3 ev iu ja di ey 0x228e3922 9 [dn] Nt ad5=true:=by decide +kernel
lemma q7h:Y ev ad5 9 [dn]:=a9 (H (F p0)) (E (b8 (F an8) Q1) (E (b8 (F an8) C6) (E (a8 3965 N3) (E (a8 3965 C3) (E (b8 (F ap0) q7g) a1))))) uK
lemma q7i:N fz ab8 7:=V (F (G (I e9))) C4
lemma uL:a3 ev iu ja di 32 33 9 ah5 Nu ab8=true:=by decide +kernel
lemma q7j:Y ev ab8 9 ah5:=a9 (G (I p0)) (E q7i a1) uL
lemma uM:a3 xy 3222536321 4295491910 fh 32 32 8 [] Nv ab4=true:=by decide +kernel
lemma q7k:N xy ab4 8:=c4 (F (I p0)) (E B3 a1) uM
lemma q7l:N 20724843712 ac1 8:=V (I (G (I e9))) q7k
lemma uN:a3 ev iu ja di 32 32 9 ae6 Nw ac1=true:=by decide +kernel
lemma q7m:Y ev ac1 9 ae6:=a9 (I (I p0)) (E q7l a1) uN
lemma uO:a3 ev iu ja di et 0x248e39248a2 9 ae8 Nx St=true:=by decide +kernel
lemma q7n:Y ev St 9 ae8:=a9 (H (I p0)) (E Q1 (E Y2 (E Wt (E C6 (E (a8 4093 N3) (E (a8 4093 C3) (E Y6 a1))))))) uO
lemma q7o:Y ev St 9 ae6:=b4 dt (H ao6) q7m (b3 (G am0) q7n)
lemma q7p:Y ev St 9 ah5:=b4 bL (G ak7) q7j (b3 (F am0) q7o)
lemma q7q:Y ev St 9 [dn]:=b4 aN (G ao1) q7h (b3 (H (G (I e9))) q7p)
lemma q7r:Y ev St 9 []:=b4 dn (F ap3) q7f (b3 (F al3) q7q)
lemma Uk:N ev St 9:=j5 q7r
lemma q7s:N ke ab0 9:=V (G (F (I e9))) Uk
abbrev Fy:=j4 b5 fv Ny ab0
noncomputable abbrev mO:=v8 b5 fv gp dp ei
abbrev vU:List h9:=[⟨0,AX 0x249678e2925963 (f1 Fy),Fy⟩]
lemma uQ:vU.all (mO 14)=true:=by decide +kernel
lemma q7t:Y b5 ab0 14 ab0:=C8 (G (H p0)) (E (a8 4087 Uf) (E Qx (E Ug (E Au (E (a8 4087 Z8) (E (a8 4087 Uj) (E q7b (E q7c (E q7s a1))))))))) uQ
lemma q7u:N 37590284515 ad9 10:=V (F (F (I e9))) Rh
lemma uR:a3 ex ii il dx 32 34 13 [] Nz ad9=true:=by decide +kernel
lemma q7v:Y ex ad9 13 []:=a9 (F (H p0)) (E q7u a1) uR
lemma uS:a3 ex ii il dx 32 34 13 [aN] Oa ae2=true:=by decide +kernel
lemma q7w:Y ex ae2 13 [aN]:=a9 (I (H p0)) (E Py a1) uS
lemma uT:a3 ex ii il dx 32 33 13 ae5 Ob ae4=true:=by decide +kernel
lemma q7x:Y ex ae4 13 ae5:=a9 (H (H p0)) (E Rj a1) uT
lemma uU:a3 vg 10740727864 vn dr 32 32 11 [] Oc ac2=true:=by decide +kernel
lemma q7y:N vg ac2 11:=c4 (G (G p3)) (E Sw a1) uU
lemma uV:a3 ex ii il dx 32 33 13 ae7 Od ac2=true:=by decide +kernel
lemma q7z:Y ex ac2 13 ae7:=a9 (F (G p3)) (E q7y a1) uV
lemma uW:a3 ex ii il dx 32 33 13 af5 Oe ac6=true:=by decide +kernel
lemma q7A:Y ex ac6 13 af5:=a9 (I (G p3)) (E Aq a1) uW
lemma uX:a3 ex ii il dx 32 35 13 ai3 Of ac9=true:=by decide +kernel
lemma q7B:Y ex ac9 13 ai3:=a9 (H (G p3)) (E As a1) uX
lemma q7C:N 26843649600 St 6:=V (I (F (I e9))) m0
lemma uY:a3 lr 11811327104 51539685952 gb ew 0x8a49238e0 9 [] Og St=true:=by decide +kernel
lemma Ul:N lr St 9:=c4 (G (F p3)) (E B1 (E (a8 4093 N6) (E ao4 (E Ae (E C6 (E q7C a1)))))) uY
lemma Um:N lr aa7 9:=V (H (F (I e9))) Ul
lemma Un:N js aa7 9:=V (G (I (I e9))) O8
lemma Uo:a5 vu 8:=b7 (V (F (I (I e9))) (a4 O5))
lemma q7D:N ov St 8:=V (I (I (I e9))) C7
lemma q7E:N 32212379520 St 7:=V (H (I (I e9))) O0
lemma q7F:a5 32212256670 6:=b7 (V (G (H (I e9))) (a4 H5))
lemma uZ:a3 nh 10737452184 21474927366 di gl 0x8a1860 9 [] Oh St=true:=by decide +kernel
lemma q7G:N nh St 9:=c4 (F (F p3)) (E q7D (E q7E (E Rv (E (a8 4093 q7F) a1)))) uZ
lemma q7H:N 41876093415 aa7 9:=V (F (H (I e9))) q7G
lemma q7I:N ku aa7 4:=V (I (H (I e9))) s0
lemma q7J:N 27917287450 aa7 4:=V (H (H (I e9))) s0
lemma q7K:N ra aa7 4:=V (G (G (H e9))) s0
lemma q7L:N jh aa7 4:=V (F (G (H e9))) u8
lemma q7M:N oj aa7 4:=V (I (G (H e9))) m5
lemma q7N:N rb aa7 4:=V (H (G (H e9))) s0
lemma q7O:N it aa7 4:=V (G (F (H e9))) u8
lemma q7P:N oq aa7 4:=V (F (F (H e9))) m5
lemma q7Q:N 36516274176 aa7 4:=V (I (F (H e9))) f5
lemma q7R:N gc aa7 6:=V (H (F (H e9))) m0
lemma q7S:N 41886157287 aa7 9:=V (G (I (H e9))) Rb
lemma q7T:N ol aa7 9:=V (F (I (H e9))) E2
lemma Up:N gh aa1 9:=V (I (I (H e9))) Af
lemma q7U:N gh aa7 9:=V (H (I (H e9))) Up
lemma q7V:a5 ke 8:=b7 (V (G (H (H e9))) (a4 E7))
lemma vA:a3 vi 8593247288 55847240452 ds 2080 2080 9 [] Oi X=true:=by decide +kernel
lemma q7W:a5 vi 9:=i8 (I (F p3)) (E Ro (E q7V a1)) vA
def Fz:List J:=[j0 63 0x7ffffffffff800000000000000ffff 0xc02018030100c060180603008000000000000200020000000131b3 0x40041040041001000000040041 0 fb,j0 4032 0x7ffffff8000000000000000000001ffff0000 0x301c0600c060303806000000000701c00c018801104100271ce0044 0x1000040000041040001000 0 fb,j0 0x3f000 0x3ffff80000000000000000000000000ffe00000000 0x3c0e0380f0381c000000781c070780e00f00e004200823fc02100208 0x1000001000041041000000000 0 fb,j0 0xfc0000 0x7ffffffc00000000000000000000000000ffff00000000000 0x1c0301c000000000c0381806018180300700700080e71c40084204400 0x1000040041041041041041000001 0 fb,j0 0x40041041 0x1ff80000ffc00000000000000000003ff801f001f0000000000f 0x5024000140a0000802008040100902401400000300030441042000c 0x40000001040001001040040001040 0 fb,j0 0x80082082 0x3fe0000000000000000000ff8000000000007e00000000003f0000 0x484004882111044420889229000901401201200e0210408800311091 0x40000040001041040000000040000 0 fb,j0 0x100104104 0xff000000000000000000000000000000fe000000000000 0x1284a1314a0029914452249222a2248884884910408e011020842122 0x1000041041041041041040000001 0 fb,j0 0x200208208 0x1ffc00007ff0000001ff8000000000003ffc007800f00003e00000070 0x10040000402020000000000004010000010800100000241080040 0x41041041000040001041001000 0 fb,j0 0x400410410 0x1ff00000ffc00000000000000000fc00f80 0xa0180a0280605028090540004c54000128128220842082200e000e00 0x41001040041041001001040040 0 fb,j0 0x800820820 0x3fe007fe00007ff0000000000000000fc1f000f000 0x100201004008080001200014090000a024024044108410c018000c000 0x1000000001000000040000000000 0 fb]
set_option maxHeartbeats 0 in
lemma dG:Fz=j4 ex ii Oj aa7:=by rfl
noncomputable abbrev mP:=v8 ex ii il dx fp
abbrev V5:=n5 dx fp uu 13 [dt,aN,dn,dq,bL,bR] ex Fz
abbrev L2:=V5.flatMap (fun s=>t4 ex dx fp 12 (true,s))
noncomputable abbrev K9:=K4 ex ii il dx fp 12
lemma cW:(L2.take 5).all (K9)=true:=by decide +kernel
lemma cX:((L2.drop 5).take 4).all (K9)=true:=by decide +kernel
lemma cY:(L2.drop 9).all (K9)=true:=by decide +kernel
lemma fS:L2.all (K9)=true:=B2 cW (n1 cX cY)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vB:V5.all (mP 13)=true:=R0 ex ii il dx fp 10 V5 (by decide +kernel) fS
lemma q7X:Y ex aa7 13 [dt,aN,dn,dq,bL,bR]:=Bs dG (H (F p3)) (E Um (E (a8 4063 N4) (E Un (E (a8 4063 Uo) (E q7H (E Sv (E q7I (E q7J (E q7K (E q7L (E q7M (E q7N (E q7O (E q7P (E q7Q (E q7R (E q7S (E q7T (E q7U (E (a8 4063 q7W) a1)))))))))))))))))))) vB
lemma q7Y:Y ex aa7 13 ai3:=b4 dt (F (H (H e9))) q7B (b3 (I (H (H e9))) q7X)
lemma q7Z:Y ex aa7 13 af5:=b4 bL (H (H (H e9))) q7A (b3 (G (G (G e8))) q7Y)
lemma q80:Y ex aa7 13 ae7:=b4 dn (F (G (G e8))) q7z (b3 (H ap2) q7Z)
lemma q81:Y ex aa7 13 ae5:=b4 bR (I (G (G e8))) q7x (b3 (F al6) q80)
lemma q82:Y ex aa7 13 [aN]:=b4 dq (H (G (G e8))) q7w (b3 (H ak7) q81)
lemma q83:Y ex aa7 13 []:=b4 aN (G (F (G e8))) q7v (b3 ak2 q82)
lemma q84:N ex aa7 13:=j5 q83
lemma q85:Y b5 aa7 14 aa7:=g4 g0 g5 (F (F (G e8))) q84
lemma q86:N oe aa1 8:=V (I (F (G e8))) C7
lemma q87:N rj aa1 7:=V (H (F (G e8))) C5
lemma q88:N rc aa1 9:=V (G (I (G e8))) W6
lemma q89:N 587348195 ad5 8:=V (F (I (G e8))) X6
lemma vC:a3 jd rv pc gb 32 32 9 [] Ok ad5=true:=by decide +kernel
lemma q8a:Y jd ad5 9 []:=a9 (G (I p3)) (E q89 a1) vC
lemma q8b:N kq ac1 7:=V (I (I (G e8))) B3
lemma vD:a3 jd rv pc gb 32 33 9 [aN] Ol ac1=true:=by decide +kernel
lemma q8c:Y jd ac1 9 [aN]:=a9 (F (I p3)) (E q8b a1) vD
lemma q8d:N ix ac8 8:=V (H (I (G e8))) A8
lemma vE:a3 jd rv pc gb 32 32 9 [dt,aN] Om ac8=true:=by decide +kernel
lemma q8e:Y jd ac8 9 [dt,aN]:=a9 (I (I p3)) (E q8d a1) vE
lemma q8f:N 798912 St 4:=V (G (H (G e8))) f5
lemma q8g:N te St 4:=V (F (H (G e8))) m5
lemma vF:a3 jd rv pc gb ew 0x924922921 9 [dt,aN,bR] On St=true:=by decide +kernel
lemma q8h:Y jd St 9 [dt,aN,bR]:=a9 (H (I p3)) (E Sd (E H7 (E Ps (E q8f (E Qc (E q8g a1)))))) vF
lemma q8i:Y jd St 9 [dt,aN]:=b4 bR (I ap1) q8e (b3 (I (H (G e8))) q8h)
lemma q8j:Y jd St 9 [aN]:=b4 dt (H ao6) q8c (b3 (H (H (G e8))) q8i)
lemma q8k:Y jd St 9 []:=b4 aN (G ao1) q8a (b3 ak2 q8j)
lemma q8l:N jd St 9:=j5 q8k
lemma q8m:N 38177487040 St 9:=V (G (G (F e8))) q8l
lemma vG:a3 ms yd vr dy et 0x208648e5864 10 [] Oo St=true:=by decide +kernel
lemma q8n:N ms St 10:=c4 (G (H p3)) (E ao4 (E Se (E Y6 (E Q1 (E P9 (E At (E q8m a1))))))) vG
lemma Uq:N oc aa1 10:=V (F (G (F e8))) q8n
lemma q8o:N 21480079380 aa1 4:=V (I (G (F e8))) f5
lemma q8p:N 13045809 aa1 5:=V (H (G (F e8))) y6
lemma q8q:N nq aa1 7:=V (G (F (F e8))) C5
lemma q8r:N 906194304 St 6:=V (F (F (F e8))) Uc
lemma vH:a3 o8 uj yw di gk 0x21823 8 [] Op St=true:=by decide +kernel
lemma q8s:N o8 St 8:=c4 (F (H p3)) (E (a8 4093 p8) (E C5 (E q8r a1))) vH
lemma q8t:N 56908537205 aa1 8:=V (I (F (F e8))) q8s
lemma q8u:N ob aa1 8:=V (H (F (F e8))) At
lemma Ur:a5 12848241 4:=b7 (V (G (I (F e8))) (a4 Q0))
lemma q8v:a5 uo 3:=b7 (V (F (I (F e8))) (a4 F3))
lemma q8w:a5 13634816 3:=b7 (V (I (I (F e8))) (a4 y7))
lemma vI:a3 13897077 1313841 12583236 el ey 0x228a1820 6 [] Oq X=true:=by decide +kernel
lemma q8x:a5 13897077 6:=i8 (I (H p3)) (E N8 (E Sl (E Ur (E q8v (E q8w a1))))) vI
lemma vJ:a3 vm yg 55847244100 dr jq L8 10 [] Os aa1=true:=by decide +kernel
lemma q8y:N vm aa1 10:=c4 (H (H p3)) (E (a8 4094 O5) (E X5 (E I0 (E (a8 4094 H6) (E (a8 4094 E3) (E (a8 4094 N8) (E q8o (E q8p (E q8q (E q8t (E q8u (E (a8 4094 Ur) (E (a8 4094 q8x) a1))))))))))))) vJ
lemma vK:a3 vl yg 56736436548 uc 32 32 11 [] Ot aa1=true:=by decide +kernel
lemma q8z:N vl aa1 11:=c4 (G (G p4)) (E q8y a1) vK
abbrev Ga:=j4 b5 fv Ou aa1
noncomputable abbrev mQ:=v8 b5 fv gp dp ei
abbrev vV:List h9:=[⟨0,AX 0x228e49a58e4924 (f1 Ga),Ga⟩]
lemma vL:vV.all (mQ 14)=true:=by decide +kernel
lemma q8A:Y b5 aa1 14 aa1:=C8 (F (G p4)) (E Ag (E W6 (E E2 (E (a8 4094 Z4) (E q86 (E q87 (E q88 (E Uq (E q8z a1))))))))) vL
lemma q8B:Y b5 St 14 St:=g4 g0 g5 (H (I (F e8))) Q2
lemma q8C:Y b5 aa0 14 aa0:=g4 g0 g5 (G (H (F e8))) Qt
lemma q8D:a5 41886157248 7:=b7 (V (F (H (F e8))) (a4 p9))
lemma q8E:a5 32220120960 7:=b7 (V (I (H (F e8))) (a4 w8))
lemma Us:a5 vj 7:=b7 (V (H (H (F e8))) (a4 p9))
lemma Ut:a5 oo 7:=b7 (V (G (G (I e8))) (a4 p9))
lemma q8F:a5 ly 7:=b7 (V (F (G (I e8))) (a4 p9))
lemma q8G:a5 46171074603 6:=b7 (V (I (G (I e8))) (a4 N7))
lemma q8H:a5 11811205835 6:=b7 (V (H (G (I e8))) (a4 O2))
lemma Uu:a5 jg 5:=b7 (V (G (F (I e8))) (a4 E1))
lemma Uv:a5 vz 5:=b7 (V (F (F (I e8))) (a4 E1))
lemma q8I:a5 45097331328 5:=b7 (V (I (F (I e8))) (a4 E1))
lemma vM:a3 py 11811326121 34359751234 eh gy 0x8a28a28a2861861 8 [] Ov X=true:=by decide +kernel
lemma Aw:a5 py 8:=i8 (I (G p4)) (E q8G (E O2 (E q8H (E N7 (E Uu (E Uv (E Ah (E O9 (E N6 (E q8I a1)))))))))) vM
lemma Ax:a5 lv 5:=b7 (V (H (F (I e8))) (a4 k5))
lemma vN:a3 212211 134321 77890 el 32 32 5 [] Ow X=true:=by decide +kernel
lemma q8J:a5 212211 5:=i8 (H (G p4)) (E W4 a1) vN
lemma vO:a3 ej iv im di ei 0x218628a28a28a2 8 [] Ox X=true:=by decide +kernel
lemma Uw:a5 ej 8:=i8 (G (F p4)) (E Ah (E O9 (E Uu (E E1 (E A9 (E Ax (E q8J (E Sy (E Z0 a1))))))))) vO
lemma Ux:a5 gh 8:=b7 (V (G (I (I e8))) (a4 Uw))
lemma q8K:a5 63250341946 8:=b7 (V (F (I (I e8))) (a4 O5))
lemma q8L:a5 32723435550 8:=b7 (V (I (I (I e8))) (a4 E9))
lemma vQ:a3 er gw gq dy 32 32 10 [] Oy aa7=true:=by decide +kernel
lemma q8M:Y er aa7 10 []:=a9 (F (F p4)) (E Um a1) vQ
lemma dI:a3 er gw gq dy 2080 2080 10 [dv] Dh aa1=true:=by decide +kernel
lemma fT:Y er aa1 10 [dv]:=a9 (I (F p4)) (E Ag (E Up a1)) dI
lemma dJ:a3 er gw gq dy 32 32 10 ak1 Di St=true:=by decide +kernel
lemma fU:Y er St 10 ak1:=a9 (H (F p4)) (E Ul a1) dJ
lemma fV:N ej aa5 9:=V (H (I (I e8))) P0
lemma dK:a3 er gw gq dy 32 32 10 aj2 Dj aa5=true:=by decide +kernel
lemma fW:Y er aa5 10 aj2:=a9 (G (I p4)) (E fV a1) dK
lemma dL:a3 er gw gq dy 32 33 10 ai6 Dk ab2=true:=by decide +kernel
lemma fX:Y er ab2 10 ai6:=a9 (F (I p4)) (E Re a1) dL
lemma dM:a3 er gw gq dy 32 33 10 ah4 Dl aa6=true:=by decide +kernel
lemma fY:Y er aa6 10 ah4:=a9 (I (I p4)) (E Rl a1) dM
lemma dN:a3 er gw gq dy 32 32 10 ag3 Dm aa4=true:=by decide +kernel
lemma fZ:Y er aa4 10 ag3:=a9 (H (I p4)) (E Aj a1) dN
lemma dO:a3 er gw gq dy 32 32 10 af6 Dn aa2=true:=by decide +kernel
lemma gA:Y er aa2 10 af6:=a9 (G (H p4)) (E P0 a1) dO
lemma gB:a5 62277267130 8:=b7 (V (G (H (I e8))) (a4 Aw))
lemma dP:a3 er gw gq dy fd 0x8649248a1861 10 [63,4032,dv,dt,aN,dq,bL,bR] Do X=true:=by decide +kernel
lemma gC:Y er X 10 [63,4032,dv,dt,aN,dq,bL,bR]:=a9 (F (H p4)) (E (a4 Aw) (E (a4 Ux) (E (a4 Uw) (E (a4 Us) (E (a4 k5) (E (a4 Ax) (E (a4 Uv) (E (a4 gB) a1)))))))) dP
lemma gD:Y er X 10 af6:=b4 dt (G ak3) gA (b3 (F (H (I e8))) gC)
lemma gE:Y er X 10 ag3:=b4 bL (F al4) fZ (b3 (I (H (I e8))) gD)
lemma gF:Y er X 10 ah4:=b4 bR (I al1) fY (b3 (H (H (I e8))) gE)
abbrev aq0:=G (H e8)
lemma gG:Y er X 10 ai6:=b4 dq (H al7) fX (b3 (G aq0) gF)
lemma gH:Y er X 10 aj2:=b4 aN (F ak3) fW (b3 (F aq0) gG)
lemma gI:Y er X 10 ak1:=b4 4032 (I an5) fU (b3 (I aq0) gH)
lemma gJ:Y er X 10 [dv]:=b4 63 (G al0) fT (b3 (G am5) gI)
lemma gK:Y er X 10 []:=b4 dv (H aq0) q8M (b3 (I am5) gJ)
lemma gL:a5 er 10:=b7 (j5 gK)
lemma gM:N pt aa5 9:=V (G (F (H e8))) Z2
lemma dQ:a3 ec ff ez dw 2080 2146 11 [] Dp aa5=true:=by decide +kernel
lemma gN:Y ec aa5 11 []:=a9 (I (H p4)) (E M1 (E gM a1)) dQ
lemma gO:N ib aa6 8:=V (F (F (H e8))) y1
lemma gP:N ue aa6 4:=V (I (F (H e8))) s0
lemma gQ:N xr aa6 4:=V (H (F (H e8))) f5
lemma gR:N 40802189350 aa6 4:=V (G (I (H e8))) f5
lemma dR:a3 iz 3222667297 wg di ei 0x208a2924924924 9 [] Dq aa6=true:=by decide +kernel
lemma gS:N iz aa6 9:=c4 (H (H p4)) (E gP (E We (E gQ (E Tu (E gR (E Wf (E Wd (E Y8 (E Rk a1))))))))) dR
lemma dS:a3 jr sj pp dy 32 32 10 [] Dr aa6=true:=by decide +kernel
lemma gT:N jr aa6 10:=c4 (G (G p5)) (E gS a1) dS
lemma dT:a3 ec ff ez dw 2080 2082 11 [aN] Ds aa6=true:=by decide +kernel
lemma gU:Y ec aa6 11 [aN]:=a9 (F (G p5)) (E gO (E gT a1)) dT
lemma dU:a3 ob 1075183665 55847243780 di 2080 2146 8 [] Dt aa3=true:=by decide +kernel
lemma gV:N ob aa3 8:=c4 (I (G p5)) (E (a8 4091 H6) (E X2 a1)) dU
lemma gW:N lu aa3 8:=V (F (I (H e8))) gV
lemma gX:a5 kh 8:=b7 (V (I (I (H e8))) (a4 E7))
lemma dV:a3 ni yh ww sf 2080 2144 7 [] Du X=true:=by decide +kernel
lemma gY:a5 ni 7:=i8 (H (G p5)) (E O7 (E F6 a1)) dV
lemma gZ:a5 20724921536 7:=b7 (V (H (I (H e8))) (a4 gY))
lemma dW:a3 ms yd vr dy et 0x238a1861924 10 [] Dv aa3=true:=by decide +kernel
lemma hB:N ms aa3 10:=c4 (G (F p5)) (E (a8 4091 A9) (E (a8 4091 O4) (E y2 (E gW (E (a8 4091 gX) (E (a8 4091 gZ) (E Ti a1))))))) dW
lemma hC:N oc aa3 10:=V (G (H (H e8))) hB
lemma dX:a3 ec ff ez dw 32 32 11 af8 Dw ad2=true:=by decide +kernel
lemma hE:Y ec ad2 11 af8:=a9 (F (F p5)) (E (b8 (H ap8) hC) a1) dX
lemma hG:N fj ad8 7:=V (F (H (H e8))) r3
lemma dY:a3 ec ff ez dw 32 35 11 ai0 Dx ad8=true:=by decide +kernel
lemma hH:Y ec ad8 11 ai0:=a9 (I (F p5)) (E hG a1) dY
lemma dZ:a3 ec ff ez dw 32 35 11 af4 Dy ac6=true:=by decide +kernel
lemma hJ:Y ec ac6 11 af4:=a9 (H (F p5)) (E F4 a1) dZ
lemma eA:a3 ec ff ez dw 32 34 11 ah7 Dz ab1=true:=by decide +kernel
lemma hO:Y ec ab1 11 ah7:=a9 (G (I p5)) (E (b8 ak9 y1) a1) eA
lemma hQ:N rl ad1 8:=V (I (H (H e8))) W1
lemma eB:a3 ni yh ww sf 32 32 9 [] Ea ad1=true:=by decide +kernel
lemma hU:N ni ad1 9:=c4 (F (I p5)) (E hQ a1) eB
lemma hV:N 20724920339 ab3 9:=V (H (H (H e8))) hU
lemma eC:a3 ec ff ez dw 32 33 11 ag4 Eb ab3=true:=by decide +kernel
lemma hW:Y ec ab3 11 ag4:=a9 (I (I p5)) (E hV a1) eC
lemma hX:N 23622320150 aa4 4:=V (G (G (G f0))) f5
lemma hY:a5 pt 8:=b7 (V (F (G (G f0))) (a4 E7))
lemma eD:a3 ec ff ez dw ei 0x228a69a59269a2 11 [63,ea,du,ed,dv,aN,bR] Ec aa4=true:=by decide +kernel
lemma hZ:Y ec aa4 11 [63,ea,du,ed,dv,aN,bR]:=a9 (H (I p5)) (E (a8 3071 E9) (E X7 (E M9 (E (a8 3071 Z1) (E (a8 3071 y3) (E hX (E P1 (E Ao (E (a8 3071 hY) a1))))))))) eD
lemma iA:Y ec aa4 11 ag4:=b4 63 (H an3) hW (b3 (I (G (G f0))) hZ)
lemma iB:Y ec aa4 11 ah7:=b4 ed (H (G (G f0))) hO (b3 (G (F (G f0))) iA)
lemma iC:Y ec aa4 11 af4:=b4 dv (F am5) hJ (b3 (F (F (G f0))) iB)
lemma iD:Y ec aa4 11 ai0:=b4 du (H an6) hH (b3 (G am6) iC)
lemma iE:Y ec aa4 11 af8:=b4 ea (F am6) hE (b3 (I am6) iD)
lemma iF:N fg aa9 9:=V (I (F (G f0))) O8
lemma eE:a3 yu 34996273 902393862 jc 32 32 10 [] Ed aa9=true:=by decide +kernel
lemma iG:N yu aa9 10:=c4 (G (H p5)) (E iF a1) eE
lemma iH:N js aa9 9:=V (H (F (G f0))) Au
lemma eF:a3 jr sj pp dy 32 32 10 [] Ee aa9=true:=by decide +kernel
lemma iI:N jr aa9 10:=c4 (F (H p5)) (E iH a1) eF
lemma eG:a3 ec ff ez dw 2080 2080 11 ah1 Ef aa9=true:=by decide +kernel
lemma iJ:Y ec aa9 11 ah1:=a9 (I (H p5)) (E iG (E iI a1)) eG
lemma eH:a3 jr sj pp dy 32 32 10 [] Eg aa2=true:=by decide +kernel
lemma iK:N jr aa2 10:=c4 (H (H p5)) (E Rd a1) eH
lemma eI:a3 ec ff ez dw 2080 2144 11 ag1 Eh aa2=true:=by decide +kernel
lemma iL:Y ec aa2 11 ag1:=a9 (G (G p6)) (E iK (E M5 a1)) eI
lemma eJ:a3 ec ff ez dw 32 33 11 ai2 Ei ab0=true:=by decide +kernel
lemma iM:Y ec ab0 11 ai2:=a9 (F (G p6)) (E Au a1) eJ
lemma eK:a3 ec ff ez dw 32 33 11 ag6 Ej aa7=true:=by decide +kernel
lemma iN:Y ec aa7 11 ag6:=a9 (I (G p6)) (E Un a1) eK
lemma eL:a3 ec ff ez dw 32 32 11 af7 Ek aa1=true:=by decide +kernel
lemma iO:Y ec aa1 11 af7:=a9 (H (G p6)) (E Uq a1) eL
lemma eM:a3 ec ff ez dw 32 34 11 af2 El aa3=true:=by decide +kernel
lemma iP:Y ec aa3 11 af2:=a9 (G (F p6)) (E y2 a1) eM
lemma eN:a3 ec ff ez dw 32 34 11 af0 Em aa0=true:=by decide +kernel
lemma iQ:Y ec aa0 11 af0:=a9 (F (F p6)) (E y1 a1) eN
lemma iR:a5 kk 5:=b7 (V (G (I (G f0))) (a4 k5))
lemma U6:a5 L4 4:=b7 (V (F (I (G f0))) (a4 p8))
lemma iS:a5 mw 5:=b7 (V (I (I (G f0))) (a4 k5))
lemma iT:a5 iz 8:=b7 (V (H (I (G f0))) (a4 E9))
lemma iU:a5 rc 8:=b7 (V (G (H (G f0))) (a4 E9))
lemma iV:a5 20401172499 4:=b7 (V (F (H (G f0))) (a4 p8))
lemma eO:a3 ky sk wx eh gk 0x228a2 7 [] En X=true:=by decide +kernel
lemma iW:a5 ky 7:=i8 (I (F p6)) (E U6 (E Sp (E iV a1))) eO
lemma eP:a3 fs ot mq eh 32 31 8 [] Eo aa5=true:=by decide +kernel
lemma iX:Y fs aa5 8 []:=a9 (H (F p6)) (E M1 a1) eP
lemma iY:N 10117120 aa9 4:=V (I (H (G f0))) f5
lemma iZ:N 647495680 aa9 4:=V (H (H (G f0))) f5
lemma jA:N xr aa9 4:=V (G (G (F f0))) f5
lemma eQ:a3 fs ot mq eh ew 0x8e38e28e2 8 [aN] Ep aa9=true:=by decide +kernel
lemma jB:Y fs aa9 8 [aN]:=a9 (G (I p6)) (E (a8 3839 E3) (E Wb (E (a8 3839 y4) (E iY (E iZ (E jA a1)))))) eQ
lemma jC:N 664535079 aa2 7:=V (F (G (F f0))) C1
lemma jD:N 119304199 aa2 6:=V (I (G (F f0))) B0
lemma eR:a3 fs ot mq eh ey 0x218238a2 8 ah5 Eq aa2=true:=by decide +kernel
lemma jE:Y fs aa2 8 ah5:=a9 (F (I p6)) (E (a8 4031 E8) (E (a8 4031 E3) (E Ak (E jC (E jD a1))))) eR
lemma eS:a3 fs ot mq eh 32 33 8 aj5 Er aa6=true:=by decide +kernel
lemma jF:Y fs aa6 8 aj5:=a9 (I (I p6)) (E Y8 a1) eS
lemma jG:a5 tn 5:=b7 (V (H (G (F f0))) (a4 k5))
lemma eT:a3 fs ot mq eh ey 0x218a28a2 8 [dt,aN,dn,bR] Es X=true:=by decide +kernel
lemma jH:Y fs X 8 [dt,aN,dn,bR]:=a9 (H (I p6)) (E (a4 E3) (E (a4 E8) (E (a4 y4) (E (a4 jG) (E (a4 Qq) a1))))) eT
lemma jI:Y fs X 8 aj5:=b4 bR (I al1) jF (b3 (G (F (F f0))) jH)
lemma jJ:Y fs X 8 ah5:=b4 dt (G ak3) jE (b3 (F (F (F f0))) jI)
lemma jK:Y fs X 8 [aN]:=b4 dn (H ak3) jB (b3 (I am0) jJ)
lemma jL:Y fs X 8 []:=b4 aN (F ak3) iX (b3 ak2 jK)
lemma Fr:a5 fs 8:=b7 (j5 jL)
lemma jM:a5 je 8:=b7 (V (I (F (F f0))) (a4 Fr))
lemma eU:a3 ec ff ez dw ld xh 11 [63,ea,du,ed,dv,dt,aN,dn,bL,bR] Et X=true:=by decide +kernel
lemma jN:Y ec X 11 [63,ea,du,ed,dv,dt,aN,dn,bL,bR]:=a9 (G (H p6)) (E (a4 y4) (E (a4 P2) (E (a4 Sg) (E (a4 E9) (E (a4 Ut) (E (a4 Ax) (E (a4 E5) (E (a4 Ui) (E (a4 H6) (E (a4 Av) (E (a4 iR) (E (a4 U6) (E (a4 iS) (E (a4 iT) (E (a4 iU) (E (a4 iW) (E (a4 Fr) (E (a4 jM) a1)))))))))))))))))) eU
lemma jO:Y ec X 11 af0:=b4 ed (G ao5) iQ (b3 (H (F (F f0))) jN)
lemma jP:Y ec X 11 af2:=b4 ea (F al7) iP (b3 (G (I (F f0))) jO)
lemma jQ:Y ec X 11 af7:=b4 63 (G al0) iO (b3 (F (I (F f0))) jP)
lemma jR:Y ec X 11 ag6:=b4 dv (H aq0) iN (b3 (I (I (F f0))) jQ)
lemma jS:Y ec X 11 ai2:=b4 du (I al0) iM (b3 (H (I (F f0))) jR)
lemma jT:Y ec X 11 ag1:=b4 dt (G ak3) iL (b3 (G (H (F f0))) jS)
lemma jU:Y ec X 11 ah1:=b4 dn (H ak3) iJ (b3 (F (H (F f0))) jT)
lemma jV:Y ec X 11 af8:=b4 bL (F al4) iE (b3 (F al1) jU)
lemma jW:Y ec X 11 [aN]:=b4 bR (I al1) gU (b3 (H al1) jV)
lemma jX:Y ec X 11 []:=b4 aN (F ak3) gN (b3 ak2 jW)
lemma jY:a5 ec 11:=b7 (j5 jX)
lemma eV:a3 ep ic gm dz 2080 2146 11 [] Eu aa5=true:=by decide +kernel
lemma jZ:Y ep aa5 11 []:=a9 (F (H p6)) (E Uh (E Tr a1)) eV
lemma eW:a3 wp iu 21831971136 jc 32 32 10 [] Ev St=true:=by decide +kernel
lemma kA:N wp St 10:=c4 (I (H p6)) (E Uk a1) eW
lemma kB:N 520222687 ab2 10:=V (I (H (F f0))) kA
lemma eX:a3 ep ic gm dz 2080 2144 11 [aN] Ew ab2=true:=by decide +kernel
lemma kC:Y ep ab2 11 [aN]:=a9 (H (H p6)) (E kB (E Rc a1)) eX
lemma eY:a3 pe 35947648 zn eh gk 0x218a2 8 [] Ex aa0=true:=by decide +kernel
lemma kD:N pe aa0 8:=c4 (G (G p7)) (E (a8 4079 M7) (E (a8 4079 y5) (E V6 a1))) eY
lemma kE:a5 443025024 5:=b7 (V (H (H (F f0))) (a4 k5))
lemma eZ:a3 yi 36080768 969486912 dy fd 0x9219218e3921 10 [] Ey aa0=true:=by decide +kernel
lemma kF:N yi aa0 10:=c4 (F (G p7)) (E (a8 4079 Ru) (E (a8 4079 y5) (E (a8 4079 Sc) (E O3 (E W8 (E (a8 4079 M7) (E kD (E (a8 4079 kE) a1)))))))) eZ
lemma kG:N 511305630 aa9 10:=V (G (G (I f0))) kF
lemma fA:a3 ep ic gm dz 32 32 11 ae5 Ez aa9=true:=by decide +kernel
lemma kH:Y ep aa9 11 ae5:=a9 (I (G p7)) (E kG a1) fA
lemma Fs:N jy aa2 6:=V (F (G (I f0))) m0
lemma kI:N pg aa2 6:=V (I (G (I f0))) B0
lemma kJ:N 1864135 aa2 6:=V (H (G (I f0))) B0
lemma kK:N eo aa2 9:=V (G (F (I f0))) Y7
lemma kL:N ib aa7 7:=V (F (F (I f0))) C1
lemma kM:N 54774411264 aa7 6:=V (I (F (I f0))) B0
lemma kN:N 55616679936 aa7 6:=V (H (F (I f0))) B0
lemma kO:a5 20724842496 4:=b7 (V (G (I (I f0))) (a4 p8))
lemma fB:a3 vo 3255173120 52374876160 fq gl 0x8e1860 8 [] Fa aa7=true:=by decide +kernel
lemma kP:N vo aa7 8:=c4 (H (G p7)) (E kL (E kM (E kN (E (a8 4063 kO) a1)))) fB
lemma kQ:N 391999511 aa2 8:=V (F (I (I f0))) kP
lemma fC:a3 zo lf 357134662 jc et 0x218a08e38e3 10 [] Fb aa2=true:=by decide +kernel
lemma kR:N zo aa2 10:=c4 (G (F p7)) (E (a8 4031 Sm) (E Fs (E kI (E kJ (E kK (E Tc (E kQ a1))))))) fC
lemma fD:a3 ep ic gm dz 32 32 11 aj6 Fc aa2=true:=by decide +kernel
lemma kS:Y ep aa2 11 aj6:=a9 (F (F p7)) (E kR a1) fD
lemma kT:N ou St 9:=V (I (I (I f0))) M8
lemma fE:a3 vh 9667251200 55847244608 dr 2080 2080 10 [] Fd St=true:=by decide +kernel
lemma kU:N vh St 10:=c4 (I (F p7)) (E Z2 (E kT a1)) fE
lemma kV:N ij aa5 10:=V (H (I (I f0))) kU
lemma kW:Y ij ad0 10 []:=l9 [] (b8 al2 kV)
lemma kX:N kt ab6 7:=V (G (H (I f0))) C4
lemma fF:a3 ij ru pf dr 32 34 10 [aN] Fe ab6=true:=by decide +kernel
lemma kY:Y ij ab6 10 [aN]:=a9 (H (F p7)) (E kX a1) fF
lemma fG:a3 ij ru pf dr 32 33 10 ae5 Ff ad2=true:=by decide +kernel
lemma kZ:Y ij ad2 10 ae5:=a9 (G (I p7)) (E Rr a1) fG
lemma Ft:a5 tx 5:=b7 (V (F (H (I f0))) (a4 k5))
lemma Fu:N kt aa3 6:=V (I (H (I f0))) k4
lemma fH:a3 pe 35947648 zn eh ey 0x238a38e2 9 [] Fg ab5=true:=by decide +kernel
lemma lA:N pe ab5 9:=c4 (F (I p7)) (E (b8 (G am9) Fs) (E (a8 4027 Ft) (E (a8 4027 H9) (E (b8 (F am9) Fu) (E (a8 4027 Ap) a1))))) fH
lemma fI:a3 ij ru pf dr 32 32 10 ah0 Fh ab5=true:=by decide +kernel
lemma lB:Y ij ab5 10 ah0:=a9 (I (I p7)) (E lA a1) fI
lemma lC:N ts aa3 4:=V (H (H (I f0))) f5
lemma lD:a5 7188507 4:=b7 (V (G (G (H f0))) (a4 Sn))
lemma fJ:a3 ij ru pf dr fd 0x8659659248e1 10 [dt,aN,dq,bL] Fi aa3=true:=by decide +kernel
lemma lE:Y ij aa3 10 [dt,aN,dq,bL]:=a9 (H (I p7)) (E (a8 4091 O6) (E Fu (E (a8 4091 E4) (E (a8 4091 k5) (E lC (E Tl (E (a8 4091 lD) (E (a8 4091 Sk) a1)))))))) fJ
lemma lF:Y ij aa3 10 ah0:=b4 dt (I am7) lB (b3 (F (G (H f0))) lE)
lemma lG:Y ij aa3 10 ae5:=b4 bL (I (G (H f0))) kZ (b3 (F ak7) lF)
lemma lH:Y ij aa3 10 [aN]:=b4 dq (F al5) kY (b3 (H ak7) lG)
lemma lI:Y ij aa3 10 []:=b4 aN (I al5) kW (b3 ak2 lH)
lemma lJ:N ij aa3 10:=j5 lI
lemma fK:a3 ep ic gm dz 32 32 11 ai8 Fj aa3=true:=by decide +kernel
lemma lK:Y ep aa3 11 ai8:=a9 (G (H p7)) (E lJ a1) fK
lemma fL:a3 ep ic gm dz 32 34 11 ah8 Fk ab0=true:=by decide +kernel
lemma lL:Y ep ab0 11 ah8:=a9 (F (H p7)) (E Ug a1) fL
lemma fM:a3 ep ic gm dz 32 33 11 ag5 Fl aa1=true:=by decide +kernel
lemma lM:Y ep aa1 11 ag5:=a9 (I (H p7)) (E E2 a1) fM
lemma fN:a3 ep ic gm dz 32 33 11 af9 Fm aa0=true:=by decide +kernel
lemma lN:Y ep aa0 11 af9:=a9 (H (H p7)) (E M3 a1) fN
lemma fO:a3 ep ic gm dz 32 33 11 af1 Fn aa4=true:=by decide +kernel
lemma lO:Y ep aa4 11 af1:=a9 (G M0) (E Y5 a1) fO
lemma fP:a3 ep ic gm dz 32 33 11 ae9 Fo St=true:=by decide +kernel
lemma lP:Y ep St 11 ae9:=a9 (F M0) (E Y7 a1) fP
lemma lQ:a5 ln 5:=b7 (V (H (G (H f0))) (a4 k5))
lemma lR:a5 ty 5:=b7 (V (G (F (H f0))) (a4 k5))
lemma lS:a5 116508 4:=b7 (V (F (F (H f0))) (a4 p8))
lemma lT:a5 tr 4:=b7 (V (I (F (H f0))) (a4 p8))
lemma lU:a5 xt 7:=b7 (V (H (F (H f0))) (a4 p9))
def Dg:List J:=[j0 31 0x1fffffffc0000000003fff 0x401804030180c02000000000802000004663 0x40001001041000000000000 0 fe,j0 1984 0x7fffe000000000000003ffc000 0x38060180c06000000380300c0084104738084 0x40041040040040041040000000 0 fe,j0 0x1f000 0xff800000000000000000fc000000 0x1c0780e070000701c1c03c0701008278840808 0x1040000041040000001001000041 0 fe,j0 0x7c0000 0x3fffffff00000000000000007fff00000000 0x20000000001808020200c01802330c01081000 0x1001000000000040000001000 0 fe,j0 0x1f000000 0x3fc0000000000000000000003f800000000000 0x38070380e0703c1c0700e03c441082002110 0x1001000000001001000040040040 0 fe,j0 0x1041041 0x3ff000000000000ffc0001f0000001f 0x488a12800221104444905000400130810801c 0x1041040001000000040000001001 0 fe,j0 0x2082082 0x3fc000000000003fe00000003f8000000fc000 0x1084411088a4002804809039104100c4221 0x41000000001000001041000000 0 fe,j0 0x4104104 0x7fc00000000000000000007e000000000 0x9525000a6452488a91212224804e020210442 0x1000041041040000041001 0 fe,j0 0x8208208 0x3ff80000ff80000007ff00007800fc0001e0 0x2000211080040101020004090480084420180 0x41040000001041000040 0 fe,j0 0x10410410 0x7fc01ff8000000000003f03e00 0x30240482409000230004a09420220843803800 0x41040000041000000000000 0 fe]
set_option maxHeartbeats 0 in
lemma cN:Dg=j4 ep ic Fp X:=by rfl
noncomputable abbrev dE:=v8 ep ic gm dz fu
abbrev U4:=n5 dz fu uw 11 [63,4032,ea,du,ed,dt,aN,dn,dq,bL] ep Dg
abbrev L1:=U4.flatMap (fun s=>t4 ep dz fu 10 (true,s))
noncomputable abbrev K6:=K4 ep ic gm dz fu 10
lemma bX:(L1.take 19).all (K6)=true:=by decide +kernel
lemma bY:((L1.drop 19).take 20).all (K6)=true:=by decide +kernel
lemma bZ:(L1.drop 39).all (K6)=true:=by decide +kernel
lemma dA:L1.all (K6)=true:=B2 bX (n1 bY bZ)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fQ:U4.all (dE 11)=true:=R0 ep ic gm dz fu 8 U4 (by decide +kernel) dA
lemma lV:Y ep X 11 [63,4032,ea,du,ed,dt,aN,dn,dq,bL]:=Bs cN (I M0) (E (a4 N9) (E (a4 p9) (E (a4 H8) (E (a4 O6) (E (a4 O7) (E (a4 U6) (E (a4 P2) (E (a4 E4) (E (a4 Ft) (E (a4 H9) (E (a4 Ap) (E (a4 y3) (E (a4 C3) (E (a4 y4) (E (a4 lQ) (E (a4 lR) (E (a4 lS) (E (a4 lT) (E (a4 lU) a1))))))))))))))))))) fQ
lemma lW:Y ep X 11 ae9:=b4 4032 (I an5) lP (b3 (G (I (H f0))) lV)
lemma lX:Y ep X 11 af1:=b4 bL (F al4) lO (b3 (F (I (H f0))) lW)
lemma lY:Y ep X 11 af9:=b4 ed (G ao5) lN (b3 (I (I (H f0))) lX)
lemma lZ:Y ep X 11 ag5:=b4 63 (G al0) lM (b3 (H (I (H f0))) lY)
lemma mA:Y ep X 11 ah8:=b4 du (I al0) lL (b3 (G (H (H f0))) lZ)
lemma mB:Y ep X 11 ai8:=b4 ea (F al7) lK (b3 (F (H (H f0))) mA)
lemma mC:Y ep X 11 aj6:=b4 dt (G ak3) kS (b3 (I (H (H f0))) mB)
lemma mD:Y ep X 11 ae5:=b4 dn (H ak3) kH (b3 (H (H (H f0))) mC)
lemma mE:Y ep X 11 [aN]:=b4 dq (H al7) kC (b3 (H ak7) mD)
lemma mF:Y ep X 11 []:=b4 aN (F ak3) jZ (b3 ak2 mE)
lemma mG:a5 ep 11:=b7 (j5 mF)
def U3:List J:=[j0 63 0xfffffffffffffff0000000000000000000fffff 0x60008006002000c0040030018006001800c001000000000000000002000800400000000118663 0x40000000040001001001041001001 0 en,j0 4032 0x1ffffffffff000000000000000000000000000007ffff00000 0x18007001801c003001800c00e00180000000000000e00380018003080080040810008e1ce00084 0x1000000000041000000000040000000000 0 en,j0 0x3f000 0xffffffe000000000000000000000000000000000000fff8000000000 0x1e003800e00e003c00e0070000000001e007000e00f001c001e001c004101001021ef0021000808 0x1000040040000000000000000041041 0 en,j0 0xfc0000 0x1ffffffffff000000000000000000000000000000000000007ffff0000000000000 0xe000c00700300000000000003000e00600180030030006000e000e000800238e1c2001042021000 0x1000001001040040040001000000 0 en,j0 0x3f000000 0x1ffe00000000000000000000000000000000000000000000007f800000000000000000 0xf001f0078000003c00f007803c00f007801e007c03c007800f000f0010027c410204102080042110 0x41041000000041040001001041001001 0 en,j0 0xfc0000000 0xffffffffffe000000000000000000000000000000000000000000000ffff80000000000000000000 0x1c01c003003800c0070018006003800c00180070007000e71c00020008004100084000 0x40040000001000000001040001040040040 0 en,j0 0x41041041 0x7ffe0000000003fff00000000000000000000000000007fff001f800003f000000000001f 0x1028109000002404501280000420108082021004204120848102800000038400023021020420001c 0x40040041000001040001000041000 0 en,j0 0x82082082 0x1fff8001ffe000000000000000000000003fff00000000000000007e07f800000000003f00000 0x24200001220000084044011010802202480a400001200280024002400e003882040420003108221 0x40000000001041000000 0 en,j0 0x104104104 0x3ffc0000000000000000000000000000000000000000003fc00000000000000 0x2094212884c44a49280008a648512149092448885484491112091109210408031c00840408410442 0x1001001001041041040041040040 0 en,j0 0x208208208 0xfffe0000000001fffc0000000007ffe000000000000000007fff8000f800007c00001f80000001e0 0x4041010010000021010810800002000800100100820200000202180010440000108810800180 0x1001000000000000000001040000000041 0 en,j0 0x410410410 0x7ffc0000001fff800000000000000000000001fc007e00 0x450086022809809201481240a2024414500001218a280000245024504208201040810801e0007800 0x40040040000040041001040000040001 0 en,j0 ew 0xfff8001fff8000000fffe0000000000000000000000fe07e000f8000 0x8801080440120120028024000004880000510242000014404880488084104020810e0070000e0000 0x40001000000040001000040000000001040 0 en]
set_option maxHeartbeats 0 in
lemma cO:U3=j4 b5 fv Fq (B 4095):=by rfl
noncomputable abbrev dF:=v8 b5 fv gp dp es
abbrev U5:List h9:=[⟨0,AX s7 (f1 U3),U3⟩]
abbrev l3:=U5.flatMap (fun s=>t4 b5 dp es 13 (true,s))
noncomputable abbrev n0:=K4 b5 fv gp dp es 13
noncomputable abbrev B9:=K4 b5 fv gp dp es 12
lemma cA:(l3.take 2).all (n0)=true:=by decide +kernel
lemma cB:((l3.drop 2).take 4).all (n0)=true:=by decide +kernel
lemma cC:((l3.drop 6).take 1).all (n0)=true:=by decide +kernel
abbrev K1:=((l3.drop 7).take 1).flatMap (t4 b5 dp es 12)
lemma Zt:(K1.take 9).all (B9)=true:=by decide +kernel
lemma Zu:((K1.drop 9).take 15).all (B9)=true:=by decide +kernel
lemma Zv:(K1.drop 24).all (B9)=true:=by decide +kernel
lemma aH:K1.all (B9)=true:=B2 Zt (n1 Zu Zv)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cD:((l3.drop 7).take 1).all (n0)=true:=Q8 b5 fv gp dp es 10 ((l3.drop 7).take 1) (by decide +kernel) aH
lemma cE:((l3.drop 8).take 2).all (n0)=true:=by decide +kernel
lemma cF:((l3.drop 10).take 4).all (n0)=true:=by decide +kernel
lemma cG:((l3.drop 14).take 1).all (n0)=true:=by decide +kernel
lemma cH:((l3.drop 15).take 1).all (n0)=true:=by decide +kernel
abbrev T6:=((l3.drop 16).take 1).flatMap (t4 b5 dp es 12)
lemma Zw:(T6.take 26).all (B9)=true:=by decide +kernel
lemma Zx:(T6.drop 26).all (B9)=true:=by decide +kernel
lemma aI:T6.all (B9)=true:=B2 Zw Zx
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma cI:((l3.drop 16).take 1).all (n0)=true:=Q8 b5 fv gp dp es 10 ((l3.drop 16).take 1) (by decide +kernel) aI
lemma cJ:((l3.drop 17).take 4).all (n0)=true:=by decide +kernel
lemma bH:((l3.drop 21).take 1).all (n0)=true:=by decide +kernel
lemma bI:((l3.drop 22).take 3).all (n0)=true:=by decide +kernel
lemma bJ:((l3.drop 25).take 4).all (n0)=true:=by decide +kernel
lemma bK:((l3.drop 29).take 2).all (n0)=true:=by decide +kernel
lemma bM:((l3.drop 31).take 11).all (n0)=true:=by decide +kernel
lemma bN:((l3.drop 42).take 2).all (n0)=true:=by decide +kernel
lemma bO:(l3.drop 44).all (n0)=true:=by decide +kernel
lemma dB:l3.all (n0)=true:=B2 cA (n1 cB (n1 cC (n1 cD (n1 cE (n1 cF (n1 cG (n1 cH (n1 cI (n1 cJ (n1 bH (n1 bI (n1 bJ (n1 bK (n1 bM (n1 bN bO)))))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fR:U5.all (dF 14)=true:=R0 b5 fv gp dp es 11 U5 (by decide +kernel) dB
lemma mH:Y b5 (B 4095) 14 (B 4095):=Xh cO (H M0) (E (a8 4095 q8D) (E (a8 4095 w8) (E (a8 4095 q8E) (E (a8 4095 N5) (E (a8 4095 Us) (E (a8 4095 Si) (E (a8 4095 Rm) (E (a8 4095 Ut) (E (a8 4095 q8F) (E (a8 4095 H8) (E (a8 4095 Y9) (E (a8 4095 Aw) (E (a8 4095 Ux) (E (a8 4095 Uo) (E (a8 4095 q8K) (E (a8 4095 q8L) (E (a8 4095 Z8) (E (a8 4095 Uj) (E (a8 4095 gL) (E (a8 4095 N4) (E (a8 4095 Y3) (E (a8 4095 Uf) (E (a8 4095 jY) (E (a8 4095 mG) a1)))))))))))))))))))))))) fR
abbrev aY:List ℕ:=[3963,3959,3935,3966,3965,3951,3967,3579,3575,3551,3582,3581,3567,3583,2043,2039,2015,2046,2045,2031,2047,3835,3831,3807,3838,3837,3823,3839,3067,3063,3039,3070,3069,3055,3071,4027,4023,3999,4030,4029,4015,4031,4091,4087,4063,4094,4093,4079,4095]
set_option maxRecDepth 100000 in
lemma bC:Z b5 g6 gp dp 0 0 14 []=true:=by decide +kernel
set_option maxRecDepth 100000 in
lemma Zq:(n5 dp 0 0 14 [] b5 (j4 b5 g6 [] X)).all (fun s=>aY.any (fun m=>s.ws.map J.tt==B m))=true:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma Zz:a5 b5 14:=Zs bC g0 Zq (E q9f (E q9k (E q9q (E q9u (E q9H (E wK (E wL (E wM (E yL (E yN (E yP (E yQ (E zS (E q1m (E q1n (E q1o (E q1r (E q1s (E q1t (E q1u (E q3E (E q3F (E q4p (E q4u (E q4y (E q4z (E q4A (E q4D (E q61 (E q62 (E q63 (E q64 (E q65 (E q66 (E q67 (E q68 (E q69 (E q6a (E q6b (E q6c (E q6d (E q6y (E q6Y (E q7t (E q85 (E q8A (E q8B (E q8C (E mH a1)))))))))))))))))))))))))))))))))))))))))))))))))
theorem refute_core (C:Circuit) (hF:∀ g ∈ C.gates,U1 g)
  (hN:PEqualNP.NotBracket.notCount C ≤ 1) (hs:C.size ≤ 14)
  (hrep:PEqualNP.Represents.Represents (fun (u:Fin 6) (v:Fin 6)=>(11848289465:ℕ).testBit (6*u.val+v.val)) C):False:=by
 have hinv:∀ i,j2 b5 (Ay b5) (f8 y0 i):=by
  intro i;by_cases h:i < 12
  . have hm:=List.all_eq_true.mp bE i (List.mem_range.mpr h)
    simp only [AF,BP,CD] at hm
    rcases hm with (h0 | h1) | hmem
    . exact AL h0
    . exact AI (AL h1)
    . by_cases hx0:f8 y0 i=0
      . exact AL hx0
      . by_cases hx1:f8 y0 i=b5
        . exact AI (AL hx1)
        . obtain ⟨u,hu,heq⟩:=List.mem_map.mp hmem
          exact AI (AI (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u,hu,heq⟩),hx0,hx1⟩))
  . exact AL (aD Dd (CA h))
 have hfin:f8 (G8 C.gates y0) C.output=g6:=by
  rw [← bD,f8,aL,FN]
  congr 1;unfold y0;rw [FN]
  apply List.map_congr_left;intro p _;exact hrep p.1 p.2
 have hb:=J3 (nu2:=1) (aM C.gates hF F8.1 F8.2.1 12 y0 (Ay b5) Dd cP hinv C.output hfin) hs (by rw [Xg];exact hN)
 rw [← F8.2.2] at hb
 exact Zz hb
end CircP
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity in
theorem dH (C:Circuit) (hf:FanInTwo C)
  (_:NestedCover.ReadsBack 12 C)
  (hn:PEqualNP.NotBracket.notCount C ≤ 1)
  (hr:PEqualNP.Represents.Represents (fun (u v:Fin 6) =>
   (11848289465:ℕ).testBit (6*u.val+v.val)) C):15 ≤ C.size:=by
 by_contra h
 exact PEqualNP.Outside.V_meta_125033__k15_aux.refute_core C
  (fun g hg=>⟨(hf g hg).1,(hf g hg).2⟩) hn (by omega) hr
def U2:PEqualNP.CircuitLowerBounds.Circuit:=⟨[⟨.or,[6,9]⟩,⟨.or,[1,7]⟩,⟨.or,[0,12]⟩,⟨.or,[4,13]⟩,⟨.or,[3,14]⟩,⟨.or,[3,9]⟩,⟨.and,[15,16]⟩,⟨.or,[11,17]⟩,⟨.or,[2,8]⟩,⟨.or,[18,20]⟩,⟨.or,[13,14]⟩,⟨.not,[21]⟩,⟨.and,[19,20]⟩,⟨.and,[22,23]⟩,⟨.or,[24,25]⟩],26⟩
theorem dD:PEqualNP.MetaComplexity.FanInTwo U2:=by
 intro g hg
 simp only [U2,CH,List.not_mem_nil,or_false] at hg
 rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
end PEqualNP.Outside.V_meta_125033__k15_aux
open PEqualNP.Outside.V_meta_125033__k15_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_125033__k15 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 11848289465 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.NotBracket.notCount C ≤ 1 →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 11848289465 (6 * i.val + j.val)) C →
  15 ≤ C.size) := by
  refine ⟨⟨U2, dD, ?_, ?_, ?_, ?_⟩, fun C hb hrb hn hr => dH C hb hrb hn hr⟩
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · unfold PEqualNP.NotBracket.notCount
    decide +kernel
  · decide +kernel
  · unfold PEqualNP.Represents.Represents
    decide +kernel
