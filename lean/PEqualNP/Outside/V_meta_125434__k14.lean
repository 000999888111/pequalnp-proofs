import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_125434__k14_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open Nat renaming beq → F, lor → I, land → U, eq_of_testBit_eq → X, testBit_land → jy, beq_eq → jv, testBit_lor → jz, succ → jc, testBit_xor → jf, testBit_two_pow_sub_one → ji, or_comm → jn, and_comm → jr, sub → js, and_self → jB, ble → jD, and_assoc → jF, xor → jH, mul_comm → jL, pow_succ → jM, lt_of_succ_lt_succ → jN, div_lt_of_lt_mul → jS, le_of_not_lt → xx, ble_eq → xc, testBit_div_two_pow → xe, testBit_mod_two_pow → xf, xor_assoc → xo, or_zero → xp, succ_lt_succ → xw, zero_lt_succ → xA, or_assoc → xC, xor_self → xE, zero_or → xF, add → xG, rec → xI
open Or renaming inr → G, inl → V
open Finset renaming mem_insert → H, mem_singleton → N, card_insert_of_notMem → O, mem_filter → Y, mem_union_right → jj, mem_union_left → jx, insert_subset_insert → jg, card_singleton → jk, mem_insert_self → jl, mem_erase → jo, mem_insert_of_mem → jp, card_union_le → jC, card_insert_le → jG, mem_singleton_self → jO, subset_union_right → jP, insert_eq_of_mem → jY, erase_subset → jZ, mem_union → xj, singleton_subset_iff → xy, mem_image_of_mem → xd, filter_insert → xl, pair_comm → xu
open Bool renaming false_eq_true → J, rec → Z, not_true → jt, or_eq_true → jE, and_eq_true_iff → jI, eq_false_iff → xz, not_eq_true' → xh, not_false → xi, and_eq_true → xk, and_self → xn, and_false → xD
open List renaming mem_toFinset → jq, length_cons → ja, toFinset_card_of_nodup → jb, nodup_cons → jd, mem_cons → je, getD_eq_getElem?_getD → jh, length_map → jm, getElem_mem → ju, map_cons → jw, mem_map → jA, getElem?_eq_getElem → jJ, mem_cons_of_mem → jK, any_eq_true → jQ, rec → jR, toFinset_cons → jT, mem_append → jU, sum_cons → jW, eq_nil_of_length_eq_zero → jX, any_append → xv, append_assoc → xq, mem_filter → xg, all_eq_true → xm, getD_cons_succ → xr, getD_cons_zero → xt, nil_append → xB, range → xH
open Prod renaming snd → jV
abbrev F0 := Finset
abbrev L0 := List
abbrev B0 := Bool
section LiveT
variable {α:Type} [DecidableEq α] (bop:α->α->F0 α) (uop:α->F0 α) (goal:α)
def yi:ℕ->ℕ->F0 α->Prop
 | 0,_,av=>goal∈av
 | k+1,t,av=>yi k t av∨
     (∃ a∈av,∃ b∈av,a≠b∧∃ z∈bop a b,yi k t (insert z av))∨
     (1<=t∧∃ a∈av,∃ z∈uop a,yi k (t - 1) (insert z av))
def yb:ℕ->ℕ->F0 α->F0 α->Prop
 | 0,_,av0,av=>av⊆av0
 | u+1,t,av0,av=>yb u t av0 av∨
     (∃ a∈av0,∃ b∈av0,a≠b∧∃ z∈bop a b,yb u t (insert z av0) av)∨
     (1<=t∧∃ a∈av0,∃ z∈uop a,yb u (t - 1) (insert z av0) av)
def qW (vh:B0) (A:F0 α) (z:α):Prop:=
 match vh with
 | false=>∃ a b,a≠b∧A={a,b}∧z∈bop a b
 | true=>∃ a,A={a}∧z∈uop a
def yB (s:F0 α) (vh:B0) (z:α) (s':F0 α):Prop:=
 ∃ A xR:F0 α,qW bop uop vh A z∧z∉s∧s=A ∪ xR∧s'=insert z xR
def xT:L0 (B0 × α)->ℕ->F0 α->Prop
 | [],_,s=>s={goal}
 | (false,z)::zs,t,s=>∃ s',yB bop uop s false z s'∧xT zs t s'
 | (true,z)::zs,t,s=>1<=t∧∃ s',yB bop uop s true z s'∧xT zs (t - 1) s'
variable {bop uop goal}
theorem buildT_mono_k {k n t:ℕ} {av:F0 α} (h:yi bop uop goal k t av) (hle:k<=n):
   yi bop uop goal n t av:=by
 induction hle with
 | refl=>exact h
 | step _ ih=>exact V ih
theorem buildT_mono_t {k t1 t2:ℕ} {av:F0 α} (h:yi bop uop goal k t1 av) (hle:t1<=t2):
   yi bop uop goal k t2 av:=by
 induction k generalizing t1 t2 av with
 | zero=>exact h
 | succ k ih=>
   rcases h with skip | ⟨a,ha,b,hb,hab,z,hz,tail⟩ | ⟨ht,a,ha,z,hz,tail⟩
   · exact V (ih skip hle)
   · exact G (V ⟨a,ha,b,hb,hab,z,hz,ih tail hle⟩)
   · exact G (G ⟨by omega,a,ha,z,hz,ih tail (by omega)⟩)
theorem qu {k t:ℕ} {av:F0 α} (h:yi bop uop goal k t av):
   yi bop uop goal k (min t k) av:=by
 induction k generalizing t av with
 | zero=>exact h
 | succ k ih=>
   rcases h with skip | ⟨a,ha,b,hb,hab,z,hz,tail⟩ | ⟨ht,a,ha,z,hz,tail⟩
   · exact V (buildT_mono_t (ih skip) (by omega))
   · exact G (V ⟨a,ha,b,hb,hab,z,hz,buildT_mono_t (ih tail) (by omega)⟩)
   · have hsub:min (t - 1) k=min t (k+1) - 1:=by omega
     exact G (G ⟨by omega,a,ha,z,hz,hsub ▸ ih tail⟩)
theorem vF {k t:ℕ} {av1 av2:F0 α} (h:yi bop uop goal k t av1) (hsub:av1⊆av2):
   yi bop uop goal k t av2:=by
 induction k generalizing t av1 av2 with
 | zero=>exact hsub h
 | succ k ih=>
   rcases h with skip | ⟨a,ha,b,hb,hab,z,hz,tail⟩ | ⟨ht,a,ha,z,hz,tail⟩
   · exact V (ih skip hsub)
   · exact G (V ⟨a,hsub ha,b,hsub hb,hab,z,hz,ih tail (jg z hsub)⟩)
   · exact G (G ⟨ht,a,hsub ha,z,hz,ih tail (jg z hsub)⟩)
theorem aq {u t1 t2:ℕ} {av0 av:F0 α}
   (h:yb bop uop u t1 av0 av) (hle:t1<=t2):yb bop uop u t2 av0 av:=by
 induction u generalizing t1 t2 av0 with
 | zero=>exact h
 | succ u ih=>
   rcases h with skip | ⟨a,ha,b,hb,hab,z,hz,tail⟩ | ⟨ht,a,ha,z,hz,tail⟩
   · exact V (ih skip hle)
   · exact G (V ⟨a,ha,b,hb,hab,z,hz,ih tail hle⟩)
   · exact G (G ⟨by omega,a,ha,z,hz,ih tail (by omega)⟩)
theorem yW {u t:ℕ} {av0 av1 av2:F0 α}
   (h:yb bop uop u t av0 av1) (hsub:av2⊆av1):yb bop uop u t av0 av2:=by
 induction u generalizing t av0 with
 | zero=>exact hsub.trans h
 | succ u ih=>
   rcases h with skip | ⟨a,ha,b,hb,hab,z,hz,tail⟩ | ⟨ht,a,ha,z,hz,tail⟩
   · exact V (ih skip)
   · exact G (V ⟨a,ha,b,hb,hab,z,hz,ih tail⟩)
   · exact G (G ⟨ht,a,ha,z,hz,ih tail⟩)
theorem vV {u m tu tm:ℕ} {av0 av:F0 α}
   (hr:yb bop uop u tu av0 av) (hb:yi bop uop goal m tm av):
   yi bop uop goal (u+m) (tu+tm) av0:=by
 induction u generalizing tu av0 with
 | zero=>simpa using buildT_mono_t (vF hb hr) (Nat.le_add_left tm tu)
 | succ u ih=>
   rw [Nat.succ_add]
   rcases hr with skip | ⟨a,ha,b,hb',hab,z,hz,tail⟩ | ⟨ht,a,ha,z,hz,tail⟩
   · exact V (ih skip)
   · exact G (V ⟨a,ha,b,hb',hab,z,hz,ih tail⟩)
   · have hsub:tu - 1+tm=tu+tm - 1:=by omega
     exact G (G ⟨by omega,a,ha,z,hz,hsub ▸ ih tail⟩)
theorem vs {u t:ℕ} {av0 av:F0 α} (h:yb bop uop u t av0 av):
   yb bop uop (u+1) t av0 av:=V h
theorem vB {u t:ℕ} {av0 av:F0 α} (h:yb bop uop u t av0 av)
   {a b z:α} (ha:a∈av) (hb:b∈av) (hab:a≠b) (hz:z∈bop a b):
   yb bop uop (u+1) t av0 (insert z av):=by
 induction u generalizing t av0 with
 | zero=>exact G (V ⟨a,h ha,b,h hb,hab,z,hz,jg z h⟩)
 | succ u ih=>
   rcases h with skip | ⟨x,hx,y,hy,hxy,w,hw,tail⟩ | ⟨ht,x,hx,w,hw,tail⟩
   · exact V (ih skip)
   · exact G (V ⟨x,hx,y,hy,hxy,w,hw,ih tail⟩)
   · exact G (G ⟨ht,x,hx,w,hw,ih tail⟩)
theorem vC {u t:ℕ} {av0 av:F0 α} (h:yb bop uop u t av0 av)
   {a z:α} (ha:a∈av) (hz:z∈uop a):
   yb bop uop (u+1) (t+1) av0 (insert z av):=by
 induction u generalizing t av0 with
 | zero=>exact G (G ⟨Nat.succ_pos t,a,h ha,z,hz,jg z h⟩)
 | succ u ih=>
   rcases h with skip | ⟨x,hx,y,hy,hxy,w,hw,tail⟩ | ⟨ht,x,hx,w,hw,tail⟩
   · exact V (ih skip)
   · exact G (V ⟨x,hx,y,hy,hxy,w,hw,ih tail⟩)
   · have hsub:t - 1+1=t:=by omega
     exact G (G ⟨by omega,x,hx,w,hw,by simpa [hsub] using ih tail⟩)
theorem zt {u t:ℕ} {av0 s s':F0 α} {vh:B0} {z:α}
   (hr:yb bop uop u t av0 s) (hs:yB bop uop s vh z s'):
   yb bop uop (u+1) (t+vh.toNat) av0 s':=by
 rcases hs with ⟨A,xR,hok,_,hseq,rfl⟩
 have hsub:xR⊆s:=hseq ▸ jP
 cases vh with
 | false=>
   rcases hok with ⟨a,b,hab,rfl,hz⟩
   have ha:a∈s:=hseq ▸ jx _ (by simp)
   have hb:b∈s:=hseq ▸ jx _ (by simp)
   simpa using yW (vB hr ha hb hab hz) (jg z hsub)
 | true=>
   rcases hok with ⟨a,rfl,hz⟩
   have ha:a∈s:=hseq ▸ jx _ (by simp)
   simpa using yW (vC hr ha hz) (jg z hsub)
theorem vw {zs:L0 (B0 × α)} {t1 t2:ℕ} {s:F0 α}
   (h:xT bop uop goal zs t1 s) (hle:t1<=t2):xT bop uop goal zs t2 s:=by
 induction zs generalizing t1 t2 s with
 | nil=>exact h
 | cons p zs ih=>
   rcases p with ⟨u,z⟩
   cases u with
   | false=>
     rcases h with ⟨s',hs,htl⟩
     exact ⟨s',hs,ih htl hle⟩
   | true=>
     rcases h with ⟨ht,s',hs,htl⟩
     exact ⟨by omega,s',hs,ih htl (by omega)⟩
theorem vT {k t:ℕ} {av:F0 α} (h:yi bop uop goal k t av):
   ∃ zs:L0 (B0 × α),zs.length<=k∧∃ s⊆av,xT bop uop goal zs t s:=by
 induction k generalizing t av with
 | zero=>exact ⟨[],Nat.le_refl 0,{goal},xy.mpr h,rfl⟩
 | succ k ih=>
   rcases h with skip | ⟨a,ha,b,hb,hab,z,hz,tail⟩ | ⟨ht,a,ha,z,hz,tail⟩
   · obtain ⟨zs,hlen,s,hs,htr⟩:=ih skip
     exact ⟨zs,Nat.le_succ_of_le hlen,s,hs,htr⟩
   · obtain ⟨zs,hlen,s1,hs1,htr⟩:=ih tail
     by_cases sub:s1⊆av
     · exact ⟨zs,Nat.le_succ_of_le hlen,s1,sub,htr⟩
     · have hzmem:z∈s1:=by
         by_contra hn; apply sub; intro u hu
         rcases H.mp (hs1 hu) with rfl | ok
         · exact False.elim (hn hu)
         · exact ok
       have hzout:z∉av:=fun hh=>sub ((jY hh) ▸ hs1)
       let xR:=s1.erase z
       have hrest:xR⊆av:=by
         intro u hu; have hu':=jo.mp hu
         exact (H.mp (hs1 hu'.2)).resolve_left hu'.1
       let s:F0 α:=({a,b}:F0 α) ∪ xR
       have hs:s⊆av:=Finset.union_subset (Finset.insert_subset ha (xy.mpr hb)) hrest
       refine ⟨(false,z)::zs,Nat.succ_le_succ hlen,s,hs,insert z xR,
         ⟨{a,b},xR,⟨a,b,hab,rfl,hz⟩,fun hm=>hzout (hs hm),rfl,rfl⟩,?_⟩
       simpa [xR,Finset.insert_erase hzmem] using htr
   · obtain ⟨zs,hlen,s1,hs1,htr⟩:=ih tail
     by_cases sub:s1⊆av
     · exact ⟨zs,Nat.le_succ_of_le hlen,s1,sub,vw htr (by omega)⟩
     · have hzmem:z∈s1:=by
         by_contra hn; apply sub; intro u hu
         rcases H.mp (hs1 hu) with rfl | ok
         · exact False.elim (hn hu)
         · exact ok
       have hzout:z∉av:=fun hh=>sub ((jY hh) ▸ hs1)
       let xR:=s1.erase z
       have hrest:xR⊆av:=by
         intro u hu; have hu':=jo.mp hu
         exact (H.mp (hs1 hu'.2)).resolve_left hu'.1
       let s:F0 α:={a} ∪ xR
       have hs:s⊆av:=Finset.union_subset (xy.mpr ha) hrest
       refine ⟨(true,z)::zs,Nat.succ_le_succ hlen,s,hs,ht,insert z xR,
         ⟨{a},xR,⟨a,rfl,hz⟩,fun hm=>hzout (hs hm),rfl,rfl⟩,?_⟩
       simpa [xR,Finset.insert_erase hzmem] using htr
theorem zy {zs:L0 (B0 × α)} {t:ℕ} {s:F0 α}
   (h:xT bop uop goal zs t s):yi bop uop goal zs.length t s:=by
 induction zs generalizing t s with
 | nil=>change s={goal} at h; rw [h]; exact jO goal
 | cons p zs ih=>
   rcases p with ⟨u,z⟩
   cases u with
   | false=>
     rcases h with ⟨s',⟨A,xR,⟨a,b,hab,rfl,hz⟩,_,hseq,rfl⟩,htl⟩
     have hb:=ih htl
     have hsub:insert z xR⊆insert z s:=jg z (hseq ▸ jP)
     exact G (V ⟨a,hseq ▸ jx _ (by simp),
       b,hseq ▸ jx _ (by simp),hab,z,hz,vF hb hsub⟩)
   | true=>
     rcases h with ⟨ht,s',⟨A,xR,⟨a,rfl,hz⟩,_,hseq,rfl⟩,htl⟩
     have hb:=ih htl
     have hsub:insert z xR⊆insert z s:=jg z (hseq ▸ jP)
     exact G (G ⟨ht,a,hseq ▸ jx _ (by simp),z,hz,vF hb hsub⟩)
theorem yc {zs:L0 (B0 × α)} {t:ℕ} {s:F0 α}
   (h:xT bop uop goal zs t s):s.card<=zs.length+1:=by
 induction zs generalizing t s with
 | nil=>change s={goal} at h; simp [h]
 | cons p zs ih=>
   rcases p with ⟨u,z⟩
   cases u with
   | false=>
     rcases h with ⟨s',⟨A,xR,⟨a,b,_,rfl,_⟩,hout,rfl,rfl⟩,htl⟩
     have hzr:z∉xR:=fun hm=>hout (jj _ hm)
     have ht:=ih htl; rw [O hzr] at ht
     have hu:=jC ({a,b}:F0 α) xR
     have h1:=jG a {b}; simp only [jk] at h1
     simp only [ja]; omega
   | true=>
     rcases h with ⟨_,s',⟨A,xR,⟨a,rfl,_⟩,hout,rfl,rfl⟩,htl⟩
     have hzr:z∉xR:=fun hm=>hout (jj _ hm)
     have ht:=ih htl; rw [O hzr] at ht
     have hu:=jC ({a}:F0 α) xR
     simp only [jk,ja] at hu ⊢; omega
theorem zx (D:α->Prop) (hd:D goal)
   (hbop:∀ a b,∀ z∈bop a b,D z->D a∨D b)
   (huop:∀ a,∀ z∈uop a,D z->D a)
   {zs:L0 (B0 × α)} {t:ℕ} {s:F0 α} (h:xT bop uop goal zs t s):
   ∃ w∈s,D w:=by
 induction zs generalizing t s with
 | nil=>change s={goal} at h; exact ⟨goal,by simp [h],hd⟩
 | cons p zs ih=>
   rcases p with ⟨u,z⟩
   cases u with
   | false=>
     rcases h with ⟨s',⟨A,xR,⟨a,b,_,rfl,hz⟩,_,rfl,rfl⟩,htl⟩
     obtain ⟨w,hw,hD⟩:=ih htl
     rcases H.mp hw with rfl | hw
     · rcases hbop a b w hz hD with ha | hb
       · exact ⟨a,jx _ (by simp),ha⟩
       · exact ⟨b,jx _ (by simp),hb⟩
     · exact ⟨w,jj _ hw,hD⟩
   | true=>
     rcases h with ⟨_,s',⟨A,xR,⟨a,rfl,hz⟩,_,rfl,rfl⟩,htl⟩
     obtain ⟨w,hw,hD⟩:=ih htl
     rcases H.mp hw with rfl | hw
     · exact ⟨a,jx _ (by simp),huop a w hz hD⟩
     · exact ⟨w,jj _ hw,hD⟩
theorem zR (D:α->Prop) (hd:D goal)
   (hbop:∀ a b,∀ z∈bop a b,D z->D a∨D b)
   {zs:L0 (B0 × α)} {s:F0 α} (h:xT bop uop goal zs 0 s):
   ∃ w∈s,D w:=by
 induction zs generalizing s with
 | nil=>change s={goal} at h; exact ⟨goal,by simp [h],hd⟩
 | cons p zs ih=>
   rcases p with ⟨u,z⟩
   cases u with
   | false=>
     rcases h with ⟨s',⟨A,xR,⟨a,b,_,rfl,hz⟩,_,rfl,rfl⟩,htl⟩
     obtain ⟨w,hw,hD⟩:=ih htl
     rcases H.mp hw with rfl | hw
     · rcases hbop a b w hz hD with ha | hb
       · exact ⟨a,jx _ (by simp),ha⟩
       · exact ⟨b,jx _ (by simp),hb⟩
     · exact ⟨w,jj _ hw,hD⟩
   | true=>
     rcases h with ⟨ht,_⟩; omega
theorem vf (D:α->Prop) (hd:D goal)
   (hbop:∀ a b,∀ z∈bop a b,D z->D a∨D b)
   {zs:L0 (B0 × α)} {t:ℕ} {s:F0 α}
   (h:xT bop uop goal zs t s) (hc:s.card=zs.length+1):
   ∃ w∈s,D w:=by
 induction zs generalizing t s with
 | nil=>change s={goal} at h; exact ⟨goal,by simp [h],hd⟩
 | cons p zs ih=>
   rcases p with ⟨u,z⟩
   cases u with
   | false=>
     rcases h with ⟨s',⟨A,xR,⟨a,b,_,rfl,hz⟩,hout,rfl,rfl⟩,htl⟩
     have hzr:z∉xR:=fun hm=>hout (jj _ hm)
     have ht:=yc htl; rw [O hzr] at ht
     have hu:=jC ({a,b}:F0 α) xR
     have h1:=jG a {b}; simp only [jk] at h1
     have hcard':(insert z xR).card=zs.length+1:=by
       rw [O hzr]; simp only [ja] at hc; omega
     obtain ⟨w,hw,hD⟩:=ih htl hcard'
     rcases H.mp hw with rfl | hw
     · rcases hbop a b w hz hD with ha | hb
       · exact ⟨a,jx _ (by simp),ha⟩
       · exact ⟨b,jx _ (by simp),hb⟩
     · exact ⟨w,jj _ hw,hD⟩
   | true=>
     rcases h with ⟨_,s',⟨A,xR,⟨a,rfl,_⟩,hout,rfl,rfl⟩,htl⟩
     have hzr:z∉xR:=fun hm=>hout (jj _ hm)
     have ht:=yc htl; rw [O hzr] at ht
     have hu:=jC ({a}:F0 α) xR
     simp only [jk,ja] at hu hc; omega
end LiveT
section PorT
variable (bop:ℕ->ℕ->F0 ℕ) (uop:ℕ->F0 ℕ) (goal:ℕ)
def vl (ls:ℕ) (s:F0 ℕ) (vh:B0) (z:ℕ) (s':F0 ℕ):Prop:=
 ∃ A xR:F0 ℕ,qW bop uop vh A z∧(ls=0∨ls∈A∨ls < z)∧
   z∉s∧s=A ∪ xR∧s'=insert z xR
def yI:ℕ->L0 (B0 × ℕ)->ℕ->F0 ℕ->Prop
 | _,[],_,s=>s={goal}
 | ls,(false,z)::zs,t,s=>∃ s',vl bop uop ls s false z s'∧yI z zs t s'
 | ls,(true,z)::zs,t,s=>1<=t∧∃ s',vl bop uop ls s true z s'∧yI z zs (t - 1) s'
variable {bop uop goal}
theorem yp {ls:ℕ} {zs:L0 (B0 × ℕ)} {t:ℕ} {s:F0 ℕ}
   (h:yI bop uop goal ls zs t s):xT bop uop goal zs t s:=by
 induction zs generalizing ls t s with
 | nil=>exact h
 | cons p zs ih=>
   rcases p with ⟨u,z⟩
   cases u with
   | false=>
     rcases h with ⟨s',⟨A,xR,hok,_,hz,hs,hs'⟩,htl⟩
     exact ⟨s',⟨A,xR,hok,hz,hs,hs'⟩,ih htl⟩
   | true=>
     rcases h with ⟨ht,s',⟨A,xR,hok,_,hz,hs,hs'⟩,htl⟩
     exact ⟨ht,s',⟨A,xR,hok,hz,hs,hs'⟩,ih htl⟩
theorem qc {ls:ℕ} {zs:L0 (B0 × ℕ)} {t1 t2:ℕ} {s:F0 ℕ}
   (h:yI bop uop goal ls zs t1 s) (hle:t1<=t2):yI bop uop goal ls zs t2 s:=by
 induction zs generalizing ls t1 t2 s with
 | nil=>exact h
 | cons p zs ih=>
   rcases p with ⟨u,z⟩
   cases u with
   | false=>
     rcases h with ⟨s',hs,htl⟩
     exact ⟨s',hs,ih htl hle⟩
   | true=>
     rcases h with ⟨ht,s',hs,htl⟩
     exact ⟨by omega,s',hs,ih htl (by omega)⟩
theorem vU {ls:ℕ} {zs:L0 (B0 × ℕ)} {t:ℕ} {s:F0 ℕ}
   (h:yI bop uop goal ls zs t s):yI bop uop goal ls zs (min t zs.length) s:=by
 induction zs generalizing ls t s with
 | nil=>exact h
 | cons p zs ih=>
   rcases p with ⟨u,z⟩
   cases u with
   | false=>
     rcases h with ⟨s',hs,htl⟩
     exact ⟨s',hs,qc (ih htl) (by simp only [ja]; omega)⟩
   | true=>
     rcases h with ⟨ht,s',hs,htl⟩
     have hsub:min (t - 1) zs.length=min t (zs.length+1) - 1:=by omega
     exact ⟨by simp only [ja]; omega,s',hs,by simpa [ja,hsub] using ih htl⟩
lemma qx {s0 s1 s2:F0 ℕ} {u1 u2:B0} {z1 z2:ℕ}
   (h1:yB bop uop s0 u1 z1 s1) (h2:yB bop uop s1 u2 z2 s2)
   (hnot:¬ vl bop uop z1 s1 u2 z2 s2):
   (∃ s'⊆s0,yB bop uop s' u1 z1 s2)∨
   (z2 < z1∧∃ sm,yB bop uop s0 u2 z2 sm∧yB bop uop sm u1 z1 s2):=by
 rcases h1 with ⟨A1,r1,hok1,hz1_0,hs0,hs1⟩
 rcases h2 with ⟨A2,r2,hok2,hz2_1,hs1',hs2⟩
 have hne:z1≠z2:=fun he=>hz2_1 (hs1 ▸ he ▸ jl _ _)
 have hcond:¬ (z1=0∨z1∈A2∨z1 < z2):=fun hc=>
   hnot ⟨A2,r2,hok2,hc,hz2_1,hs1',hs2⟩
 have hz1_nA2:z1∉A2:=fun hm=>hcond (G (V hm))
 have hlt:z2 < z1:=by
   have hle:z2<=z1:=xx (fun h=>hcond (G (G h)))
   omega
 have hz1_r2:z1∈r2:=by
   have hm:z1∈A2 ∪ r2:=hs1' ▸ hs1 ▸ jl _ _
   exact (xj.mp hm).resolve_left hz1_nA2
 let Q:=r2.erase z1
 have hz1_nQ:z1∉Q:=Finset.notMem_erase z1 r2
 have hr2_eq:r2=insert z1 Q:=(Finset.insert_erase hz1_r2).symm
 have hz1_nr1:z1∉r1:=fun hm=>hz1_0 (hs0 ▸ jj _ hm)
 have hr1_eq:r1=A2 ∪ Q:=by
   ext x
   have hmem:x∈insert z1 r1↔x∈insert z1 (A2 ∪ Q):=by
     have:insert z1 r1=A2 ∪ insert z1 Q:=by rw [← hs1,hs1',← hr2_eq]
     rw [this,Finset.union_insert]
   by_cases hx:x=z1
   · subst hx; simp [hz1_nr1,hz1_nA2,hz1_nQ]
   · simpa [H,hx] using hmem
 by_cases hz2_0:z2∈s0
 · left
   have hz2_nr1:z2∉r1:=fun hm=>hz2_1 (hs1 ▸ jp hm)
   have hz2_A1:z2∈A1:=(xj.mp (hs0 ▸ hz2_0)).resolve_right hz2_nr1
   refine ⟨A1 ∪ Q,?_,A1,insert z2 Q,hok1,?_,?_,?_⟩
   · rw [hs0,hr1_eq]; exact Finset.union_subset_union_right jP
   · intro hm; exact hz1_0 (hs0 ▸ (Finset.union_subset_union_right (hr1_eq ▸ jP)) hm)
   · ext x; simp only [xj,H]
     constructor
     · rintro (h | h)
       · exact V h
       · exact G (G h)
     · rintro (h | rfl | h)
       · exact V h
       · exact V hz2_A1
       · exact G h
   · rw [hs2,hr2_eq,Finset.insert_comm]
 · right
   refine ⟨hlt,insert z2 (A1 ∪ Q),
     ⟨A2,A1 ∪ Q,hok2,hz2_0,?_,rfl⟩,
     ⟨A1,insert z2 Q,hok1,?_,?_,?_⟩⟩
   · rw [hs0,hr1_eq]; ext x; simp only [xj]; tauto
   · intro hm; rcases H.mp hm with he | hm'
     · exact hne he
     · exact hz1_0 (hs0 ▸ (Finset.union_subset_union_right (hr1_eq ▸ jP)) hm')
   · rw [Finset.union_insert]
   · rw [hs2,hr2_eq,Finset.insert_comm]
def vN:L0 ℕ->L0 ℕ->Prop
 | [],[]=>False
 | a::xs,b::ys=>a < b∨(a=b∧vN xs ys)
 | _,_=>False
lemma zk (pfx:L0 ℕ) {xs ys:L0 ℕ} (h:vN xs ys):
   vN (pfx++xs) (pfx++ys):=by
 induction pfx with
 | nil=>exact h
 | cons a pfx ih=>exact G ⟨rfl,ih⟩
lemma ql:∀ (t:ℕ) (P:L0 ℕ->Prop),
   (∃ xs,xs.length=t∧P xs)->
   ∃ xs,xs.length=t∧P xs∧∀ ys,ys.length=t->P ys->¬ vN ys xs:=by
 intro t; induction t with
 | zero=>
   intro P ⟨xs,hlen,hP⟩
   have hx:xs=[]:=jX hlen
   subst hx
   exact ⟨[],rfl,hP,fun ys hly _=>by rw [jX hly]; exact id⟩
 | succ t ih=>
   intro P hex
   classical
   have hex_hd:∃ a:ℕ,∃ tl:L0 ℕ,tl.length=t∧P (a::tl):=by
     rcases hex with ⟨xs,hlen,hP⟩
     cases xs with
     | nil=>simp at hlen
     | cons a tl=>exact ⟨a,tl,jc.inj hlen,hP⟩
   let a0:=Nat.find hex_hd
   have ha0:∃ tl:L0 ℕ,tl.length=t∧P (a0::tl):=Nat.find_spec hex_hd
   obtain ⟨tl0,htl_len,htl_P,htl_min⟩:=ih (fun tl=>P (a0::tl)) ha0
   refine ⟨a0::tl0,by simp [htl_len],htl_P,fun ys hly hPy hlex=>?_⟩
   cases ys with
   | nil=>simp at hly
   | cons b yt=>
     rcases hlex with hlt | ⟨rfl,hlex'⟩
     · exact Nat.find_min hex_hd hlt ⟨yt,jc.inj hly,hPy⟩
     · exact htl_min yt (jc.inj hly) hPy hlex'
def yx:L0 (B0 × ℕ)->ℕ
 | []=>0
 | (u,_)::zs=>u.toNat+yx zs
lemma vW (p q:L0 (B0 × ℕ)):yx (p++q)=yx p+yx q:=by
 induction p with
 | nil=>simp [yx]
 | cons a p ih=>rcases a with ⟨u,z⟩; simp [yx,ih,Nat.add_assoc]
def yo (bop:ℕ->ℕ->F0 ℕ) (uop:ℕ->F0 ℕ):
   L0 (B0 × ℕ)->F0 ℕ->F0 ℕ->Prop
 | [],s0,s=>s=s0
 | (u,z)::zs,s0,s=>∃ sm,yB bop uop s0 u z sm∧yo bop uop zs sm s
lemma zD {p q:L0 (B0 × ℕ)} {s0 s1 s2:F0 ℕ}
   (h1:yo bop uop p s0 s1) (h2:yo bop uop q s1 s2):
   yo bop uop (p++q) s0 s2:=by
 induction p generalizing s0 with
 | nil=>subst h1; exact h2
 | cons a p ih=>
   rcases a with ⟨u,z⟩
   rcases h1 with ⟨sm,hs,htr⟩
   exact ⟨sm,hs,ih htr⟩
lemma vt {p q:L0 (B0 × ℕ)} {t:ℕ} {s0 s1:F0 ℕ}
   (h1:yo bop uop p s0 s1) (h2:xT bop uop goal q t s1):
   xT bop uop goal (p++q) (yx p+t) s0:=by
 induction p generalizing s0 with
 | nil=>subst h1; simpa [yx] using h2
 | cons a p ih=>
   rcases a with ⟨u,z⟩
   rcases h1 with ⟨sm,hs,htr⟩
   cases u with
   | false=>
     simpa [yx] using ⟨sm,hs,ih htr⟩
   | true=>
     have hsub:1+yx p+t - 1=yx p+t:=by omega
     exact ⟨by simp [yx]; omega,sm,hs,by simpa [yx,Nat.add_assoc,hsub] using ih htr⟩
lemma zd {p:L0 (B0 × ℕ)} {av0 s0 s:F0 ℕ}
   (hsub:s0⊆av0) (h:yo bop uop p s0 s):
   yb bop uop p.length (yx p) av0 s:=by
 have go:∀ (p:L0 (B0 × ℕ)) (u tu:ℕ) (s1 s2:F0 ℕ),
     yb bop uop u tu av0 s1->yo bop uop p s1 s2->
     yb bop uop (u+p.length) (tu+yx p) av0 s2:=by
   intro p; induction p with
   | nil=>intro u tu s1 s2 hr heq; subst heq; simpa [yx] using hr
   | cons a p ih=>
     rcases a with ⟨isU,z⟩
     intro u tu s1 s2 hr ⟨sm,hst,htr⟩
     have hr':=zt hr hst
     have res:=ih (u+1) (tu+isU.toNat) sm s2 hr' htr
     simpa [ja,yx,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using res
 simpa using go p 0 0 s0 s hsub h
lemma zB {len_min t_tot:ℕ} {av0 s0:F0 ℕ} {full_zs:L0 (B0 × ℕ)}
   (hs0:s0⊆av0)
   (hmin_len:∀ zs,zs.length < len_min->∀ s⊆av0,¬ xT bop uop goal zs t_tot s)
   (hmin_lex:∀ ys,ys.length=len_min->
     (∃ s'⊆av0,xT bop uop goal ys t_tot s')->¬ vN (ys.map jV) (full_zs.map jV)):
   ∀ (sfx pfx:L0 (B0 × ℕ)) (t_rem:ℕ) (s:F0 ℕ),
     pfx++sfx=full_zs->
     full_zs.length=len_min->
     yx pfx+t_rem<=t_tot->
     yo bop uop pfx s0 s->
     xT bop uop goal sfx t_rem s->
     yI bop uop goal ((pfx.map jV).getLastD 0) sfx t_rem s:=by
 intro sfx; induction sfx with
 | nil=>intro pfx t_rem s _ _ _ _ htr; exact htr
 | cons p2 sfx ih=>
   rcases p2 with ⟨u2,z2⟩
   intro pfx t_rem s heq_full hlen htb hreach htr
   have hstep_data:(u2=true->1<=t_rem)∧
       ∃ s_next,yB bop uop s u2 z2 s_next∧xT bop uop goal sfx (t_rem - u2.toNat) s_next:=by
     cases u2 with
     | false=>
       rcases htr with ⟨s_next,hst2,htl⟩
       exact ⟨(fun h=>by cases h),s_next,hst2,by simpa using htl⟩
     | true=>
       rcases htr with ⟨ht1,s_next,hst2,htl⟩
       exact ⟨fun _=>ht1,s_next,hst2,by simpa using htl⟩
   obtain ⟨hu2_t,s_next,hst2,htr_tl⟩:=hstep_data
   have hpor2:vl bop uop ((pfx.map jV).getLastD 0) s u2 z2 s_next:=by
     cases hpeq:pfx.reverse with
     | nil=>
       have hp:pfx=[]:=List.reverse_eq_nil_iff.mp hpeq
       subst hp
       rcases hst2 with ⟨A,xR,hok,hz,hs,hs'⟩
       exact ⟨A,xR,hok,V rfl,hz,hs,hs'⟩
     | cons p1 prev_rev=>
       rcases p1 with ⟨u1,z1⟩
       have hp:pfx=prev_rev.reverse++[(u1,z1)]:=by
         have:=congrArg List.reverse hpeq; simpa using this
       have hlast:(pfx.map jV).getLastD 0=z1:=by rw [hp]; simp
       rw [hlast]
       by_contra hnot
       have hsplit:∃ s_prev,yo bop uop prev_rev.reverse s0 s_prev∧yB bop uop s_prev u1 z1 s:=by
         rw [hp] at hreach
         have go:∀ L s_cur,yo bop uop (L++[(u1,z1)]) s_cur s->
             ∃ s_prev,yo bop uop L s_cur s_prev∧yB bop uop s_prev u1 z1 s:=by
           intro L; induction L with
           | nil=>
             intro s_cur hr
             simp only [xB] at hr
             rcases hr with ⟨sm,hs1,hsm⟩
             change s=sm at hsm; subst hsm
             exact ⟨s_cur,rfl,hs1⟩
           | cons a us ihp=>
             rcases a with ⟨ua,za⟩
             intro s_cur hr
             rcases hr with ⟨sm,hsu,htr_u⟩
             obtain ⟨s_prev,htr_p,hst1⟩:=ihp sm htr_u
             exact ⟨s_prev,⟨sm,hsu,htr_p⟩,hst1⟩
         exact go prev_rev.reverse s0 hreach
       obtain ⟨s_prev,hr_prev,hst1⟩:=hsplit
       have huc_pfx:yx pfx=yx prev_rev.reverse+u1.toNat:=by
         rw [hp,vW]; simp [yx]
       rcases qx hst1 hst2 hnot with ⟨s',hs'sub,hst_short⟩ | ⟨hlt,sm,hst_a,hst_b⟩
       · have hr_av:yb bop uop prev_rev.reverse.length (yx prev_rev.reverse) av0 s':=
           yW (zd hs0 hr_prev) hs'sub
         have htr_short:xT bop uop goal ((u1,z1)::sfx) (u1.toNat+(t_rem - u2.toNat)) s':=by
           cases u1 with
           | false=>exact ⟨s_next,hst_short,by simpa using htr_tl⟩
           | true=>exact ⟨by simp,s_next,hst_short,by simpa using htr_tl⟩
         have hb_tl:=zy htr_short
         have hb_all:=vV hr_av hb_tl
         have htb':yx prev_rev.reverse+(u1.toNat+(t_rem - u2.toNat))<=t_tot:=by
           cases u2 with
           | false=>simp at*; omega
           | true=>have:=hu2_t rfl; simp at*; omega
         obtain ⟨zs',hzs'_le,s_w,hs_w,htr_w⟩:=vT (buildT_mono_t hb_all htb')
         have hlt_t:zs'.length < len_min:=by
           rw [← heq_full,hp] at hlen; simp only [List.length_append,ja,List.length_nil] at hlen hzs'_le ⊢; omega
         exact hmin_len zs' hlt_t s_w hs_w htr_w
       · let ys:=prev_rev.reverse++((u2,z2)::(u1,z1)::sfx)
         have htail_sw:xT bop uop goal ((u2,z2)::(u1,z1)::sfx) (u1.toNat+t_rem) s_prev:=by
           cases u2 with
           | false=>
             cases u1 with
             | false=>exact ⟨sm,hst_a,s_next,hst_b,by simpa using htr_tl⟩
             | true=>exact ⟨sm,hst_a,by simp,s_next,hst_b,by simpa using htr_tl⟩
           | true=>
             have h1:=hu2_t rfl
             cases u1 with
             | false=>exact ⟨by simp; omega,sm,hst_a,s_next,hst_b,by simpa using htr_tl⟩
             | true=>
               have hsub:true.toNat+t_rem - 1 - 1=t_rem - 1:=by simp
               exact ⟨by simp,sm,hst_a,by simp; omega,s_next,hst_b,by simpa [hsub] using htr_tl⟩
         have htr_ys:xT bop uop goal ys t_tot s0:=
           vw (vt hr_prev htail_sw) (by omega)
         have hlen_ys:ys.length=len_min:=by
           rw [← heq_full,hp] at hlen; simp only [ys,List.length_append,ja,List.length_nil] at hlen ⊢; omega
         have hlex:vN (ys.map jV) (full_zs.map jV):=by
           have heq:full_zs=prev_rev.reverse++((u1,z1)::(u2,z2)::sfx):=by rw [← heq_full,hp]; simp
           rw [heq]; simp only [ys,List.map_append,jw]
           exact zk (prev_rev.reverse.map jV) (V hlt)
         exact hmin_lex ys hlen_ys ⟨s0,hs0,htr_ys⟩ hlex
   have hreach':yo bop uop (pfx++[(u2,z2)]) s0 s_next:=
     zD hreach ⟨s_next,hst2,rfl⟩
   have heq':(pfx++[(u2,z2)])++sfx=full_zs:=by simpa [xq] using heq_full
   have hlast':((pfx++[(u2,z2)]).map jV).getLastD 0=z2:=by simp
   have htb':yx (pfx++[(u2,z2)])+(t_rem - u2.toNat)<=t_tot:=by
     rw [vW]; simp only [yx,Nat.add_zero]
     cases u2 with
     | false=>simp at*; omega
     | true=>have:=hu2_t rfl; simp at*; omega
   have htl_por:=ih (pfx++[(u2,z2)]) (t_rem - u2.toNat) s_next heq' hlen htb' hreach' htr_tl
   rw [hlast'] at htl_por
   cases u2 with
   | false=>exact ⟨s_next,hpor2,by simpa using htl_por⟩
   | true=>exact ⟨hu2_t rfl,s_next,hpor2,by simpa using htl_por⟩
theorem qq {k t:ℕ} {av0:F0 ℕ} (h:yi bop uop goal k t av0):
   ∃ zs:L0 (B0 × ℕ),zs.length<=k∧∃ s⊆av0,yI bop uop goal 0 zs t s:=by
 classical
 obtain ⟨zs0,hle0,s0,hs0,htr0⟩:=vT h
 have hex:∃ n:ℕ,∃ zs:L0 (B0 × ℕ),zs.length=n∧∃ s⊆av0,xT bop uop goal zs t s:=
   ⟨zs0.length,zs0,rfl,s0,hs0,htr0⟩
 let n:=Nat.find hex
 have hn_le:n<=k:=le_trans (Nat.find_min' hex ⟨zs0,rfl,s0,hs0,htr0⟩) hle0
 have hn_spec:∃ xs:L0 ℕ,xs.length=n∧
     ∃ zs:L0 (B0 × ℕ),zs.map jV=xs∧∃ s⊆av0,xT bop uop goal zs t s:=by
   obtain ⟨zs,hlen,s,hs,htr⟩:=Nat.find_spec hex
   exact ⟨zs.map jV,by simp [hlen,n],zs,rfl,s,hs,htr⟩
 have hmin_len:∀ zs,zs.length < n->∀ s⊆av0,¬ xT bop uop goal zs t s:=
   fun zs hlt s hs htr=>Nat.find_min hex hlt ⟨zs,rfl,s,hs,htr⟩
 obtain ⟨xs,_,⟨zs,hmap,s,hs,htr⟩,hlex_min⟩:=
   ql n (fun xs=>∃ zs:L0 (B0 × ℕ),zs.map jV=xs∧∃ s⊆av0,xT bop uop goal zs t s) hn_spec
 have hzs_len:zs.length=n:=by
   have:=congrArg List.length hmap; simp only [jm] at this; omega
 have hmin_lex:∀ ys,ys.length=n->(∃ s'⊆av0,xT bop uop goal ys t s')->
     ¬ vN (ys.map jV) (zs.map jV):=by
   intro ys hyl hpy
   rw [hmap]
   exact hlex_min (ys.map jV) (by simp [hyl]) ⟨ys,rfl,hpy⟩
 refine ⟨zs,hzs_len ▸ hn_le,s,hs,?_⟩
 have zh:=zB hs hmin_len hmin_lex zs [] t s rfl hzs_len (by simp [yx]) rfl htr
 simpa using zh
end PorT
section PackedAndPerm
def aM (hi lo:ℕ):ℕ:=I (Nat.shiftLeft hi 60) lo
def ai (P:ℕ):ℕ:=js (Nat.shiftLeft 1 P) 1
lemma ak (P:ℕ):ai P=2^P - 1:=by
 unfold ai; change (1 <<< P) - 1=2^P - 1; rw [Nat.shiftLeft_eq,Nat.one_mul]
def xW:ℕ->ℕ
 | 0=>0
 | L+1=>32+64*xW L
def yK (K:ℕ):L0 (ℕ × ℕ)->ℕ
 | []=>0
 | (_,lb)::xR=>(32+K - lb)+64*yK K xR
def xO (x l:ℕ):ℕ:=(x >>> (6*l))&&&63
lemma ve (x l:ℕ):xO x l=(x / 64^l) % 64:=by
 unfold xO
 have h63:(63:ℕ)=2^6 - 1:=by decide
 have h64:(64:ℕ)^l=2^(6*l):=by
   have:(64:ℕ)=2^6:=by decide
   rw [this,← Nat.pow_mul]
 rw [Nat.shiftRight_eq_div_pow,h63,Nat.and_two_pow_sub_one_eq_mod,h64]
lemma yv (x:ℕ):xO x 0=x % 64:=by rw [ve]; simp
lemma yy (x l:ℕ):xO x (l+1)=xO (x / 64) l:=by
 rw [ve,ve,Nat.div_div_eq_div_mul,jM,jL]
lemma aB (x l:ℕ):xO x l < 64:=by
 rw [ve]; exact Nat.mod_lt _ (by decide)
lemma qJ {x L l:ℕ} (hx:x < 64^L) (hl:L<=l):xO x l=0:=by
 rw [ve]
 have hle:64^L<=64^l:=Nat.pow_le_pow_right (by decide) hl
 rw [Nat.div_eq_of_lt (lt_of_lt_of_le hx hle)]
lemma yH (x y l:ℕ):xO (x&&&y) l=xO x l&&&xO y l:=by
 unfold xO
 apply X; intro r
 simp only [jy,Nat.testBit_shiftRight]
 cases x.testBit (6*l+r)<;>cases y.testBit (6*l+r)<;>cases (63:ℕ).testBit r<;>rfl
lemma vi (x y l:ℕ):xO (x|||y) l=xO x l|||xO y l:=by
 unfold xO
 apply X; intro r
 simp only [jy,jz,Nat.testBit_shiftRight]
 cases x.testBit (6*l+r)<;>cases y.testBit (6*l+r)<;>cases (63:ℕ).testBit r<;>rfl
lemma vr:∀ (L x y:ℕ),x < 64^L->y < 64^L->
   (∀ l < L,xO x l+xO y l < 64)->
   x+y < 64^L∧∀ l < L,xO (x+y) l=xO x l+xO y l:=by
 intro L; induction L with
 | zero=>
   intro x y hx hy _
   have hx0:x=0:=by simp at hx; omega
   have hy0:y=0:=by simp at hy; omega
   subst hx0 hy0; exact ⟨by decide,fun l hl=>by omega⟩
 | succ L ih=>
   intro x y hx hy hsum
   have hx':x / 64 < 64^L:=jS (by simpa [jM,jL] using hx)
   have hy':y / 64 < 64^L:=jS (by simpa [jM,jL] using hy)
   have h0:x % 64+y % 64 < 64:=by simpa [yv] using hsum 0 (xA L)
   have htail:∀ l < L,xO (x / 64) l+xO (y / 64) l < 64:=fun l hl=>by
     simpa [yy] using hsum (l+1) (xw hl)
   obtain ⟨hlt',hl_eq⟩:=ih (x / 64) (y / 64) hx' hy' htail
   have hdiv:(x+y) / 64=x / 64+y / 64:=by omega
   have hmod:(x+y) % 64=x % 64+y % 64:=by omega
   refine ⟨?_,fun l hl=>?_⟩
   · have:64^(L+1)=64*64^L:=by rw [jM,jL]
     omega
   · cases l with
     | zero=>rw [yv,yv,yv,hmod]
     | succ l=>rw [yy,yy,yy,hdiv]; exact hl_eq l (jN hl)
lemma xX:∀ (L x y:ℕ),x < 64^L->y < 64^L->
   (∀ l < L,xO y l<=xO x l)->
   x - y < 64^L∧∀ l < L,xO (x - y) l=xO x l - xO y l:=by
 intro L; induction L with
 | zero=>
   intro x y hx hy _
   have hx0:x=0:=by simp at hx; omega
   have hy0:y=0:=by simp at hy; omega
   subst hx0 hy0; exact ⟨by decide,fun l hl=>by omega⟩
 | succ L ih=>
   intro x y hx hy hle
   have hx':x / 64 < 64^L:=jS (by simpa [jM,jL] using hx)
   have hy':y / 64 < 64^L:=jS (by simpa [jM,jL] using hy)
   have h0:y % 64<=x % 64:=by simpa [yv] using hle 0 (xA L)
   have htail:∀ l < L,xO (y / 64) l<=xO (x / 64) l:=fun l hl=>by
     simpa [yy] using hle (l+1) (xw hl)
   obtain ⟨hlt',hl_eq⟩:=ih (x / 64) (y / 64) hx' hy' htail
   have hge_div:y / 64<=x / 64:=by
     by_contra hlt
     have hgt:x / 64 < y / 64:=Nat.lt_of_not_le hlt
     have:∀ (k a b:ℕ),a < 64^k->b < 64^k->(∀ l < k,xO b l<=xO a l)->b<=a:=by
       intro k; induction k with
       | zero=>intro a b ha hb _; simp at ha hb; omega
       | succ k ihk=>
         intro a b ha hb h
         have ha':a / 64 < 64^k:=jS (by simpa [jM,jL] using ha)
         have hb':b / 64 < 64^k:=jS (by simpa [jM,jL] using hb)
         have hhd:b % 64<=a % 64:=by simpa [yv] using h 0 (xA k)
         have htl:=ihk (a / 64) (b / 64) ha' hb' (fun l hl=>by simpa [yy] using h (l+1) (xw hl))
         omega
     exact absurd (this L (x / 64) (y / 64) hx' hy' htail) (Nat.not_le_of_gt hgt)
   have hdiv:(x - y) / 64=x / 64 - y / 64:=by omega
   have hmod:(x - y) % 64=x % 64 - y % 64:=by omega
   refine ⟨lt_of_le_of_lt (Nat.sub_le x y) hx,fun l hl=>?_⟩
   cases l with
   | zero=>rw [yv,yv,yv,hmod]
   | succ l=>rw [yy,yy,yy,hdiv]; exact hl_eq l (jN hl)
lemma al (L:ℕ):xW L < 64^L:=by
 induction L with
 | zero=>decide
 | succ L ih=>unfold xW; rw [jM,jL]; omega
lemma qN (L l:ℕ) (hl:l < L):xO (xW L) l=32:=by
 induction L generalizing l with
 | zero=>omega
 | succ L ih=>
   unfold xW
   cases l with
   | zero=>rw [yv]; omega
   | succ l=>
     rw [yy]
     have hdiv:(32+64*xW L) / 64=xW L:=by omega
     rw [hdiv]; exact ih l (jN hl)
lemma yA:∀ (L x:ℕ),x < 64^L->
   (x&&&xW L=xW L↔∀ l < L,32<=xO x l):=by
 intro L; induction L with
 | zero=>
   intro x hx
   have hx0:x=0:=by simp at hx; omega
   subst hx0; simp [xW]
 | succ L ih=>
   intro x hx
   have hx':x / 64 < 64^L:=jS (by simpa [jM,jL] using hx)
   have hsplit:∀ a b:ℕ,(a&&&b=b)↔(a % 64&&&b % 64=b % 64∧(a / 64)&&&(b / 64)=b / 64):=by
     intro a b
     constructor
     · intro h; constructor
       · apply X; intro r
         have h64:(64:ℕ)=2^6:=by decide
         rw [jy,h64,xf,xf]
         by_cases hr:r < 6
         · simp only [hr,decide_true,Bool.true_and]; rw [← jy,h]
         · simp [hr]
       · apply X; intro r
         have h64:(64:ℕ)=2^6:=by decide
         rw [jy,h64,xe,xe,← jy,h]
     · rintro ⟨hlo,hhi⟩
       apply X; intro r
       by_cases hr:r < 6
       · have h64:(64:ℕ)=2^6:=by decide
         have h1:=congrArg (fun n=>n.testBit r) hlo
         rw [jy,h64,xf,xf] at h1
         simp only [hr,decide_true,Bool.true_and] at h1
         rw [jy]; exact h1
       · have h64:(64:ℕ)=2^6:=by decide
         have hr':r=(r - 6)+6:=by omega
         have h1:=congrArg (fun n=>n.testBit (r - 6)) hhi
         rw [jy,h64,xe,xe] at h1
         rw [hr',jy]; exact h1
   rw [hsplit]
   unfold xW
   have hm:(32+64*xW L) % 64=32:=by omega
   have hd:(32+64*xW L) / 64=xW L:=by omega
   rw [hm,hd,ih (x / 64) hx']
   have hbit32:∀ v < 64,(v&&&32=32↔32<=v):=by decide
   rw [hbit32 (x % 64) (Nat.mod_lt x (by decide))]
   constructor
   · rintro ⟨h0,htl⟩ l hl
     cases l with
     | zero=>rw [yv]; exact h0
     | succ l=>rw [yy]; exact htl l (jN hl)
   · intro h; exact ⟨by simpa [yv] using h 0 (xA L),
       fun l hl=>by simpa [yy] using h (l+1) (xw hl)⟩
lemma yD {x y L:ℕ} (hx:x < 64^L):x&&&y < 64^L:=
 lt_of_le_of_lt Nat.and_le_left hx
lemma yN {x y L:ℕ} (hx:x < 64^L) (hy:y < 64^L):x|||y < 64^L:=by
 have h64:(64:ℕ)^L=2^(6*L):=by
   have:(64:ℕ)=2^6:=by decide
   rw [this,← Nat.pow_mul]
 rw [h64] at hx hy ⊢
 exact Nat.or_lt_two_pow hx hy
lemma qh {u v:ℕ} (hu:u<=1) (hv:v<=1):(u|||v)<=1∧((u|||v)=1->u=1∨v=1):=by
 rcases (by omega:u=0∨u=1) with rfl | rfl<;>rcases (by omega:v=0∨v=1) with rfl | rfl<;>decide
lemma zN {u v:ℕ} (hu:u<=1) (hv:v<=1):(u&&&v)<=1∧((u&&&v)=1->u=1∧v=1):=by
 rcases (by omega:u=0∨u=1) with rfl | rfl<;>rcases (by omega:v=0∨v=1) with rfl | rfl<;>decide
lemma qs {x y:ℕ} (hx:x<=1) (hy:y<=1):
   (x=0∧y=0->(x&&&y)=0∧x+y=0)∧
   (x=1∨y=1->x+y=(x&&&y)+1):=by
 rcases (by omega:x=0∨x=1) with rfl | rfl<;>rcases (by omega:y=0∨y=1) with rfl | rfl<;>decide
lemma zO {aa ab ba bb:ℕ} (h1:aa<=1) (h2:ab<=1) (h3:ba<=1) (h4:bb<=1):
   ((aa|||ab)&&&(ba|||bb))<=((aa|||ba)|||(ab&&&bb)):=by
 rcases (by omega:aa=0∨aa=1) with rfl | rfl<;>rcases (by omega:ab=0∨ab=1) with rfl | rfl<;>
 rcases (by omega:ba=0∨ba=1) with rfl | rfl<;>rcases (by omega:bb=0∨bb=1) with rfl | rfl<;>decide
lemma qz {aa ab ba bb:ℕ} (h1:aa<=1) (h2:ab<=1) (h3:ba<=1) (h4:bb<=1):
   ((aa|||ab)&&&(ba|||bb))<=((aa&&&ba)|||(ab|||bb)):=by
 rcases (by omega:aa=0∨aa=1) with rfl | rfl<;>rcases (by omega:ab=0∨ab=1) with rfl | rfl<;>
 rcases (by omega:ba=0∨ba=1) with rfl | rfl<;>rcases (by omega:bb=0∨bb=1) with rfl | rfl<;>decide
lemma qt {u v x y:ℕ} (h1:u<=1) (h2:v<=1) (h3:x<=1) (h4:y<=1):
   ((u|||x)|||(v&&&y))<=1:=by
 rcases (by omega:u=0∨u=1) with rfl | rfl<;>rcases (by omega:v=0∨v=1) with rfl | rfl<;>
 rcases (by omega:x=0∨x=1) with rfl | rfl<;>rcases (by omega:y=0∨y=1) with rfl | rfl<;>decide
lemma qF {u v x y:ℕ} (h1:u<=1) (h2:v<=1) (h3:x<=1) (h4:y<=1):
   ((u&&&x)|||(v|||y))<=1:=by
 rcases (by omega:u=0∨u=1) with rfl | rfl<;>rcases (by omega:v=0∨v=1) with rfl | rfl<;>
 rcases (by omega:x=0∨x=1) with rfl | rfl<;>rcases (by omega:y=0∨y=1) with rfl | rfl<;>decide
lemma zv (K:ℕ) (xL:L0 (ℕ × ℕ))
   (hK:K<=15) (hLb:∀ p∈xL,1<=p.2∧p.2<=31):
   yK K xL < 64^xL.length∧
   ∀ l < xL.length,xO (yK K xL) l=32+K - (xL.getD l (0,0)).2:=by
 induction xL with
 | nil=>exact ⟨by simp [yK],fun l hl=>by simp at hl⟩
 | cons p xR ih=>
   have hp:=hLb p (by simp)
   obtain ⟨hlt,hl_eq⟩:=ih (fun q hq=>hLb q (jK _ hq))
   have hval:32+K - p.2 < 64:=by omega
   unfold yK
   refine ⟨?_,fun l hl=>?_⟩
   · simp only [ja,jM,jL]; omega
   · cases l with
     | zero=>rw [yv]; simp only [xt]; omega
     | succ l=>
       rw [yy]
       have hdiv:((32+K - p.2)+64*yK K xR) / 64=yK K xR:=by omega
       rw [hdiv]; simpa [xr] using hl_eq l (jN hl)
def vg (i j k:ℕ):ℕ:=
 if k=i then j else if k=j then i else k
lemma qA (i j k:ℕ):vg i j (vg i j k)=k:=by
 unfold vg
 by_cases h1:k=i
 · subst k; by_cases h2:j=i<;>simp [h2]
 · by_cases h2:k=j
   · subst k; simp [h1]
   · simp [h1,h2]
def yL (i j w:ℕ):ℕ:=
 if w.testBit i=w.testBit j then w else w^^^((2^i)|||(2^j))
theorem qj (i j w k:ℕ):
   (yL i j w).testBit k=w.testBit (vg i j k):=by
 by_cases eqij:i=j
 · subst j; unfold yL vg; split_ifs<;>simp_all
 by_cases ki:k=i
 · subst k; simp only [vg,↓reduceIte]
   by_cases h:w.testBit i=w.testBit j
   · simp only [yL,h,↓reduceIte]
   · simp only [yL,h,↓reduceIte,jf,jz,
       Nat.testBit_two_pow_self,Bool.true_or]
     cases a:w.testBit i<;>cases b:w.testBit j<;>simp_all
 by_cases kj:k=j
 · subst k; simp only [vg,ki,↓reduceIte]
   by_cases h:w.testBit i=w.testBit j
   · simp only [yL,h,↓reduceIte]
   · simp only [yL,h,↓reduceIte,jf,jz,
       Nat.testBit_two_pow_self,Bool.or_true]
     cases a:w.testBit i<;>cases b:w.testBit j<;>simp_all
 · simp only [vg,ki,kj,↓reduceIte]
   unfold yL; split
   · rfl
   · simp [jf,
       Nat.testBit_two_pow_of_ne (Ne.symm ki),Nat.testBit_two_pow_of_ne (Ne.symm kj)]
def permGateWord:L0 (ℕ × ℕ)->ℕ->ℕ
 | [],w=>w
 | (i,j)::xs,w=>yL i j (permGateWord xs w)
def qf:L0 (ℕ × ℕ)->ℕ->ℕ
 | [],k=>k
 | (i,j)::xs,k=>qf xs (vg i j k)
def vQ:L0 (ℕ × ℕ)->ℕ->ℕ
 | [],k=>k
 | (i,j)::xs,k=>vg i j (vQ xs k)
lemma zM (xs:L0 (ℕ × ℕ)):∀ k,qf xs (vQ xs k)=k:=by
 induction xs with
 | nil=>intro k; rfl
 | cons p xs ih=>rcases p with ⟨i,j⟩; intro k; simp [qf,vQ,qA,ih]
theorem yE (xs:L0 (ℕ × ℕ)) (w k:ℕ):
   (permGateWord xs w).testBit k=w.testBit (qf xs k):=by
 induction xs generalizing k with
 | nil=>rfl
 | cons p tail ih=>rcases p with ⟨i,j⟩; exact (qj i j _ k).trans (ih _)
theorem zU (xs:L0 (ℕ × ℕ)):Function.Injective (permGateWord xs):=by
 intro x y eq
 apply X; intro k
 have hk:=congrArg (fun z:ℕ=>z.testBit (vQ xs k)) eq
 rw [yE,yE,zM] at hk
 exact hk
theorem zT (xs:L0 (ℕ × ℕ)) (a b:ℕ):
   permGateWord xs (a&&&b)=permGateWord xs a&&&permGateWord xs b:=by
 apply X; intro j; simp only [yE,jy]
theorem qd (xs:L0 (ℕ × ℕ)) (a b:ℕ):
   permGateWord xs (a|||b)=permGateWord xs a|||permGateWord xs b:=by
 apply X; intro j; simp only [yE,jz]
theorem zV (xs:L0 (ℕ × ℕ)) (a b:ℕ):
   permGateWord xs (a^^^b)=permGateWord xs a^^^permGateWord xs b:=by
 apply X; intro j; simp only [yE,jf]
theorem zL (xs:L0 (ℕ × ℕ)):permGateWord xs 0=0:=by
 apply X; intro j; simp [yE]
def yl (M a b:ℕ):F0 ℕ:=({a&&&b,a|||b}:F0 ℕ).filter (fun z=>z≠0∧z≠M)
def yR (M a:ℕ):F0 ℕ:=({M^^^a}:F0 ℕ).filter (fun z=>z≠0∧z≠M)
theorem zm (xs:L0 (ℕ × ℕ)) (m g k t:ℕ) (s:F0 ℕ):
   yi (yl m) (yR m) g k t s->
   yi (yl (permGateWord xs m)) (yR (permGateWord xs m))
     (permGateWord xs g) k t (s.image (permGateWord xs)):=by
 let f:=permGateWord xs
 have fi:Function.Injective f:=zU xs
 have z0:f 0=0:=zL xs
 have proper {x:ℕ} (hn:x≠0∧x≠m):f x≠0∧f x≠f m:=
   ⟨fun eq=>hn.1 (fi (eq.trans z0.symm)),fun eq=>hn.2 (fi eq)⟩
 induction k generalizing t s with
 | zero=>intro h; exact xd f h
 | succ k ih=>
   rintro (skip | ⟨a,ha,b,hb,ne,z,hz,ym⟩ | ⟨ht,a,ha,z,hz,ym⟩)
   · exact V (ih t s skip)
   · obtain ⟨member,pr⟩:=Y.mp hz
     refine G (V ⟨f a,xd f ha,f b,xd f hb,
       fun e=>ne (fi e),f z,Y.mpr ⟨?_,proper pr⟩,?_⟩)
     · rcases H.mp member with rfl | h
       · exact H.mpr (V (zT xs a b))
       · rcases N.mp h with rfl
         exact H.mpr (G (N.mpr (qd xs a b)))
     · simpa only [Finset.image_insert] using ih t _ ym
   · obtain ⟨member,pr⟩:=Y.mp hz
     refine G (G ⟨ht,f a,xd f ha,f z,
       Y.mpr ⟨?_,proper pr⟩,?_⟩)
     · rcases N.mp member with rfl
       exact N.mpr (zV xs m a)
     · simpa only [Finset.image_insert] using ih (t - 1) _ ym
theorem vK (xs:L0 (ℕ × ℕ)) (xM:ℕ) (avM:ℕ->F0 ℕ)
   {src dst k t:ℕ}
   (maskOK:permGateWord xs dst=src)
   (goalOK:permGateWord xs (xM&&&dst)=xM&&&src)
   (inputsOK:(avM dst).image (permGateWord xs)=avM src)
   (lower:¬ yi (yl src) (yR src) (xM&&&src) k t (avM src)):
   ¬ yi (yl dst) (yR dst) (xM&&&dst) k t (avM dst):=by
 intro witness
 have transferred:=zm xs dst (xM&&&dst) k t (avM dst) witness
 rw [maskOK,goalOK,inputsOK] at transferred
 exact lower transferred
def inAvailM (M:ℕ) (av:F0 ℕ) (x:ℕ):Prop:=x=0∨x=M∨x∈av
lemma zP (M a b:ℕ):yl M a b=yl M b a:=by
 simp [yl,jr,jn,xu]
lemma yq (M a b:ℕ):(a&&&b)&&&M=(a&&&M)&&&(b&&&M):=by
 apply X; intro r; simp only [jy]
 cases a.testBit r<;>cases b.testBit r<;>cases M.testBit r<;>rfl
lemma yk (M a b:ℕ):(a|||b)&&&M=(a&&&M)|||(b&&&M):=by
 apply X; intro r; simp only [jy,jz]
 cases a.testBit r<;>cases b.testBit r<;>cases M.testBit r<;>rfl
lemma vc {M M':ℕ} (hsub:M'&&&M=M') (a:ℕ):(M^^^a)&&&M'=M'^^^(a&&&M'):=by
 apply X; intro r
 have hm:=congrArg (fun n=>n.testBit r) hsub
 simp only [jy,jf] at hm ⊢
 revert hm; cases M'.testBit r<;>cases M.testBit r<;>cases a.testBit r<;>simp
lemma yJ {M x:ℕ} (h:x&&&M=x):x|||M=M:=by
 apply X; intro r
 have hm:=congrArg (fun n=>n.testBit r) h
 simp only [jy,jz] at hm ⊢
 revert hm; cases x.testBit r<;>cases M.testBit r<;>simp
lemma vD {M M':ℕ} (av:F0 ℕ) {a b z:ℕ}
   (ha:inAvailM M' av (a&&&M')) (hb:inAvailM M' av (b&&&M'))
   (hz:z∈yl M a b):
   inAvailM M' av (z&&&M')∨
   (∃ a'∈av,∃ b'∈av,a'≠b'∧(z&&&M')∈yl M' a' b'):=by
 simp only [yl,Y,H,N] at hz
 by_cases h0:z&&&M'=0
 · exact V (V h0)
 · by_cases h1:z&&&M'=M'
   · exact V (G (V h1))
   · rcases hz.1 with rfl | rfl
     · rw [yq] at h0 h1 ⊢
       rcases ha with ha0 | ha1 | ham
       · simp [ha0] at h0
       · left; rw [ha1,jr,yq]; simpa [jB] using hb
       · rcases hb with hb0 | hb1 | hbm
         · simp [hb0] at h0
         · left; rw [hb1,jF,jB]; exact G (G ham)
         · by_cases he:a&&&M'=b&&&M'
           · left; rw [he,jB]; exact G (G hbm)
           · exact G ⟨a&&&M',ham,b&&&M',hbm,he,
               Y.mpr ⟨by simp,h0,h1⟩⟩
     · rw [yk] at h0 h1 ⊢
       rcases ha with ha0 | ha1 | ham
       · left; rw [ha0,xF]; exact hb
       · rw [ha1,jn,yJ (by rw [jF,jB])] at h1
         exact absurd rfl h1
       · rcases hb with hb0 | hb1 | hbm
         · left; rw [hb0,xp]; exact G (G ham)
         · rw [hb1,yJ (by rw [jF,jB])] at h1
           exact absurd rfl h1
         · by_cases he:a&&&M'=b&&&M'
           · left; rw [he,Nat.or_self]; exact G (G hbm)
           · exact G ⟨a&&&M',ham,b&&&M',hbm,he,
               Y.mpr ⟨by simp,h0,h1⟩⟩
lemma vE {M M':ℕ} (hsub:M'&&&M=M') (av:F0 ℕ) {a z:ℕ}
   (ha:inAvailM M' av (a&&&M')) (hz:z∈yR M a):
   inAvailM M' av (z&&&M')∨(∃ a'∈av,(z&&&M')∈yR M' a'):=by
 simp only [yR,Y,N] at hz
 rcases hz with ⟨rfl,_⟩
 rw [vc hsub]
 rcases ha with ha0 | ha1 | ham
 · left; right; left; simp [ha0]
 · left; left; simp [ha1]
 · by_cases h0:M'^^^(a&&&M')=0
   · exact V (V h0)
   · by_cases h1:M'^^^(a&&&M')=M'
     · exact V (G (V h1))
     · exact G ⟨a&&&M',ham,Y.mpr ⟨jO _,h0,h1⟩⟩
def xU (M' w:ℕ):B0:=decide (w&&&M'=0∨w&&&M'=M')
lemma yf (M' w:ℕ):xU M' w=true↔(w&&&M'=0∨w&&&M'=M'):=by
 unfold xU; simp
theorem vO {M M' xK:ℕ} (hsub:M'&&&M=M')
   (ht0:xK&&&M'≠0) (ht1:xK&&&M'≠M'):
   ∀ (zs:L0 (B0 × ℕ)) (t:ℕ) (s:F0 ℕ) (av:F0 ℕ),
     xT (yl M) (yR M) xK zs t s->
     (∀ w∈s,inAvailM M' av (w&&&M'))->
     ∃ m,m+(s.filter (fun w=>xU M' w=true)).card<=zs.length∧
       yi (yl M') (yR M') (xK&&&M') m t av:=by
 intro zs; induction zs with
 | nil=>
   intro t s av htr yw
   change s={xK} at htr; subst htr
   have hnf:xU M' xK=false:=by
     cases h:xU M' xK
     · rfl
     · rcases (yf M' xK).mp h with h0 | h1
       · exact absurd h0 ht0
       · exact absurd h1 ht1
   have hfc:({xK}:F0 ℕ).filter (fun w=>xU M' w=true)=∅:=by
     ext x; simp only [Y,N,Finset.notMem_empty,iff_false,not_and]
     rintro rfl; simp [hnf]
   refine ⟨0,by simp [hfc],?_⟩
   rcases yw xK (jO _) with h0 | h1 | hm
   · exact absurd h0 ht0
   · exact absurd h1 ht1
   · exact hm
 | cons p zs ih=>
   rcases p with ⟨vh,z⟩
   intro t s av htr yw
   cases vh with
   | false=>
     rcases htr with ⟨s',⟨A,xR,⟨a,b,hab,rfl,hz⟩,hout,hs,rfl⟩,htl⟩
     have hzr:z∉xR:=fun hm=>hout (hs ▸ jj _ hm)
     have hinv_rest:∀ w∈xR,inAvailM M' av (w&&&M'):=fun w hw=>
       yw w (hs ▸ jj _ hw)
     have ha_mem:a∈s:=hs ▸ jx _ (by simp)
     have hb_mem:b∈s:=hs ▸ jx _ (by simp)
     have ha_inv:=yw a ha_mem
     have hb_inv:=yw b hb_mem
     have hcard_s:(s.filter (fun w=>xU M' w=true)).card<=
         (xR.filter (fun w=>xU M' w=true)).card+
         (if xU M' a=true then 1 else 0)+(if xU M' b=true then 1 else 0):=by
       rw [hs,Finset.filter_union]
       have hu:=jC (({a,b}:F0 ℕ).filter (fun w=>xU M' w=true))
         (xR.filter (fun w=>xU M' w=true))
       have hpair:(({a,b}:F0 ℕ).filter (fun w=>xU M' w=true)).card<=
           (if xU M' a=true then 1 else 0)+(if xU M' b=true then 1 else 0):=by
         rw [xl,Finset.filter_singleton]
         split_ifs
         · exact le_trans (jG _ _) (by simp)
         · simp
         · simp
         · simp
       omega
     have hcard_s':((insert z xR).filter (fun w=>xU M' w=true)).card=
         (xR.filter (fun w=>xU M' w=true)).card+(if xU M' z=true then 1 else 0):=by
       rw [xl]
       split_ifs with hf
       · rw [O (fun hm=>hzr (Y.mp hm).1)]
       · simp
     have hboth_flat:xU M' a=true->xU M' b=true->xU M' z=true:=by
       intro hfa hfb
       rw [yf] at hfa hfb ⊢
       simp only [yl,Y,H,N] at hz
       rcases hz.1 with rfl | rfl
       · rw [yq]; rcases hfa with h1 | h1<;>rcases hfb with h2 | h2<;>simp [h1,h2]
       · rw [yk]; rcases hfa with h1 | h1<;>rcases hfb with h2 | h2<;>simp [h1,h2]
     by_cases htriv:xU M' a=true∨xU M' b=true∨xU M' z=true
     · have hz_in:inAvailM M' av (z&&&M'):=by
         rcases htriv with hfa | hfb | hfz
         · rcases (yf M' a).mp hfa with h0 | h1
           · simp only [yl,Y,H,N] at hz
             rcases hz.1 with rfl | rfl
             · rw [yq,h0]; left; simp
             · rw [yk,h0,xF]; exact hb_inv
           · simp only [yl,Y,H,N] at hz
             rcases hz.1 with rfl | rfl
             · rw [yq,h1,jr,jF,jB]; exact hb_inv
             · rw [yk,h1,jn,yJ (by rw [jF,jB])]; right; left; rfl
         · rcases (yf M' b).mp hfb with h0 | h1
           · simp only [yl,Y,H,N] at hz
             rcases hz.1 with rfl | rfl
             · rw [yq,h0]; left; simp
             · rw [yk,h0,xp]; exact ha_inv
           · simp only [yl,Y,H,N] at hz
             rcases hz.1 with rfl | rfl
             · rw [yq,h1,jF,jB]; exact ha_inv
             · rw [yk,h1,yJ (by rw [jF,jB])]; right; left; rfl
         · rcases (yf M' z).mp hfz with h0 | h1
           · exact V h0
           · exact G (V h1)
       have hinv':∀ w∈insert z xR,inAvailM M' av (w&&&M'):=fun w hw=>
         (H.mp hw).elim (fun he=>he ▸ hz_in) (hinv_rest w)
       obtain ⟨m',hm',hb'⟩:=ih t (insert z xR) av htl hinv'
       refine ⟨m',?_,hb'⟩
       simp only [ja]
       cases hfa:xU M' a<;>cases hfb:xU M' b
       · simp only [hfa,hfb,J,↓reduceIte] at hcard_s hcard_s'; omega
       · simp only [hfa,hfb,J,↓reduceIte] at hcard_s hcard_s'; omega
       · simp only [hfa,hfb,J,↓reduceIte] at hcard_s hcard_s'; omega
       · have hfz:=hboth_flat hfa hfb
         simp only [hfa,hfb,hfz,↓reduceIte] at hcard_s hcard_s'; omega
     · push Not at htriv
       obtain ⟨hfa,hfb,hfz⟩:=htriv
       have hfa':xU M' a=false:=xz.mpr hfa
       have hfb':xU M' b=false:=xz.mpr hfb
       have hfz':xU M' z=false:=xz.mpr hfz
       simp only [hfa',hfb',hfz',J,↓reduceIte,Nat.add_zero] at hcard_s hcard_s'
       rcases vD av ha_inv hb_inv hz with hz_in | ⟨a',ha',b',hb',hab',hz'⟩
       · have hinv':∀ w∈insert z xR,inAvailM M' av (w&&&M'):=fun w hw=>
           (H.mp hw).elim (fun he=>he ▸ hz_in) (hinv_rest w)
         obtain ⟨m',hm',hbm'⟩:=ih t (insert z xR) av htl hinv'
         exact ⟨m',by simp only [ja]; omega,hbm'⟩
       · have hinv':∀ w∈insert z xR,inAvailM M' (insert (z&&&M') av) (w&&&M'):=by
           intro w hw; rcases H.mp hw with rfl | hw'
           · exact G (G (jl _ _))
           · rcases hinv_rest w hw' with h0 | h1 | hm
             · exact V h0
             · exact G (V h1)
             · exact G (G (jp hm))
         obtain ⟨m',hm',hbm'⟩:=ih t (insert z xR) (insert (z&&&M') av) htl hinv'
         exact ⟨m'+1,by simp only [ja]; omega,
           G (V ⟨a',ha',b',hb',hab',z&&&M',hz',hbm'⟩)⟩
   | true=>
     rcases htr with ⟨ht,s',⟨A,xR,⟨a,rfl,hz⟩,hout,hs,rfl⟩,htl⟩
     have hzr:z∉xR:=fun hm=>hout (hs ▸ jj _ hm)
     have hinv_rest:∀ w∈xR,inAvailM M' av (w&&&M'):=fun w hw=>
       yw w (hs ▸ jj _ hw)
     have ha_mem:a∈s:=hs ▸ jx _ (by simp)
     have ha_inv:=yw a ha_mem
     have hzeq:z=M^^^a:=N.mp (Y.mp hz).1
     have hflat_eq:xU M' z=xU M' a:=by
       rw [hzeq,Bool.eq_iff_iff,yf,yf,vc hsub]
       constructor
       · rintro (h0 | h1)
         · right; have:=congrArg (M'^^^·) h0; simpa [← xo] using this
         · left; have:=congrArg (M'^^^·) h1; simpa [← xo] using this
       · rintro (h0 | h1)
         · right; simp [h0]
         · left; simp [h1]
     have hcard_s:(s.filter (fun w=>xU M' w=true)).card<=
         (xR.filter (fun w=>xU M' w=true)).card+(if xU M' a=true then 1 else 0):=by
       rw [hs,Finset.filter_union,Finset.filter_singleton]
       have hu:=jC (if xU M' a=true then {a} else ∅)
         (xR.filter (fun w=>xU M' w=true))
       split_ifs at hu ⊢<;>simp only [jk,Finset.card_empty] at hu<;>omega
     have hcard_s':((insert z xR).filter (fun w=>xU M' w=true)).card=
         (xR.filter (fun w=>xU M' w=true)).card+(if xU M' a=true then 1 else 0):=by
       rw [xl,hflat_eq]
       split_ifs with hf
       · rw [O (fun hm=>hzr (Y.mp hm).1)]
       · simp
     by_cases hfa:xU M' a=true
     · have hz_in:inAvailM M' av (z&&&M'):=by
         rcases (yf M' z).mp (hflat_eq ▸ hfa) with h0 | h1
         · exact V h0
         · exact G (V h1)
       have hinv':∀ w∈insert z xR,inAvailM M' av (w&&&M'):=fun w hw=>
         (H.mp hw).elim (fun he=>he ▸ hz_in) (hinv_rest w)
       obtain ⟨m',hm',hb'⟩:=ih (t - 1) (insert z xR) av htl hinv'
       exact ⟨m',by simp only [ja]; omega,buildT_mono_t hb' (by omega)⟩
     · rcases vE hsub av ha_inv hz with hz_in | ⟨a',ha',hz'⟩
       · have hinv':∀ w∈insert z xR,inAvailM M' av (w&&&M'):=fun w hw=>
           (H.mp hw).elim (fun he=>he ▸ hz_in) (hinv_rest w)
         obtain ⟨m',hm',hb'⟩:=ih (t - 1) (insert z xR) av htl hinv'
         exact ⟨m',by simp only [ja]; omega,buildT_mono_t hb' (by omega)⟩
       · have hinv':∀ w∈insert z xR,inAvailM M' (insert (z&&&M') av) (w&&&M'):=by
           intro w hw; rcases H.mp hw with rfl | hw'
           · exact G (G (jl _ _))
           · rcases hinv_rest w hw' with h0 | h1 | hm
             · exact V h0
             · exact G (V h1)
             · exact G (G (jp hm))
         obtain ⟨m',hm',hb'⟩:=ih (t - 1) (insert z xR) (insert (z&&&M') av) htl hinv'
         exact ⟨m'+1,by simp only [ja]; omega,
           G (G ⟨ht,a',ha',z&&&M',hz',hb'⟩)⟩
def enc:L0 B0->ℕ
 | []=>0
 | b::l=>b.toNat+2*enc l
theorem zq (l:L0 B0) (i:ℕ):(enc l).testBit i=l.getD i false:=by
 induction l generalizing i with
 | nil=>simp [enc]
 | cons b l ih=>
   cases i with
   | zero=>simp only [enc,Nat.testBit_zero,xt]; cases b<;>simp
   | succ i=>
     rw [Nat.testBit_add_one,xr,← ih i]
     congr 1; simp only [enc]; cases b
     · simp
     · simp; omega
def zS (xJ:L0 (ℕ × ℕ)) (w:ℕ):ℕ:=enc (xJ.map fun pq=>w.testBit pq.1)
def zQ (xJ:L0 (ℕ × ℕ)) (w:ℕ):ℕ:=enc (xJ.map fun pq=>w.testBit pq.2)
lemma zn {α:Type} (l:L0 α) (f:α->B0) (r:ℕ):
   (l.map f).getD r false=if h:r < l.length then f l[r] else false:=by
 simp only [jh,List.getElem?_map]
 by_cases h:r < l.length
 · simp [h]
 · simp [h]
lemma yh (xJ:L0 (ℕ × ℕ)) (w r:ℕ):
   (zS xJ w).testBit r=if h:r < xJ.length then w.testBit xJ[r].1 else false:=by
 rw [zS,zq,zn]
lemma yg (xJ:L0 (ℕ × ℕ)) (w r:ℕ):
   (zQ xJ w).testBit r=if h:r < xJ.length then w.testBit xJ[r].2 else false:=by
 rw [zQ,zq,zn]
lemma ag (xJ:L0 (ℕ × ℕ)) (a b:ℕ):zS xJ (a&&&b)=zS xJ a&&&zS xJ b:=by
 apply X; intro r; rw [jy,yh,yh,yh]
 split_ifs<;>simp
lemma aD (xJ:L0 (ℕ × ℕ)) (a b:ℕ):zS xJ (a|||b)=zS xJ a|||zS xJ b:=by
 apply X; intro r; rw [jz,yh,yh,yh]
 split_ifs<;>simp
lemma ae (xJ:L0 (ℕ × ℕ)) (a b:ℕ):zQ xJ (a&&&b)=zQ xJ a&&&zQ xJ b:=by
 apply X; intro r; rw [jy,yg,yg,yg]
 split_ifs<;>simp
lemma aA (xJ:L0 (ℕ × ℕ)) (a b:ℕ):zQ xJ (a|||b)=zQ xJ a|||zQ xJ b:=by
 apply X; intro r; rw [jz,yg,yg,yg]
 split_ifs<;>simp
lemma ah {M:ℕ} {xJ:L0 (ℕ × ℕ)} (hM:∀ pq∈xJ,M.testBit pq.1=true) (a:ℕ):
   zS xJ (M^^^a)=(2^xJ.length - 1)^^^zS xJ a:=by
 apply X; intro r
 rw [jf,ji,yh,yh]
 by_cases hr:r < xJ.length
 · simp [hr,jf,hM _ (ju hr)]
 · simp [hr]
lemma af {M:ℕ} {xJ:L0 (ℕ × ℕ)} (hM:∀ pq∈xJ,M.testBit pq.2=true) (a:ℕ):
   zQ xJ (M^^^a)=(2^xJ.length - 1)^^^zQ xJ a:=by
 apply X; intro r
 rw [jf,ji,yg,yg]
 by_cases hr:r < xJ.length
 · simp [hr,jf,hM _ (ju hr)]
 · simp [hr]
def zf (M xK:ℕ) (cells:L0 ℕ):L0 (ℕ × ℕ):=
 (cells.filter fun b=>M.testBit b&&xK.testBit b).flatMap fun p=>
   (cells.filter fun b=>M.testBit b&&!xK.testBit b).map fun q=>(p,q)
lemma qB (M xK:ℕ) (cells:L0 ℕ):
   ∀ pq∈zf M xK cells,
     M.testBit pq.1=true∧xK.testBit pq.1=true∧
     M.testBit pq.2=true∧xK.testBit pq.2=false:=by
 intro pq hpq
 simp only [zf,List.mem_flatMap,jA,xg,xk,xh] at hpq
 rcases hpq with ⟨p,⟨_,hMp,htp⟩,q,⟨_,hMq,htq⟩,rfl⟩
 exact ⟨hMp,htp,hMq,htq⟩
end PackedAndPerm
section UnifiedFastEval
structure W where
 tt:ℕ
 lo:ℕ
 hi:ℕ
 s0:ℕ
 s1:ℕ
 a:ℕ
 b:ℕ
 c:ℕ
 deriving DecidableEq
structure St where
 ls:ℕ
 nt:B0
 pz:ℕ
 ws:L0 W
 deriving DecidableEq
def st (n:ℕ) (f:ℕ->B0):B0:=
 xI (motive:=fun _=>B0) (f 0) (fun m _=>f (jc m)) n
def stT {α:Type} (n:ℕ) (f:ℕ->α):α:=
 xI (motive:=fun _=>α) (f 0) (fun m _=>f (jc m)) n
def orB (x y:B0):B0:=Z (motive:=fun _=>B0) y true x
def qv (ls a b s:ℕ):B0:=
 Z (motive:=fun _=>B0)
   (Z (motive:=fun _=>B0)
     (Z (motive:=fun _=>B0)
       (Z (motive:=fun _=>B0) true false (jD s ls))
       true (F b ls))
     true (F a ls))
   true (F ls 0)
def zA (ls a s:ℕ):B0:=
 Z (motive:=fun _=>B0)
   (Z (motive:=fun _=>B0)
     (Z (motive:=fun _=>B0) true false (jD s ls))
     true (F a ls))
   true (F ls 0)
def yO (d:B0) (w:W):ℕ:=Z (motive:=fun _=>ℕ) w.s0 w.s1 d
def yj (d:B0) (ws:L0 W):ℕ:=
 jR (motive:=fun _=>ℕ) 0 (fun w _ ih=>I (yO d w) ih) ws
def vd (m60:ℕ) (ws:L0 W):ℕ->ℕ->B0:=
 jR (motive:=fun _=>ℕ->ℕ->B0)
   (fun r0 sA=>F (I r0 sA) m60)
   (fun w tl ih=>
     stT (U w.hi w.s1) (fun wA=>
     stT (yj true tl) (fun suf=>
     fun r0 sA=>
       Z (motive:=fun _=>B0)
         (st (I r0 w.s0) (fun r1=>
          st (I sA wA) (fun s1=>
            Z (motive:=fun _=>B0)
              (Z (motive:=fun _=>B0)
                (orB
                  (Z (motive:=fun _=>B0) false (ih r1 sA) (F (I (I r1 sA) suf) m60))
                  (Z (motive:=fun _=>B0) false (ih r0 s1) (F (I (I r0 s1) suf) m60)))
                (Z (motive:=fun _=>B0) false (ih r1 sA) (F (I (I r1 sA) suf) m60))
                (F s1 sA))
              (Z (motive:=fun _=>B0) false (ih r0 s1) (F (I (I r0 s1) suf) m60))
              (F r1 r0))))
         true (F (I r0 sA) m60))))
   ws
def vI (m60:ℕ) (ws:L0 W):B0:=
 Z (motive:=fun _=>B0) (vd m60 ws 0 0) true (F (yj false ws) m60)
def aJ (z:ℕ) (ws:L0 W):B0:=
 jR (motive:=fun _=>B0) false
   (fun x _ ih=>Z (motive:=fun _=>B0) ih true (F z x.tt)) ws
def yQ (xZ z:ℕ) (ws:L0 W):B0:=
 Z (motive:=fun _=>B0)
   (Z (motive:=fun _=>B0)
     (Z (motive:=fun _=>B0) true false (aJ z ws))
     false (F z xZ))
   false (F z 0)
def ao (xs acc:L0 W) (k:L0 W->B0):B0:=
 jR (motive:=fun _=>L0 W->B0) (fun acc=>k acc)
   (fun x _ ih acc=>ih (x::acc)) xs acc
def ze (xK:ℕ) (ws:L0 W):B0:=
 jR (motive:=fun _=>B0) false
   (fun a t _=>jR (motive:=fun _=>B0) (F a.tt xK) (fun _ _ _=>false) t) ws
def vb (nt:B0) (xK ngoal:ℕ) (ws:L0 W):B0:=
 jR (motive:=fun _=>B0) false
   (fun a t _=>jR (motive:=fun _=>B0)
     (orB (F a.tt xK) (Z (motive:=fun _=>B0) false (F a.tt ngoal) nt))
     (fun b t2 _=>jR (motive:=fun _=>B0)
       (orB (F (U a.tt b.tt) xK) (F (I a.tt b.tt) xK))
       (fun _ _ _=>false) t2)
     t)
   ws
def vm (nt:B0) (xZ xK ngoal:ℕ) (ws:L0 W):B0:=
 jR (motive:=fun _=>B0) false
   (fun a t _=>jR (motive:=fun _=>B0)
     (orB (F a.tt xK) (Z (motive:=fun _=>B0) false (F a.tt ngoal) nt))
     (fun b t2 _=>jR (motive:=fun _=>B0)
       (st (U a.tt b.tt) fun ab=>
        st (I a.tt b.tt) fun aob=>
          orB (F a.tt xK)
          (orB (F b.tt xK)
          (orB (F ab xK)
          (orB (F aob xK)
            (Z (motive:=fun _=>B0) false
              (orB (F ab ngoal)
              (orB (F aob ngoal)
                (st (jH xZ a.tt) fun na=>
                 st (jH xZ b.tt) fun nb=>
                   orB (F (U na b.tt) xK)
                   (orB (F (I na b.tt) xK)
                   (orB (F (U a.tt nb) xK)
                        (F (I a.tt nb) xK)))))) nt)))))
       (fun c t3 _=>jR (motive:=fun _=>B0)
         (st (U a.tt b.tt) fun ab=>
          st (I a.tt b.tt) fun aob=>
            orB (F a.tt xK)
            (orB (F b.tt xK)
            (orB (F c.tt xK)
            (orB (F (U ab c.tt) xK)
            (orB (F (I aob c.tt) xK)
            (orB (F (I ab c.tt) xK)
            (orB (F (U aob c.tt) xK)
            (orB (F (I (U a.tt c.tt) b.tt) xK)
            (orB (F (U (I a.tt c.tt) b.tt) xK)
            (orB (F (I (U b.tt c.tt) a.tt) xK)
                 (F (U (I b.tt c.tt) a.tt) xK)))))))))))
         (fun _ _ _=>false) t3)
       t2)
     t)
   ws
def aC (ws:L0 W):ℕ:=
 jR (motive:=fun _=>ℕ) 0 (fun _ _ ih=>jc ih) ws
def vu (m60:ℕ) (vY vX:B0) (ym:ℕ->B0->ℕ->L0 W->B0)
   (ls:ℕ) (nt:B0) (pz:ℕ) (c:L0 W):B0:=
 Z (motive:=fun _=>B0)
   (Z (motive:=fun _=>B0) (ym ls nt pz c)
     (Z (motive:=fun _=>B0) false (ym ls nt pz c) (vI m60 c)) vX)
   (Z (motive:=fun _=>B0) false (ym ls nt pz c) (F (yj false c) m60))
   vY
def qY (xZ m60 xQ:ℕ) (d:B0) (xN sz ls:ℕ) (nt:B0) (pz:ℕ)
   (ym:ℕ->B0->ℕ->L0 W->B0) (ws:L0 W)
   (a b:W) (sa sb yV:ℕ) (pre mid xY:L0 W) (yd:B0):B0:=
 st (Z (motive:=fun _=>ℕ) (U a.tt b.tt) (I a.tt b.tt) yd) fun tt=>
   Z (motive:=fun _=>B0) false
     (st (Z (motive:=fun _=>ℕ) (I a.a b.a) (U a.a b.a) yd) fun x=>
      st (Z (motive:=fun _=>ℕ) (U a.b b.b) (I a.b b.b) yd) fun y=>
      st (I x y) fun zc=>
      st (js (xG pz (U a.c b.c)) zc) fun pz0=>
        Z (motive:=fun _=>B0) false
          (Z (motive:=fun _=>B0) false
            (st (Z (motive:=fun _=>ℕ) (U a.lo b.lo) (I a.lo b.lo) yd) fun zlo=>
             st (Z (motive:=fun _=>ℕ) (U a.hi b.hi) (I a.hi b.hi) yd) fun zhi=>
             st (jH zlo zhi) fun zs1=>
             st (U zlo zs1) fun zs0=>
             st (I (I yV (yj d xY)) (Z (motive:=fun _=>ℕ) zs0 zs1 d)) fun baseZ=>
              ao mid xY fun m=>ao pre m fun r=>
                orB
                  (Z (motive:=fun _=>B0) false
                    (Z (motive:=fun _=>B0) false
                      (vu m60 false (Z (motive:=fun _=>B0) false (F sz xN) d) ym tt nt pz0 (⟨tt,zlo,zhi,zs0,zs1,x,y,zc⟩::r))
                      (F baseZ m60))
                    (jD (js sz 1) xN))
                (orB
                  (Z (motive:=fun _=>B0) false
                    (st (js pz0 a.c) fun pza=>
                      Z (motive:=fun _=>B0) false
                        (Z (motive:=fun _=>B0) false
                          (vu m60 (Z (motive:=fun _=>B0) false (F sz xN) d) (Z (motive:=fun _=>B0) false (F (jc sz) xN) d) ym tt nt pza (⟨tt,zlo,zhi,zs0,zs1,x,y,zc⟩::a::r))
                          (F (I baseZ sa) m60))
                        (F (U pza xQ) xQ))
                    (jD sz xN))
                (orB
                  (Z (motive:=fun _=>B0) false
                    (st (js pz0 b.c) fun pzb=>
                      Z (motive:=fun _=>B0) false
                        (Z (motive:=fun _=>B0) false
                          (vu m60 (Z (motive:=fun _=>B0) false (F sz xN) d) (Z (motive:=fun _=>B0) false (F (jc sz) xN) d) ym tt nt pzb (⟨tt,zlo,zhi,zs0,zs1,x,y,zc⟩::b::r))
                          (F (I baseZ sb) m60))
                        (F (U pzb xQ) xQ))
                    (jD sz xN))
                  (Z (motive:=fun _=>B0) false
                    (st (js (js pz0 a.c) b.c) fun pzab=>
                      Z (motive:=fun _=>B0) false
                        (vu m60 (Z (motive:=fun _=>B0) false (F (jc sz) xN) d) (Z (motive:=fun _=>B0) false (F (jc (jc sz)) xN) d) ym tt nt pzab (⟨tt,zlo,zhi,zs0,zs1,x,y,zc⟩::a::b::r))
                        (F (U pzab xQ) xQ))
                    (jD (jc sz) xN)))))
            (yQ xZ tt ws))
          (F (U pz0 xQ) xQ))
     (qv ls a.tt b.tt tt)
def qD (xZ m60 xQ:ℕ) (d:B0) (xN sz ls:ℕ) (nt:B0) (pz:ℕ)
   (ym:ℕ->B0->ℕ->L0 W->B0) (ws:L0 W)
   (a:W) (sa:ℕ) (pre:L0 W) (rem mid:L0 W) (yV:ℕ):B0:=
 jR (motive:=fun _=>L0 W->ℕ->B0) (fun _ _=>false)
   (fun b xY ih mid yV=>
     st (yO d b) fun sb=>
       Z (motive:=fun _=>B0)
         (Z (motive:=fun _=>B0) (ih (b::mid) (I yV sb)) true
           (qY xZ m60 xQ d xN sz ls nt pz ym ws a b sa sb yV pre mid xY true))
         true
         (qY xZ m60 xQ d xN sz ls nt pz ym ws a b sa sb yV pre mid xY false))
   rem mid yV
def qg (xZ m60 xQ:ℕ) (d:B0) (xN sz ls:ℕ) (nt:B0) (pz:ℕ)
   (ym:ℕ->B0->ℕ->L0 W->B0) (ws:L0 W)
   (rem pre:L0 W) (ya:ℕ):B0:=
 jR (motive:=fun _=>L0 W->ℕ->B0) (fun _ _=>false)
   (fun a xR ih pre ya=>
     st (yO d a) fun sa=>
       Z (motive:=fun _=>B0) (ih (a::pre) (I ya sa)) true
         (qD xZ m60 xQ d xN sz ls nt pz ym ws a sa pre xR [] ya))
   rem pre ya
def aG (xS:B0) (xZ m60 xQ:ℕ) (xN sz ls pz:ℕ)
   (ym:ℕ->B0->ℕ->L0 W->B0) (ws:L0 W)
   (a:W) (ya:ℕ) (pre xY:L0 W):B0:=
 st (jH xZ a.tt) fun tt=>
   Z (motive:=fun _=>B0) false
     (st (js pz a.c) fun pz0=>
       Z (motive:=fun _=>B0) false
         (Z (motive:=fun _=>B0) false
           (st (jH m60 a.lo) fun zlo=>
            st (jH m60 a.hi) fun zhi=>
            st (U a.hi a.s1) fun zs0=>
            st (I (I ya (yj true xY)) a.s1) fun baseZ=>
             ao pre xY fun r=>
               orB
                 (Z (motive:=fun _=>B0) false
                   (Z (motive:=fun _=>B0) false
                     (vu m60
                       (Z (motive:=fun _=>B0) true (F sz xN) xS)
                       (Z (motive:=fun _=>B0) false (F (jc sz) xN) xS)
                       ym tt xS pz0 (⟨tt,zlo,zhi,zs0,a.s1,a.b,a.a,a.c⟩::r))
                     (F baseZ m60))
                   (jD sz xN))
                 (Z (motive:=fun _=>B0) false
                   (st (js pz0 a.c) fun pza=>
                     Z (motive:=fun _=>B0) false
                       (vu m60
                         (Z (motive:=fun _=>B0) true (F (jc sz) xN) xS)
                         (Z (motive:=fun _=>B0) false (F (jc (jc sz)) xN) xS)
                         ym tt xS pza (⟨tt,zlo,zhi,zs0,a.s1,a.b,a.a,a.c⟩::a::r))
                       (F (U pza xQ) xQ))
                   (jD (jc sz) xN)))
           (yQ xZ tt ws))
         (F (U pz0 xQ) xQ))
     (zA ls a.tt tt)
def aL (xS:B0) (xZ m60 xQ:ℕ) (xN sz ls pz:ℕ)
   (ym:ℕ->B0->ℕ->L0 W->B0) (ws:L0 W)
   (rem pre:L0 W) (ya:ℕ):B0:=
 jR (motive:=fun _=>L0 W->ℕ->B0) (fun _ _=>false)
   (fun a xY ih pre ya=>
     Z (motive:=fun _=>B0) (ih (a::pre) (I ya a.s1)) true
       (aG xS xZ m60 xQ xN sz ls pz ym ws a ya pre xY))
   rem pre ya
def qL (xS:B0) (xZ xK m60 xQ:ℕ) (nk:ℕ)
   (ym:ℕ->B0->ℕ->L0 W->B0) (ls:ℕ) (nt:B0) (pz:ℕ) (ws:L0 W):B0:=
 st (aC ws) fun sz=>
   st (jc nk) fun xN=>
     orB (ze xK ws)
       (Z (motive:=fun _=>B0)
         (Z (motive:=fun _=>B0) false (qg xZ m60 xQ false xN sz ls false pz ym ws ws [] 0)
           (F (yj false ws) m60))
         (Z (motive:=fun _=>B0)
           (orB (qg xZ m60 xQ true xN sz ls true pz ym ws ws [] 0)
                (aL xS xZ m60 xQ xN sz ls pz ym ws ws [] 0))
           (Z (motive:=fun _=>B0) false (qg xZ m60 xQ false xN sz ls true pz ym ws ws [] 0)
             (F (yj false ws) m60))
           (F sz (jc xN)))
         nt)
def noptF (xS:B0) (xZ xK ngoal m60 xQ:ℕ):ℕ->ℕ->B0->ℕ->L0 W->B0:=
 xI (motive:=fun _=>ℕ->B0->ℕ->L0 W->B0)
   (fun _ _ _ ws=>ze xK ws)
   (fun k ih=>
     xI (motive:=fun _=>ℕ->B0->ℕ->L0 W->B0)
       (fun _ nt _ ws=>vb nt xK ngoal ws)
       (fun k1 _=>
         xI (motive:=fun _=>ℕ->B0->ℕ->L0 W->B0)
           (fun _ nt _ ws=>vm nt xZ xK ngoal ws)
           (fun k2 _=>qL xS xZ xK m60 xQ (jc (jc k2)) ih)
           k1)
       k)
def sumC (ws:L0 W):ℕ:=
 jR (motive:=fun _=>ℕ) 0 (fun x _ ih=>xG x.c ih) ws
def okRoot (m60 xQ binit k:ℕ) (l:L0 W):B0:=
 !l.isEmpty&&jD l.length (k+1)&&
 F (U (js binit (sumC l)) xQ) xQ&&
 F (yj (!F l.length (k+1)) l) m60&&
 (if F l.length k then vI m60 l else true)
theorem all_first {β:Type} (L:L0 β) (f:β->B0) (c:ℕ)
   (h1:(L.take c).all f=true) (h2:(L.drop c).all f=true):L.all f=true:=by
 rw [← List.take_append_drop c L,List.all_append,h1,h2]; rfl
theorem all_next {β:Type} (L:L0 β) (f:β->B0) (s c:ℕ)
   (h1:((L.drop s).take c).all f=true) (h2:(L.drop (s+c)).all f=true):
   (L.drop s).all f=true:=by
 have h2':((L.drop s).drop c).all f=true:=by rwa [List.drop_drop]
 rw [← List.take_append_drop c (L.drop s),List.all_append,h1,h2']; rfl
theorem ball_nil {α:Type} {P:α->Prop}:∀ x∈([]:L0 α),P x:=fun _ h=>nomatch h
theorem ball_cons {α:Type} {P:α->Prop} {a:α} {l:L0 α} (ha:P a) (hl:∀ x∈l,P x):
   ∀ x∈a::l,P x:=fun _ h=>(je.mp h).elim (fun e=>e ▸ ha) (hl _)
def qr (pre mid xY:L0 W):L0 W:=pre.reverse++(mid.reverse++xY)
def vv (m60:ℕ) (vY vX:B0) (ls:ℕ) (nt:B0) (pz:ℕ) (c:L0 W):L0 St:=
 if vY then (if F (yj false c) m60 then [⟨ls,nt,pz,c⟩] else [])
 else if vX then (if vI m60 c then [⟨ls,nt,pz,c⟩] else [])
 else [⟨ls,nt,pz,c⟩]
def yT (xZ m60 xQ:ℕ) (d:B0) (xN sz ls:ℕ) (nt:B0) (pz:ℕ) (ws:L0 W)
   (a b:W) (sa sb yV:ℕ) (r xY:L0 W) (yd:B0):L0 St:=
 let tt:=if yd then I a.tt b.tt else U a.tt b.tt
 if !qv ls a.tt b.tt tt then [] else
 let x:=if yd then U a.a b.a else I a.a b.a
 let y:=if yd then I a.b b.b else U a.b b.b
 let zc:=I x y
 let pz0:=js (xG pz (U a.c b.c)) zc
 if !F (U pz0 xQ) xQ then [] else
 if !yQ xZ tt ws then [] else
 let zlo:=if yd then I a.lo b.lo else U a.lo b.lo
 let zhi:=if yd then I a.hi b.hi else U a.hi b.hi
 let zs1:=jH zlo zhi
 let zs0:=U zlo zs1
 let nw:W:=⟨tt,zlo,zhi,zs0,zs1,x,y,zc⟩
 let baseZ:=I (I yV (yj d xY)) (if d then zs1 else zs0)
 (if jD (js sz 1) xN&&F baseZ m60
  then vv m60 false (d&&F sz xN) tt nt pz0 (nw::r) else [])++
 (let pza:=js pz0 a.c
  if jD sz xN&&F (U pza xQ) xQ&&F (I baseZ sa) m60
  then vv m60 (d&&F sz xN) (d&&F (jc sz) xN) tt nt pza (nw::a::r) else [])++
 (let pzb:=js pz0 b.c
  if jD sz xN&&F (U pzb xQ) xQ&&F (I baseZ sb) m60
  then vv m60 (d&&F sz xN) (d&&F (jc sz) xN) tt nt pzb (nw::b::r) else [])++
 (let pzab:=js (js pz0 a.c) b.c
  if jD (jc sz) xN&&F (U pzab xQ) xQ
  then vv m60 (d&&F (jc sz) xN) (d&&F (jc (jc sz)) xN) tt nt pzab (nw::a::b::r) else [])
def yZ (xZ m60 xQ:ℕ) (d:B0) (xN sz ls:ℕ) (nt:B0) (pz:ℕ)
   (ws:L0 W) (a:W) (sa:ℕ) (pre:L0 W):L0 W->L0 W->ℕ->L0 St
 | [],_,_=>[]
 | b::xY,mid,yV=>
   let sb:=yO d b
   let r:=qr pre mid xY
   yT xZ m60 xQ d xN sz ls nt pz ws a b sa sb yV r xY false++
   yT xZ m60 xQ d xN sz ls nt pz ws a b sa sb yV r xY true++
   yZ xZ m60 xQ d xN sz ls nt pz ws a sa pre xY (b::mid) (I yV sb)
def yC (xZ m60 xQ:ℕ) (d:B0) (xN sz ls:ℕ) (nt:B0) (pz:ℕ)
   (ws:L0 W):L0 W->L0 W->ℕ->L0 St
 | [],_,_=>[]
 | a::xR,pre,ya=>
   let sa:=yO d a
   yZ xZ m60 xQ d xN sz ls nt pz ws a sa pre xR [] ya++
   yC xZ m60 xQ d xN sz ls nt pz ws xR (a::pre) (I ya sa)
def vp (xS:B0) (xZ m60 xQ:ℕ) (xN sz ls pz:ℕ) (ws:L0 W)
   (a:W) (ya:ℕ) (r xY:L0 W):L0 St:=
 let tt:=jH xZ a.tt
 if !zA ls a.tt tt then [] else
 let pz0:=js pz a.c
 if !F (U pz0 xQ) xQ then [] else
 if !yQ xZ tt ws then [] else
 let zlo:=jH m60 a.lo
 let zhi:=jH m60 a.hi
 let zs0:=U a.hi a.s1
 let nw:W:=⟨tt,zlo,zhi,zs0,a.s1,a.b,a.a,a.c⟩
 let baseZ:=I (I ya (yj true xY)) a.s1
 (if jD sz xN&&F baseZ m60
  then vv m60 (!xS||F sz xN) (xS&&F (jc sz) xN) tt xS pz0 (nw::r) else [])++
 (let pza:=js pz0 a.c
  if jD (jc sz) xN&&F (U pza xQ) xQ
  then vv m60 (!xS||F (jc sz) xN) (xS&&F (jc (jc sz)) xN) tt xS pza (nw::a::r) else [])
def zH (xS:B0) (xZ m60 xQ:ℕ) (xN sz ls pz:ℕ) (ws:L0 W):
   L0 W->L0 W->ℕ->L0 St
 | [],_,_=>[]
 | a::xY,pre,ya=>
   vp xS xZ m60 xQ xN sz ls pz ws a ya (pre.reverse++xY) xY++
   zH xS xZ m60 xQ xN sz ls pz ws xY (a::pre) (I ya a.s1)
def kidsL (xS:B0) (xZ m60 xQ:ℕ) (nk:ℕ) (st0:St):L0 St:=
 let sz:=aC st0.ws
 let xN:=jc nk
 if !st0.nt then
   if F (yj false st0.ws) m60 then yC xZ m60 xQ false xN sz st0.ls false st0.pz st0.ws st0.ws [] 0 else []
 else if F sz (jc xN) then
   if F (yj false st0.ws) m60 then yC xZ m60 xQ false xN sz st0.ls true st0.pz st0.ws st0.ws [] 0 else []
 else
   yC xZ m60 xQ true xN sz st0.ls true st0.pz st0.ws st0.ws [] 0++
   zH xS xZ m60 xQ xN sz st0.ls st0.pz st0.ws st0.ws [] 0
def vj (tt:ℕ):L0 (ℕ × ℕ)->ℕ
 | []=>0
 | (m,_)::xR=>(if F (U tt m) 0 then 1 else 0)+64*vj tt xR
def vx (tt:ℕ):L0 (ℕ × ℕ)->ℕ
 | []=>0
 | (m,_)::xR=>(if F (U tt m) m then 1 else 0)+64*vx tt xR
def mkW (xJ:L0 (ℕ × ℕ)) (xL:L0 (ℕ × ℕ)) (w:ℕ):W:=
 let lo:=zS xJ w
 let hi:=zQ xJ w
 let s1:=jH lo hi
 let s0:=U lo s1
 let a:=vj w xL
 let b:=vx w xL
 ⟨w,lo,hi,s0,s1,a,b,I a b⟩
def qk:L0 ℕ->L0 ℕ->L0 ℕ
 | [],acc=>acc.reverse
 | x::xs,acc=>if acc.contains x then qk xs acc else qk xs (x::acc)
def mkInpw (NM:ℕ) (yz:L0 ℕ) (M xK:ℕ) (xL:L0 (ℕ × ℕ)):L0 W:=
 let xJ:=zf M xK (xH NM)
 let raw:=(yz.map (fun x=>U x M)).filter (fun y=>!F y 0&&!F y M)
 (qk raw []).map (mkW xJ xL)
def qO (M:ℕ) (xJ:L0 (ℕ × ℕ)) (xL:L0 (ℕ × ℕ)) (w:W):B0:=
 F (U w.tt M) w.tt&&!F w.tt 0&&!F w.tt M&&
 F w.lo (zS xJ w.tt)&&F w.hi (zQ xJ w.tt)&&
 F w.s1 (jH w.lo w.hi)&&F w.s0 (U w.lo w.s1)&&
 F w.a (vj w.tt xL)&&F w.b (vx w.tt xL)&&
 F w.c (I w.a w.b)
def checkNode (NM xP xM:ℕ) (yz:L0 ℕ)
   (M xK ngoal m60 xQ binit K:ℕ) (xL:L0 (ℕ × ℕ)) (inpw:L0 W):B0:=
 let xJ:=zf M xK (xH NM)
 F (U M xP) M&&
 F xK (U xM M)&&!F xK 0&&!F xK M&&
 F ngoal (jH M xK)&&
 F m60 (ai xJ.length)&&
 F xQ (xW xL.length)&&
 F binit (yK K xL)&&
 jD K 15&&
 xL.all (fun p=>F (U p.1 M) p.1&&
   !F (U xM p.1) 0&&!F (U xM p.1) p.1&&
   jD 1 p.2&&jD p.2 31)&&
 decide (inpw.map W.tt).Nodup&&
 inpw.all (qO M xJ xL)&&
 yz.all (fun x=>let y:=U x M; F y 0||F y M||(inpw.map W.tt).contains y)&&
 inpw.all (fun w=>(yz.map (fun x=>U x M)).contains w.tt)
def SubRefute (xM:ℕ) (avM:ℕ->F0 ℕ) (M k:ℕ):Prop:=
 ¬ yi (yl M) (yR M) (xM&&&M) k k (avM M)
def SubRefute1 (xM:ℕ) (avM:ℕ->F0 ℕ) (M k:ℕ):Prop:=
 ¬ yi (yl M) (yR M) (xM&&&M) k 1 (avM M)
theorem SubRefute.to_1not {xM:ℕ} {avM:ℕ->F0 ℕ} {M k:ℕ}
   (hk:1<=k) (h:SubRefute xM avM M k):SubRefute1 xM avM M k:=
 fun hb=>h (buildT_mono_t hb hk)
theorem permSubRefuteBy (xs:L0 (ℕ × ℕ)) {xM:ℕ} {avM:ℕ->F0 ℕ}
   {src dst k:ℕ}
   (maskOK:permGateWord xs dst=src)
   (goalOK:permGateWord xs (xM&&&dst)=xM&&&src)
   (inputsOK:(avM dst).image (permGateWord xs)=avM src)
   (lower:SubRefute xM avM src k):SubRefute xM avM dst k:=
 vK xs xM avM maskOK goalOK inputsOK lower
theorem permSubRefute1By (xs:L0 (ℕ × ℕ)) {xM:ℕ} {avM:ℕ->F0 ℕ}
   {src dst k:ℕ}
   (maskOK:permGateWord xs dst=src)
   (goalOK:permGateWord xs (xM&&&dst)=xM&&&src)
   (inputsOK:(avM dst).image (permGateWord xs)=avM src)
   (lower:SubRefute1 xM avM src k):SubRefute1 xM avM dst k:=
 vK xs xM avM maskOK goalOK inputsOK lower
theorem ax {α:Type} {f:α->B0} {L:L0 α}
   (he:L.isEmpty=true):L.all f=true:=by
 cases L with
 | nil=>rfl
 | cons _ _=>simp at he
theorem zG {α:Type} (f t:α) (b:B0):Z (motive:=fun _=>α) f t b=if b then t else f:=by
 cases b<;>rfl
lemma yG (a b:ℕ):U a b=a&&&b:=rfl
lemma ye (a b:ℕ):I a b=a|||b:=rfl
lemma zE (a b:ℕ):jH a b=a^^^b:=rfl
theorem zz (n:ℕ) (f:ℕ->B0):st n f=f n:=by cases n<;>rfl
theorem aK {α:Type} (n:ℕ) (f:ℕ->α):stT n f=f n:=by cases n<;>rfl
theorem vy (x y:B0):orB x y=(x||y):=by cases x<;>rfl
theorem am (ls a b s:ℕ) (h:ls=0∨ls=a∨ls=b∨ls < s):qv ls a b s=true:=by
 unfold qv; simp only [zG]
 rcases h with rfl | h | h | hlt
 · simp
 · subst h; simp [jv]
 · subst h; simp [jv]
 · have hble:jD s ls=false:=by
     cases hb:jD s ls
     · rfl
     · have:=xc.mp hb; omega
   split_ifs<;>simp_all
theorem az (ls a s:ℕ) (h:ls=0∨ls=a∨ls < s):zA ls a s=true:=by
 unfold zA; simp only [zG]
 rcases h with rfl | h | hlt
 · simp
 · subst h; simp [jv]
 · have hble:jD s ls=false:=by
     cases hb:jD s ls
     · rfl
     · have:=xc.mp hb; omega
   split_ifs<;>simp_all
theorem vn (d:B0):yj d []=0:=rfl
theorem yF (d:B0) (w:W) (ws:L0 W):yj d (w::ws)=(yO d w)|||yj d ws:=rfl
theorem zI (d:B0) (l1 l2:L0 W):yj d (l1++l2)=yj d l1|||yj d l2:=by
 induction l1 with
 | nil=>simp [vn]
 | cons x xs ih=>simp [yF,ih,xC]
theorem vG (d:B0) (ws:L0 W) (r:ℕ):
   (yj d ws).testBit r=ws.any (fun w=>(yO d w).testBit r):=by
 induction ws with
 | nil=>simp [vn]
 | cons w ws ih=>simp [yF,ih]
theorem aE (z:ℕ) (ws:L0 W):aJ z ws=decide (z∈ws.map W.tt):=by
 induction ws with
 | nil=>rfl
 | cons x xs ih=>
   change Z (motive:=fun _=>B0) (aJ z xs) true (F z x.tt)=_
   rw [zG,ih]
   by_cases h:z=x.tt
   · simp [h]
   · have hb:F z x.tt=false:=by
       cases hq:F z x.tt
       · rfl
       · exact absurd (jv.mp hq) h
     simp [h,hb]
lemma zo {xZ z:ℕ} {ws:L0 W} (h0:z≠0) (h1:z≠xZ) (hm:z∉ws.map W.tt):
   yQ xZ z ws=true:=by
 unfold yQ; simp only [zG,aE]
 have hb0:F z 0=false:=by cases h:F z 0; rfl; exact absurd (jv.mp h) h0
 have hb1:F z xZ=false:=by cases h:F z xZ; rfl; exact absurd (jv.mp h) h1
 simp [hb0,hb1,hm]
theorem qV (xs acc:L0 W) (k:L0 W->B0):ao xs acc k=k (xs.reverse++acc):=by
 induction xs generalizing acc with
 | nil=>rfl
 | cons x xs ih=>change ao xs (x::acc) k=_; rw [ih]; simp [xq]
theorem qm (xK:ℕ) (ws:L0 W):ze xK ws=decide (ws.map W.tt=[xK]):=by
 cases ws with
 | nil=>rfl
 | cons a t=>
   cases t with
   | nil=>
     change F a.tt xK=decide ([a.tt]=[xK])
     by_cases h:a.tt=xK
     · simp [h]
     · have hb:F a.tt xK=false:=by
         cases hq:F a.tt xK
         · rfl
         · exact absurd (jv.mp hq) h
       simp [h,hb]
   | cons b t2=>
     change false=decide (a.tt::b.tt::t2.map W.tt=[xK])
     simp
theorem qU (ws:L0 W):aC ws=ws.length:=by
 induction ws with
 | nil=>rfl
 | cons _ _ ih=>exact congrArg jc ih
theorem qi (m60:ℕ) (vY vX:B0) (ym:ℕ->B0->ℕ->L0 W->B0)
   (ls:ℕ) (nt:B0) (pz:ℕ) (c:L0 W):
   vu m60 vY vX ym ls nt pz c=
     (vv m60 vY vX ls nt pz c).any (fun s=>ym s.ls s.nt s.pz s.ws):=by
 unfold vu vv; simp only [zG]
 cases vY
 · simp only [J,↓reduceIte]
   cases vX
   · simp
   · simp only [↓reduceIte]; cases vI m60 c<;>simp
 · simp only [↓reduceIte]; cases F (yj false c) m60<;>simp
lemma vZ {α:Type} (c:B0) (l:L0 α) (f:α->B0):
   (if c=true then l else []).any f=(c&&l.any f):=by
 cases c<;>simp
theorem qT (xZ m60 xQ:ℕ) (d:B0) (xN sz ls:ℕ) (nt:B0) (pz:ℕ)
   (ym:ℕ->B0->ℕ->L0 W->B0)
   (ws:L0 W) (a b:W) (sa sb yV:ℕ) (pre mid xY:L0 W) (yd:B0):
   qY xZ m60 xQ d xN sz ls nt pz ym ws a b sa sb yV pre mid xY yd=
     (yT xZ m60 xQ d xN sz ls nt pz ws a b sa sb yV (qr pre mid xY) xY yd).any
       (fun s=>ym s.ls s.nt s.pz s.ws):=by
 unfold qY yT qr
 simp only [zz,zG,qV,vy,qi]
 have hd:∀ (b1:B0) (c:B0),(if b1=true then c else false)=(b1&&c):=by
   intro b1 c; cases b1<;>simp
 cases yd<;>simp only [↓reduceIte,J]
 · cases qv ls a.tt b.tt (U a.tt b.tt)
   · simp
   · simp only [↓reduceIte,jt,J]
     cases F (U (js (xG pz (U a.c b.c)) (I (I a.a b.a) (U a.b b.b))) xQ) xQ
     · simp
     · simp only [↓reduceIte,jt,J]
       cases yQ xZ (U a.tt b.tt) ws
       · simp
       · simp only [↓reduceIte,jt,J,xv,Bool.or_assoc,
           vZ,hd,Bool.and_assoc]
 · cases qv ls a.tt b.tt (I a.tt b.tt)
   · simp
   · simp only [↓reduceIte,jt,J]
     cases F (U (js (xG pz (U a.c b.c)) (I (U a.a b.a) (I a.b b.b))) xQ) xQ
     · simp
     · simp only [↓reduceIte,jt,J]
       cases yQ xZ (I a.tt b.tt) ws
       · simp
       · simp only [↓reduceIte,jt,J,xv,Bool.or_assoc,
           vZ,hd,Bool.and_assoc]
theorem qX (xZ m60 xQ:ℕ) (d:B0) (xN sz ls:ℕ) (nt:B0) (pz:ℕ)
   (ym:ℕ->B0->ℕ->L0 W->B0)
   (ws:L0 W) (a:W) (sa:ℕ) (pre:L0 W):
   ∀ rem mid yV,
     qD xZ m60 xQ d xN sz ls nt pz ym ws a sa pre rem mid yV=
       (yZ xZ m60 xQ d xN sz ls nt pz ws a sa pre rem mid yV).any (fun s=>ym s.ls s.nt s.pz s.ws):=by
 intro rem; induction rem with
 | nil=>intro _ _; rfl
 | cons b xY ih=>
   intro mid yV
   change st (yO d b) (fun sb=>
     Z (motive:=fun _=>B0)
       (Z (motive:=fun _=>B0) (qD xZ m60 xQ d xN sz ls nt pz ym ws a sa pre xY (b::mid) (I yV sb)) true
         (qY xZ m60 xQ d xN sz ls nt pz ym ws a b sa sb yV pre mid xY true))
       true
       (qY xZ m60 xQ d xN sz ls nt pz ym ws a b sa sb yV pre mid xY false))=_
   rw [zz,zG,zG,ih,qT,qT]
   simp only [yZ,xv]
   cases (yT xZ m60 xQ d xN sz ls nt pz ws a b sa (yO d b) yV (qr pre mid xY) xY false).any (fun s=>ym s.ls s.nt s.pz s.ws)<;>
   cases (yT xZ m60 xQ d xN sz ls nt pz ws a b sa (yO d b) yV (qr pre mid xY) xY true).any (fun s=>ym s.ls s.nt s.pz s.ws)<;>simp
theorem qZ (xZ m60 xQ:ℕ) (d:B0) (xN sz ls:ℕ) (nt:B0) (pz:ℕ)
   (ym:ℕ->B0->ℕ->L0 W->B0)
   (ws:L0 W):
   ∀ rem pre ya,
     qg xZ m60 xQ d xN sz ls nt pz ym ws rem pre ya=
       (yC xZ m60 xQ d xN sz ls nt pz ws rem pre ya).any (fun s=>ym s.ls s.nt s.pz s.ws):=by
 intro rem; induction rem with
 | nil=>intro _ _; rfl
 | cons a xR ih=>
   intro pre ya
   change st (yO d a) (fun sa=>
     Z (motive:=fun _=>B0)
       (qg xZ m60 xQ d xN sz ls nt pz ym ws xR (a::pre) (I ya sa)) true
       (qD xZ m60 xQ d xN sz ls nt pz ym ws a sa pre xR [] ya))=_
   rw [zz,zG,ih,qX]
   simp only [yC,xv]
   cases (yZ xZ m60 xQ d xN sz ls nt pz ws a (yO d a) pre xR [] ya).any (fun s=>ym s.ls s.nt s.pz s.ws)<;>simp
theorem aH (xS:B0) (xZ m60 xQ:ℕ) (xN sz ls pz:ℕ)
   (ym:ℕ->B0->ℕ->L0 W->B0)
   (ws:L0 W) (a:W) (ya:ℕ) (pre xY:L0 W):
   aG xS xZ m60 xQ xN sz ls pz ym ws a ya pre xY=
     (vp xS xZ m60 xQ xN sz ls pz ws a ya (pre.reverse++xY) xY).any
       (fun s=>ym s.ls s.nt s.pz s.ws):=by
 unfold aG vp
 simp only [zz,zG,qV,vy,qi]
 have hd:∀ (b1:B0) (c:B0),(if b1=true then c else false)=(b1&&c):=by
   intro b1 c; cases b1<;>simp
 have ho:∀ (b1:B0) (c:B0),(if b1=true then c else true)=(!b1||c):=by
   intro b1 c; cases b1<;>simp
 cases zA ls a.tt (jH xZ a.tt)
 · simp
 · simp only [↓reduceIte,jt,J]
   cases F (U (js pz a.c) xQ) xQ
   · simp
   · simp only [↓reduceIte,jt,J]
     cases yQ xZ (jH xZ a.tt) ws
     · simp
     · simp only [↓reduceIte,jt,J,xv,vZ,hd,ho,Bool.and_assoc]
theorem aF (xS:B0) (xZ m60 xQ:ℕ) (xN sz ls pz:ℕ)
   (ym:ℕ->B0->ℕ->L0 W->B0)
   (ws:L0 W):
   ∀ rem pre ya,
     aL xS xZ m60 xQ xN sz ls pz ym ws rem pre ya=
       (zH xS xZ m60 xQ xN sz ls pz ws rem pre ya).any (fun s=>ym s.ls s.nt s.pz s.ws):=by
 intro rem; induction rem with
 | nil=>intro _ _; rfl
 | cons a xY ih=>
   intro pre ya
   change Z (motive:=fun _=>B0)
     (aL xS xZ m60 xQ xN sz ls pz ym ws xY (a::pre) (I ya a.s1)) true
     (aG xS xZ m60 xQ xN sz ls pz ym ws a ya pre xY)=_
   rw [zG,ih,aH]
   simp only [zH,xv]
   cases (vp xS xZ m60 xQ xN sz ls pz ws a ya (pre.reverse++xY) xY).any (fun s=>ym s.ls s.nt s.pz s.ws)<;>simp
theorem qM (xS:B0) (xZ xK m60 xQ:ℕ) (nk:ℕ)
   (ym:ℕ->B0->ℕ->L0 W->B0) (st0:St):
   qL xS xZ xK m60 xQ nk ym st0.ls st0.nt st0.pz st0.ws=
     (ze xK st0.ws||(kidsL xS xZ m60 xQ nk st0).any (fun s=>ym s.ls s.nt s.pz s.ws)):=by
 unfold qL kidsL
 simp only [zz,vy,zG,qZ,aF]
 congr 1
 cases st0.nt
 · simp only [J,xi,↓reduceIte]
   cases F (yj false st0.ws) m60<;>simp
 · simp only [jt,J,↓reduceIte]
   cases F (aC st0.ws) (jc (jc nk))
   · simp [xv]
   · cases F (yj false st0.ws) m60<;>simp
theorem expand_refute (xS:B0) (xZ xK ngoal m60 xQ k:ℕ) (L:L0 St)
   (h1:L.all (fun s=>!ze xK s.ws)=true)
   (h2:(L.flatMap (kidsL xS xZ m60 xQ (k+2))).all
     (fun s=>!noptF xS xZ xK ngoal m60 xQ (k+2) s.ls s.nt s.pz s.ws)=true):
   L.all (fun s=>!noptF xS xZ xK ngoal m60 xQ (k+3) s.ls s.nt s.pz s.ws)=true:=by
 rw [xm]; intro s hs
 change !qL xS xZ xK m60 xQ (k+2) (noptF xS xZ xK ngoal m60 xQ (k+2)) s.ls s.nt s.pz s.ws=true
 rw [qM]
 have hng:ze xK s.ws=false:=by simpa using xm.mp h1 s hs
 rw [hng,Bool.false_or,xh]
 cases h:(kidsL xS xZ m60 xQ (k+2) s).any (fun c=>noptF xS xZ xK ngoal m60 xQ (k+2) c.ls c.nt c.pz c.ws)
 · rfl
 · exfalso
   obtain ⟨c,hc,hnc⟩:=jQ.mp h
   have hm:c∈L.flatMap (kidsL xS xZ m60 xQ (k+2)):=List.mem_flatMap.mpr ⟨s,hs,hc⟩
   have:=xm.mp h2 c hm
   simp [hnc] at this
end UnifiedFastEval
section Soundness
def zF (x L:ℕ) (P:ℕ->Prop):Prop:=
 x < 64^L∧∀ l < L,xO x l<=1∧(xO x l=1->P l)
structure WWF (M:ℕ) (xJ:L0 (ℕ × ℕ)) (xL:L0 (ℕ × ℕ)) (w:W):Prop where
 sub:w.tt&&&M=w.tt
 hlo:w.lo=zS xJ w.tt
 hhi:w.hi=zQ xJ w.tt
 hs1:w.s1=w.lo^^^w.hi
 hs0:w.s0=w.lo&&&w.s1
 ha:zF w.a xL.length (fun l=>w.tt&&&(xL.getD l (0,0)).1=0)
 hb:zF w.b xL.length (fun l=>w.tt&&&(xL.getD l (0,0)).1=(xL.getD l (0,0)).1)
 hc:w.c=w.a|||w.b
lemma yr {M:ℕ} {xJ:L0 (ℕ × ℕ)} {xL:L0 (ℕ × ℕ)} {w:W}
   (hw:WWF M xJ xL w):
   zF w.c xL.length (fun l=>xU (xL.getD l (0,0)).1 w.tt=true):=by
 refine ⟨hw.hc ▸ yN hw.ha.1 hw.hb.1,fun l hl=>?_⟩
 rw [hw.hc,vi]
 have ⟨ha1,haP⟩:=hw.ha.2 l hl
 have ⟨hb1,hbP⟩:=hw.hb.2 l hl
 obtain ⟨h1,h2⟩:=qh ha1 hb1
 refine ⟨h1,fun he=>(yf _ _).mpr ?_⟩
 rcases h2 he with ha | hb
 · exact V (haP ha)
 · exact G (hbP hb)
lemma yP {M:ℕ} {xJ:L0 (ℕ × ℕ)} {xL:L0 (ℕ × ℕ)} {w:W}
   (hw:WWF M xJ xL w) (r:ℕ):
   w.s0.testBit r=if h:r < xJ.length then (w.tt.testBit xJ[r].1&&!w.tt.testBit xJ[r].2) else false:=by
 rw [hw.hs0,hw.hs1,hw.hlo,hw.hhi,jy,jf,yh,yg]
 split_ifs with hr
 · cases w.tt.testBit xJ[r].1<;>cases w.tt.testBit xJ[r].2<;>rfl
 · rfl
lemma vz {M:ℕ} {xJ:L0 (ℕ × ℕ)} {xL:L0 (ℕ × ℕ)} {w:W}
   (hw:WWF M xJ xL w) (r:ℕ):
   (w.hi&&&w.s1).testBit r=if h:r < xJ.length then (!w.tt.testBit xJ[r].1&&w.tt.testBit xJ[r].2) else false:=by
 rw [hw.hs1,hw.hlo,hw.hhi,jy,jf,yh,yg]
 split_ifs with hr
 · cases w.tt.testBit xJ[r].1<;>cases w.tt.testBit xJ[r].2<;>rfl
 · rfl
lemma yY {M:ℕ} {xJ:L0 (ℕ × ℕ)} {xL:L0 (ℕ × ℕ)} {w:W}
   (hw:WWF M xJ xL w) (r:ℕ):
   w.s1.testBit r=if h:r < xJ.length then (w.tt.testBit xJ[r].1 !=w.tt.testBit xJ[r].2) else false:=by
 rw [hw.hs1,hw.hlo,hw.hhi,jf,yh,yg]
 split_ifs with hr
 · cases w.tt.testBit xJ[r].1<;>cases w.tt.testBit xJ[r].2<;>rfl
 · rfl
lemma au {M:ℕ} {xJ:L0 (ℕ × ℕ)} {xL:L0 (ℕ × ℕ)} {a b:W}
   (ha:WWF M xJ xL a) (hb:WWF M xJ xL b):
   let tt:=a.tt&&&b.tt
   let lo:=a.lo&&&b.lo
   let hi:=a.hi&&&b.hi
   let s1:=lo^^^hi
   let s0:=lo&&&s1
   let xa:=a.a|||b.a
   let xb:=a.b&&&b.b
   WWF M xJ xL ⟨tt,lo,hi,s0,s1,xa,xb,xa|||xb⟩:=by
 refine ⟨?_,?_,?_,rfl,rfl,?_,?_,rfl⟩
 · rw [yq,ha.sub,hb.sub]
 · rw [ha.hlo,hb.hlo,ag]
 · rw [ha.hhi,hb.hhi,ae]
 · refine ⟨yN ha.ha.1 hb.ha.1,fun l hl=>?_⟩
   rw [vi]
   have ⟨u1,uP⟩:=ha.ha.2 l hl; have ⟨v1,vP⟩:=hb.ha.2 l hl
   obtain ⟨h1,h2⟩:=qh u1 v1
   refine ⟨h1,fun he=>?_⟩
   dsimp only; rw [yq]
   rcases h2 he with h | h
   · rw [uP h,Nat.zero_and]
   · rw [vP h,Nat.and_zero]
 · refine ⟨yD ha.hb.1,fun l hl=>?_⟩
   rw [yH]
   have ⟨u1,uP⟩:=ha.hb.2 l hl; have ⟨v1,vP⟩:=hb.hb.2 l hl
   obtain ⟨h1,h2⟩:=zN u1 v1
   refine ⟨h1,fun he=>?_⟩
   dsimp only; rw [yq,uP (h2 he).1,vP (h2 he).2,jB]
lemma aI {M:ℕ} {xJ:L0 (ℕ × ℕ)} {xL:L0 (ℕ × ℕ)} {a b:W}
   (ha:WWF M xJ xL a) (hb:WWF M xJ xL b):
   let tt:=a.tt|||b.tt
   let lo:=a.lo|||b.lo
   let hi:=a.hi|||b.hi
   let s1:=lo^^^hi
   let s0:=lo&&&s1
   let xa:=a.a&&&b.a
   let xb:=a.b|||b.b
   WWF M xJ xL ⟨tt,lo,hi,s0,s1,xa,xb,xa|||xb⟩:=by
 refine ⟨?_,?_,?_,rfl,rfl,?_,?_,rfl⟩
 · rw [yk,ha.sub,hb.sub]
 · rw [ha.hlo,hb.hlo,aD]
 · rw [ha.hhi,hb.hhi,aA]
 · refine ⟨yD ha.ha.1,fun l hl=>?_⟩
   rw [yH]
   have ⟨u1,uP⟩:=ha.ha.2 l hl; have ⟨v1,vP⟩:=hb.ha.2 l hl
   obtain ⟨h1,h2⟩:=zN u1 v1
   refine ⟨h1,fun he=>?_⟩
   dsimp only; rw [yk,uP (h2 he).1,vP (h2 he).2]; rfl
 · refine ⟨yN ha.hb.1 hb.hb.1,fun l hl=>?_⟩
   rw [vi]
   have ⟨u1,uP⟩:=ha.hb.2 l hl; have ⟨v1,vP⟩:=hb.hb.2 l hl
   obtain ⟨h1,h2⟩:=qh u1 v1
   refine ⟨h1,fun he=>?_⟩
   dsimp only; rw [yk]
   rcases h2 he with h | h
   · rw [uP h,jn,yJ (by rw [jF,jB])]
   · rw [vP h,yJ (by rw [jF,jB])]
lemma aw {M:ℕ} {xJ:L0 (ℕ × ℕ)} {xL:L0 (ℕ × ℕ)} {a:W}
   (hM_p:∀ pq∈xJ,M.testBit pq.1=true∧M.testBit pq.2=true)
   (hL_sub:∀ p∈xL,p.1&&&M=p.1)
   (ha:WWF M xJ xL a):
   let m60:=2^xJ.length - 1
   let lo:=m60^^^a.lo
   let hi:=m60^^^a.hi
   WWF M xJ xL ⟨M^^^a.tt,lo,hi,a.hi&&&a.s1,a.s1,a.b,a.a,a.c⟩:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
 · apply X; intro r
   have hsub:=congrArg (fun n=>n.testBit r) ha.sub
   simp only [jy,jf] at hsub ⊢
   revert hsub; cases M.testBit r<;>cases a.tt.testBit r<;>simp
 · rw [ha.hlo,ah (fun pq h=>(hM_p pq h).1)]
 · rw [ha.hhi,af (fun pq h=>(hM_p pq h).2)]
 · rw [ha.hs1]
   apply X; intro r
   simp only [jf]
   cases (2^xJ.length - 1).testBit r<;>cases a.lo.testBit r<;>cases a.hi.testBit r<;>rfl
 · rw [ha.hs1,ha.hlo,ha.hhi]
   apply X; intro r
   simp only [jy,jf,ji,yh,yg]
   by_cases hr:r < xJ.length
   · simp only [hr,↓reduceDIte,decide_true]
     cases a.tt.testBit xJ[r].1<;>cases a.tt.testBit xJ[r].2<;>rfl
   · simp [hr]
 · refine ⟨ha.hb.1,fun l hl=>?_⟩
   obtain ⟨h1,hP⟩:=ha.hb.2 l hl
   refine ⟨h1,fun he=>?_⟩
   have hmem:xL.getD l (0,0)∈xL:=by
     rw [jh,jJ hl]; exact ju hl
   dsimp only; rw [vc (hL_sub _ hmem),hP he,xE]
 · refine ⟨ha.ha.1,fun l hl=>?_⟩
   obtain ⟨h1,hP⟩:=ha.ha.2 l hl
   refine ⟨h1,fun he=>?_⟩
   have hmem:xL.getD l (0,0)∈xL:=by
     rw [jh,jJ hl]; exact ju hl
   dsimp only; rw [vc (hL_sub _ hmem),hP he,Nat.xor_zero]
 · rw [ha.hc,jn]
lemma zr {M:ℕ} {xJ:L0 (ℕ × ℕ)} {xL:L0 (ℕ × ℕ)} {a b:W}
   (ha:WWF M xJ xL a) (hb:WWF M xJ xL b) (yd:B0):
   ∀ l < xL.length,
     let za:=if yd then a.a&&&b.a else a.a|||b.a
     let zb:=if yd then a.b|||b.b else a.b&&&b.b
     let zc:=za|||zb
     xO (a.c&&&b.c) l<=xO zc l:=by
 intro l hl
 have h1:=(ha.ha.2 l hl).1; have h2:=(ha.hb.2 l hl).1
 have h3:=(hb.ha.2 l hl).1; have h4:=(hb.hb.2 l hl).1
 rw [ha.hc,hb.hc]
 cases yd<;>simp only [↓reduceIte,J,yH,vi]
 · exact zO h1 h2 h3 h4
 · exact qz h1 h2 h3 h4
lemma ad (M p q a b z:ℕ) (hz:z∈yl M a b)
   (hd:z.testBit p≠z.testBit q):
   a.testBit p≠a.testBit q∨b.testBit p≠b.testBit q:=by
 simp only [yl,Y,H,N] at hz
 rcases hz.1 with rfl | rfl<;>revert hd<;>
   simp only [jy,jz]<;>
   cases a.testBit p<;>cases a.testBit q<;>cases b.testBit p<;>cases b.testBit q<;>simp
lemma ap (M p q:ℕ) (hp:M.testBit p=true) (hq:M.testBit q=true)
   (a z:ℕ) (hz:z∈yR M a) (hd:z.testBit p≠z.testBit q):
   a.testBit p≠a.testBit q:=by
 simp only [yR,Y,N] at hz
 rcases hz with ⟨rfl,_⟩
 revert hd; simp only [jf,hp,hq]
 cases a.testBit p<;>cases a.testBit q<;>simp
lemma vH (M p q a b z:ℕ) (hz:z∈yl M a b)
   (hd:z.testBit p=true∧z.testBit q=false):
   (a.testBit p=true∧a.testBit q=false)∨(b.testBit p=true∧b.testBit q=false):=by
 simp only [yl,Y,H,N] at hz
 rcases hz.1 with rfl | rfl<;>revert hd<;>
   simp only [jy,jz]<;>
   cases a.testBit p<;>cases a.testBit q<;>cases b.testBit p<;>cases b.testBit q<;>simp
lemma aj (M p q a b z:ℕ) (hz:z∈yl M a b)
   (hd:z.testBit p=false∧z.testBit q=true):
   (a.testBit p=false∧a.testBit q=true)∨(b.testBit p=false∧b.testBit q=true):=by
 simp only [yl,Y,H,N] at hz
 rcases hz.1 with rfl | rfl<;>revert hd<;>
   simp only [jy,jz]<;>
   cases a.testBit p<;>cases a.testBit q<;>cases b.testBit p<;>cases b.testBit q<;>simp
lemma yU {M xK:ℕ} {xJ:L0 (ℕ × ℕ)} {xL:L0 (ℕ × ℕ)}
   (hp:∀ pq∈xJ,M.testBit pq.1=true∧xK.testBit pq.1=true∧
                       M.testBit pq.2=true∧xK.testBit pq.2=false)
   {zs:L0 (B0 × ℕ)} {t:ℕ} {ws:L0 W} (hwf:∀ w∈ws,WWF M xJ xL w)
   (h:xT (yl M) (yR M) xK zs t (ws.map W.tt).toFinset):
   yj true ws=2^xJ.length - 1:=by
 apply X; intro r
 rw [vG,ji]
 by_cases hr:r < xJ.length
 · simp only [hr,decide_true,jQ]
   have hpr:=hp _ (ju hr)
   have hgd:xK.testBit xJ[r].1≠xK.testBit xJ[r].2:=by simp [hpr.2.1,hpr.2.2.2]
   obtain ⟨w0,hw0,hd⟩:=zx (fun w=>w.testBit xJ[r].1≠w.testBit xJ[r].2)
     hgd (ad M xJ[r].1 xJ[r].2) (ap M xJ[r].1 xJ[r].2 hpr.1 hpr.2.2.1) h
   obtain ⟨w,hw,rfl⟩:=jA.mp (jq.mp hw0)
   refine ⟨w,hw,?_⟩
   change w.s1.testBit r=true
   rw [yY (hwf w hw)]; simp [hr,hd]
 · simp only [hr,decide_false]
   cases h1:ws.any (fun w=>(yO true w).testBit r)
   · rfl
   · exfalso; obtain ⟨w,hw,hwr⟩:=jQ.mp h1
     change w.s1.testBit r=true at hwr
     rw [yY (hwf w hw)] at hwr; simp [hr] at hwr
lemma yn {M xK:ℕ} {xJ:L0 (ℕ × ℕ)} {xL:L0 (ℕ × ℕ)}
   (hp:∀ pq∈xJ,M.testBit pq.1=true∧xK.testBit pq.1=true∧
                       M.testBit pq.2=true∧xK.testBit pq.2=false)
   {k t:ℕ} {zs:L0 (B0 × ℕ)} {ws:L0 W} (hnd:(ws.map W.tt).Nodup)
   (hwf:∀ w∈ws,WWF M xJ xL w)
   (h:xT (yl M) (yR M) xK zs t (ws.map W.tt).toFinset)
   (hle:zs.length<=k) (hcond:t=0∨ws.length=k+1):
   yj false ws=2^xJ.length - 1:=by
 apply X; intro r
 rw [vG,ji]
 by_cases hr:r < xJ.length
 · simp only [hr,decide_true,jQ]
   have hpr:=hp _ (ju hr)
   have hgd:xK.testBit xJ[r].1=true∧xK.testBit xJ[r].2=false:=⟨hpr.2.1,hpr.2.2.2⟩
   have hex:∃ w0∈(ws.map W.tt).toFinset,w0.testBit xJ[r].1=true∧w0.testBit xJ[r].2=false:=by
     rcases hcond with rfl | hc
     · exact zR (fun w=>w.testBit xJ[r].1=true∧w.testBit xJ[r].2=false)
         hgd (vH M xJ[r].1 xJ[r].2) h
     · have hcard_le:=yc h
       rw [jb hnd,jm,hc] at hcard_le
       have hzeq:zs.length=k:=by omega
       exact vf (fun w=>w.testBit xJ[r].1=true∧w.testBit xJ[r].2=false)
         hgd (vH M xJ[r].1 xJ[r].2) h (by rw [jb hnd,jm,hc,hzeq])
   obtain ⟨w0,hw0,hd⟩:=hex
   obtain ⟨w,hw,rfl⟩:=jA.mp (jq.mp hw0)
   refine ⟨w,hw,?_⟩
   change w.s0.testBit r=true
   rw [yP (hwf w hw)]; simp [hr,hd.1,hd.2]
 · simp only [hr,decide_false]
   cases h1:ws.any (fun w=>(yO false w).testBit r)
   · rfl
   · exfalso; obtain ⟨w,hw,hwr⟩:=jQ.mp h1
     change w.s0.testBit r=true at hwr
     rw [yP (hwf w hw)] at hwr; simp [hr] at hwr
theorem vJ {M xK:ℕ} {xJ:L0 (ℕ × ℕ)}
   (hp:∀ pq∈xJ,M.testBit pq.1=true∧xK.testBit pq.1=true∧
                       M.testBit pq.2=true∧xK.testBit pq.2=false):
   ∀ (zs:L0 (B0 × ℕ)) (t:ℕ) (s:F0 ℕ),
     xT (yl M) (yR M) xK zs t s->s.card=zs.length->
     ∃ R S:F0 ℕ,R⊆s∧S⊆s∧Disjoint R S∧
       ∀ r (hr:r < xJ.length),
         (∃ w∈R,w.testBit xJ[r].1=true∧w.testBit xJ[r].2=false)∨
         (∃ w∈S,w.testBit xJ[r].1=false∧w.testBit xJ[r].2=true):=by
 intro zs; induction zs with
 | nil=>intro t s h hc; change s={xK} at h; simp [h] at hc
 | cons p zs ih=>
   rcases p with ⟨vh,z⟩
   intro t s htr hc
   cases vh with
   | false=>
     rcases htr with ⟨s',⟨A,xR,⟨a,b,hab,rfl,hz⟩,hout,hs,rfl⟩,htl⟩
     have hzr:z∉xR:=fun hm=>hout (hs ▸ jj _ hm)
     have htcard:=yc htl; rw [O hzr] at htcard
     have hs':s=insert a (insert b xR):=by rw [hs]; ext x; simp
     by_cases hreuse:a∈xR∨b∈xR
     · have hrc:xR.card ≥ zs.length:=by
         rw [hs'] at hc; simp only [ja] at hc
         rcases hreuse with ha' | hb'
         · rw [Finset.insert_comm,jY ha'] at hc
           have:=jG b xR; omega
         · rw [jY hb'] at hc
           have:=jG a xR; omega
       have ht_eq:(insert z xR).card=zs.length+1:=by
         rw [O hzr]; omega
       refine ⟨s,∅,Finset.Subset.refl _,Finset.empty_subset _,Finset.disjoint_empty_right _,fun r hr=>?_⟩
       have hpr:=hp _ (ju hr)
       obtain ⟨w,hw,hd⟩:=vf (fun w=>w.testBit xJ[r].1=true∧w.testBit xJ[r].2=false)
         ⟨hpr.2.1,hpr.2.2.2⟩ (vH M xJ[r].1 xJ[r].2) htl ht_eq
       rcases H.mp hw with rfl | hw'
       · rcases vH M xJ[r].1 xJ[r].2 a b w hz hd with h1 | h2
         · exact V ⟨a,hs' ▸ by simp,h1⟩
         · exact V ⟨b,hs' ▸ by simp,h2⟩
       · exact V ⟨w,hs' ▸ by simp [hw'],hd⟩
     · push Not at hreuse; obtain ⟨ha_nr,hb_nr⟩:=hreuse
       have hsc:s.card=xR.card+2:=by
         rw [hs',O (by simp [hab,ha_nr]),O hb_nr]
       have ht_eq:(insert z xR).card=zs.length:=by
         rw [O hzr]; simp only [ja] at hc; omega
       obtain ⟨R',S',hR',hS',hdisj,hcov⟩:=ih t (insert z xR) htl ht_eq
       have hsubR:R'.erase z⊆xR:=fun u hu=>
         (H.mp (hR' (jo.mp hu).2)).resolve_left (jo.mp hu).1
       have hsubS:S'.erase z⊆xR:=fun u hu=>
         (H.mp (hS' (jo.mp hu).2)).resolve_left (jo.mp hu).1
       by_cases hzR:z∈R'
       · have hzS:z∉S':=Finset.disjoint_left.mp hdisj hzR
         have hSrest:S'⊆xR:=fun u hu=>(H.mp (hS' hu)).resolve_left (fun he=>hzS (he ▸ hu))
         refine ⟨insert a (insert b (R'.erase z)),S',
           hs' ▸ jg a (jg b hsubR),
           hSrest.trans (fun u hu=>hs' ▸ by simp [hu]),?_,fun r hr=>?_⟩
         · rw [Finset.disjoint_left]; intro u hu huS
           rcases H.mp hu with rfl | hu1
           · exact ha_nr (hSrest huS)
           · rcases H.mp hu1 with rfl | hu2
             · exact hb_nr (hSrest huS)
             · exact Finset.disjoint_left.mp hdisj (jo.mp hu2).2 huS
         · rcases hcov r hr with ⟨w,hw,hw0⟩ | ⟨w,hw,hwA⟩
           · by_cases hwz:w=z
             · subst hwz
               rcases vH M xJ[r].1 xJ[r].2 a b w hz hw0 with h1 | h2
               · exact V ⟨a,by simp,h1⟩
               · exact V ⟨b,by simp,h2⟩
             · exact V ⟨w,by simp [hwz,hw],hw0⟩
           · exact G ⟨w,hw,hwA⟩
       · by_cases hzS:z∈S'
         · have hRrest:R'⊆xR:=fun u hu=>(H.mp (hR' hu)).resolve_left (fun he=>hzR (he ▸ hu))
           refine ⟨R',insert a (insert b (S'.erase z)),
             hRrest.trans (fun u hu=>hs' ▸ by simp [hu]),
             hs' ▸ jg a (jg b hsubS),?_,fun r hr=>?_⟩
           · rw [Finset.disjoint_right]; intro u hu huR
             rcases H.mp hu with rfl | hu1
             · exact ha_nr (hRrest huR)
             · rcases H.mp hu1 with rfl | hu2
               · exact hb_nr (hRrest huR)
               · exact Finset.disjoint_right.mp hdisj (jo.mp hu2).2 huR
           · rcases hcov r hr with ⟨w,hw,hw0⟩ | ⟨w,hw,hwA⟩
             · exact V ⟨w,hw,hw0⟩
             · by_cases hwz:w=z
               · subst hwz
                 rcases aj M xJ[r].1 xJ[r].2 a b w hz hwA with h1 | h2
                 · exact G ⟨a,by simp,h1⟩
                 · exact G ⟨b,by simp,h2⟩
               · exact G ⟨w,by simp [hwz,hw],hwA⟩
         · have hRrest:R'⊆xR:=fun u hu=>(H.mp (hR' hu)).resolve_left (fun he=>hzR (he ▸ hu))
           have hSrest:S'⊆xR:=fun u hu=>(H.mp (hS' hu)).resolve_left (fun he=>hzS (he ▸ hu))
           exact ⟨R',S',hRrest.trans (fun u hu=>hs' ▸ by simp [hu]),hSrest.trans (fun u hu=>hs' ▸ by simp [hu]),hdisj,hcov⟩
   | true=>
     rcases htr with ⟨_,s',⟨A,xR,⟨a,rfl,hz⟩,hout,hs,rfl⟩,htl⟩
     have hzr:z∉xR:=fun hm=>hout (hs ▸ jj _ hm)
     have htcard:=yc htl; rw [O hzr] at htcard
     have hs':s=insert a xR:=by rw [hs]; ext x; simp
     have ha_nr:a∉xR:=by
       intro hm; rw [hs',jY hm] at hc; simp only [ja] at hc; omega
     have hsc:s.card=xR.card+1:=by rw [hs',O ha_nr]
     have ht_eq:(insert z xR).card=zs.length+1:=by
       rw [O hzr]; simp only [ja] at hc; omega
     have hzeq:z=M^^^a:=N.mp (Y.mp hz).1
     refine ⟨xR,{a},fun u hu=>hs' ▸ by simp [hu],xy.mpr (hs' ▸ by simp),
       Finset.disjoint_singleton_right.mpr ha_nr,fun r hr=>?_⟩
     have hpr:=hp _ (ju hr)
     obtain ⟨w,hw,hd⟩:=vf (fun w=>w.testBit xJ[r].1=true∧w.testBit xJ[r].2=false)
       ⟨hpr.2.1,hpr.2.2.2⟩ (vH M xJ[r].1 xJ[r].2) htl ht_eq
     rcases H.mp hw with rfl | hw'
     · right; refine ⟨a,jO _,?_⟩
       rw [hzeq,jf,jf,hpr.1,hpr.2.2.1] at hd
       cases ha1:a.testBit xJ[r].1<;>cases ha2:a.testBit xJ[r].2<;>simp_all
     · exact V ⟨w,hw',hd⟩
lemma vR {M:ℕ} {xJ:L0 (ℕ × ℕ)} {xL:L0 (ℕ × ℕ)}
   (xR:L0 W) (hwf:∀ w∈xR,WWF M xJ xL w)
   (R S:F0 ℕ) (r0 sA:ℕ)
   (hR:R⊆(xR.map W.tt).toFinset) (hS:S⊆(xR.map W.tt).toFinset)
   (hcov:∀ r (hr:r < xJ.length),r0.testBit r=true∨sA.testBit r=true∨
     (∃ u∈R,u.testBit xJ[r].1=true∧u.testBit xJ[r].2=false)∨
     (∃ u∈S,u.testBit xJ[r].1=false∧u.testBit xJ[r].2=true))
   (hhi:∀ r,xJ.length<=r->r0.testBit r=false∧sA.testBit r=false):
   F (I (I r0 sA) (yj true xR)) (2^xJ.length - 1)=true:=by
 rw [jv,ye,ye]
 apply X; intro r
 rw [jz,jz,vG,ji]
 by_cases hr:r < xJ.length
 · simp only [hr,decide_true,jE]
   rcases hcov r hr with h1 | h2 | ⟨u,hu,hu1,hu2⟩ | ⟨u,hu,hu1,hu2⟩
   · exact V (V h1)
   · exact V (G h2)
   · right; rw [jQ]
     obtain ⟨w,hw,rfl⟩:=jA.mp (jq.mp (hR hu))
     refine ⟨w,hw,?_⟩
     change w.s1.testBit r=true; rw [yY (hwf w hw)]; simp [hr,hu1,hu2]
   · right; rw [jQ]
     obtain ⟨w,hw,rfl⟩:=jA.mp (jq.mp (hS hu))
     refine ⟨w,hw,?_⟩
     change w.s1.testBit r=true; rw [yY (hwf w hw)]; simp [hr,hu1,hu2]
 · simp only [hr,decide_false]
   have ⟨h1,h2⟩:=hhi r (xx hr)
   have h3:xR.any (fun w=>(yO true w).testBit r)=false:=by
     cases hq:xR.any (fun w=>(yO true w).testBit r)
     · rfl
     · exfalso; obtain ⟨w,hw,hwr⟩:=jQ.mp hq
       change w.s1.testBit r=true at hwr
       rw [yY (hwf w hw)] at hwr; simp [hr] at hwr
   simp [h1,h2,h3]
lemma zg {M:ℕ} {xJ:L0 (ℕ × ℕ)} {xL:L0 (ℕ × ℕ)}:
   ∀ (ws:L0 W),(ws.map W.tt).Nodup->(∀ w∈ws,WWF M xJ xL w)->
   ∀ (R S:F0 ℕ) (r0 sA:ℕ),
     R⊆(ws.map W.tt).toFinset->S⊆(ws.map W.tt).toFinset->Disjoint R S->
     (∀ r (hr:r < xJ.length),r0.testBit r=true∨sA.testBit r=true∨
       (∃ u∈R,u.testBit xJ[r].1=true∧u.testBit xJ[r].2=false)∨
       (∃ u∈S,u.testBit xJ[r].1=false∧u.testBit xJ[r].2=true))->
     (∀ r,xJ.length<=r->r0.testBit r=false∧sA.testBit r=false)->
     vd (2^xJ.length - 1) ws r0 sA=true:=by
 intro ws; induction ws with
 | nil=>
   intro _ _ R S r0 sA hR hS _ hcov hhi
   have hR0:R=∅:=Finset.subset_empty.mp (by simpa using hR)
   have hS0:S=∅:=Finset.subset_empty.mp (by simpa using hS)
   subst hR0 hS0
   change F (I r0 sA) (2^xJ.length - 1)=true
   rw [jv,ye]; apply X; intro r
   rw [jz,ji]
   by_cases hr:r < xJ.length
   · simp only [hr,decide_true,jE]
     rcases hcov r hr with h1 | h2 | ⟨_,hw,_⟩ | ⟨_,hw,_⟩
     · exact V h1
     · exact G h2
     · simp at hw
     · simp at hw
   · simp only [hr,decide_false]
     have ⟨h1,h2⟩:=hhi r (xx hr); simp [h1,h2]
 | cons w xR ih=>
   intro hnd hwf R S r0 sA hR hS hdisj hcov hhi
   have hnd':w.tt∉xR.map W.tt∧(xR.map W.tt).Nodup:=jd.mp hnd
   have hwf_w:=hwf w (by simp)
   have hwf_r:∀ x∈xR,WWF M xJ xL x:=fun x hx=>hwf x (jK _ hx)
   change (stT (U w.hi w.s1) (fun wA=>stT (yj true xR) (fun suf=>
     fun r0 sA=>Z (st (I r0 w.s0) (fun r1=>st (I sA wA) (fun s1=>
       Z (Z (orB
         (Z false (vd (2^xJ.length - 1) xR r1 sA) (F (I (I r1 sA) suf) (2^xJ.length - 1)))
         (Z false (vd (2^xJ.length - 1) xR r0 s1) (F (I (I r0 s1) suf) (2^xJ.length - 1))))
         (Z false (vd (2^xJ.length - 1) xR r1 sA) (F (I (I r1 sA) suf) (2^xJ.length - 1)))
         (F s1 sA))
         (Z false (vd (2^xJ.length - 1) xR r0 s1) (F (I (I r0 s1) suf) (2^xJ.length - 1)))
         (F r1 r0))))
       true (F (I r0 sA) (2^xJ.length - 1))))) r0 sA=true
   simp only [aK,zz,zG]
   by_cases hdone:F (I r0 sA) (2^xJ.length - 1)=true
   · simp only [hdone,↓reduceIte]
   · simp only [hdone,J,↓reduceIte]
     have hsub_er:∀ (A:F0 ℕ),A⊆((w::xR).map W.tt).toFinset->A.erase w.tt⊆(xR.map W.tt).toFinset:=by
       intro A hA u hu
       have hu':=jo.mp hu
       have hm:=jq.mp (hA hu'.2)
       exact jq.mpr ((je.mp hm).resolve_left hu'.1)
     have hhi_r1:∀ r,xJ.length<=r->(I r0 w.s0).testBit r=false∧sA.testBit r=false:=by
       intro r hr; have ⟨h1,h2⟩:=hhi r hr
       have hlt:¬ r < xJ.length:=by omega
       rw [ye,jz,yP hwf_w]; simp [h1,h2,hlt]
     have hhi_s1:∀ r,xJ.length<=r->r0.testBit r=false∧(I sA (U w.hi w.s1)).testBit r=false:=by
       intro r hr; have ⟨h1,h2⟩:=hhi r hr
       have hlt:¬ r < xJ.length:=by omega
       rw [ye,jz,yG,vz hwf_w]; simp [h1,h2,hlt]
     have hcov_R:w.tt∉S->∀ r (hr:r < xJ.length),(I r0 w.s0).testBit r=true∨sA.testBit r=true∨
         (∃ u∈R.erase w.tt,u.testBit xJ[r].1=true∧u.testBit xJ[r].2=false)∨
         (∃ u∈S,u.testBit xJ[r].1=false∧u.testBit xJ[r].2=true):=by
       intro hwS r hr
       rcases hcov r hr with h1 | h2 | ⟨u,hu,hu1,hu2⟩ | ⟨u,hu,hu1,hu2⟩
       · left; rw [ye,jz,h1]; rfl
       · right; left; exact h2
       · by_cases huw:u=w.tt
         · subst huw; left; rw [ye,jz,yP hwf_w]; simp [hr,hu1,hu2]
         · right; right; left; exact ⟨u,jo.mpr ⟨huw,hu⟩,hu1,hu2⟩
       · right; right; right; exact ⟨u,hu,hu1,hu2⟩
     have hcov_S:w.tt∉R->∀ r (hr:r < xJ.length),r0.testBit r=true∨(I sA (U w.hi w.s1)).testBit r=true∨
         (∃ u∈R,u.testBit xJ[r].1=true∧u.testBit xJ[r].2=false)∨
         (∃ u∈S.erase w.tt,u.testBit xJ[r].1=false∧u.testBit xJ[r].2=true):=by
       intro hwR r hr
       rcases hcov r hr with h1 | h2 | ⟨u,hu,hu1,hu2⟩ | ⟨u,hu,hu1,hu2⟩
       · left; exact h1
       · right; left; rw [ye,jz,h2]; rfl
       · right; right; left; exact ⟨u,hu,hu1,hu2⟩
       · by_cases huw:u=w.tt
         · subst huw; right; left; rw [ye,jz,yG,vz hwf_w]; simp [hr,hu1,hu2]
         · right; right; right; exact ⟨u,jo.mpr ⟨huw,hu⟩,hu1,hu2⟩
     by_cases hr1:F (I r0 w.s0) r0=true
     · simp only [hr1,↓reduceIte]
       have heq_r:I r0 w.s0=r0:=jv.mp hr1
       have hcov':∀ r (hr:r < xJ.length),r0.testBit r=true∨(I sA (U w.hi w.s1)).testBit r=true∨
           (∃ u∈R.erase w.tt,u.testBit xJ[r].1=true∧u.testBit xJ[r].2=false)∨
           (∃ u∈S.erase w.tt,u.testBit xJ[r].1=false∧u.testBit xJ[r].2=true):=by
         intro r hr
         rcases hcov r hr with h1 | h2 | ⟨u,hu,hu1,hu2⟩ | ⟨u,hu,hu1,hu2⟩
         · left; exact h1
         · right; left; rw [ye,jz,h2]; rfl
         · by_cases huw:u=w.tt
           · subst huw; left; rw [← heq_r,ye,jz,yP hwf_w]; simp [hr,hu1,hu2]
           · right; right; left; exact ⟨u,jo.mpr ⟨huw,hu⟩,hu1,hu2⟩
         · by_cases huw:u=w.tt
           · subst huw; right; left; rw [ye,jz,yG,vz hwf_w]; simp [hr,hu1,hu2]
           · right; right; right; exact ⟨u,jo.mpr ⟨huw,hu⟩,hu1,hu2⟩
       have hsuf:=vR xR hwf_r (R.erase w.tt) (S.erase w.tt) r0 (I sA (U w.hi w.s1))
         (hsub_er R hR) (hsub_er S hS) hcov' hhi_s1
       simp only [hsuf,↓reduceIte]
       exact ih hnd'.2 hwf_r (R.erase w.tt) (S.erase w.tt) r0 (I sA (U w.hi w.s1))
         (hsub_er R hR) (hsub_er S hS) (hdisj.mono (jZ _ _) (jZ _ _)) hcov' hhi_s1
     · simp only [hr1,J,↓reduceIte]
       by_cases hs1:F (I sA (U w.hi w.s1)) sA=true
       · simp only [hs1,↓reduceIte]
         have heq_s:I sA (U w.hi w.s1)=sA:=jv.mp hs1
         have hcov':∀ r (hr:r < xJ.length),(I r0 w.s0).testBit r=true∨sA.testBit r=true∨
             (∃ u∈R.erase w.tt,u.testBit xJ[r].1=true∧u.testBit xJ[r].2=false)∨
             (∃ u∈S.erase w.tt,u.testBit xJ[r].1=false∧u.testBit xJ[r].2=true):=by
           intro r hr
           rcases hcov r hr with h1 | h2 | ⟨u,hu,hu1,hu2⟩ | ⟨u,hu,hu1,hu2⟩
           · left; rw [ye,jz,h1]; rfl
           · right; left; exact h2
           · by_cases huw:u=w.tt
             · subst huw; left; rw [ye,jz,yP hwf_w]; simp [hr,hu1,hu2]
             · right; right; left; exact ⟨u,jo.mpr ⟨huw,hu⟩,hu1,hu2⟩
           · by_cases huw:u=w.tt
             · subst huw; right; left; rw [← heq_s,ye,jz,yG,vz hwf_w]; simp [hr,hu1,hu2]
             · right; right; right; exact ⟨u,jo.mpr ⟨huw,hu⟩,hu1,hu2⟩
         have hsuf:=vR xR hwf_r (R.erase w.tt) (S.erase w.tt) (I r0 w.s0) sA
           (hsub_er R hR) (hsub_er S hS) hcov' hhi_r1
         simp only [hsuf,↓reduceIte]
         exact ih hnd'.2 hwf_r (R.erase w.tt) (S.erase w.tt) (I r0 w.s0) sA
           (hsub_er R hR) (hsub_er S hS) (hdisj.mono (jZ _ _) (jZ _ _)) hcov' hhi_r1
       · simp only [hs1,J,↓reduceIte,vy,jE]
         by_cases hwS:w.tt∈S
         · right
           have hwR:w.tt∉R:=Finset.disjoint_right.mp hdisj hwS
           have hRrest:R⊆(xR.map W.tt).toFinset:=fun u hu=>
             jq.mpr ((je.mp (jq.mp (hR hu))).resolve_left (fun he=>hwR (he ▸ hu)))
           have hsuf:=vR xR hwf_r R (S.erase w.tt) r0 (I sA (U w.hi w.s1)) hRrest (hsub_er S hS) (hcov_S hwR) hhi_s1
           simp only [hsuf,↓reduceIte]
           exact ih hnd'.2 hwf_r R (S.erase w.tt) r0 (I sA (U w.hi w.s1))
             hRrest (hsub_er S hS) (hdisj.mono_right (jZ _ _)) (hcov_S hwR) hhi_s1
         · left
           have hSrest:S⊆(xR.map W.tt).toFinset:=fun u hu=>
             jq.mpr ((je.mp (jq.mp (hS hu))).resolve_left (fun he=>hwS (he ▸ hu)))
           have hsuf:=vR xR hwf_r (R.erase w.tt) S (I r0 w.s0) sA (hsub_er R hR) hSrest (hcov_R hwS) hhi_r1
           simp only [hsuf,↓reduceIte]
           exact ih hnd'.2 hwf_r (R.erase w.tt) S (I r0 w.s0) sA
             (hsub_er R hR) hSrest (hdisj.mono_left (jZ _ _)) (hcov_R hwS) hhi_r1
lemma vq {M xK:ℕ} {xJ:L0 (ℕ × ℕ)} {xL:L0 (ℕ × ℕ)}
   (hp:∀ pq∈xJ,M.testBit pq.1=true∧xK.testBit pq.1=true∧
                       M.testBit pq.2=true∧xK.testBit pq.2=false)
   {k t:ℕ} {zs:L0 (B0 × ℕ)} {ws:L0 W} (hnd:(ws.map W.tt).Nodup)
   (hwf:∀ w∈ws,WWF M xJ xL w)
   (h:xT (yl M) (yR M) xK zs t (ws.map W.tt).toFinset)
   (hle:zs.length<=k) (hc:ws.length=k):
   vI (2^xJ.length - 1) ws=true:=by
 unfold vI; rw [zG]
 by_cases h0:F (yj false ws) (2^xJ.length - 1)=true
 · simp only [h0,↓reduceIte]
 · simp only [h0,J,↓reduceIte]
   have hcard_le:=yc h
   rw [jb hnd,jm,hc] at hcard_le
   by_cases htight:zs.length+1=k
   · exfalso
     have hcut0:=yn hp hnd hwf h (Nat.le_refl _) (G (by omega))
     simp [hcut0] at h0
   · have hzeq:zs.length=k:=by omega
     obtain ⟨R,S,hR,hS,hdisj,hcov⟩:=
       vJ hp zs t (ws.map W.tt).toFinset h (by rw [jb hnd,jm,hc,hzeq])
     exact zg ws hnd hwf R S 0 0 hR hS hdisj
       (fun r hr=>G (G (hcov r hr))) (fun _ _=>⟨by simp,by simp⟩)
lemma yS {ws:L0 W} {x:ℕ} (hnd:(ws.map W.tt).Nodup)
   (h:(ws.map W.tt).toFinset={x}):∃ a,ws=[a]∧a.tt=x:=by
 have hlen:ws.length=1:=by rw [← jm W.tt,← jb hnd,h,jk]
 match ws,hlen,h with
 | [a],_,h=>
   have ha:a.tt∈({x}:F0 ℕ):=h ▸ by simp
   exact ⟨a,rfl,N.mp ha⟩
lemma zZ {α:Type} {ws:L0 α} {a b:α} (ha:a∈ws) (hb:b∈ws) (hab:a≠b):
   ∃ l0 l1 xY,
     ws=l0++(a::(l1++(b::xY)))∨ws=l0++(b::(l1++(a::xY))):=by
 induction ws with
 | nil=>simp at ha
 | cons x xs ih=>
   rcases je.mp ha with rfl | ha'
   · have hb':b∈xs:=(je.mp hb).resolve_left (Ne.symm hab)
     obtain ⟨l1,xY,hxs⟩:=List.append_of_mem hb'
     exact ⟨[],l1,xY,V (by simp [hxs])⟩
   · rcases je.mp hb with rfl | hb'
     · obtain ⟨l1,xY,hxs⟩:=List.append_of_mem ha'
       exact ⟨[],l1,xY,G (by simp [hxs])⟩
     · obtain ⟨l0,l1,xY,h | h⟩:=ih ha' hb'
       · exact ⟨x::l0,l1,xY,V (by simp [h])⟩
       · exact ⟨x::l0,l1,xY,G (by simp [h])⟩
lemma vL {M xK:ℕ} {nt:B0} {t:ℕ} {zs:L0 (B0 × ℕ)} {ws:L0 W}
   (hnd:(ws.map W.tt).Nodup) (hnt:nt=false->t=0)
   (h:xT (yl M) (yR M) xK zs t (ws.map W.tt).toFinset) (hle:zs.length<=1):
   vb nt xK (M^^^xK) ws=true:=by
 cases zs with
 | nil=>
   obtain ⟨a,rfl,ha⟩:=yS hnd h
   simp [vb,vy,ha]
 | cons p zs=>
   rcases p with ⟨vh,z⟩
   have hz0:zs=[]:=jX (by simp only [ja] at hle; omega)
   subst hz0
   cases vh with
   | false=>
     rcases h with ⟨s',⟨A,xR,⟨a,b,hab,rfl,hz⟩,hout,hs,rfl⟩,htl⟩
     change insert z xR={xK} at htl
     have hzr:z∉xR:=fun hm=>hout (hs ▸ jj _ hm)
     have hr0:xR=∅:=by
       have hc:=congrArg Finset.card htl
       rw [O hzr,jk] at hc
       exact Finset.card_eq_zero.mp (by omega)
     subst hr0
     have hzg:z=xK:=Finset.singleton_injective (by simpa using htl)
     subst hzg
     have hs':(ws.map W.tt).toFinset={a,b}:=by simpa using hs
     have hlen:ws.length=2:=by
       rw [← jm W.tt,← jb hnd,hs',Finset.card_pair hab]
     match ws,hlen,hs' with
     | [x,y],_,hs'=>
       have hxy_fs:({x.tt,y.tt}:F0 ℕ)={a,b}:=by simpa using hs'
       have hxy:(x.tt=a∧y.tt=b)∨(x.tt=b∧y.tt=a):=by
         have hx:x.tt∈({a,b}:F0 ℕ):=hxy_fs ▸ by simp
         have hy:y.tt∈({a,b}:F0 ℕ):=hxy_fs ▸ by simp
         simp only [H,N] at hx hy
         have hne:x.tt≠y.tt:=by simpa using (jd.mp hnd).1
         rcases hx with h1 | h1<;>rcases hy with h2 | h2<;>
           first | exact absurd (h1.trans h2.symm) hne | exact V ⟨h1,h2⟩ | exact G ⟨h1,h2⟩
       simp only [yl,Y,H,N] at hz
       rcases hxy with ⟨h1,h2⟩ | ⟨h1,h2⟩
       · rcases hz.1 with he | he<;>simp [vb,vy,h1,h2,← he]
       · rcases hz.1 with he | he
         · simp only [vb,vy,jE,jv,yG]; left; rw [h1,h2,jr,← he]
         · simp only [vb,vy,jE,jv,ye]; right; rw [h1,h2,jn,← he]
   | true=>
     rcases h with ⟨ht,s',⟨A,xR,⟨a,rfl,hz⟩,hout,hs,rfl⟩,htl⟩
     have hnt_t:nt=true:=by cases nt; exact absurd (hnt rfl) (by omega); rfl
     subst hnt_t
     change insert z xR={xK} at htl
     have hzr:z∉xR:=fun hm=>hout (hs ▸ jj _ hm)
     have hr0:xR=∅:=by
       have hc:=congrArg Finset.card htl
       rw [O hzr,jk] at hc
       exact Finset.card_eq_zero.mp (by omega)
     subst hr0
     have hzg:z=xK:=Finset.singleton_injective (by simpa using htl)
     subst hzg
     have hs':(ws.map W.tt).toFinset={a}:=by simpa using hs
     obtain ⟨x,rfl,hx⟩:=yS hnd hs'
     simp only [yR,Y,N] at hz
     have hae:a=M^^^z:=by
       have:=congrArg (M^^^·) hz.1; simpa [← xo] using this.symm
     simp [vb,vy,hx,hae]
lemma zW {M xK:ℕ} {nt:B0} {t:ℕ} {zs:L0 (B0 × ℕ)} {ws:L0 W}
   (hnd:(ws.map W.tt).Nodup) (hsub:∀ w∈ws,w.tt&&&M=w.tt) (ht0:xK≠0) (ht1:xK≠M)
   (hnt:nt=false->t=0)
   (h:xT (yl M) (yR M) xK zs t (ws.map W.tt).toFinset) (hle:zs.length<=2):
   vm nt M xK (M^^^xK) ws=true:=by
 have hcomp_and_or:∀ a:ℕ,a&&&M=a->(M^^^a)&&&a=0∧(M^^^a)|||a=M:=by
   intro a ha; constructor
   · apply X; intro r
     have hr:=congrArg (fun n=>n.testBit r) ha
     simp only [jy,jf,Nat.zero_testBit] at hr ⊢
     revert hr; cases M.testBit r<;>cases a.testBit r<;>simp
   · apply X; intro r
     have hr:=congrArg (fun n=>n.testBit r) ha
     simp only [jy,jz,jf] at hr ⊢
     revert hr; cases M.testBit r<;>cases a.testBit r<;>simp
 by_cases h1:zs.length<=1
 · have hr1:=vL hnd hnt h h1
   cases ws with
   | nil=>simp [vb] at hr1
   | cons a t=>
     cases t with
     | nil=>simpa [vm,vb] using hr1
     | cons b t2=>
       cases t2 with
       | nil=>
         simp only [vb,vy,jE,jv] at hr1
         simp only [vm,zz,vy,jE,jv]
         rcases hr1 with h | h
         · right; right; left; exact h
         · right; right; right; left; exact h
       | cons _ _=>simp [vb] at hr1
 · have hlen2:zs.length=2:=by omega
   have hcard_ws:=yc h
   rw [jb hnd,jm,hlen2] at hcard_ws
   match zs,hlen2 with
   | [(u1,z1),(u2,z2)],_=>
     have hdecomp:(u1=true->1<=t)∧(u2=true->1<=t - u1.toNat)∧
         ∃ s1 s2,yB (yl M) (yR M) (ws.map W.tt).toFinset u1 z1 s1∧
           yB (yl M) (yR M) s1 u2 z2 s2∧s2={xK}:=by
       cases u1<;>cases u2
       · rcases h with ⟨s1,hs1,s2,hs2,htl⟩; exact ⟨(fun h=>by
       cases h),(fun h=>by cases h),s1,s2,hs1,hs2,htl⟩
       · rcases h with ⟨s1,hs1,ht2,s2,hs2,htl⟩; exact ⟨(fun h=>by
       cases h),(fun _=>ht2),s1,s2,hs1,hs2,htl⟩
       · rcases h with ⟨ht1,s1,hs1,s2,hs2,htl⟩; exact ⟨(fun _=>ht1),(fun h=>by
       cases h),s1,s2,hs1,hs2,htl⟩
       · rcases h with ⟨ht1,s1,hs1,ht2,s2,hs2,htl⟩; exact ⟨(fun _=>ht1),(fun _=>ht2),s1,s2,hs1,hs2,htl⟩
     obtain ⟨hu1_t,hu2_t,s1,s2,⟨A1,rest1,hok1,hout1,hs0,rfl⟩,⟨A2,rest2,hok2,hout2,hs1,rfl⟩,htl⟩:=hdecomp
     have hzr2:z2∉rest2:=fun hm=>hout2 (hs1 ▸ jj _ hm)
     have hr20:rest2=∅:=by
       have hc:=congrArg Finset.card htl
       rw [O hzr2,jk] at hc
       exact Finset.card_eq_zero.mp (by omega)
     subst hr20
     have hz2g:z2=xK:=Finset.singleton_injective (by simpa using htl)
     subst z2
     have hs1':insert z1 rest1=A2:=by simpa using hs1
     have hzr1:z1∉rest1:=fun hm=>hout1 (hs0 ▸ jj _ hm)
     have hws_ne:ws≠[]:=by
       intro he; subst he; simp only [List.map_nil,List.toFinset_nil] at hs0
       cases u1
       · rcases hok1 with ⟨a,_,_,rfl,_⟩
         exact absurd (hs0 ▸ jx _ (by simp):a∈(∅:F0 ℕ)) (Finset.notMem_empty a)
       · rcases hok1 with ⟨a,rfl,_⟩
         exact absurd (hs0 ▸ jx _ (by simp):a∈(∅:F0 ℕ)) (Finset.notMem_empty a)
     match ws,hcard_ws,hws_ne with
     | [x],_,_=>
       have hxfs:({x.tt}:F0 ℕ)=A1 ∪ rest1:=by simpa using hs0
       cases u1
       · exfalso
         rcases hok1 with ⟨a,b,hab,rfl,_⟩
         have ha:a∈({x.tt}:F0 ℕ):=hxfs ▸ jx _ (by simp)
         have hb:b∈({x.tt}:F0 ℕ):=hxfs ▸ jx _ (by simp)
         simp only [N] at ha hb; exact hab (ha.trans hb.symm)
       · rcases hok1 with ⟨a,rfl,hz1⟩
         have hxa:x.tt=a:=(N.mp (hxfs ▸ jx _ (by simp))).symm
         have hz1_eq:z1=M^^^a:=N.mp (Y.mp hz1).1
         have hr1_sub:rest1⊆{a}:=by
           intro u hu; have:u∈({x.tt}:F0 ℕ):=hxfs ▸ jj _ hu
           simpa [hxa] using this
         cases u2
         · exfalso
           rcases hok2 with ⟨u,v,huv,rfl,hz2⟩
           have hsub2:({u,v}:F0 ℕ)⊆{z1,a}:=hs1' ▸ jg z1 hr1_sub
           have hu:u=z1∨u=a:=by simpa using hsub2 (by simp)
           have hv:v=z1∨v=a:=by simpa using hsub2 (by simp)
           have huv_pair:(u=z1∧v=a)∨(u=a∧v=z1):=by
             rcases hu with rfl | rfl<;>rcases hv with rfl | rfl<;>
               first | exact absurd rfl huv | exact V ⟨rfl,rfl⟩ | exact G ⟨rfl,rfl⟩
           have hza:=hcomp_and_or a (hxa ▸ hsub x (by simp))
           simp only [yl,Y,H,N] at hz2
           rcases huv_pair with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
           · rcases hz2.1 with h | h
             · exact ht0 (h.trans (hz1_eq ▸ hza.1))
             · exact ht1 (h.trans (hz1_eq ▸ hza.2))
           · rcases hz2.1 with h | h
             · exact ht0 (h.trans (jr _ _ ▸ hz1_eq ▸ hza.1))
             · exact ht1 (h.trans (jn _ _ ▸ hz1_eq ▸ hza.2))
         · rcases hok2 with ⟨u,rfl,hz2⟩
           have hu_eq:z1=u:=N.mp (hs1' ▸ jl z1 rest1)
           have hz2_eq:xK=M^^^z1:=by
             have:=N.mp (Y.mp hz2).1
             rwa [← hu_eq] at this
           have hxt:x.tt=xK:=by rw [hz2_eq,hz1_eq,← xo,xE,Nat.zero_xor,hxa]
           simp [vm,vy,hxt]
     | [x,y],_,_=>
       have hndxy:x.tt≠y.tt:=by simpa using (jd.mp hnd).1
       have hxyfs:({x.tt,y.tt}:F0 ℕ)=A1 ∪ rest1:=by simpa using hs0
       have hmem_xy:∀ u,u∈A1 ∪ rest1->u=x.tt∨u=y.tt:=fun u hu=>by
         rw [← hxyfs] at hu; simpa only [H,N] using hu
       cases u1
       · rcases hok1 with ⟨a,b,hab,rfl,hz1⟩
         have hab_xy:(a=x.tt∧b=y.tt)∨(a=y.tt∧b=x.tt):=by
           have ha:=hmem_xy a (jx _ (by simp))
           have hb:=hmem_xy b (jx _ (by simp))
           rcases ha with rfl | rfl<;>rcases hb with rfl | rfl<;>
             first | exact absurd rfl hab | exact V ⟨rfl,rfl⟩ | exact G ⟨rfl,rfl⟩
         have hz1_op:z1=x.tt&&&y.tt∨z1=x.tt|||y.tt:=by
           simp only [yl,Y,H,N] at hz1
           rcases hab_xy with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
           · exact hz1.1
           · rcases hz1.1 with h | h
             · left; rw [h,jr]
             · right; rw [h,jn]
         cases u2
         · rcases hok2 with ⟨u,v,huv,rfl,hz2⟩
           simp only [vm,zz,vy,jE,jv,yG,ye]
           have hz1_uv:z1=u∨z1=v:=by
             have:z1∈({u,v}:F0 ℕ):=hs1' ▸ jl _ _
             simpa using this
           have hother:∃ w,(w=x.tt∨w=y.tt)∧((u=z1∧v=w)∨(u=w∧v=z1)):=by
             rcases hz1_uv with rfl | rfl
             · have hv:v∈rest1:=(H.mp (hs1'.symm ▸ (by simp:v∈({z1,v}:F0 ℕ)))).resolve_left huv.symm
               exact ⟨v,hmem_xy v (jj _ hv),V ⟨rfl,rfl⟩⟩
             · have hu:u∈rest1:=(H.mp (hs1'.symm ▸ (by simp:u∈({u,z1}:F0 ℕ)))).resolve_left huv
               exact ⟨u,hmem_xy u (jj _ hu),G ⟨rfl,rfl⟩⟩
           obtain ⟨w,hw,hpair⟩:=hother
           simp only [yl,Y,H,N] at hz2
           have htz:xK=z1&&&w∨xK=z1|||w:=by
             rcases hpair with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
             · exact hz2.1
             · rcases hz2.1 with h | h
               · left; rw [h,jr]
               · right; rw [h,jn]
           have habsorb:∀ p q:ℕ,(p&&&q)&&&p=p&&&q∧(p&&&q)|||p=p∧
               (p|||q)&&&p=p∧(p|||q)|||p=p|||q:=fun p q=>by
             refine ⟨?_,?_,?_,?_⟩<;>(apply X; intro r; simp only [jy,jz]; cases p.testBit r<;>cases q.testBit r<;>rfl)
           rcases hz1_op with rfl | rfl<;>rcases hw with rfl | rfl<;>rcases htz with h | h
           · right; right; left; rw [h,(habsorb x.tt y.tt).1]
           · left; rw [h,(habsorb x.tt y.tt).2.1]
           · right; right; left; rw [h,jr x.tt y.tt,(habsorb y.tt x.tt).1,jr]
           · right; left; rw [h,jr x.tt y.tt,(habsorb y.tt x.tt).2.1]
           · left; rw [h,(habsorb x.tt y.tt).2.2.1]
           · right; right; right; left; rw [h,(habsorb x.tt y.tt).2.2.2]
           · right; left; rw [h,jn x.tt y.tt,(habsorb y.tt x.tt).2.2.1]
           · right; right; right; left; rw [h,jn x.tt y.tt,(habsorb y.tt x.tt).2.2.2,jn]
         · rcases hok2 with ⟨u,rfl,hz2⟩
           have hnt_t:nt=true:=by
             cases nt
             · have:=hu2_t rfl; have:=hnt rfl; simp at*; omega
             · rfl
           subst hnt_t
           simp only [vm,zz,vy,jE,jv,yG,ye,zE]
           have hu_eq:z1=u:=N.mp (hs1' ▸ jl z1 rest1)
           have hz2_eq:z1=M^^^xK:=by
             have h1:=N.mp (Y.mp hz2).1
             rw [← hu_eq] at h1
             have:=congrArg (M^^^·) h1; simpa [← xo] using this.symm
           rcases hz1_op with he | he
           · right; right; right; right; left; exact he.symm.trans hz2_eq
           · right; right; right; right; right; left; exact he.symm.trans hz2_eq
       · rcases hok1 with ⟨a,rfl,hz1⟩
         have hnt_t:nt=true:=by
           cases nt
           · have:=hu1_t rfl; have:=hnt rfl; omega
           · rfl
         subst hnt_t
         simp only [vm,zz,vy,jE,jv,yG,ye,zE]
         have ha_xy:a=x.tt∨a=y.tt:=hmem_xy a (jx _ (by simp))
         have hz1_eq:z1=M^^^a:=N.mp (Y.mp hz1).1
         cases u2
         · rcases hok2 with ⟨u,v,huv,rfl,hz2⟩
           have hz1_uv:z1=u∨z1=v:=by
             have:z1∈({u,v}:F0 ℕ):=hs1' ▸ jl _ _
             simpa using this
           have hother:∃ w,(w=x.tt∨w=y.tt)∧((u=z1∧v=w)∨(u=w∧v=z1)):=by
             rcases hz1_uv with rfl | rfl
             · have hv:v∈rest1:=(H.mp (hs1'.symm ▸ (by simp:v∈({z1,v}:F0 ℕ)))).resolve_left huv.symm
               exact ⟨v,hmem_xy v (jj _ hv),V ⟨rfl,rfl⟩⟩
             · have hu:u∈rest1:=(H.mp (hs1'.symm ▸ (by simp:u∈({u,z1}:F0 ℕ)))).resolve_left huv
               exact ⟨u,hmem_xy u (jj _ hu),G ⟨rfl,rfl⟩⟩
           obtain ⟨w,hw,hpair⟩:=hother
           simp only [yl,Y,H,N] at hz2
           have htz:xK=z1&&&w∨xK=z1|||w:=by
             rcases hpair with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
             · exact hz2.1
             · rcases hz2.1 with h | h
               · left; rw [h,jr]
               · right; rw [h,jn]
           rcases ha_xy with rfl | rfl<;>rcases hw with rfl | rfl
           · exfalso
             have hza:=hcomp_and_or x.tt (hsub x (by simp))
             rcases htz with h | h
             · exact ht0 (h.trans (hz1_eq ▸ hza.1))
             · exact ht1 (h.trans (hz1_eq ▸ hza.2))
           · rcases htz with h | h
             · right; right; right; right; right; right; left; exact (hz1_eq ▸ h).symm
             · right; right; right; right; right; right; right; left; exact (hz1_eq ▸ h).symm
           · rcases htz with h | h
             · right; right; right; right; right; right; right; right; left; rw [jr]; exact (hz1_eq ▸ h).symm
             · right; right; right; right; right; right; right; right; right; rw [jn]; exact (hz1_eq ▸ h).symm
           · exfalso
             have hza:=hcomp_and_or y.tt (hsub y (by simp))
             rcases htz with h | h
             · exact ht0 (h.trans (hz1_eq ▸ hza.1))
             · exact ht1 (h.trans (hz1_eq ▸ hza.2))
         · rcases hok2 with ⟨u,rfl,hz2⟩
           have hu_eq:z1=u:=N.mp (hs1' ▸ jl z1 rest1)
           have hz2_eq:xK=M^^^z1:=by
             have h1:=N.mp (Y.mp hz2).1
             rwa [← hu_eq] at h1
           have hat:a=xK:=by rw [hz2_eq,hz1_eq,← xo,xE,Nat.zero_xor]
           rcases ha_xy with rfl | rfl
           · left; exact hat
           · right; left; exact hat
     | [x,y,w],_,_=>
       have hnd3:x.tt≠y.tt∧x.tt≠w.tt∧y.tt≠w.tt:=by
         have h1:=jd.mp hnd
         have h2:=jd.mp h1.2
         exact ⟨fun he=>h1.1 (by simp [he]),fun he=>h1.1 (by simp [he]),fun he=>h2.1 (by simp [he])⟩
       have h3fs:({x.tt,y.tt,w.tt}:F0 ℕ)=A1 ∪ rest1:=by simpa using hs0
       have hcard3:(A1 ∪ rest1).card=3:=by
         rw [← h3fs,O (by simp [hnd3.1,hnd3.2.1]),
             O (by simp [hnd3.2.2]),jk]
       cases u1
       · rcases hok1 with ⟨a,b,hab,rfl,hz1⟩
         cases u2
         · rcases hok2 with ⟨u,v,huv,rfl,hz2⟩
           have hrcard:rest1.card=1:=by
             have hc2:(insert z1 rest1).card=2:=by rw [hs1',Finset.card_pair huv]
             rw [O hzr1] at hc2; omega
           obtain ⟨c,hc_eq⟩:=Finset.card_eq_one.mp hrcard
           subst hc_eq
           have huv_pair:(u=z1∧v=c)∨(u=c∧v=z1):=by
             have h1:u∈({z1,c}:F0 ℕ):=hs1' ▸ by simp
             have h2:v∈({z1,c}:F0 ℕ):=hs1' ▸ by simp
             simp only [H,N] at h1 h2
             rcases h1 with rfl | rfl<;>rcases h2 with rfl | rfl<;>
               first | exact absurd rfl huv | exact V ⟨rfl,rfl⟩ | exact G ⟨rfl,rfl⟩
           have habc:({a,b,c}:F0 ℕ)={x.tt,y.tt,w.tt}:=by
             rw [h3fs]; ext q; simp only [xj,H,N,or_assoc]
           have ha_nc:a≠c:=by
             intro he; subst he
             have:({a,b}:F0 ℕ) ∪ {a}={a,b}:=by ext q; simp
             rw [this] at hcard3; have:=jG a {b}; simp at this; omega
           have hb_nc:b≠c:=by
             intro he; subst he
             have:({a,b}:F0 ℕ) ∪ {b}={a,b}:=by ext q; simp
             rw [this] at hcard3; have:=jG a {b}; simp at this; omega
           have hperm3:(c=w.tt∧((a=x.tt∧b=y.tt)∨(a=y.tt∧b=x.tt)))∨
                         (c=y.tt∧((a=x.tt∧b=w.tt)∨(a=w.tt∧b=x.tt)))∨
                         (c=x.tt∧((a=y.tt∧b=w.tt)∨(a=w.tt∧b=y.tt))):=by
             have ha:a∈({x.tt,y.tt,w.tt}:F0 ℕ):=habc ▸ by simp
             have hb:b∈({x.tt,y.tt,w.tt}:F0 ℕ):=habc ▸ by simp
             have hc':c∈({x.tt,y.tt,w.tt}:F0 ℕ):=habc ▸ by simp
             simp only [H,N] at ha hb hc'
             rcases hc' with rfl | rfl | rfl<;>rcases ha with rfl | rfl | rfl<;>rcases hb with rfl | rfl | rfl<;>
               first
               | exact absurd rfl hab
               | exact absurd rfl ha_nc
               | exact absurd rfl hb_nc
               | exact V ⟨rfl,V ⟨rfl,rfl⟩⟩
               | exact V ⟨rfl,G ⟨rfl,rfl⟩⟩
               | exact G (V ⟨rfl,V ⟨rfl,rfl⟩⟩)
               | exact G (V ⟨rfl,G ⟨rfl,rfl⟩⟩)
               | exact G (G ⟨rfl,V ⟨rfl,rfl⟩⟩)
               | exact G (G ⟨rfl,G ⟨rfl,rfl⟩⟩)
           simp only [yl,Y,H,N] at hz1 hz2
           have htz:xK=z1&&&c∨xK=z1|||c:=by
             rcases huv_pair with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
             · exact hz2.1
             · rcases hz2.1 with h | h
               · left; rw [h,jr]
               · right; rw [h,jn]
           simp only [vm,zz,vy,jE,jv,yG,ye]
           have hl3:∀ p q r:ℕ,(p&&&q)&&&r=(q&&&p)&&&r∧(p|||q)|||r=(q|||p)|||r∧
               (p&&&r)&&&q=(p&&&q)&&&r∧(q&&&r)&&&p=(p&&&q)&&&r∧
               (p|||r)|||q=(p|||q)|||r∧(q|||r)|||p=(p|||q)|||r:=fun p q r=>by
             refine ⟨?_,?_,?_,?_,?_,?_⟩<;>
               (apply X; intro k; simp only [jy,jz];
                cases p.testBit k<;>cases q.testBit k<;>cases r.testBit k<;>rfl)
           rcases hperm3 with ⟨rfl,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ | ⟨rfl,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ | ⟨rfl,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩<;>
             rcases hz1.1 with rfl | rfl<;>rcases htz with h | h
           all_goals
             try (rw [jr y.tt x.tt] at h)
             try (rw [jn y.tt x.tt] at h)
             try (rw [jr w.tt x.tt] at h)
             try (rw [jn w.tt x.tt] at h)
             try (rw [jr w.tt y.tt] at h)
             try (rw [jn w.tt y.tt] at h)
             try (rw [(hl3 x.tt y.tt w.tt).2.2.1] at h)
             try (rw [(hl3 x.tt y.tt w.tt).2.2.2.1] at h)
             try (rw [(hl3 x.tt y.tt w.tt).2.2.2.2.1] at h)
             try (rw [(hl3 x.tt y.tt w.tt).2.2.2.2.2] at h)
             simp [← h]
         · exfalso
           rcases hok2 with ⟨u,rfl,_⟩
           have hc1:(insert z1 rest1).card=1:=by rw [hs1',jk]
           rw [O hzr1] at hc1
           have hr0:rest1.card=0:=by omega
           have hu:=jC ({a,b}:F0 ℕ) rest1
           have h2:=jG a {b}; simp at h2; omega
       · exfalso
         rcases hok1 with ⟨a,rfl,_⟩
         have hrcard:rest1.card<=1:=by
           cases u2
           · rcases hok2 with ⟨u,v,huv,rfl,_⟩
             have hc2:(insert z1 rest1).card=2:=by rw [hs1',Finset.card_pair huv]
             rw [O hzr1] at hc2; omega
           · rcases hok2 with ⟨u,rfl,_⟩
             have hc1:(insert z1 rest1).card=1:=by rw [hs1',jk]
             rw [O hzr1] at hc1; omega
         have hu:=jC ({a}:F0 ℕ) rest1; rw [jk] at hu; omega
     | _::_::_::_::_,hc,_=>simp only [ja] at hc; omega
end Soundness
section LaneSoundness
def xV (ws:L0 W) (l:ℕ):ℕ:=(ws.map fun w=>xO w.c l).sum
lemma zC {M:ℕ} {xJ:L0 (ℕ × ℕ)} {xL:L0 (ℕ × ℕ)}
   {ws:L0 W} (hnd:(ws.map W.tt).Nodup) (hwf:∀ w∈ws,WWF M xJ xL w)
   {l:ℕ} (hl:l < xL.length):
   xV ws l<=((ws.map W.tt).toFinset.filter (fun t=>xU (xL.getD l (0,0)).1 t=true)).card:=by
 induction ws with
 | nil=>simp [xV]
 | cons w xR ih=>
   have hnd':=jd.mp hnd
   have hwf_w:=hwf w (by simp)
   have hwf_r:∀ x∈xR,WWF M xJ xL x:=fun x hx=>hwf x (jK _ hx)
   have iht:=ih hnd'.2 hwf_r
   have ⟨hc1,hcP⟩:=(yr hwf_w).2 l hl
   simp only [xV,jw,jW,jT,xl]
   have hnm:w.tt∉(xR.map W.tt).toFinset.filter (fun t=>xU (xL.getD l (0,0)).1 t=true):=
     fun hm=>hnd'.1 (jq.mp (Y.mp hm).1)
   by_cases hf:xU (xL.getD l (0,0)).1 w.tt=true
   · simp only [hf,↓reduceIte,O hnm]; unfold xV at iht; omega
   · have hc0:xO w.c l=0:=by
       by_contra hne; exact hf (hcP (by omega))
     simp only [hf,hc0,Nat.zero_add]; exact iht
lemma zp {l1 l2:L0 W} (hp:l1.Perm l2) (l:ℕ):xV l1 l=xV l2 l:=
 (hp.map _).sum_eq
def vS (xS nt:B0) (k:ℕ):ℕ:=
 if nt then (if xS then k else 1) else 0
def vM (xS nt:B0) (u:ℕ):ℕ:=
 if xS then u else (if nt then 0 else 1)
def qn (xS:B0) (lb:ℕ):ℕ:=
 if xS then lb - 1 else 1
def yX (xS:B0) (yM:ℕ->F0 ℕ) (xL:L0 (ℕ × ℕ))
   (k:ℕ) (nt:B0) (pz:ℕ) (ws:L0 W):Prop:=
 pz < 64^xL.length∧
 ∀ l < xL.length,
   let M_l:=(xL.getD l (0,0)).1
   let lb_l:=(xL.getD l (0,0)).2
   xO pz l<=62∧
   ∃ u tu:ℕ,∃ av:F0 ℕ,
     tu<=vM xS nt u∧
     yb (yl M_l) (yR M_l) u tu (yM M_l) av∧
     (∀ w∈ws,inAvailM M_l av (w.tt&&&M_l))∧
     xO pz l+lb_l+xV ws l=32+u+k
lemma va {xS:B0} {M xK:ℕ} {yM:ℕ->F0 ℕ}
   {xJ:L0 (ℕ × ℕ)} {xL:L0 (ℕ × ℕ)}
   (hL_ok:∀ p∈xL,p.1&&&M=p.1∧xK&&&p.1≠0∧xK&&&p.1≠p.1∧
     1<=p.2∧¬ yi (yl p.1) (yR p.1) (xK&&&p.1) (p.2 - 1) (qn xS p.2) (yM p.1))
   {k t pz:ℕ} {nt:B0} {zs:L0 (B0 × ℕ)} {ws:L0 W}
   (hnd:(ws.map W.tt).Nodup) (hwf:∀ w∈ws,WWF M xJ xL w)
   (yw:yX xS yM xL k nt pz ws)
   (htr:xT (yl M) (yR M) xK zs t (ws.map W.tt).toFinset)
   (hle:zs.length<=k) (vo:t<=vS xS nt k):
   pz&&&xW xL.length=xW xL.length:=by
 rw [yA xL.length pz yw.1]
 intro l hl
 have hmem:xL.getD l (0,0)∈xL:=by
   rw [jh,jJ hl]; exact ju hl
 obtain ⟨hsub_l,ht0_l,ht1_l,hlb1,hno⟩:=hL_ok _ hmem
 obtain ⟨_,u,tu,av,htu,hr_av,hav_ws,heq⟩:=yw.2 l hl
 have hav_fs:∀ x∈(ws.map W.tt).toFinset,inAvailM (xL.getD l (0,0)).1 av (x&&&(xL.getD l (0,0)).1):=by
   intro x hx; obtain ⟨w,hw,rfl⟩:=jA.mp (jq.mp hx); exact hav_ws w hw
 obtain ⟨m,hm_le,hb_m⟩:=vO hsub_l ht0_l ht1_l zs t (ws.map W.tt).toFinset av htr hav_fs
 have hb_trim:=qu hb_m
 have hb_all:=vV hr_av hb_trim
 have hge_lb:(xL.getD l (0,0)).2<=u+m:=by
   by_contra hlt
   have hk_le:u+m<=(xL.getD l (0,0)).2 - 1:=by omega
   have ht_bnd:tu+min t m<=qn xS (xL.getD l (0,0)).2:=by
     cases xS<;>cases nt<;>simp only [vM,vS,qn,↓reduceIte,J] at htu vo ⊢<;>omega
   exact hno (buildT_mono_t (buildT_mono_k hb_all hk_le) ht_bnd)
 have hfc:=zC hnd hwf hl
 omega
lemma zu {xZ m60 xQ:ℕ} {d:B0} {xN sz ls:ℕ} {nt:B0} {pz:ℕ} {ws pre:L0 W} {a b:W}:
   ∀ (l1 acc:L0 W) (accCut:ℕ) (xY:L0 W) (c:St),
     (c∈yT xZ m60 xQ d xN sz ls nt pz ws a b (yO d a) (yO d b)
           (I accCut (yj d l1)) (qr pre (l1.reverse++acc) xY) xY false∨
      c∈yT xZ m60 xQ d xN sz ls nt pz ws a b (yO d a) (yO d b)
           (I accCut (yj d l1)) (qr pre (l1.reverse++acc) xY) xY true)->
     c∈yZ xZ m60 xQ d xN sz ls nt pz ws a (yO d a) pre (l1++(b::xY)) acc accCut:=by
 intro l1; induction l1 with
 | nil=>
   intro acc accCut xY c hc
   simp only [xB,yZ,jU,List.reverse_nil,vn,ye,xp] at hc ⊢
   rcases hc with h | h
   · exact V (V h)
   · exact V (G h)
 | cons y ys ih=>
   intro acc accCut xY c hc
   simp only [List.cons_append,yZ,jU]; right
   apply ih (y::acc) (I accCut (yO d y)) xY c
   simpa [List.reverse_cons,xq,yF,ye,xC] using hc
lemma zw {xZ m60 xQ:ℕ} {d:B0} {xN sz ls:ℕ} {nt:B0} {pz:ℕ} {ws:L0 W} {a b:W}:
   ∀ (l0 acc:L0 W) (accCut:ℕ) (l1 xY:L0 W) (c:St),
     (c∈yT xZ m60 xQ d xN sz ls nt pz ws a b (yO d a) (yO d b)
           (I (I accCut (yj d l0)) (yj d l1)) (qr (l0.reverse++acc) l1.reverse xY) xY false∨
      c∈yT xZ m60 xQ d xN sz ls nt pz ws a b (yO d a) (yO d b)
           (I (I accCut (yj d l0)) (yj d l1)) (qr (l0.reverse++acc) l1.reverse xY) xY true)->
     c∈yC xZ m60 xQ d xN sz ls nt pz ws (l0++(a::(l1++(b::xY)))) acc accCut:=by
 intro l0; induction l0 with
 | nil=>
   intro acc accCut l1 xY c hc
   simp only [xB,yC,jU,List.reverse_nil,vn,ye,xp] at hc ⊢
   left; exact zu l1 [] accCut xY c (by simpa using hc)
 | cons y ys ih=>
   intro acc accCut l1 xY c hc
   simp only [List.cons_append,yC,jU]; right
   apply ih (y::acc) (I accCut (yO d y)) l1 xY c
   simpa [List.reverse_cons,xq,yF,ye,xC] using hc
lemma qw {xS:B0} {xZ m60 xQ:ℕ} {xN sz ls pz:ℕ} {ws:L0 W} {a:W}:
   ∀ (l0 acc:L0 W) (accCut:ℕ) (xY:L0 W) (c:St),
     c∈vp xS xZ m60 xQ xN sz ls pz ws a (I accCut (yj true l0)) ((l0.reverse++acc).reverse++xY) xY->
     c∈zH xS xZ m60 xQ xN sz ls pz ws (l0++(a::xY)) acc accCut:=by
 intro l0; induction l0 with
 | nil=>
   intro acc accCut xY c hc
   simp only [xB,zH,jU,List.reverse_nil,vn,ye,xp] at hc ⊢
   left; exact hc
 | cons y ys ih=>
   intro acc accCut xY c hc
   simp only [List.cons_append,zH,jU]; right
   apply ih (y::acc) (I accCut y.s1) xY c
   simpa [List.reverse_cons,xq,yF,yO,ye,xC] using hc
lemma zj {xS:B0} {M:ℕ} {yM:ℕ->F0 ℕ}
   {xJ:L0 (ℕ × ℕ)} {xL:L0 (ℕ × ℕ)}
   {k:ℕ} {nt:B0} {pz:ℕ} {ws r:L0 W} {a b nw:W} (yd:B0)
   (hwf_a:WWF M xJ xL a) (hwf_b:WWF M xJ xL b)
   (hnw_tt:nw.tt=if yd then a.tt|||b.tt else a.tt&&&b.tt)
   (hnw_c:nw.c=(if yd then a.a&&&b.a else a.a|||b.a)|||(if yd then a.b|||b.b else a.b&&&b.b))
   (hz_bop:nw.tt∈yl M a.tt b.tt)
   (hperm:ws.Perm (a::b::r))
   (yw:yX xS yM xL (k+1) nt pz ws)
   (hge32:∀ l < xL.length,32<=xO pz l)
   (keepA keepB:B0):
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
   yX xS yM xL k nt pz' cws∧
   (pz0 < 64^xL.length∧∀ l < xL.length,xO pz0 l<=62∧
     xO pz0 l+xO nw.c l=xO pz l+xO (a.c&&&b.c) l):=by
 have hac_bl:=yr hwf_a
 have hbc_bl:=yr hwf_b
 have habc_lt:a.c&&&b.c < 64^xL.length:=yD hac_bl.1
 have hzc_lt:nw.c < 64^xL.length:=by
   rw [hnw_c]; cases yd<;>simp only [↓reduceIte,J]
   · exact yN (yN hwf_a.ha.1 hwf_b.ha.1) (yD hwf_a.hb.1)
   · exact yN (yD hwf_a.ha.1) (yN hwf_a.hb.1 hwf_b.hb.1)
 have hzc_le1:∀ l < xL.length,xO nw.c l<=1:=by
   intro l hl; rw [hnw_c]
   have h1:=(hwf_a.ha.2 l hl).1; have h2:=(hwf_a.hb.2 l hl).1
   have h3:=(hwf_b.ha.2 l hl).1; have h4:=(hwf_b.hb.2 l hl).1
   cases yd<;>simp only [↓reduceIte,J,yH,vi]
   · exact qt h1 h2 h3 h4
   · exact qF h1 h2 h3 h4
 have habc_le1:∀ l < xL.length,xO (a.c&&&b.c) l<=1:=by
   intro l hl; rw [yH]
   exact (zN (hac_bl.2 l hl).1 (hbc_bl.2 l hl).1).1
 have hadd:=vr xL.length pz (a.c&&&b.c) yw.1 habc_lt (fun l hl=>by
   have:=(yw.2 l hl).1; have:=habc_le1 l hl; omega)
 have hsub0:=xX xL.length (pz+(a.c&&&b.c)) nw.c hadd.1 hzc_lt (fun l hl=>by
   rw [hadd.2 l hl]; have:=hge32 l hl; have:=hzc_le1 l hl; omega)
 have hcl:=zr hwf_a hwf_b yd
 have hpz0_props:∀ l < xL.length,xO ((pz+(a.c&&&b.c)) - nw.c) l<=62∧
     31<=xO ((pz+(a.c&&&b.c)) - nw.c) l∧
     xO ((pz+(a.c&&&b.c)) - nw.c) l+xO nw.c l=xO pz l+xO (a.c&&&b.c) l:=by
   intro l hl
   rw [hsub0.2 l hl,hadd.2 l hl]
   have h62:=(yw.2 l hl).1
   have h32:=hge32 l hl
   have hcz:=hzc_le1 l hl
   have hle_cz:xO (a.c&&&b.c) l<=xO nw.c l:=by rw [hnw_c]; exact hcl l hl
   omega
 have hstep_lane:∀ l (hl:l < xL.length),
     let M_l:=(xL.getD l (0,0)).1
     let lb_l:=(xL.getD l (0,0)).2
     ∃ u' tu':ℕ,∃ av':F0 ℕ,
       tu'<=vM xS nt u'∧
       yb (yl M_l) (yR M_l) u' tu' (yM M_l) av'∧
       (∀ w∈(nw::a::b::r),inAvailM M_l av' (w.tt&&&M_l))∧
       xO ((pz+(a.c&&&b.c)) - nw.c) l+lb_l+xV (nw::r) l=32+u'+k:=by
   intro l hl
   obtain ⟨_,u,tu,av,htu,hr_av,hav_ws,heq⟩:=yw.2 l hl
   have ha_in:a∈ws:=hperm.mem_iff.mpr (by simp)
   have hb_in:b∈ws:=hperm.mem_iff.mpr (by simp)
   have hr_in:∀ x∈r,x∈ws:=fun x hx=>hperm.mem_iff.mpr (by simp [hx])
   have hsum_ws:xV ws l=xO a.c l+xO b.c l+xV r l:=by
     rw [zp hperm l]; simp only [xV,jw,jW]; omega
   have hsum_nwr:xV (nw::r) l=xO nw.c l+xV r l:=by
     simp only [xV,jw,jW]
   have ⟨_,_,hpz0_eq⟩:=hpz0_props l hl
   have hca1:=(hac_bl.2 l hl).1; have hcb1:=(hbc_bl.2 l hl).1
   have htu_up:tu<=vM xS nt (u+1):=by
     cases xS<;>cases nt<;>simp only [vM,↓reduceIte,J] at htu ⊢<;>omega
   by_cases hboth0:xO a.c l=0∧xO b.c l=0
   · rcases vD av (hav_ws a ha_in) (hav_ws b hb_in) hz_bop with hz_in | ⟨a',ha',b',hb',hab',hz'⟩
     · refine ⟨u+1,tu,av,htu_up,vs hr_av,?_,?_⟩
       · intro w hw; simp only [je] at hw
         rcases hw with rfl | hwa | hwb | hrw
         · exact hz_in
         · rw [hwa]; exact hav_ws a ha_in
         · rw [hwb]; exact hav_ws b hb_in
         · exact hav_ws w (hr_in w hrw)
       · have hab0:xO (a.c&&&b.c) l=0:=by rw [yH,hboth0.1,hboth0.2]; rfl
         omega
     · refine ⟨u+1,tu,insert (nw.tt&&&(xL.getD l (0,0)).1) av,htu_up,vB hr_av ha' hb' hab' hz',?_,?_⟩
       · intro w hw; simp only [je] at hw
         rcases hw with rfl | hwa | hwb | hrw
         · exact G (G (jl _ _))
         · rw [hwa]; rcases hav_ws a ha_in with h0 | h1 | hm
           · exact V h0
           · exact G (V h1)
           · exact G (G (jp hm))
         · rw [hwb]; rcases hav_ws b hb_in with h0 | h1 | hm
           · exact V h0
           · exact G (V h1)
           · exact G (G (jp hm))
         · rcases hav_ws w (hr_in w hrw) with h0 | h1 | hm
           · exact V h0
           · exact G (V h1)
           · exact G (G (jp hm))
       · have hab0:xO (a.c&&&b.c) l=0:=by rw [yH,hboth0.1,hboth0.2]; rfl
         omega
   · have hone:xO a.c l=1∨xO b.c l=1:=by omega
     have hz_in:inAvailM (xL.getD l (0,0)).1 av (nw.tt&&&(xL.getD l (0,0)).1):=by
       rcases hone with hca | hcb
       · rcases (yf _ _).mp ((hac_bl.2 l hl).2 hca) with h0 | h1
         · rw [hnw_tt]; cases yd<;>simp only [↓reduceIte,J]
           · rw [yq,h0]; left; simp
           · rw [yk,h0,xF]; exact hav_ws b hb_in
         · rw [hnw_tt]; cases yd<;>simp only [↓reduceIte,J]
           · rw [yq,h1,jr,jF,jB]; exact hav_ws b hb_in
           · rw [yk,h1,jn,yJ (by rw [jF,jB])]; right; left; rfl
       · rcases (yf _ _).mp ((hbc_bl.2 l hl).2 hcb) with h0 | h1
         · rw [hnw_tt]; cases yd<;>simp only [↓reduceIte,J]
           · rw [yq,h0]; left; simp
           · rw [yk,h0,xp]; exact hav_ws a ha_in
         · rw [hnw_tt]; cases yd<;>simp only [↓reduceIte,J]
           · rw [yq,h1,jF,jB]; exact hav_ws a ha_in
           · rw [yk,h1,yJ (by rw [jF,jB])]; right; left; rfl
     refine ⟨u,tu,av,htu,hr_av,?_,?_⟩
     · intro w hw; simp only [je] at hw
       rcases hw with rfl | hwa | hwb | hrw
       · exact hz_in
       · rw [hwa]; exact hav_ws a ha_in
       · rw [hwb]; exact hav_ws b hb_in
       · exact hav_ws w (hr_in w hrw)
     · have hrel:=(qs hca1 hcb1).2 hone
       rw [yH] at hpz0_eq
       omega
 refine ⟨?_,hsub0.1,fun l hl=>⟨(hpz0_props l hl).1,(hpz0_props l hl).2.2⟩⟩
 cases keepA<;>cases keepB
 · refine ⟨hsub0.1,fun l hl=>?_⟩
   obtain ⟨u',tu',av',htu',hr',hav',heq'⟩:=hstep_lane l hl
   exact ⟨(hpz0_props l hl).1,u',tu',av',htu',hr',fun w hw=>hav' w (by simp only [je] at hw ⊢; tauto),heq'⟩
 · have hsb:=xX xL.length ((pz+(a.c&&&b.c)) - nw.c) b.c hsub0.1 hbc_bl.1
     (fun l hl=>by have:=(hpz0_props l hl).2.1; have:=(hbc_bl.2 l hl).1; omega)
   refine ⟨hsb.1,fun l hl=>?_⟩
   obtain ⟨u',tu',av',htu',hr',hav',heq'⟩:=hstep_lane l hl
   have h62:=(hpz0_props l hl).1; have h31:=(hpz0_props l hl).2.1; have hcb:=(hbc_bl.2 l hl).1
   rw [hsb.2 l hl]
   refine ⟨by omega,u',tu',av',htu',hr',fun w hw=>hav' w (by simp only [je] at hw ⊢; tauto),?_⟩
   have hsc:xV (nw::b::r) l=xO b.c l+xV (nw::r) l:=by
     simp only [xV,jw,jW]; omega
   dsimp only at heq' ⊢; rw [hsc]; omega
 · have hsa:=xX xL.length ((pz+(a.c&&&b.c)) - nw.c) a.c hsub0.1 hac_bl.1
     (fun l hl=>by have:=(hpz0_props l hl).2.1; have:=(hac_bl.2 l hl).1; omega)
   refine ⟨hsa.1,fun l hl=>?_⟩
   obtain ⟨u',tu',av',htu',hr',hav',heq'⟩:=hstep_lane l hl
   have h62:=(hpz0_props l hl).1; have h31:=(hpz0_props l hl).2.1; have hca:=(hac_bl.2 l hl).1
   rw [hsa.2 l hl]
   refine ⟨by omega,u',tu',av',htu',hr',fun w hw=>hav' w (by simp only [je] at hw ⊢; tauto),?_⟩
   have hsc:xV (nw::a::r) l=xO a.c l+xV (nw::r) l:=by
     simp only [xV,jw,jW]; omega
   dsimp only at heq' ⊢; rw [hsc]; omega
 · have hsa:=xX xL.length ((pz+(a.c&&&b.c)) - nw.c) a.c hsub0.1 hac_bl.1
     (fun l hl=>by have:=(hpz0_props l hl).2.1; have:=(hac_bl.2 l hl).1; omega)
   have hsab:=xX xL.length (((pz+(a.c&&&b.c)) - nw.c) - a.c) b.c hsa.1 hbc_bl.1
     (fun l hl=>by rw [hsa.2 l hl]; have:=(hpz0_props l hl).2.1; have:=(hac_bl.2 l hl).1; have:=(hbc_bl.2 l hl).1; omega)
   refine ⟨hsab.1,fun l hl=>?_⟩
   obtain ⟨u',tu',av',htu',hr',hav',heq'⟩:=hstep_lane l hl
   have h62:=(hpz0_props l hl).1; have h31:=(hpz0_props l hl).2.1
   have hca:=(hac_bl.2 l hl).1; have hcb:=(hbc_bl.2 l hl).1
   rw [hsab.2 l hl,hsa.2 l hl]
   refine ⟨by omega,u',tu',av',htu',hr',hav',?_⟩
   have hsc:xV (nw::a::b::r) l=xO a.c l+xO b.c l+xV (nw::r) l:=by
     simp only [xV,jw,jW]; omega
   dsimp only at heq' ⊢; rw [hsc]; omega
lemma zi {xS:B0} {M:ℕ} {yM:ℕ->F0 ℕ}
   {xJ:L0 (ℕ × ℕ)} {xL:L0 (ℕ × ℕ)}
   (hL_sub:∀ p∈xL,p.1&&&M=p.1)
   {k pz:ℕ} {ws r:L0 W} {a nw:W}
   (hwf_a:WWF M xJ xL a)
   (hnw_tt:nw.tt=M^^^a.tt) (hnw_c:nw.c=a.c)
   (hz_uop:nw.tt∈yR M a.tt)
   (hperm:ws.Perm (a::r))
   (yw:yX xS yM xL (k+1) true pz ws)
   (hge32:∀ l < xL.length,32<=xO pz l)
   (keepA:B0):
   let pz0:=pz - a.c
   let pz':=if keepA then pz0 - a.c else pz0
   let cws:=if keepA then nw::a::r else nw::r
   yX xS yM xL k xS pz' cws∧
   (pz0 < 64^xL.length∧∀ l < xL.length,xO pz0 l<=62∧xO pz0 l=xO pz l - xO a.c l):=by
 have hac_bl:=yr hwf_a
 have hsub0:=xX xL.length pz a.c yw.1 hac_bl.1 (fun l hl=>by
   have:=hge32 l hl; have:=(hac_bl.2 l hl).1; omega)
 have hstep_lane:∀ l (hl:l < xL.length),
     let M_l:=(xL.getD l (0,0)).1
     let lb_l:=(xL.getD l (0,0)).2
     ∃ u' tu':ℕ,∃ av':F0 ℕ,
       tu'<=vM xS xS u'∧
       yb (yl M_l) (yR M_l) u' tu' (yM M_l) av'∧
       (∀ w∈(nw::a::r),inAvailM M_l av' (w.tt&&&M_l))∧
       xO (pz - a.c) l+lb_l+xV (nw::r) l=32+u'+k:=by
   intro l hl
   have hmem:xL.getD l (0,0)∈xL:=by
     rw [jh,jJ hl]; exact ju hl
   obtain ⟨_,u,tu,av,htu,hr_av,hav_ws,heq⟩:=yw.2 l hl
   have ha_in:a∈ws:=hperm.mem_iff.mpr (by simp)
   have hr_in:∀ x∈r,x∈ws:=fun x hx=>hperm.mem_iff.mpr (by simp [hx])
   have hsum_ws:xV ws l=xO a.c l+xV r l:=by
     rw [zp hperm l]; simp only [xV,jw,jW]
   have hsum_nwr:xV (nw::r) l=xO a.c l+xV r l:=by
     simp only [xV,jw,jW,hnw_c]
   have hca1:=(hac_bl.2 l hl).1; have h32:=hge32 l hl
   rw [hsub0.2 l hl]
   have htu_stay:tu<=vM xS xS u:=by
     cases xS<;>simp only [vM,↓reduceIte,J] at htu ⊢<;>omega
   have htu_noop:tu<=vM xS xS (u+1):=by
     cases xS<;>simp only [vM,↓reduceIte,J] at htu ⊢<;>omega
   have htu_inc:tu+1<=vM xS xS (u+1):=by
     cases xS<;>simp only [vM,↓reduceIte,J] at htu ⊢<;>omega
   by_cases hca0:xO a.c l=0
   · rcases vE (hL_sub _ hmem) av (hav_ws a ha_in) hz_uop with hz_in | ⟨a',ha',hz'⟩
     · refine ⟨u+1,tu,av,htu_noop,vs hr_av,?_,by omega⟩
       intro w hw; simp only [je] at hw
       rcases hw with rfl | hwa | hrw
       · exact hz_in
       · rw [hwa]; exact hav_ws a ha_in
       · exact hav_ws w (hr_in w hrw)
     · refine ⟨u+1,tu+1,insert (nw.tt&&&(xL.getD l (0,0)).1) av,htu_inc,vC hr_av ha' hz',?_,by omega⟩
       intro w hw; simp only [je] at hw
       rcases hw with rfl | hwa | hrw
       · exact G (G (jl _ _))
       · rw [hwa]; rcases hav_ws a ha_in with h0 | h1 | hm
         · exact V h0
         · exact G (V h1)
         · exact G (G (jp hm))
       · rcases hav_ws w (hr_in w hrw) with h0 | h1 | hm
         · exact V h0
         · exact G (V h1)
         · exact G (G (jp hm))
   · have hca1':xO a.c l=1:=by omega
     have hz_in:inAvailM (xL.getD l (0,0)).1 av (nw.tt&&&(xL.getD l (0,0)).1):=by
       rw [hnw_tt,vc (hL_sub _ hmem)]
       rcases (yf _ _).mp ((hac_bl.2 l hl).2 hca1') with h0 | h1
       · right; left; rw [h0,Nat.xor_zero]
       · left; rw [h1,xE]
     refine ⟨u,tu,av,htu_stay,hr_av,?_,by omega⟩
     intro w hw; simp only [je] at hw
     rcases hw with rfl | hwa | hrw
     · exact hz_in
     · rw [hwa]; exact hav_ws a ha_in
     · exact hav_ws w (hr_in w hrw)
 refine ⟨?_,hsub0.1,fun l hl=>⟨by rw [hsub0.2 l hl]; have:=(yw.2 l hl).1; omega,hsub0.2 l hl⟩⟩
 cases keepA<;>simp only [↓reduceIte,J]
 · refine ⟨hsub0.1,fun l hl=>?_⟩
   obtain ⟨u',tu',av',htu',hr',hav',heq'⟩:=hstep_lane l hl
   exact ⟨by rw [hsub0.2 l hl]; have:=(yw.2 l hl).1; omega,u',tu',av',htu',hr',
     fun w hw=>hav' w (by simp only [je] at hw ⊢; tauto),heq'⟩
 · have hsa:=xX xL.length (pz - a.c) a.c hsub0.1 hac_bl.1
     (fun l hl=>by rw [hsub0.2 l hl]; have:=hge32 l hl; have:=(hac_bl.2 l hl).1; omega)
   refine ⟨hsa.1,fun l hl=>?_⟩
   obtain ⟨u',tu',av',htu',hr',hav',heq'⟩:=hstep_lane l hl
   have h62:=(yw.2 l hl).1; have h32:=hge32 l hl; have hca:=(hac_bl.2 l hl).1
   rw [hsa.2 l hl,hsub0.2 l hl]
   refine ⟨by omega,u',tu',av',htu',hr',hav',?_⟩
   have hsc:xV (nw::a::r) l=xO a.c l+xV (nw::r) l:=by
     simp only [xV,jw,jW]; omega
   rw [hsub0.2 l hl] at heq'
   omega
lemma qR {xS:B0} {M xK:ℕ} {yM:ℕ->F0 ℕ}
   {xJ:L0 (ℕ × ℕ)} {xL:L0 (ℕ × ℕ)}
   (hp:∀ pq∈xJ,M.testBit pq.1=true∧xK.testBit pq.1=true∧
                       M.testBit pq.2=true∧xK.testBit pq.2=false)
   (hL_ok:∀ p∈xL,p.1&&&M=p.1∧xK&&&p.1≠0∧xK&&&p.1≠p.1∧
     1<=p.2∧¬ yi (yl p.1) (yR p.1) (xK&&&p.1) (p.2 - 1) (qn xS p.2) (yM p.1))
   {k ls t pz:ℕ} {nt:B0} {zs:L0 (B0 × ℕ)} {ws:L0 W}
   (hnd:(ws.map W.tt).Nodup) (hwf:∀ w∈ws,WWF M xJ xL w)
   (yw:yX xS yM xL (k+3) nt pz ws)
   (zh:yI (yl M) (yR M) xK ls zs t (ws.map W.tt).toFinset)
   (hle:zs.length<=k+3) (vo:t<=vS xS nt (k+3)) (hng:ws.map W.tt≠[xK]):
   ∃ c∈kidsL xS M (2^xJ.length - 1) (xW xL.length) (k+2) ⟨ls,nt,pz,ws⟩,
     ∃ zs' t',zs'.length<=k+2∧t'<=vS xS c.nt (k+2)∧
       (c.ws.map W.tt).Nodup∧(∀ w∈c.ws,WWF M xJ xL w)∧
       yX xS yM xL (k+2) c.nt c.pz c.ws∧
       yI (yl M) (yR M) xK c.ls zs' t' (c.ws.map W.tt).toFinset:=by
 have htr:=yp zh
 cases zs with
 | nil=>
   obtain ⟨x,rfl,hx⟩:=yS hnd zh
   exact absurd (by simp [hx]) hng
 | cons p zs'=>
   rcases p with ⟨vh,z⟩
   have hle':zs'.length<=k+2:=by simp only [ja] at hle; omega
   have hge32:∀ l < xL.length,32<=xO pz l:=
     (yA xL.length pz yw.1).mp (va hL_ok hnd hwf yw htr hle vo)
   let m60:=2^xJ.length - 1
   let gd:=xW xL.length
   cases vh with
   | false=>
     rcases zh with ⟨s',⟨A,xR,⟨a_tt,b_tt,hab_tt,rfl,hz⟩,hpor_c,hout,hs,rfl⟩,htl_por⟩
     have htl_por_trim:=vU htl_por
     let t':=min t zs'.length
     have ht'_le:t'<=vS xS nt (k+2):=by
       cases xS<;>cases nt<;>simp only [vS,↓reduceIte,J] at vo ⊢<;>omega
     have htl_tr:=yp htl_por_trim
     have hzr:z∉xR:=fun hm=>hout (hs ▸ jj _ hm)
     have htr_card:=yc htl_tr
     rw [O hzr] at htr_card
     have hmem_chk:∀ (vY vX:B0) (cls cpz:ℕ) (cws:L0 W),
         (cws.map W.tt).Nodup->(∀ w∈cws,WWF M xJ xL w)->
         (cws.map W.tt).toFinset=insert z xR->
         (vY=true->t'=0∨cws.length=k+3)->(vX=true->cws.length=k+2)->
         ⟨cls,nt,cpz,cws⟩∈vv m60 vY vX cls nt cpz cws:=by
       intro vY vX cls cpz cws hnc hwfc hfc hT hS
       unfold vv; cases vY
       · simp only [J,↓reduceIte]
         cases vX
         · simp
         · have hd:=vq hp hnc hwfc (hfc ▸ htl_tr) hle' (hS rfl)
           simp [hd,m60]
       · have h0:=yn hp hnc hwfc (hfc ▸ htl_tr) hle' (hT rfl)
         simp [h0,m60]
     have ha_mem:a_tt∈ws.map W.tt:=jq.mp (hs ▸ jx _ (by simp))
     have hb_mem:b_tt∈ws.map W.tt:=jq.mp (hs ▸ jx _ (by simp))
     obtain ⟨wa,hwa_in,rfl⟩:=jA.mp ha_mem
     obtain ⟨wb,hwb_in,rfl⟩:=jA.mp hb_mem
     have hwab:wa≠wb:=fun he=>hab_tt (congrArg W.tt he)
     have go:∀ {d:B0} {a b:W} {l0 l1 xY:L0 W},
         ws=l0++(a::(l1++(b::xY)))->
         (ws.map W.tt).toFinset=({a.tt,b.tt}:F0 ℕ) ∪ xR->
         z∈yl M a.tt b.tt->
         (ls=0∨ls=a.tt∨ls=b.tt∨ls < z)->
         (∀ cws:L0 W,(cws.map W.tt).Nodup->(∀ w∈cws,WWF M xJ xL w)->
           (cws.map W.tt).toFinset=insert z xR->yj d cws=m60)->
         ∃ c∈yC M m60 gd d (k+3) ws.length ls nt pz ws ws [] 0,
           ∃ zs1 t1,zs1.length<=k+2∧t1<=vS xS c.nt (k+2)∧
             (c.ws.map W.tt).Nodup∧(∀ w∈c.ws,WWF M xJ xL w)∧
             yX xS yM xL (k+2) c.nt c.pz c.ws∧
             yI (yl M) (yR M) xK c.ls zs1 t1 (c.ws.map W.tt).toFinset:=by
       intro d a b l0 l1 xY hws hset hz' hpor_ab hcut_c
       let r:=l0++l1++xY
       have hperm:ws.Perm (a::b::r):=by
         rw [hws]
         have p1:(l0++(a::(l1++(b::xY)))).Perm (a::(l0++(l1++(b::xY)))):=List.perm_middle
         have p2:(l0++(l1++(b::xY))).Perm (b::(l0++l1++xY)):=by
           simpa [xq] using (List.perm_middle (l₁:=l0++l1) (a:=b) (l₂:=xY))
         exact p1.trans (p2.cons a)
       have hnd_abr:((a::b::r).map W.tt).Nodup:=(hperm.map W.tt).nodup_iff.mp hnd
       have ha_nr:a.tt∉r.map W.tt:=fun hm=>(jd.mp hnd_abr).1 (jK _ hm)
       have hb_nr:b.tt∉r.map W.tt:=(jd.mp (jd.mp hnd_abr).2).1
       have hr_nd:(r.map W.tt).Nodup:=(jd.mp (jd.mp hnd_abr).2).2
       have hab':a.tt≠b.tt:=fun he=>(jd.mp hnd_abr).1 (by simp [he])
       have hr_len:ws.length=r.length+2:=by simpa using hperm.length_eq
       have hwf_a:WWF M xJ xL a:=hwf a (hperm.mem_iff.mpr (by simp))
       have hwf_b:WWF M xJ xL b:=hwf b (hperm.mem_iff.mpr (by simp))
       have hwf_r:∀ w∈r,WWF M xJ xL w:=fun w hw=>hwf w (hperm.mem_iff.mpr (by simp [hw]))
       have hz_props:=Y.mp hz'
       have hfr:yQ M z ws=true:=
         zo hz_props.2.1 hz_props.2.2 (fun hm=>hout (jq.mpr hm))
       have hpor_b:qv ls a.tt b.tt z=true:=am ls a.tt b.tt z hpor_ab
       have hz_op:∃ yd:B0,z=if yd then a.tt|||b.tt else a.tt&&&b.tt:=by
         simp only [H,N] at hz_props
         rcases hz_props.1 with h | h
         · exact ⟨false,h⟩
         · exact ⟨true,h⟩
       obtain ⟨yd,hz_eq⟩:=hz_op
       let zlo:=if yd then a.lo|||b.lo else a.lo&&&b.lo
       let zhi:=if yd then a.hi|||b.hi else a.hi&&&b.hi
       let zs1:=zlo^^^zhi
       let zs0:=zlo&&&zs1
       let za:=if yd then a.a&&&b.a else a.a|||b.a
       let zb:=if yd then a.b|||b.b else a.b&&&b.b
       let zc:=za|||zb
       let nw:W:=⟨z,zlo,zhi,zs0,zs1,za,zb,zc⟩
       have hwf_nw:WWF M xJ xL nw:=by
         cases yd<;>simp only [↓reduceIte,J] at hz_eq zlo zhi zs1 zs0 za zb zc nw ⊢
         · subst hz_eq; exact au hwf_a hwf_b
         · subst hz_eq; exact aI hwf_a hwf_b
       have henne:∀ v,v∈r.map W.tt↔v∈xR∧v≠a.tt∧v≠b.tt:=by
         intro v
         have hbase:(ws.map W.tt).toFinset=insert a.tt (insert b.tt (r.map W.tt).toFinset):=by
           ext x; simp [(hperm.map W.tt).mem_iff]
         have he:v∈insert a.tt (insert b.tt (r.map W.tt).toFinset)↔v∈({a.tt,b.tt}:F0 ℕ) ∪ xR:=by
           rw [← hbase,← hset]
         simp only [H,xj,N,jq] at he
         constructor
         · intro hv
           have h1:v≠a.tt:=fun h=>ha_nr (h ▸ hv)
           have h2:v≠b.tt:=fun h=>hb_nr (h ▸ hv)
           rcases he.mp (G (G hv)) with (h | h) | hr
           · exact absurd h h1
           · exact absurd h h2
           · exact ⟨hr,h1,h2⟩
         · rintro ⟨hv,h1,h2⟩
           rcases he.mpr (G hv) with h | h | hr
           · exact absurd h h1
           · exact absurd h h2
           · exact hr
       let keepA:B0:=decide (a.tt∈xR)
       let keepB:B0:=decide (b.tt∈xR)
       let pz0:=(pz+(a.c&&&b.c)) - nw.c
       have hli:=zj (nw:=nw) yd hwf_a hwf_b hz_eq rfl hz' hperm yw hge32 keepA keepB
       have hstep_inv:=hli.1
       have hpz0_lt:=hli.2.1
       have h_cws_def:∃ cws cpz,
           cws=(match keepA,keepB with | false,false=>nw::r | true,false=>nw::a::r | false,true=>nw::b::r | true,true=>nw::a::b::r)∧
           cpz=(match keepA,keepB with | false,false=>pz0 | true,false=>pz0 - a.c | false,true=>pz0 - b.c | true,true=>(pz0 - a.c) - b.c)∧
           (cws.map W.tt).Nodup∧(∀ w∈cws,WWF M xJ xL w)∧
           (cws.map W.tt).toFinset=insert z xR∧cws.length<=k+3:=by
         have hz_nr:z∉r.map W.tt:=fun hm=>hzr (henne z |>.mp hm).1
         have hz_na:z≠a.tt:=fun he=>hout (hset ▸ by simp [he])
         have hz_nb:z≠b.tt:=fun he=>hout (hset ▸ by simp [he])
         cases hka:keepA<;>cases hkb:keepB
         · have ha':a.tt∉xR:=by simpa [keepA] using hka
           have hb':b.tt∉xR:=by simpa [keepB] using hkb
           have hnd_c:((nw::r).map W.tt).Nodup:=jd.mpr ⟨hz_nr,hr_nd⟩
           have hfs_c:((nw::r).map W.tt).toFinset=insert z xR:=by
             ext v; simp only [jw,jT,H,jq,henne,nw]
             constructor
             · rintro (rfl | ⟨hv,_,_⟩); exact V rfl; exact G hv
             · rintro (rfl | hv); exact V rfl
               exact G ⟨hv,fun h=>ha' (h ▸ hv),fun h=>hb' (h ▸ hv)⟩
           have hlen_c:(nw::r).length<=k+3:=by
             rw [← jm W.tt,← jb hnd_c,hfs_c,O hzr]; omega
           exact ⟨nw::r,pz0,rfl,rfl,hnd_c,fun w hw=>by rcases je.mp hw with rfl | hw; exact hwf_nw; exact hwf_r w hw,hfs_c,hlen_c⟩
         · have ha':a.tt∉xR:=by simpa [keepA] using hka
           have hb':b.tt∈xR:=by simpa [keepB] using hkb
           have hnd_c:((nw::b::r).map W.tt).Nodup:=
             jd.mpr ⟨by simp [nw,hz_nb,hz_nr],jd.mpr ⟨hb_nr,hr_nd⟩⟩
           have hfs_c:((nw::b::r).map W.tt).toFinset=insert z xR:=by
             ext v; simp only [jw,jT,H,jq,henne,nw]
             constructor
             · rintro (rfl | rfl | ⟨hv,_,_⟩); exact V rfl; exact G hb'; exact G hv
             · rintro (rfl | hv); exact V rfl
               by_cases h2:v=b.tt
               · exact G (V h2)
               · exact G (G ⟨hv,fun h=>ha' (h ▸ hv),h2⟩)
           have hlen_c:(nw::b::r).length<=k+3:=by
             rw [← jm W.tt,← jb hnd_c,hfs_c,O hzr]; omega
           exact ⟨nw::b::r,pz0 - b.c,rfl,rfl,hnd_c,fun w hw=>by rcases je.mp hw with rfl | hw; exact hwf_nw; rcases je.mp hw with rfl | hw; exact hwf_b; exact hwf_r w hw,hfs_c,hlen_c⟩
         · have ha':a.tt∈xR:=by simpa [keepA] using hka
           have hb':b.tt∉xR:=by simpa [keepB] using hkb
           have hnd_c:((nw::a::r).map W.tt).Nodup:=
             jd.mpr ⟨by simp [nw,hz_na,hz_nr],jd.mpr ⟨ha_nr,hr_nd⟩⟩
           have hfs_c:((nw::a::r).map W.tt).toFinset=insert z xR:=by
             ext v; simp only [jw,jT,H,jq,henne,nw]
             constructor
             · rintro (rfl | rfl | ⟨hv,_,_⟩); exact V rfl; exact G ha'; exact G hv
             · rintro (rfl | hv); exact V rfl
               by_cases h1:v=a.tt
               · exact G (V h1)
               · exact G (G ⟨hv,h1,fun h=>hb' (h ▸ hv)⟩)
           have hlen_c:(nw::a::r).length<=k+3:=by
             rw [← jm W.tt,← jb hnd_c,hfs_c,O hzr]; omega
           exact ⟨nw::a::r,pz0 - a.c,rfl,rfl,hnd_c,fun w hw=>by rcases je.mp hw with rfl | hw; exact hwf_nw; rcases je.mp hw with rfl | hw; exact hwf_a; exact hwf_r w hw,hfs_c,hlen_c⟩
         · have ha':a.tt∈xR:=by simpa [keepA] using hka
           have hb':b.tt∈xR:=by simpa [keepB] using hkb
           have hnd_c:((nw::a::b::r).map W.tt).Nodup:=
             jd.mpr ⟨by simp [nw,hz_na,hz_nb,hz_nr],jd.mpr ⟨by simp [hab',ha_nr],jd.mpr ⟨hb_nr,hr_nd⟩⟩⟩
           have hfs_c:((nw::a::b::r).map W.tt).toFinset=insert z xR:=by
             ext v; simp only [jw,jT,H,jq,henne,nw]
             constructor
             · rintro (rfl | rfl | rfl | ⟨hv,_,_⟩); exact V rfl; exact G ha'; exact G hb'; exact G hv
             · rintro (rfl | hv); exact V rfl
               by_cases h1:v=a.tt
               · exact G (V h1)
               · by_cases h2:v=b.tt
                 · exact G (G (V h2))
                 · exact G (G (G ⟨hv,h1,h2⟩))
           have hlen_c:(nw::a::b::r).length<=k+3:=by
             rw [← jm W.tt,← jb hnd_c,hfs_c,O hzr]; omega
           exact ⟨nw::a::b::r,(pz0 - a.c) - b.c,rfl,rfl,hnd_c,fun w hw=>by rcases je.mp hw with rfl | hw; exact hwf_nw; rcases je.mp hw with rfl | hw; exact hwf_a; rcases je.mp hw with rfl | hw; exact hwf_b; exact hwf_r w hw,hfs_c,hlen_c⟩
       obtain ⟨cws,cpz,hcws_eq,hcpz_eq,hnc,hwfc,hfc,hlen_c⟩:=h_cws_def
       have hstep_inv':yX xS yM xL (k+2) nt cpz cws:=by rw [hcws_eq,hcpz_eq]; exact hstep_inv
       have hcpz_gd:cpz&&&gd=gd:=va hL_ok hnc hwfc hstep_inv' (hfc ▸ htl_tr) hle' ht'_le
       have hpz0_gd:pz0&&&gd=gd:=by
         rw [yA xL.length pz0 hpz0_lt]
         intro l hl
         have h32c:=(yA xL.length cpz hstep_inv'.1).mp hcpz_gd l hl
         have hsub_le:xO cpz l<=xO pz0 l:=by
           rw [hcpz_eq]
           have hac_bl:=yr hwf_a; have hbc_bl:=yr hwf_b
           have h31:∀ j < xL.length,31<=xO pz0 j:=by
             intro j hj
             have hq:xO pz0 j+xO nw.c j=xO pz j+xO (a.c&&&b.c) j:=(hli.2.2 j hj).2
             have:=hge32 j hj; have:=(yr hwf_nw).2 j hj |>.1; omega
           cases keepA<;>cases keepB
           · exact le_refl _
           · rw [(xX xL.length pz0 b.c hpz0_lt hbc_bl.1 (fun j hj=>by
               have:=h31 j hj; have:=(hbc_bl.2 j hj).1; omega)).2 l hl]; omega
           · rw [(xX xL.length pz0 a.c hpz0_lt hac_bl.1 (fun j hj=>by
               have:=h31 j hj; have:=(hac_bl.2 j hj).1; omega)).2 l hl]; omega
           · have hsa:=xX xL.length pz0 a.c hpz0_lt hac_bl.1 (fun j hj=>by
               have:=h31 j hj; have:=(hac_bl.2 j hj).1; omega)
             have hsab:=xX xL.length (pz0 - a.c) b.c hsa.1 hbc_bl.1 (fun j hj=>by
               rw [hsa.2 j hj]; have:=h31 j hj; have:=(hac_bl.2 j hj).1; have:=(hbc_bl.2 j hj).1; omega)
             rw [hsab.2 l hl,hsa.2 l hl]; omega
         omega
       have ay:yj d cws=m60:=hcut_c cws hnc hwfc hfc
       have hbase_cut:I (I (I 0 (yj d l0)) (yj d l1)) (yj d xY)=yj d r:=by
         simp [r,zI,xC]
       have hbin:⟨z,nt,cpz,cws⟩∈yT M m60 gd d (k+3) ws.length ls nt pz ws a b (yO d a) (yO d b)
           (I (I 0 (yj d l0)) (yj d l1)) r xY yd:=by
         unfold yT
         have hpor':qv ls a.tt b.tt (if yd then I a.tt b.tt else U a.tt b.tt)=true:=by
           cases yd<;>simp only [↓reduceIte,J] at hz_eq ⊢<;>simpa [yG,ye,← hz_eq] using hpor_b
         have hfr':yQ M (if yd then I a.tt b.tt else U a.tt b.tt) ws=true:=by
           cases yd<;>simp only [↓reduceIte,J] at hz_eq ⊢<;>simpa [yG,ye,← hz_eq] using hfr
         simp only [hpor',jt,J,↓reduceIte,hfr']
         have hcond_pz0:F (U pz0 gd) gd=true:=jv.mpr hpz0_gd
         have hbase_eq:I (I (I (I 0 (yj d l0)) (yj d l1)) (yj d xY)) (if d then zs1 else zs0)=
             yO d nw|||yj d r:=by
           rw [hbase_cut,ye,jn]; cases d<;>rfl
         have hnw_eq:(⟨if yd then I a.tt b.tt else U a.tt b.tt,
             if yd then I a.lo b.lo else U a.lo b.lo,
             if yd then I a.hi b.hi else U a.hi b.hi,
             U (if yd then I a.lo b.lo else U a.lo b.lo) (jH (if yd then I a.lo b.lo else U a.lo b.lo) (if yd then I a.hi b.hi else U a.hi b.hi)),
             jH (if yd then I a.lo b.lo else U a.lo b.lo) (if yd then I a.hi b.hi else U a.hi b.hi),
             if yd then U a.a b.a else I a.a b.a,
             if yd then I a.b b.b else U a.b b.b,
             I (if yd then U a.a b.a else I a.a b.a) (if yd then I a.b b.b else U a.b b.b)⟩:W)=nw:=by
           cases yd<;>simp [nw,hz_eq,zlo,zhi,zs1,zs0,za,zb,zc]
         have hz_if:(if yd then I a.tt b.tt else U a.tt b.tt)=z:=by
           cases yd<;>simp [hz_eq]
         have hpz0_if:js (xG pz (U a.c b.c)) (I (if yd then U a.a b.a else I a.a b.a) (if yd then I a.b b.b else U a.b b.b))=pz0:=by
           cases yd<;>rfl
         simp only [hpz0_if,hcond_pz0,jt,J,↓reduceIte]
         have hbase_if:I (I (I (I 0 (yj d l0)) (yj d l1)) (yj d xY))
             (if d then jH (if yd then I a.lo b.lo else U a.lo b.lo) (if yd then I a.hi b.hi else U a.hi b.hi)
              else U (if yd then I a.lo b.lo else U a.lo b.lo) (jH (if yd then I a.lo b.lo else U a.lo b.lo) (if yd then I a.hi b.hi else U a.hi b.hi)))=
             yO d nw|||yj d r:=by
           cases yd<;>simpa [zlo,zhi,zs1,zs0,yG,ye,zE] using hbase_eq
         rw [hnw_eq,hz_if,hbase_if]
         simp only [jU]
         cases hka:keepA<;>cases hkb:keepB<;>simp only [hka,hkb] at hcws_eq hcpz_eq
         · subst hcws_eq; subst hcpz_eq
           left; left; left
           have hle_b:jD (js ws.length 1) (k+3)=true:=xc.mpr (by change ws.length - 1<=k+3; simp at hlen_c; omega)
           have hcut_b:F (yO d nw|||yj d r) m60=true:=by simpa [jv,yF] using ay
           simp only [hle_b,hcut_b,xn,↓reduceIte]
           exact hmem_chk false (d&&F ws.length (k+3)) z pz0 (nw::r) hnc hwfc hfc (by simp)
             (fun h=>by have heq:=jv.mp (jI.mp h).2; simp; omega)
         · subst hcws_eq; subst hcpz_eq
           left; right
           have hle_b:jD ws.length (k+3)=true:=xc.mpr (by simp at hlen_c; omega)
           have hgd_b:F (U (js pz0 b.c) gd) gd=true:=jv.mpr hcpz_gd
           have hcut_b:F (I (yO d nw|||yj d r) (yO d b)) m60=true:=by
             rw [jv,ye,← ay,yF,yF]
             apply X; intro i; simp only [jz]
             cases (yO d nw).testBit i<;>cases (yj d r).testBit i<;>cases (yO d b).testBit i<;>rfl
           simp only [hle_b,hgd_b,hcut_b,xn,↓reduceIte]
           exact hmem_chk (d&&F ws.length (k+3)) (d&&F (jc ws.length) (k+3)) z (pz0 - b.c) (nw::b::r) hnc hwfc hfc
             (fun h=>G (by have heq:=jv.mp (jI.mp h).2; simp; omega))
             (fun h=>by have heq:=jv.mp (jI.mp h).2; simp; omega)
         · subst hcws_eq; subst hcpz_eq
           left; left; right
           have hle_b:jD ws.length (k+3)=true:=xc.mpr (by simp at hlen_c; omega)
           have hgd_b:F (U (js pz0 a.c) gd) gd=true:=jv.mpr hcpz_gd
           have hcut_b:F (I (yO d nw|||yj d r) (yO d a)) m60=true:=by
             rw [jv,ye,← ay,yF,yF]
             apply X; intro i; simp only [jz]
             cases (yO d nw).testBit i<;>cases (yj d r).testBit i<;>cases (yO d a).testBit i<;>rfl
           simp only [hle_b,hgd_b,hcut_b,xn,↓reduceIte]
           exact hmem_chk (d&&F ws.length (k+3)) (d&&F (jc ws.length) (k+3)) z (pz0 - a.c) (nw::a::r) hnc hwfc hfc
             (fun h=>G (by have heq:=jv.mp (jI.mp h).2; simp; omega))
             (fun h=>by have heq:=jv.mp (jI.mp h).2; simp; omega)
         · subst hcws_eq; subst hcpz_eq
           right
           have hle_b:jD (jc ws.length) (k+3)=true:=xc.mpr (by simp at hlen_c; omega)
           have hgd_b:F (U (js (js pz0 a.c) b.c) gd) gd=true:=jv.mpr hcpz_gd
           simp only [hle_b,hgd_b,xn,↓reduceIte]
           exact hmem_chk (d&&F (jc ws.length) (k+3)) (d&&F (jc (jc ws.length)) (k+3)) z ((pz0 - a.c) - b.c) (nw::a::b::r) hnc hwfc hfc
             (fun h=>G (by have heq:=jv.mp (jI.mp h).2; simp; omega))
             (fun h=>by have heq:=jv.mp (jI.mp h).2; simp; omega)
       have hmem_out:⟨z,nt,cpz,cws⟩∈yC M m60 gd d (k+3) ws.length ls nt pz ws ws [] 0:=by
         have htmp:⟨z,nt,cpz,cws⟩∈yC M m60 gd d (k+3) ws.length ls nt pz ws (l0++(a::(l1++(b::xY)))) [] 0:=by
           apply zw l0 [] 0 l1 xY ⟨z,nt,cpz,cws⟩
           have hrEq:qr (l0.reverse++[]) l1.reverse xY=r:=by simp [qr,r]
           rw [hrEq]
           cases yd
           · exact V hbin
           · exact G hbin
         rwa [← hws] at htmp
       exact ⟨⟨z,nt,cpz,cws⟩,hmem_out,zs',t',hle',ht'_le,hnc,hwfc,hstep_inv',hfc ▸ htl_por_trim⟩
     have hpor_pair:ls=0∨ls=wa.tt∨ls=wb.tt∨ls < z:=by
       rcases hpor_c with h0 | hm | hlt
       · exact V h0
       · simp only [H,N] at hm
         rcases hm with h | h
         · exact G (V h)
         · exact G (G (V h))
       · exact G (G (G hlt))
     unfold kidsL; simp only [qU]
     cases hnt:nt
     · simp only [xi,↓reduceIte]
       have ht0:t=0:=by simp [vS,hnt] at vo; omega
       have ht'0:t'=0:=by simp [t',ht0]
       have hcut0:F (yj false ws) (2^xJ.length - 1)=true:=
         jv.mpr (yn hp hnd hwf htr hle (V ht0))
       simp only [hcut0,↓reduceIte]
       have hcut_child:∀ (cws:L0 W),(cws.map W.tt).Nodup->(∀ w∈cws,WWF M xJ xL w)->
           (cws.map W.tt).toFinset=insert z xR->yj false cws=m60:=
         fun cws hnc hwfc hfc=>yn hp hnc hwfc (hfc ▸ htl_tr) hle' (V ht'0)
       obtain ⟨l0,l1,xY,hws | hws⟩:=zZ hwa_in hwb_in hwab
       · simpa only [m60,gd,hnt] using go hws hs hz hpor_pair hcut_child
       · simpa only [m60,gd,hnt] using go hws (by rw [hs,xu]) (zP M wa.tt wb.tt ▸ hz) (by tauto) hcut_child
     · simp only [jt,J,↓reduceIte]
       split_ifs with htight hcut0
       · have hlen_t:ws.length=k+4:=jv.mp htight
         have hcut_child:∀ (cws:L0 W),(cws.map W.tt).Nodup->(∀ w∈cws,WWF M xJ xL w)->
             (cws.map W.tt).toFinset=insert z xR->yj false cws=m60:=by
           intro cws hnc hwfc hfc
           have hwr:ws.length<=xR.card+2:=by
             rw [← jm W.tt,← jb hnd,hs]
             have h1:=jC ({wa.tt,wb.tt}:F0 ℕ) xR
             have h2:=jG wa.tt {wb.tt}; simp at h2; omega
           have hclen:cws.length=k+3:=by
             rw [← jm W.tt,← jb hnc,hfc,O hzr]; omega
           exact yn hp hnc hwfc (hfc ▸ htl_tr) hle' (G hclen)
         obtain ⟨l0,l1,xY,hws | hws⟩:=zZ hwa_in hwb_in hwab
         · simpa only [m60,gd,hnt] using go hws hs hz hpor_pair hcut_child
         · simpa only [m60,gd,hnt] using go hws (by rw [hs,xu]) (zP M wa.tt wb.tt ▸ hz) (by tauto) hcut_child
       · exfalso
         have h0:=yn hp hnd hwf htr hle (G (jv.mp htight))
         simp [h0] at hcut0
       · obtain ⟨l0,l1,xY,hws | hws⟩:=zZ hwa_in hwb_in hwab
         · obtain ⟨c,hc,rest_ex⟩:=go hws hs hz hpor_pair (fun _ _ hwfc hfc=>yU hp hwfc (hfc ▸ htl_tr))
           exact ⟨c,List.mem_append_left _ (by simpa only [m60,gd,hnt] using hc),rest_ex⟩
         · obtain ⟨c,hc,rest_ex⟩:=go hws (by rw [hs,xu]) (zP M wa.tt wb.tt ▸ hz) (by tauto)
             (fun _ _ hwfc hfc=>yU hp hwfc (hfc ▸ htl_tr))
           exact ⟨c,List.mem_append_left _ (by simpa only [m60,gd,hnt] using hc),rest_ex⟩
   | true=>
     rcases zh with ⟨ht1,s',⟨A,xR,⟨a_tt,rfl,hz⟩,hpor_c,hout,hs,rfl⟩,htl_por⟩
     have hnt_t:nt=true:=by
       cases nt
       · simp [vS] at vo; omega
       · rfl
     subst hnt_t
     have htl_por_trim:=vU htl_por
     let t':=min (t - 1) zs'.length
     have ht'_le:t'<=vS xS xS (k+2):=by
       cases xS<;>simp only [vS,↓reduceIte,J] at vo ⊢<;>omega
     have htl_tr:=yp htl_por_trim
     have hzr:z∉xR:=fun hm=>hout (hs ▸ jj _ hm)
     have htr_card:=yc htl_tr
     rw [O hzr] at htr_card
     have hmem_chk:∀ (vY vX:B0) (cls cpz:ℕ) (cws:L0 W),
         (cws.map W.tt).Nodup->(∀ w∈cws,WWF M xJ xL w)->
         (cws.map W.tt).toFinset=insert z xR->
         (vY=true->t'=0∨cws.length=k+3)->(vX=true->cws.length=k+2)->
         ⟨cls,xS,cpz,cws⟩∈vv m60 vY vX cls xS cpz cws:=by
       intro vY vX cls cpz cws hnc hwfc hfc hT hS
       unfold vv; cases vY
       · simp only [J,↓reduceIte]
         cases vX
         · simp
         · have hd:=vq hp hnc hwfc (hfc ▸ htl_tr) hle' (hS rfl)
           simp [hd,m60]
       · have h0:=yn hp hnc hwfc (hfc ▸ htl_tr) hle' (hT rfl)
         simp [h0,m60]
     have ha_mem:a_tt∈ws.map W.tt:=jq.mp (hs ▸ jx _ (by simp))
     obtain ⟨a,ha_in,rfl⟩:=jA.mp ha_mem
     have hz_props:=Y.mp hz
     have hzeq:z=M^^^a.tt:=N.mp hz_props.1
     have hws_le:ws.length<=k+3:=by
       rw [← jm W.tt,← jb hnd,hs]
       have:=jC ({a.tt}:F0 ℕ) xR; rw [jk] at this; omega
     have hfr:yQ M z ws=true:=
       zo hz_props.2.1 hz_props.2.2 (fun hm=>hout (jq.mpr hm))
     have hpor_u:zA ls a.tt z=true:=az ls a.tt z (by
       rcases hpor_c with h0 | hm | hlt
       · exact V h0
       · exact G (V (N.mp hm))
       · exact G (G hlt))
     obtain ⟨l0,xY,hws⟩:=List.append_of_mem ha_in
     let r:=l0++xY
     have hperm:ws.Perm (a::r):=by rw [hws]; exact List.perm_middle
     have hnd_ar:((a::r).map W.tt).Nodup:=(hperm.map W.tt).nodup_iff.mp hnd
     have ha_nr:a.tt∉r.map W.tt:=(jd.mp hnd_ar).1
     have hr_nd:(r.map W.tt).Nodup:=(jd.mp hnd_ar).2
     have hr_len:ws.length=r.length+1:=by simpa using hperm.length_eq
     have hwf_a:WWF M xJ xL a:=hwf a ha_in
     have hwf_r:∀ w∈r,WWF M xJ xL w:=fun w hw=>hwf w (hperm.mem_iff.mpr (by simp [hw]))
     let nw:W:=⟨z,m60^^^a.lo,m60^^^a.hi,a.hi&&&a.s1,a.s1,a.b,a.a,a.c⟩
     have hwf_nw:WWF M xJ xL nw:=by
       subst hzeq
       exact aw (fun pq h=>⟨(hp pq h).1,(hp pq h).2.2.1⟩) (fun p h=>(hL_ok p h).1) hwf_a
     have henne:∀ v,v∈r.map W.tt↔v∈xR∧v≠a.tt:=by
       intro v
       have hbase:(ws.map W.tt).toFinset=insert a.tt (r.map W.tt).toFinset:=by
         ext x; simp [(hperm.map W.tt).mem_iff]
       have he:v∈insert a.tt (r.map W.tt).toFinset↔v∈({a.tt}:F0 ℕ) ∪ xR:=by rw [← hbase,← hs]
       simp only [H,xj,N,jq] at he
       constructor
       · intro hv; have hne:v≠a.tt:=fun h=>ha_nr (h ▸ hv)
         rcases he.mp (G hv) with h1 | hr
         · exact absurd h1 hne
         · exact ⟨hr,hne⟩
       · rintro ⟨hv,hne⟩
         rcases he.mpr (G hv) with h1 | hr
         · exact absurd h1 hne
         · exact hr
     let keepA:B0:=decide (a.tt∈xR)
     have hli:=zi (nw:=nw) (fun p h=>(hL_ok p h).1) hwf_a hzeq rfl hz hperm yw hge32 keepA
     have hstep_inv:=hli.1
     have hpz0_lt:=hli.2.1
     have hz_nr:z∉r.map W.tt:=fun hm=>hzr (henne z |>.mp hm).1
     have hz_na:z≠a.tt:=fun he=>hout (hs ▸ by simp [he])
     let cws:=if keepA then nw::a::r else nw::r
     let cpz:=if keepA then (pz - a.c) - a.c else pz - a.c
     have hnd_c:(cws.map W.tt).Nodup:=by
       cases hka:keepA<;>simp only [cws,hka,↓reduceIte,J]
       · exact jd.mpr ⟨hz_nr,hr_nd⟩
       · exact jd.mpr ⟨by simp [nw,hz_na,hz_nr],jd.mpr ⟨ha_nr,hr_nd⟩⟩
     have hwfc:∀ w∈cws,WWF M xJ xL w:=by
       cases hka:keepA<;>simp only [cws,hka,↓reduceIte,J]
       · intro w hw; rcases je.mp hw with rfl | hw; exact hwf_nw; exact hwf_r w hw
       · intro w hw; rcases je.mp hw with rfl | hw; exact hwf_nw; rcases je.mp hw with rfl | hw; exact hwf_a; exact hwf_r w hw
     have hfc:(cws.map W.tt).toFinset=insert z xR:=by
       cases hka:keepA<;>simp only [cws,hka,↓reduceIte,J]
       · have ha':a.tt∉xR:=by simpa [keepA] using hka
         ext v; simp only [jw,jT,H,jq,henne,nw]
         constructor
         · rintro (rfl | ⟨hv,_⟩); exact V rfl; exact G hv
         · rintro (rfl | hv); exact V rfl; exact G ⟨hv,fun h=>ha' (h ▸ hv)⟩
       · have ha':a.tt∈xR:=by simpa [keepA] using hka
         ext v; simp only [jw,jT,H,jq,henne,nw]
         constructor
         · rintro (rfl | rfl | ⟨hv,_⟩); exact V rfl; exact G ha'; exact G hv
         · rintro (rfl | hv); exact V rfl
           by_cases h1:v=a.tt
           · exact G (V h1)
           · exact G (G ⟨hv,h1⟩)
     have hlen_c:cws.length<=k+3:=by
       rw [← jm W.tt,← jb hnd_c,hfc,O hzr]; omega
     have hcpz_gd:cpz&&&gd=gd:=va hL_ok hnd_c hwfc hstep_inv (hfc ▸ htl_tr) hle' ht'_le
     have hpz0_gd:(pz - a.c)&&&gd=gd:=by
       rw [yA xL.length (pz - a.c) hpz0_lt]
       intro l hl
       have h32c:=(yA xL.length cpz hstep_inv.1).mp hcpz_gd l hl
       cases hka:keepA<;>simp only [cpz,hka,↓reduceIte,J] at h32c
       · exact h32c
       · have hac_bl:=yr hwf_a
         have hsa:=xX xL.length (pz - a.c) a.c hpz0_lt hac_bl.1
           (fun j hj=>by rw [(hli.2.2 j hj).2]; have:=hge32 j hj; have:=(hac_bl.2 j hj).1; omega)
         rw [hsa.2 l hl] at h32c; omega
     have ay:yj true cws=m60:=yU hp hwfc (hfc ▸ htl_tr)
     have hbase_cut:I (I 0 (yj true l0)) (yj true xY)=yj true r:=by
       simp [r,zI]
     have hun:⟨z,xS,cpz,cws⟩∈vp xS M m60 gd (k+3) ws.length ls pz ws a (I 0 (yj true l0)) r xY:=by
       unfold vp
       have hpor':zA ls a.tt (jH M a.tt)=true:=by simpa [zE,← hzeq] using hpor_u
       have hpz0':F (U (js pz a.c) gd) gd=true:=jv.mpr hpz0_gd
       have hfr':yQ M (jH M a.tt) ws=true:=by simpa [zE,← hzeq] using hfr
       simp only [hpor',jt,J,↓reduceIte,hpz0',hfr',jU]
       have hnw_eq:(⟨jH M a.tt,jH m60 a.lo,jH m60 a.hi,U a.hi a.s1,a.s1,a.b,a.a,a.c⟩:W)=nw:=by
         simp [nw,hzeq]
       have hbase_eq:I (I (I 0 (yj true l0)) (yj true xY)) a.s1=yO true nw|||yj true r:=by
         rw [hbase_cut,ye,jn]; rfl
       rw [hnw_eq,hbase_eq,show jH M a.tt=z from hzeq.symm]
       cases hka:keepA<;>simp only [cws,cpz,hka,↓reduceIte,J] at hnd_c hwfc hfc hlen_c hcpz_gd ay ⊢
       · left
         have hle_b:jD ws.length (k+3)=true:=xc.mpr hws_le
         have hcut_b:F (yO true nw|||yj true r) m60=true:=by simpa [jv,yF] using ay
         simp only [hle_b,hcut_b,xn,↓reduceIte]
         exact hmem_chk (!xS||F ws.length (k+3)) (xS&&F (jc ws.length) (k+3)) z (pz - a.c) (nw::r) hnd_c hwfc hfc
           (fun h=>by
                        cases xS<;>simp only [xi,jt,Bool.false_or,Bool.true_or,vS,↓reduceIte,J] at h vo ht'_le ⊢
                        · left; omega
                        · right; have heq:=jv.mp h; simp; omega)
           (fun h=>by have heq:=jv.mp (jI.mp h).2; simp; omega)
       · right
         have hle_b:jD (jc ws.length) (k+3)=true:=xc.mpr (by simp at hlen_c; omega)
         have hgd_b:F (U (js (js pz a.c) a.c) gd) gd=true:=jv.mpr hcpz_gd
         simp only [hle_b,hgd_b,xn,↓reduceIte]
         exact hmem_chk (!xS||F (jc ws.length) (k+3)) (xS&&F (jc (jc ws.length)) (k+3)) z ((pz - a.c) - a.c) (nw::a::r) hnd_c hwfc hfc
           (fun h=>by
                        cases xS<;>simp only [xi,jt,Bool.false_or,Bool.true_or,vS,↓reduceIte,J] at h vo ht'_le ⊢
                        · left; omega
                        · right; have heq:=jv.mp h; simp; omega)
           (fun h=>by have heq:=jv.mp (jI.mp h).2; simp; omega)
     have hmem_un:⟨z,xS,cpz,cws⟩∈zH xS M m60 gd (k+3) ws.length ls pz ws ws [] 0:=by
       have htmp:⟨z,xS,cpz,cws⟩∈zH xS M m60 gd (k+3) ws.length ls pz ws (l0++(a::xY)) [] 0:=by
         apply qw l0 [] 0 xY ⟨z,xS,cpz,cws⟩
         simpa [r] using hun
       rwa [← hws] at htmp
     unfold kidsL; simp only [qU,jt,J,↓reduceIte]
     have hne_cap:F ws.length (k+4)=false:=by
       cases hb:F ws.length (k+4)
       · rfl
       · have:=jv.mp hb; omega
     simp only [hne_cap,J,↓reduceIte]
     exact ⟨⟨z,xS,cpz,cws⟩,List.mem_append_right _ hmem_un,zs',t',hle',ht'_le,hnd_c,hwfc,hstep_inv,hfc ▸ htl_por_trim⟩
theorem qo {xS:B0} {M xK:ℕ} {yM:ℕ->F0 ℕ}
   {xJ:L0 (ℕ × ℕ)} {xL:L0 (ℕ × ℕ)}
   (ht0:xK≠0) (ht1:xK≠M)
   (hp:∀ pq∈xJ,M.testBit pq.1=true∧xK.testBit pq.1=true∧
                       M.testBit pq.2=true∧xK.testBit pq.2=false)
   (hL_ok:∀ p∈xL,p.1&&&M=p.1∧xK&&&p.1≠0∧xK&&&p.1≠p.1∧
     1<=p.2∧¬ yi (yl p.1) (yR p.1) (xK&&&p.1) (p.2 - 1) (qn xS p.2) (yM p.1)):
   ∀ (k ls:ℕ) (nt:B0) (pz t:ℕ) (zs:L0 (B0 × ℕ)) (ws:L0 W),
     (ws.map W.tt).Nodup->(∀ w∈ws,WWF M xJ xL w)->
     yX xS yM xL k nt pz ws->
     yI (yl M) (yR M) xK ls zs t (ws.map W.tt).toFinset->
     zs.length<=k->t<=vS xS nt k->
     noptF xS M xK (M^^^xK) (2^xJ.length - 1) (xW xL.length) k ls nt pz ws=true:=by
 intro k; induction k with
 | zero=>
   intro ls nt pz t zs ws hnd _ _ zh hle _
   have hz0:zs=[]:=jX (by omega)
   subst hz0
   obtain ⟨x,rfl,hx⟩:=yS hnd zh
   simp [noptF,qm,hx]
 | succ k ih=>
   cases k with
   | zero=>
     intro ls nt pz t zs ws hnd _ _ zh hle vo
     have hnt0:nt=false->t=0:=fun h=>by simp [vS,h] at vo; omega
     exact vL hnd hnt0 (yp zh) hle
   | succ k=>
     cases k with
     | zero=>
       intro ls nt pz t zs ws hnd hwf _ zh hle vo
       have hnt0:nt=false->t=0:=fun h=>by simp [vS,h] at vo; omega
       exact zW hnd (fun w hw=>(hwf w hw).sub) ht0 ht1 hnt0 (yp zh) hle
     | succ k=>
       intro ls nt pz t zs ws hnd hwf yw zh hle vo
       change qL xS M xK (2^xJ.length - 1) (xW xL.length) (k+2)
         (noptF xS M xK (M^^^xK) (2^xJ.length - 1) (xW xL.length) (k+2)) ls nt pz ws=true
       have hst:=qM xS M xK (2^xJ.length - 1) (xW xL.length) (k+2)
         (noptF xS M xK (M^^^xK) (2^xJ.length - 1) (xW xL.length) (k+2)) ⟨ls,nt,pz,ws⟩
       rw [hst,jE]
       by_cases hg:ws.map W.tt=[xK]
       · left; simp [qm,hg]
       · right; rw [jQ]
         obtain ⟨c,hc,zs',t',hle',ht'_le,hnc,hwfc,hinvc,hporc⟩:=
           qR hp hL_ok hnd hwf yw zh hle vo hg
         exact ⟨c,hc,ih c.ls c.nt c.pz t' zs' c.ws hnc hwfc hinvc hporc hle' ht'_le⟩
lemma zJ (tt:ℕ) (xL:L0 (ℕ × ℕ)):
   zF (vj tt xL) xL.length (fun l=>tt&&&(xL.getD l (0,0)).1=0):=by
 induction xL with
 | nil=>exact ⟨by simp [vj],fun l hl=>by simp at hl⟩
 | cons p xR ih=>
   unfold vj
   have hbit:(if F (U tt p.1) 0 then 1 else 0)<=1:=by split_ifs<;>decide
   refine ⟨?_,fun l hl=>?_⟩
   · simp only [ja,jM,jL]; have:=ih.1; omega
   · cases l with
     | zero=>
       rw [yv]; simp only [xt]
       have hm:((if F (U tt p.1) 0 then 1 else 0)+64*vj tt xR) % 64=
           (if F (U tt p.1) 0 then 1 else 0):=by omega
       rw [hm]; refine ⟨hbit,fun he=>?_⟩
       simpa [jv,yG] using he
     | succ l=>
       rw [yy]
       have hd:((if F (U tt p.1) 0 then 1 else 0)+64*vj tt xR) / 64=
           vj tt xR:=by omega
       rw [hd]; simpa [xr] using ih.2 l (jN hl)
lemma zK (tt:ℕ) (xL:L0 (ℕ × ℕ)):
   zF (vx tt xL) xL.length (fun l=>tt&&&(xL.getD l (0,0)).1=(xL.getD l (0,0)).1):=by
 induction xL with
 | nil=>exact ⟨by simp [vx],fun l hl=>by simp at hl⟩
 | cons p xR ih=>
   unfold vx
   have hbit:(if F (U tt p.1) p.1 then 1 else 0)<=1:=by split_ifs<;>decide
   refine ⟨?_,fun l hl=>?_⟩
   · simp only [ja,jM,jL]; have:=ih.1; omega
   · cases l with
     | zero=>
       rw [yv]; simp only [xt]
       have hm:((if F (U tt p.1) p.1 then 1 else 0)+64*vx tt xR) % 64=
           (if F (U tt p.1) p.1 then 1 else 0):=by omega
       rw [hm]; refine ⟨hbit,fun he=>?_⟩
       simpa [jv,yG] using he
     | succ l=>
       rw [yy]
       have hd:((if F (U tt p.1) p.1 then 1 else 0)+64*vx tt xR) / 64=
           vx tt xR:=by omega
       rw [hd]; simpa [xr] using ih.2 l (jN hl)
lemma qS {M:ℕ} {xJ:L0 (ℕ × ℕ)} {xL:L0 (ℕ × ℕ)}
   {ws:L0 W} (hwf:∀ w∈ws,WWF M xJ xL w) (hlen:ws.length<=63):
   sumC ws < 64^xL.length∧
   ∀ l < xL.length,xO (sumC ws) l=xV ws l∧xV ws l<=ws.length:=by
 induction ws with
 | nil=>
   exact ⟨Nat.pos_of_ne_zero (by positivity),fun l _=>⟨by simp [sumC,xV,ve],by simp [xV]⟩⟩
 | cons w xR ih=>
   have hwf_w:=hwf w (by simp)
   have hwf_r:∀ x∈xR,WWF M xJ xL x:=fun x hx=>hwf x (jK _ hx)
   have ⟨hlt_r,hl_r⟩:=ih hwf_r (by simp only [ja] at hlen; omega)
   have hc_bl:=yr hwf_w
   have hadd:=vr xL.length w.c (sumC xR) hc_bl.1 hlt_r (fun l hl=>by
     have:=(hc_bl.2 l hl).1; have:=(hl_r l hl).1; have:=(hl_r l hl).2
     simp only [ja] at hlen; omega)
   refine ⟨hadd.1,fun l hl=>?_⟩
   change xO (w.c+sumC xR) l=xO w.c l+xV xR l∧
     xO w.c l+xV xR l<=xR.length+1
   rw [hadd.2 l hl,(hl_r l hl).1]
   have:=(hc_bl.2 l hl).1; have:=(hl_r l hl).2
   exact ⟨rfl,by omega⟩
lemma qP {M:ℕ} {xJ:L0 (ℕ × ℕ)} {xL:L0 (ℕ × ℕ)} {w:W}
   (h:qO M xJ xL w=true):WWF M xJ xL w:=by
 unfold qO at h
 simp only [xk,xh,jv,yG,ye,zE] at h
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hsub,_⟩,_⟩,hlo⟩,hhi⟩,hs1⟩,hs0⟩,ha⟩,hb⟩,hc⟩:=h
 refine ⟨hsub,hlo,hhi,hs1,hs0,?_,?_,hc⟩
 · rw [ha]; exact zJ w.tt xL
 · rw [hb]; exact zK w.tt xL
def avMOf (yz:L0 ℕ) (M:ℕ):F0 ℕ:=
 (yz.map (·&&&M)).toFinset.filter (fun w=>w≠0∧w≠M)
def fastSwap (i j w : ℕ) : ℕ :=
  bif w.testBit i == w.testBit j then w else Nat.xor w (Nat.lor (Nat.pow 2 i) (Nat.pow 2 j))

theorem fastSwapEq (i j w : ℕ) : fastSwap i j w = yL i j w := by
  simp [fastSwap, yL, Bool.cond_eq_ite, beq_iff_eq]

def fastPerm : L0 (ℕ × ℕ) → ℕ → ℕ
 | [], w => w
 | (i,j) :: swaps, w => fastSwap i j (fastPerm swaps w)

theorem fastPermEq (swaps : L0 (ℕ × ℕ)) (w : ℕ) :
    fastPerm swaps w = permGateWord swaps w := by
  induction swaps with
  | nil => rfl
  | cons p tail ih =>
    obtain ⟨i,j⟩ := p
    simp only [fastPerm, permGateWord, fastSwapEq, ih]

def availableWords (yz : L0 ℕ) (M : ℕ) : L0 ℕ :=
  (yz.map (fun x => U x M)).filter (fun w => !F w 0 && !F w M)

theorem availableWordsMem {yz : L0 ℕ} {M x : ℕ} :
    x ∈ availableWords yz M ↔ x ∈ avMOf yz M := by
  simp only [availableWords, avMOf, List.mem_filter, Finset.mem_filter,
    List.mem_toFinset, Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, Nat.beq_eq, yG]

def permWords (swaps : L0 (ℕ × ℕ)) (yz : L0 ℕ) (M : ℕ) : L0 ℕ :=
  (availableWords yz M).map (fastPerm swaps)

theorem permWordsMem {swaps : L0 (ℕ × ℕ)} {yz : L0 ℕ} {M x : ℕ} :
    x ∈ permWords swaps yz M ↔ x ∈ (avMOf yz M).image (permGateWord swaps) := by
  simp only [permWords, List.mem_map, Finset.mem_image, availableWordsMem, fastPermEq]

def checkPermInputs (swaps : L0 (ℕ × ℕ)) (yz : L0 ℕ) (src dst : ℕ) : B0 :=
  let moved := permWords swaps yz dst
  let want := availableWords yz src
  moved.all want.contains && want.all moved.contains

theorem permInputsChecked {swaps : L0 (ℕ × ℕ)} {yz : L0 ℕ} {src dst : ℕ}
    (h : checkPermInputs swaps yz src dst = true) :
    (avMOf yz dst).image (permGateWord swaps) = avMOf yz src := by
  obtain ⟨hl, hr⟩ := Bool.and_eq_true_iff.mp h
  ext w
  rw [← permWordsMem, ← availableWordsMem]
  exact ⟨fun x => List.contains_iff_mem.mp (List.all_eq_true.mp hl w x),
    fun x => List.contains_iff_mem.mp (List.all_eq_true.mp hr w x)⟩

theorem vA (xS:B0) {NM xP xM:ℕ} {yz:L0 ℕ}
   (hCELL:xP=2^NM - 1)
   {M xK ngoal m60 xQ binit K:ℕ} {xL:L0 (ℕ × ℕ)} {inpw:L0 W}
   (hchk:checkNode NM xP xM yz M xK ngoal m60 xQ binit K xL inpw=true)
   (hL:∀ p∈xL,¬ yi (yl p.1) (yR p.1) (xM&&&p.1) (p.2 - 1) (qn xS p.2) (avMOf yz p.1))
   (hRoots:((inpw.sublists.filter (okRoot m60 xQ binit K)).map (fun l=>(⟨0,true,js binit (sumC l),l⟩:St))).all
     (fun s=>!noptF xS M xK ngoal m60 xQ K s.ls s.nt s.pz s.ws)=true):
   ¬ yi (yl M) (yR M) (xM&&&M) K (vS xS true K) (avMOf yz M):=by
 have testBit_CELL:∀ r:ℕ,xP.testBit r=decide (r < NM):=fun r=>by
   rw [hCELL,ji]
 unfold checkNode at hchk
 simp only [xk,xh,jv,xc,yG,zE,
   decide_eq_true_eq,xm,jE,List.contains_iff_mem,ak] at hchk
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub,ht_eq⟩,ht0_b⟩,ht1_b⟩,hngoal⟩,hm60⟩,hguard⟩,hbinit⟩,hK15⟩,hL_chk⟩,hnd_inpw⟩,hwf_inpw⟩,hcov_inpw⟩,hsub_inpw⟩:=hchk
 have ht0:xK≠0:=fun he=>by simp [he] at ht0_b
 have ht1:xK≠M:=fun he=>by simp [he] at ht1_b
 let xJ:=zf M xK (xH NM)
 have hpairs:∀ pq∈xJ,M.testBit pq.1=true∧xK.testBit pq.1=true∧
     M.testBit pq.2=true∧xK.testBit pq.2=false:=qB M xK (xH NM)
 have hL_props:∀ p∈xL,p.1&&&M=p.1∧xK&&&p.1≠0∧xK&&&p.1≠p.1∧
     1<=p.2∧¬ yi (yl p.1) (yR p.1) (xK&&&p.1) (p.2 - 1) (qn xS p.2) (avMOf yz p.1):=by
   intro p hp
   obtain ⟨⟨⟨⟨hp_sub,htp0⟩,htp1⟩,hp1⟩,_⟩:=hL_chk p hp
   have htp_eq:xK&&&p.1=xM&&&p.1:=by
     rw [ht_eq,jF,jr M p.1,hp_sub]
   refine ⟨hp_sub,?_,?_,hp1,?_⟩
   · rw [htp_eq]; intro he; simp [he] at htp0
   · rw [htp_eq]; intro he; simp [he] at htp1
   · rw [htp_eq]; exact hL p hp
 have hL_bnd:∀ p∈xL,1<=p.2∧p.2<=31:=by
   intro p hp; have hc:=hL_chk p hp; exact ⟨hc.1.2,hc.2⟩
 intro hb
 rw [← ht_eq] at hb
 obtain ⟨zs,hzs_le,S,hS_sub,zh⟩:=qq hb
 let l:=inpw.filter (fun w=>decide (w.tt∈S))
 have hl_sub:l∈inpw.sublists:=List.mem_sublists.mpr List.filter_sublist
 have hl_nd:(l.map W.tt).Nodup:=
   hnd_inpw.sublist (List.Sublist.map W.tt List.filter_sublist)
 have hwf_l:∀ w∈l,WWF M xJ xL w:=fun w hw=>
   qP (hwf_inpw w (xg.mp hw).1)
 have hl_fs:(l.map W.tt).toFinset=S:=by
   ext x; simp only [l,jq,jA,xg,decide_eq_true_eq]
   constructor
   · rintro ⟨w,⟨_,hwS⟩,rfl⟩; exact hwS
   · intro hxS
     have hx_av:=hS_sub hxS
     simp only [avMOf,Y,jq,jA] at hx_av
     rcases hx_av with ⟨⟨u,hu_in,rfl⟩,hx0,hx1⟩
     rcases hcov_inpw u hu_in with (h0 | h1) | hmem
     · exact absurd h0 hx0
     · exact absurd h1 hx1
     · obtain ⟨w,hw_in,hw_tt⟩:=jA.mp hmem
       exact ⟨w,⟨hw_in,hw_tt.symm ▸ hxS⟩,hw_tt⟩
 have hpor':yI (yl M) (yR M) xK 0 zs (vS xS true K) (l.map W.tt).toFinset:=hl_fs ▸ zh
 have htr':=yp hpor'
 have hcard_l:l.length<=K+1:=by
   have:=yc htr'
   rw [jb hl_nd,jm] at this; omega
 have hbi:=zv K xL hK15 hL_bnd
 have hsc:=qS hwf_l (by omega)
 have hsub_bi:=xX xL.length (yK K xL) (sumC l) hbi.1 hsc.1 (fun idx hidx=>by
   have hmem:xL.getD idx (0,0)∈xL:=by
     rw [jh,jJ hidx]; exact ju hidx
   have:=hL_bnd _ hmem
   rw [hbi.2 idx hidx,(hsc.2 idx hidx).1]; have:=(hsc.2 idx hidx).2; omega)
 have hinv_l:yX xS (avMOf yz) xL K true (binit - sumC l) l:=by
   rw [hbinit]
   refine ⟨hsub_bi.1,fun idx hidx=>?_⟩
   have hmem:xL.getD idx (0,0)∈xL:=by
     rw [jh,jJ hidx]; exact ju hidx
   have hlp:=hL_props _ hmem
   have hlb:=hL_bnd _ hmem
   rw [hsub_bi.2 idx hidx,hbi.2 idx hidx,(hsc.2 idx hidx).1]
   have hsl:=(hsc.2 idx hidx).2
   refine ⟨by omega,0,0,avMOf yz (xL.getD idx (0,0)).1,by cases xS<;>simp [vM],Finset.Subset.refl _,?_,by omega⟩
   intro w hw
   have hw_inpw:w∈inpw:=(xg.mp hw).1
   obtain ⟨u,hu_in,hu_eq⟩:=jA.mp (hsub_inpw w hw_inpw)
   have hwm:w.tt&&&(xL.getD idx (0,0)).1=u&&&(xL.getD idx (0,0)).1:=by
     rw [← hu_eq,jF,jr M _,hlp.1]
   rw [hwm]
   by_cases h0:u&&&(xL.getD idx (0,0)).1=0
   · exact V h0
   · by_cases h1:u&&&(xL.getD idx (0,0)).1=(xL.getD idx (0,0)).1
     · exact G (V h1)
     · exact G (G (Y.mpr ⟨jq.mpr (jA.mpr ⟨u,hu_in,rfl⟩),h0,h1⟩))
 have hgd_l:(binit - sumC l)&&&xQ=xQ:=by
   rw [hguard]; exact va hL_props hl_nd hwf_l hinv_l htr' hzs_le (le_refl _)
 have hne:l.isEmpty=false:=by
   cases hl:l
   · exfalso
     have h1:=yU hpairs hwf_l htr'
     rw [hl,vn] at h1
     have hp_pos:0 < xJ.length:=by
       have hpos:∃ b < NM,M.testBit b=true∧xK.testBit b=true:=by
         by_contra hall; push Not at hall
         apply ht0; apply X; intro b
         rw [Nat.zero_testBit]
         by_cases hb':b < NM
         · by_cases hMb:M.testBit b=true
           · exact xz.mpr (hall b hb' hMb)
           · have hm0:M.testBit b=false:=xz.mpr hMb
             rw [ht_eq,jy,hm0,xD]
         · have hMb:M.testBit b=false:=by
             have:=congrArg (fun n=>n.testBit b) hM_sub
             rw [jy,testBit_CELL] at this; simp [hb'] at this; exact this
           rw [ht_eq,jy,hMb,xD]
       have hneg:∃ b < NM,M.testBit b=true∧xK.testBit b=false:=by
         by_contra hall; push Not at hall
         apply ht1; apply X; intro b
         by_cases hb':b < NM
         · by_cases hMb:M.testBit b=true
           · have htb:xK.testBit b=true:=by
               cases h:xK.testBit b
               · exact absurd h (hall b hb' hMb)
               · rfl
             rw [htb,hMb]
           · have hm0:M.testBit b=false:=xz.mpr hMb
             rw [ht_eq,jy,hm0,xD]
         · have hMb:M.testBit b=false:=by
             have:=congrArg (fun n=>n.testBit b) hM_sub
             rw [jy,testBit_CELL] at this; simp [hb'] at this; exact this
           rw [ht_eq,jy,hMb,xD]
       obtain ⟨p,hp1,hp2,hp3⟩:=hpos
       obtain ⟨q,hq1,hq2,hq3⟩:=hneg
       have hmem:(p,q)∈xJ:=by
         simp only [xJ,zf,List.mem_flatMap,jA,xg,List.mem_range,
           xk,xh]
         exact ⟨p,⟨hp1,hp2,hp3⟩,q,⟨hq1,hq2,hq3⟩,rfl⟩
       exact List.length_pos_of_mem hmem
     have hpow:1 < 2^xJ.length:=Nat.one_lt_pow (Nat.ne_of_gt hp_pos) (by decide)
     omega
   · rfl
 have hok:okRoot m60 xQ binit K l=true:=by
   unfold okRoot
   simp only [hne,xi,Bool.true_and,xk,xc,jv,yG]
   refine ⟨⟨⟨hcard_l,hgd_l⟩,?_⟩,?_⟩
   · rw [hm60]
     cases hlen:F l.length (K+1)
     · simp only [xi]; exact yU hpairs hwf_l htr'
     · simp only [jt]; exact yn hpairs hl_nd hwf_l htr' hzs_le (G (jv.mp hlen))
   · split_ifs with h
     · rw [hm60]; exact vq hpairs hl_nd hwf_l htr' hzs_le h
     · rfl
 have hl_root:l∈inpw.sublists.filter (okRoot m60 xQ binit K):=xg.mpr ⟨hl_sub,hok⟩
 have h1:=qo ht0 ht1 hpairs hL_props K 0 true (binit - sumC l) (vS xS true K) zs l hl_nd hwf_l hinv_l hpor' hzs_le (le_refl _)
 rw [← hngoal,← hm60,← hguard] at h1
 have h2:=xm.mp hRoots ⟨0,true,js binit (sumC l),l⟩ (jA.mpr ⟨l,hl_root,rfl⟩)
 change !noptF xS M xK ngoal m60 xQ K 0 true (binit - sumC l) l=true at h2
 rw [h1] at h2; exact Bool.noConfusion h2
structure SupportCut where
 mask : ℕ
 cap : ℕ
 wires : List ℕ

def applicable (k : ℕ) (ws : List W) (c : SupportCut) : Bool :=
 let s := (ws.map W.tt).toFinset
 let m := c.mask
 let av := avMOf c.wires m
 decide ((∀ w ∈ s, (w &&& m) = 0 ∨ (w &&& m) = m ∨ (w &&& m) ∈ av) ∧
   k ≤ c.cap + (s.filter (fun w => xU m w = true)).card)

def validCut (u : Bool) (target m : ℕ) (c : SupportCut) : Prop :=
 c.mask &&& m = c.mask ∧ target &&& c.mask ≠ 0 ∧ target &&& c.mask ≠ c.mask ∧
 ¬yi (yl c.mask) (yR c.mask) (target &&& c.mask) c.cap (vS u true c.cap)
    (avMOf c.wires c.mask)

theorem coveredLive {u : Bool} {target m k : ℕ} {ws : List W} {cuts : List SupportCut}
    (good : ∀ c ∈ cuts, validCut u target m c)
    (hit : cuts.any (applicable k ws) = true)
    {zs : List (Bool × ℕ)} {t : ℕ} (hz : zs.length ≤ k) (ht : t ≤ vS u true k)
    (trace : xT (yl m) (yR m) target zs t (ws.map W.tt).toFinset) : False := by
 obtain ⟨c, hc, ok⟩ := List.any_eq_true.mp hit
 obtain ⟨hm, hp, hn, lower⟩ := good c hc
 unfold applicable at ok
 obtain ⟨hav, hbudget⟩ := of_decide_eq_true ok
 obtain ⟨n, hsmall, hb⟩ := vO hm hp hn zs t _ (avMOf c.wires c.mask) trace hav
 have hle : n ≤ c.cap := by omega
 apply lower
 apply buildT_mono_t (buildT_mono_k (qu hb) hle)
 cases u <;> simp [vS] at ht ⊢ <;> omega

theorem supportBound (xS:B0) {NM xP xM:ℕ} {yz:L0 ℕ}
   (hCELL:xP=2^NM - 1)
   {M xK ngoal m60 xQ binit K:ℕ} {xL:L0 (ℕ × ℕ)} {inpw:L0 W}
   (hchk:checkNode NM xP xM yz M xK ngoal m60 xQ binit K xL inpw=true)
   (hL:∀ p∈xL,¬ yi (yl p.1) (yR p.1) (xM&&&p.1) (p.2 - 1) (qn xS p.2) (avMOf yz p.1))
   (cuts : List SupportCut)
   (good : ∀ c ∈ cuts, validCut xS xK M c)
   (hRoots:(((inpw.sublists.filter (okRoot m60 xQ binit K)).map
     (fun l=>(⟨0,true,js binit (sumC l),l⟩:St))).filter
     (fun s => !(cuts.any (applicable K s.ws)))).all
     (fun s=>!noptF xS M xK ngoal m60 xQ K s.ls s.nt s.pz s.ws)=true):
   ¬ yi (yl M) (yR M) (xM&&&M) K (vS xS true K) (avMOf yz M):=by
 have testBit_CELL:∀ r:ℕ,xP.testBit r=decide (r < NM):=fun r=>by
   rw [hCELL,ji]
 unfold checkNode at hchk
 simp only [xk,xh,jv,xc,yG,zE,
   decide_eq_true_eq,xm,jE,List.contains_iff_mem,ak] at hchk
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub,ht_eq⟩,ht0_b⟩,ht1_b⟩,hngoal⟩,hm60⟩,hguard⟩,hbinit⟩,hK15⟩,hL_chk⟩,hnd_inpw⟩,hwf_inpw⟩,hcov_inpw⟩,hsub_inpw⟩:=hchk
 have ht0:xK≠0:=fun he=>by simp [he] at ht0_b
 have ht1:xK≠M:=fun he=>by simp [he] at ht1_b
 let xJ:=zf M xK (xH NM)
 have hpairs:∀ pq∈xJ,M.testBit pq.1=true∧xK.testBit pq.1=true∧
     M.testBit pq.2=true∧xK.testBit pq.2=false:=qB M xK (xH NM)
 have hL_props:∀ p∈xL,p.1&&&M=p.1∧xK&&&p.1≠0∧xK&&&p.1≠p.1∧
     1<=p.2∧¬ yi (yl p.1) (yR p.1) (xK&&&p.1) (p.2 - 1) (qn xS p.2) (avMOf yz p.1):=by
   intro p hp
   obtain ⟨⟨⟨⟨hp_sub,htp0⟩,htp1⟩,hp1⟩,_⟩:=hL_chk p hp
   have htp_eq:xK&&&p.1=xM&&&p.1:=by
     rw [ht_eq,jF,jr M p.1,hp_sub]
   refine ⟨hp_sub,?_,?_,hp1,?_⟩
   · rw [htp_eq]; intro he; simp [he] at htp0
   · rw [htp_eq]; intro he; simp [he] at htp1
   · rw [htp_eq]; exact hL p hp
 have hL_bnd:∀ p∈xL,1<=p.2∧p.2<=31:=by
   intro p hp; have hc:=hL_chk p hp; exact ⟨hc.1.2,hc.2⟩
 intro hb
 rw [← ht_eq] at hb
 obtain ⟨zs,hzs_le,S,hS_sub,zh⟩:=qq hb
 let l:=inpw.filter (fun w=>decide (w.tt∈S))
 have hl_sub:l∈inpw.sublists:=List.mem_sublists.mpr List.filter_sublist
 have hl_nd:(l.map W.tt).Nodup:=
   hnd_inpw.sublist (List.Sublist.map W.tt List.filter_sublist)
 have hwf_l:∀ w∈l,WWF M xJ xL w:=fun w hw=>
   qP (hwf_inpw w (xg.mp hw).1)
 have hl_fs:(l.map W.tt).toFinset=S:=by
   ext x; simp only [l,jq,jA,xg,decide_eq_true_eq]
   constructor
   · rintro ⟨w,⟨_,hwS⟩,rfl⟩; exact hwS
   · intro hxS
     have hx_av:=hS_sub hxS
     simp only [avMOf,Y,jq,jA] at hx_av
     rcases hx_av with ⟨⟨u,hu_in,rfl⟩,hx0,hx1⟩
     rcases hcov_inpw u hu_in with (h0 | h1) | hmem
     · exact absurd h0 hx0
     · exact absurd h1 hx1
     · obtain ⟨w,hw_in,hw_tt⟩:=jA.mp hmem
       exact ⟨w,⟨hw_in,hw_tt.symm ▸ hxS⟩,hw_tt⟩
 have hpor':yI (yl M) (yR M) xK 0 zs (vS xS true K) (l.map W.tt).toFinset:=hl_fs ▸ zh
 have htr':=yp hpor'
 have hcard_l:l.length<=K+1:=by
   have:=yc htr'
   rw [jb hl_nd,jm] at this; omega
 have hbi:=zv K xL hK15 hL_bnd
 have hsc:=qS hwf_l (by omega)
 have hsub_bi:=xX xL.length (yK K xL) (sumC l) hbi.1 hsc.1 (fun idx hidx=>by
   have hmem:xL.getD idx (0,0)∈xL:=by
     rw [jh,jJ hidx]; exact ju hidx
   have:=hL_bnd _ hmem
   rw [hbi.2 idx hidx,(hsc.2 idx hidx).1]; have:=(hsc.2 idx hidx).2; omega)
 have hinv_l:yX xS (avMOf yz) xL K true (binit - sumC l) l:=by
   rw [hbinit]
   refine ⟨hsub_bi.1,fun idx hidx=>?_⟩
   have hmem:xL.getD idx (0,0)∈xL:=by
     rw [jh,jJ hidx]; exact ju hidx
   have hlp:=hL_props _ hmem
   have hlb:=hL_bnd _ hmem
   rw [hsub_bi.2 idx hidx,hbi.2 idx hidx,(hsc.2 idx hidx).1]
   have hsl:=(hsc.2 idx hidx).2
   refine ⟨by omega,0,0,avMOf yz (xL.getD idx (0,0)).1,by cases xS<;>simp [vM],Finset.Subset.refl _,?_,by omega⟩
   intro w hw
   have hw_inpw:w∈inpw:=(xg.mp hw).1
   obtain ⟨u,hu_in,hu_eq⟩:=jA.mp (hsub_inpw w hw_inpw)
   have hwm:w.tt&&&(xL.getD idx (0,0)).1=u&&&(xL.getD idx (0,0)).1:=by
     rw [← hu_eq,jF,jr M _,hlp.1]
   rw [hwm]
   by_cases h0:u&&&(xL.getD idx (0,0)).1=0
   · exact V h0
   · by_cases h1:u&&&(xL.getD idx (0,0)).1=(xL.getD idx (0,0)).1
     · exact G (V h1)
     · exact G (G (Y.mpr ⟨jq.mpr (jA.mpr ⟨u,hu_in,rfl⟩),h0,h1⟩))
 have hgd_l:(binit - sumC l)&&&xQ=xQ:=by
   rw [hguard]; exact va hL_props hl_nd hwf_l hinv_l htr' hzs_le (le_refl _)
 have hne:l.isEmpty=false:=by
   cases hl:l
   · exfalso
     have h1:=yU hpairs hwf_l htr'
     rw [hl,vn] at h1
     have hp_pos:0 < xJ.length:=by
       have hpos:∃ b < NM,M.testBit b=true∧xK.testBit b=true:=by
         by_contra hall; push Not at hall
         apply ht0; apply X; intro b
         rw [Nat.zero_testBit]
         by_cases hb':b < NM
         · by_cases hMb:M.testBit b=true
           · exact xz.mpr (hall b hb' hMb)
           · have hm0:M.testBit b=false:=xz.mpr hMb
             rw [ht_eq,jy,hm0,xD]
         · have hMb:M.testBit b=false:=by
             have:=congrArg (fun n=>n.testBit b) hM_sub
             rw [jy,testBit_CELL] at this; simp [hb'] at this; exact this
           rw [ht_eq,jy,hMb,xD]
       have hneg:∃ b < NM,M.testBit b=true∧xK.testBit b=false:=by
         by_contra hall; push Not at hall
         apply ht1; apply X; intro b
         by_cases hb':b < NM
         · by_cases hMb:M.testBit b=true
           · have htb:xK.testBit b=true:=by
               cases h:xK.testBit b
               · exact absurd h (hall b hb' hMb)
               · rfl
             rw [htb,hMb]
           · have hm0:M.testBit b=false:=xz.mpr hMb
             rw [ht_eq,jy,hm0,xD]
         · have hMb:M.testBit b=false:=by
             have:=congrArg (fun n=>n.testBit b) hM_sub
             rw [jy,testBit_CELL] at this; simp [hb'] at this; exact this
           rw [ht_eq,jy,hMb,xD]
       obtain ⟨p,hp1,hp2,hp3⟩:=hpos
       obtain ⟨q,hq1,hq2,hq3⟩:=hneg
       have hmem:(p,q)∈xJ:=by
         simp only [xJ,zf,List.mem_flatMap,jA,xg,List.mem_range,
           xk,xh]
         exact ⟨p,⟨hp1,hp2,hp3⟩,q,⟨hq1,hq2,hq3⟩,rfl⟩
       exact List.length_pos_of_mem hmem
     have hpow:1 < 2^xJ.length:=Nat.one_lt_pow (Nat.ne_of_gt hp_pos) (by decide)
     omega
   · rfl
 have hok:okRoot m60 xQ binit K l=true:=by
   unfold okRoot
   simp only [hne,xi,Bool.true_and,xk,xc,jv,yG]
   refine ⟨⟨⟨hcard_l,hgd_l⟩,?_⟩,?_⟩
   · rw [hm60]
     cases hlen:F l.length (K+1)
     · simp only [xi]; exact yU hpairs hwf_l htr'
     · simp only [jt]; exact yn hpairs hl_nd hwf_l htr' hzs_le (G (jv.mp hlen))
   · split_ifs with h
     · rw [hm60]; exact vq hpairs hl_nd hwf_l htr' hzs_le h
     · rfl
 have hl_root:l∈inpw.sublists.filter (okRoot m60 xQ binit K):=xg.mpr ⟨hl_sub,hok⟩
 cases hhit : cuts.any (applicable K l) with
 | true => exact coveredLive good hhit hzs_le (le_refl _) htr'
 | false =>
   have h1:=qo ht0 ht1 hpairs hL_props K 0 true (binit - sumC l) (vS xS true K) zs l hl_nd hwf_l hinv_l hpor' hzs_le (le_refl _)
   rw [← hngoal,← hm60,← hguard] at h1
   have hm : (⟨0,true,js binit (sumC l),l⟩:St) ∈ (inpw.sublists.filter (okRoot m60 xQ binit K)).map (fun v=>(⟨0,true,js binit (sumC v),v⟩:St)) := List.mem_map.mpr ⟨l,hl_root,rfl⟩
   have h2:=xm.mp hRoots ⟨0,true,js binit (sumC l),l⟩ (List.mem_filter.mpr ⟨hm,by simpa using hhit⟩)
   change !noptF xS M xK ngoal m60 xQ K 0 true (binit - sumC l) l=true at h2
   rw [h1] at h2; exact Bool.noConfusion h2
theorem prove_submat {NM xP xM:ℕ} {yz:L0 ℕ}
   (hCELL:xP=2^NM - 1)
   {M xK ngoal m60 xQ binit K:ℕ} {xL:L0 (ℕ × ℕ)} {inpw:L0 W}
   (hchk:checkNode NM xP xM yz M xK ngoal m60 xQ binit K xL inpw=true)
   (hL:∀ p∈xL,SubRefute xM (avMOf yz) p.1 (p.2 - 1))
   (hRoots:((inpw.sublists.filter (okRoot m60 xQ binit K)).map (fun l=>(⟨0,true,js binit (sumC l),l⟩:St))).all
     (fun s=>!noptF true M xK ngoal m60 xQ K s.ls s.nt s.pz s.ws)=true):
   SubRefute xM (avMOf yz) M K:=
 vA true hCELL hchk hL hRoots
theorem prove_submat1 {NM xP xM:ℕ} {yz:L0 ℕ}
   (hCELL:xP=2^NM - 1)
   {M xK ngoal m60 xQ binit K:ℕ} {xL:L0 (ℕ × ℕ)} {inpw:L0 W}
   (hchk:checkNode NM xP xM yz M xK ngoal m60 xQ binit K xL inpw=true)
   (hL:∀ p∈xL,SubRefute1 xM (avMOf yz) p.1 (p.2 - 1))
   (hRoots:((inpw.sublists.filter (okRoot m60 xQ binit K)).map (fun l=>(⟨0,true,js binit (sumC l),l⟩:St))).all
     (fun s=>!noptF false M xK ngoal m60 xQ K s.ls s.nt s.pz s.ws)=true):
   SubRefute1 xM (avMOf yz) M K:=
 vA false hCELL hchk hL hRoots
theorem empty_submat {NM xP xM:ℕ} {yz:L0 ℕ}
   (hCELL:xP=2^NM - 1)
   (M t n q g b k:ℕ) (L:L0 (ℕ × ℕ)) (ws:L0 W)
   (hc:checkNode NM xP xM yz M t n q g b k L ws=true)
   (hl:∀ v∈L,SubRefute xM (avMOf yz) v.1 (v.2 - 1))
   (he:(ws.sublists.filter (okRoot q g b k)).isEmpty=true):
   SubRefute xM (avMOf yz) M k:=by
 apply prove_submat hCELL hc hl
 cases eq:ws.sublists.filter (okRoot q g b k) with
 | nil=>rfl
 | cons _ _=>simp [eq] at he
theorem empty_submat1 {NM xP xM:ℕ} {yz:L0 ℕ}
   (hCELL:xP=2^NM - 1)
   (M t n q g b k:ℕ) (L:L0 (ℕ × ℕ)) (ws:L0 W)
   (hc:checkNode NM xP xM yz M t n q g b k L ws=true)
   (hl:∀ v∈L,SubRefute1 xM (avMOf yz) v.1 (v.2 - 1))
   (he:(ws.sublists.filter (okRoot q g b k)).isEmpty=true):
   SubRefute1 xM (avMOf yz) M k:=by
 apply prove_submat1 hCELL hc hl
 cases eq:ws.sublists.filter (okRoot q g b k) with
 | nil=>rfl
 | cons _ _=>simp [eq] at he
end LaneSoundness
section CircBridge
def qe:GateOp->B0
 | .not=>true
 | _=>false
def notCountG (gs:L0 Gate):ℕ:=
 (gs.filter fun g=>qe g.op).length
lemma ar:notCountG []=0:=rfl
lemma qp (g:Gate) (gs:L0 Gate):
   notCountG (g::gs)=(qe g.op).toNat+notCountG gs:=by
 rcases g with ⟨op,ins⟩
 unfold notCountG
 cases op<;>simp [qe]
 omega
lemma notCountG_eq_notCount (C:Circuit):
   notCountG C.gates=PEqualNP.NotBracket.notCount C:=by
 unfold notCountG PEqualNP.NotBracket.notCount
 congr 1
 apply List.filter_congr
 intro g _
 cases g.op<;>rfl
lemma zl (gs:L0 Gate):notCountG gs<=gs.length:=
 List.length_filter_le _ gs
def step (w:L0 B0) (g:Gate):L0 B0:=
 w++[g.op.eval (g.inputs.map fun i=>w.getD i false)]
def beh (W:L0 (L0 B0)) (i:ℕ):ℕ:=enc (W.map fun w=>w.getD i false)
theorem qG (W:L0 (L0 B0)) (i r:ℕ):
   (W.map fun w=>w.getD i false).getD r false=(W.getD r []).getD i false:=by
 simp only [jh,List.getElem?_map]; cases W[r]?<;>simp
theorem yu (W:L0 (L0 B0)) (i r:ℕ):
   (beh W i).testBit r=(W.getD r []).getD i false:=by
 rw [beh,zq,qG]
theorem zY {W:L0 (L0 B0)} {r:ℕ} (h:r < W.length):W.getD r []∈W:=by
 simp only [jh,jJ h,Option.getD_some]
 exact ju h
theorem zX {W:L0 (L0 B0)} {r:ℕ} (h:W.length<=r):W.getD r []=[]:=by
 simp [jh,List.getElem?_eq_none h]
theorem qI {w:L0 B0} {g:Gate} {i:ℕ} (hi:i≠w.length):
   (step w g).getD i false=w.getD i false:=by
 simp only [step,jh]
 rcases Nat.lt_or_gt_of_ne hi with h | h
 · rw [List.getElem?_append_left h]
 · rw [List.getElem?_eq_none (by simp; omega),List.getElem?_eq_none (by omega)]
theorem qH {w:L0 B0} {g:Gate}:
   (step w g).getD w.length false=g.op.eval (g.inputs.map fun i=>w.getD i false):=by
 simp [step,jh]
theorem qy (W:L0 (L0 B0)) (g:Gate) (r:ℕ):
   (W.map (fun w=>step w g)).getD r []=if r < W.length then step (W.getD r []) g else []:=by
 simp only [jh,List.getElem?_map]
 by_cases h:r < W.length
 · simp [h]
 · simp [h]
theorem qE {W:L0 (L0 B0)} {L:ℕ} (hl:∀ w∈W,w.length=L) (g:Gate) {i:ℕ}
   (hi:i≠L):beh (W.map (fun w=>step w g)) i=beh W i:=by
 apply X; intro r
 rw [yu,yu,qy]
 by_cases h:r < W.length
 · simp only [h,↓reduceIte]; rw [qI (by rw [hl _ (zY h)]; exact hi)]
 · simp only [h,↓reduceIte]; rw [zX (xx h)]
theorem beh_beyond {W:L0 (L0 B0)} {L:ℕ} (hl:∀ w∈W,w.length=L) {i:ℕ}
   (hi:L<=i):beh W i=0:=by
 apply X; intro r
 rw [yu,Nat.zero_testBit]
 by_cases h:r < W.length
 · exact List.getD_eq_default _ _ (by rw [hl _ (zY h)]; exact hi)
 · rw [zX (xx h)]; rfl
theorem ac {NM:ℕ} {W:L0 (L0 B0)} (hN:W.length=NM) (i r:ℕ) (hr:NM<=r):
   (beh W i).testBit r=false:=by
 rw [yu,zX (by omega)]; rfl
lemma qC {NM xP:ℕ} (hCELL:xP=2^NM - 1)
   {x:ℕ} (hx:∀ r,NM<=r->x.testBit r=false):x&&&xP=x:=by
 apply X; intro r
 rw [jy,hCELL,ji]
 by_cases h:r < NM<;>simp [h]; exact hx r (xx h)
lemma qK {NM xP:ℕ} (hCELL:xP=2^NM - 1)
   {x:ℕ} (hx:∀ r,NM<=r->x.testBit r=false):x|||xP=xP:=by
 apply X; intro r
 rw [jz,hCELL,ji]
 by_cases h:r < NM<;>simp [h]; exact hx r (xx h)
def okGateN (g:Gate):Prop:=
 g.op∈({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)∧g.inputs.length<=2
theorem vk {NM:ℕ} {W:L0 (L0 B0)} {L:ℕ} (hl:∀ w∈W,w.length=L)
   (hN:W.length=NM) (g:Gate) (z:ℕ)
   (hz:∀ r,(r < NM->z.testBit r=
       g.op.eval (g.inputs.map fun i=>(W.getD r []).getD i false))∧
     (NM<=r->z.testBit r=false)):
   beh (W.map (fun w=>step w g)) L=z:=by
 apply X; intro r
 rw [yu,qy]
 by_cases h:r < W.length
 · simp only [h,↓reduceIte]
   have:=qH (w:=W.getD r []) (g:=g)
   rw [hl _ (zY h)] at this
   rw [this,(hz r).1 (hN ▸ h)]
 · simp only [h,↓reduceIte]; rw [(hz r).2 (by omega)]; rfl
theorem qQ {NM xP:ℕ} (hCELL:xP=2^NM - 1)
   {W:L0 (L0 B0)} {L:ℕ} (hl:∀ w∈W,w.length=L)
   (hN:W.length=NM) (av:F0 ℕ) (yw:∀ i,inAvailM xP av (beh W i))
   (g:Gate) (hg:okGateN g):
   ∃ z,(inAvailM xP av z∨(∃ a∈av,∃ b∈av,a≠b∧z∈yl xP a b)∨
       (g.op=GateOp.not∧∃ a∈av,z∈yR xP a))∧
     beh (W.map (fun w=>step w g)) L=z:=by
 obtain ⟨op,inputs⟩:=g
 obtain ⟨hop,hlen⟩:=hg
 simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hop
 simp only at hlen
 have hi:=ac hN
 have hmk:∀ r,NM<=r->xP.testBit r=false:=fun r hr=>by
   rw [hCELL,ji]; simp; omega
 have hmk':∀ r,r < NM->xP.testBit r=true:=fun r hr=>by
   rw [hCELL,ji]; simp; omega
 match inputs,hlen with
 | [],_=>
   rcases hop with rfl | rfl | rfl
   · refine ⟨xP,V (G (V rfl)),vk hl hN _ _ ?_⟩
     intro r; exact ⟨fun hr=>by simp [hmk' r hr,GateOp.eval],hmk r⟩
   · refine ⟨0,V (V rfl),vk hl hN _ _ ?_⟩
     intro r; exact ⟨fun _=>by simp [GateOp.eval],fun _=>by simp⟩
   · refine ⟨xP,V (G (V rfl)),vk hl hN _ _ ?_⟩
     intro r; exact ⟨fun hr=>by simp [hmk' r hr,GateOp.eval],hmk r⟩
 | [i],_=>
   rcases hop with rfl | rfl | rfl
   · refine ⟨beh W i,V (yw i),vk hl hN _ _ ?_⟩
     intro r; exact ⟨fun _=>by simp [yu,GateOp.eval],hi i r⟩
   · refine ⟨beh W i,V (yw i),vk hl hN _ _ ?_⟩
     intro r; exact ⟨fun _=>by simp [yu,GateOp.eval],hi i r⟩
   · refine ⟨xP^^^beh W i,?_,vk hl hN _ _ ?_⟩
     · rcases yw i with h0 | h1 | hmem
       · left; right; left; simp [h0]
       · left; left; simp [h1]
       · by_cases hz0:xP^^^beh W i=0
         · exact V (V hz0)
         · by_cases hz1:xP^^^beh W i=xP
           · exact V (G (V hz1))
           · exact G (G ⟨rfl,beh W i,hmem,Y.mpr ⟨jO _,hz0,hz1⟩⟩)
     · intro r; exact ⟨fun hr=>by simp [jf,hmk' r hr,yu,GateOp.eval],
         fun hr=>by simp [jf,hmk r hr,hi i r hr]⟩
 | [i,j],_=>
   rcases hop with rfl | rfl | rfl
   · refine ⟨beh W i&&&beh W j,?_,vk hl hN _ _ ?_⟩
     · by_cases hz0:beh W i&&&beh W j=0
       · exact V (V hz0)
       · by_cases hz1:beh W i&&&beh W j=xP
         · exact V (G (V hz1))
         · rcases yw i with hi0 | hi1 | him
           · simp [hi0] at hz0
           · left; rw [hi1,jr,qC hCELL (hi j)]; exact yw j
           · rcases yw j with hj0 | hj1 | hjm
             · simp [hj0] at hz0
             · left; rw [hj1,qC hCELL (hi i)]; exact yw i
             · by_cases he:beh W i=beh W j
               · left; rw [he,jB]; exact yw j
               · exact G (V ⟨_,him,_,hjm,he,Y.mpr ⟨by simp,hz0,hz1⟩⟩)
     · intro r; exact ⟨fun _=>by simp [yu,GateOp.eval],fun hr=>by simp [hi i r hr]⟩
   · refine ⟨beh W i|||beh W j,?_,vk hl hN _ _ ?_⟩
     · by_cases hz0:beh W i|||beh W j=0
       · exact V (V hz0)
       · by_cases hz1:beh W i|||beh W j=xP
         · exact V (G (V hz1))
         · rcases yw i with hi0 | hi1 | him
           · left; rw [hi0,xF]; exact yw j
           · rw [hi1,jn,qK hCELL (hi j)] at hz1; exact absurd rfl hz1
           · rcases yw j with hj0 | hj1 | hjm
             · left; rw [hj0,xp]; exact yw i
             · rw [hj1,qK hCELL (hi i)] at hz1; exact absurd rfl hz1
             · by_cases he:beh W i=beh W j
               · left; rw [he,Nat.or_self]; exact yw j
               · exact G (V ⟨_,him,_,hjm,he,Y.mpr ⟨by simp,hz0,hz1⟩⟩)
     · intro r; exact ⟨fun _=>by simp [yu,GateOp.eval],fun hr=>by simp [hi i r hr,hi j r hr]⟩
   · refine ⟨xP^^^beh W i,?_,vk hl hN _ _ ?_⟩
     · rcases yw i with h0 | h1 | hmem
       · left; right; left; simp [h0]
       · left; left; simp [h1]
       · by_cases hz0:xP^^^beh W i=0
         · exact V (V hz0)
         · by_cases hz1:xP^^^beh W i=xP
           · exact V (G (V hz1))
           · exact G (G ⟨rfl,beh W i,hmem,Y.mpr ⟨jO _,hz0,hz1⟩⟩)
     · intro r; exact ⟨fun hr=>by simp [jf,hmk' r hr,yu,GateOp.eval],
         fun hr=>by simp [jf,hmk r hr,hi i r hr]⟩
 | _::_::_::_,h=>simp at h
def stepAll (gs:L0 Gate) (W:L0 (L0 B0)):L0 (L0 B0):=
 gs.foldl (fun W g=>W.map (fun w=>step w g)) W
theorem stepAll_eq (gs:L0 Gate):
   ∀ W,stepAll gs W=W.map (fun w=>gs.foldl step w):=by
 induction gs with
 | nil=>intro W; simp [stepAll]
 | cons g gs ih=>intro W; show stepAll gs (W.map (fun w=>step w g))=_; rw [ih,List.map_map]; rfl
theorem to_buildM1 {NM xP xM:ℕ} (hCELL:xP=2^NM - 1)
   (gs:L0 Gate) (hg:∀ g∈gs,okGateN g)
   (ht0:xM≠0) (ht1:xM≠xP):
   ∀ (L:ℕ) (W:L0 (L0 B0)) (av:F0 ℕ),(∀ w∈W,w.length=L)->W.length=NM->
     (∀ i,inAvailM xP av (beh W i))->∀ o,beh (stepAll gs W) o=xM->
     yi (yl xP) (yR xP) xM gs.length (notCountG gs) av:=by
 induction gs with
 | nil=>
   intro L W av _ _ yw o ho
   rcases (ho ▸ yw o) with h0 | h1 | hmem
   · exact absurd h0 ht0
   · exact absurd h1 ht1
   · exact hmem
 | cons g gs ih=>
   intro L W av hl hN yw o ho
   obtain ⟨z,hz,hbz⟩:=qQ hCELL hl hN av yw g (hg g (by simp))
   have hl':∀ w∈W.map (fun w=>step w g),w.length=L+1:=by
     intro w hw; obtain ⟨w0,hw0,rfl⟩:=jA.mp hw; simp [step,hl w0 hw0]
   have hN':(W.map (fun w=>step w g)).length=NM:=by simp [hN]
   rw [ja,qp]
   rcases hz with hin | ⟨a,ha,b,hb,hab,hz⟩ | ⟨hnot,a,ha,hz⟩
   · have hinv':∀ i,inAvailM xP av (beh (W.map (fun w=>step w g)) i):=by
       intro i; by_cases hi:i=L
       · subst hi; rw [hbz]; exact hin
       · rw [qE hl g hi]; exact yw i
     exact V (buildT_mono_t (ih (fun g hg'=>hg g (jK _ hg')) (L+1) _ av hl' hN' hinv' o ho) (Nat.le_add_left _ _))
   · have hinv':∀ i,inAvailM xP (insert z av) (beh (W.map (fun w=>step w g)) i):=by
       intro i; by_cases hi:i=L
       · subst hi; rw [hbz]; exact G (G (jl _ _))
       · rw [qE hl g hi]
         rcases yw i with h0 | h1 | hm
         · exact V h0
         · exact G (V h1)
         · exact G (G (jp hm))
     exact G (V ⟨a,ha,b,hb,hab,z,hz,
       buildT_mono_t (ih (fun g hg'=>hg g (jK _ hg')) (L+1) _ (insert z av) hl' hN' hinv' o ho) (Nat.le_add_left _ _)⟩)
   · have hinv':∀ i,inAvailM xP (insert z av) (beh (W.map (fun w=>step w g)) i):=by
       intro i; by_cases hi:i=L
       · subst hi; rw [hbz]; exact G (G (jl _ _))
       · rw [qE hl g hi]
         rcases yw i with h0 | h1 | hm
         · exact V h0
         · exact G (V h1)
         · exact G (G (jp hm))
     simp only [hnot,qe,Bool.toNat_true]
     exact G (G ⟨by omega,a,ha,z,hz,
       by simpa only [Nat.add_sub_cancel_left] using ih (fun g hg'=>hg g (jK _ hg')) (L+1) _ (insert z av) hl' hN' hinv' o ho⟩)
theorem to_buildM {NM xP xM:ℕ} (hCELL:xP=2^NM - 1)
   (gs:L0 Gate) (hg:∀ g∈gs,okGateN g)
   (ht0:xM≠0) (ht1:xM≠xP):
   ∀ (L:ℕ) (W:L0 (L0 B0)) (av:F0 ℕ),(∀ w∈W,w.length=L)->W.length=NM->
     (∀ i,inAvailM xP av (beh W i))->∀ o,beh (stepAll gs W) o=xM->
     yi (yl xP) (yR xP) xM gs.length gs.length av:=
 fun L W av hl hN yw o ho=>
   buildT_mono_t (to_buildM1 hCELL gs hg ht0 ht1 L W av hl hN yw o ho) (zl gs)
end CircBridge
def NM : ℕ := 36
def CELL_FULL : ℕ := 68719476735
def TARGET_FULL : ℕ := 14414506879
def INP_ALL : List ℕ := [63,4032,258048,16515072,1056964608,67645734912,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040]
def allCells : List (Fin 6 × Fin 6) := [(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,0),(1,1),(1,2),(1,3),(1,4),(1,5),(2,0),(2,1),(2,2),(2,3),(2,4),(2,5),(3,0),(3,1),(3,2),(3,3),(3,4),(3,5),(4,0),(4,1),(4,2),(4,3),(4,4),(4,5),(5,0),(5,1),(5,2),(5,3),(5,4),(5,5)]
def X_FULL : List (List Bool) := allCells.map (fun p => PEqualNP.Represents.oneEach p.1 p.2)
lemma hCELL : CELL_FULL = 2 ^ NM - 1 := by decide +kernel
lemma hX_len : X_FULL.length = NM := by decide +kernel
lemma hX_wlen : ∀ w ∈ X_FULL, w.length = 12 := by decide +kernel
lemma hTARGET_proper : TARGET_FULL ≠ 0 ∧ TARGET_FULL ≠ CELL_FULL ∧ TARGET_FULL &&& CELL_FULL = TARGET_FULL := by decide +kernel
lemma hINP_cov : (List.range 12).all (fun i => let x := beh X_FULL i; Nat.beq x 0 || Nat.beq x CELL_FULL || (INP_ALL.map (fun u => Nat.land u CELL_FULL)).contains x) = true := by decide +kernel
lemma hGOAL_eq : enc (allCells.map (fun p => (14414506879 : ℕ).testBit (6 * p.1.val + p.2.val))) = TARGET_FULL := by decide +kernel
abbrev SubR := SubRefute TARGET_FULL (avMOf INP_ALL)
abbrev mkIw := mkInpw NM INP_ALL
abbrev chkN := checkNode NM CELL_FULL TARGET_FULL INP_ALL
abbrev pSub := @prove_submat NM CELL_FULL TARGET_FULL INP_ALL hCELL
abbrev eSub := @empty_submat NM CELL_FULL TARGET_FULL INP_ALL hCELL
abbrev fnN (u : Bool) (M t ng m60 g k : ℕ) (s : St) : Bool := !noptF u M t ng m60 g k s.ls s.nt s.pz s.ws
abbrev rsN (m60 g bi k : ℕ) (iw : List W) : List St := (iw.sublists.filter (okRoot m60 g bi k)).map (fun l => ⟨0, true, Nat.sub bi (sumC l), l⟩)
section Checks
def rootSelection (bits : ℕ) : List W → List W
 | [] => []
 | w :: ws => bif bits.testBit 0 then w :: rootSelection (bits / 2) ws
     else rootSelection (bits / 2) ws
def cachedRoots (ws : List W) (budget : ℕ) (masks : List ℕ) : List St :=
 masks.map fun m => let wires := rootSelection m ws; ⟨0, true, budget - sumC wires, wires⟩
theorem rootChecked {l r : List St} {f : St → Bool} (h : l = r)
 (q : l.all f = true) : r.all f = true := h ▸ q
abbrev Q (l : List St) (f : St → Bool) := l.all f = true
abbrev T (l : List St) (n : ℕ) := l.take n
abbrev D (l : List St) (n : ℕ) := l.drop n
abbrev S (l : List St) (o n : ℕ) := T (D l o) n
abbrev E (l : List St) (u : Bool) (m x g k : ℕ) := l.flatMap (kidsL u m x g k)
theorem qa {l : List St} {f : St → Bool} (n : ℕ) (a : Q (T l n) f) (b : Q (D l n) f) : Q l f := all_first l f n a b
theorem qb {l : List St} {f : St → Bool} (o n : ℕ) (a : Q (S l o n) f) (b : Q (D l (o + n)) f) : Q (D l o) f := all_next l f o n a b
def pn_0 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1 60) 0x83060c183060c18) 60) 0x3060c183060c183)
def pn_1 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1 60) 0x83060c183060c18) 60) 0x3f9f3e03060c183)
def pn_2 : ℕ := (Nat.lor (Nat.shiftLeft 0xffffff 60) 0xf00000000000000)
def pn_3 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x2 60) 0x40810204081020) 60) 0x408102040810204)
def pn_4 : ℕ := (Nat.lor (Nat.shiftLeft 0xf7efdf 60) 0xb00000000000000)
def pn_5 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x2 60) 0x40810204f7efdf) 60) 0xb08102040810204)
def pn_6 : ℕ := (Nat.lor (Nat.shiftLeft 0x3fff000000 60) 0x0)
def pn_7 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1c 60) 0x3870e1c3870e1c3) 60) 0x870e1c3870e1c38)
def pn_8 : ℕ := (Nat.lor (Nat.shiftLeft 0x23c7000000 60) 0x0)
def pn_9 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1c 60) 0x3870e23c770e1c3) 60) 0x870e1c3870e1c38)
def pn_10 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3f 60) 0xfffffc000000000) 60) 0x0)
def pn_11 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x20 60) 0x408102040810204) 60) 0x81020408102040)
def pn_12 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1f 60) 0xbf7efc000000000) 60) 0x0)
def pn_13 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1f 60) 0xbf7efe040810204) 60) 0x81020408102040)
def pn_14 : ℕ := (Nat.lor (Nat.shiftLeft 0x1fc000000000 60) 0x3f80000007f)
def pn_15 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x6 60) 0xc183060c183060) 60) 0xc183060c183060c)
def pn_16 : ℕ := (Nat.lor (Nat.shiftLeft 0x1cc000000000 60) 0x39800000073)
def pn_17 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x6 60) 0xc19cc60c183060) 60) 0xc183398c1830673)
def pn_18 : ℕ := (Nat.lor (Nat.shiftLeft 0xfe0007f000007 60) 0xf00000000003f80)
def pn_19 : ℕ := (Nat.lor (Nat.shiftLeft 0x810204081020408 60) 0x102040810204081)
def pn_20 : ℕ := (Nat.lor (Nat.shiftLeft 0xfc0007e000007 60) 0xe00000000003f00)
def pn_21 : ℕ := (Nat.lor (Nat.shiftLeft 0x81fc040fe02040f 60) 0xe02040810207f01)
def pn_22 : ℕ := (Nat.lor (Nat.shiftLeft 0x3f8 60) 0x1fc00001fc000)
def pn_23 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x28 60) 0x50a142850a14285) 60) 0xa142850a142850)
def pn_24 : ℕ := (Nat.lor (Nat.shiftLeft 0x178 60) 0xbc00000bc000)
def pn_25 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x28 60) 0x50a142850a1417d) 60) 0xa0be850a0be850)
def pn_26 : ℕ := (Nat.lor (Nat.shiftLeft 0x7f0003f8001fc00 60) 0xfe00000fe00000)
def pn_27 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3f 60) 0x800000000fe0000) 60) 0x7f0000000)
def pn_28 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x11 60) 0x224489122448912) 60) 0x244891224489122)
def pn_29 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x2e 60) 0x800000000ba0000) 60) 0x5d0000000)
def pn_30 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x2e 60) 0xa24489122ba8912) 60) 0x2448915d4489122)
def pn_31 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3003003 60) 0x3003003003003) 60) 0x3003003003003)
def pn_32 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3003003 60) 0x3003003003003) 60) 0x3003ffcffcffc)
def pn_33 : ℕ := (Nat.lor (Nat.shiftLeft 0xffffff 60) 0xffffff000000000)
def pn_34 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x4004004 60) 0x4004004004004) 60) 0x4004004004004)
def pn_35 : ℕ := (Nat.lor (Nat.shiftLeft 0xffbffb 60) 0xffbffb000000000)
def pn_36 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x4004004 60) 0x4004004ffbffb) 60) 0xffbffb004004004)
def pn_37 : ℕ := (Nat.lor (Nat.shiftLeft 0xfff000000 60) 0x0)
def pn_38 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x78078078 60) 0x78078078078078) 60) 0x78078078078078)
def pn_39 : ℕ := (Nat.lor (Nat.shiftLeft 0xf87000000 60) 0x0)
def pn_40 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x78078078 60) 0x78078f87078078) 60) 0x78078078078078)
def pn_41 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfff 60) 0xffffff000000000) 60) 0x0)
def pn_42 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x180180180 60) 0x180180180180180) 60) 0x180180180180180)
def pn_43 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xe7f 60) 0xe7fe7f000000000) 60) 0x0)
def pn_44 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x180180e7f 60) 0xe7fe7f180180180) 60) 0x180180180180180)
def pn_45 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xffffff000 60) 0x0) 60) 0x0)
def pn_46 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xe00e00e00 60) 0xe00e00e00e00e00) 60) 0xe00e00e00e00e00)
def pn_47 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ff1ff000 60) 0x0) 60) 0x0)
def pn_48 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ff1ffe00 60) 0xe00e00e00e00e00) 60) 0xe00e00e00e00e00)
def pn_49 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfff000 60) 0xfff000000000) 60) 0xfff)
def pn_50 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xc00c00c 60) 0xc00c00c00c00c) 60) 0xc00c00c00c00c)
def pn_51 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xff3000 60) 0xff3000000000) 60) 0xff3)
def pn_52 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xcff300c 60) 0xcff300c00c00c) 60) 0xc00c00c00cff3)
def pn_53 : ℕ := (Nat.lor (Nat.shiftLeft 0xfff000fff000000 60) 0xfff000000000)
def pn_54 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x201201201 60) 0x201201201201201) 60) 0x201201201201201)
def pn_55 : ℕ := (Nat.lor (Nat.shiftLeft 0xdfe000dfe000000 60) 0xdfe000000000)
def pn_56 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x201201201 60) 0xdfe201dfe201201) 60) 0x201dfe201201201)
def pn_57 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfff000000 60) 0x0) 60) 0xfff000000fff000)
def pn_58 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x90090090 60) 0x90090090090090) 60) 0x90090090090090)
def pn_59 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xf6f000000 60) 0x0) 60) 0xf6f000000f6f000)
def pn_60 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xf6f090090 60) 0x90090090090090) 60) 0xf6f090090f6f090)
def pn_61 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfff 60) 0xfff) 60) 0x0)
def pn_62 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x422422422 60) 0x422422422422422) 60) 0x422422422422422)
def pn_63 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xbdd 60) 0xbdd) 60) 0x0)
def pn_64 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x422422bdd 60) 0x422422422422bdd) 60) 0x422422422422422)
def pn_65 : ℕ := (Nat.lor (Nat.shiftLeft 0xfff000 60) 0xfff000000)
def pn_66 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x940940940 60) 0x940940940940940) 60) 0x940940940940940)
def pn_67 : ℕ := (Nat.lor (Nat.shiftLeft 0x6bf000 60) 0x6bf000000)
def pn_68 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x940940940 60) 0x9409409406bf940) 60) 0x9409406bf940940)
def pn_69 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3003003 60) 0x3003003003003) 60) 0x3003003003003) 60) 0x3003003003003)
def pn_70 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3003003 60) 0x3003003003003) 60) 0x3003003003003) 60) 0x3ffcffcffcffc)
def pn_71 : ℕ := (Nat.lor (Nat.shiftLeft 0xffffffffffff 60) 0xfff000000000000)
def pn_72 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x4004004 60) 0x4004004004004) 60) 0x4004004004004) 60) 0x4004004004004)
def pn_73 : ℕ := (Nat.lor (Nat.shiftLeft 0xffbffbffbffb 60) 0xffb000000000000)
def pn_74 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x4004004 60) 0x4004004004004) 60) 0x4ffbffbffbffb) 60) 0xffb004004004004)
def pn_75 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfff 60) 0xfff000000000000) 60) 0x0)
def pn_76 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x78078078 60) 0x78078078078078) 60) 0x78078078078078) 60) 0x78078078078078)
def pn_77 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xf87 60) 0xf87000000000000) 60) 0x0)
def pn_78 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x78078078 60) 0x78078078078f87) 60) 0xf87078078078078) 60) 0x78078078078078)
def pn_79 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xffffffffffff000 60) 0x0) 60) 0x0)
def pn_80 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x180180180 60) 0x180180180180180) 60) 0x180180180180180) 60) 0x180180180180180)
def pn_81 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xe7fe7fe7fe7f000 60) 0x0) 60) 0x0)
def pn_82 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x180180180 60) 0xe7fe7fe7fe7f180) 60) 0x180180180180180) 60) 0x180180180180180)
def pn_83 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfffffffff 60) 0x0) 60) 0x0) 60) 0x0)
def pn_84 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xe00e00e00 60) 0xe00e00e00e00e00) 60) 0xe00e00e00e00e00) 60) 0xe00e00e00e00e00)
def pn_85 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ff1ff1ff 60) 0x0) 60) 0x0) 60) 0x0)
def pn_86 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ff1ff1ff 60) 0xe00e00e00e00e00) 60) 0xe00e00e00e00e00) 60) 0xe00e00e00e00e00)
def pn_87 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfff 60) 0xfff000) 60) 0x0) 60) 0xfff)
def pn_88 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xc00c00c 60) 0xc00c00c00c00c) 60) 0xc00c00c00c00c) 60) 0xc00c00c00c00c)
def pn_89 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xff3 60) 0xff3000) 60) 0x0) 60) 0xff3)
def pn_90 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xc00cff3 60) 0xc00c00cff300c) 60) 0xc00c00c00c00c) 60) 0xc00c00c00cff3)
def pn_91 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfff000000 60) 0xfff000000000000) 60) 0xfff000000000000)
def pn_92 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x201201201 60) 0x201201201201201) 60) 0x201201201201201) 60) 0x201201201201201)
def pn_93 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xdfe000000 60) 0xdfe000000000000) 60) 0xdfe000000000000)
def pn_94 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x201201201 60) 0x201201dfe201201) 60) 0xdfe201201201201) 60) 0xdfe201201201201)
def pn_95 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfff000 60) 0x0) 60) 0xfff) 60) 0xfff000)
def pn_96 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x90090090 60) 0x90090090090090) 60) 0x90090090090090) 60) 0x90090090090090)
def pn_97 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xf6f000 60) 0x0) 60) 0xf6f) 60) 0xf6f000)
def pn_98 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x90f6f090 60) 0x90090090090090) 60) 0x90090090090f6f) 60) 0x90090090f6f090)
def pn_99 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfff000000 60) 0xfff000000fff) 60) 0xfff000) 60) 0xfff000000)
def pn_100 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfff000000000000 60) 0xfff000000) 60) 0x0)
def pn_101 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x422422422 60) 0x422422422422422) 60) 0x422422422422422) 60) 0x422422422422422)
def pn_102 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xbdd000000000000 60) 0xbdd000000) 60) 0x0)
def pn_103 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x422422422 60) 0xbdd422422422422) 60) 0x422422bdd422422) 60) 0x422422422422422)
def pn_104 : ℕ := (Nat.lor (Nat.shiftLeft 0xfff000000000 60) 0xfff000000000)
def pn_105 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x940940940 60) 0x940940940940940) 60) 0x940940940940940) 60) 0x940940940940940)
def pn_106 : ℕ := (Nat.lor (Nat.shiftLeft 0x6bf000000000 60) 0x6bf000000000)
def pn_107 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x940940940 60) 0x940940940940940) 60) 0x9406bf940940940) 60) 0x9406bf940940940)
def pn_108 : ℕ := (Nat.lor (Nat.shiftLeft 0xfffffffff 60) 0x0)
def pn_109 : ℕ := (Nat.lor (Nat.shiftLeft 0xffcffcffc 60) 0x0)
def pn_110 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3003003 60) 0x3003003003003) 60) 0x3003ffcffcffc) 60) 0x3003003003003)
def pn_111 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xffffff 60) 0xffffff000000000) 60) 0x0)
def pn_112 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xffbffb 60) 0xffbffb000000000) 60) 0x0)
def pn_113 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x4004004 60) 0x4004004ffbffb) 60) 0xffbffb004004004) 60) 0x4004004004004)
def pn_114 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfff000000 60) 0x0) 60) 0x0)
def pn_115 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xf87000000 60) 0x0) 60) 0x0)
def pn_116 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x78078078 60) 0x78078f87078078) 60) 0x78078078078078) 60) 0x78078078078078)
def pn_117 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfff 60) 0xffffff000000000) 60) 0x0) 60) 0x0)
def pn_118 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xe7f 60) 0xe7fe7f000000000) 60) 0x0) 60) 0x0)
def pn_119 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x180180e7f 60) 0xe7fe7f180180180) 60) 0x180180180180180) 60) 0x180180180180180)
def pn_120 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xffffff000 60) 0x0) 60) 0x0) 60) 0x0)
def pn_121 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ff1ff000 60) 0x0) 60) 0x0) 60) 0x0)
def pn_122 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ff1ffe00 60) 0xe00e00e00e00e00) 60) 0xe00e00e00e00e00) 60) 0xe00e00e00e00e00)
def pn_123 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfff000 60) 0xfff000000000) 60) 0xfff) 60) 0xfff)
def pn_124 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xff3000 60) 0xff3000000000) 60) 0xff3) 60) 0xff3)
def pn_125 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xcff300c 60) 0xcff300c00c00c) 60) 0xc00c00c00cff3) 60) 0xc00c00c00cff3)
def pn_126 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfff000fff000000 60) 0xfff000000000) 60) 0xfff000)
def pn_127 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xdfe000dfe000000 60) 0xdfe000000000) 60) 0xdfe000)
def pn_128 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x201201201 60) 0xdfe201dfe201201) 60) 0x201dfe201201201) 60) 0x201201201dfe201)
def pn_129 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfff000000 60) 0x0) 60) 0xfff000000fff000) 60) 0xfff000000)
def pn_130 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xf6f000000 60) 0x0) 60) 0xf6f000000f6f000) 60) 0xf6f000000)
def pn_131 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xf6f090090 60) 0x90090090090090) 60) 0xf6f090090f6f090) 60) 0x90090f6f090090)
def pn_132 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfff 60) 0xfff) 60) 0x0) 60) 0xfff000000000)
def pn_133 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xbdd 60) 0xbdd) 60) 0x0) 60) 0xbdd000000000)
def pn_134 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x422422bdd 60) 0x422422422422bdd) 60) 0x422422422422422) 60) 0x422bdd422422422)
def pn_135 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfff000 60) 0xfff000000) 60) 0xfff000000000000)
def pn_136 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x6bf000 60) 0x6bf000000) 60) 0x6bf000000000000)
def pn_137 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x940940940 60) 0x9409409406bf940) 60) 0x9409406bf940940) 60) 0x6bf940940940940)
def pn_138 : ℕ := (Nat.lor (Nat.shiftLeft 0xfff 60) 0xfffffffffffffff)
def pn_139 : ℕ := (Nat.lor (Nat.shiftLeft 0xffffffffffff000 60) 0x0)
def pn_140 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3003003003 60) 0x3003003003003) 60) 0x3003003003003) 60) 0x3003003003003) 60) 0x3003003003003)
def pn_141 : ℕ := (Nat.lor (Nat.shiftLeft 0xffcffcffcffc000 60) 0x0)
def pn_142 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3003003003 60) 0x3003003003003) 60) 0x3003003003003) 60) 0xffcffcffcffc003) 60) 0x3003003003003)
def pn_143 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfffffffffffffff 60) 0x0) 60) 0x0)
def pn_144 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x4004004004 60) 0x4004004004004) 60) 0x4004004004004) 60) 0x4004004004004) 60) 0x4004004004004)
def pn_145 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xffbffbffbffbffb 60) 0x0) 60) 0x0)
def pn_146 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x4004004004 60) 0x4004004004004) 60) 0xffbffbffbffbffb) 60) 0x4004004004004) 60) 0x4004004004004)
def pn_147 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xffffff 60) 0x0) 60) 0x0) 60) 0x0)
def pn_148 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x78078078078 60) 0x78078078078078) 60) 0x78078078078078) 60) 0x78078078078078) 60) 0x78078078078078)
def pn_149 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xf87f87 60) 0x0) 60) 0x0) 60) 0x0)
def pn_150 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x78078078078 60) 0x78078078f87f87) 60) 0x78078078078078) 60) 0x78078078078078) 60) 0x78078078078078)
def pn_151 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfff 60) 0xfffffffff000000) 60) 0x0) 60) 0x0) 60) 0x0)
def pn_152 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x180180180180 60) 0x180180180180180) 60) 0x180180180180180) 60) 0x180180180180180) 60) 0x180180180180180)
def pn_153 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xe7f 60) 0xe7fe7fe7f000000) 60) 0x0) 60) 0x0) 60) 0x0)
def pn_154 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x180180180e7f 60) 0xe7fe7fe7f180180) 60) 0x180180180180180) 60) 0x180180180180180) 60) 0x180180180180180)
def pn_155 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfffffffff000 60) 0x0) 60) 0x0) 60) 0x0) 60) 0x0)
def pn_156 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xe00e00e00e00 60) 0xe00e00e00e00e00) 60) 0xe00e00e00e00e00) 60) 0xe00e00e00e00e00) 60) 0xe00e00e00e00e00)
def pn_157 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ff1ff1ff000 60) 0x0) 60) 0x0) 60) 0x0) 60) 0x0)
def pn_158 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ff1ff1ffe00 60) 0xe00e00e00e00e00) 60) 0xe00e00e00e00e00) 60) 0xe00e00e00e00e00) 60) 0xe00e00e00e00e00)
def pn_159 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfff000 60) 0xfff000000) 60) 0x0) 60) 0xfff000) 60) 0xfff)
def pn_160 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xc00c00c00c 60) 0xc00c00c00c00c) 60) 0xc00c00c00c00c) 60) 0xc00c00c00c00c) 60) 0xc00c00c00c00c)
def pn_161 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xff3000 60) 0xff3000000) 60) 0x0) 60) 0xff3000) 60) 0xff3)
def pn_162 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xc00cff300c 60) 0xc00cff300c00c) 60) 0xc00c00c00c00c) 60) 0xc00c00cff300c) 60) 0xc00c00c00cff3)
def pn_163 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfff000000fff 60) 0xfff) 60) 0x0) 60) 0xfff000)
def pn_164 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x201201201201 60) 0x201201201201201) 60) 0x201201201201201) 60) 0x201201201201201) 60) 0x201201201201201)
def pn_165 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xdfe000000dfe 60) 0xdfe) 60) 0x0) 60) 0xdfe000)
def pn_166 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x201201201201 60) 0x201dfe201201dfe) 60) 0x201201201201dfe) 60) 0x201201201201201) 60) 0x201201201dfe201)
def pn_167 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfff000000 60) 0x0) 60) 0xfff000) 60) 0xfff000000) 60) 0xfff000000)
def pn_168 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x90090090090 60) 0x90090090090090) 60) 0x90090090090090) 60) 0x90090090090090) 60) 0x90090090090090)
def pn_169 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xf6f000000 60) 0x0) 60) 0xf6f000) 60) 0xf6f000000) 60) 0xf6f000000)
def pn_170 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x90f6f090090 60) 0x90090090090090) 60) 0x90090090f6f090) 60) 0x90090f6f090090) 60) 0x90090f6f090090)
def pn_171 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfff000000000 60) 0xfff000000fff000) 60) 0xfff000000) 60) 0xfff000000000) 60) 0xfff000000000)
def pn_172 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfff 60) 0x0) 60) 0xfff000000000) 60) 0x0) 60) 0xfff000000000000)
def pn_173 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x422422422422 60) 0x422422422422422) 60) 0x422422422422422) 60) 0x422422422422422) 60) 0x422422422422422)
def pn_174 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xbdd 60) 0x0) 60) 0xbdd000000000) 60) 0x0) 60) 0xbdd000000000000)
def pn_175 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x422422422bdd 60) 0x422422422422422) 60) 0x422bdd422422422) 60) 0x422422422422422) 60) 0xbdd422422422422)
def pn_176 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfff000000000000 60) 0xfff000000000fff) 60) 0x0)
def pn_177 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x940940940940 60) 0x940940940940940) 60) 0x940940940940940) 60) 0x940940940940940) 60) 0x940940940940940)
def pn_178 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x6bf000000000000 60) 0x6bf0000000006bf) 60) 0x0)
def pn_179 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x940940940940 60) 0x940940940940940) 60) 0x6bf940940940940) 60) 0x6bf9409409406bf) 60) 0x940940940940940)
def m0 : ℕ := Nat.sub (Nat.shiftLeft 1 20) 1
def w0 : List W := mkIw 1864128 549184 []
abbrev f0 := fnN true 1864128 549184 1314944 m0 0
abbrev r0 := rsN m0 0 0 5 w0
lemma c0 : chkN 1864128 549184 1314944 m0 0 0 5 [] w0 = true := by decide +kernel
lemma q1: Q r0 (f0 5) := by decide +kernel
lemma s0 : SubR 1864128 5 := pSub c0 ball_nil q1
def m1 : ℕ := Nat.sub (Nat.shiftLeft 1 20) 1
def w1 : List W := mkIw 5059776 598080 []
abbrev f1 := fnN true 5059776 598080 4461696 m1 0
abbrev r1 := rsN m1 0 0 5 w1
lemma c1 : chkN 5059776 598080 4461696 m1 0 0 5 [] w1 = true := by decide +kernel
lemma q2: Q r1 (f1 5) := by decide +kernel
lemma s1 : SubR 5059776 5 := pSub c1 ball_nil q2
lemma s2 : SubR 9320640 5 :=
  permSubRefuteBy [(20,23),(14,17),(8,11)] (by decide +kernel) (by decide +kernel) (permInputsChecked (by decide +kernel)) s0
def m3 : ℕ := Nat.sub (Nat.shiftLeft 1 18) 1
def w3 : List W := mkIw 117469632 50356544 []
abbrev f3 := fnN true 117469632 50356544 67113088 m3 0
abbrev r3 := rsN m3 0 0 5 w3
lemma c3 : chkN 117469632 50356544 67113088 m3 0 0 5 [] w3 = true := by decide +kernel
lemma q3: Q r3 (f3 5) := by decide +kernel
lemma s3 : SubR 117469632 5 := pSub c3 ball_nil q3
lemma s4 : SubR 352408896 5 :=
  permSubRefuteBy [(25,28),(13,16),(7,10)] (by decide +kernel) (by decide +kernel) (permInputsChecked (by decide +kernel)) s3
lemma s5 : SubR 587348160 5 :=
  permSubRefuteBy [(26,29),(14,17),(8,11)] (by decide +kernel) (by decide +kernel) (permInputsChecked (by decide +kernel)) s3
lemma s6 : SubR 822287424 5 :=
  permSubRefuteBy [(26,29),(25,28),(14,17),(13,16),(8,11),(7,10)] (by decide +kernel) (by decide +kernel) (permInputsChecked (by decide +kernel)) s3
lemma s7 : SubR 119275968 5 :=
  permSubRefuteBy [(12,14),(18,20),(14,26),(13,25),(12,24),(6,8)] (by decide +kernel) (by decide +kernel) (permInputsChecked (by decide +kernel)) s0
lemma s8 : SubR 374867328 5 :=
  permSubRefuteBy [(12,16),(12,18),(18,28),(16,26),(13,25),(12,20),(6,8)] (by decide +kernel) (by decide +kernel) (permInputsChecked (by decide +kernel)) s1
lemma s9 : SubR 596379840 5 :=
  permSubRefuteBy [(13,14),(12,18),(18,29),(18,20),(14,25),(13,24),(12,23),(6,11),(6,8)] (by decide +kernel) (by decide +kernel) (permInputsChecked (by decide +kernel)) s0
lemma s10 : SubR 851971200 5 :=
  permSubRefuteBy [(12,18),(18,29),(16,28),(13,25),(12,23),(6,11)] (by decide +kernel) (by decide +kernel) (permInputsChecked (by decide +kernel)) s1
lemma s11 : SubR 37581109440 5 :=
  permSubRefuteBy [(18,19),(20,35),(19,31),(18,30),(8,17),(8,14),(8,11),(7,12),(6,13)] (by decide +kernel) (by decide +kernel) (permInputsChecked (by decide +kernel)) s0
lemma s12 : SubR 52613553216 5 :=
  permSubRefuteBy [(18,19),(20,35),(19,34),(18,30),(8,17),(6,16),(8,14),(7,12),(8,11),(7,10),(6,13)] (by decide +kernel) (by decide +kernel) (permInputsChecked (by decide +kernel)) s0
lemma s13 : SubR 37590141120 5 :=
  permSubRefuteBy [(10,18),(22,35),(6,19),(7,18),(10,31),(6,30),(7,23),(10,16),(10,11),(7,12),(6,13)] (by decide +kernel) (by decide +kernel) (permInputsChecked (by decide +kernel)) s1
lemma s14 : SubR 40812153216 5 :=
  permSubRefuteBy [(18,19),(10,19),(22,35),(6,19),(18,32),(10,31),(6,23),(7,20),(10,16),(10,11),(6,13),(7,12),(6,8)] (by decide +kernel) (by decide +kernel) (permInputsChecked (by decide +kernel)) s1
lemma s15 : SubR 7518056448 5 :=
  permSubRefuteBy [(8,32),(7,31),(6,30)] (by decide +kernel) (by decide +kernel) (permInputsChecked (by decide +kernel)) s0
lemma s16 : SubR 20406153216 5 :=
  permSubRefuteBy [(10,34),(7,31),(6,30)] (by decide +kernel) (by decide +kernel) (permInputsChecked (by decide +kernel)) s1
lemma s17 : SubR 37590282240 5 :=
  permSubRefuteBy [(7,10),(6,10),(7,22),(22,35),(6,16),(16,31),(10,30),(7,23),(6,17)] (by decide +kernel) (by decide +kernel) (permInputsChecked (by decide +kernel)) s1
lemma s18 : SubR 41439725952 5 :=
  permSubRefuteBy [(6,7),(22,35),(19,32),(18,31),(10,29),(6,26),(7,25),(10,16),(10,11),(6,13),(7,12),(6,8)] (by decide +kernel) (by decide +kernel) (permInputsChecked (by decide +kernel)) s1
lemma s19 : SubR 56706993408 5 :=
  permSubRefuteBy [(18,19),(7,10),(22,35),(19,34),(18,32),(7,29),(6,28),(10,26),(7,16),(10,12),(6,13),(7,11),(6,8)] (by decide +kernel) (by decide +kernel) (permInputsChecked (by decide +kernel)) s1
lemma s20 : SubR 7633661952 5 :=
  permSubRefuteBy [(12,26),(14,25),(13,24),(6,14),(8,13),(7,12),(8,32),(7,31),(6,30)] (by decide +kernel) (by decide +kernel) (permInputsChecked (by decide +kernel)) s3
lemma s21 : SubR 38168309760 5 :=
  permSubRefuteBy [(18,20),(18,19),(12,14),(12,13),(20,35),(19,31),(18,30),(14,29),(8,13),(7,12),(8,25),(7,24),(6,17)] (by decide +kernel) (by decide +kernel) (permInputsChecked (by decide +kernel)) s0
lemma s22 : SubR 40349356032 5 :=
  permSubRefuteBy [(12,14),(13,18),(14,20),(12,19),(20,35),(19,32),(18,30),(8,14),(13,29),(7,12),(8,26),(7,24),(6,17)] (by decide +kernel) (by decide +kernel) (permInputsChecked (by decide +kernel)) s0
lemma s23 : SubR 7635468288 5 :=
  permSubRefuteBy [(8,12),(7,13),(6,14),(18,20),(14,32),(13,31),(12,30),(8,26),(7,25),(6,24)] (by decide +kernel) (by decide +kernel) (permInputsChecked (by decide +kernel)) s0
lemma s24 : SubR 23997186048 5 :=
  permSubRefuteBy [(6,10),(10,16),(10,12),(7,13),(6,18),(18,34),(16,32),(13,31),(12,28),(10,26),(7,25),(6,20)] (by decide +kernel) (by decide +kernel) (permInputsChecked (by decide +kernel)) s1
def l25 : List (ℕ × ℕ) := [(1864128,6)]
def g25 : ℕ := 0x20
def b25 : ℕ := 0x20
def m25 : ℕ := Nat.sub (Nat.shiftLeft 1 32) 1
def w25 : List W := mkIw 3994560 2679616 l25
abbrev f25 := fnN true 3994560 2679616 1314944 m25 g25
abbrev r25 := rsN m25 g25 b25 6 w25
lemma c25 : chkN 3994560 2679616 1314944 m25 g25 b25 6 l25 w25 = true := by decide +kernel
lemma q4: Q r25 (f25 6) := by decide +kernel
lemma s25 : SubR 3994560 6 := pSub c25 (ball_cons s0 ball_nil) q4
def l26 : List (ℕ × ℕ) := [(1864128,6),(5059776,6)]
def g26 : ℕ := 0x820
def b26 : ℕ := 0x820
def m26 : ℕ := Nat.sub (Nat.shiftLeft 1 36) 1
def w26 : List W := mkIw 6124992 614720 l26
lemma s26 : SubR 6124992 6 :=
  eSub 6124992 614720 5510272 m26 g26 b26 6 l26 w26 (by decide +kernel) (ball_cons s0 (ball_cons s1 ball_nil)) (by decide +kernel)
def l27 : List (ℕ × ℕ) := [(5059776,6)]
def g27 : ℕ := 0x20
def b27 : ℕ := 0x20
def m27 : ℕ := Nat.sub (Nat.shiftLeft 1 35) 1
def w27 : List W := mkIw 7190208 2728512 l27
abbrev f27 := fnN true 7190208 2728512 4461696 m27 g27
abbrev r27 := rsN m27 g27 b27 6 w27
lemma c27 : chkN 7190208 2728512 4461696 m27 g27 b27 6 l27 w27 = true := by decide +kernel
lemma q5: Q r27 (f27 6) := by decide +kernel
lemma s27 : SubR 7190208 6 := pSub c27 (ball_cons s1 ball_nil) q5
lemma s28 : SubR 11451072 6 :=
  permSubRefuteBy [(20,23),(14,17),(8,11)] (by decide +kernel) (by decide +kernel) (permInputsChecked (by decide +kernel)) s25
lemma s29 : SubR 13581504 6 :=
  permSubRefuteBy [(20,23),(14,17),(8,11)] (by decide +kernel) (by decide +kernel) (permInputsChecked (by decide +kernel)) s26
lemma s30 : SubR 1864135 6 :=
  permSubRefuteBy [(1,2),(12,20),(0,1),(8,13),(6,19),(2,15),(1,9),(0,21)] (by decide +kernel) (by decide +kernel) (permInputsChecked (by decide +kernel)) s25
lemma s31 : SubR 5059795 6 :=
  permSubRefuteBy [(16,19),(10,18),(7,12),(4,21),(1,15),(0,9)] (by decide +kernel) (by decide +kernel) (permInputsChecked (by decide +kernel)) s27
lemma s32 : SubR 9320675 6 :=
  permSubRefuteBy [(12,23),(12,17),(14,17),(11,14),(5,14),(8,11),(12,20),(11,13),(0,8),(6,19),(5,15),(1,9),(0,21)] (by decide +kernel) (by decide +kernel) (permInputsChecked (by decide +kernel)) s25
lemma s33 : SubR 255591360 6 :=
  permSubRefuteBy [(12,14),(18,20),(15,27),(14,26),(13,25),(12,24),(6,8)] (by decide +kernel) (by decide +kernel) (permInputsChecked (by decide +kernel)) s25
lemma s34 : SubR 391906752 6 :=
  permSubRefuteBy [(12,14),(18,20),(16,28),(14,26),(13,25),(12,24),(6,8)] (by decide +kernel) (by decide +kernel) (permInputsChecked (by decide +kernel)) s26
lemma s35 : SubR 511182720 6 :=
  permSubRefuteBy [(15,16),(12,15),(12,18),(18,28),(16,27),(15,26),(13,25),(12,20),(6,8)] (by decide +kernel) (by decide +kernel) (permInputsChecked (by decide +kernel)) s27
lemma s36 : SubR 732695232 6 :=
  permSubRefuteBy [(13,14),(12,18),(18,29),(18,20),(15,27),(14,25),(13,24),(12,23),(6,11),(6,8)] (by decide +kernel) (by decide +kernel) (permInputsChecked (by decide +kernel)) s25
lemma s37 : SubR 869010624 6 :=
  permSubRefuteBy [(13,14),(12,18),(18,29),(18,20),(16,28),(14,25),(13,24),(12,23),(6,11),(6,8)] (by decide +kernel) (by decide +kernel) (permInputsChecked (by decide +kernel)) s26
def l38 : List (ℕ × ℕ) := [(374867328,6),(851971200,6)]
def g38 : ℕ := 0x820
def b38 : ℕ := 0x820
def m38 : ℕ := Nat.sub (Nat.shiftLeft 1 35) 1
def w38 : List W := mkIw 920128896 302516480 l38
abbrev f38 := fnN true 920128896 302516480 617612416 m38 g38
abbrev r38 := rsN m38 g38 b38 6 w38
lemma c38 : chkN 920128896 302516480 617612416 m38 g38 b38 6 l38 w38 = true := by decide +kernel
lemma q6: Q r38 (f38 6) := by decide +kernel
lemma s38 : SubR 920128896 6 := pSub c38 (ball_cons s8 (ball_cons s10 ball_nil)) q6
lemma s39 : SubR 988286592 6 :=
  permSubRefuteBy [(12,18),(18,29),(16,28),(15,27),(13,25),(12,23),(6,11)] (by decide +kernel) (by decide +kernel) (permInputsChecked (by decide +kernel)) s27
lemma s40 : SubR 119275975 6 :=
  permSubRefuteBy [(8,20),(8,26),(18,20),(6,8),(12,18),(12,25),(14,24),(2,6),(1,12),(0,1),(8,19),(6,13),(2,21),(1,9),(0,15)] (by decide +kernel) (by decide +kernel) (permInputsChecked (by decide +kernel)) s25
lemma s41 : SubR 374867350 6 :=
  permSubRefuteBy [(7,19),(13,19),(7,28),(10,13),(16,19),(10,26),(16,25),(13,20),(8,13),(4,7),(10,18),(6,8),(7,12),(1,6),(4,21),(2,9),(1,15)] (by decide +kernel) (by decide +kernel) (permInputsChecked (by decide +kernel)) s27
lemma s42 : SubR 596379875 6 :=
  permSubRefuteBy [(8,20),(8,14),(14,18),(18,29),(20,25),(12,18),(8,24),(14,23),(6,11),(5,12),(11,19),(0,8),(6,13),(5,21),(1,9),(0,15)] (by decide +kernel) (by decide +kernel) (permInputsChecked (by decide +kernel)) s25
lemma s43 : SubR 851971250 6 :=
  permSubRefuteBy [(13,19),(10,13),(7,29),(16,19),(10,28),(16,25),(13,23),(11,13),(5,7),(6,11),(10,18),(4,5),(7,12),(1,6),(5,9),(4,21),(1,15)] (by decide +kernel) (by decide +kernel) (permInputsChecked (by decide +kernel)) s27
def l44 : List (ℕ × ℕ) := [(1864128,6),(119275968,6),(117469632,6)]
def g44 : ℕ := 0x20820
def b44 : ℕ := 0x20820
def m44 : ℕ := Nat.sub (Nat.shiftLeft 1 35) 1
def w44 : List W := mkIw 119304640 50880832 l44
lemma s44 : SubR 119304640 6 :=
  eSub 119304640 50880832 68423808 m44 g44 b44 6 l44 w44 (by decide +kernel) (ball_cons s0 (ball_cons s7 (ball_cons s3 ball_nil))) (by decide +kernel)
lemma s45 : SubR 323826880 6 :=
  permSubRefuteBy [(21,28),(16,19),(15,25),(10,18),(9,24),(7,12)] (by decide +kernel) (by decide +kernel) (permInputsChecked (by decide +kernel)) s27
def l46 : List (ℕ × ℕ) := [(352408896,6)]
def g46 : ℕ := 0x20
def b46 : ℕ := 0x20
def m46 : ℕ := Nat.sub (Nat.shiftLeft 1 36) 1
def w46 : List W := mkIw 357913920 285294912 l46
abbrev f46 := fnN true 357913920 285294912 72619008 m46 g46
abbrev r46 := rsN m46 g46 b46 6 w46
lemma c46 : chkN 357913920 285294912 72619008 m46 g46 b46 6 l46 w46 = true := by decide +kernel
lemma q7: Q r46 (f46 6) := by decide +kernel
lemma s46 : SubR 357913920 6 := pSub c46 (ball_cons s4 ball_nil) q7
lemma s47 : SubR 374957440 6 :=
  permSubRefuteBy [(19,28),(7,10),(16,19),(10,26),(16,21),(13,25),(13,15),(7,20),(10,18),(9,14),(7,12),(6,8)] (by decide +kernel) (by decide +kernel) (permInputsChecked (by decide +kernel)) s27
lemma s48 : SubR 596523200 6 :=
  permSubRefuteBy [(26,29),(20,23),(14,17),(8,11)] (by decide +kernel) (by decide +kernel) (permInputsChecked (by decide +kernel)) s44
lemma s49 : SubR 835132480 6 :=
  permSubRefuteBy [(26,29),(20,23),(14,17),(8,11)] (by decide +kernel) (by decide +kernel) (permInputsChecked (by decide +kernel)) s46
lemma s50 : SubR 852176000 6 :=
  permSubRefuteBy [(7,19),(7,10),(19,29),(16,19),(10,28),(16,21),(13,25),(13,15),(7,23),(10,18),(9,17),(7,12),(6,11)] (by decide +kernel) (by decide +kernel) (permInputsChecked (by decide +kernel)) s27
lemma s51 : SubR 41876093376 6 :=
  permSubRefuteBy [(20,21),(18,19),(21,35),(20,32),(19,31),(18,30),(8,17),(9,14),(9,11),(8,15),(7,12),(6,13)] (by decide +kernel) (by decide +kernel) (permInputsChecked (by decide +kernel)) s25
lemma s52 : SubR 46171077312 6 :=
  permSubRefuteBy [(20,21),(18,19),(21,35),(20,33),(19,31),(18,30),(8,17),(8,14),(9,15),(8,11),(7,12),(6,13)] (by decide +kernel) (by decide +kernel) (permInputsChecked (by decide +kernel)) s25
lemma s53 : SubR 56908537152 6 :=
  permSubRefuteBy [(18,20),(18,21),(18,19),(21,35),(20,34),(19,32),(18,30),(8,17),(6,16),(9,14),(7,12),(9,11),(8,15),(7,10),(6,13)] (by decide +kernel) (by decide +kernel) (permInputsChecked (by decide +kernel)) s25
lemma s54 : SubR 61203521088 6 :=
  permSubRefuteBy [(18,20),(18,21),(18,19),(21,35),(20,34),(19,33),(18,30),(8,17),(6,16),(8,14),(7,12),(9,15),(8,11),(7,10),(6,13)] (by decide +kernel) (by decide +kernel) (permInputsChecked (by decide +kernel)) s25
lemma s55 : SubR 37581109475 6 :=
  permSubRefuteBy [(12,18),(6,18),(6,35),(12,31),(18,30),(17,18),(13,17),(5,11),(13,19),(7,12),(11,14),(1,6),(0,6),(7,20),(6,8),(5,15),(1,21),(0,9)] (by decide +kernel) (by decide +kernel) (permInputsChecked (by decide +kernel)) s25
lemma s56 : SubR 52613553265 6 :=
  permSubRefuteBy [(6,12),(6,35),(18,34),(12,30),(17,18),(13,17),(12,19),(12,16),(10,13),(7,12),(11,14),(10,20),(5,7),(4,6),(0,7),(6,8),(5,15),(4,21),(0,9)] (by decide +kernel) (by decide +kernel) (permInputsChecked (by decide +kernel)) s25
lemma s57 : SubR 46182173376 6 :=
  permSubRefuteBy [(18,21),(10,18),(22,35),(9,21),(6,19),(7,18),(10,33),(9,31),(6,30),(7,23),(10,16),(10,11),(9,15),(7,12),(6,13)] (by decide +kernel) (by decide +kernel) (permInputsChecked (by decide +kernel)) s27
lemma s58 : SubR 49404185472 6 :=
  permSubRefuteBy [(18,21),(10,19),(22,35),(9,21),(6,19),(18,33),(10,32),(9,31),(6,23),(7,20),(10,16),(10,11),(9,15),(6,13),(7,12),(6,8)] (by decide +kernel) (by decide +kernel) (permInputsChecked (by decide +kernel)) s27
lemma s59 : SubR 37590141155 6 :=
  permSubRefuteBy [(10,18),(22,35),(18,31),(12,18),(16,30),(10,23),(6,11),(5,12),(11,19),(1,10),(0,1),(6,13),(5,21),(1,9),(0,15)] (by decide +kernel) (by decide +kernel) (permInputsChecked (by decide +kernel)) s27
lemma s60 : SubR 40812153254 6 :=
  permSubRefuteBy [(10,16),(16,18),(22,35),(10,32),(6,12),(18,31),(16,23),(6,20),(11,12),(8,12),(11,19),(5,10),(2,6),(8,13),(1,6),(5,21),(2,15),(1,9)] (by decide +kernel) (by decide +kernel) (permInputsChecked (by decide +kernel)) s27
lemma s61 : SubR 16110120960 6 :=
  permSubRefuteBy [(9,33),(8,32),(7,31),(6,30)] (by decide +kernel) (by decide +kernel) (permInputsChecked (by decide +kernel)) s25
lemma s62 : SubR 24702185472 6 :=
  permSubRefuteBy [(10,34),(8,32),(7,31),(6,30)] (by decide +kernel) (by decide +kernel) (permInputsChecked (by decide +kernel)) s26
lemma s63 : SubR 41886314496 6 :=
  permSubRefuteBy [(7,10),(6,8),(7,22),(22,35),(6,16),(16,32),(10,31),(8,30),(7,23),(6,17)] (by decide +kernel) (by decide +kernel) (permInputsChecked (by decide +kernel)) s26
lemma s64 : SubR 46182346752 6 :=
  permSubRefuteBy [(7,10),(6,9),(7,22),(22,35),(6,16),(16,33),(10,31),(9,30),(7,23),(6,17)] (by decide +kernel) (by decide +kernel) (permInputsChecked (by decide +kernel)) s27
lemma s65 : SubR 7518056455 6 :=
  permSubRefuteBy [(7,13),(7,19),(19,32),(6,19),(13,31),(8,13),(12,20),(7,30),(2,8),(1,7),(0,6),(2,15),(1,9),(0,21)] (by decide +kernel) (by decide +kernel) (permInputsChecked (by decide +kernel)) s25
lemma s66 : SubR 20406153235 6 :=
  permSubRefuteBy [(6,18),(6,34),(10,18),(16,19),(12,31),(7,12),(10,30),(4,6),(1,7),(0,6),(4,21),(1,15),(0,9)] (by decide +kernel) (by decide +kernel) (permInputsChecked (by decide +kernel)) s27
lemma s67 : SubR 37590282275 6 :=
  permSubRefuteBy [(12,18),(6,18),(12,22),(22,35),(6,31),(16,18),(10,18),(10,19),(16,30),(12,23),(7,12),(10,17),(5,6),(1,7),(0,6),(5,21),(1,15),(0,9)] (by decide +kernel) (by decide +kernel) (permInputsChecked (by decide +kernel)) s27
def l68 : List (ℕ × ℕ) := [(1864128,6),(7518056448,6)]
def g68 : ℕ := 0x820
def b68 : ℕ := 0x820
def m68 : ℕ := Nat.sub (Nat.shiftLeft 1 35) 1
def w68 : List W := mkIw 7518056896 5369258304 l68
abbrev f68 := fnN true 7518056896 5369258304 2148798592 m68 g68
abbrev r68 := rsN m68 g68 b68 6 w68
lemma c68 : chkN 7518056896 5369258304 2148798592 m68 g68 b68 6 l68 w68 = true := by decide +kernel
lemma q8: Q r68 (f68 6) := by decide +kernel
lemma s68 : SubR 7518056896 6 := pSub c68 (ball_cons s0 (ball_cons s15 ball_nil)) q8
lemma s69 : SubR 20406154432 6 :=
  permSubRefuteBy [(23,29),(29,34),(23,31),(11,30),(16,23),(13,18),(16,28),(10,18),(16,19),(13,25),(7,11),(11,12),(10,20),(7,26),(6,8)] (by decide +kernel) (by decide +kernel) (permInputsChecked (by decide +kernel)) s38
def l70 : List (ℕ × ℕ) := [(9320640,6),(37581109440,6),(37590141120,6),(37590282240,6)]
def g70 : ℕ := 0x820820
def b70 : ℕ := 0x861861
def m70 : ℕ := Nat.sub (Nat.shiftLeft 1 36) 1
def w70 : List W := mkIw 37590284480 1074407488 l70
abbrev f70 := fnN true 37590284480 1074407488 36515876992 m70 g70
abbrev r70 := rsN m70 g70 b70 7 w70
lemma c70 : chkN 37590284480 1074407488 36515876992 m70 g70 b70 7 l70 w70 = true := by decide +kernel
lemma q9: Q r70 (f70 7) := by decide +kernel
lemma s70 : SubR 37590284480 7 := pSub c70 (ball_cons s2 (ball_cons s11 (ball_cons s13 (ball_cons s17 ball_nil)))) q9
lemma s71 : SubR 40812308864 6 :=
  permSubRefuteBy [(10,16),(16,18),(22,35),(10,32),(10,12),(18,31),(12,21),(16,23),(10,20),(10,15),(6,9),(12,17),(9,19),(10,14),(9,11),(6,13),(6,8)] (by decide +kernel) (by decide +kernel) (permInputsChecked (by decide +kernel)) s27
def l72 : List (ℕ × ℕ) := [(52613553216,6)]
def g72 : ℕ := 0x20
def b72 : ℕ := 0x20
def m72 : ℕ := Nat.sub (Nat.shiftLeft 1 35) 1
def w72 : List W := mkIw 52626398272 1073940544 l72
abbrev f72 := fnN true 52626398272 1073940544 51552457728 m72 g72
abbrev r72 := rsN m72 g72 b72 6 w72
lemma c72 : chkN 52626398272 1073940544 51552457728 m72 g72 b72 6 l72 w72 = true := by decide +kernel
lemma q10: Q r72 (f72 6) := by decide +kernel
lemma s72 : SubR 52626398272 6 := pSub c72 (ball_cons s12 ball_nil) q10
lemma s73 : SubR 42530245056 6 :=
  permSubRefuteBy [(18,19),(18,21),(6,7),(7,9),(22,35),(21,32),(19,31),(18,30),(10,29),(6,26),(9,25),(7,24),(10,16),(10,11),(8,9),(8,13),(7,12),(6,15)] (by decide +kernel) (by decide +kernel) (permInputsChecked (by decide +kernel)) s27
lemma s74 : SubR 50163878784 6 :=
  permSubRefuteBy [(6,7),(22,35),(21,33),(19,32),(18,31),(10,29),(9,27),(6,26),(7,25),(10,16),(10,11),(9,15),(6,13),(7,12),(6,8)] (by decide +kernel) (by decide +kernel) (permInputsChecked (by decide +kernel)) s27
lemma s75 : SubR 57797512512 6 :=
  permSubRefuteBy [(18,21),(9,10),(22,35),(21,34),(19,32),(18,30),(9,29),(6,28),(7,26),(10,24),(9,16),(10,12),(9,11),(7,13),(7,8),(6,15)] (by decide +kernel) (by decide +kernel) (permInputsChecked (by decide +kernel)) s27
lemma s76 : SubR 58888031616 6 :=
  permSubRefuteBy [(22,23),(19,20),(23,35),(22,34),(20,32),(19,31),(11,28),(10,29),(8,25),(7,26)] (by decide +kernel) (by decide +kernel) (permInputsChecked (by decide +kernel)) s38
lemma s77 : SubR 65431146240 6 :=
  permSubRefuteBy [(18,21),(18,19),(6,9),(7,10),(22,35),(21,34),(19,33),(18,32),(7,29),(9,28),(6,27),(10,26),(7,16),(10,12),(9,15),(6,13),(7,11),(6,8)] (by decide +kernel) (by decide +kernel) (permInputsChecked (by decide +kernel)) s27
lemma s78 : SubR 56706993460 6 :=
  permSubRefuteBy [(6,16),(6,12),(22,35),(10,34),(12,32),(18,29),(16,28),(6,26),(11,12),(8,12),(11,19),(7,10),(5,7),(8,13),(4,7),(2,6),(5,21),(4,9),(2,15)] (by decide +kernel) (by decide +kernel) (permInputsChecked (by decide +kernel)) s27
lemma s79 : SubR 42530402304 6 :=
  permSubRefuteBy [(18,26),(12,26),(14,24),(6,24),(20,35),(6,32),(18,31),(6,19),(13,14),(13,25),(7,12),(8,30),(7,29),(6,17)] (by decide +kernel) (by decide +kernel) (permInputsChecked (by decide +kernel)) s44
lemma s80 : SubR 46892494848 6 :=
  permSubRefuteBy [(18,21),(18,20),(18,19),(12,14),(12,13),(21,35),(20,33),(19,31),(18,30),(9,15),(14,29),(8,13),(7,12),(9,27),(8,25),(7,24),(6,17)] (by decide +kernel) (by decide +kernel) (permInputsChecked (by decide +kernel)) s25
lemma s81 : SubR 49073541120 6 :=
  permSubRefuteBy [(12,15),(12,14),(13,18),(15,21),(14,20),(12,19),(21,35),(20,33),(19,32),(18,30),(9,15),(8,14),(13,29),(7,12),(9,27),(8,26),(7,24),(6,17)] (by decide +kernel) (by decide +kernel) (permInputsChecked (by decide +kernel)) s25
lemma s82 : SubR 57797726208 6 :=
  permSubRefuteBy [(20,26),(14,26),(8,14),(14,18),(8,24),(12,26),(24,35),(6,24),(20,34),(12,32),(18,30),(12,19),(6,25),(13,14),(13,29),(7,12),(8,28),(7,17),(6,16)] (by decide +kernel) (by decide +kernel) (permInputsChecked (by decide +kernel)) s44
lemma s83 : SubR 38168309795 6 :=
  permSubRefuteBy [(12,18),(18,20),(12,14),(8,14),(8,35),(20,31),(6,30),(18,29),(6,19),(12,25),(14,24),(7,12),(6,17),(5,8),(1,7),(0,6),(5,21),(1,15),(0,9)] (by decide +kernel) (by decide +kernel) (permInputsChecked (by decide +kernel)) s25
lemma s84 : SubR 40349356069 6 :=
  permSubRefuteBy [(14,20),(8,14),(6,14),(8,35),(20,32),(6,30),(18,29),(6,19),(12,26),(13,14),(13,24),(7,12),(6,17),(5,8),(2,7),(0,6),(5,21),(2,15),(0,9)] (by decide +kernel) (by decide +kernel) (permInputsChecked (by decide +kernel)) s25
lemma s85 : SubR 38168312000 6 :=
  permSubRefuteBy [(18,20),(18,26),(26,35),(24,25),(20,31),(19,30),(18,29),(8,17),(8,14),(8,11),(7,12),(6,13)] (by decide +kernel) (by decide +kernel) (permInputsChecked (by decide +kernel)) s44
lemma s86 : SubR 40349358400 6 :=
  permSubRefuteBy [(14,20),(8,14),(8,12),(6,14),(12,35),(20,32),(6,30),(18,29),(6,19),(8,26),(13,14),(13,24),(7,12),(7,21),(6,17),(8,15),(7,11),(6,9)] (by decide +kernel) (by decide +kernel) (permInputsChecked (by decide +kernel)) s25
lemma s87 : SubR 41439881600 6 :=
  permSubRefuteBy [(12,16),(6,10),(22,35),(12,32),(6,31),(18,29),(12,21),(16,26),(10,25),(10,15),(6,9),(12,17),(9,19),(10,14),(9,11),(6,13),(6,8)] (by decide +kernel) (by decide +kernel) (permInputsChecked (by decide +kernel)) s27
lemma s88 : SubR 53435636800 6 :=
  permSubRefuteBy [(19,20),(19,26),(18,24),(26,35),(24,34),(24,25),(20,30),(19,29),(18,28),(8,17),(6,16),(8,14),(7,12),(8,11),(7,10),(6,13)] (by decide +kernel) (by decide +kernel) (permInputsChecked (by decide +kernel)) s44
lemma s89 : SubR 56707206400 6 :=
  permSubRefuteBy [(10,16),(6,16),(6,12),(22,35),(12,34),(10,32),(18,29),(12,21),(9,16),(9,28),(9,15),(6,26),(12,17),(10,19),(7,10),(9,14),(6,13),(7,11),(6,8)] (by decide +kernel) (by decide +kernel) (permInputsChecked (by decide +kernel)) s27
lemma s90 : SubR 16361717760 6 :=
  permSubRefuteBy [(9,15),(8,12),(7,13),(6,14),(18,20),(15,33),(14,32),(13,31),(12,30),(9,27),(8,26),(7,25),(6,24)] (by decide +kernel) (by decide +kernel) (permInputsChecked (by decide +kernel)) s25
lemma s91 : SubR 25087967232 6 :=
  permSubRefuteBy [(10,16),(8,12),(7,13),(6,14),(18,20),(16,34),(14,32),(13,31),(12,30),(10,28),(8,26),(7,25),(6,24)] (by decide +kernel) (by decide +kernel) (permInputsChecked (by decide +kernel)) s26
lemma s92 : SubR 42540466176 6 :=
  permSubRefuteBy [(18,32),(30,32),(6,30),(12,23),(6,35),(12,17),(22,23),(22,31),(18,34),(6,16),(10,18),(17,29),(16,26),(12,25),(11,24),(10,20),(6,19)] (by decide +kernel) (by decide +kernel) (permInputsChecked (by decide +kernel)) s72
lemma s93 : SubR 7635468295 6 :=
  permSubRefuteBy [(7,19),(7,13),(13,20),(8,20),(7,14),(8,32),(18,20),(6,19),(12,18),(6,31),(14,30),(13,26),(12,25),(7,24),(2,8),(1,7),(0,6),(2,21),(1,9),(0,15)] (by decide +kernel) (by decide +kernel) (permInputsChecked (by decide +kernel)) s25
lemma s94 : SubR 23997186070 6 :=
  permSubRefuteBy [(6,18),(6,12),(6,19),(7,12),(12,13),(7,34),(16,19),(18,32),(16,31),(6,28),(13,26),(12,25),(10,20),(4,7),(2,7),(1,6),(4,21),(2,9),(1,15)] (by decide +kernel) (by decide +kernel) (permInputsChecked (by decide +kernel)) s27
lemma s95 : SubR 7635468736 6 :=
  permSubRefuteBy [(30,32),(12,14),(18,20),(14,26),(13,25),(12,24),(6,8)] (by decide +kernel) (by decide +kernel) (permInputsChecked (by decide +kernel)) s68
lemma s96 : SubR 23997187456 6 :=
  permSubRefuteBy [(11,23),(11,29),(29,34),(23,32),(19,28),(11,31),(10,20),(7,26)] (by decide +kernel) (by decide +kernel) (permInputsChecked (by decide +kernel)) s38
lemma s97 : SubR 38177343680 6 :=
  permSubRefuteBy [(10,20),(10,14),(10,18),(22,35),(20,31),(6,8),(12,18),(16,30),(14,29),(6,25),(12,24),(8,19),(10,23),(8,11),(6,13)] (by decide +kernel) (by decide +kernel) (permInputsChecked (by decide +kernel)) s26
lemma s98 : SubR 41449687424 6 :=
  permSubRefuteBy [(22,28),(28,35),(23,29),(20,23),(22,32),(20,26),(8,11),(11,19),(10,31),(8,25)] (by decide +kernel) (by decide +kernel) (permInputsChecked (by decide +kernel)) s38
lemma s99 : SubR 7635496960 6 :=
  permSubRefuteBy [(8,32),(7,31),(6,30)] (by decide +kernel) (by decide +kernel) (permInputsChecked (by decide +kernel)) s44
lemma s100 : SubR 20724920320 6 :=
  permSubRefuteBy [(6,18),(6,21),(12,15),(6,9),(21,34),(10,18),(16,19),(15,31),(7,12),(10,30),(9,28),(7,25),(6,24)] (by decide +kernel) (by decide +kernel) (permInputsChecked (by decide +kernel)) s27
lemma s101 : SubR 22906490880 6 :=
  permSubRefuteBy [(14,28),(12,26),(16,24),(18,20),(18,22),(8,16),(6,14),(10,12),(10,34),(8,32),(6,30)] (by decide +kernel) (by decide +kernel) (permInputsChecked (by decide +kernel)) s46
lemma s102 : SubR 23997276160 6 :=
  permSubRefuteBy [(6,18),(6,12),(12,19),(6,13),(19,34),(7,10),(16,19),(18,32),(16,21),(13,31),(6,9),(13,15),(12,28),(10,26),(9,25),(7,20),(6,14)] (by decide +kernel) (by decide +kernel) (permInputsChecked (by decide +kernel)) s27
lemma s103 : SubR 38177484800 6 :=
  permSubRefuteBy [(12,18),(18,20),(14,18),(12,22),(22,35),(20,31),(6,16),(10,18),(6,19),(16,30),(14,29),(7,12),(10,25),(8,24),(7,23),(6,17)] (by decide +kernel) (by decide +kernel) (permInputsChecked (by decide +kernel)) s26
lemma s104 : SubR 40359055360 6 :=
  permSubRefuteBy [(10,32),(11,32),(6,11),(10,34),(6,35),(11,30),(10,22),(22,29),(10,23),(6,16),(16,26),(6,17),(11,24),(10,20),(6,14)] (by decide +kernel) (by decide +kernel) (permInputsChecked (by decide +kernel)) s72
lemma s105 : SubR 53448478720 6 :=
  permSubRefuteBy [(34,35),(10,11),(22,23),(16,17),(11,29),(10,28),(6,24)] (by decide +kernel) (by decide +kernel) (permInputsChecked (by decide +kernel)) s72
def l106 : List (ℕ × ℕ) := [(7190208,7),(6124992,7),(3994560,7)]
def g106 : ℕ := 0x20820
def b106 : ℕ := 0x20820
def m106 : ℕ := Nat.sub (Nat.shiftLeft 1 54) 1
def w106 : List W := mkIw 8255424 2745152 l106
lemma s106 : SubR 8255424 7 :=
  eSub 8255424 2745152 5510272 m106 g106 b106 7 l106 w106 (by decide +kernel) (ball_cons s27 (ball_cons s26 (ball_cons s25 ball_nil))) (by decide +kernel)
def l107 : List (ℕ × ℕ) := [(5059795,7),(6124992,7),(1864135,7)]
def g107 : ℕ := 0x20820
def b107 : ℕ := 0x20820
def m107 : ℕ := Nat.sub (Nat.shiftLeft 1 60) 1
def w107 : List W := mkIw 6125015 614743 l107
lemma s107 : SubR 6125015 7 :=
  eSub 6125015 614743 5510272 m107 g107 b107 7 l107 w107 (by decide +kernel) (ball_cons s31 (ball_cons s26 (ball_cons s30 ball_nil))) (by decide +kernel)
def l108 : List (ℕ × ℕ) := [(7190208,7),(5059795,7)]
def g108 : ℕ := 0x820
def b108 : ℕ := 0x820
def m108 : ℕ := Nat.sub (Nat.shiftLeft 1 55) 1
def w108 : List W := mkIw 7190235 2728539 l108
abbrev f108 := fnN true 7190235 2728539 4461696 m108 g108
abbrev r108 := rsN m108 g108 b108 7 w108
lemma c108 : chkN 7190235 2728539 4461696 m108 g108 b108 7 l108 w108 = true := by decide +kernel
lemma q11: Q r108 (f108 7) := by decide +kernel
lemma s108 : SubR 7190235 7 := pSub c108 (ball_cons s27 (ball_cons s31 ball_nil)) q11
lemma s109 : SubR 528222144 7 :=
  permSubRefuteBy [(12,14),(18,20),(16,28),(15,27),(14,26),(13,25),(12,24),(6,8)] (by decide +kernel) (by decide +kernel) (permInputsChecked (by decide +kernel)) s106
lemma s110 : SubR 1005326016 7 :=
  permSubRefuteBy [(13,14),(12,18),(18,29),(18,20),(16,28),(15,27),(14,25),(13,24),(12,23),(6,11),(6,8)] (by decide +kernel) (by decide +kernel) (permInputsChecked (by decide +kernel)) s106
def l111 : List (ℕ × ℕ) := [(511182720,7),(988286592,7),(920128896,7)]
def g111 : ℕ := 0x20820
def b111 : ℕ := 0x20820
def m111 : ℕ := Nat.sub (Nat.shiftLeft 1 56) 1
def w111 : List W := mkIw 1056444288 438831872 l111
lemma s111 : SubR 1056444288 7 :=
  eSub 1056444288 438831872 617612416 m111 g111 b111 7 l111 w111 (by decide +kernel) (ball_cons s35 (ball_cons s39 (ball_cons s38 ball_nil))) (by decide +kernel)
lemma s112 : SubR 391906775 7 :=
  permSubRefuteBy [(12,14),(18,20),(16,28),(14,26),(13,25),(12,24),(6,8),(0,2)] (by decide +kernel) (by decide +kernel) (permInputsChecked (by decide +kernel)) s107
lemma s113 : SubR 511182750 7 :=
  permSubRefuteBy [(15,16),(12,15),(12,18),(18,28),(16,27),(15,26),(13,25),(12,20),(6,8),(0,2)] (by decide +kernel) (by decide +kernel) (permInputsChecked (by decide +kernel)) s108
lemma s114 : SubR 869010675 7 :=
  permSubRefuteBy [(13,14),(12,18),(18,29),(18,20),(16,28),(14,25),(13,24),(12,23),(6,11),(6,8),(0,5),(0,2)] (by decide +kernel) (by decide +kernel) (permInputsChecked (by decide +kernel)) s107
def l115 : List (ℕ × ℕ) := [(374867350,7),(851971250,7),(920128896,7)]
def g115 : ℕ := 0x20820
def b115 : ℕ := 0x20820
def m115 : ℕ := Nat.sub (Nat.shiftLeft 1 63) 1
def w115 : List W := mkIw 920128950 302516534 l115
abbrev f115 := fnN true 920128950 302516534 617612416 m115 g115
abbrev r115 := rsN m115 g115 b115 7 w115
lemma c115 : chkN 920128950 302516534 617612416 m115 g115 b115 7 l115 w115 = true := by decide +kernel
lemma q12: Q r115 (f115 7) := by decide +kernel
lemma s115 : SubR 920128950 7 := pSub c115 (ball_cons s41 (ball_cons s43 (ball_cons s38 ball_nil))) q12
lemma s116 : SubR 988286650 7 :=
  permSubRefuteBy [(12,18),(18,29),(16,28),(15,27),(13,25),(12,23),(6,11),(0,5)] (by decide +kernel) (by decide +kernel) (permInputsChecked (by decide +kernel)) s108
def l117 : List (ℕ × ℕ) := [(119304640,7),(3994560,7),(255591360,7)]
def g117 : ℕ := 0x20820
def b117 : ℕ := 0x20820
def m117 : ℕ := Nat.sub (Nat.shiftLeft 1 55) 1
def w117 : List W := mkIw 255652800 187228992 l117
lemma s117 : SubR 255652800 7 :=
  eSub 255652800 187228992 68423808 m117 g117 b117 7 l117 w117 (by decide +kernel) (ball_cons s44 (ball_cons s25 (ball_cons s33 ball_nil))) (by decide +kernel)
def l118 : List (ℕ × ℕ) := [(323826880,7),(374957440,7),(119304640,7),(6124992,7),(391906752,7),(357913920,7),(1864128,6),(119275968,6),(117469632,6),(352408896,6),(5059776,6),(374867328,6)]
def g118 : ℕ := 0x820820820820820820
def b118 : ℕ := 0x8a28a28a2861861861
def m118 : ℕ := Nat.sub (Nat.shiftLeft 1 63) 1
def w118 : List W := mkIw 392000960 319381824 l118
abbrev f118 := fnN true 392000960 319381824 72619136 m118 g118
abbrev r118 := rsN m118 g118 b118 8 w118
lemma c118 : chkN 392000960 319381824 72619136 m118 g118 b118 8 l118 w118 = true := by decide +kernel
lemma q13: Q r118 (f118 8) := by decide +kernel
lemma s118 : SubR 392000960 8 := pSub c118 (ball_cons s45 (ball_cons s47 (ball_cons s44 (ball_cons s26 (ball_cons s34 (ball_cons s46 (ball_cons s0 (ball_cons s7 (ball_cons s3 (ball_cons s4 (ball_cons s1 (ball_cons s8 ball_nil)))))))))))) q13
lemma s119 : SubR 460175040 7 :=
  permSubRefuteBy [(4,28),(3,27),(1,25),(0,24)] (by decide +kernel) (by decide +kernel) (permInputsChecked (by decide +kernel)) s108
def l120 : List (ℕ × ℕ) := [(357913920,7),(352408896,6)]
def g120 : ℕ := 0x820
def b120 : ℕ := 0x860
def m120 : ℕ := Nat.sub (Nat.shiftLeft 1 60) 1
def w120 : List W := mkIw 494262080 421643072 l120
abbrev f120 := fnN true 494262080 421643072 72619008 m120 g120
abbrev r120 := rsN m120 g120 b120 7 w120
lemma c120 : chkN 494262080 421643072 72619008 m120 g120 b120 7 l120 w120 = true := by decide +kernel
lemma q14: Q r120 (f120 7) := by decide +kernel
lemma s120 : SubR 494262080 7 := pSub c120 (ball_cons s46 (ball_cons s4 ball_nil)) q14
lemma s121 : SubR 511305600 7 :=
  permSubRefuteBy [(15,16),(12,16),(13,16),(15,18),(18,28),(4,16),(3,15),(0,13),(1,13),(12,27),(0,6),(6,26),(4,25),(3,20),(1,14),(0,8)] (by decide +kernel) (by decide +kernel) (permInputsChecked (by decide +kernel)) s108
lemma s122 : SubR 869219520 8 :=
  permSubRefuteBy [(26,29),(20,23),(14,17),(8,11)] (by decide +kernel) (by decide +kernel) (permInputsChecked (by decide +kernel)) s118
lemma s123 : SubR 971480640 7 :=
  permSubRefuteBy [(26,29),(20,23),(14,17),(8,11)] (by decide +kernel) (by decide +kernel) (permInputsChecked (by decide +kernel)) s120
def l124 : List (ℕ × ℕ) := [(119304640,7),(1864135,7),(119275975,7)]
def g124 : ℕ := 0x20820
def b124 : ℕ := 0x20820
def m124 : ℕ := Nat.sub (Nat.shiftLeft 1 50) 1
def w124 : List W := mkIw 119304647 50880839 l124
lemma s124 : SubR 119304647 7 :=
  eSub 119304647 50880839 68423808 m124 g124 b124 7 l124 w124 (by decide +kernel) (ball_cons s44 (ball_cons s30 (ball_cons s40 ball_nil))) (by decide +kernel)
lemma s125 : SubR 46182173419 7 :=
  permSubRefuteBy [(18,21),(10,18),(22,35),(9,21),(6,19),(7,18),(10,33),(9,31),(6,30),(7,23),(10,16),(10,11),(9,15),(7,12),(6,13),(4,5),(0,1)] (by decide +kernel) (by decide +kernel) (permInputsChecked (by decide +kernel)) s108
lemma s126 : SubR 49404185518 7 :=
  permSubRefuteBy [(18,21),(10,19),(22,35),(9,21),(6,19),(18,33),(10,32),(9,31),(6,23),(7,20),(10,16),(10,11),(9,15),(6,13),(7,12),(6,8),(4,5),(0,1),(0,2)] (by decide +kernel) (by decide +kernel) (permInputsChecked (by decide +kernel)) s108
lemma s127 : SubR 33294249984 7 :=
  permSubRefuteBy [(10,34),(9,33),(8,32),(7,31),(6,30)] (by decide +kernel) (by decide +kernel) (permInputsChecked (by decide +kernel)) s106
lemma s128 : SubR 28998217755 7 :=
  permSubRefuteBy [(10,34),(9,33),(7,31),(6,30)] (by decide +kernel) (by decide +kernel) (permInputsChecked (by decide +kernel)) s108
lemma s129 : SubR 46182346795 7 :=
  permSubRefuteBy [(7,10),(6,9),(7,22),(22,35),(6,16),(16,33),(10,31),(9,30),(7,23),(6,17),(4,5)] (by decide +kernel) (by decide +kernel) (permInputsChecked (by decide +kernel)) s108
def l130 : List (ℕ × ℕ) := [(3994560,7),(16110120960,7),(7518056896,7)]
def g130 : ℕ := 0x20820
def b130 : ℕ := 0x20820
def m130 : ℕ := Nat.sub (Nat.shiftLeft 1 55) 1
def w130 : List W := mkIw 16110121920 13961323328 l130
abbrev f130 := fnN true 16110121920 13961323328 2148798592 m130 g130
abbrev r130 := rsN m130 g130 b130 7 w130
lemma c130 : chkN 16110121920 13961323328 2148798592 m130 g130 b130 7 l130 w130 = true := by decide +kernel
lemma q15: Q r130 (f130 7) := by decide +kernel
lemma s130 : SubR 16110121920 7 := pSub c130 (ball_cons s25 (ball_cons s61 (ball_cons s68 ball_nil))) q15
def l131 : List (ℕ × ℕ) := [(6124992,7),(24702185472,7),(7518056896,7),(20406154432,7)]
def g131 : ℕ := 0x820820
def b131 : ℕ := 0x820820
def m131 : ℕ := Nat.sub (Nat.shiftLeft 1 64) 1
def w131 : List W := mkIw 24702186944 5369323840 l131
lemma s131 : SubR 24702186944 7 :=
  eSub 24702186944 5369323840 19332863104 m131 g131 b131 7 l131 w131 (by decide +kernel) (ball_cons s26 (ball_cons s62 (ball_cons s68 (ball_cons s69 ball_nil)))) (by decide +kernel)
lemma s132 : SubR 28998219456 7 :=
  permSubRefuteBy [(23,29),(5,11),(29,34),(11,33),(23,31),(5,30),(21,23),(4,21),(11,28),(10,18),(11,19),(5,25),(4,7),(11,16),(10,20),(1,15),(7,26),(1,8),(5,13),(4,12),(2,9),(1,6)] (by decide +kernel) (by decide +kernel) (permInputsChecked (by decide +kernel)) s115
def l133 : List (ℕ × ℕ) := [(37590284480,8),(40812308864,7),(41886314496,7),(41876093376,7),(7518056896,7),(1864128,6),(7518056448,6),(40812153216,6)]
def g133 : ℕ := 0x820820820820
def b133 : ℕ := 0x8a28a1861860
def m133 : ℕ := Nat.sub (Nat.shiftLeft 1 63) 1
def w133 : List W := mkIw 41886316992 5369391424 l133
abbrev f133 := fnN true 41886316992 5369391424 36516925568 m133 g133
abbrev r133 := rsN m133 g133 b133 8 w133
lemma c133 : chkN 41886316992 5369391424 36516925568 m133 g133 b133 8 l133 w133 = true := by decide +kernel
lemma q16: Q r133 (f133 8) := by decide +kernel
lemma s133 : SubR 41886316992 8 := pSub c133 (ball_cons s70 (ball_cons s71 (ball_cons s63 (ball_cons s51 (ball_cons s68 (ball_cons s0 (ball_cons s15 (ball_cons s14 ball_nil)))))))) q16
def l134 : List (ℕ × ℕ) := [(37590284480,8),(46182173376,7),(46182346752,7),(11451072,7),(46171077312,7)]
def g134 : ℕ := 0x20820820
def b134 : ℕ := 0x21861860
def m134 : ℕ := Nat.sub (Nat.shiftLeft 1 60) 1
def w134 : List W := mkIw 46182349504 9666472512 l134
abbrev f134 := fnN true 46182349504 9666472512 36515876992 m134 g134
abbrev r134 := rsN m134 g134 b134 8 w134
lemma c134 : chkN 46182349504 9666472512 36515876992 m134 g134 b134 8 l134 w134 = true := by decide +kernel
lemma q17: Q r134 (f134 8) := by decide +kernel
lemma s134 : SubR 46182349504 8 := pSub c134 (ball_cons s70 (ball_cons s57 (ball_cons s64 (ball_cons s28 (ball_cons s52 ball_nil))))) q17
def l135 : List (ℕ × ℕ) := [(37590284480,8),(13581504,7),(20406154432,7),(52626398272,7),(52613553216,6),(5059776,6),(37590141120,6),(20406153216,6)]
def g135 : ℕ := 0x820820820820
def b135 : ℕ := 0x8a28a2861860
def m135 : ℕ := Nat.sub (Nat.shiftLeft 1 63) 1
def w135 : List W := mkIw 54774414528 1074473024 l135
abbrev f135 := fnN true 54774414528 1074473024 53699941504 m135 g135
abbrev r135 := rsN m135 g135 b135 8 w135
lemma c135 : chkN 54774414528 1074473024 53699941504 m135 g135 b135 8 l135 w135 = true := by decide +kernel
lemma q18: Q r135 (f135 8) := by decide +kernel
lemma s135 : SubR 54774414528 8 := pSub c135 (ball_cons s70 (ball_cons s29 (ball_cons s69 (ball_cons s72 (ball_cons s12 (ball_cons s1 (ball_cons s13 (ball_cons s16 ball_nil)))))))) q18
def l136 : List (ℕ × ℕ) := [(56908537152,7),(52626398272,7)]
def g136 : ℕ := 0x820
def b136 : ℕ := 0x820
def m136 : ℕ := Nat.sub (Nat.shiftLeft 1 64) 1
def w136 : List W := mkIw 56922430784 5368924480 l136
abbrev f136 := fnN true 56922430784 5368924480 51553506304 m136 g136
abbrev r136 := rsN m136 g136 b136 7 w136
lemma c136 : chkN 56922430784 5368924480 51553506304 m136 g136 b136 7 l136 w136 = true := by decide +kernel
lemma q19: Q r136 (f136 7) := by decide +kernel
lemma s136 : SubR 56922430784 7 := pSub c136 (ball_cons s53 (ball_cons s72 ball_nil)) q19
def l137 : List (ℕ × ℕ) := [(61203521088,7),(52626398272,7)]
def g137 : ℕ := 0x820
def b137 : ℕ := 0x820
def m137 : ℕ := Nat.sub (Nat.shiftLeft 1 63) 1
def w137 : List W := mkIw 61218463296 9666005568 l137
abbrev f137 := fnN true 61218463296 9666005568 51552457728 m137 g137
abbrev r137 := rsN m137 g137 b137 7 w137
lemma c137 : chkN 61218463296 9666005568 51552457728 m137 g137 b137 7 l137 w137 = true := by decide +kernel
lemma q20: Q r137 (f137 7) := by decide +kernel
lemma s137 : SubR 61218463296 7 := pSub c137 (ball_cons s54 (ball_cons s72 ball_nil)) q20
def l138 : List (ℕ × ℕ) := [(1864135,7),(7518056455,7),(7518056896,7)]
def g138 : ℕ := 0x20820
def b138 : ℕ := 0x20820
def m138 : ℕ := Nat.sub (Nat.shiftLeft 1 50) 1
def w138 : List W := mkIw 7518056903 5369258311 l138
lemma s138 : SubR 7518056903 7 :=
  eSub 7518056903 5369258311 2148798592 m138 g138 b138 7 l138 w138 (by decide +kernel) (ball_cons s30 (ball_cons s65 (ball_cons s68 ball_nil))) (by decide +kernel)
def l139 : List (ℕ × ℕ) := [(37590284480,8),(37590141155,7),(37590282275,7),(9320675,7),(37581109475,7)]
def g139 : ℕ := 0x20820820
def b139 : ℕ := 0x21861860
def m139 : ℕ := Nat.sub (Nat.shiftLeft 1 54) 1
def w139 : List W := mkIw 37590284515 1074407523 l139
abbrev f139 := fnN true 37590284515 1074407523 36515876992 m139 g139
abbrev r139 := rsN m139 g139 b139 8 w139
lemma c139 : chkN 37590284515 1074407523 36515876992 m139 g139 b139 8 l139 w139 = true := by decide +kernel
lemma q21: Q r139 (f139 8) := by decide +kernel
lemma s139 : SubR 37590284515 8 := pSub c139 (ball_cons s70 (ball_cons s59 (ball_cons s67 (ball_cons s32 (ball_cons s55 ball_nil))))) q21
def l140 : List (ℕ × ℕ) := [(52613553265,7),(52626398272,7)]
def g140 : ℕ := 0x820
def b140 : ℕ := 0x820
def m140 : ℕ := Nat.sub (Nat.shiftLeft 1 56) 1
def w140 : List W := mkIw 52626398321 1073940593 l140
lemma s140 : SubR 52626398321 7 :=
  eSub 52626398321 1073940593 51552457728 m140 g140 b140 7 l140 w140 (by decide +kernel) (ball_cons s56 (ball_cons s72 ball_nil)) (by decide +kernel)
lemma s141 : SubR 59978550720 7 :=
  permSubRefuteBy [(19,22),(20,21),(19,35),(9,19),(23,34),(22,32),(21,31),(20,30),(19,24),(11,28),(10,29),(6,9),(8,25),(7,26),(6,27)] (by decide +kernel) (by decide +kernel) (permInputsChecked (by decide +kernel)) s111
lemma s142 : SubR 67612184448 7 :=
  permSubRefuteBy [(22,23),(19,20),(23,35),(22,34),(21,33),(20,32),(19,31),(11,28),(10,29),(9,27),(8,25),(7,26)] (by decide +kernel) (by decide +kernel) (permInputsChecked (by decide +kernel)) s111
lemma s143 : SubR 42530245095 7 :=
  permSubRefuteBy [(18,19),(18,21),(6,7),(7,9),(22,35),(21,32),(19,31),(18,30),(10,29),(6,26),(9,25),(7,24),(10,16),(10,11),(8,9),(8,13),(7,12),(6,15),(4,5),(1,2),(0,1),(0,3)] (by decide +kernel) (by decide +kernel) (permInputsChecked (by decide +kernel)) s108
lemma s144 : SubR 50163878830 7 :=
  permSubRefuteBy [(6,7),(22,35),(21,33),(19,32),(18,31),(10,29),(9,27),(6,26),(7,25),(10,16),(10,11),(9,15),(6,13),(7,12),(6,8),(4,5),(0,1),(0,2)] (by decide +kernel) (by decide +kernel) (permInputsChecked (by decide +kernel)) s108
lemma s145 : SubR 57797512565 7 :=
  permSubRefuteBy [(18,21),(9,10),(22,35),(21,34),(19,32),(18,30),(9,29),(6,28),(7,26),(10,24),(9,16),(10,12),(9,11),(7,13),(7,8),(6,15),(0,4),(0,5),(1,2),(0,3)] (by decide +kernel) (by decide +kernel) (permInputsChecked (by decide +kernel)) s108
lemma s146 : SubR 65431146300 7 :=
  permSubRefuteBy [(18,21),(18,19),(6,9),(7,10),(22,35),(21,34),(19,33),(18,32),(7,29),(9,28),(6,27),(10,26),(7,16),(10,12),(9,15),(6,13),(7,11),(6,8),(0,4),(0,1),(1,5),(0,2)] (by decide +kernel) (by decide +kernel) (permInputsChecked (by decide +kernel)) s108
lemma s147 : SubR 51254587392 7 :=
  permSubRefuteBy [(8,26),(14,18),(0,2),(12,26),(14,24),(6,24),(20,35),(0,33),(18,32),(0,19),(0,1),(13,14),(13,25),(7,12),(8,31),(7,30),(6,29),(2,27),(1,17),(0,15)] (by decide +kernel) (by decide +kernel) (permInputsChecked (by decide +kernel)) s124
lemma s148 : SubR 66521911296 7 :=
  permSubRefuteBy [(20,26),(8,14),(8,18),(24,26),(0,24),(12,26),(0,35),(6,24),(20,34),(2,33),(18,32),(2,19),(0,25),(0,1),(13,14),(13,30),(7,12),(8,29),(7,28),(6,27),(2,17),(1,16),(0,15)] (by decide +kernel) (by decide +kernel) (permInputsChecked (by decide +kernel)) s124
def l149 : List (ℕ × ℕ) := [(42530245056,7),(41439881600,7),(42530402304,7),(38168312000,7),(41876093376,7),(40349358400,7),(37581109440,6),(38168309760,6),(40349356032,6),(117469632,6),(587348160,6),(7633661952,6),(41439725952,6)]
def g149 : ℕ := 0x20820820820820820820
def b149 : ℕ := 0x228a28a28a2861861861
def m149 : ℕ := Nat.sub (Nat.shiftLeft 1 60) 1
def w149 : List W := mkIw 42530404800 5419198784 l149
abbrev f149 := fnN true 42530404800 5419198784 37111206016 m149 g149
abbrev r149 := rsN m149 g149 b149 8 w149
lemma c149 : chkN 42530404800 5419198784 37111206016 m149 g149 b149 8 l149 w149 = true := by decide +kernel
lemma q22: Q r149 (f149 8) := by decide +kernel
lemma s149 : SubR 42530404800 8 := pSub c149 (ball_cons s73 (ball_cons s87 (ball_cons s79 (ball_cons s85 (ball_cons s51 (ball_cons s86 (ball_cons s11 (ball_cons s21 (ball_cons s22 (ball_cons s3 (ball_cons s5 (ball_cons s20 (ball_cons s18 ball_nil))))))))))))) q22
lemma s150 : SubR 46892497600 7 :=
  permSubRefuteBy [(18,20),(18,26),(26,35),(24,25),(21,33),(20,31),(19,30),(18,29),(8,17),(8,14),(9,15),(8,11),(7,12),(6,13)] (by decide +kernel) (by decide +kernel) (permInputsChecked (by decide +kernel)) s117
lemma s151 : SubR 50164067200 7 :=
  permSubRefuteBy [(9,10),(7,10),(22,35),(21,33),(19,32),(18,31),(9,29),(3,9),(1,3),(7,27),(1,16),(10,26),(9,15),(0,13),(7,12),(6,25),(4,17),(3,14),(1,11),(0,8)] (by decide +kernel) (by decide +kernel) (permInputsChecked (by decide +kernel)) s108
lemma s152 : SubR 57797729600 8 :=
  permSubRefuteBy [(31,34),(25,28),(13,16),(7,10)] (by decide +kernel) (by decide +kernel) (permInputsChecked (by decide +kernel)) s149
lemma s153 : SubR 58888252800 7 :=
  permSubRefuteBy [(22,23),(19,20),(23,35),(22,34),(20,32),(19,31),(4,5),(1,2),(11,28),(10,29),(8,25),(7,26),(5,17),(4,16),(2,14),(1,13)] (by decide +kernel) (by decide +kernel) (permInputsChecked (by decide +kernel)) s115
lemma s154 : SubR 65431392000 7 :=
  permSubRefuteBy [(18,21),(18,19),(6,10),(6,9),(6,7),(22,35),(21,34),(19,33),(18,32),(0,9),(3,9),(1,3),(0,29),(10,28),(1,16),(10,12),(9,15),(0,13),(7,27),(6,26),(4,17),(3,14),(1,11),(0,8)] (by decide +kernel) (by decide +kernel) (permInputsChecked (by decide +kernel)) s108
lemma s155 : SubR 33814216704 7 :=
  permSubRefuteBy [(10,16),(9,15),(8,12),(7,13),(6,14),(18,20),(16,34),(15,33),(14,32),(13,31),(12,30),(10,28),(9,27),(8,26),(7,25),(6,24)] (by decide +kernel) (by decide +kernel) (permInputsChecked (by decide +kernel)) s106
lemma s156 : SubR 25087967255 7 :=
  permSubRefuteBy [(10,16),(8,12),(7,13),(6,14),(18,20),(16,34),(14,32),(13,31),(12,30),(10,28),(8,26),(7,25),(6,24),(0,2)] (by decide +kernel) (by decide +kernel) (permInputsChecked (by decide +kernel)) s107
lemma s157 : SubR 32723435550 7 :=
  permSubRefuteBy [(6,10),(9,16),(10,15),(9,12),(7,13),(6,18),(18,34),(16,33),(15,32),(13,31),(12,28),(10,27),(9,26),(7,25),(6,20),(0,2)] (by decide +kernel) (by decide +kernel) (permInputsChecked (by decide +kernel)) s108
lemma s158 : SubR 42540466215 7 :=
  permSubRefuteBy [(18,31),(30,32),(12,31),(6,30),(12,35),(11,12),(22,23),(22,29),(11,26),(6,34),(12,16),(10,18),(17,25),(16,24),(6,20),(12,19),(5,11),(2,10),(1,6),(0,6),(5,21),(2,33),(1,15),(0,9)] (by decide +kernel) (by decide +kernel) (permInputsChecked (by decide +kernel)) s137
lemma s159 : SubR 16361718720 7 :=
  permSubRefuteBy [(30,32),(12,14),(18,20),(15,27),(14,26),(13,25),(12,24),(6,8)] (by decide +kernel) (by decide +kernel) (permInputsChecked (by decide +kernel)) s130
lemma s160 : SubR 25087968704 7 :=
  permSubRefuteBy [(30,32),(12,14),(18,20),(16,28),(14,26),(13,25),(12,24),(6,8)] (by decide +kernel) (by decide +kernel) (permInputsChecked (by decide +kernel)) s131
lemma s161 : SubR 32723437440 7 :=
  permSubRefuteBy [(5,23),(5,29),(29,34),(23,33),(1,4),(19,28),(11,32),(10,20),(1,2),(7,26),(5,31),(4,27),(2,21),(1,9)] (by decide +kernel) (by decide +kernel) (permInputsChecked (by decide +kernel)) s115
def l162 : List (ℕ × ℕ) := [(42530245056,7),(38177343680,7),(7635468736,7),(41449687424,7),(42540466176,7),(119275968,6),(596379840,6),(7635468288,6),(37590141120,6),(40812153216,6),(41439725952,6)]
def g162 : ℕ := 0x20820820820820820
def b162 : ℕ := 0x228a28a28a1861861
def m162 : ℕ := Nat.sub (Nat.shiftLeft 1 64) 1
def w162 : List W := mkIw 42540468672 5419567424 l162
abbrev f162 := fnN true 42540468672 5419567424 37120901248 m162 g162
abbrev r162 := rsN m162 g162 b162 8 w162
lemma c162 : chkN 42540468672 5419567424 37120901248 m162 g162 b162 8 l162 w162 = true := by decide +kernel
lemma q23: Q r162 (f162 8) := by decide +kernel
lemma s162 : SubR 42540468672 8 := pSub c162 (ball_cons s73 (ball_cons s97 (ball_cons s95 (ball_cons s98 (ball_cons s92 (ball_cons s7 (ball_cons s9 (ball_cons s23 (ball_cons s13 (ball_cons s14 (ball_cons s18 ball_nil))))))))))) q23
lemma s163 : SubR 46903593664 7 :=
  permSubRefuteBy [(10,16),(4,20),(2,4),(8,10),(8,14),(4,18),(22,35),(0,2),(20,33),(0,6),(12,18),(16,31),(14,30),(6,29),(12,27),(0,19),(10,25),(0,1),(8,24),(6,13),(4,23),(2,21),(1,11),(0,9)] (by decide +kernel) (by decide +kernel) (permInputsChecked (by decide +kernel)) s107
lemma s164 : SubR 50175937408 7 :=
  permSubRefuteBy [(4,22),(4,28),(4,10),(28,35),(4,5),(23,29),(20,23),(22,33),(20,26),(8,11),(11,19),(10,32),(8,25),(5,31),(4,27),(2,21),(1,9)] (by decide +kernel) (by decide +kernel) (permInputsChecked (by decide +kernel)) s115
def l165 : List (ℕ × ℕ) := [(57797512512,7),(56706993408,6)]
def g165 : ℕ := 0x820
def b165 : ℕ := 0x860
def m165 : ℕ := Nat.sub (Nat.shiftLeft 1 63) 1
def w165 : List W := mkIw 57811406144 5653924160 l165
abbrev f165 := fnN true 57811406144 5653924160 52157481984 m165 g165
abbrev r165 := rsN m165 g165 b165 7 w165
lemma c165 : chkN 57811406144 5653924160 52157481984 m165 g165 b165 7 l165 w165 = true := by decide +kernel
lemma q24: Q r165 (f165 7) := by decide +kernel
lemma s165 : SubR 57811406144 7 := pSub c165 (ball_cons s75 (ball_cons s19 ball_nil)) q24
def l166 : List (ℕ × ℕ) := [(920128896,7),(58888031616,7),(23997187456,7),(41449687424,7)]
def g166 : ℕ := 0x820820
def b166 : ℕ := 0x820820
def m166 : ℕ := Nat.sub (Nat.shiftLeft 1 60) 1
def w166 : List W := mkIw 58902187392 4597483776 l166
lemma s166 : SubR 58902187392 7 :=
  eSub 58902187392 4597483776 54304703616 m166 g166 b166 7 l166 w166 (by decide +kernel) (ball_cons s38 (ball_cons s76 (ball_cons s96 (ball_cons s98 ball_nil)))) (by decide +kernel)
lemma s167 : SubR 7635468743 7 :=
  permSubRefuteBy [(30,32),(12,14),(18,20),(14,26),(13,25),(12,24),(6,8),(0,2)] (by decide +kernel) (by decide +kernel) (permInputsChecked (by decide +kernel)) s138
lemma s168 : SubR 23997187478 7 :=
  permSubRefuteBy [(23,29),(29,34),(11,32),(23,31),(19,28),(2,11),(10,20),(1,2),(7,26),(4,21),(2,9),(1,27)] (by decide +kernel) (by decide +kernel) (permInputsChecked (by decide +kernel)) s111
lemma s169 : SubR 38177343715 7 :=
  permSubRefuteBy [(16,20),(22,35),(10,31),(20,30),(6,18),(12,18),(16,29),(8,25),(14,24),(6,23),(11,12),(11,19),(5,10),(0,8),(6,13),(5,21),(1,9),(0,15)] (by decide +kernel) (by decide +kernel) (permInputsChecked (by decide +kernel)) s106
lemma s170 : SubR 41449687462 7 :=
  permSubRefuteBy [(22,28),(10,22),(28,35),(10,32),(23,29),(20,23),(22,31),(20,26),(8,11),(11,19),(2,10),(8,25),(5,21),(2,27),(1,9)] (by decide +kernel) (by decide +kernel) (permInputsChecked (by decide +kernel)) s111
lemma s171 : SubR 16361779200 7 :=
  permSubRefuteBy [(9,33),(8,32),(7,31),(6,30)] (by decide +kernel) (by decide +kernel) (permInputsChecked (by decide +kernel)) s117
lemma s172 : SubR 25088061440 8 :=
  permSubRefuteBy [(10,34),(8,32),(7,31),(6,30)] (by decide +kernel) (by decide +kernel) (permInputsChecked (by decide +kernel)) s118
lemma s173 : SubR 29451202560 7 :=
  permSubRefuteBy [(10,34),(9,33),(7,31),(6,30),(4,28),(3,27),(1,25),(0,24)] (by decide +kernel) (by decide +kernel) (permInputsChecked (by decide +kernel)) s108
lemma s174 : SubR 31632773120 7 :=
  permSubRefuteBy [(14,28),(15,27),(12,26),(16,24),(18,20),(18,22),(8,16),(9,15),(6,14),(10,12),(10,34),(9,33),(8,32),(6,30)] (by decide +kernel) (by decide +kernel) (permInputsChecked (by decide +kernel)) s120
lemma s175 : SubR 46903767040 7 :=
  permSubRefuteBy [(0,18),(0,12),(6,12),(18,20),(2,6),(12,14),(6,8),(2,22),(22,35),(2,4),(20,33),(0,16),(10,18),(0,19),(16,31),(0,1),(14,30),(7,12),(10,29),(8,27),(7,25),(6,24),(4,23),(2,21),(1,17),(0,15)] (by decide +kernel) (by decide +kernel) (permInputsChecked (by decide +kernel)) s107
def l176 : List (ℕ × ℕ) := [(20724920320,7),(38177484800,7),(53448478720,7)]
def g176 : ℕ := 0x20820
def b176 : ℕ := 0x20820
def m176 : ℕ := Nat.sub (Nat.shiftLeft 1 64) 1
def w176 : List W := mkIw 55630049280 1393238016 l176
lemma s176 : SubR 55630049280 7 :=
  eSub 55630049280 1393238016 54236811264 m176 g176 b176 7 l176 w176 (by decide +kernel) (ball_cons s100 (ball_cons s103 (ball_cons s105 ball_nil))) (by decide +kernel)
lemma s177 : SubR 62174760960 7 :=
  permSubRefuteBy [(34,35),(10,11),(22,23),(16,17),(11,29),(10,28),(9,27),(6,24)] (by decide +kernel) (by decide +kernel) (permInputsChecked (by decide +kernel)) s137
lemma s178 : SubR 38177484835 7 :=
  permSubRefuteBy [(6,20),(12,14),(8,14),(18,22),(22,35),(8,31),(20,30),(6,16),(10,18),(6,19),(16,29),(12,25),(14,24),(7,12),(10,23),(6,17),(5,8),(1,7),(0,6),(5,21),(1,15),(0,9)] (by decide +kernel) (by decide +kernel) (permInputsChecked (by decide +kernel)) s106
lemma s179 : SubR 53448478769 7 :=
  permSubRefuteBy [(34,35),(10,11),(22,23),(16,17),(11,29),(10,28),(6,24),(4,5)] (by decide +kernel) (by decide +kernel) (permInputsChecked (by decide +kernel)) s140
lemma s180 : SubR 23997277568 7 :=
  permSubRefuteBy [(23,29),(29,34),(11,32),(23,31),(19,28),(16,21),(9,11),(9,27),(11,14),(10,20),(9,13),(7,26)] (by decide +kernel) (by decide +kernel) (permInputsChecked (by decide +kernel)) s111
lemma s181 : SubR 41449843072 7 :=
  permSubRefuteBy [(22,28),(10,22),(28,35),(10,32),(23,29),(20,23),(22,31),(20,26),(8,11),(17,21),(10,27),(11,19),(10,14),(9,13),(8,25)] (by decide +kernel) (by decide +kernel) (permInputsChecked (by decide +kernel)) s111
def l182 : List (ℕ × ℕ) := [(8255424,8),(6125015,8),(7190235,8)]
def g182 : ℕ := 0x20820
def b182 : ℕ := 0x20820
def m182 : ℕ := Nat.sub (Nat.shiftLeft 1 84) 1
def w182 : List W := mkIw 8255455 2745183 l182
lemma s182 : SubR 8255455 8 :=
  eSub 8255455 2745183 5510272 m182 g182 b182 8 l182 w182 (by decide +kernel) (ball_cons s106 (ball_cons s107 (ball_cons s108 ball_nil))) (by decide +kernel)
lemma s183 : SubR 528222175 8 :=
  permSubRefuteBy [(12,14),(18,20),(16,28),(15,27),(14,26),(13,25),(12,24),(6,8),(0,2)] (by decide +kernel) (by decide +kernel) (permInputsChecked (by decide +kernel)) s182
def l184 : List (ℕ × ℕ) := [(1056444288,8),(920128950,8),(511182750,8),(988286650,8)]
def g184 : ℕ := 0x820820
def b184 : ℕ := 0x820820
def m184 : ℕ := Nat.sub (Nat.shiftLeft 1 91) 1
def w184 : List W := mkIw 1056444350 438831934 l184
lemma s184 : SubR 1056444350 8 :=
  eSub 1056444350 438831934 617612416 m184 g184 b184 8 l184 w184 (by decide +kernel) (ball_cons s111 (ball_cons s115 (ball_cons s113 (ball_cons s116 ball_nil)))) (by decide +kernel)
def l185 : List (ℕ × ℕ) := [(392000960,9),(494262080,8),(8255424,8),(528222144,8),(460175040,8),(511305600,8),(3994560,7),(255591360,7),(117469632,6),(352408896,6)]
def g185 : ℕ := 0x820820820820820
def b185 : ℕ := 0x8e38a2861861860
def m185 : ℕ := Nat.sub (Nat.shiftLeft 1 91) 1
def w185 : List W := mkIw 528349120 455729984 l185
abbrev f185 := fnN true 528349120 455729984 72619136 m185 g185
abbrev r185 := rsN m185 g185 b185 9 w185
lemma c185 : chkN 528349120 455729984 72619136 m185 g185 b185 9 l185 w185 = true := by decide +kernel
lemma q25: Q r185 (f185 9) := by decide +kernel
lemma s185 : SubR 528349120 9 := pSub c185 (ball_cons s118 (ball_cons s120 (ball_cons s106 (ball_cons s109 (ball_cons s119 (ball_cons s121 (ball_cons s25 (ball_cons s33 (ball_cons s3 (ball_cons s4 ball_nil)))))))))) q25
lemma s186 : SubR 1005567680 9 :=
  permSubRefuteBy [(26,29),(20,23),(14,17),(8,11)] (by decide +kernel) (by decide +kernel) (permInputsChecked (by decide +kernel)) s185
lemma s187 : SubR 1056698240 8 :=
  permSubRefuteBy [(5,17),(4,16),(3,15),(2,14),(1,13)] (by decide +kernel) (by decide +kernel) (permInputsChecked (by decide +kernel)) s184
def l188 : List (ℕ × ℕ) := [(392000960,9),(6125015,8),(391906775,8),(5059795,7),(374867350,7),(357913920,7),(1864135,7),(119275975,7),(117469632,6),(352408896,6)]
def g188 : ℕ := 0x820820820820820
def b188 : ℕ := 0x8e38a28a28a1860
def m188 : ℕ := Nat.sub (Nat.shiftLeft 1 91) 1
def w188 : List W := mkIw 392000983 319381847 l188
abbrev f188 := fnN true 392000983 319381847 72619136 m188 g188
abbrev r188 := rsN m188 g188 b188 9 w188
lemma c188 : chkN 392000983 319381847 72619136 m188 g188 b188 9 l188 w188 = true := by decide +kernel
lemma q26: Q (T r188 4) (f188 9) := by decide +kernel
lemma q27: Q (D r188 4) (f188 9) := by decide +kernel
lemma q28: Q r188 (f188 9) := qa 4 q26 q27
lemma s188 : SubR 392000983 9 := pSub c188 (ball_cons s118 (ball_cons s107 (ball_cons s112 (ball_cons s31 (ball_cons s41 (ball_cons s46 (ball_cons s30 (ball_cons s40 (ball_cons s3 (ball_cons s4 ball_nil)))))))))) q28
lemma s189 : SubR 869219571 9 :=
  permSubRefuteBy [(26,29),(20,23),(14,17),(8,11),(2,5)] (by decide +kernel) (by decide +kernel) (permInputsChecked (by decide +kernel)) s188
def l190 : List (ℕ × ℕ) := [(8255424,8),(33294249984,8),(28998219456,8),(24702186944,8),(16110121920,8)]
def g190 : ℕ := 0x20820820
def b190 : ℕ := 0x20820820
def m190 : ℕ := Nat.sub (Nat.shiftLeft 1 96) 1
def w190 : List W := mkIw 33294251968 13961388864 l190
lemma s190 : SubR 33294251968 8 :=
  eSub 33294251968 13961388864 19332863104 m190 g190 b190 8 l190 w190 (by decide +kernel) (ball_cons s106 (ball_cons s127 (ball_cons s132 (ball_cons s131 (ball_cons s130 ball_nil))))) (by decide +kernel)
def l191 : List (ℕ × ℕ) := [(41886316992,9),(46182349504,9)]
def g191 : ℕ := 0x820
def b191 : ℕ := 0x820
def m191 : ℕ := Nat.sub (Nat.shiftLeft 1 91) 1
def w191 : List W := mkIw 50478382016 13961456448 l191
lemma s191 : SubR 50478382016 9 :=
  eSub 50478382016 13961456448 36516925568 m191 g191 b191 9 l191 w191 (by decide +kernel) (ball_cons s133 (ball_cons s134 ball_nil)) (by decide +kernel)
def l192 : List (ℕ × ℕ) := [(46182349504,9),(54774414528,9)]
def g192 : ℕ := 0x820
def b192 : ℕ := 0x820
def m192 : ℕ := Nat.sub (Nat.shiftLeft 1 99) 1
def w192 : List W := mkIw 63366479552 9666538048 l192
lemma s192 : SubR 63366479552 9 :=
  eSub 63366479552 9666538048 53699941504 m192 g192 b192 9 l192 w192 (by decide +kernel) (ball_cons s134 (ball_cons s135 ball_nil)) (by decide +kernel)
def l193 : List (ℕ × ℕ) := [(61218463296,8),(56922430784,8)]
def g193 : ℕ := 0x820
def b193 : ℕ := 0x820
def m193 : ℕ := Nat.sub (Nat.shiftLeft 1 96) 1
def w193 : List W := mkIw 65514495808 13960989504 l193
lemma s193 : SubR 65514495808 8 :=
  eSub 65514495808 13960989504 51553506304 m193 g193 b193 8 l193 w193 (by decide +kernel) (ball_cons s137 (ball_cons s136 ball_nil)) (by decide +kernel)
def l194 : List (ℕ × ℕ) := [(41886316992,9),(37590284515,9),(40812153254,7),(1864135,7),(41876093376,7),(7518056455,7)]
def g194 : ℕ := 0x820820820
def b194 : ℕ := 0x8a28a2820
def m194 : ℕ := Nat.sub (Nat.shiftLeft 1 91) 1
def w194 : List W := mkIw 41886317031 5369391463 l194
abbrev f194 := fnN true 41886317031 5369391463 36516925568 m194 g194
abbrev r194 := rsN m194 g194 b194 9 w194
lemma c194 : chkN 41886317031 5369391463 36516925568 m194 g194 b194 9 l194 w194 = true := by decide +kernel
lemma q29: Q r194 (f194 9) := by decide +kernel
lemma s194 : SubR 41886317031 9 := pSub c194 (ball_cons s133 (ball_cons s139 (ball_cons s60 (ball_cons s30 (ball_cons s51 (ball_cons s65 ball_nil)))))) q29
def l195 : List (ℕ × ℕ) := [(37590284515,9),(54774414528,9),(52626398321,8),(5059795,7),(37590141155,7),(20406153235,7),(52613553265,7)]
def g195 : ℕ := 0x20820820820
def b195 : ℕ := 0x228a28a1820
def m195 : ℕ := Nat.sub (Nat.shiftLeft 1 99) 1
def w195 : List W := mkIw 54774414579 1074473075 l195
abbrev f195 := fnN true 54774414579 1074473075 53699941504 m195 g195
abbrev r195 := rsN m195 g195 b195 9 w195
lemma c195 : chkN 54774414579 1074473075 53699941504 m195 g195 b195 9 l195 w195 = true := by decide +kernel
lemma q30: Q r195 (f195 9) := by decide +kernel
lemma s195 : SubR 54774414579 9 := pSub c195 (ball_cons s139 (ball_cons s135 (ball_cons s140 (ball_cons s31 (ball_cons s59 (ball_cons s66 (ball_cons s56 ball_nil))))))) q30
def l196 : List (ℕ × ℕ) := [(52626398321,8),(61218463296,8),(61203521088,7)]
def g196 : ℕ := 0x20820
def b196 : ℕ := 0x21820
def m196 : ℕ := Nat.sub (Nat.shiftLeft 1 91) 1
def w196 : List W := mkIw 61218463353 9666005625 l196
abbrev f196 := fnN true 61218463353 9666005625 51552457728 m196 g196
abbrev r196 := rsN m196 g196 b196 8 w196
lemma c196 : chkN 61218463353 9666005625 51552457728 m196 g196 b196 8 l196 w196 = true := by decide +kernel
lemma q31: Q r196 (f196 8) := by decide +kernel
lemma s196 : SubR 61218463353 8 := pSub c196 (ball_cons s140 (ball_cons s137 (ball_cons s54 ball_nil))) q31
def l197 : List (ℕ × ℕ) := [(42530404800,9),(51254587392,8),(46892497600,8),(50164067200,8),(50163878784,7),(46171077312,7),(46892494848,7),(49073541120,7),(117469632,6),(587348160,6),(7633661952,6)]
def g197 : ℕ := 0x20820820820820820
def b197 : ℕ := 0x238e38a28a2861860
def m197 : ℕ := Nat.sub (Nat.shiftLeft 1 84) 1
def w197 : List W := mkIw 51254590400 14143384384 l197
abbrev f197 := fnN true 51254590400 14143384384 37111206016 m197 g197
abbrev r197 := rsN m197 g197 b197 9 w197
lemma c197 : chkN 51254590400 14143384384 37111206016 m197 g197 b197 9 l197 w197 = true := by decide +kernel
lemma q32: Q r197 (f197 9) := by decide +kernel
lemma s197 : SubR 51254590400 9 := pSub c197 (ball_cons s149 (ball_cons s147 (ball_cons s150 (ball_cons s151 (ball_cons s74 (ball_cons s52 (ball_cons s80 (ball_cons s81 (ball_cons s3 (ball_cons s5 (ball_cons s20 ball_nil))))))))))) q32
lemma s198 : SubR 66521915200 9 :=
  permSubRefuteBy [(31,34),(25,28),(13,16),(7,10)] (by decide +kernel) (by decide +kernel) (permInputsChecked (by decide +kernel)) s197
lemma s199 : SubR 67612438400 8 :=
  permSubRefuteBy [(22,23),(19,20),(23,35),(22,34),(21,33),(20,32),(19,31),(4,5),(1,2),(11,28),(10,29),(9,27),(8,25),(7,26),(5,17),(4,16),(3,15),(2,14),(1,13)] (by decide +kernel) (by decide +kernel) (permInputsChecked (by decide +kernel)) s184
lemma s200 : SubR 42530404839 9 :=
  permSubRefuteBy [(29,31),(17,30),(1,2),(13,24),(11,32),(0,2),(7,26),(6,14),(5,33),(2,9),(1,27),(0,15)] (by decide +kernel) (by decide +kernel) (permInputsChecked (by decide +kernel)) s197
lemma s201 : SubR 57797729653 9 :=
  permSubRefuteBy [(29,34),(28,29),(29,31),(25,28),(7,25),(10,25),(13,16),(17,30),(16,24),(5,7),(4,13),(11,32),(10,26),(0,7),(6,14),(5,33),(4,27),(2,9),(0,15)] (by decide +kernel) (by decide +kernel) (permInputsChecked (by decide +kernel)) s197
lemma s202 : SubR 33814216735 8 :=
  permSubRefuteBy [(10,16),(9,15),(8,12),(7,13),(6,14),(18,20),(16,34),(15,33),(14,32),(13,31),(12,30),(10,28),(9,27),(8,26),(7,25),(6,24),(0,2)] (by decide +kernel) (by decide +kernel) (permInputsChecked (by decide +kernel)) s182
lemma s203 : SubR 33814218688 8 :=
  permSubRefuteBy [(30,32),(12,14),(18,20),(16,28),(15,27),(14,26),(13,25),(12,24),(6,8)] (by decide +kernel) (by decide +kernel) (permInputsChecked (by decide +kernel)) s190
def l204 : List (ℕ × ℕ) := [(42540468672,9),(46903593664,8),(50175937408,8),(16361718720,8),(46182173376,7),(49404185472,7),(50163878784,7),(255591360,7),(732695232,7),(16361717760,7)]
def g204 : ℕ := 0x820820820820820
def b204 : ℕ := 0x8a28a28a2861860
def m204 : ℕ := Nat.sub (Nat.shiftLeft 1 96) 1
def w204 : List W := mkIw 51266718656 14145817408 l204
abbrev f204 := fnN true 51266718656 14145817408 37120901248 m204 g204
abbrev r204 := rsN m204 g204 b204 9 w204
lemma c204 : chkN 51266718656 14145817408 37120901248 m204 g204 b204 9 l204 w204 = true := by decide +kernel
lemma q33: Q r204 (f204 9) := by decide +kernel
lemma s204 : SubR 51266718656 9 := pSub c204 (ball_cons s162 (ball_cons s163 (ball_cons s164 (ball_cons s159 (ball_cons s57 (ball_cons s58 (ball_cons s74 (ball_cons s33 (ball_cons s36 (ball_cons s90 ball_nil)))))))))) q33
def l205 : List (ℕ × ℕ) := [(42540468672,9),(58902187392,8),(59978550720,8),(25087968704,8),(57811406144,8),(57797512512,7),(391906752,7),(869010624,7),(25087967232,7),(58888031616,7),(851971200,6),(37590141120,6),(40812153216,6)]
def g205 : ℕ := 0x20820820820820820820
def b205 : ℕ := 0x238e38a28a28a1861860
def m205 : ℕ := Nat.sub (Nat.shiftLeft 1 99) 1
def w205 : List W := mkIw 59992968640 5688002880 l205
abbrev f205 := fnN true 59992968640 5688002880 54304965760 m205 g205
abbrev r205 := rsN m205 g205 b205 9 w205
lemma c205 : chkN 59992968640 5688002880 54304965760 m205 g205 b205 9 l205 w205 = true := by decide +kernel
lemma q34: Q r205 (f205 9) := by decide +kernel
lemma s205 : SubR 59992968640 9 := pSub c205 (ball_cons s162 (ball_cons s166 (ball_cons s141 (ball_cons s160 (ball_cons s165 (ball_cons s75 (ball_cons s34 (ball_cons s37 (ball_cons s91 (ball_cons s76 (ball_cons s10 (ball_cons s13 (ball_cons s14 ball_nil))))))))))))) q34
def l206 : List (ℕ × ℕ) := [(57811406144,8),(65431146240,7)]
def g206 : ℕ := 0x820
def b206 : ℕ := 0x860
def m206 : ℕ := Nat.sub (Nat.shiftLeft 1 99) 1
def w206 : List W := mkIw 66537656128 14380174144 l206
abbrev f206 := fnN true 66537656128 14380174144 52157481984 m206 g206
abbrev r206 := rsN m206 g206 b206 8 w206
lemma c206 : chkN 66537656128 14380174144 52157481984 m206 g206 b206 8 l206 w206 = true := by decide +kernel
lemma q35: Q r206 (f206 8) := by decide +kernel
lemma s206 : SubR 66537656128 8 := pSub c206 (ball_cons s165 (ball_cons s77 ball_nil)) q35
def l207 : List (ℕ × ℕ) := [(58902187392,8),(1056444288,8),(67612184448,8),(32723437440,8),(50175937408,8)]
def g207 : ℕ := 0x20820820
def b207 : ℕ := 0x20820820
def m207 : ℕ := Nat.sub (Nat.shiftLeft 1 100) 1
def w207 : List W := mkIw 67628437376 13323733760 l207
lemma s207 : SubR 67628437376 8 :=
  eSub 67628437376 13323733760 54304703616 m207 g207 b207 8 l207 w207 (by decide +kernel) (ball_cons s166 (ball_cons s111 (ball_cons s142 (ball_cons s161 (ball_cons s164 ball_nil))))) (by decide +kernel)
def l208 : List (ℕ × ℕ) := [(42540468672,9),(41449687462,8),(7635468743,8),(42540466215,8),(42530245095,8),(37590141155,7),(40812153254,7),(119275975,7),(596379875,7),(7635468295,7)]
def g208 : ℕ := 0x820820820820820
def b208 : ℕ := 0x8a28a28a1861860
def m208 : ℕ := Nat.sub (Nat.shiftLeft 1 96) 1
def w208 : List W := mkIw 42540468711 5419567463 l208
abbrev f208 := fnN true 42540468711 5419567463 37120901248 m208 g208
abbrev r208 := rsN m208 g208 b208 9 w208
lemma c208 : chkN 42540468711 5419567463 37120901248 m208 g208 b208 9 l208 w208 = true := by decide +kernel
lemma q36: Q r208 (f208 9) := by decide +kernel
lemma s208 : SubR 42540468711 9 := pSub c208 (ball_cons s162 (ball_cons s170 (ball_cons s167 (ball_cons s158 (ball_cons s143 (ball_cons s59 (ball_cons s60 (ball_cons s40 (ball_cons s42 (ball_cons s93 ball_nil)))))))))) q36
def l209 : List (ℕ × ℕ) := [(57797512565,8),(57811406144,8)]
def g209 : ℕ := 0x820
def b209 : ℕ := 0x820
def m209 : ℕ := Nat.sub (Nat.shiftLeft 1 99) 1
def w209 : List W := mkIw 57811406197 5653924213 l209
lemma s209 : SubR 57811406197 8 :=
  eSub 57811406197 5653924213 52157481984 m209 g209 b209 8 l209 w209 (by decide +kernel) (ball_cons s145 (ball_cons s165 ball_nil)) (by decide +kernel)
lemma s210 : SubR 58902187446 8 :=
  permSubRefuteBy [(28,32),(4,5),(22,35),(2,5),(20,29),(11,19),(10,31),(8,25),(5,21),(4,33),(2,27),(1,9)] (by decide +kernel) (by decide +kernel) (permInputsChecked (by decide +kernel)) s207
lemma s211 : SubR 33814343680 9 :=
  permSubRefuteBy [(10,34),(9,33),(8,32),(7,31),(6,30)] (by decide +kernel) (by decide +kernel) (permInputsChecked (by decide +kernel)) s185
def l212 : List (ℕ × ℕ) := [(25088061440,9),(55630049280,8),(23997276160,7),(42530402304,7),(57797726208,7),(41886314496,7),(42540466176,7),(40359055360,7),(38168309760,6),(37590282240,6),(23997186048,6)]
def g212 : ℕ := 0x20820820820820820
def b212 : ℕ := 0x238e38a28a28a2860
def m212 : ℕ := Nat.sub (Nat.shiftLeft 1 100) 1
def w212 : List W := mkIw 59993190400 5688221696 l212
abbrev f212 := fnN true 59993190400 5688221696 54304968704 m212 g212
abbrev r212 := rsN m212 g212 b212 9 w212
lemma c212 : chkN 59993190400 5688221696 54304968704 m212 g212 b212 9 l212 w212 = true := by decide +kernel
lemma q37: Q r212 (f212 9) := by decide +kernel
lemma s212 : SubR 59993190400 9 := pSub c212 (ball_cons s172 (ball_cons s176 (ball_cons s102 (ball_cons s79 (ball_cons s82 (ball_cons s63 (ball_cons s92 (ball_cons s104 (ball_cons s21 (ball_cons s17 (ball_cons s24 ball_nil))))))))))) q37
def l213 : List (ℕ × ℕ) := [(46903767040,8),(55630049280,8),(62174760960,8),(29451202560,8)]
def g213 : ℕ := 0x820820
def b213 : ℕ := 0x820820
def m213 : ℕ := Nat.sub (Nat.shiftLeft 1 96) 1
def w213 : List W := mkIw 64356331520 10119520256 l213
lemma s213 : SubR 64356331520 8 :=
  eSub 64356331520 10119520256 54236811264 m213 g213 b213 8 l213 w213 (by decide +kernel) (ball_cons s175 (ball_cons s176 (ball_cons s177 (ball_cons s173 ball_nil)))) (by decide +kernel)
lemma s214 : SubR 25088061463 9 :=
  permSubRefuteBy [(10,34),(8,32),(7,31),(6,30)] (by decide +kernel) (by decide +kernel) (permInputsChecked (by decide +kernel)) s188
lemma s215 : SubR 46903767083 8 :=
  permSubRefuteBy [(0,18),(0,12),(6,12),(18,20),(0,2),(12,14),(8,12),(6,22),(22,35),(2,4),(20,33),(4,16),(10,18),(4,19),(16,31),(14,30),(7,12),(10,29),(0,27),(8,25),(7,24),(6,23),(2,21),(4,17),(2,5),(1,15),(0,9)] (by decide +kernel) (by decide +kernel) (permInputsChecked (by decide +kernel)) s182
lemma s216 : SubR 49085337645 8 :=
  permSubRefuteBy [(10,32),(9,10),(11,32),(6,10),(9,34),(6,33),(11,35),(10,30),(9,22),(22,29),(9,23),(6,16),(16,27),(6,17),(11,26),(10,24),(9,20),(6,14),(2,4),(2,5)] (by decide +kernel) (by decide +kernel) (permInputsChecked (by decide +kernel)) s196
def l217 : List (ℕ × ℕ) := [(38177484835,8),(53448478769,8),(55630049280,8),(20406153235,7)]
def g217 : ℕ := 0x820820
def b217 : ℕ := 0x860820
def m217 : ℕ := Nat.sub (Nat.shiftLeft 1 96) 1
def w217 : List W := mkIw 55630049331 1393238067 l217
lemma s217 : SubR 55630049331 8 :=
  eSub 55630049331 1393238067 54236811264 m217 g217 b217 8 l217 w217 (by decide +kernel) (ball_cons s178 (ball_cons s179 (ball_cons s176 (ball_cons s66 ball_nil)))) (by decide +kernel)
lemma s218 : SubR 62174761017 8 :=
  permSubRefuteBy [(34,35),(10,11),(22,23),(16,17),(11,29),(10,28),(9,27),(6,24),(4,5)] (by decide +kernel) (by decide +kernel) (permInputsChecked (by decide +kernel)) s196
lemma s219 : SubR 32723560320 8 :=
  permSubRefuteBy [(5,23),(5,29),(29,34),(23,33),(19,28),(4,21),(1,27),(11,32),(10,20),(2,9),(7,26),(5,31),(4,16),(3,15),(2,14),(1,13)] (by decide +kernel) (by decide +kernel) (permInputsChecked (by decide +kernel)) s184
lemma s220 : SubR 49085340480 8 :=
  permSubRefuteBy [(11,32),(11,34),(9,33),(10,35),(6,30),(11,22),(22,29),(11,23),(9,16),(16,27),(9,17),(4,11),(10,26),(3,9),(5,6),(0,6),(5,24),(4,20),(3,14),(0,8)] (by decide +kernel) (by decide +kernel) (permInputsChecked (by decide +kernel)) s196
lemma s221 : SubR 50176125824 8 :=
  permSubRefuteBy [(4,22),(4,28),(4,10),(28,35),(4,5),(23,29),(20,23),(22,33),(2,4),(20,26),(8,11),(4,21),(2,27),(11,19),(10,32),(1,9),(8,25),(5,31),(4,17),(3,15),(2,14),(1,13)] (by decide +kernel) (by decide +kernel) (permInputsChecked (by decide +kernel)) s184
def l222 : List (ℕ × ℕ) := [(869219520,9),(54774414528,9)]
def g222 : ℕ := 0x820
def b222 : ℕ := 0x820
def m222 : ℕ := Nat.sub (Nat.shiftLeft 1 100) 1
def w222 : List W := mkIw 55630052544 1393240128 l222
lemma s222 : SubR 55630052544 9 :=
  eSub 55630052544 1393240128 54236812416 m222 g222 b222 9 l222 w222 (by decide +kernel) (ball_cons s122 (ball_cons s135 ball_nil)) (by decide +kernel)
def l223 : List (ℕ × ℕ) := [(57797729600,9),(56922430784,8),(57811406144,8),(56707206400,7),(357913920,7),(835132480,7),(22906490880,7),(52626398272,7),(40359055360,7),(53448478720,7),(56706993408,6)]
def g223 : ℕ := 0x20820820820820820
def b223 : ℕ := 0x238a28a28a28a1860
def m223 : ℕ := Nat.sub (Nat.shiftLeft 1 100) 1
def w223 : List W := mkIw 57811623232 5654137152 l223
abbrev f223 := fnN true 57811623232 5654137152 52157486080 m223 g223
abbrev r223 := rsN m223 g223 b223 9 w223
lemma c223 : chkN 57811623232 5654137152 52157486080 m223 g223 b223 9 l223 w223 = true := by decide +kernel
lemma q38: Q r223 (f223 9) := by decide +kernel
lemma s223 : SubR 57811623232 9 := pSub c223 (ball_cons s152 (ball_cons s136 (ball_cons s165 (ball_cons s89 (ball_cons s46 (ball_cons s49 (ball_cons s101 (ball_cons s72 (ball_cons s104 (ball_cons s105 (ball_cons s19 ball_nil))))))))))) q38
def l224 : List (ℕ × ℕ) := [(528349120,10),(392000983,10),(8255455,9),(528222175,9),(494262080,8),(7190235,8),(511182750,8),(3994560,7),(255591360,7),(117469632,6),(352408896,6)]
def g224 : ℕ := 0x20820820820820820
def b224 : ℕ := 0x249238e28a2861820
def m224 : ℕ := Nat.sub (Nat.shiftLeft 1 126) 1
def w224 : List W := [⟨31,0x7ffffffff,0x0,0x7ffffffff,0x7ffffffff,0x1041040001000001,0x0,0x1041040001000001⟩,⟨1984,0xfffff800000000,pn_0,0xf9f3e000000000,pn_1,0x0,0x0,0x0⟩,⟨126976,pn_2,pn_3,pn_4,pn_5,0x1001000040000,0x0,0x1001000040000⟩,⟨8126464,pn_6,pn_7,pn_8,pn_9,0x1040000000000000,0x0,0x1040000000000000⟩,⟨520093696,pn_10,pn_11,pn_12,pn_13,0x40040001000,0x0,0x40040001000⟩,⟨17043521,pn_14,pn_15,pn_16,pn_17,0x1000000000,0x0,0x1000000000⟩,⟨34087042,pn_18,pn_19,pn_20,pn_21,0x1000000001000000,0x0,0x1000000001000000⟩,⟨68174084,pn_22,pn_23,pn_24,pn_25,0x40000000,0x0,0x40000000⟩,⟨136348168,pn_26,0x0,pn_26,pn_26,0x1040000000000040,0x0,0x1040000000000040⟩,⟨272696336,pn_27,pn_28,pn_29,pn_30,0x41040000000000,0x0,0x41040000000000⟩]
abbrev f224 := fnN true 528349151 455730015 72619136 m224 g224
abbrev ex224 := expand_refute true 528349151 455730015 72619136 m224 g224
def r224 := cachedRoots w224 b224 [766]
lemma rc224 : r224 = rsN m224 g224 b224 10 w224 := by decide +kernel
lemma c224 : chkN 528349151 455730015 72619136 m224 g224 b224 10 l224 w224 = true := by decide +kernel
def q40: List St := E r224 true 528349151 m224 g224 9
lemma q41: Q (T q40 5) (f224 9) := by decide +kernel
def q43: List St := E (S q40 5 1) true 528349151 m224 g224 8
lemma q44: Q (T q43 21) (f224 8) := by decide +kernel
lemma q45: Q (D q43 21) (f224 8) := by decide +kernel
lemma q46: Q q43 (f224 8) := qa 21 q44 q45
lemma q42: Q (S q40 5 1) (f224 9) := ex224 6 (S q40 5 1) (by decide +kernel) q46
lemma q47: Q (S q40 6 1) (f224 9) := by decide +kernel
lemma q48: Q (S q40 7 2) (f224 9) := by decide +kernel
lemma q49: Q (S q40 9 1) (f224 9) := by decide +kernel
lemma q50: Q (S q40 10 3) (f224 9) := by decide +kernel
lemma q51: Q (S q40 13 3) (f224 9) := by decide +kernel
lemma q52: Q (S q40 16 4) (f224 9) := by decide +kernel
lemma q53: Q (S q40 20 7) (f224 9) := by decide +kernel
lemma q54: Q (D q40 27) (f224 9) := by decide +kernel
lemma q55: Q q40 (f224 9) := qa 5 q41 (qb 5 1 q42 (qb 6 1 q47 (qb 7 2 q48 (qb 9 1 q49 (qb 10 3 q50 (qb 13 3 q51 (qb 16 4 q52 (qb 20 7 q53 q54))))))))
lemma q39: Q r224 (f224 10) := ex224 7 r224 (by decide +kernel) q55
lemma s224 : SubR 528349151 10 := pSub c224 (ball_cons s185 (ball_cons s188 (ball_cons s182 (ball_cons s183 (ball_cons s120 (ball_cons s108 (ball_cons s113 (ball_cons s25 (ball_cons s33 (ball_cons s3 (ball_cons s4 ball_nil))))))))))) (rootChecked rc224 q39)
lemma s225 : SubR 1005567739 10 :=
  permSubRefuteBy [(26,29),(20,23),(14,17),(8,11),(2,5)] (by decide +kernel) (by decide +kernel) (permInputsChecked (by decide +kernel)) s224
def l226 : List (ℕ × ℕ) := [(63366479552,10),(54774414579,10),(61218463353,9),(7190235,8),(46182173419,8),(28998217755,8),(46182346795,8),(46171077312,7),(61203521088,7)]
def g226 : ℕ := 0x20820820820820
def b226 : ℕ := 0x238e28a28a1820
def m226 : ℕ := Nat.sub (Nat.shiftLeft 1 144) 1
def w226 : List W := mkIw 63366479611 9666538107 l226
abbrev f226 := fnN true 63366479611 9666538107 53699941504 m226 g226
abbrev ex226 := expand_refute true 63366479611 9666538107 53699941504 m226 g226
abbrev r226 := rsN m226 g226 b226 10 w226
lemma c226 : chkN 63366479611 9666538107 53699941504 m226 g226 b226 10 l226 w226 = true := by decide +kernel
def q57: List St := E r226 true 63366479611 m226 g226 9
lemma q58: Q (T q57 9) (f226 9) := by decide +kernel
lemma q59: Q (D q57 9) (f226 9) := by decide +kernel
lemma q60: Q q57 (f226 9) := qa 9 q58 q59
lemma q56: Q r226 (f226 10) := ex226 7 r226 (by decide +kernel) q60
lemma s226 : SubR 63366479611 10 := pSub c226 (ball_cons s192 (ball_cons s195 (ball_cons s196 (ball_cons s108 (ball_cons s125 (ball_cons s128 (ball_cons s129 (ball_cons s52 (ball_cons s54 ball_nil))))))))) q56
def l227 : List (ℕ × ℕ) := [(51266718656,10),(59992968640,10)]
def g227 : ℕ := 0x820
def b227 : ℕ := 0x820
def m227 : ℕ := Nat.sub (Nat.shiftLeft 1 143) 1
def w227 : List W := mkIw 68719218624 14414252864 l227
lemma s227 : SubR 68719218624 10 :=
  eSub 68719218624 14414252864 54304965760 m227 g227 b227 10 l227 w227 (by decide +kernel) (ball_cons s204 (ball_cons s205 ball_nil)) (by decide +kernel)
def l228 : List (ℕ × ℕ) := [(59992968640,10),(42540468711,10),(57811406197,9),(23997187478,8),(869010675,8),(25087967255,8),(374867350,7),(37590141155,7),(40812153254,7),(56706993460,7)]
def g228 : ℕ := 0x820820820820820
def b228 : ℕ := 0x8e38e38a28a1820
def m228 : ℕ := Nat.sub (Nat.shiftLeft 1 154) 1
def w228 : List W := mkIw 59992968695 5688002935 l228
abbrev f228 := fnN true 59992968695 5688002935 54304965760 m228 g228
abbrev r228 := rsN m228 g228 b228 10 w228
lemma c228 : chkN 59992968695 5688002935 54304965760 m228 g228 b228 10 l228 w228 = true := by decide +kernel
lemma q61: Q r228 (f228 10) := by decide +kernel
lemma s228 : SubR 59992968695 10 := pSub c228 (ball_cons s205 (ball_cons s208 (ball_cons s209 (ball_cons s168 (ball_cons s114 (ball_cons s156 (ball_cons s41 (ball_cons s59 (ball_cons s60 (ball_cons s78 ball_nil)))))))))) q61
def l229 : List (ℕ × ℕ) := [(59993190400,10),(33814343680,10)]
def g229 : ℕ := 0x820
def b229 : ℕ := 0x820
def m229 : ℕ := Nat.sub (Nat.shiftLeft 1 140) 1
def w229 : List W := mkIw 68719472640 14414503936 l229
lemma s229 : SubR 68719472640 10 :=
  eSub 68719472640 14414503936 54304968704 m229 g229 b229 10 l229 w229 (by decide +kernel) (ball_cons s212 (ball_cons s211 ball_nil)) (by decide +kernel)
lemma s230 : SubR 33814343711 10 :=
  permSubRefuteBy [(10,34),(9,33),(8,32),(7,31),(6,30)] (by decide +kernel) (by decide +kernel) (permInputsChecked (by decide +kernel)) s224
def l231 : List (ℕ × ℕ) := [(59993190400,10),(25088061463,10),(42540466215,8),(37590282275,7),(23997186070,7),(38168309795,7),(40349356069,7)]
def g231 : ℕ := 0x20820820820
def b231 : ℕ := 0x238e38e2820
def m231 : ℕ := Nat.sub (Nat.shiftLeft 1 150) 1
def w231 : List W := mkIw 59993190455 5688221751 l231
abbrev f231 := fnN true 59993190455 5688221751 54304968704 m231 g231
abbrev r231 := rsN m231 g231 b231 10 w231
lemma c231 : chkN 59993190455 5688221751 54304968704 m231 g231 b231 10 l231 w231 = true := by decide +kernel
lemma q62: Q r231 (f231 10) := by decide +kernel
lemma s231 : SubR 59993190455 10 := pSub c231 (ball_cons s212 (ball_cons s214 (ball_cons s158 (ball_cons s67 (ball_cons s94 (ball_cons s83 (ball_cons s84 ball_nil))))))) q62
def l232 : List (ℕ × ℕ) := [(57811623232,10),(59993190400,10),(55630052544,10),(59992968640,10),(42530404800,9),(57797729600,9),(41886316992,9),(392000960,9),(869219520,9),(25088061440,9),(54774414528,9),(42540468672,9),(37590284480,8),(58902187392,8),(23997277568,8),(41449843072,8),(58888252800,8),(25087968704,8),(55630049280,8),(56922430784,8),(57811406144,8),(374957440,7),(852176000,7),(40812308864,7),(57797512512,7),(41439881600,7),(56707206400,7),(20724920320,7),(23997276160,7),(119304640,7),(596523200,7),(42530402304,7),(57797726208,7),(38168312000,7),(53435636800,7),(7635496960,7),(6124992,7),(869010624,7),(24702185472,7),(25087967232,7),(38177343680,7),(38177484800,7),(835132480,7),(22906490880,7),(56908537152,7),(7518056896,7),(7635468736,7),(920128896,7),(20406154432,7),(117469632,6),(352408896,6),(587348160,6),(822287424,6),(374867328,6),(596379840,6),(851971200,6),(37581109440,6),(52613553216,6),(40812153216,6),(7518056448,6),(41439725952,6),(56706993408,6),(7633661952,6),(40349356032,6),(7635468288,6)]
def g232 : ℕ := 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820
def b232 : ℕ := 0x259659659659659659659659649249249249249249249249249249249249249249238e38e38e38e38a28a28a28a2861861
def m232 : ℕ := Nat.sub (Nat.shiftLeft 1 156) 1
def w232 : List W := [⟨3520,0xfffffffff,pn_31,0xffcffcffc,pn_32,0x1041000040000000000000000000000040040041000040001040001040000000000001000000000000040000000000040,0x0,0x1041000040000000000000000000000040040041000040001040001040000000000001000000000000040000000000040⟩,⟨225280,pn_33,pn_34,pn_35,pn_36,0x1000041001000041040000000041000000001040040000000000000000001000001000040000040040000000000040000,0x0,0x1000041001000041040000000041000000001040040000000000000000001000001000040000040040000000000040000⟩,⟨14417920,pn_37,pn_38,pn_39,pn_40,0x41041000041000001041040000001000000000000001041040000001041000000000001000000000000000041000000,0x0,0x41041000041000001041040000001000000000000001041040000001041000000000001000000000000000041000000⟩,⟨922746880,pn_41,pn_42,pn_43,pn_44,0x41041000000000001000041000000001001000000000000000000040000040000000001001000001000000000,0x0,0x41041000000000001000041000000001001000000000000000000040000040000000001001000001000000000⟩,⟨59055800320,pn_45,pn_46,pn_47,pn_48,0x41041041040040000001000000041000000001040000000001040000000000000000001040000000000,0x0,0x41041041040040000001000000041000000001040000000001040000000000000000001040000000000⟩,⟨1090785344,pn_49,pn_50,pn_51,pn_52,0x41001000040040000000040000000000000000000000000001001040041040000001041040000000000000000000,0x0,0x41001000040040000000040000000000000000000000000001001040041040000001041040000000000000000000⟩,⟨2181570688,pn_53,pn_54,pn_55,pn_56,0x40040000040000001001000000001041000000000001001000000001001000001040000000000000000000040000001,0x0,0x40040000040000001001000000001041000000000001001000000001001000001040000000000000000000040000001⟩,⟨4363141376,pn_57,pn_58,pn_59,pn_60,0x41041001040001000000001041000040001040001000040000001000001000000001001001000000001000,0x0,0x41041001040001000000001041000040001040001000040000001000001000000001001001000000001000⟩,⟨17452565504,pn_61,pn_62,pn_63,pn_64,0x1041001041001001000040040001040000041000000040040041040000040040000000000040001040000001001000000,0x0,0x1041001041001001000040040001040000041000000040040041040000040040000000000040001040000001001000000⟩,⟨34905131008,pn_65,pn_66,pn_67,pn_68,0x1001000040000000040001041001040040000041001040000000041040000000040000040001000000040040000000000,0x0,0x1001000040000000040001041001040040000041001040000000041040000000040000040001000000040040000000000⟩]
abbrev f232 := fnN true 59993193920 5688224064 54304969856 m232 g232
abbrev ex232 := expand_refute true 59993193920 5688224064 54304969856 m232 g232
def r232 := cachedRoots w232 b232 [495,503,507,509,510,511,751,759,763,765,766,767,879,887,891,893,894,895,943,951,955,957,958,959,975,983,987,989,990,991,1007,1015,1019,1021,1022,1023]
lemma rc232 : r232 = rsN m232 g232 b232 11 w232 := by decide +kernel
lemma c232 : chkN 59993193920 5688224064 54304969856 m232 g232 b232 11 l232 w232 = true := by decide +kernel
lemma q63: Q (T r232 1) (f232 11) := by decide +kernel
lemma q64: Q (S r232 1 1) (f232 11) := by decide +kernel
lemma q65: Q (S r232 2 1) (f232 11) := by decide +kernel
lemma q66: Q (S r232 3 1) (f232 11) := by decide +kernel
def q68: List St := E (S r232 4 1) true 59993193920 m232 g232 10
lemma q69: Q (T q68 5) (f232 10) := by decide +kernel
lemma q70: Q (D q68 5) (f232 10) := by decide +kernel
lemma q71: Q q68 (f232 10) := qa 5 q69 q70
lemma q67: Q (S r232 4 1) (f232 11) := ex232 8 (S r232 4 1) (by decide +kernel) q71
def q73: List St := E (S r232 5 1) true 59993193920 m232 g232 10
lemma q74: Q (T q73 4) (f232 10) := by decide +kernel
lemma q75: Q (S q73 4 7) (f232 10) := by decide +kernel
lemma q76: Q (D q73 11) (f232 10) := by decide +kernel
lemma q77: Q q73 (f232 10) := qa 4 q74 (qb 4 7 q75 q76)
lemma q72: Q (S r232 5 1) (f232 11) := ex232 8 (S r232 5 1) (by decide +kernel) q77
def q79: List St := E (S r232 6 1) true 59993193920 m232 g232 10
lemma q80: Q (T q79 1) (f232 10) := by decide +kernel
def q82: List St := E (S q79 1 1) true 59993193920 m232 g232 9
lemma q83: Q (T q82 7) (f232 9) := by decide +kernel
lemma q84: Q (D q82 7) (f232 9) := by decide +kernel
lemma q85: Q q82 (f232 9) := qa 7 q83 q84
lemma q81: Q (S q79 1 1) (f232 10) := ex232 7 (S q79 1 1) (by decide +kernel) q85
lemma q86: Q (S q79 2 2) (f232 10) := by decide +kernel
def q88: List St := E (S q79 4 1) true 59993193920 m232 g232 9
lemma q89: Q (T q88 3) (f232 9) := by decide +kernel
lemma q90: Q (D q88 3) (f232 9) := by decide +kernel
lemma q91: Q q88 (f232 9) := qa 3 q89 q90
lemma q87: Q (S q79 4 1) (f232 10) := ex232 7 (S q79 4 1) (by decide +kernel) q91
lemma q92: Q (D q79 5) (f232 10) := by decide +kernel
lemma q93: Q q79 (f232 10) := qa 1 q80 (qb 1 1 q81 (qb 2 2 q86 (qb 4 1 q87 q92)))
lemma q78: Q (S r232 6 1) (f232 11) := ex232 8 (S r232 6 1) (by decide +kernel) q93
def q95: List St := E (S r232 7 1) true 59993193920 m232 g232 10
lemma q96: Q (T q95 6) (f232 10) := by decide +kernel
lemma q97: Q (D q95 6) (f232 10) := by decide +kernel
lemma q98: Q q95 (f232 10) := qa 6 q96 q97
lemma q94: Q (S r232 7 1) (f232 11) := ex232 8 (S r232 7 1) (by decide +kernel) q98
lemma q99: Q (S r232 8 2) (f232 11) := by decide +kernel
def q101: List St := E (S r232 10 1) true 59993193920 m232 g232 10
lemma q102: Q (T q101 2) (f232 10) := by decide +kernel
lemma q103: Q (S q101 2 1) (f232 10) := by decide +kernel
lemma q104: Q (D q101 3) (f232 10) := by decide +kernel
lemma q105: Q q101 (f232 10) := qa 2 q102 (qb 2 1 q103 q104)
lemma q100: Q (S r232 10 1) (f232 11) := ex232 8 (S r232 10 1) (by decide +kernel) q105
def q107: List St := E (S r232 11 1) true 59993193920 m232 g232 10
lemma q108: Q (T q107 4) (f232 10) := by decide +kernel
lemma q109: Q (S q107 4 6) (f232 10) := by decide +kernel
lemma q110: Q (S q107 10 6) (f232 10) := by decide +kernel
lemma q111: Q (D q107 16) (f232 10) := by decide +kernel
lemma q112: Q q107 (f232 10) := qa 4 q108 (qb 4 6 q109 (qb 10 6 q110 q111))
lemma q106: Q (S r232 11 1) (f232 11) := ex232 8 (S r232 11 1) (by decide +kernel) q112
lemma q113: Q (S r232 12 1) (f232 11) := by decide +kernel
def q115: List St := E (S r232 13 1) true 59993193920 m232 g232 10
lemma q116: Q (T q115 2) (f232 10) := by decide +kernel
lemma q117: Q (S q115 2 2) (f232 10) := by decide +kernel
lemma q118: Q (D q115 4) (f232 10) := by decide +kernel
lemma q119: Q q115 (f232 10) := qa 2 q116 (qb 2 2 q117 q118)
lemma q114: Q (S r232 13 1) (f232 11) := ex232 8 (S r232 13 1) (by decide +kernel) q119
lemma q120: Q (S r232 14 2) (f232 11) := by decide +kernel
lemma q121: Q (S r232 16 1) (f232 11) := by decide +kernel
def q123: List St := E (S r232 17 1) true 59993193920 m232 g232 10
lemma q124: Q (T q123 5) (f232 10) := by decide +kernel
lemma q125: Q (D q123 5) (f232 10) := by decide +kernel
lemma q126: Q q123 (f232 10) := qa 5 q124 q125
lemma q122: Q (S r232 17 1) (f232 11) := ex232 8 (S r232 17 1) (by decide +kernel) q126
def q128: List St := E (S r232 18 1) true 59993193920 m232 g232 10
lemma q129: Q (T q128 3) (f232 10) := by decide +kernel
lemma q130: Q (D q128 3) (f232 10) := by decide +kernel
lemma q131: Q q128 (f232 10) := qa 3 q129 q130
lemma q127: Q (S r232 18 1) (f232 11) := ex232 8 (S r232 18 1) (by decide +kernel) q131
lemma q132: Q (S r232 19 3) (f232 11) := by decide +kernel
def q134: List St := E (S r232 22 1) true 59993193920 m232 g232 10
lemma q135: Q (T q134 5) (f232 10) := by decide +kernel
lemma q136: Q (D q134 5) (f232 10) := by decide +kernel
lemma q137: Q q134 (f232 10) := qa 5 q135 q136
lemma q133: Q (S r232 22 1) (f232 11) := ex232 8 (S r232 22 1) (by decide +kernel) q137
def q139: List St := E (S r232 23 1) true 59993193920 m232 g232 10
lemma q140: Q (T q139 7) (f232 10) := by decide +kernel
lemma q141: Q (D q139 7) (f232 10) := by decide +kernel
lemma q142: Q q139 (f232 10) := qa 7 q140 q141
lemma q138: Q (S r232 23 1) (f232 11) := ex232 8 (S r232 23 1) (by decide +kernel) q142
lemma q143: Q (S r232 24 5) (f232 11) := by decide +kernel
lemma q144: Q (S r232 29 1) (f232 11) := by decide +kernel
def q146: List St := E (S r232 30 1) true 59993193920 m232 g232 10
lemma q147: Q (T q146 8) (f232 10) := by decide +kernel
lemma q148: Q (D q146 8) (f232 10) := by decide +kernel
lemma q149: Q q146 (f232 10) := qa 8 q147 q148
lemma q145: Q (S r232 30 1) (f232 11) := ex232 8 (S r232 30 1) (by decide +kernel) q149
def q151: List St := E (S r232 31 1) true 59993193920 m232 g232 10
lemma q152: Q (T q151 10) (f232 10) := by decide +kernel
lemma q153: Q (D q151 10) (f232 10) := by decide +kernel
lemma q154: Q q151 (f232 10) := qa 10 q152 q153
lemma q150: Q (S r232 31 1) (f232 11) := ex232 8 (S r232 31 1) (by decide +kernel) q154
def q156: List St := E (S r232 32 1) true 59993193920 m232 g232 10
lemma q157: Q (T q156 9) (f232 10) := by decide +kernel
lemma q158: Q (D q156 9) (f232 10) := by decide +kernel
lemma q159: Q q156 (f232 10) := qa 9 q157 q158
lemma q155: Q (S r232 32 1) (f232 11) := ex232 8 (S r232 32 1) (by decide +kernel) q159
lemma q160: Q (S r232 33 1) (f232 11) := by decide +kernel
def q162: List St := E (S r232 34 1) true 59993193920 m232 g232 10
lemma q163: Q (T q162 11) (f232 10) := by decide +kernel
lemma q164: Q (D q162 11) (f232 10) := by decide +kernel
lemma q165: Q q162 (f232 10) := qa 11 q163 q164
lemma q161: Q (S r232 34 1) (f232 11) := ex232 8 (S r232 34 1) (by decide +kernel) q165
def q167: List St := E (D r232 35) true 59993193920 m232 g232 10
lemma q168: Q (T q167 4) (f232 10) := by decide +kernel
lemma q169: Q (S q167 4 3) (f232 10) := by decide +kernel
lemma q170: Q (S q167 7 6) (f232 10) := by decide +kernel
lemma q171: Q (S q167 13 8) (f232 10) := by decide +kernel
lemma q172: Q (D q167 21) (f232 10) := by decide +kernel
lemma q173: Q q167 (f232 10) := qa 4 q168 (qb 4 3 q169 (qb 7 6 q170 (qb 13 8 q171 q172)))
lemma q166: Q (D r232 35) (f232 11) := ex232 8 (D r232 35) (by decide +kernel) q173
lemma q174: Q r232 (f232 11) := qa 1 q63 (qb 1 1 q64 (qb 2 1 q65 (qb 3 1 q66 (qb 4 1 q67 (qb 5 1 q72 (qb 6 1 q78 (qb 7 1 q94 (qb 8 2 q99 (qb 10 1 q100 (qb 11 1 q106 (qb 12 1 q113 (qb 13 1 q114 (qb 14 2 q120 (qb 16 1 q121 (qb 17 1 q122 (qb 18 1 q127 (qb 19 3 q132 (qb 22 1 q133 (qb 23 1 q138 (qb 24 5 q143 (qb 29 1 q144 (qb 30 1 q145 (qb 31 1 q150 (qb 32 1 q155 (qb 33 1 q160 (qb 34 1 q161 q166))))))))))))))))))))))))))
lemma s232 : SubR 59993193920 11 := pSub c232 (ball_cons s223 (ball_cons s212 (ball_cons s222 (ball_cons s205 (ball_cons s149 (ball_cons s152 (ball_cons s133 (ball_cons s118 (ball_cons s122 (ball_cons s172 (ball_cons s135 (ball_cons s162 (ball_cons s70 (ball_cons s166 (ball_cons s180 (ball_cons s181 (ball_cons s153 (ball_cons s160 (ball_cons s176 (ball_cons s136 (ball_cons s165 (ball_cons s47 (ball_cons s50 (ball_cons s71 (ball_cons s75 (ball_cons s87 (ball_cons s89 (ball_cons s100 (ball_cons s102 (ball_cons s44 (ball_cons s48 (ball_cons s79 (ball_cons s82 (ball_cons s85 (ball_cons s88 (ball_cons s99 (ball_cons s26 (ball_cons s37 (ball_cons s62 (ball_cons s91 (ball_cons s97 (ball_cons s103 (ball_cons s49 (ball_cons s101 (ball_cons s53 (ball_cons s68 (ball_cons s95 (ball_cons s38 (ball_cons s69 (ball_cons s3 (ball_cons s4 (ball_cons s5 (ball_cons s6 (ball_cons s8 (ball_cons s9 (ball_cons s10 (ball_cons s11 (ball_cons s12 (ball_cons s14 (ball_cons s15 (ball_cons s18 (ball_cons s19 (ball_cons s20 (ball_cons s22 (ball_cons s23 ball_nil))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (rootChecked rc232 q174)
def l233 : List (ℕ × ℕ) := [(57811623232,10),(66521915200,10),(65514495808,9),(66537656128,9),(49085340480,9),(494262080,8),(971480640,8),(31632773120,8),(65431392000,8),(65431146240,7)]
def g233 : ℕ := 0x820820820820820
def b233 : ℕ := 0x8e28a28a1861820
def m233 : ℕ := Nat.sub (Nat.shiftLeft 1 150) 1
def w233 : List W := mkIw 66537905984 14380419904 l233
abbrev f233 := fnN true 66537905984 14380419904 52157486080 m233 g233
abbrev r233 := rsN m233 g233 b233 10 w233
lemma c233 : chkN 66537905984 14380419904 52157486080 m233 g233 b233 10 l233 w233 = true := by decide +kernel
lemma q175: Q r233 (f233 10) := by decide +kernel
lemma s233 : SubR 66537905984 10 := pSub c233 (ball_cons s223 (ball_cons s198 (ball_cons s193 (ball_cons s206 (ball_cons s220 (ball_cons s120 (ball_cons s123 (ball_cons s174 (ball_cons s154 (ball_cons s77 ball_nil)))))))))) q175
def l234 : List (ℕ × ℕ) := [(57811623232,10),(57797729653,10)]
def g234 : ℕ := 0x820
def b234 : ℕ := 0x820
def m234 : ℕ := Nat.sub (Nat.shiftLeft 1 140) 1
def w234 : List W := mkIw 57811623285 5654137205 l234
lemma s234 : SubR 57811623285 10 :=
  eSub 57811623285 5654137205 52157486080 m234 g234 b234 10 l234 w234 (by decide +kernel) (ball_cons s223 (ball_cons s201 ball_nil)) (by decide +kernel)
def l235 : List (ℕ × ℕ) := [(68719218624,11),(59992968695,11),(33814216735,9),(511182750,8),(988286650,8),(46182173419,8),(49404185518,8),(50163878830,8),(65431146300,8),(32723435550,8)]
def g235 : ℕ := 0x820820820820820
def b235 : ℕ := 0x8e38e38e38e2820
def m235 : ℕ := Nat.sub (Nat.shiftLeft 1 209) 1
def w235 : List W := mkIw 68719218687 14414252927 l235
abbrev f235 := fnN true 68719218687 14414252927 54304965760 m235 g235
abbrev r235 := rsN m235 g235 b235 11 w235
lemma c235 : chkN 68719218687 14414252927 54304965760 m235 g235 b235 11 l235 w235 = true := by decide +kernel
lemma q176: Q r235 (f235 11) := by decide +kernel
lemma s235 : SubR 68719218687 11 := pSub c235 (ball_cons s227 (ball_cons s228 (ball_cons s202 (ball_cons s113 (ball_cons s116 (ball_cons s125 (ball_cons s126 (ball_cons s144 (ball_cons s146 (ball_cons s157 ball_nil)))))))))) q176
def l236 : List (ℕ × ℕ) := [(59993193920,12),(68719472640,11),(66537905984,11),(50478382016,10),(51266718656,10),(528349120,10),(1005567680,10),(33814343680,10),(51254590400,10),(66521915200,10),(46182349504,9),(65514495808,9),(66537656128,9),(33814218688,9),(1056698240,9),(67612438400,9),(32723560320,9),(50176125824,9),(64356331520,9),(1056444288,8),(67612184448,8),(528222144,8),(1005326016,8),(33814216704,8),(46903593664,8)]
def g236 : ℕ := 0x20820820820820820820820820820820820820
def b236 : ℕ := 0x249249249238e38e38e38e38a28a28a28a1860
def m236 : ℕ := Nat.sub (Nat.shiftLeft 1 216) 1
def w236 : List W := [⟨4032,0xffffffffffff,pn_69,0xffcffcffcffc,pn_70,0x40000001000000000000000040000000040,0x0,0x40000001000000000000000040000000040⟩,⟨258048,pn_71,pn_72,pn_73,pn_74,0x1041041040000000041000000000001000000,0x0,0x1041041040000000041000000000001000000⟩,⟨16515072,pn_75,pn_76,pn_77,pn_78,0x1000000040000000041000000000000,0x0,0x1000000040000000041000000000000⟩,⟨1056964608,pn_79,pn_80,pn_81,pn_82,0x41000000000040000,0x0,0x41000000000040000⟩,⟨67645734912,pn_83,pn_84,pn_85,pn_86,0x1040040000001000000000001040000000,0x0,0x1040040000001000000000001040000000⟩,⟨1090785344,pn_87,pn_88,pn_89,pn_90,0x1040041041000000000000000000000,0x0,0x1040041041000000000000000000000⟩,⟨2181570688,pn_91,pn_92,pn_93,pn_94,0x1040040000000001000,0x0,0x1040040000000001000⟩,⟨4363141376,pn_95,pn_96,pn_97,pn_98,0x1001000001000000000001000001000000000,0x0,0x1001000001000000000001000001000000000⟩,⟨8726282752,pn_99,0x0,pn_99,pn_99,0x1,0x0,0x1⟩,⟨17452565504,pn_100,pn_101,pn_102,pn_103,0x1000000000040000000001001000001040000,0x0,0x1000000000040000000001001000001040000⟩,⟨34905131008,pn_104,pn_105,pn_106,pn_107,0x40040000001000040000000040040000000,0x0,0x40040000001000040000000040040000000⟩]
abbrev f236 := fnN true 68719476672 14414506816 54304969856 m236 g236
abbrev ex236 := expand_refute true 68719476672 14414506816 54304969856 m236 g236
def r236 := cachedRoots w236 b236 [1775,1783,1787,1789,1790,1791]
lemma rc236 : r236 = rsN m236 g236 b236 12 w236 := by decide +kernel
lemma c236 : chkN 68719476672 14414506816 54304969856 m236 g236 b236 12 l236 w236 = true := by decide +kernel
lemma q177: Q (T r236 1) (f236 12) := by decide +kernel
lemma q178: Q (S r236 1 1) (f236 12) := by decide +kernel
lemma q179: Q (S r236 2 1) (f236 12) := by decide +kernel
lemma q180: Q (S r236 3 1) (f236 12) := by decide +kernel
def q182: List St := E (S r236 4 1) true 68719476672 m236 g236 11
lemma q183: Q (T q182 8) (f236 11) := by decide +kernel
lemma q184: Q (D q182 8) (f236 11) := by decide +kernel
lemma q185: Q q182 (f236 11) := qa 8 q183 q184
lemma q181: Q (S r236 4 1) (f236 12) := ex236 9 (S r236 4 1) (by decide +kernel) q185
def q187: List St := E (D r236 5) true 68719476672 m236 g236 11
lemma q188: Q (T q187 9) (f236 11) := by decide +kernel
lemma q189: Q (D q187 9) (f236 11) := by decide +kernel
lemma q190: Q q187 (f236 11) := qa 9 q188 q189
lemma q186: Q (D r236 5) (f236 12) := ex236 9 (D r236 5) (by decide +kernel) q190
lemma q191: Q r236 (f236 12) := qa 1 q177 (qb 1 1 q178 (qb 2 1 q179 (qb 3 1 q180 (qb 4 1 q181 q186))))
lemma s236 : SubR 68719476672 12 := pSub c236 (ball_cons s232 (ball_cons s229 (ball_cons s233 (ball_cons s191 (ball_cons s204 (ball_cons s185 (ball_cons s186 (ball_cons s211 (ball_cons s197 (ball_cons s198 (ball_cons s134 (ball_cons s193 (ball_cons s206 (ball_cons s203 (ball_cons s187 (ball_cons s199 (ball_cons s219 (ball_cons s221 (ball_cons s213 (ball_cons s111 (ball_cons s142 (ball_cons s109 (ball_cons s110 (ball_cons s155 (ball_cons s163 ball_nil))))))))))))))))))))))))) (rootChecked rc236 q191)
def l237 : List (ℕ × ℕ) := [(59993193920,12),(57811623285,11),(59992968695,11),(59993190455,11),(54774414579,10),(41886317031,10),(42530404839,10),(57797729653,10),(42540468711,10),(392000983,10),(869219571,10),(25088061463,10),(37590284515,9),(58902187446,9),(55630049331,9),(57811406197,9),(23997187478,8),(41449687462,8),(869010675,8),(25087967255,8),(38177343715,8),(38177484835,8),(7635468743,8)]
def g237 : ℕ := 0x20820820820820820820820820820820820
def b237 : ℕ := 0x249249249248e38e38a28a28a28a2861860
def m237 : ℕ := Nat.sub (Nat.shiftLeft 1 216) 1
def w237 : List W := [⟨55,0xfffffffffffffff,0x0,0xfffffffffffffff,0xfffffffffffffff,0x1,0x0,0x1⟩,⟨3520,pn_108,pn_69,pn_109,pn_110,0x40040000001000040000000000040000,0x0,0x40040000001000040000000000040000⟩,⟨225280,pn_111,pn_72,pn_112,pn_113,0x1001041041040040000001000000001000,0x0,0x1001041041040040000001000000001000⟩,⟨14417920,pn_114,pn_76,pn_115,pn_116,0x41000000000,0x0,0x41000000000⟩,⟨922746880,pn_117,pn_80,pn_118,pn_119,0x1000000000041000000,0x0,0x1000000000041000000⟩,⟨59055800320,pn_120,pn_84,pn_121,pn_122,0x1000000000001040000000000000,0x0,0x1000000000001040000000000000⟩,⟨1090785345,pn_123,pn_88,pn_124,pn_125,0x41000040000000000000000000,0x0,0x41000040000000000000000000⟩,⟨2181570690,pn_126,pn_92,pn_127,pn_128,0x40000000000040000000040,0x0,0x40000000000040000000040⟩,⟨4363141380,pn_129,pn_96,pn_130,pn_131,0x41001000001001001000000001000000,0x0,0x41001000001001001000000001000000⟩,⟨17452565520,pn_132,pn_101,pn_133,pn_134,0x1041000040000001000001001040000000,0x0,0x1041000040000001000001001040000000⟩,⟨34905131040,pn_135,pn_105,pn_136,pn_137,0x1000040001000000040040000000000000,0x0,0x1000040001000000040040000000000000⟩]
abbrev f237 := fnN true 59993193975 5688224119 54304969856 m237 g237
abbrev ex237 := expand_refute true 59993193975 5688224119 54304969856 m237 g237
def r237 := cachedRoots w237 b237 [1022,1534,1790,1918,1982,2046]
lemma rc237 : r237 = rsN m237 g237 b237 12 w237 := by decide +kernel
lemma c237 : chkN 59993193975 5688224119 54304969856 m237 g237 b237 12 l237 w237 = true := by decide +kernel
def q193: List St := E (T r237 1) true 59993193975 m237 g237 11
lemma q194: Q (T q193 6) (f237 11) := by decide +kernel
lemma q195: Q (D q193 6) (f237 11) := by decide +kernel
lemma q196: Q q193 (f237 11) := qa 6 q194 q195
lemma q192: Q (T r237 1) (f237 12) := ex237 9 (T r237 1) (by decide +kernel) q196
def q198: List St := E (S r237 1 1) true 59993193975 m237 g237 11
lemma q199: Q (T q198 5) (f237 11) := by decide +kernel
lemma q200: Q (D q198 5) (f237 11) := by decide +kernel
lemma q201: Q q198 (f237 11) := qa 5 q199 q200
lemma q197: Q (S r237 1 1) (f237 12) := ex237 9 (S r237 1 1) (by decide +kernel) q201
def q203: List St := E (S r237 2 1) true 59993193975 m237 g237 11
lemma q204: Q (T q203 6) (f237 11) := by decide +kernel
lemma q205: Q (D q203 6) (f237 11) := by decide +kernel
lemma q206: Q q203 (f237 11) := qa 6 q204 q205
lemma q202: Q (S r237 2 1) (f237 12) := ex237 9 (S r237 2 1) (by decide +kernel) q206
def q208: List St := E (S r237 3 1) true 59993193975 m237 g237 11
lemma q209: Q (T q208 9) (f237 11) := by decide +kernel
lemma q210: Q (D q208 9) (f237 11) := by decide +kernel
lemma q211: Q q208 (f237 11) := qa 9 q209 q210
lemma q207: Q (S r237 3 1) (f237 12) := ex237 9 (S r237 3 1) (by decide +kernel) q211
lemma q212: Q (S r237 4 1) (f237 12) := by decide +kernel
def q214: List St := E (D r237 5) true 59993193975 m237 g237 11
lemma q215: Q (T q214 5) (f237 11) := by decide +kernel
lemma q216: Q (S q214 5 6) (f237 11) := by decide +kernel
lemma q217: Q (D q214 11) (f237 11) := by decide +kernel
lemma q218: Q q214 (f237 11) := qa 5 q215 (qb 5 6 q216 q217)
lemma q213: Q (D r237 5) (f237 12) := ex237 9 (D r237 5) (by decide +kernel) q218
lemma q219: Q r237 (f237 12) := qa 1 q192 (qb 1 1 q197 (qb 2 1 q202 (qb 3 1 q207 (qb 4 1 q212 q213))))
lemma s237 : SubR 59993193975 12 := pSub c237 (ball_cons s232 (ball_cons s234 (ball_cons s228 (ball_cons s231 (ball_cons s195 (ball_cons s194 (ball_cons s200 (ball_cons s201 (ball_cons s208 (ball_cons s188 (ball_cons s189 (ball_cons s214 (ball_cons s139 (ball_cons s210 (ball_cons s217 (ball_cons s209 (ball_cons s168 (ball_cons s170 (ball_cons s114 (ball_cons s156 (ball_cons s169 (ball_cons s178 (ball_cons s167 ball_nil))))))))))))))))))))))) (rootChecked rc237 q219)
def l238 : List (ℕ × ℕ) := [(57811623285,11),(66537905984,11),(66521915200,10),(61218463353,9),(49085337645,9),(62174761017,9),(494262080,8),(971480640,8),(31632773120,8),(65431146300,8),(352408896,6),(822287424,6)]
def g238 : ℕ := 0x820820820820820820
def b238 : ℕ := 0x9658e38e38a28a1820
def m238 : ℕ := Nat.sub (Nat.shiftLeft 1 200) 1
def w238 : List W := mkIw 66537906045 14380419965 l238
abbrev f238 := fnN true 66537906045 14380419965 52157486080 m238 g238
abbrev ex238 := expand_refute true 66537906045 14380419965 52157486080 m238 g238
abbrev r238 := rsN m238 g238 b238 11 w238
lemma c238 : chkN 66537906045 14380419965 52157486080 m238 g238 b238 11 l238 w238 = true := by decide +kernel
def q221: List St := E r238 true 66537906045 m238 g238 10
lemma q222: Q (T q221 7) (f238 10) := by decide +kernel
lemma q223: Q (S q221 7 6) (f238 10) := by decide +kernel
lemma q224: Q (D q221 13) (f238 10) := by decide +kernel
lemma q225: Q q221 (f238 10) := qa 7 q222 (qb 7 6 q223 q224)
lemma q220: Q r238 (f238 11) := ex238 8 r238 (by decide +kernel) q225
lemma s238 : SubR 66537906045 11 := pSub c238 (ball_cons s234 (ball_cons s233 (ball_cons s198 (ball_cons s196 (ball_cons s216 (ball_cons s218 (ball_cons s120 (ball_cons s123 (ball_cons s174 (ball_cons s146 (ball_cons s4 (ball_cons s6 ball_nil)))))))))))) q220
def l239 : List (ℕ × ℕ) := [(68719476672,13),(59993193975,13),(68719218687,12),(66537906045,12),(63366479611,11),(528349151,11),(1005567739,11),(33814343711,11),(66521915200,10),(33814216735,9),(46903767083,9),(61218463353,9),(49085337645,9),(51254587392,8),(66521911296,8),(16361779200,8),(7635468743,8),(511182750,8),(988286650,8),(46182173419,8),(49404185518,8),(28998217755,8),(46182346795,8),(50163878830,8),(65431146300,8),(32723435550,8)]
def g239 : ℕ := 0x820820820820820820820820820820820820820
def b239 : ℕ := 0x9659659659659659659649249238a28a2861820
def m239 : ℕ := Nat.sub (Nat.shiftLeft 1 288) 1
def w239 : List W := [⟨63,pn_138,0x0,pn_138,pn_138,0x41040000001000000000001,0x0,0x41040000001000000000001⟩,⟨4032,pn_139,pn_140,pn_141,pn_142,0x40001040000000041041001040040000000000,0x0,0x40001040000000041041001040040000000000⟩,⟨258048,pn_143,pn_144,pn_145,pn_146,0x41040001041041000000000040000000001000,0x0,0x41040001041041000000000040000000001000⟩,⟨16515072,pn_147,pn_148,pn_149,pn_150,0x1040000000000001040000001000000000000,0x0,0x1040000000000001040000001000000000000⟩,⟨1056964608,pn_151,pn_152,pn_153,pn_154,0x1041040000000000040000000001000000,0x0,0x1041040000000000040000000001000000⟩,⟨67645734912,pn_155,pn_156,pn_157,pn_158,0x1040000000000000001040000000,0x0,0x1040000000000000001040000000⟩,⟨1090785345,pn_159,pn_160,pn_161,pn_162,0x41040001001040000000000000000000000000,0x0,0x41040001001040000000000000000000000000⟩,⟨2181570690,pn_163,pn_164,pn_165,pn_166,0x1000000000000001001040001000000040000,0x0,0x1000000000000001001040001000000040000⟩,⟨4363141380,pn_167,pn_168,pn_169,pn_170,0x1040041000000000041000001001000000,0x0,0x1040041000000000041000001001000000⟩,⟨8726282760,pn_171,0x0,pn_171,pn_171,0x1000000000000000000000040,0x0,0x1000000000000000000000040⟩,⟨17452565520,pn_172,pn_173,pn_174,pn_175,0x41001040001040041001000000000000000,0x0,0x41001040001040041001000000000000000⟩,⟨34905131040,pn_176,pn_177,pn_178,pn_179,0x40000040000041040000000040040040000000,0x0,0x40000040000041040000000040040040000000⟩]
abbrev f239 := fnN true 68719476735 14414506879 54304969856 m239 g239
abbrev ex239 := expand_refute true 68719476735 14414506879 54304969856 m239 g239
def r239 := cachedRoots w239 b239 [3582]
lemma rc239 : r239 = rsN m239 g239 b239 13 w239 := by decide +kernel
lemma c239 : chkN 68719476735 14414506879 54304969856 m239 g239 b239 13 l239 w239 = true := by decide +kernel
def q227: List St := E r239 true 68719476735 m239 g239 12
lemma q228: Q (T q227 1) (f239 12) := by decide +kernel
def q230: List St := E (S q227 1 1) true 68719476735 m239 g239 11
lemma q231: Q (T q230 4) (f239 11) := by decide +kernel
lemma q232: Q (S q230 4 2) (f239 11) := by decide +kernel
lemma q233: Q (S q230 6 1) (f239 11) := by decide +kernel
lemma q234: Q (S q230 7 3) (f239 11) := by decide +kernel
lemma q235: Q (S q230 10 2) (f239 11) := by decide +kernel
lemma q236: Q (D q230 12) (f239 11) := by decide +kernel
lemma q237: Q q230 (f239 11) := qa 4 q231 (qb 4 2 q232 (qb 6 1 q233 (qb 7 3 q234 (qb 10 2 q235 q236))))
lemma q229: Q (S q227 1 1) (f239 12) := ex239 9 (S q227 1 1) (by decide +kernel) q237
lemma q238: Q (S q227 2 1) (f239 12) := by decide +kernel
def q240: List St := E (S q227 3 1) true 68719476735 m239 g239 11
lemma q241: Q (T q240 8) (f239 11) := by decide +kernel
lemma q242: Q (S q240 8 9) (f239 11) := by decide +kernel
lemma q243: Q (D q240 17) (f239 11) := by decide +kernel
lemma q244: Q q240 (f239 11) := qa 8 q241 (qb 8 9 q242 q243)
lemma q239: Q (S q227 3 1) (f239 12) := ex239 9 (S q227 3 1) (by decide +kernel) q244
lemma q245: Q (S q227 4 1) (f239 12) := by decide +kernel
def q247: List St := E (S q227 5 1) true 68719476735 m239 g239 11
lemma q248: Q (T q247 6) (f239 11) := by decide +kernel
lemma q249: Q (D q247 6) (f239 11) := by decide +kernel
lemma q250: Q q247 (f239 11) := qa 6 q248 q249
lemma q246: Q (S q227 5 1) (f239 12) := ex239 9 (S q227 5 1) (by decide +kernel) q250
def q252: List St := E (S q227 6 1) true 68719476735 m239 g239 11
lemma q253: Q (T q252 10) (f239 11) := by decide +kernel
lemma q254: Q (D q252 10) (f239 11) := by decide +kernel
lemma q255: Q q252 (f239 11) := qa 10 q253 q254
lemma q251: Q (S q227 6 1) (f239 12) := ex239 9 (S q227 6 1) (by decide +kernel) q255
lemma q256: Q (S q227 7 2) (f239 12) := by decide +kernel
lemma q257: Q (S q227 9 1) (f239 12) := by decide +kernel
lemma q258: Q (S q227 10 1) (f239 12) := by decide +kernel
def q260: List St := E (S q227 11 1) true 68719476735 m239 g239 11
lemma q261: Q (T q260 6) (f239 11) := by decide +kernel
lemma q262: Q (S q260 6 2) (f239 11) := by decide +kernel
lemma q263: Q (S q260 8 5) (f239 11) := by decide +kernel
lemma q264: Q (D q260 13) (f239 11) := by decide +kernel
lemma q265: Q q260 (f239 11) := qa 6 q261 (qb 6 2 q262 (qb 8 5 q263 q264))
lemma q259: Q (S q227 11 1) (f239 12) := ex239 9 (S q227 11 1) (by decide +kernel) q265
lemma q266: Q (S q227 12 1) (f239 12) := by decide +kernel
def q268: List St := E (S q227 13 1) true 68719476735 m239 g239 11
lemma q269: Q (T q268 3) (f239 11) := by decide +kernel
lemma q270: Q (S q268 3 4) (f239 11) := by decide +kernel
lemma q271: Q (D q268 7) (f239 11) := by decide +kernel
lemma q272: Q q268 (f239 11) := qa 3 q269 (qb 3 4 q270 q271)
lemma q267: Q (S q227 13 1) (f239 12) := ex239 9 (S q227 13 1) (by decide +kernel) q272
lemma q273: Q (S q227 14 1) (f239 12) := by decide +kernel
def q275: List St := E (S q227 15 1) true 68719476735 m239 g239 11
lemma q276: Q (T q275 8) (f239 11) := by decide +kernel
lemma q277: Q (D q275 8) (f239 11) := by decide +kernel
lemma q278: Q q275 (f239 11) := qa 8 q276 q277
lemma q274: Q (S q227 15 1) (f239 12) := ex239 9 (S q227 15 1) (by decide +kernel) q278
lemma q279: Q (S q227 16 1) (f239 12) := by decide +kernel
def q281: List St := E (S q227 17 1) true 68719476735 m239 g239 11
lemma q282: Q (T q281 4) (f239 11) := by decide +kernel
lemma q283: Q (S q281 4 6) (f239 11) := by decide +kernel
lemma q284: Q (D q281 10) (f239 11) := by decide +kernel
lemma q285: Q q281 (f239 11) := qa 4 q282 (qb 4 6 q283 q284)
lemma q280: Q (S q227 17 1) (f239 12) := ex239 9 (S q227 17 1) (by decide +kernel) q285
lemma q286: Q (S q227 18 2) (f239 12) := by decide +kernel
lemma q287: Q (S q227 20 3) (f239 12) := by decide +kernel
lemma q288: Q (S q227 23 6) (f239 12) := by decide +kernel
lemma q289: Q (D q227 29) (f239 12) := by decide +kernel
lemma q290: Q q227 (f239 12) := qa 1 q228 (qb 1 1 q229 (qb 2 1 q238 (qb 3 1 q239 (qb 4 1 q245 (qb 5 1 q246 (qb 6 1 q251 (qb 7 2 q256 (qb 9 1 q257 (qb 10 1 q258 (qb 11 1 q259 (qb 12 1 q266 (qb 13 1 q267 (qb 14 1 q273 (qb 15 1 q274 (qb 16 1 q279 (qb 17 1 q280 (qb 18 2 q286 (qb 20 3 q287 (qb 23 6 q288 q289)))))))))))))))))))
lemma q226: Q r239 (f239 13) := ex239 10 r239 (by decide +kernel) q290
lemma main_refute : SubR CELL_FULL 13 := pSub c239 (ball_cons s236 (ball_cons s237 (ball_cons s235 (ball_cons s238 (ball_cons s226 (ball_cons s224 (ball_cons s225 (ball_cons s230 (ball_cons s198 (ball_cons s202 (ball_cons s215 (ball_cons s196 (ball_cons s216 (ball_cons s147 (ball_cons s148 (ball_cons s171 (ball_cons s167 (ball_cons s113 (ball_cons s116 (ball_cons s125 (ball_cons s126 (ball_cons s128 (ball_cons s129 (ball_cons s144 (ball_cons s146 (ball_cons s157 ball_nil)))))))))))))))))))))))))) (rootChecked rc239 q226)
end Checks
theorem refute_core (C : Circuit) (hF : ∀ g ∈ C.gates, okGateN g) (hs : C.size ≤ 13)
    (hrep : PEqualNP.Represents.Represents (fun (u : Fin 6) (v : Fin 6) => (14414506879 : ℕ).testBit (6 * u.val + v.val)) C) : False := by
  have hinv : ∀ i, inAvailM CELL_FULL (avMOf INP_ALL CELL_FULL) (beh X_FULL i) := by
    intro i; by_cases h : i < 12
    · have hm := List.all_eq_true.mp hINP_cov i (List.mem_range.mpr h)
      simp only [Bool.or_eq_true, Nat.beq_eq, List.contains_iff_mem] at hm
      rcases hm with (h0 | h1) | hmem
      · exact Or.inl h0
      · exact Or.inr (Or.inl h1)
      · by_cases hx0 : beh X_FULL i = 0
        · exact Or.inl hx0
        · by_cases hx1 : beh X_FULL i = CELL_FULL
          · exact Or.inr (Or.inl hx1)
          · obtain ⟨u, hu, heq⟩ := List.mem_map.mp hmem
            exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u, hu, heq⟩), hx0, hx1⟩))
    · exact Or.inl (beh_beyond hX_wlen (Nat.le_of_not_lt h))
  have hfin : beh (stepAll C.gates X_FULL) C.output = TARGET_FULL := by
    rw [← hGOAL_eq, beh, stepAll_eq, List.map_map]
    congr 1; unfold X_FULL; rw [List.map_map]
    apply List.map_congr_left; intro p _; exact hrep p.1 p.2
  have hb := buildT_mono_k (buildT_mono_t (to_buildM hCELL C.gates hF hTARGET_proper.1 hTARGET_proper.2.1 12 X_FULL (avMOf INP_ALL CELL_FULL) hX_wlen hX_len hinv C.output hfin) (show C.gates.length ≤ 13 from hs)) (show C.gates.length ≤ 13 from hs)
  rw [← hTARGET_proper.2.2] at hb
  exact main_refute hb
end PEqualNP.Outside.V_meta_125434__k14_aux

namespace PEqualNP.Outside.V_meta_125434__k14.Wit
open PEqualNP.CircuitLowerBounds
def wit : Circuit :=
  ⟨[⟨.or, [5, 6]⟩,
    ⟨.or, [7, 3]⟩,
    ⟨.and, [10, 13]⟩,
    ⟨.or, [10, 13]⟩,
    ⟨.or, [15, 4]⟩,
    ⟨.or, [11, 14]⟩,
    ⟨.or, [17, 1]⟩,
    ⟨.or, [18, 8]⟩,
    ⟨.and, [19, 16]⟩,
    ⟨.or, [17, 15]⟩,
    ⟨.or, [21, 2]⟩,
    ⟨.and, [12, 22]⟩,
    ⟨.or, [23, 20]⟩,
    ⟨.not, [24]⟩], 25⟩
lemma legal : PEqualNP.MetaComplexity.FanInTwo wit := by
  simp [PEqualNP.MetaComplexity.FanInTwo, wit]
lemma earlier : PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 wit := by decide
end PEqualNP.Outside.V_meta_125434__k14.Wit

open PEqualNP.Outside.V_meta_125434__k14.Wit in
theorem PEqualNP.Outside.V_meta_125434__k14 : (
(∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 14414506879 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 14414506879 (6 * i.val + j.val)) C →
  14 ≤ C.size)
) := by
  refine ⟨⟨wit, legal, earlier, by decide, by decide +kernel⟩, ?_⟩
  intro C hf _ hr
  by_contra hlt
  exact PEqualNP.Outside.V_meta_125434__k14_aux.refute_core C (fun g hg => ⟨(hf g hg).1, (hf g hg).2⟩) (by omega) hr
