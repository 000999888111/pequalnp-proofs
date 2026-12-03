import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_125268__k14_aux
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
def nonconstantPair (m ls a b z : ℕ) : B0 :=
 Z (motive := fun _ => B0) false
   (Z (motive := fun _ => B0) (Z (motive := fun _ => B0) true false (F z m))
     false (F z 0)) (qv ls a b z)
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
     (nonconstantPair xZ ls a.tt b.tt tt)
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
 if !nonconstantPair xZ ls a.tt b.tt tt then [] else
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
theorem nonconstantPairOK {m ls a b z : ℕ}
    (h : qv ls a b z = true) (h0 : z ≠ 0) (hm : z ≠ m) :
    nonconstantPair m ls a b z = true := by
 have b0 : F z 0 = false := by
   cases he : F z 0
   · rfl
   · exact absurd (jv.mp he) h0
 have bm : F z m = false := by
   cases he : F z m
   · rfl
   · exact absurd (jv.mp he) hm
 simp [nonconstantPair, h, b0, bm]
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
 · cases nonconstantPair xZ ls a.tt b.tt (U a.tt b.tt)
   · simp
   · simp only [↓reduceIte,jt,J]
     cases F (U (js (xG pz (U a.c b.c)) (I (I a.a b.a) (U a.b b.b))) xQ) xQ
     · simp
     · simp only [↓reduceIte,jt,J]
       cases yQ xZ (U a.tt b.tt) ws
       · simp
       · simp only [↓reduceIte,jt,J,xv,Bool.or_assoc,
           vZ,hd,Bool.and_assoc]
 · cases nonconstantPair xZ ls a.tt b.tt (I a.tt b.tt)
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
         have hpor':nonconstantPair M ls a.tt b.tt (if yd then I a.tt b.tt else U a.tt b.tt)=true:=by
           have hpor_b := nonconstantPairOK hpor_b hz_props.2.1 hz_props.2.2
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

def quickCut (k : ℕ) (ws : List W) (c : SupportCut) : Bool :=
 let ts := ws.map W.tt
 let m := c.mask
 let av := availableWords c.wires m
 ts.all (fun w => let x := w &&& m; (x == 0) || (x == m) || av.contains x) &&
 decide (k ≤ c.cap + (ts.filter (xU m)).length)

theorem quickCutSound {k : ℕ} {ws : List W} {c : SupportCut}
 (hn : (ws.map W.tt).Nodup) (h : quickCut k ws c = true) : applicable k ws c = true := by
 obtain ⟨hl, hk⟩ := Bool.and_eq_true_iff.mp h
 apply decide_eq_true
 constructor
 · intro w hw
   have hmem : w ∈ ws.map W.tt := List.mem_toFinset.mp hw
   have hx := List.all_eq_true.mp hl w hmem
   simpa only [Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem, availableWordsMem,
     or_assoc] using hx
 · have he := List.toFinset_card_of_nodup (hn.filter (xU c.mask))
   rw [List.toFinset_filter] at he
   rw [he]
   exact of_decide_eq_true hk

def signature (ws : List W) : ℕ :=
 ws.foldl (fun r w => (r*257 + w.tt) &&& 4294967295) 0

def hitAt (k : ℕ) (ws : List W) (cuts : List SupportCut) (select : ℕ → ℕ) : Bool :=
 match cuts[select (signature ws)]? with
 | none => false
 | some c => quickCut k ws c

theorem hitAtSound {k : ℕ} {ws : List W} {cuts : List SupportCut} {select : ℕ → ℕ}
 (hn : (ws.map W.tt).Nodup) (h : hitAt k ws cuts select = true) :
 cuts.any (applicable k ws) = true := by
 cases hh : cuts[select (signature ws)]? with
 | none => simp [hitAt,hh] at h
 | some c =>
   exact List.any_eq_true.mpr ⟨c,List.mem_of_getElem? hh,quickCutSound hn (by simpa [hitAt,hh] using h)⟩

theorem supportBound (xS:B0) {NM xP xM:ℕ} {yz:L0 ℕ}
   (hCELL:xP=2^NM - 1)
   {M xK ngoal m60 xQ binit K:ℕ} {xL:L0 (ℕ × ℕ)} {inpw:L0 W}
   (hchk:checkNode NM xP xM yz M xK ngoal m60 xQ binit K xL inpw=true)
   (hL:∀ p∈xL,¬ yi (yl p.1) (yR p.1) (xM&&&p.1) (p.2 - 1) (qn xS p.2) (avMOf yz p.1))
   (cuts : List SupportCut) (select : ℕ → ℕ)
   (good : ∀ c ∈ cuts, validCut xS xK M c)
   (hRoots:(((inpw.sublists.filter (okRoot m60 xQ binit K)).map
     (fun l=>(⟨0,true,js binit (sumC l),l⟩:St))).filter
     (fun s => !(hitAt K s.ws cuts select))).all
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
 cases hhit : hitAt K l cuts select with
 | true => exact coveredLive good (hitAtSound hl_nd hhit) hzs_le (le_refl _) htr'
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
def TARGET_FULL : ℕ := 2042206655
def INP_ALL : List ℕ := [63,4032,258048,16515072,1056964608,67645734912,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040]
def allCells : List (Fin 6 × Fin 6) := [(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,0),(1,1),(1,2),(1,3),(1,4),(1,5),(2,0),(2,1),(2,2),(2,3),(2,4),(2,5),(3,0),(3,1),(3,2),(3,3),(3,4),(3,5),(4,0),(4,1),(4,2),(4,3),(4,4),(4,5),(5,0),(5,1),(5,2),(5,3),(5,4),(5,5)]
def X_FULL : List (List Bool) := allCells.map (fun p => PEqualNP.Represents.oneEach p.1 p.2)
lemma hCELL : CELL_FULL = 2 ^ NM - 1 := by decide +kernel
lemma hX_len : X_FULL.length = NM := by decide +kernel
lemma hX_wlen : ∀ w ∈ X_FULL, w.length = 12 := by decide +kernel
lemma hTARGET_proper : TARGET_FULL ≠ 0 ∧ TARGET_FULL ≠ CELL_FULL ∧ TARGET_FULL &&& CELL_FULL = TARGET_FULL := by decide +kernel
lemma hINP_cov : (List.range 12).all (fun i => let x := beh X_FULL i; Nat.beq x 0 || Nat.beq x CELL_FULL || (INP_ALL.map (fun u => Nat.land u CELL_FULL)).contains x) = true := by decide +kernel
lemma hGOAL_eq : enc (allCells.map (fun p => (2042206655 : ℕ).testBit (6 * p.1.val + p.2.val))) = TARGET_FULL := by decide +kernel
abbrev SubR := SubRefute TARGET_FULL (avMOf INP_ALL)
abbrev mkIw := mkInpw NM INP_ALL
abbrev chkN := checkNode NM CELL_FULL TARGET_FULL INP_ALL
abbrev pSub := @prove_submat NM CELL_FULL TARGET_FULL INP_ALL hCELL
abbrev eSub := @empty_submat NM CELL_FULL TARGET_FULL INP_ALL hCELL
abbrev fnN (u : Bool) (M t ng m60 g k : ℕ) (s : St) : Bool := !noptF u M t ng m60 g k s.ls s.nt s.pz s.ws
abbrev rsN (m60 g bi k : ℕ) (iw : List W) : List St := (iw.sublists.filter (okRoot m60 g bi k)).map (fun l => ⟨0, true, Nat.sub bi (sumC l), l⟩)
section Checks
def sameBank (a b : List ℕ) (m : ℕ) : Bool :=
 let x := availableWords a m
 let y := availableWords b m
 x.all y.contains && y.all x.contains

theorem sameBankEq {a b : List ℕ} {m : ℕ} (h : sameBank a b m = true) :
 avMOf a m = avMOf b m := by
 obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp h
 ext w
 rw [← availableWordsMem, ← availableWordsMem]
 exact ⟨fun hw => List.contains_iff_mem.mp (List.all_eq_true.mp hl w hw),
        fun hw => List.contains_iff_mem.mp (List.all_eq_true.mp hr w hw)⟩

theorem changeBank {a b : List ℕ} {t m k : ℕ} (h : sameBank a b m = true)
 (p : SubRefute t (avMOf a) m k) : SubRefute t (avMOf b) m k := by
 unfold SubRefute at *
 rw [← sameBankEq h]
 exact p

theorem changeBank1 {a b : List ℕ} {t m k : ℕ} (h : sameBank a b m = true)
 (p : SubRefute1 t (avMOf a) m k) : SubRefute1 t (avMOf b) m k := by
 unfold SubRefute1 at *
 rw [← sameBankEq h]
 exact p
def unpackMoves : ℕ → ℕ → List (ℕ × ℕ)
 | 0, _ => []
 | n+1, w => (w &&& 63, (w >>> 6) &&& 63) :: unpackMoves n (w >>> 12)

def checkMove (s : List (ℕ × ℕ)) (t : ℕ) (yz : List ℕ) (a b : ℕ) : Bool :=
 (fastPerm s b == a) && (fastPerm s (t &&& b) == (t &&& a)) && checkPermInputs s yz a b

theorem moveFacts {s : List (ℕ × ℕ)} {t a b : ℕ} {yz : List ℕ}
 (h : checkMove s t yz a b = true) :
 permGateWord s b = a ∧ permGateWord s (t &&& b) = (t &&& a) ∧
 (avMOf yz b).image (permGateWord s) = avMOf yz a := by
 obtain ⟨h0, hw⟩ := Bool.and_eq_true_iff.mp h
 obtain ⟨hm, hg⟩ := Bool.and_eq_true_iff.mp h0
 exact ⟨(fastPermEq s b).symm.trans (beq_iff_eq.mp hm),
        (fastPermEq s _).symm.trans (beq_iff_eq.mp hg), permInputsChecked hw⟩

theorem mv {t a b k : ℕ} {yz : List ℕ} (n w : ℕ)
 (h : checkMove (unpackMoves n w) t yz a b = true)
 (p : SubRefute t (avMOf yz) a k) : SubRefute t (avMOf yz) b k := by
 obtain ⟨hm,hg,hw⟩ := moveFacts h
 exact permSubRefuteBy _ hm hg hw p

theorem mv1 {t a b k : ℕ} {yz : List ℕ} (n w : ℕ)
 (h : checkMove (unpackMoves n w) t yz a b = true)
 (p : SubRefute1 t (avMOf yz) a k) : SubRefute1 t (avMOf yz) b k := by
 obtain ⟨hm,hg,hw⟩ := moveFacts h
 exact permSubRefute1By _ hm hg hw p
def rootSelection (bits : ℕ) : List W → List W
 | [] => []
 | w :: ws => bif bits.testBit 0 then w :: rootSelection (bits / 2) ws
     else rootSelection (bits / 2) ws
def cachedRoots (ws : List W) (budget : ℕ) (masks : List ℕ) : List St :=
 masks.map fun m => let wires := rootSelection m ws; ⟨0, true, budget - sumC wires, wires⟩
theorem rootChecked {l r : List St} {f : St → Bool} (h : l = r)
 (q : l.all f = true) : r.all f = true := h ▸ q
def unpackRoots (word : ℕ) (count : ℕ) : List ℕ :=
  (Nat.rec (motive := fun _ => ℕ → List ℕ) (fun _ => [])
    (fun _ next bits => (bits &&& 4095) :: next (bits >>> 12)) count) word
def frontierFind {α : Type} (fallback : α) (pool : List α) (i : ℕ) : α :=
  (List.rec (motive := fun _ => ℕ → α) (fun _ => fallback)
    (fun entry _ next j => Nat.rec (motive := fun _ => α) entry (fun k _ => next k) j)
    pool) i
def frontierWord (palette : List (List W)) (i : ℕ) : W :=
  frontierFind ⟨0,0,0,0,0,0,0,0⟩ (frontierFind [] palette (i >>> 4)) (i &&& 15)
def frontierStocks (palette : List (List W)) (width count indices : ℕ) : List W :=
  let mask := (1 <<< width) - 1
  (Nat.rec (motive := fun _ => ℕ → List W) (fun _ => [])
    (fun _ next bits => frontierWord palette (bits &&& mask) :: next (bits >>> width))
    count) indices
def frontierState (palette : List (List W)) (width header indices : ℕ) : St :=
  ⟨(header >>> 5) &&& 68719476735, header.testBit 4, header >>> 41,
    frontierStocks palette width (header &&& 15) indices⟩
def pw0 : Nat := 0x40040041001040000000000001000040000000000000000000
def pw1 : Nat := 0x4081020408102040810204
def pw2 : Nat := 0x1000000000000000
def pw3 : Nat := 0x1000000000000000000
def pw4 : Nat := 0x1000000000000000000000000000000000000000
def pw5 : Nat := 0x1000000000000000001000000000000001000000000000000000000
def pw6 : Nat := 0x1000000040000000
def pw7 : Nat := 0x1001040000040001040040000000000000040000000000
def pw8 : Nat := 0x1040000000000000
def pw9 : Nat := 0x1040000000000000000000000000000
def pw10 : Nat := 0x1040000000000000000040000000000000000000
def pw11 : Nat := 0x1041001000000000040000000000000000
def pw12 : Nat := 0x1041001041001000040001040000000041041000000000
def pw13 : Nat := 0x40000000000000000000000000000000000000
def pw14 : Nat := 0x40000000000000000000000000001000000000000000
def pw15 : Nat := 0x40000000000000000000000001001000000000000000
def pw16 : Nat := 0x40000000000000000000001000000000000000000000000
def pw17 : Nat := 0x40000000000000000001000000000000000000000000000000000
def pw18 : Nat := 0x40000000001000000
def pw19 : Nat := 0x40000001040000000000000000000000000
def pw20 : Nat := 0x40000040000000001000000041001001000000000000
def pw21 : Nat := 0x40041000000000000
def pw22 : Nat := 0x41001000040000000000000000000000000000
def pw23 : Nat := 0x41041041041040000000000000040001000000000000000000
def pw24 : Nat := 0x8102040810204081020408
def pw25 : Nat := 0xfe1c3870e1c3870e1c3870
def pw26 : Nat := 0x1d3a74e9d3a74e9d3a74e9d
def pw27 : Nat := 0x21021021021021021021021021021021021021021021021021021
def pw28 : Nat := 0x232323232323232323232323
def pw29 : Nat := 0x4081027bf7ec2040810204
def pw30 : Nat := 0x74e9d3a74e9d3a74e9d3a74
def pw31 : Nat := 0x78f1e3c78f1e3c78f1e3c78
def pw32 : Nat := 0x7fff000000000000000000000000000000
def pw33 : Nat := 0x1000000000000000000000000000
def pw34 : Nat := 0x1000000000000000000000000000000
def pw35 : Nat := 0x1000000000000000000000000000000000
def pw36 : Nat := 0x1000000000000000000000000000000000000000000
def pw37 : Nat := 0x1000000000000000000000000000000000000000000000
def pw38 : Nat := 0x1000000000000000000000000000000000000000000000000000000
def pw39 : Nat := 0x1000000000000000000000000000000000000000000001000000000000000000000000000000000
def pw40 : Nat := 0x1000000000000000000000000000000000000000001000000000000000000000000
def pw41 : Nat := 0x1000000000000000000000000000000001000000000000000000000
def pw42 : Nat := 0x1000000000000000000000000000000040000000000000000000000000
def pw43 : Nat := 0x1000000000000000000000040000000000000
def pw44 : Nat := 0x1000000000000001000040000000000000000000000000000000
def pw45 : Nat := 0x1000000000000040000040001040000000000000000000040000
def pw46 : Nat := 0x1000000000001000000000000000000000000000000
def pw47 : Nat := 0x1000000000040001040000040000000000040
def pw48 : Nat := 0x1000000000040040000000001001000001000000000040000000000
def pw49 : Nat := 0x1000000000041040000040001041040001000000000041000000000
def pw50 : Nat := 0x1000000001000000000040000000000000000000040000000000000
def pw51 : Nat := 0x1000000001000040000000000000040000000000000000000001000000000000001000000000000000000
def pw52 : Nat := 0x1000000040000000000000000000000040000000000000000000000000000000
def pw53 : Nat := 0x1000000041000000001040000000001001000000040000040000000
def pw54 : Nat := 0x1000001000000000000000000000000000000000
def pw55 : Nat := 0x1000001000000000000001000000000000001000000000
def pw56 : Nat := 0x1000001000000001000000000000000000000000000000000000000000000000000000000000000000000000
def pw57 : Nat := 0x1000040000000000000000000000000000000000000000
def pw58 : Nat := 0x1000040000000040000001000001000000000000040000
def pw59 : Nat := 0x1000040000041040000040000000000000000000000000000040000000000000000000040000000000000
def pw60 : Nat := 0x1000040001041041040040001000040001001000001040000041000000000040001000040040000000000
def pw61 : Nat := 0x1000041000000000000000040001000000000000000000000000000000000000001000000000000000
def pw62 : Nat := 0x1000041000000040000001000001000000001040040000
def pw63 : Nat := 0x1000041000000040000040000000001000000000040000001001000000000000001000000000000000000000
def pw64 : Nat := 0x1000041000000041001040000000001000000000040000041001000000000040001000000000000040000000
def pw65 : Nat := 0x1000041000000041040040001041000000000000000040040000
def pw66 : Nat := 0x1000041000040040001001041001000001001040001040000000000
def pw67 : Nat := 0x100080041fdffefff7ffbe0200100080040020
def pw68 : Nat := 0x1001000000000000000000000000000
def pw69 : Nat := 0x1001000000000000040000000000000000040000000000
def pw70 : Nat := 0x1001001040000000000000000040000000000000000000000
def pw71 : Nat := 0x1001040000000001000000000000000000000000000000
def pw72 : Nat := 0x1001040040000000040001040000000000000000000000000000001000000000000
def pw73 : Nat := 0x1001040041041000040001040000000000041000041000000000001000000000001
def pw74 : Nat := 0x1001040041041001040040000000000000040000000000
def pw75 : Nat := 0x1009dfec4027804f009dfec4027804f009e013c027804eff61fec3fd8
def pw76 : Nat := 0x1040000000000000000000000000
def pw77 : Nat := 0x1040000000000000000000000000000000000000
def pw78 : Nat := 0x1040000000000000040000000000000000000000
def pw79 : Nat := 0x1040000000000040040000000000000000040000000000001040000000000000000000000000000000000000
def pw80 : Nat := 0x1040000040000000041000000000000000000000000000000000000000000000000
def pw81 : Nat := 0x1040041001040040040040001000001000041000040000001041000000041000001040000000000000000040
def pw82 : Nat := 0x1041000000000000000001040000000000000000000000
def pw83 : Nat := 0x1041000000000001000001040000000000040000000000000000000000000000000000040000000000000000
def pw84 : Nat := 0x1041000040000041040001040000000000040000000000001040040000000001000000040040000000040000
def pw85 : Nat := 0x1041001000041001000001040000040001040041000000000000000000000000000000041000000000000000
def pw86 : Nat := 0x1041001001001040000040000040040040000001040001000000000
def pw87 : Nat := 0x1041040000000041000001041001041000000000041000
def pw88 : Nat := 0x1800c006003001800c006003001fff3ff9ffc
def pw89 : Nat := 0x188188188188188188188188188188188188188
def pw90 : Nat := 0x18f18f18f18f18f18f18fe7018f18f18fe70e7018f18f18fe7018f
def pw91 : Nat := 0x1af1af1af1af1af1af1af1af1af1af1af1af1af1af1af1af1af1af
def pw92 : Nat := 0x1c0038007000e001c0038007000e001c0038007000fffe3ffc7ff8
def pw93 : Nat := 0x1e81e81e81e81e8e17e17e171e81e81e81e8e171e81e81e8e171e8
def pw94 : Nat := 0x1ef1ef1ef1ef1efe10e10e101ef1ef1efe10e101ef1ef1efe101ef
def pw95 : Nat := 0x1f01fe03fc07f80ff01fe03fc07f80ff01fe03fc07f80ff01fe03fc07
def pw96 : Nat := 0x20090077fc401dff1004802401dff1004802401
def pw97 : Nat := 0x21a21a21ade521a21ade521ade5de5de521a21a21a21ade521a21a
def pw98 : Nat := 0x282d7dd7dd7dd7d282d7d282282d7d282282282282282d7d282282
def pw99 : Nat := 0x30006000c001800303f9fff3ffe7ffcfc06000c00180030006000c0
def pw100 : Nat := 0x40000000000000000000000000000
def pw101 : Nat := 0x40000000000000000000000000000000000000000000
def pw102 : Nat := 0x40000000000000000000000000000000000000000000000
def pw103 : Nat := 0x40000000000000000000000000000000000000000000040000000000000000000000000000000000
def pw104 : Nat := 0x40000000000001000000000000000000000000000000001000000000000000000000000000000000000
def pw105 : Nat := 0x40000000000001000001001040000000000001000000001000000
def pw106 : Nat := 0x40000000001000000000000000000000000000
def pw107 : Nat := 0x40000000001000040000000000000000
def pw108 : Nat := 0x40000000040000000000001000000000000000000000000
def pw109 : Nat := 0x40000001040000040000001000000000000000000000000040000000000000000040000000000000000000
def pw110 : Nat := 0x40000040000000000000000000000000000
def pw111 : Nat := 0x40000040000000000000000000000000000000000000000000
def pw112 : Nat := 0x40000040000000000000000000000001000000000000
def pw113 : Nat := 0x40000041001000041000000041001001000000000000
def pw114 : Nat := 0x40001000000000000000000000000000
def pw115 : Nat := 0x40001000000000001000040000000000000000001000000000000000000000000000
def pw116 : Nat := 0x40001000001000000001000000000000000000000000000000000000040000000000000000000000
def pw117 : Nat := 0x40040001000000001000000000000001000000000000000000000000000000
def pw118 : Nat := 0x40040001000000001001000001040000000000000000000000000000040000000000
def pw119 : Nat := 0x40040041001040000000000000000000000000000000000000
def pw120 : Nat := 0x40041000000001000000041000000000000000000000000000000000000040000000000000000000000
def pw121 : Nat := 0x40041000000001000000041000000000000000041000001041000000000040000000000000001000000
def pw122 : Nat := 0x40088011002dffa40088016ffd200440088016ffd200440088011002
def pw123 : Nat := 0x41000000000000000000000000000000000000000000000
def pw124 : Nat := 0x41000000000000000000000000000000000000000000000000
def pw125 : Nat := 0x41000000000000000000000040040040000001000000000000000
def pw126 : Nat := 0x41000000000000000000040000000000000000000000
def pw127 : Nat := 0x41000000000000000041000000000000000000000000000000000000000000
def pw128 : Nat := 0x41000000000001000000040000001000000000001000
def pw129 : Nat := 0x41000000000001040001041041040040040041000000001040040
def pw130 : Nat := 0x41000000040000000000000000000000000000000000000
def pw131 : Nat := 0x41000000041000000000000000000000000000000000000000000000000000000000000000000000000000
def pw132 : Nat := 0x41000001041000040000001000000040000000000000000040001040000000000041000000000000000000
def pw133 : Nat := 0x41000040040000000000000000000001000000000000000000
def pw134 : Nat := 0x41000041041001000000000040000000041000000
def pw135 : Nat := 0x41001040000000000000000000000000000000000000000000000040000000000000000000000000000
def pw136 : Nat := 0x41001040000000000000000000000000040000000000000000000000000000000000000000
def pw137 : Nat := 0x41040000000000000000000000000000000000000000
def pw138 : Nat := 0x41040001000000000040000000001000000
def pw139 : Nat := 0x41041000000000001001040000000000000000001000000001000
def pw140 : Nat := 0x41041040041000001000040000000001000001
def pw141 : Nat := 0x41041041000001000000041040001000000001000000000000001040000040000001000000000001000
def pw142 : Nat := 0x41041041040000001041041041040000000000001000000000000001041000000000
def pw143 : Nat := 0x411208904482241120890448224112089044822
def pw144 : Nat := 0x4115f7504482241120890457dd4112089044822
def pw145 : Nat := 0x80010002000400080010002000400080010002000400080010002
def pw146 : Nat := 0x87078f87087087078f78f78f87087087078f87078f870870870870
def pw147 : Nat := 0xf5ef5ef5ef5ef5e0a10a10a10a10a1f5e0a10a10a10a10a10a1f5e
def pw148 : Nat := 0xfc6039039039fc6039039039fc6fc6fc6039039039039039039fc6
def pw149 : Nat := 0xfde021021021fde021021021021021fde021021021021021021fde
def pw150 : Nat := 0xff7e017c0207fbf00be0103fdf805f00be0103fdf805f00be017c02
def pw151 : Nat := 0xfff000000000fff000000000000000fff000000
def pw152 : Nat := 0xfff000000000fff000000000000000fff000000000000000000fff
def pw153 : Nat := 0xfff000000000fff000000000fffffffff000000000000000000fff
def pw154 : Nat := 0xfff000000000fffffffff000000000fffffffff000000fff000
def pw155 : Nat := 0xfff00f00f00f00f00f00f00f00f00f00f00f00f00f00f00f00f00
def pw156 : Nat := 0xfffffffffffffff000000000000000fff000000000000000000fff
abbrev Q (l : List St) (f : St → Bool) := l.all f = true
abbrev T (l : List St) (n : ℕ) := l.take n
abbrev D (l : List St) (n : ℕ) := l.drop n
abbrev S (l : List St) (o n : ℕ) := T (D l o) n
abbrev E (l : List St) (u : Bool) (m x g k : ℕ) := l.flatMap (kidsL u m x g k)
def pairWord (n : ℕ) := Nat.sub (Nat.shiftLeft 1 n) 1
theorem checked (xs : List St) (f : St → Bool) (h : Q xs f := by decide +kernel) : Q xs f := h
abbrev bc {α : Type} {P : α → Prop} {a : α} {l : List α} (ha : P a) (hl : ∀ b ∈ l, P b) : ∀ b ∈ a :: l, P b := ball_cons ha hl
theorem mvv {t a b k : ℕ} {yz : List ℕ} (n w : ℕ) (p : SubRefute t (avMOf yz) a k) (ok : checkMove (unpackMoves n w) t yz a b = true := by decide +kernel) : SubRefute t (avMOf yz) b k := mv n w ok p
theorem mvv1 {t a b k : ℕ} {yz : List ℕ} (n w : ℕ) (p : SubRefute1 t (avMOf yz) a k) (ok : checkMove (unpackMoves n w) t yz a b = true := by decide +kernel) : SubRefute1 t (avMOf yz) b k := mv1 n w ok p
theorem qa {l:List St} {f:St → Bool} (n:ℕ) (a:Q (T l n) f) (b:Q (D l n) f):Q l f:=all_first l f n a b
theorem qb {l:List St} {f:St → Bool} (o n:ℕ) (a:Q (S l o n) f) (b:Q (D l (o + n)) f):Q (D l o) f:=all_next l f o n a b
def A1790:List ℕ:=[4032,258048,16515072,1056964608,67645734912,1090785345,2181570690,8726282760,17452565520]
abbrev mkIw1790:=mkInpw NM A1790
abbrev chkN1790:=checkNode NM CELL_FULL TARGET_FULL A1790
abbrev Rb1790:=SubRefute TARGET_FULL (avMOf A1790)
abbrev pSubb1790:=@prove_submat NM CELL_FULL TARGET_FULL A1790 hCELL
abbrev eSubb1790:=@empty_submat NM CELL_FULL TARGET_FULL A1790 hCELL
abbrev R1b1790:=SubRefute1 TARGET_FULL (avMOf A1790)
abbrev pSub1b1790:=@prove_submat1 NM CELL_FULL TARGET_FULL A1790 hCELL
abbrev eSub1b1790:=@empty_submat1 NM CELL_FULL TARGET_FULL A1790 hCELL
def A3326:List ℕ:=[4032,258048,16515072,1056964608,67645734912,1090785345,2181570690,17452565520,34905131040]
abbrev mkIw3326:=mkInpw NM A3326
abbrev chkN3326:=checkNode NM CELL_FULL TARGET_FULL A3326
abbrev Rb3326:=SubRefute TARGET_FULL (avMOf A3326)
abbrev pSubb3326:=@prove_submat NM CELL_FULL TARGET_FULL A3326 hCELL
abbrev eSubb3326:=@empty_submat NM CELL_FULL TARGET_FULL A3326 hCELL
abbrev R1b3326:=SubRefute1 TARGET_FULL (avMOf A3326)
abbrev pSub1b3326:=@prove_submat1 NM CELL_FULL TARGET_FULL A3326 hCELL
abbrev eSub1b3326:=@empty_submat1 NM CELL_FULL TARGET_FULL A3326 hCELL
def A3692:List ℕ:=[258048,16515072,67645734912,1090785345,8726282760,17452565520,34905131040]
abbrev mkIw3692:=mkInpw NM A3692
abbrev chkN3692:=checkNode NM CELL_FULL TARGET_FULL A3692
abbrev Rb3692:=SubRefute TARGET_FULL (avMOf A3692)
abbrev pSubb3692:=@prove_submat NM CELL_FULL TARGET_FULL A3692 hCELL
abbrev eSubb3692:=@empty_submat NM CELL_FULL TARGET_FULL A3692 hCELL
abbrev R1b3692:=SubRefute1 TARGET_FULL (avMOf A3692)
abbrev pSub1b3692:=@prove_submat1 NM CELL_FULL TARGET_FULL A3692 hCELL
abbrev eSub1b3692:=@empty_submat1 NM CELL_FULL TARGET_FULL A3692 hCELL
def A3704:List ℕ:=[16515072,1056964608,67645734912,1090785345,8726282760,17452565520,34905131040]
abbrev mkIw3704:=mkInpw NM A3704
abbrev chkN3704:=checkNode NM CELL_FULL TARGET_FULL A3704
abbrev Rb3704:=SubRefute TARGET_FULL (avMOf A3704)
abbrev pSubb3704:=@prove_submat NM CELL_FULL TARGET_FULL A3704 hCELL
abbrev eSubb3704:=@empty_submat NM CELL_FULL TARGET_FULL A3704 hCELL
abbrev R1b3704:=SubRefute1 TARGET_FULL (avMOf A3704)
abbrev pSub1b3704:=@prove_submat1 NM CELL_FULL TARGET_FULL A3704 hCELL
abbrev eSub1b3704:=@empty_submat1 NM CELL_FULL TARGET_FULL A3704 hCELL
def A3706:List ℕ:=[4032,16515072,1056964608,67645734912,1090785345,8726282760,17452565520,34905131040]
abbrev mkIw3706:=mkInpw NM A3706
abbrev chkN3706:=checkNode NM CELL_FULL TARGET_FULL A3706
abbrev Rb3706:=SubRefute TARGET_FULL (avMOf A3706)
abbrev pSubb3706:=@prove_submat NM CELL_FULL TARGET_FULL A3706 hCELL
abbrev eSubb3706:=@empty_submat NM CELL_FULL TARGET_FULL A3706 hCELL
abbrev R1b3706:=SubRefute1 TARGET_FULL (avMOf A3706)
abbrev pSub1b3706:=@prove_submat1 NM CELL_FULL TARGET_FULL A3706 hCELL
abbrev eSub1b3706:=@empty_submat1 NM CELL_FULL TARGET_FULL A3706 hCELL
def A3710:List ℕ:=[4032,258048,16515072,1056964608,67645734912,1090785345,8726282760,17452565520,34905131040]
abbrev mkIw3710:=mkInpw NM A3710
abbrev chkN3710:=checkNode NM CELL_FULL TARGET_FULL A3710
abbrev Rb3710:=SubRefute TARGET_FULL (avMOf A3710)
abbrev pSubb3710:=@prove_submat NM CELL_FULL TARGET_FULL A3710 hCELL
abbrev eSubb3710:=@empty_submat NM CELL_FULL TARGET_FULL A3710 hCELL
abbrev R1b3710:=SubRefute1 TARGET_FULL (avMOf A3710)
abbrev pSub1b3710:=@prove_submat1 NM CELL_FULL TARGET_FULL A3710 hCELL
abbrev eSub1b3710:=@empty_submat1 NM CELL_FULL TARGET_FULL A3710 hCELL
def m0:=pairWord 20
def w0:List W:=mkIw 2929344 2658432 []
abbrev f0:=fnN true 2929344 2658432 270912 m0 0
abbrev r0:=rsN m0 0 0 5 w0
lemma c0:chkN 2929344 2658432 270912 m0 0 0 5 [] w0 = true:=by decide +kernel
def q1:=checked r0 (f0 5)
lemma s0:SubR 2929344 5:=pSub c0 ball_nil q1
def l1:List (ℕ × ℕ):=[(2929344,6)]
def g1:=0x20
def b1:=0x20
def m1:=pairWord 32
def w1:List W:=mkIw 2929355 2658443 l1
abbrev f1:=fnN true 2929355 2658443 270912 m1 g1
abbrev r1:=rsN m1 g1 b1 6 w1
lemma c1:chkN 2929355 2658443 270912 m1 g1 b1 6 l1 w1 = true:=by decide +kernel
def q2:=checked r1 (f1 6)
lemma s1:SubR 2929355 6:=pSub c1 (bc s0 ball_nil) q2
lemma s2:SubR 732695232 6:=mvv 13 0x2c05c16033074896476cd74f4cf0c11c13414c1 s1
lemma s3:SubR 732868608 6:=mvv 16 0x4405c16036466c77493463c048f3cd4c75415533c3243543 s1
lemma s4:SubR 698784320 6:=mvv 10 0x2c04415c36071c06cd3417534c30c1 s1
lemma s5:SubR 715827840 6:=mvv 15 0x2c04415c36463073493c06c72461c02417524c0541552 s1
lemma s6:SubR 3461952 5:=mvv 3 0x20738d513 s0
def l7:List (ℕ × ℕ):=[(2929344,6),(3461952,6)]
def g7:=0x820
def b7:=0x820
def m7:=pairWord 35
def w7:List W:=mkIw 3994560 3707264 l7
abbrev f7:=fnN true 3994560 3707264 287296 m7 g7
abbrev r7:=rsN m7 g7 b7 6 w7
lemma c7:chkN 3994560 3707264 287296 m7 g7 b7 6 l7 w7 = true:=by decide +kernel
def q3:=checked r7 (f7 6)
lemma s7:SubR 3994560 6:=pSub c7 (bc s0 (bc s6 ball_nil)) q3
lemma s8:SubR 11451072 6:=mvv 3 0x2c844e5d4 s7
lemma s9:SubR 721599168 6:=mvv 11 0x3463072c83893c84496126536d47554d2 s7
lemma s10:SubR 187478720 6:=mvv 6 0x30760848964e4cf6d4 s7
lemma s11:SubR 596523200 6:=mvv 11 0x3462c84494c85ce60f489389654755509 s7
lemma s12:SubR 10918464 5:=mvv 3 0x2c744d5d3 s0
lemma s13:SubR 587348160 5:=mvv 9 0x3463072c93c94496126537554d2 s0
lemma s14:SubR 704817792 5:=mvv 10 0x2c63073493c64472462476526d3755 s0
lemma s15:SubR 187433664 5:=mvv 3 0x60c64d6cf s0
lemma s16:SubR 596520960 5:=mvv 12 0x4465c760930734664f34948d4cc7554cf4d2 s0
def l17:List (ℕ × ℕ):=[(732695232,7),(732868608,7),(698784320,7),(715827840,7),(11451072,7),(721599168,7),(187478720,7),(596523200,7),(2929344,6),(10918464,6),(587348160,6),(704817792,6),(187433664,6),(596520960,6)]
def g17:=0x820820820820820820820
def b17:=0x8a28a28a2861861861861
def m17:=pairWord 60
def w17:List W:=mkIw 732871360 698914944 l17
abbrev f17:=fnN true 732871360 698914944 33956416 m17 g17
abbrev r17:=rsN m17 g17 b17 8 w17
lemma c17:chkN 732871360 698914944 33956416 m17 g17 b17 8 l17 w17 = true:=by decide +kernel
def q4:=checked (T r17 22) (f17 8)
def q5:=checked (D r17 22) (f17 8)
lemma q6: Q r17 (f17 8):=qa 22 q4 q5
lemma s17:SubR 732871360 8:=pSub c17 (bc s2 (bc s3 (bc s4 (bc s5 (bc s8 (bc s9 (bc s10 (bc s11 (bc s0 (bc s12 (bc s13 (bc s14 (bc s15 (bc s16 ball_nil)))))))))))))) q6
lemma s18:SubR 988524160 8:=mvv 4 0x28640c592718 s17
lemma s19:SubR 6923930 6:=mvv 4 0x10028640c592 s1
lemma s20:SubR 6923904 5:=mvv 3 0x28640c592 s0
def l21:List (ℕ × ℕ):=[(6923904,6)]
def g21:=0x20
def b21:=0x20
def m21:=pairWord 35
def w21:List W:=mkIw 27924211328 2719872 l21
abbrev f21:=fnN true 27924211328 2719872 27921491456 m21 g21
abbrev r21:=rsN m21 g21 b21 6 w21
lemma c21:chkN 27924211328 2719872 27921491456 m21 g21 b21 6 l21 w21 = true:=by decide +kernel
def q7:=checked r21 (f21 6)
lemma s21:SubR 27924211328 6:=pSub c21 (bc s20 ball_nil) q7
def l22:List (ℕ × ℕ):=[(6923930,7),(27924211328,7)]
def g22:=0x820
def b22:=0x820
def m22:=pairWord 56
def w22:List W:=mkIw 27924211354 2719898 l22
lemma s22:SubR 27924211354 7 :=
  eSub 27924211354 2719898 27921491456 m22 g22 b22 7 l22 w22 (by decide +kernel) (bc s19 (bc s21 ball_nil)) (by decide +kernel)
lemma s23:SubR 45812984448 7:=mvv 20 0x2c14435c440734964a3c12891c16c12434c45417564c359355389f85f8e1 s22
lemma s24:SubR 61083979264 7:=mvv 12 0x2c14435c46c71c170d3437534c40c11018df s22
lemma s25:SubR 443131520 6:=mvv 12 0x28630740848958764e4cf2076c9714248508 s7
lemma s26:SubR 28360312448 6:=mvv 3 0x64d6cf710 s21
def l27:List (ℕ × ℕ):=[(443131520,7),(27924211328,7),(28360312448,7)]
def g27:=0x20820
def b27:=0x20820
def m27:=pairWord 56
def w27:List W:=mkIw 28360418944 405373056 l27
lemma s27:SubR 28360418944 7 :=
  eSub 28360418944 405373056 27955045888 m27 g27 b27 7 l27 w27 (by decide +kernel) (bc s25 (bc s21 (bc s26 ball_nil))) (by decide +kernel)
lemma s28:SubR 54539267200 7:=mvv 12 0x4072c934a3c94497135d56566d575589f8e1 s27
lemma s29:SubR 988286592 6:=mvv 17 0x2802c15835c63074891800406476cd70f7494cf2430c13474c7 s1
def l30:List (ℕ × ℕ):=[(988286592,7),(28360312448,7)]
def g30:=0x820
def b30:=0x820
def m30:=pairWord 64
def w30:List W:=mkIw 63265312384 950536320 l30
abbrev f30:=fnN true 63265312384 950536320 62314776064 m30 g30
abbrev r30:=rsN m30 g30 b30 7 w30
lemma c30:chkN 63265312384 950536320 62314776064 m30 g30 b30 7 l30 w30 = true:=by decide +kernel
def q8:=checked r30 (f30 7)
lemma s30:SubR 63265312384 7:=pSub c30 (bc s29 (bc s26 ball_nil)) q8
lemma s31:SubR 63265546240 7:=mvv 12 0x3473c940a44b2872c97137556566d789f8e1 s30
lemma s32:SubR 7989120 6:=mvv 3 0x28640c592 s7
lemma s33:SubR 30072227584 6:=mvv 4 0x20738d51381f s21
def l34:List (ℕ × ℕ):=[(7989120,7),(27924211328,7),(30072227584,7)]
def g34:=0x20820
def b34:=0x20820
def m34:=pairWord 63
def w34:List W:=mkIw 32220243840 3768704 l34
abbrev f34:=fnN true 32220243840 3768704 32216475136 m34 g34
abbrev r34:=rsN m34 g34 b34 7 w34
lemma c34:chkN 32220243840 3768704 32216475136 m34 g34 b34 7 l34 w34 = true:=by decide +kernel
def q9:=checked r34 (f34 7)
lemma s34:SubR 32220243840 7:=pSub c34 (bc s32 (bc s21 (bc s33 ball_nil))) q9
lemma s35:SubR 62292471424 7:=mvv 4 0x2c844e5d48e0 s34
lemma s36:SubR 63250345600 7:=mvv 19 0x4072c834938a3c82894492076536d471575659351355489f8e085f860 s34
lemma s37:SubR 60144455168 6:=mvv 4 0x2c744d5d38df s21
lemma s38:SubR 45801974400 6:=mvv 15 0x4073492ca3ca2892474496536d575659355389f85f8e1 s21
lemma s39:SubR 54539264000 6:=mvv 13 0x4475c964a34a70f4074094d075558d4cf89f8e1 s21
def l40:List (ℕ × ℕ):=[(988524160,9),(45812984448,8),(61083979264,8),(28360418944,8),(54539267200,8),(63265312384,8),(63265546240,8),(62292471424,8),(63250345600,8),(60144455168,7),(45801974400,7),(28360312448,7),(54539264000,7)]
def g40:=0x20820820820820820820
def b40:=0x228a28a1861861861860
def m40:=pairWord 100
def w40:List W:=mkIw 63265549952 950634624 l40
abbrev f40:=fnN true 63265549952 950634624 62314915328 m40 g40
abbrev r40:=rsN m40 g40 b40 9 w40
lemma c40:chkN 63265549952 950634624 62314915328 m40 g40 b40 9 l40 w40 = true:=by decide +kernel
def q10:=checked r40 (f40 9)
lemma s40:SubR 63265549952 9:=pSub c40 (bc s18 (bc s23 (bc s24 (bc s27 (bc s28 (bc s30 (bc s31 (bc s35 (bc s36 (bc s37 (bc s38 (bc s26 (bc s39 ball_nil))))))))))))) q10
def m41:=pairWord 20
def w41:List W:=mkIw 11811205824 1073778816 []
abbrev f41:=fnN true 11811205824 1073778816 10737427008 m41 0
abbrev r41:=rsN m41 0 0 5 w41
lemma c41:chkN 11811205824 1073778816 10737427008 m41 0 0 5 [] w41 = true:=by decide +kernel
def q11:=checked r41 (f41 5)
lemma s41:SubR 11811205824 5:=pSub c41 ball_nil q11
def l42:List (ℕ × ℕ):=[(11811205824,6)]
def g42:=0x20
def b42:=0x20
def m42:=pairWord 35
def w42:List W:=mkIw 11811205835 1073778827 l42
abbrev f42:=fnN true 11811205835 1073778827 10737427008 m42 g42
abbrev r42:=rsN m42 g42 b42 6 w42
lemma c42:chkN 11811205835 1073778827 10737427008 m42 g42 b42 6 l42 w42 = true:=by decide +kernel
def q12:=checked r42 (f42 6)
lemma s42:SubR 11811205835 6:=pSub c42 (bc s41 ball_nil) q12
lemma s43:SubR 44711451200 6:=mvv 9 0x2c04416036c71c074d3410c08df s42
lemma s44:SubR 11814088704 5:=mvv 7 0x7867c78494cc48d54f1c6 s0
lemma s45:SubR 20406153216 5:=mvv 8 0x4064874c958f3c61c62478a1 s41
def l46:List (ℕ × ℕ):=[(11814088704,6),(20406153216,6)]
def g46:=0x820
def b46:=0x820
def m46:=pairWord 36
def w46:List W:=mkIw 28998217728 1076465664 l46
lemma s46:SubR 28998217728 6 :=
  eSub 28998217728 1076465664 27921752064 m46 g46 b46 6 l46 w46 (by decide +kernel) (bc s44 (bc s45 ball_nil)) (by decide +kernel)
lemma s47:SubR 46892321472 6:=mvv 14 0x4864c758954b3063473c940b60c64d6d074f8a18e1 s46
lemma s48:SubR 13958697792 5:=mvv 3 0x20738d81f s41
def l49:List (ℕ × ℕ):=[(11811205824,6),(13958697792,6)]
def g49:=0x820
def b49:=0x820
def m49:=pairWord 35
def w49:List W:=mkIw 16106189760 1073779072 l49
abbrev f49:=fnN true 16106189760 1073779072 15032410688 m49 g49
abbrev r49:=rsN m49 g49 b49 6 w49
lemma c49:chkN 16106189760 1073779072 15032410688 m49 g49 b49 6 l49 w49 = true:=by decide +kernel
def q13:=checked r49 (f49 6)
lemma s49:SubR 16106189760 6:=pSub c49 (bc s41 (bc s48 ball_nil)) q13
lemma s50:SubR 46171077312 6:=mvv 3 0x2c844e8e0 s49
lemma s51:SubR 38168168640 5:=mvv 14 0x3463072c93c96076467497927d38d54c74865491c6 s0
lemma s52:SubR 44023585344 5:=mvv 3 0x2c744d8df s41
lemma s53:SubR 11995710144 5:=mvv 3 0x60c64d6cf s41
def l54:List (ℕ × ℕ):=[(44711451200,7),(46892321472,7),(721599168,7),(46171077312,7),(45801974400,7),(587348160,6),(704817792,6),(38168168640,6),(11811205824,6),(44023585344,6),(11995710144,6)]
def g54:=0x20820820820820820
def b54:=0x228a28a28a1861861
def m54:=pairWord 64
def w54:List W:=mkIw 46892497600 1761646720 l54
abbrev f54:=fnN true 46892497600 1761646720 45130850880 m54 g54
abbrev r54:=rsN m54 g54 b54 8 w54
lemma c54:chkN 46892497600 1761646720 45130850880 m54 g54 b54 8 l54 w54 = true:=by decide +kernel
def q14:=checked (T r54 7) (f54 8)
def q15:=checked (S r54 7 13) (f54 8)
def q16:=checked (S r54 20 4) (f54 8)
def q17:=checked (D r54 24) (f54 8)
lemma q18: Q r54 (f54 8):=qa 7 q14 (qb 7 13 q15 (qb 20 4 q16 q17))
lemma s54:SubR 46892497600 8:=pSub c54 (bc s43 (bc s47 (bc s9 (bc s50 (bc s38 (bc s13 (bc s14 (bc s51 (bc s41 (bc s52 (bc s53 ball_nil))))))))))) q18
lemma s55:SubR 55616683200 8:=mvv 4 0x28940f71b8a1 s54
lemma s56:SubR 55630049280 8:=mvv 11 0x4064874c958b5cf3c61c62472c971b8a1 s54
lemma s57:SubR 255591360 6:=mvv 4 0x60c64d68e6cf s7
lemma s58:SubR 221565760 6:=mvv 9 0x60730848920768d38d4cf6cf50f s7
def l59:List (ℕ × ℕ):=[(3994560,7),(255591360,7),(187478720,7),(221565760,7)]
def g59:=0x820820
def b59:=0x820820
def m59:=pairWord 63
def w59:List W:=mkIw 255652800 154702208 l59
abbrev f59:=fnN true 255652800 154702208 100950592 m59 g59
abbrev ex59:=expand_refute true 255652800 154702208 100950592 m59 g59
abbrev r59:=rsN m59 g59 b59 7 w59
lemma c59:chkN 255652800 154702208 100950592 m59 g59 b59 7 l59 w59 = true:=by decide +kernel
def q20: List St:=E r59 true 255652800 m59 g59 6
def q21:=checked (T q20 24) (f59 6)
def q22:=checked (D q20 24) (f59 6)
lemma q23: Q q20 (f59 6):=qa 24 q21 q22
lemma q19: Q r59 (f59 7):=ex59 4 r59 (by decide +kernel) q23
lemma s59:SubR 255652800 7:=pSub c59 (bc s7 (bc s57 (bc s10 (bc s58 ball_nil)))) q19
lemma s60:SubR 869219520 7:=mvv 16 0x3463072882c93883c94084496526135945d56946d5714755 s59
lemma s61:SubR 24696157632 6:=mvv 3 0x28940f8a1 s49
lemma s62:SubR 24702185472 6:=mvv 10 0x4064874c850958f3c61c62072488a1 s49
lemma s63:SubR 20406154432 6:=mvv 11 0x3462884097c848e4cf7893c88163c98a1 s49
lemma s64:SubR 22554170688 6:=mvv 14 0x3462872074097c848638650f7893c88163c95898a1 s49
def l65:List (ℕ × ℕ):=[(24696157632,7),(24702185472,7),(20406154432,7),(22554170688,7)]
def g65:=0x820820
def b65:=0x820820
def m65:=pairWord 63
def w65:List W:=mkIw 24702186944 1075384704 l65
abbrev f65:=fnN true 24702186944 1075384704 23626802240 m65 g65
abbrev ex65:=expand_refute true 24702186944 1075384704 23626802240 m65 g65
abbrev r65:=rsN m65 g65 b65 7 w65
lemma c65:chkN 24702186944 1075384704 23626802240 m65 g65 b65 7 l65 w65 = true:=by decide +kernel
def q25: List St:=E r65 true 24702186944 m65 g65 6
def q26:=checked (T q25 24) (f65 6)
def q27:=checked (D q25 24) (f65 6)
lemma q28: Q q25 (f65 6):=qa 24 q26 q27
lemma q24: Q r65 (f65 7):=ex65 4 r65 (by decide +kernel) q28
lemma s65:SubR 24702186944 7:=pSub c65 (bc s61 (bc s62 (bc s63 (bc s64 ball_nil)))) q24
lemma s66:SubR 54774414528 7:=mvv 4 0x2c844e5d48e0 s65
lemma s67:SubR 38177343680 6:=mvv 15 0x3462c85c94c860c64674e78f48e7d48d55093cc246552 s7
lemma s68:SubR 52626398272 6:=mvv 16 0x3462872c84097c720744648e58f78980f5c83c98898e1849 s49
lemma s69:SubR 20724843712 6:=mvv 16 0x3462884897c84cc58660e64f3893088063093c679c70f8a1 s49
def l70:List (ℕ × ℕ):=[(55616683200,9),(55630049280,9),(54539267200,8),(869219520,8),(54774414528,8),(596523200,7),(38177343680,7),(20406154432,7),(52626398272,7),(20724843712,7)]
def g70:=0x820820820820820
def b70:=0x8a28a28a1861820
def m70:=pairWord 100
def w70:List W:=mkIw 55630052544 1904810112 l70
abbrev f70:=fnN true 55630052544 1904810112 53725242432 m70 g70
abbrev r70:=rsN m70 g70 b70 9 w70
lemma c70:chkN 55630052544 1904810112 53725242432 m70 g70 b70 9 l70 w70 = true:=by decide +kernel
def q29:=checked r70 (f70 9)
lemma s70:SubR 55630052544 9:=pSub c70 (bc s55 (bc s56 (bc s28 (bc s60 (bc s66 (bc s11 (bc s67 (bc s63 (bc s68 (bc s69 ball_nil)))))))))) q29
lemma s71:SubR 11814044352 5:=mvv 7 0x7c678784948c4cd54f34c s41
def l72:List (ℕ × ℕ):=[(2929344,6),(11814088704,6),(11811205824,6),(11814044352,6)]
def g72:=0x820820
def b72:=0x861861
def m72:=pairWord 36
def w72:List W:=mkIw 11814089408 1076400256 l72
abbrev f72:=fnN true 11814089408 1076400256 10737689152 m72 g72
abbrev r72:=rsN m72 g72 b72 7 w72
lemma c72:chkN 11814089408 1076400256 10737689152 m72 g72 b72 7 l72 w72 = true:=by decide +kernel
def q30:=checked (T r72 19) (f72 7)
def q31:=checked (D r72 19) (f72 7)
lemma q32: Q r72 (f72 7):=qa 19 q30 q31
lemma s72:SubR 11814089408 7:=pSub c72 (bc s0 (bc s44 (bc s41 (bc s71 ball_nil)))) q32
lemma s73:SubR 20401173696 5:=mvv 3 0x28940f8a1 s41
def l74:List (ℕ × ℕ):=[(11814089408,8),(20406154432,7),(27924211328,7),(6923904,6),(20401173696,6),(11814044352,6),(20406153216,6)]
def g74:=0x20820820820
def b74:=0x228a28a1860
def m74:=pairWord 63
def w74:List W:=mkIw 28998219456 1076465792 l74
abbrev f74:=fnN true 28998219456 1076465792 27921753664 m74 g74
abbrev r74:=rsN m74 g74 b74 8 w74
lemma c74:chkN 28998219456 1076465792 27921753664 m74 g74 b74 8 l74 w74 = true:=by decide +kernel
def q33:=checked (T r74 4) (f74 8)
def q34:=checked (D r74 4) (f74 8)
lemma q35: Q r74 (f74 8):=qa 4 q33 q34
lemma s74:SubR 28998219456 8:=pSub c74 (bc s72 (bc s63 (bc s21 (bc s20 (bc s73 (bc s71 (bc s45 ball_nil))))))) q35
lemma s75:SubR 31146235712 8:=mvv 4 0x20738d51381f s74
lemma s76:SubR 31146233856 6:=mvv 3 0x38d51381f s46
def l77:List (ℕ × ℕ):=[(28998217728,7),(31146233856,7),(24702185472,7)]
def g77:=0x20820
def b77:=0x20820
def m77:=pairWord 56
def w77:List W:=mkIw 33294249984 1077514240 l77
lemma s77:SubR 33294249984 7 :=
  eSub 33294249984 1077514240 32216735744 m77 g77 b77 7 l77 w77 (by decide +kernel) (bc s46 (bc s76 (bc s62 ball_nil))) (by decide +kernel)
def l78:List (ℕ × ℕ):=[(28998219456,9),(31146235712,9),(33294249984,8),(32220243840,8),(3994560,7),(7989120,7),(16106189760,7),(24696157632,7),(24702185472,7),(11814044352,6)]
def g78:=0x820820820820820
def b78:=0x8e28a28a2861820
def m78:=pairWord 99
def w78:List W:=mkIw 33294251968 1077514624 l78
abbrev f78:=fnN true 33294251968 1077514624 32216737344 m78 g78
abbrev r78:=rsN m78 g78 b78 9 w78
lemma c78:chkN 33294251968 1077514624 32216737344 m78 g78 b78 9 l78 w78 = true:=by decide +kernel
def q36:=checked r78 (f78 9)
lemma s78:SubR 33294251968 9:=pSub c78 (bc s74 (bc s75 (bc s77 (bc s34 (bc s7 (bc s32 (bc s49 (bc s61 (bc s62 (bc s71 ball_nil)))))))))) q36
lemma s79:SubR 63366479552 9:=mvv 4 0x2c844e5d48e0 s78
lemma s80:SubR 11998593728 7:=mvv 3 0x60c64d6cf s72
lemma s81:SubR 44722031168 6:=mvv 17 0x2c04815437c65c784978060c6cd74f3413c33071c11c31c08c6 s42
lemma s82:SubR 38177341440 5:=mvv 14 0x5c660764974c78d7cf48d4cc8d53c64c7489547247 s0
lemma s83:SubR 44034165312 5:=mvv 10 0x7c62c784978748c54d5cf34c3cc8c6 s41
def l84:List (ℕ × ℕ):=[(11998593728,8),(44722031168,7),(732695232,7),(38177343680,7),(38168168640,6),(38177341440,6),(44034165312,6)]
def g84:=0x20820820820
def b84:=0x228a2861860
def m84:=pairWord 63
def w84:List W:=mkIw 46903593664 1772619904 l84
abbrev f84:=fnN true 46903593664 1772619904 45130973760 m84 g84
abbrev r84:=rsN m84 g84 b84 8 w84
lemma c84:chkN 46903593664 1772619904 45130973760 m84 g84 b84 8 l84 w84 = true:=by decide +kernel
def q37:=checked r84 (f84 8)
lemma s84:SubR 46903593664 8:=pSub c84 (bc s80 (bc s81 (bc s2 (bc s67 (bc s51 (bc s82 (bc s83 ball_nil))))))) q37
lemma s85:SubR 29451093696 8:=mvv 4 0x60c64d6cf710 s74
def l86:List (ℕ × ℕ):=[(46903593664,9),(29451093696,9)]
def g86:=0x820
def b86:=0x820
def m86:=pairWord 100
def w86:List W:=mkIw 64356093632 2041055360 l86
lemma s86:SubR 64356093632 9 :=
  eSub 64356093632 2041055360 62315038272 m86 g86 b86 9 l86 w86 (by decide +kernel) (bc s84 (bc s85 ball_nil)) (by decide +kernel)
lemma s87:SubR 11814044363 6:=mvv 8 0x407c678784948c4cd54f34c s42
lemma s88:SubR 11814088715 6:=mvv 8 0x407867c78494cc48d54f1c6 s1
def l89:List (ℕ × ℕ):=[(11814089408,8),(11811205835,7),(11814044363,7),(2929355,7),(11814088715,7)]
def g89:=0x20820820
def b89:=0x21861860
def m89:=pairWord 54
def w89:List W:=mkIw 11814089419 1076400267 l89
abbrev f89:=fnN true 11814089419 1076400267 10737689152 m89 g89
abbrev r89:=rsN m89 g89 b89 8 w89
lemma c89:chkN 11814089419 1076400267 10737689152 m89 g89 b89 8 l89 w89 = true:=by decide +kernel
def q38:=checked (T r89 3) (f89 8)
def q39:=checked (D r89 3) (f89 8)
lemma q40: Q r89 (f89 8):=qa 3 q38 q39
lemma s89:SubR 11814089419 8:=pSub c89 (bc s72 (bc s42 (bc s87 (bc s1 (bc s88 ball_nil))))) q40
lemma s90:SubR 20401173715 6:=mvv 4 0x10328940f8a1 s42
lemma s91:SubR 20406153235 6:=mvv 9 0x1034064874c958f3c61c62478a1 s42
def l92:List (ℕ × ℕ):=[(11814089419,9),(28998219456,9),(27924211354,8),(20401173715,7),(11814044363,7),(20406153235,7),(6923930,7)]
def g92:=0x20820820820
def b92:=0x228a28a1820
def m92:=pairWord 99
def w92:List W:=mkIw 28998219483 1076465819 l92
abbrev f92:=fnN true 28998219483 1076465819 27921753664 m92 g92
abbrev r92:=rsN m92 g92 b92 9 w92
lemma c92:chkN 28998219483 1076465819 27921753664 m92 g92 b92 9 l92 w92 = true:=by decide +kernel
def q41:=checked r92 (f92 9)
lemma s92:SubR 28998219483 9:=pSub c92 (bc s89 (bc s74 (bc s22 (bc s90 (bc s87 (bc s91 (bc s19 ball_nil))))))) q41
lemma s93:SubR 62174764608 9:=mvv 14 0x2c04415c36046c71c070d3417534c31001031018df s92
lemma s94:SubR 63366475776 7:=mvv 3 0x44e5d48e0 s77
lemma s95:SubR 29451091968 6:=mvv 4 0x60c64d6cf710 s46
lemma s96:SubR 44722196480 6:=mvv 17 0x4405c16036c67477894cc84d54f4803408cc3010c11831c0247 s1
lemma s97:SubR 44034330624 5:=mvv 12 0x4465c77894cc84d54f4863468cc307247246 s0
lemma s98:SubR 11998593024 5:=mvv 13 0x6066476c978c7cd84f48d4cc54f4c64875491c6 s0
def l99:List (ℕ × ℕ):=[(55630049280,9),(63366475776,8),(63265546240,8),(29451091968,7),(732868608,7),(44722196480,7),(11814088704,6),(44034330624,6),(11998593024,6)]
def g99:=0x20820820820820
def b99:=0x238e38a28a1860
def m99:=pairWord 99
def w99:List W:=mkIw 64356331520 2041155584 l99
abbrev f99:=fnN true 64356331520 2041155584 62315175936 m99 g99
abbrev r99:=rsN m99 g99 b99 9 w99
lemma c99:chkN 64356331520 2041155584 62315175936 m99 g99 b99 9 l99 w99 = true:=by decide +kernel
def q42:=checked (T r99 1) (f99 9)
def q43:=checked (S r99 1 2) (f99 9)
def q44:=checked (D r99 3) (f99 9)
lemma q45: Q r99 (f99 9):=qa 1 q42 (qb 1 2 q43 q44)
lemma s99:SubR 64356331520 9:=pSub c99 (bc s56 (bc s94 (bc s31 (bc s95 (bc s3 (bc s96 (bc s44 (bc s97 (bc s98 ball_nil))))))))) q45
lemma s100:SubR 766958400 8:=mvv 4 0x20738d513699 s17
lemma s101:SubR 766774080 6:=mvv 15 0x2002c15035c730048904060168d6cf7533c31c31c14c1 s1
def l102:List (ℕ × ℕ):=[(732695232,7),(766774080,7),(255591360,7)]
def g102:=0x20820
def b102:=0x20820
def m102:=pairWord 50
def w102:List W:=mkIw 800852928 699926912 l102
lemma s102:SubR 800852928 7 :=
  eSub 800852928 699926912 100926016 m102 g102 b102 7 l102 w102 (by decide +kernel) (bc s2 (bc s101 (bc s57 ball_nil))) (by decide +kernel)
def m103:=pairWord 9
def w103:List W:=mkIw3706 45760 36992 []
abbrev f103:=fnN true 45760 36992 8768 m103 0
abbrev r103:=rsN m103 0 0 4 w103
lemma c103:chkN3706 45760 36992 8768 m103 0 0 4 [] w103 = true:=by decide +kernel
def q46:=checked r103 (f103 4)
lemma s103:Rb3706 45760 4:=pSubb3706 c103 ball_nil q46
def m104:=pairWord 8
def w104:List W:=mkIw3704 2928640 2658304 []
abbrev f104:=fnN true 2928640 2658304 270336 m104 0
abbrev r104:=rsN m104 0 0 4 w104
lemma c104:chkN3704 2928640 2658304 270336 m104 0 0 4 [] w104 = true:=by decide +kernel
def q47:=checked r104 (f104 4)
lemma s104:Rb3704 2928640 4:=pSubb3704 c104 ball_nil q47
lemma s105:Rb3706 798912 4:=mvv 3 0x3074894cf s103
lemma s104to3706:Rb3706 2928640 4:=changeBank (a:=A3704) (b:=A3706) (by decide +kernel) s104
lemma s106:Rb3706 2663040 4:=mvv 3 0x3074894cf s104to3706
def l107:List (ℕ × ℕ):=[(45760,5),(2928640,5),(798912,5),(2663040,5)]
def g107:=0x820820
def b107:=0x8a28a2
def m107:=pairWord 20
def w107:List W:=mkIw3706 2929344 2658432 l107
abbrev f107:=fnN true 2929344 2658432 270912 m107 g107
abbrev r107:=rsN m107 g107 b107 7 w107
lemma c107:chkN3706 2929344 2658432 270912 m107 g107 b107 7 l107 w107 = true:=by decide +kernel
def q48:=checked r107 (f107 7)
lemma s107:Rb3706 2929344 7:=pSubb3706 c107 (bc s103 (bc s104to3706 (bc s105 (bc s106 ball_nil)))) q48
lemma hit108x107:validCut true (TARGET_FULL &&& 801045440) 801045440 ⟨2929344,7,A3706⟩:=⟨by decide,by decide,by decide,s107⟩
def advice108:List SupportCut:=[⟨2929344,7,A3706⟩]
lemma advice108OK:∀ c ∈ advice108, validCut true (TARGET_FULL &&& 801045440) 801045440 c:=(bc hit108x107 ball_nil)
def sel108 (x:ℕ):=(if x < 2013259264 then 1 else (if x < 2709427712 then 0 else 1))
def l108:List (ℕ × ℕ):=[(732871360,9),(766958400,9),(800852928,8),(255652800,8),(732868608,7),(715827840,7),(3994560,7),(255591360,7),(596523200,7),(587348160,6),(704817792,6),(596520960,6)]
def g108:=0x820820820820820820
def b108:=0x8e38e28a28a2861820
def m108:=pairWord 96
def w108:List W:=mkIw 801045440 699963776 l108
abbrev f108:=fnN true 801045440 699963776 101081664 m108 g108
abbrev ex108:=expand_refute true 801045440 699963776 101081664 m108 g108
abbrev r108:=(rsN m108 g108 b108 9 w108).filter (fun s => !(hitAt 9 s.ws advice108 sel108))
lemma c108:chkN 801045440 699963776 101081664 m108 g108 b108 9 l108 w108 = true:=by decide +kernel
def z108w0:W:=⟨0x2fbc0,0xffffffffff,0x1f1f1f1f1f1f1f1f1f1f1f1f,0xe0e0e0e0e0,0x1f1f1f1f1f1f1fe0e0e0e0e0,0x0,0x0,0x0⟩
def z108w1:W:=⟨0xbc0,0xffffff,0x30303030303030303030303,0xfcfcfc,0x30303030303030303fcfcfc,pw18,0x0,pw18⟩
def z108w2:W:=⟨0xbc0000,0xffffffff0000000000,0x202020202020202020202020,0xdfdfdfdf0000000000,0x202020dfdfdfdf2020202020,pw8,0x0,pw8⟩
def z108w3:W:=⟨0x1041040,0xff0000000000ff000000,0x212121212121212121212121,0xde0000000000de000000,0x2121de2121212121de212121,pw6,0x0,pw6⟩
def z108w4:W:=⟨0x8208200,0xff0000ff0000ff00000000,0x20202020202020202020202,0xfd0000fd0000fd00000000,0x2fd0202fd0202fd02020202,pw21,0x0,pw21⟩
def z108w5:W:=⟨0x20820800,0xff0000ff0000000000ff0000,0x101010101010101010101010,0xef0000ef0000000000ef0000,0xef1010ef1010101010ef1010,0x41000040000,0x0,0x41000040000⟩
def z108w6:W:=⟨0xbc0bc0,0xffffffff0000ffffff,pw28,0xdcdcdcdc0000dcdcdc,0x232323dcdcdcdc2323dcdcdc,0x0,0x0,0x0⟩
def z108w7:W:=⟨0x2f000,0xffff000000,0x1c1c1c1c1c1c1c1c1c1c1c1c,0xe3e3000000,0x1c1c1c1c1c1c1ce3e31c1c1c,0x40000001000,0x0,0x40000001000⟩
def z108w8:W:=⟨0x1041bc0,0xff0000000000ffffffff,pw28,0xdc0000000000dcdcdcdc,0x2323dc2323232323dcdcdcdc,0x0,0x0,0x0⟩
def z108w9:W:=⟨0x20820bc0,0xff0000ff0000000000ffffff,0x131313131313131313131313,0xec0000ec0000000000ececec,0xec1313ec1313131313ececec,0x0,0x0,0x0⟩
def z108w10:W:=⟨0xbef000,0xffffffffffff000000,0x3c3c3c3c3c3c3c3c3c3c3c3c,0xc3c3c3c3c3c3000000,0x3c3c3cc3c3c3c3c3c33c3c3c,0x0,0x0,0x0⟩
def z108w11:W:=⟨0x106f040,0xff00000000ffff000000,0x3d3d3d3d3d3d3d3d3d3d3d3d,0xc200000000c2c2000000,0x3d3dc23d3d3d3dc2c23d3d3d,0x0,0x0,0x0⟩
def z108w12:W:=⟨0x822f200,0xff0000ff0000ffff000000,0x1e1e1e1e1e1e1e1e1e1e1e1e,0xe10000e10000e1e1000000,0x1ee11e1ee11e1ee1e11e1e1e,0x0,0x0,0x0⟩
def z108w13:W:=⟨0x8bc8200,0xff00ffffffffff00000000,0x222222222222222222222222,0xdd00dddddddddd00000000,0x22dd22dddddddddd22222222,0x40000000000000,0x0,0x40000000000000⟩
def z108w14:W:=⟨0x20be0800,0xff0000ffffffff0000ff0000,0x303030303030303030303030,0xcf0000cfcfcfcf0000cf0000,0xcf3030cfcfcfcf3030cf3030,0x0,0x0,0x0⟩
def z108w15:W:=⟨0x9249240,0xffff00ff0000ffff000000,pw28,0xdcdc00dc0000dcdc000000,0x23dcdc23dc2323dcdc232323,0x0,0x0,0x0⟩
def z108w16:W:=⟨0x21861840,0xff00ffff00000000ffff0000,0x313131313131313131313131,0xce00cece00000000cece0000,0xce31cece31313131cece3131,0x0,0x0,0x0⟩
def z108w17:W:=⟨0x28a28a00,0xffff00ffff0000ff00ff0000,0x121212121212121212121212,0xeded00eded0000ed00ed0000,0xeded12eded1212ed12ed1212,0x0,0x0,0x0⟩
def z108w18:W:=⟨0x2fbef000,0xffffffffffffffffff000000,0xfcfcfcfcfcfcfcfcfcfcfcfc,0x30303030303030303000000,0x30303030303030303fcfcfc,0x0,pw18,pw18⟩
def z108w19:W:=⟨0x2f02fbc0,0xffffff00000000ffffffffff,0xdfdfdfdfdfdfdfdfdfdfdfdf,0x202020000000002020202020,0x202020dfdfdfdf2020202020,0x0,pw8,pw8⟩
def z108w20:W:=⟨0x2ebaeb80,0xffff00ffffffffff00ffffff,0xdededededededededededede,0x212100212121212100212121,0x2121de2121212121de212121,0x0,pw6,pw6⟩
def z108w21:W:=⟨0x279e79c0,0xff00ffff00ffff00ffffffff,0xfdfdfdfdfdfdfdfdfdfdfdfd,0x20002020002020002020202,0x2fd0202fd0202fd02020202,0x0,pw21,pw21⟩
def zpalq50:List (List W):=[[z108w0,z108w1,z108w2,z108w3,z108w4,z108w5,z108w6,z108w7,z108w8,z108w9,z108w10,z108w11,z108w12,z108w13,z108w14,z108w15],[z108w16,z108w17,z108w18,z108w19,z108w20,z108w21]]
def q50: List St:=[frontierState zpalq50 5 0x10430c30430c104104000005f7816 0xa418820,frontierState zpalq50 5 0x10430c30430c10410400017817816 0xa419c26,frontierState zpalq50 5 0x10c10430430c30410400017817816 0xa419c46,frontierState zpalq50 5 0x10410430430c10410400017817817 0x148338826,frontierState zpalq50 5 0x10410c30430410410400020837817 0x148238c28,frontierState zpalq50 5 0x10c30c30430c30410400410417815 0x4188e9,frontierState zpalq50 5 0x10430c30430c10410400410417816 0x8311c29,frontierState zpalq50 5 0x10c10430430c30410400017de0016 0xa41844a,frontierState zpalq50 5 0x10c10c30430430410400020de0816 0xa41046b,frontierState zpalq50 5 0x10430410430c304104001045e4016 0xa31048c,frontierState zpalq50 5 0x10c30c30430c30410400117904015 0x519c2d,frontierState zpalq50 5 0x10c10430430c30410400117904016 0xa33844d,frontierState zpalq50 5 0x10430410430c30410400117904016 0xa33848d,frontierState zpalq50 5 0x10c30c30430c30410400417c10015 0x419c2e,frontierState zpalq50 5 0x10c10430430c30410400417c10016 0x833844e,frontierState zpalq50 5 0x10c10c30430430410400124924816 0xa23846f,frontierState zpalq50 5 0x10430410430c30410400124924816 0xa23848f,frontierState zpalq50 5 0x10410410430430410400124924817 0x14470906f,frontierState zpalq50 5 0x10c10c30430430410400430c30816 0x8238470,frontierState zpalq50 5 0x10430410430c30410400514514016 0x6238491,frontierState zpalq50 5 0x10430c30430c104104005f7de0016 0xa4188f2,frontierState zpalq50 5 0x10c10430430c304104005e05f7816 0xa419c33,frontierState zpalq50 5 0x10c10c304304304104005d75d7016 0xa411c34,frontierState zpalq50 5 0x10430410430c304104004f3cf3816 0xa311c35]
lemma eqq50: q50 = E (T r108 1) true 801045440 m108 g108 8:=by decide +kernel
def q51:=checked (T q50 5) (f108 8)
def q52:=checked (S q50 5 3) (f108 8)
def q53:=checked (S q50 8 1) (f108 8)
def q54:=checked (S q50 9 3) (f108 8)
def q55:=checked (S q50 12 6) (f108 8)
def q56:=checked (D q50 18) (f108 8)
lemma q57: Q q50 (f108 8):=qa 5 q51 (qb 5 3 q52 (qb 8 1 q53 (qb 9 3 q54 (qb 12 6 q55 q56))))
lemma q49: Q (T r108 1) (f108 9):=ex108 6 (T r108 1) (by decide +kernel) (rootChecked eqq50 q57)
def q59: List St:=E (S r108 1 1) true 801045440 m108 g108 8
def q60:=checked (T q59 7) (f108 8)
def q61:=checked (D q59 7) (f108 8)
lemma q62: Q q59 (f108 8):=qa 7 q60 q61
lemma q58: Q (S r108 1 1) (f108 9):=ex108 6 (S r108 1 1) (by decide +kernel) q62
def q63:=checked (S r108 2 1) (f108 9)
def q65: List St:=E (D r108 3) true 801045440 m108 g108 8
def q66:=checked (T q65 11) (f108 8)
def q67:=checked (S q65 11 11) (f108 8)
def q68:=checked (D q65 22) (f108 8)
lemma q69: Q q65 (f108 8):=qa 11 q66 (qb 11 11 q67 q68)
lemma q64: Q (D r108 3) (f108 9):=ex108 6 (D r108 3) (by decide +kernel) q69
lemma q70: Q r108 (f108 9):=qa 1 q49 (qb 1 1 q58 (qb 2 1 q63 q64))
lemma s108:SubR 801045440 9:=supportBound true hCELL c108 (bc s17 (bc s100 (bc s102 (bc s59 (bc s3 (bc s5 (bc s7 (bc s57 (bc s11 (bc s13 (bc s14 (bc s16 ball_nil)))))))))))) advice108 sel108 advice108OK q70
lemma s109:SubR 1005567680 9:=mvv 14 0x3463072884493883cb4086526135947556946d7714 s108
lemma s110:SubR 44034333248 7:=mvv 4 0x2c744d5d38df s72
lemma s111:SubR 53448478720 6:=mvv 17 0x4004414835865c760970d74f3c03411832430c00c189f8e185f s42
lemma s112:SubR 55616474304 6:=mvv 13 0x4864c758a54b3063473ca40b60c64d71074f8e1 s46
lemma s113:SubR 55629840384 6:=mvv 9 0x5cc60d64f71075554c34c3cd8e1 s46
lemma s114:SubR 954437120 6:=mvv 17 0x2802c14034465871801c15cc6cd3033407127534814c30c0040 s1
lemma s115:SubR 15445632 6:=mvv 6 0x2862c840c44e5925d4 s7
lemma s116:SubR 869216256 6:=mvv 17 0x4064475885c930734660e64f34830948d4cc71475548e4cf4d2 s7
lemma s117:SubR 14913024 5:=mvv 6 0x2862c740c44d5925d3 s0
lemma s118:SubR 839068800 5:=mvv 10 0x2863072c93463c9407449652713755 s0
lemma s119:SubR 443025024 5:=mvv 6 0x28658c64d6cf71248c s0
lemma s120:SubR 52613553216 5:=mvv 9 0x2872c924740d44f3cd89f8e185f s41
lemma s121:SubR 52626395136 5:=mvv 12 0x40644748958d5cf3c634724624789f8e185f s41
lemma s122:SubR 20719862976 5:=mvv 5 0x28960c64d70f8a1 s41
lemma s123:SubR 20724842496 5:=mvv 7 0x4864c758960c64d70f8a1 s41
def l124:List (ℕ × ℕ):=[(63265549952,10),(55630052544,10),(63366479552,10),(64356093632,10),(62174764608,10),(64356331520,10),(1005567680,10),(732871360,9),(988524160,9),(46903593664,9),(28998219456,9),(29451093696,9),(46892497600,9),(55616683200,9),(55630049280,9),(44034333248,8),(63265312384,8),(63265546240,8),(869219520,8),(54774414528,8),(62292471424,8),(63250345600,8),(44711451200,7),(44722031168,7),(53448478720,7),(55616474304,7),(55629840384,7),(732868608,7),(698784320,7),(954437120,7),(15445632,7),(869216256,7),(187478720,7),(443131520,7),(596523200,7),(20724843712,7),(27924211328,7),(45801974400,7),(54539264000,7),(6923904,6),(10918464,6),(14913024,6),(839068800,6),(187433664,6),(443025024,6),(596520960,6),(44034330624,6),(38168168640,6),(11998593024,6),(38177341440,6),(11811205824,6),(20401173696,6),(52613553216,6),(44034165312,6),(20406153216,6),(52626395136,6),(11995710144,6),(20719862976,6),(20724842496,6)]
def g124:=0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820
def b124:=0x259659659659659659659659659659649249249249249249249249248e38e38e38e28a28a28a28a1861861861
def m124:=pairWord 156
def w124:List W:=mkIw 64356335296 2041157760 l124
abbrev f124:=fnN true 64356335296 2041157760 62315177536 m124 g124
abbrev ex124:=expand_refute true 64356335296 2041157760 62315177536 m124 g124
abbrev r124:=rsN m124 g124 b124 11 w124
lemma c124:chkN 64356335296 2041157760 62315177536 m124 g124 b124 11 l124 w124 = true:=by decide +kernel
def q71:=checked (T r124 3) (f124 11)
def q72:=checked (S r124 3 2) (f124 11)
def q74: List St:=E (S r124 5 1) true 64356335296 m124 g124 10
def q75:=checked (T q74 5) (f124 10)
def q76:=checked (D q74 5) (f124 10)
lemma q77: Q q74 (f124 10):=qa 5 q75 q76
lemma q73: Q (S r124 5 1) (f124 11):=ex124 8 (S r124 5 1) (by decide +kernel) q77
def q78:=checked (S r124 6 2) (f124 11)
def q79:=checked (S r124 8 1) (f124 11)
def q80:=checked (S r124 9 1) (f124 11)
def q81:=checked (S r124 10 1) (f124 11)
def q83: List St:=E (S r124 11 1) true 64356335296 m124 g124 10
def q84:=checked (T q83 4) (f124 10)
def q85:=checked (S q83 4 1) (f124 10)
def q86:=checked (S q83 5 5) (f124 10)
def q87:=checked (D q83 10) (f124 10)
lemma q88: Q q83 (f124 10):=qa 4 q84 (qb 4 1 q85 (qb 5 5 q86 q87))
lemma q82: Q (S r124 11 1) (f124 11):=ex124 8 (S r124 11 1) (by decide +kernel) q88
def q89:=checked (S r124 12 3) (f124 11)
def q90:=checked (S r124 15 2) (f124 11)
def q92: List St:=E (S r124 17 1) true 64356335296 m124 g124 10
def q93:=checked (T q92 4) (f124 10)
def q94:=checked (S q92 4 7) (f124 10)
def q95:=checked (D q92 11) (f124 10)
lemma q96: Q q92 (f124 10):=qa 4 q93 (qb 4 7 q94 q95)
lemma q91: Q (S r124 17 1) (f124 11):=ex124 8 (S r124 17 1) (by decide +kernel) q96
def q97:=checked (S r124 18 9) (f124 11)
def q98:=checked (S r124 27 3) (f124 11)
def q99:=checked (S r124 30 1) (f124 11)
def q100:=checked (S r124 31 1) (f124 11)
def q101:=checked (S r124 32 1) (f124 11)
def q102:=checked (S r124 33 2) (f124 11)
def z124w0:W:=⟨0x41041ec0,0xfff000000000fff000000000000000fffffffff,0x27027027027027027027027027027027027027,0xfd8000000000fd8000000000000000fd8fd8fd8,0xfd8027027027fd8027027027027027fd8fd8fd8,pw42,0x0,pw42⟩
def z124w1:W:=⟨0x3b000,0xfffffffff000000,0x18018018018018018018018018018018018018,0xfe7fe7fe7000000,0x18018018018018018018018fe7fe7fe7018018,pw84,0x0,pw84⟩
def z124w2:W:=⟨0xec0000,0xfffffffff000000000000000,0x60060060060060060060060060060060060060,0xf9ff9ff9f000000000000000,0x60060060060060f9ff9ff9f060060060060060,pw132,0x0,pw132⟩
def z124w3:W:=⟨0x3b000000,0xffffffffffff000000000000000000000000,0x80080080080080080080080080080080080080,0xf7ff7ff7ff7f000000000000000000000000,0x80f7ff7ff7ff7f080080080080080080080080,pw141,0x0,pw141⟩
def z124w4:W:=⟨0xec0000000,0xfff000000000000000000000000000000000000,0xf00f00f00f00f00f00f00f00f00f00f00f00f00,0xff000000000000000000000000000000000000,0xfff00f00f00f00f00f00f00f00f00f00f00f00,pw142,0x0,pw142⟩
def z124w5:W:=⟨0x82082080,0xfff000000000000fff,pw89,0xe77000000000000e77,0x188188188188188188188e77188188188188e77,pw121,0x0,pw121⟩
def z124w6:W:=⟨0x208208200,0xfff000000fff000000fff000000000,0x202202202202202202202202202202202202202,0xdfd000000dfd000000dfd000000000,0x202202202dfd202202dfd202202dfd202202202,pw81,0x0,pw81⟩
def z124w7:W:=⟨0x410410400,0xfff000000000000000fff000000000000,0x444444444444444444444444444444444444444,0xbbb000000000000000bbb000000000000,0x444444bbb444444444444444bbb444444444444,pw60,0x0,pw60⟩
def z124w8:W:=⟨0x820820800,0xfff000000000fff000000000000000fff000,0x810810810810810810810810810810810810810,0x7ef0000000007ef0000000000000007ef000,0x8107ef8108108107ef8108108108108107ef810,pw85,0x0,pw85⟩
def z124w9:W:=⟨0x82082ec0,0xfff000000000ffffff,0x18f18f18f18f18f18f18f18f18f18f18f18f18f,0xe70000000000e70e70,0x18f18f18f18f18f18f18fe7018f18f18fe70e70,pw104,0x0,pw104⟩
def z124w10:W:=⟨0x41041040,pw151,0x21021021021021021021021021021021021021,0xfde000000000fde000000000000000fde000000,0xfde021021021fde021021021021021fde021021,pw73,0x0,pw73⟩
def z124w11:W:=⟨0x208208ec0,0xfff000000fff000000fff000ffffff,0x207207207207207207207207207207207207207,0xdf8000000df8000000df8000df8df8,0x207207207df8207207df8207207df8207df8df8,pw63,0x0,pw63⟩
def z124w12:W:=⟨0x410410ec0,0xfff000000000000000fff000000ffffff,0x447447447447447447447447447447447447447,0xbb8000000000000000bb8000000bb8bb8,0x447447bb8447447447447447bb8447447bb8bb8,pw136,0x0,pw136⟩
def z124w13:W:=⟨0x820820ec0,0xfff000000000fff000000000000000ffffff,0x817817817817817817817817817817817817817,0x7e80000000007e80000000000000007e87e8,0x8177e88178178177e88178178178178177e87e8,pw56,0x0,pw56⟩
def z124w14:W:=⟨0x4107b040,0xfff000000000fff000000000fffffffff000000,0x39039039039039039039039039039039039039,0xfc6000000000fc6000000000fc6fc6fc6000000,0xfc6039039039fc6039039039fc6fc6fc6039039,pw40,0x0,pw40⟩
def z124w15:W:=⟨0xec0,0xffffff,0x7007007007007007007007007007007007007,0xff8ff8,0x7007007007007007007007007007007ff8ff8,pw64,0x0,pw64⟩
def z124w16:W:=⟨0x820bb080,0xffffffffffff000fff,0x198198198198198198198198198198198198198,0xe67e67e67e67000e67,0x198198198198198198198e67e67e67e67198e67,pw103,0x0,pw103⟩
def z124w17:W:=⟨0x20823b200,0xfff000000fff000fffffffff000000,0x21a21a21a21a21a21a21a21a21a21a21a21a21a,0xde5000000de5000de5de5de5000000,0x21a21a21ade521a21ade521ade5de5de521a21a,pw79,0x0,pw79⟩
def z124w18:W:=⟨0x41043b400,0xfff000000000000000fffffffff000000,0x45c45c45c45c45c45c45c45c45c45c45c45c45c,0xba3000000000000000ba3ba3ba3000000,0x45c45cba345c45c45c45c45cba3ba3ba345c45c,pw59,0x0,pw59⟩
def z124w19:W:=⟨0x82083b800,0xfff000000000fff000000ffffffffffff000,0x818818818818818818818818818818818818818,0x7e70000000007e70000007e77e77e77e7000,0x8187e78188188187e78188187e77e77e77e7818,pw83,0x0,pw83⟩
def z124w20:W:=⟨0x41ec1040,0xfff000000000ffffffffffff000000fff000000,0x61061061061061061061061061061061061061,0xf9e000000000f9ef9ef9ef9e000000f9e000000,0xf9e061061061f9ef9ef9ef9e061061f9e061061,pw52,0x0,pw52⟩
def z124w21:W:=⟨0x82ec2080,0xfffffffff000000000000fff,0x1e81e81e81e81e81e81e81e81e81e81e81e81e8,0xe17e17e17000000000000e17,0x1e81e81e81e81e8e17e17e171e81e81e81e8e17,pw39,0x0,pw39⟩
def z124w22:W:=⟨0x208ec8200,0xfff000fffffffff000fff000000000,0x262262262262262262262262262262262262262,0xd9d000d9dd9dd9d000d9d000000000,0x262262262d9d262d9dd9dd9d262d9d262262262,pw109,0x0,pw109⟩
def z124w23:W:=⟨0x410ed0400,0xfff000000ffffffffffff000000000000,0x464464464464464464464464464464464464464,0xb9b000000b9bb9bb9bb9b000000000000,0x464464b9b464464b9bb9bb9bb9b464464464464,pw51,0x0,pw51⟩
def z124w24:W:=⟨0x820ee0800,0xfff000000000fffffffff000000000fff000,0x870870870870870870870870870870870870870,0x78f00000000078f78f78f00000000078f000,0x87078f87087087078f78f78f87087087078f870,pw131,0x0,pw131⟩
def z124w25:W:=⟨0x7b041040,0xfffffffffffffff000000000000000fff000000,0xa10a10a10a10a10a10a10a10a10a10a10a10a1,0xf5ef5ef5ef5ef5e000000000000000f5e000000,0xf5ef5ef5ef5ef5e0a10a10a10a10a1f5e0a10a1,pw117,0x0,pw117⟩
def z124w26:W:=⟨0xbb082080,0xffffffffffff000000fff000000000000fff,pw89,0xe77e77e77e77000000e77000000000000e77,0x188e77e77e77e77188188e77188188188188e77,pw120,0x0,pw120⟩
def z124w27:W:=⟨0x23b208200,0xffffffffffff000fff000000fff000000000,0x282282282282282282282282282282282282282,0xd7dd7dd7dd7d000d7d000000d7d000000000,0x282d7dd7dd7dd7d282d7d282282d7d282282282,pw135,0x0,pw135⟩
def z124w28:W:=⟨0x43b410400,0xffffffffffff000000000fff000000000000,0x4c44c44c44c44c44c44c44c44c44c44c44c44c4,0xb3bb3bb3bb3b000000000b3b000000000000,0x4c4b3bb3bb3bb3b4c44c44c4b3b4c44c44c44c4,pw116,0x0,pw116⟩
def z124w29:W:=⟨0x83b820800,0xfffffffffffffff000000000000000fff000,0x890890890890890890890890890890890890890,0x76f76f76f76f76f00000000000000076f000,0x89076f76f76f76f76f89089089089089076f890,pw61,0x0,pw61⟩
def z124w30:W:=⟨0xec1041040,pw151,0xf21f21f21f21f21f21f21f21f21f21f21f21f21,0xde0000000000de0000000000000000de000000,0xdef21f21f210def21f21f21f21f210def21f21,pw72,0x0,pw72⟩
def z124w31:W:=⟨0xec2082080,0xfff000000000000000000fff000000000000fff,0xf88f88f88f88f88f88f88f88f88f88f88f88f88,0x77000000000000000000077000000000000077,0x77f88f88f88f88f88f88077f88f88f88f88077,pw127,0x0,pw127⟩
def z124w32:W:=⟨0xec8208200,0xfff000000fff000000fff000000fff000000000,0xf02f02f02f02f02f02f02f02f02f02f02f02f02,0xfd0000000fd0000000fd0000000fd000000000,0xfdf02f020fdf02f020fdf02f020fdf02f02f02,pw115,0x0,pw115⟩
def z124w33:W:=⟨0xed0410400,0xfff000fff000000000000000fff000000000000,0xf44f44f44f44f44f44f44f44f44f44f44f44f44,0xbb0000bb0000000000000000bb000000000000,0xbbf440bbf44f44f44f44f440bbf44f44f44f44,pw118,0x0,pw118⟩
def z124w34:W:=⟨0xee0820800,0xffffff000000000fff000000000000000fff000,0xf10f10f10f10f10f10f10f10f10f10f10f10f10,0xef0ef0000000000ef0000000000000000ef000,0xef0eff10f10f100eff10f10f10f10f100eff10,pw80,0x0,pw80⟩
def zpalq104:List (List W):=[[z124w0,z124w1,z124w2,z124w3,z124w4,z124w5,z124w6,z124w7,z124w8,z124w9,z124w10,z124w11,z124w12,z124w13,z124w14,z124w15],[z124w16,z124w17,z124w18,z124w19,z124w20,z124w21,z124w22,z124w23,z124w24,z124w25,z124w26,z124w27,z124w28,z124w29,z124w30,z124w31],[z124w32,z124w33,z124w34]]
def q104: List St:=[frontierState zpalq104 6 0x430c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c3041041041041041041041040082083d819 0x81c61440c2040,frontierState zpalq104 6 0x430c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c3041041041041041041041040104105d819 0x81c62840c2049,frontierState zpalq104 6 0x430c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c3041041041041041041041040410411d819 0x81c52840c204b,frontierState zpalq104 6 0x430c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c3041041041041041041041040820821d819 0x81852840c204c,frontierState zpalq104 6 0x430c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c3041041041041041041041041041041d819 0x71852840c204d,frontierState zpalq104 6 0x430c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30410410410410410410410400820f60819 0x81c61440c23ce,frontierState zpalq104 6 0x430c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30410410410410410410410401041761019 0x81c62840c23d0,frontierState zpalq104 6 0x430c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30410410410410410410410404104764019 0x81c52840c23d1,frontierState zpalq104 6 0x430c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30410410410410410410410408208768019 0x81852840c23d2,frontierState zpalq104 6 0x430c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30410410410410410410410410410770019 0x71852840c23d3,frontierState zpalq104 6 0x430c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c3041041041041041041041040083d820819 0x81c61440c13d4,frontierState zpalq104 6 0x430c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c3041041041041041041041040105d841019 0x81c62840c13d5,frontierState zpalq104 6 0x430c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c3041041041041041041041040411d904019 0x81c52840c13d6,frontierState zpalq104 6 0x430c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c3041041041041041041041040821da08019 0x81852840c13d7,frontierState zpalq104 6 0x430c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c3041041041041041041041041041dc10019 0x71852840c13d8,frontierState zpalq104 6 0x430c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30410410410410410410410400f60820819 0x81c61440813d9,frontierState zpalq104 6 0x430c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30410410410410410410410401761041019 0x81c62840813da,frontierState zpalq104 6 0x430c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30410410410410410410410404764104019 0x81c52840813db,frontierState zpalq104 6 0x430c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30410410410410410410410408768208019 0x81852840813dc,frontierState zpalq104 6 0x430c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30410410410410410410410410770410019 0x71852840813dd,frontierState zpalq104 6 0x430c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c3041041041041041041041041d820820819 0x81c61430813de,frontierState zpalq104 6 0x430c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c3041041041041041041041041d841041019 0x81c62830813df,frontierState zpalq104 6 0x430c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c3041041041041041041041041d904104019 0x81c52830813e0,frontierState zpalq104 6 0x430c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c3041041041041041041041041da08208019 0x81852830813e1,frontierState zpalq104 6 0x430c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c3041041041041041041041041dc10410019 0x71852830813e2]
lemma eqq104: q104 = E (D r124 35) true 64356335296 m124 g124 10:=by decide +kernel
def q105:=checked (T q104 1) (f124 10)
def q106:=checked (S q104 1 4) (f124 10)
def q107:=checked (S q104 5 2) (f124 10)
def q108:=checked (S q104 7 3) (f124 10)
def q110: List St:=E (S q104 10 1) true 64356335296 m124 g124 9
def q111:=checked (T q110 3) (f124 9)
def q112:=checked (D q110 3) (f124 9)
lemma q113: Q q110 (f124 9):=qa 3 q111 q112
lemma q109: Q (S q104 10 1) (f124 10):=ex124 7 (S q104 10 1) (by decide +kernel) q113
def q114:=checked (S q104 11 6) (f124 10)
def q115:=checked (D q104 17) (f124 10)
lemma q116: Q q104 (f124 10):=qa 1 q105 (qb 1 4 q106 (qb 5 2 q107 (qb 7 3 q108 (qb 10 1 q109 (qb 11 6 q114 q115)))))
lemma q103: Q (D r124 35) (f124 11):=ex124 8 (D r124 35) (by decide +kernel) (rootChecked eqq104 q116)
lemma q117: Q r124 (f124 11):=qa 3 q71 (qb 3 2 q72 (qb 5 1 q73 (qb 6 2 q78 (qb 8 1 q79 (qb 9 1 q80 (qb 10 1 q81 (qb 11 1 q82 (qb 12 3 q89 (qb 15 2 q90 (qb 17 1 q91 (qb 18 9 q97 (qb 27 3 q98 (qb 30 1 q99 (qb 31 1 q100 (qb 32 1 q101 (qb 33 2 q102 q103))))))))))))))))
lemma s124:SubR 64356335296 11:=pSub c124 (bc s40 (bc s70 (bc s79 (bc s86 (bc s93 (bc s99 (bc s109 (bc s17 (bc s18 (bc s84 (bc s74 (bc s85 (bc s54 (bc s55 (bc s56 (bc s110 (bc s30 (bc s31 (bc s60 (bc s66 (bc s35 (bc s36 (bc s43 (bc s81 (bc s111 (bc s112 (bc s113 (bc s3 (bc s4 (bc s114 (bc s115 (bc s116 (bc s10 (bc s25 (bc s11 (bc s69 (bc s21 (bc s38 (bc s39 (bc s20 (bc s12 (bc s117 (bc s118 (bc s15 (bc s119 (bc s16 (bc s97 (bc s51 (bc s98 (bc s82 (bc s41 (bc s73 (bc s120 (bc s83 (bc s45 (bc s121 (bc s53 (bc s122 (bc s123 ball_nil))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) q117
lemma s125:SubR 31146235741 9:=mvv 5 0x8120738d51381f s92
def l126:List (ℕ × ℕ):=[(20406153235,7),(28998217728,7),(11814088715,7)]
def g126:=0x20820
def b126:=0x20820
def m126:=pairWord 60
def w126:List W:=mkIw 28998217755 1076465691 l126
lemma s126:SubR 28998217755 7 :=
  eSub 28998217755 1076465691 27921752064 m126 g126 b126 7 l126 w126 (by decide +kernel) (bc s91 (bc s46 (bc s88 ball_nil))) (by decide +kernel)
lemma s127:SubR 31146233885 7:=mvv 4 0x8138d51381f s126
lemma s128:SubR 13958697805 6:=mvv 4 0x8120738d81f s42
def l129:List (ℕ × ℕ):=[(11811205835,7),(13958697805,7),(16106189760,7)]
def g129:=0x20820
def b129:=0x20820
def m129:=pairWord 63
def w129:List W:=mkIw 16106189775 1073779087 l129
abbrev f129:=fnN true 16106189775 1073779087 15032410688 m129 g129
abbrev r129:=rsN m129 g129 b129 7 w129
lemma c129:chkN 16106189775 1073779087 15032410688 m129 g129 b129 7 l129 w129 = true:=by decide +kernel
def q118:=checked r129 (f129 7)
lemma s129:SubR 16106189775 7:=pSub c129 (bc s42 (bc s128 (bc s49 ball_nil))) q118
lemma s130:SubR 24702185495 7:=mvv 11 0x1034064874c850958f3c61c62072488a1 s129
def l131:List (ℕ × ℕ):=[(33294249984,8),(28998217755,8),(31146233885,8),(24702185495,8)]
def g131:=0x820820
def b131:=0x820820
def m131:=pairWord 96
def w131:List W:=mkIw 33294250015 1077514271 l131
lemma s131:SubR 33294250015 8 :=
  eSub 33294250015 1077514271 32216735744 m131 g131 b131 8 l131 w131 (by decide +kernel) (bc s77 (bc s126 (bc s127 (bc s130 ball_nil)))) (by decide +kernel)
def l132:List (ℕ × ℕ):=[(20401173715,7),(20406153235,7),(20406154432,7)]
def g132:=0x20820
def b132:=0x20820
def m132:=pairWord 56
def w132:List W:=mkIw 20406154451 1074335891 l132
lemma s132:SubR 20406154451 7 :=
  eSub 20406154451 1074335891 19331818560 m132 g132 b132 7 l132 w132 (by decide +kernel) (bc s90 (bc s91 (bc s63 ball_nil))) (by decide +kernel)
lemma s133:SubR 22554170709 7:=mvv 5 0x8120738d51381f s132
lemma s134:SubR 24696157655 7:=mvv 4 0x10328940f8a1 s129
def l135:List (ℕ × ℕ):=[(20406154451,8),(22554170709,8),(24696157655,8),(24702185495,8),(24702186944,8)]
def g135:=0x20820820
def b135:=0x20820820
def m135:=pairWord 99
def w135:List W:=mkIw 24702186967 1075384727 l135
lemma s135:SubR 24702186967 8 :=
  eSub 24702186967 1075384727 23626802240 m135 g135 b135 8 l135 w135 (by decide +kernel) (bc s132 (bc s133 (bc s134 (bc s130 (bc s65 ball_nil))))) (by decide +kernel)
lemma s136:SubR 3461965 6:=mvv 4 0x8120738d513 s1
def l137:List (ℕ × ℕ):=[(2929355,7),(3461965,7),(3994560,7)]
def g137:=0x20820
def b137:=0x20820
def m137:=pairWord 55
def w137:List W:=mkIw 3994575 3707279 l137
abbrev f137:=fnN true 3994575 3707279 287296 m137 g137
abbrev r137:=rsN m137 g137 b137 7 w137
lemma c137:chkN 3994575 3707279 287296 m137 g137 b137 7 l137 w137 = true:=by decide +kernel
def q119:=checked r137 (f137 7)
lemma s137:SubR 3994575 7:=pSub c137 (bc s1 (bc s136 (bc s7 ball_nil))) q119
lemma s138:SubR 7989150 7:=mvv 4 0x10028640c592 s137
lemma s139:SubR 30072227612 7:=mvv 5 0x8120738d51381f s22
def l140:List (ℕ × ℕ):=[(7989150,8),(27924211354,8),(30072227612,8),(32220243840,8)]
def g140:=0x820820
def b140:=0x820820
def m140:=pairWord 99
def w140:List W:=mkIw 32220243870 3768734 l140
lemma s140:SubR 32220243870 8 :=
  eSub 32220243870 3768734 32216475136 m140 g140 b140 8 l140 w140 (by decide +kernel) (bc s138 (bc s22 (bc s139 (bc s34 ball_nil)))) (by decide +kernel)
def l141:List (ℕ × ℕ):=[(33294251968,10),(28998219483,10),(31146235741,10),(33294250015,9),(24702186967,9),(32220243870,9),(16106189775,8),(24696157655,8),(3994575,8),(11814044363,7)]
def g141:=0x820820820820820
def b141:=0x8e28a2861860820
def m141:=pairWord 154
def w141:List W:=mkIw 33294251999 1077514655 l141
abbrev f141:=fnN true 33294251999 1077514655 32216737344 m141 g141
abbrev r141:=rsN m141 g141 b141 10 w141
lemma c141:chkN 33294251999 1077514655 32216737344 m141 g141 b141 10 l141 w141 = true:=by decide +kernel
def q120:=checked r141 (f141 10)
lemma s141:SubR 33294251999 10:=pSub c141 (bc s78 (bc s92 (bc s125 (bc s131 (bc s135 (bc s140 (bc s129 (bc s134 (bc s137 (bc s87 ball_nil)))))))))) q120
lemma s142:SubR 63366479611 10:=mvv 5 0x1422c844e5d48e0 s141
lemma s143:SubR 46171077355 7:=mvv 4 0x1422c844e8e0 s129
lemma s144:SubR 721599211 7:=mvv 14 0x401420c23463072c83893c84496126536d47554d2 s137
lemma s145:SubR 45801974442 7:=mvv 18 0x1010c11434073492ca3ca2892474496536d575659355389f85f8e1 s22
lemma s146:SubR 44023585385 6:=mvv 4 0x1412c744d8df s42
lemma s147:SubR 11995710155 6:=mvv 3 0x60c64d6cf s42
lemma s148:SubR 587348195 6:=mvv 11 0x401433463072c93c94496126537554d2 s1
lemma s149:SubR 704817834 6:=mvv 13 0x1400400c12c63073493c64472462476526d3755 s1
lemma s150:SubR 38168168675 6:=mvv 16 0x401433463072c93c96076467497927d38d54c74865491c6 s1
def l151:List (ℕ × ℕ):=[(46892497600,9),(46171077355,8),(721599211,8),(45801974442,8),(11811205835,7),(44023585385,7),(11995710155,7),(587348195,7),(704817834,7),(38168168675,7)]
def g151:=0x820820820820820
def b151:=0x8a28a28a2861860
def m151:=pairWord 96
def w151:List W:=mkIw 46892497643 1761646763 l151
abbrev f151:=fnN true 46892497643 1761646763 45130850880 m151 g151
abbrev r151:=rsN m151 g151 b151 9 w151
lemma c151:chkN 46892497643 1761646763 45130850880 m151 g151 b151 9 l151 w151 = true:=by decide +kernel
def q121:=checked (T r151 4) (f151 9)
def q122:=checked (D r151 4) (f151 9)
lemma q123: Q r151 (f151 9):=qa 4 q121 q122
lemma s151:SubR 46892497643 9:=pSub c151 (bc s54 (bc s143 (bc s144 (bc s145 (bc s42 (bc s146 (bc s147 (bc s148 (bc s149 (bc s150 ball_nil)))))))))) q123
lemma s152:SubR 55630049331 9:=mvv 12 0x1034064874c958b5cf3c61c62472c971b8a1 s151
def m153:=pairWord 8
def w153:List W:=mkIw3326 41610 32906 []
abbrev f153:=fnN true 41610 32906 8704 m153 0
abbrev r153:=rsN m153 0 0 4 w153
lemma c153:chkN3326 41610 32906 8704 m153 0 0 4 [] w153 = true:=by decide +kernel
def q124:=checked r153 (f153 4)
lemma s153:Rb3326 41610 4:=pSubb3326 c153 ball_nil q124
def l154:List (ℕ × ℕ):=[(41610,5)]
def g154:=0x20
def b154:=0x21
def m154:=pairWord 32
def w154:List W:=mkIw3326 2929355 2658443 l154
lemma s154:Rb3326 2929355 6 :=
  eSubb3326 2929355 2658443 270912 m154 g154 b154 6 l154 w154 (by decide +kernel) (bc s153 ball_nil) (by decide +kernel)
lemma s155:Rb3326 6923930 6:=mvv 4 0x10028640c592 s154
def l156:List (ℕ × ℕ):=[(2929355,7),(6923930,7)]
def g156:=0x820
def b156:=0x820
def m156:=pairWord 60
def w156:List W:=mkIw3326 7190235 2723995 l156
lemma s156:Rb3326 7190235 7 :=
  eSubb3326 7190235 2723995 4466240 m156 g156 b156 7 l156 w156 (by decide +kernel) (bc s154 (bc s155 ball_nil)) (by decide +kernel)
lemma s157:Rb3326 46182346795 7:=mvv 15 0x401444465c77897ca4cc48d54f8505868c6407247286 s156
lemma s158:Rb3326 11814088715 6:=mvv 8 0x407867c78494cc48d54f1c6 s154
lemma s159:Rb3326 44034330665 6:=mvv 14 0x401404465c77894cc84d54f4863468cc307247246 s154
lemma s160:Rb3326 11998593035 6:=mvv 14 0x406066476c978c7cd84f48d4cc54f4c64875491c6 s154
def m161:=pairWord 32
def w161:List W:=mkIw3326 587348195 553654435 []
abbrev f161:=fnN true 587348195 553654435 33693760 m161 0
abbrev r161:=rsN m161 0 0 6 w161
lemma c161:chkN3326 587348195 553654435 33693760 m161 0 0 6 [] w161 = true:=by decide +kernel
def q125:=checked r161 (f161 6)
lemma s161:Rb3326 587348195 6:=pSubb3326 c161 ball_nil q125
lemma s162:Rb3326 732868608 6:=mvv 13 0x3c04814c55465c76cb3070406511803056052c5 s161
def l163:List (ℕ × ℕ):=[(46182346795,8),(11814088715,7),(44034330665,7),(11998593035,7),(732868608,7)]
def g163:=0x20820820
def b163:=0x228a28a1
def m163:=pairWord 91
def w163:List W:=mkIw3326 46903767083 1772654635 l163
abbrev f163:=fnN true 46903767083 1772654635 45131112448 m163 g163
abbrev ex163:=expand_refute true 46903767083 1772654635 45131112448 m163 g163
abbrev r163:=rsN m163 g163 b163 9 w163
lemma c163:chkN3326 46903767083 1772654635 45131112448 m163 g163 b163 9 l163 w163 = true:=by decide +kernel
def z163w0:W:=⟨0xaeb000,0x7ffffffff0000000,0x70e1c3870e1c3870e1c387,0x78f1e3c780000000,0x70e1c3f8f1e3c780e1c387,0x0,0x0,0x0⟩
def z163w1:W:=⟨0xac0000,0x7ffffc0000000000,pw1,0x7bf7ec0000000000,pw29,0x0,0x0,0x0⟩
def z163w2:W:=⟨0x2b000000,0xfffff8000000000000000,pw24,0xefdfb8000000000000000,0x8efdfb8810204081020408,0x1041,0x0,0x1041⟩
def z163w3:W:=⟨0xac0000000,0x7f000000000000000000000,0x70e1c3870e1c3870e1c3870,0xf000000000000000000000,pw25,0x1000000,0x0,0x1000000⟩
def z163w4:W:=⟨0x41041001,0x7f0003f80000007f000007f,pw1,0x7b0003d80000007b000007b,0x7b0813d84081027b081027b,0x0,0x0,0x0⟩
def z163w5:W:=⟨0x82082002,0x1fc0000003f80,0x193264c993264c993264c99,0x1980000003300,0x193264c993398c993267319,0x1000,0x0,0x1000⟩
def z163w6:W:=⟨0x820820020,0xfe0007f0000000fe00000,0x42850a142850a142850a142,0x7a0003d00000007a00000,0x427b0a13d850a1427b0a142,0x40040,0x0,0x40040⟩
def z163w7:W:=⟨0xac002b000,0x7f00000000003fff0000000,0x73e7cf9f3e7cf9f3e7cf9f3,0xc0000000000060c0000000,0xce7cf9f3e7cc60ce7cf9f3,0x0,0x0,0x0⟩
def z163w8:W:=⟨0x4106b001,0x7f0003f800003fff000007f,0x70e1c3870e1c3870e1c387,0x780003c000003c780000078,0x780e1fc070e1fc780e1c3f8,0x0,0x0,0x0⟩
def z163w9:W:=⟨0x2bac0000,0xffffffffffc0000000000,0xc183060c183060c183060c,0xe7cf9f3e7cc0000000000,0xce7cf9f3e7cc60c183060c,0x0,0x0,0x0⟩
def z163w10:W:=⟨0x2b000,0x3fff0000000,0x3060c183060c183060c183,0x3e7c0000000,0x3060c183060fe7c060c183,0x40000,0x0,0x40000⟩
def z163w11:W:=⟨0xac0ac0000,0x7f000007ffffc0000000000,pw30,0xb000000b162c0000000000,0xbe9d3a0b162fa74e9d3a74,0x0,0x0,0x0⟩
def z163w12:W:=⟨0x40000,0x0,pw1,0x0,pw1,0x0,0x0,0x0⟩
def z163w13:W:=⟨0x41ac1001,0x7f0003ffffffc07f000007f,pw1,0x7b0003dfbf7ec07b000007b,0x7b0813dfbf7ec27b081027b,0x0,0x0,0x0⟩
def z163w14:W:=⟨0x82ac2002,0x7ffffc0000003f80,pw26,0x62c5880000003100,0x1d3a74ee2c588e9d3a7711d,0x0,0x0,0x0⟩
def z163w15:W:=⟨0x820ae0020,0xfe0007ffffc000fe00000,0x468d1a3468d1a3468d1a346,0x720003972e40007200000,0x46731a33972e6346731a346,0x0,0x0,0x0⟩
def z163w16:W:=⟨0xaeb000000,0x7ffffff8000000000000000,pw31,0x70e1c38000000000000000,0x70e1c3f8f1e3c78f1e3c78,0x0,0x0,0x0⟩
def z163w17:W:=⟨0x6b041001,0x7ffffff80000007f000007f,0xc183060c183060c183060c,0x73e7cf98000000730000073,0x73e7cf98c18306731830673,0x0,0x0,0x0⟩
def z163w18:W:=⟨0x82b820020,0xfffffff0000000fe00000,0x4a952a54a952a54a952a54a,0x6ad5ab500000006a00000,0x4a6ad5ab5952a54a6b2a54a,0x40,0x0,0x40⟩
def z163w19:W:=⟨0xac1041001,0x7f0003f80000007f000007f,pw30,0xb0000580000000b000000b,0xbe9d05f4e9d3a0be9d3a0b,0x0,0x0,0x0⟩
def z163w20:W:=⟨0xac2082002,0x7f000000001fc0000003f80,0x79f3e7cf9f3e7cf9f3e7cf9,0x6000000000180000000300,0x6f3e7cf9f21bcf9f3e4379,0x0,0x0,0x0⟩
def z163w21:W:=⟨0xae0820020,0x7ffe0007f0000000fe00000,0x72e5cb972e5cb972e5cb972,0xd1a0000d00000001a00000,0xd1bcb90de5cb9721bcb972,0x0,0x0,0x0⟩
def z163w22:W:=⟨0xc30c3003,0x7f0003f8001fc07f0003fff,pw26,0x62000310001880620003162,0x623a7711d3b88ee23a77162,0x0,0x0,0x0⟩
def z163w23:W:=⟨0x861861021,0x7ffe03fff000007ffe0007f,0x468d1a3468d1a3468d1a346,0x397201cb900000397200039,0x397319cb98d1a339731a339,0x0,0x0,0x0⟩
def z163w24:W:=⟨0xaeb02b02b,0x7ffffff800003ffffffffff,0x7bf7efdfbf7efdfbf7efdfb,0x4081020000002040810204,pw29,0x0,0x0,0x0⟩
def z163w25:W:=⟨0x2baeb02b,0xfffffffffffffffffffff,0xf1e3c78f1e3c78f1e3c78f,0xe1c3870e1c3870e1c3870,pw25,0x0,0x1000000,0x1000000⟩
def z163w26:W:=⟨0xaaaaaa02a,0xfffc07ffffff80fffff80,0x7bf7efdfbf7efdfbf7efdfb,0x81000408102000810200,0x7b0813d84081027b081027b,0x0,0x0,0x0⟩
def zpalq127:List (List W):=[[z163w0,z163w1,z163w2,z163w3,z163w4,z163w5,z163w6,z163w7,z163w8,z163w9,z163w10,z163w11,z163w12,z163w13,z163w14,z163w15],[z163w16,z163w17,z163w18,z163w19,z163w20,z163w21,z163w22,z163w23,z163w24,z163w25,z163w26]]
def q127: List St:=[frontierState zpalq127 5 0x430410400015d60017 0x18a418820,frontierState zpalq127 5 0x410410415800560017 0x18a410467,frontierState zpalq127 5 0x430410400820d60036 0xc518828,frontierState zpalq127 5 0x430410400820d60037 0x18a310488,frontierState zpalq127 5 0x430410400575800017 0x18a41a829,frontierState zpalq127 5 0x430410415815800017 0x18a41282b,frontierState zpalq127 5 0x410410415815800017 0x18a41286b,frontierState zpalq127 5 0x430410400000800017 0x18a31288c,frontierState zpalq127 5 0x430410400000800018 0x314625102c,frontierState zpalq127 5 0x430410400835820038 0x314625102d,frontierState zpalq127 5 0x430410401055840056 0xc41894e,frontierState zpalq127 5 0x430410401055840057 0x18831282e,frontierState zpalq127 5 0x430410410415c00416 0xa41894f,frontierState zpalq127 5 0x430410410415c00417 0x14831282f,frontierState zpalq127 5 0x410410415d60000017 0x18a40a870,frontierState zpalq127 5 0x430410400d60820036 0xc518551,frontierState zpalq127 5 0x430410400d60820037 0x18a30a891,frontierState zpalq127 5 0x430410410570400416 0xa418552,frontierState zpalq127 5 0x430410415820820037 0x18a20a893,frontierState zpalq127 5 0x410410415820820038 0x3144151073,frontierState zpalq127 5 0x410410415841040057 0x18820a874,frontierState zpalq127 5 0x410410415c10400417 0x14820a875,frontierState zpalq127 5 0x430410401861860077 0x18620a896,frontierState zpalq127 5 0x430410410c30c20437 0x14620a897,frontierState zpalq127 5 0x430410415d60560577 0x18a418958,frontierState zpalq127 5 0x410410400575d60577 0x18a410559,frontierState zpalq127 5 0x430410415555540557 0x18a31055a,frontierState zpalq127 5 0x430410415555540558 0x314620a89a]
lemma eqq127: q127 = E r163 true 46903767083 m163 g163 8:=by decide +kernel
def q128:=checked (T q127 2) (f163 8)
def q129:=checked (S q127 2 1) (f163 8)
def q130:=checked (S q127 3 4) (f163 8)
def q131:=checked (S q127 7 3) (f163 8)
def q132:=checked (S q127 10 5) (f163 8)
def q133:=checked (S q127 15 1) (f163 8)
def q134:=checked (S q127 16 5) (f163 8)
def q135:=checked (D q127 21) (f163 8)
lemma q136: Q q127 (f163 8):=qa 2 q128 (qb 2 1 q129 (qb 3 4 q130 (qb 7 3 q131 (qb 10 5 q132 (qb 15 1 q133 (qb 16 5 q134 q135))))))
lemma q126: Q r163 (f163 9):=ex163 6 r163 (by decide +kernel) (rootChecked eqq127 q136)
lemma s163:Rb3326 46903767083 9:=pSubb3326 c163 (bc s157 (bc s158 (bc s159 (bc s160 (bc s162 ball_nil))))) q126
lemma hit164x163:validCut true (TARGET_FULL &&& 64356331579) 64356331579 ⟨46903767083,9,A3326⟩:=⟨by decide,by decide,by decide,s163⟩
def advice164:List SupportCut:=[⟨46903767083,9,A3326⟩]
lemma advice164OK:∀ c ∈ advice164, validCut true (TARGET_FULL &&& 64356331579) 64356331579 c:=(bc hit164x163 ball_nil)
def sel164 (x:ℕ):=0
def l164:List (ℕ × ℕ):=[(55630049331,10),(64356331520,10)]
def g164:=0x820
def b164:=0x820
def m164:=pairWord 144
def w164:List W:=mkIw 64356331579 2041155643 l164
abbrev f164:=fnN true 64356331579 2041155643 62315175936 m164 g164
abbrev r164:=(rsN m164 g164 b164 10 w164).filter (fun s => !(hitAt 10 s.ws advice164 sel164))
lemma c164:chkN 64356331579 2041155643 62315175936 m164 g164 b164 10 l164 w164 = true:=by decide +kernel
def q137:=checked r164 (f164 10)
lemma s164:SubR 64356331579 10:=supportBound true hCELL c164 (bc s152 (bc s99 ball_nil)) advice164 sel164 advice164OK q137
lemma s165:SubR 61218463353 9:=mvv 5 0x1412c744d5d38df s92
lemma s166:SubR 29451093723 9:=mvv 4 0x60c64d6cf710 s92
lemma s167:SubR 55616683251 9:=mvv 5 0x10328940f71b8a1 s151
lemma s168:SubR 11998593739 8:=mvv 3 0x60c64d6cf s89
lemma s169:SubR 44034165353 6:=mvv 12 0x401407c62c784978748c54d5cf34c3cc8c6 s42
lemma s170:SubR 187433675 6:=mvv 3 0x60c64d6cf s1
lemma s171:SubR 38177341475 6:=mvv 16 0x401435c660764974c78d7cf48d4cc8d53c64c7489547247 s1
def l172:List (ℕ × ℕ):=[(46903593664,9),(11998593739,9),(44034165353,7),(187433675,7),(38168168675,7),(38177341475,7)]
def g172:=0x820820820
def b172:=0x8a28a2820
def m172:=pairWord 91
def w172:List W:=mkIw 46903593707 1772619947 l172
abbrev f172:=fnN true 46903593707 1772619947 45130973760 m172 g172
abbrev ex172:=expand_refute true 46903593707 1772619947 45130973760 m172 g172
abbrev r172:=rsN m172 g172 b172 9 w172
lemma c172:chkN 46903593707 1772619947 45130973760 m172 g172 b172 9 l172 w172 = true:=by decide +kernel
def z172w0:W:=⟨0xac0000ac0,0x7f00000000003fff0000000,0x73e7cf9f3e7cf9f3e7cf9f3,0xc0000000000060c0000000,0xce7cf9f3e7cc60ce7cf9f3,0x0,0x0,0x0⟩
def z172w1:W:=⟨0xac0000000,0x7f000000000000000000000,0x70e1c3870e1c3870e1c3870,0xf000000000000000000000,pw25,0x40000,0x0,0x40000⟩
def z172w2:W:=⟨0xac0000,0x7ffffc0000000000,pw1,0x7bf7ec0000000000,pw29,0x1000000,0x0,0x1000000⟩
def z172w3:W:=⟨0x2b000000,0xfffff8000000000000000,pw24,0xefdfb8000000000000000,0x8efdfb8810204081020408,0x1000,0x0,0x1000⟩
def z172w4:W:=⟨0x41040041,0x7f0003f800000000000007f,0x50a142850a142850a14285,0x7a0003d000000000000007a,0x7a0a17d050a142850a142fa,0x0,0x0,0x0⟩
def z172w5:W:=⟨0x82080082,0x1fc07f0003f80,0x183060c183060c183060c18,0x19c0670003380,0x183060c18319cc673063398,0x1000,0x0,0x1000⟩
def z172w6:W:=⟨0x208200208,0x1fc000fe0000001fc000,0x22448912244891224489122,0x174000ba000000174000,0x224575122ba891224575122,0x41000000,0x0,0x41000000⟩
def z172w7:W:=⟨0x82080ac2,0x1fffff0003f80,0x1b366cd9b366cd9b366cd9b,0x1932640003200,0x1b366cd9b3793264366f21b,0x0,0x0,0x0⟩
def z172w8:W:=⟨0xac0ac0000,0x7f000007ffffc0000000000,pw30,0xb000000b162c0000000000,0xbe9d3a0b162fa74e9d3a74,0x0,0x0,0x0⟩
def z172w9:W:=⟨0xac0,0x3fff0000000,0x3060c183060c183060c183,0x3e7c0000000,0x3060c183060fe7c060c183,0x40000000,0x0,0x40000000⟩
def z172w10:W:=⟨0x82ac0082,0x7ffffc07f0003f80,0x1c3870e1c3870e1c3870e1c,0x63c78c0630003180,0x1c3870e63c78ce63387319c,0x0,0x0,0x0⟩
def z172w11:W:=⟨0x208ac0208,0x1fc07ffffc00001fc000,0x264c993264c993264c99326,0x164059b3640000164000,0x264d65359b3653264d65326,0x1000000,0x0,0x1000000⟩
def z172w12:W:=⟨0xaeb000000,0x7ffffff8000000000000000,pw31,0x70e1c38000000000000000,0x70e1c3f8f1e3c78f1e3c78,0x0,0x0,0x0⟩
def z172w13:W:=⟨0x6b040041,0x7ffffff800000000000007f,0xd1a3468d1a3468d1a3468d,0x72e5cb90000000000000072,0x72e5cb90d1a3468d1a346f2,0x0,0x0,0x0⟩
def z172w14:W:=⟨0x2000000,0x0,pw24,0x0,pw24,0x1000,0x0,0x1000⟩
def z172w15:W:=⟨0x22b200208,0xfffff80fe0000001fc000,0x2a54a952a54a952a54a952a,0xab56a80aa000000154000,0x2aab56aaaaaa952a555552a,0x0,0x0,0x0⟩
def z172w16:W:=⟨0xac1040041,0x7f0003f800000000000007f,0x75ebd7af5ebd7af5ebd7af5,0xa00005000000000000000a,0xaebd4575ebd7af5ebd7a8a,0x0,0x0,0x0⟩
def z172w17:W:=⟨0xac2080082,0x7f000000001fc07f0003f80,pw31,0x70000000001c0070000380,0x7f1e3c78f01fc07f1e03f8,0x0,0x0,0x0⟩
def z172w18:W:=⟨0xac8200208,0x7f01fc000fe0000001fc000,0x72e5cb972e5cb972e5cb972,0xd00340001a000000034000,0xde4379721bcb972e437972,0x0,0x0,0x0⟩
def z172w19:W:=⟨0xc30c00c3,0x7f0003f8001fc07f0003fff,pw26,0x62000310001880620003162,0x623a7711d3b88ee23a77162,0x0,0x0,0x0⟩
def z172w20:W:=⟨0x249240249,0x7f01fff80fe0000001fc07f,0x274e9d3a74e9d3a74e9d3a7,0x580162c00b0000000160058,0x584f62c27b09d3a74f613d8,0x0,0x0,0x0⟩
def z172w21:W:=⟨0x2bac0aeb,0xfffffffffffffffffffff,0xf1e3c78f1e3c78f1e3c78f,0xe1c3870e1c3870e1c3870,pw25,0x0,0x40000,0x40000⟩
def z172w22:W:=⟨0xaaaa80aaa,0xfffc07fffffffffffff80,0x7af5ebd7af5ebd7af5ebd7a,0xa140050a142850a14280,0x7a0a17d050a142850a142fa,0x0,0x0,0x0⟩
def zpalq139:List (List W):=[[z172w0,z172w1,z172w2,z172w3,z172w4,z172w5,z172w6,z172w7,z172w8,z172w9,z172w10,z172w11,z172w12,z172w13,z172w14,z172w15],[z172w16,z172w17,z172w18,z172w19,z172w20,z172w21,z172w22]]
def q139: List St:=[frontierState zpalq139 5 0x10410410415800015817 0x18a418820,frontierState zpalq139 5 0x10410c10401041015856 0xc408c47,frontierState zpalq139 5 0x10410410415815800017 0x18a41a428,frontierState zpalq139 5 0x10410c10401055801056 0xc408d2a,frontierState zpalq139 5 0x10410c10404115804116 0xa408d2b,frontierState zpalq139 5 0x10410410415d60000017 0x18a41242c,frontierState zpalq139 5 0x10410c10400d60800836 0xc50892d,frontierState zpalq139 5 0x10410c10400d60800837 0x18a11248d,frontierState zpalq139 5 0x10410c10400040000016 0xc40892e,frontierState zpalq139 5 0x10410c10404564004116 0xa40892f,frontierState zpalq139 5 0x10410c10415820800837 0x18a312490,frontierState zpalq139 5 0x10410410415820800838 0x3146249030,frontierState zpalq139 5 0x10410410415841001057 0x188312431,frontierState zpalq139 5 0x10410410415904004117 0x148312432,frontierState zpalq139 5 0x10410c10401861801877 0x182312493,frontierState zpalq139 5 0x10410c10404924804937 0x142312494,frontierState zpalq139 5 0x10410410400575815d77 0x18a418935,frontierState zpalq139 5 0x10410c10415555015557 0x18a118936,frontierState zpalq139 5 0x10410c10415555015558 0x3142312496]
lemma eqq139: q139 = E r172 true 46903593707 m172 g172 8:=by decide +kernel
def q140:=checked (T q139 4) (f172 8)
def q141:=checked (S q139 4 3) (f172 8)
def q142:=checked (S q139 7 1) (f172 8)
def q143:=checked (S q139 8 1) (f172 8)
def q144:=checked (D q139 9) (f172 8)
lemma q145: Q q139 (f172 8):=qa 4 q140 (qb 4 3 q141 (qb 7 1 q142 (qb 8 1 q143 q144)))
lemma q138: Q r172 (f172 9):=ex172 6 r172 (by decide +kernel) (rootChecked eqq139 q145)
lemma s172:SubR 46903593707 9:=pSub c172 (bc s84 (bc s168 (bc s169 (bc s170 (bc s150 (bc s171 ball_nil)))))) q138
lemma s173:SubR 44034333289 8:=mvv 5 0x1412c744d5d38df s89
lemma s174:SubR 54774414579 8:=mvv 5 0x1422c844e5d48e0 s135
lemma s175:SubR 187478731 7:=mvv 16 0x2c07415c360720048920130764d4cf6cf50350c50868d50f s102
lemma s176:SubR 221565773 7:=mvv 13 0x2c07425c31c06084891c230764e4cf3c36d43cc s102
lemma s177:SubR 255591375 7:=mvv 4 0x60c64d68e6cf s137
def l178:List (ℕ × ℕ):=[(187478731,8),(221565773,8),(3994575,8),(255591375,8),(255652800,8)]
def g178:=0x20820820
def b178:=0x20820820
def m178:=pairWord 91
def w178:List W:=mkIw 255652815 154702223 l178
lemma s178:SubR 255652815 8 :=
  eSub 255652815 154702223 100950592 m178 g178 b178 8 l178 w178 (by decide +kernel) (bc s175 (bc s176 (bc s137 (bc s177 (bc s59 ball_nil))))) (by decide +kernel)
lemma s179:SubR 869219571 8:=mvv 19 0x401021433463072882c93883c94084496526135945d56946d5714755 s178
lemma s180:SubR 62292471482 8:=mvv 5 0x1422c844e5d48e0 s140
lemma s181:SubR 55616474355 7:=mvv 14 0x1434864c758a54b3063473ca40b60c64d71074f8e1 s126
lemma s182:SubR 11451115 7:=mvv 4 0x1422c844e5d4 s137
lemma s183:SubR 28360312474 7:=mvv 3 0x64d6cf710 s22
lemma s184:SubR 52613553265 6:=mvv 12 0x1011430c12872c924740d44f3cd89f8e185f s42
lemma s185:SubR 52626395185 6:=mvv 15 0x1011430c140644748958d5cf3c634724624789f8e185f s42
lemma s186:SubR 20724842515 6:=mvv 8 0x1034864c758960c64d70f8a1 s42
lemma s187:SubR 14913080 6:=mvv 8 0x1001412862c740c44d5925d3 s1
lemma s188:SubR 839068850 6:=mvv 13 0x1000401432863072c93463c9407449652713755 s1
lemma s189:SubR 443025050 6:=mvv 7 0x10028658c64d6cf71248c s1
lemma s190:SubR 596520995 6:=mvv 14 0x401434465c760930734664f34948d4cc7554cf4d2 s1
lemma s191:SubR 852172850 6:=mvv 16 0x1000401434064475895cc34664f3473497124cc7554cf4d2 s1
lemma s192:SubR 44034330665 6:=mvv 14 0x401404465c77894cc84d54f4863468cc307247246 s1
def m193:=pairWord 8
def w193:List W:=mkIw1790 20805 4357 []
abbrev f193:=fnN true 20805 4357 16448 m193 0
abbrev r193:=rsN m193 0 0 4 w193
lemma c193:chkN1790 20805 4357 16448 m193 0 0 4 [] w193 = true:=by decide +kernel
def q146:=checked r193 (f193 4)
lemma s193:Rb1790 20805 4:=pSubb1790 c193 ball_nil q146
lemma s194:Rb1790 5368709445 4:=mvv 2 0x78c80e s193
def l195:List (ℕ × ℕ):=[(5368709445,5)]
def g195:=0x20
def b195:=0x20
def m195:=pairWord 20
def w195:List W:=mkIw1790 13958644557 1073742093 l195
lemma s195:Rb1790 13958644557 5 :=
  eSubb1790 13958644557 1073742093 12884902464 m195 g195 b195 5 l195 w195 (by decide +kernel) (bc s194 ball_nil) (by decide +kernel)
lemma s196:Rb1790 83886405 4:=mvv 2 0x60c68e s193
def l197:List (ℕ × ℕ):=[(20805,5),(83886405,5)]
def g197:=0x820
def b197:=0x820
def m197:=pairWord 15
def w197:List W:=mkIw1790 83906885 16781573 l197
lemma s197:Rb1790 83906885 5 :=
  eSubb1790 83906885 16781573 67125312 m197 g197 b197 5 l197 w197 (by decide +kernel) (bc s193 (bc s196 ball_nil)) (by decide +kernel)
lemma s198:Rb1790 5368729925 5:=mvv 2 0x79881a s197
lemma s199:Rb1790 49932 4:=mvv 3 0xc02463cc s193
def l200:List (ℕ × ℕ):=[(49932,5)]
def g200:=0x20
def b200:=0x20
def m200:=pairWord 16
def w200:List W:=mkIw1790 12884951820 33036 l200
lemma s200:Rb1790 12884951820 5 :=
  eSubb1790 12884951820 33036 12884918784 m200 g200 b200 5 l200 w200 (by decide +kernel) (bc s199 ball_nil) (by decide +kernel)
def l201:List (ℕ × ℕ):=[(13958644557,6),(5368729925,6),(12884951820,6),(20805,5),(49932,5),(5368709445,5)]
def g201:=0x820820820
def b201:=0x8e38e28a2
def m201:=pairWord 35
def w201:List W:=mkIw1790 13958697805 1073778957 l201
abbrev f201:=fnN true 13958697805 1073778957 12884918848 m201 g201
abbrev ex201:=expand_refute true 13958697805 1073778957 12884918848 m201 g201
abbrev r201:=rsN m201 g201 b201 8 w201
lemma c201:chkN1790 13958697805 1073778957 12884918848 m201 g201 b201 8 l201 w201 = true:=by decide +kernel
def z201w0:W:=⟨0xd340,0x3fff8000,0x1ce739ce7,0x318c0000,0x1f18c1ce7,0x0,0x0,0x0⟩
def z201w1:W:=⟨0x340,0xf8000,0xc6318c63,0xe0000,0xc63e0c63,0x0,0x0,0x0⟩
def z201w2:W:=⟨0x340000000,0x7c0000000,0x6318c6318,0x1c0000000,0x1f18c6318,0x1040000,0x0,0x1040000⟩
def z201w3:W:=⟨0x40001041,0x7c1f0001f,0x42108421,0x781e0001e,0x783e0843e,0x1001000,0x0,0x1001000⟩
def z201w4:W:=⟨0x200008208,0x3e007c00,0x4a5294a52,0x1a003400,0x49b293652,0x40040040,0x0,0x40040040⟩
def z201w5:W:=⟨0xd000,0x3ff00000,0x108421084,0x37b00000,0x137b21084,0x40000001,0x0,0x40000001⟩
def z201w6:W:=⟨0x340000340,0x7c00f8000,0x6f7bdef7b,0x100020000,0x137b26f7b,0x0,0x0,0x0⟩
def z201w7:W:=⟨0x40001341,0x7c1ff801f,0xc6318c63,0x701ce001c,0x707ce0c7c,0x0,0x0,0x0⟩
def z201w8:W:=⟨0x200008348,0x3e0ffc00,0x4e739ce73,0x18063000,0x4d9363273,0x0,0x0,0x0⟩
def z201w9:W:=⟨0x34000d000,0x7fff00000,0x739ce739c,0xc6300000,0xc63e739c,0x0,0x0,0x0⟩
def z201w10:W:=⟨0x4000d041,0x7fff0001f,0x14a5294a5,0x6b5a0001a,0x6b5a294ba,0x0,0x0,0x0⟩
def z201w11:W:=⟨0x20000d208,0x3ff07c00,0x5ad6b5ad6,0x12902400,0x5929b26d6,0x40000000,0x0,0x40000000⟩
def z201w12:W:=⟨0x340001041,0x7c1f0001f,0x6739ce739,0x180600006,0x1b26ce726,0x1000000,0x0,0x1000000⟩
def z201w13:W:=⟨0x340008208,0x7fe007c00,0x6b5ad6b5a,0x14a001400,0x14bad175a,0x40000,0x0,0x40000⟩
def z201w14:W:=⟨0x240009249,0x7fff07c1f,0x4e739ce73,0x318c0300c,0x318c9b26c,0x0,0x0,0x0⟩
def z201w15:W:=⟨0x34000d00d,0x7fff07fff,0x739ce739c,0xc6300c63,0xc63e0c63,0x0,0x0,0x0⟩
def z201w16:W:=⟨0x34000034d,0x7c00fffff,0x6f7bdef7b,0x100021084,0x137b21084,0x0,0x40000001,0x40000001⟩
def z201w17:W:=⟨0xd34d,0x3fffffff,0x1ce739ce7,0x318c6318,0x1f18c6318,0x0,0x1040000,0x1040000⟩
def z201w18:W:=⟨0x30000c30c,0x3e0fffe0,0x7bdef7bde,0x2008420,0x783e0843e,0x0,0x1001000,0x1001000⟩
def z201w19:W:=⟨0x140005145,0x7c1ff83ff,0x35ad6b5ad,0x481290252,0x49b293652,0x0,0x40040040,0x40040040⟩
def zpalq148:List (List W):=[[z201w0,z201w1,z201w2,z201w3,z201w4,z201w5,z201w6,z201w7,z201w8,z201w9,z201w10,z201w11,z201w12,z201w13,z201w14,z201w15],[z201w16,z201w17,z201w18,z201w19]]
def q148: List St:=[frontierState zpalq148 5 0x10c30c30c200001a6815 0x418820,frontierState zpalq148 5 0x10430c30c000001a6815 0x4188a0,frontierState zpalq148 5 0x10430c30c000001a6816 0x8311420,frontierState zpalq148 5 0x10c30c30c26800006815 0x419426,frontierState zpalq148 5 0x10c10430c26800006815 0x419446,frontierState zpalq148 5 0x10c10430c26800006816 0x8328826,frontierState zpalq148 5 0x10c10c10c20800026836 0x8228c27,frontierState zpalq148 5 0x10430430424000106916 0x6229028,frontierState zpalq148 5 0x10430c30c068001a0015 0x4184a9,frontierState zpalq148 5 0x10c10430c268001a0015 0x418449,frontierState zpalq148 5 0x10410430c068001a0016 0x83088a9,frontierState zpalq148 5 0x10c10c10c208001a0835 0x41046a,frontierState zpalq148 5 0x10410c10c008001a0836 0x8208caa,frontierState zpalq148 5 0x104304304240001a4115 0x31048b,frontierState zpalq148 5 0x10c10c10c26800020835 0x42846c,frontierState zpalq148 5 0x10c10430c26800104115 0x32844d,frontierState zpalq148 5 0x10c10c10c24800124935 0x22846e,frontierState zpalq148 5 0x10430430424800124935 0x22848e,frontierState zpalq148 5 0x10410410424800124936 0x450906e,frontierState zpalq148 5 0x10c30c30c268001a01b5 0x4188af,frontierState zpalq148 5 0x10c30c30c268001a01b6 0x831142f,frontierState zpalq148 5 0x10430c30c068000069b5 0x418830,frontierState zpalq148 5 0x10c10430c200001a69b5 0x419431,frontierState zpalq148 5 0x10c10c10c26000186195 0x411432,frontierState zpalq148 5 0x104304304228000a28b5 0x311433]
lemma eqq148: q148 = E r201 true 13958697805 m201 g201 7:=by decide +kernel
def q149:=checked (T q148 11) (f201 7)
def q150:=checked (S q148 11 6) (f201 7)
def q151:=checked (D q148 17) (f201 7)
lemma q152: Q q148 (f201 7):=qa 11 q149 (qb 11 6 q150 q151)
lemma q147: Q r201 (f201 8):=ex201 5 r201 (by decide +kernel) (rootChecked eqq148 q152)
lemma s201:Rb1790 13958697805 8:=pSubb1790 c201 (bc s195 (bc s198 (bc s200 (bc s193 (bc s199 (bc s194 ball_nil)))))) q147
lemma s202:Rb1790 44023585385 8:=mvv 4 0x1422c844e8e0 s201
lemma s203:Rb1790 83220 4:=mvv 3 0x10028640c s193
lemma s193to3326:Rb3326 20805 4:=changeBank (a:=A1790) (b:=A3326) (by decide +kernel) s193
lemma s203to3326:Rb3326 83220 4:=changeBank (a:=A1790) (b:=A3326) (by decide +kernel) s203
def l204:List (ℕ × ℕ):=[(20805,5),(83220,5)]
def g204:=0x820
def b204:=0x820
def m204:=pairWord 18
def w204:List W:=mkIw3326 87381 69909 l204
lemma s204:Rb3326 87381 5 :=
  eSubb3326 87381 69909 17472 m204 g204 b204 5 l204 w204 (by decide +kernel) (bc s193to3326 (bc s203to3326 ball_nil)) (by decide +kernel)
lemma s205:Rb3326 174762 5:=mvv 12 0x400c21441c63062483882ca40a3463c844a s204
lemma s206:Rb3326 166440 4:=mvv 3 0x1412c744d s153
lemma s207:Rb3326 167772810 4:=mvv 2 0x64d6cf s153
def l208:List (ℕ × ℕ):=[(174762,6),(41610,5),(166440,5),(167772810,5)]
def g208:=0x820820
def b208:=0x8a28a1
def m208:=pairWord 32
def w208:List W:=mkIw3326 704817834 671123626 l208
abbrev f208:=fnN true 704817834 671123626 33694208 m208 g208
abbrev r208:=rsN m208 g208 b208 7 w208
lemma c208:chkN3326 704817834 671123626 33694208 m208 g208 b208 7 l208 w208 = true:=by decide +kernel
def q153:=checked r208 (f208 7)
lemma s208:Rb3326 704817834 7:=pSubb3326 c208 (bc s205 (bc s153 (bc s206 (bc s207 ball_nil)))) q153
def l209:List (ℕ × ℕ):=[(704817834,8)]
def g209:=0x20
def b209:=0x20
def m209:=pairWord 56
def w209:List W:=mkIw3326 45801974442 671123626 l209
lemma s209:Rb3326 45801974442 8 :=
  eSubb3326 45801974442 671123626 45130850816 m209 g209 b209 8 l209 w209 (by decide +kernel) (bc s208 ball_nil) (by decide +kernel)
def l210:List (ℕ × ℕ):=[(45801974442,9)]
def g210:=0x20
def b210:=0x20
def m210:=pairWord 96
def w210:List W:=mkIw3326 46892497643 1761646763 l210
lemma s210:Rb3326 46892497643 9 :=
  eSubb3326 46892497643 1761646763 45130850880 m210 g210 b210 9 l210 w210 (by decide +kernel) (bc s209 ball_nil) (by decide +kernel)
def l211:List (ℕ × ℕ):=[(41610,5)]
def g211:=0x20
def b211:=0x20
def m211:=pairWord 16
def w211:List W:=mkIw3326 10737459850 32906 l211
lemma s211:Rb3326 10737459850 5 :=
  eSubb3326 10737459850 32906 10737426944 m211 g211 b211 5 l211 w211 (by decide +kernel) (bc s153 ball_nil) (by decide +kernel)
def l212:List (ℕ × ℕ):=[(10737459850,6)]
def g212:=0x20
def b212:=0x20
def m212:=pairWord 35
def w212:List W:=mkIw3326 11811205835 1073778827 l212
lemma s212:Rb3326 11811205835 6 :=
  eSubb3326 11811205835 1073778827 10737427008 m212 g212 b212 6 l212 w212 (by decide +kernel) (bc s211 ball_nil) (by decide +kernel)
lemma s213:Rb3326 11814044363 6:=mvv 8 0x407c678784948c4cd54f34c s212
def l214:List (ℕ × ℕ):=[(83220,5)]
def g214:=0x20
def b214:=0x20
def m214:=pairWord 16
def w214:List W:=mkIw3326 21474919700 65812 l214
lemma s214:Rb3326 21474919700 5 :=
  eSubb3326 21474919700 65812 21474853888 m214 g214 b214 5 l214 w214 (by decide +kernel) (bc s203to3326 ball_nil) (by decide +kernel)
lemma s215:Rb3326 9666036297 5:=mvv 14 0x1000800c288620680928948e55038a40879078e84e s214
def l216:List (ℕ × ℕ):=[(2929355,7),(11811205835,7),(11814044363,7),(11814088715,7),(10737459850,6),(9666036297,6)]
def g216:=0x820820820
def b216:=0x8a2861861
def m216:=pairWord 54
def w216:List W:=mkIw3326 11814089419 1076400267 l216
abbrev f216:=fnN true 11814089419 1076400267 10737689152 m216 g216
abbrev r216:=rsN m216 g216 b216 8 w216
lemma c216:chkN3326 11814089419 1076400267 10737689152 m216 g216 b216 8 l216 w216 = true:=by decide +kernel
def q154:=checked r216 (f216 8)
lemma s216:Rb3326 11814089419 8:=pSubb3326 c216 (bc s154 (bc s212 (bc s213 (bc s158 (bc s211 (bc s215 ball_nil)))))) q154
lemma s217:Rb3326 44034333289 8:=mvv 5 0x1412c744d5d38df s216
def l218:List (ℕ × ℕ):=[(11814089419,9),(44034333289,9)]
def g218:=0x820
def b218:=0x820
def m218:=pairWord 96
def w218:List W:=mkIw3326 46182349547 1084790955 l218
lemma s218:Rb3326 46182349547 9 :=
  eSubb3326 46182349547 1084790955 45097558592 m218 g218 b218 9 l218 w218 (by decide +kernel) (bc s216 (bc s217 ball_nil)) (by decide +kernel)
lemma s219:Rb3326 11998593739 8:=mvv 3 0x60c64d6cf s216
def l220:List (ℕ × ℕ):=[(11998593739,9)]
def g220:=0x20
def b220:=0x20
def m220:=pairWord 91
def w220:List W:=mkIw3326 46903593707 1772619947 l220
lemma s220:Rb3326 46903593707 9 :=
  eSubb3326 46903593707 1772619947 45130973760 m220 g220 b220 9 l220 w220 (by decide +kernel) (bc s219 ball_nil) (by decide +kernel)
lemma s221:Rb3326 44023585385 6:=mvv 4 0x1412c744d8df s212
lemma s222:Rb3326 11995710155 6:=mvv 3 0x60c64d6cf s212
def l223:List (ℕ × ℕ):=[(167772810,5)]
def g223:=0x20
def b223:=0x20
def m223:=pairWord 14
def w223:List W:=mkIw3326 704645802 671090858 l223
lemma s223:Rb3326 704645802 5 :=
  eSubb3326 704645802 671090858 33554944 m223 g223 b223 5 l223 w223 (by decide +kernel) (bc s207 ball_nil) (by decide +kernel)
lemma s224:Rb3326 10905191050 5:=mvv 2 0x64d6cf s211
def l225:List (ℕ × ℕ):=[(704645802,6),(10905191050,6)]
def g225:=0x820
def b225:=0x820
def m225:=pairWord 35
def w225:List W:=mkIw3326 45801802410 671090858 l225
lemma s225:Rb3326 45801802410 6 :=
  eSubb3326 45801802410 671090858 45130711552 m225 g225 b225 6 l225 w225 (by decide +kernel) (bc s223 (bc s224 ball_nil)) (by decide +kernel)
lemma s226:Rb3326 42949839400 5:=mvv 4 0x1412c744d8df s211
def l227:List (ℕ × ℕ):=[(46892497643,10),(46182349547,10),(46903593707,10),(46903767083,10),(45801974442,9),(11814089419,9),(44034333289,9),(11998593739,9),(704817834,8),(11811205835,7),(44023585385,7),(11995710155,7),(45801802410,7),(174762,6),(704645802,6),(10737459850,6),(42949839400,6)]
def g227:=0x20820820820820820820820820
def b227:=0x259659649249238a28a2861861
def m227:=pairWord 135
def w227:List W:=mkIw3326 46903769835 1772656811 l227
abbrev f227:=fnN true 46903769835 1772656811 45131113024 m227 g227
abbrev ex227:=expand_refute true 46903769835 1772656811 45131113024 m227 g227
abbrev r227:=rsN m227 g227 b227 11 w227
lemma c227:chkN3326 46903769835 1772656811 45131113024 m227 g227 b227 11 l227 w227 = true:=by decide +kernel
def q156: List St:=E r227 true 46903769835 m227 g227 10
def q157:=checked (T q156 3) (f227 10)
def q158:=checked (D q156 3) (f227 10)
lemma q159: Q q156 (f227 10):=qa 3 q157 q158
lemma q155: Q r227 (f227 11):=ex227 8 r227 (by decide +kernel) q159
lemma s227:Rb3326 46903769835 11:=pSubb3326 c227 (bc s210 (bc s218 (bc s220 (bc s163 (bc s209 (bc s216 (bc s217 (bc s219 (bc s208 (bc s212 (bc s221 (bc s222 (bc s225 (bc s205 (bc s223 (bc s211 (bc s226 ball_nil))))))))))))))))) q155
lemma hit228x202:validCut true (TARGET_FULL &&& 64356335355) 64356335355 ⟨44023585385,8,A1790⟩:=⟨by decide,by decide,by decide,s202⟩
lemma hit228x227:validCut true (TARGET_FULL &&& 64356335355) 64356335355 ⟨46903769835,11,A3326⟩:=⟨by decide,by decide,by decide,s227⟩
def advice228:List SupportCut:=[⟨44023585385,8,A1790⟩,⟨46903769835,11,A3326⟩]
lemma advice228OK:∀ c ∈ advice228, validCut true (TARGET_FULL &&& 64356335355) 64356335355 c:=(bc hit228x202 (bc hit228x227 ball_nil))
def sel228 (x:ℕ):=(if x < 1713195179 then (if x < 1440498843 then 2 else (if x < 1712919418 then 0 else 2)) else (if x < 2394935987 then 2 else (if x < 2803974201 then 1 else 2)))
def l228:List (ℕ × ℕ):=[(64356335296,12),(63366479611,11),(64356331579,11),(28998219483,10),(61218463353,10),(29451093723,10),(46892497643,10),(55616683251,10),(55630049331,10),(46903593707,10),(44034333289,9),(54774414579,9),(869219571,9),(62292471482,9),(55616474355,8),(11451115,8),(28360312474,8),(11811205835,7),(20401173715,7),(44023585385,7),(52613553265,7),(20406153235,7),(52626395185,7),(11995710155,7),(20724842515,7),(6923930,7),(14913080,7),(587348195,7),(704817834,7),(839068850,7),(187433675,7),(443025050,7),(596520995,7),(852172850,7),(11814088715,7),(44034330665,7),(38168168675,7)]
def g228:=0x20820820820820820820820820820820820820820820820820820820
def b228:=0x259659659659659659659659659659649248e38e38a28a28a28a1860
def m228:=pairWord 216
def w228:List W:=mkIw 64356335355 2041157819 l228
abbrev f228:=fnN true 64356335355 2041157819 62315177536 m228 g228
abbrev ex228:=expand_refute true 64356335355 2041157819 62315177536 m228 g228
abbrev r228:=(rsN m228 g228 b228 12 w228).filter (fun s => !(hitAt 12 s.ws advice228 sel228))
lemma c228:chkN 64356335355 2041157819 62315177536 m228 g228 b228 12 l228 w228 = true:=by decide +kernel
def z228w0:W:=⟨0xec0000ec0,0xfff000000000000000000000000000000ffffff000000000000000,0xf07f07f07f07f07f07f07f07f07f07f07f07f07f07f07f07f07f07,0xf80000000000000000000000000000000f80f8000000000000000,0xf8f07f07f07f07f07f07f07f07f07f070f80f8f07f07f07f07f07,pw124,0x0,pw124⟩
def z228w1:W:=⟨0xec0000000,0xfff000000000000000000000000000000000000000000000000000,0xf00f00f00f00f00f00f00f00f00f00f00f00f00f00f00f00f00f00,0xff000000000000000000000000000000000000000000000000000,pw155,pw23,0x0,pw23⟩
def z228w2:W:=⟨0x3b000,0xfffffffff000000000000000000000,0x18018018018018018018018018018018018018018018018018018,0xfe7fe7fe7000000000000000000000,0x18018018018018018018018fe7fe7fe7018018018018018018018,pw53,0x0,pw53⟩
def z228w3:W:=⟨0xec0000,0xfffffffff000000000000000000000000000000,0x60060060060060060060060060060060060060060060060060060,0xf9ff9ff9f000000000000000000000000000000,0x60060060060060f9ff9ff9f060060060060060060060060060060,pw49,0x0,pw49⟩
def z228w4:W:=⟨0x3b000000,0xffffffffffff000000000000000000000000000000000000000,0x80080080080080080080080080080080080080080080080080080,0xf7ff7ff7ff7f000000000000000000000000000000000000000,0x80f7ff7ff7ff7f080080080080080080080080080080080080080,pw129,0x0,pw129⟩
def z228w5:W:=⟨0x41041041,pw152,pw27,0xfde000000000fde000000000000000fde000000000000000000fde,pw149,pw0,0x0,pw0⟩
def z228w6:W:=⟨0x82082082,0xfff000000000000fff000000000fff000,0x188188188188188188188188188188188188188188188188188188,0xe77000000000000e77000000000e77000,0x188188188188188188188e77188188188188e77188188188e77188,pw105,0x0,pw105⟩
def z228w7:W:=⟨0x208208208,0xfff000000fff000000fff000000000000000fff000000,0x202202202202202202202202202202202202202202202202202202,0xdfd000000dfd000000dfd000000000000000dfd000000,0x202202202dfd202202dfd202202dfd202202202202202dfd202202,pw66,0x0,pw66⟩
def z228w8:W:=⟨0x820820820,0xfff000000000fff000000000000000fff000fff000000000000,0x810810810810810810810810810810810810810810810810810810,0x7ef0000000007ef0000000000000007ef0007ef000000000000,0x8107ef8108108107ef8108108108108107ef8107ef810810810810,pw65,0x0,pw65⟩
def z228w9:W:=⟨0xec003b000,0xfff000000000000000000000fffffffff000000000000000000000,0xf18f18f18f18f18f18f18f18f18f18f18f18f18f18f18f18f18f18,0xe70000000000000000000000e70e70e7000000000000000000000,0xe7f18f18f18f18f18f18f180e70e70e7f18f18f18f18f18f18f18,pw123,0x0,pw123⟩
def z228w10:W:=⟨0xec0,0xffffff000000000000000,0x7007007007007007007007007007007007007007007007007007,0xff8ff8000000000000000,0x7007007007007007007007007007007ff8ff8007007007007007,pw139,0x0,pw139⟩
def z228w11:W:=⟨0x4107b041,pw153,0x39039039039039039039039039039039039039039039039039039,0xfc6000000000fc6000000000fc6fc6fc6000000000000000000fc6,pw148,pw16,0x0,pw16⟩
def z228w12:W:=⟨0x20823b208,0xfff000000fff000fffffffff000000000000fff000000,0x21a21a21a21a21a21a21a21a21a21a21a21a21a21a21a21a21a21a,0xde5000000de5000de5de5de5000000000000de5000000,pw97,pw5,0x0,pw5⟩
def z228w13:W:=⟨0xec0ec0000,0xfff000000000000fffffffff000000000000000000000000000000,0xf60f60f60f60f60f60f60f60f60f60f60f60f60f60f60f60f60f60,0x9f00000000000009f09f09f000000000000000000000000000000,0x9ff60f60f60f6009f09f09ff60f60f60f60f60f60f60f60f60f60,pw137,0x0,pw137⟩
def z228w14:W:=⟨0xefb000000,0xfffffffffffffff000000000000000000000000000000000000000,0xf80f80f80f80f80f80f80f80f80f80f80f80f80f80f80f80f80f80,0x7f07f07f07f07f000000000000000000000000000000000000000,0x7f07f07f07f07ff80f80f80f80f80f80f80f80f80f80f80f80f80,pw78,0x0,pw78⟩
def z228w15:W:=⟨0x7b041041,pw156,0xa10a10a10a10a10a10a10a10a10a10a10a10a10a10a10a10a10a1,0xf5ef5ef5ef5ef5e000000000000000f5e000000000000000000f5e,pw147,pw10,0x0,pw10⟩
def z228w16:W:=⟨0x23b208208,0xffffffffffff000fff000000fff000000000000000fff000000,0x282282282282282282282282282282282282282282282282282282,0xd7dd7dd7dd7d000d7d000000d7d000000000000000d7d000000,pw98,pw11,0x0,pw11⟩
def z228w17:W:=⟨0x83b820820,0xfffffffffffffff000000000000000fff000fff000000000000,0x890890890890890890890890890890890890890890890890890890,0x76f76f76f76f76f00000000000000076f00076f000000000000,0x89076f76f76f76f76f89089089089089076f89076f890890890890,pw45,0x0,pw45⟩
def z228w18:W:=⟨0xec1041041,pw152,0xf21f21f21f21f21f21f21f21f21f21f21f21f21f21f21f21f21f21,0xde0000000000de0000000000000000de0000000000000000000de,0xdef21f21f210def21f21f21f21f210def21f21f21f21f21f210de,pw119,0x0,pw119⟩
def z228w19:W:=⟨0xec2082082,0xfff000000000000000000fff000000000000fff000000000fff000,0xf88f88f88f88f88f88f88f88f88f88f88f88f88f88f88f88f88f88,0x77000000000000000000077000000000000077000000000077000,0x77f88f88f88f88f88f88077f88f88f88f88077f88f88f88077f88,pw4,0x0,pw4⟩
def z228w20:W:=⟨0xec8208208,0xfff000000fff000000fff000000fff000000000000000fff000000,0xf02f02f02f02f02f02f02f02f02f02f02f02f02f02f02f02f02f02,0xfd0000000fd0000000fd0000000fd0000000000000000fd000000,0xfdf02f020fdf02f020fdf02f020fdf02f02f02f02f020fdf02f02,pw133,0x0,pw133⟩
def z228w21:W:=⟨0xee0820820,0xffffff000000000fff000000000000000fff000fff000000000000,0xf10f10f10f10f10f10f10f10f10f10f10f10f10f10f10f10f10f10,0xef0ef0000000000ef0000000000000000ef0000ef000000000000,0xef0eff10f10f100eff10f10f10f10f100eff100eff10f10f10f10,pw130,0x0,pw130⟩
def z228w22:W:=⟨0xc30c30c3,0xfff000000000fff000000fff000000fff000fff000000000ffffff,0x1a91a91a91a91a91a91a91a91a91a91a91a91a91a91a91a91a91a9,0xe56000000000e56000000e56000000e56000e56000000000e56e56,0xe561a91a91a9e561a91a9e561a91a9e561a9e561a91a91a9e56e56,pw4,0x0,pw4⟩
def z228w23:W:=⟨0x249249249,0xfff000000ffffff000fff000000ffffff000000000000fff000fff,0x223223223223223223223223223223223223223223223223223223,0xddc000000ddcddc000ddc000000ddcddc000000000000ddc000ddc,0xddc223223ddcddc223ddc223223ddcddc223223223223ddc223ddc,pw111,0x0,pw111⟩
def z228w24:W:=⟨0x861861861,0xffffff000000ffffff000000000000ffffff000fff000000000fff,0x831831831831831831831831831831831831831831831831831831,0x7ce7ce0000007ce7ce0000000000007ce7ce0007ce0000000007ce,0x7ce7ce8318317ce7ce8318318318317ce7ce8317ce8318318317ce,pw108,0x0,pw108⟩
def z228w25:W:=⟨0x3befbefb,0xfffffffffffffffffffffffffffffffffffffffffffffffffff,0xff0ff0ff0ff0ff0ff0ff0ff0ff0ff0ff0ff0ff0ff0ff0ff0ff0ff,0xf00f00f00f00f00f00f00f00f00f00f00f00f00f00f00f00f00,pw155,0x0,pw23,pw23⟩
def z228w26:W:=⟨0xebaebaeba,0xfffffffff000fffffffffffffff000ffffffffffffffffff000,0xfdefdefdefdefdefdefdefdefdefdefdefdefdefdefdefdefdefde,0x21021021000021021021021021000021021021021021021000,pw149,0x0,pw0,pw0⟩
def zpalq161:List (List W):=[[z228w0,z228w1,z228w2,z228w3,z228w4,z228w5,z228w6,z228w7,z228w8,z228w9,z228w10,z228w11,z228w12,z228w13,z228w14,z228w15],[z228w16,z228w17,z228w18,z228w19,z228w20,z228w21,z228w22,z228w23,z228w24,z228w25,z228w26]]
def q161: List St:=[frontierState zpalq161 5 0x451450430430430c10431430c31431430c30c10c30c1043041041041d80001d819 0x8398a418820,frontierState zpalq161 5 0x451450430430430c10431430c31431430c30c10c30c1043041041041d800760019 0x8398a41a829,frontierState zpalq161 5 0x451450c50c50c51430c31430c31431431430c30c30c10430410410400820f60838 0x41cc120d4b,frontierState zpalq161 5 0x451450450450431410431430c31431411430430c30c10430410410400820f60839 0x8398241a8ab,frontierState zpalq161 5 0x451450c50c50c51430c31430c31431431430c30c30c10430410410404104764118 0x418a120d4c,frontierState zpalq161 5 0x451450430430430c10431430c31431430c30c10c30c1043041041041d81d800019 0x8398a41282d,frontierState zpalq161 5 0x451450430430430c10431430c31431430c30c10c30c1043041041041df60000019 0x8398a31282e,frontierState zpalq161 5 0x451450c50c50c51430c31430c31431431430c30c30c10430410410400f60820838 0x41cc11894f,frontierState zpalq161 5 0x451450450450431410431430c31431411430430c30c10430410410400f60820839 0x839823128af,frontierState zpalq161 5 0x451450c50c50c51430c31430c31431431430c30c30c10430410410404764104118 0x418a118950,frontierState zpalq161 5 0x451450c50c50c51430c31430c31431431430c30c30c10430410410410770410418 0x398a118951,frontierState zpalq161 5 0x451450450450431410431430c31431411430430c30c1043041041041d820820839 0x839883128b2,frontierState zpalq161 5 0x451450430430430c10431430c31431430c30c10c30c1043041041041d841041059 0x83948312833,frontierState zpalq161 5 0x451450430430430c10431430c31431430c30c10c30c1043041041041d904104119 0x83148312834,frontierState zpalq161 5 0x451450430430430c10431430c31431430c30c10c30c1043041041041dc10410419 0x73148312835,frontierState zpalq161 5 0x451450450450431410431430c31431411430430c30c10430410410401861861879 0x838483128b6,frontierState zpalq161 5 0x451450450450431410431430c31431411430430c30c10430410410404924924939 0x830483128b7,frontierState zpalq161 5 0x451450450450431410431430c31431411430430c30c10430410410410c30c30c39 0x730483128b8,frontierState zpalq161 5 0x451450430430430c10431430c31431430c30c10c30c1043041041040077df7df79 0x8398a418959,frontierState zpalq161 5 0x451450450450431410431430c31431411430430c30c1043041041041d75d75d759 0x8398241895a]
lemma eqq161: q161 = E (T r228 1) true 64356335355 m228 g228 11:=by decide +kernel
def q162:=checked (T q161 2) (f228 11)
def q163:=checked (S q161 2 1) (f228 11)
def q164:=checked (S q161 3 1) (f228 11)
def q166: List St:=E (S q161 4 1) true 64356335355 m228 g228 10
def q167:=checked (T q166 14) (f228 10)
def q168:=checked (D q166 14) (f228 10)
lemma q169: Q q166 (f228 10):=qa 14 q167 q168
lemma q165: Q (S q161 4 1) (f228 11):=ex228 8 (S q161 4 1) (by decide +kernel) q169
def q170:=checked (S q161 5 3) (f228 11)
def q171:=checked (S q161 8 1) (f228 11)
def q173: List St:=E (S q161 9 1) true 64356335355 m228 g228 10
def q174:=checked (T q173 7) (f228 10)
def q175:=checked (D q173 7) (f228 10)
lemma q176: Q q173 (f228 10):=qa 7 q174 q175
lemma q172: Q (S q161 9 1) (f228 11):=ex228 8 (S q161 9 1) (by decide +kernel) q176
def q177:=checked (D q161 10) (f228 11)
lemma q178: Q q161 (f228 11):=qa 2 q162 (qb 2 1 q163 (qb 3 1 q164 (qb 4 1 q165 (qb 5 3 q170 (qb 8 1 q171 (qb 9 1 q172 q177))))))
lemma q160: Q (T r228 1) (f228 12):=ex228 9 (T r228 1) (by decide +kernel) (rootChecked eqq161 q178)
def z228w27:W:=⟨0x410410410,0xfff000000000000000fff000000000000000fff000000000,0x444444444444444444444444444444444444444444444444444444,0xbbb000000000000000bbb000000000000000bbb000000000,0x444444bbb444444444444444bbb444444444444444bbb444444444,pw86,0x0,pw86⟩
def z228w28:W:=⟨0x820820ee0,0xfff000000000fff000000000000000fffffffff000000000000,0x817817817817817817817817817817817817817817817817817817,0x7e80000000007e80000000000000007e87e87e8000000000000,0x8177e88178178177e88178178178178177e87e87e8817817817817,pw44,0x0,pw44⟩
def z228w29:W:=⟨0x208ec8208,0xfff000fffffffff000fff000000000000000fff000000,0x262262262262262262262262262262262262262262262262262262,0xd9d000d9dd9dd9d000d9d000000000000000d9d000000,0x262262262d9d262d9dd9dd9d262d9d262262262262262d9d262262,pw48,0x0,pw48⟩
def z228w30:W:=⟨0x820ee0820,0xfff000000000fffffffff000000000fff000fff000000000000,0x870870870870870870870870870870870870870870870870870870,0x78f00000000078f78f78f00000000078f00078f000000000000,pw146,pw19,0x0,pw19⟩
def z228w31:W:=⟨0xed0410410,0xfff000fff000000000000000fff000000000000000fff000000000,0xf44f44f44f44f44f44f44f44f44f44f44f44f44f44f44f44f44f44,0xbb0000bb0000000000000000bb0000000000000000bb000000000,0xbbf440bbf44f44f44f44f440bbf44f44f44f44f440bbf44f44f44,pw70,0x0,pw70⟩
def z228w32:W:=⟨0x451451451,0xfff000fff000fff000000000fff000fff000000000fff000000fff,0x465465465465465465465465465465465465465465465465465465,0xb9a000b9a000b9a000000000b9a000b9a000000000b9a000000b9a,0xb9a465b9a465b9a465465465b9a465b9a465465465b9a465465b9a,pw36,0x0,pw36⟩
def zpalq180:List (List W):=[[z228w0,z228w1,z228w2,z228w3,z228w4,z228w5,z228w7,z228w27,z228w8,z228w28,z228w9,z228w10,z228w11,z228w13,z228w29,z228w30],[z228w14,z228w15,z228w18,z228w20,z228w31,z228w21,z228w23,z228w32,z228w24,z228w25,z228w26]]
def q180: List St:=[frontierState zpalq180 5 0x431430410410410430430c50c51430c30430c10c3041041043041041d80001d819 0x8398a418820,frontierState zpalq180 5 0x431430c30c30c30c50c30c50c51430c30c30c30c3041041043041041041041dc18 0x398a120c49,frontierState zpalq180 5 0x431430410410410430430c50c51430c30430c10c3041041043041041d800760019 0x8398a41ac2a,frontierState zpalq180 5 0x431430430430410c30430c50c51430c10c30430c30410410430410400820f60839 0x8398241acac,frontierState zpalq180 5 0x431430410410410430430c50c51430c30430c10c3041041043041041d81d800019 0x8398a412c2d,frontierState zpalq180 5 0x431430c30c30c30c50c30c50c51430c30c30c30c3041041043041040411d904118 0x41ca12096e,frontierState zpalq180 5 0x431430c30c30c30c50c30c50c51430c30c30c30c3041041043041041041dc10418 0x398a12096f,frontierState zpalq180 5 0x431430410410410430430c50c51430c30430c10c3041041043041041df60000019 0x8398a312c30,frontierState zpalq180 5 0x431430430430410c30430c50c51430c10c30430c30410410430410400f60820839 0x83982312cb1,frontierState zpalq180 5 0x431430430430410c30430c50c51430c10c30430c3041041043041041d820820839 0x83988312cb2,frontierState zpalq180 5 0x431430410410410430430c50c51430c30430c10c3041041043041041d904104119 0x83948312c33,frontierState zpalq180 5 0x431430410410410430430c50c51430c30430c10c3041041043041041da08208219 0x83148312c34,frontierState zpalq180 5 0x431430410410410430430c50c51430c30430c10c3041041043041041dc10410419 0x73148312c35,frontierState zpalq180 5 0x431430430430410c30430c50c51430c10c30430c30410410430410404924924939 0x83848312cb6,frontierState zpalq180 5 0x431430430430410c30430c50c51430c10c30430c30410410430410408a28a28a39 0x83048312cb7,frontierState zpalq180 5 0x431430430430410c30430c50c51430c10c30430c30410410430410410c30c30c39 0x73048312cb8,frontierState zpalq180 5 0x431430410410410430430c50c51430c30430c10c3041041043041040077df7df79 0x8398a418979,frontierState zpalq180 5 0x431430430430410c30430c50c51430c10c30430c3041041043041041d75d75d759 0x8398241897a]
lemma eqq180: q180 = E (S r228 1 1) true 64356335355 m228 g228 11:=by decide +kernel
def q181:=checked (T q180 2) (f228 11)
def q182:=checked (S q180 2 4) (f228 11)
def q184: List St:=E (S q180 6 1) true 64356335355 m228 g228 10
def q185:=checked (T q184 12) (f228 10)
def q186:=checked (D q184 12) (f228 10)
lemma q187: Q q184 (f228 10):=qa 12 q185 q186
lemma q183: Q (S q180 6 1) (f228 11):=ex228 8 (S q180 6 1) (by decide +kernel) q187
def q188:=checked (D q180 7) (f228 11)
lemma q189: Q q180 (f228 11):=qa 2 q181 (qb 2 4 q182 (qb 6 1 q183 q188))
lemma q179: Q (S r228 1 1) (f228 12):=ex228 9 (S r228 1 1) (by decide +kernel) (rootChecked eqq180 q189)
def q191: List St:=E (S r228 2 1) true 64356335355 m228 g228 11
def q192:=checked (T q191 6) (f228 11)
def q193:=checked (S q191 6 1) (f228 11)
def q194:=checked (D q191 7) (f228 11)
lemma q195: Q q191 (f228 11):=qa 6 q192 (qb 6 1 q193 q194)
lemma q190: Q (S r228 2 1) (f228 12):=ex228 9 (S r228 2 1) (by decide +kernel) q195
def z228w33:W:=⟨0x82082ec2,0xfff000000000ffffff000000000fff000,0x18f18f18f18f18f18f18f18f18f18f18f18f18f18f18f18f18f18f,0xe70000000000e70e70000000000e70000,pw90,pw17,0x0,pw17⟩
def z228w34:W:=⟨0x41043b410,0xfff000000000000000fffffffff000000000fff000000000,0x45c45c45c45c45c45c45c45c45c45c45c45c45c45c45c45c45c45c,0xba3000000000000000ba3ba3ba3000000000ba3000000000,0x45c45cba345c45c45c45c45cba3ba3ba345c45c45cba345c45c45c,pw50,0x0,pw50⟩
def z228w35:W:=⟨0x82ec2082,0xfffffffff000000000000fff000000000fff000,0x1e81e81e81e81e81e81e81e81e81e81e81e81e81e81e81e81e81e8,0xe17e17e17000000000000e17000000000e17000,pw93,pw9,0x0,pw9⟩
def z228w36:W:=⟨0x43b410410,0xffffffffffff000000000fff000000000000000fff000000000,0x4c44c44c44c44c44c44c44c44c44c44c44c44c44c44c44c44c44c4,0xb3bb3bb3bb3b000000000b3b000000000000000b3b000000000,0x4c4b3bb3bb3bb3b4c44c44c4b3b4c44c44c44c44c4b3b4c44c44c4,pw125,0x0,pw125⟩
def zpalq197:List (List W):=[[z228w0,z228w1,z228w2,z228w3,z228w4,z228w5,z228w6,z228w7,z228w27,z228w8,z228w33,z228w28,z228w9,z228w10,z228w11,z228w12],[z228w34,z228w13,z228w35,z228w29,z228w30,z228w14,z228w15,z228w16,z228w36,z228w17,z228w18,z228w19,z228w20,z228w31,z228w21,z228w22],[z228w23,z228w32,z228w24,z228w25,z228w26]]
def q197: List St:=[frontierState zpalq197 6 0x430c30410410410410430c30c30c30c30430c10c1041041041041041d80001d81a 0x2481c61440c2040,frontierState zpalq197 6 0x430c30c30c30c30c30c30c30c30c30c30c30c30c1041041041041040104105d859 0x920714110308a,frontierState zpalq197 6 0x430c30c30c30c30c30c30c30c30c30c30c30c30c1041041041041041041041dc19 0x81c614110308b,frontierState zpalq197 6 0x430c30410410410410430c30c30c30c30430c10c1041041041041041d80076001a 0x2481c61440cd04c,frontierState zpalq197 6 0x430c30c30c30c30c30c30c30c30c30c30c30c30c10410410410410400820f60839 0x920718110334e,frontierState zpalq197 6 0x430c30430430410c10430c30c30c30c10c30430c10410410410410400820f6083a 0x2481c60440cd14e,frontierState zpalq197 6 0x430c30c30c30c30c30c30c30c30c30c30c30c30c10410410410410404104764119 0x920614110334f,frontierState zpalq197 6 0x430c30c30c30c30c30c30c30c30c30c30c30c30c10410410410410408208768219 0x91c6141103350,frontierState zpalq197 6 0x430c30410410410410430c30c30c30c30430c10c1041041041041041d81d80001a 0x2481c614408d051,frontierState zpalq197 6 0x430c30c30c30c30c30c30c30c30c30c30c30c30c1041041041041040105d841059 0x9207141102352,frontierState zpalq197 6 0x430c30c30c30c30c30c30c30c30c30c30c30c30c1041041041041040411d904119 0x9206141102353,frontierState zpalq197 6 0x430c30c30c30c30c30c30c30c30c30c30c30c30c1041041041041041041dc10419 0x81c6141102354,frontierState zpalq197 6 0x430c30410410410410430c30c30c30c30430c10c1041041041041041df6000001a 0x2481c614308d055,frontierState zpalq197 6 0x430c30c30c30c30c30c30c30c30c30c30c30c30c10410410410410400f60820839 0x92071810c2356,frontierState zpalq197 6 0x430c30430430410c10430c30c30c30c10c30430c10410410410410400f6082083a 0x2481c604308d156,frontierState zpalq197 6 0x430c30c30c30c30c30c30c30c30c30c30c30c30c10410410410410404764104119 0x92061410c2357,frontierState zpalq197 6 0x430c30c30c30c30c30c30c30c30c30c30c30c30c10410410410410408768208219 0x91c61410c2358,frontierState zpalq197 6 0x430c30c30c30c30c30c30c30c30c30c30c30c30c10410410410410410770410419 0x81c61410c2359,frontierState zpalq197 6 0x430c30c30c30c30c30c30c30c30c30c30c30c30c1041041041041041d820820839 0x92071840c235a,frontierState zpalq197 6 0x430c30410410410410430c30c30c30c30430c10c1041041041041041d82082083a 0x2481c610308d05a,frontierState zpalq197 6 0x430c30430430410c10430c30c30c30c10c30430c1041041041041041d82082083a 0x2481c610308d15a,frontierState zpalq197 6 0x430c30410410410410430c30c30c30c30430c10c1041041041041041d84104105a 0x2481c510308d05b,frontierState zpalq197 6 0x430c30410410410410430c30c30c30c30430c10c1041041041041041d90410411a 0x24818510308d05c,frontierState zpalq197 6 0x430c30410410410410430c30c30c30c30430c10c1041041041041041da0820821a 0x24718510308d05d,frontierState zpalq197 6 0x430c30410410410410430c30c30c30c30430c10c1041041041041041dc1041041a 0x20718510308d05e,frontierState zpalq197 6 0x430c30430430410c10430c30c30c30c10c30430c1041041041041040186186187a 0x2481c110308d15f,frontierState zpalq197 6 0x430c30430430410c10430c30c30c30c10c30430c1041041041041040492492493a 0x24818110308d160,frontierState zpalq197 6 0x430c30430430410c10430c30c30c30c10c30430c10410410410410408a28a28a3a 0x24718110308d161,frontierState zpalq197 6 0x430c30430430410c10430c30c30c30c10c30430c10410410410410410c30c30c3a 0x20718110308d162,frontierState zpalq197 6 0x430c30410410410410430c30c30c30c30430c10c1041041041041040077df7df7a 0x2481c61440c2363,frontierState zpalq197 6 0x430c30430430410c10430c30c30c30c10c30430c1041041041041041d75d75d75a 0x2481c60440c2364]
lemma eqq197: q197 = E (D r228 3) true 64356335355 m228 g228 11:=by decide +kernel
def q198:=checked (T q197 1) (f228 11)
def z228w37:W:=⟨0x82ec2ec2,0xfffffffff000000000ffffff000000000fff000,0x1ef1ef1ef1ef1ef1ef1ef1ef1ef1ef1ef1ef1ef1ef1ef1ef1ef1ef,0xe10e10e10000000000e10e10000000000e10000,pw94,0x0,0x0,0x0⟩
def z228w38:W:=⟨0xec2082ec2,0xfff000000000000000000fff000000000ffffff000000000fff000,0xf8ff8ff8ff8ff8ff8ff8ff8ff8ff8ff8ff8ff8ff8ff8ff8ff8ff8f,0x70000000000000000000070000000000070070000000000070000,0x70f8ff8ff8ff8ff8ff8f070f8ff8ff8f070070f8ff8ff8f070f8f,0x0,0x0,0x0⟩
def z228w39:W:=⟨0xc30c3ec3,0xfff000000000fff000000fff000000fffffffff000000000ffffff,pw91,0xe50000000000e50000000e50000000e50e50e50000000000e50e50,0xe501af1af1afe501af1afe501af1afe50e50e501af1af1afe50e50,0x0,0x0,0x0⟩
def z228w40:W:=⟨0x8a28a2ee2,0xfff000000000fff000fff000000000fffffffff000000fff000,0x99f99f99f99f99f99f99f99f99f99f99f99f99f99f99f99f99f99f,0x660000000000660000660000000000660660660000000660000,0x99f66099f99f99f66099f66099f99f99f66066066099f99f66099f,0x0,0x0,0x0⟩
def z228w41:W:=⟨0xe79e79039,0xfffffffffffffffffffff000fffffffff000000fffffffff000fff,0xe70e70e70e70e70e70e70e70e70e70e70e70e70e70e70e70e70e70,0x18f18f18f18f18f18f18f00018f18f18f00000018f18f18f00018f,pw90,0x0,pw17,pw17⟩
def zpalq200:List (List W):=[[z228w37,z228w33,z228w2,z228w4,z228w1,z228w5,z228w7,z228w27,z228w8,z228w38,z228w3,z228w39,z228w40,z228w9,z228w12,z228w34],[z228w13,z228w30,z228w14,z228w16,z228w36,z228w18,z228w20,z228w31,z228w21,z228w23,z228w32,z228w24,z228w41,z228w26]]
def q200: List St:=[frontierState zpalq200 5 0x430430c30c30c30c30c30c10c30c30c30c30c30c1041041041041040105d85d859 0x8398a418820,frontierState zpalq200 5 0x430c30410410410410430c30c30c30c30430c10c1041041041041041d84105d859 0x8398a350889,frontierState zpalq200 5 0x430430410410410410430c10c30c30c30430c10c1041041041041041d84105d85a 0x1073146a11029,frontierState zpalq200 5 0x430430430430410c10430c10c30c30c10c30430c1041041041041040186187d87a 0x1073106a1142b,frontierState zpalq200 5 0x430430c30c30c30c30c30c10c30c30c30c30c30c1041041041041041145145dc59 0x7314835082c,frontierState zpalq200 5 0x430c30410410410410430c30c30c30c30430c10c1041041041041041d800760019 0x8398a35048d,frontierState zpalq200 5 0x430c30c30c30c30c30c30c30c30c30c30c30c30c10410410410410404104764118 0x41ca41a82e,frontierState zpalq200 5 0x430c30c30c30c30c30c30c30c30c30c30c30c30c10410410410410408208768218 0x418a41a82f,frontierState zpalq200 5 0x430c30410410410410430c30c30c30c30430c10c1041041041041041d81d800019 0x8398a310490,frontierState zpalq200 5 0x430c30c30c30c30c30c30c30c30c30c30c30c30c1041041041041041041dc10418 0x398a418831,frontierState zpalq200 5 0x430c30410410410410430c30c30c30c30430c10c1041041041041041df60000019 0x8398aa10492,frontierState zpalq200 5 0x430c30c30c30c30c30c30c30c30c30c30c30c30c10410410410410404764104118 0x41ca450833,frontierState zpalq200 5 0x430c30c30c30c30c30c30c30c30c30c30c30c30c10410410410410408768208218 0x418a450834,frontierState zpalq200 5 0x430c30c30c30c30c30c30c30c30c30c30c30c30c1041041041041041d820820838 0x41cc350835,frontierState zpalq200 5 0x430c30410410410410430c30c30c30c30430c10c1041041041041041d820820839 0x83986a10495,frontierState zpalq200 5 0x430c30430430410c10430c30c30c30c10c30430c1041041041041041d820820839 0x83986a104b5,frontierState zpalq200 5 0x430c30410410410410430c30c30c30c30430c10c1041041041041041d904104119 0x83946a10496,frontierState zpalq200 5 0x430c30410410410410430c30c30c30c30430c10c1041041041041041da08208219 0x83146a10497,frontierState zpalq200 5 0x430c30410410410410430c30c30c30c30430c10c1041041041041041dc10410419 0x73146a10498,frontierState zpalq200 5 0x430c30430430410c10430c30c30c30c10c30430c10410410410410404924924939 0x83906a104b9,frontierState zpalq200 5 0x430c30430430410c10430c30c30c30c10c30430c10410410410410408a28a28a39 0x83106a104ba,frontierState zpalq200 5 0x430c30430430410c10430c30c30c30c10c30430c10410410410410410c30c30c39 0x73106a104bb,frontierState zpalq200 5 0x430430c30c30c30c30c30c10c30c30c30c30c30c1041041041041041cf3cf20739 0x8398a41a85c,frontierState zpalq200 5 0x430c30430430410c10430c30c30c30c10c30430c1041041041041041d75d75d759 0x8398835083d]
lemma eqq200: q200 = E (S q197 1 1) true 64356335355 m228 g228 10:=by decide +kernel
def z228w42:W:=⟨0x40040,0x0,pw27,0x0,pw27,pw0,0x0,pw0⟩
def z228w43:W:=⟨0x8a2ee2ee2,pw154,0x9ff9ff9ff9ff9ff9ff9ff9ff9ff9ff9ff9ff9ff9ff9ff9ff9ff9ff,0x600000000000600600600000000000600600600000000600000,0x9ff6009ff9ff9ff6006006009ff9ff9ff6006006009ff9ff6009ff,0x0,0x0,0x0⟩
def z228w44:W:=⟨0xe79039039,0xfffffffffffffff000000000fffffffff000000fffffffff000fff,0xe10e10e10e10e10e10e10e10e10e10e10e10e10e10e10e10e10e10,0x1ef1ef1ef1ef1ef0000000001ef1ef1ef0000001ef1ef1ef0001ef,pw94,0x0,0x0,0x0⟩
def zpalq202:List (List W):=[[z228w42,z228w37,z228w33,z228w2,z228w4,z228w1,z228w7,z228w27,z228w8,z228w43,z228w5,z228w38,z228w39,z228w40,z228w9,z228w12],[z228w34,z228w14,z228w16,z228w36,z228w18,z228w32,z228w44,z228w26]]
def q202: List St:=[frontierState zpalq202 5 0x430430430430410c10430c10c30c30c10c30430c10410410410410400000800819 0x8398a418820,frontierState zpalq202 5 0x430430c30c30c30c30c30c10c30c30c30c30c30c1041041041041041145dc5dc58 0x3994520c49,frontierState zpalq202 5 0x430430c30c30c30c30c30c10c30c30c30c30c30c1041041041041041145dc5dc59 0x7328a418829,frontierState zpalq202 5 0x430430410410410410430c10c30c30c30430c10c1041041041041041d84105d859 0x839944184ab,frontierState zpalq202 5 0x430430430430410c10430c10c30c30c10c30430c1041041041041040186187d879 0x8398a41854c,frontierState zpalq202 5 0x430430c30c30c30c30c30c10c30c30c30c30c30c1041041041041041145145dc58 0x3994520c2d,frontierState zpalq202 5 0x430430410410410410430c10c30c30c30430c10c1041041041041041d800760019 0x839944104ae,frontierState zpalq202 5 0x430430c30c30c30c30c30c10c30c30c30c30c30c10410410410410404104764118 0x41d452082f,frontierState zpalq202 5 0x430430c30c30c30c30c30c10c30c30c30c30c30c10410410410410408208768218 0x4194520830,frontierState zpalq202 5 0x430430410410410410430c10c30c30c30430c10c1041041041041041df60000019 0x839943104b1,frontierState zpalq202 5 0x430430c30c30c30c30c30c10c30c30c30c30c30c10410410410410404764104118 0x41d4518832,frontierState zpalq202 5 0x430430c30c30c30c30c30c10c30c30c30c30c30c10410410410410408768208218 0x4194518833,frontierState zpalq202 5 0x430430c30c30c30c30c30c10c30c30c30c30c30c1041041041041041d820820838 0x41cc418834,frontierState zpalq202 5 0x430430410410410410430c10c30c30c30430c10c1041041041041041d820820839 0x839883104b4,frontierState zpalq202 5 0x430430430430410c10430c10c30c30c10c30430c1041041041041041d820820839 0x83988310554,frontierState zpalq202 5 0x430430430430410c10430c10c30c30c10c30430c10410410410410408a28a28a39 0x83148310555,frontierState zpalq202 5 0x430430c30c30c30c30c30c10c30c30c30c30c30c1041041041041041cf20720739 0x83994520c56,frontierState zpalq202 5 0x430430430430410c10430c10c30c30c10c30430c1041041041041041d75d75d759 0x8398a418837]
lemma eqq202: q202 = E (T q200 1) true 64356335355 m228 g228 9:=by decide +kernel
def q203:=checked (T q202 5) (f228 9)
def q204:=checked (S q202 5 3) (f228 9)
def q205:=checked (S q202 8 5) (f228 9)
def q206:=checked (D q202 13) (f228 9)
lemma q207: Q q202 (f228 9):=qa 5 q203 (qb 5 3 q204 (qb 8 5 q205 q206))
lemma q201: Q (T q200 1) (f228 10):=ex228 7 (T q200 1) (by decide +kernel) (rootChecked eqq202 q207)
def q208:=checked (S q200 1 4) (f228 10)
def q209:=checked (S q200 5 1) (f228 10)
def z228w45:W:=⟨0x28a2bbeca,0xfff000000fffffffffffffffffffff000000ffffff000,0x39f39f39f39f39f39f39f39f39f39f39f39f39f39f39f39f39f39f,0xc60000000c60c60c60c60c60c60c60000000c60c60000,0x39f39f39fc6039f39fc60c60c60c60c60c60c6039f39fc60c6039f,0x0,0x0,0x0⟩
def z228w46:W:=⟨0x208efb208,0xfff000ffffffffffffffffff000000000000fff000000,0x27a27a27a27a27a27a27a27a27a27a27a27a27a27a27a27a27a27a,0xd85000d85d85d85d85d85d85000000000000d85000000,0x27a27a27ad8527ad85d85d85d85d85d8527a27a27a27ad8527a27a,pw41,0x0,pw41⟩
def z228w47:W:=⟨0x23b23b208,0xffffffffffff000fff000fffffffff000000000000fff000000,0x29a29a29a29a29a29a29a29a29a29a29a29a29a29a29a29a29a29a,0xd65d65d65d65000d65000d65d65d65000000000000d65000000,0x29ad65d65d65d6529ad6529ad65d65d6529a29a29a29ad6529a29a,0x0,0x0,0x0⟩
def z228w48:W:=⟨0xec823b208,0xfff000000fff000000fff000fffffffff000000000000fff000000,0xf1af1af1af1af1af1af1af1af1af1af1af1af1af1af1af1af1af1a,0xe50000000e50000000e50000e50e50e50000000000000e5000000,0xe5f1af1a0e5f1af1a0e5f1a0e50e50e5f1af1af1af1a0e5f1af1a,0x0,0x0,0x0⟩
def z228w49:W:=⟨0x24927b249,0xfff000000ffffff000fff000fffffffff000000000000fff000fff,0x23b23b23b23b23b23b23b23b23b23b23b23b23b23b23b23b23b23b,0xdc4000000dc4dc4000dc4000dc4dc4dc4000000000000dc4000dc4,0xdc423b23bdc4dc423bdc423bdc4dc4dc423b23b23b23bdc423bdc4,0x0,0x0,0x0⟩
def z228w50:W:=⟨0x61863b618,0xffffff000000fff000fffffffff000000000ffffff000000,0x65e65e65e65e65e65e65e65e65e65e65e65e65e65e65e65e65e65e,0x9a19a10000009a10009a19a19a10000000009a19a1000000,0x65e65e9a19a165e65e9a165e9a19a19a165e65e65e9a19a165e65e,pw38,0x0,pw38⟩
def z228w51:W:=⟨0xcf3cc0cf3,0xfffffffff000ffffff000fff000000000ffffffffffff000ffffff,0xde5de5de5de5de5de5de5de5de5de5de5de5de5de5de5de5de5de5,0x21a21a21a00021a21a00021a00000000021a21a21a21a00021a21a,pw97,0x0,pw5,pw5⟩
def zpalq211:List (List W):=[[z228w45,z228w12,z228w33,z228w3,z228w4,z228w1,z228w5,z228w27,z228w8,z228w46,z228w47,z228w48,z228w49,z228w50,z228w38,z228w40],[z228w13,z228w14,z228w36,z228w18,z228w31,z228w21,z228w32,z228w24,z228w51,z228w41,z228w26]]
def q211: List St:=[frontierState zpalq211 5 0x410430c30c30c30c30c10c10c30c30c30c10c30c1041041041041040514577d959 0x8398a418820,frontierState zpalq211 5 0x410c30c30c30c30c30c10c30c30c30c30c10c30c1041041041041040411df64118 0x41cc520829,frontierState zpalq211 5 0x410c30c30c30c30c30c10c30c30c30c30c10c30c10410410410410404764764118 0x41cc51882a,frontierState zpalq211 5 0x430c30410410410410430c30c30c30c30430c10c1041041041041041d904764118 0x41cc4188ab,frontierState zpalq211 5 0x410c30410410410410410c30c30c30c30410c10c1041041041041041d904764119 0x8398831142b,frontierState zpalq211 5 0x410c30c30c30c30c30c10c30c30c30c30c10c30c10410410410410404924f64938 0x41ca41882c,frontierState zpalq211 5 0x430c30430430410c10430c30c30c30c10c30430c10410410410410404924f64938 0x41ca4188cc,frontierState zpalq211 5 0x410c30430430410c10410c30c30c30c10c10430c10410410410410404924f64939 0x8394831182c,frontierState zpalq211 5 0x410c30c30c30c30c30c10c30c30c30c30c10c30c1041041041041040c30c76c318 0x418a41882d,frontierState zpalq211 5 0x430c30410410410410430c30c30c30c30430c10c1041041041041041d84105d858 0x41cc4184ae,frontierState zpalq211 5 0x430430410410410410430c10c30c30c30430c10c1041041041041041d84105d859 0x8398830944e,frontierState zpalq211 5 0x430430c30c30c30c30c30c10c30c30c30c30c30c1041041041041041145145dc58 0x398a41844f,frontierState zpalq211 5 0x430c30410410410410430c30c30c30c30430c10c1041041041041041d81d800018 0x41cc4104b0,frontierState zpalq211 5 0x430c30410410410410430c30c30c30c30430c10c1041041041041041df60000018 0x41cc3104b1,frontierState zpalq211 5 0x430c30c30c30c30c30c30c30c30c30c30c30c30c10410410410410408768208217 0x20c518832,frontierState zpalq211 5 0x430c30410410410410430c30c30c30c30430c10c1041041041041041d820820838 0x41c83104b3,frontierState zpalq211 5 0x430c30430430410c10430c30c30c30c10c30430c1041041041041041d820820838 0x41c83104d3,frontierState zpalq211 5 0x430c30410410410410430c30c30c30c30430c10c1041041041041041da08208218 0x41883104b4,frontierState zpalq211 5 0x430c30410410410410430c30c30c30c30430c10c1041041041041041dc10410418 0x39883104b5,frontierState zpalq211 5 0x430c30430430410c10430c30c30c30c10c30430c10410410410410408a28a28a38 0x41483104d6,frontierState zpalq211 5 0x430c30430430410c10430c30c30c30c10c30430c10410410410410410c30c30c38 0x39483104d7,frontierState zpalq211 5 0x410c30c30c30c30c30c10c30c30c30c30c10c30c10410410410410419e79819e78 0x41cc520c58,frontierState zpalq211 5 0x430430c30c30c30c30c30c10c30c30c30c30c30c1041041041041041cf3cf20738 0x41cc520c39,frontierState zpalq211 5 0x430c30430430410c10430c30c30c30c10c30430c1041041041041041d75d75d758 0x41ca41883a]
lemma eqq211: q211 = E (S q200 6 1) true 64356335355 m228 g228 9:=by decide +kernel
def q212:=checked (T q211 11) (f228 9)
def q213:=checked (S q211 11 4) (f228 9)
def q214:=checked (D q211 15) (f228 9)
lemma q215: Q q211 (f228 9):=qa 11 q212 (qb 11 4 q213 q214)
lemma q210: Q (S q200 6 1) (f228 10):=ex228 7 (S q200 6 1) (by decide +kernel) (rootChecked eqq211 q215)
def z228w52:W:=⟨0xed043b410,0xfff000fff000000000000000fffffffff000000000fff000000000,0xf5cf5cf5cf5cf5cf5cf5cf5cf5cf5cf5cf5cf5cf5cf5cf5cf5cf5c,0xa30000a30000000000000000a30a30a30000000000a3000000000,0xa3f5c0a3f5cf5cf5cf5cf5c0a30a30a3f5cf5cf5c0a3f5cf5cf5c,pw37,0x0,pw37⟩
def z228w53:W:=⟨0x45147b451,0xfff000fff000fff000000000fffffffff000000000fff000000fff,0x47d47d47d47d47d47d47d47d47d47d47d47d47d47d47d47d47d47d,0xb82000b82000b82000000000b82b82b82000000000b82000000b82,0xb8247db8247db8247d47d47db82b82b8247d47d47db8247d47db82,0x0,0x0,0x0⟩
def zpalq217:List (List W):=[[z228w52,z228w1,z228w33,z228w3,z228w4,z228w5,z228w7,z228w8,z228w53,z228w38,z228w34,z228w40,z228w13,z228w30,z228w14,z228w18],[z228w20,z228w21,z228w24,z228w41,z228w26]]
def q217: List St:=[frontierState zpalq217 5 0x430c30410410410410430c30c30c30c30430c10c1041041041041041da08768218 0x398a418820,frontierState zpalq217 5 0x430c30430430410c10430c30c30c30c10c30430c10410410410410408a28f68a38 0x39824188a8,frontierState zpalq217 5 0x430c30410410410410430c30c30c30c30430c10c1041041041041041d84105d858 0x398a41a829,frontierState zpalq217 5 0x430430410410410410430c10c30c30c30430c10c1041041041041041d84105d859 0x73148350449,frontierState zpalq217 5 0x430430c30c30c30c30c30c10c30c30c30c30c30c1041041041041041145145dc58 0x314241a84b,frontierState zpalq217 5 0x430c30410410410410430c30c30c30c30430c10c1041041041041041d81d800018 0x398a41282c,frontierState zpalq217 5 0x430c30c30c30c30c30c30c30c30c30c30c30c30c1041041041041041041dc10417 0x18a12094d,frontierState zpalq217 5 0x430c30410410410410430c30c30c30c30430c10c1041041041041041df60000018 0x398a31282e,frontierState zpalq217 5 0x430c30410410410410430c30c30c30c30430c10c1041041041041041d820820838 0x398831282f,frontierState zpalq217 5 0x430c30430430410c10430c30c30c30c10c30430c1041041041041041d820820838 0x39883128af,frontierState zpalq217 5 0x430c30410410410410430c30c30c30c30430c10c1041041041041041d904104118 0x3948312830,frontierState zpalq217 5 0x430c30410410410410430c30c30c30c30430c10c1041041041041041dc10410418 0x3148312831,frontierState zpalq217 5 0x430c30430430410c10430c30c30c30c10c30430c10410410410410410c30c30c38 0x30483128b2,frontierState zpalq217 5 0x430430c30c30c30c30c30c10c30c30c30c30c30c1041041041041041cf3cf20738 0x398a120d53,frontierState zpalq217 5 0x430c30430430410c10430c30c30c30c10c30430c1041041041041041d75d75d758 0x3982418954]
lemma eqq217: q217 = E (S q200 7 1) true 64356335355 m228 g228 9:=by decide +kernel
def q218:=checked (T q217 6) (f228 9)
def q219:=checked (D q217 6) (f228 9)
lemma q220: Q q217 (f228 9):=qa 6 q218 q219
lemma q216: Q (S q200 7 1) (f228 10):=ex228 7 (S q200 7 1) (by decide +kernel) (rootChecked eqq217 q220)
def q221:=checked (S q200 8 1) (f228 10)
def z228w54:W:=⟨0x83bee0820,0xfffffffffffffffffffff000000000fff000fff000000000000,0x8f08f08f08f08f08f08f08f08f08f08f08f08f08f08f08f08f08f0,0x70f70f70f70f70f70f70f00000000070f00070f000000000000,0x8f070f70f70f70f70f70f70f8f08f08f070f8f070f8f08f08f08f0,pw76,0x0,pw76⟩
def z228w55:W:=⟨0xee0ee0820,0xffffff000000000fffffffff000000000fff000fff000000000000,0xf70f70f70f70f70f70f70f70f70f70f70f70f70f70f70f70f70f70,0x8f08f00000000008f08f08f00000000008f00008f000000000000,0x8f08ff70f70f7008f08f08ff70f70f7008ff7008ff70f70f70f70,0x0,0x0,0x0⟩
def z228w56:W:=⟨0x861ee1861,0xffffff000000ffffffffffff000000ffffff000fff000000000fff,0x871871871871871871871871871871871871871871871871871871,0x78e78e00000078e78e78e78e00000078e78e00078e00000000078e,0x78e78e87187178e78e78e78e87187178e78e87178e87187187178e,0x0,0x0,0x0⟩
def z228w57:W:=⟨0xa28ee8a28,0xfff000fff000fffffffff000fff000fff000fff000fff000000,0xa72a72a72a72a72a72a72a72a72a72a72a72a72a72a72a72a72a72,0x58d00058d00058d58d58d00058d00058d00058d00058d000000,0xa7258da7258da7258d58d58da7258da7258da7258da7258da72a72,pw33,0x0,pw33⟩
def z228w58:W:=⟨0x6db01b6db,0xfff000fffffffff000000000fffffffff000fff000ffffffffffff,0x78f78f78f78f78f78f78f78f78f78f78f78f78f78f78f78f78f78f,0x870000870870870000000000870870870000870000870870870870,pw146,0x0,pw19,pw19⟩
def zpalq223:List (List W):=[[z228w43,z228w30,z228w2,z228w4,z228w1,z228w5,z228w7,z228w27,z228w33,z228w54,z228w55,z228w56,z228w57,z228w38,z228w9,z228w14],[z228w18,z228w20,z228w31,z228w58,z228w41,z228w26]]
def q223: List St:=[frontierState zpalq223 5 0x430c30c30c30c30c30c30430c30c10430c30c30c1041041041041041145dc5dc58 0x398a418820,frontierState zpalq223 5 0x430430c30c30c30c30c30c10c30c30c30c30c30c1041041041041041145dc5dc58 0x398a418900,frontierState zpalq223 5 0x430430c30c30c30c30c30410c30c10430c30c30c1041041041041041145dc5dc59 0x73148312020,frontierState zpalq223 5 0x430c30c30c30c30c30c30430c30c10430c30c30c1041041041041041077dc10418 0x398a412029,frontierState zpalq223 5 0x430c30410410410410430c30c30c30c30430c10c1041041041041041dc1dc10418 0x398a31208a,frontierState zpalq223 5 0x430c30410410410410430430c30c10430430c10c1041041041041041dc1dc10419 0x7314624102a,frontierState zpalq223 5 0x430c30430430410c10430430c30c10410c30430c10410410410410410c3dc30c39 0x7310624142b,frontierState zpalq223 5 0x430c30c30c30c30c30c30430c30c10430c30c30c1041041041041041451dd14518 0x394831202c,frontierState zpalq223 5 0x430c30410410410410430c30c30c30c30430c10c1041041041041041d84105d858 0x398a31048d,frontierState zpalq223 5 0x430430410410410410430c10c30c30c30430c10c1041041041041041d84105d859 0x7314620910d,frontierState zpalq223 5 0x430c30410410410410430c30c30c30c30430c10c1041041041041041d800760018 0x398a34048e,frontierState zpalq223 5 0x430c30410410410410430c30c30c30c30430c10c1041041041041041df60000018 0x398a24048f,frontierState zpalq223 5 0x430c30c30c30c30c30c30c30c30c30c30c30c30c1041041041041041d820820837 0x1cc312030,frontierState zpalq223 5 0x430c30410410410410430c30c30c30c30430c10c1041041041041041d820820838 0x3986240490,frontierState zpalq223 5 0x430c30430430410c10430c30c30c30c10c30430c1041041041041041d820820838 0x39862404b0,frontierState zpalq223 5 0x430c30410410410410430c30c30c30c30430c10c1041041041041041d904104118 0x3946240491,frontierState zpalq223 5 0x430c30410410410410430c30c30c30c30430c10c1041041041041041da08208218 0x3146240492,frontierState zpalq223 5 0x430c30c30c30c30c30c30430c30c10430c30c30c1041041041041040db6036db78 0x398a418913,frontierState zpalq223 5 0x430430c30c30c30c30c30c10c30c30c30c30c30c1041041041041041cf3cf20738 0x398a418834,frontierState zpalq223 5 0x430c30430430410c10430c30c30c30c10c30430c1041041041041041d75d75d758 0x3988312035]
lemma eqq223: q223 = E (S q200 9 1) true 64356335355 m228 g228 9:=by decide +kernel
def q224:=checked (T q223 16) (f228 9)
def q225:=checked (D q223 16) (f228 9)
lemma q226: Q q223 (f228 9):=qa 16 q224 q225
lemma q222: Q (S q200 9 1) (f228 10):=ex228 7 (S q200 9 1) (by decide +kernel) (rootChecked eqq223 q226)
def q227:=checked (S q200 10 1) (f228 10)
def z228w59:W:=⟨0x23bec8208,0xfffffffffffffffffffff000fff000000000000000fff000000,0x2e22e22e22e22e22e22e22e22e22e22e22e22e22e22e22e22e22e2,0xd1dd1dd1dd1dd1dd1dd1d000d1d000000000000000d1d000000,0x2e2d1dd1dd1dd1dd1dd1dd1d2e2d1d2e22e22e22e22e2d1d2e22e2,pw68,0x0,pw68⟩
def z228w60:W:=⟨0xefb208208,0xfffffffffffffff000fff000000fff000000000000000fff000000,0xf82f82f82f82f82f82f82f82f82f82f82f82f82f82f82f82f82f82,0x7d07d07d07d07d00007d00000007d00000000000000007d000000,0x7d07d07d07d07df8207df82f8207df82f82f82f82f8207df82f82,0x0,0x0,0x0⟩
def z228w61:W:=⟨0x27b249249,0xfffffffffffffff000fff000000ffffff000000000000fff000fff,0x2a32a32a32a32a32a32a32a32a32a32a32a32a32a32a32a32a32a3,0xd5cd5cd5cd5cd5c000d5c000000d5cd5c000000000000d5c000d5c,0xd5cd5cd5cd5cd5c2a3d5c2a32a3d5cd5c2a32a32a32a3d5c2a3d5c,0x0,0x0,0x0⟩
def z228w62:W:=⟨0x63b618618,0xffffffffffff000fff000ffffff000000000000ffffff000000,0x6c66c66c66c66c66c66c66c66c66c66c66c66c66c66c66c66c66c6,0x939939939939000939000939939000000000000939939000000,0x6c69399399399396c69396c69399396c66c66c66c69399396c66c6,0x0,0x0,0x0⟩
def z228w63:W:=⟨0xa3ba28a28,0xffffffffffffffffff000000fff000fff000fff000fff000000,0xa92a92a92a92a92a92a92a92a92a92a92a92a92a92a92a92a92a92,0x56d56d56d56d56d56d00000056d00056d00056d00056d000000,0xa9256d56d56d56d56d56da92a9256da9256da9256da9256da92a92,pw114,0x0,pw114⟩
def z228w64:W:=⟨0xcc0cf3cf3,0xfff000000000000fff000ffffff000fffffffffffffff000ffffff,0xd7dd7dd7dd7dd7dd7dd7dd7dd7dd7dd7dd7dd7dd7dd7dd7dd7dd7d,0x282000000000000282000282282000282282282282282000282282,pw98,0x0,pw11,pw11⟩
def zpalq229:List (List W):=[[z228w47,z228w16,z228w33,z228w3,z228w1,z228w5,z228w27,z228w8,z228w59,z228w2,z228w60,z228w61,z228w62,z228w63,z228w38,z228w40],[z228w9,z228w34,z228w13,z228w30,z228w18,z228w31,z228w21,z228w32,z228w24,z228w64,z228w41,z228w26]]
def q229: List St:=[frontierState zpalq229 5 0x430c30c30c30c30c30c30c10410c10c30c30c30410410410410410404764764118 0x398a418820,frontierState zpalq229 5 0x430c30c30c30c30c30c30c10410c10c30c30c3041041041041041040477d904118 0x398a448828,frontierState zpalq229 5 0x430c30410410410410430c30c30c30c30430c10c1041041041041041df64104118 0x398a34888a,frontierState zpalq229 5 0x430c30410410410410430c10410c10c30430c1041041041041041041df64104119 0x7314691102a,frontierState zpalq229 5 0x430c30c30c30c30c30c30c10410c10c30c30c30410410410410410404f64924938 0x398834882b,frontierState zpalq229 5 0x430c30430430410c10430c30c30c30c10c30430c10410410410410404f64924938 0x39883488ab,frontierState zpalq229 5 0x430c30430430410c10430c10410c10c10c30430410410410410410404f64924939 0x7310691142b,frontierState zpalq229 5 0x430c30c30c30c30c30c30c10410c10c30c30c3041041041041041040c76c30c318 0x394834882c,frontierState zpalq229 5 0x430c30c30c30c30c30c30c10410c10c30c30c30410410410410410414774514518 0x314834882d,frontierState zpalq229 5 0x430c30410410410410430c30c30c30c30430c10c1041041041041041d84105d858 0x398a34848e,frontierState zpalq229 5 0x430430410410410410430c10c30c30c30430c10c1041041041041041d84105d859 0x7314690904e,frontierState zpalq229 5 0x430430c30c30c30c30c30c10c30c30c30c30c30c1041041041041041145145dc58 0x314834844f,frontierState zpalq229 5 0x430c30410410410410430c30c30c30c30430c10c1041041041041041d800760018 0x398a310490,frontierState zpalq229 5 0x430c30c30c30c30c30c30c30c30c30c30c30c30c10410410410410408208768217 0x1ca418831,frontierState zpalq229 5 0x430c30410410410410430c30c30c30c30430c10c1041041041041041d81d800018 0x398a910492,frontierState zpalq229 5 0x430c30c30c30c30c30c30c30c30c30c30c30c30c1041041041041041041dc10417 0x18a448833,frontierState zpalq229 5 0x430c30410410410410430c30c30c30c30430c10c1041041041041041d820820838 0x3986910494,frontierState zpalq229 5 0x430c30430430410c10430c30c30c30c10c30430c1041041041041041d820820838 0x39869104b4,frontierState zpalq229 5 0x430c30410410410410430c30c30c30c30430c10c1041041041041041da08208218 0x3946910495,frontierState zpalq229 5 0x430c30410410410410430c30c30c30c30430c10c1041041041041041dc10410418 0x3146910496,frontierState zpalq229 5 0x430c30430430410c10430c30c30c30c10c30430c10410410410410408a28a28a38 0x39069104b7,frontierState zpalq229 5 0x430c30430430410c10430c30c30c30c10c30430c10410410410410410c30c30c38 0x31069104b8,frontierState zpalq229 5 0x430c30c30c30c30c30c30c10410c10c30c30c30410410410410410419819e79e78 0x398a41a459,frontierState zpalq229 5 0x430430c30c30c30c30c30c10c30c30c30c30c30c1041041041041041cf3cf20738 0x398a41a43a,frontierState zpalq229 5 0x430c30430430410c10430c30c30c30c10c30430c1041041041041041d75d75d758 0x398834883b]
lemma eqq229: q229 = E (S q200 11 1) true 64356335355 m228 g228 9:=by decide +kernel
def q230:=checked (T q229 9) (f228 9)
def q231:=checked (S q229 9 4) (f228 9)
def q232:=checked (S q229 13 2) (f228 9)
def q233:=checked (S q229 15 5) (f228 9)
def q234:=checked (D q229 20) (f228 9)
lemma q235: Q q229 (f228 9):=qa 9 q230 (qb 9 4 q231 (qb 13 2 q232 (qb 15 5 q233 q234)))
lemma q228: Q (S q200 11 1) (f228 10):=ex228 7 (S q200 11 1) (by decide +kernel) (rootChecked eqq229 q235)
def q236:=checked (S q200 12 8) (f228 10)
def q237:=checked (D q200 20) (f228 10)
lemma q238: Q q200 (f228 10):=qa 1 q201 (qb 1 4 q208 (qb 5 1 q209 (qb 6 1 q210 (qb 7 1 q216 (qb 8 1 q221 (qb 9 1 q222 (qb 10 1 q227 (qb 11 1 q228 (qb 12 8 q236 q237)))))))))
lemma q199: Q (S q197 1 1) (f228 11):=ex228 8 (S q197 1 1) (by decide +kernel) (rootChecked eqq200 q238)
def q239:=checked (S q197 2 1) (f228 11)
def q240:=checked (S q197 3 1) (f228 11)
def z228w65:W:=⟨0x7b07b041,0xfffffffffffffff000000000fffffffff000000000000000000fff,0xb90b90b90b90b90b90b90b90b90b90b90b90b90b90b90b90b90b9,0xf46f46f46f46f46000000000f46f46f46000000000000000000f46,0xf46f46f46f46f460b90b90b9f46f46f460b90b90b90b90b90b9f46,0x0,0x0,0x0⟩
def z228w66:W:=⟨0xec107b041,pw153,0xf39f39f39f39f39f39f39f39f39f39f39f39f39f39f39f39f39f39,0xc60000000000c60000000000c60c60c60000000000000000000c6,0xc6f39f39f390c6f39f39f390c60c60c6f39f39f39f39f39f390c6,pw102,0x0,pw102⟩
def z228w67:W:=⟨0xebae80eba,0xfffffffff000fffffffff000000000ffffffffffffffffff000,0xfc6fc6fc6fc6fc6fc6fc6fc6fc6fc6fc6fc6fc6fc6fc6fc6fc6fc6,0x39039039000039039039000000000039039039039039039000,pw148,0x0,pw16,pw16⟩
def zpalq242:List (List W):=[[z228w65,z228w11,z228w10,z228w3,z228w1,z228w6,z228w7,z228w27,z228w8,z228w66,z228w4,z228w49,z228w53,z228w0,z228w33,z228w28],[z228w13,z228w35,z228w30,z228w14,z228w16,z228w36,z228w19,z228w20,z228w31,z228w21,z228w67]]
def q242: List St:=[frontierState zpalq242 5 0x430c30c30430c30c30c30c30c30c30c10c30c30c10410410410410400f60f60839 0x8398a418820,frontierState zpalq242 5 0x430c30c30430c30c30c30c30c30c30c10c30c30c1041041041041041d820f60839 0x8398aa18829,frontierState zpalq242 5 0x430c30410410410410430c30c30c30c30430c10c1041041041041041d820f60839 0x8398aa18889,frontierState zpalq242 5 0x430c30c30430c30c30c30c30c30c30c10c30c30c10410410410410404924f64939 0x83948a1882b,frontierState zpalq242 5 0x430c30c30430c30c30c30c30c30c30c10c30c30c10410410410410408a28f68a39 0x83148a1882c,frontierState zpalq242 5 0x430c30410410410410430c30c30c30c30430c10c1041041041041041d80001d819 0x8398aa1848d,frontierState zpalq242 5 0x430c30c30c30c30c30c30c30c30c30c30c30c30c1041041041041040104105d858 0x41cc450c2e,frontierState zpalq242 5 0x430c30c30c30c30c30c30c30c30c30c30c30c30c1041041041041041041041dc18 0x398a450c2f,frontierState zpalq242 5 0x430c30410410410410430c30c30c30c30430c10c1041041041041041d81d800019 0x8398aa10490,frontierState zpalq242 5 0x430c30c30c30c30c30c30c30c30c30c30c30c30c1041041041041040105d841058 0x41cc450831,frontierState zpalq242 5 0x430c30c30c30c30c30c30c30c30c30c30c30c30c1041041041041041041dc10418 0x398a450832,frontierState zpalq242 5 0x430c30410410410410430c30c30c30c30430c10c1041041041041041df60000019 0x8398a310493,frontierState zpalq242 5 0x430c30c30c30c30c30c30c30c30c30c30c30c30c10410410410410404764104118 0x41ca418834,frontierState zpalq242 5 0x430c30c30c30c30c30c30c30c30c30c30c30c30c10410410410410408768208218 0x418a418835,frontierState zpalq242 5 0x430c30410410410410430c30c30c30c30430c10c1041041041041041d841041059 0x83994310496,frontierState zpalq242 5 0x430c30410410410410430c30c30c30c30430c10c1041041041041041d904104119 0x83954310497,frontierState zpalq242 5 0x430c30410410410410430c30c30c30c30430c10c1041041041041041da08208219 0x83154310498,frontierState zpalq242 5 0x430c30410410410410430c30c30c30c30430c10c1041041041041041dc10410419 0x73154310499,frontierState zpalq242 5 0x430c30c30430c30c30c30c30c30c30c10c30c30c1041041041041041d75d01d759 0x8398a450c5a]
lemma eqq242: q242 = E (S q197 4 1) true 64356335355 m228 g228 10:=by decide +kernel
def q243:=checked (T q242 4) (f228 10)
def q244:=checked (S q242 4 1) (f228 10)
def q245:=checked (S q242 5 1) (f228 10)
def z228w68:W:=⟨0xc30fbec3,0xfff000000000fff000000ffffffffffffffffff000000000ffffff,0x1bf1bf1bf1bf1bf1bf1bf1bf1bf1bf1bf1bf1bf1bf1bf1bf1bf1bf,0xe40000000000e40000000e40e40e40e40e40e40000000000e40e40,0xe401bf1bf1bfe401bf1bfe40e40e40e40e40e401bf1bf1bfe40e40,0x0,0x0,0x0⟩
def zpalq247:List (List W):=[[z228w68,z228w33,z228w11,z228w3,z228w4,z228w1,z228w7,z228w27,z228w8,z228w37,z228w38,z228w40,z228w66,z228w49,z228w53,z228w13],[z228w30,z228w14,z228w16,z228w36,z228w20,z228w31,z228w21,z228w41,z228w67]]
def q247: List St:=[frontierState zpalq247 5 0x430430c30430c30c30c30c10c30c30c10c30c30c10410410410410401861f7d879 0x8398a418820,frontierState zpalq247 5 0x430430c30c30c30c30c30c10c30c30c30c30c30c1041041041041040105d85d858 0x41cc520829,frontierState zpalq247 5 0x430c30410410410410430c30c30c30c30430c10c1041041041041041d84105d858 0x41cc4188aa,frontierState zpalq247 5 0x430430410410410410430c10c30c30c30430c10c1041041041041041d84105d859 0x8398831142a,frontierState zpalq247 5 0x430430c30c30c30c30c30c10c30c30c30c30c30c1041041041041041145145dc58 0x398a41882b,frontierState zpalq247 5 0x430c30c30430c30c30c30c30c30c30c10c30c30c1041041041041041d820f60838 0x41cc41844c,frontierState zpalq247 5 0x430c30410410410410430c30c30c30c30430c10c1041041041041041d820f60838 0x41cc4184ac,frontierState zpalq247 5 0x430c30c30430c30c30c30c30c30c30c10c30c30c10410410410410404924f64938 0x41ca41844d,frontierState zpalq247 5 0x430c30c30430c30c30c30c30c30c30c10c30c30c10410410410410408a28f68a38 0x418a41844e,frontierState zpalq247 5 0x430c30410410410410430c30c30c30c30430c10c1041041041041041d81d800018 0x41cc4104af,frontierState zpalq247 5 0x430c30c30c30c30c30c30c30c30c30c30c30c30c1041041041041041041dc10417 0x1cc520830,frontierState zpalq247 5 0x430c30410410410410430c30c30c30c30430c10c1041041041041041df60000018 0x41cc3104b1,frontierState zpalq247 5 0x430c30c30c30c30c30c30c30c30c30c30c30c30c10410410410410404764104117 0x20e518832,frontierState zpalq247 5 0x430c30c30c30c30c30c30c30c30c30c30c30c30c10410410410410408768208217 0x20c518833,frontierState zpalq247 5 0x430c30410410410410430c30c30c30c30430c10c1041041041041041d904104118 0x41c83104b4,frontierState zpalq247 5 0x430c30410410410410430c30c30c30c30430c10c1041041041041041da08208218 0x41883104b5,frontierState zpalq247 5 0x430c30410410410410430c30c30c30c30430c10c1041041041041041dc10410418 0x39883104b6,frontierState zpalq247 5 0x430430c30c30c30c30c30c10c30c30c30c30c30c1041041041041041cf3cf20738 0x41cc520c57,frontierState zpalq247 5 0x430c30c30430c30c30c30c30c30c30c10c30c30c1041041041041041d75d01d758 0x41cc520c38]
lemma eqq247: q247 = E (S q242 6 1) true 64356335355 m228 g228 9:=by decide +kernel
def q248:=checked (T q247 8) (f228 9)
def q249:=checked (S q247 8 3) (f228 9)
def q250:=checked (S q247 11 1) (f228 9)
def z228w69:W:=⟨0x27b27b249,0xfffffffffffffff000fff000fffffffff000000000000fff000fff,0x2bb2bb2bb2bb2bb2bb2bb2bb2bb2bb2bb2bb2bb2bb2bb2bb2bb2bb,0xd44d44d44d44d44000d44000d44d44d44000000000000d44000d44,0xd44d44d44d44d442bbd442bbd44d44d442bb2bb2bb2bbd442bbd44,0x0,0x0,0x0⟩
def zpalq252:List (List W):=[[z228w69,z228w16,z228w33,z228w3,z228w1,z228w27,z228w8,z228w11,z228w59,z228w60,z228w62,z228w63,z228w38,z228w40,z228w66,z228w53],[z228w13,z228w30,z228w31,z228w21,z228w64,z228w41,z228w67]]
def q252: List St:=[frontierState zpalq252 5 0x430c30c30c30c30c30c30c10410c10c30c30c30410410410410410404f64f64937 0x18a418820,frontierState zpalq252 5 0x430c30c30430c30c30c30c30c30c30c10c30c30c10410410410410404f64f64937 0x18a4188e0,frontierState zpalq252 5 0x430c30c30430c30c30c30c10410c10c10c30c30410410410410410404f64f64938 0x3148311c20,frontierState zpalq252 5 0x430c30c30c30c30c30c30c10410c10c30c30c3041041041041041040477d904117 0x18a438828,frontierState zpalq252 5 0x430c30410410410410430c30c30c30c30430c10c1041041041041041df64104117 0x18a338889,frontierState zpalq252 5 0x430c30410410410410430c10410c10c30430c1041041041041041041df64104118 0x3146711029,frontierState zpalq252 5 0x430c30c30c30c30c30c30c10410c10c30c30c3041041041041041040c76c30c317 0x18833882a,frontierState zpalq252 5 0x430c30c30c30c30c30c30c10410c10c30c30c30410410410410410414774514517 0x14833882b,frontierState zpalq252 5 0x430c30410410410410430c30c30c30c30430c10c1041041041041041d84105d857 0x18a33848c,frontierState zpalq252 5 0x430430410410410410430c10c30c30c30430c10c1041041041041041d84105d858 0x314670904c,frontierState zpalq252 5 0x430430c30c30c30c30c30c10c30c30c30c30c30c1041041041041041145145dc57 0x14833844d,frontierState zpalq252 5 0x430c30c30430c30c30c30c30c30c30c10c30c30c1041041041041041d820f60837 0x18a3104ee,frontierState zpalq252 5 0x430c30410410410410430c30c30c30c30430c10c1041041041041041d820f60837 0x18a31048e,frontierState zpalq252 5 0x430c30c30430c30c30c30c30c30c30c10c30c30c10410410410410408a28f68a37 0x1883104ef,frontierState zpalq252 5 0x430c30410410410410430c30c30c30c30430c10c1041041041041041d81d800017 0x18a710490,frontierState zpalq252 5 0x430c30c30c30c30c30c30c30c30c30c30c30c30c1041041041041041041dc10416 0xa438831,frontierState zpalq252 5 0x430c30410410410410430c30c30c30c30430c10c1041041041041041da08208217 0x186710492,frontierState zpalq252 5 0x430c30410410410410430c30c30c30c30430c10c1041041041041041dc10410417 0x146710493,frontierState zpalq252 5 0x430c30c30c30c30c30c30c10410c10c30c30c30410410410410410419819e79e77 0x18a419c54,frontierState zpalq252 5 0x430430c30c30c30c30c30c10c30c30c30c30c30c1041041041041041cf3cf20737 0x18a419c35,frontierState zpalq252 5 0x430c30c30430c30c30c30c30c30c30c10c30c30c1041041041041041d75d01d757 0x18a418836]
lemma eqq252: q252 = E (S q247 12 1) true 64356335355 m228 g228 8:=by decide +kernel
def q253:=checked (T q252 19) (f228 8)
def q254:=checked (D q252 19) (f228 8)
lemma q255: Q q252 (f228 8):=qa 19 q253 q254
lemma q251: Q (S q247 12 1) (f228 9):=ex228 6 (S q247 12 1) (by decide +kernel) (rootChecked eqq252 q255)
def q256:=checked (D q247 13) (f228 9)
lemma q257: Q q247 (f228 9):=qa 8 q248 (qb 8 3 q249 (qb 11 1 q250 (qb 12 1 q251 q256)))
lemma q246: Q (S q242 6 1) (f228 10):=ex228 7 (S q242 6 1) (by decide +kernel) (rootChecked eqq247 q257)
def q258:=checked (S q242 7 2) (f228 10)
def z228w70:W:=⟨0xc3efb0c3,0xfff000000000fffffffffffffffffffff000fff000000000ffffff,0x1f91f91f91f91f91f91f91f91f91f91f91f91f91f91f91f91f91f9,0xe06000000000e06e06e06e06e06e06e06000e06000000000e06e06,0xe061f91f91f9e06e06e06e06e06e06e061f9e061f91f91f9e06e06,0x0,0x0,0x0⟩
def z228w71:W:=⟨0xec2ec2082,0xfff000000000000fffffffff000000000000fff000000000fff000,0xfe8fe8fe8fe8fe8fe8fe8fe8fe8fe8fe8fe8fe8fe8fe8fe8fe8fe8,0x17000000000000017017017000000000000017000000000017000,0x17fe8fe8fe8fe8017017017fe8fe8fe8fe8017fe8fe8fe8017fe8,0x0,0x0,0x0⟩
def z228w72:W:=⟨0x28aeca28a,0xfff000fffffffff000fff000000fff000000ffffff000,0x3ea3ea3ea3ea3ea3ea3ea3ea3ea3ea3ea3ea3ea3ea3ea3ea3ea3ea,0xc15000c15c15c15000c15000000c15000000c15c15000,0x3ea3ea3eac153eac15c15c153eac153ea3eac153ea3eac15c153ea,pw34,0x0,pw34⟩
def z228w73:W:=⟨0x8a2ee28a2,pw154,0x9f89f89f89f89f89f89f89f89f89f89f89f89f89f89f89f89f89f8,0x607000000000607607607000000000607607607000000607000,0x9f86079f89f89f86076076079f89f89f86076076079f89f86079f8,0x0,0x0,0x0⟩
def z228w74:W:=⟨0xe79039e79,0xfffffffffffffff000000000ffffffffffff000fffffffff000fff,0xe17e17e17e17e17e17e17e17e17e17e17e17e17e17e17e17e17e17,0x1e81e81e81e81e80000000001e81e81e81e80001e81e81e80001e8,pw93,0x0,pw9,pw9⟩
def zpalq260:List (List W):=[[z228w70,z228w35,z228w11,z228w10,z228w4,z228w1,z228w7,z228w27,z228w8,z228w37,z228w71,z228w72,z228w73,z228w66,z228w49,z228w53],[z228w0,z228w28,z228w14,z228w36,z228w20,z228w31,z228w21,z228w74,z228w67]]
def q260: List St:=[frontierState zpalq260 5 0x430c30c30430c30c30c30c30c10430c10c30c30c1041041041041040187df61879 0x8398a418820,frontierState zpalq260 5 0x430c30c30c30c30c30c30c30c10430c30c30c30c1041041041041040105d85d858 0x41cc520829,frontierState zpalq260 5 0x430c30410410410410430c30c30c30c30430c10c1041041041041041d85d841058 0x41cc4188aa,frontierState zpalq260 5 0x430c30410410410410430c30c10430c30430c10c1041041041041041d85d841059 0x8398831142a,frontierState zpalq260 5 0x430c30c30c30c30c30c30c30c10430c30c30c30c1041041041041040515d945158 0x41ca41882b,frontierState zpalq260 5 0x430c30c30c30c30c30c30c30c10430c30c30c30c1041041041041041145dc51458 0x398a41882c,frontierState zpalq260 5 0x430c30c30430c30c30c30c30c30c30c10c30c30c1041041041041041d820f60838 0x41cc41844d,frontierState zpalq260 5 0x430c30410410410410430c30c30c30c30430c10c1041041041041041d820f60838 0x41cc4184ad,frontierState zpalq260 5 0x430c30c30430c30c30c30c30c30c30c10c30c30c10410410410410404924f64938 0x41ca41844e,frontierState zpalq260 5 0x430c30c30430c30c30c30c30c30c30c10c30c30c10410410410410408a28f68a38 0x418a41844f,frontierState zpalq260 5 0x430c30410410410410430c30c30c30c30430c10c1041041041041041d80001d818 0x41cc4104b0,frontierState zpalq260 5 0x430c30c30c30c30c30c30c30c30c30c30c30c30c1041041041041041041041dc17 0x1cc520831,frontierState zpalq260 5 0x430c30410410410410430c30c30c30c30430c10c1041041041041041df60000018 0x41cc3104b2,frontierState zpalq260 5 0x430c30c30c30c30c30c30c30c30c30c30c30c30c10410410410410408768208217 0x20c518833,frontierState zpalq260 5 0x430c30410410410410430c30c30c30c30430c10c1041041041041041d904104118 0x41c83104b4,frontierState zpalq260 5 0x430c30410410410410430c30c30c30c30430c10c1041041041041041da08208218 0x41883104b5,frontierState zpalq260 5 0x430c30410410410410430c30c30c30c30430c10c1041041041041041dc10410418 0x39883104b6,frontierState zpalq260 5 0x430c30c30c30c30c30c30c30c10430c30c30c30c1041041041041041cf2073cf38 0x41cc520c57,frontierState zpalq260 5 0x430c30c30430c30c30c30c30c30c30c10c30c30c1041041041041041d75d01d758 0x41cc520c38]
lemma eqq260: q260 = E (S q242 9 1) true 64356335355 m228 g228 9:=by decide +kernel
def q261:=checked (T q260 13) (f228 9)
def q262:=checked (D q260 13) (f228 9)
lemma q263: Q q260 (f228 9):=qa 13 q261 q262
lemma q259: Q (S q242 9 1) (f228 10):=ex228 7 (S q242 9 1) (by decide +kernel) (rootChecked eqq260 q263)
def q264:=checked (S q242 10 2) (f228 10)
def zpalq266:List (List W):=[[z228w69,z228w16,z228w10,z228w3,z228w1,z228w6,z228w27,z228w8,z228w11,z228w59,z228w60,z228w62,z228w63,z228w66,z228w53,z228w0],[z228w13,z228w30,z228w19,z228w31,z228w21,z228w64,z228w67]]
def q266: List St:=[frontierState zpalq266 5 0x430c30c30c30c30c30c30c10410c10c30c30c30410410410410410404f64f64938 0x398a418820,frontierState zpalq266 5 0x430c30c30430c30c30c30c30c30c30c10c30c30c10410410410410404f64f64938 0x398a418900,frontierState zpalq266 5 0x430c30c30430c30c30c30c10410c10c10c30c30410410410410410404f64f64939 0x73148312020,frontierState zpalq266 5 0x430c30c30c30c30c30c30c10410c10c30c30c3041041041041041040477d904118 0x398a412029,frontierState zpalq266 5 0x430c30410410410410430c30c30c30c30430c10c1041041041041041df64104118 0x398a31208a,frontierState zpalq266 5 0x430c30410410410410430c10410c10c30430c1041041041041041041df64104119 0x7314624102a,frontierState zpalq266 5 0x430c30c30c30c30c30c30c10410c10c30c30c3041041041041041040c76c30c318 0x394831202b,frontierState zpalq266 5 0x430c30c30c30c30c30c30c10410c10c30c30c30410410410410410414774514518 0x314831202c,frontierState zpalq266 5 0x430c30c30430c30c30c30c30c30c30c10c30c30c1041041041041041d820f60838 0x398a31050d,frontierState zpalq266 5 0x430c30410410410410430c30c30c30c30430c10c1041041041041041d820f60838 0x398a31048d,frontierState zpalq266 5 0x430c30c30430c30c30c30c30c30c30c10c30c30c10410410410410408a28f68a38 0x394831050e,frontierState zpalq266 5 0x430c30410410410410430c30c30c30c30430c10c1041041041041041d80001d818 0x398a34048f,frontierState zpalq266 5 0x430c30410410410410430c30c30c30c30430c10c1041041041041041d81d800018 0x398a240490,frontierState zpalq266 5 0x430c30c30c30c30c30c30c30c30c30c30c30c30c1041041041041041041dc10417 0x18a412031,frontierState zpalq266 5 0x430c30410410410410430c30c30c30c30430c10c1041041041041041d841041058 0x3986240492,frontierState zpalq266 5 0x430c30410410410410430c30c30c30c30430c10c1041041041041041da08208218 0x3946240493,frontierState zpalq266 5 0x430c30410410410410430c30c30c30c30430c10c1041041041041041dc10410418 0x3146240494,frontierState zpalq266 5 0x430c30c30c30c30c30c30c10410c10c30c30c30410410410410410419819e79e78 0x398a418915,frontierState zpalq266 5 0x430c30c30430c30c30c30c30c30c30c10c30c30c1041041041041041d75d01d758 0x398a418836]
lemma eqq266: q266 = E (S q242 12 1) true 64356335355 m228 g228 9:=by decide +kernel
def q267:=checked (T q266 13) (f228 9)
def q268:=checked (D q266 13) (f228 9)
lemma q269: Q q266 (f228 9):=qa 13 q267 q268
lemma q265: Q (S q242 12 1) (f228 10):=ex228 7 (S q242 12 1) (by decide +kernel) (rootChecked eqq266 q269)
def q270:=checked (D q242 13) (f228 10)
lemma q271: Q q242 (f228 10):=qa 4 q243 (qb 4 1 q244 (qb 5 1 q245 (qb 6 1 q246 (qb 7 2 q258 (qb 9 1 q259 (qb 10 2 q264 (qb 12 1 q265 q270)))))))
lemma q241: Q (S q197 4 1) (f228 11):=ex228 8 (S q197 4 1) (by decide +kernel) (rootChecked eqq242 q271)
def zpalq273:List (List W):=[[z228w49,z228w5,z228w10,z228w3,z228w4,z228w1,z228w6,z228w27,z228w8,z228w53,z228w7,z228w15,z228w11,z228w18,z228w23,z228w32],[z228w33,z228w28,z228w35,z228w29,z228w30,z228w16,z228w36,z228w17]]
def q273: List St:=[frontierState zpalq273 5 0x430c30430430410c10430c30c30c30c10c30430c10410410410410404924f64939 0x8398a418820,frontierState zpalq273 5 0x430c30430430410c10430c30c30c30c10c30430c10410410410410408a28f68a39 0x8518a418829,frontierState zpalq273 5 0x430c30430430410c10430c30c30c30c10c30430c10410410410410400f60820839 0x83a8c51898b,frontierState zpalq273 5 0x430c30430430410c10430c30c30c30c10c30430c1041041041041041d820820839 0x83a8c41898d,frontierState zpalq273 5 0x430c30430430410c10430c30c30c30c10c30430c10410410410410404924924939 0x8398a41898e,frontierState zpalq273 5 0x430c30430430410c10430c30c30c30c10c30430c10410410410410408a28a28a39 0x8518a41898f,frontierState zpalq273 5 0x430c30430430410c10430c30c30c30c10c30430c1041041041041040104105d859 0x83a8a418590,frontierState zpalq273 5 0x430c30430430410c10430c30c30c30c10c30430c1041041041041041041041dc19 0x7518a418591,frontierState zpalq273 5 0x430c30430430410c10430c30c30c30c10c30430c1041041041041040105d841059 0x83a8a410592,frontierState zpalq273 5 0x430c30430430410c10430c30c30c30c10c30430c1041041041041040411d904119 0x8398a410593,frontierState zpalq273 5 0x430c30430430410c10430c30c30c30c10c30430c1041041041041041041dc10419 0x7518a410594,frontierState zpalq273 5 0x430c30430430410c10430c30c30c30c10c30430c10410410410410404764104119 0x8398a310595,frontierState zpalq273 5 0x430c30430430410c10430c30c30c30c10c30430c10410410410410408768208219 0x8518a310596,frontierState zpalq273 5 0x430c30430430410c10430c30c30c30c10c30430c10410410410410410770410419 0x7518a310597]
lemma eqq273: q273 = E (S q197 5 1) true 64356335355 m228 g228 10:=by decide +kernel
def q274:=checked (T q273 1) (f228 10)
def q275:=checked (S q273 1 1) (f228 10)
def q276:=checked (S q273 2 4) (f228 10)
def zpalq278:List (List W):=[[z228w39,z228w33,z228w11,z228w3,z228w4,z228w1,z228w7,z228w27,z228w8,z228w37,z228w5,z228w40,z228w49,z228w53,z228w18,z228w23],[z228w32,z228w30,z228w16,z228w36,z228w41]]
def q278: List St:=[frontierState zpalq278 5 0x430430430430410c10430c10c30c30c10c30430c1041041041041040186187d879 0x8398a418820,frontierState zpalq278 5 0x430430430430410c10430c10c30c30c10c30430c1041041041041040105d85d859 0x8398a450829,frontierState zpalq278 5 0x430430430430410c10430c10c30c30c10c30430c1041041041041041145145dc59 0x7314835082b,frontierState zpalq278 5 0x430c30430430410c10430c30c30c30c10c30430c10410410410410404924f64938 0x41ca41a82c,frontierState zpalq278 5 0x430c30430430410c10430c30c30c30c10c30430c10410410410410408a28f68a38 0x418a41a82d,frontierState zpalq278 5 0x430c30430430410c10430c30c30c30c10c30430c1041041041041041d820820838 0x41cc41882e,frontierState zpalq278 5 0x430c30430430410c10430c30c30c30c10c30430c10410410410410404924924938 0x41ca41882f,frontierState zpalq278 5 0x430c30430430410c10430c30c30c30c10c30430c10410410410410408a28a28a38 0x418a418830,frontierState zpalq278 5 0x430c30430430410c10430c30c30c30c10c30430c1041041041041041041dc10418 0x398a450831,frontierState zpalq278 5 0x430c30430430410c10430c30c30c30c10c30430c10410410410410404764104118 0x41ca350832,frontierState zpalq278 5 0x430c30430430410c10430c30c30c30c10c30430c10410410410410408768208218 0x418a350833,frontierState zpalq278 5 0x430430430430410c10430c10c30c30c10c30430c1041041041041041cf3cf20739 0x8398a41a854]
lemma eqq278: q278 = E (S q273 6 1) true 64356335355 m228 g228 9:=by decide +kernel
def q279:=checked (T q278 9) (f228 9)
def q280:=checked (D q278 9) (f228 9)
lemma q281: Q q278 (f228 9):=qa 9 q279 q280
lemma q277: Q (S q273 6 1) (f228 10):=ex228 7 (S q273 6 1) (by decide +kernel) (rootChecked eqq278 q281)
def q282:=checked (S q273 7 4) (f228 10)
def q283:=checked (D q273 11) (f228 10)
lemma q284: Q q273 (f228 10):=qa 1 q274 (qb 1 1 q275 (qb 2 4 q276 (qb 6 1 q277 (qb 7 4 q282 q283))))
lemma q272: Q (S q197 5 1) (f228 11):=ex228 8 (S q197 5 1) (by decide +kernel) (rootChecked eqq273 q284)
def q286: List St:=E (S q197 6 1) true 64356335355 m228 g228 10
def q287:=checked (T q286 9) (f228 10)
def q288:=checked (D q286 9) (f228 10)
lemma q289: Q q286 (f228 10):=qa 9 q287 q288
lemma q285: Q (S q197 6 1) (f228 11):=ex228 8 (S q197 6 1) (by decide +kernel) q289
def zpalq291:List (List W):=[[z228w52,z228w1,z228w10,z228w3,z228w4,z228w5,z228w6,z228w7,z228w8,z228w53,z228w0,z228w34,z228w28,z228w13,z228w30,z228w14],[z228w18,z228w19,z228w20,z228w21,z228w24,z228w26]]
def q291: List St:=[frontierState zpalq291 5 0x430c30410410410410430c30c30c30c30430c10c1041041041041041da08768219 0x8398a418820,frontierState zpalq291 5 0x430c30430430410c10430c30c30c30c10c30430c10410410410410408a28f68a39 0x839824188a9,frontierState zpalq291 5 0x430c30410410410410430c30c30c30c30430c10c1041041041041041d80001d819 0x8398a41ac2a,frontierState zpalq291 5 0x430c30c30c30c30c30c30c30c30c30c30c30c30c1041041041041041041041dc18 0x398a120d6c,frontierState zpalq291 5 0x430c30410410410410430c30c30c30c30430c10c1041041041041041d81d800019 0x8398a412c2d,frontierState zpalq291 5 0x430c30c30c30c30c30c30c30c30c30c30c30c30c1041041041041041041dc10418 0x398a12096e,frontierState zpalq291 5 0x430c30410410410410430c30c30c30c30430c10c1041041041041041df60000019 0x8398a312c2f,frontierState zpalq291 5 0x430c30410410410410430c30c30c30c30430c10c1041041041041041d820820839 0x83988312c30,frontierState zpalq291 5 0x430c30430430410c10430c30c30c30c10c30430c1041041041041041d820820839 0x83988312cb0,frontierState zpalq291 5 0x430c30410410410410430c30c30c30c30430c10c1041041041041041d841041059 0x83948312c31,frontierState zpalq291 5 0x430c30410410410410430c30c30c30c30430c10c1041041041041041d904104119 0x83148312c32,frontierState zpalq291 5 0x430c30410410410410430c30c30c30c30430c10c1041041041041041dc10410419 0x73148312c33,frontierState zpalq291 5 0x430c30430430410c10430c30c30c30c10c30430c10410410410410410c30c30c39 0x73048312cb4,frontierState zpalq291 5 0x430c30430430410c10430c30c30c30c10c30430c1041041041041041d75d75d759 0x83982418975]
lemma eqq291: q291 = E (S q197 7 1) true 64356335355 m228 g228 10:=by decide +kernel
def q292:=checked (T q291 2) (f228 10)
def q293:=checked (S q291 2 3) (f228 10)
def q294:=checked (D q291 5) (f228 10)
lemma q295: Q q291 (f228 10):=qa 2 q292 (qb 2 3 q293 q294)
lemma q290: Q (S q197 7 1) (f228 11):=ex228 8 (S q197 7 1) (by decide +kernel) (rootChecked eqq291 q295)
def q296:=checked (S q197 8 1) (f228 11)
def z228w75:W:=⟨0xc3ec30c3,0xfff000000000ffffffffffff000000fff000fff000000000ffffff,0x1e91e91e91e91e91e91e91e91e91e91e91e91e91e91e91e91e91e9,0xe16000000000e16e16e16e16000000e16000e16000000000e16e16,0xe161e91e91e9e16e16e16e161e91e9e161e9e161e91e91e9e16e16,0x0,0x0,0x0⟩
def zpalq298:List (List W):=[[z228w37,z228w35,z228w2,z228w4,z228w1,z228w5,z228w7,z228w27,z228w8,z228w71,z228w10,z228w75,z228w72,z228w73,z228w0,z228w28],[z228w9,z228w34,z228w14,z228w36,z228w18,z228w20,z228w31,z228w21,z228w23,z228w32,z228w24,z228w74,z228w26]]
def q298: List St:=[frontierState zpalq298 5 0x430c30c30c30c30c30c30c30c10430c30c30c30c1041041041041040105d85d859 0x8398a418820,frontierState zpalq298 5 0x430c30410410410410430c30c30c30c30430c10c1041041041041041d85d841059 0x8398a312889,frontierState zpalq298 5 0x430c30410410410410430c30c10430c30430c10c1041041041041041d85d84105a 0x1073146251029,frontierState zpalq298 5 0x430c30430430410c10430c30c10430c10c30430c1041041041041040187d86187a 0x107310625142b,frontierState zpalq298 5 0x430c30c30c30c30c30c30c30c10430c30c30c30c1041041041041040515d945159 0x8394831282c,frontierState zpalq298 5 0x430c30c30c30c30c30c30c30c10430c30c30c30c1041041041041041145dc51459 0x7314831282d,frontierState zpalq298 5 0x430c30410410410410430c30c30c30c30430c10c1041041041041041d80001d819 0x8398a31048e,frontierState zpalq298 5 0x430c30c30c30c30c30c30c30c30c30c30c30c30c1041041041041041041041dc18 0x398a41882f,frontierState zpalq298 5 0x430c30410410410410430c30c30c30c30430c10c1041041041041041d800760019 0x8398a350490,frontierState zpalq298 5 0x430c30c30c30c30c30c30c30c30c30c30c30c30c10410410410410408208768218 0x418a41a831,frontierState zpalq298 5 0x430c30410410410410430c30c30c30c30430c10c1041041041041041df60000019 0x8398a250492,frontierState zpalq298 5 0x430c30c30c30c30c30c30c30c30c30c30c30c30c10410410410410408768208218 0x418a412833,frontierState zpalq298 5 0x430c30c30c30c30c30c30c30c30c30c30c30c30c1041041041041041d820820838 0x41cc312834,frontierState zpalq298 5 0x430c30410410410410430c30c30c30c30430c10c1041041041041041d820820839 0x83986250494,frontierState zpalq298 5 0x430c30430430410c10430c30c30c30c10c30430c1041041041041041d820820839 0x839862504b4,frontierState zpalq298 5 0x430c30410410410410430c30c30c30c30430c10c1041041041041041d904104119 0x83946250495,frontierState zpalq298 5 0x430c30410410410410430c30c30c30c30430c10c1041041041041041da08208219 0x83146250496,frontierState zpalq298 5 0x430c30410410410410430c30c30c30c30430c10c1041041041041041dc10410419 0x73146250497,frontierState zpalq298 5 0x430c30430430410c10430c30c30c30c10c30430c10410410410410404924924939 0x839062504b8,frontierState zpalq298 5 0x430c30430430410c10430c30c30c30c10c30430c10410410410410408a28a28a39 0x831062504b9,frontierState zpalq298 5 0x430c30430430410c10430c30c30c30c10c30430c10410410410410410c30c30c39 0x731062504ba,frontierState zpalq298 5 0x430c30c30c30c30c30c30c30c10430c30c30c30c1041041041041041cf2073cf39 0x8398a41895b,frontierState zpalq298 5 0x430c30430430410c10430c30c30c30c10c30430c1041041041041041d75d75d759 0x8398831283c]
lemma eqq298: q298 = E (S q197 9 1) true 64356335355 m228 g228 10:=by decide +kernel
def q299:=checked (T q298 5) (f228 10)
def q300:=checked (S q298 5 3) (f228 10)
def q301:=checked (S q298 8 3) (f228 10)
def q302:=checked (S q298 11 10) (f228 10)
def q303:=checked (D q298 21) (f228 10)
lemma q304: Q q298 (f228 10):=qa 5 q299 (qb 5 3 q300 (qb 8 3 q301 (qb 11 10 q302 q303)))
lemma q297: Q (S q197 9 1) (f228 11):=ex228 8 (S q197 9 1) (by decide +kernel) (rootChecked eqq298 q304)
def q305:=checked (S q197 10 1) (f228 11)
def q307: List St:=E (S q197 11 1) true 64356335355 m228 g228 10
def q308:=checked (T q307 5) (f228 10)
def q309:=checked (D q307 5) (f228 10)
lemma q310: Q q307 (f228 10):=qa 5 q308 q309
lemma q306: Q (S q197 11 1) (f228 11):=ex228 8 (S q197 11 1) (by decide +kernel) q310
def q311:=checked (S q197 12 1) (f228 11)
def z228w76:W:=⟨0xefb041041,pw156,0xfa1fa1fa1fa1fa1fa1fa1fa1fa1fa1fa1fa1fa1fa1fa1fa1fa1fa1,0x5e05e05e05e05e00000000000000005e00000000000000000005e,0x5e05e05e05e05efa1fa1fa1fa1fa105efa1fa1fa1fa1fa1fa105e,pw77,0x0,pw77⟩
def z228w77:W:=⟨0x47b451451,0xfffffffffffffff000000000fff000fff000000000fff000000fff,0x4e54e54e54e54e54e54e54e54e54e54e54e54e54e54e54e54e54e5,0xb1ab1ab1ab1ab1a000000000b1a000b1a000000000b1a000000b1a,0xb1ab1ab1ab1ab1a4e54e54e5b1a4e5b1a4e54e54e5b1a4e54e5b1a,0x0,0x0,0x0⟩
def z228w78:W:=⟨0x87b861861,0xffffffffffffffffff000000000000ffffff000fff000000000fff,0x8b18b18b18b18b18b18b18b18b18b18b18b18b18b18b18b18b18b1,0x74e74e74e74e74e74e00000000000074e74e00074e00000000074e,0x74e74e74e74e74e74e8b18b18b18b174e74e8b174e8b18b18b174e,pw13,0x0,pw13⟩
def z228w79:W:=⟨0xe80ebaeba,0xfffffffffffffff000ffffffffffffffffff000,0xf5ef5ef5ef5ef5ef5ef5ef5ef5ef5ef5ef5ef5ef5ef5ef5ef5ef5e,0xa10a10a10a10a10000a10a10a10a10a10a1000,pw147,0x0,pw10,pw10⟩
def zpalq313:List (List W):=[[z228w65,z228w15,z228w10,z228w3,z228w1,z228w6,z228w7,z228w27,z228w8,z228w76,z228w2,z228w61,z228w77,z228w78,z228w0,z228w33],[z228w9,z228w12,z228w34,z228w13,z228w35,z228w19,z228w20,z228w31,z228w21,z228w79]]
def q313: List St:=[frontierState zpalq313 5 0x430c30c30c30c30c10430c30c30c30c30c30430c10410410410410400f60f60839 0x8398a418820,frontierState zpalq313 5 0x430c30c30c30c30c10430c30c30c30c30c30430c1041041041041041df60820839 0x8398a350829,frontierState zpalq313 5 0x430c30410410410410430c30c30c30c30430c10c1041041041041041df60820839 0x8398a350889,frontierState zpalq313 5 0x430c30c30c30c30c10430c30c30c30c30c30430c10410410410410404f64924939 0x8394835082b,frontierState zpalq313 5 0x430c30c30c30c30c10430c30c30c30c30c30430c10410410410410408f68a28a39 0x8314835082c,frontierState zpalq313 5 0x430c30c30c30c30c10430c30c30c30c30c30430c10410410410410410f70c30c39 0x7314835082d,frontierState zpalq313 5 0x430c30410410410410430c30c30c30c30430c10c1041041041041041d80001d819 0x8398a35048e,frontierState zpalq313 5 0x430c30c30c30c30c30c30c30c30c30c30c30c30c1041041041041040104105d858 0x41cc41a82f,frontierState zpalq313 5 0x430c30410410410410430c30c30c30c30430c10c1041041041041041d800760019 0x8398a310490,frontierState zpalq313 5 0x430c30c30c30c30c30c30c30c30c30c30c30c30c10410410410410404104764118 0x41ca418831,frontierState zpalq313 5 0x430c30c30c30c30c30c30c30c30c30c30c30c30c10410410410410408208768218 0x418a418832,frontierState zpalq313 5 0x430c30410410410410430c30c30c30c30430c10c1041041041041041d81d800019 0x8398aa10493,frontierState zpalq313 5 0x430c30c30c30c30c30c30c30c30c30c30c30c30c1041041041041040105d841058 0x41cc450834,frontierState zpalq313 5 0x430c30410410410410430c30c30c30c30430c10c1041041041041041d841041059 0x83986a10495,frontierState zpalq313 5 0x430c30410410410410430c30c30c30c30430c10c1041041041041041d904104119 0x83946a10496,frontierState zpalq313 5 0x430c30410410410410430c30c30c30c30430c10c1041041041041041da08208219 0x83146a10497,frontierState zpalq313 5 0x430c30410410410410430c30c30c30c30430c10c1041041041041041dc10410419 0x73146a10498,frontierState zpalq313 5 0x430c30c30c30c30c10430c30c30c30c30c30430c1041041041041041d01d75d759 0x8398a41a859]
lemma eqq313: q313 = E (S q197 13 1) true 64356335355 m228 g228 10:=by decide +kernel
def q314:=checked (T q313 7) (f228 10)
def z228w80:W:=⟨0xfb0c3ec3,0xfffffffffffffff000000fff000000fffffffff000000000ffffff,pw91,0xe50e50e50e50e50000000e50000000e50e50e50000000000e50e50,0xe50e50e50e50e501af1afe501af1afe50e50e501af1af1afe50e50,0x0,0x0,0x0⟩
def zpalq316:List (List W):=[[z228w80,z228w33,z228w15,z228w2,z228w3,z228w1,z228w7,z228w27,z228w8,z228w37,z228w38,z228w40,z228w76,z228w61,z228w77,z228w78],[z228w9,z228w12,z228w34,z228w13,z228w20,z228w31,z228w21,z228w41,z228w79]]
def q316: List St:=[frontierState zpalq316 5 0x430430c30c30c30c10430c10c30c30c30c30430c10410410410410401f6187d879 0x8398a418820,frontierState zpalq316 5 0x430430c30c30c30c30c30c10c30c30c30c30c30c1041041041041040105d85d858 0x41cc518829,frontierState zpalq316 5 0x430c30410410410410430c30c30c30c30430c10c1041041041041041d84105d858 0x41cc4188aa,frontierState zpalq316 5 0x430430410410410410430c10c30c30c30430c10c1041041041041041d84105d859 0x8398831142a,frontierState zpalq316 5 0x430430c30c30c30c30c30c10c30c30c30c30c30c1041041041041041145145dc58 0x398a41882b,frontierState zpalq316 5 0x430c30c30c30c30c10430c30c30c30c30c30430c1041041041041041df60820838 0x41cc41844c,frontierState zpalq316 5 0x430c30410410410410430c30c30c30c30430c10c1041041041041041df60820838 0x41cc4184ac,frontierState zpalq316 5 0x430c30c30c30c30c10430c30c30c30c30c30430c10410410410410404f64924938 0x41ca41844d,frontierState zpalq316 5 0x430c30c30c30c30c10430c30c30c30c30c30430c10410410410410408f68a28a38 0x418a41844e,frontierState zpalq316 5 0x430c30c30c30c30c10430c30c30c30c30c30430c10410410410410410f70c30c38 0x398a41844f,frontierState zpalq316 5 0x430c30410410410410430c30c30c30c30430c10c1041041041041041d800760018 0x41cc4104b0,frontierState zpalq316 5 0x430c30c30c30c30c30c30c30c30c30c30c30c30c10410410410410404104764117 0x20e520831,frontierState zpalq316 5 0x430c30c30c30c30c30c30c30c30c30c30c30c30c10410410410410408208768217 0x20c520832,frontierState zpalq316 5 0x430c30410410410410430c30c30c30c30430c10c1041041041041041d81d800018 0x41cc3104b3,frontierState zpalq316 5 0x430c30410410410410430c30c30c30c30430c10c1041041041041041d904104118 0x41c83104b4,frontierState zpalq316 5 0x430c30410410410410430c30c30c30c30430c10c1041041041041041da08208218 0x41883104b5,frontierState zpalq316 5 0x430c30410410410410430c30c30c30c30430c10c1041041041041041dc10410418 0x39883104b6,frontierState zpalq316 5 0x430430c30c30c30c30c30c10c30c30c30c30c30c1041041041041041cf3cf20738 0x41cc520c57,frontierState zpalq316 5 0x430c30c30c30c30c10430c30c30c30c30c30430c1041041041041041d01d75d758 0x41cc520c38]
lemma eqq316: q316 = E (S q313 7 1) true 64356335355 m228 g228 9:=by decide +kernel
def q317:=checked (T q316 8) (f228 9)
def q318:=checked (S q316 8 10) (f228 9)
def q319:=checked (D q316 18) (f228 9)
lemma q320: Q q316 (f228 9):=qa 8 q317 (qb 8 10 q318 q319)
lemma q315: Q (S q313 7 1) (f228 10):=ex228 7 (S q313 7 1) (by decide +kernel) (rootChecked eqq316 q320)
def q321:=checked (S q313 8 4) (f228 10)
def q322:=checked (S q313 12 1) (f228 10)
def q323:=checked (D q313 13) (f228 10)
lemma q324: Q q313 (f228 10):=qa 7 q314 (qb 7 1 q315 (qb 8 4 q321 (qb 12 1 q322 q323)))
lemma q312: Q (S q197 13 1) (f228 11):=ex228 8 (S q197 13 1) (by decide +kernel) (rootChecked eqq313 q324)
def zpalq326:List (List W):=[[z228w61,z228w5,z228w10,z228w2,z228w3,z228w1,z228w6,z228w27,z228w8,z228w77,z228w7,z228w78,z228w18,z228w15,z228w23,z228w32],[z228w24,z228w33,z228w28,z228w12,z228w34,z228w35,z228w29,z228w30]]
def q326: List St:=[frontierState zpalq326 5 0x430c30430430410c10430c30c30c30c10c30430c10410410410410404f64924939 0x8398a418820,frontierState zpalq326 5 0x430c30430430410c10430c30c30c30c10c30430c10410410410410408f68a28a39 0x8518a418829,frontierState zpalq326 5 0x430c30430430410c10430c30c30c30c10c30430c10410410410410410f70c30c39 0x7518a41882b,frontierState zpalq326 5 0x430c30430430410c10430c30c30c30c10c30430c1041041041041041d820820839 0x83a8c4189ac,frontierState zpalq326 5 0x430c30430430410c10430c30c30c30c10c30430c10410410410410404924924939 0x8398a4189ae,frontierState zpalq326 5 0x430c30430430410c10430c30c30c30c10c30430c10410410410410408a28a28a39 0x8518a4189af,frontierState zpalq326 5 0x430c30430430410c10430c30c30c30c10c30430c10410410410410410c30c30c39 0x7518a4189b0,frontierState zpalq326 5 0x430c30430430410c10430c30c30c30c10c30430c1041041041041040104105d859 0x83a8a4185b1,frontierState zpalq326 5 0x430c30430430410c10430c30c30c30c10c30430c1041041041041041041041dc19 0x7518a4185b2,frontierState zpalq326 5 0x430c30430430410c10430c30c30c30c10c30430c10410410410410404104764119 0x8398a4105b3,frontierState zpalq326 5 0x430c30430430410c10430c30c30c30c10c30430c10410410410410408208768219 0x8518a4105b4,frontierState zpalq326 5 0x430c30430430410c10430c30c30c30c10c30430c1041041041041040105d841059 0x83a8a3105b5,frontierState zpalq326 5 0x430c30430430410c10430c30c30c30c10c30430c1041041041041040411d904119 0x8398a3105b6,frontierState zpalq326 5 0x430c30430430410c10430c30c30c30c10c30430c1041041041041041041dc10419 0x7518a3105b7]
lemma eqq326: q326 = E (S q197 14 1) true 64356335355 m228 g228 10:=by decide +kernel
def q327:=checked (T q326 7) (f228 10)
def q328:=checked (S q326 7 2) (f228 10)
def q329:=checked (D q326 9) (f228 10)
lemma q330: Q q326 (f228 10):=qa 7 q327 (qb 7 2 q328 q329)
lemma q325: Q (S q197 14 1) (f228 11):=ex228 8 (S q197 14 1) (by decide +kernel) (rootChecked eqq326 q330)
def zpalq332:List (List W):=[[z228w47,z228w16,z228w10,z228w3,z228w1,z228w5,z228w6,z228w27,z228w8,z228w59,z228w2,z228w60,z228w61,z228w62,z228w63,z228w0],[z228w9,z228w34,z228w13,z228w30,z228w18,z228w19,z228w31,z228w21,z228w32,z228w24,z228w64,z228w26]]
def q332: List St:=[frontierState zpalq332 5 0x430c30c30c30c30c30c30c10410c10c30c30c30410410410410410404764764119 0x8398a418820,frontierState zpalq332 5 0x430c30c30c30c30c30c30c10410c10c30c30c3041041041041041040477d904119 0x8398a450829,frontierState zpalq332 5 0x430c30410410410410430c30c30c30c30430c10c1041041041041041df64104119 0x8398a35088b,frontierState zpalq332 5 0x430c30410410410410430c10410c10c30430c1041041041041041041df6410411a 0x1073146a1102b,frontierState zpalq332 5 0x430c30c30c30c30c30c30c10410c10c30c30c30410410410410410404f64924939 0x8398835082c,frontierState zpalq332 5 0x430c30430430410c10430c30c30c30c10c30430c10410410410410404f64924939 0x839883508ac,frontierState zpalq332 5 0x430c30430430410c10430c10410c10c10c30430410410410410410404f6492493a 0x1073106a1142c,frontierState zpalq332 5 0x430c30c30c30c30c30c30c10410c10c30c30c3041041041041041040c76c30c319 0x8314835082d,frontierState zpalq332 5 0x430c30c30c30c30c30c30c10410c10c30c30c30410410410410410414774514519 0x7314835082e,frontierState zpalq332 5 0x430c30410410410410430c30c30c30c30430c10c1041041041041041d80001d819 0x8398a35048f,frontierState zpalq332 5 0x430c30410410410410430c30c30c30c30430c10c1041041041041041d800760019 0x8398a310490,frontierState zpalq332 5 0x430c30c30c30c30c30c30c30c30c30c30c30c30c10410410410410408208768218 0x418a418831,frontierState zpalq332 5 0x430c30410410410410430c30c30c30c30430c10c1041041041041041d81d800019 0x8398aa10492,frontierState zpalq332 5 0x430c30c30c30c30c30c30c30c30c30c30c30c30c1041041041041041041dc10418 0x398a450833,frontierState zpalq332 5 0x430c30410410410410430c30c30c30c30430c10c1041041041041041d820820839 0x83986a10494,frontierState zpalq332 5 0x430c30430430410c10430c30c30c30c10c30430c1041041041041041d820820839 0x83986a104b4,frontierState zpalq332 5 0x430c30410410410410430c30c30c30c30430c10c1041041041041041d841041059 0x83946a10495,frontierState zpalq332 5 0x430c30410410410410430c30c30c30c30430c10c1041041041041041da08208219 0x83146a10496,frontierState zpalq332 5 0x430c30410410410410430c30c30c30c30430c10c1041041041041041dc10410419 0x73146a10497,frontierState zpalq332 5 0x430c30430430410c10430c30c30c30c10c30430c10410410410410408a28a28a39 0x83106a104b8,frontierState zpalq332 5 0x430c30430430410c10430c30c30c30c10c30430c10410410410410410c30c30c39 0x73106a104b9,frontierState zpalq332 5 0x430c30c30c30c30c30c30c10410c10c30c30c30410410410410410419819e79e79 0x8398a41a85a,frontierState zpalq332 5 0x430c30430430410c10430c30c30c30c10c30430c1041041041041041d75d75d759 0x8398835083b]
lemma eqq332: q332 = E (S q197 15 1) true 64356335355 m228 g228 10:=by decide +kernel
def q333:=checked (T q332 9) (f228 10)
def q334:=checked (S q332 9 2) (f228 10)
def z228w81:W:=⟨0x63b63b618,0xffffffffffff000fff000fffffffff000000000ffffff000000,0x6de6de6de6de6de6de6de6de6de6de6de6de6de6de6de6de6de6de,0x921921921921000921000921921921000000000921921000000,0x6de9219219219216de9216de9219219216de6de6de9219216de6de,0x0,0x0,0x0⟩
def zpalq336:List (List W):=[[z228w81,z228w16,z228w10,z228w3,z228w1,z228w5,z228w6,z228w8,z228w52,z228w53,z228w60,z228w34,z228w63,z228w0,z228w13,z228w30],[z228w18,z228w19,z228w21,z228w24,z228w64,z228w26]]
def q336: List St:=[frontierState zpalq336 5 0x430c30c30c30c30c30c30c10410c10c30c30c3041041041041041040c76c76c318 0x398a418820,frontierState zpalq336 5 0x430c30410410410410430c30c30c30c30430c10c1041041041041041da08768218 0x398a310488,frontierState zpalq336 5 0x430c30430430410c10430c30c30c30c10c30430c10410410410410408a28f68a38 0x39883104a9,frontierState zpalq336 5 0x430c30410410410410430c30c30c30c30430c10c1041041041041041df64104118 0x398a312c8a,frontierState zpalq336 5 0x430c30410410410410430c10410c10c30430c1041041041041041041df64104119 0x7314625902a,frontierState zpalq336 5 0x430c30c30c30c30c30c30c10410c10c30c30c30410410410410410414774514518 0x3148312c2c,frontierState zpalq336 5 0x430c30410410410410430c30c30c30c30430c10c1041041041041041d80001d818 0x398a30ac8d,frontierState zpalq336 5 0x430c30410410410410430c30c30c30c30430c10c1041041041041041d81d800018 0x398a20ac8e,frontierState zpalq336 5 0x430c30c30c30c30c30c30c30c30c30c30c30c30c1041041041041041041dc10417 0x18a41056f,frontierState zpalq336 5 0x430c30410410410410430c30c30c30c30430c10c1041041041041041d820820838 0x398620ac90,frontierState zpalq336 5 0x430c30430430410c10430c30c30c30c10c30430c1041041041041041d820820838 0x398620acb0,frontierState zpalq336 5 0x430c30410410410410430c30c30c30c30430c10c1041041041041041d841041058 0x394620ac91,frontierState zpalq336 5 0x430c30410410410410430c30c30c30c30430c10c1041041041041041dc10410418 0x314620ac92,frontierState zpalq336 5 0x430c30430430410c10430c30c30c30c10c30430c10410410410410410c30c30c38 0x310620acb3,frontierState zpalq336 5 0x430c30c30c30c30c30c30c10410c10c30c30c30410410410410410419819e79e78 0x398a418974,frontierState zpalq336 5 0x430c30430430410c10430c30c30c30c10c30430c1041041041041041d75d75d758 0x3988310575]
lemma eqq336: q336 = E (S q332 11 1) true 64356335355 m228 g228 9:=by decide +kernel
def q337:=checked (T q336 11) (f228 9)
def q338:=checked (D q336 11) (f228 9)
lemma q339: Q q336 (f228 9):=qa 11 q337 q338
lemma q335: Q (S q332 11 1) (f228 10):=ex228 7 (S q332 11 1) (by decide +kernel) (rootChecked eqq336 q339)
def q340:=checked (S q332 12 5) (f228 10)
def q341:=checked (D q332 17) (f228 10)
lemma q342: Q q332 (f228 10):=qa 9 q333 (qb 9 2 q334 (qb 11 1 q335 (qb 12 5 q340 q341)))
lemma q331: Q (S q197 15 1) (f228 11):=ex228 8 (S q197 15 1) (by decide +kernel) (rootChecked eqq332 q342)
def q343:=checked (S q197 16 7) (f228 11)
def q344:=checked (S q197 23 4) (f228 11)
def q346: List St:=E (S q197 27 1) true 64356335355 m228 g228 10
def q347:=checked (T q346 2) (f228 10)
def q348:=checked (D q346 2) (f228 10)
lemma q349: Q q346 (f228 10):=qa 2 q347 q348
lemma q345: Q (S q197 27 1) (f228 11):=ex228 8 (S q197 27 1) (by decide +kernel) q349
def q350:=checked (S q197 28 1) (f228 11)
def q352: List St:=E (S q197 29 1) true 64356335355 m228 g228 10
def q353:=checked (T q352 4) (f228 10)
def q354:=checked (D q352 4) (f228 10)
lemma q355: Q q352 (f228 10):=qa 4 q353 q354
lemma q351: Q (S q197 29 1) (f228 11):=ex228 8 (S q197 29 1) (by decide +kernel) q355
def q356:=checked (D q197 30) (f228 11)
lemma q357: Q q197 (f228 11):=qa 1 q198 (qb 1 1 q199 (qb 2 1 q239 (qb 3 1 q240 (qb 4 1 q241 (qb 5 1 q272 (qb 6 1 q285 (qb 7 1 q290 (qb 8 1 q296 (qb 9 1 q297 (qb 10 1 q305 (qb 11 1 q306 (qb 12 1 q311 (qb 13 1 q312 (qb 14 1 q325 (qb 15 1 q331 (qb 16 7 q343 (qb 23 4 q344 (qb 27 1 q345 (qb 28 1 q350 (qb 29 1 q351 q356))))))))))))))))))))
lemma q196: Q (D r228 3) (f228 12):=ex228 9 (D r228 3) (by decide +kernel) (rootChecked eqq197 q357)
lemma q358: Q r228 (f228 12):=qa 1 q160 (qb 1 1 q179 (qb 2 1 q190 q196))
lemma s228:SubR 64356335355 12:=supportBound true hCELL c228 (bc s124 (bc s142 (bc s164 (bc s92 (bc s165 (bc s166 (bc s151 (bc s167 (bc s152 (bc s172 (bc s173 (bc s174 (bc s179 (bc s180 (bc s181 (bc s182 (bc s183 (bc s42 (bc s90 (bc s146 (bc s184 (bc s91 (bc s185 (bc s147 (bc s186 (bc s19 (bc s187 (bc s148 (bc s149 (bc s188 (bc s170 (bc s189 (bc s190 (bc s191 (bc s88 (bc s192 (bc s150 ball_nil))))))))))))))))))))))))))))))))))))) advice228 sel228 advice228OK q358
lemma s229:SubR 66537906045 12:=mvv 6 0x8120738d51369981f s228
lemma s230:SubR 1039654720 9:=mvv 18 0x3462873084493873cb2074062066525936147556936d7513712512 s108
lemma s231:SubR 1056698240 9:=mvv 4 0x28640c592718 s108
def l232:List (ℕ × ℕ):=[(801045440,10),(1005567680,10),(1039654720,10),(1056698240,10)]
def g232:=0x820820
def b232:=0x820820
def m232:=pairWord 140
def w232:List W:=mkIw 1073741760 968464768 l232
lemma s232:SubR 1073741760 10 :=
  eSub 1073741760 968464768 105276992 m232 g232 b232 10 l232 w232 (by decide +kernel) (bc s108 (bc s109 (bc s230 (bc s231 ball_nil)))) (by decide +kernel)
lemma s233:SubR 65447120640 9:=mvv 5 0x20738d51369981f s40
lemma s234:SubR 32723437440 7:=mvv 4 0x64d68e6cf710 s34
lemma s235:SubR 54526160000 6:=mvv 12 0x4072c934a3c944965371575659355389f8e1 s21
def l236:List (ℕ × ℕ):=[(63265549952,10),(65447120640,10),(1056698240,10),(45812984448,8),(63265546240,8),(32220243840,8),(32723437440,8),(45801974400,7),(54526160000,7),(54539264000,7)]
def g236:=0x820820820820820
def b236:=0x8e38e28a28a0820
def m236:=pairWord 156
def w236:List W:=mkIw 67628691328 951683456 l236
abbrev f236:=fnN true 67628691328 951683456 66677007872 m236 g236
abbrev ex236:=expand_refute true 67628691328 951683456 66677007872 m236 g236
abbrev r236:=rsN m236 g236 b236 10 w236
lemma c236:chkN 67628691328 951683456 66677007872 m236 g236 b236 10 l236 w236 = true:=by decide +kernel
def z236w0:W:=⟨0x3ef80,0x1ffffffffffffffff,0xf807c03e01f00f807c03e01f00f807c03e01f,0x1fe0ff07f83fc1fe0,0xf807c03e01f00f807c03ffe0ff07f83fc1fe0,0x0,0x0,0x0⟩
def z236w1:W:=⟨0xf80,0x7fffffffff,0x1800c006003001800c006003001800c006003,0x7ff3ff9ffc,pw88,0x40000001000000,0x0,0x40000001000000⟩
def z236w2:W:=⟨0xf80000,0x1ffffffffffffe0000000000000000,0x10008004002001000800400200100080040020,0x1fdffefff7ffbe0000000000000000,pw67,0x1040000000000,0x0,0x1040000000000⟩
def z236w3:W:=⟨0x3e000000,0xfffffffffe00000000000000000000000000000,0x6003001800c006003001800c006003001800c0,0xf9ffcffe7e00000000000000000000000000000,0xf9ffcffe7e0c006003001800c006003001800c0,0x40000000,0x0,0x40000000⟩
def z236w4:W:=⟨0x208208200,0x3ffe000fff8000000000fff8000000000,0x200900480240120090048024012009004802401,0x37fc000dff0000000000dff0000000000,pw96,0x41000000000000,0x0,0x41000000000000⟩
def z236w5:W:=⟨0x410410400,0x7ffc0000000000000001fff0000000000000,pw143,0x5f7400000000000000017dd0000000000000,pw144,0x40000040000,0x0,0x40000040000⟩
def z236w6:W:=⟨0x820820800,0xfff8000001fff00000000000000007ffc000000,0x808404202101080840420210108084042021010,0x7f78000000fef00000000000000003fbc000000,0x7f7c042020fef80840420210108083fbe021010,0x1040000000,0x0,0x1040000000⟩
def z236w7:W:=⟨0xf80f80,0x1ffffffffffffe0000007fffffffff,0x11808c046023011808c046023011808c046023,0x1fdcfee7f73fb80000007f73fb9fdc,0x11808c047fdcfee7f73fb8023011ff73fb9fdc,0x0,0x0,0x0⟩
def z236w8:W:=⟨0x3e000,0x1ffffff8000000000,0xe007003801c00e007003801c00e007003801c,0x1fe3ff18000000000,0xe007003801c00e0070039fe3ff1807003801c,0x1000000000,0x0,0x1000000000⟩
def z236w9:W:=⟨0x3e000f80,0xfffffffffe00000000000000000007fffffffff,0x61830c1860c3061830c1860c3061830c1860c3,0xf9e7cf3e7800000000000000000007cf3e79f3c,0xf9e7cf3e780c3061830c1860c3061fcf3e79f3c,0x0,0x0,0x0⟩
def z236w10:W:=⟨0x208208f80,0x3ffe000fff8000000000fffffffffffff,0x201900c806403201900c806403201900c806403,0x37f8000dfe0000000000dfe6ff37f9bfc,0x201900f7f8403dfe100c806403dfe6ff37f9bfc,0x40000000000000,0x0,0x40000000000000⟩
def z236w11:W:=⟨0x410410f80,0x7ffc0000000000000001fff0007fffffffff,0x411a08d046823411a08d046823411a08d046823,0x5f7000000000000000017dc0005f72fb97dc,0x411df71046823411a08d0477dc411df72fb97dc,0x0,0x0,0x0⟩
def z236w12:W:=⟨0x820820f80,0xfff8000001fff00000000000000007fffffffff,0x809c04e027013809c04e027013809c04e027013,0x7f60000000fec00000000000000003fb1fd8fec,0x7f6404e026fec809c04e027013809bfb1fd8fec,0x0,0x0,0x0⟩
def z236w13:W:=⟨0xfbe000,0x1fffffffffffffffffff8000000000,0x1e00f007803c01e00f007803c01e00f007803c,0x1fc3fe1ff0ff87fc3fe18000000000,0x1e00f0079fc3fe1ff0ff87fc3fe180f007803c,0x0,0x0,0x0⟩
def z236w14:W:=⟨0x82083e800,0xfff8000001fff0000000001fffffffffc000000,0x80e407203901c80e407203901c80e407203901c,0x7f18000000fe30000000000fe37f1bf8c000000,0x7f1c072038fe380e4072038fe37f1bf8e03901c,0x1000000000,0x0,0x1000000000⟩
def z236w15:W:=⟨0x3ef80000,0xffffffffffffffffffffffe0000000000000000,0x7003801c00e007003801c00e007003801c00e0,0xf8ffc7fe3ff1ff8ffc7fe3e0000000000000000,0xf8ffc7fe3ff1ff8ffc7fe3e0e007003801c00e0,0x0,0x0,0x0⟩
def z236w16:W:=⟨0x208f88200,0x3fffffffffffffffe000fff8000000000,0x210908484242121090848424212109084842421,0x37bdbdedef6f7b7bc000def0000000000,0x21090877bdbdedef6f7b7bc421def1084842421,0x1000000000000,0x0,0x1000000000000⟩
def z236w17:W:=⟨0x410f90400,0x7ffc001ffffffffffffffff0000000000000,pw143,0x5f740017ddbeedf76fbb7dd0000000000000,0x4115f750457ddbeedf76fbb7dd4112089044822,0x40000000000,0x0,0x40000000000⟩
def z236w18:W:=⟨0x820fa0800,0xfff8000001ffffffffffffe0000007ffc000000,0x81840c206103081840c206103081840c2061030,0x7e78000000fcf7e7bf3df9e0000003f3c000000,0x7e7c0c2060fcf7e7bf3df9f0308183f3e061030,0x0,0x0,0x0⟩
def z236w19:W:=⟨0x618618600,0x7fffffe000fff8000001ffffff8000000000,0x611b08d846c23611b08d846c23611b08d846c23,0x4f727b80009ee00000013dc9ee0000000000,0x611cf727b8c239ee308d8473dc9ee308d846c23,0x0,0x0,0x0⟩
def z236w20:W:=⟨0xa28a28a00,0xfff8003fffffffff8000000000ffffffc000000,0xa08d046823411a08d046823411a08d046823411,0x5f700017dcbee5f700000000005f72fb8000000,0x5f750457dcbee5f750468234115f72fba823411,0x0,0x0,0x0⟩
def z236w21:W:=⟨0xc30c30c00,0xffffffc001fff0000000001fff0007ffc000000,0xc1960cb065832c1960cb065832c1960cb065832,0x3e69f340007cd00000000007cd0001f34000000,0x3e69f370647cdc1960cb0647cdc191f37065832,0x0,0x0,0x0⟩
def z236w22:W:=⟨0xfbefbe000,0xfffffffffffffffffffffffffffff8000000000,0xffe7ff3ff9ffcffe7ff3ff9ffcffe7ff3ff9ffc,0x1800c006003001800c0060030018000000000,pw88,0x0,0x40000001000000,0x40000001000000⟩
def z236w23:W:=⟨0xfbe03ef80,0xfffffffffe0000000000001ffffffffffffffff,0xfefff7ffbffdffefff7ffbffdffefff7ffbffdf,0x10008004000000000000000200100080040020,pw67,0x0,0x1040000000000,0x1040000000000⟩
def z236w24:W:=⟨0xdb6db6d80,0xffffffc001fff0007fffffffff0007fffffffff,0xdff6ffb7fdbfedff6ffb7fdbfedff6ffb7fdbfe,0x200900400040100010048024010001004802401,pw96,0x0,0x41000000000000,0x41000000000000⟩
def z236w25:W:=⟨0xbaebaeb80,0xfff8003fffffffffffffffe000fffffffffffff,0xbeedf76fbb7ddbeedf76fbb7ddbeedf76fbb7dd,0x411000104482241120890440004112089044822,pw144,0x0,0x40000040000,0x40000040000⟩
def zpalq360:List (List W):=[[z236w0,z236w1,z236w2,z236w3,z236w4,z236w5,z236w6,z236w7,z236w8,z236w9,z236w10,z236w11,z236w12,z236w13,z236w14,z236w15],[z236w16,z236w17,z236w18,z236w19,z236w20,z236w21,z236w22,z236w23,z236w24,z236w25]]
def q360: List St:=[frontierState zpalq360 5 0x10430c10410c104000007df017 0x18a418820,frontierState zpalq360 5 0x10430c10410c1040001f01f017 0x18a41a027,frontierState zpalq360 5 0x10c10410430c1040001f01f017 0x18a41a047,frontierState zpalq360 5 0x10410410410c1040001f01f018 0x3148340827,frontierState zpalq360 5 0x10430c10410c104007c001f017 0x18a412029,frontierState zpalq360 5 0x10410c10430c1040410411f017 0x18a31208a,frontierState zpalq360 5 0x10c3041043041040820821f017 0x1883120ab,frontierState zpalq360 5 0x1043041041041040820821f018 0x310624142b,frontierState zpalq360 5 0x10430c10410c1041041041f017 0x14831202c,frontierState zpalq360 5 0x10c10410430c1040001f7c0017 0x18a41844d,frontierState zpalq360 5 0x10c30c10430c104104107d0016 0xa41882e,frontierState zpalq360 5 0x10c10410430c104007df000017 0x18a44044f,frontierState zpalq360 5 0x10c10410430c1040411f104017 0x18a340450,frontierState zpalq360 5 0x10c3041043041040821f208017 0x1883404b1,frontierState zpalq360 5 0x10c10410430c1041041f410017 0x148340452,frontierState zpalq360 5 0x10410c10430c1040c30c30c017 0x186240493,frontierState zpalq360 5 0x10c3041043041040c30c30c017 0x1862404b3,frontierState zpalq360 5 0x1041041043041040c30c30c018 0x30c4809493,frontierState zpalq360 5 0x10410c10430c10414514514017 0x146240494,frontierState zpalq360 5 0x10c30410430410418618618017 0x1062404b5,frontierState zpalq360 5 0x10430c10410c1041f7df7c0017 0x18a418916,frontierState zpalq360 5 0x10c10410430c1041f7c07df017 0x18a41a037,frontierState zpalq360 5 0x10410c10430c1041b6db6db017 0x18a312038,frontierState zpalq360 5 0x10c304104304104175d75d7017 0x188312039]
lemma eqq360: q360 = E r236 true 67628691328 m236 g236 9:=by decide +kernel
def q361:=checked (T q360 1) (f236 9)
def q362:=checked (S q360 1 2) (f236 9)
def q363:=checked (S q360 3 2) (f236 9)
def q364:=checked (S q360 5 3) (f236 9)
def q365:=checked (S q360 8 4) (f236 9)
def q366:=checked (S q360 12 4) (f236 9)
def q367:=checked (D q360 16) (f236 9)
lemma q368: Q q360 (f236 9):=qa 1 q361 (qb 1 2 q362 (qb 3 2 q363 (qb 5 3 q364 (qb 8 4 q365 (qb 12 4 q366 q367)))))
lemma q359: Q r236 (f236 10):=ex236 7 r236 (by decide +kernel) (rootChecked eqq360 q368)
lemma s236:SubR 67628691328 10:=pSub c236 (bc s40 (bc s233 (bc s231 (bc s23 (bc s31 (bc s34 (bc s234 (bc s38 (bc s235 (bc s39 ball_nil)))))))))) q359
lemma s237:SubR 33814218688 9:=mvv 5 0x60c64d68e6cf710 s78
lemma s238:SubR 49085156160 8:=mvv 4 0x20751369981f s84
lemma s239:SubR 51254397888 7:=mvv 17 0x4864c750858954b3063473883c940b60c64d68e6d074f8a18e1 s77
lemma s240:SubR 16357786560 6:=mvv 4 0x60c64d68e6cf s49
def m241:=pairWord 9
def w241:List W:=mkIw3704 184550080 150995072 []
abbrev f241:=fnN true 184550080 150995072 33555008 m241 0
abbrev r241:=rsN m241 0 0 4 w241
lemma c241:chkN3704 184550080 150995072 33555008 m241 0 0 4 [] w241 = true:=by decide +kernel
def q369:=checked r241 (f241 4)
lemma s241:Rb3704 184550080 4:=pSubb3704 c241 ball_nil q369
def m242:=pairWord 8
def w242:List W:=mkIw3692 11811160768 1073741952 []
abbrev f242:=fnN true 11811160768 1073741952 10737418816 m242 0
abbrev r242:=rsN m242 0 0 4 w242
lemma c242:chkN3692 11811160768 1073741952 10737418816 m242 0 0 4 [] w242 = true:=by decide +kernel
def q370:=checked r242 (f242 4)
lemma s242:Rb3692 11811160768 4:=pSubb3692 c242 ball_nil q370
lemma s243:Rb3704 3271557312 4:=mvv 4 0x6467897db6c9 s241
def m244:=pairWord 8
def w244:List W:=mkIw3704 10905191040 134217856 []
abbrev f244:=fnN true 10905191040 134217856 10770973184 m244 0
abbrev r244:=rsN m244 0 0 4 w244
lemma c244:chkN3704 10905191040 134217856 10770973184 m244 0 0 4 [] w244 = true:=by decide +kernel
def q371:=checked r244 (f244 4)
lemma s244:Rb3704 10905191040 4:=pSubb3704 c244 ball_nil q371
lemma s242to3704:Rb3704 11811160768 4:=changeBank (a:=A3692) (b:=A3704) (by decide +kernel) s242
def l245:List (ℕ × ℕ):=[(184550080,5),(11811160768,5),(3271557312,5),(10905191040,5)]
def g245:=0x820820
def b245:=0x8a28a2
def m245:=pairWord 20
def w245:List W:=mkIw3704 11995710144 1224736896 l245
abbrev f245:=fnN true 11995710144 1224736896 10770973248 m245 g245
abbrev r245:=rsN m245 g245 b245 7 w245
lemma c245:chkN3704 11995710144 1224736896 10770973248 m245 g245 b245 7 l245 w245 = true:=by decide +kernel
def q372:=checked r245 (f245 7)
lemma s245:Rb3704 11995710144 7:=pSubb3704 c245 (bc s241 (bc s242to3704 (bc s243 (bc s244 ball_nil)))) q372
lemma hit246x245:validCut true (TARGET_FULL &&& 51266718656) 51266718656 ⟨11995710144,7,A3704⟩:=⟨by decide,by decide,by decide,s245⟩
def advice246:List SupportCut:=[⟨11995710144,7,A3704⟩]
lemma advice246OK:∀ c ∈ advice246, validCut true (TARGET_FULL &&& 51266718656) 51266718656 c:=(bc hit246x245 ball_nil)
def sel246 (x:ℕ):=(if x < 1990284800 then (if x < 945640960 then 0 else 1) else 1)
def l246:List (ℕ × ℕ):=[(46903593664,9),(49085156160,9),(51254397888,8),(800852928,8),(255591360,7),(38177343680,7),(16357786560,7),(38168168640,6),(11998593024,6),(38177341440,6),(11814044352,6)]
def g246:=0x20820820820820820
def b246:=0x238e38e28a2861820
def m246:=pairWord 99
def w246:List W:=mkIw 51266718656 1773668736 l246
abbrev f246:=fnN true 51266718656 1773668736 49493049920 m246 g246
abbrev ex246:=expand_refute true 51266718656 1773668736 49493049920 m246 g246
abbrev r246:=(rsN m246 g246 b246 9 w246).filter (fun s => !(hitAt 9 s.ws advice246 sel246))
lemma c246:chkN 51266718656 1773668736 49493049920 m246 g246 b246 9 l246 w246 = true:=by decide +kernel
def q374: List St:=E (T r246 1) true 51266718656 m246 g246 8
def q375:=checked (T q374 8) (f246 8)
def q376:=checked (D q374 8) (f246 8)
lemma q377: Q q374 (f246 8):=qa 8 q375 q376
lemma q373: Q (T r246 1) (f246 9):=ex246 6 (T r246 1) (by decide +kernel) q377
def q379: List St:=E (S r246 1 1) true 51266718656 m246 g246 8
def q380:=checked (T q379 5) (f246 8)
def q381:=checked (S q379 5 5) (f246 8)
def q382:=checked (D q379 10) (f246 8)
lemma q383: Q q379 (f246 8):=qa 5 q380 (qb 5 5 q381 q382)
lemma q378: Q (S r246 1 1) (f246 9):=ex246 6 (S r246 1 1) (by decide +kernel) q383
def z246w0:W:=⟨0x2f000bc0,0x3ffffff8000000007ffffff,0x6c361b0d86c361b0d86c361b,0x3c9e4f2000000000793c9e4,0x6fc9e4f206c361b0df93c9e4,0x0,0x0,0x0⟩
def z246w1:W:=⟨0xbc0,0x7ffffff,0xc06030180c06030180c0603,0x7f3f9fc,0xc06030180c060301ff3f9fc,0x41000000000000,0x0,0x41000000000000⟩
def z246w2:W:=⟨0xbc0000000,0x7fc0000000000000000000000,0x783c1e0f0783c1e0f0783c1e0,0x7c0000000000000000000000,0x7fc1e0f0783c1e0f0783c1e0,0x1040000,0x0,0x1040000⟩
def z246w3:W:=⟨0x41040040,0x7fc0000ff8000000000000000,0x140a05028140a05028140a05,0x7e80000fd0000000000000000,0x7e80a05fd0140a05028140a05,0x0,0x0,0x0⟩
def z246w4:W:=⟨0x208200200,0x1ff00003fe00000000000,0x2090482412090482412090482,0x17d00002fa00000000000,0x209057d4120afa82412090482,0x40040040000000,0x0,0x40040040000000⟩
def z246w5:W:=⟨0x820800800,0x3fe00007fc0000007fc0000,0x4020100804020100804020100,0x1fe00003fc0000003fc0000,0x401ff00803fe0100803fe0100,0x1001001001000000,0x0,0x1001001001000000⟩
def z246w6:W:=⟨0x2f000000,0x3ffffff8000000000000000,0x6030180c06030180c0603018,0x3cfe7f38000000000000000,0x63cfe7f386030180c0603018,pw2,0x0,pw2⟩
def z246w7:W:=⟨0xbc0000bc0,0x7fc0000000000000007ffffff,0x78fc7e3f1f8fc7e3f1f8fc7e3,0x70000000000000000070381c,0x73c7e3f1f8fc7e3f1870381c,0x0,0x0,0x0⟩
def z246w8:W:=⟨0x41040bc0,0x7fc0000ff8000000007ffffff,0x1c0e070381c0e070381c0e07,0x7e00000fc0000000007e3f1f8,0x7e00e07fc01c0e0703fe3f1f8,0x0,0x0,0x0⟩
def z246w9:W:=⟨0x820800bc0,0x3fe00007fc0000007ffffff,0x40e070381c0e070381c0e0703,0x1f800003f00000003f1f8fc,0x40df90381bf2070381bf1f8fc,0x1000000000000,0x0,0x1000000000000⟩
def z246w10:W:=⟨0xbef000000,0x7ffffffff8000000000000000,0x7e3f1f8fc7e3f1f8fc7e3f1f8,0x1c0e07038000000000000000,0x1c0e0703fe3f1f8fc7e3f1f8,0x0,0x0,0x0⟩
def z246w11:W:=⟨0x6f040040,0x7ffffffff8000000000000000,0x743a1d0e8743a1d0e8743a1d,0x78bc5e2f10000000000000000,0x78bc5e2f10743a1d0e8743a1d,0x0,0x0,0x0⟩
def z246w12:W:=⟨0x22f200200,0x3ffffff803fe00000000000,0x269349a4d269349a4d269349a,0x2cb65b2802ca00000000000,0x26acb65b2a6aca9a4d269349a,0x0,0x0,0x0⟩
def z246w13:W:=⟨0x249240240,0x7fc01ffff803fe00000000000,0x21d0e8743a1d0e8743a1d0e87,0x5e00178bc002f000000000000,0x5e10f78bc21ef08743a1d0e87,0x0,0x0,0x0⟩
def z246w14:W:=⟨0x861840840,0x7fffe00ffffc0000007fc0000,0x4160b0582c160b0582c160b05,0x3e9f4007d3e80000003e80000,0x3e9f5057d3ea0b0582bea0b05,0x0,0x0,0x0⟩
def z246w15:W:=⟨0xa28a00a00,0x3ffff007fffe00007fc0000,0x60b0582c160b0582c160b0582,0xfa7d001f4fa00001f40000,0x608fa7dc11f4fb82c11f70582,0x0,0x0,0x0⟩
def z246w16:W:=⟨0xbefbc0000,0x7fffffffffffffffff8000000,0x7f3f9fcfe7f3f9fcfe7f3f9fc,0xc06030180c0603018000000,0xc06030180c060301ff3f9fc,0x0,0x41000000000000,0x41000000000000⟩
def z246w17:W:=⟨0xbc0bc0bc0,0x7fc0000007fffffffffffffff,0x79fcfe7f3f9fcfe7f3f9fcfe7,0x6000000006030180c0603018,0x63cfe7f386030180c0603018,0x0,pw2,pw2⟩
def z246w18:W:=⟨0xbaeb80b80,0x3ffff007fffffffffffffff,0x7ebf5fafd7ebf5fafd7ebf5fa,0xa05000140a05028140a05,0x7e80a05fd0140a05028140a05,0x0,0x0,0x0⟩
def z246w19:W:=⟨0x9e79c09c0,0x7fffe00ffffc01fffffffffff,0x5f6fb7dbedf6fb7dbedf6fb7d,0x2090400412080082412090482,0x209057d4120afa82412090482,0x0,0x40040040000000,0x40040040000000⟩
def zpalq385:List (List W):=[[z246w0,z246w1,z246w2,z246w3,z246w4,z246w5,z246w6,z246w7,z246w8,z246w9,z246w10,z246w11,z246w12,z246w13,z246w14,z246w15],[z246w16,z246w17,z246w18,z246w19]]
def q385: List St:=[frontierState zpalq385 5 0x430411430c104304005e0017816 0xa418820,frontierState zpalq385 5 0x410c31430c104304005e0017816 0xa4188c0,frontierState zpalq385 5 0x410411430c104304005e0017817 0x148311820,frontierState zpalq385 5 0x430411430c10430417800017816 0xa419827,frontierState zpalq385 5 0x430c31430c10430400820817816 0xa411868,frontierState zpalq385 5 0x430411430c10430400820817817 0x148230c28,frontierState zpalq385 5 0x430c31430c10430410410017815 0x4188c9,frontierState zpalq385 5 0x430411430c10430410410017816 0x8311829,frontierState zpalq385 5 0x410c31430c10430417de0000016 0xa4184ca,frontierState zpalq385 5 0x410c31430c10430400de0800817 0x148208ccb,frontierState zpalq385 5 0x430430c304104304045e4004016 0xa31048c,frontierState zpalq385 5 0x410430c304104304045e4004017 0x1462090cc,frontierState zpalq385 5 0x430c31430c10430404924804816 0xa23046d,frontierState zpalq385 5 0x430430c30410430404924804816 0xa23048d,frontierState zpalq385 5 0x430430c30410430404924804817 0x14460906d,frontierState zpalq385 5 0x430c31430c10430410c30810816 0x823046e,frontierState zpalq385 5 0x430430c30410430414514014016 0x623048f,frontierState zpalq385 5 0x430411430c10430417df7800016 0xa4188d0,frontierState zpalq385 5 0x410c31430c10430417817817816 0xa418831,frontierState zpalq385 5 0x430c31430c104304175d7017016 0xa411832,frontierState zpalq385 5 0x430c31430c104304175d7017017 0x148230472,frontierState zpalq385 5 0x430430c30410430413cf3813816 0xa311833]
lemma eqq385: q385 = E (S r246 2 1) true 51266718656 m246 g246 8:=by decide +kernel
def q386:=checked (T q385 6) (f246 8)
def q387:=checked (S q385 6 6) (f246 8)
def q388:=checked (D q385 12) (f246 8)
lemma q389: Q q385 (f246 8):=qa 6 q386 (qb 6 6 q387 q388)
lemma q384: Q (S r246 2 1) (f246 9):=ex246 6 (S r246 2 1) (by decide +kernel) (rootChecked eqq385 q389)
def q391: List St:=E (D r246 3) true 51266718656 m246 g246 8
def q392:=checked (T q391 10) (f246 8)
def q393:=checked (S q391 10 9) (f246 8)
def q394:=checked (D q391 19) (f246 8)
lemma q395: Q q391 (f246 8):=qa 10 q392 (qb 10 9 q393 q394)
lemma q390: Q (D r246 3) (f246 9):=ex246 6 (D r246 3) (by decide +kernel) q395
lemma q396: Q r246 (f246 9):=qa 1 q373 (qb 1 1 q378 (qb 2 1 q384 q390))
lemma s246:SubR 51266718656 9:=supportBound true hCELL c246 (bc s84 (bc s238 (bc s239 (bc s102 (bc s57 (bc s67 (bc s240 (bc s51 (bc s98 (bc s82 (bc s71 ball_nil))))))))))) advice246 sel246 advice246OK q396
lemma s247:SubR 59978550720 7:=mvv 16 0x4864c750858a54b3063473883ca40b60c64d68e71074f8e1 s77
lemma s248:SubR 59992965120 7:=mvv 11 0x5cc60d64e68f71075554c34c38d3ce8e1 s77
lemma s112to3326:Rb3326 55616474304 6:=changeBank (a:=INP_ALL) (b:=A3326) (by decide +kernel) s112
lemma s113to3326:Rb3326 55629840384 6:=changeBank (a:=INP_ALL) (b:=A3326) (by decide +kernel) s113
lemma s67to3326:Rb3326 38177343680 6:=changeBank (a:=INP_ALL) (b:=A3326) (by decide +kernel) s67
lemma s69to3326:Rb3326 20724843712 6:=changeBank (a:=INP_ALL) (b:=A3326) (by decide +kernel) s69
def l249:List (ℕ × ℕ):=[(55616474304,7),(55629840384,7),(38177343680,7),(20724843712,7)]
def g249:=0x820820
def b249:=0x820820
def m249:=pairWord 64
def w249:List W:=mkIw3326 55629843648 1904740480 l249
lemma s249:Rb3326 55629843648 7 :=
  eSubb3326 55629843648 1904740480 53725103168 m249 g249 b249 7 l249 w249 (by decide +kernel) (bc s112to3326 (bc s113to3326 (bc s67to3326 (bc s69to3326 ball_nil)))) (by decide +kernel)
lemma s249to4095:SubR 55629843648 7:=changeBank (a:=A3326) (b:=INP_ALL) (by decide +kernel) s249
lemma s250:SubR 57811406144 7:=mvv 4 0x20751369981f s249to4095
lemma s251:SubR 25087968704 7:=mvv 4 0x60c64d68e710 s65
def l252:List (ℕ × ℕ):=[(59978550720,8),(59992965120,8),(55629843648,8),(57811406144,8),(25087968704,8)]
def g252:=0x20820820
def b252:=0x20820820
def m252:=pairWord 100
def w252:List W:=mkIw 59992968640 1905789312 l252
lemma s252:SubR 59992968640 8 :=
  eSub 59992968640 1905789312 58087179328 m252 g252 b252 8 l252 w252 (by decide +kernel) (bc s247 (bc s248 (bc s249to4095 (bc s250 (bc s251 ball_nil))))) (by decide +kernel)
lemma s253:SubR 33814216704 7:=mvv 5 0x60c64d68e6cf710 s77
lemma s254:SubR 511305600 7:=mvv 4 0x28640c592718 s59
lemma s255:SubR 855850176 6:=mvv 13 0x3463072882c93883c94084496126537147554d2 s7
lemma s255to3326:Rb3326 855850176 6:=changeBank (a:=INP_ALL) (b:=A3326) (by decide +kernel) s255
lemma s256:Rb3326 852176000 6:=mvv 10 0x4c630728660b58740765140a7175cb s255to3326
lemma s257:SubR 25081939392 6:=mvv 6 0x28960c64d68e70f8a1 s49
lemma s258:Rb3706 6923904 7:=mvv 3 0x28640c592 s107
def l259:List (ℕ × ℕ):=[(2929344,8),(6923904,8)]
def g259:=0x820
def b259:=0x820
def m259:=pairWord 36
def w259:List W:=mkIw3706 7190208 2723968 l259
lemma s259:Rb3706 7190208 8 :=
  eSubb3706 7190208 2723968 4466240 m259 g259 b259 8 l259 w259 (by decide +kernel) (bc s107 (bc s258 ball_nil)) (by decide +kernel)
def l260:List (ℕ × ℕ):=[(2929344,8)]
def g260:=0x20
def b260:=0x20
def m260:=pairWord 36
def w260:List W:=mkIw3706 11814089408 1076400256 l260
lemma s260:Rb3706 11814089408 8 :=
  eSubb3706 11814089408 1076400256 10737689152 m260 g260 b260 8 l260 w260 (by decide +kernel) (bc s107 ball_nil) (by decide +kernel)
def m261:=pairWord 8
def w261:List W:=mkIw3704 19332145152 589824 []
abbrev f261:=fnN true 19332145152 589824 19331555328 m261 0
abbrev r261:=rsN m261 0 0 4 w261
lemma c261:chkN3704 19332145152 589824 19331555328 m261 0 0 4 [] w261 = true:=by decide +kernel
def q397:=checked r261 (f261 4)
lemma s261:Rb3704 19332145152 4:=pSubb3704 c261 ball_nil q397
def m262:=pairWord 9
def w262:List W:=mkIw3704 5058560 593920 []
abbrev f262:=fnN true 5058560 593920 4464640 m262 0
abbrev r262:=rsN m262 0 0 4 w262
lemma c262:chkN3704 5058560 593920 4464640 m262 0 0 4 [] w262 = true:=by decide +kernel
def q398:=checked r262 (f262 4)
lemma s262:Rb3704 5058560 4:=pSubb3704 c262 ball_nil q398
def l263:List (ℕ × ℕ):=[(19332145152,5),(5058560,5)]
def g263:=0x820
def b263:=0x861
def m263:=pairWord 20
def w263:List W:=mkIw3704 20406153216 1074335744 l263
abbrev f263:=fnN true 20406153216 1074335744 19331817472 m263 g263
abbrev r263:=rsN m263 g263 b263 6 w263
lemma c263:chkN3704 20406153216 1074335744 19331817472 m263 g263 b263 6 l263 w263 = true:=by decide +kernel
def q399:=checked r263 (f263 6)
lemma s263:Rb3704 20406153216 6:=pSubb3704 c263 (bc s261 (bc s262 ball_nil)) q399
def l264:List (ℕ × ℕ):=[(2928640,5)]
def g264:=0x20
def b264:=0x20
def m264:=pairWord 20
def w264:List W:=mkIw3704 11814088704 1076400128 l264
lemma s264:Rb3704 11814088704 5 :=
  eSubb3704 11814088704 1076400128 10737688576 m264 g264 b264 5 l264 w264 (by decide +kernel) (bc s104 ball_nil) (by decide +kernel)
lemma s265:Rb3704 6922240 4:=mvv 2 0x40c592 s104
def l266:List (ℕ × ℕ):=[(20406153216,7),(11814088704,6),(19332145152,5),(2928640,5),(5058560,5),(6922240,5)]
def g266:=0x820820820
def b266:=0x8e38e38a1
def m266:=pairWord 36
def w266:List W:=mkIw3704 28998217728 1076465664 l266
abbrev f266:=fnN true 28998217728 1076465664 27921752064 m266 g266
abbrev ex266:=expand_refute true 28998217728 1076465664 27921752064 m266 g266
abbrev r266:=rsN m266 g266 b266 8 w266
lemma c266:chkN3704 28998217728 1076465664 27921752064 m266 g266 b266 8 l266 w266 = true:=by decide +kernel
def q401: List St:=E r266 true 28998217728 m266 g266 7
def q402:=checked (T q401 11) (f266 7)
def q403:=checked (D q401 11) (f266 7)
lemma q404: Q q401 (f266 7):=qa 11 q402 q403
lemma q400: Q r266 (f266 8):=ex266 5 r266 (by decide +kernel) q404
lemma s266:Rb3704 28998217728 8:=pSubb3704 c266 (bc s263 (bc s264 (bc s261 (bc s104 (bc s262 (bc s265 ball_nil)))))) q400
def m267:=pairWord 8
def w267:List W:=mkIw3706 10737459840 32896 []
abbrev f267:=fnN true 10737459840 32896 10737426944 m267 0
abbrev r267:=rsN m267 0 0 4 w267
lemma c267:chkN3706 10737459840 32896 10737426944 m267 0 0 4 [] w267 = true:=by decide +kernel
def q405:=checked r267 (f267 4)
lemma s267:Rb3706 10737459840 4:=pSubb3706 c267 ball_nil q405
def l268:List (ℕ × ℕ):=[(10737459840,5),(45760,5)]
def g268:=0x820
def b268:=0x861
def m268:=pairWord 20
def w268:List W:=mkIw3706 11811205824 1073778816 l268
abbrev f268:=fnN true 11811205824 1073778816 10737427008 m268 g268
abbrev r268:=rsN m268 g268 b268 6 w268
lemma c268:chkN3706 11811205824 1073778816 10737427008 m268 g268 b268 6 l268 w268 = true:=by decide +kernel
def q406:=checked r268 (f268 6)
lemma s268:Rb3706 11811205824 6:=pSubb3706 c268 (bc s267 (bc s103 ball_nil)) q406
lemma s269:Rb3706 20401173696 6:=mvv 3 0x28940f8a1 s268
lemma s270:Rb3706 19327427712 4:=mvv 3 0x28940f8a1 s267
lemma s271:Rb3706 79040 4:=mvv 2 0x28940f s103
lemma s272:Rb3706 108160 4:=mvv 4 0x28624640c3cc s103
lemma s273:Rb3706 4793472 4:=mvv 7 0x2863074094c758f2473c9 s103
lemma s266to3706:Rb3706 28998217728 8:=changeBank (a:=A3704) (b:=A3706) (by decide +kernel) s266
lemma s263to3706:Rb3706 20406153216 6:=changeBank (a:=A3704) (b:=A3706) (by decide +kernel) s263
def l274:List (ℕ × ℕ):=[(7190208,9),(11814089408,9),(28998217728,9),(6923904,8),(11811205824,7),(20401173696,7),(20406153216,7),(19327427712,5),(79040,5),(108160,5),(798912,5),(4793472,5)]
def g274:=0x820820820820820820
def b274:=0x9659659638e38a1861
def m274:=pairWord 63
def w274:List W:=mkIw3706 28998219456 1076465792 l274
abbrev f274:=fnN true 28998219456 1076465792 27921753664 m274 g274
abbrev r274:=rsN m274 g274 b274 10 w274
lemma c274:chkN3706 28998219456 1076465792 27921753664 m274 g274 b274 10 l274 w274 = true:=by decide +kernel
def q407:=checked r274 (f274 10)
lemma s274:Rb3706 28998219456 10:=pSubb3706 c274 (bc s259 (bc s260 (bc s266to3706 (bc s258 (bc s268 (bc s269 (bc s263to3706 (bc s270 (bc s271 (bc s272 (bc s105 (bc s273 ball_nil)))))))))))) q407
lemma s275:SubR 66537905984 11:=mvv 5 0x20738d51369981f s124
lemma hit276x274:validCut true (TARGET_FULL &&& 68719476672) 68719476672 ⟨28998219456,10,A3706⟩:=⟨by decide,by decide,by decide,s274⟩
lemma hit276x124:validCut true (TARGET_FULL &&& 68719476672) 68719476672 ⟨64356335296,11,INP_ALL⟩:=⟨by decide,by decide,by decide,s124⟩
lemma hit276x275:validCut true (TARGET_FULL &&& 68719476672) 68719476672 ⟨66537905984,11,INP_ALL⟩:=⟨by decide,by decide,by decide,s275⟩
def advice276:List SupportCut:=[⟨28998219456,10,A3706⟩,⟨64356335296,11,INP_ALL⟩,⟨66537905984,11,INP_ALL⟩]
lemma advice276OK:∀ c ∈ advice276, validCut true (TARGET_FULL &&& 68719476672) 68719476672 c:=(bc hit276x274 (bc hit276x124 (bc hit276x275 ball_nil)))
def sel276 (x:ℕ):=(if x < 1846193664 then (if x < 1196879680 then (if x < 509275968 then (if x < 358002496 then (if x < 192117632 then 2 else 1) else (if x < 361881344 then 1 else (if x < 413679232 then 1 else 2))) else 1) else (if x < 1521393152 then 1 else (if x < 1743674880 then (if x < 1635220352 then 3 else 1) else (if x < 1788774272 then 3 else 1)))) else (if x < 2897387008 then (if x < 2322824064 then (if x < 2165685632 then (if x < 2050127744 then 0 else 1) else (if x < 2231234304 then 1 else (if x < 2316959104 then 0 else 1))) else (if x < 2599141248 then (if x < 2492587776 then 1 else (if x < 2577940096 then 1 else 2)) else 1)) else (if x < 3582865344 then (if x < 3004562816 then (if x < 2926595648 then 3 else (if x < 2937728704 then 3 else 2)) else 1) else (if x < 3869769344 then (if x < 3652099584 then 1 else (if x < 3720929152 then 3 else 1)) else (if x < 4021042816 then 2 else (if x < 4214388608 then 2 else 1))))))
lemma s256to4095:SubR 852176000 6:=changeBank (a:=A3326) (b:=INP_ALL) (by decide +kernel) s256
def l276:List (ℕ × ℕ):=[(1073741760,11),(67628691328,11),(33294251968,10),(33814218688,10),(801045440,10),(51266718656,10),(59992968640,9),(55616683200,9),(55630049280,9),(54539267200,8),(33294249984,8),(255652800,8),(33814216704,8),(63265546240,8),(511305600,8),(24702186944,8),(25087968704,8),(63250345600,8),(732868608,7),(855850176,7),(16106189760,7),(255591360,7),(596523200,7),(721599168,7),(852176000,7),(869216256,7),(38177343680,7),(16357786560,7),(24696157632,7),(24702185472,7),(25081939392,7)]
def g276:=0x20820820820820820820820820820820820820820820820
def b276:=0x259659659659659659659249249249249238e38a28a2861
def m276:=pairWord 225
def w276:List W:=mkIw 68719476672 2042206592 l276
abbrev f276:=fnN true 68719476672 2042206592 66677270080 m276 g276
abbrev ex276:=expand_refute true 68719476672 2042206592 66677270080 m276 g276
abbrev r276:=(rsN m276 g276 b276 12 w276).filter (fun s => !(hitAt 12 s.ws advice276 sel276))
lemma c276:chkN 68719476672 2042206592 66677270080 m276 g276 b276 12 l276 w276 = true:=by decide +kernel
def z276w0:W:=⟨0x3ffc0,0x3ffffffffffffffffffffff,0xfc01f803f007e00fc01f803f007e00fc01f803f007e00fc01f803f,0x3fe07fc0ff81ff03fe07fc0,0xfc01f803f007e00fc01f803f007e00fffe07fc0ff81ff03fe07fc0,pw3,0x0,pw3⟩
def z276w1:W:=⟨0xfc0,0x1fffffffffff,0x1c0038007000e001c0038007000e001c0038007000e001c0038007,0x1ffe3ffc7ff8,pw92,pw20,0x0,pw20⟩
def z276w2:W:=⟨0xfc0000,0x3ffffffffffffffc0000000000000000000000,0x30006000c00180030006000c00180030006000c00180030006000c0,0x3f9fff3ffe7ffcfc0000000000000000000000,pw99,pw7,0x0,pw7⟩
def z276w3:W:=⟨0x3f000000,0x3ffffffffffffffc0000000000000000000000000000000000000,0xc00180030006000c00180030006000c00180030006000c001800300,0x3e7ffcfff9fff3fc0000000000000000000000000000000000000,0xc03e7ffcfff9fff3fc180030006000c00180030006000c001800300,pw128,0x0,pw128⟩
def z276w4:W:=⟨0x41041040,0x1fffc00000000001fffc0000000000000000000000fffe00000000000,0x1040208041008201040208041008201040208041008201040208041,0x1fef800000000001fef80000000000000000000000ff7c00000000000,0x1fef802080410083fef80208041008201040208041ff7c01040208041,pw47,0x0,pw47⟩
def z276w5:W:=⟨0x208208200,0xfffe00000007fff000000000007fff000000000000000,0x40088011002200440088011002200440088011002200440088011002,0xdffa00000006ffd000000000006ffd000000000000000,pw122,pw12,0x0,pw12⟩
def z276w6:W:=⟨0x410410400,0x7fff00000000000000000000003fff8000000000000000000,0x82110422084410882110422084410882110422084410882110422084,0x5f7b00000000000000000000002fbd8000000000000000000,0x82110425f7b41088211042208441088212fbda084410882110422084,pw134,0x0,pw134⟩
def z276w7:W:=⟨0x820820800,0x3fff800000000003fff80000000000000000000001fffc0000000,0x100820104020804100820104020804100820104020804100820104020,0x1fef800000000001fef80000000000000000000000ff7c0000000,0x10081fefc02080410081fefc0208041008201040208040ff7e0104020,pw87,0x0,pw87⟩
def z276w8:W:=⟨0xfc0fc0,0x3ffffffffffffffc00000000001fffffffffff,0x31c06380c7018e031c06380c7018e031c06380c7018e031c06380c7,0x3f9c7f38fe71fce000000000001fce3f9c7f38,0x31c06380c7018e031ff9c7f38fe71fce006380c7018ffce3f9c7f38,0x0,0x0,0x0⟩
def z276w9:W:=⟨0x3f000,0x3ffffffffffe00000000000,0xe001c0038007000e001c0038007000e001c0038007000e001c0038,0x3fe3ffc7ff8e00000000000,0xe001c0038007000e001c0038007000e3fe3ffc7ff8e00e001c0038,pw62,0x0,pw62⟩
def z276w10:W:=⟨0x3f000fc0,0x3ffffffffffffffc00000000000000000000000001fffffffffff,0xc1c1838307060e0c1c1838307060e0c1c1838307060e0c1c1838307,0x3e7c7cf8f9f1f3e000000000000000000000000001f3e3e7c7cf8,0xc1fe7c7cf8f9f1f3e01838307060e0c1c1838307060ff3e3e7c7cf8,pw14,0x0,pw14⟩
def z276w11:W:=⟨0x208208fc0,0xfffe00000007fff000000000007fff0001fffffffffff,0x401c8039007200e401c8039007200e401c8039007200e401c8039007,0xdff000000006ff8000000000006ff80001bfe37fc6ff8,0x401c8039007dff0401c803eff8200e401c803eff8200fbfe37fc6ff8,pw112,0x0,pw112⟩
def z276w12:W:=⟨0x820820fc0,0x3fff800000000003fff80000000000000000000001fffffffffff,0x1009e013c027804f009e013c027804f009e013c027804f009e013c027,0x1fec000000000001fec00000000000000000000000ff61fec3fd8,pw75,pw15,0x0,pw15⟩
def z276w13:W:=⟨0xfff000,0x3fffffffffffffffffffffffffe00000000000,0x3e007c00f801f003e007c00f801f003e007c00f801f003e007c00f8,0x3f83ff07fe0ffc1ff83ff07fe0e00000000000,0x3e007c00f801f003e3f83ff07fe0ffc1ff83ff07fe0e03e007c00f8,pw57,0x0,pw57⟩
def z276w14:W:=⟨0x82083f800,0x3fff800000000003fff800000000003ffffffffffffffc0000000,0x100e201c4038807100e201c4038807100e201c4038807100e201c4038,0x1fe3800000000001fe3800000000001fe3bfc77f8eff1c0000000,0x100e1fe3c038807100e1fe3c038807100e1fe3bfc77f8eff1e01c4038,pw58,0x0,pw58⟩
def z276w15:W:=⟨0x3ffc0000,0x3fffffffffffffffffffffffffffffc0000000000000000000000,0xf001e003c007800f001e003c007800f001e003c007800f001e003c0,0x3e1ffc3ff87ff0ffe1ffc3ff87ff0fc0000000000000000000000,0xf03e1ffc3ff87ff0ffe1ffc3ff87ff0fc1e003c007800f001e003c0,pw46,0x0,pw46⟩
def z276w16:W:=⟨0x208fc8200,0xfffe0003ffffffffffffffc0007fff000000000000000,0x430886110c22184430886110c22184430886110c22184430886110c2,0xde7a000379eef3dde7bbcf40006f3d000000000000000,0x430886110c2de7a430b79eef3dde7bbcf48616f3d2184430886110c2,pw69,0x0,pw69⟩
def z276w17:W:=⟨0x820fe0800,0x3fff800000000003ffffffffffffffc00000000001fffc0000000,0x1038207040e081c1038207040e081c1038207040e081c1038207040e0,0x1f8f800000000001f8fbf1f7e3efc7c00000000000fc7c0000000,0x10381f8fc0e081c10381f8fbf1f7e3efc7e07040e081c0fc7e07040e0,pw71,0x0,pw71⟩
def z276w18:W:=⟨0x249249240,0x1fffc0000000fffffffc0007fff000000000007ffffffe00000000000,0x410c82190432086410c82190432086410c82190432086410c8219043,0x1bef00000000df79bef00006fbc000000000006fbcdf7800000000000,0x1bef08219043df79bef0821efbc2086410c821efbcdf78410c8219043,pw43,0x0,pw43⟩
def z276w19:W:=⟨0x618618600,0x7ffffffe00000007fff00000003fffffff000000000000000,0xc2198433086610cc2198433086610cc2198433086610cc2198433086,0x4f799ef200000004f79000000027bccf79000000000000000,0xc2198434f799ef2c2198434f79610cc21a7bccf79610cc2198433086,pw54,0x0,pw54⟩
def z276w20:W:=⟨0xa28a28a00,0x3fff8000fffe0003fffffff000000000007fff0001fffc0000000,0x1408a8115022a045408a8115022a045408a8115022a045408a8115022,0x17ee80005fba00017eeafdd000000000002fdd0000bf740000000,0x140897eed0225fbb40897eeafdda045408a8112fdda044bf768115022,pw82,0x0,pw82⟩
def z276w21:W:=⟨0xffffff000,0x1ffffffffffffffffffffffffffffffffffffffffffffe00000000000,0x1ffe3ffc7ff8fff1ffe3ffc7ff8fff1ffe3ffc7ff8fff1ffe3ffc7ff8,0x1c0038007000e001c0038007000e001c0038007000e00000000000,pw92,0x0,pw20,pw20⟩
def z276w22:W:=⟨0xfff03ffc0,0x1ffffffffffffffffffc000000000000003ffffffffffffffffffffff,0x1fcfff9fff3ffe7ffcfff9fff3ffe7ffcfff9fff3ffe7ffcfff9fff3f,0x30006000c00180030000000000000000006000c00180030006000c0,pw99,0x0,pw7,pw7⟩
def z276w23:W:=⟨0xdf7df7dc0,0x1fffffffffff0001fffffff8000fffffffffff8000fffffffffffffff,0x1bff77feeffddffbbff77feeffddffbbff77feeffddffbbff77feeffd,0x40088011002000040088010000200440088010000200440088011002,pw122,0x0,pw12,pw12⟩
def zpalq409:List (List W):=[[z276w0,z276w1,z276w2,z276w3,z276w4,z276w5,z276w6,z276w7,z276w8,z276w9,z276w10,z276w11,z276w12,z276w13,z276w14,z276w15],[z276w16,z276w17,z276w18,z276w19,z276w20,z276w21,z276w22,z276w23]]
def q409: List St:=[frontierState zpalq409 5 0x430430c51471c71431c51430c50c11411410c304304104200007ff818 0x398a418820,frontierState zpalq409 5 0x430430c51471c71431c51430c50c11411410c3043041042001f81f818 0x398a41a428,frontierState zpalq409 5 0x410c10451c71471411470c30c5143143143043043041042001f81f818 0x398a41a448,frontierState zpalq409 5 0x410410451471471411450c30c50c1141141043043041042001f81f819 0x73148348828,frontierState zpalq409 5 0x430430c51471c71431c51430c50c11411410c304304104207e001f818 0x398a41242a,frontierState zpalq409 5 0x410410c31451c51431471410451431430c1041043041042410411f818 0x39883124ab,frontierState zpalq409 5 0x430430c51471c71431c51430c50c11411410c3043041043041041f818 0x314831242c,frontierState zpalq409 5 0x410c10451c71471411470c30c5143143143043043041042001ffe0018 0x398a41844d,frontierState zpalq409 5 0x430c30c51c71c71431c71430c51431431430c304304104304107f0017 0x18a41882e,frontierState zpalq409 5 0x410c10451c71471411470c30c514314314304304304104207ff800018 0x398a44844f,frontierState zpalq409 5 0x410c10451c71471411470c30c5143143143043043041042411f904018 0x3988348450,frontierState zpalq409 5 0x410c10451c71471411470c30c5143143143043043041043041fc10018 0x3148348451,frontierState zpalq409 5 0x410410c31451c51431471410451431430c10410430410424924924818 0x39862484b2,frontierState zpalq409 5 0x410410c31451c51431471410451431430c1041043041042c30c30c018 0x39062484b3,frontierState zpalq409 5 0x410410c31451c51431471410451431430c10410430410434514514018 0x31062484b4,frontierState zpalq409 5 0x430430c51471c71431c51430c50c11411410c3043041043fffffe0018 0x398a418935,frontierState zpalq409 5 0x410c10451c71471411470c30c5143143143043043041043ffe07ff818 0x398a41a436,frontierState zpalq409 5 0x410410c31451c51431471410451431430c1041043041043befbefb818 0x3988312437]
lemma eqq409: q409 = E (T r276 1) true 68719476672 m276 g276 11:=by decide +kernel
def q410:=checked (T q409 1) (f276 11)
def q411:=checked (S q409 1 1) (f276 11)
def q412:=checked (S q409 2 1) (f276 11)
def q414: List St:=E (S q409 3 1) true 68719476672 m276 g276 10
def q415:=checked (T q414 7) (f276 10)
def q416:=checked (D q414 7) (f276 10)
lemma q417: Q q414 (f276 10):=qa 7 q415 q416
lemma q413: Q (S q409 3 1) (f276 11):=ex276 8 (S q409 3 1) (by decide +kernel) q417
def q418:=checked (S q409 4 3) (f276 11)
def q419:=checked (S q409 7 3) (f276 11)
def q420:=checked (D q409 10) (f276 11)
lemma q421: Q q409 (f276 11):=qa 1 q410 (qb 1 1 q411 (qb 2 1 q412 (qb 3 1 q413 (qb 4 3 q418 (qb 7 3 q419 q420)))))
lemma q408: Q (T r276 1) (f276 12):=ex276 9 (T r276 1) (by decide +kernel) (rootChecked eqq409 q421)
def z276w24:W:=⟨0xfc0000000,0x1fffc0000000000000000000000000000000000000000000000000000,0x1f003e007c00f801f003e007c00f801f003e007c00f801f003e007c00,0xffc0000000000000000000000000000000000000000000000000000,0xfffe007c00f801f003e007c00f801f003e007c00f801f003e007c00,pw140,0x0,pw140⟩
def z276w25:W:=⟨0xfc0000fc0,0x1fffc00000000000000000000000000000000000000001fffffffffff,pw95,0xfe0000000000000000000000000000000000000000000fe01fc03f8,0xfe3e03fc07f80ff01fe03fc07f80ff01fe03fc07f80e0fe01fc03f8,pw106,0x0,pw106⟩
def z276w26:W:=⟨0x20823f200,0xfffe00000007fff00000003ffffffffffe00000000000,0x40e881d103a207440e881d103a207440e881d103a207440e881d103a,0xdf8a00000006fc5000000037e2efc5df8a00000000000,0x40e881d103adf8a40e881d6fc5207440eb7e2efc5df8a40e881d103a,pw55,0x0,pw55⟩
def z276w27:W:=⟨0xfc0fc0000,0x1fffc000000000000003ffffffffffffffc0000000000000000000000,0x1f303e607cc0f981f303e607cc0f981f303e607cc0f981f303e607cc0,0xcfc00000000000000019f833f067e0cfc0000000000000000000000,0xcffe607cc0f981f30019f833f067e0cffe607cc0f981f303e607cc0,pw110,0x0,pw110⟩
def zpalq423:List (List W):=[[z276w0,z276w1,z276w2,z276w24,z276w4,z276w5,z276w6,z276w7,z276w8,z276w9,z276w25,z276w12,z276w13,z276w26,z276w27,z276w16],[z276w17,z276w18,z276w19,z276w20,z276w21,z276w22,z276w23]]
def q423: List St:=[frontierState zpalq423 5 0x430c50c50c51450c51431431430c10c31410c304104304000007ff818 0x398a418820,frontierState zpalq423 5 0x430c50c50c51450c51431431430c10c31410c3041043040001f81f818 0x398a41a428,frontierState zpalq423 5 0x411430451450c50c30c50c31431430c5143043041043040001f81f818 0x398a41a448,frontierState zpalq423 5 0x410c30450c50c50c30c30c31430c10c3141043041043040001f81f819 0x73148348828,frontierState zpalq423 5 0x430c50c50c51450c51431431430c10c31410c3041043041f80001f818 0x398a41242a,frontierState zpalq423 5 0x431450c51451450c51451431431430c51430c3041043041041041f817 0x18a41892b,frontierState zpalq423 5 0x430c50c50c51450c51431431430c10c31410c3041043041041041f818 0x314831242b,frontierState zpalq423 5 0x411430451450c50c30c50c31431430c5143043041043040001ffe0018 0x398a41844c,frontierState zpalq423 5 0x410c30c30c31430c50c51410c31430c50c104104104304041047e4018 0x39883104ad,frontierState zpalq423 5 0x411430451450c50c30c50c31431430c5143043041043041f81f800018 0x398a44844e,frontierState zpalq423 5 0x431450c51451450c51451431431430c51430c3041043040411f904017 0x1cc41a42f,frontierState zpalq423 5 0x411430451450c50c30c50c31431430c5143043041043040411f904018 0x398834844f,frontierState zpalq423 5 0x410c30c30c31430c50c51410c31430c50c1041041043040411f904018 0x39883484af,frontierState zpalq423 5 0x431450c51451450c51451431431430c51430c3041043041041fc10017 0x18a41a430,frontierState zpalq423 5 0x411430451450c50c30c50c31431430c5143043041043041041fc10018 0x3148348450,frontierState zpalq423 5 0x410c30c30c31430c50c51410c31430c50c10410410430404924924818 0x39862484b1,frontierState zpalq423 5 0x410c30c30c31430c50c51410c31430c50c1041041043040c30c30c018 0x39062484b2,frontierState zpalq423 5 0x410c30c30c31430c50c51410c31430c50c10410410430414514514018 0x31062484b3,frontierState zpalq423 5 0x430c50c50c51450c51431431430c10c31410c3041043041fffffe0018 0x398a418934,frontierState zpalq423 5 0x411430451450c50c30c50c31431430c5143043041043041ffe07ff818 0x398a41a435,frontierState zpalq423 5 0x410c30c30c31430c50c51410c31430c50c1041041043041befbefb818 0x3988312436]
lemma eqq423: q423 = E (S r276 1 1) true 68719476672 m276 g276 11:=by decide +kernel
def q425: List St:=E (T q423 1) true 68719476672 m276 g276 10
def q426:=checked (T q425 7) (f276 10)
def q427:=checked (D q425 7) (f276 10)
lemma q428: Q q425 (f276 10):=qa 7 q426 q427
lemma q424: Q (T q423 1) (f276 11):=ex276 8 (T q423 1) (by decide +kernel) q428
def q429:=checked (S q423 1 1) (f276 11)
def q430:=checked (S q423 2 1) (f276 11)
def q432: List St:=E (S q423 3 1) true 68719476672 m276 g276 10
def q433:=checked (T q432 11) (f276 10)
def q434:=checked (D q432 11) (f276 10)
lemma q435: Q q432 (f276 10):=qa 11 q433 q434
lemma q431: Q (S q423 3 1) (f276 11):=ex276 8 (S q423 3 1) (by decide +kernel) q435
def q436:=checked (S q423 4 1) (f276 11)
def q437:=checked (S q423 5 2) (f276 11)
def q438:=checked (S q423 7 1) (f276 11)
def q439:=checked (S q423 8 1) (f276 11)
def q440:=checked (S q423 9 1) (f276 11)
def q441:=checked (S q423 10 3) (f276 11)
def q442:=checked (S q423 13 2) (f276 11)
def q443:=checked (S q423 15 1) (f276 11)
def q444:=checked (D q423 16) (f276 11)
lemma q445: Q q423 (f276 11):=qa 1 q424 (qb 1 1 q429 (qb 2 1 q430 (qb 3 1 q431 (qb 4 1 q436 (qb 5 2 q437 (qb 7 1 q438 (qb 8 1 q439 (qb 9 1 q440 (qb 10 3 q441 (qb 13 2 q442 (qb 15 1 q443 q444)))))))))))
lemma q422: Q (S r276 1 1) (f276 12):=ex276 9 (S r276 1 1) (by decide +kernel) (rootChecked eqq423 q445)
def q447: List St:=E (S r276 2 1) true 68719476672 m276 g276 11
def q448:=checked (T q447 8) (f276 11)
def q449:=checked (D q447 8) (f276 11)
lemma q450: Q q447 (f276 11):=qa 8 q448 q449
lemma q446: Q (S r276 2 1) (f276 12):=ex276 9 (S r276 2 1) (by decide +kernel) q450
def z276w28:W:=⟨0xfc8208200,0x1fffc0000000fffe00000007fff000000000007fff000000000000000,0x1f00be017c02f805f00be017c02f805f00be017c02f805f00be017c02,0xff4000000007fa000000003fd0000000000003fd000000000000000,pw150,pw22,0x0,pw22⟩
def z276w29:W:=⟨0xfd0410400,0x1fffc0007fff00000000000000000000003fff8000000000000000000,0x1f213e427c84f909f213e427c84f909f213e427c84f909f213e427c84,0xdec000037b000000000000000000000001bd8000000000000000000,0xdefe42037bf909f213e427c84f909f2101bdfc84f909f213e427c84,pw138,0x0,pw138⟩
def zpalq452:List (List W):=[[z276w13,z276w2,z276w3,z276w24,z276w4,z276w5,z276w6,z276w7,z276w15,z276w9,z276w27,z276w16,z276w17,z276w28,z276w29,z276w18],[z276w19,z276w20,z276w22,z276w23]]
def q452: List St:=[frontierState zpalq452 5 0x411410451c50c50c10c70c30c31c50c5145043041041040001ffe0018 0x398a418820,frontierState zpalq452 5 0x411410451c50c50c10c70c30c31c50c514504304104104007ff800018 0x398a41a428,frontierState zpalq452 5 0x411410451c50c50c10c70c30c31c50c5145043041041041f81f800018 0x398a41242a,frontierState zpalq452 5 0x411410451c50c50c10c70c30c31c50c5145043041041040411f904018 0x398831242b,frontierState zpalq452 5 0x431430c51c51450c31471430c31c50c51450c3041041041041fc10017 0x18a41892c,frontierState zpalq452 5 0x411410451c50c50c10c70c30c31c50c5145043041041041041fc10018 0x314831242c,frontierState zpalq452 5 0x431430c51c51450c31471430c31c50c51450c3041041041f904104017 0x1cc41052d,frontierState zpalq452 5 0x410c10c31431430c30c71410431c50c50c3041041041041f904104018 0x398820a4ad,frontierState zpalq452 5 0x431430c51c51450c31471430c31c50c51450c3041041041fa08208017 0x1ca41052e,frontierState zpalq452 5 0x410c10c31431430c30c71410431c50c50c30410410410404924924818 0x398620a4af,frontierState zpalq452 5 0x410c10c31431430c30c71410431c50c50c3041041041040c30c30c018 0x390620a4b0,frontierState zpalq452 5 0x410c10c31431430c30c71410431c50c50c30410410410414514514018 0x310620a4b1,frontierState zpalq452 5 0x411410451c50c50c10c70c30c31c50c5145043041041041ffe07ff818 0x398a418932,frontierState zpalq452 5 0x410c10c31431430c30c71410431c50c50c3041041041041befbefb818 0x3988310533]
lemma eqq452: q452 = E (S r276 3 1) true 68719476672 m276 g276 11:=by decide +kernel
def q453:=checked (T q452 2) (f276 11)
def q454:=checked (S q452 2 4) (f276 11)
def z276w30:W:=⟨0x200000,pw32,0x0,pw32,pw32,pw74,0x0,pw74⟩
def z276w31:W:=⟨0xfc8fc8200,0x1fffc0000000fffe0003ffffffffffffffc0007fff000000000000000,0x1f30be617cc2f985f30be617cc2f985f30be617cc2f985f30be617cc2,0xcf40000000067a000019e833d067a0cf4000033d000000000000000,0xcf7e617cc2067bf30819e833d067a0cf7e61033df985f30be617cc2,pw100,0x0,pw100⟩
def z276w32:W:=⟨0xfd8618600,0x1fffc0007ffffffe00000007fff00000003fffffff000000000000000,0x1f21be437c86f90df21be437c86f90df21be437c86f90df21be437c86,0xde4000037906f200000000379000000001bc8379000000000000000,0xde7e43037906f3f21be430379f90df2181bc8379f90df21be437c86,pw35,0x0,pw35⟩
def z276w33:W:=⟨0xfe8a28a00,0x1fffffff8000fffe0003fffffff000000000007fff0001fffc0000000,0x1f08be117c22f845f08be117c22f845f08be117c22f845f08be117c22,0xf741ee800007ba00001ee83dd0000000000003dd00000f740000000,0xf741eefc2207bbf0881ee83ddf845f08be1103ddf8440f77e117c22,0x0,0x0,0x0⟩
def z276w34:W:=⟨0x37df7dc0,0x3fffffff0001fffffff8000fffffffffff8000fffffffffffffff,0xff41fe83fd07fa0ff41fe83fd07fa0ff41fe83fd07fa0ff41fe83fd,0x3e017c020001f00be010000f805f00be010000f805f00be017c02,pw150,0x0,pw22,pw22⟩
def zpalq456:List (List W):=[[z276w30,z276w28,z276w9,z276w3,z276w4,z276w6,z276w7,z276w31,z276w2,z276w32,z276w33,z276w34,z276w22]]
def q456: List St:=[frontierState zpalq456 4 0x411410450c10c10c10c70c30c31c50c51450430410410400004000017 0x6543210,frontierState zpalq456 4 0x411410451c50c50c10c70c30c31c50c5145043041041041f91f904017 0x6543287,frontierState zpalq456 4 0x411410451430c30c10470c30c31c50c5145043041041041f91f904018 0x65432817,frontierState zpalq456 4 0x431430c51431430c30c71430c31c50c51450c3041041041fb0c30c017 0x6438219,frontierState zpalq456 4 0x431430c51431430c30c71430c31c50c51450c3041041041fd14514017 0x543821a,frontierState zpalq456 4 0x431430c51431430c30c71430c31c50c51450c304104104006fbefb817 0x654382b,frontierState zpalq456 4 0x431430c50c11410c30471430c31c50c51450c304104104006fbefb818 0x6543821b,frontierState zpalq456 4 0x411410451c50c50c10c70c30c31c50c5145043041041041ffe07ff817 0x654321c]
lemma eqq456: q456 = E (S q452 6 1) true 68719476672 m276 g276 10:=by decide +kernel
def q457:=checked (T q456 5) (f276 10)
def q458:=checked (D q456 5) (f276 10)
lemma q459: Q q456 (f276 10):=qa 5 q457 q458
lemma q455: Q (S q452 6 1) (f276 11):=ex276 8 (S q452 6 1) (by decide +kernel) (rootChecked eqq456 q459)
def q460:=checked (S q452 7 3) (f276 11)
def q461:=checked (D q452 10) (f276 11)
lemma q462: Q q452 (f276 11):=qa 2 q453 (qb 2 4 q454 (qb 6 1 q455 (qb 7 3 q460 q461)))
lemma q451: Q (S r276 3 1) (f276 12):=ex276 9 (S r276 3 1) (by decide +kernel) (rootChecked eqq452 q462)
def z276w35:W:=⟨0x23f208200,0x3ffffffffffffffc0007fff000000000007fff000000000000000,0x4c08981130226044c08981130226044c08981130226044c089811302,0x367eecfdd9fbb3f40006cfd000000000006cfd000000000000000,0x4c0b67eecfdd9fbb3f49816cfd26044c089816cfd26044c089811302,pw126,0x0,pw126⟩
def z276w36:W:=⟨0xfe0820800,0x1fffffff800000000003fff80000000000000000000001fffc0000000,0x1f083e107c20f841f083e107c20f841f083e107c20f841f083e107c20,0xf7c1ef8000000000001ef800000000000000000000000f7c0000000,0xf7c1effc20f841f0801effc20f841f083e107c20f8400f7fe107c20,pw107,0x0,pw107⟩
def zpalq464:List (List W):=[[z276w0,z276w1,z276w2,z276w3,z276w24,z276w4,z276w5,z276w6,z276w7,z276w8,z276w9,z276w10,z276w25,z276w11,z276w12,z276w13],[z276w26,z276w14,z276w15,z276w27,z276w16,z276w17,z276w35,z276w28,z276w29,z276w36,z276w18,z276w19,z276w20,z276w21,z276w22,z276w23]]
def q464: List St:=[frontierState zpalq464 5 0x430430c50c51450c31431430c30c10c11410c304104104000007ff819 0x8398a418820,frontierState zpalq464 5 0x430430c50c51450c31431430c30c10c11410c3041041040001f81f819 0x8398a41a829,frontierState zpalq464 5 0x410c10451450c50c10c50c30c31430c3143043041041040001f81f819 0x8398a41a849,frontierState zpalq464 5 0x410410450c50c50c10c30c30c30c10c1141043041041040001f81f81a 0x1073148350829,frontierState zpalq464 5 0x430430c50c51450c31431430c30c10c11410c304104104007e001f819 0x8398a41282b,frontierState zpalq464 5 0x430430c50c51450c31431430c30c10c11410c3041041041f80001f819 0x8398a31282c,frontierState zpalq464 5 0x410410c30c31430c30c51410431430c30c1041041041040410411f819 0x839483128cd,frontierState zpalq464 5 0x430c30c51451450c31451430c31430c31430c3041041041041041f818 0x398a41894e,frontierState zpalq464 5 0x430430c50c51450c31431430c30c10c11410c3041041041041041f819 0x7314831282e,frontierState zpalq464 5 0x410c10451450c50c10c50c30c31430c3143043041041040001ffe0019 0x8398a41844f,frontierState zpalq464 5 0x410410c30c31430c30c51410431430c30c104104104104041047e4019 0x839483104d0,frontierState zpalq464 5 0x430c30c51451450c31451430c31430c31430c304104104104107f0018 0x398a418831,frontierState zpalq464 5 0x410c10451450c50c10c50c30c31430c314304304104104007ff800019 0x8398a450452,frontierState zpalq464 5 0x410c10451450c50c10c50c30c31430c3143043041041041f81f800019 0x8398a350453,frontierState zpalq464 5 0x430c30c51451450c31451430c31430c31430c3041041040411f904018 0x41ca41a834,frontierState zpalq464 5 0x410c10451450c50c10c50c30c31430c3143043041041040411f904019 0x83948350454,frontierState zpalq464 5 0x410410c30c31430c30c51410431430c30c1041041041040411f904019 0x839483504d4,frontierState zpalq464 5 0x430c30c51451450c31451430c31430c31430c3041041041041fc10018 0x398a41a835,frontierState zpalq464 5 0x410c10451450c50c10c50c30c31430c3143043041041041041fc10019 0x73148350455,frontierState zpalq464 5 0x410410c30c31430c30c51410431430c30c104104104104047e4104019 0x839482504d6,frontierState zpalq464 5 0x430c30c51451450c31451430c31430c31430c3041041041f904104018 0x41ca312837,frontierState zpalq464 5 0x410410c30c31430c30c51410431430c30c1041041041041f904104019 0x839462504d7,frontierState zpalq464 5 0x430c30c51451450c31451430c31430c31430c3041041041fa08208018 0x418a312838,frontierState zpalq464 5 0x430c30c51451450c31451430c31430c31430c3041041041fc10410018 0x398a312839,frontierState zpalq464 5 0x410410c30c31430c30c51410431430c30c10410410410404924924819 0x839062504da,frontierState zpalq464 5 0x410410c30c31430c30c51410431430c30c1041041041040c30c30c019 0x829062504db,frontierState zpalq464 5 0x410410c30c31430c30c51410431430c30c10410410410414514514019 0x729062504dc,frontierState zpalq464 5 0x430430c50c51450c31431430c30c10c11410c3041041041fffffe0019 0x8398a41895d,frontierState zpalq464 5 0x410c10451450c50c10c50c30c31430c3143043041041041ffe07ff819 0x8398a41a83e,frontierState zpalq464 5 0x410410c30c31430c30c51410431430c30c1041041041041befbefb819 0x8394831283f]
lemma eqq464: q464 = E (D r276 4) true 68719476672 m276 g276 11:=by decide +kernel
def z276w37:W:=⟨0xffffc0,0x3fffffffffffffffffffffffffffffffffffff,0x3fc07f80ff01fe03fc07f80ff01fe03fc07f80ff01fe03fc07f80ff,0x3f807f00fe01fc03f807f00fe01fc03f807f00,0x3fc07f80ff01fe03fff807f00fe01fc03f807f00fe01fc03f807f00,0x0,0x0,0x0⟩
def z276w38:W:=⟨0x82083ffc0,0x3fff800000000003fff800000000003ffffffffffffffffffffff,0x100fe01fc03f807f00fe01fc03f807f00fe01fc03f807f00fe01fc03f,0x1fe0000000000001fe0000000000001fe03fc07f80ff01fe03fc0,0x100fdfe0403f807f00fdfe0403f807f00fdfe03fc07f80ff01fe03fc0,pw3,0x0,pw3⟩
def zpalq466:List (List W):=[[z276w37,z276w2,z276w1,z276w3,z276w24,z276w4,z276w5,z276w6,z276w7,z276w38,z276w8,z276w0,z276w10,z276w25,z276w15,z276w27],[z276w16,z276w17,z276w28,z276w29,z276w36,z276w22]]
def q466: List St:=[frontierState zpalq466 5 0x410410450c50c50c10c30c30c30c10c1141043041041040001ffff819 0x8398a418820,frontierState zpalq466 5 0x430430c50c51450c31431430c30c10c11410c304104104104107ff818 0x398a418449,frontierState zpalq466 5 0x430430c50c51450c31431430c30c10c11410c3041041040001f81f818 0x41cc520d6a,frontierState zpalq466 5 0x410410450c50c50c10c30c30c30c10c1141043041041040001f81f819 0x8398a41ac2a,frontierState zpalq466 5 0x430430c50c51450c31431430c30c10c11410c304104104007e001f818 0x41cc52056c,frontierState zpalq466 5 0x430430c50c51450c31431430c30c10c11410c3041041041f80001f818 0x41cc51856d,frontierState zpalq466 5 0x410410450c50c50c10c30c30c30c10c114104304104104007ff800019 0x8398a412c2e,frontierState zpalq466 5 0x410410450c50c50c10c30c30c30c10c1141043041041041f81f800019 0x8398a312c2f,frontierState zpalq466 5 0x430430c50c51450c31431430c30c10c11410c3041041040411f904018 0x41ca418970,frontierState zpalq466 5 0x410410450c50c50c10c30c30c30c10c1141043041041040411f904019 0x83948312c30,frontierState zpalq466 5 0x430430c50c51450c31431430c30c10c11410c3041041041041fc10018 0x398a418971,frontierState zpalq466 5 0x410410450c50c50c10c30c30c30c10c1141043041041041041fc10019 0x73148312c31,frontierState zpalq466 5 0x430430c50c51450c31431430c30c10c11410c3041041041f904104018 0x41ca308972,frontierState zpalq466 5 0x430430c50c51450c31431430c30c10c11410c3041041041fa08208018 0x418a308973,frontierState zpalq466 5 0x430430c50c51450c31431430c30c10c11410c3041041041fc10410018 0x398a308974,frontierState zpalq466 5 0x410410450c50c50c10c30c30c30c10c1141043041041041ffe07ff819 0x8398a418975]
lemma eqq466: q466 = E (T q464 1) true 68719476672 m276 g276 10:=by decide +kernel
def q467:=checked (T q466 4) (f276 10)
def q468:=checked (S q466 4 5) (f276 10)
def q469:=checked (D q466 9) (f276 10)
lemma q470: Q q466 (f276 10):=qa 4 q467 (qb 4 5 q468 q469)
lemma q465: Q (T q464 1) (f276 11):=ex276 8 (T q464 1) (by decide +kernel) (rootChecked eqq466 q470)
def q472: List St:=E (S q464 1 1) true 68719476672 m276 g276 10
def q473:=checked (T q472 8) (f276 10)
def q474:=checked (D q472 8) (f276 10)
lemma q475: Q q472 (f276 10):=qa 8 q473 q474
lemma q471: Q (S q464 1 1) (f276 11):=ex276 8 (S q464 1 1) (by decide +kernel) q475
def q477: List St:=E (S q464 2 1) true 68719476672 m276 g276 10
def q478:=checked (T q477 6) (f276 10)
def q479:=checked (D q477 6) (f276 10)
lemma q480: Q q477 (f276 10):=qa 6 q478 q479
lemma q476: Q (S q464 2 1) (f276 11):=ex276 8 (S q464 2 1) (by decide +kernel) q480
def q482: List St:=E (S q464 3 1) true 68719476672 m276 g276 10
def q483:=checked (T q482 8) (f276 10)
def q484:=checked (D q482 8) (f276 10)
lemma q485: Q q482 (f276 10):=qa 8 q483 q484
lemma q481: Q (S q464 3 1) (f276 11):=ex276 8 (S q464 3 1) (by decide +kernel) q485
def q487: List St:=E (S q464 4 1) true 68719476672 m276 g276 10
def q488:=checked (T q487 5) (f276 10)
def q489:=checked (D q487 5) (f276 10)
lemma q490: Q q487 (f276 10):=qa 5 q488 q489
lemma q486: Q (S q464 4 1) (f276 11):=ex276 8 (S q464 4 1) (by decide +kernel) q490
def q491:=checked (S q464 5 1) (f276 11)
def q492:=checked (S q464 6 1) (f276 11)
def z276w39:W:=⟨0x820fe0fc0,0x3fff800000000003ffffffffffffffc00000000001fffffffffff,0x1039e073c0e781cf039e073c0e781cf039e073c0e781cf039e073c0e7,0x1f8c000000000001f8c3f187e30fc6000000000000fc61f8c3f18,0x1039df8c40e781cf039df8c3f187e30fc62073c0e781cefc61f8c3f18,0x0,0x0,0x0⟩
def z276w40:W:=⟨0x83f820fc0,0x3ffffffffffffffffff80000000000000000000001fffffffffff,0x10c9e193c327864f0c9e193c327864f0c9e193c327864f0c9e193c327,0x1e6c3cd879b0f361e6c00000000000000000000000f361e6c3cd8,0x10c9de6c3cd879b0f361e6c4327864f0c9e193c327864ef361e6c3cd8,pw14,0x0,pw14⟩
def z276w41:W:=⟨0xa28a28fc0,0x3fff8000fffe0003fffffff000000000007fff0001fffffffffff,0x1409e813d027a04f409e813d027a04f409e813d027a04f409e813d027,0x17ec00005fb000017ec2fd8000000000002fd80000bf617ec2fd8,0x1409d7ec50275fb1409d7ec2fd8a04f409e813afd8a04ebf617ec2fd8,pw101,0x0,pw101⟩
def z276w42:W:=⟨0x7df7df000,0x1fffc0007ffffffffffc0007fffffffffffffffffffffe00000000000,0xff61fec3fd87fb0ff61fec3fd87fb0ff61fec3fd87fb0ff61fec3fd8,0x1009c0004027804f009c0004027804f009e013c027804e00000000000,pw75,0x0,pw15,pw15⟩
def zpalq494:List (List W):=[[z276w39,z276w12,z276w9,z276w3,z276w24,z276w4,z276w5,z276w6,z276w2,z276w40,z276w41,z276w27,z276w28,z276w29,z276w42,z276w22],[z276w23]]
def q494: List St:=[frontierState zpalq494 5 0x430430c51451450c31451430c31410c11430c3041041041041fc1f818 0x398a418820,frontierState zpalq494 5 0x410c10451450c50c10c50c30c31430c3143043041041041041fc1f818 0x398a418900,frontierState zpalq494 5 0x410410451450c50c10c50c30c31410c1143043041041041041fc1f819 0x73148312020,frontierState zpalq494 5 0x430430c51451450c31451430c31410c11430c304104104107f041f818 0x398a440829,frontierState zpalq494 5 0x410410c30c31430c30c51410431430c30c1041041041041451451f818 0x39483408ca,frontierState zpalq494 5 0x410c10451450c50c10c50c30c31430c3143043041041041f81f800018 0x398a31050b,frontierState zpalq494 5 0x430c30c51451450c31451430c31430c31430c3041041041f904104017 0x1ca34082c,frontierState zpalq494 5 0x410410c30c31430c30c51410431430c30c1041041041041f904104018 0x39468104cc,frontierState zpalq494 5 0x430c30c51451450c31451430c31430c31430c3041041041fa08208017 0x18a34082d,frontierState zpalq494 5 0x430430c51451450c31451430c31410c11430c3041041040fbefbe0018 0x398a41a04e,frontierState zpalq494 5 0x410c10451450c50c10c50c30c31430c3143043041041041ffe07ff818 0x398a41882f,frontierState zpalq494 5 0x410410c30c31430c30c51410431430c30c1041041041041befbefb818 0x3948340830]
lemma eqq494: q494 = E (S q464 7 1) true 68719476672 m276 g276 10:=by decide +kernel
def q495:=checked (T q494 6) (f276 10)
def q496:=checked (S q494 6 4) (f276 10)
def q497:=checked (D q494 10) (f276 10)
lemma q498: Q q494 (f276 10):=qa 6 q495 (qb 6 4 q496 q497)
lemma q493: Q (S q464 7 1) (f276 11):=ex276 8 (S q464 7 1) (by decide +kernel) (rootChecked eqq494 q498)
def q499:=checked (S q464 8 1) (f276 11)
def q501: List St:=E (S q464 9 1) true 68719476672 m276 g276 10
def q502:=checked (T q501 5) (f276 10)
def q503:=checked (D q501 5) (f276 10)
lemma q504: Q q501 (f276 10):=qa 5 q502 q503
lemma q500: Q (S q464 9 1) (f276 11):=ex276 8 (S q464 9 1) (by decide +kernel) q504
def q505:=checked (S q464 10 1) (f276 11)
def q506:=checked (S q464 11 1) (f276 11)
def q508: List St:=E (S q464 12 1) true 68719476672 m276 g276 10
def q509:=checked (T q508 5) (f276 10)
def q510:=checked (D q508 5) (f276 10)
lemma q511: Q q508 (f276 10):=qa 5 q509 q510
lemma q507: Q (S q464 12 1) (f276 11):=ex276 8 (S q464 12 1) (by decide +kernel) q511
def q512:=checked (S q464 13 1) (f276 11)
def q513:=checked (S q464 14 1) (f276 11)
def q514:=checked (S q464 15 2) (f276 11)
def q515:=checked (S q464 17 2) (f276 11)
def q516:=checked (S q464 19 1) (f276 11)
def z276w43:W:=⟨0x200,0x0,pw145,0x0,pw145,pw113,0x0,pw113⟩
def z276w44:W:=⟨0xfc8208fc0,0x1fffc0000000fffe00000007fff000000000007fff0001fffffffffff,pw95,0xfe0000000007f0000000003f80000000000003f800000fe01fc03f8,0xfe3e03fc0707f1f01fe0383f8f80ff01fe0383f8f80e0fe01fc03f8,pw13,0x0,pw13⟩
def zpalq518:List (List W):=[[z276w43,z276w28,z276w9,z276w2,z276w3,z276w4,z276w6,z276w7,z276w44,z276w1,z276w30,z276w31,z276w32,z276w33,z276w34,z276w21],[z276w22]]
def q518: List St:=[frontierState zpalq518 5 0x430430c50c11410c30431430c30c10c11410c30410410400000004018 0x398a418820,frontierState zpalq518 5 0x430c30c50c31430c30c51430c31430c31430c3041041041f90411f818 0x398a418828,frontierState zpalq518 5 0x430430c50431430c30c31430c30c10c11410c3041041041f90411f819 0x73148312428,frontierState zpalq518 5 0x410c10450410c10c10c50c30c31430c31430430410410400004000018 0x398a41242a,frontierState zpalq518 5 0x410c10451450c50c10c50c30c31430c3143043041041041f91f904018 0x398a41246b,frontierState zpalq518 5 0x410c10450c30c30c10450c30c31430c3143043041041041f91f904019 0x73148248c2b,frontierState zpalq518 5 0x430c30c50c31430c30c51430c31430c31430c3041041041fb0c30c018 0x394831242c,frontierState zpalq518 5 0x430c30c50c31430c30c51430c31430c31430c3041041041fd14514018 0x314831242d,frontierState zpalq518 5 0x430c30c50c31430c30c51430c31430c31430c304104104006fbefb818 0x398a41892e,frontierState zpalq518 5 0x430c30c50411410c30451430c31430c31430c304104104006fbefb819 0x7314831242e,frontierState zpalq518 5 0x430430c50c51450c31431430c30c10c11410c3041041041fffffe0018 0x398a41882f,frontierState zpalq518 5 0x410c10451450c50c10c50c30c31430c3143043041041041ffe07ff818 0x398a412430]
lemma eqq518: q518 = E (S q464 20 1) true 68719476672 m276 g276 10:=by decide +kernel
def q519:=checked (T q518 6) (f276 10)
def q520:=checked (S q518 6 5) (f276 10)
def q521:=checked (D q518 11) (f276 10)
lemma q522: Q q518 (f276 10):=qa 6 q519 (qb 6 5 q520 q521)
lemma q517: Q (S q464 20 1) (f276 11):=ex276 8 (S q464 20 1) (by decide +kernel) (rootChecked eqq518 q522)
def q523:=checked (S q464 21 2) (f276 11)
def q524:=checked (S q464 23 1) (f276 11)
def q526: List St:=E (S q464 24 1) true 68719476672 m276 g276 10
def q527:=checked (T q526 7) (f276 10)
def q528:=checked (D q526 7) (f276 10)
lemma q529: Q q526 (f276 10):=qa 7 q527 q528
lemma q525: Q (S q464 24 1) (f276 11):=ex276 8 (S q464 24 1) (by decide +kernel) q529
def q531: List St:=E (S q464 25 1) true 68719476672 m276 g276 10
def q532:=checked (T q531 8) (f276 10)
def q533:=checked (D q531 8) (f276 10)
lemma q534: Q q531 (f276 10):=qa 8 q532 q533
lemma q530: Q (S q464 25 1) (f276 11):=ex276 8 (S q464 25 1) (by decide +kernel) q534
def q535:=checked (D q464 26) (f276 11)
lemma q536: Q q464 (f276 11):=qa 1 q465 (qb 1 1 q471 (qb 2 1 q476 (qb 3 1 q481 (qb 4 1 q486 (qb 5 1 q491 (qb 6 1 q492 (qb 7 1 q493 (qb 8 1 q499 (qb 9 1 q500 (qb 10 1 q505 (qb 11 1 q506 (qb 12 1 q507 (qb 13 1 q512 (qb 14 1 q513 (qb 15 2 q514 (qb 17 2 q515 (qb 19 1 q516 (qb 20 1 q517 (qb 21 2 q523 (qb 23 1 q524 (qb 24 1 q525 (qb 25 1 q530 q535))))))))))))))))))))))
lemma q463: Q (D r276 4) (f276 12):=ex276 9 (D r276 4) (by decide +kernel) (rootChecked eqq464 q536)
lemma q537: Q r276 (f276 12):=qa 1 q408 (qb 1 1 q422 (qb 2 1 q446 (qb 3 1 q451 q463)))
lemma s276:SubR 68719476672 12:=supportBound true hCELL c276 (bc s232 (bc s236 (bc s78 (bc s237 (bc s108 (bc s246 (bc s252 (bc s55 (bc s56 (bc s28 (bc s77 (bc s59 (bc s253 (bc s31 (bc s254 (bc s65 (bc s251 (bc s36 (bc s3 (bc s255 (bc s49 (bc s57 (bc s11 (bc s9 (bc s256to4095 (bc s116 (bc s67 (bc s240 (bc s61 (bc s62 (bc s257 ball_nil))))))))))))))))))))))))))))))) advice276 sel276 advice276OK q537
def m277:=pairWord 8
def w277:List W:=mkIw3710 12483 4227 []
abbrev f277:=fnN true 12483 4227 8256 m277 0
abbrev r277:=rsN m277 0 0 4 w277
lemma c277:chkN3710 12483 4227 8256 m277 0 0 4 [] w277 = true:=by decide +kernel
def q538:=checked r277 (f277 4)
lemma s277:Rb3710 12483 4:=pSubb3710 c277 ball_nil q538
def m278:=pairWord 8
def w278:List W:=mkIw3706 50331843 16777347 []
abbrev f278:=fnN true 50331843 16777347 33554496 m278 0
abbrev r278:=rsN m278 0 0 4 w278
lemma c278:chkN3706 50331843 16777347 33554496 m278 0 0 4 [] w278 = true:=by decide +kernel
def q539:=checked r278 (f278 4)
lemma s278:Rb3706 50331843 4:=pSubb3706 c278 ball_nil q539
lemma s278to3710:Rb3710 50331843 4:=changeBank (a:=A3706) (b:=A3710) (by decide +kernel) s278
def l279:List (ℕ × ℕ):=[(12483,5),(50331843,5)]
def g279:=0x820
def b279:=0x8a2
def m279:=pairWord 32
def w279:List W:=mkIw3710 587348195 553654435 l279
abbrev f279:=fnN true 587348195 553654435 33693760 m279 g279
abbrev r279:=rsN m279 g279 b279 7 w279
lemma c279:chkN3710 587348195 553654435 33693760 m279 g279 b279 7 l279 w279 = true:=by decide +kernel
def q540:=checked r279 (f279 7)
lemma s279:Rb3710 587348195 7:=pSubb3710 c279 (bc s277 (bc s278to3710 ball_nil)) q540
lemma s280:Rb3710 704817834 7:=mvv 4 0xc02463cc6d8 s279
def l281:List (ℕ × ℕ):=[(587348195,8),(704817834,8)]
def g281:=0x820
def b281:=0x820
def m281:=pairWord 55
def w281:List W:=mkIw3710 721599211 687904939 l281
lemma s281:Rb3710 721599211 8 :=
  eSubb3710 721599211 687904939 33694272 m281 g281 b281 8 l281 w281 (by decide +kernel) (bc s279 (bc s280 ball_nil)) (by decide +kernel)
lemma s282:Rb3710 596520995 7:=mvv 3 0x4864c75cb s279
def l283:List (ℕ × ℕ):=[(596520995,8)]
def g283:=0x20
def b283:=0x20
def m283:=pairWord 48
def w283:List W:=mkIw3710 732868651 698912811 l283
lemma s283:Rb3710 732868651 8 :=
  eSubb3710 732868651 698912811 33955840 m283 g283 b283 8 l283 w283 (by decide +kernel) (bc s282 ball_nil) (by decide +kernel)
def m284:=pairWord 8
def w284:List W:=mkIw3692 798723 528387 []
abbrev f284:=fnN true 798723 528387 270336 m284 0
abbrev r284:=rsN m284 0 0 4 w284
lemma c284:chkN3692 798723 528387 270336 m284 0 0 4 [] w284 = true:=by decide +kernel
def q541:=checked r284 (f284 4)
lemma s284:Rb3692 798723 4:=pSubb3692 c284 ball_nil q541
def l285:List (ℕ × ℕ):=[(798723,5)]
def g285:=0x20
def b285:=0x20
def m285:=pairWord 14
def w285:List W:=mkIw3692 2928651 2658315 l285
lemma s285:Rb3692 2928651 5 :=
  eSubb3692 2928651 2658315 270336 m285 g285 b285 5 l285 w285 (by decide +kernel) (bc s284 ball_nil) (by decide +kernel)
lemma s286:Rb3710 41610 4:=mvv 3 0xc02463cc s277
lemma s285to3710:Rb3710 2928651 5:=changeBank (a:=A3692) (b:=A3710) (by decide +kernel) s285
def l287:List (ℕ × ℕ):=[(2928651,6),(12483,5),(41610,5)]
def g287:=0x20820
def b287:=0x228a1
def m287:=pairWord 32
def w287:List W:=mkIw3710 2929355 2658443 l287
abbrev f287:=fnN true 2929355 2658443 270912 m287 g287
abbrev r287:=rsN m287 g287 b287 7 w287
lemma c287:chkN3710 2929355 2658443 270912 m287 g287 b287 7 l287 w287 = true:=by decide +kernel
def q542:=checked r287 (f287 7)
lemma s287:Rb3710 2929355 7:=pSubb3710 c287 (bc s285to3710 (bc s277 (bc s286 ball_nil))) q542
lemma s288:Rb3710 187433675 7:=mvv 3 0x60c64d6cf s287
lemma s289:Rb3706 167772810 4:=mvv 3 0xc02466d8 s278
def l290:List (ℕ × ℕ):=[(50331843,5),(167772810,5)]
def g290:=0x820
def b290:=0x820
def m290:=pairWord 18
def w290:List W:=mkIw3706 184550091 150995083 l290
lemma s290:Rb3706 184550091 5 :=
  eSubb3706 184550091 150995083 33555008 m290 g290 b290 5 l290 w290 (by decide +kernel) (bc s278 (bc s289 ball_nil)) (by decide +kernel)
def m291:=pairWord 8
def w291:List W:=mkIw3704 51118083 17301507 []
abbrev f291:=fnN true 51118083 17301507 33816576 m291 0
abbrev r291:=rsN m291 0 0 4 w291
lemma c291:chkN3704 51118083 17301507 33816576 m291 0 0 4 [] w291 = true:=by decide +kernel
def q543:=checked r291 (f291 4)
lemma s291:Rb3704 51118083 4:=pSubb3704 c291 ball_nil q543
def l292:List (ℕ × ℕ):=[(51118083,5)]
def g292:=0x20
def b292:=0x20
def m292:=pairWord 14
def w292:List W:=mkIw3704 187432971 153616395 l292
lemma s292:Rb3704 187432971 5 :=
  eSubb3704 187432971 153616395 33816576 m292 g292 b292 5 l292 w292 (by decide +kernel) (bc s291 ball_nil) (by decide +kernel)
lemma s290to3710:Rb3710 184550091 5:=changeBank (a:=A3706) (b:=A3710) (by decide +kernel) s290
lemma s292to3710:Rb3710 187432971 5:=changeBank (a:=A3704) (b:=A3710) (by decide +kernel) s292
def l293:List (ℕ × ℕ):=[(721599211,9),(732868651,9),(2929355,8),(187433675,8),(587348195,8),(704817834,8),(596520995,8),(2928651,6),(184550091,6),(187432971,6),(41610,5),(50331843,5)]
def g293:=0x820820820820820820
def b293:=0x9659249228a28a2861
def m293:=pairWord 84
def w293:List W:=mkIw3710 732871403 698914987 l293
abbrev f293:=fnN true 732871403 698914987 33956416 m293 g293
abbrev r293:=rsN m293 g293 b293 10 w293
lemma c293:chkN3710 732871403 698914987 33956416 m293 g293 b293 10 l293 w293 = true:=by decide +kernel
def q544:=checked r293 (f293 10)
lemma s293:Rb3710 732871403 10:=pSubb3710 c293 (bc s281 (bc s283 (bc s287 (bc s288 (bc s279 (bc s280 (bc s282 (bc s285to3710 (bc s290to3710 (bc s292to3710 (bc s286 (bc s278to3710 ball_nil)))))))))))) q544
lemma s294:Rb3710 988524218 10:=mvv 5 0x10028640c592718 s293
def l295:List (ℕ × ℕ):=[(732871403,11),(988524218,11)]
def g295:=0x820
def b295:=0x820
def m295:=pairWord 136
def w295:List W:=mkIw3710 1005567739 967415995 l295
lemma s295:Rb3710 1005567739 11 :=
  eSubb3710 1005567739 967415995 38151744 m295 g295 b295 11 l295 w295 (by decide +kernel) (bc s293 (bc s294 ball_nil)) (by decide +kernel)
def l296:List (ℕ × ℕ):=[(988524218,11)]
def g296:=0x20
def b296:=0x20
def m296:=pairWord 140
def w296:List W:=mkIw3710 63265550010 950634682 l296
lemma s296:Rb3710 63265550010 11 :=
  eSubb3710 63265550010 950634682 62314915328 m296 g296 b296 11 l296 w296 (by decide +kernel) (bc s294 ball_nil) (by decide +kernel)
def m297:=pairWord 8
def w297:List W:=mkIw3692 3222011907 1074266115 []
abbrev f297:=fnN true 3222011907 1074266115 2147745792 m297 0
abbrev r297:=rsN m297 0 0 4 w297
lemma c297:chkN3692 3222011907 1074266115 2147745792 m297 0 0 4 [] w297 = true:=by decide +kernel
def q545:=checked r297 (f297 4)
lemma s297:Rb3692 3222011907 4:=pSubb3692 c297 ball_nil q545
def l298:List (ℕ × ℕ):=[(3222011907,5)]
def g298:=0x20
def b298:=0x20
def m298:=pairWord 20
def w298:List W:=mkIw3692 20406075411 1074266131 l298
lemma s298:Rb3692 20406075411 5 :=
  eSubb3692 20406075411 1074266131 19331809280 m298 g298 b298 5 l298 w298 (by decide +kernel) (bc s297 ball_nil) (by decide +kernel)
lemma s299:Rb3704 306708498 4:=mvv 3 0x100592718 s291
def l300:List (ℕ × ℕ):=[(306708498,5)]
def g300:=0x20
def b300:=0x20
def m300:=pairWord 16
def w300:List W:=mkIw3704 19634061330 268959762 l300
lemma s300:Rb3704 19634061330 5 :=
  eSubb3704 19634061330 268959762 19365101568 m300 g300 b300 5 l300 w300 (by decide +kernel) (bc s299 ball_nil) (by decide +kernel)
lemma s298to3704:Rb3704 20406075411 5:=changeBank (a:=A3692) (b:=A3704) (by decide +kernel) s298
lemma s297to3704:Rb3704 3222011907 4:=changeBank (a:=A3692) (b:=A3704) (by decide +kernel) s297
def l301:List (ℕ × ℕ):=[(20406075411,6),(19634061330,6),(51118083,5),(306708498,5),(3222011907,5)]
def g301:=0x20820820
def b301:=0x238e38a2
def m301:=pairWord 35
def w301:List W:=mkIw3704 20724842515 1359478803 l301
abbrev f301:=fnN true 20724842515 1359478803 19365363712 m301 g301
abbrev ex301:=expand_refute true 20724842515 1359478803 19365363712 m301 g301
abbrev r301:=rsN m301 g301 b301 8 w301
lemma c301:chkN3704 20724842515 1359478803 19365363712 m301 g301 b301 8 l301 w301 = true:=by decide +kernel
def z301w0:W:=⟨0x134c0000,0x3fff8000,0x1ce739ce7,0x318c0000,0x1f18c1ce7,0x0,0x0,0x0⟩
def z301w1:W:=⟨0x4c0000,0xf8000,0xc6318c63,0xe0000,0xc63e0c63,0x0,0x0,0x0⟩
def z301w2:W:=⟨0x4c0000000,0x7c0000000,0x6318c6318,0x1c0000000,0x1f18c6318,0x41000,0x0,0x41000⟩
def z301w3:W:=⟨0x41040001,0x7c1f0001f,0x42108421,0x781e0001e,0x783e0843e,0x40040,0x0,0x40040⟩
def z301w4:W:=⟨0x410400010,0x3e007c00,0x4a5294a52,0x1a003400,0x49b293652,0x1001000,0x0,0x1001000⟩
def z301w5:W:=⟨0x13000000,0x3ff00000,0x108421084,0x37b00000,0x137b21084,0x1000001,0x0,0x1000001⟩
def z301w6:W:=⟨0x4c04c0000,0x7c00f8000,0x6f7bdef7b,0x100020000,0x137b26f7b,0x0,0x0,0x0⟩
def z301w7:W:=⟨0x414c0001,0x7c1ff801f,0xc6318c63,0x701ce001c,0x707ce0c7c,0x0,0x0,0x0⟩
def z301w8:W:=⟨0x4104c0010,0x3e0ffc00,0x4e739ce73,0x18063000,0x4d9363273,0x0,0x0,0x0⟩
def z301w9:W:=⟨0x4d3000000,0x7fff00000,0x739ce739c,0xc6300000,0xc63e739c,0x0,0x0,0x0⟩
def z301w10:W:=⟨0x53040001,0x7fff0001f,0x14a5294a5,0x6b5a0001a,0x6b5a294ba,0x0,0x0,0x0⟩
def z301w11:W:=⟨0x413400010,0x3ff07c00,0x5ad6b5ad6,0x12902400,0x5929b26d6,0x1000000,0x0,0x1000000⟩
def z301w12:W:=⟨0x4c1040001,0x7c1f0001f,0x6739ce739,0x180600006,0x1b26ce726,0x40000,0x0,0x40000⟩
def z301w13:W:=⟨0x4d0400010,0x7fe007c00,0x6b5ad6b5a,0x14a001400,0x14bad175a,0x1000,0x0,0x1000⟩
def z301w14:W:=⟨0x451440011,0x7fff07c1f,0x4e739ce73,0x318c0300c,0x318c9b26c,0x0,0x0,0x0⟩
def z301w15:W:=⟨0x4d3000013,0x7fff07fff,0x739ce739c,0xc6300c63,0xc63e0c63,0x0,0x0,0x0⟩
def z301w16:W:=⟨0x4c04c0013,0x7c00fffff,0x6f7bdef7b,0x100021084,0x137b21084,0x0,0x1000001,0x1000001⟩
def z301w17:W:=⟨0x134c0013,0x3fffffff,0x1ce739ce7,0x318c6318,0x1f18c6318,0x0,0x41000,0x41000⟩
def z301w18:W:=⟨0x492480012,0x3e0fffe0,0x7bdef7bde,0x2008420,0x783e0843e,0x0,0x40040,0x40040⟩
def z301w19:W:=⟨0xc30c0003,0x7c1ff83ff,0x35ad6b5ad,0x481290252,0x49b293652,0x0,0x1001000,0x1001000⟩
def zpalq547:List (List W):=[[z301w0,z301w1,z301w2,z301w3,z301w4,z301w5,z301w6,z301w7,z301w8,z301w9,z301w10,z301w11,z301w12,z301w13,z301w14,z301w15],[z301w16,z301w17,z301w18,z301w19]]
def q547: List St:=[frontierState zpalq547 5 0x430c30c20269800015 0x418820,frontierState zpalq547 5 0x410c30c00269800015 0x4188a0,frontierState zpalq547 5 0x410c30c00269800016 0x8311420,frontierState zpalq547 5 0x430c30c29809800015 0x419426,frontierState zpalq547 5 0x430410c29809800015 0x419446,frontierState zpalq547 5 0x430410c29809800016 0x8328826,frontierState zpalq547 5 0x430430420829800036 0x8228c27,frontierState zpalq547 5 0x410c10c28209800216 0x6229028,frontierState zpalq547 5 0x410c30c09a60000015 0x4184a9,frontierState zpalq547 5 0x430410c29a60000015 0x418449,frontierState zpalq547 5 0x410410c09a60000016 0x83088a9,frontierState zpalq547 5 0x430430420a60800035 0x41046a,frontierState zpalq547 5 0x410430400a60800036 0x8208caa,frontierState zpalq547 5 0x410c10c28268000215 0x31048b,frontierState zpalq547 5 0x430430429820800035 0x42846c,frontierState zpalq547 5 0x430410c29a08000215 0x32844d,frontierState zpalq547 5 0x430430428a28800235 0x22846e,frontierState zpalq547 5 0x410c10c28a28800235 0x22848e,frontierState zpalq547 5 0x410410428a28800236 0x450906e,frontierState zpalq547 5 0x430c30c29a60000275 0x4188af,frontierState zpalq547 5 0x430c30c29a60000276 0x831142f,frontierState zpalq547 5 0x410c30c09809800275 0x418830,frontierState zpalq547 5 0x430410c20269800275 0x419431,frontierState zpalq547 5 0x430430429249000255 0x411432,frontierState zpalq547 5 0x410c10c21861800075 0x311433]
lemma eqq547: q547 = E r301 true 20724842515 m301 g301 7:=by decide +kernel
def q548:=checked (T q547 11) (f301 7)
def q549:=checked (S q547 11 6) (f301 7)
def q550:=checked (D q547 17) (f301 7)
lemma q551: Q q547 (f301 7):=qa 11 q548 (qb 11 6 q549 q550)
lemma q546: Q r301 (f301 8):=ex301 5 r301 (by decide +kernel) (rootChecked eqq547 q551)
lemma s301:Rb3704 20724842515 8:=pSubb3704 c301 (bc s298to3704 (bc s300 (bc s291 (bc s299 (bc s297to3704 ball_nil))))) q546
def l302:List (ℕ × ℕ):=[(20724842515,9)]
def g302:=0x20
def b302:=0x20
def m302:=pairWord 60
def w302:List W:=mkIw3704 29451091995 1495793691 l302
lemma s302:Rb3704 29451091995 9 :=
  eSubb3704 29451091995 1495793691 27955298304 m302 g302 b302 9 l302 w302 (by decide +kernel) (bc s301 ball_nil) (by decide +kernel)
lemma s303:Rb3704 55629840435 9:=mvv 4 0x1435d575b8e1 s302
def l304:List (ℕ × ℕ):=[(29451091995,10),(55629840435,10)]
def g304:=0x820
def b304:=0x820
def m304:=pairWord 91
def w304:List W:=mkIw3704 64356089915 2041053243 l304
lemma s304:Rb3704 64356089915 10 :=
  eSubb3704 64356089915 2041053243 62315036672 m304 g304 b304 10 l304 w304 (by decide +kernel) (bc s302 (bc s303 ball_nil)) (by decide +kernel)
lemma s305:Rb3706 3221225667 4:=mvv 2 0x7987d9 s278
def l306:List (ℕ × ℕ):=[(3221225667,5)]
def g306:=0x20
def b306:=0x20
def m306:=pairWord 20
def w306:List W:=mkIw3706 11811160779 1073741963 l306
lemma s306:Rb3706 11811160779 5 :=
  eSubb3706 11811160779 1073741963 10737418816 m306 g306 b306 5 l306 w306 (by decide +kernel) (bc s305 ball_nil) (by decide +kernel)
def l307:List (ℕ × ℕ):=[(167772810,5)]
def g307:=0x20
def b307:=0x20
def m307:=pairWord 16
def w307:List W:=mkIw3706 10905191050 134217866 l307
lemma s307:Rb3706 10905191050 5 :=
  eSubb3706 10905191050 134217866 10770973184 m307 g307 b307 5 l307 w307 (by decide +kernel) (bc s289 ball_nil) (by decide +kernel)
def l308:List (ℕ × ℕ):=[(11811160779,6),(10905191050,6),(50331843,5),(167772810,5),(3221225667,5)]
def g308:=0x20820820
def b308:=0x238e38a2
def m308:=pairWord 35
def w308:List W:=mkIw3706 11995710155 1224736907 l308
abbrev f308:=fnN true 11995710155 1224736907 10770973248 m308 g308
abbrev ex308:=expand_refute true 11995710155 1224736907 10770973248 m308 g308
abbrev r308:=rsN m308 g308 b308 8 w308
lemma c308:chkN3706 11995710155 1224736907 10770973248 m308 g308 b308 8 l308 w308 = true:=by decide +kernel
def z308w0:W:=⟨0xb0002c0,0x3fff8000,0x1ce739ce7,0x318c0000,0x1f18c1ce7,0x0,0x0,0x0⟩
def z308w1:W:=⟨0x2c0,0xf8000,0xc6318c63,0xe0000,0xc63e0c63,0x0,0x0,0x0⟩
def z308w2:W:=⟨0x2c0000000,0x7c0000000,0x6318c6318,0x1c0000000,0x1f18c6318,0x41000,0x0,0x41000⟩
def z308w3:W:=⟨0x41000041,0x7c1f0001f,0x42108421,0x781e0001e,0x783e0843e,0x40040,0x0,0x40040⟩
def z308w4:W:=⟨0x208000208,0x3e007c00,0x4a5294a52,0x1a003400,0x49b293652,0x1001000,0x0,0x1001000⟩
def z308w5:W:=⟨0xb000000,0x3ff00000,0x108421084,0x37b00000,0x137b21084,0x1000001,0x0,0x1000001⟩
def z308w6:W:=⟨0x2c00002c0,0x7c00f8000,0x6f7bdef7b,0x100020000,0x137b26f7b,0x0,0x0,0x0⟩
def z308w7:W:=⟨0x410002c1,0x7c1ff801f,0xc6318c63,0x701ce001c,0x707ce0c7c,0x0,0x0,0x0⟩
def z308w8:W:=⟨0x2080002c8,0x3e0ffc00,0x4e739ce73,0x18063000,0x4d9363273,0x0,0x0,0x0⟩
def z308w9:W:=⟨0x2cb000000,0x7fff00000,0x739ce739c,0xc6300000,0xc63e739c,0x0,0x0,0x0⟩
def z308w10:W:=⟨0x4b000041,0x7fff0001f,0x14a5294a5,0x6b5a0001a,0x6b5a294ba,0x0,0x0,0x0⟩
def z308w11:W:=⟨0x20b000208,0x3ff07c00,0x5ad6b5ad6,0x12902400,0x5929b26d6,0x1000000,0x0,0x1000000⟩
def z308w12:W:=⟨0x2c1000041,0x7c1f0001f,0x6739ce739,0x180600006,0x1b26ce726,0x40000,0x0,0x40000⟩
def z308w13:W:=⟨0x2c8000208,0x7fe007c00,0x6b5ad6b5a,0x14a001400,0x14bad175a,0x1000,0x0,0x1000⟩
def z308w14:W:=⟨0x249000249,0x7fff07c1f,0x4e739ce73,0x318c0300c,0x318c9b26c,0x0,0x0,0x0⟩
def z308w15:W:=⟨0x2cb00000b,0x7fff07fff,0x739ce739c,0xc6300c63,0xc63e0c63,0x0,0x0,0x0⟩
def z308w16:W:=⟨0x2c00002cb,0x7c00fffff,0x6f7bdef7b,0x100021084,0x137b21084,0x0,0x1000001,0x1000001⟩
def z308w17:W:=⟨0xb0002cb,0x3fffffff,0x1ce739ce7,0x318c6318,0x1f18c6318,0x0,0x41000,0x41000⟩
def z308w18:W:=⟨0x28a00028a,0x3e0fffe0,0x7bdef7bde,0x2008420,0x783e0843e,0x0,0x40040,0x40040⟩
def z308w19:W:=⟨0xc30000c3,0x7c1ff83ff,0x35ad6b5ad,0x481290252,0x49b293652,0x0,0x1001000,0x1001000⟩
def zpalq553:List (List W):=[[z308w0,z308w1,z308w2,z308w3,z308w4,z308w5,z308w6,z308w7,z308w8,z308w9,z308w10,z308w11,z308w12,z308w13,z308w14,z308w15],[z308w16,z308w17,z308w18,z308w19]]
def q553: List St:=[frontierState zpalq553 5 0x430c30c20160005815 0x418820,frontierState zpalq553 5 0x410c30c00160005815 0x4188a0,frontierState zpalq553 5 0x410c30c00160005816 0x8311420,frontierState zpalq553 5 0x430c30c25800005815 0x419426,frontierState zpalq553 5 0x430410c25800005815 0x419446,frontierState zpalq553 5 0x430410c25800005816 0x8328826,frontierState zpalq553 5 0x430430420820005836 0x8228c27,frontierState zpalq553 5 0x410c10c24100005916 0x6229028,frontierState zpalq553 5 0x410c30c05960000015 0x4184a9,frontierState zpalq553 5 0x430410c25960000015 0x418449,frontierState zpalq553 5 0x410410c05960000016 0x83088a9,frontierState zpalq553 5 0x430430420960000835 0x41046a,frontierState zpalq553 5 0x410430400960000836 0x8208caa,frontierState zpalq553 5 0x410c10c24160004115 0x31048b,frontierState zpalq553 5 0x430430425820000835 0x42846c,frontierState zpalq553 5 0x430410c25900004115 0x32844d,frontierState zpalq553 5 0x430430424920004935 0x22846e,frontierState zpalq553 5 0x410c10c24920004935 0x22848e,frontierState zpalq553 5 0x410410424920004936 0x450906e,frontierState zpalq553 5 0x430c30c25960000175 0x4188af,frontierState zpalq553 5 0x430c30c25960000176 0x831142f,frontierState zpalq553 5 0x410c30c05800005975 0x418830,frontierState zpalq553 5 0x430410c20160005975 0x419431,frontierState zpalq553 5 0x430430425140005155 0x411432,frontierState zpalq553 5 0x410c10c21860001875 0x311433]
lemma eqq553: q553 = E r308 true 11995710155 m308 g308 7:=by decide +kernel
def q554:=checked (T q553 11) (f308 7)
def q555:=checked (S q553 11 6) (f308 7)
def q556:=checked (D q553 17) (f308 7)
lemma q557: Q q553 (f308 7):=qa 11 q554 (qb 11 6 q555 q556)
lemma q552: Q r308 (f308 8):=ex308 5 r308 (by decide +kernel) (rootChecked eqq553 q557)
lemma s308:Rb3706 11995710155 8:=pSubb3706 c308 (bc s306 (bc s307 (bc s278 (bc s289 (bc s305 ball_nil))))) q552
lemma s309:Rb3706 20719862995 8:=mvv 4 0x10328971b8a1 s308
def l310:List (ℕ × ℕ):=[(11995710155,9),(20719862995,9)]
def g310:=0x820
def b310:=0x820
def m310:=pairWord 63
def w310:List W:=mkIw3706 29444015835 1493172379 l310
lemma s310:Rb3706 29444015835 9 :=
  eSubb3706 29444015835 1493172379 27950843456 m310 g310 b310 9 l310 w310 (by decide +kernel) (bc s308 (bc s309 ball_nil)) (by decide +kernel)
def l311:List (ℕ × ℕ):=[(11995710155,9)]
def g311:=0x20
def b311:=0x20
def m311:=pairWord 60
def w311:List W:=mkIw3706 46892321515 1761609899 l311
lemma s311:Rb3706 46892321515 9 :=
  eSubb3706 46892321515 1761609899 45130711616 m311 g311 b311 9 l311 w311 (by decide +kernel) (bc s308 ball_nil) (by decide +kernel)
lemma s312:Rb3706 55616474355 9:=mvv 4 0x10328971b8a1 s311
def l313:List (ℕ × ℕ):=[(29444015835,10),(46892321515,10),(55616474355,10)]
def g313:=0x20820
def b313:=0x20820
def m313:=pairWord 96
def w313:List W:=mkIw3706 64340627195 2030045371 l313
lemma s313:Rb3706 64340627195 10 :=
  eSubb3706 64340627195 2030045371 62310581824 m313 g313 b313 10 l313 w313 (by decide +kernel) (bc s310 (bc s311 (bc s312 ball_nil))) (by decide +kernel)
lemma s314:Rb3692 4792338 4:=mvv 3 0x10040c592 s284
def l315:List (ℕ × ℕ):=[(4792338,5)]
def g315:=0x20
def b315:=0x20
def m315:=pairWord 16
def w315:List W:=mkIw3692 19332145170 589842 l315
lemma s315:Rb3692 19332145170 5 :=
  eSubb3692 19332145170 589842 19331555328 m315 g315 b315 5 l315 w315 (by decide +kernel) (bc s314 ball_nil) (by decide +kernel)
def l316:List (ℕ × ℕ):=[(20406075411,6),(19332145170,6),(798723,5),(4792338,5),(3222011907,5)]
def g316:=0x20820820
def b316:=0x238e38a2
def m316:=pairWord 35
def w316:List W:=mkIw3692 20406153235 1074335763 l316
abbrev f316:=fnN true 20406153235 1074335763 19331817472 m316 g316
abbrev ex316:=expand_refute true 20406153235 1074335763 19331817472 m316 g316
abbrev r316:=rsN m316 g316 b316 8 w316
lemma c316:chkN3692 20406153235 1074335763 19331817472 m316 g316 b316 8 l316 w316 = true:=by decide +kernel
def z316w0:W:=⟨0x4d3000,0x3fff8000,0x1ce739ce7,0x318c0000,0x1f18c1ce7,0x0,0x0,0x0⟩
def z316w1:W:=⟨0x13000,0x1ff8000,0x42108421,0x1ef0000,0x43ef0421,0x1000001,0x0,0x1000001⟩
def z316w2:W:=⟨0x4c0000000,0x7c0000000,0x6318c6318,0x1c0000000,0x1f18c6318,0x41000,0x0,0x41000⟩
def z316w3:W:=⟨0x40041001,0x7c00f801f,0x84210842,0x7400e801d,0x7442e885d,0x40040,0x0,0x40040⟩
def z316w4:W:=⟨0x400410010,0x1f07c00,0x5294a5294,0xb02c00,0x528ba2e94,0x1001000,0x0,0x1001000⟩
def z316w5:W:=⟨0x4c0000,0x3e000000,0x18c6318c6,0x32000000,0x1b26318c6,0x0,0x0,0x0⟩
def z316w6:W:=⟨0x4c0013000,0x7c1ff8000,0x6739ce739,0x180630000,0x1b2636739,0x0,0x0,0x0⟩
def z316w7:W:=⟨0x40053001,0x7c1ff801f,0xc6318c63,0x701ce001c,0x707ce0c7c,0x0,0x0,0x0⟩
def z316w8:W:=⟨0x400413010,0x1fffc00,0x56b5ad6b5,0xa52800,0x56aa52ab5,0x1000000,0x0,0x1000000⟩
def z316w9:W:=⟨0x4c04c0000,0x7fe000000,0x7bdef7bde,0x42000000,0x43ef7bde,0x0,0x0,0x0⟩
def z316w10:W:=⟨0x404c1001,0x7fe0f801f,0x18c6318c6,0x6720c8019,0x6726c98d9,0x0,0x0,0x0⟩
def z316w11:W:=⟨0x4004d0010,0x3ff07c00,0x5ad6b5ad6,0x12902400,0x5929b26d6,0x0,0x0,0x0⟩
def z316w12:W:=⟨0x4c0041001,0x7c00f801f,0x6b5ad6b5a,0x140028005,0x175a2eb45,0x40000,0x0,0x40000⟩
def z316w13:W:=⟨0x4c0410010,0x7c1f07c00,0x739ce739c,0xc0300c00,0xf83e0f9c,0x1000,0x0,0x1000⟩
def z316w14:W:=⟨0x440451011,0x7c1fffc1f,0x5ad6b5ad6,0x24094a409,0x26c94a6c9,0x0,0x0,0x0⟩
def z316w15:W:=⟨0x4c04c0013,0x7fe007fff,0x7bdef7bde,0x42000421,0x43ef0421,0x0,0x1000001,0x1000001⟩
def z316w16:W:=⟨0x4c0013013,0x7c1ffffff,0x6739ce739,0x1806318c6,0x1b26318c6,0x0,0x0,0x0⟩
def z316w17:W:=⟨0x4d3013,0x3fffffff,0x1ce739ce7,0x318c6318,0x1f18c6318,0x0,0x41000,0x41000⟩
def z316w18:W:=⟨0x480492012,0x3ff07fe0,0x77bdef7bd,0x4200840,0x7442e885d,0x0,0x40040,0x40040⟩
def z316w19:W:=⟨0xc00c3003,0x7fe0f83ff,0x2d6b5ad6b,0x5280a0294,0x528ba2e94,0x0,0x1001000,0x1001000⟩
def zpalq559:List (List W):=[[z316w0,z316w1,z316w2,z316w3,z316w4,z316w5,z316w6,z316w7,z316w8,z316w9,z316w10,z316w11,z316w12,z316w13,z316w14,z316w15],[z316w16,z316w17,z316w18,z316w19]]
def q559: List St:=[frontierState zpalq559 5 0x410c30c00009a60015 0x418820,frontierState zpalq559 5 0x430c30c20009a60015 0x4188a0,frontierState zpalq559 5 0x410c30c00009a60016 0x8311420,frontierState zpalq559 5 0x410c30c09800260015 0x419426,frontierState zpalq559 5 0x430410c29800260015 0x419446,frontierState zpalq559 5 0x410410c09800260016 0x8328826,frontierState zpalq559 5 0x430430420800a60035 0x411467,frontierState zpalq559 5 0x410430400800a60036 0x8228c27,frontierState zpalq559 5 0x410c10c28008260215 0x311488,frontierState zpalq559 5 0x430c30c29809800015 0x4184a9,frontierState zpalq559 5 0x430410c29809800015 0x418449,frontierState zpalq559 5 0x430410c29809800016 0x83088a9,frontierState zpalq559 5 0x430430420809820036 0x8208caa,frontierState zpalq559 5 0x410c10c28009a00216 0x62090ab,frontierState zpalq559 5 0x430430429800820035 0x42846c,frontierState zpalq559 5 0x430410c29808200215 0x32844d,frontierState zpalq559 5 0x430430428808a20235 0x22846e,frontierState zpalq559 5 0x410c10c28808a20235 0x22848e,frontierState zpalq559 5 0x410410428808a20236 0x450906e,frontierState zpalq559 5 0x410c30c09809800275 0x4188af,frontierState zpalq559 5 0x430c30c29800260275 0x418830,frontierState zpalq559 5 0x430c30c29800260276 0x83104b0,frontierState zpalq559 5 0x430410c20009a60275 0x419431,frontierState zpalq559 5 0x430430429009240255 0x411432,frontierState zpalq559 5 0x410c10c21801860075 0x311433]
lemma eqq559: q559 = E r316 true 20406153235 m316 g316 7:=by decide +kernel
def q560:=checked (T q559 8) (f316 7)
def q561:=checked (S q559 8 9) (f316 7)
def q562:=checked (D q559 17) (f316 7)
lemma q563: Q q559 (f316 7):=qa 8 q560 (qb 8 9 q561 q562)
lemma q558: Q r316 (f316 8):=ex316 5 r316 (by decide +kernel) (rootChecked eqq559 q563)
lemma s316:Rb3692 20406153235 8:=pSubb3692 c316 (bc s298 (bc s315 (bc s284 (bc s314 (bc s297 ball_nil))))) q558
def l317:List (ℕ × ℕ):=[(20406153235,9)]
def g317:=0x20
def b317:=0x20
def m317:=pairWord 60
def w317:List W:=mkIw3692 28998217755 1076465691 l317
lemma s317:Rb3692 28998217755 9 :=
  eSubb3692 28998217755 1076465691 27921752064 m317 g317 b317 9 l317 w317 (by decide +kernel) (bc s316 ball_nil) (by decide +kernel)
lemma s304to3710:Rb3710 64356089915 10:=changeBank (a:=A3704) (b:=A3710) (by decide +kernel) s304
lemma s313to3710:Rb3710 64340627195 10:=changeBank (a:=A3706) (b:=A3710) (by decide +kernel) s313
lemma s302to3710:Rb3710 29451091995 9:=changeBank (a:=A3704) (b:=A3710) (by decide +kernel) s302
lemma s317to3710:Rb3710 28998217755 9:=changeBank (a:=A3692) (b:=A3710) (by decide +kernel) s317
lemma s312to3710:Rb3710 55616474355 9:=changeBank (a:=A3706) (b:=A3710) (by decide +kernel) s312
lemma s310to3710:Rb3710 29444015835 9:=changeBank (a:=A3706) (b:=A3710) (by decide +kernel) s310
def l318:List (ℕ × ℕ):=[(1005567739,12),(63265550010,12),(732871403,11),(64356089915,11),(64340627195,11),(29451091995,10),(28998217755,10),(55616474355,10),(29444015835,10)]
def g318:=0x20820820820820
def b318:=0x238e38e28a2861
def m318:=pairWord 315
def w318:List W:=mkIw3710 68719476735 2042206655 l318
abbrev f318:=fnN true 68719476735 2042206655 66677270080 m318 g318
abbrev r318:=rsN m318 g318 b318 13 w318
lemma c318:chkN3710 68719476735 2042206655 66677270080 m318 g318 b318 13 l318 w318 = true:=by decide +kernel
def q564:=checked r318 (f318 13)
lemma s318:Rb3710 68719476735 13:=pSubb3710 c318 (bc s295 (bc s296 (bc s293 (bc s304to3710 (bc s313to3710 (bc s302to3710 (bc s317to3710 (bc s312to3710 (bc s310to3710 ball_nil))))))))) q564
lemma hit318:validCut true TARGET_FULL CELL_FULL ⟨68719476735,13,A3710⟩:=⟨by decide,by decide,by decide,s318⟩
def advice:List SupportCut:=[⟨68719476735,13,A3710⟩]
lemma adviceOK:∀ c ∈ advice, validCut true TARGET_FULL CELL_FULL c:=(bc hit318 ball_nil)
def sel319 (x:ℕ):=0
def l319:List (ℕ × ℕ):=[(64356335355,13),(66537906045,13),(68719476672,13)]
def g319:=0x20820
def b319:=0x20820
def m319:=pairWord 315
def w319:List W:=mkIw 68719476735 2042206655 l319
abbrev f319:=fnN true 68719476735 2042206655 66677270080 m319 g319
abbrev r319:=(rsN m319 g319 b319 13 w319).filter (fun s => !(hitAt 13 s.ws advice sel319))
lemma c319:chkN 68719476735 2042206655 66677270080 m319 g319 b319 13 l319 w319 = true:=by decide +kernel
def q565:=checked r319 (f319 13)
lemma main_refute:SubR CELL_FULL 13:=supportBound true hCELL c319 (bc s228 (bc s229 (bc s276 ball_nil))) advice sel319 adviceOK q565
end Checks
theorem refute_core (C : Circuit) (hF : ∀ g ∈ C.gates, okGateN g) (hs : C.size ≤ 13)
    (hrep : PEqualNP.Represents.Represents (fun (u : Fin 6) (v : Fin 6) => (2042206655 : ℕ).testBit (6 * u.val + v.val)) C) : False := by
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
end PEqualNP.Outside.V_meta_125268__k14_aux

namespace PEqualNP.Outside.V_meta_125268__k14.Wit
open PEqualNP.CircuitLowerBounds
def wit : Circuit :=
  ⟨[⟨.or, [1, 2]⟩,
    ⟨.or, [1, 3]⟩,
    ⟨.or, [13, 0]⟩,
    ⟨.or, [13, 7]⟩,
    ⟨.or, [15, 8]⟩,
    ⟨.or, [9, 10]⟩,
    ⟨.and, [17, 12]⟩,
    ⟨.or, [18, 4]⟩,
    ⟨.or, [19, 6]⟩,
    ⟨.or, [20, 10]⟩,
    ⟨.and, [21, 16]⟩,
    ⟨.or, [20, 14]⟩,
    ⟨.not, [22]⟩,
    ⟨.and, [23, 24]⟩], 25⟩
lemma legal : PEqualNP.MetaComplexity.FanInTwo wit := by
  simp [PEqualNP.MetaComplexity.FanInTwo, wit]
lemma earlier : PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 wit := by decide
end PEqualNP.Outside.V_meta_125268__k14.Wit

open PEqualNP.Outside.V_meta_125268__k14.Wit in
theorem PEqualNP.Outside.V_meta_125268__k14 : (
(∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 2042206655 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 2042206655 (6 * i.val + j.val)) C →
  14 ≤ C.size)
) := by
  refine ⟨⟨wit, legal, earlier, by decide, by decide +kernel⟩, ?_⟩
  intro C hf _ hr
  by_contra hlt
  exact PEqualNP.Outside.V_meta_125268__k14_aux.refute_core C (fun g hg => ⟨(hf g hg).1, (hf g hg).2⟩) (by omega) hr
