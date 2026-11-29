import Mathlib
import PEqualNP.Defs
-- Counting, expansion, and stack routines adapted from the pinned proofs
-- L_lib_903, L_lib_904, and L_lib_931 in lean/PEqualNP/Outside,
-- commit 7e5c5d88e7f73ad51b9fdf19246ef8ea4ad83bdc.
-- The residual routine permits unrestricted linear incidence; the round
-- driver preserves the exact mixed-radix branching factor.
namespace PEqualNP.Outside.L_lib_905
open Turing.TM2 renaming step → zd, stepAux → zi
open List renaming range → zg, mem_range → zE, mem_map → zX, getElem?_eq_getElem → Zb, map → Zd, replicate → Ze, length_cons → Zf, length_append → Zg, mem_cons → Zk, map_map → Zl, map_congr_left → Zm, sum_cons → Zo, mem_flatMap → Zt, map_cons → Zv, sum_append → Zw, flatMap_cons → Zx, length_nil → ZC, flatMap_append → ZD, sum_singleton → ZE, length_range → ZK, tail_cons → ZN, map_append → ZQ, mem_filter → ZS, length_map → ZU, filterMap_cons → ZY, filterMap_append → ZZ, reverse_reverse → yd, map_singleton → yi, mem_toFinset → yk, filter_sublist → yn, append_assoc → yo, map_id → yy, getElem?_eq_none → yH, mem_append → yN, cons_append → Yd, length → Ye, length_replicate → Yj, take_succ_eq_append_getElem → Yn, sum_le_length_nsmul → Yo, filter_cons → Yr, mem_singleton → Yu, nil_append → Yw, length_drop → Yx, ext_getElem → Yz, flatMap_singleton → YA, sum_nil → YB, toFinset_card_of_nodup → YC, mem_iff_getElem → YM, head?_nil → YO, tail_nil → YR, head?_cons → YS, singleton_append → YU, flatMap_map → YV, toFinset → YX, getElem_mem → Ue, map_reverse → Uh, takeWhile_cons → Ui, replicate_succ → Uj, length_singleton → Uk, length_take_of_le → Un, getElem_map → Uo, getElem_range → Up, getD_cons_zero → Uq, mem_of_mem_filter → Ux, mem_filterMap → Uy, filterMap_reverse → UD, takeWhile_append_of_pos → UG, range_succ_eq_map → UJ, nodup_iff_injective_getElem → UK, length_eq_zero_iff → UM, nodup_iff_injective_get → UQ, getElem?_append_left → UR, getElem?_append_right → US
open Finset renaming mem_filter → zp, univ → zq, mem_sdiff → Zh, ext → Zi, sum_congr → Zj, mem_image → Zn, mem_univ → Zr, card → Zu, mem_union → Zy, card_le_card → Zz, mem_map → ZF, disjoint_left → ZI, range → ZL, mem_powerset → ZM, card_eq_zero → ZT, mapEmbedding → ys, card_filter → yU, sum_filter → yX, card_pos → Yh, mem_range → Yi, sdiff_subset → Ym, card_eq_one → Ys, mem_biUnion → Yt, sum_range_succ → YD, mem_singleton_self → YI, mem_singleton → YJ, eq_of_subset_of_card_le → YK, mem_coe → YL, card_biUnion → YY, card_union_of_disjoint → Ua, card_eq_two → Ud, eq_empty_iff_forall_notMem → Ul, subset_inter → Um, card_image_le → Uv, card_sdiff_of_subset → UA, inter_subset_left → UB, singleton_subset_iff → UI, inter_subset_right → UL, powersetCard_eq_filter → UN, filter_eq_empty_iff → UO
open Or renaming inr → zs, inl → zw
open Nat renaming card → zZ, card_eq_fintype_card → Zp, zero_le → Zs, mul_le_mul_left → ZA, mul_comm → ZG, card_congr → ZH, add_zero → ZJ, add_eq_zero_iff → ZR, div_lt_iff_lt_mul → yg, mul_le_mul_right → yz, pow_le_pow_left → Yb, mul_le_mul → Yc, mod_eq_of_lt → Yf, pow_le_pow_right → Yk, le_of_lt → Yl, mod_mod → Yp, ne_of_lt → Yq, add_mul_mod_self_left → Yy, mod_add_div → YE, add_mul → YF, le_of_not_gt → YG, add_comm → YH, add_mul_div_left → YW, not_lt_of_ge → YZ, div_eq_of_lt → Us, succ_ne_zero → Uu, strong_induction_on → Uz, testBit_eq_decide_div_mod_eq → UE, mod_two_eq_zero_or_one → UF, le_mul_of_pos_left → UP
open Subtype renaming ext → Za, val → Zq
open Equiv renaming refl → Zc, ofBijective → Uc
open Polynomial renaming eval → ZB, eval_X → ZO, eval_comp → Uf, eval_monomial → UC
open Fintype renaming ofList → ZP, card → Ya, piFinset → Uw
open Function renaming update_idem → ZV, update_eq_self_iff → ZW, iterate_zero_apply → Yg, iterate_succ_apply → YN, iterate_zero → UH
open Option renaming getD_some → ZX, isSome_none → YP, isSome_some → YT, toList_some → Ug, some → J, none → Z
open Sum renaming elim → yf, getRight? → yv, getLeft? → yw
open Bool renaming cond_true → Yv, cond_false → YQ, false_eq_true → Ut, true → UT, false → UU
open SimpleGraph renaming mem_edgeSet → Ub
open Fin renaming sum_univ_eq_sum_range → Ur
abbrev UV := List
abbrev UW := Finset
abbrev UX := Polynomial
abbrev UY := SimpleGraph
abbrev UZ := Option
abbrev Va := Bool
abbrev Vb := Fin
section A
open Finset
namespace DR.R0
variable {α:Type*} [DecidableEq α]
abbrev Rows (α:Type*):=UW (UW α)
def Linear (H:Rows α):Prop:=
  ∀ R∈H,∀ S∈H,R≠S→(R ∩ S).card≤1
def HU (U:UW α) (H M:Rows α) (s:Nat):Prop:=
  (∀ e∈M,∀ f∈M,e≠f→Disjoint e f)∧
  (∀ e∈M,e.card=2∧e ⊆ U)∧
  (∀ R∈H,∃ e∈M,e ⊆ R)∧M.card=s
theorem Bh (U:UW α) {H M:Rows α} {s:Nat}
    (h:HU U H M s) {R:UW α} (hR:R∈H):2≤R.card:=by
  obtain ⟨e,he,heR⟩:=h.2.2.1 R hR
  simpa [(h.2.1 e he).1] using card_le_card heR
theorem Jw (U C:UW α) {H M:Rows α} {s:Nat}
    (lin:Linear H) (h:HU U H M s):
    (H.filter (fun R=>R ⊆ C)).card≤(M.filter (fun e=>e ⊆ C)).card∧
      2*(H.filter (fun R=>R ⊆ C)).card≤C.card:=by
  classical
  let f (R:UW α):UW α:=if hr:R∈H then
    Classical.choose (h.2.2.1 R hr) else ∅
  have hf {R:UW α} (hr:R∈H):f R∈M∧f R ⊆ R:=by
    simpa only [f,dite_eq_left hr] using Classical.choose_spec (h.2.2.1 R hr)
  let HC:=H.filter (fun R=>R ⊆ C)
  let MC:=M.filter (fun e=>e ⊆ C)
  have hi:HC.card≤MC.card:=by
    apply Finset.card_le_card_of_injOn f
    · intro R hR
      change R∈HC at hR
      obtain ⟨hRH,hRC⟩:=mem_filter.mp hR
      exact mem_filter.mpr ⟨(hf hRH).1,(hf hRH).2.trans hRC⟩
    · intro R hR S hS he
      change R∈HC at hR
      change S∈HC at hS
      have hr:=(mem_filter.mp hR).1
      have hs:=(mem_filter.mp hS).1
      by_contra hn
      have hsub:f R ⊆ R ∩ S:=by
        intro a ha
        exact mem_inter.mpr ⟨(hf hr).2 ha,(hf hs).2 (he ▸ ha)⟩
      have htwo:=card_le_card hsub
      rw [(h.2.1 _ (hf hr).1).1] at htwo
      exact (by have:=lin R hr S hs hn;omega:False)
  have hd:(MC:Set (UW α)).PairwiseDisjoint id:=by
    intro e he f hf hne
    exact h.1 _ (mem_filter.mp he).1 _ (mem_filter.mp hf).1 hne
  have hsum:(MC.biUnion id).card=2*MC.card:=by
    rw [YY hd]
    calc
      _ = ∑ _x∈MC,2:=Zj rfl (fun e he=>(h.2.1 e (mem_filter.mp he).1).1)
      _ =2*MC.card:=by simp [ZG]
  have hsub:MC.biUnion id ⊆ C:=by
    intro a ha
    obtain ⟨e,he,ha'⟩:=mem_biUnion.mp ha
    exact (mem_filter.mp he).2 ha'
  have hb:=card_le_card hsub
  rw [hsum] at hb
  change HC.card≤MC.card∧2*HC.card≤C.card
  exact ⟨hi,by omega⟩
theorem Bd [Fintype α] (U:UW α) (H:Rows α) (s:Nat)
    (lin:Linear H)
    (bad:(∃ R∈H,R.card<2)∨
      (∃ C:UW α,C.card<2*(H.filter (fun R=>R ⊆ C)).card)):
    zZ {M:Rows α//HU U H M s}=0:=by
  have hEmpty:IsEmpty {M:Rows α//HU U H M s}:=⟨by
    intro ⟨M,hM⟩
    rcases bad with ⟨R,hrH,hR⟩ | ⟨C,hC⟩
    · exact (YZ (Bh U hM hrH)) hR
    · exact (YZ (Jw U C lin hM).2) hC⟩
  letI:=hEmpty
  simp [Zp]
theorem GN (U:UW α) {H M:Rows α} {s:Nat}
    (hU: ∀ R∈H,R ⊆ U) (lin:Linear H) (h:HU U H M s):
    H.card≤ s:=by
  classical
  have hi:=(Jw U U lin h).1
  have hHU:H.filter (fun R=>R ⊆ U)=H:=filter_true_of_mem hU
  have hMU:M.filter (fun e=>e ⊆ U)=M:=filter_true_of_mem (fun e he=>(h.2.1 e he).2)
  rwa [hHU,hMU,h.2.2.2] at hi
theorem Go [Fintype α] (U:UW α) (H:Rows α) (s:Nat)
    (hU: ∀ R∈H,R ⊆ U) (lin:Linear H) (HY:s<H.card):
    zZ {M:Rows α//HU U H M s}=0:=by
  let hEmpty:IsEmpty {M:Rows α//HU U H M s}:=
    ⟨fun M=>(YZ (GN U hU lin M.2)) HY⟩
  exact Nat.card_of_isEmpty
theorem Md {U:UW α} {H M:Rows α} {s:Nat}
    (h:HU U H M s) {R:UW α} (hR:R∈H) (hc:R.card≤3):
    ∃! e,e∈M∧e ⊆ R:=by
  obtain ⟨e,he,heR⟩:=h.2.2.1 R hR
  refine ⟨e,⟨he,heR⟩,?_⟩
  rintro f ⟨hf,hfR⟩
  by_contra hn
  have hd:=h.1 f hf e he hn
  have hu:f ∪ e ⊆ R:=union_subset hfR heR
  have hh:=card_le_card hu
  rw [Ua hd,(h.2.1 f hf).1,(h.2.1 e he).1] at hh
  omega
end DR.R0
open Finset
namespace DR.R1
variable {α:Type*} [DecidableEq α]
abbrev Rows (α:Type*):=UW (UW α)
abbrev VB (U:UW α) (H:Rows α):=U⊕H
def graph (U:UW α) (H:Rows α):UY (VB U H) where
  Adj
  | .inl a,.inr R=>a.1∈R.1
  | .inr R,.inl a=>a.1∈R.1
  | _,_ =>False
  symm:=by constructor;intro a b;cases a<;>cases b<;>exact fun h=>h
  loopless:=by constructor;intro a;cases a<;>exact not_false
def Xg (U:UW α) (H:Rows α) (h: ∀ R∈H,R ⊆ U)
    (i:Σ R:H,R.val):(graph U H).edgeSet:=
  ⟨s(Sum.inl ⟨i.2.1,h i.1.1 i.1.2 i.2.2⟩,Sum.inr i.1),by
     exact (Ub (G:=graph U H)).mpr i.2.2⟩
theorem BV (U:UW α) (H:Rows α) (h: ∀ R∈H,R ⊆ U):
    Function.Bijective (Xg U H h):=by
  constructor
  · rintro ⟨R,a⟩ ⟨S,b⟩ he
    have hv:=congrArg Zq he
    rw [Xg,Xg,Sym2.eq_iff] at hv
    rcases hv with ⟨ha,hr⟩ | ⟨hh,_⟩
    · have hr' :R=S:=Sum.inr.inj hr
      subst S
      have ha' :(⟨a.val,h R.1 R.2 a.2⟩:U)=⟨b.val,h R.1 R.2 b.2⟩:=Sum.inl.inj ha
      have hab:a=b:=Za (congrArg (fun u:U=>u.val) ha')
      subst b
      rfl
    · exact (Sum.inl_ne_inr hh).elim
  · rintro ⟨z,hz⟩
    induction z using Sym2.inductionOn with
    | _ a b=>
      have hab:=(Ub (G:=graph U H)).mp hz
      cases a with
      | inl a=>
        cases b with
        | inl b=>exact False.elim hab
        | inr b=>exact ⟨⟨b,⟨a.1,hab⟩⟩,rfl⟩
      | inr a=>
        cases b with
        | inl b=>
          refine ⟨⟨a,⟨b.1,hab⟩⟩,Za ?_⟩
          exact Sym2.eq_swap
        | inr b=>exact False.elim hab
theorem Mf (U:UW α) (H:Rows α) (h: ∀ R∈H,R ⊆ U):
    zZ (graph U H).edgeSet= ∑ R∈H,R.card:=by
  classical
  rw [← ZH (Uc (Xg U H h) (BV U H h))]
  simp [Zp,Fintype.card_sigma,Finset.sum_attach]
theorem Wh (U:UW α) (H:Rows α) (h: ∀ R∈H,R ⊆ U)
    (hc:(graph U H).Connected)
    (hsize:(∑ R∈H,R.card)+1=U.card+H.card):
    (graph U H).IsTree:=by
  refine SimpleGraph.isTree_iff_connected_and_card.mpr ⟨hc,?_⟩
  simpa [Mf U H h,Zp,Fintype.card_sum] using hsize
theorem Bk (H:Rows α) (hr: ∀ R∈H,2≤R.card∧R.card≤3):
    (∑ R∈H,R.card)+(H.filter (fun R=>R.card=2)).card=3*H.card:=by
  classical
  have hadd:=yX (s:=H) (p:=fun R=>R.card=2) (f:=fun _ =>(1:Nat))
  calc
    _ =(∑ R∈H,R.card)+ ∑ R∈H,(if R.card=2 then (1:Nat) else 0):=by
      rw [← hadd]
      simp
    _ = ∑ R∈H,(R.card+if R.card=2 then (1:Nat) else 0):=by
      rw [Finset.sum_add_distrib]
    _ =3*H.card:=by
      calc
        _ = ∑ _R∈H,(3:Nat):=by
          apply Zj rfl
          intro R hR
          have:=hr R hR
          split<;>omega
        _ =3*H.card:=by simp [ZG]
theorem KD (U:UW α) (H:Rows α)
    (h: ∀ R∈H,R ⊆ U) (hr: ∀ R∈H,2≤R.card∧R.card≤3)
    (hc:(graph U H).Connected) (hn:2*H.card≤U.card):
    (U.card=2*H.card+1∧(H.filter (fun R=>R.card=2)).card=0∧(graph U H).IsTree)∨
    (U.card=2*H.card∧(H.filter (fun R=>R.card=2)).card=1∧(graph U H).IsTree)∨
    (U.card=2*H.card∧(H.filter (fun R=>R.card=2)).card=0∧
      zZ (graph U H).edgeSet=zZ (VB U H)):=by
  classical
  have hs:=Bk H hr
  have hg:U.card+H.card≤(∑ R∈H,R.card)+1:=by
    have hg:=hc.card_vert_le_card_edgeSet_add_one
    rw [Mf U H h] at hg
    simpa [Zp,Fintype.card_sum] using hg
  have hv:U.card=2*H.card+1∨U.card=2*H.card:=by omega
  rcases hv with hv | hv
  · left
    exact ⟨hv,by omega,Wh U H h hc (by omega)⟩
  · right
    by_cases ht:(H.filter (fun R=>R.card=2)).card=1
    · exact zw ⟨hv,ht,Wh U H h hc (by omega)⟩
    · refine zs ⟨hv,by omega,?_⟩
      rw [Mf U H h,Zp,Fintype.card_sum]
      simp only [Fintype.card_coe]
      omega
end DR.R1
namespace DR.R2
variable {V:Type*} {G:UY V}
def JT (G:UY V) (r:V) (O:V→V→Prop):Prop:=
  (∀ u v,O u v→G.Adj u v)∧
  (∀ u v,G.Adj u v→(O u v↔ ¬O v u))∧
  (∀ u,¬ O u r)∧ ∀ v,v≠r→ ∃! u,O u v
def KZ (G:UY V) (r u v:V):Prop:=
  G.Adj u v∧G.dist u r<G.dist v r
theorem GW (h:G.IsTree) {r u v:V} (huv:KZ G r u v):
    G.dist v r=G.dist u r+1:=by
  have hd:=h.dist_eq_dist_add_one_of_adj r huv.1
  rw [G.dist_comm (u:=r) (v:=u),G.dist_comm (u:=r) (v:=v)] at hd
  have ht:=huv.2
  omega
theorem XW (h:G.IsTree) (r:V) {u v:V} (ha:G.Adj u v):
    KZ G r u v↔ ¬ KZ G r v u:=by
  have hd:=h.dist_eq_dist_add_one_of_adj r ha
  rw [G.dist_comm (u:=r) (v:=u),G.dist_comm (u:=r) (v:=v)] at hd
  simp only [KZ,ha,ha.symm,true_and]
  omega
theorem LE (h:G.IsTree) (r v:V) (hv:v≠r):
    ∃! u,KZ G r u v:=by
  obtain ⟨q,hq⟩:=h.connected.exists_walk_length_eq_dist v r
  cases q with
  | nil=>exact (hv rfl).elim
  | @cons _ u _ adj tail=>
    have hh:KZ G r u v:=by
      refine ⟨adj.symm,?_⟩
      have ht:=G.dist_le tail
      simp only [SimpleGraph.Walk.length_cons] at hq
      omega
    refine ⟨u,hh,fun w hw=> ?_⟩
    have ht:=GW h hw
    obtain ⟨p,hp⟩:=h.connected.exists_walk_length_eq_dist w r
    have hwp:(SimpleGraph.Walk.cons hw.1.symm p).length=G.dist v r:=by
      simp [ht,hp]
    have hq' :(SimpleGraph.Walk.cons adj tail).IsPath:=
      (SimpleGraph.Walk.cons adj tail).isPath_of_length_eq_dist hq
    have he:=(h.existsUnique_path v r).unique
      ((SimpleGraph.Walk.cons hw.1.symm p).isPath_of_length_eq_dist hwp) hq'
    simpa using congrArg (fun p:G.Walk v r=>p.snd) he
theorem Kx (h:G.IsTree) (r:V):JT G r (KZ G r):=by
  exact ⟨fun _ _ h=>h.1,fun _ _ h' =>XW h r h',
    fun u hx=>(Nat.not_lt_zero (G.dist u r) (by simpa using hx.2)),LE h r⟩
theorem KQ (h:G.IsTree) (r:V) {O:V→V→Prop}
    (ho:JT G r O):O=KZ G r:=by
  have hc (n:Nat): ∀ u v,G.dist v r=n→KZ G r u v→O u v:=by
    induction n using Uz with
    | ind n ih=>
      intro u v hn huv
      have hlt:=huv.2
      apply (ho.2.1 u v huv.1).mpr
      intro hvu
      by_cases hu:u=r
      · subst u
        exact ho.2.2.1 _ hvu
      · obtain ⟨w,hw,_⟩:=LE h r u hu
        have hw' :=ih (G.dist u r) (by omega) w u rfl hw
        obtain ⟨j,_,hju⟩:=ho.2.2.2 u hu
        have he:=(hju v hvu).trans (hju w hw').symm
        subst w
        exact (Nat.lt_asymm hw.2 hlt)
  funext u v
  apply propext
  constructor
  · intro huv
    have ha:=ho.1 u v huv
    by_contra hn
    have hcv:KZ G r v u:=by
      by_contra hn'
      exact hn ((XW h r ha).mpr hn')
    exact ((ho.2.1 u v ha).mp huv) (hc _ v u rfl hcv)
  · exact hc _ u v rfl
end DR.R2
namespace DR.R3
open DR.R2
variable {V:Type*} {G T:UY V}
def HD (G:UY V) (O:V→V→Prop):Prop:=
  (∀ u v,O u v→G.Adj u v)∧
  (∀ u v,G.Adj u v→(O u v↔ ¬O v u))∧
  ∀ v,∃! u,O u v
def Li (x y u v:V):Prop:=
  (u=x∧v=y)∨(u=y∧v=x)
theorem Br {x y u v:V}:Li x y u v↔Li x y v u:=by
  unfold Li
  tauto
theorem Qk (hT:T.IsTree) (x y:V) (hxy:x≠y)
    (hd: ¬ T.Adj x y)
    (ha: ∀ u v,G.Adj u v↔T.Adj u v∨Li x y u v):
    ∃! O,HD G O∧O x y:=by
  classical
  let F:=KZ T y
  let E (u v:V):=F u v∨(u=x∧v=y)
  have hf:JT T y F:=Kx hT y
  have hsep: ∀ u v,T.Adj u v→ ¬Li x y u v:=by
    intro u v ht he
    rcases he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact hd ht
    · exact hd ht.symm
  have hFsep: ∀ u v,Li x y u v→ ¬F u v:=by
    intro u v he ho
    exact hsep u v (hf.1 u v ho) he
  refine ⟨E,⟨⟨?_,?_,?_⟩,zs ⟨rfl,rfl⟩⟩,?_⟩
  · intro u v h
    exact (ha u v).mpr (h.elim (fun h=>zw (hf.1 u v h))
      (fun h=>zs (zw h)))
  · intro u v h
    rcases (ha u v).mp h with ht | he
    · have h1:=hsep u v ht
      have h2:=hsep v u ht.symm
      have hre:=hf.2.1 u v ht
      unfold E Li at*
      tauto
    · have h1:=hFsep u v he
      have h2:=hFsep v u (Br.mp he)
      rcases he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · simp [E,hxy,h2]
      · simp [E,hxy,h1]
  · intro v
    by_cases hv:v=y
    · subst v
      exact ⟨x,zs ⟨rfl,rfl⟩,fun u hu=>hu.elim
        (fun h=>(hf.2.2.1 u h).elim) And.left⟩
    · obtain ⟨u,hu,hu'⟩:=hf.2.2.2 v hv
      exact ⟨u,zw hu,fun w hw=>hw.elim (hu' w) (fun he=>(hv he.2).elim)⟩
  · intro O hO
    have hxyA:G.Adj x y:=(ha x y).mpr (zs (zw ⟨rfl,rfl⟩))
    have hnyx: ¬ O y x:=(hO.1.2.1 x y hxyA).mp hO.2
    have hres:JT T y (fun u v=>O u v∧T.Adj u v):=by
      refine ⟨fun _ _ h=>h.2,?_,?_,?_⟩
      · intro u v ht
        have h:=hO.1.2.1 u v ((ha u v).mpr (zw ht))
        simp only [ht,ht.symm,and_true,h]
      · intro u hu
        obtain ⟨w,_,hw⟩:=hO.1.2.2 y
        have he:=(hw u hu.1).trans (hw x hO.2).symm
        subst u
        exact hd hu.2
      · intro v hv
        obtain ⟨u,hu,hu'⟩:=hO.1.2.2 v
        refine ⟨u,⟨hu,?_⟩,fun w hw=>hu' w hw.1⟩
        rcases (ha u v).mp (hO.1.1 u v hu) with ht | ⟨_,he⟩ | ⟨rfl,rfl⟩
        · exact ht
        · exact (hv he).elim
        · exact (hnyx hu).elim
    have he:=KQ hT y hres
    funext u v
    apply propext
    have hr:(O u v∧T.Adj u v)↔F u v:=
      Iff.of_eq (congrFun (congrFun he u) v)
    constructor
    · intro ho
      rcases (ha u v).mp (hO.1.1 u v ho) with ht | ht | ⟨rfl,rfl⟩
      · exact zw (hr.mp ⟨ho,ht⟩)
      · exact zs ht
      · exact (hnyx ho).elim
    · intro hex
      rcases hex with hf | ⟨rfl,rfl⟩
      · exact (hr.mpr hf).1
      · exact hO.2
theorem Jv (hT:T.IsTree) (x y:V) (hxy:x≠y) (hd: ¬ T.Adj x y)
    (ha: ∀ u v,G.Adj u v↔T.Adj u v∨Li x y u v):
    ∃ O P,O≠P∧HD G O∧HD G P∧
      ∀ X,HD G X→X=O∨X=P:=by
  have hd' : ¬ T.Adj y x:=fun h=>hd h.symm
  have ha' : ∀ u v,G.Adj u v↔T.Adj u v∨Li y x u v:=by
    intro u v
    rw [ha]
    unfold Li
    tauto
  obtain ⟨O,ho,ho'⟩:=Qk hT x y hxy hd ha
  obtain ⟨P,hp,hp'⟩:=Qk hT y x hxy.symm hd' ha'
  have hA:G.Adj x y:=(ha x y).mpr (zs (zw ⟨rfl,rfl⟩))
  refine ⟨O,P,fun h=>(ho.1.2.1 x y hA).mp ho.2 (h ▸ hp.2),ho.1,hp.1,?_⟩
  intro X hx
  by_cases hx' :X x y
  · exact zw (ho' X ⟨hx,hx'⟩)
  · exact zs (hp' X ⟨hx,(hx.2.1 y x hA.symm).mpr hx'⟩)
theorem JY [Finite V] (hG:G.Connected)
    (Kk:zZ G.edgeSet=zZ V):
    ∃ O P,O≠P∧HD G O∧HD G P∧
      ∀ X,HD G X→X=O∨X=P:=by
  classical
  letI:=Fintype.ofFinite V
  letI:=Fintype.ofFinite G.edgeSet
  obtain ⟨T,hTG,hT⟩:=hG.exists_isTree_le
  letI:=Fintype.ofFinite T.edgeSet
  have hsub:T.edgeFinset ⊆ G.edgeFinset:=by
    simpa using (SimpleGraph.edgeSet_mono hTG)
  have hTc:=hT.card_edgeFinset
  have hGc:G.edgeFinset.card=Ya V:=by
    rw [SimpleGraph.edgeFinset_card,← Zp,Kk,Zp]
  have hs:(G.edgeFinset \ T.edgeFinset).card=1:=by
    rw [UA hsub,hGc]
    omega
  obtain ⟨z,hz⟩:=Ys.mp hs
  induction z using Sym2.inductionOn with
  | _ x y=>
    have hx:G.Adj x y∧ ¬ T.Adj x y:=by
      have hm:s(x,y)∈G.edgeFinset \ T.edgeFinset:=by
        rw [hz];exact YI _
      simpa [Ub] using hm
    refine Jv hT x y hx.1.ne hx.2 ?_
    intro u v
    constructor
    · intro ha
      by_cases ht:T.Adj u v
      · exact zw ht
      · have hm:s(u,v)∈G.edgeFinset \ T.edgeFinset:=by
          simp [Ub,ha,ht]
        rw [hz,YJ,Sym2.eq_iff] at hm
        exact zs hm
    · rintro (ht | he)
      · exact hTG ht
      · rcases he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        · exact hx.1
        · exact hx.1.symm
end DR.R3
open Finset
namespace DR.R4
variable {α:Type*} [DecidableEq α]
abbrev Rows (α:Type*):=UW (UW α)
def QK (H:Rows α) (A:UW α):Prop:=
  ∀ R∈H,¬ Disjoint R A→R ⊆ A
open Classical in
noncomputable def step (H:Rows α) (A:UW α):UW α:=
  A ∪ (H.filter (fun R=> ¬ Disjoint R A)).biUnion id
theorem BA (H:Rows α) (A:UW α):A ⊆ step H A:=by
  classical
  unfold step
  exact subset_union_left
theorem BG (H:Rows α) (A:UW α):step H A=A↔QK H A:=by
  classical
  unfold step QK
  constructor
  · intro h R hR hA a ha
    rw [← h]
    exact mem_union_right _ (mem_biUnion.mpr ⟨R,mem_filter.mpr ⟨hR,hA⟩,ha⟩)
  · intro h
    refine union_eq_left.mpr ?_
    intro a ha
    obtain ⟨R,hR,ha⟩:=mem_biUnion.mp ha
    exact h R (mem_filter.mp hR).1 (mem_filter.mp hR).2 ha
theorem Mu {H:Rows α} {A B:UW α} (hab:A ⊆ B)
    (hc:QK H B):step H A ⊆ B:=by
  classical
  intro a ha
  rcases mem_union.mp ha with ha | ha
  · exact hab ha
  · obtain ⟨R,hr,ha⟩:=mem_biUnion.mp ha
    obtain ⟨hr,hn⟩:=mem_filter.mp hr
    exact hc R hr (fun h=>hn (h.mono_right hab)) ha
noncomputable def seq (H:Rows α) (A:UW α):Nat→UW α
  | 0=>A
  | n+1=>step H (seq H A n)
theorem BE (H:Rows α) {A B:UW α} (hab:A ⊆ B) (h:QK H B):
    ∀ n,seq H A n ⊆ B:=by
  intro n
  induction n with
  | zero=>exact hab
  | succ n ih=>exact Mu ih h
theorem GI (H:Rows α) (A:UW α) (n:Nat):A ⊆ seq H A n:=by
  induction n with
  | zero=>exact Subset.rfl
  | succ n ih=>exact ih.trans (BA _ _)
theorem GP [Fintype α] (H:Rows α) (A:UW α) (hA:A.Nonempty):
    QK H (seq H A (Ya α)):=by
  classical
  have growth (n:Nat) (hn: ¬ QK H (seq H A n)):n+1≤(seq H A n).card:=by
    induction n with
    | zero=>simpa [seq] using Yh.mpr hA
    | succ n ih=>
      have hna: ¬ QK H (seq H A n):=by
        intro h
        exact hn (by simpa only [seq,(BG _ _).mpr h] using h)
      have hlt:seq H A n ⊂ seq H A (n+1):=by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨BA _ _,?_⟩
        exact fun h=>hna ((BG _ _).mp h.symm)
      have hc:=Finset.card_lt_card hlt
      have hi:=ih hna
      omega
  by_contra hn
  have h:=growth _ hn
  have hu:=Finset.card_le_univ (seq H A (Ya α))
  omega
theorem Bl (H:Rows α) (A:UW α) (l:UV Nat):
    l.foldl (fun A _ =>step H A) A=seq H A l.length:=by
  have hs (A:UW α) (n:Nat):seq H (step H A) n=seq H A (n+1):=by
    induction n with
    | zero=>rfl
    | succ n ih=>exact congrArg (step H) ih
  induction l generalizing A with
  | nil=>rfl
  | cons z l ih=>rw [List.foldl_cons,ih,hs,Zf]
noncomputable def component [Fintype α] (H:Rows α) (v:α):UW α:=
  seq H {v} (Ya α)
theorem JW [Fintype α] (H:Rows α) (v:α):v∈component H v:=
  GI H {v} _ (mem_singleton_self v)
theorem Hm [Fintype α] (H:Rows α) (v:α):QK H (component H v):=
  GP H {v} (singleton_nonempty v)
theorem Qc [Fintype α] {H:Rows α} {v:α} {B:UW α} (hv:v∈B)
    (hb:QK H B):component H v ⊆ B:=
  BE H (singleton_subset_iff.mpr hv) hb _
theorem XE [Fintype α] {H:Rows α} {v w:α} (hw:w∈component H v):
    v∈component H w:=by
  classical
  have aux (n:Nat) (w:α) (hw:w∈seq H {v} n):v∈component H w:=by
    induction n generalizing w with
    | zero=>
      have hwv:w=v:=mem_singleton.mp hw
      subst w
      exact JW H v
    | succ n ih=>
      change w∈step H (seq H {v} n) at hw
      rcases mem_union.mp hw with hw | hw
      · exact ih w hw
      · obtain ⟨R,hr,hwr⟩:=mem_biUnion.mp hw
        obtain ⟨hr,hn⟩:=mem_filter.mp hr
        obtain ⟨b,hbr,hb⟩:=not_disjoint_iff.mp hn
        have hbc:=
          Hm H w R hr (not_disjoint_iff.mpr ⟨w,hwr,JW H w⟩) hbr
        exact Qc hbc (Hm H w) (ih b hb)
  exact aux _ w hw
theorem Mz [Fintype α] {H:Rows α} {v w:α} (hw:w∈component H v):
    component H v=component H w:=
  Subset.antisymm (Qc (XE hw) (Hm H w))
    (Qc hw (Hm H v))
theorem Lk [Fintype α] (H:Rows α) (U:UW α):
    ∀ C∈U.image (component H),∀ D∈U.image (component H),C≠D→Disjoint C D:=by
  intro C hc D hd hne
  obtain ⟨v,_,rfl⟩:=mem_image.mp hc
  obtain ⟨w,_,rfl⟩:=mem_image.mp hd
  refine ZI.mpr ?_
  intro a ha hb
  exact hne ((Mz ha).trans (Mz hb).symm)
theorem MA [Fintype α] {H:Rows α} {U:UW α} (hu: ∀ R∈H,R ⊆ U)
    {v:α} (hv:v∈U):component H v ⊆ U:=
  Qc hv (fun R hr _ =>hu R hr)
theorem Be [Fintype α] {H:Rows α} {U:UW α} (hu: ∀ R∈H,R ⊆ U):
    (U.image (component H)).biUnion id=U:=by
  ext a
  constructor
  · intro ha
    obtain ⟨C,hc,hac⟩:=mem_biUnion.mp ha
    obtain ⟨v,hv,rfl⟩:=mem_image.mp hc
    exact MA hu hv hac
  · intro ha
    exact mem_biUnion.mpr ⟨component H a,mem_image.mpr ⟨a,ha,rfl⟩,JW H a⟩
end DR.R4
open Finset
namespace DR.R5
open DR.R4
open DR.R1 (VB graph)
variable {α:Type*} [DecidableEq α] [Fintype α]
open Classical in
noncomputable def Vz (C:UW α) (H:Rows α):=H.filter (fun R=>R ⊆ C)
theorem WJ (H:Rows α) (v:α) (hne: ∀ R∈H,R.Nonempty):
    (graph (component H v) (Vz (component H v) H)).Connected:=by
  classical
  let C:=component H v
  let E:=Vz C H
  let G:=graph C E
  let root:VB C E:= .inl ⟨v,JW H v⟩
  have hsub (n:Nat):seq H {v} n ⊆ C:=
    BE H (singleton_subset_iff.mpr (JW H v)) (Hm H v) n
  have reach (n:Nat) (a:α) (ha:a∈seq H {v} n):
      G.Reachable root (.inl ⟨a,hsub n ha⟩):=by
    induction n generalizing a with
    | zero=>
      have hav:a=v:=mem_singleton.mp ha
      subst a
      exact SimpleGraph.Reachable.refl _
    | succ n ih=>
      change a∈step H (seq H {v} n) at ha
      rcases mem_union.mp ha with h | h
      · exact ih a h
      · obtain ⟨R,hR,haR⟩:=mem_biUnion.mp h
        obtain ⟨hr,hn⟩:=mem_filter.mp hR
        obtain ⟨b,hbR,hb⟩:=not_disjoint_iff.mp hn
        have hRC:R ⊆ C:=Hm H v R hr
          (not_disjoint_iff.mpr ⟨b,hbR,hsub n hb⟩)
        let r:E:=⟨R,mem_filter.mpr ⟨hr,hRC⟩⟩
        have hBR:G.Adj (.inl ⟨b,hsub n hb⟩) (.inr r):=hbR
        have hRA:G.Adj (.inr r) (.inl ⟨a,hsub (n+1) ha⟩):=haR
        exact (ih b hb).trans (hBR.reachable.trans hRA.reachable)
  refine (SimpleGraph.connected_iff_exists_forall_reachable (G:=G)).mpr ⟨root,?_⟩
  intro node
  cases node with
  | inl a=>exact reach _ a.1 a.2
  | inr r=>
    obtain ⟨hr,hRC⟩:=mem_filter.mp r.2
    obtain ⟨a,ha⟩:=hne r.1 hr
    have hAR:G.Adj (.inl ⟨a,hRC ha⟩) (.inr r):=ha
    exact (reach _ a (hRC ha)).trans hAR.reachable
end DR.R5
open Finset
namespace DR.R6
variable {α:Type*} [DecidableEq α] [Fintype α]
theorem Mb (j:Nat) (hj:Ya α=2*j):
    (univ.filter (fun p:Equiv.Perm α=>p.cycleType=Multiset.replicate j 2)).card=
      (2*j).factorial/(2^j*j.factorial):=by
  have hfac:(∏ n∈(Multiset.replicate j (2:Nat)).toFinset,
      ((Multiset.replicate j (2:Nat)).count n).factorial)=j.factorial:=by
    cases j with
    | zero=>simp
    | succ j=>
      have hh:(Multiset.replicate (j+1) (2:Nat)).toFinset={2}:=by
        ext x
        constructor
        · intro hm
          exact YJ.mpr
            (Multiset.eq_of_mem_replicate (Multiset.mem_toFinset.mp hm))
        · intro hm
          obtain rfl:=YJ.mp hm
          exact Multiset.mem_toFinset.mpr (by simp)
      rw [hh,Finset.prod_singleton,Multiset.count_replicate_self]
  have htwo: ∀ x∈Multiset.replicate j (2:Nat),2≤x:=by
    intro x hx
    rw [Multiset.eq_of_mem_replicate hx]
  have hsum:(Multiset.replicate j (2:Nat)).sum=2*j:=by simp [ZG]
  rw [Equiv.Perm.card_of_cycleType α,if_pos ⟨by rw [hsum,hj],htwo⟩,hfac,hsum,
    Multiset.prod_replicate,hj]
  simp
theorem XM (j:Nat) (hj:Ya α=2*j) (p:Equiv.Perm α):
    p.cycleType=Multiset.replicate j 2↔p^2=1∧ ∀ x,p x≠x:=by
  have hall:(∀ x,p x≠x)↔p.support=univ:=by
    constructor
    · intro h
      ext x
      simp [Equiv.Perm.mem_support,h]
    · intro h x
      have hm:x∈p.support:=by rw [h];exact mem_univ x
      simpa [Equiv.Perm.mem_support] using hm
  have hnum (hs:p.support=univ) (hc:p.cycleType=Multiset.replicate p.cycleType.card 2):
      p.cycleType.card=j:=by
    have ht:=p.sum_cycleType
    have he:p.cycleType.sum=p.cycleType.card*2:=by
      conv_lhs=>rw [hc]
      simp
    rw [he,hs,card_univ,hj] at ht
    omega
  constructor
  · intro h
    refine ⟨Equiv.Perm.pow_prime_eq_one_iff.mpr ?_,hall.mpr ?_⟩
    · rw [h]
      exact fun c hc=>Multiset.eq_of_mem_replicate hc
    · have ht:=p.sum_cycleType
      rw [h,Multiset.sum_replicate] at ht
      apply eq_univ_of_card
      simp at ht
      omega
  · rintro ⟨hp,hfix⟩
    have hc:=Equiv.Perm.cycleType_of_pow_prime_eq_one hp
    rw [← hnum (hall.mp hfix) hc]
    exact hc
theorem WV (j:Nat) (hj:Ya α=2*j):
    (univ.filter (fun p:Equiv.Perm α=>p^2=1∧ ∀ x,p x≠x)).card=
      (2*j).factorial/(2^j*j.factorial):=by
  convert Mb j hj using 2
  ext p
  simp only [mem_filter,mem_univ,true_and]
  exact (XM j hj p).symm
end DR.R6
open Finset
namespace DR.R7
variable {α:Type*} [DecidableEq α] [Fintype α]
abbrev Rows (α:Type*):=UW (UW α)
def Hy (M:Rows α):Prop:=
  (∀ e∈M,e.card=2)∧
  (∀ e∈M,∀ f∈M,e≠f→Disjoint e f)∧
  ∀ a,∃ e∈M,a∈e
def WC (M:Rows α) (a b:α):Prop:=a≠b∧{a,b}∈M
theorem Qt {M:Rows α} (h:Hy M) (a:α):
    ∃! b,WC M a b:=by
  obtain ⟨e,he,ha⟩:=h.2.2 a
  obtain ⟨u,v,huv,rfl⟩:=Ud.mp (h.1 e he)
  simp only [mem_insert,mem_singleton] at ha
  have uni {b c:α} (hb:WC M a b) (hc:WC M a c):b=c:=by
    have heq:({a,b}:UW α)={a,c}:=by
      by_contra hn
      exact (disjoint_left.mp (h.2.1 _ hb.2 _ hc.2 hn)) (mem_insert_self a _) (mem_insert_self a _)
    have hm:b∈({a,c}:UW α):=heq ▸ mem_insert_of_mem (mem_singleton_self b)
    exact ((mem_insert.mp hm).resolve_left hb.1.symm) |>mem_singleton.mp
  rcases ha with hau | hav
  · subst a
    exact ⟨v,⟨huv,he⟩,fun _ hy=>uni hy ⟨huv,he⟩⟩
  · subst a
    have he' :({v,u}:UW α)∈M:=by rwa [pair_comm]
    exact ⟨u,⟨huv.symm,he'⟩,fun _ hy=>uni hy ⟨huv.symm,he'⟩⟩
theorem GK {M:Rows α} {a b:α} (h:WC M a b):
    WC M b a:=⟨h.1.symm,by rw [pair_comm];exact h.2⟩
noncomputable def JV {M:Rows α} (h:Hy M) (a:α):α:=
  Classical.choose (Qt h a)
theorem JJ {M:Rows α} (h:Hy M) (a:α):
    WC M a (JV h a):=(Classical.choose_spec (Qt h a)).1
theorem Qu {M:Rows α} (h:Hy M) {a b:α} (hb:WC M a b):
    b=JV h a:=(Classical.choose_spec (Qt h a)).2 b hb
theorem KT {M:Rows α} (h:Hy M):
    Function.Involutive (JV h):=
  fun a=>(Qu h (GK (JJ h a))).symm
noncomputable def Ql {M:Rows α} (h:Hy M):Equiv.Perm α:=
  ⟨JV h,JV h,KT h,KT h⟩
theorem XQ {M:Rows α} (h:Hy M):
    Ql h^2=1∧ ∀ x,Ql h x≠x:=by
  constructor
  · ext x
    exact KT h x
  · exact fun x=>(JJ h x).1.symm
def QX (p:Equiv.Perm α):Rows α:=univ.image (fun a=>{a,p a})
theorem Lm {p:Equiv.Perm α} (hp:p^2=1∧ ∀ x,p x≠x):
    Hy (QX p):=by
  have hinv (a:α):p (p a)=a:=by
    simpa [pow_two] using DFunLike.congr_fun hp.1 a
  refine ⟨?_,?_,?_⟩
  · intro e he
    obtain ⟨a,_,rfl⟩:=mem_image.mp he
    exact card_pair (hp.2 a).symm
  · intro e he f hf hne
    obtain ⟨a,_,rfl⟩:=mem_image.mp he
    obtain ⟨b,_,rfl⟩:=mem_image.mp hf
    refine disjoint_left.mpr ?_
    intro x hx hy
    have hex (y:α) (hy:x∈({y,p y}:UW α)):({x,p x}:UW α)={y,p y}:=by
      rcases mem_insert.mp hy with rfl | hy
      · rfl
      · obtain rfl:=mem_singleton.mp hy
        rw [hinv,pair_comm]
    exact hne ((hex a hx).symm.trans (hex b hy))
  · intro a
    exact ⟨{a,p a},mem_image.mpr ⟨a,mem_univ _,rfl⟩,mem_insert_self _ _⟩
noncomputable def Gq:
    {M:Rows α//Hy M} ≃ {p:Equiv.Perm α//p^2=1∧ ∀ x,p x≠x} where
  toFun m:=⟨Ql m.2,XQ m.2⟩
  invFun p:=⟨QX p.1,Lm p.2⟩
  left_inv m:=by
    apply Za
    change QX (Ql m.2)=m.1
    ext e
    constructor
    · intro he
      obtain ⟨a,_,rfl⟩:=mem_image.mp he
      exact (JJ m.2 a).2
    · intro he
      obtain ⟨a,b,hab,rfl⟩:=Ud.mp (m.2.1 e he)
      refine mem_image.mpr ⟨a,mem_univ _,?_⟩
      change ({a,JV m.2 a}:UW α)={a,b}
      rw [← Qu m.2 (show WC m.1 a b from ⟨hab,he⟩)]
  right_inv p:=by
    apply Za
    ext a
    exact (Qu (Lm p.2)
      (show WC (QX p.1) a (p.1 a)
       from ⟨(p.2.2 a).symm,mem_image.mpr ⟨a,mem_univ _,rfl⟩⟩)).symm
theorem LF (j:Nat) (h:Ya α=2*j):
    zZ {M:Rows α//Hy M}=(2*j).factorial/(2^j*j.factorial):=by
  classical
  rw [ZH Gq,← DR.R6.WV j h]
  rw [Zp]
  exact Fintype.card_of_subtype _ (fun p=>by simp)
end DR.R7
open Finset
namespace DR.R8
open DR.R1 (Rows VB graph)
variable {α:Type*} [DecidableEq α]
variable {U:UW α} {H:Rows α}
def Vi (U:UW α) (H:Rows α):=
  {q:H→UW α//
    (∀ R,(q R).card=2∧q R ⊆ R.val∧q R ⊆ U)∧
    ∀ R S,R≠S→Disjoint (q R) (q S)}
def Hv (q:Vi U H):VB U H→VB U H→Prop
  | .inr R,.inl a=>a.val∈q.val R
  | .inl a,.inr R=>a.val∈R.val∧a.val ∉ q.val R
  | _,_ =>False
theorem Gz (q:Vi U H) (u v:VB U H)
    (hd:Hv q u v):(graph U H).Adj u v:=by
  cases u with
  | inl u=>
    cases v with
    | inl v=>exact hd
    | inr v=>exact hd.1
  | inr u=>
    cases v with
    | inl v=>exact (q.2.1 u).2.1 hd
    | inr v=>exact hd
theorem Gh (q:Vi U H) (u v:VB U H)
    (ha:(graph U H).Adj u v):Hv q u v↔ ¬ Hv q v u:=by
  cases u<;>cases v<;>first | exact ha.elim | simp_all [Hv,graph]
theorem QQ (q:Vi U H) (a:U):
    (∀ R S:H,a.val∈q.val R→a.val∈q.val S→R=S):=by
  intro R S hr hs
  by_contra hne
  exact (ZI.mp (q.2.2 R S hne)) hr hs
theorem Wi (q:Vi U H):
    (U \ (H.attach.biUnion q.val)).card=U.card - 2*H.card:=by
  classical
  have hsub:H.attach.biUnion q.val ⊆ U:=by
    intro a ha
    obtain ⟨R,_,ha⟩:=mem_biUnion.mp ha
    exact (q.2.1 R).2.2 ha
  have hdis:(H.attach:Set H).PairwiseDisjoint q.val:=by
    intro R _ S _ hne
    exact q.2.2 R S hne
  have hcov:(H.attach.biUnion q.val).card=2*H.card:=by
    rw [YY hdis]
    calc
      _ = ∑ _R∈H.attach,(2:Nat):=sum_congr rfl (fun R _ =>(q.2.1 R).1)
      _ =2*H.card:=by simp [ZG]
  rw [card_sdiff_of_subset hsub,hcov]
open Classical in
noncomputable def Hb (O:VB U H→VB U H→Prop) (R:H):UW α:=
  R.val.filter (fun a=> ∃ ha:a∈U,O (.inr R) (.inl ⟨a,ha⟩))
theorem KH (O:VB U H→VB U H→Prop)
    (hadj: ∀ u v,O u v→(graph U H).Adj u v) (R:H) (a:U):
    a.val∈Hb O R↔O (.inr R) (.inl a):=by
  classical
  change (_ ∈Finset.filter _ _)↔ _
  refine ⟨fun hm=> ?_,fun ho=>mem_filter.mpr ⟨hadj _ _ ho,a.2,ho⟩⟩
  obtain ⟨_,_,h⟩:=mem_filter.mp hm
  exact h
theorem JN (O:VB U H→VB U H→Prop) (R:H):
    Hb O R ⊆ R.val∧Hb O R ⊆ U:=by
  classical
  constructor
  · exact filter_subset _ _
  · intro a ha
    exact (mem_filter.mp ha).2.choose
theorem Mt (O:VB U H→VB U H→Prop)
    (hadj: ∀ u v,O u v→(graph U H).Adj u v)
    (hatmost: ∀ a:U,∀ R S:H,O (.inr R) (.inl a)→O (.inr S) (.inl a)→R=S)
    (R S:H) (hn:R≠S):Disjoint (Hb O R) (Hb O S):=by
  refine disjoint_left.mpr ?_
  intro a ha hb
  let v:U:=⟨a,(JN O R).2 ha⟩
  exact hn (hatmost v R S ((KH O hadj R v).mp ha) ((KH O hadj S v).mp hb))
theorem WR (q:Vi U H) (R:H):
    Hb (Hv q) R=q.val R:=by
  classical
  ext a
  constructor
  · intro h
    obtain ⟨_,ha,ho⟩:=mem_filter.mp h
    exact ho
  · intro ha
    exact mem_filter.mpr ⟨(q.2.1 R).2.1 ha,(q.2.1 R).2.2 ha,ha⟩
def KI (O:VB U H→VB U H→Prop):Prop:=
  (∀ u v,O u v→(graph U H).Adj u v)∧
  (∀ u v,(graph U H).Adj u v→(O u v↔ ¬ O v u))
def Wj (O:VB U H→VB U H→Prop) (r:UZ (VB U H)):Prop:=
  ∀ v,if J v=r then (∀ u,¬ O u v) else ∃! u,O u v
theorem Wb (q:Vi U H):KI (Hv q):=
  ⟨Gz q,Gh q⟩
theorem Ln (hU: ∀ R:H,R.val ⊆ U)
    (O:VB U H→VB U H→Prop) (ho:KI O) (R:H) (a:α):
    a∈R.val \ Hb O R↔ ∃ ha:a∈U,O (.inl ⟨a,ha⟩) (.inr R):=by
  classical
  rw [mem_sdiff]
  constructor
  · rintro ⟨haR,hn⟩
    let v:U:=⟨a,hU R haR⟩
    exact ⟨v.2,(ho.2 (.inl v) (.inr R) haR).mpr (fun h=>hn ((KH O ho.1 R v).mpr h))⟩
  · rintro ⟨haU,h⟩
    let v:U:=⟨a,haU⟩
    have haR:a∈R.val:=ho.1 _ _ h
    exact ⟨haR,fun hs=>(ho.2 (.inl v) (.inr R) haR).mp h ((KH O ho.1 R v).mp hs)⟩
theorem Gu (hU: ∀ R:H,R.val ⊆ U)
    (O:VB U H→VB U H→Prop) (ho:KI O) (r:UZ (VB U H))
    (hi:Wj O r) (R:H)
    (hc:R.val.card=if J (.inr R)=r then 2 else 3):
    (Hb O R).card=2:=by
  classical
  have h:=hi (.inr R)
  have hs:=card_sdiff_add_card_eq_card (JN O R).1
  split_ifs at h hc with hr
  · have h0:R.val \ Hb O R= ∅ :=by
      apply eq_empty_iff_forall_notMem.mpr
      intro a ha
      obtain ⟨_,hh⟩:=(Ln hU O ho R a).mp ha
      exact h _ hh
    rw [h0,card_empty,hc] at hs
    omega
  · obtain ⟨node,hin,hun⟩:=h
    cases node with
    | inr S=>exact False.elim (ho.1 _ _ hin)
    | inl a=>
      have h1:R.val \ Hb O R={a.val}:=by
        ext b
        rw [Ln hU O ho,mem_singleton]
        constructor
        · rintro ⟨hb,hbO⟩
          have he:=hun _ hbO
          exact congrArg Zq (Sum.inl.inj he)
        · rintro rfl
          exact ⟨a.2,hin⟩
      rw [h1,card_singleton,hc] at hs
      omega
noncomputable def KN (hU: ∀ R:H,R.val ⊆ U)
    (O:VB U H→VB U H→Prop) (ho:KI O) (r:UZ (VB U H))
    (hi:Wj O r) (hc: ∀ R:H,R.val.card=if J (.inr R)=r then 2 else 3):
    Vi U H:=by
  classical
  refine ⟨Hb O,⟨fun R=>⟨Gu hU O ho r hi R (hc R),JN O R⟩,?_⟩⟩
  apply Mt O ho.1
  intro a R S hR hS
  have h:=hi (.inl a)
  split_ifs at h with he
  · exact (h _ hR).elim
  · obtain ⟨p,_,hp⟩:=h
    exact Sum.inr.inj ((hp _ hR).trans (hp _ hS).symm)
theorem WE (hU: ∀ R:H,R.val ⊆ U)
    (O:VB U H→VB U H→Prop) (ho:KI O) (r:UZ (VB U H))
    (hi:Wj O r) (hc: ∀ R:H,R.val.card=if J (.inr R)=r then 2 else 3):
    Hv (KN hU O ho r hi hc)=O:=by
  classical
  funext u v
  apply propext
  cases u with
  | inl a=>
    cases v with
    | inl b=>
      exact ⟨False.elim,fun h=>ho.1 _ _ h⟩
    | inr S=>
      change (a.val∈S.val∧a.val ∉ Hb O S)↔ _
      rw [KH O ho.1]
      exact ⟨fun ⟨ha,hn⟩=>(ho.2 (.inl a) (.inr S) ha).mpr hn,fun h=>⟨ho.1 _ _ h,
        (ho.2 (.inl a) (.inr S) (ho.1 _ _ h)).mp h⟩⟩
  | inr R=>
    cases v with
    | inl a=>exact KH O ho.1 R a
    | inr S=>exact ⟨False.elim,fun h=>ho.1 _ _ h⟩
theorem Ke:Function.Injective (Hv (U:=U) (H:=H)):=by
  intro a b hab
  apply Za
  funext R
  rw [← WR a R,← WR b R,hab]
def Hz (q:Vi U H):UW α:=U \ H.attach.biUnion q.val
theorem Mx (q:Vi U H) (a:U):
    a.val∈Hz q↔ ∀ u,¬ Hv q u (.inl a):=by
  classical
  simp only [Hz,mem_sdiff,a.2,true_and,mem_biUnion,mem_attach,true_and]
  constructor
  · intro h u hO
    cases u with
    | inl b=>exact hO
    | inr R=>exact h ⟨R,hO⟩
  · rintro h ⟨R,hR⟩
    exact h (.inr R) hR
theorem Wa (hu: ∀ R:H,R.val ⊆ U) (q:Vi U H) (r:UZ (VB U H))
    (hc: ∀ R:H,R.val.card=if J (.inr R)=r then 2 else 3)
    (hv: ∀ a:U,a.val∈Hz q↔J (.inl a)=r):
    Wj (Hv q) r:=by
  classical
  intro node
  cases node with
  | inl a=>
    split_ifs with he
    · exact (Mx q a).mp ((hv a).mpr he)
    · have hn:=fun ha=>he ((hv a).mp ha)
      have hu:a.val∈H.attach.biUnion q.val:=by
        by_contra h
        exact hn (mem_sdiff.mpr ⟨a.2,h⟩)
      obtain ⟨R,_,hR⟩:=mem_biUnion.mp hu
      refine ⟨.inr R,hR,?_⟩
      intro w hw
      cases w with
      | inl w=>exact False.elim hw
      | inr w=>exact congrArg Sum.inr (QQ q a w R hw hR)
  | inr R=>
    have Kk:=card_sdiff_add_card_eq_card (q.2.1 R).2.1
    rw [(q.2.1 R).1,hc R] at Kk
    split_ifs at Kk ⊢ with hr
    · intro w ho
      cases w with
      | inr S=>exact ho
      | inl a=>
        have hm:a.val∈R.val \ q.val R:=mem_sdiff.mpr ho
        have h0:(R.val \ q.val R).card=0:=by omega
        rw [ZT.mp h0] at hm
        exact notMem_empty _ hm
    · have h1:(R.val \ q.val R).card=1:=by omega
      obtain ⟨a,ha⟩:=Ys.mp h1
      have hs:a∈R.val \ q.val R:=by rw [ha];exact mem_singleton_self a
      have haU:a∈U:=hu R (mem_sdiff.mp hs).1
      refine ⟨.inl ⟨a,haU⟩,mem_sdiff.mp hs,?_⟩
      intro w hw
      cases w with
      | inr S=>exact False.elim hw
      | inl b=>
        have hb:b.val∈R.val \ q.val R:=mem_sdiff.mpr hw
        rw [ha] at hb
        exact congrArg Sum.inl (Za (mem_singleton.mp hb))
end DR.R8
open Finset
namespace DR.R9
open DR.R1 (Rows VB graph)
open DR.R8
open DR.R2
open DR.R3
variable {α:Type*} [DecidableEq α]
variable {U:UW α} {H:Rows α}
theorem JQ {r:VB U H} {O:VB U H→VB U H→Prop}
    (h:JT (graph U H) r O):KI O∧Wj O (J r):=by
  classical
  refine ⟨⟨h.1,h.2.1⟩,fun v=> ?_⟩
  by_cases he:v=r
  · subst v
    simpa using h.2.2.1
  · simpa [he] using h.2.2.2 _ he
theorem JI {r:VB U H} {O:VB U H→VB U H→Prop}
    (ho:KI O) (hi:Wj O (J r)):JT (graph U H) r O:=by
  classical
  exact ⟨ho.1,ho.2,by simpa using hi r,fun v hv=>by simpa [hv] using hi v⟩
theorem KA {O:VB U H→VB U H→Prop}
    (h:HD (graph U H) O):KI O∧Wj O Z:=by
  exact ⟨⟨h.1,h.2.1⟩,fun v=>by simpa using h.2.2 v⟩
theorem MU {O:VB U H→VB U H→Prop}
    (ho:KI O) (hi:Wj O Z):HD (graph U H) O:=
  ⟨ho.1,ho.2,fun v=>by simpa using hi v⟩
theorem KM (hs:U.card=2*H.card+1) (q:Vi U H):
    ∃! a:U,Hz q={a.val}:=by
  classical
  have hu:=Wi q
  change (Hz q).card=U.card - 2*H.card at hu
  have hc:(Hz q).card=1:=by omega
  obtain ⟨a,ha⟩:=card_eq_one.mp hc
  have hm:a∈Hz q:=by rw [ha];exact mem_singleton_self a
  exact ⟨⟨a,(mem_sdiff.mp hm).1⟩,ha,fun b hb=>Za
    (Finset.singleton_inj.mp (hb.symm.trans ha))⟩
theorem MF (hs:U.card=2*H.card) (q:Vi U H):Hz q= ∅ :=by
  apply card_eq_zero.mp
  have hu:=Wi q
  change (Hz q).card=U.card - 2*H.card at hu
  omega
noncomputable def XY (hU: ∀ R:H,R.val ⊆ U) (ht:(graph U H).IsTree)
    (hs:U.card=2*H.card+1) (hr: ∀ R:H,R.val.card=3):
    Vi U H ≃ U:=by
  classical
  let hc (a:U) (R:H):R.val.card=if J (.inr R:VB U H)=J (.inl a) then 2 else 3:=by
    simpa using hr R
  let choice (a:U):=KZ (graph U H) (.inl a)
  let h (a:U):=JQ (Kx ht (.inl a))
  let build (a:U):=KN hU (choice a) (h a).1 (J (.inl a)) (h a).2 (hc a)
  have hbuild (a:U):Hv (build a)=choice a:=
    WE hU _ (h a).1 _ (h a).2 (hc a)
  refine ⟨fun q=>Classical.choose (KM hs q),build,?_,?_⟩
  · intro q
    let a:=Classical.choose (KM hs q)
    have hv:Hz q={a.val}:=(Classical.choose_spec (KM hs q)).1
    have hq:=Wa hU q (J (.inl a)) (hc a) (fun b=>by
      rw [hv,mem_singleton]
      simp only [Option.some.injEq,Sum.inl.injEq]
      exact Subtype.ext_iff.symm)
    apply Ke
    exact (hbuild a).trans (KQ ht _ (JI (Wb q) hq)).symm
  · intro a
    symm
    apply (Classical.choose_spec (KM hs (build a))).2
    ext b
    constructor
    · intro hb
      have hbU:=(mem_sdiff.mp hb).1
      let v:U:=⟨b,hbU⟩
      have hn:=(Mx (build a) v).mp hb
      rw [hbuild a] at hn
      by_contra hb'
      have hv:v≠a:=fun he=>hb' (mem_singleton.mpr (congrArg Zq he))
      obtain ⟨w,hw,_⟩:=(Kx ht (.inl a)).2.2.2 (.inl v) (fun he=>hv (Sum.inl.inj he))
      exact hn w hw
    · intro hb
      have hb' :b=a.val:=mem_singleton.mp hb
      subst b
      apply (Mx (build a) a).mpr
      rw [hbuild a]
      exact (Kx ht (.inl a)).2.2.1
theorem MB (hU: ∀ R:H,R.val ⊆ U) (ht:(graph U H).IsTree)
    (hs:U.card=2*H.card) (r:H)
    (hr: ∀ R:H,R.val.card=if R=r then 2 else 3):
    zZ (Vi U H)=1:=by
  classical
  let rr:VB U H:= .inr r
  have hc (R:H):R.val.card=if J (.inr R)=J rr then 2 else 3:=by
    simpa [rr] using hr R
  let ch:=KZ (graph U H) rr
  have ho:=JQ (Kx ht rr)
  let build:=KN hU ch ho.1 (J rr) ho.2 hc
  have hdir:Hv build=ch:=WE hU ch ho.1 (J rr) ho.2 hc
  have uniq (q:Vi U H):q=build:=by
    apply Ke
    rw [hdir]
    apply KQ ht rr
    refine JI (Wb q) (Wa hU q _ hc ?_)
    intro a
    simp [MF hs q,rr]
  letI:Unique (Vi U H):=⟨⟨build⟩,uniq⟩
  first | exact Nat.card_unique | simp [Zp]
theorem Xi (hU: ∀ R:H,R.val ⊆ U) (ht:(graph U H).Connected)
    (he:zZ (graph U H).edgeSet=zZ (VB U H))
    (hs:U.card=2*H.card) (hr: ∀ R:H,R.val.card=3):
    zZ (Vi U H)=2:=by
  classical
  have hc (R:H):R.val.card=if J (.inr R:VB U H)=Z then 2 else 3:=by
    simpa using hr R
  obtain ⟨O,P,hn,ho,hp,hall⟩:=JY ht he
  let a:=KN hU O (KA ho).1 Z (KA ho).2 hc
  let b:=KN hU P (KA hp).1 Z (KA hp).2 hc
  have ha:Hv a=O:=WE hU _ _ _ _ _
  have hb:Hv b=P:=WE hU _ _ _ _ _
  have hab:a≠b:=fun h=>hn (ha.symm.trans ((congrArg Hv h).trans hb))
  have hq (q:Vi U H):q=a∨q=b:=by
    have hd:=Wa hU q Z hc (fun v=>by simp [MF hs q])
    rcases hall _ (MU (Wb q) hd) with h | h
    · exact zw (Ke (h.trans ha.symm))
    · exact zs (Ke (h.trans hb.symm))
  let f:Va→Vi U H:=fun x=>if x then a else b
  have hf:Function.Bijective f:=by
    constructor
    · intro x y h
      cases x<;>cases y<;>simp_all [f,hab,Ne.symm hab]
    · intro q
      rcases hq q with rfl | rfl
      · exact ⟨UT,rfl⟩
      · exact ⟨UU,rfl⟩
  rw [← ZH (Uc f hf)]
  first | exact Nat.card_unique | simp [Zp]
end DR.R9
open Finset
namespace DR.R10
open DR.R0 (Rows HU Linear Md)
open DR.R8
variable {α:Type*} [DecidableEq α]
variable {U:UW α} {H:Rows α}
def Hn (A:UW α) (N:Rows α) (j:Nat):=
  (∀ e∈N,∀ f∈N,e≠f→Disjoint e f)∧
  (∀ e∈N,e.card=2∧e ⊆ A)∧N.card=j
noncomputable def pick {M:Rows α} {s:Nat} (h:HU U H M s) (R:H):UW α:=
  Classical.choose (h.2.2.1 R.val R.2)
theorem Ko {M:Rows α} {s:Nat} (h:HU U H M s) (R:H):
    pick h R∈M∧pick h R ⊆ R.val:=Classical.choose_spec (h.2.2.1 R.val R.2)
theorem XG {M:Rows α} {s:Nat} (lin:Linear H) (h:HU U H M s):
    Function.Injective (pick h):=by
  intro R S he
  by_contra hn
  have hne:R.val≠S.val:=fun he' =>hn (Za he')
  have hu:pick h R ⊆ R.val ∩ S.val:=by
    intro a ha
    exact mem_inter.mpr ⟨(Ko h R).2 ha,(Ko h S).2 (he ▸ ha)⟩
  have h2:=card_le_card hu
  have hle:=lin R.val R.2 S.val S.2 hne
  rw [(h.2.1 _ (Ko h R).1).1] at h2
  omega
noncomputable def KL {M:Rows α} {s:Nat} (lin:Linear H) (h:HU U H M s):
    Vi U H:=
  ⟨pick h,⟨fun R=>⟨(h.2.1 _ (Ko h R).1).1,(Ko h R).2,
    (h.2.1 _ (Ko h R).1).2⟩,
    fun R S hne=>h.1 _ (Ko h R).1 _ (Ko h S).1
      (fun he=>hne (XG lin h he))⟩⟩
def Hk (q:Vi U H):Rows α:=H.attach.image q.val
theorem LT (q:Vi U H):(Hk q).card=H.card:=by
  have hi:Function.Injective q.val:=by
    intro R S he
    by_contra hn
    have h:=q.2.2 R S hn
    rw [he,disjoint_self] at h
    have hc:=(q.2.1 S).1
    simpa [h] using hc
  simp [Hk,card_image_of_injective _ hi]
theorem Jj {M:Rows α} {s:Nat} (lin:Linear H) (h:HU U H M s):
    Hk (KL lin h) ⊆ M:=by
  intro e he
  obtain ⟨R,_,rfl⟩:=mem_image.mp he
  exact (Ko h R).1
theorem Mp {M:Rows α} {s:Nat} (lin:Linear H) (h:HU U H M s):
    Hn (Hz (KL lin h)) (M \ Hk (KL lin h)) (s-H.card):=by
  classical
  let q:=KL lin h
  refine ⟨fun e he f hf hn=>h.1 e (mem_sdiff.mp he).1 f (mem_sdiff.mp hf).1 hn,?_,?_⟩
  · intro e he
    obtain ⟨he,hne⟩:=mem_sdiff.mp he
    refine ⟨(h.2.1 _ he).1,?_⟩
    intro a ha
    refine mem_sdiff.mpr ⟨(h.2.1 e he).2 ha,?_⟩
    intro hae
    obtain ⟨R,_,hR⟩:=mem_biUnion.mp hae
    have hRmem:q.val R∈Hk q:=mem_image.mpr ⟨R,mem_attach _ _,rfl⟩
    have hdiff:e≠q.val R:=fun heq=>hne (heq.symm ▸ hRmem)
    exact (disjoint_left.mp (h.1 e he _ (Ko h R).1 hdiff)) ha hR
  · rw [card_sdiff_of_subset (Jj lin h),LT,h.2.2.2]
theorem Qq (q:Vi U H) {N:Rows α} {j:Nat}
    (h:Hn (Hz q) N j) {e f:UW α}
    (he:e∈Hk q) (hf:f∈N):Disjoint e f:=by
  obtain ⟨R,_,rfl⟩:=mem_image.mp he
  refine disjoint_left.mpr ?_
  intro a ha hb
  have hv:=(h.2.1 f hf).2 hb
  exact (mem_sdiff.mp hv).2 (mem_biUnion.mpr ⟨R,mem_attach _ _,ha⟩)
theorem Wr (q:Vi U H) {N:Rows α} {j:Nat}
    (h:Hn (Hz q) N j):Disjoint (Hk q) N:=by
  refine disjoint_left.mpr ?_
  intro e he hf
  have hc:=Qq q h he hf
  rw [disjoint_self] at hc
  have htwo:=(h.2.1 e hf).1
  simpa [hc] using htwo
theorem QC (q:Vi U H) {N:Rows α} {j s:Nat}
    (h:Hn (Hz q) N j) (hs:H.card+j=s):
    HU U H (Hk q ∪ N) s:=by
  classical
  refine ⟨?_,?_,?_,?_⟩
  · intro e he f hf hn
    rcases mem_union.mp he with he | he<;>rcases mem_union.mp hf with hf | hf
    · obtain ⟨R,_,rfl⟩:=mem_image.mp he
      obtain ⟨S,_,rfl⟩:=mem_image.mp hf
      exact q.2.2 R S (fun he=>hn (congrArg q.val he))
    · exact Qq q h he hf
    · exact (Qq q h hf he).symm
    · exact h.1 e he f hf hn
  · intro e he
    rcases mem_union.mp he with he | he
    · obtain ⟨R,_,rfl⟩:=mem_image.mp he
      exact ⟨(q.2.1 R).1,(q.2.1 R).2.2⟩
    · exact ⟨(h.2.1 e he).1,(h.2.1 e he).2.trans sdiff_subset⟩
  · intro R hR
    exact ⟨q.val ⟨R,hR⟩,mem_union_left _ (mem_image.mpr ⟨⟨R,hR⟩,mem_attach _ _,rfl⟩),
      (q.2.1 ⟨R,hR⟩).2.1⟩
  · rw [card_union_of_disjoint (Wr q h),LT,h.2.2,hs]
theorem GB (lin:Linear H) (hr: ∀ R∈H,R.card≤3)
    (q:Vi U H) {N:Rows α} {j s:Nat}
    (h:Hn (Hz q) N j) (hs:H.card+j=s):
    KL lin (QC q h hs)=q:=by
  apply Za
  funext R
  let hM:=QC q h hs
  obtain ⟨a,_,ha⟩:=Md hM R.2 (hr R.val R.2)
  have hp:q.val R∈Hk q:=mem_image.mpr ⟨R,mem_attach _ _,rfl⟩
  exact (ha _ (Ko hM R)).trans
    (ha _ ⟨mem_union_left _ hp,(q.2.1 R).2.1⟩).symm
theorem GQ {j:Nat} {q q' :Vi U H}
    {a:{N:Rows α//Hn (Hz q) N j}}
    {b:{N:Rows α//Hn (Hz q') N j}}
    (h:q=q') (hv:a.val=b.val):
    (⟨q,a⟩:Σ q:Vi U H,{N:Rows α//Hn (Hz q) N j})=⟨q',b⟩:=by
  subst q'
  rw [show a=b from Za hv]
noncomputable def Xy (lin:Linear H) (hr: ∀ R∈H,R.card≤3)
    (s:Nat) (hs:H.card≤ s):
    {M:Rows α//HU U H M s} ≃
      (Σ q:Vi U H,{N:Rows α//Hn (Hz q) N (s-H.card)}) where
  toFun m:=⟨KL lin m.2,⟨m.val \ Hk (KL lin m.2),Mp lin m.2⟩⟩
  invFun p:=⟨Hk p.1 ∪ p.2.val,QC p.1 p.2.2 (by omega)⟩
  left_inv m:=by
    apply Za
    change Hk (KL lin m.2) ∪ (m.val \ Hk (KL lin m.2))=m.val
    exact union_sdiff_of_subset (Jj lin m.2)
  right_inv p:=by
    let he:=GB lin hr p.1 p.2.2 (show H.card+(s-H.card)=s by omega)
    refine GQ he ?_
    change (Hk p.1 ∪ p.2.val) \ Hk (KL lin (QC p.1 p.2.2 (show H.card+(s-H.card)=s by omega)))=p.2.val
    have hv:(Hk p.1 ∪ p.2.val) \ Hk p.1=p.2.val:=by
      exact union_sdiff_cancel_left (Wr p.1 p.2.2)
    rw [show KL lin (QC p.1 p.2.2 (show H.card+(s-H.card)=s by omega))=p.1 from he]
    exact hv
end DR.R10
open Finset
namespace DR.R11
open DR.R4
open DR.R5 (Vz WJ)
open DR.R8
open DR.R9
open DR.R1 (graph)
variable {α:Type*} [DecidableEq α] [Fintype α]
variable {U:UW α} {H:Rows α}
noncomputable def Hp (U:UW α) (H:Rows α):Rows α:=U.image (component H)
theorem BM (hU: ∀ R∈H,R ⊆ U) (c:Hp U H):c.val ⊆ U:=by
  obtain ⟨v,hv,he⟩:=mem_image.mp c.2
  rw [← he]
  exact MA hU hv
theorem LO (c d:Hp U H) (hne:c≠d):Disjoint c.val d.val:=
  Lk H U c.val c.2 d.val d.2 (fun h=>hne (Za h))
theorem Gs (hU: ∀ R∈H,R ⊆ U) (hne: ∀ R∈H,R.Nonempty) (R:H):
    ∃! c:Hp U H,R.val ⊆ c.val:=by
  obtain ⟨a,ha⟩:=hne R.val R.2
  have haU:=hU R.val R.2 ha
  let c:Hp U H:=⟨component H a,mem_image.mpr ⟨a,haU,rfl⟩⟩
  have hRc:R.val ⊆ c.val:=
    Hm H a R.val R.2 (not_disjoint_iff.mpr ⟨a,ha,JW H a⟩)
  refine ⟨c,hRc,fun d hd=> ?_⟩
  by_contra hn
  exact (disjoint_left.mp (LO d c hn)) (hd ha) (hRc ha)
noncomputable def QL (hU: ∀ R∈H,R ⊆ U) (hne: ∀ R∈H,R.Nonempty) (R:H):
    Hp U H:=Classical.choose (Gs hU hne R)
theorem Qx (hU: ∀ R∈H,R ⊆ U) (hne: ∀ R∈H,R.Nonempty) (R:H):
    R.val ⊆ (QL hU hne R).val:=
  (Classical.choose_spec (Gs hU hne R)).1
theorem Gx (hU: ∀ R∈H,R ⊆ U) (hne: ∀ R∈H,R.Nonempty) (R:H)
    (c:Hp U H) (hc:R.val ⊆ c.val):c=QL hU hne R:=
  (Classical.choose_spec (Gs hU hne R)).2 c hc
theorem HK {c:UW α} {R:UW α}:R∈Vz c H↔R∈H∧R ⊆ c:=by
  classical
  exact mem_filter
def WT (c:Hp U H) (R:Vz c.val H):H:=⟨R.val,(HK.mp R.2).1⟩
noncomputable def Ge (hU: ∀ R∈H,R ⊆ U) (hne: ∀ R∈H,R.Nonempty) (R:H):
    Vz (QL hU hne R).val H:=
  ⟨R.val,HK.mpr ⟨R.2,Qx hU hne R⟩⟩
theorem Gv {c d:Hp U H} {R:Vz c.val H} {S:Vz d.val H}
    (h:c=d) (hv:R.val=S.val):
    (⟨c,R⟩:Σ c:Hp U H,Vz c.val H)=⟨d,S⟩:=by
  subst d
  rw [show R=S from Za hv]
theorem Wl
    (q: ∀ c:Hp U H,Vi c.val (Vz c.val H))
    {c d:Hp U H} {R:Vz c.val H} {S:Vz d.val H}
    (h:c=d) (hv:R.val=S.val):(q c).val R=(q d).val S:=by
  subst d
  rw [show R=S from Za hv]
noncomputable def Bx (hU: ∀ R∈H,R ⊆ U) (hne: ∀ R∈H,R.Nonempty):
    H ≃ (Σ c:Hp U H,Vz c.val H) where
  toFun R:=⟨QL hU hne R,Ge hU hne R⟩
  invFun p:=WT p.1 p.2
  left_inv _ :=rfl
  right_inv p:=by
    have he:QL hU hne (WT p.1 p.2)=p.1:=
      (Gx hU hne (WT p.1 p.2) _ (HK.mp p.2.2).2).symm
    exact Gv he rfl
def BD (q:Vi U H) (c:Hp U H):Vi c.val (Vz c.val H):=
  ⟨fun R=>q.val (WT c R),⟨fun R=>⟨(q.2.1 _).1,(q.2.1 _).2.1,
    (q.2.1 _).2.1.trans (HK.mp R.2).2⟩,
    fun R S hn=>q.2.2 _ _ (fun h=>hn (Za (congrArg (fun x:H=>x.val) h)))⟩⟩
noncomputable def BL (hU: ∀ R∈H,R ⊆ U) (hne: ∀ R∈H,R.Nonempty)
    (q: ∀ c:Hp U H,Vi c.val (Vz c.val H)):Vi U H:=by
  let f (R:H):=(q (QL hU hne R)).val (Ge hU hne R)
  refine ⟨f,⟨fun R=>⟨((q _).2.1 _).1,((q _).2.1 _).2.1,
    (((q _).2.1 _).2.2).trans (BM hU _)⟩,?_⟩⟩
  intro R S hn
  let c:=QL hU hne R
  let d:=QL hU hne S
  by_cases he:c=d
  · have hc:R.val ⊆ c.val:=Qx hU hne R
    have hd:S.val ⊆ c.val:=he ▸ Qx hU hne S
    have hcR:R.val∈Vz c.val H:=HK.mpr ⟨R.2,hc⟩
    have hcS:S.val∈Vz c.val H:=HK.mpr ⟨S.2,hd⟩
    change Disjoint ((q c).val ⟨R.val,hcR⟩) ((q d).val ⟨S.val,HK.mpr ⟨S.2,Qx hU hne S⟩⟩)
    rw [show (q d).val ⟨S.val,HK.mpr ⟨S.2,Qx hU hne S⟩⟩=
        (q c).val ⟨S.val,hcS⟩ from Wl q he.symm rfl]
    exact (q c).2.2 _ _ (fun h=>hn (Za (congrArg (fun x:Vz c.val H=>x.val) h)))
  · exact (LO c d he).mono ((q c).2.1 _).2.2 ((q d).2.1 _).2.2
noncomputable def GC (hU: ∀ R∈H,R ⊆ U) (hne: ∀ R∈H,R.Nonempty):
    Vi U H ≃ (∀ c:Hp U H,Vi c.val (Vz c.val H)) where
  toFun:=BD
  invFun:=BL hU hne
  left_inv q:=by apply Za;funext R;rfl
  right_inv q:=by
    funext c
    apply Za
    funext R
    change (q (QL hU hne (WT c R))).val (Ge hU hne (WT c R))=(q c).val R
    have he:=(Gx hU hne (WT c R) c (HK.mp R.2).2).symm
    exact Wl q he rfl
theorem BR (hU: ∀ R∈H,R ⊆ U) (hne: ∀ R∈H,R.Nonempty):
    (∑ c:Hp U H,(Vz c.val H).card)=H.card:=by
  classical
  have hc:=ZH (Bx hU hne)
  rw [Nat.card_sigma] at hc
  simpa using hc.symm
theorem By (hU: ∀ R∈H,R ⊆ U):
    (∑ c:Hp U H,c.val.card)=U.card:=by
  classical
  have hdis:((Hp U H:Rows α):Set (UW α)).PairwiseDisjoint id:=Lk H U
  have he:=card_biUnion hdis
  rw [show (Hp U H).biUnion id=U from Be hU] at he
  simpa [sum_attach] using he.symm
end DR.R11
open Finset
namespace DR.R12
open DR.R10 (Hn)
open DR.R7 (Hy LF)
variable {α:Type*} [DecidableEq α]
abbrev Rows (α:Type*):=UW (UW α)
def Kg (M:Rows α):UW α:=M.biUnion id
theorem My {M:Rows α}
    (hd: ∀ e∈M,∀ f∈M,e≠f→Disjoint e f)
    (he: ∀ e∈M,e.card=2):
    (Kg M).card=2*M.card:=by
  have hh:(M:Set (UW α)).PairwiseDisjoint id:=hd
  unfold Kg
  rw [card_biUnion hh]
  calc
    _ = ∑ _e∈M,(2:Nat):=sum_congr rfl he
    _ =2*M.card:=by simp [ZG]
theorem Bj {M:Rows α} {A:UW α} (h: ∀ e∈M,e ⊆ A):
    Kg M ⊆ A:=by
  intro a ha
  obtain ⟨e,he,ha⟩:=mem_biUnion.mp ha
  exact h e he ha
def LN (S:UW α):UW S ↪ UW α:=
  (ys (Function.Embedding.subtype (· ∈S))).toEmbedding
def WF (S:UW α) (M:Rows S):Rows α:=M.map (LN S)
def BC (S:UW α) (M:Rows α):Rows S:=M.image (fun e=>e.subtype (· ∈S))
theorem Mn (S:UW α) {e:UW α} (he:e ⊆ S):
    LN S (e.subtype (· ∈S))=e:=subtype_map_of_mem he
theorem XX (S:UW α) (M:Rows α) (h: ∀ e∈M,e ⊆ S):
    WF S (BC S M)=M:=by
  ext e
  constructor
  · intro he
    obtain ⟨er,her,hr⟩:=mem_map.mp he
    obtain ⟨f,hf,rfl⟩:=mem_image.mp her
    rw [Mn S (h f hf)] at hr
    exact hr ▸ hf
  · intro he
    exact mem_map.mpr ⟨e.subtype (· ∈S),mem_image.mpr ⟨e,he,rfl⟩,Mn S (h _ he)⟩
theorem Gn {M:Rows α} {A:UW α} {j:Nat}
    (hm:Hn A M j):Hy (BC (Kg M) M):=by
  let S:=Kg M
  have hsub (e:UW α) (he:e∈M):e ⊆ S:=
    fun x hx=>mem_biUnion.mpr ⟨e,he,hx⟩
  refine ⟨?_,?_,?_⟩
  · intro e he
    obtain ⟨f,hf,rfl⟩:=mem_image.mp he
    rw [← card_map (Function.Embedding.subtype (· ∈S))]
    exact (congrArg Zu (Mn S (hsub _ hf))).trans (hm.2.1 _ hf).1
  · intro e he f hf hn
    obtain ⟨a,ha,rfl⟩:=mem_image.mp he
    obtain ⟨b,hb,rfl⟩:=mem_image.mp hf
    exact disjoint_left.mpr (fun _ h₁ h₂=>(disjoint_left.mp
      (hm.1 _ ha _ hb (fun h=>hn (congrArg (Finset.subtype (· ∈S)) h))))
        (mem_subtype.mp h₁) (mem_subtype.mp h₂))
  · intro a
    obtain ⟨e,he,ha⟩:=mem_biUnion.mp a.2
    exact ⟨e.subtype (· ∈S),mem_image.mpr ⟨e,he,rfl⟩,mem_subtype.mpr ha⟩
theorem ML {S:UW α} {M:Rows S} (hp:Hy M):
    Kg (WF S M)=S:=by
  ext a
  constructor
  · intro ha
    obtain ⟨e,he,ha⟩:=mem_biUnion.mp ha
    obtain ⟨f,_,rfl⟩:=mem_map.mp he
    exact property_of_mem_map_subtype f ha
  · intro ha
    obtain ⟨e,he,ha'⟩:=hp.2.2 ⟨a,ha⟩
    exact mem_biUnion.mpr ⟨LN S e,mem_map.mpr ⟨e,he,rfl⟩,mem_map.mpr ⟨⟨a,ha⟩,ha',rfl⟩⟩
theorem Gi {A S:UW α} {M:Rows S} {j:Nat}
    (hS:S∈A.powersetCard (2*j)) (hm:Hy M):Hn A (WF S M) j:=by
  obtain ⟨hsub,Kk⟩:=mem_powersetCard.mp hS
  have hd: ∀ e∈WF S M,∀ f∈WF S M,e≠f→Disjoint e f:=by
    intro e he f hf hn
    obtain ⟨a,ha,rfl⟩:=mem_map.mp he
    obtain ⟨b,hb,rfl⟩:=mem_map.mp hf
    exact (disjoint_map _).mpr (hm.2.1 _ ha _ hb (fun h=>hn (congrArg (LN S) h)))
  have he: ∀ e∈WF S M,e.card=2∧e ⊆ A:=by
    intro e he
    obtain ⟨f,hf,rfl⟩:=mem_map.mp he
    exact ⟨by simpa [LN] using hm.1 f hf,fun _ ha=>hsub (property_of_mem_map_subtype f ha)⟩
  have hc:=My hd (fun e h=>(he e h).1)
  rw [ML hm,Kk] at hc
  exact ⟨hd,he,by omega⟩
theorem GS {A:UW α} {j:Nat} {S T:A.powersetCard (2*j)}
    {M:{N:Rows (S.val:UW α)//Hy N}}
    {N:{N:Rows (T.val:UW α)//Hy N}}
    (h:S=T) (hval:WF S.val M.val=WF T.val N.val):
    (⟨S,M⟩:Σ S:A.powersetCard (2*j),{N:Rows (S.val:UW α)//Hy N})=⟨T,N⟩:=by
  subst T
  have hv:M.val=N.val:=map_injective _ hval
  rw [show M=N from Za hv]
def Gw (A:UW α) (j:Nat):
    {M:Rows α//Hn A M j} ≃
      (Σ S:A.powersetCard (2*j),{N:Rows (S.val:UW α)//Hy N}) where
  toFun m:=⟨⟨Kg m.val,mem_powersetCard.mpr ⟨Bj (fun e he=>(m.2.2.1 e he).2),
    (My m.2.1 (fun e he=>(m.2.2.1 e he).1)).trans (congrArg (2*·) m.2.2.2)⟩⟩,
    ⟨BC (Kg m.val) m.val,Gn m.2⟩⟩
  invFun p:=⟨WF p.1.val p.2.val,Gi p.1.2 p.2.2⟩
  left_inv m:=Za (XX _ _ (fun e he _ ha=>mem_biUnion.mpr ⟨e,he,ha⟩))
  right_inv p:=by
    refine GS (Za (ML p.2.2)) ?_
    apply XX
    intro e he a ha
    exact mem_biUnion.mpr ⟨e,he,ha⟩
theorem Qp (A:UW α) (j:Nat):
    zZ {M:Rows α//Hn A M j}=
      A.card.choose (2*j)*((2*j).factorial/(2^j*j.factorial)):=by
  classical
  rw [ZH (Gw A j),Nat.card_sigma]
  calc
    _ = ∑ _s:A.powersetCard (2*j),((2*j).factorial/(2^j*j.factorial)):=by
      apply Zj rfl
      intro S _
      exact LF j (by simpa using (mem_powersetCard.mp S.2).2)
    _ = _ :=by simp [card_powersetCard]
end DR.R12
open Finset
namespace DR.R13
open DR.R0 (Linear HU)
open DR.R4 (Rows component step Bl)
open DR.R5 (Vz WJ)
open DR.R1 (graph VB KD)
open DR.R8 (Vi Hz Wi)
open DR.R9 (XY MB Xi)
open DR.R11
open DR.R10 (Hn Xy)
open DR.R12 (Qp)
variable {α:Type*} [DecidableEq α] [Fintype α]
variable {U:UW α} {H:Rows α}
open Classical in
noncomputable def free (U:UW α) (H:Rows α):=
  (Hp U H).filter (fun C=>C.card=2*(Vz C H).card+1)
open Classical in
noncomputable def QO (U:UW α) (H:Rows α):=
  (Hp U H).filter (fun C=>C.card=2*(Vz C H).card∧ ∀ R∈Vz C H,R.card=3)
def Bad (U:UW α) (H:Rows α):=
  (∃ R∈H,R.card<2)∨ ∃ C∈Hp U H,C.card<2*(Vz C H).card
theorem LX (hr: ∀ R∈H,R.card≤3) (hb: ¬ Bad U H):
    ∀ R∈H,2≤R.card∧R.card≤3:=
  fun R hR=>⟨Nat.le_of_not_lt (fun h=>hb (zw ⟨R,hR,h⟩)),hr R hR⟩
theorem WG (hr: ∀ R∈H,R.card≤3) (hb: ¬ Bad U H):
    ∀ R∈H,R.Nonempty:=
  fun R hR=>card_pos.mp (by have:=(LX hr hb R hR).1;omega)
theorem XV {X:Rows α} (hr: ∀ R∈X,2≤R.card∧R.card≤3)
    (h:(X.filter (fun R=>R.card=2)).card=0): ∀ R∈X,R.card=3:=by
  classical
  intro R hR
  have hsz:=hr R hR
  have hn:R.card≠2:=by
    intro he
    have hm:R∈X.filter (fun R=>R.card=2):=mem_filter.mpr ⟨hR,he⟩
    rw [ZT.mp h] at hm
    exact notMem_empty _ hm
  omega
theorem Ga (hr: ∀ R∈H,R.card≤3) (hb: ¬ Bad U H) (c:Hp U H):
    let E:=Vz c.val H
    (c.val.card=2*E.card+1∧ ∀ R∈E,R.card=3)∨
    (c.val.card=2*E.card∧ ∃! R:E,R.val.card=2)∨
    (c.val.card=2*E.card∧(∀ R∈E,R.card=3)∧
      zZ (graph c.val E).edgeSet=zZ (VB c.val E)):=by
  classical
  let E:=Vz c.val H
  have hz:2*E.card≤c.val.card:=Nat.le_of_not_lt (fun h=>hb (zs ⟨c.val,c.2,h⟩))
  have hr' : ∀ R∈E,2≤R.card∧R.card≤3:=fun R hR=>LX hr hb R (HK.mp hR).1
  have hc:(graph c.val E).Connected:=by
    obtain ⟨v,_,hv⟩:=mem_image.mp c.2
    change (graph c.val (Vz c.val H)).Connected
    rw [← hv]
    exact WJ H v (WG hr hb)
  rcases KD c.val E (fun _ h=>(HK.mp h).2) hr' hc hz with ha | hb | hc'
  · exact zw ⟨ha.1,XV hr' ha.2.1⟩
  · refine zs (zw ⟨hb.1,?_⟩)
    obtain ⟨R,hR⟩:=Ys.mp hb.2.1
    have hRmem:R∈E.filter (fun R=>R.card=2):=by rw [hR];exact mem_singleton_self _
    refine ⟨⟨R,(mem_filter.mp hRmem).1⟩,(mem_filter.mp hRmem).2,?_⟩
    intro S hS
    have hm:S.val∈E.filter (fun R=>R.card=2):=mem_filter.mpr ⟨S.2,hS⟩
    rw [hR] at hm
    exact Za (mem_singleton.mp hm)
  · exact zs (zs ⟨hc'.1,XV hr' hc'.2.1,hc'.2.2⟩)
theorem Xt (hr: ∀ R∈H,R.card≤3) (hb: ¬ Bad U H) (c:Hp U H):
    c.val.card=2*(Vz c.val H).card+if c.val∈free U H then 1 else 0:=by
  classical
  have hh:c.val∈free U H↔c.val.card=2*(Vz c.val H).card+1:=by
    simp [free,c.2]
  rcases Ga hr hb c with ha | hb | hc
  · rw [if_pos (hh.mpr ha.1)]
    exact ha.1
  · rw [if_neg (fun h=>by have:=hh.mp h;omega),ZJ]
    exact hb.1
  · rw [if_neg (fun h=>by have:=hh.mp h;omega),ZJ]
    exact hc.1
theorem BS (hU: ∀ R∈H,R ⊆ U) (hr: ∀ R∈H,R.card≤3) (hb: ¬ Bad U H):
    U.card=2*H.card+(free U H).card:=by
  classical
  rw [← By hU,← BR hU (WG hr hb)]
  calc
    _ = ∑ c:Hp U H,(2*(Vz c.val H).card+if c.val∈free U H then 1 else 0):=
      Zj rfl (fun c _ =>Xt hr hb c)
    _ = _ :=by
      rw [sum_add_distrib,← mul_sum]
      congr 1
      rw [← sum_filter]
      simp only [sum_const,smul_eq_mul,mul_one]
      exact card_bij (fun c _ =>c.val)
        (fun c hc=>(mem_filter.mp hc).2)
        (fun _ _ _ _ h=>Za h)
        (fun c hc=>⟨⟨c,(mem_filter.mp hc).1⟩,mem_filter.mpr ⟨mem_univ _,hc⟩,rfl⟩)
theorem Bc (hr: ∀ R∈H,R.card≤3) (hb: ¬ Bad U H) (c:Hp U H):
    zZ (Vi c.val (Vz c.val H))=
      (if c.val∈free U H then c.val.card else 1)*(if c.val∈QO U H then 2 else 1):=by
  classical
  let E:=Vz c.val H
  have hU (R:E):R.val ⊆ c.val:=(HK.mp R.2).2
  have hc:(graph c.val E).Connected:=by
    obtain ⟨v,_,hv⟩:=mem_image.mp c.2
    change (graph c.val (Vz c.val H)).Connected
    rw [← hv]
    exact WJ H v (WG hr hb)
  have hF:c.val∈free U H↔c.val.card=2*E.card+1:=by simp [free,c.2,E]
  have hC:c.val∈QO U H↔c.val.card=2*E.card∧ ∀ R∈E,R.card=3:=by
    simp [QO,c.2,E]
  rcases Ga hr hb c with ⟨hs,hall⟩ | ⟨hs,GH⟩ | ⟨hs,hall,HS⟩
  · change c.val.card=2*E.card+1 at hs
    change ∀ R∈E,R.card=3 at hall
    rw [if_pos (hF.mpr hs),if_neg (fun h=>by have:=(hC.mp h).1;omega),Nat.mul_one]
    have ht:=DR.R1.Wh c.val E (fun _ hm=>(HK.mp hm).2) hc (by
      have hsum:(∑ R∈E,R.card)=3*E.card:=by
        calc
          _ = ∑ _R∈E,(3:Nat):=Zj rfl hall
          _ = _ :=by simp [ZG]
      rw [hsum]
      omega)
    simpa using ZH (XY hU ht hs (fun R=>hall R.val R.2))
  · change c.val.card=2*E.card at hs
    obtain ⟨R,hR,hR'⟩:=GH
    have h2: ¬ (∀ R∈E,R.card=3):=by intro h;have:=h R.val R.2;omega
    rw [if_neg (fun h=>by have:=hF.mp h;omega),
      if_neg (fun h=>h2 (hC.mp h).2),Nat.mul_one]
    have Lr (S:E):S.val.card=if S=R then 2 else 3:=by
      by_cases he:S=R
      · simpa [he] using hR
      · rw [if_neg he]
        have hsz:=LX hr hb S.val (HK.mp S.2).1
        have hn:S.val.card≠2:=fun h=>he (hR' S h)
        omega
    have Mk:(E.filter (fun S=>S.card=2)).card=1:=by
      apply card_eq_one.mpr
      refine ⟨R.val,?_⟩
      ext S
      simp only [mem_filter,mem_singleton]
      exact ⟨fun ⟨hS,h⟩=>congrArg (fun z:E=>z.val) (hR' ⟨S,hS⟩ h),
        fun h=>h ▸ ⟨R.2,hR⟩⟩
    have hz:=DR.R1.Bk E
      (fun S hS=>LX hr hb S (HK.mp hS).1)
    have ht:=DR.R1.Wh c.val E (fun _ hm=>(HK.mp hm).2) hc (by omega)
    exact MB hU ht hs R Lr
  · rw [if_neg (fun h=>by have:=hF.mp h;omega),if_pos (hC.mpr ⟨hs,hall⟩),Nat.one_mul]
    exact Xi hU hc HS hs (fun R=>hall R.val R.2)
theorem XD (hU: ∀ R∈H,R ⊆ U) (hr: ∀ R∈H,R.card≤3)
    (hb: ¬ Bad U H):
    zZ (Vi U H)=(free U H).prod Zu*2^(QO U H).card:=by
  classical
  rw [ZH (GC hU (WG hr hb)),Nat.card_pi]
  simp_rw [Bc hr hb]
  rw [prod_mul_distrib]
  congr 1
  · rw [← prod_filter]
    change (∏ c∈(Hp U H).attach.filter (fun c=>c.val∈free U H),c.val.card)= _
    exact prod_bij (fun c _ =>c.val)
      (fun c hc=>(mem_filter.mp hc).2)
      (fun _ _ _ _ h=>Za h)
      (fun c hc=>⟨⟨c,(mem_filter.mp hc).1⟩,mem_filter.mpr ⟨mem_attach _ _,hc⟩,rfl⟩)
      (fun _ _ =>rfl)
  · rw [← prod_filter,prod_const]
    congr 1
    change ((Hp U H).attach.filter (fun c=>c.val∈QO U H)).card= _
    exact card_bij (fun c _ =>c.val)
      (fun c hc=>(mem_filter.mp hc).2)
      (fun _ _ _ _ h=>Za h)
      (fun c hc=>⟨⟨c,(mem_filter.mp hc).1⟩,mem_filter.mpr ⟨mem_attach _ _,hc⟩,rfl⟩)
open Classical in
theorem main (hU: ∀ R∈H,R ⊆ U) (hr: ∀ R∈H,R.card≤3) (lin:Linear H) (s:Nat):
    let j:=s-H.card
    zZ {M:Rows α//HU U H M s}=
      if Bad U H∨s<H.card∨(free U H).card<2*j then 0 else
        ((free U H).prod Zu)*2^(QO U H).card*
         (free U H).card.choose (2*j)*((2*j).factorial/(2^j*j.factorial)):=by
  classical
  dsimp only
  by_cases hb:Bad U H
  · rw [if_pos (zw hb)]
    apply DR.R0.Bd U H s lin
    rcases hb with h | ⟨C,_,h⟩
    · exact zw h
    · exact zs ⟨C,h⟩
  by_cases hs:s<H.card
  · rw [if_pos (zs (zw hs))]
    exact DR.R0.Go U H s hU lin hs
  have hsn:H.card≤ s:=by omega
  letI:Fintype (Vi U H):=by unfold Vi;infer_instance
  rw [ZH (Xy lin hr s hsn),Nat.card_sigma]
  have hc (q:Vi U H):(Hz q).card=(free U H).card:=by
    have huv:=Wi q
    change (Hz q).card= _ at huv
    rw [huv,BS hU hr hb]
    omega
  simp_rw [Qp,hc]
  rw [Finset.sum_const,smul_eq_mul,Finset.card_univ,← Zp,
    XD hU hr hb]
  by_cases he:(free U H).card<2*(s-H.card)
  · rw [if_pos (zs (zs he)),Nat.choose_eq_zero_of_lt he]
    simp
  · rw [if_neg (by tauto)]
    ring
end DR.R13
open Classical in
theorem DR.main: ∀ n:Nat,
  let Rows:=UW (UW (Vb n))
  let disj:=fun M:Rows=> ∀ e∈M,∀ f∈M,e≠f→Disjoint e f
  let linear:=fun H:Rows=> ∀ e∈H,∀ f∈H,e≠f→(e ∩ f).card≤1
  let count:=fun (U:UW (Vb n)) (H:Rows) (s:Nat)=>
    zZ {M:Rows//disj M∧(∀ e∈M,e.card=2∧e ⊆ U)∧
      (∀ R∈H,∃ e∈M,e ⊆ R)∧M.card=s}
  ∀ (U:UW (Vb n)) (H:Rows),(∀ R∈H,R ⊆ U∧R.card≤3)→linear H→
    let component:=fun v:Vb n=>(zg n).foldl (fun A _ =>
      A ∪ (H.filter (fun R=> ¬ Disjoint R A)).biUnion id) {v}
    let Hp:=U.image component
    let Vz:=fun C:UW (Vb n)=>H.filter (fun R=>R ⊆ C)
    let free:=Hp.filter (fun C=>C.card=2*(Vz C).card+1)
    let QO:=Hp.filter (fun C=>C.card=2*(Vz C).card∧
      ∀ R∈Vz C,R.card=3)
    let bad:=(∃ R∈H,R.card<2)∨ ∃ C∈Hp,C.card<2*(Vz C).card
    ∀ s:Nat,let j:=s-H.card
      count U H s=if bad∨s<H.card∨free.card<2*j then 0 else
        (free.prod Zu)*2^QO.card*free.card.choose (2*j)*
          ((2*j).factorial/(2^j*j.factorial)):=by
  intro n
  dsimp only
  intro U H hU lin s
  have hh:=DR.R13.main (U:=U) (H:=H)
    (fun R hR=>(hU R hR).1) (fun R hR=>(hU R hR).2) lin s
  unfold DR.R13.Bad DR.R13.free DR.R13.QO
    DR.R11.Hp DR.R5.Vz at hh
  have hc (v:Vb n):(zg n).foldl (fun A _ =>
      A ∪ (H.filter (fun R=> ¬ Disjoint R A)).biUnion id) {v}=
      DR.R4.component H v:=by
    change (zg n).foldl (fun A _ =>DR.R4.step H A) {v}= _
    rw [DR.R4.Bl,ZK]
    simp [DR.R4.component]
  simp_rw [hc]
  convert hh using 1<;>congr!
namespace DC
open Sum (inl inr)
open Function (update update_of_ne update_self iterate_add_apply)
abbrev Q0:=UV Va
abbrev Q1:=UV ℕ
abbrev Q2:=UV (UV ℕ)
abbrev Q3 (n:ℕ):=UW (Vb n)
abbrev Q4 (n:ℕ):=UW (UW (Vb n))
abbrev Q5:=UX ℕ
abbrev Q6 {α β αΓ βΓ:Type}:=@PEqualNP.Library.ComputableInPolyTime α β αΓ βΓ
lemma qa {α:Type*} {s:UW α} {p:α→Prop} [DecidablePred p] {a:α}:
 a∈s.filter p↔a∈s∧p a:=zp
lemma qd {α:Type*} [DecidableEq α] {a b:α}:
 a∈({b}:UW α)↔a=b:=YJ
lemma qe {α:Type*} [DecidableEq α] {a b:α} {s:UW α}:
 a∈insert b s↔a=b∨a∈s:=Finset.mem_insert
lemma qc {α:Type*} {s t:UW α}:
 Disjoint s t↔∀ ⦃a⦄,a∈s→a∉t:=ZI
lemma qg {α:Type*} [DecidableEq α] {s t:UW α} {a:α}:
 a∈s \ t↔a∈s∧a∉t:=Zh
lemma qh {α:Type*} [DecidableEq α] {s:UW α} {a b:α}:
 a∈s.erase b↔a≠b∧a∈s:=Finset.mem_erase
lemma qE {α:Type*} [DecidableEq α] {s:UW α} {a b:α} (h:a∈s.erase b):
 a∈s:=Finset.mem_of_mem_erase h
lemma qj {α β:Type*} [DecidableEq β] {s:UW α} {t:α→UW β} {b:β}:
 b∈s.biUnion t↔∃ a∈s,b∈t a:=Yt
lemma ql {α:Type*} [DecidableEq α] {s t:UW α} {a:α}:
 a∈s ∪ t↔a∈s∨a∈t:=Zy
lemma qm {α:Type*} [DecidableEq α] {s t:UW α} {a:α}:
 a∈s ∩ t↔a∈s∧a∈t:=Finset.mem_inter
lemma qN {α β:Type*} [DecidableEq β] {f:α→β} {s:UW α} {b:β}:
 b∈s.image f↔∃ a∈s,f a=b:=Zn
lemma qJ {α:Type*} [Fintype α] (a:α):
 a∈(zq:UW α):=Zr a
lemma qH {α:Type*} {s t:UW α} (h:s⊆t):
 s.card≤t.card:=Zz h
lemma qU {α:Type*} {s:UW α}:
 0<s.card↔s.Nonempty:=Yh
lemma zo {α:Type*} {s t:UW α} (h1:s⊆t) (h2:t.card≤ s.card):
 s=t:=YK h1 h2
lemma vi {n m:ℕ}:
 m∈ZL n↔m<n:=Yi
lemma v7 {α:Type*} {s t:UW α}:
 s∈t.powerset↔s⊆t:=ZM
lemma zD {α:Type*} {n:ℕ} {s t:UW α}:
 t∈s.powersetCard n↔t⊆s∧t.card=n:=Finset.mem_powersetCard
lemma zu {α:Type*} [DecidableEq α] {s:UW α} {a:α} (h:a∈s):
 (s.erase a).card=s.card-1:=Finset.card_erase_of_mem h
lemma z3 {α:Type*} (a:α):
 ({a}:UW α).card=1:=Finset.card_singleton a
lemma zv {α:Type*} [DecidableEq α] {a b:α} (h:a≠b):
 ({a,b}:UW α).card=2:=Finset.card_pair h
lemma vj {α:Type*} [DecidableEq α] (a:α) (s:UW α):
 s.erase a⊆s:=Finset.erase_subset a s
lemma zQ {α:Type*} {a:α} {s:UW α}:
 a∈(s:Set α)↔a∈s:=YL
lemma vx {α:Type*} [DecidableEq α] (a:α) (s:UW α):
 a∈insert a s:=Finset.mem_insert_self a s
lemma vD {α:Type*} [DecidableEq α] {s t:UW α}:
 s ∩ t⊆s:=UB
lemma vE {α:Type*} {s t:UW α}:
 ¬ Disjoint s t↔∃ a,a∈s∧a∈t:=Finset.not_disjoint_iff
lemma qf {α:Type*} {l:UV α} {i:ℕ} {d:α}:
 l.getD i d=l[i]?.getD d:=List.getD_eq_getElem?_getD
lemma qn {α:Type*} {l:UV α} {i:ℕ} (h:i<l.length):
 l[i]∈l:=Ue h
lemma qI {α:Type*} {a:α} {as:UV α}:
 (a::as).length=as.length+1:=Zf
lemma qQ {α β:Type*} {f:α→β} {b:β} {l:UV α}:
 b∈l.map f↔∃ a∈l,f a=b:=zX
lemma qw {m n:ℕ}:
 m∈zg n↔m<n:=zE
lemma zM {α β:Type*} {f:α→β} {l:UV α}:
 (l.map f).length=l.length:=ZU f
lemma qX {α:Type*} {l:UV α}:
 l++[]=l:=List.append_nil l
lemma vJ {α:Type*} {l:UV α}:
 l.reverse.length=l.length:=List.length_reverse
lemma vo {α:Type*} {l:UV α} {i:ℕ} (h:l.length≤ i):
 l.take i=l:=List.take_of_length_le h
lemma z4 {α:Type*} {a b:α}:
 a∈[b]↔a=b:=Yu
lemma zT {α:Type*} {a b:α} {l:UV α}:
 a∈b::l↔a=b∨a∈l:=Zk
lemma zP {n:ℕ}:
 zg (n+1)=zg n++[n]:=List.range_succ
lemma vI {α:Type*} {a:α} {l:UV α}:
 a∈l↔∃ (i:ℕ) (h:i<l.length),l[i]=a:=YM
lemma zO {R:Type*} [Semiring R] {p q:UX R} {x:R}:
 (p+q).eval x=p.eval x+q.eval x:=Polynomial.eval_add
lemma z9 {R:Type*} [CommSemiring R] {p q:UX R} {x:R}:
 (p*q).eval x=p.eval x*q.eval x:=Polynomial.eval_mul
lemma vT {R:Type*} [Semiring R] {a x:R}:
 (Polynomial.C a).eval x=a:=Polynomial.eval_C
lemma ze {α:Type*} (f:α→α) (n:ℕ) (x:α):
 f^[n+1] x=f^[n] (f x):=YN f n x
lemma qM {α:Type*} (f:α→α) (n:ℕ) (x:α):
 f^[n+1] x=f (f^[n] x):=Function.iterate_succ_apply' f n x
lemma yt {a b:ℕ} (h:¬ b<a):a≤b:=Nat.le_of_not_lt h
namespace Lib
abbrev qF (f:Q0→Q0):Prop:=Q6 (fun x:Q0=>x) (fun x:Q0=>x) f
end Lib
section Scope
namespace Lib.qC
open Turing
lemma j9 {σ:Type} (f:σ→UZ σ) (n:ℕ):
 (flip bind f)^[n] Z=Z:=by
 induction n with
 | zero=>rfl
 | succ n ih=>rw [ze];exact ih
lemma kV {σ τ:Type} (f:σ→UZ σ) (g:τ→UZ τ) (emb:σ→τ)
 (h:∀ c c',f c=J c'→ g (emb c)=J (emb c')):
 ∀ (n:ℕ) (a b:σ),(flip bind f)^[n] (J a)=J b→
   (flip bind g)^[n] (J (emb a))=J (emb b):=by
 intro n;induction n with
 | zero=>intro a b hab;have:a=b:=Option.some.inj hab;rw [this];rfl
 | succ n ih=>
   intro a b hab;rw [ze] at hab ⊢
   cases hfa:f a with
   | none=>have e:flip bind f (J a)=Z:=hfa;rw [e,j9] at hab;exact absurd hab (by simp)
   | some c=>have e:flip bind f (J a)=J c:=hfa;have e':flip bind g (J (emb a))=J (emb c):=h a c hfa;rw [e] at hab;rw [e'];exact ih c b hab
section vM
variable {K:Type} [DecidableEq K] {Γ:K→Type} {Λ σ:Type}
def vM:TM2.Stmt Γ Λ σ→ℕ
 | .push _ _ q=>vM q+1
 | .peek _ _ q=>vM q
 | .pop _ _ q=>vM q
 | .load _ q=>vM q
 | .branch _ q₁ q₂=>max (vM q₁) (vM q₂)
 | .goto _=>0
 | .halt=>0
lemma qau (q:TM2.Stmt Γ Λ σ) (v:σ) (S:∀ k,UV (Γ k)) (k:K):
 ((zi q v S).stk k).length≤(S k).length+vM q:=by
 induction q generalizing v S with
 | push k' f q ih=>
   simp only [zi,vM];refine (ih _ _).trans ?_
   by_cases h:k=k'
   · subst h;rw [update_self,qI];omega
   · rw [update_of_ne h];omega
 | peek k' f q ih=>exact ih _ _
 | pop k' f q ih=>
   simp only [zi,vM];refine (ih _ _).trans ?_
   by_cases h:k=k'
   · subst h;rw [update_self,List.length_tail];omega
   · rw [update_of_ne h]
 | load a q ih=>exact ih _ _
 | branch f q₁ q₂ ih₁ ih₂=>
   simp only [zi,vM]
   cases f v
   · exact (ih₂ v S).trans (by have:=le_max_right (vM q₁) (vM q₂);omega)
   · exact (ih₁ v S).trans (by have:=le_max_left (vM q₁) (vM q₂);omega)
 | goto f=>simp [zi,vM]
 | halt=>simp [zi,vM]
end vM
noncomputable def yh (tm:FinTM2):ℕ:=(@zq tm.Λ tm.ΛFin).sup fun l=>vM (tm.m l)
lemma qbP (tm:FinTM2) (c c':TM2.Cfg tm.Γ tm.Λ tm.σ)
 (h:zd tm.m c=J c') (k:tm.K):
 (c'.stk k).length≤(c.stk k).length+yh tm:=by
 obtain ⟨l,v,S⟩:=c
 cases l with
 | none=>simp [zd] at h
 | some l=>
   simp only [zd,Option.some.injEq] at h;subst h;refine (qau _ _ _ _).trans ?_
   have:vM (tm.m l)≤yh tm:=Finset.le_sup (f:=fun l=>vM (tm.m l)) (@qJ tm.Λ tm.ΛFin l)
   simpa using this
lemma jR (tm:FinTM2) (k:tm.K):
 ∀ (n:ℕ) (a b:TM2.Cfg tm.Γ tm.Λ tm.σ),(flip bind (zd tm.m))^[n] (J a)=J b→
   (b.stk k).length≤(a.stk k).length+yh tm*n:=by
 intro n;induction n with
 | zero=>intro a b hab;have:a=b:=Option.some.inj hab;rw [this];simp
 | succ n ih=>
   intro a b hab;rw [ze] at hab
   cases hfa:zd tm.m a with
   | none=>have e:flip bind (zd tm.m) (J a)=Z:=hfa;rw [e,j9] at hab;exact absurd hab (by simp)
   | some c=>have e:flip bind (zd tm.m) (J a)=J c:=hfa;rw [e] at hab;have h1:=ih c b hab;have h2:=qbP tm a c hfa k;rw [Nat.mul_succ];omega
lemma zH (tm:FinTM2) (s:UV (tm.Γ tm.k₀)):
 initList tm s=
  (⟨J tm.main,tm.initialState,update (fun _=>[]) tm.k₀ s⟩:
    TM2.Cfg tm.Γ tm.Λ tm.σ):=by
 unfold initList;congr 1
 funext k
 by_cases h:k=tm.k₀
 · subst h;simp
 · simp [h]
lemma zG (tm:FinTM2) (s:UV (tm.Γ tm.k₁)):
 haltList tm s=
  (⟨Z,tm.initialState,update (fun _=>[]) tm.k₁ s⟩:
    TM2.Cfg tm.Γ tm.Λ tm.σ):=by
 unfold haltList;congr 1
 funext k
 by_cases h:k=tm.k₁
 · subst h;simp
 · simp [h]
lemma y7 (p:Q5) {x y:ℕ} (h:x≤y):p.eval x≤p.eval y:=by
 induction p using Polynomial.induction_on' with
 | add p q hp hq=>rw [zO,zO];exact add_le_add hp hq
 | monomial d c=>rw [UC,UC];exact ZA _ (Yb h _)
end Lib.qC
end Scope
section Scope
namespace Lib.qC
open Turing
def jQ:Q0→TM2.Stmt (fun _:Unit=>Va) Unit Va
 | []=>.halt
 | a::l=>.push () (fun _=>a) (jQ l)
def vq (l:Q0):Unit→TM2.Stmt (fun _:Unit=>Va) Unit Va:=
 fun _=>.pop () (fun _ o=>o.isSome)
  (.branch (fun s=>s)
    (.load (fun _=>UU) (.goto fun _=>()))
    (jQ l.reverse))
def ku (l:Q0):FinTM2 where
 K:=Unit
 k₀:=()
 k₁:=()
 Γ _:=Va
 Λ:=Unit
 main:=()
 σ:=Va
 initialState:=UU
 m:=vq l
abbrev jB:Type:=TM2.Cfg (fun _:Unit=>Va) Unit Va
lemma kO (S T:Q0):
 update (fun _:Unit=>S) () T=fun _=>T:=by
 funext k
 simp
lemma w1 (l:Q0) (v:Va) (S:Q0):
 zi (jQ l) v (fun _:Unit=>S)=
  (⟨Z,v,fun _=>l.reverse++S⟩:jB):=by
 induction l generalizing S with
 | nil=>rfl
 | cons a l ih=>simp only [jQ,zi];rw [kO,ih];simp
lemma qaj (l:Q0) (x:Va) (a:Q0):
 zd (vq l) (⟨J (),UU,fun _=>x::a⟩:jB)=
  J ⟨J (),UU,fun _=>a⟩:=by
 simp only [zd,vq,zi];rw [kO];simp
lemma qaN (l:Q0):
 zd (vq l) (⟨J (),UU,fun _=>[]⟩:jB)=
  J ⟨Z,UU,fun _=>l⟩:=by
 simp only [zd,vq,zi];rw [kO];simp only [YO,YP,YQ,YR]
 rw [w1];simp
lemma qak (l:Q0) (a:Q0):
 (flip bind (zd (vq l)))^[a.length+1]
   (J (⟨J (),UU,fun _=>a⟩:jB))=
   J ⟨Z,UU,fun _=>l⟩:=by
 induction a with
 | nil=>exact qaN l
 | cons x a ih=>
   rw [qI,ze]
   have e:flip bind (zd (vq l))
    (J (⟨J (),UU,fun _=>x::a⟩:jB))=
    J ⟨J (),UU,fun _=>a⟩:=qaj l x a
   rw [e,ih]
lemma qaO (l:Q0) (a:Q0):
 (flip bind (zd (vq l)))^[a.length+1]
   (J (initList (ku l) a))=J (haltList (ku l) l):=by
 refine (congrArg (fun c=>(flip bind (zd (vq l)))^[a.length+1]
  (J c)) (zH (ku l) a)).trans
  (Eq.trans ?_ (congrArg J (zG (ku l) l)).symm)
 show (flip bind (zd (vq l)))^[a.length+1]
  (J (⟨J (),UU,update (fun _=>[]) () a⟩:jB))=
  J (⟨Z,UU,update (fun _=>[]) () l⟩:jB)
 rw [kO,kO];exact qak l a
lemma yO (l:Q0):
 Nonempty (Turing.TM2ComputableInPolyTime (fun x:Q0=>x)
  (fun x:Q0=>x) (fun _:Q0=>l)):=
 ⟨{
   tm:=ku l
   inputAlphabet:=Zc _
   outputAlphabet:=Zc _
   time:=Polynomial.X+1
   outputsFun:=fun a=>
    { steps:=a.length+1
      evals_in_steps:=by
       have hm:∀ l:Q0,Zd (Zc Va).invFun l=l:=fun l=>by simp
       exact (congrArg (fun x=>(flip bind (zd (vq l)))^[a.length+1]
        (J (initList (ku l) x))) (hm a)).trans
        ((qaO l a).trans
          (congrArg (fun x=>J (haltList (ku l) x)) (hm l).symm))
      steps_le_m:=by simp}}⟩
end Lib.qC
end Scope
section Scope
namespace Lib.qC
open Turing
section update
variable {ι:Type} [DecidableEq ι] {β:ι→Type}
lemma wQ (E:∀ i,β i) {a b c:ι} (hab:a≠b) (hac:a≠c)
 (x x':β a) (y:β b) (z:β c):
 update (update (update (update E a x) b y) c z) a x'=
  update (update (update E a x') b y) c z:=by
 rw [Function.update_comm hac.symm,Function.update_comm hab.symm,ZV]
lemma wR (E:∀ i,β i) {a b c:ι} (hbc:b≠c)
 (x:β a) (y y':β b) (z:β c):
 update (update (update (update E a x) b y) c z) b y'=
  update (update (update E a x) b y') c z:=by
 rw [Function.update_comm hbc.symm,ZV]
end update
variable (M1 M2:FinTM2)
abbrev CK:Type:=UZ (M1.K⊕M2.K)
abbrev CΓ:CK M1 M2→Type
 | none=>M2.Γ M2.k₀
 | some (inl k)=>M1.Γ k
 | some (inr k)=>M2.Γ k
abbrev CΛ:Type:=M1.Λ⊕M2.Λ⊕Va
abbrev Cσ:Type:=M1.σ×M2.σ×UZ (M2.Γ M2.k₀)
variable {M1 M2}
def tr1:TM2.Stmt M1.Γ M1.Λ M1.σ→TM2.Stmt (CΓ M1 M2) (CΛ M1 M2) (Cσ M1 M2)
 | .push k f q=>.push (J (inl k)) (fun s=>f s.1) (tr1 q)
 | .peek k f q=>.peek (J (inl k)) (fun s o=>(f s.1 o,s.2)) (tr1 q)
 | .pop k f q=>.pop (J (inl k)) (fun s o=>(f s.1 o,s.2)) (tr1 q)
 | .load a q=>.load (fun s=>(a s.1,s.2)) (tr1 q)
 | .branch f q₁ q₂=>.branch (fun s=>f s.1) (tr1 q₁) (tr1 q₂)
 | .goto f=>.goto (fun s=>inl (f s.1))
 | .halt=>.goto (fun _=>inr (inr UU))
def tr2:TM2.Stmt M2.Γ M2.Λ M2.σ→TM2.Stmt (CΓ M1 M2) (CΛ M1 M2) (Cσ M1 M2)
 | .push k f q=>.push (J (inr k)) (fun s=>f s.2.1) (tr2 q)
 | .peek k f q=>.peek (J (inr k)) (fun s o=>(s.1,f s.2.1 o,s.2.2)) (tr2 q)
 | .pop k f q=>.pop (J (inr k)) (fun s o=>(s.1,f s.2.1 o,s.2.2)) (tr2 q)
 | .load a q=>.load (fun s=>(s.1,a s.2.1,s.2.2)) (tr2 q)
 | .branch f q₁ q₂=>.branch (fun s=>f s.2.1) (tr2 q₁) (tr2 q₂)
 | .goto f=>.goto (fun s=>inr (inl (f s.2.1)))
 | .halt=>.halt
variable (M1 M2)
def tA (φ:M1.Γ M1.k₁→M2.Γ M2.k₀):
    UZ (M2.Γ M2.k₀)→TM2.Stmt (CΓ M1 M2) (CΛ M1 M2) (Cσ M1 M2)
 | none=>.goto (fun _=>inr (inl M2.main))
 | some d=>
   .pop (J (inl M1.k₁)) (fun s o=>(s.1,s.2.1,o.map φ))
     (.branch (fun s=>s.2.2.isSome)
       (.push Z (fun s=>s.2.2.getD d) (.goto fun _=>inr (inr UU)))
       (.goto fun _=>inr (inr UT)))
def tB:UZ (M2.Γ M2.k₀)→TM2.Stmt (CΓ M1 M2) (CΛ M1 M2) (Cσ M1 M2)
 | none=>.goto (fun _=>inr (inl M2.main))
 | some d=>
   .pop Z (fun s o=>(s.1,s.2.1,o))
     (.branch (fun s=>s.2.2.isSome)
       (.push (J (inr M2.k₀)) (fun s=>s.2.2.getD d)
         (.goto fun _=>inr (inr UT)))
       (.goto fun _=>inr (inl M2.main)))
def yZ (φ:M1.Γ M1.k₁→M2.Γ M2.k₀) (d:UZ (M2.Γ M2.k₀)):
    CΛ M1 M2→TM2.Stmt (CΓ M1 M2) (CΛ M1 M2) (Cσ M1 M2)
 | inl l=>tr1 (M1.m l)
 | inr (inl l)=>tr2 (M2.m l)
 | inr (inr UU)=>tA M1 M2 φ d
 | inr (inr UT)=>tB M1 M2 d
def comp (φ:M1.Γ M1.k₁→M2.Γ M2.k₀) (d:UZ (M2.Γ M2.k₀)):FinTM2:=haveI:=M1.kFin
 haveI:=M2.kFin
 haveI:=M1.ΛFin
 haveI:=M2.ΛFin
 haveI:=M1.σFin
 haveI:=M2.σFin
 haveI:=M2.Γk₀Fin
 { K:=CK M1 M2
   k₀:=J (inl M1.k₀)
   k₁:=J (inr M2.k₁)
   Γ:=CΓ M1 M2
   Λ:=CΛ M1 M2
   main:=inl M1.main
   σ:=Cσ M1 M2
   initialState:=(M1.initialState,M2.initialState,Z)
   Γk₀Fin:=M1.Γk₀Fin
   m:=yZ M1 M2 φ d}
variable {M1 M2}
def ud (S:∀ k,UV (M1.Γ k)):∀ k,UV (CΓ M1 M2 k)
 | none=>[]
 | some (inl k)=>S k
 | some (inr _)=>[]
def ue (S:∀ k,UV (M2.Γ k)):∀ k,UV (CΓ M1 M2 k)
 | none=>[]
 | some (inl _)=>[]
 | some (inr k)=>S k
lemma kA (S:∀ k,UV (M1.Γ k)) (k:M1.K) (x:UV (M1.Γ k)):
 (ud (update S k x):∀ k,UV (CΓ M1 M2 k))=
   update (ud S) (J (inl k)) x:=by
 funext j
 rcases j with _|j|j
 · rw [update_of_ne (by simp)];rfl
 · by_cases h:j=k
   · subst h;rw [update_self];show update S j x j=x;rw [update_self]
   · rw [update_of_ne (by simpa using h)];show update S k x j=S j;rw [update_of_ne h]
 · rw [update_of_ne (by simp)];rfl
lemma kB (S:∀ k,UV (M2.Γ k)) (k:M2.K) (x:UV (M2.Γ k)):
 (ue (update S k x):∀ k,UV (CΓ M1 M2 k))=
   update (ue S) (J (inr k)) x:=by
 funext j
 rcases j with _|j|j
 · rw [update_of_ne (by simp)];rfl
 · rw [update_of_ne (by simp)];rfl
 · by_cases h:j=k
   · subst h;rw [update_self];show update S j x j=x;rw [update_self]
   · rw [update_of_ne (by simpa using h)];show update S k x j=S j;rw [update_of_ne h]
lemma wI:
 (ud (fun _=>[]):∀ k,UV (CΓ M1 M2 k))=fun _=>[]:=by
 funext j;rcases j with _|j|j<;>rfl
lemma wJ:
 (ue (fun _=>[]):∀ k,UV (CΓ M1 M2 k))=fun _=>[]:=by
 funext j;rcases j with _|j|j<;>rfl
def qao (w:M2.σ×UZ (M2.Γ M2.k₀)) (c:TM2.Cfg M1.Γ M1.Λ M1.σ):
    TM2.Cfg (CΓ M1 M2) (CΛ M1 M2) (Cσ M1 M2):=
 ⟨J (c.l.elim (inr (inr UU)) inl),(c.var,w),ud c.stk⟩
def qap (u:M1.σ) (b:UZ (M2.Γ M2.k₀)) (c:TM2.Cfg M2.Γ M2.Λ M2.σ):
    TM2.Cfg (CΓ M1 M2) (CΛ M1 M2) (Cσ M1 M2):=
 ⟨c.l.map (fun l=>inr (inl l)),(u,c.var,b),ue c.stk⟩
lemma qfk (w:M2.σ×UZ (M2.Γ M2.k₀)) (q:TM2.Stmt M1.Γ M1.Λ M1.σ) (v:M1.σ)
 (S:∀ k,UV (M1.Γ k)):
 zi (tr1 q) ((v,w):Cσ M1 M2) (ud S)=qao w (zi q v S):=by
 induction q generalizing v S with
 | push k f q ih=>have:=ih v (update S k (f v::S k));rw [kA] at this;exact this
 | peek k f q ih=>exact ih _ _
 | pop k f q ih=>have:=ih (f v (S k).head?) (update S k (S k).tail);rw [kA] at this;exact this
 | load a q ih=>exact ih _ _
 | branch f q₁ q₂ ih₁ ih₂=>
   simp only [tr1,zi]
   cases f v
   · exact ih₂ v S
   · exact ih₁ v S
 | goto f=>rfl
 | halt=>rfl
lemma qfl (u:M1.σ) (b:UZ (M2.Γ M2.k₀)) (q:TM2.Stmt M2.Γ M2.Λ M2.σ) (v:M2.σ)
 (S:∀ k,UV (M2.Γ k)):
 zi (tr2 q) ((u,v,b):Cσ M1 M2) (ue S)=qap u b (zi q v S):=by
 induction q generalizing v S with
 | push k f q ih=>have:=ih v (update S k (f v::S k));rw [kB] at this;exact this
 | peek k f q ih=>exact ih _ _
 | pop k f q ih=>have:=ih (f v (S k).head?) (update S k (S k).tail);rw [kB] at this;exact this
 | load a q ih=>exact ih _ _
 | branch f q₁ q₂ ih₁ ih₂=>
   simp only [tr2,zi]
   cases f v
   · exact ih₂ v S
   · exact ih₁ v S
 | goto f=>rfl
 | halt=>rfl
variable (φ:M1.Γ M1.k₁→M2.Γ M2.k₀) (d:UZ (M2.Γ M2.k₀))
lemma qfe (w:M2.σ×UZ (M2.Γ M2.k₀)) (c c':TM2.Cfg M1.Γ M1.Λ M1.σ)
 (h:zd M1.m c=J c'):
 zd (yZ M1 M2 φ d) (qao w c)=J (qao w c'):=by
 obtain ⟨l,v,S⟩:=c
 cases l with
 | none=>simp [zd] at h
 | some l=>simp only [zd,Option.some.injEq] at h;subst h;exact congrArg J (qfk w (M1.m l) v S)
lemma qff (u:M1.σ) (b:UZ (M2.Γ M2.k₀)) (c c':TM2.Cfg M2.Γ M2.Λ M2.σ)
 (h:zd M2.m c=J c'):
 zd (yZ M1 M2 φ d) (qap u b c)=J (qap u b c'):=by
 obtain ⟨l,v,S⟩:=c
 cases l with
 | none=>simp [zd] at h
 | some l=>simp only [zd,Option.some.injEq] at h;subst h;exact congrArg J (qfl u b (M2.m l) v S)
def st (l:UV (M1.Γ M1.k₁)) (t u:UV (M2.Γ M2.k₀)):∀ k,UV (CΓ M1 M2 k):=
 update (update (update (fun _=>[])
  (J (inl M1.k₁)) l) Z t) (J (inr M2.k₀)) u
lemma qc6 (l:UV (M1.Γ M1.k₁)) (t u:UV (M2.Γ M2.k₀)):
 (st l t u:∀ k,UV (CΓ M1 M2 k)) (J (inl M1.k₁))=l:=by
 unfold st;rw [update_of_ne (by simp),update_of_ne (by simp),update_self]
lemma qby (l:UV (M1.Γ M1.k₁)) (t u:UV (M2.Γ M2.k₀)):
 (st l t u:∀ k,UV (CΓ M1 M2 k)) Z=t:=by
 unfold st;rw [update_of_ne (by simp),update_self]
lemma qeU (l:UV (M1.Γ M1.k₁)) (t u:UV (M2.Γ M2.k₀)):
 (st l t u:∀ k,UV (CΓ M1 M2 k)) (J (inr M2.k₀))=u:=by
 unfold st;rw [update_self]
lemma qae (l l':UV (M1.Γ M1.k₁)) (t u:UV (M2.Γ M2.k₀)):
 update (st l t u:∀ k,UV (CΓ M1 M2 k)) (J (inl M1.k₁)) l'=st l' t u:=
 wQ _ (by simp) (by simp) _ _ _ _
lemma jS (l:UV (M1.Γ M1.k₁)) (t t' u:UV (M2.Γ M2.k₀)):
 update (st l t u:∀ k,UV (CΓ M1 M2 k)) Z t'=st l t' u:=
 wR _ (by simp) _ _ _ _
lemma qcs (l:UV (M1.Γ M1.k₁)) (t u u':UV (M2.Γ M2.k₀)):
 update (st l t u:∀ k,UV (CΓ M1 M2 k)) (J (inr M2.k₀)) u'=st l t u':=
 ZV _ _ _
lemma qdv (l:UV (M1.Γ M1.k₁)):
 (st l [] []:∀ k,UV (CΓ M1 M2 k))=
   update (fun _=>[]:∀ k,UV (CΓ M1 M2 k)) (J (inl M1.k₁)) l:=by
 unfold st;rw [ZW.mpr,ZW.mpr]
 · rw [update_of_ne (by simp)]
 · rw [update_of_ne (by simp),update_of_ne (by simp)]
lemma qeT (u:UV (M2.Γ M2.k₀)):
 (st [] [] u:∀ k,UV (CΓ M1 M2 k))=
   update (fun _=>[]:∀ k,UV (CΓ M1 M2 k)) (J (inr M2.k₀)) u:=by
 unfold st;congr 1;rw [ZW.mpr,ZW.mpr]
 · rfl
 · rw [update_of_ne (by simp)]
end Lib.qC
end Scope
section Scope
namespace Lib.qC
open Turing
variable {M1 M2:FinTM2} (φ:M1.Γ M1.k₁→M2.Γ M2.k₀)
abbrev kR (M1 M2:FinTM2):Type:=TM2.Cfg (CΓ M1 M2) (CΛ M1 M2) (Cσ M1 M2)
lemma qct (dd:M2.Γ M2.k₀) (v1:M1.σ) (v2:M2.σ) (b:UZ (M2.Γ M2.k₀))
 (x:M1.Γ M1.k₁) (l:UV (M1.Γ M1.k₁)) (t u:UV (M2.Γ M2.k₀)):
 zd (yZ M1 M2 φ (J dd))
  (⟨J (inr (inr UU)),(v1,v2,b),st (x::l) t u⟩:kR M1 M2)=
  J ⟨J (inr (inr UU)),(v1,v2,J (φ x)),st l (φ x::t) u⟩:=by
 simp only [zd,yZ,tA,zi];rw [qc6];simp only [YS,ZN,Option.map_some,YT,Yv,ZX]
 rw [qae,qby,jS]
lemma qc7 (dd:M2.Γ M2.k₀) (v1:M1.σ) (v2:M2.σ) (b:UZ (M2.Γ M2.k₀))
 (t u:UV (M2.Γ M2.k₀)):
 zd (yZ M1 M2 φ (J dd))
  (⟨J (inr (inr UU)),(v1,v2,b),st [] t u⟩:kR M1 M2)=
  J ⟨J (inr (inr UT)),(v1,v2,Z),st [] t u⟩:=by
 simp only [zd,yZ,tA,zi];rw [qc6];simp only [YO,YR,Option.map_none,YP,YQ]
 rw [qae]
lemma qcu (dd:M2.Γ M2.k₀) (v1:M1.σ) (v2:M2.σ) (b:UZ (M2.Γ M2.k₀))
 (x:M2.Γ M2.k₀) (t u:UV (M2.Γ M2.k₀)):
 zd (yZ M1 M2 φ (J dd))
  (⟨J (inr (inr UT)),(v1,v2,b),st [] (x::t) u⟩:kR M1 M2)=
  J ⟨J (inr (inr UT)),(v1,v2,J x),st [] t (x::u)⟩:=by
 simp only [zd,yZ,tB,zi];rw [qby];simp only [YS,ZN,YT,Yv,ZX]
 rw [jS,qeU,qcs]
lemma qc8 (dd:M2.Γ M2.k₀) (v1:M1.σ) (v2:M2.σ) (b:UZ (M2.Γ M2.k₀))
 (u:UV (M2.Γ M2.k₀)):
 zd (yZ M1 M2 φ (J dd))
  (⟨J (inr (inr UT)),(v1,v2,b),st [] [] u⟩:kR M1 M2)=
  J ⟨J (inr (inl M2.main)),(v1,v2,Z),st [] [] u⟩:=by
 simp only [zd,yZ,tB,zi];rw [qby];simp only [YO,YR,YP,YQ]
 rw [jS]
lemma qe7 (dd:M2.Γ M2.k₀) (v1:M1.σ) (v2:M2.σ) (u:UV (M2.Γ M2.k₀)):
 ∀ (l:UV (M1.Γ M1.k₁)) (t:UV (M2.Γ M2.k₀)) (b:UZ (M2.Γ M2.k₀)),
   (flip bind (zd (yZ M1 M2 φ (J dd))))^[l.length+1]
     (J (⟨J (inr (inr UU)),(v1,v2,b),st l t u⟩:kR M1 M2))=
     J ⟨J (inr (inr UT)),(v1,v2,Z),st [] ((l.map φ).reverse++t) u⟩:=by
 intro l;induction l with
 | nil=>intro t b;exact qc7 φ dd v1 v2 b t u
 | cons x l ih=>
   intro t b;rw [qI,ze]
   have e:flip bind (zd (yZ M1 M2 φ (J dd)))
    (J (⟨J (inr (inr UU)),(v1,v2,b),st (x::l) t u⟩:kR M1 M2))=
    J ⟨J (inr (inr UU)),(v1,v2,J (φ x)),st l (φ x::t) u⟩:=
    qct φ dd v1 v2 b x l t u
   rw [e,ih];simp
lemma qe8 (dd:M2.Γ M2.k₀) (v1:M1.σ) (v2:M2.σ):
 ∀ (t u:UV (M2.Γ M2.k₀)) (b:UZ (M2.Γ M2.k₀)),
   (flip bind (zd (yZ M1 M2 φ (J dd))))^[t.length+1]
     (J (⟨J (inr (inr UT)),(v1,v2,b),st [] t u⟩:kR M1 M2))=
     J ⟨J (inr (inl M2.main)),(v1,v2,Z),st [] [] (t.reverse++u)⟩:=by
 intro t;induction t with
 | nil=>intro u b;exact qc8 φ dd v1 v2 b u
 | cons x t ih=>
   intro u b;rw [qI,ze]
   have e:flip bind (zd (yZ M1 M2 φ (J dd)))
    (J (⟨J (inr (inr UT)),(v1,v2,b),st [] (x::t) u⟩:kR M1 M2))=
    J ⟨J (inr (inr UT)),(v1,v2,J x),st [] t (x::u)⟩:=
    qcu φ dd v1 v2 b x t u
   rw [e,ih];simp
lemma qdE (d:UZ (M2.Γ M2.k₀)) (hd:d=Z→IsEmpty (M2.Γ M2.k₀))
 (v1:M1.σ) (v2:M2.σ) (o:UV (M1.Γ M1.k₁)):
 ∃ n,n≤2*o.length+2∧
   (flip bind (zd (yZ M1 M2 φ d)))^[n]
     (J (⟨J (inr (inr UU)),(v1,v2,Z),
       update (fun _=>[]:∀ k,UV (CΓ M1 M2 k)) (J (inl M1.k₁)) o⟩:
       kR M1 M2))=
     J ⟨J (inr (inl M2.main)),(v1,v2,Z),
      update (fun _=>[]:∀ k,UV (CΓ M1 M2 k)) (J (inr M2.k₀))
       (o.map φ)⟩:=by
 cases d with
 | none=>
   have:=hd rfl
   have ho:o=[]:=by
    cases o with
    | nil=>rfl
    | cons x _=>exact (IsEmpty.false (φ x)).elim
   subst ho;refine ⟨1,by omega,?_⟩
   show J _=J _;simp only [yZ,tA,zi,List.map_nil];rw [ZW.mpr rfl,ZW.mpr rfl]
 | some dd=>
   refine ⟨((o.map φ).reverse++[]).length+1+(o.length+1),by simp;omega,?_⟩
   rw [iterate_add_apply,← qdv,qe7,qe8,← qeT];simp
lemma qcM (d:UZ (M2.Γ M2.k₀)) (i:UV (M1.Γ M1.k₀)):
 qao (M2.initialState,Z) (initList M1 i)=initList (comp M1 M2 φ d) i:=by
 rw [zH];refine Eq.trans ?_ (zH (comp M1 M2 φ d) i).symm
 show (⟨_,_,ud _⟩:kR M1 M2)=_;rw [kA,wI];rfl
lemma qcL (w:M2.σ×UZ (M2.Γ M2.k₀)) (o:UV (M1.Γ M1.k₁)):
 qao w (haltList M1 o)=
  (⟨J (inr (inr UU)),(M1.initialState,w),
    update (fun _=>[]:∀ k,UV (CΓ M1 M2 k)) (J (inl M1.k₁)) o⟩:
    kR M1 M2):=by
 rw [zG];show (⟨_,_,ud _⟩:kR M1 M2)=_;rw [kA,wI];rfl
lemma qcO (u:M1.σ) (i:UV (M2.Γ M2.k₀)):
 qap u Z (initList M2 i)=
  (⟨J (inr (inl M2.main)),(u,M2.initialState,Z),
    update (fun _=>[]:∀ k,UV (CΓ M1 M2 k)) (J (inr M2.k₀)) i⟩:
    kR M1 M2):=by
 rw [zH];show (⟨_,_,ue _⟩:kR M1 M2)=_;rw [kB,wJ];rfl
lemma qcN (d:UZ (M2.Γ M2.k₀)) (o:UV (M2.Γ M2.k₁)):
 qap M1.initialState Z (haltList M2 o)=haltList (comp M1 M2 φ d) o:=by
 rw [zG];refine Eq.trans ?_ (zG (comp M1 M2 φ d) o).symm
 show (⟨_,_,ue _⟩:kR M1 M2)=_;rw [kB,wJ];rfl
lemma qa7 (d:UZ (M2.Γ M2.k₀)) (hd:d=Z→IsEmpty (M2.Γ M2.k₀))
 (i:UV (M1.Γ M1.k₀)) (o1:UV (M1.Γ M1.k₁)) (o2:UV (M2.Γ M2.k₁)) (s1 s2:ℕ)
 (h1:(flip bind (zd M1.m))^[s1] (J (initList M1 i))=J (haltList M1 o1))
 (h2:(flip bind (zd M2.m))^[s2] (J (initList M2 (o1.map φ)))=J (haltList M2 o2)):
 ∃ n,n≤ s1+(2*o1.length+2)+s2∧o1.length≤ i.length+yh M1*s1∧
   (flip bind (zd (yZ M1 M2 φ d)))^[n] (J (initList (comp M1 M2 φ d) i))=
     J (haltList (comp M1 M2 φ d) o2):=by
 have p1:=kV (zd M1.m) (zd (yZ M1 M2 φ d))
  (qao (M2.initialState,Z)) (qfe φ d _) s1 _ _ h1
 rw [qcM φ d,qcL] at p1;obtain ⟨nt,hnt,pt⟩:=qdE φ d hd M1.initialState M2.initialState o1
 have p2:=kV (zd M2.m) (zd (yZ M1 M2 φ d))
  (qap M1.initialState Z) (qff φ d _ _) s2 _ _ h2
 rw [qcO,qcN φ d] at p2;refine ⟨s2+(nt+s1),by omega,?_,?_⟩
 · have:=jR M1 M1.k₁ s1 _ _ h1;rw [zG,zH] at this;simp only [update_self] at this;refine this.trans (Nat.add_le_add_right ?_ _)
   by_cases h:M1.k₁=M1.k₀
   · rw [h,update_self]
   · rw [update_of_ne h];simp
 · rw [iterate_add_apply,iterate_add_apply,p1,pt,p2];rfl
lemma qaM {α β γ αΓ βΓ γΓ:Type} (ea:α→UV αΓ) (eb:β→UV βΓ)
 (ec:γ→UV γΓ) (f:α→β) (g:β→γ) (c1:TM2ComputableInPolyTime ea eb f)
 (c2:TM2ComputableInPolyTime eb ec g):
 Nonempty (TM2ComputableInPolyTime ea ec (fun a=>g (f a))):=by
 classical
 let φ:c1.tm.Γ c1.tm.k₁→c2.tm.Γ c2.tm.k₀:=fun x=>c2.inputAlphabet.invFun (c1.outputAlphabet x)
 let d:UZ (c2.tm.Γ c2.tm.k₀):=if h:Nonempty (c2.tm.Γ c2.tm.k₀) then J (Classical.choice h) else Z
 have hd:d=Z→IsEmpty (c2.tm.Γ c2.tm.k₀):=by
  intro h;by_cases hn:Nonempty (c2.tm.Γ c2.tm.k₀)
  · simp [d,hn] at h
  · exact not_nonempty_iff.mp hn
 let T:Q5:=c1.time+(Polynomial.C 2*(Polynomial.X+Polynomial.C (yh c1.tm)*c1.time)+Polynomial.C 2)+c2.time.comp (Polynomial.X+Polynomial.C (yh c1.tm)*c1.time)
 have key:∀ a,∃ n,n≤T.eval (ea a).length∧
  (flip bind (zd (yZ c1.tm c2.tm φ d)))^[n]
    (J (initList (comp c1.tm c2.tm φ d) (Zd c1.inputAlphabet.invFun (ea a))))=
    J (haltList (comp c1.tm c2.tm φ d)
     (Zd c2.outputAlphabet.invFun (ec (g (f a))))):=by
  intro a;have r1:=c1.outputsFun a;have r2:=c2.outputsFun (f a)
  have hφ:(Zd c1.outputAlphabet.invFun (eb (f a))).map φ=
   Zd c2.inputAlphabet.invFun (eb (f a)):=by
   rw [Zl];refine Zm fun y _=>?_
   show c2.inputAlphabet.invFun (c1.outputAlphabet (c1.outputAlphabet.invFun y))=_;exact congrArg _ (c1.outputAlphabet.right_inv y)
  have h2:(flip bind (zd c2.tm.m))^[r2.steps]
   (J (initList c2.tm ((Zd c1.outputAlphabet.invFun (eb (f a))).map φ)))=
   J (haltList c2.tm (Zd c2.outputAlphabet.invFun (ec (g (f a))))):=by
   rw [hφ];exact r2.evals_in_steps
  obtain ⟨n,hn,h1,h0⟩:=qa7 φ d hd _ _ _ r1.steps r2.steps r1.evals_in_steps h2;refine ⟨n,hn.trans ?_,h0⟩
  have b1:=r1.steps_le_m;have b2:=r2.steps_le_m;simp only [zM] at h1
  have hmul:yh c1.tm*r1.steps≤
   yh c1.tm*ZB (ea a).length c1.time:=ZA _ b1
  have b3:ZB (eb (f a)).length c2.time≤
   ZB ((ea a).length+yh c1.tm*ZB (ea a).length c1.time)
    c2.time:=y7 _ (by omega)
  simp only [T,zO,z9,vT,ZO,Uf,zM];omega
 exact ⟨{
  tm:=comp c1.tm c2.tm φ d
  inputAlphabet:=c1.inputAlphabet
  outputAlphabet:=c2.outputAlphabet
  time:=T
  outputsFun:=fun a=>⟨⟨Classical.choose (key a),(Classical.choose_spec (key a)).2⟩,(Classical.choose_spec (key a)).1⟩}⟩
end Lib.qC
end Scope
section Scope
namespace Lib.qC
open Turing
variable {Vc Ve:Type}
abbrev FΓ (Vc Ve:Type):UZ Va→Type
 | some UU=>Vc
 | none=>UZ Vc
 | some UT=>Ve
def yq (φ:Vc→UZ Ve) (d:UZ Ve):Va→TM2.Stmt (FΓ Vc Ve) Va (UZ Vc)
 | false=>
   .pop (J UU) (fun _ o=>o)
     (.branch (fun s=>s.isSome)
       (.push Z (fun s=>s) (.goto fun _=>UU))
       (.goto fun _=>UT))
 | true=>
   .pop Z (fun _ o=>o.join)
     (.branch (fun s=>s.isSome)
       (.branch (fun s=>(s.bind φ).isSome)
         (match d with
           | some dd=>.push (J UT) (fun s=>(s.bind φ).getD dd) (.goto fun _=>UT)
           | none=>.goto fun _=>UT)
         (.goto fun _=>UT))
       .halt)
def fm [Fintype Vc] (φ:Vc→UZ Ve) (d:UZ Ve):FinTM2 where
 K:=UZ Va
 k₀:=J UU
 k₁:=J UT
 Γ:=FΓ Vc Ve
 Λ:=Va
 main:=UU
 σ:=UZ Vc
 initialState:=Z
 Γk₀Fin:=inferInstanceAs (Fintype Vc)
 m:=yq φ d
def vL (l:UV Vc) (t:UV (UZ Vc)) (u:UV Ve):∀ k,UV (FΓ Vc Ve k):=
 update (update (update (fun _=>[])
  (J UU) l) Z t) (J UT) u
lemma qbg (l:UV Vc) (t:UV (UZ Vc)) (u:UV Ve):
 vL l t u (J UU)=l:=by
 unfold vL;rw [update_of_ne (by simp),update_of_ne (by simp),update_self]
lemma wX (l:UV Vc) (t:UV (UZ Vc)) (u:UV Ve):
 vL l t u Z=t:=by
 unfold vL;rw [update_of_ne (by simp),update_self]
lemma qdm (l:UV Vc) (t:UV (UZ Vc)) (u:UV Ve):
 vL l t u (J UT)=u:=by
 unfold vL;rw [update_self]
lemma j8 (l l':UV Vc) (t:UV (UZ Vc)) (u:UV Ve):
 update (vL l t u) (J UU) l'=vL l' t u:=
 wQ _ (by simp) (by simp) _ _ _ _
lemma uX (l:UV Vc) (t t':UV (UZ Vc)) (u:UV Ve):
 update (vL l t u) Z t'=vL l t' u:=
 wR _ (by simp) _ _ _ _
lemma qbh (l:UV Vc) (t:UV (UZ Vc)) (u u':UV Ve):
 update (vL l t u) (J UT) u'=vL l t u':=
 ZV _ _ _
lemma qcf (l:UV Vc):
 (vL l [] []:∀ k,UV (FΓ Vc Ve k))=
   update (fun _=>[]:∀ k,UV (FΓ Vc Ve k)) (J UU) l:=by
 unfold vL;rw [ZW.mpr,ZW.mpr]
 · rw [update_of_ne (by simp)]
 · rw [update_of_ne (by simp),update_of_ne (by simp)]
lemma qdl (u:UV Ve):
 (vL [] [] u:∀ k,UV (FΓ Vc Ve k))=
   update (fun _=>[]:∀ k,UV (FΓ Vc Ve k)) (J UT) u:=by
 unfold vL;congr 1;rw [ZW.mpr,ZW.mpr]
 · rfl
 · rw [update_of_ne (by simp)]
abbrev jh (Vc Ve:Type):Type:=TM2.Cfg (FΓ Vc Ve) Va (UZ Vc)
variable (φ:Vc→UZ Ve) (d:UZ Ve)
lemma qdj (b:UZ Vc) (x:Vc) (l:UV Vc) (t:UV (UZ Vc)) (u:UV Ve):
 zd (yq φ d) (⟨J UU,b,vL (x::l) t u⟩:jh Vc Ve)=
  J ⟨J UU,J x,vL l (J x::t) u⟩:=by
 simp only [zd,yq,zi];rw [qbg];simp only [YS,ZN,YT,Yv]
 rw [j8,wX,uX]
lemma qd0 (b:UZ Vc) (t:UV (UZ Vc)) (u:UV Ve):
 zd (yq φ d) (⟨J UU,b,vL [] t u⟩:jh Vc Ve)=
  J ⟨J UT,Z,vL [] t u⟩:=by
 simp only [zd,yq,zi];rw [qbg];simp only [YO,YR,YP,YQ]
 rw [j8]
lemma qdk (hd:d=Z→∀ x,φ x=Z) (b:UZ Vc) (x:Vc)
 (t:UV (UZ Vc)) (u:UV Ve):
 zd (yq φ d) (⟨J UT,b,vL [] (J x::t) u⟩:jh Vc Ve)=
  J ⟨J UT,J x,vL [] t ((φ x).toList++u)⟩:=by
 simp only [zd,yq,zi];rw [wX];simp only [YS,ZN,Option.join_some,YT,Yv,Option.bind_some]
 rw [uX]
 cases hφ:φ x with
 | none=>simp
 | some y=>
   cases d with
   | none=>rw [hd rfl x] at hφ;exact absurd hφ (by simp)
   | some dd=>simp only [YT,Yv,zi,Ug,YU];rw [qdm,qbh];simp [hφ]
lemma qd1 (b:UZ Vc) (u:UV Ve):
 zd (yq φ d) (⟨J UT,b,vL [] [] u⟩:jh Vc Ve)=
  J ⟨Z,Z,vL [] [] u⟩:=by
 simp only [zd,yq,zi];rw [wX];simp only [YO,YR,Option.join_none,YP,YQ]
 rw [uX]
lemma qd2 (u:UV Ve):
 ∀ (l:UV Vc) (t:UV (UZ Vc)) (b:UZ Vc),
   (flip bind (zd (yq φ d)))^[l.length+1]
     (J (⟨J UU,b,vL l t u⟩:jh Vc Ve))=
     J ⟨J UT,Z,vL [] (l.reverse.map J++t) u⟩:=by
 intro l;induction l with
 | nil=>intro t b;exact qd0 φ d b t u
 | cons x l ih=>
   intro t b;rw [qI,ze]
   have e:flip bind (zd (yq φ d))
    (J (⟨J UU,b,vL (x::l) t u⟩:jh Vc Ve))=
    J ⟨J UU,J x,vL l (J x::t) u⟩:=qdj φ d b x l t u
   rw [e,ih];simp
lemma qd3 (hd:d=Z→∀ x,φ x=Z):
 ∀ (t:UV Vc) (u:UV Ve) (b:UZ Vc),
   (flip bind (zd (yq φ d)))^[t.length+1]
     (J (⟨J UT,b,vL [] (t.map J) u⟩:jh Vc Ve))=
     J ⟨Z,Z,vL [] [] ((t.filterMap φ).reverse++u)⟩:=by
 intro t;induction t with
 | nil=>intro u b;exact qd1 φ d b u
 | cons x t ih=>
   intro u b;rw [qI,ze]
   have e:flip bind (zd (yq φ d))
    (J (⟨J UT,b,vL [] ((x::t).map J) u⟩:jh Vc Ve))=
    J ⟨J UT,J x,vL [] (t.map J) ((φ x).toList++u)⟩:=
    qdk φ d hd b x (t.map J) u
   rw [e,ih]
   cases hφ:φ x<;>simp [hφ]
lemma qeK [Fintype Vc] (hd:d=Z→∀ x,φ x=Z) (l:UV Vc):
 (flip bind (zd (yq φ d)))^[l.length+1+(l.length+1)]
   (J (initList (fm φ d) l))=J (haltList (fm φ d) (l.filterMap φ)):=by
 refine (congrArg (fun c=>(flip bind (zd (yq φ d)))^[l.length+1+(l.length+1)]
  (J c)) (zH (fm φ d) l)).trans
  (Eq.trans ?_ (congrArg J (zG (fm φ d) (l.filterMap φ))).symm)
 show (flip bind (zd (yq φ d)))^[l.length+1+(l.length+1)]
  (J (⟨J UU,Z,update (fun _=>[]) (J UU) l⟩:jh Vc Ve))=
  J (⟨Z,Z,update (fun _=>[]) (J UT) (l.filterMap φ)⟩:jh Vc Ve)
 rw [iterate_add_apply,← qcf,qd2,← qdl];have:=qd3 φ d hd l.reverse [] Z;rw [vJ] at this;simpa [UD] using this
lemma yS {α β αΓ βΓ:Type} [Fintype αΓ] (ea:α→UV αΓ)
 (eb:β→UV βΓ) (f:α→β) (φ:αΓ→UZ βΓ)
 (h:∀ a,eb (f a)=(ea a).filterMap φ):
 Nonempty (TM2ComputableInPolyTime ea eb f):=by
 classical
 let d:UZ βΓ:=if h:Nonempty βΓ then J (Classical.choice h) else Z
 have hd:d=Z→∀ x,φ x=Z:=by
  intro hdn x;by_cases hn:Nonempty βΓ
  · simp [d,hn] at hdn
  · cases hφ:φ x with
    | none=>rfl
    | some y=>exact absurd ⟨y⟩ hn
 exact ⟨{
  tm:=fm φ d
  inputAlphabet:=Zc _
  outputAlphabet:=Zc _
  time:=Polynomial.C 2*Polynomial.X+Polynomial.C 2
  outputsFun:=fun a=>
   { steps:=(ea a).length+1+((ea a).length+1)
     evals_in_steps:=by
      have hm:∀ (γ:Type) (l:UV γ),Zd (Zc γ).invFun l=l:=fun γ l=>by simp
      have:=qeK φ d hd (ea a)
      exact (congrArg (fun l=>(flip bind (zd (yq φ d)))^[(ea a).length+1+
       ((ea a).length+1)] (J (initList (fm φ d) l))) (hm αΓ (ea a))).trans
       (this.trans (congrArg (fun l=>J (haltList (fm φ d) l)) ((h a).symm.trans (hm βΓ (eb (f a))).symm)))
     steps_le_m:=by simp only [zO,z9,vT,ZO];omega}}⟩
end Lib.qC
end Scope
section Scope
namespace Lib.qC
open Turing
inductive TPK:Type
 | inp|t1|t2|t3|out
 deriving DecidableEq
instance:Fintype TPK:=ZP [.inp,.t1,.t2,.t3,.out] (fun x=>by cases x<;>simp)
inductive TPL:Type
 | a|b|c|e
 deriving DecidableEq
instance:Fintype TPL:=ZP [.a,.b,.c,.e] (fun x=>by cases x<;>simp)
variable {Vc Ve:Type}
abbrev TPΓ (Vc Ve:Type):TPK→Type
 | .inp=>Vc
 | .t1=>UZ Vc
 | .t2=>UZ Vc
 | .t3=>UZ Vc
 | .out=>Ve
def uS (φ:Vc→UZ Ve) (d:UZ Ve) (lbl:TPL):
    TM2.Stmt (TPΓ Vc Ve) TPL (UZ Vc):=
 .branch (fun s=>(s.bind φ).isSome)
   (match d with
     | some dd=>.push .out (fun s=>(s.bind φ).getD dd) (.goto fun _=>lbl)
     | none=>.goto fun _=>lbl)
   (.goto fun _=>lbl)
def zC (φ₁ φ₂:Vc→UZ Ve) (d:UZ Ve):
    TPL→TM2.Stmt (TPΓ Vc Ve) TPL (UZ Vc)
 | .a=>
   .pop .inp (fun _ o=>o)
     (.branch (fun s=>s.isSome)
       (.push .t1 (fun s=>s) (.goto fun _=>.a))
       (.goto fun _=>.b))
 | .b=>
   .pop .t1 (fun _ o=>o.join)
     (.branch (fun s=>s.isSome)
       (.push .t2 (fun s=>s) (uS φ₂ d .b))
       (.goto fun _=>.c))
 | .c=>
   .pop .t2 (fun _ o=>o.join)
     (.branch (fun s=>s.isSome)
       (.push .t3 (fun s=>s) (.goto fun _=>.c))
       (.goto fun _=>.e))
 | .e=>
   .pop .t3 (fun _ o=>o.join)
     (.branch (fun s=>s.isSome)
       (uS φ₁ d .e)
       .halt)
def tp [Fintype Vc] (φ₁ φ₂:Vc→UZ Ve) (d:UZ Ve):FinTM2 where
 K:=TPK
 k₀:=.inp
 k₁:=.out
 Γ:=TPΓ Vc Ve
 Λ:=TPL
 main:=.a
 σ:=UZ Vc
 initialState:=Z
 Γk₀Fin:=inferInstanceAs (Fintype Vc)
 m:=zC φ₁ φ₂ d
def st5 (l:UV Vc) (a b c:UV (UZ Vc)) (u:UV Ve):∀ k,UV (TPΓ Vc Ve k)
 | .inp=>l
 | .t1=>a
 | .t2=>b
 | .t3=>c
 | .out=>u
lemma wN (l l':UV Vc) (a b c:UV (UZ Vc)) (u:UV Ve):
 update (st5 l a b c u) .inp l'=st5 l' a b c u:=by
 funext k;cases k<;>simp [st5]
lemma uO (l:UV Vc) (a a' b c:UV (UZ Vc)) (u:UV Ve):
 update (st5 l a b c u) .t1 a'=st5 l a' b c u:=by
 funext k;cases k<;>simp [st5]
lemma uP (l:UV Vc) (a b b' c:UV (UZ Vc)) (u:UV Ve):
 update (st5 l a b c u) .t2 b'=st5 l a b' c u:=by
 funext k;cases k<;>simp [st5]
lemma uQ (l:UV Vc) (a b c c':UV (UZ Vc)) (u:UV Ve):
 update (st5 l a b c u) .t3 c'=st5 l a b c' u:=by
 funext k;cases k<;>simp [st5]
lemma wO (l:UV Vc) (a b c:UV (UZ Vc)) (u u':UV Ve):
 update (st5 l a b c u) .out u'=st5 l a b c u':=by
 funext k;cases k<;>simp [st5]
lemma qc5 (l:UV Vc):
 (st5 l [] [] [] []:∀ k,UV (TPΓ Vc Ve k))=
   update (fun _=>[]:∀ k,UV (TPΓ Vc Ve k)) .inp l:=by
 funext k;cases k<;>simp [st5]
lemma qed (u:UV Ve):
 (st5 [] [] [] [] u:∀ k,UV (TPΓ Vc Ve k))=
   update (fun _=>[]:∀ k,UV (TPΓ Vc Ve k)) .out u:=by
 funext k;cases k<;>simp [st5]
abbrev v9 (Vc Ve:Type):Type:=TM2.Cfg (TPΓ Vc Ve) TPL (UZ Vc)
variable (φ₁ φ₂:Vc→UZ Ve) (d:UZ Ve)
lemma qdx (s:UZ Vc) (x:Vc) (l:UV Vc) (a b c:UV (UZ Vc))
 (u:UV Ve):
 zd (zC φ₁ φ₂ d) (⟨J .a,s,st5 (x::l) a b c u⟩:v9 Vc Ve)=
  J ⟨J .a,J x,st5 l (J x::a) b c u⟩:=by
 simp [zd,zC,zi,st5,wN,uO]
lemma qee (s:UZ Vc) (a b c:UV (UZ Vc)) (u:UV Ve):
 zd (zC φ₁ φ₂ d) (⟨J .a,s,st5 [] a b c u⟩:v9 Vc Ve)=
  J ⟨J .b,Z,st5 [] a b c u⟩:=by
 simp [zd,zC,zi,st5,wN]
lemma qdy (hd:d=Z→∀ x,φ₂ x=Z) (s:UZ Vc) (x:Vc)
 (a b c:UV (UZ Vc)) (u:UV Ve):
 zd (zC φ₁ φ₂ d) (⟨J .b,s,st5 [] (J x::a) b c u⟩:v9 Vc Ve)=
  J ⟨J .b,J x,st5 [] a (J x::b) c ((φ₂ x).toList++u)⟩:=by
 cases hφ:φ₂ x with
 | none=>
   cases d<;>
    simp [zd,zC,uS,zi,st5,uO,uP,hφ]
 | some y=>
   cases d with
   | none=>rw [hd rfl x] at hφ;exact absurd hφ (by simp)
   | some dd=>simp [zd,zC,uS,zi,st5,uO,uP,wO,hφ]
lemma qef (s:UZ Vc) (b c:UV (UZ Vc)) (u:UV Ve):
 zd (zC φ₁ φ₂ d) (⟨J .b,s,st5 [] [] b c u⟩:v9 Vc Ve)=
  J ⟨J .c,Z,st5 [] [] b c u⟩:=by
 simp [zd,zC,zi,st5,uO]
lemma qdz (s:UZ Vc) (x:Vc) (b c:UV (UZ Vc)) (u:UV Ve):
 zd (zC φ₁ φ₂ d) (⟨J .c,s,st5 [] [] (J x::b) c u⟩:v9 Vc Ve)=
  J ⟨J .c,J x,st5 [] [] b (J x::c) u⟩:=by
 simp [zd,zC,zi,st5,uP,uQ]
lemma qeg (s:UZ Vc) (c:UV (UZ Vc)) (u:UV Ve):
 zd (zC φ₁ φ₂ d) (⟨J .c,s,st5 [] [] [] c u⟩:v9 Vc Ve)=
  J ⟨J .e,Z,st5 [] [] [] c u⟩:=by
 simp [zd,zC,zi,st5,uP]
lemma qdA (hd:d=Z→∀ x,φ₁ x=Z) (s:UZ Vc) (x:Vc)
 (c:UV (UZ Vc)) (u:UV Ve):
 zd (zC φ₁ φ₂ d) (⟨J .e,s,st5 [] [] [] (J x::c) u⟩:v9 Vc Ve)=
  J ⟨J .e,J x,st5 [] [] [] c ((φ₁ x).toList++u)⟩:=by
 cases hφ:φ₁ x with
 | none=>
   cases d<;>
    simp [zd,zC,uS,zi,st5,uQ,hφ]
 | some y=>
   cases d with
   | none=>rw [hd rfl x] at hφ;exact absurd hφ (by simp)
   | some dd=>simp [zd,zC,uS,zi,st5,uQ,wO,hφ]
lemma qeh (s:UZ Vc) (u:UV Ve):
 zd (zC φ₁ φ₂ d) (⟨J .e,s,st5 [] [] [] [] u⟩:v9 Vc Ve)=
  J ⟨Z,Z,st5 [] [] [] [] u⟩:=by
 simp [zd,zC,zi,st5,uQ]
lemma qei (b c:UV (UZ Vc)) (u:UV Ve):
 ∀ (l:UV Vc) (a:UV (UZ Vc)) (s:UZ Vc),
   (flip bind (zd (zC φ₁ φ₂ d)))^[l.length+1]
     (J (⟨J .a,s,st5 l a b c u⟩:v9 Vc Ve))=
     J ⟨J .b,Z,st5 [] (l.reverse.map J++a) b c u⟩:=by
 intro l;induction l with
 | nil=>intro a s;exact qee φ₁ φ₂ d s a b c u
 | cons x l ih=>
   intro a s;rw [qI,ze]
   have e:flip bind (zd (zC φ₁ φ₂ d))
    (J (⟨J .a,s,st5 (x::l) a b c u⟩:v9 Vc Ve))=
    J ⟨J .a,J x,st5 l (J x::a) b c u⟩:=qdx φ₁ φ₂ d s x l a b c u
   rw [e,ih];simp
lemma qej (hd:d=Z→∀ x,φ₂ x=Z) (c:UV (UZ Vc)):
 ∀ (t:UV Vc) (b:UV (UZ Vc)) (u:UV Ve) (s:UZ Vc),
   (flip bind (zd (zC φ₁ φ₂ d)))^[t.length+1]
     (J (⟨J .b,s,st5 [] (t.map J) b c u⟩:v9 Vc Ve))=
     J ⟨J .c,Z,
      st5 [] [] (t.reverse.map J++b) c ((t.filterMap φ₂).reverse++u)⟩:=by
 intro t;induction t with
 | nil=>intro b u s;exact qef φ₁ φ₂ d s b c u
 | cons x t ih=>
   intro b u s;rw [qI,ze]
   have e:flip bind (zd (zC φ₁ φ₂ d))
    (J (⟨J .b,s,st5 [] ((x::t).map J) b c u⟩:v9 Vc Ve))=
    J ⟨J .b,J x,st5 [] (t.map J) (J x::b) c ((φ₂ x).toList++u)⟩:=
    qdy φ₁ φ₂ d hd s x (t.map J) b c u
   rw [e,ih]
   cases hφ:φ₂ x<;>simp [hφ]
lemma qek (u:UV Ve):
 ∀ (t:UV Vc) (c:UV (UZ Vc)) (s:UZ Vc),
   (flip bind (zd (zC φ₁ φ₂ d)))^[t.length+1]
     (J (⟨J .c,s,st5 [] [] (t.map J) c u⟩:v9 Vc Ve))=
     J ⟨J .e,Z,st5 [] [] [] (t.reverse.map J++c) u⟩:=by
 intro t;induction t with
 | nil=>intro c s;exact qeg φ₁ φ₂ d s c u
 | cons x t ih=>
   intro c s;rw [qI,ze]
   have e:flip bind (zd (zC φ₁ φ₂ d))
    (J (⟨J .c,s,st5 [] [] ((x::t).map J) c u⟩:v9 Vc Ve))=
    J ⟨J .c,J x,st5 [] [] (t.map J) (J x::c) u⟩:=
    qdz φ₁ φ₂ d s x (t.map J) c u
   rw [e,ih];simp
lemma qel (hd:d=Z→∀ x,φ₁ x=Z):
 ∀ (t:UV Vc) (u:UV Ve) (s:UZ Vc),
   (flip bind (zd (zC φ₁ φ₂ d)))^[t.length+1]
     (J (⟨J .e,s,st5 [] [] [] (t.map J) u⟩:v9 Vc Ve))=
     J ⟨Z,Z,st5 [] [] [] [] ((t.filterMap φ₁).reverse++u)⟩:=by
 intro t;induction t with
 | nil=>intro u s;exact qeh φ₁ φ₂ d s u
 | cons x t ih=>
   intro u s;rw [qI,ze]
   have e:flip bind (zd (zC φ₁ φ₂ d))
    (J (⟨J .e,s,st5 [] [] [] ((x::t).map J) u⟩:v9 Vc Ve))=
    J ⟨J .e,J x,st5 [] [] [] (t.map J) ((φ₁ x).toList++u)⟩:=
    qdA φ₁ φ₂ d hd s x (t.map J) u
   rw [e,ih]
   cases hφ:φ₁ x<;>simp [hφ]
lemma qeV [Fintype Vc] (hd₁:d=Z→∀ x,φ₁ x=Z)
 (hd₂:d=Z→∀ x,φ₂ x=Z) (l:UV Vc):
 (flip bind (zd (zC φ₁ φ₂ d)))^[l.length+1+(l.length+1)+(l.length+1)+(l.length+1)]
   (J (initList (tp φ₁ φ₂ d) l))=
   J (haltList (tp φ₁ φ₂ d) (l.filterMap φ₁++l.filterMap φ₂)):=by
 refine (congrArg (fun c=>(flip bind (zd (zC φ₁ φ₂ d)))^[l.length+1+
  (l.length+1)+(l.length+1)+(l.length+1)]
  (J c)) (zH (tp φ₁ φ₂ d) l)).trans
  (Eq.trans ?_ (congrArg J (zG (tp φ₁ φ₂ d) (l.filterMap φ₁++l.filterMap φ₂))).symm)
 show (flip bind (zd (zC φ₁ φ₂ d)))^[l.length+1+(l.length+1)+(l.length+1)+(l.length+1)]
  (J (⟨J .a,Z,update (fun _=>[]) .inp l⟩:v9 Vc Ve))=
  J (⟨Z,Z,update (fun _=>[]) .out
   (l.filterMap φ₁++l.filterMap φ₂)⟩:v9 Vc Ve)
 have hA:(flip bind (zd (zC φ₁ φ₂ d)))^[l.length+1]
  (J (⟨J .a,Z,st5 l [] [] [] []⟩:v9 Vc Ve))=
  J ⟨J .b,Z,st5 [] (l.reverse.map J) [] [] []⟩:=by
  simpa using qei φ₁ φ₂ d [] [] [] l [] Z
 have hB:(flip bind (zd (zC φ₁ φ₂ d)))^[l.length+1]
  (J (⟨J .b,Z,st5 [] (l.reverse.map J) [] [] []⟩:v9 Vc Ve))=
  J ⟨J .c,Z,st5 [] [] (l.map J) [] (l.filterMap φ₂)⟩:=by
  have:=qej φ₁ φ₂ d hd₂ [] l.reverse [] [] Z;rw [vJ] at this;simpa [UD] using this
 have hC:(flip bind (zd (zC φ₁ φ₂ d)))^[l.length+1]
  (J (⟨J .c,Z,st5 [] [] (l.map J) [] (l.filterMap φ₂)⟩:v9 Vc Ve))=
  J ⟨J .e,Z,st5 [] [] [] (l.reverse.map J) (l.filterMap φ₂)⟩:=by
  simpa using qek φ₁ φ₂ d (l.filterMap φ₂) l [] Z
 have hE:(flip bind (zd (zC φ₁ φ₂ d)))^[l.length+1]
  (J (⟨J .e,Z,st5 [] [] [] (l.reverse.map J) (l.filterMap φ₂)⟩:v9 Vc Ve))=
  J ⟨Z,Z,st5 [] [] [] [] (l.filterMap φ₁++l.filterMap φ₂)⟩:=by
  have:=qel φ₁ φ₂ d hd₁ l.reverse (l.filterMap φ₂) Z;rw [vJ] at this;simpa [UD] using this
 rw [iterate_add_apply,iterate_add_apply,iterate_add_apply,← qc5,hA,hB,hC,hE,qed]
lemma kg {α β αΓ βΓ:Type} [Fintype αΓ] (ea:α→UV αΓ)
 (eb:β→UV βΓ) (f:α→β) (φ₁ φ₂:αΓ→UZ βΓ)
 (h:∀ a,eb (f a)=(ea a).filterMap φ₁++(ea a).filterMap φ₂):
 Nonempty (Turing.TM2ComputableInPolyTime ea eb f):=by
 classical
 let d:UZ βΓ:=if h:Nonempty βΓ then J (Classical.choice h) else Z
 have hd:∀ φ:αΓ→UZ βΓ,d=Z→∀ x,φ x=Z:=by
  intro φ hdn x;by_cases hn:Nonempty βΓ
  · simp [d,hn] at hdn
  · cases hφ:φ x with
    | none=>rfl
    | some y=>exact absurd ⟨y⟩ hn
 exact ⟨{
  tm:=tp φ₁ φ₂ d
  inputAlphabet:=Zc _
  outputAlphabet:=Zc _
  time:=Polynomial.C 4*Polynomial.X+Polynomial.C 4
  outputsFun:=fun a=>
   { steps:=(ea a).length+1+((ea a).length+1)+((ea a).length+1)+
      ((ea a).length+1)
     evals_in_steps:=by
      have hm:∀ (γ:Type) (l:UV γ),Zd (Zc γ).invFun l=l:=fun γ l=>by simp
      have:=qeV φ₁ φ₂ d (hd φ₁) (hd φ₂) (ea a)
      exact (congrArg (fun l=>(flip bind (zd (zC φ₁ φ₂ d)))^[(ea a).length+1+
       ((ea a).length+1)+((ea a).length+1)+((ea a).length+1)]
       (J (initList (tp φ₁ φ₂ d) l))) (hm αΓ (ea a))).trans
       (this.trans (congrArg (fun l=>J (haltList (tp φ₁ φ₂ d) l))
         ((h a).symm.trans (hm βΓ (eb (f a))).symm)))
     steps_le_m:=by simp only [zO,z9,vT,ZO];omega}}⟩
end Lib.qC
end Scope
section Scope
namespace Lib.qC
open Turing
inductive FX
 | I|W|T|O
 deriving DecidableEq
instance:Fintype FX:=ZP [FX.I,FX.W,FX.T,FX.O] (fun x=>by cases x<;>simp)
inductive FL
 | l1|l2|l3|l4|l5
 deriving DecidableEq
instance:Fintype FL:=ZP [FL.l1,FL.l2,FL.l3,FL.l4,FL.l5] (fun x=>by cases x<;>simp)
variable (M:FinTM2)
abbrev ji:M.K⊕FX→Type
 | inl k=>M.Γ k
 | inr FX.I=>Va⊕Va
 | inr FX.W=>Va
 | inr FX.T=>Va
 | inr FX.O=>Va⊕Va
abbrev qa2:Type:=M.Λ⊕FL
abbrev qa3:Type:=M.σ×UZ (Va⊕Va)
def bit:UZ (Va⊕Va)→Va
 | none=>UU
 | some (inl b)=>b
 | some (inr b)=>b
def wv:UZ (Va⊕Va)→Va
 | some (inl _)=>UT
 | _=>UU
variable {M}
def trF:TM2.Stmt M.Γ M.Λ M.σ→TM2.Stmt (ji M) (qa2 M) (qa3 M)
 | .push k f q=>.push (inl k) (fun s=>f s.1) (trF q)
 | .peek k f q=>.peek (inl k) (fun s o=>(f s.1 o,s.2)) (trF q)
 | .pop k f q=>.pop (inl k) (fun s o=>(f s.1 o,s.2)) (trF q)
 | .load a q=>.load (fun s=>(a s.1,s.2)) (trF q)
 | .branch f q₁ q₂=>.branch (fun s=>f s.1) (trF q₁) (trF q₂)
 | .goto f=>.goto (fun s=>inl (f s.1))
 | .halt=>.goto (fun _=>inr FL.l3)
variable (M)
def qB (e₀:Va→M.Γ M.k₀) (e₁:M.Γ M.k₁→Va):
    qa2 M→TM2.Stmt (ji M) (qa2 M) (qa3 M)
 | inl l=>trF (M.m l)
 | inr FL.l1=>
   .pop (inr FX.I) (fun s o=>(s.1,o))
     (.branch (fun s=>s.2.isSome)
       (.branch (fun s=>wv s.2)
         (.push (inr FX.T) (fun s=>bit s.2) (.goto fun _=>inr FL.l1))
         (.push (inr FX.W) (fun s=>bit s.2) (.goto fun _=>inr FL.l1)))
       (.goto fun _=>inr FL.l2))
 | inr FL.l2=>
   .pop (inr FX.T) (fun s o=>(s.1,o.map inl))
     (.branch (fun s=>s.2.isSome)
       (.push (inl M.k₀) (fun s=>e₀ (bit s.2)) (.goto fun _=>inr FL.l2))
       (.goto fun _=>inl M.main))
 | inr FL.l3=>
   .pop (inr FX.W) (fun s o=>(s.1,o.map inl))
     (.branch (fun s=>s.2.isSome)
       (.push (inr FX.O) (fun s=>inr (bit s.2)) (.goto fun _=>inr FL.l3))
       (.goto fun _=>inr FL.l4))
 | inr FL.l4=>
   .pop (inl M.k₁) (fun s o=>(s.1,o.map fun y=>inl (e₁ y)))
     (.branch (fun s=>s.2.isSome)
       (.push (inr FX.T) (fun s=>bit s.2) (.goto fun _=>inr FL.l4))
       (.goto fun _=>inr FL.l5))
 | inr FL.l5=>
   .pop (inr FX.T) (fun s o=>(s.1,o.map inl))
     (.branch (fun s=>s.2.isSome)
       (.push (inr FX.O) (fun s=>inl (bit s.2)) (.goto fun _=>inr FL.l5))
       .halt)
def kv (e₀:Va→M.Γ M.k₀) (e₁:M.Γ M.k₁→Va):FinTM2:=haveI:=M.kFin
 haveI:=M.ΛFin
 haveI:=M.σFin
 { K:=M.K⊕FX
   k₀:=inr FX.I
   k₁:=inr FX.O
   Γ:=ji M
   Λ:=qa2 M
   main:=inr FL.l1
   σ:=qa3 M
   initialState:=(M.initialState,Z)
   Γk₀Fin:=inferInstanceAs (Fintype (Va⊕Va))
   m:=qB M e₀ e₁}
variable {M}
def qW (S:∀ k,UV (M.Γ k)) (i:UV (Va⊕Va)) (w t:Q0)
    (o:UV (Va⊕Va)):∀ k,UV (ji M k)
 | inl k=>S k
 | inr FX.I=>i
 | inr FX.W=>w
 | inr FX.T=>t
 | inr FX.O=>o
section qW
variable (S:∀ k,UV (M.Γ k)) (i:UV (Va⊕Va)) (w t:Q0)
 (o:UV (Va⊕Va))
lemma k7 (k:M.K) (x:UV (M.Γ k)):
 update (qW S i w t o) (inl k) x=qW (update S k x) i w t o:=by
 funext j
 rcases j with j|j
 · by_cases h:j=k
   · subst h;rw [update_self];show x=update S j x j;rw [update_self]
   · rw [update_of_ne (by simpa using h)];show S j=update S k x j;rw [update_of_ne h]
 · rw [update_of_ne (by simp)];cases j<;>rfl
lemma uF (i':UV (Va⊕Va)):
 update (qW S i w t o) (inr FX.I) i'=qW S i' w t o:=by
 funext j
 rcases j with j|(_|_|_|_)
 · rw [update_of_ne (by simp)];rfl
 · rw [update_self];rfl
 · rw [update_of_ne (by simp)];rfl
 · rw [update_of_ne (by simp)];rfl
 · rw [update_of_ne (by simp)];rfl
lemma jM (w':Q0):
 update (qW S i w t o) (inr FX.W) w'=qW S i w' t o:=by
 funext j
 rcases j with j|(_|_|_|_)
 · rw [update_of_ne (by simp)];rfl
 · rw [update_of_ne (by simp)];rfl
 · rw [update_self];rfl
 · rw [update_of_ne (by simp)];rfl
 · rw [update_of_ne (by simp)];rfl
lemma kC (t':Q0):
 update (qW S i w t o) (inr FX.T) t'=qW S i w t' o:=by
 funext j
 rcases j with j|(_|_|_|_)
 · rw [update_of_ne (by simp)];rfl
 · rw [update_of_ne (by simp)];rfl
 · rw [update_of_ne (by simp)];rfl
 · rw [update_self];rfl
 · rw [update_of_ne (by simp)];rfl
lemma jL (o':UV (Va⊕Va)):
 update (qW S i w t o) (inr FX.O) o'=qW S i w t o':=by
 funext j
 rcases j with j|(_|_|_|_)
 · rw [update_of_ne (by simp)];rfl
 · rw [update_of_ne (by simp)];rfl
 · rw [update_of_ne (by simp)];rfl
 · rw [update_of_ne (by simp)];rfl
 · rw [update_self];rfl
end qW
abbrev va (M:FinTM2):Type:=TM2.Cfg (ji M) (qa2 M) (qa3 M)
def wW (b:UZ (Va⊕Va)) (i:UV (Va⊕Va)) (w t:Q0)
    (o:UV (Va⊕Va)) (c:TM2.Cfg M.Γ M.Λ M.σ):va M:=
 ⟨J (c.l.elim (inr FL.l3) inl),(c.var,b),qW c.stk i w t o⟩
lemma qfm (b:UZ (Va⊕Va)) (i:UV (Va⊕Va)) (w t:Q0)
 (o:UV (Va⊕Va)) (q:TM2.Stmt M.Γ M.Λ M.σ) (v:M.σ) (S:∀ k,UV (M.Γ k)):
 zi (trF q) ((v,b):qa3 M) (qW S i w t o)=
  wW b i w t o (zi q v S):=by
 induction q generalizing v S with
 | push k f q ih=>have:=ih v (update S k (f v::S k));rw [← k7] at this;exact this
 | peek k f q ih=>exact ih _ _
 | pop k f q ih=>have:=ih (f v (S k).head?) (update S k (S k).tail);rw [← k7] at this;exact this
 | load a q ih=>exact ih _ _
 | branch f q₁ q₂ ih₁ ih₂=>
   simp only [trF,zi]
   cases f v
   · exact ih₂ v S
   · exact ih₁ v S
 | goto f=>rfl
 | halt=>rfl
lemma qfg (e₀:Va→M.Γ M.k₀) (e₁:M.Γ M.k₁→Va) (b:UZ (Va⊕Va))
 (i:UV (Va⊕Va)) (w t:Q0) (o:UV (Va⊕Va))
 (c c':TM2.Cfg M.Γ M.Λ M.σ) (h:zd M.m c=J c'):
 zd (qB M e₀ e₁) (wW b i w t o c)=J (wW b i w t o c'):=by
 obtain ⟨l,v,S⟩:=c
 cases l with
 | none=>simp [zd] at h
 | some l=>simp only [zd,Option.some.injEq] at h;subst h;exact congrArg J (qfm b i w t o (M.m l) v S)
end Lib.qC
end Scope
section Scope
namespace Lib.qC
open Turing
lemma zy {σ:Type} (f:σ→UZ σ) {a b:ℕ} {x y z:σ}
 (h₁:(flip bind f)^[a] (J x)=J y) (h₂:(flip bind f)^[b] (J y)=J z):
 (flip bind f)^[b+a] (J x)=J z:=by
 rw [iterate_add_apply,h₁,h₂]
variable {M:FinTM2} (e₀:Va→M.Γ M.k₀) (e₁:M.Γ M.k₁→Va)
section qW
variable (S:∀ k,UV (M.Γ k)) (i:UV (Va⊕Va)) (w t:Q0)
 (o:UV (Va⊕Va))
@[simp] theorem qfw (k:M.K):qW S i w t o (inl k)=S k:=rfl
@[simp] theorem qfv:qW S i w t o (inr FX.I)=i:=rfl
@[simp] theorem qfz:qW S i w t o (inr FX.W)=w:=rfl
@[simp] theorem qfy:qW S i w t o (inr FX.T)=t:=rfl
@[simp] theorem qfx:qW S i w t o (inr FX.O)=o:=rfl
end qW
variable (v:M.σ) (S:∀ k,UV (M.Γ k)) (w:Q0) (o:UV (Va⊕Va))
lemma qeD (b:UZ (Va⊕Va)) (a:Va) (i:UV (Va⊕Va)) (t:Q0):
 zd (qB M e₀ e₁)
  (⟨J (inr FL.l1),(v,b),qW S (inl a::i) w t o⟩:va M)=
  J ⟨J (inr FL.l1),(v,J (inl a)),qW S i w (a::t) o⟩:=by
 simp [zd,qB,zi,uF,kC,wv,bit]
lemma qeE (b:UZ (Va⊕Va)) (a:Va) (i:UV (Va⊕Va)) (t:Q0):
 zd (qB M e₀ e₁)
  (⟨J (inr FL.l1),(v,b),qW S (inr a::i) w t o⟩:va M)=
  J ⟨J (inr FL.l1),(v,J (inr a)),qW S i (a::w) t o⟩:=by
 simp [zd,qB,zi,uF,jM,wv,bit]
lemma qeF (b:UZ (Va⊕Va)) (t:Q0):
 zd (qB M e₀ e₁)
  (⟨J (inr FL.l1),(v,b),qW S [] w t o⟩:va M)=
  J ⟨J (inr FL.l2),(v,Z),qW S [] w t o⟩:=by
 simp [zd,qB,zi,uF]
lemma qe2:∀ (i:UV (Va⊕Va)) (w t:Q0) (b:UZ (Va⊕Va)),
 (flip bind (zd (qB M e₀ e₁)))^[i.length+1]
   (J (⟨J (inr FL.l1),(v,b),qW S i w t o⟩:va M))=
   J ⟨J (inr FL.l2),(v,Z),qW S [] ((i.filterMap yv).reverse++w)
    ((i.filterMap yw).reverse++t) o⟩:=by
 intro i;induction i with
 | nil=>intro w t b;exact qeF e₀ e₁ v S w o b t
 | cons x i ih=>
   intro w t b;rw [qI,ze]
   cases x with
   | inl a=>
     have e:flip bind (zd (qB M e₀ e₁))
      (J (⟨J (inr FL.l1),(v,b),qW S (inl a::i) w t o⟩:va M))=
      J ⟨J (inr FL.l1),(v,J (inl a)),qW S i w (a::t) o⟩:=
      qeD e₀ e₁ v S w o b a i t
     rw [e,ih];simp [ZY]
   | inr a=>
     have e:flip bind (zd (qB M e₀ e₁))
      (J (⟨J (inr FL.l1),(v,b),qW S (inr a::i) w t o⟩:va M))=
      J ⟨J (inr FL.l1),(v,J (inr a)),qW S i (a::w) t o⟩:=
      qeE e₀ e₁ v S w o b a i t
     rw [e,ih];simp [ZY]
lemma qdW (b:UZ (Va⊕Va)) (a:Va) (t:Q0):
 zd (qB M e₀ e₁)
  (⟨J (inr FL.l2),(v,b),qW S [] w (a::t) o⟩:va M)=
  J ⟨J (inr FL.l2),(v,J (inl a)),
   qW (update S M.k₀ (e₀ a::S M.k₀)) [] w t o⟩:=by
 simp [zd,qB,zi,kC,k7,bit]
lemma qeG (b:UZ (Va⊕Va)):
 zd (qB M e₀ e₁)
  (⟨J (inr FL.l2),(v,b),qW S [] w [] o⟩:va M)=
  J ⟨J (inl M.main),(v,Z),qW S [] w [] o⟩:=by
 simp [zd,qB,zi,kC]
lemma qe3:∀ (t:Q0) (S:∀ k,UV (M.Γ k)) (b:UZ (Va⊕Va)),
 (flip bind (zd (qB M e₀ e₁)))^[t.length+1]
   (J (⟨J (inr FL.l2),(v,b),qW S [] w t o⟩:va M))=
   J ⟨J (inl M.main),(v,Z),
    qW (update S M.k₀ (t.reverse.map e₀++S M.k₀)) [] w [] o⟩:=by
 intro t;induction t with
 | nil=>
   intro S b;have:update S M.k₀ (([]:Q0).reverse.map e₀++S M.k₀)=S:=by simp
   rw [this];exact qeG e₀ e₁ v S w o b
 | cons a t ih=>
   intro S b;rw [qI,ze]
   have e:flip bind (zd (qB M e₀ e₁))
    (J (⟨J (inr FL.l2),(v,b),qW S [] w (a::t) o⟩:va M))=
    J ⟨J (inr FL.l2),(v,J (inl a)),qW (update S M.k₀ (e₀ a::S M.k₀)) [] w t o⟩:=qdW e₀ e₁ v S w o b a t
   rw [e,ih];simp
lemma qdX (b:UZ (Va⊕Va)) (a:Va) (w:Q0):
 zd (qB M e₀ e₁)
  (⟨J (inr FL.l3),(v,b),qW S [] (a::w) [] o⟩:va M)=
  J ⟨J (inr FL.l3),(v,J (inl a)),qW S [] w [] (inr a::o)⟩:=by
 simp [zd,qB,zi,jM,jL,bit]
lemma qeH (b:UZ (Va⊕Va)):
 zd (qB M e₀ e₁)
  (⟨J (inr FL.l3),(v,b),qW S [] [] [] o⟩:va M)=
  J ⟨J (inr FL.l4),(v,Z),qW S [] [] [] o⟩:=by
 simp [zd,qB,zi,jM]
lemma qe4:∀ (w:Q0) (o:UV (Va⊕Va)) (b:UZ (Va⊕Va)),
 (flip bind (zd (qB M e₀ e₁)))^[w.length+1]
   (J (⟨J (inr FL.l3),(v,b),qW S [] w [] o⟩:va M))=
   J ⟨J (inr FL.l4),(v,Z),qW S [] [] [] (w.reverse.map inr++o)⟩:=by
 intro w;induction w with
 | nil=>intro o b;exact qeH e₀ e₁ v S o b
 | cons a w ih=>
   intro o b;rw [qI,ze]
   have e:flip bind (zd (qB M e₀ e₁))
    (J (⟨J (inr FL.l3),(v,b),qW S [] (a::w) [] o⟩:va M))=
    J ⟨J (inr FL.l3),(v,J (inl a)),qW S [] w [] (inr a::o)⟩:=
    qdX e₀ e₁ v S o b a w
   rw [e,ih];simp
lemma qdY (b:UZ (Va⊕Va)) (y:M.Γ M.k₁) (m:UV (M.Γ M.k₁)) (t:Q0):
 zd (qB M e₀ e₁)
  (⟨J (inr FL.l4),(v,b),qW (update S M.k₁ (y::m)) [] [] t o⟩:va M)=
  J ⟨J (inr FL.l4),(v,J (inl (e₁ y))),
   qW (update S M.k₁ m) [] [] (e₁ y::t) o⟩:=by
 simp [zd,qB,zi,kC,k7,bit]
lemma qeI (b:UZ (Va⊕Va)) (t:Q0):
 zd (qB M e₀ e₁)
  (⟨J (inr FL.l4),(v,b),qW (update S M.k₁ []) [] [] t o⟩:va M)=
  J ⟨J (inr FL.l5),(v,Z),qW (update S M.k₁ []) [] [] t o⟩:=by
 simp [zd,qB,zi,k7]
lemma qe5:∀ (m:UV (M.Γ M.k₁)) (t:Q0) (b:UZ (Va⊕Va)),
 (flip bind (zd (qB M e₀ e₁)))^[m.length+1]
   (J (⟨J (inr FL.l4),(v,b),qW (update S M.k₁ m) [] [] t o⟩:va M))=
   J ⟨J (inr FL.l5),(v,Z),
    qW (update S M.k₁ []) [] [] (m.reverse.map e₁++t) o⟩:=by
 intro m;induction m with
 | nil=>intro t b;exact qeI e₀ e₁ v S o b t
 | cons y m ih=>
   intro t b;rw [qI,ze]
   have e:flip bind (zd (qB M e₀ e₁))
    (J (⟨J (inr FL.l4),(v,b),qW (update S M.k₁ (y::m)) [] [] t o⟩:va M))=
    J ⟨J (inr FL.l4),(v,J (inl (e₁ y))),qW (update S M.k₁ m) [] [] (e₁ y::t) o⟩:=qdY e₀ e₁ v S o b y m t
   rw [e,ih];simp
lemma qdZ (b:UZ (Va⊕Va)) (a:Va) (t:Q0):
 zd (qB M e₀ e₁)
  (⟨J (inr FL.l5),(v,b),qW S [] [] (a::t) o⟩:va M)=
  J ⟨J (inr FL.l5),(v,J (inl a)),qW S [] [] t (inl a::o)⟩:=by
 simp [zd,qB,zi,kC,jL,bit]
lemma qeJ (b:UZ (Va⊕Va)):
 zd (qB M e₀ e₁)
  (⟨J (inr FL.l5),(v,b),qW S [] [] [] o⟩:va M)=
  J ⟨Z,(v,Z),qW S [] [] [] o⟩:=by
 simp [zd,qB,zi,kC]
lemma qe6:∀ (t:Q0) (o:UV (Va⊕Va)) (b:UZ (Va⊕Va)),
 (flip bind (zd (qB M e₀ e₁)))^[t.length+1]
   (J (⟨J (inr FL.l5),(v,b),qW S [] [] t o⟩:va M))=
   J ⟨Z,(v,Z),qW S [] [] [] (t.reverse.map inl++o)⟩:=by
 intro t;induction t with
 | nil=>intro o b;exact qeJ e₀ e₁ v S o b
 | cons a t ih=>
   intro o b;rw [qI,ze]
   have e:flip bind (zd (qB M e₀ e₁))
    (J (⟨J (inr FL.l5),(v,b),qW S [] [] (a::t) o⟩:va M))=
    J ⟨J (inr FL.l5),(v,J (inl a)),qW S [] [] t (inl a::o)⟩:=
    qdZ e₀ e₁ v S o b a t
   rw [e,ih];simp
end Lib.qC
end Scope
section Scope
namespace Lib.qC
open Turing PEqualNP.Library
variable {M:FinTM2} (e₀:Va→M.Γ M.k₀) (e₁:M.Γ M.k₁→Va)
lemma qbi:(qW (fun _=>[]) [] [] [] []:∀ k,UV (ji M k))=fun _=>[]:=by funext j;rcases j with j|(_|_|_|_)<;>rfl
lemma qcg (i:UV (Va⊕Va)):
 (qW (fun _=>[]) i [] [] []:∀ k,UV (ji M k))=
   update (fun _=>[]:∀ k,UV (ji M k)) (inr FX.I) i:=
 (uF (fun _=>[]) [] [] [] [] i).symm.trans (by rw [qbi])
lemma qch (o:UV (Va⊕Va)):
 (qW (fun _=>[]) [] [] [] o:∀ k,UV (ji M k))=
   update (fun _=>[]:∀ k,UV (ji M k)) (inr FX.O) o:=
 (jL (fun _=>[]) [] [] [] [] o).symm.trans (by rw [qbi])
lemma qcQ (b:UZ (Va⊕Va)) (i:UV (Va⊕Va)) (w t:Q0)
 (o:UV (Va⊕Va)) (l:UV (M.Γ M.k₀)):
 wW b i w t o (initList M l)=
  (⟨J (inl M.main),(M.initialState,b),
    qW (update (fun _=>[]) M.k₀ l) i w t o⟩:va M):=by
 rw [zH];rfl
lemma qcP (b:UZ (Va⊕Va)) (i:UV (Va⊕Va)) (w t:Q0)
 (o:UV (Va⊕Va)) (m:UV (M.Γ M.k₁)):
 wW b i w t o (haltList M m)=
  (⟨J (inr FL.l3),(M.initialState,b),
    qW (update (fun _=>[]) M.k₁ m) i w t o⟩:va M):=by
 rw [zG];rfl
lemma k5 {γ δ:Type} (l:UV γ):
 l.filterMap (fun _=>(Z:UZ δ))=[]:=by
 induction l with
 | nil=>rfl
 | cons a l ih=>simp
lemma k4 (x w:Q0):
 (encodePair (x,w)).filterMap yw=x:=by
 have h1:(yw ∘ (inl:Va→Va⊕Va):Va→UZ Va)=J:=rfl;have h2:(yw ∘ (inr:Va→Va⊕Va):Va→UZ Va)=fun _=>Z:=rfl
 simp only [encodePair,ZZ,List.filterMap_map,h1,h2,List.filterMap_some,k5,qX]
lemma kS (x w:Q0):
 (encodePair (x,w)).filterMap yv=w:=by
 have h1:(yv ∘ (inl:Va→Va⊕Va):Va→UZ Va)=fun _=>Z:=rfl
 have h2:(yv ∘ (inr:Va→Va⊕Va):Va→UZ Va)=J:=rfl;simp only [encodePair,ZZ,List.filterMap_map,h1,h2,List.filterMap_some,k5,Yw]
lemma v3 (x w:Q0):
 (encodePair (x,w)).length=x.length+w.length:=by
 simp [encodePair]
lemma qcR (x w0:Q0) (m:UV (M.Γ M.k₁)) (s:ℕ)
 (h:(flip bind (zd M.m))^[s] (J (initList M (x.map e₀)))=J (haltList M m)):
 ∃ n,n≤ s+2*x.length+2*w0.length+2*m.length+5∧
   (flip bind (zd (qB M e₀ e₁)))^[n]
     (J (initList (kv M e₀ e₁) (encodePair (x,w0))))=
     J (haltList (kv M e₀ e₁) (encodePair (m.map e₁,w0))):=by
 have q1:(flip bind (zd (qB M e₀ e₁)))^[(encodePair (x,w0)).length+1]
  (J (initList (kv M e₀ e₁) (encodePair (x,w0))))=
  J (⟨J (inr FL.l2),(M.initialState,Z),
   qW (fun _=>[]) [] w0.reverse x.reverse []⟩:va M):=by
  have:=qe2 e₀ e₁ M.initialState (fun _=>[]) [] (encodePair (x,w0)) [] [] Z;rw [k4,kS,qX,qX,qcg] at this
  exact (congrArg (fun c=>(flip bind (zd (qB M e₀ e₁)))^[
   (encodePair (x,w0)).length+1] (J c))
   (zH (kv M e₀ e₁) (encodePair (x,w0)))).trans this
 have q2:(flip bind (zd (qB M e₀ e₁)))^[x.reverse.length+1]
  (J (⟨J (inr FL.l2),(M.initialState,Z),
    qW (fun _=>[]) [] w0.reverse x.reverse []⟩:va M))=
  J (wW Z [] w0.reverse [] [] (initList M (x.map e₀))):=by
  have:=qe3 e₀ e₁ M.initialState w0.reverse [] x.reverse (fun _=>[]) Z;rw [qcQ];simpa using this
 have q3:=kV (zd M.m) (zd (qB M e₀ e₁))
  (wW Z [] w0.reverse [] []) (qfg e₀ e₁ Z [] w0.reverse [] []) s _ _ h
 rw [qcP] at q3
 have q4:(flip bind (zd (qB M e₀ e₁)))^[w0.reverse.length+1]
  (J (⟨J (inr FL.l3),(M.initialState,Z),
    qW (update (fun _=>[]) M.k₁ m) [] w0.reverse [] []⟩:va M))=
  J (⟨J (inr FL.l4),(M.initialState,Z),
   qW (update (fun _=>[]) M.k₁ m) [] [] [] (w0.map inr)⟩:va M):=by
  have:=qe4 e₀ e₁ M.initialState (update (fun _=>[]) M.k₁ m) w0.reverse [] Z;simpa using this
 have q5:(flip bind (zd (qB M e₀ e₁)))^[m.length+1]
  (J (⟨J (inr FL.l4),(M.initialState,Z),
    qW (update (fun _=>[]) M.k₁ m) [] [] [] (w0.map inr)⟩:va M))=
  J (⟨J (inr FL.l5),(M.initialState,Z),
   qW (fun _=>[]) [] [] (m.reverse.map e₁) (w0.map inr)⟩:va M):=by
  have:=qe5 e₀ e₁ M.initialState (fun _=>[]) (w0.map inr) m [] Z;simpa using this
 have q6:(flip bind (zd (qB M e₀ e₁)))^[(m.reverse.map e₁).length+1]
  (J (⟨J (inr FL.l5),(M.initialState,Z),
    qW (fun _=>[]) [] [] (m.reverse.map e₁) (w0.map inr)⟩:va M))=
  J (haltList (kv M e₀ e₁) (encodePair (m.map e₁,w0))):=by
  have:=qe6 e₀ e₁ M.initialState (fun _=>[]) (m.reverse.map e₁) (w0.map inr) Z;rw [qch] at this;refine this.trans (Eq.trans ?_ (congrArg J (zG (kv M e₀ e₁) (encodePair (m.map e₁,w0)))).symm)
  simp [encodePair];rfl
 refine ⟨_,?_,zy _ (zy _ (zy _ (zy _ (zy _ q1 q2) q3) q4) q5) q6⟩
 simp only [v3,vJ,zM];omega
lemma qaq (f:Q0→Q0)
 (c:TM2ComputableInPolyTime (fun x:Q0=>x) (fun x:Q0=>x) f):
 Nonempty (TM2ComputableInPolyTime encodePair encodePair
  (fun p:Q0×Q0=>(f p.1,p.2))):=by
 let e₀:Va→c.tm.Γ c.tm.k₀:=c.inputAlphabet.invFun;let e₁:c.tm.Γ c.tm.k₁→Va:=c.outputAlphabet
 let T:Q5:=c.time+Polynomial.C 2*(Polynomial.X+Polynomial.C (yh c.tm)*c.time)+Polynomial.C 2*Polynomial.X+Polynomial.C 5
 have key:∀ p:Q0×Q0,∃ n,n≤T.eval (encodePair p).length∧
  (flip bind (zd (qB c.tm e₀ e₁)))^[n]
    (J (initList (kv c.tm e₀ e₁) (encodePair p)))=
    J (haltList (kv c.tm e₀ e₁) (encodePair (f p.1,p.2))):=by
  rintro ⟨x,w⟩
  have hs:∃ s,s≤ZB x.length c.time∧
   (flip bind (zd c.tm.m))^[s] (J (initList c.tm (x.map e₀)))=J (haltList c.tm (Zd c.outputAlphabet.invFun (f x))):=
   ⟨(c.outputsFun x).steps,(c.outputsFun x).steps_le_m,(c.outputsFun x).evals_in_steps⟩
  obtain ⟨s,b1,h⟩:=hs;obtain ⟨n,hn,h0⟩:=qcR e₀ e₁ x w _ s h
  have hm:(Zd c.outputAlphabet.invFun (f x)).map e₁=f x:=by
   rw [Zl]
   conv_rhs=>rw [← yy (f x)]
   exact Zm fun y _=>c.outputAlphabet.right_inv y
  rw [hm] at h0;refine ⟨n,hn.trans ?_,h0⟩
  have h':=h;rw [zG,zH] at h';have h1:=jR c.tm c.tm.k₁ s _ _ h';simp only [update_self,zM] at h1
  have hin:((update (fun _=>[]:∀ k,UV (c.tm.Γ k)) c.tm.k₀ (x.map e₀))
   c.tm.k₁).length≤x.length:=by
   by_cases hk:c.tm.k₁=c.tm.k₀
   · rw [hk,update_self,zM]
   · rw [update_of_ne hk];simp
  have b2:ZB x.length c.time≤ZB (x.length+w.length) c.time:=y7 _ (by omega)
  have hmul:yh c.tm*s≤
   yh c.tm*ZB (x.length+w.length) c.time:=
   ZA _ (b1.trans b2)
  simp only [T,zO,z9,vT,ZO,v3,zM];omega
 exact ⟨{
  tm:=kv c.tm e₀ e₁
  inputAlphabet:=Zc _
  outputAlphabet:=Zc _
  time:=T
  outputsFun:=fun p=>
   { steps:=Classical.choose (key p)
     evals_in_steps:=by
      have hm:∀ (γ:Type) (l:UV γ),Zd (Zc γ).invFun l=l:=fun γ l=>by simp
      exact (congrArg (fun l=>(flip bind (zd (qB c.tm e₀ e₁)))^[
       Classical.choose (key p)] (J (initList (kv c.tm e₀ e₁) l)))
       (hm _ (encodePair p))).trans ((Classical.choose_spec (key p)).2.trans
       (congrArg (fun l=>J (haltList (kv c.tm e₀ e₁) l))
         (hm _ (encodePair (f p.1,p.2))).symm))
     steps_le_m:=(Classical.choose_spec (key p)).1}}⟩
end Lib.qC
end Scope
section Scope
namespace Lib.qC.jE
open Turing
inductive IX
 | I|C|T|O
 deriving DecidableEq
instance:Fintype IX:=ZP [IX.I,IX.C,IX.T,IX.O] (fun x=>by cases x<;>simp)
inductive IL
 | l1|l2|l3|l4|l5|l6
 deriving DecidableEq
instance:Fintype IL:=ZP [IL.l1,IL.l2,IL.l3,IL.l4,IL.l5,IL.l6] (fun x=>by cases x<;>simp)
variable (M:FinTM2)
abbrev ItΓ:M.K⊕IX→Type
 | inl k=>M.Γ k
 | inr IX.I=>Va⊕Va
 | inr IX.C=>Va
 | inr IX.T=>Va
 | inr IX.O=>Va
abbrev ItΛ:Type:=M.Λ⊕IL
abbrev Itσ:Type:=M.σ×UZ (Va⊕Va)
variable {M}
def trI:TM2.Stmt M.Γ M.Λ M.σ→TM2.Stmt (ItΓ M) (ItΛ M) (Itσ M)
 | .push k f q=>.push (inl k) (fun s=>f s.1) (trI q)
 | .peek k f q=>.peek (inl k) (fun s o=>(f s.1 o,s.2)) (trI q)
 | .pop k f q=>.pop (inl k) (fun s o=>(f s.1 o,s.2)) (trI q)
 | .load a q=>.load (fun s=>(a s.1,s.2)) (trI q)
 | .branch f q₁ q₂=>.branch (fun s=>f s.1) (trI q₁) (trI q₂)
 | .goto f=>.goto (fun s=>inl (f s.1))
 | .halt=>.goto (fun _=>inr IL.l4)
variable (M)
def qt (e₀:Va→M.Γ M.k₀) (d₀:M.Γ M.k₀→Va) (e₁:M.Γ M.k₁→Va):
    ItΛ M→TM2.Stmt (ItΓ M) (ItΛ M) (Itσ M)
 | inl l=>trI (M.m l)
 | inr IL.l1=>
   .pop (inr IX.I) (fun s o=>(s.1,o))
     (.branch (fun s=>s.2.isSome)
       (.branch (fun s=>wv s.2)
         (.push (inr IX.T) (fun s=>bit s.2) (.goto fun _=>inr IL.l1))
         (.push (inr IX.C) (fun s=>bit s.2) (.goto fun _=>inr IL.l1)))
       (.goto fun _=>inr IL.l2))
 | inr IL.l2=>
   .pop (inr IX.T) (fun s o=>(s.1,o.map inl))
     (.branch (fun s=>s.2.isSome)
       (.push (inl M.k₀) (fun s=>e₀ (bit s.2)) (.goto fun _=>inr IL.l2))
       (.goto fun _=>inr IL.l3))
 | inr IL.l3=>
   .pop (inr IX.C) (fun s o=>(s.1,o.map inl))
     (.branch (fun s=>s.2.isSome)
       (.goto fun _=>inl M.main)
       (.goto fun _=>inr IL.l5))
 | inr IL.l4=>
   .pop (inl M.k₁) (fun s o=>(s.1,o.map fun y=>inl (e₁ y)))
     (.branch (fun s=>s.2.isSome)
       (.push (inr IX.T) (fun s=>bit s.2) (.goto fun _=>inr IL.l4))
       (.goto fun _=>inr IL.l2))
 | inr IL.l5=>
   .pop (inl M.k₀) (fun s o=>(s.1,o.map fun y=>inl (d₀ y)))
     (.branch (fun s=>s.2.isSome)
       (.push (inr IX.T) (fun s=>bit s.2) (.goto fun _=>inr IL.l5))
       (.goto fun _=>inr IL.l6))
 | inr IL.l6=>
   .pop (inr IX.T) (fun s o=>(s.1,o.map inl))
     (.branch (fun s=>s.2.isSome)
       (.push (inr IX.O) (fun s=>bit s.2) (.goto fun _=>inr IL.l6))
       .halt)
def ya (e₀:Va→M.Γ M.k₀) (d₀:M.Γ M.k₀→Va) (e₁:M.Γ M.k₁→Va):FinTM2:=haveI:=M.kFin
 haveI:=M.ΛFin
 haveI:=M.σFin
 { K:=M.K⊕IX
   k₀:=inr IX.I
   k₁:=inr IX.O
   Γ:=ItΓ M
   Λ:=ItΛ M
   main:=inr IL.l1
   σ:=Itσ M
   initialState:=(M.initialState,Z)
   Γk₀Fin:=inferInstanceAs (Fintype (Va⊕Va))
   m:=qt M e₀ d₀ e₁}
variable {M}
def qP (S:∀ k,UV (M.Γ k)) (i:UV (Va⊕Va)) (cn t o:Q0):
    ∀ k,UV (ItΓ M k)
 | inl k=>S k
 | inr IX.I=>i
 | inr IX.C=>cn
 | inr IX.T=>t
 | inr IX.O=>o
section qP
variable (S:∀ k,UV (M.Γ k)) (i:UV (Va⊕Va)) (cn t o:Q0)
@[simp] theorem qfC (k:M.K):qP S i cn t o (inl k)=S k:=rfl
@[simp] theorem qfB:qP S i cn t o (inr IX.I)=i:=rfl
@[simp] theorem qfA:qP S i cn t o (inr IX.C)=cn:=rfl
@[simp] theorem qfE:qP S i cn t o (inr IX.T)=t:=rfl
@[simp] theorem qfD:qP S i cn t o (inr IX.O)=o:=rfl
lemma kb (k:M.K) (x:UV (M.Γ k)):
 update (qP S i cn t o) (inl k) x=qP (update S k x) i cn t o:=by
 funext j
 rcases j with j|j
 · by_cases h:j=k
   · subst h;rw [update_self];show x=update S j x j;rw [update_self]
   · rw [update_of_ne (by simpa using h)];show S j=update S k x j;rw [update_of_ne h]
 · rw [update_of_ne (by simp)];cases j<;>rfl
lemma uH (i':UV (Va⊕Va)):
 update (qP S i cn t o) (inr IX.I) i'=qP S i' cn t o:=by
 funext j
 rcases j with j|(_|_|_|_)
 · rw [update_of_ne (by simp)];rfl
 · rw [update_self];rfl
 · rw [update_of_ne (by simp)];rfl
 · rw [update_of_ne (by simp)];rfl
 · rw [update_of_ne (by simp)];rfl
lemma jN (cn':Q0):
 update (qP S i cn t o) (inr IX.C) cn'=qP S i cn' t o:=by
 funext j
 rcases j with j|(_|_|_|_)
 · rw [update_of_ne (by simp)];rfl
 · rw [update_of_ne (by simp)];rfl
 · rw [update_self];rfl
 · rw [update_of_ne (by simp)];rfl
 · rw [update_of_ne (by simp)];rfl
lemma kc (t':Q0):
 update (qP S i cn t o) (inr IX.T) t'=qP S i cn t' o:=by
 funext j
 rcases j with j|(_|_|_|_)
 · rw [update_of_ne (by simp)];rfl
 · rw [update_of_ne (by simp)];rfl
 · rw [update_of_ne (by simp)];rfl
 · rw [update_self];rfl
 · rw [update_of_ne (by simp)];rfl
lemma w9 (o':Q0):
 update (qP S i cn t o) (inr IX.O) o'=qP S i cn t o':=by
 funext j
 rcases j with j|(_|_|_|_)
 · rw [update_of_ne (by simp)];rfl
 · rw [update_of_ne (by simp)];rfl
 · rw [update_of_ne (by simp)];rfl
 · rw [update_of_ne (by simp)];rfl
 · rw [update_self];rfl
end qP
abbrev vt (M:FinTM2):Type:=TM2.Cfg (ItΓ M) (ItΛ M) (Itσ M)
def jI (b:UZ (Va⊕Va)) (i:UV (Va⊕Va)) (cn t o:Q0)
    (c:TM2.Cfg M.Γ M.Λ M.σ):vt M:=
 ⟨J (c.l.elim (inr IL.l4) inl),(c.var,b),qP c.stk i cn t o⟩
lemma qfn (b:UZ (Va⊕Va)) (i:UV (Va⊕Va)) (cn t o:Q0)
 (q:TM2.Stmt M.Γ M.Λ M.σ) (v:M.σ) (S:∀ k,UV (M.Γ k)):
 zi (trI q) ((v,b):Itσ M) (qP S i cn t o)=
  jI b i cn t o (zi q v S):=by
 induction q generalizing v S with
 | push k f q ih=>have:=ih v (update S k (f v::S k));rw [← kb] at this;exact this
 | peek k f q ih=>exact ih _ _
 | pop k f q ih=>have:=ih (f v (S k).head?) (update S k (S k).tail);rw [← kb] at this;exact this
 | load a q ih=>exact ih _ _
 | branch f q₁ q₂ ih₁ ih₂=>
   simp only [trI,zi]
   cases f v
   · exact ih₂ v S
   · exact ih₁ v S
 | goto f=>rfl
 | halt=>rfl
lemma qdI (e₀:Va→M.Γ M.k₀) (d₀:M.Γ M.k₀→Va) (e₁:M.Γ M.k₁→Va)
 (b:UZ (Va⊕Va)) (i:UV (Va⊕Va)) (cn t o:Q0)
 (c c':TM2.Cfg M.Γ M.Λ M.σ) (h:zd M.m c=J c'):
 zd (qt M e₀ d₀ e₁) (jI b i cn t o c)=J (jI b i cn t o c'):=by
 obtain ⟨l,v,S⟩:=c
 cases l with
 | none=>simp [zd] at h
 | some l=>simp only [zd,Option.some.injEq] at h;subst h;exact congrArg J (qfn b i cn t o (M.m l) v S)
lemma qaD (b:UZ (Va⊕Va)) (i:UV (Va⊕Va)) (cn t o:Q0)
 (l:UV (M.Γ M.k₀)):
 jI b i cn t o (initList M l)=
  (⟨J (inl M.main),(M.initialState,b),
    qP (update (fun _=>[]) M.k₀ l) i cn t o⟩:vt M):=by
 rw [zH];rfl
lemma qaC (b:UZ (Va⊕Va)) (i:UV (Va⊕Va)) (cn t o:Q0)
 (m:UV (M.Γ M.k₁)):
 jI b i cn t o (haltList M m)=
  (⟨J (inr IL.l4),(M.initialState,b),
    qP (update (fun _=>[]) M.k₁ m) i cn t o⟩:vt M):=by
 rw [zG];rfl
lemma qbk:(qP (fun _=>[]) [] [] [] []:∀ k,UV (ItΓ M k))=fun _=>[]:=by funext j;rcases j with j|(_|_|_|_)<;>rfl
lemma w7 (i:UV (Va⊕Va)):
 (qP (fun _=>[]) i [] [] []:∀ k,UV (ItΓ M k))=
   update (fun _=>[]:∀ k,UV (ItΓ M k)) (inr IX.I) i:=
 (uH (fun _=>[]) [] [] [] [] i).symm.trans (by rw [qbk])
lemma w8 (o:Q0):
 (qP (fun _=>[]) [] [] [] o:∀ k,UV (ItΓ M k))=
   update (fun _=>[]:∀ k,UV (ItΓ M k)) (inr IX.O) o:=
 (w9 (fun _=>[]) [] [] [] [] o).symm.trans (by rw [qbk])
end Lib.qC.jE
end Scope
section Scope
namespace Lib.qC.jE
open Turing PEqualNP.Library
variable {M:FinTM2} (e₀:Va→M.Γ M.k₀) (d₀:M.Γ M.k₀→Va) (e₁:M.Γ M.k₁→Va)
variable (v:M.σ) (S:∀ k,UV (M.Γ k))
lemma qeL (b:UZ (Va⊕Va)) (a:Va) (i:UV (Va⊕Va))
 (cn t o:Q0):
 zd (qt M e₀ d₀ e₁)
  (⟨J (inr IL.l1),(v,b),qP S (inl a::i) cn t o⟩:vt M)=
  J ⟨J (inr IL.l1),(v,J (inl a)),qP S i cn (a::t) o⟩:=by
 simp [zd,qt,zi,uH,kc,wv,bit]
lemma qeM (b:UZ (Va⊕Va)) (a:Va) (i:UV (Va⊕Va))
 (cn t o:Q0):
 zd (qt M e₀ d₀ e₁)
  (⟨J (inr IL.l1),(v,b),qP S (inr a::i) cn t o⟩:vt M)=
  J ⟨J (inr IL.l1),(v,J (inr a)),qP S i (a::cn) t o⟩:=by
 simp [zd,qt,zi,uH,jN,wv,bit]
lemma qeN (b:UZ (Va⊕Va)) (cn t o:Q0):
 zd (qt M e₀ d₀ e₁)
  (⟨J (inr IL.l1),(v,b),qP S [] cn t o⟩:vt M)=
  J ⟨J (inr IL.l2),(v,Z),qP S [] cn t o⟩:=by
 simp [zd,qt,zi,uH]
lemma qcT (o:Q0):
 ∀ (i:UV (Va⊕Va)) (cn t:Q0) (b:UZ (Va⊕Va)),
 ((flip bind (zd (qt M e₀ d₀ e₁))))^[i.length+1]
    (J (⟨J (inr IL.l1),(v,b),qP S i cn t o⟩:vt M))=
   J ⟨J (inr IL.l2),(v,Z),qP S [] ((i.filterMap yv).reverse++cn)
    ((i.filterMap yw).reverse++t) o⟩:=by
 intro i;induction i with
 | nil=>intro cn t b;exact qeN e₀ d₀ e₁ v S b cn t o
 | cons x i ih=>
   intro cn t b;rw [qI,ze]
   cases x with
   | inl a=>
     have e:(flip bind (zd (qt M e₀ d₀ e₁)))
      (J (⟨J (inr IL.l1),(v,b),qP S (inl a::i) cn t o⟩:vt M))=
      J ⟨J (inr IL.l1),(v,J (inl a)),qP S i cn (a::t) o⟩:=
      qeL e₀ d₀ e₁ v S b a i cn t o
     rw [e,ih];simp [ZY]
   | inr a=>
     have e:(flip bind (zd (qt M e₀ d₀ e₁)))
      (J (⟨J (inr IL.l1),(v,b),qP S (inr a::i) cn t o⟩:vt M))=
      J ⟨J (inr IL.l1),(v,J (inr a)),qP S i (a::cn) t o⟩:=
      qeM e₀ d₀ e₁ v S b a i cn t o
     rw [e,ih];simp [ZY]
lemma qd6 (b:UZ (Va⊕Va)) (a:Va) (i:UV (Va⊕Va))
 (cn t o:Q0):
 zd (qt M e₀ d₀ e₁)
  (⟨J (inr IL.l2),(v,b),qP S i cn (a::t) o⟩:vt M)=
  J ⟨J (inr IL.l2),(v,J (inl a)),
   qP (update S M.k₀ (e₀ a::S M.k₀)) i cn t o⟩:=by
 simp [zd,qt,zi,kc,kb,bit]
lemma qeO (b:UZ (Va⊕Va)) (i:UV (Va⊕Va)) (cn o:Q0):
 zd (qt M e₀ d₀ e₁)
  (⟨J (inr IL.l2),(v,b),qP S i cn [] o⟩:vt M)=
  J ⟨J (inr IL.l3),(v,Z),qP S i cn [] o⟩:=by
 simp [zd,qt,zi,kc]
lemma w6 (i:UV (Va⊕Va)) (cn o:Q0):
 ∀ (t:Q0) (S:∀ k,UV (M.Γ k)) (b:UZ (Va⊕Va)),
 ((flip bind (zd (qt M e₀ d₀ e₁))))^[t.length+1]
    (J (⟨J (inr IL.l2),(v,b),qP S i cn t o⟩:vt M))=
   J ⟨J (inr IL.l3),(v,Z),
    qP (update S M.k₀ (t.reverse.map e₀++S M.k₀)) i cn [] o⟩:=by
 intro t;induction t with
 | nil=>
   intro S b;have:update S M.k₀ (([]:Q0).reverse.map e₀++S M.k₀)=S:=by simp
   rw [this];exact qeO e₀ d₀ e₁ v S b i cn o
 | cons a t ih=>
   intro S b;rw [qI,ze]
   have e:(flip bind (zd (qt M e₀ d₀ e₁)))
    (J (⟨J (inr IL.l2),(v,b),qP S i cn (a::t) o⟩:vt M))=
    J ⟨J (inr IL.l2),(v,J (inl a)),qP (update S M.k₀ (e₀ a::S M.k₀)) i cn t o⟩:=
    qd6 e₀ d₀ e₁ v S b a i cn t o
   rw [e,ih];simp
lemma qb7 (b:UZ (Va⊕Va)) (a:Va) (i:UV (Va⊕Va))
 (cn t o:Q0):
 zd (qt M e₀ d₀ e₁)
  (⟨J (inr IL.l3),(v,b),qP S i (a::cn) t o⟩:vt M)=
  J ⟨J (inl M.main),(v,J (inl a)),qP S i cn t o⟩:=by
 simp [zd,qt,zi,jN]
lemma qcS (b:UZ (Va⊕Va)) (i:UV (Va⊕Va)) (t o:Q0):
 zd (qt M e₀ d₀ e₁)
  (⟨J (inr IL.l3),(v,b),qP S i [] t o⟩:vt M)=
  J ⟨J (inr IL.l5),(v,Z),qP S i [] t o⟩:=by
 simp [zd,qt,zi,jN]
lemma qd7 (b:UZ (Va⊕Va)) (y:M.Γ M.k₁) (m:UV (M.Γ M.k₁))
 (i:UV (Va⊕Va)) (cn t o:Q0):
 zd (qt M e₀ d₀ e₁)
  (⟨J (inr IL.l4),(v,b),qP (update S M.k₁ (y::m)) i cn t o⟩:vt M)=
  J ⟨J (inr IL.l4),(v,J (inl (e₁ y))),
   qP (update S M.k₁ m) i cn (e₁ y::t) o⟩:=by
 simp [zd,qt,zi,kc,kb,bit]
lemma qeP (b:UZ (Va⊕Va)) (i:UV (Va⊕Va)) (cn t o:Q0):
 zd (qt M e₀ d₀ e₁)
  (⟨J (inr IL.l4),(v,b),qP (update S M.k₁ []) i cn t o⟩:vt M)=
  J ⟨J (inr IL.l2),(v,Z),qP (update S M.k₁ []) i cn t o⟩:=by
 simp [zd,qt,zi,kb]
lemma qcU (i:UV (Va⊕Va)) (cn o:Q0):
 ∀ (m:UV (M.Γ M.k₁)) (t:Q0) (b:UZ (Va⊕Va)),
 ((flip bind (zd (qt M e₀ d₀ e₁))))^[m.length+1]
    (J (⟨J (inr IL.l4),(v,b),qP (update S M.k₁ m) i cn t o⟩:vt M))=
   J ⟨J (inr IL.l2),(v,Z),
    qP (update S M.k₁ []) i cn (m.reverse.map e₁++t) o⟩:=by
 intro m;induction m with
 | nil=>intro t b;exact qeP e₀ d₀ e₁ v S b i cn t o
 | cons y m ih=>
   intro t b;rw [qI,ze]
   have e:(flip bind (zd (qt M e₀ d₀ e₁)))
    (J (⟨J (inr IL.l4),(v,b),qP (update S M.k₁ (y::m)) i cn t o⟩:vt M))=
    J ⟨J (inr IL.l4),(v,J (inl (e₁ y))),qP (update S M.k₁ m) i cn (e₁ y::t) o⟩:=
    qd7 e₀ d₀ e₁ v S b y m i cn t o
   rw [e,ih];simp
lemma qd8 (b:UZ (Va⊕Va)) (y:M.Γ M.k₀) (m:UV (M.Γ M.k₀))
 (i:UV (Va⊕Va)) (cn t o:Q0):
 zd (qt M e₀ d₀ e₁)
  (⟨J (inr IL.l5),(v,b),qP (update S M.k₀ (y::m)) i cn t o⟩:vt M)=
  J ⟨J (inr IL.l5),(v,J (inl (d₀ y))),
   qP (update S M.k₀ m) i cn (d₀ y::t) o⟩:=by
 simp [zd,qt,zi,kc,kb,bit]
lemma qeQ (b:UZ (Va⊕Va)) (i:UV (Va⊕Va)) (cn t o:Q0):
 zd (qt M e₀ d₀ e₁)
  (⟨J (inr IL.l5),(v,b),qP (update S M.k₀ []) i cn t o⟩:vt M)=
  J ⟨J (inr IL.l6),(v,Z),qP (update S M.k₀ []) i cn t o⟩:=by
 simp [zd,qt,zi,kb]
lemma qcV (i:UV (Va⊕Va)) (cn o:Q0):
 ∀ (m:UV (M.Γ M.k₀)) (t:Q0) (b:UZ (Va⊕Va)),
 ((flip bind (zd (qt M e₀ d₀ e₁))))^[m.length+1]
    (J (⟨J (inr IL.l5),(v,b),qP (update S M.k₀ m) i cn t o⟩:vt M))=
   J ⟨J (inr IL.l6),(v,Z),
    qP (update S M.k₀ []) i cn (m.reverse.map d₀++t) o⟩:=by
 intro m;induction m with
 | nil=>intro t b;exact qeQ e₀ d₀ e₁ v S b i cn t o
 | cons y m ih=>
   intro t b;rw [qI,ze]
   have e:(flip bind (zd (qt M e₀ d₀ e₁)))
    (J (⟨J (inr IL.l5),(v,b),qP (update S M.k₀ (y::m)) i cn t o⟩:vt M))=
    J ⟨J (inr IL.l5),(v,J (inl (d₀ y))),qP (update S M.k₀ m) i cn (d₀ y::t) o⟩:=
    qd8 e₀ d₀ e₁ v S b y m i cn t o
   rw [e,ih];simp
lemma qd9 (b:UZ (Va⊕Va)) (a:Va) (i:UV (Va⊕Va))
 (cn t o:Q0):
 zd (qt M e₀ d₀ e₁)
  (⟨J (inr IL.l6),(v,b),qP S i cn (a::t) o⟩:vt M)=
  J ⟨J (inr IL.l6),(v,J (inl a)),qP S i cn t (a::o)⟩:=by
 simp [zd,qt,zi,kc,w9,bit]
lemma qeR (b:UZ (Va⊕Va)) (i:UV (Va⊕Va)) (cn o:Q0):
 zd (qt M e₀ d₀ e₁)
  (⟨J (inr IL.l6),(v,b),qP S i cn [] o⟩:vt M)=
  J ⟨Z,(v,Z),qP S i cn [] o⟩:=by
 simp [zd,qt,zi,kc]
lemma qcW (i:UV (Va⊕Va)) (cn:Q0):
 ∀ (t o:Q0) (b:UZ (Va⊕Va)),
 ((flip bind (zd (qt M e₀ d₀ e₁))))^[t.length+1]
    (J (⟨J (inr IL.l6),(v,b),qP S i cn t o⟩:vt M))=
   J ⟨Z,(v,Z),qP S i cn [] (t.reverse++o)⟩:=by
 intro t;induction t with
 | nil=>intro o b;exact qeR e₀ d₀ e₁ v S b i cn o
 | cons a t ih=>
   intro o b;rw [qI,ze]
   have e:(flip bind (zd (qt M e₀ d₀ e₁)))
    (J (⟨J (inr IL.l6),(v,b),qP S i cn (a::t) o⟩:vt M))=
    J ⟨J (inr IL.l6),(v,J (inl a)),qP S i cn t (a::o)⟩:=
    qd9 e₀ d₀ e₁ v S b a i cn t o
   rw [e,ih];simp
lemma kG (k:M.K):
 update (fun _=>[]:∀ k,UV (M.Γ k)) k []=fun _=>[]:=
 Function.update_eq_self k (fun _=>[]:∀ k,UV (M.Γ k))
lemma qcY (g:Q0→Q0) (k:ℕ) (p:Q5)
 (hk:∀ y:Q0,(g y).length≤y.length+k)
 (hd:∀ a,d₀ (e₀ a)=a)
 (hrun:∀ z:Q0,∃ (s:ℕ) (m:UV (M.Γ M.k₁)),s≤p.eval z.length∧(flip bind (zd M.m))^[s] (J (initList M (z.map e₀)))=J (haltList M m)∧m.map e₁=g z):
 ∀ (cn z:Q0) (L:ℕ) (b:UZ (Va⊕Va)),z.length+k*cn.length≤L→
   ∃ n,n≤cn.length*(p.eval L+2*L+3)+2*L+3∧
     ((flip bind (zd (qt M e₀ d₀ e₁))))^[n]
        (J (⟨J (inr IL.l3),(M.initialState,b),
          qP (update (fun _=>[]) M.k₀ (z.map e₀)) [] cn [] []⟩:vt M))=
       J ⟨Z,(M.initialState,Z),
        qP (fun _=>[]) [] [] [] (g^[cn.length] z)⟩:=by
 intro cn;induction cn with
 | nil=>
   intro z L b hL
   have hz:((z.map e₀).reverse.map d₀).reverse=z:=by
    rw [Uh,yd,Zl]
    conv_rhs=>rw [← yy z]
    exact Zm fun a _=>hd a
   have q1:((flip bind (zd (qt M e₀ d₀ e₁))))^[1]
    (J (⟨J (inr IL.l3),(M.initialState,b),
      qP (update (fun _=>[]) M.k₀ (z.map e₀)) [] [] [] []⟩:vt M))=
    J ⟨J (inr IL.l5),(M.initialState,Z),
     qP (update (fun _=>[]) M.k₀ (z.map e₀)) [] [] [] []⟩:=
    qcS e₀ d₀ e₁ M.initialState _ b [] [] []
   have q2:=qcV e₀ d₀ e₁ M.initialState (fun _=>[]) [] [] [] (z.map e₀) [] Z;rw [kG,qX] at q2
   have q3:=qcW e₀ d₀ e₁ M.initialState (fun _=>[]) [] []
    ((z.map e₀).reverse.map d₀) [] Z
   rw [qX,hz] at q3;refine ⟨_,?_,zy _ (zy _ q1 q2) q3⟩
   simp only [vJ,zM,ZC] at hL ⊢;omega
 | cons a cn ih=>
   intro z L b hL;obtain ⟨s,m,hs,hm,hmg⟩:=hrun z;rw [qI] at hL;have hgz:(g z).length≤z.length+k:=hk z;have hkk:k*(cn.length+1)=k*cn.length+k:=Nat.mul_succ _ _;have hml:m.length=(g z).length:=by rw [← hmg,zM]
   have q1:((flip bind (zd (qt M e₀ d₀ e₁))))^[1]
    (J (⟨J (inr IL.l3),(M.initialState,b),
      qP (update (fun _=>[]) M.k₀ (z.map e₀)) [] (a::cn) [] []⟩:vt M))=
    J (jI (J (inl a)) [] cn [] [] (initList M (z.map e₀))):=by
    rw [qaD];exact qb7 e₀ d₀ e₁ M.initialState _ b a [] cn [] []
   have q2:=kV (zd M.m) (zd (qt M e₀ d₀ e₁))
    (jI (J (inl a)) [] cn [] []) (qdI e₀ d₀ e₁ (J (inl a)) [] cn [] [])
    s _ _ hm
   rw [qaC] at q2;have q3:=qcU e₀ d₀ e₁ M.initialState (fun _=>[]) [] cn [] m [] (J (inl a));rw [kG,qX,Uh,hmg] at q3;have q4:=w6 e₀ d₀ e₁ M.initialState [] cn [] (g z).reverse (fun _=>[]) Z;rw [qX,yd] at q4;obtain ⟨n,hn,q5⟩:=ih (g z) L Z (by omega);have e:g^[(a::cn).length] z=g^[cn.length] (g z):=ze g _ z;rw [e];refine ⟨_,?_,zy _ (zy _ (zy _ (zy _ q1 q2) q3) q4) q5⟩
   have hp:p.eval z.length≤p.eval L:=y7 p (by omega);rw [vJ,qI,Nat.succ_mul];generalize cn.length*(p.eval L+2*L+3)=A at hn ⊢;omega
lemma qdn (g:Q0→Q0) (k:ℕ) (p:Q5)
 (hk:∀ y:Q0,(g y).length≤y.length+k)
 (hd:∀ a,d₀ (e₀ a)=a)
 (hrun:∀ z:Q0,∃ (s:ℕ) (m:UV (M.Γ M.k₁)),s≤p.eval z.length∧(flip bind (zd M.m))^[s] (J (initList M (z.map e₀)))=J (haltList M m)∧m.map e₁=g z)
 (y u:Q0) (L:ℕ) (hL:y.length+k*u.length≤L):
 ∃ n,n≤u.length*(p.eval L+2*L+3)+2*L+2*y.length+u.length+5∧
   ((flip bind (zd (qt M e₀ d₀ e₁))))^[n] (J (initList (ya M e₀ d₀ e₁) (encodePair (y,u))))=
     J (haltList (ya M e₀ d₀ e₁) (g^[u.length] y)):=by
 have q1:((flip bind (zd (qt M e₀ d₀ e₁))))^[(encodePair (y,u)).length+1]
  (J (initList (ya M e₀ d₀ e₁) (encodePair (y,u))))=
  J (⟨J (inr IL.l2),(M.initialState,Z),
   qP (fun _=>[]) [] u.reverse y.reverse []⟩:vt M):=by
  have:=qcT e₀ d₀ e₁ M.initialState (fun _=>[]) [] (encodePair (y,u)) [] [] Z;rw [k4,kS,qX,qX,w7] at this
  exact (congrArg (fun c=>((flip bind (zd (qt M e₀ d₀ e₁))))^[(encodePair (y,u)).length+1] (J c))
   (zH (ya M e₀ d₀ e₁) (encodePair (y,u)))).trans this
 have q2:=w6 e₀ d₀ e₁ M.initialState [] u.reverse [] y.reverse (fun _=>[]) Z;rw [qX,yd] at q2
 obtain ⟨n,hn,q3⟩:=qcY e₀ d₀ e₁ g k p hk hd hrun u.reverse y L Z
  (by rw [vJ];exact hL)
 rw [vJ] at hn q3;rw [w8] at q3
 have q3':((flip bind (zd (qt M e₀ d₀ e₁))))^[n]
  (J (⟨J (inr IL.l3),(M.initialState,Z),
    qP (update (fun _=>[]) M.k₀ (y.map e₀)) [] u.reverse [] []⟩:vt M))=
  J (haltList (ya M e₀ d₀ e₁) (g^[u.length] y)):=
  q3.trans (congrArg J (zG (ya M e₀ d₀ e₁) (g^[u.length] y))).symm
 refine ⟨_,?_,zy _ (zy _ q1 q2) q3'⟩
 rw [v3,vJ];omega
lemma uB (g:Q0→Q0)
 (c:Turing.TM2ComputableInPolyTime (fun x:Q0=>x) (fun x:Q0=>x) g)
 (k:ℕ) (hk:∀ y:Q0,(g y).length≤y.length+k):
 Nonempty (Turing.TM2ComputableInPolyTime PEqualNP.Library.encodePair
  (fun x:Q0=>x)
  (fun p:Q0×Q0=>g^[p.2.length] p.1)):=by
 let e₀:Va→c.tm.Γ c.tm.k₀:=c.inputAlphabet.invFun;let d₀:c.tm.Γ c.tm.k₀→Va:=c.inputAlphabet;let e₁:c.tm.Γ c.tm.k₁→Va:=c.outputAlphabet;let W:Q5:=Polynomial.X+Polynomial.C k*Polynomial.X
 let T:Q5:=Polynomial.X*(c.time.comp W+Polynomial.C 2*W+Polynomial.C 3)+Polynomial.C 2*W+Polynomial.C 3*Polynomial.X+Polynomial.C 5
 have hd:∀ a,d₀ (e₀ a)=a:=fun a=>c.inputAlphabet.right_inv a
 have h0:∀ z:Q0,∃ (s:ℕ) (m:UV (c.tm.Γ c.tm.k₁)),
  s≤c.time.eval z.length∧
  (flip bind (zd c.tm.m))^[s] (J (initList c.tm (z.map e₀)))=
    J (haltList c.tm m)∧m.map e₁=g z:=by
  intro z;refine ⟨(c.outputsFun z).steps,Zd c.outputAlphabet.invFun (g z),(c.outputsFun z).steps_le_m,(c.outputsFun z).evals_in_steps,?_⟩
  rw [Zl]
  conv_rhs=>rw [← yy (g z)]
  exact Zm fun y _=>c.outputAlphabet.right_inv y
 have key:∀ q:Q0×Q0,∃ n,n≤T.eval (encodePair q).length∧
  (flip bind (zd (qt c.tm e₀ d₀ e₁)))^[n]
    (J (initList (ya c.tm e₀ d₀ e₁) (encodePair q)))=
    J (haltList (ya c.tm e₀ d₀ e₁) (g^[q.2.length] q.1)):=by
  rintro ⟨y,u⟩;have hku:k*u.length≤k*(y.length+u.length):=ZA _ (by omega)
  obtain ⟨n,hn,hr⟩:=qdn e₀ d₀ e₁ g k c.time hk hd h0 y u
   (y.length+u.length+k*(y.length+u.length)) (by omega)
  refine ⟨n,hn.trans ?_,hr⟩
  simp only [T,W,zO,z9,vT,ZO,Uf,v3]
  have h1:u.length*(ZB (y.length+u.length+k*(y.length+u.length))
        c.time+2*(y.length+u.length+k*(y.length+u.length))+3)≤
   (y.length+u.length)*(ZB (y.length+u.length+k*(y.length+u.length)) c.time+2*(y.length+u.length+k*(y.length+u.length))+3):=
   yz _ (by omega)
  generalize k*(y.length+u.length)=B at h1 ⊢;omega
 exact ⟨{
  tm:=ya c.tm e₀ d₀ e₁
  inputAlphabet:=Zc _
  outputAlphabet:=Zc _
  time:=T
  outputsFun:=fun q=>
   { steps:=Classical.choose (key q)
     evals_in_steps:=by
      have hm:∀ (γ:Type) (l:UV γ),Zd (Zc γ).invFun l=l:=fun γ l=>by simp
      exact (congrArg (fun l=>(flip bind (zd (qt c.tm e₀ d₀ e₁)))^[
       Classical.choose (key q)] (J (initList (ya c.tm e₀ d₀ e₁) l)))
       (hm _ (encodePair q))).trans ((Classical.choose_spec (key q)).2.trans
       (congrArg (fun l=>J (haltList (ya c.tm e₀ d₀ e₁) l))
         (hm _ (g^[q.2.length] q.1)).symm))
     steps_le_m:=(Classical.choose_spec (key q)).1}}⟩
end Lib.qC.jE
end Scope
section Scope
namespace Lib.qC.jE
open Turing PEqualNP.Library
variable {M:FinTM2} (e₀:Va→M.Γ M.k₀) (d₀:M.Γ M.k₀→Va) (e₁:M.Γ M.k₁→Va)
lemma qaU (g:Q0→Q0) (p:Q5)
 (hd:∀ a,d₀ (e₀ a)=a)
 (hrun:∀ z:Q0,∃ (s:ℕ) (m:UV (M.Γ M.k₁)),s≤p.eval z.length∧(flip bind (zd M.m))^[s] (J (initList M (z.map e₀)))=J (haltList M m)∧m.map e₁=g z):
 ∀ (cn z:Q0) (L:ℕ) (b:UZ (Va⊕Va)),(∀ j≤cn.length,(g^[j] z).length≤L)→
   ∃ n,n≤cn.length*(p.eval L+2*L+3)+2*L+3∧
     ((flip bind (zd (qt M e₀ d₀ e₁))))^[n]
        (J (⟨J (inr IL.l3),(M.initialState,b),
          qP (update (fun _=>[]) M.k₀ (z.map e₀)) [] cn [] []⟩:vt M))=
       J ⟨Z,(M.initialState,Z),
        qP (fun _=>[]) [] [] [] (g^[cn.length] z)⟩:=by
 intro cn;induction cn with
 | nil=>
   intro z L b hL
   have hz:((z.map e₀).reverse.map d₀).reverse=z:=by
    rw [Uh,yd,Zl]
    conv_rhs=>rw [← yy z]
    exact Zm fun a _=>hd a
   have q1:((flip bind (zd (qt M e₀ d₀ e₁))))^[1]
    (J (⟨J (inr IL.l3),(M.initialState,b),
      qP (update (fun _=>[]) M.k₀ (z.map e₀)) [] [] [] []⟩:vt M))=
    J ⟨J (inr IL.l5),(M.initialState,Z),
     qP (update (fun _=>[]) M.k₀ (z.map e₀)) [] [] [] []⟩:=
    qcS e₀ d₀ e₁ M.initialState _ b [] [] []
   have q2:=qcV e₀ d₀ e₁ M.initialState (fun _=>[]) [] [] [] (z.map e₀) [] Z;rw [kG,qX] at q2
   have q3:=qcW e₀ d₀ e₁ M.initialState (fun _=>[]) [] []
    ((z.map e₀).reverse.map d₀) [] Z
   rw [qX,hz] at q3;refine ⟨_,?_,zy _ (zy _ q1 q2) q3⟩
   have hz0:z.length≤L:=hL 0 (Zs _);simp only [vJ,zM,ZC] at hz0 ⊢;omega
 | cons a cn ih=>
   intro z L b hL;obtain ⟨s,m,hs,hm,hmg⟩:=hrun z;rw [qI] at hL;have hz0:z.length≤L:=hL 0 (Zs _);have hgz:(g z).length≤L:=hL 1 (by omega);have hml:m.length=(g z).length:=by rw [← hmg,zM]
   have q1:((flip bind (zd (qt M e₀ d₀ e₁))))^[1]
    (J (⟨J (inr IL.l3),(M.initialState,b),
      qP (update (fun _=>[]) M.k₀ (z.map e₀)) [] (a::cn) [] []⟩:vt M))=
    J (jI (J (inl a)) [] cn [] [] (initList M (z.map e₀))):=by
    rw [qaD];exact qb7 e₀ d₀ e₁ M.initialState _ b a [] cn [] []
   have q2:=kV (zd M.m) (zd (qt M e₀ d₀ e₁))
    (jI (J (inl a)) [] cn [] []) (qdI e₀ d₀ e₁ (J (inl a)) [] cn [] [])
    s _ _ hm
   rw [qaC] at q2;have q3:=qcU e₀ d₀ e₁ M.initialState (fun _=>[]) [] cn [] m [] (J (inl a));rw [kG,qX,Uh,hmg] at q3;have q4:=w6 e₀ d₀ e₁ M.initialState [] cn [] (g z).reverse (fun _=>[]) Z;rw [qX,yd] at q4
   obtain ⟨n,hn,q5⟩:=ih (g z) L Z (fun j hj=>by have:=hL (j+1) (by omega);rwa [ze] at this)
   have e:g^[(a::cn).length] z=g^[cn.length] (g z):=ze g _ z;rw [e];refine ⟨_,?_,zy _ (zy _ (zy _ (zy _ q1 q2) q3) q4) q5⟩
   have hp:p.eval z.length≤p.eval L:=y7 p (by omega);rw [vJ,qI,Nat.succ_mul];generalize cn.length*(p.eval L+2*L+3)=A at hn ⊢;omega
lemma qbl (g:Q0→Q0) (p:Q5)
 (hd:∀ a,d₀ (e₀ a)=a)
 (hrun:∀ z:Q0,∃ (s:ℕ) (m:UV (M.Γ M.k₁)),s≤p.eval z.length∧(flip bind (zd M.m))^[s] (J (initList M (z.map e₀)))=J (haltList M m)∧m.map e₁=g z)
 (y u:Q0) (L:ℕ) (hL:∀ j≤u.length,(g^[j] y).length≤L):
 ∃ n,n≤u.length*(p.eval L+2*L+3)+2*L+2*y.length+u.length+5∧
   ((flip bind (zd (qt M e₀ d₀ e₁))))^[n] (J (initList (ya M e₀ d₀ e₁) (encodePair (y,u))))=
     J (haltList (ya M e₀ d₀ e₁) (g^[u.length] y)):=by
 have q1:((flip bind (zd (qt M e₀ d₀ e₁))))^[(encodePair (y,u)).length+1]
  (J (initList (ya M e₀ d₀ e₁) (encodePair (y,u))))=
  J (⟨J (inr IL.l2),(M.initialState,Z),
   qP (fun _=>[]) [] u.reverse y.reverse []⟩:vt M):=by
  have:=qcT e₀ d₀ e₁ M.initialState (fun _=>[]) [] (encodePair (y,u)) [] [] Z;rw [k4,kS,qX,qX,w7] at this
  exact (congrArg (fun c=>((flip bind (zd (qt M e₀ d₀ e₁))))^[(encodePair (y,u)).length+1] (J c))
   (zH (ya M e₀ d₀ e₁) (encodePair (y,u)))).trans this
 have q2:=w6 e₀ d₀ e₁ M.initialState [] u.reverse [] y.reverse (fun _=>[]) Z;rw [qX,yd] at q2
 obtain ⟨n,hn,q3⟩:=qaU e₀ d₀ e₁ g p hd hrun u.reverse y L Z
  (by rw [vJ];exact hL)
 rw [vJ] at hn q3;rw [w8] at q3
 have q3':((flip bind (zd (qt M e₀ d₀ e₁))))^[n]
  (J (⟨J (inr IL.l3),(M.initialState,Z),
    qP (update (fun _=>[]) M.k₀ (y.map e₀)) [] u.reverse [] []⟩:vt M))=
  J (haltList (ya M e₀ d₀ e₁) (g^[u.length] y)):=
  q3.trans (congrArg J (zG (ya M e₀ d₀ e₁) (g^[u.length] y))).symm
 refine ⟨_,?_,zy _ (zy _ q1 q2) q3'⟩
 rw [v3,vJ];omega
lemma jn (g:Q0→Q0) (m:Q0→ℕ)
 (hm:∀ y:Q0,m (g y)≤ m y)
 (hg:∀ y:Q0,(g y).length≤y.length+m y) (y:Q0):
 ∀ j:ℕ,m (g^[j] y)≤ m y∧(g^[j] y).length≤y.length+j*m y:=by
 intro j;induction j with
 | zero=>simp
 | succ j ih=>rw [qM,Nat.succ_mul];have h1:=hm (g^[j] y);have h2:=hg (g^[j] y);obtain ⟨i1,i2⟩:=ih;generalize j*m y=A at i2 ⊢;exact ⟨by omega,by omega⟩
lemma qaV (A B L V y u:ℕ) (hLV:L≤V) (hAB:A≤B):
 A+2*L+2*y+u+5≤B+2*V+3*(y+u)+5:=by
 omega
lemma jw (g:Q0→Q0)
 (c:Turing.TM2ComputableInPolyTime (fun x:Q0=>x) (fun x:Q0=>x) g)
 (m:Q0→ℕ) (a:ℕ)
 (hm:∀ y:Q0,m (g y)≤ m y)
 (hg:∀ y:Q0,(g y).length≤y.length+m y)
 (ha:∀ y:Q0,m y≤a*y.length+a):
 Nonempty (Turing.TM2ComputableInPolyTime PEqualNP.Library.encodePair
  (fun x:Q0=>x) (fun p:Q0×Q0=>g^[p.2.length] p.1)):=by
 let e₀:Va→c.tm.Γ c.tm.k₀:=c.inputAlphabet.invFun;let d₀:c.tm.Γ c.tm.k₀→Va:=c.inputAlphabet;let e₁:c.tm.Γ c.tm.k₁→Va:=c.outputAlphabet
 let W:Q5:=Polynomial.X+Polynomial.X*(Polynomial.C a*Polynomial.X+Polynomial.C a)
 let T:Q5:=Polynomial.X*(c.time.comp W+Polynomial.C 2*W+Polynomial.C 3)+Polynomial.C 2*W+Polynomial.C 3*Polynomial.X+Polynomial.C 5
 have hd:∀ a,d₀ (e₀ a)=a:=fun a=>c.inputAlphabet.right_inv a
 have h0:∀ z:Q0,∃ (s:ℕ) (m:UV (c.tm.Γ c.tm.k₁)),
  s≤c.time.eval z.length∧
  (flip bind (zd c.tm.m))^[s] (J (initList c.tm (z.map e₀)))=
    J (haltList c.tm m)∧m.map e₁=g z:=by
  intro z;refine ⟨(c.outputsFun z).steps,Zd c.outputAlphabet.invFun (g z),(c.outputsFun z).steps_le_m,(c.outputsFun z).evals_in_steps,?_⟩
  rw [Zl]
  conv_rhs=>rw [← yy (g z)]
  exact Zm fun y _=>c.outputAlphabet.right_inv y
 have key:∀ q:Q0×Q0,∃ n,n≤T.eval (encodePair q).length∧
  (flip bind (zd (qt c.tm e₀ d₀ e₁)))^[n]
    (J (initList (ya c.tm e₀ d₀ e₁) (encodePair q)))=
    J (haltList (ya c.tm e₀ d₀ e₁) (g^[q.2.length] q.1)):=by
  rintro ⟨y,u⟩
  have hL:∀ j≤u.length,
   (g^[j] y).length≤y.length+u.length*(a*y.length+a):=by
   intro j hj;have h1:=(jn g m hm hg y j).2;have h2:j*m y≤u.length*(a*y.length+a):=Yc hj (ha y);omega
  obtain ⟨n,hn,hr⟩:=qbl e₀ d₀ e₁ g c.time hd h0 y u
   (y.length+u.length*(a*y.length+a)) hL
  have hLV:y.length+u.length*(a*y.length+a)≤
   (y.length+u.length)+(y.length+u.length)*(a*(y.length+u.length)+a):=
   Nat.add_le_add (by omega) (Yc (by omega)
    (Nat.add_le_add_right (ZA _ (by omega)) _))
  have hp:=y7 c.time hLV
  have h3:u.length*(ZB (y.length+u.length*(a*y.length+a)) c.time+
        2*(y.length+u.length*(a*y.length+a))+3)≤
   (y.length+u.length)*(ZB ((y.length+u.length)+(y.length+u.length)*(a*(y.length+u.length)+a)) c.time+2*((y.length+u.length)+(y.length+u.length)*(a*(y.length+u.length)+a))+3):=
   Yc (by omega) (by omega)
  refine ⟨n,hn.trans ?_,hr⟩
  simp only [T,W,zO,z9,vT,ZO,Uf,v3];exact qaV _ _ _ _ _ _ hLV h3
 exact ⟨{
  tm:=ya c.tm e₀ d₀ e₁
  inputAlphabet:=Zc _
  outputAlphabet:=Zc _
  time:=T
  outputsFun:=fun q=>
   { steps:=Classical.choose (key q)
     evals_in_steps:=by
      have hm:∀ (γ:Type) (l:UV γ),Zd (Zc γ).invFun l=l:=fun γ l=>by simp
      exact (congrArg (fun l=>(flip bind (zd (qt c.tm e₀ d₀ e₁)))^[
       Classical.choose (key q)] (J (initList (ya c.tm e₀ d₀ e₁) l)))
       (hm _ (encodePair q))).trans ((Classical.choose_spec (key q)).2.trans
       (congrArg (fun l=>J (haltList (ya c.tm e₀ d₀ e₁) l))
         (hm _ (g^[q.2.length] q.1)).symm))
     steps_le_m:=(Classical.choose_spec (key q)).1}}⟩
end Lib.qC.jE
end Scope
section Scope
namespace Lib.qC
open PEqualNP.Library
open Turing
inductive MulK
 | I|A|B|C|O
 deriving DecidableEq
instance:Fintype MulK:=ZP [.I,.A,.B,.C,.O] (fun x=>by cases x<;>simp)
inductive MulL
 | split|outer|copy|back|clean
 deriving DecidableEq
instance:Fintype MulL:=ZP [.split,.outer,.copy,.back,.clean] (fun x=>by cases x<;>simp)
abbrev qag:MulK→Type
 | .I=>Va⊕Va
 | .A=>Va
 | .B=>Va
 | .C=>Va
 | .O=>Va
def v5:MulL→TM2.Stmt qag MulL (UZ Va)
 | .split=>
   .pop .I (fun _ o=>o.map Sum.isLeft)
     (.branch (fun s=>s.isSome)
       (.branch (fun s=>s==J UT)
         (.push .A (fun _=>UT) (.goto fun _=>.split))
         (.push .B (fun _=>UT) (.goto fun _=>.split)))
       (.goto fun _=>.outer))
 | .outer=>
   .pop .A (fun _ o=>o)
     (.branch (fun s=>s.isSome)
       (.goto fun _=>.copy)
       (.goto fun _=>.clean))
 | .copy=>
   .pop .B (fun _ o=>o)
     (.branch (fun s=>s.isSome)
       (.push .C (fun _=>UT) (.push .O (fun _=>UT) (.goto fun _=>.copy)))
       (.goto fun _=>.back))
 | .back=>
   .pop .C (fun _ o=>o)
     (.branch (fun s=>s.isSome)
       (.push .B (fun _=>UT) (.goto fun _=>.back))
       (.goto fun _=>.outer))
 | .clean=>
   .pop .B (fun _ o=>o)
     (.branch (fun s=>s.isSome)
       (.goto fun _=>.clean)
       .halt)
def jP:FinTM2 where
 K:=MulK
 k₀:=.I
 k₁:=.O
 Γ:=qag
 Λ:=MulL
 main:=.split
 σ:=UZ Va
 initialState:=Z
 Γk₀Fin:=inferInstanceAs (Fintype (Va⊕Va))
 m:=v5
def zh (i:UV (Va⊕Va)) (a b c o:Q0):∀ k,UV (qag k)
 | .I=>i
 | .A=>a
 | .B=>b
 | .C=>c
 | .O=>o
@[simp] theorem qfI (i:UV (Va⊕Va)) (a b c o:Q0):
   zh i a b c o .I=i:=rfl
@[simp] theorem qfF (i:UV (Va⊕Va)) (a b c o:Q0):
   zh i a b c o .A=a:=rfl
@[simp] theorem qfG (i:UV (Va⊕Va)) (a b c o:Q0):
   zh i a b c o .B=b:=rfl
@[simp] theorem qfH (i:UV (Va⊕Va)) (a b c o:Q0):
   zh i a b c o .C=c:=rfl
@[simp] theorem qfJ (i:UV (Va⊕Va)) (a b c o:Q0):
   zh i a b c o .O=o:=rfl
@[simp] theorem qfc (i i':UV (Va⊕Va)) (a b c o:Q0):
   update (zh i a b c o) .I i'=zh i' a b c o:=by
  funext k;cases k<;>simp [zh]
@[simp] theorem qe9 (i:UV (Va⊕Va)) (a a' b c o:Q0):
   update (zh i a b c o) .A a'=zh i a' b c o:=by
  funext k;cases k<;>simp [zh]
@[simp] theorem qfa (i:UV (Va⊕Va)) (a b b' c o:Q0):
   update (zh i a b c o) .B b'=zh i a b' c o:=by
  funext k;cases k<;>simp [zh]
@[simp] theorem qfb (i:UV (Va⊕Va)) (a b c c' o:Q0):
   update (zh i a b c o) .C c'=zh i a b c' o:=by
  funext k;cases k<;>simp [zh]
@[simp] theorem qfd (i:UV (Va⊕Va)) (a b c o o':Q0):
   update (zh i a b c o) .O o'=zh i a b c o':=by
  funext k;cases k<;>simp [zh]
lemma qcm (i:UV (Va⊕Va)):
 zh i [] [] [] []=update (fun _=>[]:∀ k,UV (qag k)) .I i:=by
 funext k;cases k<;>simp [zh]
lemma qds (o:Q0):
 zh [] [] [] [] o=update (fun _=>[]:∀ k,UV (qag k)) .O o:=by
 funext k;cases k<;>simp [zh]
abbrev Gd:Type:=TM2.Cfg qag MulL (UZ Va)
abbrev zf:UZ Gd→UZ Gd:=flip bind (zd v5)
lemma qc2 (s:UZ Va) (y:Va) (i:UV (Va⊕Va)) (a b c o:Q0):
 zf (J ⟨J .split,s,zh (inl y::i) a b c o⟩)=
  J ⟨J .split,J UT,zh i (UT::a) b c o⟩:=by
 simp [zf,flip,zd,v5,zi]
lemma qc3 (s:UZ Va) (y:Va) (i:UV (Va⊕Va)) (a b c o:Q0):
 zf (J ⟨J .split,s,zh (inr y::i) a b c o⟩)=
  J ⟨J .split,J UU,zh i a (UT::b) c o⟩:=by
 simp [zf,flip,zd,v5,zi]
lemma qc4 (s:UZ Va) (a b c o:Q0):
 zf (J ⟨J .split,s,zh [] a b c o⟩)=
  J ⟨J .outer,Z,zh [] a b c o⟩:=by
 simp [zf,flip,zd,v5,zi]
lemma qcp (s:UZ Va) (y:Va) (i:UV (Va⊕Va)) (a b c o:Q0):
 zf (J ⟨J .outer,s,zh i (y::a) b c o⟩)=
  J ⟨J .copy,J y,zh i a b c o⟩:=by
 simp [zf,flip,zd,v5,zi]
lemma qc1 (s:UZ Va) (i:UV (Va⊕Va)) (b c o:Q0):
 zf (J ⟨J .outer,s,zh i [] b c o⟩)=
  J ⟨J .clean,Z,zh i [] b c o⟩:=by
 simp [zf,flip,zd,v5,zi]
lemma qcE (s:UZ Va) (y:Va) (i:UV (Va⊕Va)) (a b c o:Q0):
 zf (J ⟨J .copy,s,zh i a (y::b) c o⟩)=
  J ⟨J .copy,J y,zh i a b (UT::c) (UT::o)⟩:=by
 simp [zf,flip,zd,v5,zi]
lemma qdh (s:UZ Va) (i:UV (Va⊕Va)) (a c o:Q0):
 zf (J ⟨J .copy,s,zh i a [] c o⟩)=
  J ⟨J .back,Z,zh i a [] c o⟩:=by
 simp [zf,flip,zd,v5,zi]
lemma qcB (s:UZ Va) (y:Va) (i:UV (Va⊕Va)) (a b c o:Q0):
 zf (J ⟨J .back,s,zh i a b (y::c) o⟩)=
  J ⟨J .back,J y,zh i a (UT::b) c o⟩:=by
 simp [zf,flip,zd,v5,zi]
lemma qdf (s:UZ Va) (i:UV (Va⊕Va)) (a b o:Q0):
 zf (J ⟨J .back,s,zh i a b [] o⟩)=
  J ⟨J .outer,Z,zh i a b [] o⟩:=by
 simp [zf,flip,zd,v5,zi]
lemma qca (s:UZ Va) (y:Va) (i:UV (Va⊕Va)) (a b c o:Q0):
 zf (J ⟨J .clean,s,zh i a (y::b) c o⟩)=
  J ⟨J .clean,J y,zh i a b c o⟩:=by
 simp [zf,flip,zd,v5,zi]
lemma qcD (s:UZ Va) (i:UV (Va⊕Va)) (a c o:Q0):
 zf (J ⟨J .clean,s,zh i a [] c o⟩)=
  J ⟨Z,Z,zh i a [] c o⟩:=by
 simp [zf,flip,zd,v5,zi]
abbrev rep (n:ℕ):Q0:=Ze n UT
lemma kd (n:ℕ):true::rep n=rep (n+1):=rfl
lemma qcq (a:Q0):
 ∀ (w:Q0) (b:ℕ) (s:UZ Va),
   zf^[w.length+1] (J ⟨J .split,s,zh (w.map inr) a (rep b) [] []⟩)=
    J ⟨J .outer,Z,zh [] a (rep (w.length+b)) [] []⟩:=by
 intro w;induction w with
 | nil=>intro b s;simpa using qc4 s a (rep b) [] []
 | cons y w ih=>intro b s;rw [qI,ze,Zv,qc3,kd,ih];rw [show w.length+(b+1)=w.length+1+b from by omega]
lemma qcr (w:Q0):
 ∀ (x:Q0) (a:ℕ) (s:UZ Va),
   zf^[x.length+(w.length+1)]
    (J ⟨J .split,s,zh (x.map inl++w.map inr) (rep a) [] [] []⟩)=
    J ⟨J .outer,Z,zh [] (rep (x.length+a)) (rep w.length) [] []⟩:=by
 intro x;induction x with
 | nil=>intro a s;simpa using qcq (rep a) w 0 s
 | cons y x ih=>
   intro a s
   rw [qI,show x.length+1+(w.length+1)=(x.length+(w.length+1))+1
    from by omega,ze,Zv,Yd,qc2,
    kd,ih]
   rw [show x.length+(a+1)=x.length+1+a from by omega]
lemma qdg (a:Q0):
 ∀ (b c o:ℕ) (s:UZ Va),
   zf^[b+1] (J ⟨J .copy,s,zh [] a (rep b) (rep c) (rep o)⟩)=
    J ⟨J .back,Z,zh [] a [] (rep (b+c)) (rep (b+o))⟩:=by
 intro b;induction b with
 | zero=>intro c o s;simpa using qdh s [] a (rep c) (rep o)
 | succ b ih=>intro c o s;rw [ze,← kd b,qcE,kd,kd,ih];rw [show b+(c+1)=b+1+c from by omega,show b+(o+1)=b+1+o from by omega]
lemma qde (a o:Q0):
 ∀ (c b:ℕ) (s:UZ Va),
   zf^[c+1] (J ⟨J .back,s,zh [] a (rep b) (rep c) o⟩)=
    J ⟨J .outer,Z,zh [] a (rep (c+b)) [] o⟩:=by
 intro c;induction c with
 | zero=>intro b s;simpa using qdf s [] a (rep b) o
 | succ c ih=>intro b s;rw [ze,← kd c,qcB,kd,ih];rw [show c+(b+1)=c+1+b from by omega]
lemma qc0 (b:ℕ):
 ∀ (a o:ℕ) (s:UZ Va),
   zf^[a*(2*b+3)+1] (J ⟨J .outer,s,zh [] (rep a) (rep b) [] (rep o)⟩)=
    J ⟨J .clean,Z,zh [] [] (rep b) [] (rep (a*b+o))⟩:=by
 intro a;induction a with
 | zero=>intro o s;simpa using qc1 s [] (rep b) [] (rep o)
 | succ a ih=>
   intro o s
   rw [show (a+1)*(2*b+3)+1=(a*(2*b+3)+1)+((b+1)+((b+1)+1))
    from by ring,iterate_add_apply zf (a*(2*b+3)+1),
    iterate_add_apply zf (b+1) ((b+1)+1),
    ze zf (b+1),← kd a,qcp]
   have h1:zf^[b+1]
    (J ⟨J .copy,J UT,zh [] (rep a) (rep b) [] (rep o)⟩)=
    J ⟨J .back,Z,zh [] (rep a) [] (rep b) (rep (b+o))⟩:=
    qdg (rep a) b 0 o (J UT)
   rw [h1]
   have h2:zf^[b+1]
    (J ⟨J .back,Z,zh [] (rep a) [] (rep b) (rep (b+o))⟩)=
    J ⟨J .outer,Z,zh [] (rep a) (rep b) [] (rep (b+o))⟩:=
    qde (rep a) (rep (b+o)) b 0 Z
   rw [h2,ih];rw [show a*b+(b+o)=(a+1)*b+o from by ring]
lemma qcC (o:Q0):
 ∀ (b:ℕ) (s:UZ Va),
   zf^[b+1] (J ⟨J .clean,s,zh [] [] (rep b) [] o⟩)=
    J ⟨Z,Z,zh [] [] [] [] o⟩:=by
 intro b;induction b with
 | zero=>intro s;simpa using qcD s [] [] [] o
 | succ b ih=>intro s;rw [ze,← kd b,qca,ih]
def kT (x w:ℕ):ℕ:=(w+1)+((x*(2*w+3)+1)+(x+(w+1)))
lemma qec (x w:Q0):
 (flip bind (zd v5))^[kT x.length w.length]
   (J (initList jP (x.map inl++w.map inr)))=
   J (haltList jP (rep (x.length*w.length))):=by
 refine (congrArg (fun c=>(flip bind (zd v5))^[kT x.length w.length]
  (J c)) (zH jP _)).trans
  (Eq.trans ?_ (congrArg J (zG jP _)).symm)
 show zf^[kT x.length w.length]
  (J (⟨J .split,Z,update (fun _=>[]) .I
    (x.map inl++w.map inr)⟩:Gd))=
  J (⟨Z,Z,update (fun _=>[]) .O (rep (x.length*w.length))⟩:Gd)
 rw [← qcm,← qds,kT,iterate_add_apply zf (w.length+1),iterate_add_apply zf (x.length*(2*w.length+3)+1)]
 have h1:zf^[x.length+(w.length+1)]
  (J ⟨J .split,Z,zh (x.map inl++w.map inr) [] [] [] []⟩)=
  J ⟨J .outer,Z,zh [] (rep x.length) (rep w.length) [] []⟩:=
  qcr w x 0 Z
 rw [h1]
 have h2:zf^[x.length*(2*w.length+3)+1]
  (J ⟨J .outer,Z,zh [] (rep x.length) (rep w.length) [] []⟩)=
  J ⟨J .clean,Z,zh [] [] (rep w.length) [] (rep (x.length*w.length))⟩:=
  qc0 w.length x.length 0 Z
 rw [h2,qcC]
lemma wc:
 Nonempty (Turing.TM2ComputableInPolyTime PEqualNP.Library.encodePair
  (fun x:Q0=>x)
  (fun p:Q0×Q0=>Ze (p.1.length*p.2.length) UT)):=by
 exact ⟨{
  tm:=jP
  inputAlphabet:=Zc _
  outputAlphabet:=Zc _
  time:=Polynomial.C 2*Polynomial.X^2+Polynomial.C 5*Polynomial.X+Polynomial.C 3
  outputsFun:=fun p=>
   { steps:=kT p.1.length p.2.length
     evals_in_steps:=by
      have hm:∀ (γ:Type) (l:UV γ),Zd (Zc γ).invFun l=l:=fun γ l=>by simp
      have:=qec p.1 p.2
      exact (congrArg (fun l=>(flip bind (zd v5))^[kT p.1.length
       p.2.length] (J (initList jP l))) (hm _ (encodePair p))).trans
       (this.trans (congrArg (fun l=>J (haltList jP l)) (hm Va _).symm))
     steps_le_m:=by simp only [zO,z9,vT,ZO,Polynomial.eval_pow,encodePair,Zg,zM,kT];nlinarith [Zs (p.1.length*p.1.length),Zs (p.2.length*p.2.length),Zs (p.1.length*p.2.length)]}}⟩
end Lib.qC
end Scope
section Scope
namespace Lib.qC
open PEqualNP.Library
private theorem zV {α β γ:Type} (h:α→β) (φ:β→UZ γ) (g:α→γ)
 (hφ:∀ a,φ (h a)=J (g a)) (l:UV α):(l.map h).filterMap φ=l.map g:=by
 induction l with
 | nil=>rfl
 | cons a l ih=>simp [hφ,ih]
private theorem yR {α β γ:Type} (h:α→β) (φ:β→UZ γ)
 (hφ:∀ a,φ (h a)=Z) (l:UV α):(l.map h).filterMap φ=[]:=by
 induction l with
 | nil=>rfl
 | cons a l ih=>simp [hφ,ih]
lemma qG {α β γ αΓ βΓ γΓ:Type} {ea:α→UV αΓ} {eb:β→UV βΓ}
 {ec:γ→UV γΓ} {f:α→β} {g:β→γ}
 (hf:Q6 ea eb f)
 (hg:Q6 eb ec g):
 Q6 ea ec (fun a=>g (f a)):=by
 obtain ⟨c1⟩:=hf;obtain ⟨c2⟩:=hg;exact qaM ea eb ec f g c1 c2
lemma wU:
 Q6 PEqualNP.Library.encodePair
  PEqualNP.Library.encodePair (fun p:Q0×Q0=>(p.2,p.1)):=by
 refine kg _ _ _
  (fun s:Va⊕Va=>yf (fun _=>Z) (fun b=>J (inl b)) s)
  (fun s:Va⊕Va=>yf (fun b=>J (inr b)) (fun _=>Z) s) ?_
 rintro ⟨x,w⟩;simp only [encodePair,ZZ]
 rw [yR inl _ (fun _=>rfl) x,
  zV inr _ inl (fun _=>rfl) w,
  zV inl _ inr (fun _=>rfl) x,
  yR inr _ (fun _=>rfl) w]
 simp
lemma qdK:
 Q6 (fun x:Q0=>x)
  PEqualNP.Library.encodePair (fun x:Q0=>(x,x)):=by
 refine kg _ _ _
  (fun b:Va=>J (inl b)) (fun b:Va=>J (inr b)) ?_
 intro x
 have h1:=zV (fun b:Va=>b) (fun b:Va=>J (inl (β:=Va) b))
  inl (fun _=>rfl) x
 have h2:=zV (fun b:Va=>b) (fun b:Va=>J (inr (α:=Va) b))
  inr (fun _=>rfl) x
 simp only [List.map_id'] at h1 h2;simp only [encodePair,h1,h2]
lemma qdL:
 Q6 PEqualNP.Library.encodePair
  (fun x:Q0=>x) (fun p:Q0×Q0=>p.1):=by
 refine yS _ _ _
  (fun s:Va⊕Va=>yf (fun b=>J b) (fun _=>Z) s) ?_
 rintro ⟨x,w⟩;simp only [encodePair,ZZ]
 rw [zV inl _ (fun b=>b) (fun _=>rfl) x,
  yR inr _ (fun _=>rfl) w]
 simp
lemma qdM:
 Q6 PEqualNP.Library.encodePair
  (fun x:Q0=>x) (fun p:Q0×Q0=>p.2):=by
 refine yS _ _ _
  (fun s:Va⊕Va=>yf (fun _=>Z) (fun b=>J b) s) ?_
 rintro ⟨x,w⟩;simp only [encodePair,ZZ]
 rw [yR inl _ (fun _=>rfl) x,
  zV inr _ (fun b=>b) (fun _=>rfl) w]
 simp
lemma jF:
 Q6 PEqualNP.Library.encodePair
  (fun x:Q0=>x) (fun p:Q0×Q0=>p.1++p.2):=by
 refine yS _ _ _
  (fun s:Va⊕Va=>yf (fun b=>J b) (fun b=>J b) s) ?_
 rintro ⟨x,w⟩;simp only [encodePair,ZZ]
 rw [zV inl _ (fun b=>b) (fun _=>rfl) x,
  zV inr _ (fun b=>b) (fun _=>rfl) w]
 simp
lemma u8 {f:Q0→Q0}
 (hf:Q6 (fun x:Q0=>x)
   (fun x:Q0=>x) f):
 Q6 PEqualNP.Library.encodePair
  PEqualNP.Library.encodePair (fun p:Q0×Q0=>(f p.1,p.2)):=by
 obtain ⟨c⟩:=hf;exact qaq f c
lemma qcd {g:Q0→Q0}
 (hg:Q6 (fun x:Q0=>x)
   (fun x:Q0=>x) g):
 Q6 PEqualNP.Library.encodePair
  PEqualNP.Library.encodePair (fun p:Q0×Q0=>(p.1,g p.2)):=
 qG (qG wU (u8 hg)) wU
lemma yI {f g:Q0→Q0}
 (hf:Q6 (fun x:Q0=>x)
   (fun x:Q0=>x) f)
 (hg:Q6 (fun x:Q0=>x)
   (fun x:Q0=>x) g):
 Q6 (fun x:Q0=>x)
  PEqualNP.Library.encodePair (fun x:Q0=>(f x,g x)):=
 qG (qG qdK (qcd hg)) (u8 hf)
lemma yP:
 Q6 (fun x:Q0=>x)
  (fun x:Q0=>x) (fun x:Q0=>x):=by
 refine yS _ _ _ (fun b:Va=>J b) ?_
 intro x
 have h:=zV (fun b:Va=>b) (fun b:Va=>J b) (fun b=>b)
  (fun _=>rfl) x
 simp only [List.map_id'] at h;exact h.symm
end Lib.qC
end Scope
section Scope
namespace Lib.qC
open Turing PEqualNP.Library
lemma yV (f:Q0→Q0)
 (hf:Q6 (fun x:Q0=>x) (fun x:Q0=>x) f):
 ∃ q:Q5,∀ x:Q0,(f x).length≤q.eval x.length:=by
 obtain ⟨c⟩:=hf;refine ⟨Polynomial.X+Polynomial.C (yh c.tm)*c.time,fun x=>?_⟩
 obtain ⟨⟨steps,hev⟩,hle⟩:=c.outputsFun x
 have hev':(flip bind (zd c.tm.m))^[steps]
  (J (⟨J c.tm.main,c.tm.initialState,update (fun _=>[]) c.tm.k₀
    (Zd c.inputAlphabet.invFun x)⟩:TM2.Cfg c.tm.Γ c.tm.Λ c.tm.σ))=
  J (⟨Z,c.tm.initialState,update (fun _=>[]) c.tm.k₁
   (Zd c.outputAlphabet.invFun (f x))⟩:TM2.Cfg c.tm.Γ c.tm.Λ c.tm.σ):=by
  rw [← zH,← zG];exact hev
 have key:=jR c.tm c.tm.k₁ steps _ _ hev';simp only [update_self,zM] at key
 have hin:((update (fun _=>([]:UV _)) c.tm.k₀
  (Zd c.inputAlphabet.invFun x):∀ k,UV (c.tm.Γ k)) c.tm.k₁).length≤x.length:=by
  by_cases hk:c.tm.k₁=c.tm.k₀
  · rw [hk];simp
  · rw [update_of_ne hk];simp
 rw [zO,ZO,z9,vT]
 calc (f x).length≤x.length+yh c.tm*steps:=key.trans (by omega)
  _≤x.length+yh c.tm*c.time.eval x.length:=Nat.add_le_add_left (ZA _ hle) _
end Lib.qC
end Scope
section Scope
namespace Lib.qC
open Turing
def qD {Vc Ve Q:Type} (δ:Q→Vc→Q×UZ Ve) (fin:Q→UZ Ve):
    Q→UV Vc→UV Ve
 | q,[]=>(fin q).toList
 | q,a::l=>(δ q a).2.toList++qD δ fin (δ q a).1 l
def z6 {Vc Ve Q:Type} (δ:Q→Vc→Q×UZ Ve×UZ Ve) (fin:Q→UZ Ve):
    Q→UV Vc→UV Ve
 | q,[]=>(fin q).toList
 | q,a::l=>(δ q a).2.1.toList++(δ q a).2.2.toList++z6 δ fin (δ q a).1 l
lemma wA {Vc Ve Q:Type} (δ:Q→Vc→Q×UZ Ve) (fin:Q→UZ Ve)
 (q:Q) (l:UV Vc):
 qD δ fin q l=z6 (fun q a=>((δ q a).1,(δ q a).2,Z)) fin q l:=by
 induction l generalizing q with
 | nil=>rfl
 | cons a l ih=>simp [qD,z6,ih]
inductive TrK:Type
 | inp|tmp|out
 deriving DecidableEq
instance:Fintype TrK:=ZP [.inp,.tmp,.out] (fun x=>by cases x<;>simp)
variable {Vc Ve Q:Type}
abbrev TrΓ (Vc Ve Q:Type):TrK→Type
 | .inp=>Vc
 | .tmp=>Q×UZ Vc
 | .out=>Ve
abbrev TrS (Vc Q:Type):Type:=Q×UZ Vc×Va
def qcw (δ:Q→Vc→Q×UZ Ve×UZ Ve) (fin:Q→UZ Ve):
    Q×UZ Vc→UZ Ve
 | (q,J a)=>(δ q a).2.1
 | (q,Z)=>fin q
def qcx (δ:Q→Vc→Q×UZ Ve×UZ Ve):Q×UZ Vc→UZ Ve
 | (q,J a)=>(δ q a).2.2
 | (_,Z)=>Z
def jU (δ:Q→Vc→Q×UZ Ve×UZ Ve) (fin:Q→UZ Ve)
    (e:Q×UZ Vc):UV Ve:=
 (qcw δ fin e).toList++(qcx δ e).toList
def y5 (δ:Q→Vc→Q×UZ Ve×UZ Ve):Q→UV Vc→UV (Q×UZ Vc)
 | q,[]=>[(q,Z)]
 | q,a::l=>(q,J a)::y5 δ (δ q a).1 l
lemma qaw (δ:Q→Vc→Q×UZ Ve×UZ Ve) (q:Q) (l:UV Vc):
 (y5 δ q l).length=l.length+1:=by
 induction l generalizing q with
 | nil=>rfl
 | cons a l ih=>simp [y5,ih]
lemma qbR (δ:Q→Vc→Q×UZ Ve×UZ Ve) (fin:Q→UZ Ve) (q:Q)
 (l:UV Vc):(y5 δ q l).flatMap (jU δ fin)=z6 δ fin q l:=by
 induction l generalizing q with
 | nil=>simp [y5,jU,qcw,qcx,z6]
 | cons a l ih=>simp [y5,jU,qcw,qcx,z6,ih]
def jz (o:TrS Vc Q→UZ Ve) (d:UZ Ve)
    (next:TM2.Stmt (TrΓ Vc Ve Q) Va (TrS Vc Q)):
    TM2.Stmt (TrΓ Vc Ve Q) Va (TrS Vc Q):=
 .branch (fun s=>(o s).isSome)
   (match d with
     | some dd=>.push .out (fun s=>(o s).getD dd) next
     | none=>next)
   next
def vY (δ:Q→Vc→Q×UZ Ve×UZ Ve) (fin:Q→UZ Ve) (q₀:Q)
    (d:UZ Ve):Va→TM2.Stmt (TrΓ Vc Ve Q) Va (TrS Vc Q)
 | false=>
   .pop .inp (fun s o=>(s.1,o,o.isSome))
     (.branch (fun s=>s.2.2)
       (.push .tmp (fun s=>(s.1,s.2.1))
         (.load (fun s=>(match s.2.1 with
            | some a=>(δ s.1 a).1
            | none=>s.1,Z,UU))
           (.goto fun _=>UU)))
       (.push .tmp (fun s=>(s.1,Z))
         (.load (fun _=>(q₀,Z,UU)) (.goto fun _=>UT))))
 | true=>
   .pop .tmp (fun _ o=>match o with
     | some e=>(e.1,e.2,UT)
     | none=>(q₀,Z,UU))
     (.branch (fun s=>s.2.2)
       (jz (fun s=>qcx δ (s.1,s.2.1)) d
         (jz (fun s=>qcw δ fin (s.1,s.2.1)) d (.goto fun _=>UT)))
       .halt)
def trM [Fintype Vc] [Fintype Q] (δ:Q→Vc→Q×UZ Ve×UZ Ve)
    (fin:Q→UZ Ve) (q₀:Q) (d:UZ Ve):FinTM2 where
 K:=TrK
 k₀:=.inp
 k₁:=.out
 Γ:=TrΓ Vc Ve Q
 Λ:=Va
 main:=UU
 σ:=TrS Vc Q
 initialState:=(q₀,Z,UU)
 Γk₀Fin:=inferInstanceAs (Fintype Vc)
 m:=vY δ fin q₀ d
def vd (l:UV Vc) (t:UV (Q×UZ Vc)) (u:UV Ve):∀ k,UV (TrΓ Vc Ve Q k)
 | .inp=>l
 | .tmp=>t
 | .out=>u
lemma wg (l l':UV Vc) (t:UV (Q×UZ Vc)) (u:UV Ve):
 update (vd l t u) .inp l'=vd l' t u:=by
 funext k;cases k<;>simp [vd]
lemma k8 (l:UV Vc) (t t':UV (Q×UZ Vc)) (u:UV Ve):
 update (vd l t u) .tmp t'=vd l t' u:=by
 funext k;cases k<;>simp [vd]
lemma qbz (l:UV Vc) (t:UV (Q×UZ Vc)) (u u':UV Ve):
 update (vd l t u) .out u'=vd l t u':=by
 funext k;cases k<;>simp [vd]
lemma qcy (l:UV Vc):
 (vd l [] []:∀ k,UV (TrΓ Vc Ve Q k))=
   update (fun _=>[]:∀ k,UV (TrΓ Vc Ve Q k)) .inp l:=by
 funext k;cases k<;>simp [vd]
lemma qdD (u:UV Ve):
 (vd [] [] u:∀ k,UV (TrΓ Vc Ve Q k))=
   update (fun _=>[]:∀ k,UV (TrΓ Vc Ve Q k)) .out u:=by
 funext k;cases k<;>simp [vd]
abbrev kQ (Vc Ve Q:Type):Type:=TM2.Cfg (TrΓ Vc Ve Q) Va (TrS Vc Q)
lemma jf (o:TrS Vc Q→UZ Ve) (d:UZ Ve) (hd:∀ _:Ve,d≠Z)
 (next:TM2.Stmt (TrΓ Vc Ve Q) Va (TrS Vc Q)) (s:TrS Vc Q) (l:UV Vc)
 (t:UV (Q×UZ Vc)) (u:UV Ve):
 zi (jz o d next) s (vd l t u)=
  zi next s (vd l t ((o s).toList++u)):=by
 cases ho:o s with
 | none=>cases d<;>simp [jz,zi,ho]
 | some y=>
   cases d with
   | none=>exact absurd rfl (hd y)
   | some dd=>simp [jz,zi,ho,vd,qbz]
variable (δ:Q→Vc→Q×UZ Ve×UZ Ve) (fin:Q→UZ Ve) (q₀:Q)
 (d:UZ Ve)
lemma qdB (s:TrS Vc Q) (a:Vc) (l:UV Vc) (t:UV (Q×UZ Vc))
 (u:UV Ve):
 zd (vY δ fin q₀ d) (⟨J UU,s,vd (a::l) t u⟩:kQ Vc Ve Q)=
  J ⟨J UU,((δ s.1 a).1,Z,UU),vd l ((s.1,J a)::t) u⟩:=by
 simp [zd,vY,zi,vd,wg,k8]
lemma qem (s:TrS Vc Q) (t:UV (Q×UZ Vc)) (u:UV Ve):
 zd (vY δ fin q₀ d) (⟨J UU,s,vd [] t u⟩:kQ Vc Ve Q)=
  J ⟨J UT,(q₀,Z,UU),vd [] ((s.1,Z)::t) u⟩:=by
 simp [zd,vY,zi,vd,wg,k8]
lemma qdC (hd:∀ _:Ve,d≠Z) (s:TrS Vc Q) (e:Q×UZ Vc)
 (t:UV (Q×UZ Vc)) (u:UV Ve):
 zd (vY δ fin q₀ d) (⟨J UT,s,vd [] (e::t) u⟩:kQ Vc Ve Q)=
  J ⟨J UT,(e.1,e.2,UT),vd [] t (jU δ fin e++u)⟩:=by
 simp only [zd,vY,zi];have e1:(vd [] (e::t) u:∀ k,UV (TrΓ Vc Ve Q k)) .tmp=e::t:=rfl;rw [e1];simp only [YS,ZN,Yv]
 rw [k8,jf _ _ hd,jf _ _ hd];simp [zi,jU]
lemma qen (s:TrS Vc Q) (u:UV Ve):
 zd (vY δ fin q₀ d) (⟨J UT,s,vd [] [] u⟩:kQ Vc Ve Q)=
  J ⟨Z,(q₀,Z,UU),vd [] [] u⟩:=by
 simp [zd,vY,zi,vd,k8]
lemma qeo (u:UV Ve):
 ∀ (l:UV Vc) (t:UV (Q×UZ Vc)) (s:TrS Vc Q),
   (flip bind (zd (vY δ fin q₀ d)))^[l.length+1]
     (J (⟨J UU,s,vd l t u⟩:kQ Vc Ve Q))=
     J ⟨J UT,(q₀,Z,UU),vd [] ((y5 δ s.1 l).reverse++t) u⟩:=by
 intro l;induction l with
 | nil=>intro t s;exact qem δ fin q₀ d s t u
 | cons a l ih=>
   intro t s;rw [qI,ze]
   have e:flip bind (zd (vY δ fin q₀ d))
    (J (⟨J UU,s,vd (a::l) t u⟩:kQ Vc Ve Q))=
    J ⟨J UU,((δ s.1 a).1,Z,UU),vd l ((s.1,J a)::t) u⟩:=
    qdB δ fin q₀ d s a l t u
   rw [e,ih];simp [y5]
lemma qep (hd:∀ _:Ve,d≠Z):
 ∀ (t:UV (Q×UZ Vc)) (u:UV Ve) (s:TrS Vc Q),
   (flip bind (zd (vY δ fin q₀ d)))^[t.length+1]
     (J (⟨J UT,s,vd [] t u⟩:kQ Vc Ve Q))=
     J ⟨Z,(q₀,Z,UU),vd [] [] (t.reverse.flatMap (jU δ fin)++u)⟩:=by
 intro t;induction t with
 | nil=>intro u s;exact qen δ fin q₀ d s u
 | cons e t ih=>
   intro u s;rw [qI,ze]
   have e':flip bind (zd (vY δ fin q₀ d))
    (J (⟨J UT,s,vd [] (e::t) u⟩:kQ Vc Ve Q))=
    J ⟨J UT,(e.1,e.2,UT),vd [] t (jU δ fin e++u)⟩:=
    qdC δ fin q₀ d hd s e t u
   rw [e',ih];simp [ZD]
lemma qeq [Fintype Vc] [Fintype Q] (hd:∀ _:Ve,d≠Z) (l:UV Vc):
 (flip bind (zd (vY δ fin q₀ d)))^[l.length+1+1+(l.length+1)]
   (J (initList (trM δ fin q₀ d) l))=
   J (haltList (trM δ fin q₀ d) (z6 δ fin q₀ l)):=by
 refine (congrArg (fun c=>(flip bind (zd (vY δ fin q₀ d)))^[l.length+1+1+
  (l.length+1)] (J c)) (zH (trM δ fin q₀ d) l)).trans
  (Eq.trans ?_ (congrArg J (zG (trM δ fin q₀ d) (z6 δ fin q₀ l))).symm)
 show (flip bind (zd (vY δ fin q₀ d)))^[l.length+1+1+(l.length+1)]
  (J (⟨J UU,(q₀,Z,UU),update (fun _=>[]) .inp l⟩:
    kQ Vc Ve Q))=
  J (⟨Z,(q₀,Z,UU),update (fun _=>[]) .out (z6 δ fin q₀ l)⟩:
   kQ Vc Ve Q)
 have hA:(flip bind (zd (vY δ fin q₀ d)))^[l.length+1]
  (J (⟨J UU,(q₀,Z,UU),vd l [] []⟩:kQ Vc Ve Q))=
  J ⟨J UT,(q₀,Z,UU),vd [] (y5 δ q₀ l).reverse []⟩:=by
  have:=qeo δ fin q₀ d [] l [] (q₀,Z,UU);rw [qX] at this;exact this
 have hB:(flip bind (zd (vY δ fin q₀ d)))^[l.length+1+1]
  (J (⟨J UT,(q₀,Z,UU),vd [] (y5 δ q₀ l).reverse []⟩:kQ Vc Ve Q))=
  J ⟨Z,(q₀,Z,UU),vd [] [] (z6 δ fin q₀ l)⟩:=by
  have:=qep δ fin q₀ d hd (y5 δ q₀ l).reverse [] (q₀,Z,UU);rw [vJ,qaw,yd,qbR,qX] at this;exact this
 rw [iterate_add_apply,← qcy,hA,hB,qdD]
lemma uA {α β αΓ βΓ Q:Type} [Fintype αΓ] [Fintype Q] (ea:α→UV αΓ)
 (eb:β→UV βΓ) (f:α→β) (δ:Q→αΓ→Q×UZ βΓ×UZ βΓ)
 (fin:Q→UZ βΓ) (q₀:Q) (h:∀ a,eb (f a)=z6 δ fin q₀ (ea a)):
 Nonempty (Turing.TM2ComputableInPolyTime ea eb f):=by
 classical
 let d:UZ βΓ:=if h:Nonempty βΓ then J (Classical.choice h) else Z
 have hd:∀ _:βΓ,d≠Z:=by intro y;have hn:Nonempty βΓ:=⟨y⟩;simp [d,hn]
 exact ⟨{
  tm:=trM δ fin q₀ d
  inputAlphabet:=Zc _
  outputAlphabet:=Zc _
  time:=Polynomial.C 2*Polynomial.X+Polynomial.C 3
  outputsFun:=fun a=>
   { steps:=(ea a).length+1+1+((ea a).length+1)
     evals_in_steps:=by
      have hm:∀ (γ:Type) (l:UV γ),Zd (Zc γ).invFun l=l:=fun γ l=>by simp
      have:=qeq δ fin q₀ d hd (ea a)
      exact (congrArg (fun l=>(flip bind (zd (vY δ fin q₀ d)))^[(ea a).length+
       1+1+((ea a).length+1)] (J (initList (trM δ fin q₀ d) l)))
       (hm αΓ (ea a))).trans
       (this.trans (congrArg (fun l=>J (haltList (trM δ fin q₀ d) l))
         ((h a).symm.trans (hm βΓ (eb (f a))).symm)))
     steps_le_m:=by simp only [zO,z9,vT,ZO];omega}}⟩
lemma yJ {α β αΓ βΓ Q:Type} [Fintype αΓ] [Fintype Q] (ea:α→UV αΓ)
 (eb:β→UV βΓ) (f:α→β) (δ:Q→αΓ→Q×UZ βΓ) (fin:Q→UZ βΓ) (q₀:Q)
 (h:∀ a,eb (f a)=qD δ fin q₀ (ea a)):
 Nonempty (Turing.TM2ComputableInPolyTime ea eb f):=
 uA ea eb f (fun q a=>((δ q a).1,(δ q a).2,Z)) fin q₀
  (fun a=>(h a).trans (wA δ fin q₀ (ea a)))
end Lib.qC
end Scope
section Scope
namespace Lib.qC
open PEqualNP.Library
private theorem qbW {f g:Q0→Q0}
 (hf:Q6 (fun x:Q0=>x)
   (fun x:Q0=>x) f)
 (hg:Q6 (fun x:Q0=>x)
   (fun x:Q0=>x) g):
 Q6 (fun x:Q0=>x) (fun x:Q0=>x)
  (fun x:Q0=>Ze ((f x).length*(g x).length) UT):=
 qG (yI hf hg) wc
private theorem qbw
 (hconst:∀ l:Q0,Q6
   (fun x:Q0=>x) (fun x:Q0=>x) (fun _:Q0=>l))
 (n:ℕ):
 Q6 (fun x:Q0=>x) (fun x:Q0=>x)
  (fun x:Q0=>Ze (x.length^n) UT):=by
 induction n with
 | zero=>simpa using hconst [UT]
 | succ n ih=>
   have h:=qbW yP ih
   have e:(fun x:Q0=>
    Ze (x.length*(Ze (x.length^n) UT).length) UT)=
    (fun x:Q0=>Ze (x.length^(n+1)) UT):=by
    funext x
    rw [Yj,pow_succ,ZG]
   rw [← e];exact h
lemma qai
 (hconst:∀ l:Q0,Q6
   (fun x:Q0=>x) (fun x:Q0=>x) (fun _:Q0=>l))
 (p:Q5):
 Q6 (fun x:Q0=>x) (fun x:Q0=>x)
  (fun x:Q0=>Ze (p.eval x.length) UT):=by
 induction p using Polynomial.induction_on' with
 | add p q hp hq=>
   have h:=qG (yI hp hq) jF
   have e:(fun x:Q0=>Ze (p.eval x.length) UT++
    Ze (q.eval x.length) UT)=
    (fun x:Q0=>Ze ((p+q).eval x.length) UT):=by
    funext x
    rw [zO,List.replicate_add]
   rw [← e];exact h
 | monomial n a=>
   have h:=qbW (hconst (Ze a UT)) (qbw hconst n)
   have e:(fun x:Q0=>Ze ((Ze a UT).length*
    (Ze (x.length^n) UT).length) UT)=
    (fun x:Q0=>Ze ((Polynomial.monomial n a).eval x.length) UT):=by
    funext x
    rw [Yj,Yj,UC]
   rw [← e];exact h
end Lib.qC
end Scope
section Scope
lemma Lib.qes:∀ p:Q5,
 Q6 (fun x:Q0=>x) (fun x:Q0=>x)
  (fun x:Q0=>Ze (p.eval x.length) UT):=
 fun p=>Lib.qC.qai
  (fun l=>Lib.qC.yO l) p
end Scope
section Scope
namespace Lib.ve
def un (n:ℕ):Q0:=Ze n UT
def qv (a b:Q0):Q0:=un a.length++UU::(a++b)
def Q9 (s:Q0):Q0×Q0:=(((s.dropWhile id).tail).take (s.takeWhile id).length,((s.dropWhile id).tail).drop (s.takeWhile id).length)
lemma qk (a b:Q0):Q9 (qv a b)=(a,b):=by
 have h1:(qv a b).takeWhile id=un a.length:=by simp [qv,un]
 have h2:(qv a b).dropWhile id=UU::(a++b):=by simp [qv,un]
 simp [Q9,h1,h2,un]
end Lib.ve
end Scope
section Scope
namespace Lib.ve
@[simp] theorem qfu:un 0=[]:=rfl
@[simp] theorem za (n:ℕ):(un n).length=n:=Yj
lemma uT (n:ℕ):un (n+1)=UT::un n:=rfl
def hd (s:Q0):Q0:=s.takeWhile id
def sel (f a b:Q0):Q0:=if f=[] then a else b
def uk (u v:Q0):Q0:=un (u.length*v.length)
lemma yE (s:Q0):
 2*(Q9 s).1.length+(Q9 s).2.length≤ s.length:=by
 have h:=congrArg Ye (List.takeWhile_append_dropWhile (p:=id) (l:=s));simp only [Zg] at h;simp only [Q9,List.length_take,Yx,List.length_tail];omega
lemma zW (a b:Q0):(qv a b).length=2*a.length+b.length+1:=by simp [qv];omega
end Lib.ve
end Scope
section Scope
namespace Lib.ve
open PEqualNP.Library Lib.qC
private theorem u7 {α β αΓ βΓ:Type} {ea:α→UV αΓ} {eb:β→UV βΓ}
 {f f':α→β} (h:Q6 ea eb f) (e:∀ a,f a=f' a):
 Q6 ea eb f':=by
 obtain rfl:f=f':=funext e;exact h
private theorem qb6 {A B C:Type} (φl:A→UZ C) (φr:B→UZ C) (x:UV A)
 (w:UV B):
 (x.map inl++w.map inr).filterMap (yf φl φr)=
   x.filterMap φl++w.filterMap φr:=by
 have h1:∀ x:UV A,(x.map inl).filterMap (yf φl φr)=x.filterMap φl:=by
  intro x;induction x with
  | nil=>rfl
  | cons a l ih=>simp [ZY,ih]
 have h2:∀ w:UV B,(w.map inr).filterMap (yf φl φr)=w.filterMap φr:=by
  intro w;induction w with
  | nil=>rfl
  | cons a l ih=>simp [ZY,ih]
 rw [ZZ,h1,h2]
private theorem qar {A C:Type} (g:A→C) (l:UV A):
 l.filterMap (fun a=>J (g a))=l.map g:=by
 induction l with
 | nil=>rfl
 | cons a l ih=>simp [ih]
private theorem qd4 {A C:Type} (l:UV A):
 l.filterMap (fun _:A=>(Z:UZ C))=[]:=by
 induction l with
 | nil=>rfl
 | cons a l ih=>simp
lemma qcH:
 Q6 encodePair (fun x:Q0=>x)
  (fun p:Q0×Q0=>qv p.1 p.2):=by
 have hA:Q6 encodePair encodePair
  (fun p:Q0×Q0=>(p.1,p.1++p.2)):=by
  refine kg _ _ _
   (yf (fun b:Va=>J (inl b)) (fun _:Va=>Z))
   (yf (fun b:Va=>J (inr b)) (fun b:Va=>J (inr b))) ?_
  rintro ⟨x,w⟩;simp only [encodePair];rw [qb6,qb6,qar,qar,qar,qd4];simp
 have hU:Q6 (fun x:Q0=>x) (fun x:Q0=>x)
  (fun a:Q0=>a.map (fun _=>UT)++[UU]):=by
  refine yJ _ _ _ (fun (_:Unit) (_:Va)=>((),J UT))
   (fun _=>J UU) () ?_
  intro a;induction a with
  | nil=>rfl
  | cons b l ih=>simp only [qD,Zv,Yd,Ug] at ih ⊢;rw [← ih];rfl
 refine u7 (qG (qG hA (u8 hU)) jF) ?_
 rintro ⟨x,w⟩;simp [qv,un]
lemma jk:
 Q6 encodePair (fun x:Q0=>x)
  (fun p:Q0×Q0=>if p.1=[] then p.2 else []):=by
 obtain ⟨c⟩:=yO [];have hI:=jE.uB (fun _:Q0=>([]:Q0)) c 0 (by simp);refine u7 (qG wU hI) ?_
 rintro ⟨x,w⟩
 cases x with
 | nil=>simp
 | cons b l=>simp [qM]
lemma qan:
 Q6 encodePair (fun x:Q0=>x)
  (fun p:Q0×Q0=>if p.1=[] then [] else p.2):=by
 have h0:Q6 (fun x:Q0=>x) (fun x:Q0=>x)
  (fun x:Q0=>if x=[] then [UT] else []):=
  qG (yI yP (yO [UT])) jk
 refine u7 (qG (u8 h0) jk) ?_
 rintro ⟨x,w⟩
 cases x with
 | nil=>simp
 | cons b l=>simp
private def ug (u:Q0):Q0:=u.flatMap (fun b=>[UT,b])
private def y3 (v:Q0):Q0:=v.flatMap (fun b=>[UU,b])
private def twD:Va→Va→Va×UZ Va
 | true,UT=>(UT,J UT)
 | _,_=>(UU,Z)
private theorem qer (l:Q0):
 qD twD (fun _=>Z) UU l=[]∧
  qD twD (fun _=>Z) UT l=l.takeWhile id:=by
 induction l with
 | nil=>exact ⟨rfl,rfl⟩
 | cons b l ih=>cases b<;>simp [qD,twD,ih.1,ih.2]
private def e0D:Va→Va→Va×UZ Va×UZ Va
 | false,UT=>(UU,Z,Z)
 | false,UU=>(UT,Z,Z)
 | true,b=>(UT,J UU,J b)
private theorem qbf (l:Q0):
 z6 e0D (fun _=>Z) UT l=y3 l:=by
 induction l with
 | nil=>rfl
 | cons b l ih=>simp [z6,e0D,y3,ih]
private theorem qaQ (l:Q0):
 z6 e0D (fun _=>Z) UU l=y3 (l.dropWhile id).tail:=by
 induction l with
 | nil=>rfl
 | cons b l ih=>cases b<;>simp [z6,e0D,ih,qbf]
private def mkD:Va×Va→Va→(Va×Va)×UZ Va
 | (d,UU),t=>((d||!t,UT),J (t||!d))
 | (d,UT),b=>((d,UU),J b)
private def mk (l:Q0):Q0:=qD mkD (fun _=>Z) (UU,UU) l
private theorem qcl (q:Va×Va) (l:Q0):
 (qD mkD (fun _=>Z) q l).length=l.length:=by
 induction l generalizing q with
 | nil=>rfl
 | cons b l ih=>obtain ⟨d,ph⟩:=q;cases ph<;>simp [qD,mkD,ih]
private theorem qdr (v:Q0):
 qD mkD (fun _=>Z) (UT,UU) (y3 v)=y3 v:=by
 induction v with
 | nil=>rfl
 | cons b v ih=>simp [qD,mkD,y3] at ih ⊢;exact ih
private theorem qab (u r:Q0):
 qD mkD (fun _=>Z) (UU,UU) (ug u++r)=
  ug u++qD mkD (fun _=>Z) (UU,UU) r:=by
 induction u with
 | nil=>rfl
 | cons b u ih=>simp [qD,mkD,ug] at ih ⊢;exact ih
private theorem qeS (u:Q0):mk (ug u++y3 [])=ug u++y3 []:=by unfold mk;rw [qab];rfl
private theorem qea (u:Q0) (b:Va) (v:Q0):
 mk (ug u++y3 (b::v))=ug (u++[b])++y3 v:=by
 unfold mk;rw [qab]
 have h:qD mkD (fun _=>Z) (UU,UU) (y3 (b::v))=
  UT::b::y3 v:=by
  have h':=qdr v;simp [qD,mkD,y3] at h' ⊢;exact h'
 rw [h];simp [ug]
private theorem qeb (k:ℕ):∀ u t:Q0,
 mk^[k] (ug u++y3 t)=ug (u++t.take k)++y3 (t.drop k):=by
 induction k with
 | zero=>intro u t;simp
 | succ k ih=>
   intro u t;rw [ze]
   cases t with
   | nil=>rw [qeS,ih];simp
   | cons b t=>rw [qea,ih];simp
private def dcD:UZ Va→Va→UZ Va×UZ (Va⊕Va)
 | none,t=>(J t,Z)
 | some t,b=>(Z,J (if t then inl b else inr b))
private theorem qe0 (v:Q0):
 qD dcD (fun _=>Z) Z (y3 v)=v.map inr:=by
 induction v with
 | nil=>rfl
 | cons b v ih=>simp [qD,dcD,y3] at ih ⊢;exact ih
private theorem qe1 (u r:Q0):
 qD dcD (fun _=>Z) Z (ug u++r)=
  u.map inl++qD dcD (fun _=>Z) Z r:=by
 induction u with
 | nil=>rfl
 | cons b u ih=>simp [qD,dcD,ug] at ih ⊢;exact ih
private def Gr (l:UV (Va⊕Va)):Q0×Q0:=(l.filterMap yw,l.filterMap yv)
private theorem qaY (u v:Q0):
 Gr (u.map inl++v.map inr)=(u,v):=by
 have h1:∀ x:Q0,(x.map (inl (β:=Va))).filterMap yw=x:=by
  intro x;induction x with
  | nil=>rfl
  | cons a l ih=>exact congrArg (a::·) ih
 have h2:∀ x:Q0,(x.map (inr (α:=Va))).filterMap yw=[]:=by
  intro x;induction x with
  | nil=>rfl
  | cons a l ih=>exact ih
 have h3:∀ x:Q0,(x.map (inl (β:=Va))).filterMap yv=[]:=by
  intro x;induction x with
  | nil=>rfl
  | cons a l ih=>exact ih
 have h4:∀ x:Q0,(x.map (inr (α:=Va))).filterMap yv=x:=by
  intro x;induction x with
  | nil=>rfl
  | cons a l ih=>exact congrArg (a::·) ih
 simp only [Gr,ZZ,h1,h2,h3,h4,qX,Yw]
lemma wH:
 Q6 (fun x:Q0=>x) encodePair Q9:=by
 have hTw:Q6 (fun x:Q0=>x) (fun x:Q0=>x)
  (fun s:Q0=>s.takeWhile id):=
  yJ _ _ _ twD (fun _=>Z) UT (fun s=>(qer s).2.symm)
 have hE0:Q6 (fun x:Q0=>x) (fun x:Q0=>x)
  (fun s:Q0=>y3 (s.dropWhile id).tail):=
  uA _ _ _ e0D (fun _=>Z) UU (fun s=>(qaQ s).symm)
 have hMk:Q6 (fun x:Q0=>x) (fun x:Q0=>x) mk:=yJ _ _ _ mkD (fun _=>Z) (UU,UU) (fun _=>rfl)
 obtain ⟨cMk⟩:=hMk;have hIt:=jE.uB mk cMk 0 (fun y=>by simp [mk,qcl])
 have hDc:Q6 (fun x:Q0=>x) (fun l:UV (Va⊕Va)=>l)
  (fun l:Q0=>qD dcD (fun _=>Z) Z l):=
  yJ _ _ _ dcD (fun _=>Z) Z (fun _=>rfl)
 have h0:Q6 (fun l:UV (Va⊕Va)=>l) encodePair Gr:=by
  refine kg _ _ _
   (fun s:Va⊕Va=>(yw s).map inl)
   (fun s:Va⊕Va=>(yv s).map inr) ?_
  intro l;simp only [Gr,encodePair,List.map_filterMap]
 refine u7 (qG (qG (qG (yI hE0 hTw) hIt) hDc) h0) ?_
 intro s;have h:=qeb (s.takeWhile id).length [] (s.dropWhile id).tail;have e:ug []++y3 (s.dropWhile id).tail=y3 (s.dropWhile id).tail:=rfl;rw [e] at h;simp only [h,Yw];rw [qe1,qe0,qaY];rfl
end Lib.ve
end Scope
section Scope
namespace Lib.ve
open PEqualNP.Library Lib.qC
private theorem j7 {α β αΓ βΓ:Type} {ea:α→UV αΓ} {eb:β→UV βΓ}
 {f f':α→β} (h:Q6 ea eb f) (e:∀ a,f a=f' a):
 Q6 ea eb f':=by
 obtain rfl:f=f':=funext e;exact h
private def hdD:Va→Va→Va×UZ Va
 | true,UT=>(UT,J UT)
 | _,_=>(UU,Z)
private theorem qd5 (l:Q0):
 qD hdD (fun _=>Z) UU l=[]∧
  qD hdD (fun _=>Z) UT l=l.takeWhile id:=by
 induction l with
 | nil=>exact ⟨rfl,rfl⟩
 | cons b l ih=>cases b<;>simp [qD,hdD,ih.1,ih.2]
lemma qet:
 Q6 (fun x:Q0=>x) (fun x:Q0=>x) hd:=
 yJ _ _ _ hdD (fun _=>Z) UT (fun s=>(qd5 s).2.symm)
private def tlD:Va→Va→Va×UZ Va
 | false,_=>(UT,Z)
 | true,b=>(UT,J b)
private theorem qdw (l:Q0):qD tlD (fun _=>Z) UT l=l:=by
 induction l with
 | nil=>rfl
 | cons b l ih=>simp [qD,tlD,ih]
private theorem qda (l:Q0):qD tlD (fun _=>Z) UU l=l.tail:=by
 cases l with
 | nil=>rfl
 | cons b l=>simp [qD,tlD,qdw]
lemma wV:
 Q6 (fun x:Q0=>x) (fun x:Q0=>x)
  (fun s:Q0=>s.tail):=
 yJ _ _ _ tlD (fun _=>Z) UU (fun s=>(qda s).symm)
lemma yp (l:Q0):
 Q6 (fun x:Q0=>x) (fun x:Q0=>x)
  (fun _:Q0=>l):=
 yO l
lemma qdi:
 Q6 encodePair (fun x:Q0=>x)
  (fun p:Q0×Q0=>uk p.1 p.2):=
 j7 wc (fun _=>rfl)
lemma zz:
 Q6 (fun x:Q0=>x) (fun x:Q0=>x)
  (fun s:Q0=>(Q9 s).1):=
 j7 (qG wH qdL) (fun _=>rfl)
lemma zA:
 Q6 (fun x:Q0=>x) (fun x:Q0=>x)
  (fun s:Q0=>(Q9 s).2):=
 j7 (qG wH qdM) (fun _=>rfl)
lemma y9 {u v:Q0→Q0}
 (hu:Q6 (fun x:Q0=>x) (fun x:Q0=>x) u)
 (hv:Q6 (fun x:Q0=>x) (fun x:Q0=>x) v):
 Q6 (fun x:Q0=>x) (fun x:Q0=>x)
  (fun s=>u s++v s):=
 j7 (qG (yI hu hv) jF) (fun _=>rfl)
lemma qy {u v:Q0→Q0}
 (hu:Q6 (fun x:Q0=>x) (fun x:Q0=>x) u)
 (hv:Q6 (fun x:Q0=>x) (fun x:Q0=>x) v):
 Q6 (fun x:Q0=>x) (fun x:Q0=>x)
  (fun s=>qv (u s) (v s)):=
 j7 (qG (yI hu hv) qcH) (fun _=>rfl)
lemma ja {u v:Q0→Q0}
 (hu:Q6 (fun x:Q0=>x) (fun x:Q0=>x) u)
 (hv:Q6 (fun x:Q0=>x) (fun x:Q0=>x) v):
 Q6 (fun x:Q0=>x) (fun x:Q0=>x)
  (fun s=>uk (u s) (v s)):=
 j7 (qG (yI hu hv) qdi) (fun _=>rfl)
lemma qbX {f a b:Q0→Q0}
 (hf:Q6 (fun x:Q0=>x) (fun x:Q0=>x) f)
 (ha:Q6 (fun x:Q0=>x) (fun x:Q0=>x) a)
 (hb:Q6 (fun x:Q0=>x) (fun x:Q0=>x) b):
 Q6 (fun x:Q0=>x) (fun x:Q0=>x)
  (fun s=>sel (f s) (a s) (b s)):=by
 have h1:=qG (yI hf ha) jk;have h2:=qG (yI hf hb) qan;refine j7 (y9 h1 h2) ?_
 intro s;by_cases h:f s=[]<;>simp [sel,h]
lemma wG {g cnt arg:Q0→Q0}
 (hg:Q6 (fun x:Q0=>x) (fun x:Q0=>x) g)
 (hgl:∀ s,(g s).length≤ s.length)
 (hcnt:Q6 (fun x:Q0=>x) (fun x:Q0=>x) cnt)
 (harg:Q6 (fun x:Q0=>x) (fun x:Q0=>x) arg):
 Q6 (fun x:Q0=>x) (fun x:Q0=>x)
  (fun s=>g^[(cnt s).length] (arg s)):=by
 obtain ⟨c⟩:=hg
 have hI:Q6 encodePair (fun x:Q0=>x)
  (fun p:Q0×Q0=>g^[p.2.length] p.1):=
  jE.uB g c 0 (fun y=>by simpa using hgl y)
 exact j7 (qG (yI harg hcnt) hI) (fun _=>rfl)
end Lib.ve
end Scope
section Scope
namespace Lib.ve
open PEqualNP.Library Lib.qC
private theorem qcF {f f':Q0→Q0} (h:Lib.qF f) (e:∀ a,f a=f' a):Lib.qF f':=by obtain rfl:f=f':=funext e;exact h
lemma qbV {f:Q0→Q0} (hf:Lib.qF f):Lib.qF (fun y=>hd (f y)):=qG hf qet
lemma j6 {f:Q0→Q0} (hf:Lib.qF f):Lib.qF (fun y=>(f y).tail):=qG hf wV
lemma qZ {f:Q0→Q0} (hf:Lib.qF f):
 Lib.qF (fun y=>(Q9 (f y)).1):=qG (g:=fun s=>(Q9 s).1) hf zz
lemma qo {f:Q0→Q0} (hf:Lib.qF f):
 Lib.qF (fun y=>(Q9 (f y)).2):=qG (g:=fun s=>(Q9 s).2) hf zA
lemma yB (b:Va) {f:Q0→Q0} (hf:Lib.qF f):
 Lib.qF (fun y=>b::f y):=
 qcF (y9 (yp [b]) hf) (fun _=>rfl)
end Lib.ve
end Scope
section Scope
namespace Lib.j4
open PEqualNP.Library Lib.qC Lib.ve
lemma zk {f f':Q0→Q0} (h:Lib.qF f) (e:∀ a,f a=f' a):
 Lib.qF f':=by
 obtain rfl:f=f':=funext e;exact h
lemma u9 {g cnt arg:Q0→Q0} (hg:Lib.qF g)
 (m:Q0→ℕ) (a:ℕ) (hm:∀ y,m (g y)≤ m y)
 (hgl:∀ y,(g y).length≤y.length+m y) (ha:∀ y,m y≤a*y.length+a)
 (hcnt:Lib.qF cnt) (harg:Lib.qF arg):
 Lib.qF (fun s=>g^[(cnt s).length] (arg s)):=by
 obtain ⟨c⟩:=hg
 exact zk (qG (yI harg hcnt) (jE.jw g c m a hm hgl ha))
  (fun _=>rfl)
def tk (p w:Q0):Q0:=(Q9 (uk p [UT]++UU::w)).1
lemma qa1 (p w:Q0):tk p w=w.take p.length:=by
 have h1:(uk p [UT]++UU::w).takeWhile id=un p.length:=by simp [uk,un]
 have h2:(uk p [UT]++UU::w).dropWhile id=UU::w:=by simp [uk,un]
 simp [tk,Q9,h1,h2,un]
lemma qaI (p w:Q0):(tk p w).length≤p.length:=by rw [qa1,List.length_take];exact Nat.min_le_left _ _
lemma qa8 {p w:Q0→Q0} (hp:Lib.qF p) (hw:Lib.qF w):
 Lib.qF (fun s=>tk (p s) (w s)):=
 qZ (y9 (ja hp (yp [UT])) (yB UU hw))
def uL (f:Q0→Q0) (y:Q0):Q0:=qv (Q9 y).1 (qv (Q9 (Q9 y).2).1.tail (qv (Q9 (Q9 (Q9 y).2).2).1 (tk (Q9 y).1 (f (qv (Q9 (Q9 y).2).1.tail (Q9 (Q9 (Q9 y).2).2).1))++(Q9 (Q9 (Q9 y).2).2).2)))
lemma qcG {f:Q0→Q0} (hf:Lib.qF f):Lib.qF (uL f):=by have h1:Lib.qF (fun y=>(Q9 y).1):=zz;have h2:Lib.qF (fun y=>(Q9 y).2):=zA;have hr:=j6 (qZ h2);have h3:=qo h2;have h0:=qZ h3;have h4:=qo h3;exact qy h1 (qy hr (qy h0 (y9 (qa8 h1 (qG (qy hr h0) hf)) h4)))
lemma qbI (f:Q0→Q0) (pad r arg acc:Q0):
 uL f (qv pad (qv r (qv arg acc)))=
  qv pad (qv r.tail (qv arg (tk pad (f (qv r.tail arg))++acc))):=by
 simp only [uL,qk]
lemma qaT (f:Q0→Q0) (y:Q0):
 (Q9 (uL f y)).1.length+3≤(Q9 y).1.length+3:=by
 simp only [uL,qk];exact le_rfl
lemma qbp (f:Q0→Q0) (y:Q0):
 (uL f y).length≤y.length+((Q9 y).1.length+3):=by
 have h1:=yE y;have h2:=yE (Q9 y).2;have h3:=yE (Q9 (Q9 y).2).2
 have h4:=qaI (Q9 y).1 (f (qv (Q9 (Q9 y).2).1.tail
       (Q9 (Q9 (Q9 y).2).2).1))
 have h5:(Q9 (Q9 y).2).1.tail.length≤(Q9 (Q9 y).2).1.length:=by simp
 simp only [uL,zW,Zg];omega
lemma qck (f:Q0→Q0) (pad arg:Q0) (n:ℕ)
 (hpad:∀ i<n,(f (qv (un i) arg)).length≤pad.length) (acc:Q0):
 (uL f)^[n] (qv pad (qv (un n) (qv arg acc)))=
   qv pad (qv [] (qv arg
    ((zg n).flatMap (fun i=>f (qv (un i) arg))++acc))):=by
 induction n generalizing acc with
 | zero=>simp
 | succ n ih=>
   rw [ze,qbI,uT,ZN,qa1,
    vo (hpad n (by omega)),ih (fun i hi=>hpad i (by omega)),
    zP,ZD]
   simp
lemma ka {f cnt arg:Q0→Q0} (hf:Lib.qF f) (hcnt:Lib.qF cnt)
 (harg:Lib.qF arg):
 Lib.qF (fun s=>(zg (cnt s).length).flatMap fun i=>f (qv (un i) (arg s))):=by
 obtain ⟨P,hP⟩:=yV f hf
 have h1:Lib.qF (fun s=>Ze (P.eval (qv (cnt s) (arg s)).length) UT):=qG (qy hcnt harg) (Lib.qes P)
 have hun:Lib.qF (fun s=>uk (cnt s) [UT]):=ja hcnt (yp [UT]);have h0:=qy h1 (qy hun (qy harg (yp [])))
 have hit:=u9 (qcG hf) (fun y=>(Q9 y).1.length+3) 3
  (qaT f) (qbp f)
  (fun y=>by have:=yE y;omega) hcnt h0
 have h2:=qo (qo (qo hit));refine zk h2 (fun s=>?_)
 have e:uk (cnt s) [UT]=un (cnt s).length:=by simp [uk]
 have hb:∀ i<(cnt s).length,(f (qv (un i) (arg s))).length≤
  (Ze (P.eval (qv (cnt s) (arg s)).length) UT).length:=by
  intro i hi;rw [Yj];refine (hP _).trans (y7 P ?_)
  rw [zW,zW,za];omega
 show (Q9 (Q9 (Q9 ((uL f)^[(cnt s).length] (qv _ (qv (uk (cnt s) [UT]) (qv (arg s) []))))).2).2).2=_;rw [e,qck f _ (arg s) (cnt s).length hb,qk,qk,qk];simp
end Lib.j4
end Scope
namespace Lib.R
open PEqualNP.Library Lib.qC Lib.ve Lib.j4
def zn (v:Q1):Q0:=v.flatMap (fun a=>UU::un a)
def dbl (w:Q0):Q0:=w.flatMap (fun b=>[UT,b])
def zR (S:Q2):Q0:=S.flatMap (fun v=>UU::dbl (zn v))
def yx:Q0→ℕ×Q1
 | []=>(0,[])
 | true::r=>((yx r).1+1,(yx r).2)
 | false::r=>(0,(yx r).1::(yx r).2)
def vK (w:Q0):Q1:=(yx w).2
def dr:Q0→Q0×UV (Q0)
 | []=>([],[])
 | false::r=>(([]:Q0),(dr r).1::(dr r).2)
 | true::b::r=>(b::(dr r).1,(dr r).2)
 | [UT]=>([],[])
def ko (w:Q0):Q2:=(dr w).2.map vK
@[local simp] theorem qfs:zn []=[]:=rfl
@[local simp] theorem wu (a:ℕ) (v:Q1):zn (a::v)=UU::(un a++zn v):=rfl
@[local simp] theorem qft (v w:Q1):zn (v++w)=zn v++zn w:=by simp [zn]
@[local simp] theorem qfp:dbl []=[]:=rfl
@[local simp] theorem qb3 (b:Va) (w:Q0):dbl (b::w)=UT::b::dbl w:=rfl
@[local simp] theorem qfq:zR []=[]:=rfl
@[local simp] theorem ju (v:Q1) (S:Q2):
   zR (v::S)=UU::(dbl (zn v)++zR S):=rfl
@[local simp] theorem qfr (S T:Q2):zR (S++T)=zR S++zR T:=by simp [zR]
lemma qdQ (a:ℕ) (w:Q0):yx (un a++w)=((yx w).1+a,(yx w).2):=by
 induction a with
 | zero=>rfl
 | succ a ih=>simp only [uT,Yd,yx,ih,Nat.add_assoc]
lemma zU (v:Q1):vK (zn v)=v:=by
 have:∀ v,yx (zn v)=(0,v):=by
  intro v;induction v with
  | nil=>rfl
  | cons a v ih=>simp [yx,qdQ,ih]
 simp [vK,this]
lemma qdP (w:Q0):un (yx w).1++zn (yx w).2=w:=by
 induction w with
 | nil=>rfl
 | cons b w ih=>cases b<;>simp [yx,uT,ih]
lemma qba (w:Q0):zn (vK w)=w.dropWhile id:=by
 induction w with
 | nil=>rfl
 | cons b w ih=>
   cases b
   · simpa [vK,yx] using qdP w
   · simpa [vK,yx] using ih
lemma qdO (x w:Q0):dr (dbl x++w)=(x++(dr w).1,(dr w).2):=by
 induction x with
 | nil=>rfl
 | cons b x ih=>simp [dr,ih]
lemma yl (S:Q2):ko (zR S)=S:=by
 have:∀ S,dr (zR S)=([],S.map zn):=by
  intro S;induction S with
  | nil=>rfl
  | cons v S ih=>simp [dr,qdO,ih]
 simp [ko,this,Function.comp_def,zU]
def qi (f:Q0→ℕ):Prop:=Lib.qF (fun s=>un (f s))
def qS (f:Q0→Q1):Prop:=Lib.qF (fun s=>zn (f s))
def LLR (f:Q0→Q2):Prop:=Lib.qF (fun s=>zR (f s))
lemma wq {Q:Type} [Fintype Q] (δ:Q→Va→Q×UZ Va) (fin:Q→UZ Va)
 (q:Q):Lib.qF (qD δ fin q):=yJ _ _ _ δ fin q (fun _=>rfl)
lemma qcI {Q:Type} [Fintype Q] (δ:Q→Va→Q×UZ Va×UZ Va)
 (fin:Q→UZ Va) (q:Q):Lib.qF (z6 δ fin q):=
 uA _ _ _ δ fin q (fun _=>rfl)
lemma qbb (φ:Va→UZ Va):Lib.qF (fun w=>w.filterMap φ):=
 zk (wq (fun (_:Unit) b=>((),φ b)) (fun _=>Z) ()) (fun w=>by
  induction w with
  | nil=>rfl
  | cons b l ih=>simp only [qD];rw [ih];cases h:φ b<;>simp [h])
lemma qex {Q:Type} (δ:Q→Va→Q×UZ Va) (q:Q) (l:Q0):
 (qD δ (fun _=>Z) q l).length≤l.length:=by
 induction l generalizing q with
 | nil=>simp [qD]
 | cons a l ih=>
   simp only [qD,Zg,qI];have:=ih (δ q a).1
   cases (δ q a).2<;>simp<;>omega
lemma qbd {Q:Type} (δ:Q→Va→Q×UZ Va) (fin:Q→UZ Va) (q q':Q)
 (h1:δ q UT=(q',Z)) (h2:∀ b,δ q' b=(q,Z)) (x y:Q0):
 qD δ fin q (dbl x++y)=qD δ fin q y:=by
 induction x with
 | nil=>rfl
 | cons b x ih=>simp only [qb3,Yd,qD,h1,h2];simpa using ih
lemma qa9:Lib.qF dbl:=
 zk (qcI (fun (_:Unit) b=>((),J UT,J b)) (fun _=>Z) ()) (fun w=>by
  induction w with
  | nil=>rfl
  | cons b l ih=>simp only [z6];rw [ih];rfl)
def wt:Va→Va→Va×UZ Va
 | false,UT=>(UU,Z)
 | false,UU=>(UT,J UU)
 | true,b=>(UT,J b)
lemma qbY:Lib.qF (fun l=>l.dropWhile id):=by
 have ht:∀ l,qD wt (fun _=>Z) UT l=l:=by
  intro l;induction l with
  | nil=>rfl
  | cons b l ih=>simp [qD,wt,ih]
 refine zk (wq wt (fun _=>Z) UU) (fun l=>?_)
 induction l with
 | nil=>rfl
 | cons b l ih=>cases b<;>simp [qD,wt,ih,ht]
lemma qbe (x:ℕ) (w:Q0):Q9 (un x++UU::w)=(w.take x,w.drop x):=by
 have h1:(un x++UU::w).takeWhile id=un x:=by simp [un]
 have h2:(un x++UU::w).dropWhile id=UU::w:=by simp [un]
 simp [Q9,h1,h2]
lemma qeB (l:Q0):hd l=un (l.takeWhile id).length:=by
 induction l with
 | nil=>rfl
 | cons b l ih=>
   cases b
   · simp [hd,un]
   · simp only [hd,Ui,id_eq,↓reduceIte,qI,un,Uj] at ih ⊢;exact congrArg (UT::·) ih
lemma qcJ {α:Type} (l:UV α) (i:ℕ) (d:α):(l.drop i).headD d=l.getD i d:=by
 induction l generalizing i with
 | nil=>simp
 | cons a l ih=>cases i<;>simp
lemma qb4 {α:Type} (E:UV α→Q0) (f:Q0→Q0)
 (hf:∀ S,f (E S)=E S.tail) (n:ℕ) (S:UV α):f^[n] (E S)=E (S.drop n):=by
 induction n generalizing S with
 | zero=>rfl
 | succ n ih=>rw [ze,hf,ih,List.drop_tail]
def jb (g:Q0→Q0) (y:Q0):Q0:=qv (Q9 y).1 (tk (Q9 y).1 (g (Q9 y).2))
lemma qeu (g:Q0→Q0) (y:Q0):
 (Q9 (jb g y)).1.length+1≤(Q9 y).1.length+1:=by
 simp [jb,qk]
lemma qev (g:Q0→Q0) (y:Q0):
 (jb g y).length≤y.length+((Q9 y).1.length+1):=by
 have h1:=yE y;have h2:=qaI (Q9 y).1 (g (Q9 y).2);simp only [jb,zW];omega
lemma qew (y:Q0):(Q9 y).1.length+1≤1*y.length+1:=by have:=yE y;omega
lemma qdN (g:Q0→Q0) (pad y:Q0) (n:ℕ)
 (h:∀ i≤n,(g^[i] y).length≤pad.length):
 (jb g)^[n] (qv pad y)=qv pad (g^[n] y):=by
 induction n with
 | zero=>rfl
 | succ n ih=>
   rw [qM (jb g),ih (fun i hi=>h i (by omega)),
    qM g]
   simp only [jb,qk,qa1];have:=h (n+1) le_rfl;rw [qM] at this;rw [vo this]
lemma qaP {g cnt arg:Q0→Q0} (hg:Lib.qF g) (hcnt:Lib.qF cnt)
 (harg:Lib.qF arg) (P:Q5)
 (hb:∀ s,∀ i≤(cnt s).length,(g^[i] (arg s)).length≤P.eval s.length):
 Lib.qF (fun s=>g^[(cnt s).length] (arg s)):=by
 have hG:Lib.qF (jb g):=qy zz (qa8 zz (qG zA hg))
 have hit:=u9 hG (fun y=>(Q9 y).1.length+1) 1 (qeu g) (qev g) qew
  hcnt (qy (Lib.qes P) harg)
 exact zk (qo hit) (fun s=>by rw [qdN g _ _ _ (fun i hi=>by simpa using hb s i hi),qk])
lemma y6 {F init cnt:Q0→Q0} (hF:Lib.qF F) (hi:Lib.qF init)
 (hc:Lib.qF cnt) (P:Q5)
 (hb:∀ s,∀ i≤(cnt s).length,
   ((fun a=>F (qv a s))^[i] (init s)).length≤P.eval s.length):
 Lib.qF (fun s=>(fun a=>F (qv a s))^[(cnt s).length] (init s)):=by
 have e:∀ s i a,(fun y=>qv (F y) (Q9 y).2)^[i] (qv a s)=
  qv ((fun a=>F (qv a s))^[i] a) s:=by
  intro s i;induction i with
  | zero=>intro a;rfl
  | succ i ih=>intro a;simp only [ze,qk,ih]
 have h:=qaP (qy hF zA) hc (qy hi yP)
  (Polynomial.C 2*P+Polynomial.X+Polynomial.C 1) (fun s i hi=>by rw [e,zW];have:=hb s i hi;simp only [zO,z9,vT,ZO];omega)
 exact zk (qZ h) (fun s=>by rw [e,qk])
lemma qdT (F:Q0→Q0) (φ:ℕ→ℕ) (s:Q0)
 (hF:∀ x,F (qv (un x) s)=un (φ x)):
 ∀ i x,(fun a=>F (qv a s))^[i] (un x)=un (φ^[i] x):=by
 intro i;induction i with
 | zero=>intro x;rfl
 | succ i ih=>intro x;simp only [ze,hF,ih]
lemma jc {φ:Q0→ℕ→ℕ} {x0 n:Q0→ℕ}
 (hφ:qi (fun t=>φ (Q9 t).2 (Q9 t).1.length)) (hx:qi x0) (hn:qi n)
 (P:Q5) (hb:∀ s,∀ i≤n s,(φ s)^[i] (x0 s)≤P.eval s.length):
 qi (fun s=>(φ s)^[n s] (x0 s)):=by
 have e:∀ s i x,(fun a=>un (φ (Q9 (qv a s)).2 (Q9 (qv a s)).1.length))^[i]
  (un x)=un ((φ s)^[i] x):=fun s=>
  qdT (fun t=>un (φ (Q9 t).2 (Q9 t).1.length)) (φ s) s
   (fun x=>by simp only [qk,za])
 have h:=y6 (F:=fun t=>un (φ (Q9 t).2 (Q9 t).1.length))
  (init:=fun s=>un (x0 s)) (cnt:=fun s=>un (n s)) hφ hx hn P
  (fun s i hi=>by rw [e,za];exact hb s i (by simpa using hi))
 exact zk h (fun s=>by rw [za,e])
lemma qb1 (C:ℕ→Prop) [DecidablePred C] (i:ℕ):
 (fun q=>if C q then q else q+1)^[i] 0≤ i:=by
 induction i with
 | zero=>exact le_rfl
 | succ i ih=>rw [qM];split_ifs<;>omega
lemma qb2 (C:ℕ→Prop) [DecidablePred C] (m:ℕ) (hC:∀ q,C q↔m<q+1) (i:ℕ):
 (fun q=>if C q then q else q+1)^[i] 0=min i m:=by
 induction i with
 | zero=>simp
 | succ i ih=>
   rw [qM,ih];split_ifs with h
   · have:=(hC _).1 h;omega
   · have:=mt (hC _).2 h;omega
lemma w4 {a:Q0→ℕ} (ha:qi a):∃ P:Q5,∀ s,a s≤P.eval s.length:=by obtain ⟨P,hP⟩:=yV _ ha;exact ⟨P,fun s=>by simpa using hP s⟩
lemma qb5 (n:ℕ) (x y:Q0):sel (un n) x y=if n=0 then x else y:=by cases n<;>simp [sel,un]
lemma qb (k:ℕ):qi (fun _=>k):=yp (un k)
lemma yY {p:Q0→Q0} (hp:Lib.qF p):qi (fun s=>(p s).length):=zk (ja hp (yp [UT])) (fun s=>by simp [uk])
lemma q9 {a b:Q0→ℕ} (ha:qi a) (hb:qi b):qi (fun s=>a s+b s):=zk (y9 ha hb) (fun s=>by simp only [un,List.replicate_add])
lemma yj {a b:Q0→ℕ} (ha:qi a) (hb:qi b):qi (fun s=>a s-b s):=
 zk (qo (y9 hb (yB UU ha))) (fun s=>by rw [qbe];simp [un])
lemma vn {a b:Q0→ℕ} (ha:qi a) (hb:qi b):qi (fun s=>a s*b s):=zk (ja ha hb) (fun s=>by simp [uk])
lemma qb0 {a b:Q0→ℕ} {x y:Q0→Q0} (ha:qi a) (hb:qi b)
 (hx:Lib.qF x) (hy:Lib.qF y):Lib.qF (fun s=>if a s<b s then x s else y s):=
 zk (qbX (yj hb ha) hy hx) (fun s=>by
  dsimp only;rw [qb5];by_cases h:a s<b s
  · simp only [h,↓reduceIte,show ¬ b s-a s=0 by omega,↓reduceIte]
  · simp only [h,↓reduceIte,show b s-a s=0 by omega,↓reduceIte])
lemma qbZ {a b:Q0→ℕ} {x y:Q0→Q0} (ha:qi a) (hb:qi b)
 (hx:Lib.qF x) (hy:Lib.qF y):Lib.qF (fun s=>if a s=b s then x s else y s):=
 zk (qbX (q9 (yj ha hb) (yj hb ha)) hx hy) (fun s=>by
  dsimp only;rw [qb5];by_cases h:a s=b s
  · simp only [h,↓reduceIte,show b s-b s+(b s-b s)=0 by omega]
  · simp only [h,↓reduceIte,show ¬ a s-b s+(b s-a s)=0 by omega])
lemma kz {a b x y:Q0→ℕ} (ha:qi a) (hb:qi b) (hx:qi x) (hy:qi y):
 qi (fun s=>if a s<b s then x s else y s):=
 zk (qb0 ha hb hx hy) (fun s=>by dsimp only;split_ifs<;>rfl)
lemma z5 {a b x y:Q0→ℕ} (ha:qi a) (hb:qi b) (hx:qi x) (hy:qi y):
 qi (fun s=>if a s=b s then x s else y s):=
 zk (qbZ ha hb hx hy) (fun s=>by dsimp only;split_ifs<;>rfl)
lemma qs:qi (fun t=>(Q9 t).1.length):=yY zz
lemma qz {a:Q0→ℕ} (ha:qi a):qi (fun t=>a (Q9 t).2):=by
 unfold qi at*
 exact qG (f:=fun t=>(Q9 t).2) (g:=fun s=>un (a s)) zA ha
lemma uo {a b:Q0→ℕ} (ha:qi a) (hb:qi b):qi (fun s=>a s/b s):=by
 obtain ⟨P,hP⟩:=w4 ha
 have hφ:=kz (qz ha) (vn (q9 qs (qb 1)) (qz hb)) qs
  (q9 qs (qb 1))
 have h:=jc (φ:=fun s q=>if a s<(q+1)*b s then q else q+1) hφ
  (qb 0) ha P (fun s i hi=>(qb1 _ i).trans (hi.trans (hP s)))
 refine zk (z5 hb (qb 0) (qb 0) h) (fun s=>?_)
 dsimp only;by_cases h0:b s=0
 · simp [h0]
 · simp only [h0,↓reduceIte]
   rw [qb2 (fun q=>a s<(q+1)*b s) (a s/b s)
    (fun q=>(yg (Nat.pos_of_ne_zero h0)).symm) (a s),
    min_eq_right (Nat.div_le_self _ _)]
lemma qbt {a b:Q0→ℕ} (ha:qi a) (hb:qi b):qi (fun s=>a s % b s):=zk (yj ha (vn hb (uo ha hb))) (fun s=>by dsimp only;rw [Nat.mod_eq_sub_mul_div])
lemma qbc (i x:ℕ):(fun x=>x/2)^[i] x=x/2^i:=by
 induction i generalizing x with
 | zero=>simp
 | succ i ih=>rw [ze,ih,Nat.div_div_eq_div_mul,pow_succ']
lemma qaB {a b:Q0→ℕ} (ha:qi a) (hb:qi b):
 qi (fun s=>a s/2^b s):=by
 obtain ⟨P,hP⟩:=w4 ha
 have h:=jc (φ:=fun _ x=>x/2) (uo qs (qb 2)) ha hb P
  (fun s i _=>by rw [qbc];exact (Nat.div_le_self _ _).trans (hP s))
 exact zk h (fun s=>by dsimp only;rw [qbc])
lemma qaG {a:Q0→ℕ} (ha:qi a):qi (fun s=>(a s).log2):=by
 obtain ⟨P,hP⟩:=w4 ha
 have hφ:=kz (qaB (qz ha) (q9 qs (qb 1))) (qb 1)
  qs (q9 qs (qb 1))
 have h:=jc (φ:=fun s q=>if a s/2^(q+1)<1 then q else q+1) hφ
  (qb 0) ha P (fun s i hi=>(qb1 _ i).trans (hi.trans (hP s)))
 refine zk h (fun s=>?_)
 dsimp only
 rw [qb2 (fun q=>a s/2^(q+1)<1) (a s).log2 (fun q=>?_) (a s),
  min_eq_right (Nat.log2_le_self _)]
 rcases Nat.eq_zero_or_pos (a s) with h0|h0
 · simp [h0]
 · rw [yg (by positivity),one_mul,Nat.log2_lt h0.ne']
lemma qbu {a b:Q0→ℕ} (ha:qi a) (hb:qi b):
 qi (fun s=>if (a s).testBit (b s) then 1 else 0):=
 zk (qbt (qaB ha hb) (qb 2)) (fun s=>by dsimp only;rw [UE];rcases UF (a s/2^b s) with h|h<;>simp [h])
lemma qcK (i:ℕ):(fun x=>x+x)^[i] 1=2^i:=by
 induction i with
 | zero=>rfl
 | succ i ih=>rw [qM,ih,pow_succ];omega
lemma qcZ {b:Q0→ℕ} (hb:qi b) (P:Q5)
 (hP:∀ s,2^b s≤P.eval s.length):qi (fun s=>2^b s):=by
 have h:=jc (φ:=fun _ x=>x+x) (q9 qs qs) (qb 1) hb P
  (fun s i hi=>by rw [qcK];exact (Yk (by norm_num) hi).trans (hP s))
 exact zk h (fun s=>by dsimp only;rw [qcK])
lemma jG {a b:Q0→ℕ} {x y:Q0→Q0} (ha:qi a) (hb:qi b)
 (hx:Lib.qF x) (hy:Lib.qF y):Lib.qF (fun s=>if a s<b s then x s else y s):=
 qb0 ha hb hx hy
lemma yQ {a b:Q0→ℕ} {x y:Q0→Q0} (ha:qi a) (hb:qi b)
 (hx:Lib.qF x) (hy:Lib.qF y):Lib.qF (fun s=>if a s=b s then x s else y s):=
 qbZ ha hb hx hy
lemma qdt {p:Q0→Q0} {k:Q0→ℕ} (hp:Lib.qF p) (hk:qi k):
 qi (fun s=>if (p s).getD (k s) UU then 1 else 0):=by
 have h:=qG (qa8 (yp [UT]) (qo (y9 hk (yB UU hp))))
  (qbb (fun b=>if b then J UT else Z))
 refine zk h (fun s=>?_)
 simp only [qa1,qbe,Uk];rw [qf,← List.head?_drop]
 rcases (p s).drop (k s) with _|⟨_|_,l⟩<;>simp [un]
lemma qac {p:Q0→Q0} {k:Q0→ℕ} (hp:Lib.qF p) (hk:qi k):
 qi (fun s=>(((p s).drop (k s)).takeWhile id).length):=
 zk (qbV (qo (y9 hk (yB UU hp)))) (fun s=>by rw [qbe];exact qeB _)
lemma vv {p:Q0→Q0} (hp:Lib.qF p):qS (fun s=>vK (p s)):=zk (qG hp qbY) (fun _=>(qba _).symm)
lemma jV:qS (fun _=>[]):=yp []
lemma qT {a:Q0→ℕ} (ha:qi a):qS (fun s=>[a s]):=zk (yB UU ha) (fun s=>by simp)
lemma zI {v w:Q0→Q1} (hv:qS v) (hw:qS w):
 qS (fun s=>v s++w s):=
 zk (y9 hv hw) (fun s=>by simp)
lemma qdR (a:ℕ) (w:Q0):(un a++w).dropWhile id=w.dropWhile id:=by
 induction a with
 | zero=>rfl
 | succ a ih=>simpa [uT] using ih
lemma qdV (v:Q1):(zn v).takeWhile id=[]:=by cases v<;>rfl
lemma qdU (v:Q1):((zn v).tail).dropWhile id=zn v.tail:=by
 cases v with
 | nil=>rfl
 | cons a v=>simp only [wu,ZN,qdR];cases v<;>rfl
lemma qdS (w:Q1):hd (zn w).tail=un (w.headD 0):=by
 cases w with
 | nil=>rfl
 | cons a w=>simp only [wu,ZN,hd,List.headD_cons];rw [UG (by simp [un]),qdV,qX]
lemma qO {v:Q0→Q1} {i:Q0→ℕ} (hv:qS v) (hi:qi i):
 qi (fun s=>(v s).getD (i s) 0):=by
 have h:=wG (g:=fun y=>(y.tail).dropWhile id) (qG wV qbY)
  (fun y=>(List.IsSuffix.length_le (List.dropWhile_suffix (l:=y.tail) id)).trans (by simp))
  hi hv
 exact zk (qbV (j6 h)) (fun s=>by rw [za,qb4 zn (fun y=>(y.tail).dropWhile id) qdU,qdS,qcJ])
lemma vg {v:Q0→Q1} (hv:qS v):qi (fun s=>(v s).length):=by
 have e:∀ v:Q1,(zn v).filterMap (fun b=>if b then Z else J UT)=un v.length:=by
  intro v;induction v with
  | nil=>rfl
  | cons a v ih=>simp only [wu,ZY,ZZ,ih];simp [un,List.filterMap_replicate_of_none,Uj]
 exact zk (qG hv (qbb _)) (fun s=>e _)
lemma zJ {v:Q0→Q1} (hv:qS v):qi (fun s=>(v s).sum):=by
 have e:∀ v:Q1,(zn v).filterMap (fun b=>if b then J UT else Z)=un v.sum:=by
  intro v;induction v with
  | nil=>rfl
  | cons a v ih=>simp only [wu,ZY,ZZ,ih];simp [un]
 exact zk (qG hv (qbb _)) (fun s=>e _)
lemma u1 {A:Q0→Q0} {n:Q0→ℕ} {G:ℕ→Q0→ℕ}
 (hA:Lib.qF A) (hn:qi n) (hG:qi (fun t=>G (Q9 t).1.length (Q9 t).2)):
 qS (fun s=>(zg (n s)).map (fun i=>G i (A s))):=
 zk (ka (yB UU hG) hn hA) (fun s=>by simp [zn,YV,qk])
lemma qdb {A:Q0→Q0} {n:Q0→ℕ} {H:ℕ→Q0→Q1}
 (hA:Lib.qF A) (hn:qi n) (hH:qS (fun t=>H (Q9 t).1.length (Q9 t).2)):
 qS (fun s=>(zg (n s)).flatMap (fun i=>H i (A s))):=
 zk (ka hH hn hA) (fun s=>by simp [zn,List.flatMap_assoc,qk])
def k3:Va→Va→Va×UZ Va
 | false,UT=>(UU,Z)
 | false,UU=>(UT,Z)
 | true,UT=>(UU,J UT)
 | true,UU=>(UT,J UU)
def jt (q:Va):UZ Va:=if q then J UU else Z
lemma qcb {v:Q0→Q1} (hv:qS v):
 Lib.qF (fun s=>(v s).map (fun a=>decide (a≠0))):=by
 have hu:∀ (a:ℕ) w,qD k3 jt UU (un a++w)=qD k3 jt UU w:=by
  intro a w;induction a with
  | zero=>rfl
  | succ a ih=>simpa [uT,qD,k3] using ih
 have e:∀ v:Q1,qD k3 jt UU (zn v)=v.map (fun a=>decide (a≠0))∧
  qD k3 jt UT (zn v)=UU::v.map (fun a=>decide (a≠0)):=by
  intro v;induction v with
  | nil=>exact ⟨rfl,rfl⟩
  | cons a v ih=>
    have key:qD k3 jt UT (un a++zn v)=
     decide (a≠0)::v.map (fun a=>decide (a≠0)):=by
     cases a with
     | zero=>exact ih.2
     | succ a=>simp [uT,qD,k3,hu,ih.1]
    simp [qD,k3,key]
 exact zk (qG hv (wq k3 jt UU)) (fun s=>(e _).1)
def uW:Va×Va×Va→Va→(Va×Va×Va)×UZ Va×UZ Va
 | (_,UU,_),UU=>((UT,UU,UT),J UU,Z)
 | (r,UU,d),UT=>((r,UT,d),Z,Z)
 | (UU,UT,_),_=>((UU,UU,UU),Z,Z)
 | (UT,UT,d),b=>if d&&b then ((UT,UU,UT),Z,Z) else ((UT,UU,UU),J UT,J b)
def w5 (d:Va) (x:Q0):Q0:=if d then x.dropWhile id else x
lemma qez (w:Q0):∀ d,z6 uW (fun _=>Z) (UT,UU,d) w=
 dbl (w5 d (dr w).1)++zR ((dr w).2.map vK):=by
 induction w using dr.induct with
 | case1=>intro d;cases d<;>rfl
 | case2 r ih=>intro d;simp [z6,uW,dr,ih,w5,qba]
 | case3 b r ih=>intro d;cases d<;>cases b<;>simp [z6,uW,dr,ih,w5]
 | case4=>intro d;cases d<;>rfl
lemma qey (w:Q0):z6 uW (fun _=>Z) (UU,UU,UU) w=
 zR (ko w):=by
 induction w using dr.induct with
 | case1=>rfl
 | case2 r ih=>simp [z6,uW,dr,ko,qez,w5,qba]
 | case3 b r ih=>simpa [z6,uW,dr,ko] using ih
 | case4=>rfl
lemma kZ {p:Q0→Q0} (hp:Lib.qF p):LLR (fun s=>ko (p s)):=zk (qG hp (qcI uW (fun _=>Z) (UU,UU,UU))) (fun _=>qey _)
lemma uj:LLR (fun _=>[]):=yp []
lemma uK {v:Q0→Q1} (hv:qS v):LLR (fun s=>[v s]):=zk (yB UU (qG hv qa9)) (fun s=>by simp)
def uv:Va×Va→Va→(Va×Va)×UZ Va
 | (UU,UU),UU=>((UT,UU),J UU)
 | (UU,UU),UT=>((UU,UT),Z)
 | (UU,UT),_=>((UU,UU),Z)
 | (UT,_),b=>((UT,UU),J b)
def uw:Va×Va→Va→(Va×Va)×UZ Va
 | (UU,UU),UU=>((UT,UU),Z)
 | (UU,UU),UT=>((UU,UT),Z)
 | (UU,UT),b=>((UU,UU),J b)
 | (UT,_),_=>((UT,UU),Z)
lemma qeA (S:Q2):
 qD uv (fun _=>Z) (UU,UU) (zR S).tail=zR S.tail:=by
 have hc:∀ x l,qD uv (fun _=>Z) (UT,x) l=l:=by
  intro x l;induction l generalizing x with
  | nil=>rfl
  | cons b l ih=>simp [qD,uv,ih]
 cases S with
 | nil=>rfl
 | cons v S=>
   simp only [ju,ZN];rw [qbd uv _ (UU,UU) (UU,UT) rfl (fun _=>rfl)]
   cases S with
   | nil=>rfl
   | cons w S=>simp [qD,uv,hc]
lemma qeC (S:Q2):
 qD uw (fun _=>Z) (UU,UU) (zR S).tail=zn (S.headD []):=by
 have hd0:∀ x l,qD uw (fun _=>Z) (UT,x) l=[]:=by
  intro x l;induction l generalizing x with
  | nil=>rfl
  | cons b l ih=>simp [qD,uw,ih]
 have hb:∀ x y,qD uw (fun _=>Z) (UU,UU) (dbl x++y)=
  x++qD uw (fun _=>Z) (UU,UU) y:=by
  intro x y;induction x with
  | nil=>rfl
  | cons b x ih=>simp [qD,uw,ih]
 cases S with
 | nil=>rfl
 | cons v S=>
   simp only [ju,ZN,List.headD_cons];rw [hb]
   cases S with
   | nil=>simp [qD]
   | cons w S=>simp [qD,uw,hd0]
lemma vw {S:Q0→Q2} {j:Q0→ℕ} (hS:LLR S) (hj:qi j):
 qS (fun s=>(S s).getD (j s) []):=by
 have h:=wG (g:=fun y=>qD uv (fun _=>Z) (UU,UU) y.tail)
  (qG wV (wq uv _ (UU,UU)))
  (fun y=>(qex _ _ _).trans (by simp)) hj hS
 exact zk (qG (j6 h) (wq uw (fun _=>Z) (UU,UU))) (fun s=>by
  rw [za,qb4 zR (fun y=>qD uv (fun _=>Z) (UU,UU) y.tail)
   qeA,qeC,qcJ])
def w3:Va→Va→Va×UZ Va
 | false,UU=>(UU,J UT)
 | false,UT=>(UT,Z)
 | true,_=>(UU,Z)
lemma vr {S:Q0→Q2} (hS:LLR S):qi (fun s=>(S s).length):=by
 have e:∀ S:Q2,qD w3 (fun _=>Z) UU (zR S)=un S.length:=by
  intro S;induction S with
  | nil=>rfl
  | cons v S ih=>simp only [ju,qD,w3,Ug];rw [qbd w3 _ UU UT rfl (fun _=>rfl),ih];rfl
 exact zk (qG hS (wq w3 _ UU)) (fun s=>e _)
lemma qb8 {A:Q0→Q0} {n:Q0→ℕ} {H:ℕ→Q0→Q1}
 (hA:Lib.qF A) (hn:qi n) (hH:qS (fun t=>H (Q9 t).1.length (Q9 t).2)):
 LLR (fun s=>(zg (n s)).map (fun i=>H i (A s))):=
 zk (ka (yB UU (qG hH qa9)) hn hA) (fun s=>by simp [zR,YV,qk])
lemma qdp {A:Q0→Q0} {n:Q0→ℕ} {H:ℕ→Q0→Q2}
 (hA:Lib.qF A) (hn:qi n) (hH:LLR (fun t=>H (Q9 t).1.length (Q9 t).2)):
 LLR (fun s=>(zg (n s)).flatMap (fun i=>H i (A s))):=
 zk (ka hH hn hA) (fun s=>by simp [zR,List.flatMap_assoc,qk])
lemma vy (v:Q1):(zn v).length=v.length+v.sum:=by
 induction v with
 | nil=>rfl
 | cons a v ih=>simp [ih];omega
lemma kp (S:Q2):
 (zR S).length≤S.length+2*(S.map (fun v=>v.length+v.sum)).sum:=by
 have hd:∀ w,(dbl w).length=2*w.length:=by
  intro w;induction w with
  | nil=>rfl
  | cons b w ih=>simp [ih];omega
 induction S with
 | nil=>simp
 | cons v S ih=>simp only [ju,qI,Zg,hd,vy,Zv,Zo];omega
lemma z8 {a:Q0→ℕ} (ha:qi a):∃ P:Q5,∀ s,a s≤P.eval s.length:=w4 ha
end Lib.R
namespace Lib.qb9
open PEqualNP.Library
def q22 {K:Type} {Γ:K→Type} {Λ σ:Type}:Turing.TM2.Stmt Γ Λ σ→Set (Σ k,Γ k)
 | .push k g q=>Set.range (fun v=>(⟨k,g v⟩:Σ k,Γ k)) ∪ q22 q
 | .peek _ _ q=>q22 q
 | .pop _ _ q=>q22 q
 | .load _ q=>q22 q
 | .branch _ q₁ q₂=>q22 q₁ ∪ q22 q₂
 | .goto _=>∅
 | .halt=>∅
lemma qfh {K:Type} {Γ:K→Type} {Λ σ:Type} [Finite σ]
 (q:Turing.TM2.Stmt Γ Λ σ):(q22 q).Finite:=by
 induction q with
 | push _ _ _ ih=>exact (Set.finite_range _).union ih
 | peek _ _ _ ih=>exact ih
 | pop _ _ _ ih=>exact ih
 | load _ _ ih=>exact ih
 | branch _ _ _ ih₁ ih₂=>exact ih₁.union ih₂
 | goto _=>exact Set.finite_empty
 | halt=>exact Set.finite_empty
def q29 {K:Type} [DecidableEq K] {Γ:K→Type} {Λ σ:Type}
    (T:∀ k,Set (Γ k)):
    ∀ (q:Turing.TM2.Stmt Γ Λ σ),(∀ k s,(⟨k,s⟩:Σ j,Γ j)∈q22 q→s∈T k)→
    Turing.TM2.Stmt (fun k=>{s:Γ k//s∈T k}) Λ σ
 | .push k g q,h=>.push k (fun v=>⟨g v,h k (g v) (zw ⟨v,rfl⟩)⟩)
     (q29 T q (fun j s hs=>h j s (zs hs)))
 | .peek k f q,h=>.peek k (fun v o=>f v (o.map Zq)) (q29 T q h)
 | .pop k f q,h=>.pop k (fun v o=>f v (o.map Zq)) (q29 T q h)
 | .load a q,h=>.load a (q29 T q h)
 | .branch f q₁ q₂,h=>.branch f
     (q29 T q₁ (fun j s hs=>h j s (zw hs)))
     (q29 T q₂ (fun j s hs=>h j s (zs hs)))
 | .goto f,_=>.goto f
 | .halt,_=>.halt
def q67 {K:Type} {Γ:K→Type} {Λ σ:Type} (T:∀ k,Set (Γ k))
    (cfg:Turing.TM2.Cfg (fun k=>{s:Γ k//s∈T k}) Λ σ):Turing.TM2.Cfg Γ Λ σ:=
 ⟨cfg.l,cfg.var,fun k=>(cfg.stk k).map Zq⟩
lemma qfj {K:Type} {Γ:K→Type} {Λ σ:Type} (T:∀ k,Set (Γ k)):
 Function.Injective (q67 (Λ:=Λ) (σ:=σ) T):=by
 rintro ⟨l₁,v₁,S₁⟩ ⟨l₂,v₂,S₂⟩ h;simp only [q67,Turing.TM2.Cfg.mk.injEq] at h;obtain ⟨rfl,rfl,hS⟩:=h;congr 1
 funext k
 exact List.map_injective_iff.mpr Subtype.val_injective (congrFun hS k)
lemma q84 {K:Type} [DecidableEq K] {Γ:K→Type} (T:∀ k,Set (Γ k))
 (S:∀ k,UV {s:Γ k//s∈T k}) (k:K) (l:UV {s:Γ k//s∈T k}):
 (fun j=>(update S k l j).map Zq)=
   update (fun j=>(S j).map Zq) k (l.map Zq):=by
 funext j
 by_cases h:j=k
 · subst h;simp
 · simp [h]
lemma qfi {K:Type} [DecidableEq K] {Γ:K→Type} {Λ σ:Type}
 (T:∀ k,Set (Γ k)) (q:Turing.TM2.Stmt Γ Λ σ)
 (hq:∀ k s,(⟨k,s⟩:Σ j,Γ j)∈q22 q→s∈T k)
 (v:σ) (S:∀ k,UV {s:Γ k//s∈T k}):
 q67 T (Turing.TM2.stepAux (q29 T q hq) v S)=
  Turing.TM2.stepAux q v (fun k=>(S k).map Zq):=by
 induction q generalizing v S with
 | push k g q ih=>simp only [q29,Turing.TM2.stepAux];rw [ih,q84];rfl
 | peek k f q ih=>simp only [q29,Turing.TM2.stepAux];exact (ih hq _ _).trans (by rw [List.head?_map])
 | pop k f q ih=>simp only [q29,Turing.TM2.stepAux];exact (ih hq _ _).trans (by rw [q84,List.head?_map,List.map_tail])
 | load a q ih=>simp only [q29,Turing.TM2.stepAux];exact ih hq (a v) S
 | branch f q₁ q₂ ih₁ ih₂=>
   simp only [q29,Turing.TM2.stepAux]
   cases f v
   · exact ih₂ _ v S
   · exact ih₁ _ v S
 | goto f=>rfl
 | halt=>rfl
end Lib.qb9
namespace Lib.qb9
open PEqualNP.Library
lemma qaL (c:Turing.TM2ComputableAux Va Va):
 ∃ M:Turing.TM2ComputableAux Va Va,(∀ i,Finite (M.tm.Γ i))∧
   ∀ (x y:Q0) (t:ℕ),
     Nonempty (Turing.TM2OutputsInTime c.tm (x.map c.inputAlphabet.invFun) (J (y.map c.outputAlphabet.invFun)) t)→
     Nonempty (Turing.TM2OutputsInTime M.tm (x.map M.inputAlphabet.invFun)
      (J (y.map M.outputAlphabet.invFun)) t):=by
 classical
 let _:DecidableEq c.tm.K:=c.tm.kDecidableEq;let _:Fintype c.tm.K:=c.tm.kFin;let _:Fintype c.tm.Λ:=c.tm.ΛFin;let _:Fintype c.tm.σ:=c.tm.σFin;let _:Fintype (c.tm.Γ c.tm.k₀):=c.tm.Γk₀Fin
 let T:∀ k:c.tm.K,Set (c.tm.Γ k):=fun k=>{s|k=c.tm.k₀∨k=c.tm.k₁∨(⟨k,s⟩:Σ j,c.tm.Γ j)∈⋃ l:c.tm.Λ,q22 (c.tm.m l)}
 let e₀:{s:c.tm.Γ c.tm.k₀//s∈T c.tm.k₀} ≃ c.tm.Γ c.tm.k₀:=
  { toFun:=Zq,invFun:=fun s=>⟨s,zw rfl⟩,
    left_inv:=fun _=>rfl,right_inv:=fun _=>rfl}
 let e₁:{s:c.tm.Γ c.tm.k₁//s∈T c.tm.k₁} ≃ c.tm.Γ c.tm.k₁:=
  { toFun:=Zq,invFun:=fun s=>⟨s,zs (zw rfl)⟩,
    left_inv:=fun _=>rfl,right_inv:=fun _=>rfl}
 let hΓ0Fin:Fintype {s:c.tm.Γ c.tm.k₀//s∈T c.tm.k₀}:=Fintype.ofEquiv _ e₀.symm
 let tm':Turing.FinTM2:=
  { K:=c.tm.K,kDecidableEq:=c.tm.kDecidableEq,kFin:=c.tm.kFin,
    k₀:=c.tm.k₀,k₁:=c.tm.k₁,
    Γ:=fun k=>{s:c.tm.Γ k//s∈T k},
    Λ:=c.tm.Λ,main:=c.tm.main,ΛFin:=c.tm.ΛFin,
    σ:=c.tm.σ,initialState:=c.tm.initialState,σFin:=c.tm.σFin,
    Γk₀Fin:=hΓ0Fin,
    m:=fun l=>q29 T (c.tm.m l) (fun k s hs=>zs (zs (Set.mem_iUnion.mpr ⟨l,hs⟩)))}
 have h8:∀ j:tm'.K,Finite (tm'.Γ j):=by
  intro j;by_cases h0:j=c.tm.k₀
  · subst h0;exact Finite.of_fintype _
  · by_cases h1:j=c.tm.k₁
    · subst h1;have:Finite (c.tm.Γ c.tm.k₁):=Finite.of_equiv Va c.outputAlphabet.symm;exact Finite.of_equiv _ e₁.symm
    · have h7:(⋃ l:c.tm.Λ,q22 (c.tm.m l)).Finite:=
       Set.finite_iUnion fun l=>qfh (c.tm.m l)
      have:Finite ↥(⋃ l:c.tm.Λ,q22 (c.tm.m l)):=h7.to_subtype
      refine Finite.of_injective (f:=fun x:tm'.Γ j=>
       (⟨⟨j,x.1⟩,by
         rcases x.2 with h|h|h
         · exact (h0 h).elim
         · exact (h1 h).elim
         · exact h⟩:↥(⋃ l:c.tm.Λ,q22 (c.tm.m l)))) ?_
      intro x y hxy;have h1':=congrArg (fun z=>z.1) hxy;exact Za (eq_of_heq (Sigma.mk.inj_iff.mp h1').2)
 have h2:∀ cfg:tm'.Cfg,Option.map (q67 T) (tm'.step cfg)=c.tm.step (q67 T cfg):=by
  rintro ⟨l,v,S⟩
  cases l with
  | none=>rfl
  | some l=>
    change J (q67 T (Turing.TM2.stepAux (q29 T (c.tm.m l) _) v S))=
     J (Turing.TM2.stepAux (c.tm.m l) v (fun k=>(S k).map Zq))
    exact congrArg J (qfi T (c.tm.m l) _ v S)
 have h4:∀ (steps:ℕ) (cfg:tm'.Cfg),
  Option.map (q67 T) ((flip bind tm'.step)^[steps] (J cfg))=
   (flip bind c.tm.step)^[steps] (J (q67 T cfg)):=by
  intro steps;induction steps with
  | zero=>intro cfg;rfl
  | succ steps ih=>
    intro cfg;rw [qM,qM]
    cases hcur:(flip bind tm'.step)^[steps] (J cfg) with
    | none=>have hih:=ih cfg;rw [hcur] at hih;rw [← hih];rfl
    | some cfg'=>have hih:=ih cfg;rw [hcur] at hih;rw [← hih];exact h2 cfg'
 let M:Turing.TM2ComputableAux Va Va:={     tm:=tm',inputAlphabet:=e₀.trans c.inputAlphabet,outputAlphabet:=e₁.trans c.outputAlphabet}
 refine ⟨M,h8,fun x y t ⟨r⟩=>⟨{
  steps:=r.steps
  steps_le_m:=r.steps_le_m
  evals_in_steps:=by
   have h3:=r.evals_in_steps
   have h5:q67 T (Turing.initList tm' (x.map (e₀.trans c.inputAlphabet).invFun))=
    Turing.initList c.tm (x.map c.inputAlphabet.invFun):=by
    simp only [q67,Turing.initList];congr 1;funext k;by_cases hk:k=c.tm.k₀
    · subst hk;dsimp only [tm'];simp only [↓reduceDIte,eq_mpr_eq_cast,cast_eq,Zl];rfl
    · dsimp only [tm'];simp only [hk,↓reduceDIte,List.map_nil]
   have h6:q67 T (Turing.haltList tm' (y.map (e₁.trans c.outputAlphabet).invFun))=
    Turing.haltList c.tm (y.map c.outputAlphabet.invFun):=by
    simp only [q67,Turing.haltList];congr 1;funext k;by_cases hk:k=c.tm.k₁
    · subst hk;dsimp only [tm'];simp only [↓reduceDIte,eq_mpr_eq_cast,cast_eq,Zl];rfl
    · dsimp only [tm'];simp only [hk,↓reduceDIte,List.map_nil]
   apply Option.map_injective (qfj T);rw [h4,h5,h3];exact (congrArg J h6).symm}⟩⟩
end Lib.qb9
namespace Lib.qC.qdG
open Turing PEqualNP.Library Lib.qC
inductive WX
 | I|T|O
 deriving DecidableEq
instance:Fintype WX:=ZP [WX.I,WX.T,WX.O] (fun x=>by cases x<;>simp)
inductive WL
 | l1|l2|l3|l4|l5|l6
 deriving DecidableEq
instance:Fintype WL:=ZP [WL.l1,WL.l2,WL.l3,WL.l4,WL.l5,WL.l6] (fun x=>by cases x<;>simp)
variable (M:FinTM2)
abbrev WΓ:M.K⊕WX→Type
 | inl k=>M.Γ k
 | inr WX.I=>Va
 | inr WX.T=>Va
 | inr WX.O=>Va
abbrev WΛ:Type:=M.Λ⊕WL
abbrev Wσ:Type:=M.σ×UZ Va
variable {M}
def trW:TM2.Stmt M.Γ M.Λ M.σ→TM2.Stmt (WΓ M) (WΛ M) (Wσ M)
 | .push k f q=>.push (inl k) (fun s=>f s.1) (trW q)
 | .peek k f q=>.peek (inl k) (fun s o=>(f s.1 o,s.2)) (trW q)
 | .pop k f q=>.pop (inl k) (fun s o=>(f s.1 o,s.2)) (trW q)
 | .load a q=>.load (fun s=>(a s.1,s.2)) (trW q)
 | .branch f q₁ q₂=>.branch (fun s=>f s.1) (trW q₁) (trW q₂)
 | .goto f=>.goto (fun s=>inl (f s.1))
 | .halt=>.goto (fun _=>inr WL.l3)
variable (M)
def q0 (e₀:Va→M.Γ M.k₀) (e₁:M.Γ M.k₁→Va):
    WΛ M→TM2.Stmt (WΓ M) (WΛ M) (Wσ M)
 | inl l=>trW (M.m l)
 | inr WL.l1=>
   .pop (inr WX.I) (fun s o=>(s.1,o))
     (.branch (fun s=>s.2.isSome)
       (.push (inr WX.T) (fun s=>s.2.getD UU) (.goto fun _=>inr WL.l1))
       (.goto fun _=>inr WL.l2))
 | inr WL.l2=>
   .pop (inr WX.T) (fun s o=>(s.1,o))
     (.branch (fun s=>s.2.isSome)
       (.push (inl M.k₀) (fun s=>e₀ (s.2.getD UU)) (.goto fun _=>inr WL.l2))
       (.goto fun _=>inl M.main))
 | inr WL.l3=>
   .pop (inl M.k₁) (fun s o=>(s.1,o.map e₁))
     (.branch (fun s=>s.2.getD UU)
       (.goto fun _=>inr WL.l4)
       (.goto fun _=>inr WL.l5))
 | inr WL.l4=>
   .pop (inl M.k₁) (fun s o=>(s.1,o.map e₁))
     (.branch (fun s=>s.2.isSome)
       (.push (inr WX.T) (fun s=>s.2.getD UU) (.goto fun _=>inr WL.l4))
       (.goto fun _=>inr WL.l2))
 | inr WL.l5=>
   .pop (inl M.k₁) (fun s o=>(s.1,o.map e₁))
     (.branch (fun s=>s.2.isSome)
       (.push (inr WX.T) (fun s=>s.2.getD UU) (.goto fun _=>inr WL.l5))
       (.goto fun _=>inr WL.l6))
 | inr WL.l6=>
   .pop (inr WX.T) (fun s o=>(s.1,o))
     (.branch (fun s=>s.2.isSome)
       (.push (inr WX.O) (fun s=>s.2.getD UU) (.goto fun _=>inr WL.l6))
       .halt)
def u2 (e₀:Va→M.Γ M.k₀) (e₁:M.Γ M.k₁→Va):FinTM2:=haveI:=M.kFin
 haveI:=M.ΛFin
 haveI:=M.σFin
 { K:=M.K⊕WX
   k₀:=inr WX.I
   k₁:=inr WX.O
   Γ:=WΓ M
   Λ:=WΛ M
   main:=inr WL.l1
   σ:=Wσ M
   initialState:=(M.initialState,Z)
   Γk₀Fin:=inferInstanceAs (Fintype Va)
   m:=q0 M e₀ e₁}
variable {M}
def zt (S:∀ k,UV (M.Γ k)) (i t o:Q0):∀ k,UV (WΓ M k)
 | inl k=>S k
 | inr WX.I=>i
 | inr WX.T=>t
 | inr WX.O=>o
section zt
variable (S:∀ k,UV (M.Γ k)) (i t o:Q0)
lemma yW (k:M.K) (x:UV (M.Γ k)):
 update (zt S i t o) (inl k) x=zt (update S k x) i t o:=by
 letI:=M.kDecidableEq
 funext j
 rcases j with j|j
 · by_cases h:j=k
   · subst h;rw [update_self];show x=update S j x j;rw [update_self]
   · rw [update_of_ne (by simpa using h)];show S j=update S k x j;rw [update_of_ne h]
 · rw [update_of_ne (by simp)];cases j<;>rfl
lemma jW (i':Q0):update (zt S i t o) (inr WX.I) i'=zt S i' t o:=by
 funext j;rcases j with j|(_|_|_)
 · rw [update_of_ne (by simp)];rfl
 · rw [update_self];rfl
 · rw [update_of_ne (by simp)];rfl
 · rw [update_of_ne (by simp)];rfl
lemma kh (t':Q0):update (zt S i t o) (inr WX.T) t'=zt S i t' o:=by
 funext j;rcases j with j|(_|_|_)
 · rw [update_of_ne (by simp)];rfl
 · rw [update_of_ne (by simp)];rfl
 · rw [update_self];rfl
 · rw [update_of_ne (by simp)];rfl
lemma qaf (o':Q0):update (zt S i t o) (inr WX.O) o'=zt S i t o':=by
 funext j;rcases j with j|(_|_|_)
 · rw [update_of_ne (by simp)];rfl
 · rw [update_of_ne (by simp)];rfl
 · rw [update_of_ne (by simp)];rfl
 · rw [update_self];rfl
end zt
abbrev kl (M:FinTM2):Type:=TM2.Cfg (WΓ M) (WΛ M) (Wσ M)
def jm (b:UZ Va) (i t o:Q0) (c:TM2.Cfg M.Γ M.Λ M.σ):kl M:=⟨J (c.l.elim (inr WL.l3) inl),(c.var,b),zt c.stk i t o⟩
lemma qfo (b:UZ Va) (i t o:Q0)
 (q:TM2.Stmt M.Γ M.Λ M.σ) (v:M.σ) (S:∀ k,UV (M.Γ k)):
 zi (trW q) ((v,b):Wσ M) (zt S i t o)=
  jm b i t o (zi q v S):=by
 induction q generalizing v S with
 | push k f q ih=>have:=ih v (update S k (f v::S k));rw [← yW] at this;exact this
 | peek k f q ih=>exact ih _ _
 | pop k f q ih=>have:=ih (f v (S k).head?) (update S k (S k).tail);rw [← yW] at this;exact this
 | load a q ih=>exact ih _ _
 | branch f q₁ q₂ ih₁ ih₂=>
   simp only [trW,zi];cases f v
   · exact ih₂ v S
   · exact ih₁ v S
 | goto f=>rfl
 | halt=>rfl
lemma qdJ (e₀:Va→M.Γ M.k₀) (e₁:M.Γ M.k₁→Va)
 (b:UZ Va) (i t o:Q0)
 (c c':TM2.Cfg M.Γ M.Λ M.σ) (h:zd M.m c=J c'):
 zd (q0 M e₀ e₁) (jm b i t o c)=J (jm b i t o c'):=by
 obtain ⟨l,v,S⟩:=c
 cases l with
 | none=>simp [zd] at h
 | some l=>simp only [zd,Option.some.injEq] at h;subst h;exact congrArg J (qfo b i t o (M.m l) v S)
lemma qaF (b:UZ Va) (i t o:Q0) (l:UV (M.Γ M.k₀)):
 jm b i t o (initList M l)=
  (⟨J (inl M.main),(M.initialState,b),
    zt (update (fun _=>[]) M.k₀ l) i t o⟩:kl M):=by
 rw [zH];rfl
lemma qaE (b:UZ Va) (i t o:Q0) (m:UV (M.Γ M.k₁)):
 jm b i t o (haltList M m)=
  (⟨J (inr WL.l3),(M.initialState,b),
    zt (update (fun _=>[]) M.k₁ m) i t o⟩:kl M):=by
 rw [zG];rfl
lemma qbE:(zt (fun _=>[]) [] [] []:∀ k,UV (WΓ M k))=fun _=>[]:=by funext j;rcases j with j|(_|_|_)<;>rfl
lemma qcz (i:Q0):
 (zt (fun _=>[]) i [] []:∀ k,UV (WΓ M k))=
   update (fun _=>[]:∀ k,UV (WΓ M k)) (inr WX.I) i:=
 (jW (fun _=>[]) [] [] [] i).symm.trans (by rw [qbE])
lemma qcA (o:Q0):
 (zt (fun _=>[]) [] [] o:∀ k,UV (WΓ M k))=
   update (fun _=>[]:∀ k,UV (WΓ M k)) (inr WX.O) o:=
 (qaf (fun _=>[]) [] [] [] o).symm.trans (by rw [qbE])
section loops
variable (e₀:Va→M.Γ M.k₀) (e₁:M.Γ M.k₁→Va) (v:M.σ)
lemma qeW (S:∀ k,UV (M.Γ k)) (o:Q0):
 ∀ (i t:Q0) (b:UZ Va),
 ((flip bind (zd (q0 M e₀ e₁))))^[i.length+1]
    (J (⟨J (inr WL.l1),(v,b),zt S i t o⟩:kl M))=
   J ⟨J (inr WL.l2),(v,Z),zt S [] (i.reverse++t) o⟩:=by
 intro i;induction i with
 | nil=>intro t b;simp [flip,zd,q0,zi,zt,jW]
 | cons a i ih=>
   intro t b;rw [qI,ze]
   have h0:(flip bind (zd (q0 M e₀ e₁)))
    (J (⟨J (inr WL.l1),(v,b),zt S (a::i) t o⟩:kl M))=
    J ⟨J (inr WL.l1),(v,J a),zt S i (a::t) o⟩:=by
    simp [flip,zd,q0,zi,zt,jW,kh]
   rw [h0,ih];simp
lemma qdc (i o:Q0):
 ∀ (t:Q0) (S:∀ k,UV (M.Γ k)) (b:UZ Va),
 ((flip bind (zd (q0 M e₀ e₁))))^[t.length+1]
    (J (⟨J (inr WL.l2),(v,b),zt S i t o⟩:kl M))=
   J ⟨J (inl M.main),(v,Z),
    zt (update S M.k₀ (t.reverse.map e₀++S M.k₀)) i [] o⟩:=by
 intro t;induction t with
 | nil=>
   intro S b
   have h1:update S M.k₀ (S M.k₀)=S:=by let _:=M.kDecidableEq;funext k;by_cases h:k=M.k₀<;>simp [h]
   simp [flip,zd,q0,zi,zt,kh,h1]
 | cons a t ih=>
   intro S b;rw [qI,ze]
   have h0:(flip bind (zd (q0 M e₀ e₁)))
    (J (⟨J (inr WL.l2),(v,b),zt S i (a::t) o⟩:kl M))=
    J ⟨J (inr WL.l2),(v,J a),
     zt (update S M.k₀ (e₀ a::S M.k₀)) i t o⟩:=by
    simp [flip,zd,q0,zi,zt,kh,yW]
   rw [h0,ih];let _:=M.kDecidableEq;simp [ZV]
lemma qeX (S:∀ k,UV (M.Γ k)) (i o:Q0):
 ∀ (m:UV (M.Γ M.k₁)) (t:Q0) (b:UZ Va),
 ((flip bind (zd (q0 M e₀ e₁))))^[m.length+1]
    (J (⟨J (inr WL.l4),(v,b),zt (update S M.k₁ m) i t o⟩:kl M))=
   J ⟨J (inr WL.l2),(v,Z),
    zt (update S M.k₁ []) i ((m.map e₁).reverse++t) o⟩:=by
 intro m;induction m with
 | nil=>intro t b;let _:=M.kDecidableEq;simp [flip,zd,q0,zi,zt,yW,ZV]
 | cons y m ih=>
   intro t b;rw [qI,ze]
   have h0:(flip bind (zd (q0 M e₀ e₁)))
    (J (⟨J (inr WL.l4),(v,b),zt (update S M.k₁ (y::m)) i t o⟩:kl M))=
    J ⟨J (inr WL.l4),(v,J (e₁ y)),
     zt (update S M.k₁ m) i (e₁ y::t) o⟩:=by
    let _:=M.kDecidableEq;simp [flip,zd,q0,zi,zt,yW,kh,ZV]
   rw [h0,ih];simp
lemma qeY (S:∀ k,UV (M.Γ k)) (i o:Q0):
 ∀ (m:UV (M.Γ M.k₁)) (t:Q0) (b:UZ Va),
 ((flip bind (zd (q0 M e₀ e₁))))^[m.length+1]
    (J (⟨J (inr WL.l5),(v,b),zt (update S M.k₁ m) i t o⟩:kl M))=
   J ⟨J (inr WL.l6),(v,Z),
    zt (update S M.k₁ []) i ((m.map e₁).reverse++t) o⟩:=by
 intro m;induction m with
 | nil=>intro t b;let _:=M.kDecidableEq;simp [flip,zd,q0,zi,zt,yW,ZV]
 | cons y m ih=>
   intro t b;rw [qI,ze]
   have h0:(flip bind (zd (q0 M e₀ e₁)))
    (J (⟨J (inr WL.l5),(v,b),zt (update S M.k₁ (y::m)) i t o⟩:kl M))=
    J ⟨J (inr WL.l5),(v,J (e₁ y)),
     zt (update S M.k₁ m) i (e₁ y::t) o⟩:=by
    let _:=M.kDecidableEq;simp [flip,zd,q0,zi,zt,yW,kh,ZV]
   rw [h0,ih];simp
lemma qeZ (S:∀ k,UV (M.Γ k)) (i:Q0):
 ∀ (t o:Q0) (b:UZ Va),
 ((flip bind (zd (q0 M e₀ e₁))))^[t.length+1]
    (J (⟨J (inr WL.l6),(v,b),zt S i t o⟩:kl M))=
   J ⟨Z,(v,Z),zt S i [] (t.reverse++o)⟩:=by
 intro t;induction t with
 | nil=>intro o b;simp [flip,zd,q0,zi,zt,kh]
 | cons a t ih=>
   intro o b;rw [qI,ze]
   have h0:(flip bind (zd (q0 M e₀ e₁)))
    (J (⟨J (inr WL.l6),(v,b),zt S i (a::t) o⟩:kl M))=
    J ⟨J (inr WL.l6),(v,J a),zt S i t (a::o)⟩:=by
    simp [flip,zd,q0,zi,zt,kh,qaf]
   rw [h0,ih];simp
lemma qdd (y:M.Γ M.k₁) (m:UV (M.Γ M.k₁)) (b:UZ Va):
 zd (q0 M e₀ e₁)
  (⟨J (inr WL.l3),(v,b),zt (update (fun _=>[]) M.k₁ (y::m)) [] [] []⟩:kl M)=
  J ⟨J (if e₁ y then inr WL.l4 else inr WL.l5),(v,J (e₁ y)),
   zt (update (fun _=>[]) M.k₁ m) [] [] []⟩:=by
 let _:=M.kDecidableEq
 cases h:e₁ y<;>simp [zd,q0,zi,zt,yW,ZV,h]
end loops
lemma qaA (e₀:Va→M.Γ M.k₀) (e₁:M.Γ M.k₁→Va)
 (g:Q0→Q0) (p:Q5)
 (hrun:∀ z:Q0,∃ (s:ℕ) (m:UV (M.Γ M.k₁)),s≤p.eval z.length∧(flip bind (zd M.m))^[s] (J (initList M (z.map e₀)))=J (haltList M m)∧m.map e₁=g z):
 ∀ (k:ℕ) (st:ℕ→Q0) (out:Q0) (L:ℕ) (b:UZ Va),(∀ j<k,g (st j)=UT::st (j+1))→ g (st k)=UU::out→(∀ j≤k,(st j).length≤L)→ out.length≤L→
   ∃ n,n≤(k+1)*(p.eval L+2*L+3)∧
     ((flip bind (zd (q0 M e₀ e₁))))^[n]
        (J (jm b [] [] [] (initList M ((st 0).map e₀))))=
       J ⟨Z,(M.initialState,Z),zt (fun _=>[]) [] [] out⟩:=by
 intro k;induction k with
 | zero=>
   intro st out L b _ GG hL hout;obtain ⟨s,m,hs,hm,hmg⟩:=hrun (st 0);rw [GG] at hmg
   cases m with
   | nil=>simp at hmg
   | cons y m'=>
     simp only [Zv,List.cons.injEq] at hmg;obtain ⟨hy,hm'⟩:=hmg
     have q1:=kV (zd M.m) (zd (q0 M e₀ e₁))
      (jm b [] [] []) (qdJ e₀ e₁ b [] [] []) s _ _ hm
     rw [qaE] at q1
     have q2:((flip bind (zd (q0 M e₀ e₁))))^[1]
      (J (⟨J (inr WL.l3),(M.initialState,b),
        zt (update (fun _=>[]) M.k₁ (y::m')) [] [] []⟩:kl M))=
      J ⟨J (inr WL.l5),(M.initialState,J UU),
       zt (update (fun _=>[]) M.k₁ m') [] [] []⟩:=by
      simpa [Function.iterate_one,flip,hy] using qdd e₀ e₁ M.initialState y m' b
     have q3:=qeY e₀ e₁ M.initialState (fun _=>[]) [] [] m' [] (J UU)
     have h0:(update (fun _=>[]:∀ k,UV (M.Γ k)) M.k₁ [])=fun _=>[]:=by let _:=M.kDecidableEq;funext j;by_cases h:j=M.k₁<;>simp [h]
     rw [h0,hm',qX] at q3;have q4:=qeZ e₀ e₁ M.initialState (fun _=>[]) [] out.reverse [] Z;rw [yd,qX] at q4
     have h1:((flip bind (zd (q0 M e₀ e₁))))^[(out.reverse.length+1)+(m'.length+1)+1+s]
      (J (jm b [] [] [] (initList M ((st 0).map e₀))))=
      J ⟨Z,(M.initialState,Z),zt (fun _=>[]) [] [] out⟩:=by
      rw [iterate_add_apply _ _ s,q1,iterate_add_apply _ _ 1,q2,iterate_add_apply _ _ (m'.length+1),q3,q4]
     refine ⟨_,?_,h1⟩
     have hp:p.eval (st 0).length≤p.eval L:=y7 p (hL 0 le_rfl);have hml:m'.length=out.length:=by rw [← hm',zM]
     simp only [vJ] at hml ⊢;omega
 | succ k ih=>
   intro st out L b Kl GG hL hout;obtain ⟨s,m,hs,hm,hmg⟩:=hrun (st 0);rw [Kl 0 (Nat.succ_pos k)] at hmg
   cases m with
   | nil=>simp at hmg
   | cons y m'=>
     simp only [Zv,List.cons.injEq] at hmg;obtain ⟨hy,hm'⟩:=hmg
     have q1:=kV (zd M.m) (zd (q0 M e₀ e₁))
      (jm b [] [] []) (qdJ e₀ e₁ b [] [] []) s _ _ hm
     rw [qaE] at q1
     have q2:((flip bind (zd (q0 M e₀ e₁))))^[1]
      (J (⟨J (inr WL.l3),(M.initialState,b),
        zt (update (fun _=>[]) M.k₁ (y::m')) [] [] []⟩:kl M))=
      J ⟨J (inr WL.l4),(M.initialState,J UT),
       zt (update (fun _=>[]) M.k₁ m') [] [] []⟩:=by
      simpa [Function.iterate_one,flip,hy] using qdd e₀ e₁ M.initialState y m' b
     have q3:=qeX e₀ e₁ M.initialState (fun _=>[]) [] [] m' [] (J UT)
     have h0:(update (fun _=>[]:∀ k,UV (M.Γ k)) M.k₁ [])=fun _=>[]:=by let _:=M.kDecidableEq;funext j;by_cases h:j=M.k₁<;>simp [h]
     rw [h0,hm',qX] at q3;have q4:=qdc e₀ e₁ M.initialState [] [] (st 1).reverse (fun _=>[]) Z;rw [yd,qX,← qaF] at q4
     obtain ⟨n,hn,q5⟩:=ih (fun j=>st (j+1)) out L Z
      (fun j hj=>Kl (j+1) (by omega)) GG
      (fun j hj=>hL (j+1) (by omega)) hout
     have h1:((flip bind (zd (q0 M e₀ e₁))))^[n+((st 1).reverse.length+1)+(m'.length+1)+1+s]
      (J (jm b [] [] [] (initList M ((st 0).map e₀))))=
      J ⟨Z,(M.initialState,Z),zt (fun _=>[]) [] [] out⟩:=by
      rw [iterate_add_apply _ _ s,q1,iterate_add_apply _ _ 1,q2,iterate_add_apply _ _ (m'.length+1),q3,iterate_add_apply _ _ ((st 1).reverse.length+1),q4,q5]
     refine ⟨_,?_,h1⟩
     have hp:p.eval (st 0).length≤p.eval L:=y7 p (hL 0 (Zs _));have hml:m'.length=(st 1).length:=by rw [← hm',zM]
     have hs1:(st 1).length≤L:=hL 1 (by omega);simp only [vJ]
     have hmul:(k+1+1)*(p.eval L+2*L+3)=
      (k+1)*(p.eval L+2*L+3)+(p.eval L+2*L+3):=by ring
     omega
lemma qa0 (e₀:Va→M.Γ M.k₀) (e₁:M.Γ M.k₁→Va)
 (g:Q0→Q0) (p:Q5)
 (hrun:∀ z:Q0,∃ (s:ℕ) (m:UV (M.Γ M.k₁)),s≤p.eval z.length∧(flip bind (zd M.m))^[s] (J (initList M (z.map e₀)))=J (haltList M m)∧m.map e₁=g z)
 (k:ℕ) (st:ℕ→Q0) (out:Q0) (L:ℕ)
 (Kl:∀ j<k,g (st j)=UT::st (j+1))
 (GG:g (st k)=UU::out)
 (hL:∀ j≤k,(st j).length≤L) (hout:out.length≤L):
 ∃ n,n≤(k+1)*(p.eval L+2*L+3)+2*L+2∧
   ((flip bind (zd (q0 M e₀ e₁))))^[n]
      (J (initList (u2 M e₀ e₁) (st 0)))=
     J (haltList (u2 M e₀ e₁) out):=by
 have q1:=qeW e₀ e₁ M.initialState (fun _=>[]) [] (st 0) [] Z;rw [qX] at q1;have q2:=qdc e₀ e₁ M.initialState [] [] (st 0).reverse (fun _=>[]) Z;rw [yd,qX,← qaF] at q2;obtain ⟨n,hn,q3⟩:=qaA e₀ e₁ g p hrun k st out L Z Kl GG hL hout
 have h0:(⟨J (inr WL.l1),(M.initialState,Z),
  zt (fun _=>[]) (st 0) [] []⟩:kl M)=initList (u2 M e₀ e₁) (st 0):=
  (congrArg (TM2.Cfg.mk (J (inr WL.l1)) (M.initialState,Z)) (qcz (st 0))).trans
    (zH (u2 M e₀ e₁) (st 0)).symm
 have h1:(⟨Z,(M.initialState,Z),zt (fun _=>[]) [] [] out⟩:kl M)=
  haltList (u2 M e₀ e₁) out:=
  (congrArg (TM2.Cfg.mk Z (M.initialState,Z)) (qcA out)).trans
    (zG (u2 M e₀ e₁) out).symm
 rw [h0] at q1;rw [h1] at q3;refine ⟨n+((st 0).reverse.length+1)+((st 0).length+1),?_,?_⟩
 · have hs0:(st 0).length≤L:=hL 0 (Zs _);simp only [vJ];omega
 · rw [iterate_add_apply _ _ ((st 0).length+1),q1,iterate_add_apply _ _ ((st 0).reverse.length+1),q2,q3];rfl
lemma j2 (P:Q5):
 ∃ D:ℕ,∀ m:ℕ,P.eval m≤(m+2)^D:=by
 obtain ⟨A,hA⟩:∃ A:ℕ,∀ m,P.eval m≤A*(m+2)^P.natDegree:=by
  refine ⟨P.sum (fun _ c=>c),fun m=>?_⟩
  rw [Polynomial.eval_eq_sum,Polynomial.sum_def]
  calc ∑ i∈P.support,P.coeff i*m^i≤∑ i∈P.support,P.coeff i*(m+2)^P.natDegree:=by
        refine Finset.sum_le_sum fun i hi=>ZA _ ?_
        have h0:i≤P.natDegree:=Polynomial.le_natDegree_of_mem_supp i hi
        exact (Yb (by omega) i).trans
         (Yk (by omega) h0)
   _=(∑ i∈P.support,P.coeff i)*(m+2)^P.natDegree:=by rw [Finset.sum_mul]
 refine ⟨A+P.natDegree,fun m=>?_⟩
 have hA2:A≤(m+2)^A:=(Yl Nat.lt_two_pow_self).trans (Yb (by omega) A)
 calc P.eval m≤A*(m+2)^P.natDegree:=hA m
  _≤(m+2)^A*(m+2)^P.natDegree:=yz _ hA2
  _=(m+2)^(A+P.natDegree):=(pow_add _ _ _).symm
end Lib.qC.qdG
namespace jC
def step {n:Nat} (B:Q4 n) (V:Q3 n):(Q3 n):=V ∪ (B.filter (fun R=>¬ Disjoint R V)).biUnion id
lemma zY {α:Type*} (f:α→α) (k:Nat) (x:α):
 (zg k).foldl (fun V _=>f V) x=f^[k] x:=by
 induction k with
 | zero=>rfl
 | succ k ih=>rw [zP,List.foldl_append,List.foldl_cons,List.foldl_nil,ih,qM]
lemma qc9 {n:Nat} (B:Q4 n) {V W:(Q3 n)} (h:V⊆W):
 step B V⊆step B W:=by
 intro u hu;simp only [step,ql,qj,qa,id_eq] at hu ⊢;rcases hu with huV|⟨R,⟨hRB,hnd⟩,huR⟩
 · exact zw (h huV)
 · refine zs ⟨R,⟨hRB,?_⟩,huR⟩
   intro hd;exact hnd (hd.mono_right h)
lemma jo {n:Nat} (B:Q4 n) (V:Q3 n):
 V⊆step B V:=Finset.subset_union_left
lemma uE {n:Nat} (B:Q4 n) (k:Nat)
 {V W:(Q3 n)} (h:V⊆W):
 (step B)^[k] V⊆(step B)^[k] W:=by
 induction k with
 | zero=>exact h
 | succ k ih=>rw [qM,qM];exact qc9 B ih
lemma j3 {n:Nat} (B:Q4 n) (k:Nat) (V:Q3 n):
 V⊆(step B)^[k] V:=by
 induction k with
 | zero=>exact Finset.Subset.rfl
 | succ k ih=>rw [qM];exact ih.trans (jo B _)
lemma ux {n:Nat} (B:Q4 n) {V:(Q3 n)}
 (hfix:step B V=V) (k:Nat):(step B)^[k] V=V:=by
 induction k with
 | zero=>rfl
 | succ k ih=>rw [qM,ih,hfix]
lemma wD {n:Nat} (B:Q4 n) (k:Nat):
 ∀ u v:Vb n,v∈(step B)^[k] {u}→u∈(step B)^[k] {v}:=by
 induction k with
 | zero=>intro u v h;simp only [UH,id_eq,qd] at h ⊢;exact h.symm
 | succ k ih=>
   intro u v h;rw [qM] at h;simp only [step,ql,qj,qa,id_eq] at h;rcases h with hv|⟨R,⟨hRB,hnd⟩,hvR⟩
   · rw [qM];exact jo B _ (ih u v hv)
   · rw [vE] at hnd;rcases hnd with ⟨w,hwR,hwk⟩
     have huw:u∈(step B)^[k] {w}:=ih u w hwk
     have h0:w∈step B {v}:=by
      simp only [step,ql,qj,qa,id_eq];refine zs ⟨R,⟨hRB,?_⟩,hwR⟩
      rw [vE];exact ⟨v,hvR,YI v⟩
     rw [ze];exact uE B k (UI.mpr h0) huw
def q7 {n:Nat} (U:Q3 n) (F:Q4 n) (s:Nat):
    UW ((Q4 n)):=
 zq.filter fun N=>
  (∀ g∈N,g.card=2∧g⊆U)∧
  (∀ g∈N,∀ h∈N,g≠h→Disjoint g h)∧
  (∀ R∈F,∃ g∈N,g⊆R)∧
  N.card=s
lemma k2 {n:Nat} (U:Q3 n) (F:Q4 n) (s:Nat):
 zZ {N:(Q4 n)//(∀ g∈N,g.card=2∧g⊆U)∧
  (∀ g∈N,∀ h∈N,g≠h→Disjoint g h)∧
  (∀ R∈F,∃ g∈N,g⊆R)∧N.card=s}=(q7 U F s).card:=by
 rw [Zp,Fintype.card_subtype];rfl
lemma qam {n:Nat} {U:(Q3 n)} {F:(Q4 n)} {s:Nat}
 {R:(Q3 n)} (hR:R∈F) (hR1:R.card≤1):
 (q7 U F s).card=0:=by
 rw [ZT,Ul];intro N hN;simp only [q7,qa,qJ,true_and] at hN;rcases hN.2.2.1 R hR with ⟨g,hgN,hgR⟩
 have h2:=(hN.1 g hgN).1;have hle:=qH hgR;omega
lemma qal {n:Nat} {U:(Q3 n)} {F:(Q4 n)} {s:Nat}
 {e:(Q3 n)} (he:e∈F) (he2:e.card=2) (heU:e⊆U)
 (hlin:∀ R∈F,R≠e→(R ∩ e).card≤1):
 (q7 U F s).card=
   if s=0 then 0 else (q7 (U \ e) ((F.erase e).image (fun R=>R \ e)) (s-1)).card:=by
 classical
 have h1:∀ N∈q7 U F s,e∈N:=by
  intro N hN;simp only [q7,qa,qJ,true_and] at hN;rcases hN.2.2.1 e he with ⟨g,hgN,hge⟩
  have h8:g=e:=zo hge (by rw [(hN.1 g hgN).1,he2]);exact h8▸hgN
 by_cases hs:s=0
 · subst hs;rw [if_pos rfl,ZT,Ul];intro N hN;have heN:=h1 N hN;have hc:N.card=0:=(qa.mp hN).2.2.2.2;have hpos:0<N.card:=qU.mpr ⟨e,heN⟩;omega
 · rw [if_neg hs];refine Finset.card_nbij' (fun N=>N.erase e) (fun N'=>insert e N') ?_ ?_ ?_ ?_
   · intro N hN;have heN:=h1 N hN;simp only [zQ,q7,qa,qJ,true_and] at hN ⊢;rcases hN with ⟨h0,h2,h5,h4⟩
     refine ⟨fun g hg=>?_,fun g hg h hh hne=>?_,fun R' hR'=>?_,?_⟩
     · rcases qh.mp hg with ⟨hne,hgN⟩
       refine ⟨(h0 g hgN).1,fun u hug=>qg.mpr ⟨(h0 g hgN).2 hug,
        fun hue=>qc.mp (h2 g hgN e heN hne) hug hue⟩⟩
     · exact h2 g (qE hg) h (qE hh) hne
     · rcases qN.mp hR' with ⟨R,h9,rfl⟩
       rcases qh.mp h9 with ⟨hRe,hRF⟩
       rcases h5 R hRF with ⟨g,hgN,hgR⟩
       have hge:g≠e:=by intro hge;have hle:=hlin R hRF hRe;have h7:e⊆R ∩ e:=Um (hge▸hgR) Finset.Subset.rfl;have:=qH h7;omega
       refine ⟨g,qh.mpr ⟨hge,hgN⟩,fun u hug=>qg.mpr ⟨hgR hug,fun hue=>qc.mp (h2 g hgN e heN hge) hug hue⟩⟩
     · rw [zu heN,h4]
   · intro N' hN';simp only [zQ,q7,qa,qJ,true_and] at hN' ⊢;rcases hN' with ⟨h0,h2,h5,h4⟩
     have h3:e∉N':=by intro heN';obtain ⟨u,hu⟩:e.Nonempty:=qU.mp (by omega);exact (qg.mp ((h0 e heN').2 hu)).2 hu
     refine ⟨fun g hg=>?_,fun g hg h hh hne=>?_,fun R hR=>?_,?_⟩
     · rcases qe.mp hg with rfl|hgN'
       · exact ⟨he2,heU⟩
       · exact ⟨(h0 g hgN').1,(h0 g hgN').2.trans Ym⟩
     · rcases qe.mp hg with rfl|hgN' <;>rcases qe.mp hh with rfl|hhN'
       · exact absurd rfl hne
       · exact qc.mpr fun u hue huh=>(qg.mp ((h0 h hhN').2 huh)).2 hue
       · exact qc.mpr fun u hug hue=>(qg.mp ((h0 g hgN').2 hug)).2 hue
       · exact h2 g hgN' h hhN' hne
     · by_cases hRe:R=e
       · rw [hRe];exact ⟨e,vx e N',Finset.Subset.rfl⟩
       · rcases h5 (R \ e) (qN.mpr ⟨R,qh.mpr ⟨hRe,hR⟩,rfl⟩) with ⟨g,hgN',h6⟩
         exact ⟨g,Finset.mem_insert_of_mem hgN',h6.trans Ym⟩
     · rw [Finset.card_insert_of_notMem h3,h4];omega
   · intro N hN;exact Finset.insert_erase (h1 N hN)
   · intro N' hN';simp only [zQ,q7,qa,qJ,true_and] at hN'
     have h3:e∉N':=by intro heN';obtain ⟨u,hu⟩:e.Nonempty:=qU.mp (by omega);exact (qg.mp ((hN'.1 e heN').2 hu)).2 hu
     exact Finset.erase_insert h3
def vV:Nat→Nat→Nat
 | _,0=>1
 | 0,_+1=>0
 | 1,_+1=>0
 | r+2,m+1=>vV (r+1) (m+1)+(r+1)*vV r m
def zr {α:Type} [DecidableEq α] (A:UW α) (m:Nat):UW (UW (UW α)):=
 ((A.powersetCard 2).powerset).filter fun Q=>(∀ g∈Q,∀ h∈Q,g≠h→Disjoint g h)∧Q.card=m
lemma wy {α:Type} [DecidableEq α]:
 ∀ (r:Nat) (A:UW α) (m:Nat),A.card=r→(zr A m).card=vV r m:=by
 intro r;induction r using Uz with
 | ind r ih=>
   intro A m hA
   cases m with
   | zero=>
     have heq:zr A 0={∅}:=by
      ext Q;simp only [zr,qa,v7,qd];constructor
      · rintro ⟨_,_,h0⟩;exact ZT.mp h0
      · rintro rfl;simp
     rw [heq,z3];cases r<;>rfl
   | succ m=>
     cases r with
     | zero=>
       have hAe:A=∅:=ZT.mp hA;subst hAe
       have heq:zr (∅:UW α) (m+1)=∅:=by rw [Ul];intro Q hQ;simp only [zr,qa,v7] at hQ;obtain ⟨g,hgQ⟩:Q.Nonempty:=qU.mp (by omega);have hg2:=zD.mp (hQ.1 hgQ);have:=qH hg2.1;simp [hg2.2] at this
       rw [heq,Finset.card_empty];rfl
     | succ r'=>
       obtain ⟨a,haA⟩:A.Nonempty:=qU.mp (by omega);set B:=A.erase a;have h6:B.card=r':=by rw [zu haA,hA];omega
       have hk:zr A (m+1)=
        (zr A (m+1)).filter (fun Q=>a∉Q.biUnion id) ∪
        (zr A (m+1)).filter (fun Q=>a∈Q.biUnion id):=by
        ext Q;simp only [ql,qa];tauto
       have hf:Disjoint ((zr A (m+1)).filter (fun Q=>a∉Q.biUnion id))
        ((zr A (m+1)).filter (fun Q=>a∈Q.biUnion id)):=by
        rw [qc];intro Q h1 h2;exact (qa.mp h1).2 (qa.mp h2).2
       rw [hk,Ua hf]
       have hl:(zr A (m+1)).filter (fun Q=>a∉Q.biUnion id)=zr B (m+1):=by
        ext Q;simp only [zr,qa,v7,qj,id_eq,not_exists,not_and];constructor
        · rintro ⟨⟨h4,h3,h5⟩,hi⟩;refine ⟨fun g hgQ=>?_,h3,h5⟩
          have hg:=zD.mp (h4 hgQ);exact zD.mpr ⟨fun u hug=>qh.mpr ⟨fun hua=>hi g hgQ (hua▸hug),hg.1 hug⟩,hg.2⟩
        · rintro ⟨h4,h3,h5⟩;refine ⟨⟨fun g hgQ=>?_,h3,h5⟩,fun g hgQ hag=>?_⟩
          · have hg:=zD.mp (h4 hgQ);exact zD.mpr ⟨hg.1.trans (vj a A),hg.2⟩
          · exact (qh.mp ((zD.mp (h4 hgQ)).1 hag)).1 rfl
       rw [hl,ih r' (by omega) B (m+1) h6]
       cases r' with
       | zero=>
         have hBe:B=∅:=ZT.mp h6
         have ht:A={a}:=by
          ext x;by_cases hx:x=a
          · subst hx;simp [haA]
          · simp only [qd,hx,iff_false];intro hxA;have:x∈B:=qh.mpr ⟨hx,hxA⟩;rw [hBe] at this;exact Finset.notMem_empty x this
         have hem:(zr A (m+1)).filter (fun Q=>a∈Q.biUnion id)=∅:=by
          rw [Ul];intro Q hQ;simp only [zr,qa,v7,qj,id_eq] at hQ;rcases hQ.2 with ⟨g,hgQ,_⟩
          have hg:=zD.mp (hQ.1.1 hgQ);have:=qH hg.1;rw [ht,z3,hg.2] at this;omega
         rw [hem,Finset.card_empty];rfl
       | succ r''=>
         have h7:∀ Q∈(zr A (m+1)).filter (fun Q=>a∈Q.biUnion id),
          ∃! b:α,b∈B∧({a,b}:UW α)∈Q:=by
          intro Q hQ;simp only [zr,qa,v7,qj,id_eq] at hQ;rcases hQ with ⟨⟨h4,h3,_⟩,⟨g,hgQ,hag⟩⟩
          have hg:=zD.mp (h4 hgQ);have hg1:(g.erase a).card=1:=by rw [zu hag,hg.2]
          rcases Ys.mp hg1 with ⟨b,hb⟩
          have hbm:b∈g.erase a:=by rw [hb];simp
          rcases qh.mp hbm with ⟨hba,hbg⟩
          have hbB:b∈B:=qh.mpr ⟨hba,hg.1 hbg⟩
          have hm:g={a,b}:=by
           ext u;by_cases hua:u=a
           · subst hua;simp [hag]
           · have h1:u∈g.erase a↔u=b:=by rw [hb];simp
             simp only [qh,qe,qd,hua,false_or] at h1 ⊢;exact ⟨fun h=>h1.mp ⟨hua,h⟩,fun h=>(h1.mpr h).2⟩
          refine ⟨b,⟨hbB,hm▸hgQ⟩,fun b' ⟨hq,hQ'⟩=>?_⟩
          by_contra hne
          have h8:({a,b'}:UW α)≠{a,b}:=by
           intro h;have:b'∈({a,b}:UW α):=h▸(by simp);simp only [qe,qd] at this;rcases this with rfl|h'
           · exact (qh.mp hq).1 rfl
           · exact hne h'
          exact qc.mp (h3 _ hQ' _ (hm▸hgQ) h8)
           (vx a _) (vx a _)
         set W:=(zr A (m+1)).filter (fun Q=>a∈Q.biUnion id)
         have hn:W=B.biUnion (fun b=>W.filter (fun Q=>({a,b}:UW α)∈Q)):=by
          ext Q;simp only [qj,qa];constructor
          · intro hQ;rcases h7 Q hQ with ⟨b,⟨hbB,h9⟩,_⟩;exact ⟨b,hbB,hQ,h9⟩
          · rintro ⟨_,_,hQ,_⟩;exact hQ
         have ha:∀ b₁∈B,∀ b₂∈B,b₁≠b₂→
          Disjoint (W.filter (fun Q=>({a,b₁}:UW α)∈Q))
           (W.filter (fun Q=>({a,b₂}:UW α)∈Q)):=by
          intro b₁ h1 b₂ h2 hne;rw [qc];intro Q hQ1 hQ2;rcases qa.mp hQ1 with ⟨hQW,hs⟩
          rcases qa.mp hQ2 with ⟨_,hr⟩
          rcases h7 Q hQW with ⟨b,_,hc⟩
          exact hne ((hc b₁ ⟨h1,hs⟩).trans (hc b₂ ⟨h2,hr⟩).symm)
         rw [show ((zr A (m+1)).filter (fun Q=>a∈Q.biUnion id)).card=W.card from rfl,
          hn,YY (fun b₁ h1 b₂ h2 hne=>ha b₁ h1 b₂ h2 hne)]
         have hj:∀ b∈B,(W.filter (fun Q=>({a,b}:UW α)∈Q)).card=vV r'' m:=by
          intro b hbB;have hba:b≠a:=(qh.mp hbB).1;have hp:(B.erase b).card=r'':=by rw [zu hbB,h6];omega
          rw [← ih r'' (by omega) (B.erase b) m hp];refine Finset.card_nbij' (fun Q=>Q.erase {a,b}) (fun Q'=>insert {a,b} Q') ?_ ?_ ?_ ?_
          · intro Q hQ;simp only [zQ,W,zr,qa,v7] at hQ ⊢;rcases hQ with ⟨⟨⟨h4,h3,h5⟩,_⟩,h9⟩
            refine ⟨fun g hg=>?_,fun g hg h hh hne=>?_,?_⟩
            · rcases qh.mp hg with ⟨ho,hgQ⟩
              have hg2:=zD.mp (h4 hgQ);have hd:=h3 g hgQ {a,b} h9 ho;refine zD.mpr ⟨fun u hug=>?_,hg2.2⟩
              have huA:=hg2.1 hug;have hua:u≠a:=fun e=>qc.mp hd hug (e▸by simp)
              have hub:u≠b:=fun e=>qc.mp hd hug (e▸by simp)
              exact qh.mpr ⟨hub,qh.mpr ⟨hua,huA⟩⟩
            · exact h3 g (qE hg) h (qE hh) hne
            · rw [zu h9,h5];omega
          · intro Q' hQ';simp only [zQ,W,zr,qa,v7] at hQ' ⊢;rcases hQ' with ⟨h4,h3,h5⟩
            have he:({a,b}:UW α)∉Q':=by intro hin;have h1:=(zD.mp (h4 hin)).1 (by simp:b∈({a,b}:UW α));exact (qh.mp h1).1 rfl
            refine ⟨⟨⟨fun g hg=>?_,fun g hg h hh hne=>?_,?_⟩,?_⟩,vx _ _⟩
            · rcases qe.mp hg with rfl|hgQ'
              · refine zD.mpr ⟨fun u hu=>?_,zv hba.symm⟩
                simp only [qe,qd] at hu;rcases hu with rfl|rfl;exact haA;exact (qh.mp hbB).2
              · have hg2:=zD.mp (h4 hgQ');exact zD.mpr ⟨hg2.1.trans ((vj b B).trans (vj a A)),hg2.2⟩
            · rcases qe.mp hg with rfl|hgQ' <;>rcases qe.mp hh with rfl|hhQ'
              · exact absurd rfl hne
              · rw [qc];intro u hu1 hu2;have h2:=(zD.mp (h4 hhQ')).1 hu2;simp only [qe,qd] at hu1;rcases hu1 with rfl|rfl
                · exact (qh.mp (qE h2)).1 rfl
                · exact (qh.mp h2).1 rfl
              · rw [qc];intro u hu1 hu2;have h1:=(zD.mp (h4 hgQ')).1 hu1;simp only [qe,qd] at hu2;rcases hu2 with rfl|rfl
                · exact (qh.mp (qE h1)).1 rfl
                · exact (qh.mp h1).1 rfl
              · exact h3 g hgQ' h hhQ' hne
            · rw [Finset.card_insert_of_notMem he,h5]
            · exact qj.mpr ⟨{a,b},vx _ _,by simp⟩
          · intro Q hQ;exact Finset.insert_erase (qa.mp hQ).2
          · intro Q' hQ';simp only [zQ,zr,qa,v7] at hQ'
            have he:({a,b}:UW α)∉Q':=by intro hin;have h1:=(zD.mp (hQ'.1 hin)).1 (by simp:b∈({a,b}:UW α));exact (qh.mp h1).1 rfl
            exact Finset.erase_insert he
         rw [Finset.sum_const_nat hj,h6];rfl
def qr {n:Nat} (F:Q4 n) (u:Vb n):(Q3 n):=(zg n).foldl (fun V _=>step F V) {u}
def vC {n:Nat} (U:Q3 n) (F:Q4 n):(Q4 n):=U.image (qr F)
def vh {n:Nat} (F:Q4 n) (C:Q3 n):Nat:=(F.filter (fun R=>R⊆C)).card
def ky {n:Nat} (U:Q3 n) (F:Q4 n):(Q4 n):=(vC U F).filter (fun C=>C.card=2*vh F C+1)
def kX {n:Nat} (U:Q3 n) (F:Q4 n):(Q4 n):=(vC U F).filter (fun C=>C.card=2*vh F C)
abbrev jj {n:Nat} (U:Q3 n) (F:Q4 n):Prop:=∃ C∈vC U F,C.card<2*vh F C
lemma j0 {n:Nat} (F:Q4 n) (u:Vb n):
 step F (qr F u)=qr F u:=by
 unfold qr;rw [zY];by_contra hne
 have h0:∀ k≤n,((step F)^[k] {u}).card≥k+1:=by
  intro k hk;induction k with
  | zero=>simp
  | succ k ih=>
    have hk':k≤n:=Nat.le_of_succ_le hk
    have h2:step F ((step F)^[k] {u})≠(step F)^[k] {u}:=by
     intro heq;apply hne;have h1:(step F)^[n] {u}=(step F)^[(n-k)+k] {u}:=by rw [Nat.sub_add_cancel hk']
     rw [h1,iterate_add_apply,ux F heq,heq]
    have hss:(step F)^[k] {u} ⊂ (step F)^[k+1] {u}:=by rw [qM];exact Finset.ssubset_iff_subset_ne.mpr ⟨jo F _,h2.symm⟩
    have:=Finset.card_lt_card hss;have:=ih hk';omega
 have hbig:=h0 n le_rfl
 have hle:((step F)^[n] {u}).card≤n:=by simpa [Fintype.card_fin] using Finset.card_le_univ ((step F)^[n] {u})
 omega
lemma z7 {n:Nat} (F:Q4 n) (u:Vb n):u∈qr F u:=by unfold qr;rw [zY];exact j3 F n {u} (YI u)
lemma qat {n:Nat} (F:Q4 n) {u v:Vb n} (h:v∈qr F u):
 u∈qr F v:=by
 unfold qr at h ⊢;rw [zY] at h ⊢;exact wD F n u v h
lemma vG {n:Nat} (F:Q4 n) {u v:Vb n} (h:v∈qr F u):
 qr F v=qr F u:=by
 have h0:∀ a b,b∈qr F a→qr F b⊆qr F a:=fun a b hab=>by
  calc qr F b=(step F)^[n] {b}:=by unfold qr;rw [zY]
   _⊆(step F)^[n] (qr F a):=uE F n (UI.mpr hab)
   _=qr F a:=ux F (j0 F a) n
 exact Finset.Subset.antisymm (h0 u v h) (h0 v u (qat F h))
lemma ye {n:Nat} {U:(Q3 n)} {F:(Q4 n)}
 (hFU:∀ R∈F,R⊆U) {u:Vb n} (hu:u∈U):qr F u⊆U:=by
 unfold qr;rw [zY]
 have h0:∀ k,(step F)^[k] {u}⊆U:=by
  intro k;induction k with
  | zero=>exact UI.mpr hu
  | succ k ih=>
    rw [qM];intro w hw;simp only [step,ql,qj,qa,id_eq] at hw;rcases hw with hw'|⟨R,⟨hRF,_⟩,hwR⟩
    · exact ih hw'
    · exact hFU R hRF hwR
 exact h0 n
end jC
namespace Alg
open PEqualNP.Library Lib.qC Lib.ve Lib.j4 Lib.R
lemma je {p:Q0→Q0} {a:Q0→ℕ} (hp:Lib.qF p) (ha:qi a):
 qi (fun s=>a (p s)):=by
 unfold qi at*;exact qG (f:=p) (g:=fun s=>un (a s)) hp ha
lemma k1 {p:Q0→Q0} {v:Q0→Q1} (hp:Lib.qF p) (hv:qS v):
 qS (fun s=>v (p s)):=by
 unfold qS at*;exact qG (f:=p) (g:=fun s=>zn (v s)) hp hv
lemma qdo {p:Q0→Q0} {S:Q0→Q2} (hp:Lib.qF p) (hS:LLR S):
 LLR (fun s=>S (p s)):=by
 unfold LLR at*;exact qG (f:=p) (g:=fun s=>zR (S s)) hp hS
lemma k9 {α:Type} (p:α→Va) (l:UV α):(l.takeWhile p).length≤l.length:=by
 induction l with
 | nil=>simp
 | cons a l ih=>simp only [Ui];split_ifs<;>simp<;>omega
abbrev g (v:Q1) (i:ℕ):ℕ:=v.getD i 0
abbrev gg (S:Q2) (i:ℕ):Q1:=S.getD i []
lemma qbH (n i:ℕ) (f:ℕ→ℕ) (hi:i<n):
 g ((zg n).map f) i=f i:=by
 simp [g,qf,hi]
lemma yK (n i:ℕ) (f:ℕ→Q1) (hi:i<n):
 gg ((zg n).map f) i=f i:=by
 simp [gg,qf,hi]
def qV:Q1→ℕ
 | []=>0
 | b::bs=>b+2*qV bs
lemma kP (u v:Q1):qV (u++v)=qV u+2^u.length*qV v:=by
 induction u with
 | nil=>simp [qV]
 | cons b u ih=>simp only [Yd,qV,qI,ih,pow_succ];ring
lemma wS (u:Q1) (hu:∀ b∈u,b≤1):qV u<2^u.length:=by
 induction u with
 | nil=>simp [qV]
 | cons b u ih=>simp only [qV,qI,pow_succ];have hb:b≤1:=hu b (by simp);have hu':=ih (fun x hx=>hu x (by simp [hx]));omega
lemma yF (u:Q1) (k:ℕ):
 qV (u.take (k+1))=qV (u.take k)+2^k*g u k:=by
 by_cases hk:k<u.length
 · have h1:u.take (k+1)=u.take k++[u[k]]:=Yn hk;rw [h1,kP,Un (by omega),qV,qV];have hg:g u k=u[k]:=by simp [g,qf,hk]
   rw [hg];ring
 · have hle:u.length≤k:=yt hk;rw [vo (by omega),vo hle];have hg:g u k=0:=by simp [g,qf,yH hle]
   rw [hg];simp
def qA (t a:ℕ):Q1:=(zg t).map (fun i=>if a.testBit i then 1 else 0)
lemma zl (t a:ℕ):(qA t a).length=t:=by simp [qA]
lemma zS (t a:ℕ):∀ b∈qA t a,b≤1:=by intro b hb;simp only [qA,qQ] at hb;rcases hb with ⟨_,_,rfl⟩;split_ifs<;>omega
lemma vz (t a:ℕ):qV (qA t a)=a % 2^t:=by
 induction t with
 | zero=>simp [qA,qV,Nat.mod_one]
 | succ t ih=>rw [qA,zP,ZQ,yi,kP,zM,ZK,← qA,ih,qV,qV,mul_zero,add_zero];rw [UE,Nat.mod_pow_succ];rcases UF (a/2^t) with h|h<;>simp [h]<;>ring
lemma ym {t a:Q0→ℕ} (ht:qi t) (ha:qi a):
 qS (fun s=>qA (t s) (a s)):=
 u1 (A:=fun s=>un (a s)) (G:=fun i y=>if y.length.testBit i then 1 else 0)
  ha ht (qbu (yY zA) qs) |>fun h=>
  zk h (fun s=>by simp [qA,za])
def ke (t k:ℕ) (u:Q1):Q1:=(zg t).map (fun i=>if i<k then 0 else g u (i-k))
lemma wM (t k:ℕ) (u:Q1):(ke t k u).length=t:=by simp [ke]
lemma qbx (t k:ℕ) (u:Q1) (hu:∀ b∈u,b≤1):∀ b∈ke t k u,b≤1:=by
 intro b hb;simp only [ke,qQ] at hb;rcases hb with ⟨i,_,rfl⟩;split_ifs
 · omega
 · by_cases hi:i-k<u.length
   · have:g u (i-k)=u[i-k]:=by simp [g,qf,hi]
     rw [this];exact hu _ (qn hi)
   · have:g u (i-k)=0:=by
      simp [g,qf,yH (yt hi)]
     omega
lemma qaJ (t k:ℕ) (u:Q1) (hlen:u.length=t) (hu:∀ b∈u,b≤1):
 qV (ke t k u)=(2^k*qV u) % 2^t:=by
 have h6:∀ m,m≤t→qV ((zg m).map (fun i=>if i<k then 0 else g u (i-k)))=
  if m≤k then 0 else 2^k*qV (u.take (m-k)):=by
  intro m;induction m with
  | zero=>intro _;simp [qV]
  | succ m ih=>
    intro hm
    rw [zP,ZQ,yi,kP,
     zM,ZK,ih (by omega),qV,qV,mul_zero,add_zero]
    by_cases hmk:m<k
    · simp [hmk,show m≤k by omega,show m+1≤k by omega]
    · by_cases h5:m=k
      · subst h5;simp only [lt_irrefl,↓reduceIte,le_refl,show ¬ m+1≤ m by omega,Nat.add_sub_cancel_left,Nat.sub_self];have h1:=yF u 0;simp only [List.take_zero,qV,zero_add,pow_zero,one_mul] at h1;rw [h1];ring
      · simp only [hmk,show ¬ m≤k by omega,show ¬ m+1≤k by omega,↓reduceIte];have h3:m+1-k=(m-k)+1:=by omega
        rw [h3,yF,mul_add,← mul_assoc,← pow_add,Nat.add_sub_of_le (by omega)]
 have h1:=h6 t le_rfl;change qV (ke t k u)=_;rw [ke,h1];split_ifs with htk
 · symm;exact Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 htk) _)
 · have h0:u=u.take (t-k)++u.drop (t-k):=(List.take_append_drop (t-k) u).symm
   have h2:qV u=qV (u.take (t-k))+2^(t-k)*qV (u.drop (t-k)):=by
    conv_lhs=>rw [h0]
    rw [kP,Un (by omega)]
   have h4:2^k*qV u=2^k*qV (u.take (t-k))+2^t*qV (u.drop (t-k)):=by rw [h2,mul_add,← mul_assoc,← pow_add,Nat.add_sub_of_le (by omega)]
   have hlt:2^k*qV (u.take (t-k))<2^t:=by
    have hv:qV (u.take (t-k))<2^(u.take (t-k)).length:=wS _ (fun b hb=>hu b (List.mem_of_mem_take hb))
    rw [Un (by omega)] at hv
    calc 2^k*qV (u.take (t-k))<2^k*2^(t-k):=Nat.mul_lt_mul_of_pos_left hv (by positivity)
     _=2^t:=by rw [← pow_add,Nat.add_sub_of_le (by omega)]
   rw [h4,Yy,Yf hlt]
lemma qaK {t k:Q0→ℕ} {u:Q0→Q1}
 (ht:qi t) (hk:qi k) (hu:qS u):
 qS (fun s=>ke (t s) (k s) (u s)):=
 u1 (A:=id) (G:=fun i s=>if i<k s then 0 else g (u s) (i-k s)) yP ht
  (kz qs (qz hk) (qb 0) (qO (k1 zA hu) (yj qs (qz hk))))
def vN (u v:Q1) (st:ℕ×Q1):ℕ×Q1:=
 let i:=st.2.length
 let s:=g u i+g v i+st.1
 (s/2,st.2++[s % 2])
def kI (t:ℕ) (u v:Q1):Q1:=((vN u v)^[t] (0,[])).2
lemma qa5 (u v:Q1) (hu:∀ b∈u,b≤1) (hv:∀ b∈v,b≤1):
 ∀ k,let p:=(vN u v)^[k] (0,[])
   p.2.length=k∧p.1≤1∧(∀ b∈p.2,b≤1)∧
   qV p.2+2^k*p.1=qV (u.take k)+qV (v.take k):=by
 intro k;induction k with
 | zero=>simp [qV]
 | succ k ih=>
   rcases ih with ⟨h0,hc,hb,h2⟩
   rw [qM];dsimp only [vN];set p:=(vN u v)^[k] (0,[])
   have hgu:g u p.2.length≤1:=by
    by_cases hi:p.2.length<u.length
    · have:g u p.2.length=u[p.2.length]:=by simp [g,qf,hi]
      rw [this];exact hu _ (qn hi)
    · have:g u p.2.length=0:=by
       simp [g,qf,yH (yt hi)]
      omega
   have hgv:g v p.2.length≤1:=by
    by_cases hi:p.2.length<v.length
    · have:g v p.2.length=v[p.2.length]:=by simp [g,qf,hi]
      rw [this];exact hv _ (qn hi)
    · have:g v p.2.length=0:=by
       simp [g,qf,yH (yt hi)]
      omega
   refine ⟨by simp [h0],by omega,?_,?_⟩
   · intro b hbm;simp only [yN,z4] at hbm;rcases hbm with h1|rfl;exact hb b h1;omega
   · rw [kP,h0,qV,qV,mul_zero,add_zero,yF,yF,pow_succ];have hdm:(g u k+g v k+p.1) % 2+2*((g u k+g v k+p.1)/2)=g u k+g v k+p.1:=by omega
     calc qV p.2+2^k*((g u k+g v k+p.1) % 2)+2^k*2*((g u k+g v k+p.1)/2)=qV p.2+2^k*((g u k+g v k+p.1) % 2+2*((g u k+g v k+p.1)/2)):=by ring
      _=qV p.2+2^k*(g u k+g v k+p.1):=by rw [hdm]
      _=(qV p.2+2^k*p.1)+2^k*g u k+2^k*g v k:=by ring
      _=(qV (u.take k)+qV (v.take k))+2^k*g u k+2^k*g v k:=by rw [h2]
      _=(qV (u.take k)+2^k*g u k)+(qV (v.take k)+2^k*g v k):=by ring
lemma j5 (t:ℕ) (u v:Q1) (hul:u.length=t) (hvl:v.length=t)
 (hu:∀ b∈u,b≤1) (hv:∀ b∈v,b≤1):
 (kI t u v).length=t∧(∀ b∈kI t u v,b≤1)∧
 qV (kI t u v)=(qV u+qV v) % 2^t:=by
 unfold kI;rcases qa5 u v hu hv t with ⟨h1,_,hb,h0⟩
 rw [vo (by omega),vo (by omega)] at h0;refine ⟨h1,hb,?_⟩
 have hlt:qV ((vN u v)^[t] (0,[])).2<2^t:=by simpa only [h1] using wS ((vN u v)^[t] (0,[])).2 hb
 rw [← h0,Yy,Yf hlt]
lemma kn (u v:Q1) (k:ℕ):
 let p:=(vN u v)^[k] (0,[])
 p.2.length=k∧(∀ b∈p.2,b≤1)∧p.1≤u.sum+v.sum:=by
 induction k with
 | zero=>simp
 | succ k ih=>
   rcases ih with ⟨h0,hb,hc⟩
   rw [qM];dsimp only [vN];set p:=(vN u v)^[k] (0,[])
   have hgu:g u p.2.length≤u.sum:=by
    by_cases hi:p.2.length<u.length
    · have:g u p.2.length=u[p.2.length]:=by simp [g,qf,hi]
      rw [this];exact List.le_sum_of_mem (qn hi)
    · have:g u p.2.length=0:=by
       simp [g,qf,yH (yt hi)]
      omega
   have hgv:g v p.2.length≤v.sum:=by
    by_cases hi:p.2.length<v.length
    · have:g v p.2.length=v[p.2.length]:=by simp [g,qf,hi]
      rw [this];exact List.le_sum_of_mem (qn hi)
    · have:g v p.2.length=0:=by
       simp [g,qf,yH (yt hi)]
      omega
   refine ⟨by simp [h0],?_,by omega⟩
   intro b hbm;simp only [yN,z4] at hbm;rcases hbm with h1|rfl;exact hb b h1;omega
lemma wj {t:Q0→ℕ} {u v:Q0→Q1}
 (ht:qi t) (hu:qS u) (hv:qS v):
 qS (fun s=>kI (t s) (u s) (v s)):=by
 obtain ⟨Pt,hPt⟩:=z8 ht;obtain ⟨Pu,hPu⟩:=z8 (zJ hu);obtain ⟨Pv,hPv⟩:=z8 (zJ hv)
 let F:Q0→Q0:=fun z=>
  let st:=(Q9 z).1;let s:=(Q9 z).2;let c:=(Q9 st).1.length;let out:=vK (Q9 st).2;let sum:=g (u s) out.length+g (v s) out.length+c
  qv (un (sum/2)) (zn (out++[sum % 2]))
 have hF:Lib.qF F:=by
  have hst:=zz;have hs:=zA;have hc:qi (fun z=>(Q9 (Q9 z).1).1.length):=yY (qZ hst);have h4:qS (fun z=>vK (Q9 (Q9 z).1).2):=vv (qo hst);have hi:qi (fun z=>(vK (Q9 (Q9 z).1).2).length):=vg h4
  have h0:qi (fun z=>g (u (Q9 z).2) (vK (Q9 (Q9 z).1).2).length+
   g (v (Q9 z).2) (vK (Q9 (Q9 z).1).2).length+
   (Q9 (Q9 z).1).1.length):=
   q9 (q9 (qO (k1 hs hu) hi) (qO (k1 hs hv) hi)) hc
  exact qy (uo h0 (qb 2))
   (zI h4 (qT (qbt h0 (qb 2))))
 have heq:∀ s k,(fun a=>F (qv a s))^[k] (qv (un 0) (zn []))=
  qv (un ((vN (u s) (v s))^[k] (0,[])).1)
   (zn ((vN (u s) (v s))^[k] (0,[])).2):=by
  intro s k;induction k with
  | zero=>rfl
  | succ k ih=>rw [qM,qM,ih];simp only [F,vN,qk,za,zU]
 let PB:Q5:=Polynomial.C 2*(Pu+Pv)+Polynomial.C 2*Pt+Polynomial.C 5
 have h5:=y6 hF (yp (qv (un 0) (zn []))) ht PB (fun s i hi=>by
  rw [heq s i,zW,za,vy];rcases kn (u s) (v s) i with ⟨hlen,hb,hc⟩
  have hsum_le:((vN (u s) (v s))^[i] (0,[])).2.sum≤ i:=by
   have:((vN (u s) (v s))^[i] (0,[])).2.sum≤((vN (u s) (v s))^[i] (0,[])).2.length*1:=by simpa only [smul_eq_mul,mul_one] using Yo _ 1 hb
   omega
  have h1:=hPt s;have h2:=hPu s;have h3:=hPv s;have hi':i≤t s:=by simpa [za] using hi
  simp only [PB,zO,z9,vT];omega)
 exact zk (vv (qo h5)) (fun s=>by dsimp only;rw [za,heq,qk,zU];rfl)
def yL (t:ℕ) (u v:Q1) (st:ℕ×Q1):ℕ×Q1:=
 let acc':=if g v st.1=0 then st.2 else kI t st.2 (ke t st.1 u)
 (st.1+1,acc')
def kK (t:ℕ) (u v:Q1):Q1:=((yL t u v)^[t] (0,qA t 0)).2
lemma qbq (t:ℕ) (u v:Q1) (hul:u.length=t)
 (hu:∀ b∈u,b≤1) (hv:∀ b∈v,b≤1):
 ∀ k,let p:=(yL t u v)^[k] (0,qA t 0)
   p.1=k∧p.2.length=t∧(∀ b∈p.2,b≤1)∧
   qV p.2=(qV u*qV (v.take k)) % 2^t:=by
 intro k;induction k with
 | zero=>
   refine ⟨rfl,zl t 0,zS t 0,?_⟩
   simp only [Yg];rw [vz];simp [qV]
 | succ k ih=>
   rcases ih with ⟨hi,h4,hb,h3⟩
   rw [qM];dsimp only [yL];set p:=(yL t u v)^[k] (0,qA t 0)
   have hgv:g v k≤1:=by
    by_cases hk:k<v.length
    · have:g v k=v[k]:=by simp [g,qf,hk]
      rw [this];exact hv _ (qn hk)
    · have:g v k=0:=by
       simp [g,qf,yH (yt hk)]
      omega
   rw [hi];split_ifs with h0
   · refine ⟨rfl,h4,hb,?_⟩
     rw [h3,yF,h0];simp
   · have h1:g v k=1:=by omega
     have h2:=j5 t p.2 (ke t k u) h4 (wM t k u) hb (qbx t k u hu);refine ⟨rfl,h2.1,h2.2.1,?_⟩
     rw [h2.2.2,h3,qaJ t k u hul hu,yF,h1,mul_one,mul_add];rw [Nat.add_mod,Yp,Yp,← Nat.add_mod];congr 1;ring
lemma wb (t:ℕ) (u v:Q1) (hul:u.length=t) (hvl:v.length=t)
 (hu:∀ b∈u,b≤1) (hv:∀ b∈v,b≤1):
 (kK t u v).length=t∧(∀ b∈kK t u v,b≤1)∧
 qV (kK t u v)=(qV u*qV v) % 2^t:=by
 rcases qbq t u v hul hu hv t with ⟨_,h1,hb,h0⟩
 rw [vo (by omega)] at h0;exact ⟨h1,hb,h0⟩
lemma jd (t:ℕ) (u v:Q1) (k:ℕ):
 let p:=(yL t u v)^[k] (0,qA t 0)
 p.1=k∧p.2.length=t∧(∀ b∈p.2,b≤1):=by
 induction k with
 | zero=>exact ⟨rfl,zl t 0,zS t 0⟩
 | succ k ih=>
   rcases ih with ⟨hi,h0,hb⟩
   rw [qM];dsimp only [yL];split_ifs
   · exact ⟨by omega,h0,hb⟩
   · rcases kn ((yL t u v)^[k] (0,qA t 0)).2 (ke t _ u) t with ⟨hl2,hb2,_⟩
     exact ⟨by omega,hl2,hb2⟩
lemma wk {t:Q0→ℕ} {u v:Q0→Q1}
 (ht:qi t) (hu:qS u) (hv:qS v):
 qS (fun s=>kK (t s) (u s) (v s)):=by
 obtain ⟨Pt,hPt⟩:=z8 ht
 let F:Q0→Q0:=fun z=>
  let st:=(Q9 z).1;let s:=(Q9 z).2;let i:=(Q9 st).1.length;let acc:=vK (Q9 st).2;let acc':=if g (v s) i=0 then acc else kI (t s) acc (ke (t s) i (u s))
  qv (un (i+1)) (zn acc')
 have hF:Lib.qF F:=by
  have hst:=zz;have hs:=zA;have hi:qi (fun z=>(Q9 (Q9 z).1).1.length):=yY (qZ hst);have h0:qS (fun z=>vK (Q9 (Q9 z).1).2):=vv (qo hst);have hts:qi (fun z=>t (Q9 z).2):=qz ht;have hus:qS (fun z=>u (Q9 z).2):=k1 hs hu;have hvs:qS (fun z=>v (Q9 z).2):=k1 hs hv
  have h0':qS (fun z=>if g (v (Q9 z).2) (Q9 (Q9 z).1).1.length=0
   then vK (Q9 (Q9 z).1).2
   else kI (t (Q9 z).2) (vK (Q9 (Q9 z).1).2)
    (ke (t (Q9 z).2) (Q9 (Q9 z).1).1.length (u (Q9 z).2))):=
   zk (yQ (qO hvs hi) (qb 0) h0 (wj hts h0 (qaK hts hi hus)))
    (fun z=>by dsimp only;split_ifs<;>rfl)
  exact qy (q9 hi (qb 1)) h0'
 have heq:∀ s k,(fun a=>F (qv a s))^[k] (qv (un 0) (zn (qA (t s) 0)))=
  qv (un ((yL (t s) (u s) (v s))^[k] (0,qA (t s) 0)).1)
   (zn ((yL (t s) (u s) (v s))^[k] (0,qA (t s) 0)).2):=by
  intro s k;induction k with
  | zero=>rfl
  | succ k ih=>rw [qM,qM,ih];simp only [F,yL,qk,za,zU]
 let PB:Q5:=Polynomial.C 4*Pt+Polynomial.C 5
 have h2:=y6 hF (qy (qb 0) (ym ht (qb 0))) ht PB
  (fun s i hi=>by
    rw [heq s i,zW,za,vy];rcases jd (t s) (u s) (v s) i with ⟨hi1,hlen,hb⟩
    have hsum:((yL (t s) (u s) (v s))^[i] (0,qA (t s) 0)).2.sum≤t s:=by have hle:=Yo _ 1 hb;simp only [smul_eq_mul,mul_one] at hle;omega
    have h1:=hPt s;have hi':i≤t s:=by simpa [za] using hi
    simp only [PB,zO,z9,vT];omega)
 exact zk (vv (qo h2)) (fun s=>by dsimp only;rw [za,heq,qk,zU];rfl)
lemma qah (t x:ℕ) (v:Q1) (hl:v.length=t) (hb:∀ b∈v,b≤1)
 (hval:qV v=x % 2^t):
 v.map (fun a=>decide (a≠0))=(zg t).map (fun i=>x.testBit i):=by
 have h2:v=qA t x:=by
  apply Yz (by rw [hl,zl]);intro i hi1 hi2;have hit:i<t:=by omega
  have h0:(qV v).testBit i=(v[i]==1):=by
   clear hval hl hi2 hit x t;induction v generalizing i with
   | nil=>simp at hi1
   | cons b vs ih=>
     have hb0:b≤1:=hb b (by simp)
     cases i with
     | zero=>
       simp only [qV,Nat.testBit_zero,List.getElem_cons_zero];have h1:(b+2*qV vs) % 2=b % 2:=by omega
       rw [h1];rcases (by omega:b=0∨b=1) with rfl|rfl<;>decide
     | succ i=>
       simp only [qV,Nat.testBit_succ,List.getElem_cons_succ];have h3:(b+2*qV vs)/2=qV vs:=by omega
       rw [h3];exact ih (fun y hy=>hb y (by simp [hy])) i (by simpa using hi1)
  have hxt:x.testBit i=(x % 2^t).testBit i:=by rw [Nat.testBit_mod_two_pow,decide_eq_true hit,Bool.true_and]
  simp only [qA,Uo,Up];rw [hxt,← hval,h0];have hvi:v[i]≤1:=hb _ (qn hi1);rcases (by omega:v[i]=0∨v[i]=1) with h|h<;>simp [h]
 rw [h2,qA,Zl];refine Zm fun i _=>?_
 dsimp only [Function.comp_apply]
 cases x.testBit i<;>decide
def Vp (x:Q0):ℕ:=(x.takeWhile id).length
def wBit (x:Q0):ℕ:=(Vp x).log2+1
def wm (x:Q0) (k:ℕ):ℕ:=if x.getD k UU then 1 else 0
def uq (x:Q0) (pos w:ℕ):ℕ:=((zg w).map (fun i=>wm x (pos+i)*2^i)).sum
lemma kM:qi Vp:=zk (qac yP (qb 0)) (fun s=>by simp [Vp])
lemma we:qi wBit:=q9 (qaG kM) (qb 1)
lemma jA (n i:ℕ) (hi:i≤n.log2):2^i≤n+1:=by
 rcases Nat.eq_zero_or_pos n with rfl|hpos
 · simp at hi;subst hi;simp
 · have h1:2^i≤2^n.log2:=Yk (by norm_num) hi;have h2:2^n.log2≤n:=Nat.log2_self_le hpos.ne';omega
end Alg
namespace Alg
open PEqualNP.Library Lib.qC Lib.ve Lib.j4 Lib.R
lemma yr {n:Q0→ℕ} (G:ℕ→Q0→ℕ) (hn:qi n)
 (hG:qi (fun t=>G (Q9 t).1.length (Q9 t).2)):
 qS (fun s=>(zg (n s)).map (fun i=>G i s)):=
 u1 (A:=id) (G:=G) yP hn hG
lemma qcv {n:Q0→ℕ} (H:ℕ→Q0→Q1) (hn:qi n)
 (hH:qS (fun t=>H (Q9 t).1.length (Q9 t).2)):
 qS (fun s=>(zg (n s)).flatMap (fun i=>H i s)):=
 qdb (A:=id) (H:=H) yP hn hH
lemma qav {n:Q0→ℕ} (H:ℕ→Q0→Q1) (hn:qi n)
 (hH:qS (fun t=>H (Q9 t).1.length (Q9 t).2)):
 LLR (fun s=>(zg (n s)).map (fun i=>H i s)):=
 qb8 (A:=id) (H:=H) yP hn hH
lemma jT {n:Q0→ℕ} (H:ℕ→Q0→Q2) (hn:qi n)
 (hH:LLR (fun t=>H (Q9 t).1.length (Q9 t).2)):
 LLR (fun s=>(zg (n s)).flatMap (fun i=>H i s)):=
 qdp (A:=id) (H:=H) yP hn hH
lemma zm {v:Q0→Q1} (hv:qS v):qS (fun t=>v (Q9 t).2):=k1 zA hv
lemma zK {S:Q0→Q2} (hS:LLR S):LLR (fun t=>S (Q9 t).2):=qdo zA hS
lemma k0 {a:Q0→ℕ} (ha:qi a):qi (fun s=>if a s=0 then 0 else 1):=z5 ha (qb 0) (qb 0) (qb 1)
lemma kw {a:Q0→ℕ} (ha:qi a):qi (fun s=>if a s=0 then 1 else 0):=z5 ha (qb 0) (qb 1) (qb 0)
lemma yD {a b:Q0→ℕ} {x y:Q0→Q1}
 (ha:qi a) (hb:qi b) (hx:qS x) (hy:qS y):
 qS (fun s=>if a s=b s then x s else y s):=
 zk (yQ ha hb hx hy) (fun s=>by dsimp only;split_ifs<;>rfl)
lemma qbS {a b:Q0→ℕ} {x y:Q0→Q1}
 (ha:qi a) (hb:qi b) (hx:qS x) (hy:qS y):
 qS (fun s=>if a s<b s then x s else y s):=
 zk (jG ha hb hx hy) (fun s=>by dsimp only;split_ifs<;>rfl)
lemma uI {a b:Q0→ℕ} {x y:Q0→Q2}
 (ha:qi a) (hb:qi b) (hx:LLR x) (hy:LLR y):
 LLR (fun s=>if a s=b s then x s else y s):=
 zk (yQ ha hb hx hy) (fun s=>by dsimp only;split_ifs<;>rfl)
lemma uJ {a b:Q0→ℕ} {x y:Q0→Q2}
 (ha:qi a) (hb:qi b) (hx:LLR x) (hy:LLR y):
 LLR (fun s=>if a s<b s then x s else y s):=
 zk (jG ha hb hx hy) (fun s=>by dsimp only;split_ifs<;>rfl)
def yM (n t:ℕ):Q2:=(zg (n/2+1)).map (fun _=>qA t 0)
def zx (m:ℕ) (idx:Q1) (st:ℕ×Q1):ℕ×Q1:=
 let i:=st.2.length
 let d:=g idx i
 if st.1=0 then (0,st.2++[d])
 else if d+1< m+1 then (0,st.2++[d+1])
 else (1,st.2++[0])
def kY (m:ℕ) (idx:Q1):ℕ×Q1:=(zx m idx)^[idx.length] (1,[])
lemma wC (m:ℕ) (idx:Q1) (k:ℕ):
 let p:=(zx m idx)^[k] (1,[])
 p.1≤1∧p.2.length=k∧p.2.sum≤(idx.take k).sum+k:=by
 induction k with
 | zero=>simp
 | succ k ih=>
   rcases ih with ⟨hc,hl,hsum⟩
   rw [qM];dsimp only [zx];set p:=(zx m idx)^[k] (1,[])
   have hd:(idx.take k).sum+g idx p.2.length=(idx.take (k+1)).sum:=by
    rw [hl];by_cases hi:k< idx.length
    · rw [Yn hi,Zw,ZE];have:g idx k=idx[k]:=by simp [g,qf,hi]
      rw [this]
    · rw [vo (show idx.length≤k by omega),
       vo (show idx.length≤k+1 by omega)]
      have:g idx k=0:=by simp [g,qf,yH (yt hi)]
      omega
   split_ifs<;>refine ⟨by omega,by simp [hl],by simp only [Zw,ZE];omega⟩
lemma qbF {m:Q0→ℕ} {idx:Q0→Q1}
 (hm:qi m) (hidx:qS idx):
 Lib.qF (fun s=>qv (un (kY (m s) (idx s)).1) (zn (kY (m s) (idx s)).2)):=by
 obtain ⟨Pl,hPl⟩:=z8 (vg hidx);obtain ⟨Ps,hPs⟩:=z8 (zJ hidx)
 let F:Q0→Q0:=fun z=>
  let st:=(Q9 z).1;let s:=(Q9 z).2;let c:=(Q9 st).1.length;let out:=vK (Q9 st).2;let d:=g (idx s) out.length
  if c=0 then qv (un 0) (zn (out++[d]))
  else if d+1< m s+1 then qv (un 0) (zn (out++[d+1]))
  else qv (un 1) (zn (out++[0]))
 have hF:Lib.qF F:=by
  have hc:=yY (qZ zz);have h0:=vv (qo zz);have hd:=qO (zm hidx) (vg h0);have hms:=qz hm
  exact yQ hc (qb 0)
   (qy (qb 0) (zI h0 (qT hd)))
   (jG (q9 hd (qb 1)) (q9 hms (qb 1)) (qy (qb 0) (zI h0 (qT (q9 hd (qb 1))))) (qy (qb 1) (zI h0 (qT (qb 0)))))
 have heq:∀ s k,(fun a=>F (qv a s))^[k] (qv (un 1) (zn []))=
  qv (un ((zx (m s) (idx s))^[k] (1,[])).1)
   (zn ((zx (m s) (idx s))^[k] (1,[])).2):=by
  intro s k;induction k with
  | zero=>rfl
  | succ k ih=>rw [qM,qM,ih];simp only [F,zx,qk,za,zU];split_ifs<;>rfl
 let PB:Q5:=Ps+Polynomial.C 2*Pl+Polynomial.C 5
 have h3:=y6 hF (yp (qv (un 1) (zn []))) (vg hidx) PB (fun s i hi=>by
  rw [heq s i,zW,za,vy];rcases wC (m s) (idx s) i with ⟨hc,hl,hsum⟩
  have htake:((idx s).take i).sum≤(idx s).sum:=by have h1:=congrArg List.sum (List.take_append_drop i (idx s));rw [Zw] at h1;omega
  have hi':i≤(idx s).length:=by simpa [za] using hi
  have h1:=hPl s;have h2:=hPs s;simp only [PB,zO,z9,vT];omega)
 exact zk h3 (fun s=>by rw [za,heq];rfl)
def yu (v:Q1):ℕ:=
 if ((zg v.length).map (fun i=>
     ((zg v.length).map (fun k=>if i<k then (if g v i=g v k then 1 else 0) else 0)).sum)).sum=0
 then 1 else 0
def zc (um R:Q1):Q1:=(zg R.length).flatMap (fun i=>if g um (g R i)=1 then [g R i] else [])
lemma qbr {v:Q0→Q1} (hv:qS v):qi (fun s=>yu (v s)):=
 kw (zJ (yr (fun i s=>
  ((zg (v s).length).map (fun k=>if i<k then (if g (v s) i=g (v s) k then 1 else 0) else 0)).sum)
  (vg hv)
  (zJ (yr (fun k z=>
    let i:=(Q9 z).1.length;let s:=(Q9 z).2
    if i<k then (if g (v s) i=g (v s) k then 1 else 0) else 0)
    (vg (zm hv))
    (let hv2:=zm (zm hv)
     let hi:=qz qs
     kz hi qs (z5 (qO hv2 hi) (qO hv2 qs) (qb 1) (qb 0))
      (qb 0))))))
lemma jg {um R:Q0→Q1} (hum:qS um) (hR:qS R):
 qS (fun s=>zc (um s) (R s)):=
 qcv (fun i s=>if g (um s) (g (R s) i)=1 then [g (R s) i] else []) (vg hR)
  (let hv:=qO (zm hR) qs
   yD (qO (zm hum) hv) (qb 1) (qT hv) jV)
def jv (F:Q2):ℕ:=
 if ((zg F.length).map (fun r=>if (gg F r).length<2 then 1 else 0)).sum=0
 then 0 else 1
def vl (F:Q2):ℕ:=
 ((zg F.length).map (fun i=>
   if ((zg (i+1)).map (fun r=>if (gg F r).length=2 then 1 else 0)).sum=0
   then 1 else 0)).sum
structure Qn where
 dead:ℕ
 kF:ℕ
 um:Q1
 F:Q2
def yb (n:ℕ) (st:Qn):Qn:=if st.dead=1 then st
 else if jv st.F=1 then ⟨1,st.kF,st.um,st.F⟩
 else
  let idx:=vl st.F
  if idx=st.F.length then st
  else
   let e:=gg st.F idx
   let p:=g e 0;let q:=g e 1
   let um':=(zg n).map (fun v=>if v=p then 0 else if v=q then 0 else if g st.um v=0 then 0 else 1)
   let F':=(zg st.F.length).flatMap (fun r=>if r=idx then [] else [zc um' (gg st.F r)])
   ⟨0,st.kF+1,um',F'⟩
def kD (n:ℕ) (um:Q1) (F:Q2):Qn:=(yb n)^[n] ⟨0,0,um,F⟩
lemma jJ (um R:Q1):
 (zc um R).length+(zc um R).sum≤R.length+R.sum:=by
 have h0:∀ k,k≤R.length→
  let fl:=(zg k).flatMap (fun i=>if g um (g R i)=1 then [g R i] else [])
  fl.length+fl.sum≤k+(R.take k).sum:=by
  intro k;induction k with
  | zero=>intro _;simp
  | succ k ih=>
    intro hk;dsimp only
    rw [zP,ZD,YA,
     Zg,Zw,Yn (by omega),
     Zw,ZE]
    have hprev:=ih (by omega);have hgR:g R k=R[k]'(by omega):=by simp [g,qf,show k<R.length by omega]
    split_ifs<;>simp only [ZC,Uk,YB,ZE,hgR]<;>omega
 have h:=h0 R.length le_rfl;rwa [List.take_length] at h
lemma qbN (n:ℕ) (um0:Q1) (F0:Q2)
 (hum0:um0.length=n∧∀ b∈um0,b≤1):
 ∀ k,let st:=(yb n)^[k] ⟨0,0,um0,F0⟩
   st.dead≤1∧st.kF≤k∧st.um.length=n∧(∀ b∈st.um,b≤1)∧
   st.F.length≤F0.length∧
   (st.F.map (fun v=>v.length+v.sum)).sum≤(F0.map (fun v=>v.length+v.sum)).sum:=by
 intro k;induction k with
 | zero=>dsimp only [Yg];exact ⟨by omega,le_rfl,hum0.1,hum0.2,le_rfl,le_rfl⟩
 | succ k ih=>
   rcases ih with ⟨hd,hk,h0,h4,hfl,hfw⟩
   rw [qM];dsimp only [yb];set st:=(yb n)^[k] ⟨0,0,um0,F0⟩;split_ifs with h1 h2 h3
   · exact ⟨hd,by omega,h0,h4,hfl,hfw⟩
   · dsimp only;exact ⟨le_rfl,by omega,h0,h4,hfl,hfw⟩
   · exact ⟨hd,by omega,h0,h4,hfl,hfw⟩
   · set e:=gg st.F (vl st.F)
     set um':=(zg n).map (fun v=>if v=g e 0 then 0 else if v=g e 1 then 0 else if g st.um v=0 then 0 else 1)
     set F':=(zg st.F.length).flatMap (fun r=>if r=vl st.F then [] else [zc um' (gg st.F r)])
     have h7:∀ b∈um',b≤1:=by
      intro b hb;simp only [um',qQ] at hb;rcases hb with ⟨_,_,rfl⟩
      split_ifs<;>omega
     have h6:F'.length≤ st.F.length:=by
      have h5:∀ m,((zg m).flatMap (fun r=>
       if r=vl st.F then [] else [zc um' (gg st.F r)])).length≤ m:=by
       intro m;induction m with
       | zero=>simp
       | succ m ihm=>rw [zP,ZD,YA,Zg];split_ifs<;>simp only [ZC,Uk,add_zero]<;>omega
      exact h5 st.F.length
     have h8:(F'.map (fun v=>v.length+v.sum)).sum≤(st.F.map (fun v=>v.length+v.sum)).sum:=by
      have h5:∀ m,m≤ st.F.length→
       (((zg m).flatMap (fun r=>
         if r=vl st.F then [] else [zc um' (gg st.F r)])).map
         (fun v=>v.length+v.sum)).sum≤((st.F.take m).map (fun v=>v.length+v.sum)).sum:=by
       intro m;induction m with
       | zero=>intro _;simp
       | succ m ihm=>
         intro hm
         rw [zP,ZD,YA,ZQ,
          Zw,Yn (by omega),ZQ,
          Zw,yi,ZE]
         have hp:=ihm (by omega)
         have hgg:gg st.F m=st.F[m]'(by omega):=by simp [gg,qf,show m<st.F.length by omega]
         split_ifs
         · simp only [List.map_nil,YB,add_zero];omega
         · simp only [yi,ZE,hgg];have:=jJ um' (st.F[m]'(by omega));omega
      have:=h5 st.F.length le_rfl;rwa [List.take_length] at this
     dsimp only;exact ⟨by omega,by omega,by simp [um'],h7,h6.trans hfl,h8.trans hfw⟩
def vQ (st:Qn):Q0:=qv (zn [st.dead,st.kF]) (qv (zn st.um) (zR st.F))
lemma qbJ {F:Q0→Q2} (hF:LLR F):qi (fun s=>jv (F s)):=
 k0 (zJ (yr (fun r s=>if (gg (F s) r).length<2 then 1 else 0) (vr hF)
  (kz (vg (vw (zK hF) qs)) (qb 2) (qb 1) (qb 0))))
lemma qaW {F:Q0→Q2} (hF:LLR F):qi (fun s=>vl (F s)):=
 zJ (yr (fun i s=>
  if ((zg (i+1)).map (fun r=>if (gg (F s) r).length=2 then 1 else 0)).sum=0
  then 1 else 0) (vr hF)
  (kw (zJ (yr (fun r z=>if (gg (F (Q9 z).2) r).length=2 then 1 else 0)
    (q9 qs (qb 1))
    (z5 (vg (vw (zK (zK hF)) qs)) (qb 2) (qb 1) (qb 0))))))
lemma qbD {n p q:Q0→ℕ} {um:Q0→Q1}
 (hn:qi n) (hp:qi p) (hq:qi q) (hum:qS um):
 qS (fun z=>(zg (n z)).map (fun v=>if v=p z then 0 else if v=q z then 0 else if g (um z) v=0 then 0 else 1)):=
 yr (fun v z=>if v=p z then 0 else if v=q z then 0 else if g (um z) v=0 then 0 else 1) hn
  (z5 qs (qz hp) (qb 0) (z5 qs (qz hq) (qb 0) (k0 (qO (zm hum) qs))))
lemma qcj {idx:Q0→ℕ} {um:Q0→Q1} {F:Q0→Q2}
 (hidx:qi idx) (hum:qS um) (hF:LLR F):
 LLR (fun z=>(zg (F z).length).flatMap (fun r=>if r=idx z then [] else [zc (um z) (gg (F z) r)])):=
 jT (fun r z=>if r=idx z then [] else [zc (um z) (gg (F z) r)]) (vr hF)
  (uI qs (qz hidx) uj (uK (jg (zm hum) (vw (zK hF) qs))))
lemma qbG {n:Q0→ℕ} {um:Q0→Q1} {F:Q0→Q2}
 (hn:qi n) (hum:qS um) (hF:LLR F)
 (hum0:∀ s,(um s).length=n s∧∀ b∈um s,b≤1):
 Lib.qF (fun s=>vQ (kD (n s) (um s) (F s))):=by
 obtain ⟨Pn,hPn⟩:=z8 hn;obtain ⟨PF,hPF⟩:=yV _ hF
 have h7:∀ S:Q2,S.length+(S.map (fun v=>v.length+v.sum)).sum≤(zR S).length:=by
  intro S;induction S with
  | nil=>simp
  | cons v S ih=>
    have hd:∀ w:Q0,(dbl w).length=2*w.length:=fun w=>by
     induction w with
     | nil=>rfl
     | cons _ _ ihw=>simp only [qb3,qI,ihw];omega
    simp only [ju,qI,Zg,hd,vy,Zv,Zo];omega
 let Step:Q0→Q0:=fun z=>
  let st:=(Q9 z).1;let n':=n (Q9 z).2;let hdr:=vK (Q9 st).1;let dead:=g hdr 0;let kF:=g hdr 1;let um':=vK (Q9 (Q9 st).2).1;let F':=ko (Q9 (Q9 st).2).2
  vQ (yb n' ⟨dead,kF,um',F'⟩)
 have ha:Lib.qF Step:=by
  have hst:=zz;have hn':=qz hn;have h3:=vv (qZ hst);have h4:=qO h3 (qb 0);have hkF:=qO h3 (qb 1);have hum':=vv (qZ (qo hst));have hF':=kZ (qo (qo hst))
  have h2:Lib.qF (fun z=>vQ ⟨g (vK (Q9 (Q9 z).1).1) 0,
   g (vK (Q9 (Q9 z).1).1) 1,
   vK (Q9 (Q9 (Q9 z).1).2).1,
   ko (Q9 (Q9 (Q9 z).1).2).2⟩):=
   qy (zI (qT h4) (qT hkF)) (qy hum' hF')
  have h1:Lib.qF (fun z=>vQ ⟨1,
   g (vK (Q9 (Q9 z).1).1) 1,
   vK (Q9 (Q9 (Q9 z).1).2).1,
   ko (Q9 (Q9 (Q9 z).1).2).2⟩):=
   qy (zI (qT (qb 1)) (qT hkF)) (qy hum' hF')
  have h6:=qaW hF';have he:=vw hF' h6;have hp:=qO he (qb 0);have hq:=qO he (qb 1);have h0:=qbD hn' hp hq hum';have h8:=qcj h6 h0 hF'
  have hb:=qy (zI (qT (qb 0)) (qT (q9 hkF (qb 1))))
   (qy h0 h8)
  exact zk (yQ h4 (qb 1) h2 (yQ (qbJ hF') (qb 1) h1
   (yQ h6 (vr hF') h2 hb))) (fun z=>by
   simp only [Step,yb];split_ifs<;>rfl)
 have heq:∀ s k,(fun a=>Step (qv a s))^[k] (vQ ⟨0,0,um s,F s⟩)=
  vQ ((yb (n s))^[k] ⟨0,0,um s,F s⟩):=by
  intro s k;induction k with
  | zero=>rfl
  | succ k ih=>rw [qM,qM,ih];simp only [Step,vQ,qk,zU,yl,g,Uq,List.getD_cons_succ]
 let PB:Q5:=Polynomial.C 10*Pn+Polynomial.C 4*PF+Polynomial.C 20
 have h5:Lib.qF (fun s=>vQ ⟨0,0,um s,F s⟩):=qy (zI (qT (qb 0)) (qT (qb 0))) (qy hum hF)
 have h9:=y6 ha h5 hn PB (fun s i hi=>by
  rw [heq s i,vQ,zW,zW,vy,vy];rcases qbN (n s) (um s) (F s) (hum0 s) i with ⟨hd,hk,huml,hc,hfl,hfw⟩
  have hums:((yb (n s))^[i] ⟨0,0,um s,F s⟩).um.sum≤n s:=by have hle:=Yo _ 1 hc;simp only [smul_eq_mul,mul_one] at hle;omega
  have hFenc:=kp ((yb (n s))^[i] ⟨0,0,um s,F s⟩).F;have hFw0:=h7 (F s);have hPF0:=hPF s;have hPn0:=hPn s;have hi':i≤n s:=by simpa [za] using hi
  simp only [qI,ZC,Zo,YB,PB,zO,z9,vT];omega)
 exact zk h9 (fun s=>by rw [za,heq];rfl)
def vX (n:ℕ) (F:Q2) (vm:Q1):Q1:=
 (zg n).map (fun v=>
   if g vm v=1 then 1
   else if ((zg F.length).map (fun r=>
    (if ((zg (gg F r).length).map (fun i=>if g (gg F r) i=v then 1 else 0)).sum=0 then 0 else 1)*
    (if ((zg (gg F r).length).map (fun i=>g vm (g (gg F r) i))).sum=0 then 0 else 1))).sum=0
   then 0 else 1)
def zN (n:ℕ) (F:Q2) (u:ℕ):Q1:=(vX n F)^[n] ((zg n).map (fun v=>if v=u then 1 else 0))
def y1 (n:ℕ) (um:Q1) (F:Q2) (u:ℕ):ℕ:=
 if g um u=1 then
  if ((zg u).map (fun v=>g (zN n F u) v)).sum=0 then 1 else 0
 else 0
def yA (n:ℕ) (F:Q2) (u:ℕ):ℕ:=(zN n F u).sum
def yG (n:ℕ) (F:Q2) (u:ℕ):ℕ:=
 let cm:=zN n F u
 ((zg F.length).map (fun r=>
   if ((zg (gg F r).length).map (fun i=>1-g cm (g (gg F r) i))).sum=0
   then 1 else 0)).sum
def yT (n:ℕ) (um:Q1) (F:Q2):ℕ:=
 if ((zg n).map (fun u=>if y1 n um F u=1 then (if yA n F u<2*yG n F u then 1 else 0) else 0)).sum=0
 then 0 else 1
def kN (n:ℕ) (um:Q1) (F:Q2):ℕ:=
 ((zg n).map (fun u=>if y1 n um F u=1 then (if yA n F u=2*yG n F u then 1 else 0) else 0)).sum
def kx (n:ℕ) (um:Q1) (F:Q2):ℕ:=
 ((zg n).map (fun u=>if y1 n um F u=1 then (if yA n F u=2*yG n F u+1 then 1 else 0) else 0)).sum
def vZ (n t:ℕ) (um:Q1) (F:Q2) (st:ℕ×Q1):ℕ×Q1:=
 let u:=st.1
 let acc':=if y1 n um F u=1 then
  (if yA n F u=2*yG n F u+1 then kK t st.2 (qA t (yA n F u)) else st.2)
  else st.2
 (u+1,acc')
def vS (n t:ℕ) (um:Q1) (F:Q2):Q1:=((vZ n t um F)^[n] (0,qA t 1)).2
def vW (t cols:ℕ) (st:ℕ×(Q2)×(Q2)):
    ℕ×(Q2)×(Q2):=
 let r:=st.1;let prev:=st.2.1;let cur:=st.2.2;let rB:=qA t r
 let next:=(zg cols).map (fun m=>
  if m=0 then qA t 1
  else kI t (gg cur m) (kK t rB (gg prev (m-1))))
 (r+1,cur,next)
def yC (t cols T:ℕ):Q2:=
 let prev0:=(zg cols).map (fun _=>qA t 0)
 let cur0:=(zg cols).map (fun m=>if m=0 then qA t 1 else qA t 0)
 ((vW t cols)^[T] (0,prev0,cur0)).2.2
lemma qbU {n:Q0→ℕ} {F:Q0→Q2} {vm:Q0→Q1}
 (hn:qi n) (hF:LLR F) (hvm:qS vm):qS (fun s=>vX (n s) (F s) (vm s)):=
 yr (fun v s=>
  if g (vm s) v=1 then 1
  else if ((zg (F s).length).map (fun r=>
   (if ((zg (gg (F s) r).length).map (fun i=>if g (gg (F s) r) i=v then 1 else 0)).sum=0 then 0 else 1)*
   (if ((zg (gg (F s) r).length).map (fun i=>g (vm s) (g (gg (F s) r) i))).sum=0 then 0 else 1))).sum=0
  then 0 else 1) hn
  (z5 (qO (zm hvm) qs) (qb 1) (qb 1)
    (k0 (zJ (yr (fun r z=>
      let v:=(Q9 z).1.length;let s:=(Q9 z).2
      (if ((zg (gg (F s) r).length).map (fun i=>if g (gg (F s) r) i=v then 1 else 0)).sum=0 then 0 else 1)*
      (if ((zg (gg (F s) r).length).map (fun i=>g (vm s) (g (gg (F s) r) i))).sum=0 then 0 else 1))
      (vr (zK hF))
      (by
        have hrow:=vw (zK (zK hF)) qs;have hv2:=qz qs;have hvm2:=zm (zm hvm)
        have h1:=k0 (zJ (yr (fun i y=>
         if g (gg (F (Q9 (Q9 y).2).2) (Q9 y).1.length) i=(Q9 (Q9 y).2).1.length then 1 else 0)
         (vg hrow)
         (z5 (qO (zm hrow) qs) (qz hv2) (qb 1) (qb 0))))
        have h2:=k0 (zJ (yr (fun i y=>
         g (vm (Q9 (Q9 y).2).2)
           (g (gg (F (Q9 (Q9 y).2).2) (Q9 y).1.length) i))
         (vg hrow)
         (qO (zm hvm2) (qO (zm hrow) qs))))
        exact vn h1 h2)))))
lemma uC {n u:Q0→ℕ} {F:Q0→Q2}
 (hn:qi n) (hF:LLR F) (hu:qi u):qS (fun s=>zN (n s) (F s) (u s)):=by
 obtain ⟨Pn,hPn⟩:=z8 hn
 have h2:qS (fun z=>vX (n (Q9 z).2) (F (Q9 z).2) (vK (Q9 z).1)):=qbU (qz hn) (zK hF) (vv zz)
 have h3:qS (fun s=>(zg (n s)).map (fun v=>if v=u s then 1 else 0)):=
  yr (fun v s=>if v=u s then 1 else 0) hn
   (z5 qs (qz hu) (qb 1) (qb 0))
 have heq:∀ s k,(fun a=>zn (vX (n s) (F s) (vK a)))^[k]
  (zn ((zg (n s)).map (fun v=>if v=u s then 1 else 0)))=
  zn ((vX (n s) (F s))^[k] ((zg (n s)).map (fun v=>if v=u s then 1 else 0))):=by
  intro s k;induction k with
  | zero=>rfl
  | succ k ih=>rw [qM,qM,ih,zU]
 have h4:∀ s k,let v:=(vX (n s) (F s))^[k] ((zg (n s)).map (fun v=>if v=u s then 1 else 0))
  v.length=n s∧∀ b∈v,b≤1:=by
  intro s k;induction k with
  | zero=>
    simp only [Yg];refine ⟨by simp,fun b hb=>?_⟩
    simp only [qQ] at hb;rcases hb with ⟨_,_,rfl⟩;split_ifs<;>omega
  | succ k _=>
    rw [qM];refine ⟨by simp [vX],fun b hb=>?_⟩
    simp only [vX,qQ] at hb;rcases hb with ⟨_,_,rfl⟩;split_ifs<;>omega
 let PB:Q5:=Polynomial.C 2*Pn+Polynomial.C 2
 have h0:=y6 h2 h3 hn PB (fun s i _=>by
  have heq':(fun a=>zn (vX (n (Q9 (qv a s)).2) (F (Q9 (qv a s)).2)
   (vK (Q9 (qv a s)).1)))^[i]
   (zn ((zg (n s)).map (fun v=>if v=u s then 1 else 0)))=
   zn ((vX (n s) (F s))^[i] ((zg (n s)).map (fun v=>if v=u s then 1 else 0))):=by
   convert heq s i using 1;congr 1;funext a;simp [qk]
  rw [heq',vy];rcases h4 s i with ⟨hl,hb⟩
  have hs:=by simpa only [smul_eq_mul,mul_one] using Yo _ 1 hb
  have h1:=hPn s;simp only [PB,zO,z9,vT];omega)
 exact zk h0 (fun s=>by
  dsimp only;rw [za];unfold zN
  convert heq s (n s) using 1;congr 1;funext a;simp [qk])
lemma uN {n u:Q0→ℕ} {um:Q0→Q1} {F:Q0→Q2}
 (hn:qi n) (hum:qS um) (hF:LLR F) (hu:qi u):
 qi (fun s=>y1 (n s) (um s) (F s) (u s)):=
 z5 (qO hum hu) (qb 1)
  (kw (zJ (yr (fun v s=>g (zN (n s) (F s) (u s)) v) hu
    (qO (zm (uC hn hF hu)) qs))))
  (qb 0)
lemma uM {n u:Q0→ℕ} {F:Q0→Q2}
 (hn:qi n) (hF:LLR F) (hu:qi u):qi (fun s=>yA (n s) (F s) (u s)):=
 zJ (uC hn hF hu)
lemma ur {n u:Q0→ℕ} {F:Q0→Q2}
 (hn:qi n) (hF:LLR F) (hu:qi u):qi (fun s=>yG (n s) (F s) (u s)):=by
 have hcm:=uC hn hF hu
 exact zJ (yr (fun r s=>
  if ((zg (gg (F s) r).length).map (fun i=>1-g (zN (n s) (F s) (u s)) (g (gg (F s) r) i))).sum=0
  then 1 else 0) (vr hF)
  (let hrow:=vw (zK hF) qs
   kw (zJ (yr (fun i z=>
    1-g (zN (n (Q9 z).2) (F (Q9 z).2) (u (Q9 z).2))
     (g (gg (F (Q9 z).2) (Q9 z).1.length) i))
    (vg hrow)
    (yj (qb 1) (qO (zm (zm hcm)) (qO (zm hrow) qs)))))))
lemma qcn {n:Q0→ℕ} {um:Q0→Q1} {F:Q0→Q2}
 (hn:qi n) (hum:qS um) (hF:LLR F):qi (fun s=>yT (n s) (um s) (F s)):=
 k0 (zJ (yr (fun u s=>
  if y1 (n s) (um s) (F s) u=1 then
   if yA (n s) (F s) u<2*yG (n s) (F s) u then 1 else 0
  else 0) hn
  (let hn2:=qz hn;let hum2:=zm hum;let hF2:=zK hF
   z5 (uN hn2 hum2 hF2 qs) (qb 1)
    (kz (uM hn2 hF2 qs) (vn (qb 2) (ur hn2 hF2 qs)) (qb 1) (qb 0)) (qb 0))))
lemma qbK {n:Q0→ℕ} {um:Q0→Q1} {F:Q0→Q2}
 (hn:qi n) (hum:qS um) (hF:LLR F):qi (fun s=>kN (n s) (um s) (F s)):=
 zJ (yr (fun u s=>
  if y1 (n s) (um s) (F s) u=1 then
   if yA (n s) (F s) u=2*yG (n s) (F s) u then 1 else 0
  else 0) hn
  (let hn2:=qz hn;let hum2:=zm hum;let hF2:=zK hF
   z5 (uN hn2 hum2 hF2 qs) (qb 1)
    (z5 (uM hn2 hF2 qs) (vn (qb 2) (ur hn2 hF2 qs)) (qb 1) (qb 0)) (qb 0)))
lemma qbL {n:Q0→ℕ} {um:Q0→Q1} {F:Q0→Q2}
 (hn:qi n) (hum:qS um) (hF:LLR F):qi (fun s=>kx (n s) (um s) (F s)):=
 zJ (yr (fun u s=>
  if y1 (n s) (um s) (F s) u=1 then
   if yA (n s) (F s) u=2*yG (n s) (F s) u+1 then 1 else 0
  else 0) hn
  (let hn2:=qz hn;let hum2:=zm hum;let hF2:=zK hF
   z5 (uN hn2 hum2 hF2 qs) (qb 1)
    (z5 (uM hn2 hF2 qs) (q9 (vn (qb 2) (ur hn2 hF2 qs)) (qb 1)) (qb 1) (qb 0)) (qb 0)))
lemma wh (n t:ℕ) (um:Q1) (F:Q2) (k:ℕ):
 let p:=(vZ n t um F)^[k] (0,qA t 1)
 p.1=k∧p.2.length=t∧∀ b∈p.2,b≤1:=by
 induction k with
 | zero=>exact ⟨rfl,zl t 1,zS t 1⟩
 | succ k ih=>
   rcases ih with ⟨h1,h2,h3⟩
   rw [qM];dsimp only [vZ];split_ifs
   · rcases jd t _ (qA t _) t with ⟨_,hl,hb⟩
     exact ⟨by omega,hl,hb⟩
   · exact ⟨by omega,h2,h3⟩
   · exact ⟨by omega,h2,h3⟩
lemma qay {n t:Q0→ℕ} {um:Q0→Q1} {F:Q0→Q2}
 (hn:qi n) (ht:qi t) (hum:qS um) (hF:LLR F):
 qS (fun s=>vS (n s) (t s) (um s) (F s)):=by
 obtain ⟨Pn,hPn⟩:=z8 hn;obtain ⟨Pt,hPt⟩:=z8 ht
 let Step:Q0→Q0:=fun z=>
  let st:=(Q9 z).1;let s:=(Q9 z).2;let u:=(Q9 st).1.length;let acc:=vK (Q9 st).2;let p:=vZ (n s) (t s) (um s) (F s) (u,acc)
  qv (un p.1) (zn p.2)
 have h5:Lib.qF Step:=by
  have hu:=yY (qZ zz);have h0:=vv (qo zz);have hns:=qz hn;have hts:=qz ht;have h6:=zm hum;have hFs:=zK hF;have hcs:=uM hns hFs hu;have hct:=ur hns hFs hu
  have h7:=yD (uN hns h6 hFs hu) (qb 1)
   (yD hcs (q9 (vn (qb 2) hct) (qb 1)) (wk hts h0 (ym hts hcs)) h0) h0
  exact zk (qy (q9 hu (qb 1)) h7) (fun z=>by simp only [Step,vZ])
 have heq:∀ s k,(fun a=>Step (qv a s))^[k] (qv (un 0) (zn (qA (t s) 1)))=
  qv (un ((vZ (n s) (t s) (um s) (F s))^[k] (0,qA (t s) 1)).1)
   (zn ((vZ (n s) (t s) (um s) (F s))^[k] (0,qA (t s) 1)).2):=by
  intro s k;induction k with
  | zero=>rfl
  | succ k ih=>rw [qM,qM,ih];simp only [Step,qk,za,zU]
 let PB:Q5:=Polynomial.C 2*Pn+Polynomial.C 2*Pt+Polynomial.C 5
 have h4:=y6 h5 (qy (qb 0) (ym ht (qb 1))) hn PB
  (fun s i hi=>by
    rw [heq s i,zW,za,vy];rcases wh (n s) (t s) (um s) (F s) i with ⟨h1,h2,h3⟩
    have hsum:=by simpa only [smul_eq_mul,mul_one] using Yo _ 1 h3
    have hi':i≤n s:=by simpa [za] using hi
    have hPn0:=hPn s;have hPt0:=hPt s;simp only [PB,zO,z9,vT];omega)
 exact zk (vv (qo h4)) (fun s=>by dsimp only;rw [za,heq,qk,zU];rfl)
lemma wa (t cols:ℕ) (k:ℕ):
 let prev0:=(zg cols).map (fun _=>qA t 0)
 let cur0:=(zg cols).map (fun m=>if m=0 then qA t 1 else qA t 0);let p:=(vW t cols)^[k] (0,prev0,cur0)
 p.1=k∧p.2.1.length=cols∧p.2.2.length=cols∧
 (∀ v∈p.2.1,v.length=t∧∀ b∈v,b≤1)∧
 (∀ v∈p.2.2,v.length=t∧∀ b∈v,b≤1):=by
 induction k with
 | zero=>
   dsimp only [Yg];refine ⟨rfl,by simp,by simp,?_,?_⟩
   · intro v hv;simp only [qQ] at hv;rcases hv with ⟨_,_,rfl⟩
     exact ⟨zl t 0,zS t 0⟩
   · intro v hv;simp only [qQ] at hv;rcases hv with ⟨_,_,rfl⟩
     split_ifs
     · exact ⟨zl t 1,zS t 1⟩
     · exact ⟨zl t 0,zS t 0⟩
 | succ k ih=>
   dsimp only;rcases ih with ⟨h1,h2,h3,h4,h5⟩
   rw [qM];dsimp only [vW];refine ⟨by omega,h3,by simp,h5,?_⟩
   intro v hv;simp only [qQ] at hv;rcases hv with ⟨m,_,rfl⟩
   split_ifs
   · exact ⟨zl t 1,zS t 1⟩
   · rcases kn _ _ t with ⟨hl,hb,_⟩
     exact ⟨hl,hb⟩
lemma kJ (t cols:ℕ) (S:Q2)
 (hSl:S.length=cols) (hSb:∀ v∈S,v.length=t∧∀ b∈v,b≤1):
 (zR S).length≤cols+4*cols*t:=by
 have h1:=kp S
 have h2:(S.map (fun v=>v.length+v.sum)).sum≤cols*(2*t):=by
  have hle:∀ x∈S.map (fun v=>v.length+v.sum),x≤2*t:=by
   intro x hx;simp only [qQ] at hx;rcases hx with ⟨v,hv,rfl⟩
   rcases hSb v hv with ⟨hvl,hvb⟩
   have hs:=Yo v 1 hvb;simp only [smul_eq_mul,mul_one] at hs;omega
  have hs2:=Yo (S.map (fun v=>v.length+v.sum)) (2*t) hle;simp only [zM,hSl,smul_eq_mul] at hs2;exact hs2
 nlinarith
lemma wY {t cols r:Q0→ℕ} {prev cur:Q0→Q2}
 (ht:qi t) (Qz:qi cols) (hr:qi r) (hprev:LLR prev) (hcur:LLR cur):
 LLR (fun s=>(zg (cols s)).map (fun m=>
  if m=0 then qA (t s) 1
  else kI (t s) (gg (cur s) m) (kK (t s) (qA (t s) (r s)) (gg (prev s) (m-1))))):=
 qav (fun m s=>if m=0 then qA (t s) 1
  else kI (t s) (gg (cur s) m) (kK (t s) (qA (t s) (r s)) (gg (prev s) (m-1)))) Qz
  (yD qs (qb 0) (ym (qz ht) (qb 1)) (wj (qz ht) (vw (zK hcur) qs) (wk (qz ht) (ym (qz ht) (qz hr)) (vw (zK hprev) (yj qs (qb 1))))))
lemma qaS {t cols T:Q0→ℕ}
 (ht:qi t) (Qz:qi cols) (hT:qi T):
 LLR (fun s=>yC (t s) (cols s) (T s)):=by
 obtain ⟨Pt,hPt⟩:=z8 ht;obtain ⟨Pc,hPc⟩:=z8 Qz;obtain ⟨PT,hPT⟩:=z8 hT
 let Step:Q0→Q0:=fun z=>
  let st:=(Q9 z).1;let s:=(Q9 z).2;let r:=(Q9 st).1.length;let prev:=ko (Q9 (Q9 st).2).1;let cur:=ko (Q9 (Q9 st).2).2;let p:=vW (t s) (cols s) (r,prev,cur)
  qv (un p.1) (qv (zR p.2.1) (zR p.2.2))
 have h9:Lib.qF Step:=by
  have hr:=yY (qZ zz);have h0:=kZ (qZ (qo zz));have h8:=kZ (qo (qo zz));have h6:=wY (qz ht) (qz Qz) hr h0 h8
  exact zk (qy (q9 hr (qb 1)) (qy h8 h6)) (fun z=>by simp only [Step,vW])
 have ha:Lib.qF (fun s=>
  let prev0:=(zg (cols s)).map (fun _=>qA (t s) 0);let cur0:=(zg (cols s)).map (fun m=>if m=0 then qA (t s) 1 else qA (t s) 0)
  qv (un 0) (qv (zR prev0) (zR cur0))):=
  qy (qb 0)
   (qy (qav (fun _ s=>qA (t s) 0) Qz (ym (qz ht) (qb 0)))
     (qav (fun m s=>if m=0 then qA (t s) 1 else qA (t s) 0) Qz
       (yD qs (qb 0) (ym (qz ht) (qb 1)) (ym (qz ht) (qb 0)))))
 have heq:∀ s k,(fun a=>Step (qv a s))^[k]
  (qv (un 0) (qv (zR ((zg (cols s)).map (fun _=>qA (t s) 0)))
    (zR ((zg (cols s)).map (fun m=>if m=0 then qA (t s) 1 else qA (t s) 0)))))=
  let p:=(vW (t s) (cols s))^[k]
   (0,(zg (cols s)).map (fun _=>qA (t s) 0),
     (zg (cols s)).map (fun m=>if m=0 then qA (t s) 1 else qA (t s) 0))
  qv (un p.1) (qv (zR p.2.1) (zR p.2.2)):=by
  intro s k;induction k with
  | zero=>rfl
  | succ k ih=>rw [qM,qM,ih];simp only [Step,qk,za,yl]
 let PB:Q5:=Polynomial.C 2*PT+Polynomial.C 4*Pc+Polynomial.C 16*Pc*Pt+Polynomial.C 10
 have h7:=y6 h9 ha hT PB (fun s i hi=>by
  rw [heq s i,zW,zW,za];rcases wa (t s) (cols s) i with ⟨h1,h2,h3,h4,h5⟩
  have hl1:=kJ (t s) (cols s) _ h2 h4;have hl2:=kJ (t s) (cols s) _ h3 h5;have hi':i≤T s:=by simpa [za] using hi
  have h1':=hPt s;have h2':=hPc s;have h3':=hPT s;have hmul:cols s*t s≤Pc.eval s.length*Pt.eval s.length:=Yc h2' h1';simp only [PB,zO,z9,vT];nlinarith)
 exact zk (kZ (qo (qo h7))) (fun s=>by dsimp only;rw [za,heq,qk,qk,yl];rfl)
lemma qci {t cols shift:Q0→ℕ} {fac:Q0→Q1}
 {acc mRow:Q0→Q2}
 (ht:qi t) (Qz:qi cols) (Ml:qi shift) (hfac:qS fac)
 (hacc:LLR acc) (hmRow:LLR mRow):
 LLR (fun st=>(zg (cols st)).map (fun s=>
  if s<shift st then gg (acc st) s
  else kI (t st) (gg (acc st) s) (kK (t st) (fac st) (gg (mRow st) (s-shift st))))):=
 qav (fun s st=>if s<shift st then gg (acc st) s
  else kI (t st) (gg (acc st) s) (kK (t st) (fac st) (gg (mRow st) (s-shift st)))) Qz
  (qbS qs (qz Ml) (vw (zK hacc) qs) (wj (qz ht) (vw (zK hacc) qs) (wk (qz ht) (zm hfac) (vw (zK hmRow) (yj qs (qz Ml))))))
lemma qbA {cols:Q0→ℕ} {acc:Q0→Q2}
 (Qz:qi cols) (hacc:LLR acc):
 qS (fun st=>(zg (cols st)).flatMap (fun s=>gg (acc st) s)):=
 qcv (fun s st=>gg (acc st) s) Qz (vw (zK hacc) qs)
lemma qaX {ps:Q0→Qn} (hp:Lib.qF (fun st=>vQ (ps st))):
 qi (fun st=>(ps st).dead):=
 zk (qO (vv (qZ hp)) (qb 0)) (fun st=>by dsimp only;rw [vQ,qk,zU];rfl)
lemma qbM {ps:Q0→Qn} (hp:Lib.qF (fun st=>vQ (ps st))):
 qi (fun st=>(ps st).kF):=
 zk (qO (vv (qZ hp)) (qb 1)) (fun st=>by dsimp only;rw [vQ,qk,zU];rfl)
lemma qbT {ps:Q0→Qn} (hp:Lib.qF (fun st=>vQ (ps st))):
 qS (fun st=>(ps st).um):=
 zk (vv (qZ (qo hp))) (fun st=>by dsimp only;rw [vQ,qk,qk,zU])
lemma qcX {ps:Q0→Qn} (hp:Lib.qF (fun st=>vQ (ps st))):
 LLR (fun st=>(ps st).F):=
 zk (kZ (qo (qo hp))) (fun st=>by dsimp only;rw [vQ,qk,qk,yl])
lemma qdu {od:Q0→ℕ×Q1} (ho:Lib.qF (fun st=>qv (un (od st).1) (zn (od st).2))):
 qi (fun st=>(od st).1):=
 zk (yY (qZ ho)) (fun st=>by dsimp only;rw [qk,za])
lemma qdF {od:Q0→ℕ×Q1} (ho:Lib.qF (fun st=>qv (un (od st).1) (zn (od st).2))):
 qS (fun st=>(od st).2):=
 zk (vv (qo ho)) (fun st=>by dsimp only;rw [qk,zU])
end Alg
namespace ki
open PEqualNP.Library Lib.qC Lib.ve Lib.j4 Lib.R Alg jC
def qx (n:ℕ) (v:Q1):(Q3 n):=zq.filter (fun u=>u.val∈v)
def qL (n:ℕ) (m:Q1):(Q3 n):=zq.filter (fun u=>g m u.val=1)
def qR (n:ℕ) (L:Q2):(Q4 n):=(L.map (qx n)).toFinset
lemma zB {n:ℕ} {v:Q1} {u:Vb n}:u∈qx n v↔u.val∈v:=by simp [qx]
lemma q8 {n:ℕ} {m:Q1} {u:Vb n}:u∈qL n m↔g m u.val=1:=by simp [qL]
lemma zj {n:ℕ} {L:Q2} {R:(Q3 n)}:
 R∈qR n L↔∃ v∈L,qx n v=R:=by
 simp [qR]
lemma zF {n:ℕ} {v:Q1} (hnd:v.Nodup) (hlt:∀ a∈v,a<n):
 (qx n v).card=v.length:=by
 have h0:qx n v=(v.attach.map (fun a=>(⟨a.1,hlt a.1 a.2⟩:Vb n))).toFinset:=by
  ext u;simp only [zB,yk,qQ,List.mem_attach,true_and,Subtype.exists];constructor
  · intro hu;exact ⟨u.val,hu,rfl⟩
  · rintro ⟨a,ha,rfl⟩;exact ha
 rw [h0,YC]
 · simp
 · refine (List.nodup_map_iff_inj_on (List.nodup_attach.mpr hnd)).mpr ?_
   intro x _ y _ hxy;exact Za (congrArg Fin.val hxy)
lemma wx {n:ℕ} {m:Q1} (hl:m.length=n) (hb:∀ b∈m,b≤1):
 (qL n m).card=m.sum:=by
 have h1:(qL n m).card=∑ u:Vb n,g m u.val:=by
  rw [qL,yU];refine Zj rfl fun u _=>?_
  have hm:g m u.val≤1:=by
   have hu:u.val< m.length:=hl▸u.isLt;have:g m u.val=m[u.val]:=by simp [g,qf,hu]
   rw [this];exact hb _ (qn hu)
  rcases (by omega:g m u.val=0∨g m u.val=1) with h|h<;>rw [h]<;>rfl
 rw [h1,Ur (fun i=>g m i) n]
 have h0:∀ k,k≤ m.length→∑ i∈ZL k,g m i=(m.take k).sum:=by
  intro k;induction k with
  | zero=>intro _;simp
  | succ k ih=>
    intro hk
    rw [YD,ih (by omega),Yn (by omega),
     Zw,ZE]
    have:g m k=m[k]'(by omega):=by simp [g,qf,show k< m.length by omega]
    rw [this]
 rw [h0 n (by omega),show m.take n=m from vo (by omega)]
lemma jK {n:ℕ} {a b:Vb n}:qx n [a.val,b.val]={a,b}:=by ext u;simp [zB,Fin.ext_iff]
lemma yc {n:ℕ} {f:ℕ→ℕ} {u:Vb n}:
 g ((zg n).map f) u.val=f u.val:=qbH n u.val f u.isLt
lemma qK {L:Q1} (hp:L.Pairwise (·<·)):L.Nodup:=hp.imp (fun h=>Yq h)
lemma vb {n:ℕ} {um R:Q1} (hRlt:∀ a∈R,a<n):
 qx n (zc um R)=qx n R ∩ qL n um∧
 (R.Pairwise (·<·)→(zc um R).Pairwise (·<·))∧
 (∀ a∈zc um R,a<n):=by
 have h3:∀ a,a∈zc um R↔a∈R∧g um a=1:=by
  intro a;simp only [zc,Zt,qw];constructor
  · rintro ⟨i,hi,h2⟩;split_ifs at h2 with h1
    · simp only [z4] at h2;subst h2;have hgi:g R i=R[i]:=by simp [g,qf,hi]
      exact ⟨hgi▸qn hi,h1⟩
    · simp at h2
  · rintro ⟨haR,hum⟩;rcases vI.mp haR with ⟨i,hi,rfl⟩
    have hgi:g R i=R[i]:=by simp [g,qf,hi]
    refine ⟨i,hi,?_⟩;rw [hgi,if_pos hum];simp
 have h0:zc um R=R.filter (fun a=>decide (g um a=1)):=by
  have h4:∀ k,k≤R.length→
   (zg k).flatMap (fun i=>if g um (g R i)=1 then [g R i] else [])=
     (R.take k).filter (fun a=>decide (g um a=1)):=by
   intro k;induction k with
   | zero=>intro _;simp
   | succ k ih=>
     intro hk
     rw [zP,ZD,YA,ih (by omega),
      Yn (by omega),List.filter_append,Yr,
      List.filter_nil]
     have hgi:g R k=R[k]'(by omega):=by simp [g,qf,show k<R.length by omega]
     rw [hgi];by_cases h:g um (R[k]'(by omega))=1<;>simp [h]
  have:=h4 R.length le_rfl;rwa [List.take_length] at this
 refine ⟨?_,fun hp=>h0▸hp.filter _,fun a ha=>hRlt a (h3 a |>.mp ha).1⟩
 ext u;simp only [zB,qm,q8,h3]
def zb (b:ℕ):Q1→ℕ
 | []=>0
 | d::ds=>d+b*zb b ds
def zL (b:ℕ):ℕ→ℕ→Q1
 | 0,_=>[]
 | k+1,v=>(v % b)::zL b k (v/b)
lemma kH (b:ℕ) (u v:Q1):
 zb b (u++v)=zb b u+b^u.length*zb b v:=by
 induction u with
 | nil=>simp [zb]
 | cons d u ih=>simp only [Yd,zb,qI,ih,pow_succ];ring
lemma kL (b:ℕ) (u:Q1) (k:ℕ):
 zb b (u.take (k+1))=zb b (u.take k)+b^k*g u k:=by
 by_cases hk:k<u.length
 · rw [Yn hk,kH,Un (by omega),
    zb,zb]
   have hg:g u k=u[k]:=by simp [g,qf,hk]
   rw [hg];ring
 · rw [vo (by omega),vo (yt hk)];have hg:g u k=0:=by simp [g,qf,yH (yt hk)]
   rw [hg];simp
lemma kk (b k v:ℕ) (hb:0<b):
 (zL b k v).length=k∧(∀ d∈zL b k v,d<b)∧
 (v<b^k→zb b (zL b k v)=v):=by
 induction k generalizing v with
 | zero=>
   refine ⟨rfl,by simp [zL],fun hv=>?_⟩
   simp at hv;simp [zL,zb,hv]
 | succ k ih=>
   rcases ih (v/b) with ⟨hl,hd,hv'⟩
   refine ⟨by simp [zL,hl],?_,fun hv=>?_⟩
   · intro d hdm;simp only [zL,zT] at hdm;rcases hdm with rfl|h1
     · exact Nat.mod_lt v hb
     · exact hd d h1
   · simp only [zL,zb]
     have h0:v/b<b^k:=by rw [yg hb];simpa [pow_succ,mul_comm] using hv
     rw [hv' h0,YE]
lemma kE (b:ℕ) (u:Q1) (hb:0<b) (hd:∀ d∈u,d<b):
 zL b u.length (zb b u)=u:=by
 induction u with
 | nil=>rfl
 | cons d u ih=>
   simp only [qI,zL,zb];have hd0:d<b:=hd d (by simp)
   have h0:(d+b*zb b u) % b=d:=by rw [Yy,Yf hd0]
   have h1:(d+b*zb b u)/b=zb b u:=by rw [YW _ _ hb,Us hd0,zero_add]
   rw [h0,h1,ih (fun x hx=>hd x (by simp [hx]))]
lemma jq (b k:ℕ):zL b k 0=(zg k).map (fun _=>0):=by
 induction k with
 | zero=>rfl
 | succ k ih=>rw [zL,Nat.zero_mod,Nat.zero_div,ih,UJ,Zv,Zl];rfl
lemma qbj (m k q:ℕ) (hq:q<(m+1)^k):
 kY m (zL (m+1) k q)=if q+1<(m+1)^k then (0,zL (m+1) k (q+1))
  else (1,(zg k).map (fun _=>0)):=by
 set idx:=zL (m+1) k q;rcases kk (m+1) k q (Nat.succ_pos m) with ⟨h5,hbd,h6⟩
 have h8:idx.length=k:=h5
 have h9:∀ l,l≤k→
  let p:=(zx m idx)^[l] (1,[])
  p.1≤1∧p.2.length=l∧(∀ d∈p.2,d≤ m)∧
  zb (m+1) p.2+(m+1)^l*p.1=zb (m+1) (idx.take l)+1:=by
  intro l;induction l with
  | zero=>intro _;simp [zb]
  | succ l ih=>
    intro hl;rcases ih (by omega) with ⟨hc,hl',hbd',hv'⟩
    rw [qM];dsimp only [zx];set p:=(zx m idx)^[l] (1,[]);have hdl:l< idx.length:=by omega
    have hgd:g idx l< m+1:=by
     have:g idx l=idx[l]:=by simp [g,qf,hdl]
     rw [this];exact hbd _ (qn hdl)
    rw [hl'];split_ifs with h1 h2
    · refine ⟨by omega,by simp [hl'],?_,?_⟩
      · intro d hd;simp only [yN,z4] at hd;rcases hd with hd1|rfl;exact hbd' d hd1;omega
      · rw [kH,hl',zb,zb,mul_zero,add_zero,mul_zero,add_zero,kL];rw [h1,mul_zero,add_zero] at hv';rw [hv'];ring
    · have hp1:p.1=1:=by omega
      refine ⟨by omega,by simp [hl'],?_,?_⟩
      · intro d hd;simp only [yN,z4] at hd;rcases hd with hd1|rfl;exact hbd' d hd1;omega
      · rw [kH,hl',zb,zb,mul_zero,add_zero,mul_zero,add_zero,kL];rw [hp1,mul_one] at hv';linarith
    · have hp1:p.1=1:=by omega
      have hdm:g idx l=m:=by omega
      refine ⟨by omega,by simp [hl'],?_,?_⟩
      · intro d hd;simp only [yN,z4] at hd;rcases hd with hd1|rfl;exact hbd' d hd1;omega
      · rw [kH,hl',zb,zb,mul_zero,add_zero,mul_zero,add_zero,mul_one,kL,hdm,pow_succ];rw [hp1,mul_one] at hv';linarith
 rcases h9 k le_rfl with ⟨hc,hpl,h3,h0⟩
 have h4:idx.take k=idx:=vo (by omega);rw [h4,h6 hq] at h0
 have hlt_out:zb (m+1) ((zx m idx)^[k] (1,[])).2<(m+1)^k:=by
  have hb:∀ u:Q1,(∀ d∈u,d< m+1)→zb (m+1) u<(m+1)^u.length:=by
   intro u;induction u with
   | nil=>intro _;simp [zb]
   | cons d u ih=>
     intro hu;simp only [zb,qI,pow_succ];have hd0:d< m+1:=hu d (by simp);have hu0:=ih (fun x hx=>hu x (by simp [hx]));have h1:(m+1)*zb (m+1) u+d<(m+1)*zb (m+1) u+(m+1):=by omega
     have h2:(m+1)*(zb (m+1) u+1)≤(m+1)*(m+1)^u.length:=ZA _ hu0
     nlinarith
  have:=hb _ (fun d hd=>Nat.lt_succ_of_le (h3 d hd));rwa [hpl] at this
 have ha:kY m idx=(zx m idx)^[k] (1,[]):=by rw [kY,h8]
 rw [ha];split_ifs with hq1
 · have hc0:((zx m idx)^[k] (1,[])).1=0:=by
    by_contra hne;have:((zx m idx)^[k] (1,[])).1=1:=by omega
    rw [this,mul_one] at h0;omega
   rw [hc0,mul_zero,add_zero] at h0
   have htb:=kE (m+1) ((zx m idx)^[k] (1,[])).2 (Nat.succ_pos m)
    (fun d hd=>Nat.lt_succ_of_le (h3 d hd))
   rw [hpl,h0] at htb;exact Prod.ext hc0 htb.symm
 · have h7:q+1=(m+1)^k:=by omega
   have hc1:((zx m idx)^[k] (1,[])).1=1:=by
    by_contra hne;have:((zx m idx)^[k] (1,[])).1=0:=by omega
    rw [this,mul_zero,add_zero] at h0;omega
   rw [hc1,mul_one,h7] at h0;have hv0:zb (m+1) ((zx m idx)^[k] (1,[])).2=0:=by omega
   have htb:=kE (m+1) ((zx m idx)^[k] (1,[])).2 (Nat.succ_pos m)
    (fun d hd=>Nat.lt_succ_of_le (h3 d hd))
   rw [hpl,hv0,jq] at htb;exact Prod.ext hc1 htb.symm
end ki
namespace ki
open PEqualNP.Library Lib.qC Lib.ve Lib.j4 Lib.R Alg jC
lemma ww (v:Q1):yu v=1↔v.Nodup:=by
 simp only [yu]
 have h1:∀ {L:Q1},L.sum=0↔∀ x∈L,x=0:=by
  intro L;induction L with
  | nil=>simp
  | cons a L ih=>simp only [Zo,ZR,ih,zT,forall_eq_or_imp]
 have h2:((zg v.length).map (fun i=>
  ((zg v.length).map (fun k=>if i<k then (if g v i=g v k then 1 else 0) else 0)).sum)).sum=0↔
  v.Nodup:=by
  rw [h1,UK];simp only [qQ,qw,forall_exists_index,and_imp,forall_apply_eq_imp_iff₂];constructor
  · intro h ⟨i,hi⟩ ⟨j,hj⟩ heq;dsimp only at heq;ext;dsimp only;by_contra hne;rcases lt_or_gt_of_ne hne with hlt|hlt
    · have h0:=(h1.mp (h i hi)) _ (qQ.mpr ⟨j,qw.mpr hj,rfl⟩);have hgi:g v i=v[i]:=by simp [g,qf,hi]
      have hgj:g v j=v[j]:=by simp [g,qf,hj]
      rw [if_pos hlt,hgi,hgj,if_pos heq] at h0;omega
    · have h0:=(h1.mp (h j hj)) _ (qQ.mpr ⟨i,qw.mpr hi,rfl⟩);have hgi:g v i=v[i]:=by simp [g,qf,hi]
      have hgj:g v j=v[j]:=by simp [g,qf,hj]
      rw [if_pos hlt,hgi,hgj,if_pos heq.symm] at h0;omega
  · intro h4 i hi;rw [h1];intro x hx;rcases qQ.mp hx with ⟨k,hk,rfl⟩
    have hkl:k<v.length:=qw.mp hk;split_ifs with hlt heq
    · have hgi:g v i=v[i]:=by simp [g,qf,hi]
      have hgk:g v k=v[k]:=by simp [g,qf,hkl]
      rw [hgi,hgk] at heq;have h3:=congrArg Fin.val (h4 (a₁:=⟨i,hi⟩) (a₂:=⟨k,hkl⟩) heq);dsimp only at h3;omega
    · rfl
    · rfl
 split_ifs with h0
 · simp [h2.mp h0]
 · simp [h2.not.mp h0]
def ua (n:ℕ) (U0:Q3 n) (F0:Q4 n) (st:Qn):Prop:=st.um.length=n∧(∀ b∈st.um,b≤1)∧(st.dead=1→∀ s,(q7 U0 F0 s).card=0)∧
 (st.dead=0→
   let U:=qL n st.um
   let F:=qR n st.F
   (∀ R∈st.F,R.Pairwise (·<·)∧(∀ a∈R,a<n)∧qx n R⊆U∧R.length≤3)∧
   (∀ R₁∈F,∀ R₂∈F,R₁≠R₂→(R₁ ∩ R₂).card≤1)∧
   ((∀ R∈st.F,2≤R.length)→(∀ i<st.F.length,∀ j<st.F.length,i≠j→qx n (gg st.F i)≠qx n (gg st.F j)))∧
   (∀ s,(q7 U0 F0 s).card=if s<st.kF then 0 else (q7 U F (s-st.kF)).card))
lemma uG (F:Q2):jv F=1↔∃ R∈F,R.length<2:=by
 simp only [jv]
 have h1:∀ {L:Q1},L.sum=0↔∀ x∈L,x=0:=by
  intro L;induction L with
  | nil=>simp
  | cons a L ih=>simp only [Zo,ZR,ih,zT,forall_eq_or_imp]
 have h2:((zg F.length).map (fun r=>if (gg F r).length<2 then 1 else 0)).sum=0↔
  ∀ R∈F,2≤R.length:=by
  rw [h1];simp only [qQ,qw,forall_exists_index,and_imp,forall_apply_eq_imp_iff₂];constructor
  · intro h R hR;rcases vI.mp hR with ⟨r,hr,rfl⟩
    specialize h r hr;have hgg:gg F r=F[r]:=by simp [gg,qf,hr]
    rw [hgg] at h;split_ifs at h<;>omega
  · intro h r hr;have hgg:gg F r=F[r]:=by simp [gg,qf,hr]
    rw [hgg,if_neg (by have:=h F[r] (qn hr);omega)]
 split_ifs with h0
 · simp only [zero_ne_one,false_iff,not_exists,not_and,not_lt];exact h2.mp h0
 · simp only [true_iff];by_contra hall;push_neg at hall;exact h0 (h2.mpr hall)
lemma uz (F:Q2):
 (vl F=F.length∧∀ R∈F,R.length≠2)∨
 (vl F<F.length∧(gg F (vl F)).length=2∧
   ∀ r<vl F,(gg F r).length≠2):=by
 have h7:∀ {L:Q1},L.sum=0↔∀ x∈L,x=0:=by
  intro L;induction L with
  | nil=>simp
  | cons a L ih=>simp only [Zo,ZR,ih,zT,forall_eq_or_imp]
 have h2:∀ i,((zg (i+1)).map (fun r=>if (gg F r).length=2 then 1 else 0)).sum=0↔
  ∀ r≤ i,(gg F r).length≠2:=by
  intro i;rw [h7];simp only [qQ,qw,forall_exists_index,and_imp,forall_apply_eq_imp_iff₂];constructor
  · intro h r hr;specialize h r (by omega);by_cases heq:(gg F r).length=2
    · rw [if_pos heq] at h;omega
    · exact heq
  · intro h r hr;rw [if_neg (h r (by omega))]
 by_cases hex:∃ r<F.length,(gg F r).length=2
 · classical
   set k:=Nat.find hex;have h5:k<F.length:=(Nat.find_spec hex).1;have h6:(gg F k).length=2:=(Nat.find_spec hex).2
   have h3:∀ r<k,(gg F r).length≠2:=fun r hr=>by have:=Nat.find_min hex hr;intro heq;exact this ⟨hr.trans h5,heq⟩
   have h4:vl F=k:=by
    simp only [vl]
    have h1:∀ i∈zg F.length,
     (if ((zg (i+1)).map (fun r=>if (gg F r).length=2 then 1 else 0)).sum=0 then 1 else 0)=
     if i<k then 1 else 0:=by
     intro i _;by_cases hik:i<k
     · rw [if_pos hik,if_pos ((h2 i).mpr fun r hr=>h3 r (by omega))]
     · rw [if_neg hik,if_neg];intro h0;exact ((h2 i).mp h0 k (by omega)) h6
    rw [Zm h1]
    have h9:∀ m,((zg m).map (fun i=>if i<k then 1 else 0)).sum=min m k:=by
     intro m;induction m with
     | zero=>simp
     | succ m ih=>rw [zP,ZQ,yi,Zw,ZE,ih];split_ifs<;>omega
    rw [h9 F.length,min_eq_right (by omega)]
   exact zs ⟨h4▸h5,h4▸h6,fun r hr=>h3 r (h4▸hr)⟩
 · push_neg at hex;have h8:∀ r<F.length,(gg F r).length≠2:=hex
   have h4:vl F=F.length:=by
    simp only [vl]
    have h1:∀ i∈zg F.length,
     (if ((zg (i+1)).map (fun r=>if (gg F r).length=2 then 1 else 0)).sum=0 then 1 else 0)=1:=by
     intro i hi;have hil:i<F.length:=qw.mp hi;rw [if_pos ((h2 i).mpr fun r hr=>h8 r (by omega))]
    rw [Zm h1,List.map_const',List.sum_replicate,smul_eq_mul,mul_one,ZK]
   refine zw ⟨h4,fun R hR=>?_⟩
   rcases vI.mp hR with ⟨r,hr,rfl⟩
   have hgg:gg F r=F[r]:=by simp [gg,qf,hr]
   exact hgg▸h8 r hr
lemma qad {n:ℕ} {U0:(Q3 n)} {F0:(Q4 n)} {st:Qn}
 (GF:ua n U0 F0 st) (hdead01:st.dead≤1):
 ua n U0 F0 (yb n st)∧
 ((yb n st).dead=1∨(∀ R∈(yb n st).F,R.length=3)∨(yb n st).F.length<st.F.length):=by
 rcases GF with ⟨hE,hF,hC,hc⟩
 unfold yb;dsimp only;split_ifs with h1 h2 h3
 · exact ⟨⟨hE,hF,hC,hc⟩,zw h1⟩
 · have hd0:st.dead=0:=by omega
   rcases hc hd0 with ⟨h4,hx,_,hH⟩
   rcases (uG st.F).mp h2 with ⟨R,hRF,hRlt2⟩
   have hM:(qx n R).card≤1:=by have hp:=h4 R hRF;rw [zF (qK hp.1) hp.2.1];omega
   have h0:∀ s,(q7 U0 F0 s).card=0:=fun s=>by
    rw [hH s];split_ifs
    · rfl
    · exact qam (zj.mpr ⟨R,hRF,rfl⟩) hM
   exact ⟨⟨hE,hF,fun _=>h0,fun h=>by dsimp at h;omega⟩,zw rfl⟩
 · have hd0:st.dead=0:=by omega
   rcases hc hd0 with ⟨h4,hx,hT,hH⟩
   have hz:∀ R∈st.F,2≤R.length:=by intro R hR;by_contra hlt;have:jv st.F=1:=(uG st.F).mpr ⟨R,hR,by omega⟩;exact h2 this
   have hX:∀ R∈st.F,R.length≠2:=by
    rcases uz st.F with ⟨_,hY⟩|⟨hlt,_,_⟩
    · exact hY
    · omega
   have hU:∀ R∈st.F,R.length=3:=fun R hR=>by have h1':=hz R hR;have h2':=hX R hR;have h3':=(h4 R hR).2.2.2;omega
   exact ⟨⟨hE,hF,hC,hc⟩,zs (zw hU)⟩
 · have hd0:st.dead=0:=by omega
   rcases hc hd0 with ⟨h4,hx,ho,hH⟩
   have hz:∀ R∈st.F,2≤R.length:=by intro R hR;by_contra hlt;exact h2 ((uG st.F).mpr ⟨R,hR,by omega⟩)
   have hS:=ho hz
   rcases uz st.F with ⟨heq,_⟩|⟨h6,hA,_⟩
   · exact absurd heq h3
   set idx:=vl st.F;set e:=gg st.F idx
   have hl:e∈st.F:=by
    have:e=st.F[idx]:=by simp [e,gg,qf,h6]
    rw [this];exact qn h6
   have h9:=h4 e hl
   have hG:(qx n e).card=2:=by rw [zF (qK h9.1) h9.2.1,hA]
   set p:=g e 0;set q:=g e 1
   have hB:e=[p,q]:=by
    rcases List.length_eq_two.mp hA with ⟨a,b,hab⟩
    rw [hab];simp [p,q,hab,g]
   set um':=(zg n).map (fun v=>if v=p then 0 else if v=q then 0 else if g st.um v=0 then 0 else 1)
   set F':=(zg st.F.length).flatMap (fun r=>if r=idx then [] else [zc um' (gg st.F r)])
   have ht:um'.length=n:=by simp [um']
   have hK:∀ b∈um',b≤1:=by intro b hb;simp only [um',qQ] at hb;rcases hb with ⟨_,_,rfl⟩;split_ifs<;>omega
   have h8:qL n um'=qL n st.um \ qx n e:=by
    ext u;simp only [q8,um',yc,qg,zB,hB,zT,List.not_mem_nil,or_false]
    have hgu:g st.um u.val≤1:=by
     have hu:u.val<st.um.length:=hE▸u.isLt;have:g st.um u.val=st.um[u.val]:=by simp [g,qf,hu]
     rw [this];exact hF _ (qn hu)
    rcases (by omega:g st.um u.val=0∨g st.um u.val=1) with hgu'|hgu' <;>
     rw [hgu']<;>by_cases hp:u.val=p<;>by_cases hq:u.val=q<;>simp [hp,hq]
   have he:qR n F'=((qR n st.F).erase (qx n e)).image (fun R=>R \ qx n e):=by
    ext R;simp only [zj,qN,qh,F',Zt,qw];constructor
    · rintro ⟨v,⟨r,hr,hv⟩,rfl⟩;split_ifs at hv with hI
      · simp at hv
      · simp only [z4] at hv;subst hv
        have h7:gg st.F r∈st.F:=by
         have:gg st.F r=st.F[r]:=by simp [gg,qf,hr]
         rw [this];exact qn hr
        have hfm:=(vb (um:=um') (h4 _ h7).2.1).1;rw [h8] at hfm;have hg:=(h4 _ h7).2.2.1
        have hh:qx n (gg st.F r) ∩ (qL n st.um \ qx n e)=qx n (gg st.F r) \ qx n e:=by ext u;simp only [qm,qg];exact ⟨fun ⟨h1,_,h3⟩=>⟨h1,h3⟩,fun ⟨h1,h3⟩=>⟨h1,hg h1,h3⟩⟩
        refine ⟨qx n (gg st.F r),⟨hS r hr idx h6 hI,gg st.F r,h7,rfl⟩,(hfm.trans hh).symm⟩
    · rintro ⟨R₀,⟨hZ,w,hwF,rfl⟩,rfl⟩;rcases vI.mp hwF with ⟨r,hr,rfl⟩
      have hgg:gg st.F r=st.F[r]:=by simp [gg,qf,hr]
      have hW:r≠idx:=fun h=>hZ (by rw [← hgg,h])
      have hfm:=(vb (um:=um') (h4 _ hwF).2.1).1;rw [h8] at hfm;have hg:=(h4 _ hwF).2.2.1
      have hh:qx n st.F[r] ∩ (qL n st.um \ qx n e)=qx n st.F[r] \ qx n e:=by ext u;simp only [qm,qg];exact ⟨fun ⟨h1,_,h3⟩=>⟨h1,h3⟩,fun ⟨h1,h3⟩=>⟨h1,hg h1,h3⟩⟩
      refine ⟨zc um' (gg st.F r),⟨r,hr,?_⟩,hgg.symm▸(hfm.trans hh)⟩
      rw [if_neg hW];simp
   have hm:F'.length<st.F.length:=by
    have hy:∀ m,((zg m).flatMap (fun r=>
     if r=idx then [] else [zc um' (gg st.F r)])).length=
     if idx< m then m-1 else m:=by
     intro m;induction m with
     | zero=>simp
     | succ m ihm=>rw [zP,ZD,YA,Zg,ihm];split_ifs<;>simp<;>omega
    rw [show F'.length=_ from hy st.F.length,if_pos h6];omega
   refine ⟨⟨ht,hK,fun h=>by dsimp at h;omega,fun _=>?_⟩,zs (zs hm)⟩
   dsimp only;refine ⟨?_,?_,?_,?_⟩
   · intro R' hR';simp only [F',Zt,qw] at hR';rcases hR' with ⟨r,hr,hv⟩
     split_ifs at hv with hI
     · simp at hv
     · simp only [z4] at hv;subst hv
       have h7:gg st.F r∈st.F:=by
        have:gg st.F r=st.F[r]:=by simp [gg,qf,hr]
        rw [this];exact qn hr
       have hp:=h4 _ h7;have hfm:=vb (um:=um') hp.2.1;refine ⟨hfm.2.1 hp.1,hfm.2.2,hfm.1.symm▸UL,?_⟩
       rw [← zF (qK (hfm.2.1 hp.1)) hfm.2.2,hfm.1]
       exact (qH vD).trans
        (by rw [zF (qK hp.1) hp.2.1];exact hp.2.2.2)
   · intro R₁ h1 R₂ h2 hne;rw [he] at h1 h2;rcases qN.mp h1 with ⟨A₁,hA1,rfl⟩
     rcases qN.mp h2 with ⟨A₂,hA2,rfl⟩
     have h00:A₁≠A₂:=fun h=>hne (h▸rfl)
     exact (qH (Finset.inter_subset_inter Ym Ym)).trans
      (hx A₁ (qE hA1) A₂ (qE hA2) h00)
   · intro hz'
     have hD:F'=((zg st.F.length).filter (fun r=>decide (r≠idx))).map
      (fun r=>zc um' (gg st.F r)):=by
      have hy:∀ m,(zg m).flatMap (fun r=>if r=idx then [] else [zc um' (gg st.F r)])=
       ((zg m).filter (fun r=>decide (r≠idx))).map (fun r=>zc um' (gg st.F r)):=by
       intro m;induction m with
       | zero=>simp
       | succ m ihm=>rw [zP,ZD,YA,List.filter_append,Yr,List.filter_nil,ZQ,ihm];by_cases h:m=idx<;>simp [h]
      exact hy st.F.length
     have hJ:(zg st.F.length).filter (fun r=>decide (r≠idx))=
      (zg (st.F.length-1)).map (fun k=>if k< idx then k else k+1):=by
      have hy:∀ m,(zg m).filter (fun r=>decide (r≠idx))=
       if idx< m then (zg (m-1)).map (fun k=>if k< idx then k else k+1)
       else zg m:=by
       intro m;induction m with
       | zero=>simp
       | succ m ihm=>
         rw [zP,List.filter_append,Yr,List.filter_nil,ihm];by_cases h1:m=idx
         · rw [h1,if_neg (Nat.lt_irrefl _),if_pos (Nat.lt_succ_self _)];simp only [ne_eq,not_true_eq_false,decide_false,Ut,↓reduceIte,qX,Nat.add_sub_cancel]
           have:(zg idx).map (fun k=>if k< idx then k else k+1)=zg idx:=by
            conv_rhs=>rw [← yy (zg idx)]
            exact Zm fun a ha=>by rw [if_pos (qw.mp ha)];rfl
           exact this.symm
         · by_cases h2:idx< m
           · simp only [h2,show idx< m+1 by omega,↓reduceIte];have hg:m+1-1=(m-1)+1:=by omega
             rw [hg,zP,ZQ,yi]
             simp only [show ¬ (m-1< idx) by omega,↓reduceIte,show m-1+1=m by omega,
              h1,ne_eq,not_false_eq_true,decide_true]
           · simp only [h2,show ¬ idx< m+1 by omega,↓reduceIte,h1,ne_eq,not_false_eq_true,
              decide_true,zP]
      rw [hy st.F.length,if_pos h6]
     have hFl:F'.length=st.F.length-1:=by rw [hD,hJ];simp
     have h5:∀ k<F'.length,gg F' k=zc um' (gg st.F (if k< idx then k else k+1)):=by
      intro k hk;have hgg:gg F' k=F'[k]:=by simp [gg,qf,hk]
      rw [hgg];simp only [hD,hJ,Uo,Up]
     refine (fun i hi j hj hij heq=>?_)
     · set ri:=if i< idx then i else i+1
       set rj:=if j< idx then j else j+1
       have hri:ri<st.F.length:=by dsimp [ri];split_ifs<;>omega
       have hrj:rj<st.F.length:=by dsimp [rj];split_ifs<;>omega
       have hP:ri≠rj:=by dsimp [ri,rj];split_ifs<;>omega
       have hw:=hS ri hri rj hrj hP
       have hf:gg st.F ri∈st.F:=by
        have:gg st.F ri=st.F[ri]:=by simp [gg,qf,hri]
        rw [this];exact qn hri
       have hn:gg st.F rj∈st.F:=by
        have:gg st.F rj=st.F[rj]:=by simp [gg,qf,hrj]
        rw [this];exact qn hrj
       have hL:gg F' i∈F':=by
        have:gg F' i=F'[i]:=by simp [gg,qf,hi]
        rw [this];exact qn hi
       have hfi:=vb (um:=um') (h4 _ hf).2.1;have hfj:=vb (um:=um') (h4 _ hn).2.1
       have hO:qx n (gg F' i)⊆qx n (gg st.F ri):=by rw [h5 i hi,hfi.1];exact vD
       have hN:qx n (gg F' i)⊆qx n (gg st.F rj):=by rw [heq,h5 j hj,hfj.1];exact vD
       have hle1:=hx _ (zj.mpr ⟨_,hf,rfl⟩) _ (zj.mpr ⟨_,hn,rfl⟩) hw
       have hcard_ge2:2≤(qx n (gg F' i)).card:=by rw [h5 i hi,zF (qK (hfi.2.1 (h4 _ hf).1)) hfi.2.2,← h5 i hi];exact hz' _ hL
       have:=qH (Um hO hN);omega
   · intro s;rw [hH s];by_cases hs:s<st.kF
     · rw [if_pos hs,if_pos (by omega)]
     · rw [if_neg hs]
       have hQ:=qal (U:=qL n st.um) (F:=qR n st.F) (s:=s-st.kF)
        (e:=qx n e) (zj.mpr ⟨e,hl,rfl⟩) hG h9.2.2.1
        (fun R hR hRe=>hx R hR (qx n e) (zj.mpr ⟨e,hl,rfl⟩) hRe)
       rw [hQ,← h8,← he];by_cases hs2:s<st.kF+1
       · have:s-st.kF=0:=by omega
         rw [if_pos hs2,if_pos this]
       · have:s-st.kF≠0:=by omega
         rw [if_neg hs2,if_neg this,show s-st.kF-1=s-(st.kF+1) by omega]
end ki
namespace ki
open PEqualNP.Library Lib.qC Lib.ve Lib.j4 Lib.R Alg jC
lemma qbv {n:ℕ} {U0:(Q3 n)} {F0:(Q4 n)}
 {um0:Q1} {Fl0:Q2}
 (hgood0:ua n U0 F0 ⟨0,0,um0,Fl0⟩) (hF0le:Fl0.length≤n):
 let ps:=kD n um0 Fl0
 ua n U0 F0 ps∧ps.dead≤1∧
 (ps.dead=1∨∀ R∈ps.F,R.length=3):=by
 have h9:∀ k,let st:=(yb n)^[k] ⟨0,0,um0,Fl0⟩
  ua n U0 F0 st∧st.dead≤1∧
  (st.dead=1∨(∀ R∈st.F,R.length=3)∨st.F.length+k≤Fl0.length):=by
  intro k;induction k with
  | zero=>dsimp only [Yg];exact ⟨hgood0,by omega,zs (zs (by simp))⟩
  | succ k ih=>
    rcases ih with ⟨hg,hd,h4⟩
    rw [qM];set st:=(yb n)^[k] ⟨0,0,um0,Fl0⟩;rcases qad hg hd with ⟨hg',h5⟩
    have hd':(yb n st).dead≤1:=by unfold yb;dsimp only;split_ifs<;>(try dsimp only)<;>omega
    refine ⟨hg',hd',?_⟩
    rcases h4 with h1|h2|h3
    · left;unfold yb;rw [if_pos h1];exact h1
    · rcases h5 with hs1|hs2|hs3
      · exact zw hs1
      · exact zs (zw hs2)
      ·
       right;left
       have h8:jv st.F≠1:=by intro h;rcases (uG st.F).mp h with ⟨R,hR,hlt⟩;have:=h2 R hR;omega
       have h7:vl st.F=st.F.length:=by
        rcases uz st.F with ⟨heq,_⟩|⟨hlt,heq2,_⟩
        · exact heq
        · have:gg st.F (vl st.F)∈st.F:=by
           have:gg st.F (vl st.F)=st.F[vl st.F]:=by simp [gg,qf,hlt]
           rw [this];exact qn hlt
          have:=h2 _ this;omega
       unfold yb;by_cases h6:st.dead=1
       · rw [if_pos h6];exact h2
       · rw [if_neg h6,if_neg h8,if_pos h7];exact h2
    · rcases h5 with hs1|hs2|hs3
      · exact zw hs1
      · exact zs (zw hs2)
      · exact zs (zs (by omega))
 rcases h9 n with ⟨hg,hd,h4⟩
 refine ⟨hg,hd,?_⟩
 rcases h4 with h1|h2|h3
 · exact zw h1
 · exact zs h2
 · right;intro R hR;have h0:((yb n)^[n] ⟨0,0,um0,Fl0⟩).F.length=0:=by omega
   change R∈((yb n)^[n] ⟨0,0,um0,Fl0⟩).F at hR;rw [UM.mp h0] at hR;simp at hR
lemma qbO {n:ℕ} {Fl:Q2} {vm:Q1}
 (hvm_len:vm.length=n) (hvm_b:∀ b∈vm,b≤1)
 (hFl_lt:∀ R∈Fl,∀ a∈R,a<n):
 (vX n Fl vm).length=n∧(∀ b∈vX n Fl vm,b≤1)∧
 qL n (vX n Fl vm)=step (qR n Fl) (qL n vm):=by
 have h5:(vX n Fl vm).length=n:=by simp [vX]
 have hb:∀ b∈vX n Fl vm,b≤1:=by intro b hb;simp only [vX,qQ] at hb;rcases hb with ⟨_,_,rfl⟩;split_ifs<;>omega
 refine ⟨h5,hb,?_⟩
 have h4:∀ {L:Q1},L.sum=0↔∀ x∈L,x=0:=by
  intro L;induction L with
  | nil=>simp
  | cons a L ih=>simp only [Zo,ZR,ih,zT,forall_eq_or_imp]
 ext u;simp only [q8,vX,yc,step,ql,qj,qa,id_eq,zj]
 have h6:∀ (R:Q1) (w:ℕ),
  ((zg R.length).map (fun i=>if g R i=w then 1 else 0)).sum≠0↔w∈R:=by
  intro R w;rw [ne_eq,h4];simp only [qQ,qw,forall_exists_index,and_imp,forall_apply_eq_imp_iff₂];constructor
  · intro hne;by_contra hnot;apply hne;intro i hi;have hgi:g R i=R[i]:=by simp [g,qf,hi]
    rw [hgi,if_neg (fun (e:R[i]=w)=>hnot (e▸qn hi))]
  · intro hw hall;rcases vI.mp hw with ⟨i,hi,rfl⟩
    have hgi:g R i=R[i]:=by simp [g,qf,hi]
    have:=hall i hi;rw [hgi,if_pos rfl] at this;omega
 have h9:∀ (R:Q1),(∀ a∈R,a<n)→
  (((zg R.length).map (fun i=>g vm (g R i))).sum≠0↔¬ Disjoint (qx n R) (qL n vm)):=by
  intro R hRlt;rw [ne_eq,h4,vE];simp only [qQ,qw,forall_exists_index,and_imp,forall_apply_eq_imp_iff₂];constructor
  · intro hne;by_contra hnot;apply hne;intro i hi;have hgi:g R i=R[i]:=by simp [g,qf,hi]
    rw [hgi];have ha:R[i]<n:=hRlt _ (qn hi)
    have hv01:g vm R[i]≤1:=by
     have h5':R[i]<vm.length:=hvm_len▸ha;have:g vm R[i]=vm[R[i]]:=by simp [g,qf,h5']
     rw [this];exact hvm_b _ (qn h5')
    by_contra hnz;have h1:g vm R[i]=1:=by omega
    exact hnot ⟨⟨R[i],ha⟩,zB.mpr (qn hi),q8.mpr h1⟩
  · rintro ⟨w,hwR,hwm⟩ hall;rcases vI.mp (zB.mp hwR) with ⟨i,hi,hwi⟩
    have hgi:g R i=w.val:=by simp [g,qf,hi,hwi]
    have:=hall i hi;rw [hgi,q8.mp hwm] at this;omega
 by_cases hu1:g vm u.val=1
 · simp only [hu1,↓reduceIte,true_iff,true_or]
 · rw [if_neg hu1]
   have hc:((zg Fl.length).map (fun r=>
    (if ((zg (gg Fl r).length).map (fun i=>if g (gg Fl r) i=u.val then 1 else 0)).sum=0 then 0 else 1)*
    (if ((zg (gg Fl r).length).map (fun i=>g vm (g (gg Fl r) i))).sum=0 then 0 else 1))).sum≠0↔
    ∃ R,(∃ v∈Fl,qx n v=R)∧¬ Disjoint R (qL n vm)∧u∈R:=by
    rw [ne_eq,h4];simp only [qQ,qw,forall_exists_index,and_imp,forall_apply_eq_imp_iff₂];constructor
    · intro hne;by_contra hnot;apply hne;intro r hr;have hgg:gg Fl r=Fl[r]:=by simp [gg,qf,hr]
      rw [hgg];by_cases h1:((zg Fl[r].length).map (fun i=>if g Fl[r] i=u.val then 1 else 0)).sum=0
      · rw [if_pos h1,zero_mul]
      · by_cases h2:((zg Fl[r].length).map (fun i=>g vm (g Fl[r] i))).sum=0
        · rw [if_pos h2,mul_zero]
        · exfalso;have h7:u∈qx n Fl[r]:=zB.mpr ((h6 Fl[r] u.val).mp h1);have hnd:=(h9 Fl[r] (hFl_lt _ (qn hr))).mp h2;exact hnot ⟨qx n Fl[r],⟨Fl[r],qn hr,rfl⟩,hnd,h7⟩
    · rintro ⟨_,⟨v,h8,rfl⟩,hnd,h7⟩ hall;rcases vI.mp h8 with ⟨r,hr,rfl⟩
      have hgg:gg Fl r=Fl[r]:=by simp [gg,qf,hr]
      have h1:=(h6 Fl[r] u.val).mpr (zB.mp h7);have h2:=(h9 Fl[r] (hFl_lt _ h8)).mpr hnd;have:=hall r hr;rw [hgg,if_neg h1,if_neg h2] at this;omega
   split_ifs with h0
   · simp only [zero_ne_one,false_iff,not_or];exact ⟨hu1,fun ⟨R,⟨h1,h2⟩,h3⟩=>(hc.mpr ⟨R,h1,h2,h3⟩) h0⟩
   · simp only [true_iff];right;rcases hc.mp h0 with ⟨R,h1,h2,h3⟩;exact ⟨R,⟨h1,h2⟩,h3⟩
lemma uy {n:ℕ} {Fl:Q2} (hFl_lt:∀ R∈Fl,∀ a∈R,a<n) (u:Vb n):
 (zN n Fl u.val).length=n∧(∀ b∈zN n Fl u.val,b≤1)∧
 qL n (zN n Fl u.val)=qr (qR n Fl) u:=by
 have h1:∀ k,let v:=(vX n Fl)^[k] ((zg n).map (fun v=>if v=u.val then 1 else 0))
  v.length=n∧(∀ b∈v,b≤1)∧qL n v=(step (qR n Fl))^[k] {u}:=by
  intro k;induction k with
  | zero=>
    dsimp only [Yg];refine ⟨by simp,?_,?_⟩
    · intro b hb;simp only [qQ] at hb;rcases hb with ⟨_,_,rfl⟩;split_ifs<;>omega
    · ext w;simp [q8,yc,Fin.ext_iff]
  | succ k ih=>
    rcases ih with ⟨hl,hb,h0⟩
    rw [qM,qM];rcases qbO hl hb hFl_lt with ⟨hl',hb',h0'⟩
    exact ⟨hl',hb',h0'.trans (congrArg _ h0)⟩
 rcases h1 n with ⟨hl,hb,h0⟩
 exact ⟨hl,hb,h0.trans (by unfold qr;rw [zY])⟩
lemma uD {n t:ℕ} {um:Q1} {Fl:Q2}
 (hum_len:um.length=n) (hum_b:∀ b∈um,b≤1)
 (hFl_lt:∀ R∈Fl,∀ a∈R,a<n)
 (hFU:∀ R∈qR n Fl,R⊆qL n um)
 (hFl_inj:∀ i<Fl.length,∀ j<Fl.length,i≠j→qx n (gg Fl i)≠qx n (gg Fl j)):
 let U:=qL n um;let F:=qR n Fl
 (∀ u:Vb n,y1 n um Fl u.val=1↔u∈U∧∀ v∈qr F u,u.val≤v.val)∧
 (∀ u:Vb n,yA n Fl u.val=(qr F u).card)∧
 (∀ u:Vb n,yG n Fl u.val=vh F (qr F u))∧
 (yT n um Fl=1↔jj U F)∧
 kN n um Fl=(kX U F).card∧
 kx n um Fl=(ky U F).card∧
 (vS n t um Fl).length=t∧(∀ b∈vS n t um Fl,b≤1)∧
 qV (vS n t um Fl)=((ky U F).prod Zu) % 2^t:=by
 intro U F
 have hx:∀ {L:Q1},L.sum=0↔∀ x∈L,x=0:=by
  intro L;induction L with
  | nil=>simp
  | cons a L ih=>simp only [Zo,ZR,ih,zT,forall_eq_or_imp]
 have h5:∀ u:Vb n,y1 n um Fl u.val=1↔u∈U∧∀ v∈qr F u,u.val≤v.val:=by
  intro u;rcases uy hFl_lt u with ⟨hz,ho,ha⟩
  simp only [y1,U,q8];by_cases hu:g um u.val=1
  · rw [if_pos hu]
    have h0:((zg u.val).map (fun v=>g (zN n Fl u.val) v)).sum=0↔
     ∀ v∈qr F u,u.val≤v.val:=by
     rw [hx];simp only [qQ,qw,forall_exists_index,and_imp,forall_apply_eq_imp_iff₂];constructor
     · intro h v hv;by_contra hlt;have hv1:g (zN n Fl u.val) v.val=1:=q8.mp (ha.symm▸hv);have:=h v.val (by omega);omega
     · intro h v hv;have hvn:v<n:=hv.trans u.isLt
       have hv01:g (zN n Fl u.val) v≤1:=by
        have hvl:v<(zN n Fl u.val).length:=by omega
        have:g (zN n Fl u.val) v=(zN n Fl u.val)[v]:=by simp [g,qf,hvl]
        rw [this];exact ho _ (qn hvl)
       by_contra hnz;have hv1:g (zN n Fl u.val) v=1:=by omega
       have hle:=h ⟨v,hvn⟩ (ha▸q8.mpr hv1);dsimp only at hle;omega
    split_ifs with h
    · exact ⟨fun _=>⟨hu,h0.mp h⟩,fun _=>rfl⟩
    · exact ⟨fun h1=>absurd h1 (by decide),fun ⟨_,hI⟩=>h (h0.mpr hI)⟩
  · rw [if_neg hu];exact ⟨fun h1=>absurd h1 (by decide),fun ⟨h1,_⟩=>(hu h1).elim⟩
 have h7:∀ u:Vb n,yA n Fl u.val=(qr F u).card:=fun u=>by
  rcases uy hFl_lt u with ⟨hl,hb,hH⟩
  rw [yA,← wx hl hb,hH]
 have h6:∀ u:Vb n,yG n Fl u.val=vh F (qr F u):=fun u=>by
  rcases uy hFl_lt u with ⟨hz,ho,ha⟩
  have hf:∀ r<Fl.length,
   (((zg (gg Fl r).length).map (fun i=>1-g (zN n Fl u.val) (g (gg Fl r) i))).sum=0)↔
   qx n (gg Fl r)⊆qr F u:=by
   intro r hr
   have hc:gg Fl r∈Fl:=by
    have:gg Fl r=Fl[r]:=by simp [gg,qf,hr]
    rw [this];exact qn hr
   rw [hx];simp only [qQ,qw,forall_exists_index,and_imp,forall_apply_eq_imp_iff₂];constructor
   · intro h w hw;rcases vI.mp (zB.mp hw) with ⟨i,hi,hwi⟩
     have hgi:g (gg Fl r) i=w.val:=by rw [g,qf,Zb hi];exact hwi
     have h0:=h i hi;rw [hgi] at h0
     have hw01:g (zN n Fl u.val) w.val≤1:=by
      have hwl:w.val<(zN n Fl u.val).length:=by omega
      have:g (zN n Fl u.val) w.val=(zN n Fl u.val)[w.val]:=by simp [g,qf,hwl]
      rw [this];exact ho _ (qn hwl)
     exact ha▸q8.mpr (by omega)
   · intro hh i hi
     have hgi:g (gg Fl r) i=(gg Fl r)[i]:=by rw [g,qf,Zb hi];rfl
     have hG:(gg Fl r)[i]<n:=hFl_lt _ hc _ (qn hi)
     have h1:g (zN n Fl u.val) (gg Fl r)[i]=1:=q8.mp (ha.symm▸hh (zB.mpr (show (⟨(gg Fl r)[i],hG⟩:Vb n).val∈gg Fl r from qn hi)))
     rw [hgi,h1]
  have hA:vh F (qr F u)=
   ((ZL Fl.length).filter (fun r=>qx n (gg Fl r)⊆qr F u)).card:=by
   symm
   refine Finset.card_nbij (fun r=>qx n (gg Fl r)) ?_ ?_ ?_
   · intro r hr;rcases qa.mp hr with ⟨hrl,hh⟩
     have hc:gg Fl r∈Fl:=by
      have:gg Fl r=Fl[r]'(vi.mp hrl):=by simp [gg,qf,vi.mp hrl]
      rw [this];exact qn (vi.mp hrl)
     exact qa.mpr ⟨zj.mpr ⟨_,hc,rfl⟩,hh⟩
   · intro r₁ h1 r₂ h2 heq;by_contra hne
     exact hFl_inj r₁ (vi.mp (qa.mp h1).1)
      r₂ (vi.mp (qa.mp h2).1) hne heq
   · intro R hR;rcases qa.mp hR with ⟨hRF,hh⟩
     rcases zj.mp hRF with ⟨v,hD,rfl⟩
     rcases vI.mp hD with ⟨r,hr,rfl⟩
     have hgg:gg Fl r=Fl[r]:=by simp [gg,qf,hr]
     exact ⟨r,qa.mpr ⟨vi.mpr hr,hgg▸hh⟩,hgg▸rfl⟩
  rw [hA,yU]
  have hg:∀ (f:ℕ→ℕ) (m:ℕ),((zg m).map f).sum=∑ r∈ZL m,f r:=by
   intro f m;induction m with
   | zero=>simp
   | succ m ih=>rw [zP,ZQ,yi,Zw,
      ZE,YD,ih]
  rw [yG,hg];refine Zj rfl fun r hr=>?_
  have hrl:=vi.mp hr;by_cases hs:qx n (gg Fl r)⊆qr F u
  · rw [if_pos hs,if_pos ((hf r hrl).mpr hs)]
  · rw [if_neg hs,if_neg (fun h0=>hs ((hf r hrl).mp h0))]
 set reps:(Q3 n):=zq.filter (fun u=>y1 n um Fl u.val=1)
 have h8:∀ P:Q3 n→Prop,[DecidablePred P]→
  (reps.filter (fun u=>P (qr F u))).card=((vC U F).filter P).card:=by
  intro P _;refine Finset.card_nbij (fun u=>qr F u) ?_ ?_ ?_
  · intro u hu;rcases qa.mp hu with ⟨hur,hP⟩
    have huU:=((h5 u).mp (qa.mp hur).2).1;exact qa.mpr ⟨qN.mpr ⟨u,huU,rfl⟩,hP⟩
  · intro u₁ h1 u₂ h2 heq;dsimp only at heq;have hr1:=(h5 u₁).mp (qa.mp (qa.mp h1).1).2;have hr2:=(h5 u₂).mp (qa.mp (qa.mp h2).1).2;have h12:u₁.val≤u₂.val:=hr1.2 u₂ (heq▸z7 F u₂);have h21:u₂.val≤u₁.val:=hr2.2 u₁ (heq.symm▸z7 F u₁);exact Fin.ext (le_antisymm h12 h21)
  · intro C hC;rcases qa.mp hC with ⟨hCp,hPC⟩
    rcases qN.mp hCp with ⟨u₀,hu₀,he⟩
    have hp:C.Nonempty:=⟨u₀,he▸z7 F u₀⟩;set m:=C.min' hp;have hmC:m∈C:=Finset.min'_mem C hp;have hcm:qr F m=C:=by rw [← he];exact vG F (he▸hmC)
    have hmU:m∈U:=ye hFU hu₀ (he▸hmC)
    exact ⟨m,qa.mpr ⟨qa.mpr ⟨qJ _,
     (h5 m).mpr ⟨hmU,fun v hv=>Finset.min'_le C v (hcm▸hv)⟩⟩,hcm.symm▸hPC⟩,hcm⟩
 have h9:∀ f:ℕ→ℕ,((zg n).map f).sum=∑ u:Vb n,f u.val:=fun f=>by
  rw [Ur f n]
  have hsr:∀ m,((zg m).map f).sum=∑ i∈ZL m,f i:=by
   intro m;induction m with
   | zero=>simp
   | succ k ih=>rw [zP,ZQ,yi,Zw,
      ZE,YD,ih]
  exact hsr n
 have hy:yT n um Fl=1↔jj U F:=by
  simp only [yT]
  have h1:((zg n).map (fun u=>
   if y1 n um Fl u=1 then (if yA n Fl u<2*yG n Fl u then 1 else 0) else 0)).sum=
   ((vC U F).filter (fun C=>C.card<2*vh F C)).card:=by
   rw [h9,← h8 (fun C=>C.card<2*vh F C),yU];rw [yX];refine Zj rfl fun u _=>?_
   simp only [reps,qa,qJ,true_and,h7 u,h6 u]
  rw [h1];split_ifs with h0
  · simp only [zero_ne_one,false_iff,jj,not_exists,not_and,not_lt];intro C hC;by_contra hlt
    have:0<((vC U F).filter (fun C=>C.card<2*vh F C)).card:=qU.mpr ⟨C,qa.mpr ⟨hC,by omega⟩⟩
    omega
  · simp only [true_iff,jj];rcases qU.mp (Nat.pos_of_ne_zero h0) with ⟨C,hC⟩
    exact ⟨C,(qa.mp hC).1,(qa.mp hC).2⟩
 have ht:kN n um Fl=(kX U F).card:=by
  rw [kN,h9,kX,← h8 (fun C=>C.card=2*vh F C),yU,yX];refine Zj rfl fun u _=>?_
  simp only [reps,qa,qJ,true_and,h7 u,h6 u]
 have hq:kx n um Fl=(ky U F).card:=by
  rw [kx,h9,ky,← h8 (fun C=>C.card=2*vh F C+1),yU,yX];refine Zj rfl fun u _=>?_
  simp only [reps,qa,qJ,true_and,h7 u,h6 u]
 have hn:(vS n t um Fl).length=t∧(∀ b∈vS n t um Fl,b≤1)∧
  qV (vS n t um Fl)=((ky U F).prod Zu) % 2^t:=by
  have hF:∀ k,k≤n→
   let p:=(vZ n t um Fl)^[k] (0,qA t 1)
   p.1=k∧p.2.length=t∧(∀ b∈p.2,b≤1)∧
   qV p.2=((ZL k).prod (fun u=>if y1 n um Fl u=1∧yA n Fl u=2*yG n Fl u+1 then yA n Fl u else 1)) % 2^t:=by
   intro k;induction k with
   | zero=>
     intro _;refine ⟨rfl,zl t 1,zS t 1,?_⟩
     simp only [Yg];rw [vz];simp
   | succ k ih=>
     intro hk;rcases ih (by omega) with ⟨h1,h2,h3,h4⟩
     rw [qM,Finset.prod_range_succ];dsimp only [vZ];rw [h1];by_cases hj:y1 n um Fl k=1
     · by_cases htr:yA n Fl k=2*yG n Fl k+1
       · rw [if_pos hj,if_pos htr,if_pos ⟨hj,htr⟩];have hm:=wb t _ (qA t (yA n Fl k)) h2 (zl t _) h3 (zS t _);refine ⟨rfl,hm.1,hm.2.1,?_⟩
         rw [hm.2.2,h4,vz,Nat.mod_mul_mod,Nat.mul_mod_mod]
       · rw [if_pos hj,if_neg htr,if_neg (fun h=>htr h.2),mul_one];exact ⟨rfl,h2,h3,h4⟩
     · rw [if_neg hj,if_neg (fun h=>hj h.1),mul_one];exact ⟨rfl,h2,h3,h4⟩
  rcases hF n le_rfl with ⟨_,hE,hb,hB⟩
  refine ⟨hE,hb,hB.trans ?_⟩
  congr 1;rw [← Fin.prod_univ_eq_prod_range (fun u=>if y1 n um Fl u=1∧yA n Fl u=2*yG n Fl u+1 then yA n Fl u else 1) n];rw [← Finset.prod_filter];refine Finset.prod_nbij (fun u=>qr F u) ?_ ?_ ?_ ?_
  · intro u hu;rcases qa.mp hu with ⟨_,hr,htr⟩
    rw [h7 u,h6 u] at htr;exact qa.mpr ⟨qN.mpr ⟨u,((h5 u).mp hr).1,rfl⟩,htr⟩
  · intro u₁ h1 u₂ h2 heq;dsimp only at heq;have hr1:=(h5 u₁).mp (qa.mp h1).2.1;have hr2:=(h5 u₂).mp (qa.mp h2).2.1;exact Fin.ext (le_antisymm (hr1.2 u₂ (heq▸z7 F u₂)) (hr2.2 u₁ (heq.symm▸z7 F u₁)))
  · intro C hC;rcases qa.mp hC with ⟨hCp,hCc⟩
    rcases qN.mp hCp with ⟨u₀,hu₀,he⟩
    have hp:C.Nonempty:=⟨u₀,he▸z7 F u₀⟩;set m:=C.min' hp;have hmC:m∈C:=Finset.min'_mem C hp;have hcm:qr F m=C:=by rw [← he];exact vG F (he▸hmC)
    have hmU:m∈U:=ye hFU hu₀ (he▸hmC)
    refine ⟨m,qa.mpr ⟨qJ _,
     (h5 m).mpr ⟨hmU,fun v hv=>Finset.min'_le C v (hcm▸hv)⟩,
     by rw [h7 m,h6 m,hcm];exact hCc⟩,hcm⟩
  · intro u _;exact h7 u
 exact ⟨h5,h7,h6,hy,ht,hq,hn.1,hn.2.1,hn.2.2⟩
lemma qas (t cols T:ℕ):
 (yC t cols T).length=cols∧
 (∀ v∈yC t cols T,v.length=t∧∀ b∈v,b≤1)∧
 ∀ m<cols,qV (gg (yC t cols T) m)=vV T m % 2^t:=by
 have he:∀ r,
  let prev0:=(zg cols).map (fun _=>qA t 0)
  let cur0:=(zg cols).map (fun m=>if m=0 then qA t 1 else qA t 0);let p:=(vW t cols)^[r] (0,prev0,cur0)
  p.1=r∧
  p.2.1.length=cols∧p.2.2.length=cols∧
  (∀ v∈p.2.1,v.length=t∧∀ b∈v,b≤1)∧
  (∀ v∈p.2.2,v.length=t∧∀ b∈v,b≤1)∧
  (∀ m<cols,qV (gg p.2.2 m)=vV r m % 2^t)∧
  (∀ r':ℕ,r=r'+1→∀ m<cols,qV (gg p.2.1 m)=vV r' m % 2^t):=by
  intro r;induction r with
  | zero=>
    dsimp only [Yg];refine ⟨rfl,by simp,by simp,?_,?_,?_,fun _ h=>by omega⟩
    · intro v hv;simp only [qQ] at hv;rcases hv with ⟨_,_,rfl⟩
      exact ⟨zl t 0,zS t 0⟩
    · intro v hv;simp only [qQ] at hv;rcases hv with ⟨_,_,rfl⟩
      split_ifs
      · exact ⟨zl t 1,zS t 1⟩
      · exact ⟨zl t 0,zS t 0⟩
    · intro m hm;rw [yK cols m _ hm]
      cases m with
      | zero=>rw [if_pos rfl,vz];rfl
      | succ m=>rw [if_neg (Uu m),vz];rfl
  | succ r ih=>
    dsimp only;rcases ih with ⟨h1,h2,h3,h4,h5,h9,h8⟩
    rw [qM];dsimp only [vW];rw [h1]
    set p:=(vW t cols)^[r] (0,(zg cols).map (fun _=>qA t 0),
     (zg cols).map (fun m=>if m=0 then qA t 1 else qA t 0))
    refine ⟨rfl,h3,by simp,h5,?_,?_,fun r' hr' m hm=>by
     have h7:r'=r:=by omega
     subst h7;exact h9 m hm⟩
    · intro v hv;simp only [qQ] at hv;rcases hv with ⟨m,_,rfl⟩
      split_ifs
      · exact ⟨zl t 1,zS t 1⟩
      · rcases kn _ _ t with ⟨hl,hb,_⟩;exact ⟨hl,hb⟩
    · intro m hm;rw [yK cols m _ hm]
      cases m with
      | zero=>rw [if_pos rfl,vz];cases r<;>rfl
      | succ m=>
        rw [if_neg (Uu m),Nat.add_sub_cancel]
        have h6:gg p.2.2 (m+1)∈p.2.2:=by
         have:gg p.2.2 (m+1)=p.2.2[m+1]'(by omega):=by simp [gg,qf,h3,hm]
         rw [this];exact qn (by omega)
        have h0:gg p.2.1 m∈p.2.1:=by
         have:gg p.2.1 m=p.2.1[m]'(by omega):=by simp [gg,qf,h2,show m<cols by omega]
         rw [this];exact qn (by omega)
        have hm1:=wb t (qA t r) (gg p.2.1 m) (zl t r)
         (h4 _ h0).1 (zS t r) (h4 _ h0).2
        have ha1:=j5 t (gg p.2.2 (m+1)) (kK t (qA t r) (gg p.2.1 m))
         (h5 _ h6).1 hm1.1 (h5 _ h6).2 hm1.2.1
        rw [ha1.2.2,hm1.2.2,vz,h9 (m+1) hm]
        cases r with
        | zero=>simp [vV]
        | succ r'=>rw [h8 r' rfl m (by omega)];simp only [vV];rw [Nat.add_mod,Yp,Yp,Nat.mul_mod,Yp,Yp,← Nat.mul_mod,← Nat.add_mod]
 rcases he T with ⟨_,_,hc,_,hbd,ha,_⟩
 exact ⟨hc,hbd,ha⟩
end ki
end DC
section Direct
open DC DC.jC
open DR.R10
open DR.R12
lemma LV {n:Nat} {U:Q3 n} {F:Q4 n}
    (h3: ∀ R∈F,R.card=3) (hU: ∀ R∈F,R ⊆ U)
    (hlin: ∀ R∈F,∀ T∈F,R≠T→(R ∩ T).card≤1) (s:Nat):
    (q7 U F s).card=if jj U F∨s<F.card then 0
      else 2^(kX U F).card*((ky U F).prod Zu)*
        vV (ky U F).card (s - F.card):=by
  classical
  have Mk:=DR.main n U F
    (fun R hR=>⟨hU R hR,(h3 R hR).le⟩) hlin s
  have hsub:zZ {N:Q4 n//(∀ g∈N,∀ h∈N,g≠h→Disjoint g h)∧
      (∀ g∈N,g.card=2∧g ⊆ U)∧(∀ R∈F,∃ g∈N,g ⊆ R)∧N.card=s}
      =(q7 U F s).card:=by
    rw [← k2]
    apply ZH
    exact Equiv.subtypeEquivRight (fun N=>by tauto)
  have hcycle:((vC U F).filter (fun C=>C.card=2*(F.filter (fun R=>R ⊆ C)).card∧
      ∀ R∈F.filter (fun R=>R ⊆ C),R.card=3))=kX U F:=by
    unfold kX
    apply Zi
    intro C
    rw [zp,zp]
    exact ⟨fun h=>⟨h.1,h.2.1⟩,
      fun h=>⟨h.1,h.2,fun R hR=>h3 R (zp.mp hR).1⟩⟩
  have HY: ¬ ∃ R∈F,R.card<2:=by
    rintro ⟨R,hR,hz⟩
    have:=h3 R hR
    omega
  change (q7 U F s).card= _
  rw [← hsub]
  convert Mk using 1
  change (if jj U F∨s<F.card then 0 else _)=
    (if ((∃ R∈F,R.card<2)∨jj U F)∨s<F.card∨(ky U F).card<2*(s - F.card)
      then 0 else ((ky U F).prod Zu)*2^((vC U F).filter (fun C=>C.card=2*
        (F.filter (fun R=>R ⊆ C)).card∧ ∀ R∈F.filter (fun R=>R ⊆ C),R.card=3)).card*
        (ky U F).card.choose (2*(s - F.card))*
        ((2*(s - F.card)).factorial/(2^(s - F.card)*(s - F.card).factorial)))
  rw [hcycle]
  simp only [HY,false_or]
  let A:=ky U F
  let j:=s - F.card
  have hvm:vV A.card j=A.card.choose (2*j)*((2*j).factorial/(2^j*j.factorial)):=by
    rw [← wy A.card A j rfl,← Qp]
    rw [Zp,Fintype.card_subtype]
    apply congrArg Zu
    apply Zi
    intro N
    simp only [zr,zp,ZM,Zr,true_and,
      Hn,Finset.subset_iff,Finset.mem_powersetCard]
    constructor
    · rintro ⟨h,hd,hc⟩
      exact ⟨hd,fun e he=>⟨(h he).2,(h he).1⟩,hc⟩
    · rintro ⟨hd,h,hc⟩
      exact ⟨fun e he=>⟨(h e he).2,(h e he).1⟩,hd,hc⟩
  change (if jj U F∨s<F.card then 0 else 2^(kX U F).card*(A.prod Zu)*vV A.card j)= _
  rw [hvm]
  by_cases hbad:jj U F∨s<F.card
  · rw [if_pos hbad,if_pos (hbad.elim zw (fun h=> .inr (.inl h)))]
  · rw [if_neg hbad]
    by_cases hfew:A.card<2*j
    · rw [if_pos (by exact zs (zs hfew))]
      simp [Nat.choose_eq_zero_of_lt hfew]
    · rw [if_neg (by exact fun h=>h.elim (fun ha=>hbad (.inl ha)) (fun h=>h.elim (fun ha=>hbad (.inr ha)) hfew))]
      ring
end Direct
section Direct
open DC DC.jC
open DC.Alg DC.ki
open DC.Lib.qC DC.Lib.ve
open DC.Lib.j4 DC.Lib.R
def Hd (n t shift:Nat) (um:Q1) (F acc:Q2):Q2:=
  if yT n um F=1 then acc else
    let cols:=n/2+1
    let fac:=ke t (kN n um F) (vS n t um F)
    let row:=yC t cols (kx n um F)
    (zg cols).map fun s=>
      if s<shift+F.length then gg acc s
      else kI t (gg acc s) (kK t fac (gg row (s - (shift+F.length))))
lemma Qw {n t shift:Q0→Nat} {um:Q0→Q1} {F acc:Q0→Q2}
    (hn:qi n) (ht:qi t) (Ml:qi shift) (hum:qS um) (hF:LLR F)
    (hacc:LLR acc):LLR (fun w=>Hd (n w) (t w) (shift w) (um w) (F w) (acc w)):=by
  have hc:=q9 (uo hn (qb 2)) (qb 1)
  have hf:=qaK ht (qbK hn hum hF) (qay hn ht hum hF)
  have hm:=qaS ht hc (qbL hn hum hF)
  have hh:=qci ht hc (q9 Ml (vr hF)) hf hacc hm
  exact zk (uI (qcn hn hum hF) (qb 1) hacc hh)
    (fun w=>by simp only [Hd])
lemma Qo {n t shift:Nat} {um:Q1} {F acc:Q2}
    (hum:um.length=n) (hmask: ∀ b∈um,b≤1)
    (hbound: ∀ R∈F,∀ a∈R,a<n)
    (hU: ∀ R∈qR n F,R ⊆ qL n um)
    (hinj: ∀ i<F.length,∀ j<F.length,i≠j→qx n (gg F i)≠qx n (gg F j))
    (hlen:F.length=(qR n F).card)
    (h3: ∀ R∈qR n F,R.card=3)
    (hlin: ∀ R∈qR n F,∀ T∈qR n F,R≠T→(R ∩ T).card≤1)
    {s:Nat} (hs:s<n/2+1)
    (hal:(gg acc s).length=t) (hab: ∀ b∈gg acc s,b≤1):
    let out:=gg (Hd n t shift um F acc) s
    out.length=t∧(∀ b∈out,b≤1)∧
      qV out=(qV (gg acc s)+if s<shift then 0 else
        (q7 (qL n um) (qR n F) (s - shift)).card) % 2^t:=by
  dsimp only
  rcases uD (t:=t) hum hmask hbound hU hinj with
    ⟨_,_,_,hbad,hcy,htr,hpl,hpb,hp⟩
  have hacc:qV (gg acc s) % 2^t=qV (gg acc s):=by
    apply Yf
    rw [← hal]
    exact wS _ hab
  have hform:=LV h3 hU hlin (s - shift)
  unfold Hd
  by_cases hd:yT n um F=1
  · rw [if_pos hd,hform,if_pos (zw (hbad.mp hd))]
    refine ⟨hal,hab,?_⟩
    split_ifs<;>simpa only [ZJ] using hacc.symm
  rw [if_neg hd,yK _ _ _ hs]
  by_cases hz:s<shift+F.length
  · rw [if_pos hz]
    refine ⟨hal,hab,?_⟩
    by_cases hsh:s<shift
    · rw [if_pos hsh,ZJ]
      exact hacc.symm
    · rw [if_neg hsh,hform,if_pos (zs (by omega))]
      simpa using hacc.symm
  · rw [if_neg hz,if_neg (by omega: ¬ s<shift),hform,if_neg (by
      rintro (h | h)
      · exact hd (hbad.mpr h)
      · omega)]
    let fac:=ke t (kN n um F) (vS n t um F)
    let row:=yC t (n/2+1) (kx n um F)
    let idx:=s - (shift+F.length)
    rcases qas t (n/2+1) (kx n um F) with ⟨hr,hrb,hrv⟩
    have hi:idx<row.length:=by dsimp [idx,row];rw [hr];omega
    have hmi:gg row idx∈row:=by
      rw [gg,qf,Zb hi]
      exact qn hi
    have hb:=hrb _ hmi
    have hw:=wb t fac (gg row idx) (wM _ _ _) hb.1 (qbx _ _ _ hpb) hb.2
    rcases j5 t (gg acc s) (kK t fac (gg row idx)) hal hw.1 hab hw.2.1 with ⟨hl,ha,hv⟩
    refine ⟨hl,ha,?_⟩
    have hidx:idx=s - shift - (qR n F).card:=by dsimp [idx];omega
    have hfm:qV fac=(2^(kX (qL n um) (qR n F)).card*
        (ky (qL n um) (qR n F)).prod Zu) % 2^t:=by
      change qV (ke t (kN n um F) (vS n t um F))= _
      rw [qaJ _ _ _ hpl hpb,hp,hcy,Nat.mul_mod_mod]
    rw [hv,hw.2.2,hfm,hrv idx (by simpa [row,hr] using hi),htr,hidx]
    simp only [Nat.mod_mul_mod,Nat.mul_mod_mod,Nat.add_mod_mod]
end Direct
section Direct
open DC DC.Alg
open DC.Lib.qC DC.Lib.ve
open DC.Lib.j4 DC.Lib.R
def HO (t:Nat):Q1:=Ze t 1
def KB (t:Nat) (u:Q1):Q1:=kK t (HO t) u
lemma Xs (t:Nat):qV (HO t)+1=2^t:=by
  induction t with
  | zero=>rfl
  | succ t ih=>
    simp only [HO,Uj,qV,pow_succ] at*
    omega
lemma MS {t:Q0→Nat} {u:Q0→Q1} (ht:qi t) (hu:qS u):
    qS (fun w=>KB (t w) (u w)):=by
  apply wk ht _ hu
  exact zk (yr (fun _ _ =>1) ht (qb 1)) (fun w=>by simp [HO])
lemma Jg {t:Nat} {u:Q1} (hu:u.length=t) (hb: ∀ b∈u,b≤1):
    (KB t u).length=t∧(∀ b∈KB t u,b≤1)∧
    (qV (KB t u)+qV u) % 2^t=0:=by
  have hlen:(HO t).length=t:=by simp [HO]
  have hbit: ∀ b∈HO t,b≤1:=by simp [HO]
  rcases wb t (HO t) u hlen hu hbit hb with ⟨hl,hbits,hv⟩
  refine ⟨hl,hbits,?_⟩
  have hmod:qV (KB t u) ≡ qV (HO t)*qV u [MOD 2^t]:=by
    change (qV (kK t (HO t) u)) % 2^t= _
    rw [hv,Yp]
  calc
    _ =(qV (HO t)*qV u+qV u) % 2^t:=hmod.add_right _
    _ =((qV (HO t)+1)*qV u) % 2^t:=by rw [YF,one_mul]
    _ =0:=by simp [Xs]
end Direct
end A
section B
namespace DE
variable {n:ℕ}
theorem Jd (S:UW (Vb n)) (E:UW (UW (Vb n)))
    (h1: ∀ e∈E,∀ f∈E,e≠f→Disjoint e f) (h2: ∀ e∈E,e.card=2)
    (h3: ∀ e∈E,e ⊆ S):2*E.card≤S.card:=by
  have hc:(E.biUnion id).card= ∑ e∈E,e.card:=YY h1
  have hs:E.biUnion id ⊆ S:=by
    intro x hx
    obtain ⟨e,he,hxe⟩:=Yt.mp hx
    exact h3 e he hxe
  have:=Zz hs
  rw [hc,Zj rfl h2,Finset.sum_const,smul_eq_mul] at this
  omega
def KS (S:UW (Vb n)):UW (UW (Vb n)):=S.powerset.filter (fun e=>e.card=2)
abbrev Dj (M:UW (UW (Vb n))):Prop:= ∀ e∈M,∀ f∈M,e≠f→Disjoint e f
def sg (P:UW (UW (Vb n))):ℤ:=if P.card=2 then -1 else 1
def VC (S:UW (Vb n)):UW (UW (UW (Vb n))):=
  (S.powerset.filter (fun e=>e.card=2)).powerset.filter (fun P=>P.Nonempty∧Dj P)
theorem MJ {S:UW (Vb n)} {e:UW (Vb n)}:
    e∈KS S↔e ⊆ S∧e.card=2:=by
  simp [KS,ZM]
theorem GY (S:UW (Vb n)) (hS:S.card≤4) (M:UW (UW (Vb n)))
    (hM1:Dj M) (hM2: ∀ e∈M,e.card=2):
    (if ∃ e∈M,e ⊆ S then (1:ℤ) else 0)=
      ∑ P∈VC S,if P ⊆ M then sg P else 0:=by
  set E:=M.filter (fun e=>e ⊆ S) with hE
  have hEc:E.card≤2:=by
    have:=Jd S E
      (fun e he f hf hne=>hM1 e (zp.mp he).1 f (zp.mp hf).1 hne)
      (fun e he=>hM2 e (zp.mp he).1) (fun e he=>(zp.mp he).2)
    omega
  have hset:(VC S).filter (fun P=>P ⊆ M)=E.powerset.filter (fun P=>P.Nonempty):=by
    ext P
    simp only [VC,zp,ZM]
    constructor
    · rintro ⟨⟨hP,hne,hd⟩,hPM⟩
      refine ⟨?_,hne⟩
      intro e he
      refine zp.mpr ⟨hPM he,?_⟩
      have:=zp.mp (hP he)
      exact ZM.mp this.1
    · rintro ⟨hPE,hne⟩
      refine ⟨⟨?_,hne,?_⟩,fun e he=>(zp.mp (hPE he)).1⟩
      · intro e he
        have h:=zp.mp (hPE he)
        exact zp.mpr ⟨ZM.mpr h.2,hM2 e h.1⟩
      · intro e he f hf hne'
        exact hM1 e (zp.mp (hPE he)).1 f (zp.mp (hPE hf)).1 hne'
  rw [← yX,hset]
  have hiff:(∃ e∈M,e ⊆ S)↔E.Nonempty:=by
    constructor
    · rintro ⟨e,he,hes⟩
      exact ⟨e,zp.mpr ⟨he,hes⟩⟩
    · rintro ⟨e,he⟩
      exact ⟨e,(zp.mp he).1,(zp.mp he).2⟩
  have hsum: ∀ E' :UW (UW (Vb n)),
      ∑ P∈E'.powerset.filter (fun P=>P.Nonempty),sg P=
        ∑ k∈ZL (E'.card+1),(E'.card.choose k:ℤ)*
          (if 0<k then (if k=2 then -1 else 1) else 0):=by
    intro E'
    rw [yX]
    have: ∀ P∈E'.powerset,(if P.Nonempty then sg P else 0)=
        (fun k:ℕ=>(if 0<k then (if k=2 then (-1:ℤ) else 1) else 0)) P.card:=by
      intro P _
      simp only [sg,← Yh]
    rw [Zj rfl this,Finset.sum_powerset_apply_card
      (fun k:ℕ=>(if 0<k then (if k=2 then (-1:ℤ) else 1) else 0))]
    simp [nsmul_eq_mul]
  by_cases hne:E.Nonempty
  · rw [if_pos (hiff.mpr hne),hsum]
    have hc:E.card=1∨E.card=2:=by
      have:=Yh.mpr hne
      omega
    rcases hc with hc | hc<;>rw [hc]<;>norm_num [YD,Nat.choose]
  · rw [if_neg (fun h=>hne (hiff.mp h)),hsum]
    have:E= ∅ :=Finset.not_nonempty_iff_eq_empty.mp hne
    rw [this]
    simp
end DE
namespace DE
variable {n:ℕ}
theorem LP (S:UW (Vb n)) {P:UW (UW (Vb n))} (hP:P∈VC S):
    2*P.card≤S.card:=by
  simp only [VC,zp,ZM] at hP
  obtain ⟨hsub,hne,hd⟩:=hP
  apply Jd S P hd
  · intro e he;exact (zp.mp (hsub he)).2
  · intro e he;exact ZM.mp (zp.mp (hsub he)).1
theorem Ll {S:UW (Vb n)} {P:UW (UW (Vb n))} (hP:P∈VC S):
    P.Nonempty:=by
  simp only [VC,zp] at hP
  exact hP.2.1
theorem WQ {S:UW (Vb n)} {P:UW (UW (Vb n))} (hP:P∈VC S)
    {e:UW (Vb n)} (he:e∈P):e ⊆ S∧e.card=2:=by
  simp only [VC,zp,ZM] at hP
  have:=zp.mp (hP.1 he)
  exact ⟨ZM.mp this.1,this.2⟩
theorem BN {S:UW (Vb n)} {P:UW (UW (Vb n))} (hP:P∈VC S):Dj P:=by
  simp only [VC,zp] at hP
  exact hP.2.2
theorem LC (S:UW (Vb n)):(KS S).card=S.card.choose 2:=by
  have:KS S=S.powersetCard 2:=(UN).symm
  rw [this,Finset.card_powersetCard]
theorem Bf (S:UW (Vb n)) (hS:S.card≤3):(VC S).card≤3:=by
  have h1:VC S ⊆ (KS S).image (fun e=>({e}:UW (UW (Vb n)))):=by
    intro P hP
    have h2:=LP S hP
    have h3:=Yh.mpr (Ll hP)
    have h4:P.card=1:=by omega
    obtain ⟨e,rfl⟩:=Ys.mp h4
    refine Zn.mpr ⟨e,?_,rfl⟩
    exact MJ.mpr (WQ hP (YI e))
  calc (VC S).card≤((KS S).image (fun e=>({e}:UW (UW (Vb n))))).card:=
        Zz h1
    _ ≤(KS S).card:=Uv
    _ =S.card.choose 2:=LC S
    _ ≤3:=by
        generalize S.card=k at hS ⊢
        interval_cases k<;>decide
theorem Bt {x0:Vb n} {e:UW (Vb n)} (he:e.card=2) (hx:x0∈e):
    ∃ y,y≠x0∧e={x0,y}:=by
  obtain ⟨u,v,huv,rfl⟩:=Ud.mp he
  simp only [Finset.mem_insert,YJ] at hx
  rcases hx with rfl | rfl
  · exact ⟨v,huv.symm,rfl⟩
  · exact ⟨u,huv,Finset.pair_comm _ _⟩
theorem Bg (S:UW (Vb n)) (hS:S.card=4):(VC S).card≤9:=by
  obtain ⟨x0,hx0⟩:S.Nonempty:=Yh.mp (by omega)
  set D:=(VC S).filter (fun P=>P.card=2) with hD
  have hsub:VC S ⊆ ((KS S).image (fun e=>({e}:UW (UW (Vb n))))) ∪ D:=by
    intro P hP
    have h2:=LP S hP
    have h3:=Yh.mpr (Ll hP)
    rcases (by omega:P.card=1∨P.card=2) with h | h
    · apply Finset.mem_union_left
      obtain ⟨e,rfl⟩:=Ys.mp h
      refine Zn.mpr ⟨e,?_,rfl⟩
      exact MJ.mpr (WQ hP (YI e))
    · exact Finset.mem_union_right _ (zp.mpr ⟨hP,h⟩)
  have hDc:D.card≤3:=by
    set T:=(S.erase x0).image (fun y=>({x0,y}:UW (Vb n))) with hT
    have hTc:T.card≤3:=by
      refine Uv.trans ?_
      rw [Finset.card_erase_of_mem hx0];omega
    have hDsub:D ⊆ T.image (fun e=>({e,S \ e}:UW (UW (Vb n)))):=by
      intro P hP
      obtain ⟨hPp,hc⟩:=zp.mp hP
      obtain ⟨e,f,hef,rfl⟩:=Ud.mp hc
      have he:=WQ hPp (by simp:e∈({e,f}:UW (UW (Vb n))))
      have hf:=WQ hPp (by simp:f∈({e,f}:UW (UW (Vb n))))
      have hdis:Disjoint e f:=
        BN hPp e (by simp) f (by simp) hef
      have hunion:e ∪ f=S:=by
        apply YK (Finset.union_subset he.1 hf.1)
        rw [Ua hdis];omega
      have hfS:f=S \ e:=by
        ext z
        constructor
        · intro hz
          refine Zh.mpr ⟨hf.1 hz,?_⟩
          intro hze
          exact ZI.mp hdis hze hz
        · intro hz
          obtain ⟨hzS,hze⟩:=Zh.mp hz
          rw [← hunion] at hzS
          rcases Zy.mp hzS with h | h
          · exact absurd h hze
          · exact h
      have hxs:x0∈e ∪ f:=by rw [hunion];exact hx0
      have memT: ∀ g:UW (Vb n),g ⊆ S→ g.card=2→x0∈g→ g∈T:=by
        intro g hg hgc hxg
        obtain ⟨y,hy,rfl⟩:=Bt hgc hxg
        refine Zn.mpr ⟨y,?_,rfl⟩
        exact Finset.mem_erase.mpr ⟨hy,hg (by simp)⟩
      rcases Zy.mp hxs with h | h
      · refine Zn.mpr ⟨e,memT e he.1 he.2 h,?_⟩
        rw [hfS]
      · refine Zn.mpr ⟨f,memT f hf.1 hf.2 h,?_⟩
        have:e=S \ f:=by
          ext z
          constructor
          · intro hz
            refine Zh.mpr ⟨he.1 hz,?_⟩
            intro hzf
            exact ZI.mp hdis hz hzf
          · intro hz
            obtain ⟨hzS,hzf⟩:=Zh.mp hz
            rw [← hunion] at hzS
            rcases Zy.mp hzS with h | h
            · exact h
            · exact absurd h hzf
        rw [← this]
        exact Finset.pair_comm _ _
    exact (Zz hDsub).trans (Uv.trans hTc)
  calc (VC S).card≤(((KS S).image (fun e=>({e}:UW (UW (Vb n))))) ∪ D).card:=
        Zz hsub
    _ ≤((KS S).image (fun e=>({e}:UW (UW (Vb n))))).card+D.card:=
        Finset.card_union_le _ _
    _ ≤(KS S).card+3:=Nat.add_le_add Uv hDc
    _ =9:=by rw [LC,hS];decide
theorem MX (S:UW (Vb n)) (hS:S.card≤4):
    (VC S).card≤ if S.card=4 then 9 else 3:=by
  by_cases h:S.card=4
  · rw [if_pos h];exact Bg S h
  · rw [if_neg h];exact Bf S (by omega)
theorem GM {m:ℕ} (extra:Vb m→UW (Vb n)) (hx: ∀ i,(extra i).card≤4)
    (M:UW (UW (Vb n))) (hM1:Dj M) (hM2: ∀ e∈M,e.card=2):
    (if ∀ i,∃ e∈M,e ⊆ extra i then (1:ℤ) else 0)=
      ∑ a∈Uw (fun i=>VC (extra i)),
        if (∀ i,a i ⊆ M) then ∏ i,sg (a i) else 0:=by
  calc (if ∀ i,∃ e∈M,e ⊆ extra i then (1:ℤ) else 0)
      = ∏ i,(if ∃ e∈M,e ⊆ extra i then (1:ℤ) else 0):=by
        rw [Finset.prod_boole];simp
    _ = ∏ i,∑ P∈VC (extra i),(if P ⊆ M then sg P else 0):=
        Finset.prod_congr rfl (fun i _ =>GY (extra i) (hx i) M hM1 hM2)
    _ = ∑ a∈Uw (fun i=>VC (extra i)),∏ i,(if a i ⊆ M then sg (a i) else 0):=
        Finset.prod_univ_sum _ _
    _ = _ :=by
        apply Zj rfl
        intro a _
        rw [Finset.prod_ite_zero]
        simp
end DE
namespace DE
variable {n:ℕ}
abbrev Bm (U:UW (Vb n)) (H:UW (UW (Vb n))) (s:ℕ)
    (M:UW (UW (Vb n))):Prop:=
  Dj M∧(∀ e∈M,e.card=2∧e ⊆ U)∧(∀ R∈H,∃ e∈M,e ⊆ R)∧M.card=s
theorem Gy (U:UW (Vb n)) (H:UW (UW (Vb n))) (s:ℕ):
    zZ {M:UW (UW (Vb n))//Bm U H s M}=
      (zq.filter (Bm U H s)).card:=by
  rw [Zp,Fintype.card_subtype]
theorem ME {e X U:UW (Vb n)} (h:e ⊆ U \ X):Disjoint e X:=
  Finset.disjoint_of_subset_left h Finset.sdiff_disjoint
theorem BU (U:UW (Vb n)) (H:UW (UW (Vb n))) (s:ℕ)
    (P:UW (UW (Vb n))) (hP: ∀ e∈P,e.card=2∧e ⊆ U) (hPd:Dj P):
    (zq.filter (fun M=>Bm U H s M∧P ⊆ M)).card=
      if P.card≤ s then
        (zq.filter (Bm (U \ P.biUnion id)
          ((H.filter (fun R=> ¬ ∃ e∈P,e ⊆ R)).image (fun R=>R \ P.biUnion id))
          (s - P.card))).card
      else 0:=by
  split_ifs with hle
  · apply Finset.card_nbij' (fun M=>M \ P) (fun M' =>M' ∪ P)
    · intro M hM
      simp only [YL,zp,Zr,true_and] at hM ⊢
      obtain ⟨⟨hd,HS,hhit,Kk⟩,hPM⟩:=hM
      have hdisj: ∀ e∈M \ P,Disjoint e (P.biUnion id):=by
        intro e he
        obtain ⟨heM,heP⟩:=Zh.mp he
        rw [Finset.disjoint_biUnion_right]
        intro f hf
        exact hd e heM f (hPM hf) (fun h=>heP (h ▸ hf))
      refine ⟨fun e he f hf hne=>hd e (Zh.mp he).1 f (Zh.mp hf).1 hne,
        ?_,?_,?_⟩
      · intro e he
        refine ⟨(HS e (Zh.mp he).1).1,?_⟩
        intro x hx
        exact Zh.mpr ⟨(HS e (Zh.mp he).1).2 hx,
          fun hxb=>ZI.mp (hdisj e he) hx hxb⟩
      · intro R' hR'
        obtain ⟨R,hR,rfl⟩:=Zn.mp hR'
        obtain ⟨hRH,hRP⟩:=zp.mp hR
        obtain ⟨e,heM,heR⟩:=hhit R hRH
        have heP:e ∉ P:=fun h=>hRP ⟨e,h,heR⟩
        have he:e∈M \ P:=Zh.mpr ⟨heM,heP⟩
        refine ⟨e,he,?_⟩
        intro x hx
        exact Zh.mpr ⟨heR hx,fun hxb=>ZI.mp (hdisj e he) hx hxb⟩
      · rw [UA hPM,Kk]
    · intro M' hM'
      simp only [YL,zp,Zr,true_and] at hM' ⊢
      obtain ⟨hd,HS,hhit,Kk⟩:=hM'
      have hdisj: ∀ e∈M',∀ f∈P,Disjoint e f:=by
        intro e he f hf
        have h1:Disjoint e (P.biUnion id):=ME (HS e he).2
        exact Finset.disjoint_of_subset_right (Finset.subset_biUnion_of_mem id hf) h1
      have hnot: ∀ e∈M',e ∉ P:=by
        intro e he hP'
        have h1:=hdisj e he e hP'
        have h2:=(HS e he).1
        have:e= ∅ :=Finset.disjoint_self_iff_empty _ |>.mp h1
        rw [this] at h2
        simp at h2
      refine ⟨⟨?_,?_,?_,?_⟩,Finset.subset_union_right⟩
      · intro e he f hf hne
        rcases Zy.mp he with he | he<;>rcases Zy.mp hf with hf | hf
        · exact hd e he f hf hne
        · exact hdisj e he f hf
        · exact (hdisj f hf e he).symm
        · exact hPd e he f hf hne
      · intro e he
        rcases Zy.mp he with he | he
        · exact ⟨(HS e he).1,(HS e he).2.trans Ym⟩
        · exact hP e he
      · intro R hR
        by_cases hRP: ∃ e∈P,e ⊆ R
        · obtain ⟨e,he,heR⟩:=hRP
          exact ⟨e,Finset.mem_union_right _ he,heR⟩
        · obtain ⟨e,he,heR⟩:=hhit (R \ P.biUnion id)
            (Zn.mpr ⟨R,zp.mpr ⟨hR,hRP⟩,rfl⟩)
          exact ⟨e,Finset.mem_union_left _ he,heR.trans Ym⟩
      · rw [Ua (ZI.mpr (fun e he heP=>hnot e he heP)),
          Kk]
        omega
    · intro M hM
      simp only [YL,zp,Zr,true_and] at hM
      exact Finset.sdiff_union_of_subset hM.2
    · intro M' hM'
      simp only [YL,zp,Zr,true_and] at hM'
      obtain ⟨hd,HS,hhit,Kk⟩:=hM'
      have hnot:Disjoint M' P:=by
        rw [ZI]
        intro e he hP'
        have h1:Disjoint e (P.biUnion id):=ME (HS e he).2
        have h1' :=Finset.disjoint_of_subset_right (Finset.subset_biUnion_of_mem id hP') h1
        have:e= ∅ :=(Finset.disjoint_self_iff_empty _).mp h1'
        have h2:=(HS e he).1
        rw [this] at h2
        simp at h2
      exact Finset.union_sdiff_cancel_right hnot
  · rw [ZT,UO]
    intro M _ h
    exact hle ((Zz h.2).trans h.1.2.2.2.le)
end DE
namespace DE
variable {n:ℕ}
theorem BO {m:ℕ} (a:Vb m→UW (UW (Vb n))):
    ∏ i,sg (a i)=(-1:ℤ)^((zq.filter (fun i=>(a i).card=2)).card):=by
  simp only [sg]
  rw [Finset.prod_ite]
  simp
end DE
open DE in
theorem DE.main:(∀ n m:Nat,
  let Rows:=UW (UW (Vb n))
  let disj:=fun M:Rows=> ∀ e∈M,∀ f∈M,e≠f→Disjoint e f
  let linear:=fun H:Rows=> ∀ e∈H,∀ f∈H,e≠f→(e ∩ f).card≤1
  let count:=fun (U:UW (Vb n)) (H:Rows) (s:Nat)=>
    zZ {M:Rows//disj M∧(∀ e∈M,e.card=2∧e ⊆ U)∧
      (∀ R∈H,∃ e∈M,e ⊆ R)∧M.card=s}
  ∀ (U:UW (Vb n)) (H:Rows) (extra:Vb m→UW (Vb n)),
    (∀ R∈H,R ⊆ U∧R.card≤3)→linear H→
    (∀ i,extra i ⊆ U∧(extra i).card≤4)→
    let pats:=fun S:UW (Vb n)=>
      (S.powerset.filter (fun e=>e.card=2)).powerset.filter (fun P=>P.Nonempty∧disj P)
    let choices:=zq.filter (fun a:Vb m→Rows=> ∀ i,a i∈pats (extra i))
    let q:=(zq.filter (fun i=>(extra i).card=4)).card
    let pins:=fun a:Vb m→Rows=>zq.biUnion a
    let rest:=fun P:Rows=>(H.filter (fun R=> ¬ ∃ e∈P,e ⊆ R)).image
      (fun R=>R \ P.biUnion id)
    choices.card≤9^q*3^(m-q)∧
    (∀ a∈choices,linear (rest (pins a))∧ ∀ R∈rest (pins a),R.card≤3)∧
    ∀ s:Nat,(count U (H ∪ zq.image extra) s:Int)=
      choices.sum (fun a=>let P:=pins a
        if disj P∧P.card≤ s then
          (-1:Int)^((zq.filter (fun i=>(a i).card=2)).card)*
            (count (U \ P.biUnion id) (rest P) (s-P.card):Int)
        else 0)):=by
  intro n m Rows disj linear count U H extra hH hlin hex pats choices q pins rest
  have GD:choices=Uw (fun i=>VC (extra i)):=by
    ext a
    rw [Fintype.mem_piFinset]
    simp only [choices,zp,Zr,true_and]
    exact Iff.rfl
  refine ⟨?_,?_,?_⟩
  · rw [GD,Fintype.card_piFinset]
    calc ∏ i,(VC (extra i)).card≤ ∏ i:Vb m,(if (extra i).card=4 then 9 else 3):=
          Finset.prod_le_prod' (fun i _ =>MX (extra i) (hex i).2)
      _ =9^q*3^(m - q):=by
          rw [Finset.prod_ite,Finset.prod_const,Finset.prod_const]
          have:(zq.filter (fun i:Vb m=> ¬ (extra i).card=4)).card=m - q:=by
            rw [Finset.filter_not,UA (Finset.filter_subset _ _),
              Finset.card_univ,Fintype.card_fin]
          rw [this]
  · intro a ha
    constructor
    · intro e he f hf hne
      obtain ⟨R1,hR1',hR1e⟩:=Zn.mp
        (show e∈(H.filter (fun R=> ¬ ∃ e∈pins a,e ⊆ R)).image
          (fun R=>R \ (pins a).biUnion id) from he)
      obtain ⟨R2,hR2',hR2e⟩:=Zn.mp
        (show f∈(H.filter (fun R=> ¬ ∃ e∈pins a,e ⊆ R)).image
          (fun R=>R \ (pins a).biUnion id) from hf)
      have hR1:=(zp.mp hR1').1
      have hR2:=(zp.mp hR2').1
      have hne' :R1≠R2:=fun h=>hne (by rw [← hR1e,← hR2e,h])
      refine (Zz ?_).trans (hlin R1 hR1 R2 hR2 hne')
      intro x hx
      rw [← hR1e,← hR2e] at hx
      simp only [Finset.mem_inter,Zh] at hx ⊢
      exact ⟨hx.1.1,hx.2.1⟩
    · intro R hR
      obtain ⟨R0,hR0',hR0e⟩:=Zn.mp
        (show R∈(H.filter (fun R=> ¬ ∃ e∈pins a,e ⊆ R)).image
          (fun R=>R \ (pins a).biUnion id) from hR)
      have hR0:=(zp.mp hR0').1
      rw [← hR0e]
      exact (Zz Ym).trans (hH R0 hR0).2
  · intro s
    have hx4: ∀ i,(extra i).card≤4:=fun i=>(hex i).2
    have hxU: ∀ i,extra i ⊆ U:=fun i=>(hex i).1
    have h1:count U (H ∪ zq.image extra) s=
        (zq.filter (Bm U (H ∪ zq.image extra) s)).card:=
      Gy _ _ _
    have hB: ∀ M,Bm U (H ∪ zq.image extra) s M↔
        Bm U H s M∧ ∀ i,∃ e∈M,e ⊆ extra i:=by
      intro M
      simp only [Bm,Zy,Zn,Zr,true_and]
      constructor
      · rintro ⟨hd,he,hh,hc⟩
        exact ⟨⟨hd,he,fun R hR=>hh R (zw hR),hc⟩,fun i=>hh _ (zs ⟨i,rfl⟩)⟩
      · rintro ⟨⟨hd,he,hh,hc⟩,hx⟩
        refine ⟨hd,he,?_,hc⟩
        rintro R (hR | ⟨i,rfl⟩)
        · exact hh R hR
        · exact hx i
    have h2:((zq.filter (Bm U (H ∪ zq.image extra) s)).card:ℤ)=
        ∑ M∈zq.filter (Bm U H s),
          (if ∀ i,∃ e∈M,e ⊆ extra i then (1:ℤ) else 0):=by
      rw [Finset.filter_congr (fun M _ =>hB M),← Finset.filter_filter,yU]
      push_cast
      rfl
    have h3: ∑ M∈zq.filter (Bm U H s),
          (if ∀ i,∃ e∈M,e ⊆ extra i then (1:ℤ) else 0)=
        ∑ a∈Uw (fun i=>VC (extra i)),
          (∏ i,sg (a i))*((zq.filter (fun M=>Bm U H s M∧pins a ⊆ M)).card:ℤ):=by
      rw [Zj rfl (fun M hM=>by
        have hM' :=(zp.mp hM).2
        exact GM extra hx4 M hM'.1 (fun e he=>(hM'.2.1 e he).1))]
      rw [Finset.sum_comm]
      apply Zj rfl
      intro a _
      have hiff: ∀ M:UW (UW (Vb n)),(∀ i,a i ⊆ M)↔pins a ⊆ M:=by
        intro M
        simp only [pins,Finset.biUnion_subset,Zr,true_implies]
      simp_rw [hiff]
      rw [← yX,Finset.sum_const,Finset.filter_filter,nsmul_eq_mul,mul_comm]
    rw [h1,h2,h3,GD]
    apply Zj rfl
    intro a ha
    have hP: ∀ e∈pins a,e.card=2∧e ⊆ U:=by
      intro e he
      obtain ⟨i,_,hei⟩:=Yt.mp he
      have:=Fintype.mem_piFinset.mp ha i
      obtain ⟨hs,hc⟩:=WQ this hei
      exact ⟨hc,hs.trans (hxU i)⟩
    dsimp only
    by_cases hPd:Dj (pins a)
    · have hd:=BU U H s (pins a) hP hPd
      rw [hd]
      by_cases hle:(pins a).card≤ s
      · have hc:count (U \ (pins a).biUnion id) (rest (pins a)) (s - (pins a).card)=
            (zq.filter (Bm (U \ (pins a).biUnion id)
              ((H.filter (fun R=> ¬ ∃ e∈pins a,e ⊆ R)).image
                (fun R=>R \ (pins a).biUnion id)) (s - (pins a).card))).card:=
          Gy _ _ _
        rw [if_pos hle,if_pos (show disj (pins a)∧(pins a).card≤ s from ⟨hPd,hle⟩),
          BO,hc]
      · rw [if_neg hle,if_neg (show ¬ (disj (pins a)∧(pins a).card≤ s) from fun h=>hle h.2)]
        simp
    · have hz:(zq.filter (fun M=>Bm U H s M∧pins a ⊆ M)).card=0:=by
        rw [ZT,UO]
        intro M _ h
        apply hPd
        intro e he f hf hne
        exact h.1.1 e (h.2 he) f (h.2 hf) hne
      rw [hz,if_neg (show ¬ (disj (pins a)∧(pins a).card≤ s) from fun h=>hPd h.1)]
      simp
section Direct
open DC DC.Alg
open DC.Lib.qC DC.Lib.ve
open DC.Lib.j4 DC.Lib.R
def Vo (R:Q1) (u:Nat):Nat:=
  if ((zg R.length).map (fun i=>if g R i=u then 1 else 0)).sum=0 then 0 else 1
lemma Hg {R:Q0→Q1} {u:Q0→Nat} (hR:qS R) (hu:qi u):
    qi (fun w=>Vo (R w) (u w)):=by
  exact k0 (zJ (yr (fun i w=>if g (R w) i=u w then 1 else 0)
    (vg hR) (z5 (qO (zm hR) qs) (qz hu) (qb 1) (qb 0))))
lemma Vu {R:Q1} {u:Nat}:Vo R u=1↔u∈R:=by
  unfold Vo
  have MG: ∀ xs:UV Nat,xs.sum=0↔ ∀ a∈xs,a=0:=by
    intro xs
    induction xs with
    | nil=>simp
    | cons a xs ih=>simp [ZR,ih]
  have heq:(∀ a∈(zg R.length).map (fun i=>if g R i=u then 1 else 0),a=0)↔u ∉ R:=by
    constructor
    · intro h hm
      obtain ⟨i,hi,hget⟩:=YM.mp hm
      have hhit:g R i=u:=by simpa only [g,qf,Zb hi,ZX] using hget
      have hc:=h _ (zX.mpr ⟨i,zE.mpr hi,rfl⟩)
      rw [if_pos hhit] at hc
      omega
    · intro h a ha
      obtain ⟨i,hi,rfl⟩:=zX.mp ha
      have hi' :=zE.mp hi
      have hg:g R i=R[i]:=by simp only [g,qf,Zb hi',ZX]
      have hn:g R i≠u:=by
        intro he
        exact h (he ▸ hg.symm ▸ qn hi')
      exact if_neg hn
  have hs:=(MG _).trans heq
  by_cases hu:u∈R
  · rw [if_neg (fun h=>hs.mp h hu)]
    exact iff_of_true rfl hu
  · rw [if_pos (hs.mpr hu)]
    exact iff_of_false (by decide) hu
def Wf (n:Nat) (R S:Q1):Nat:=
  ((zg n).map (fun a=>Vo R a*Vo S a)).sum
lemma Jk {n:Q0→Nat} {R S:Q0→Q1} (hn:qi n) (hR:qS R) (hS:qS S):
    qi (fun w=>Wf (n w) (R w) (S w)):=
  zJ (yr (fun a w=>Vo (R w) a*Vo (S w) a) hn
    (vn (Hg (zm hR) qs) (Hg (zm hS) qs)))
def VF (n:Nat) (rows:Q2):Q2:=
  (zg rows.length).flatMap fun i=>
    (zg rows.length).flatMap fun j=>
      if i=j then [] else if 1<Wf n (gg rows i) (gg rows j) then [[i,j]] else []
lemma Lo {n:Q0→Nat} {rows:Q0→Q2} (hn:qi n) (HE:LLR rows):
    LLR (fun w=>VF (n w) (rows w)):=by
  apply jT (fun i w=>(zg (rows w).length).flatMap fun j=>
    if i=j then [] else if 1<Wf (n w) (gg (rows w) i) (gg (rows w) j) then [[i,j]] else []) (vr HE)
  have hi:=qs
  have hrows' :=zK HE
  apply jT (fun j w=>if (Q9 w).1.length=j then [] else
    if 1<Wf (n (Q9 w).2) (gg (rows (Q9 w).2) (Q9 w).1.length) (gg (rows (Q9 w).2) j)
      then [[(Q9 w).1.length,j]] else []) (vr hrows')
  have hR:=vw (zK hrows') (qz hi)
  have hS:=vw (zK hrows') qs
  have hscore:=Jk (qz (qz hn)) hR hS
  have GH:=qT (qz hi)
  have hs:=qT qs
  have hrow:=zI GH hs
  refine zk (yQ (qz hi) qs uj (uJ (qb 1) hscore (uK hrow) uj)) ?_
  intro w
  dsimp only
  split_ifs<;>rfl
def Kc (chosen edge:Q1):Q1:=
  if Vo chosen (g edge 0)+Vo chosen (g edge 1)=0 then edge else [0]
def Vr (chosen:Q1) (Vz:Q2):Nat:=
  vl ((zg Vz.length).map fun i=>Kc chosen (gg Vz i))
lemma Lc {chosen:Q0→Q1} {Vz:Q0→Q2}
    (hc:qS chosen) (he:LLR Vz):qi (fun w=>Vr (chosen w) (Vz w)):=by
  apply qaW
  apply qav (fun i w=>Kc (chosen w) (gg (Vz w) i)) (vr he)
  have HS:=vw (zK he) qs
  have h1:=Hg (zm hc) (qO HS (qb 0))
  have h2:=Hg (zm hc) (qO HS (qb 1))
  exact yD (q9 h1 h2) (qb 0) HS (qT (qb 0))
def Vh (limit:Nat) (Vz stack:Q2):Nat×Q2:=
  if stack.length=0 then (2, []) else
    let chosen:=gg stack 0
    let i:=Vr chosen Vz
    if i=Vz.length then (1, [chosen])
    else if chosen.length<limit then
      let edge:=gg Vz i
      (0,(g edge 0::chosen)::(g edge 1::chosen)::stack.tail)
    else (0,stack.tail)
lemma MO {limit:Q0→Nat} {Vz stack:Q0→Q2}
    (hb:qi limit) (he:LLR Vz) (hs:LLR stack):
    Lib.qF (fun w=>qv (un (Vh (limit w) (Vz w) (stack w)).1)
      (zR (Vh (limit w) (Vz w) (stack w)).2)):=by
  have hc:=vw hs (qb 0)
  have hi:=Lc hc he
  have hed:=vw he hi
  have hr0:=zI (qT (qO hed (qb 0))) hc
  have hr1:=zI (qT (qO hed (qb 1))) hc
  have LJ:LLR (fun w=>(stack w).tail):=
    zk (qG (j6 hs) (wq uv _ (UU,UU))) (fun w=>qeA (stack w))
  have happ {a:Q0→Q1} {b:Q0→Q2} (ha:qS a) (hb:LLR b):
      LLR (fun w=>a w::b w):=by
    exact zk (yB UU (y9 (qG ha qa9) hb)) (fun w=>by simp [zR])
  have hpush:=happ hr0 (happ hr1 LJ)
  have hpop:=qy (qb 0) LJ
  have hbranch:=jG (vg hc) hb (qy (qb 0) hpush) hpop
  have hfound:=qy (qb 1) (uK hc)
  have hround:=yQ hi (vr he) hfound hbranch
  exact zk (yQ (vr hs) (qb 0) (qy (qb 2) uj) hround)
    (fun w=>by simp only [Vh,YU];split_ifs<;>rfl)
end Direct
section Direct
open DC DC.Alg DC.ki
open DC.Lib.qC DC.Lib.ve
open DC.Lib.j4 DC.Lib.R
def VD (n:Nat) (R:Q1):Q1:=
  (zg n).flatMap fun a=>if Vo R a=1 then [a] else []
lemma Lh {n:Q0→Nat} {R:Q0→Q1} (hn:qi n) (hR:qS R):
    qS (fun w=>VD (n w) (R w)):=
  qcv (fun a w=>if Vo (R w) a=1 then [a] else []) hn
    (yD (Hg (zm hR) qs) (qb 1) (qT qs) (yp []))
lemma WS {n a:Nat} {R:Q1}:a∈VD n R↔a<n∧a∈R:=by
  unfold VD
  constructor
  · intro h
    obtain ⟨b,hb,hm⟩:=Zt.mp h
    split_ifs at hm with hhit
    · obtain rfl:a=b:=by simpa using hm
      exact ⟨zE.mp hb,Vu.mp hhit⟩
    · simp at hm
  · rintro ⟨ha,hr⟩
    exact Zt.mpr ⟨a,zE.mpr ha,by simp [Vu.mpr hr]⟩
lemma QJ (n:Nat) (R:Q1):(VD n R).Pairwise (· < ·):=by
  have heq:VD n R=(zg n).filter (fun a=>decide (Vo R a=1)):=by
    unfold VD
    generalize zg n=xs
    induction xs with
    | nil=>rfl
    | cons a xs ih=>by_cases ha:Vo R a=1<;>simp [ha,ih]
  rw [heq]
  exact List.pairwise_lt_range.sublist (yn ..)
lemma KC (n:Nat) (R:Q1):qx n (VD n R)=qx n R:=by
  apply Zi
  intro u
  simp only [zB,WS,u.isLt,true_and]
def Hr (n:Nat) (R S:Q1):Nat:=
  if R.length=S.length then if Wf n R S=R.length then 1 else 0 else 0
lemma Mq {n:Q0→Nat} {R S:Q0→Q1} (hn:qi n) (hR:qS R) (hS:qS S):
    qi (fun w=>Hr (n w) (R w) (S w)):=
  z5 (vg hR) (vg hS) (z5 (Jk hn hR hS) (vg hR) (qb 1) (qb 0)) (qb 0)
def VZ (n:Nat) (R:Q2):Q2:=
  (zg R.length).flatMap fun i=>
    let a:=gg R i
    if ((zg i).map (fun j=>Hr n a (gg R j))).sum=0 then [a] else []
lemma Jt {n:Q0→Nat} {R:Q0→Q2} (hn:qi n) (hR:LLR R):
    LLR (fun w=>VZ (n w) (R w)):=by
  apply jT (fun i w=>if ((zg i).map (fun j=>Hr (n w) (gg (R w) i) (gg (R w) j))).sum=0
    then [gg (R w) i] else []) (vr hR)
  have hr:=zK hR
  have ha:=vw hr qs
  have hz:=zJ (yr (fun j w=>Hr (n (Q9 w).2) (gg (R (Q9 w).2) (Q9 w).1.length)
    (gg (R (Q9 w).2) j)) qs (Mq (qz (qz hn)) (zm ha) (vw (zK hr) qs)))
  exact uI hz (qb 0) (uK ha) uj
def Vx (n:Nat) (R:Q2):Q2:=
  VZ n ((zg R.length).map (fun i=>VD n (gg R i)))
lemma WP {n:Q0→Nat} {R:Q0→Q2} (hn:qi n) (hR:LLR R):
    LLR (fun w=>Vx (n w) (R w)):=
  Jt hn (qav (fun i w=>VD (n w) (gg (R w) i)) (vr hR)
    (Lh (qz hn) (vw (zK hR) qs)))
end Direct
section Direct
open DC DC.Alg
open DC.Lib.qC DC.Lib.ve
open DC.Lib.j4 DC.Lib.R
def Vk (d:Nat):Q2:=
  if d=0 then [[0,1]] else
  if d=1 then [[0,2]] else
  if d=2 then [[1,2]] else
  if d=3 then [[0,3]] else
  if d=4 then [[1,3]] else
  if d=5 then [[2,3]] else
  if d=6 then [[0,1],[2,3]] else
  if d=7 then [[0,2],[1,3]] else
  if d=8 then [[0,3],[1,2]] else []
def Hs (d:Nat):Nat:=if d=0 then 2 else if d<3 then 3 else 4
def Vf (row:Q1) (d:Nat):Q2:=
  if row.length<Hs d then [] else
    (zg (Vk d).length).map fun i=>
      let slots:=gg (Vk d) i
      [g row (g slots 0),g row (g slots 1)]
lemma Lf {d:Q0→Nat} (hd:qi d):LLR (fun w=>Vk (d w)):=by
  unfold Vk
  exact uI hd (qb 0) (yp _) (uI hd (qb 1) (yp _) (uI hd (qb 2) (yp _)
    (uI hd (qb 3) (yp _) (uI hd (qb 4) (yp _) (uI hd (qb 5) (yp _)
    (uI hd (qb 6) (yp _) (uI hd (qb 7) (yp _) (uI hd (qb 8) (yp _) uj))))))))
lemma KE {row:Q0→Q1} {d:Q0→Nat} (hr:qS row) (hd:qi d):
    LLR (fun w=>Vf (row w) (d w)):=by
  have hneed:qi (fun w=>Hs (d w)):=
    z5 hd (qb 0) (qb 2) (kz hd (qb 3) (qb 3) (qb 4))
  have hslot:=Lf hd
  have hslots:=vw (zK hslot) qs
  have ha:=qO (zm hr) (qO hslots (qb 0))
  have hb:=qO (zm hr) (qO hslots (qb 1))
  have hchoose:=qav (fun i w=>let slots:=gg (Vk (d w)) i
    [g (row w) (g slots 0),g (row w) (g slots 1)]) (vr hslot) (zI (qT ha) (qT hb))
  exact uJ (vg hr) hneed uj hchoose
end Direct
section Direct
open DC DC.jC
open DC.Alg DC.ki
open DC.Lib.qC DC.Lib.ve
open DC.Lib.j4 DC.Lib.R
lemma HI {n:Nat} {F:Q2}
    (hinj: ∀ i<F.length,∀ j<F.length,i≠j→qx n (gg F i)≠qx n (gg F j)):
    F.length=(qR n F).card:=by
  have hgg {i:Nat} (hi:i<F.length):gg F i=F[i]:=by simp [gg,qf,hi]
  rw [← Finset.card_range F.length]
  refine Finset.card_nbij (fun i=>qx n (gg F i)) ?_ ?_ ?_
  · intro i hi
    have hi' :=Yi.mp hi
    exact zj.mpr ⟨_,hgg hi' ▸ qn hi',rfl⟩
  · intro i hi j hj heq
    by_contra hne
    exact hinj i (Yi.mp hi) j (Yi.mp hj) hne heq
  · intro R hR
    obtain ⟨v,hv,rfl⟩:=zj.mp hR
    obtain ⟨i,hi,rfl⟩:=vI.mp hv
    exact ⟨i,Yi.mpr hi,congrArg (qx n) (hgg hi)⟩
lemma Le {n s:Nat} {U:Q3 n} {F:Q4 n}
    (hlin: ∀ R∈F,∀ T∈F,R≠T→(R ∩ T).card≤1)
    (hs:s<F.card):(q7 U F s).card=0:=by
  classical
  rw [ZT,q7,UO]
  intro N _ hN
  obtain ⟨HS,_,Jy,Kk⟩:=hN
  let witness (R:F):N:=⟨(Jy R.val R.property).choose,(Jy R.val R.property).choose_spec.1⟩
  have hinj:Function.Injective witness:=by
    intro R T he
    apply Za
    by_contra hn
    have hsame:=congrArg Zq he
    have hR:(witness R).val ⊆ R.val:=(Jy R.val R.property).choose_spec.2
    have hT:(witness R).val ⊆ T.val:=hsame.symm ▸ (Jy T.val T.property).choose_spec.2
    have hp:=Zz (Um hR hT)
    have htwo:=(HS _ (witness R).property).1
    have hone:=hlin _ R.property _ T.property hn
    omega
  have hle:=Fintype.card_le_of_injective witness hinj
  rw [Fintype.card_coe,Fintype.card_coe,Kk] at hle
  omega
def Vl (n t shift:Nat) (mask:Q1) (F acc:Q2):Q2:=
  if n<F.length then acc else
    let ps:=kD n mask F
    if ps.dead=1 then acc else
      Hd n t (shift+ps.kF) ps.um ps.F acc
lemma Kt {n t shift:Q0→Nat} {mask:Q0→Q1} {F acc:Q0→Q2}
    (hn:qi n) (ht:qi t) (Ml:qi shift) (hm:qS mask) (hF:LLR F) (ha:LLR acc)
    (hmask: ∀ w,(mask w).length=n w∧ ∀ b∈mask w,b≤1):
    LLR (fun w=>Vl (n w) (t w) (shift w) (mask w) (F w) (acc w)):=by
  have hp:=qbG hn hm hF hmask
  have hh:=Qw hn ht (q9 Ml (qbM hp)) (qbT hp) (qcX hp) ha
  exact zk (uJ hn (vr hF) ha (uI (qaX hp) (qb 1) ha hh))
    (fun w=>by simp only [Vl])
lemma WM {n t shift:Nat} {mask:Q1} {F acc:Q2}
    (GF:ua n (qL n mask) (qR n F) ⟨0,0,mask,F⟩)
    {s:Nat} (hs:s<n/2+1)
    (hal:(gg acc s).length=t) (hab: ∀ b∈gg acc s,b≤1):
    let out:=gg (Vl n t shift mask F acc) s
    out.length=t∧(∀ b∈out,b≤1)∧
      qV out=(qV (gg acc s)+if s<shift then 0 else (q7 (qL n mask) (qR n F) (s-shift)).card) % 2^t:=by
  dsimp only
  have hacc:qV (gg acc s) % 2^t=qV (gg acc s):=Yf (hal ▸ wS _ hab)
  unfold Vl
  by_cases hbig:n<F.length
  · rw [if_pos hbig]
    obtain ⟨_,hlin,huniq,_⟩:=GF.2.2.2 rfl
    have hz: ∀ j≤ s,(q7 (qL n mask) (qR n F) j).card=0:=by
      intro j hj
      by_cases hshort: ∃ R∈F,R.length<2
      · obtain ⟨R,hR,hRlt⟩:=hshort
        have hv:=(GF.2.2.2 rfl).1 R hR
        have hc:=zF (qK hv.1) hv.2.1
        exact qam (zj.mpr ⟨R,hR,rfl⟩) (by omega)
      · have hall: ∀ R∈F,2≤R.length:=by
          intro R hR;by_contra hn;exact hshort ⟨R,hR,by omega⟩
        have hc:=HI (huniq hall)
        change F.length=(qR n F).card at hc
        exact Le (F:=qR n F) hlin (by omega)
    refine ⟨hal,hab,?_⟩
    rw [hz _ (Nat.sub_le _ _)]
    split_ifs<;>simpa only [ZJ] using hacc.symm
  rw [if_neg hbig]
  let ps:=kD n mask F
  rcases qbv GF (YG hbig) with ⟨hp,h01,hd | ht3⟩
  · change ps.dead=1 at hd
    rw [if_pos hd,hp.2.2.1 hd]
    refine ⟨hal,hab,?_⟩
    split_ifs<;>simpa only [ZJ] using hacc.symm
  · by_cases hd:ps.dead=1
    · rw [if_pos hd,hp.2.2.1 hd]
      refine ⟨hal,hab,?_⟩
      split_ifs<;>simpa only [ZJ] using hacc.symm
    rw [if_neg hd]
    change ps.dead≤1 at h01
    have hd0:ps.dead=0:=by omega
    obtain ⟨HE,hlin,huniq,Mk⟩:=hp.2.2.2 hd0
    have hi:=huniq (fun R hR=>by have:=ht3 R hR;omega)
    have hsub: ∀ R∈qR n ps.F,R ⊆ qL n ps.um:=by
      intro R hR;obtain ⟨r,hr,rfl⟩:=zj.mp hR;exact (HE r hr).2.2.1
    have h3: ∀ R∈qR n ps.F,R.card=3:=by
      intro R hR;obtain ⟨r,hr,rfl⟩:=zj.mp hR
      exact (zF (qK (HE r hr).1) (HE r hr).2.1).trans (ht3 r hr)
    rcases Qo (shift:=shift+ps.kF) hp.1 hp.2.1
      (fun R hR=>(HE R hR).2.1) hsub hi (HI hi) h3 hlin hs hal hab with ⟨hl,hb,hc⟩
    refine ⟨hl,hb,?_⟩
    rw [hc,Mk]
    by_cases HY:s<shift
    · rw [if_pos HY,if_pos (by omega:s<shift+ps.kF)]
    · rw [if_neg HY]
      by_cases hsh:s<shift+ps.kF
      · rw [if_pos hsh,if_pos (by omega:s-shift<ps.kF)]
      · rw [if_neg hsh,if_neg (by omega: ¬ s-shift<ps.kF),Nat.sub_sub]
end Direct
namespace Vg
open DC
open Lib.ve Lib.j4 Lib.R
abbrev Jb:=ℕ×Q1×Q1
def Wd (high low:Q1):Jb:=
  let l:=Alg.kY 2 low
  if l.1=0 then (0,high,l.2)
  else
    let h:=Alg.kY 8 high
    (h.1,h.2,l.2)
def step (s:Jb):Jb:=
  if s.1=0 then Wd s.2.1 s.2.2 else s
def live (q d a b:ℕ):Jb:=(0,ki.zL 9 q a,ki.zL 3 d b)
def Qf (q d:ℕ):Jb:=live q d 0 0
def Mj (q d:ℕ):Jb:=(1,ki.zL 9 q 0,ki.zL 3 d 0)
def Vy (q d:ℕ):ℕ:=9^q*3^d
private theorem GZ (d b:ℕ) (hb:b<3^d):
    Alg.kY 2 (ki.zL 3 d b)=
      if b+1<3^d then (0,ki.zL 3 d (b+1)) else (1,ki.zL 3 d 0):=by
  simpa only [ki.jq] using ki.qbj 2 d b hb
private theorem Bn (q a:ℕ) (ha:a<9^q):
    Alg.kY 8 (ki.zL 9 q a)=
      if a+1<9^q then (0,ki.zL 9 q (a+1)) else (1,ki.zL 9 q 0):=by
  simpa only [ki.jq] using ki.qbj 8 q a ha
theorem BQ {q d a b:ℕ} (hb:b+1<3^d):
    step (live q d a b)=live q d a (b+1):=by
  have h:=GZ d b (by omega)
  simp [step,Wd,live,h,hb]
theorem BI {q d a b:ℕ} (hb:b+1=3^d) (ha:a+1<9^q):
    step (live q d a b)=live q d (a+1) 0:=by
  have hl:=GZ d b (by omega)
  have hh:=Bn q a (by omega)
  have hb' : ¬ b+1<3^d:=by omega
  simp [step,Wd,live,hl,hh,hb',ha]
theorem BH {q d a b:ℕ} (hb:b+1=3^d) (ha:a+1=9^q):
    step (live q d a b)=Mj q d:=by
  have hl:=GZ d b (by omega)
  have hh:=Bn q a (by omega)
  have hb' : ¬ b+1<3^d:=by omega
  have ha' : ¬ a+1<9^q:=by omega
  simp [step,Wd,live,Mj,hl,hh,hb',ha']
def Hj (q d r:ℕ):Jb:=
  if r<Vy q d then live q d (r/3^d) (r % 3^d) else Mj q d
private theorem Bw (q d:ℕ):0<Vy q d:=
  Nat.mul_pos (pow_pos (by decide:0<(9:ℕ)) _) (pow_pos (by decide:0<(3:ℕ)) _)
theorem Gc (q d:ℕ):Hj q d 0=Qf q d:=by
  simp [Hj,Bw,Qf]
theorem Gb (q d r:ℕ):step (Hj q d r)=Hj q d (r+1):=by
  by_cases hr:r<Vy q d
  · have hB:0<(3:ℕ)^d:=pow_pos (by decide) _
    have hmod:=Nat.mod_lt r hB
    have hsplit:=YE r ((3:ℕ)^d)
    have hdiv:r/3^d<9^q:=by
      apply (yg hB).2
      exact hr
    simp only [Hj,if_pos hr]
    by_cases hb:r % 3^d+1<3^d
    · have he:r+1=(r % 3^d+1)+3^d*(r/3^d):=by omega
      have hd' :(r+1)/3^d=r/3^d:=by
        conv_lhs=>rw [he]
        rw [YW _ _ hB,Us hb,zero_add]
      have hm' :(r+1) % 3^d=r % 3^d+1:=by
        conv_lhs=>rw [he]
        rw [Yy,Yf hb]
      have hr' :r+1<Vy q d:=by
        apply (yg hB).1
        rwa [hd']
      rw [if_pos hr',hd',hm',BQ hb]
    · have hb' :r % 3^d+1=3^d:=by omega
      have he:r+1=0+3^d*(r/3^d+1):=by
        rw [Nat.mul_succ,zero_add]
        omega
      have hd' :(r+1)/3^d=r/3^d+1:=by
        conv_lhs=>rw [he]
        rw [YW _ _ hB,Nat.zero_div,zero_add]
      have hm' :(r+1) % 3^d=0:=by
        conv_lhs=>rw [he]
        rw [Yy,Nat.zero_mod]
      have hr' :r+1<Vy q d↔r/3^d+1<9^q:=by
        change r+1<9^q*3^d↔r/3^d+1<9^q
        rw [← hd',yg hB]
      by_cases ha:r/3^d+1<9^q
      · rw [if_pos (hr'.2 ha),hd',hm',BI hb' ha]
      · have ha' :r/3^d+1=9^q:=by omega
        rw [if_neg (fun h=>ha (hr'.1 h)),BH hb' ha']
  · have hr' : ¬ r+1<Vy q d:=by omega
    simp [Hj,hr,hr',step,Mj]
theorem MH (q d r:ℕ):
    (step^[r]) (Qf q d)=Hj q d r:=by
  induction r with
  | zero=>exact (Gc q d).symm
  | succ r ih=>rw [qM,ih,Gb]
def encode (s:Jb):Q0:=qv (un s.1) (qv (zn s.2.1) (zn s.2.2))
def decode (s:Q0):Jb:=
  let p:=Q9 s
  let ds:=Q9 p.2
  (p.1.length,vK ds.1,vK ds.2)
def LY (s:Q0):Q0:=encode (step (decode s))
theorem QP (s:Jb):decode (encode s)=s:=by
  obtain ⟨c,high,low⟩:=s
  simp only [decode,encode,qk,za,zU]
theorem XT (s:Jb):LY (encode s)=encode (step s):=by
  rw [LY,QP]
theorem MT {high low:Q0→Q1} (hh:qS high) (hl:qS low):
    Lib.qF (fun s=>encode (Wd (high s) (low s))):=by
  have hlo:=Alg.qbF (qb 2) hl
  have hhi:=Alg.qbF (qb 8) hh
  refine zk (yQ (Alg.qdu hlo) (qb 0)
    (qy (qb 0) (qy hh (Alg.qdF hlo)))
    (qy (Alg.qdu hhi) (qy (Alg.qdF hhi) (Alg.qdF hlo)))) ?_
  intro s
  by_cases h:(Alg.kY 2 (low s)).1=0<;>simp [Wd,encode,h]
theorem Mv {c:Q0→ℕ} {high low:Q0→Q1}
    (hc:qi c) (hh:qS high) (hl:qS low):
    Lib.qF (fun s=>encode (step (c s,high s,low s))):=by
  refine zk (yQ hc (qb 0) (MT hh hl) (qy hc (qy hh hl))) ?_
  intro s
  by_cases h:c s=0<;>simp [step,encode,h]
theorem XS:Lib.qF LY:=
  Mv (yY zz) (vv (qZ zA)) (vv (qo zA))
private theorem XB {k:Q0→ℕ} (hk:qi k):qS (fun s=>ki.zL 3 (k s) 0):=
  zk (Alg.yr (fun _ _ =>0) hk (qb 0)) (fun s=>by simp only [ki.jq])
theorem Gl {q d:Q0→ℕ} (hq:qi q) (hd:qi d):
    Lib.qF (fun s=>encode (Qf (q s) (d s))):=by
  have hh:qS (fun s=>ki.zL 9 (q s) 0):=
    zk (XB hq) (fun s=>by simp only [ki.jq])
  exact qy (qb 0) (qy hh (XB hd))
private theorem GR (xs:Q1) (k:ℕ) (h: ∀ x∈xs,x≤k):
    xs.sum≤k*xs.length:=by
  induction xs with
  | nil=>simp
  | cons x xs ih=>
    have hx:=h x (by simp)
    have hs:=ih (fun y hy=>h y (by simp [hy]))
    simp only [Zo,Zf,Nat.mul_succ]
    omega
private theorem GA (s:Jb) {q d:ℕ}
    (hc:s.1≤1) (hh:s.2.1.length=q) (hl:s.2.2.length=d)
    (hhd: ∀ i∈s.2.1,i<9) (hld: ∀ i∈s.2.2,i<3):
    (encode s).length≤18*q+3*d+4:=by
  have h₉:=GR s.2.1 8 (fun i hi=>by have:=hhd i hi;omega)
  have h₃:=GR s.2.2 2 (fun i hi=>by have:=hld i hi;omega)
  simp only [encode,zW,za,vy,hh,hl]
  omega
private theorem MD (c q d a b:ℕ) (hc:c≤1):
    (encode (c,ki.zL 9 q a,ki.zL 3 d b)).length≤18*q+3*d+4:=by
  have hh:=ki.kk 9 q a (by decide)
  have hl:=ki.kk 3 d b (by decide)
  exact GA _ hc hh.1 hl.1 hh.2.1 hl.2.1
theorem Bz (q d r:ℕ):
    (encode ((step^[r]) (Qf q d))).length≤18*q+3*d+4:=by
  rw [MH]
  by_cases h:r<Vy q d
  · simpa only [Hj,if_pos h,live] using MD 0 q d (r/3^d) (r % 3^d) (by decide)
  · simpa only [Hj,if_neg h,Mj] using MD 1 q d 0 0 (by decide)
end Vg
section Direct
open DC
namespace Vd
open PEqualNP.Library Lib.qC Lib.ve Lib.j4 Lib.R
private theorem BK {x:Q0→Q0} {p:Q0→Nat}
    (hx:Lib.qF x) (hp:qi p):qi (fun s=>Alg.uq (x s) (p s) (Alg.wBit (x s))):=by
  have hx' :=qG zA hx
  have hl:=qaG (Alg.je hx' Alg.kM)
  have hxlen: ∀ t,Alg.Vp (x (Q9 t).2)≤(x (Q9 t).2).length:=
    fun t=>Alg.k9 _ _
  obtain ⟨P,hP⟩:=yV _ hx'
  have he:qi (fun t=>min (Q9 t).1.length (Alg.Vp (x (Q9 t).2)).log2):=
    zk (kz qs hl qs hl) (fun t=>by
      dsimp only
      by_cases h:(Q9 t).1.length<(Alg.Vp (x (Q9 t).2)).log2
      · rw [if_pos h,min_eq_left h.le]
      · rw [if_neg h,min_eq_right (YG h)])
  have hpow:=qcZ he (P+Polynomial.C 1) (fun t=>by
    have h:=Alg.jA (Alg.Vp (x (Q9 t).2))
      (min (Q9 t).1.length (Alg.Vp (x (Q9 t).2)).log2) (min_le_right _ _)
    simp only [zO,vT]
    exact h.trans (Nat.add_le_add_right ((hxlen t).trans (hP t)) 1))
  have h:=zJ (u1 (A:=id)
    (G:=fun i s=>Alg.wm (x s) (p s+i)*2^min i (Alg.Vp (x s)).log2)
    yP (Alg.je hx Alg.we) (vn (qdt hx' (q9 (qz hp) qs)) hpow))
  exact zk h (fun s=>by
    dsimp only [id_eq,Alg.uq]
    congr 2
    apply Zm
    intro i hi
    rw [min_eq_left (show i≤(Alg.Vp (x s)).log2 from Nat.lt_succ_iff.mp (qw.mp hi))])
private theorem BJ {x:Q0→Q0} {p:Q0→Nat}
    (hx:Lib.qF x) (hp:qi p):qi (fun s=>Alg.uq (x s) (p s) 3):=
  zk (q9 (q9 (qdt hx hp) (vn (qdt hx (q9 hp (qb 1))) (qb 2)))
    (vn (qdt hx (q9 hp (qb 2))) (qb 4))) (fun s=>by
    simp [Alg.uq,Alg.wm,List.range_succ,Nat.add_assoc,YH,Nat.add_left_comm])
private def Ht (x:Q0) (p w k:Nat):Q1:=
  (zg k).map (fun j=>Alg.uq x (p+j*w) w)
private theorem Xv {x:Q0→Q0} {p k:Q0→Nat}
    (hx:Lib.qF x) (hp:qi p) (hk:qi k):
    qS (fun s=>Ht (x s) (p s) (Alg.wBit (x s)) (k s)):=
  u1 (A:=id) (G:=fun j s=>Alg.uq (x s) (p s+j*Alg.wBit (x s)) (Alg.wBit (x s)))
    yP hk (BK (qG zA hx) (q9 (qz hp) (vn qs (qz (Alg.je hx Alg.we)))))
private def We (n:Nat) (R:Q1):Nat:=
  (R.map (fun v=>if v<n then 0 else 1)).sum
private theorem MV {n:Q0→Nat} {R:Q0→Q1}
    (hn:qi n) (hR:qS R):qi (fun s=>We (n s) (R s)):=by
  have h:=zJ (Alg.yr (fun i s=>if Alg.g (R s) i<n s then 0 else 1)
    (vg hR) (kz (qO (Alg.zm hR) qs) (qz hn) (qb 0) (qb 1)))
  exact zk h (fun s=>by
    dsimp only [We]
    apply congrArg (fun l:Q1=>un l.sum)
    apply Yz (by simp)
    intro i hi hi'
    have hlt:i<(R s).length:=by simpa using hi
    simp [Alg.g,qf,hlt])
private theorem Jh (n:Nat) (R:Q1):
    We n R=0↔ ∀ v∈R,v<n:=by
  induction R with
  | nil=>simp [We]
  | cons v R ih=>
    simp only [We,Zv,Zo,ZR,
      Zk,forall_eq_or_imp] at ih ⊢
    by_cases hv:v<n<;>simp [hv,ih]
private def count (x:Q0) (p:Nat):Nat:=Alg.uq x p 3
private def past (x:Q0) (p:Nat):Nat:=p+3+count x p*Alg.wBit x
private def row (x:Q0) (p:Nat):Q1:=
  Ht x (p+3) (Alg.wBit x) (count x p)
private def Qd (x:Q0) (p:Nat):Prop:=
  count x p<5∧past x p<x.length+1∧
    Alg.yu (row x p)=1∧We (Alg.Vp x) (row x p)=0
private instance (x:Q0) (p:Nat):Decidable (Qd x p):=by
  unfold Qd
  infer_instance
private def Kd (x:Q0) (st:Nat×Q2):Nat×Q2:=
  if st.1=0 then st else if st.1=x.length then st else
    if Qd x st.1 then (past x st.1,st.2++ [row x st.1]) else (0, [])
private def first (x:Q0):Nat:=
  if Alg.Vp x<x.length then Alg.Vp x+1 else 0
private def encode (st:Nat×Q2):Q0:=qv (un st.1) (zR st.2)
private def decode (s:Q0):Nat×Q2:=((Q9 s).1.length,ko (Q9 s).2)
private theorem XF (st:Nat×Q2):decode (encode st)=st:=by
  cases st
  simp only [decode,encode,qk,za,yl]
private theorem GX (p:Prop) [Decidable p] (a b:Nat×Q2):
    encode (if p then a else b)=if p then encode a else encode b:=by
  split_ifs<;>rfl
private def step (t:Q0):Q0:=encode (Kd (Q9 t).2 (decode (Q9 t).1))
private theorem Mv:Lib.qF step:=by
  let x:Q0→Q0:=fun t=>(Q9 t).2
  let p:Q0→Nat:=fun t=>(decode (Q9 t).1).1
  let R:Q0→Q2:=fun t=>(decode (Q9 t).1).2
  have hp:qi p:=yY (qZ (f:=fun t=>(Q9 t).1) zz)
  have hR:LLR R:=kZ (qo (f:=fun t=>(Q9 t).1) zz)
  have hn:=Alg.je zA Alg.kM
  have hw:=Alg.je zA Alg.we
  have hk:qi (fun t=>count (x t) (p t)):=BJ zA hp
  have he:qi (fun t=>past (x t) (p t)):=q9 (q9 hp (qb 3)) (vn hk hw)
  have hr:qS (fun t=>row (x t) (p t)):=Xv zA (q9 hp (qb 3)) hk
  have hnd:=Alg.qbr hr
  have hv:=MV hn hr
  have hlen:qi (fun t=>(x t).length):=yY zA
  have hold:Lib.qF (fun t=>encode (decode (Q9 t).1)):=qy hp hR
  have happ:LLR (fun t=>R t++ [row (x t) (p t)]):=
    zk (y9 hR (uK hr)) (fun t=>by simp [zR,ZD])
  have JA:=qy he happ
  have hbad:=yp (encode (0, []))
  have h:=yQ hp (qb 0) hold (yQ hp hlen hold
    (jG hk (qb 5) (jG he (q9 hlen (qb 1)) (yQ hnd (qb 1) (yQ hv (qb 0) JA hbad) hbad) hbad) hbad))
  exact zk h (fun t=>by
    dsimp only [step,Kd,x,p,R]
    simp only [GX,Qd,ite_and]<;>rfl)
private theorem Bs:Lib.qF (fun x=>encode (first x, [])):=
  qy (kz Alg.kM (yY yP) (q9 Alg.kM (qb 1)) (qb 0)) uj
private theorem Bi (x:Q0) (p:Nat):(row x p).length=count x p:=by
  simp [row,Ht]
private theorem LI {x:Q0} {p:Nat} (h:Qd x p):
    (row x p).length≤4∧(row x p).Nodup∧ ∀ v∈row x p,v<Alg.Vp x:=by
  rcases h with ⟨hk,_,hd,hv⟩
  exact ⟨by rw [Bi];omega,(ki.ww _).mp hd,(Jh _ _).mp hv⟩
private theorem Ma (R:Q1) (n:Nat) (h: ∀ v∈R,v≤n):
    R.sum≤R.length*n:=by
  induction R with
  | nil=>simp
  | cons v R ih=>
    have hv:=h v (by simp)
    have hh:=ih (fun u hu=>h u (List.mem_cons_of_mem _ hu))
    simp only [Zo,Zf,YF,one_mul]
    omega
private theorem Gj {x:Q0} {p:Nat} (h:Qd x p):
    (zR [row x p]).length≤9+8*x.length:=by
  obtain ⟨h₁,_,h₂⟩:=LI h
  have hn:Alg.Vp x≤x.length:=Alg.k9 _ _
  have hs:=Ma (row x p) x.length (fun v hv=>(h₂ v hv).le.trans hn)
  have hm:=yz x.length h₁
  have hb: ∀ w:Q0,(dbl w).length=2*w.length:=by
    intro w
    induction w with
    | nil=>rfl
    | cons b w ih=>
      simp only [dbl,Zx,Zg,Zf,
        ZC] at ih ⊢
      omega
  have he:(zR [row x p]).length=1+2*((row x p).length+(row x p).sum):=by
    simp [zR,hb,vy,YH]
  omega
private theorem XC (x:Q0) (i:Nat):
    let st:=(Kd x)^[i] (first x, [])
    st.1≤x.length∧(zR st.2).length≤ i*(9+8*x.length):=by
  induction i with
  | zero=>
    simp only [UH,id_eq,zR,List.flatMap_nil,ZC,
      Nat.zero_mul,le_refl,and_true,first]
    split_ifs<;>omega
  | succ i ih=>
    dsimp only at ih ⊢
    rw [qM]
    have hmul:(i+1)*(9+8*x.length)=
        i*(9+8*x.length)+(9+8*x.length):=by rw [YF,one_mul]
    generalize (Kd x)^[i] (first x, [])=st at ih ⊢
    rw [Kd]
    split_ifs with h₁ h₂ h₃
    · exact ⟨ih.1,by omega⟩
    · exact ⟨ih.1,by omega⟩
    · have hp:=h₃.2.1
      have hs:=Gj h₃
      refine ⟨by omega,?_⟩
      simp only [zR,ZD,Zg] at ih hs ⊢
      omega
    · exact ⟨Zs _,Zs _⟩
private theorem LZ (x:Q0) (i:Nat):
    (fun a=>step (qv a x))^[i] (encode (first x, []))=
      encode ((Kd x)^[i] (first x, [])):=by
  induction i with
  | zero=>rfl
  | succ i ih=>rw [qM,qM,ih];simp only [step,qk,XF]
private def Ka (x:Q0):Nat×Q2:=(Kd x)^[x.length] (first x, [])
private theorem Lj:Lib.qF (fun x=>encode (Ka x)):=by
  let P:Q5:=Polynomial.C 2*Polynomial.X+
    Polynomial.X*(Polynomial.C 9+Polynomial.C 8*Polynomial.X)+Polynomial.C 1
  have h:=y6 Mv Bs yP P (fun x i hi=>by
    rw [LZ]
    obtain ⟨hp,hr⟩:=XC x i
    have hm:=yz (9+8*x.length) hi
    simp only [encode,zW,za,P,zO,z9,vT,ZO]
    omega)
  exact zk h (fun x=>LZ x x.length)
def Hf (x:Q0):Q2:=
  let st:=Ka x
  if st.1=0 then [] else if st.1=x.length then [Alg.Vp x]::st.2 else []
theorem MW:LLR Hf:=by
  have hp:qi (fun x=>(Ka x).1):=
    zk (yY (qZ Lj)) (fun x=>by simp only [encode,qk,za])
  have hR:LLR (fun x=>(Ka x).2):=
    zk (kZ (qo Lj)) (fun x=>by simp only [encode,qk,yl])
  have h:=y9 (uK (qT Alg.kM)) hR
  exact zk (yQ hp (qb 0) uj (yQ hp (yY yP) h uj)) (fun x=>by
    unfold Hf
    dsimp only
    split_ifs<;>simp [zR])
def bits (w v:Nat):Q0:=(zg w).map (fun j=>v.testBit j)
def width (n:Nat):Nat:=n.log2+1
def Hc (n:Nat) (R:Q1):Q0:=bits 3 R.length++R.flatMap (bits (width n))
def pack (n:Nat) (R:Q2):Q0:=Ze n UT++ [UU]++R.flatMap (Hc n)
def GO (n:Nat) (R:Q1):Prop:=R.length≤4∧R.Nodup∧ ∀ v∈R,v<n
def well (n:Nat) (R:Q2):Prop:= ∀ T∈R,GO n T
private theorem Bp (k m:Nat) (hm:m<2^k):
    ((zg k).map (fun i=>(if m.testBit i then 1 else 0)*2^i)).sum=m:=by
  induction k generalizing m with
  | zero=>simp at hm ⊢;omega
  | succ k ih=>
    rw [zP,ZQ,yi,Zw,ZE]
    have hmod:m % 2^k<2^k:=Nat.mod_lt _ (by positivity)
    have he:(zg k).map (fun i=>(if m.testBit i then 1 else 0)*2^i)=
        (zg k).map (fun i=>(if (m % 2^k).testBit i then 1 else 0)*2^i):=by
      refine Zm fun i hi=> ?_
      rw [Nat.testBit_mod_two_pow,decide_eq_true (qw.mp hi),Bool.true_and]
    rw [he,ih _ hmod,UE]
    have hd:m/2^k<2:=by
      rw [yg (by positivity)]
      simpa [pow_succ,mul_comm] using hm
    have hdm:=YE m (2^k)
    match hq:m/2^k with
    | 0=>simp [hq];rw [hq,mul_zero,add_zero] at hdm;exact hdm
    | 1=>simp [hq];rw [hq,mul_one] at hdm;omega
    | q+2=>omega
private theorem GT (x:Q0) (p j w:Nat):
    Alg.uq x (p+j) w=Alg.uq (x.drop p) j w:=by
  simp only [Alg.uq,Alg.wm,qf,List.getElem?_drop,Nat.add_assoc]
private theorem XA (x:Q0) (p w:Nat):
    Alg.uq x p w=Alg.uq (x.drop p) 0 w:=by
  simpa only [ZJ] using GT x p 0 w
private theorem Lz (w v:Nat) (r:Q0) (hv:v<2^w):
    Alg.uq (bits w v++r) 0 w=v:=by
  calc
    Alg.uq (bits w v++r) 0 w=
        ((zg w).map (fun i=>(if v.testBit i then 1 else 0)*2^i)).sum:=by
      unfold Alg.uq
      simp only [Nat.zero_add]
      congr 1
      apply Zm
      intro i hi
      have h:=qw.mp hi
      have hlen:i<(bits w v).length:=by simpa [bits] using h
      rw [Alg.wm,List.getD_append _ _ _ _ hlen]
      simp [bits,qf,h]
    _ =v:=Bp w v hv
private theorem Xa (x:Q0) (p j w k:Nat):
    Ht x (p+j) w k=Ht (x.drop p) j w k:=by
  unfold Ht
  apply Zm
  intro i _
  rw [Nat.add_assoc,GT]
private theorem Qm (x:Q0) (p w k:Nat):
    Ht x p w k=Ht (x.drop p) 0 w k:=by
  simpa only [ZJ] using Xa x p 0 w k
private theorem Xw (x:Q0) (p w k:Nat):
    Ht x p w (k+1)=Alg.uq x p w::Ht x (p+w) w k:=by
  simp only [Ht,UJ,Zv,Zl,Function.comp_apply,
    Nat.zero_mul,ZJ]
  congr 1
  apply Zm
  intro i _
  change Alg.uq x (p+(i+1)*w) w=Alg.uq x (p+w+i*w) w
  apply congrArg (fun j=>Alg.uq x j w)
  rw [Nat.succ_mul]
  omega
private theorem LS (w:Nat) (R:Q1) (r:Q0)
    (h: ∀ v∈R,v<2^w):Ht (R.flatMap (bits w)++r) 0 w R.length=R:=by
  induction R with
  | nil=>simp [Ht]
  | cons v R ih=>
    simp only [Zf,Zx,yo,Xw,Nat.zero_add]
    rw [Lz _ _ _ (h v (by simp)),Qm,
      List.drop_left' (by simp [bits])]
    exact congrArg (List.cons v) (ih (fun u hu=>h u (List.mem_cons_of_mem _ hu)))
private theorem Bq (w v:Nat):bits (w+1) v=v.testBit 0::bits w (v/2):=by
  simp [bits,UJ,Zl,Function.comp_def,Nat.testBit_succ]
private theorem MM (w:Nat) (x:Q0) (h:w≤x.length):
    ∃ v r,v<2^w∧x=bits w v++r:=by
  induction w generalizing x with
  | zero=>exact ⟨0,x,by simp,by simp [bits]⟩
  | succ w ih=>
    cases x with
    | nil=>simp at h
    | cons b x=>
      obtain ⟨v,r,hv,he⟩:=ih x (by simpa only [Zf,Nat.succ_le_succ_iff] using h)
      refine ⟨Nat.bit b v,r,Nat.bit_lt_two_pow_succ_iff.mpr hv,?_⟩
      simp only [Bq,Nat.testBit_bit_zero,Nat.bit_div_two,Yd]
      exact congrArg (List.cons b) he
private theorem Ja (w:Nat) (R:Q1):(R.flatMap (bits w)).length=R.length*w:=by
  induction R with
  | nil=>simp
  | cons v R ih=>
    simp only [Zx,Zg,ih,Zf,YF,one_mul]
    simp [bits,YH]
private theorem GU (w k:Nat) (x:Q0) (h:k*w≤x.length):
    ∃ (R:Q1) (r:Q0),R.length=k∧(∀ v∈R,v<2^w)∧x=R.flatMap (bits w)++r:=by
  induction k generalizing x with
  | zero=>exact ⟨[],x,by simp⟩
  | succ k ih=>
    rw [Nat.succ_mul] at h
    obtain ⟨v,t,hv,ht⟩:=MM w x (by omega)
    have hlen:=congrArg Ye ht
    simp only [Zg,bits,ZU,ZK] at hlen
    obtain ⟨R,r,hR,hvR,hr⟩:=ih t (by omega)
    refine ⟨v::R,r,by simp [hR],?_,?_⟩
    · intro u hu
      rcases Zk.mp hu with rfl | hu
      · exact hv
      · exact hvR u hu
    · rw [ht,hr]
      simp only [Zx,yo]
private theorem MK {x:Q0} {p:Nat} {R:Q1} {r:Q0}
    (he:x.drop p=Hc (Alg.Vp x) R++r)
    (hk:R.length≤4) (hv: ∀ v∈R,v<2^Alg.wBit x):
    count x p=R.length∧row x p=R∧x.drop (past x p)=r:=by
  have hw:Alg.wBit x=width (Alg.Vp x):=rfl
  have he' :x.drop p=bits 3 R.length++R.flatMap (bits (Alg.wBit x))++r:=by
    simpa only [Hc,hw] using he
  have hk' :R.length<2^3:=by change R.length<8;omega
  have hc:count x p=R.length:=by
    unfold count
    rw [XA,he',yo]
    exact Lz _ _ _ hk'
  have ht:x.drop (p+3)=R.flatMap (bits (Alg.wBit x))++r:=by
    rw [← List.drop_drop,he',yo,List.drop_left' (by simp [bits])]
  refine ⟨hc,?_,?_⟩
  · rw [row,hc,Qm,ht]
    exact LS _ _ _ hv
  · rw [past,hc,← List.drop_drop,ht,List.drop_left' (Ja _ _)]
private theorem XI {x:Q0} {p:Nat} (h:Qd x p):
    x.drop p=Hc (Alg.Vp x) (row x p)++x.drop (past x p):=by
  have hp:=h.2.1
  have hlen:3+count x p*Alg.wBit x≤(x.drop p).length:=by
    rw [Yx]
    unfold past at hp
    omega
  obtain ⟨k,t,hk,ht⟩:=MM 3 (x.drop p) (by omega)
  have hc:count x p=k:=by
    unfold count
    rw [XA,ht]
    exact Lz _ _ _ hk
  have htlen:=congrArg Ye ht
  simp only [Zg,bits,ZU,ZK] at htlen
  rw [hc] at hlen
  obtain ⟨R,r,hR,hv,hr⟩:=GU (Alg.wBit x) k t (by omega)
  have he:x.drop p=Hc (Alg.Vp x) R++r:=by
    rw [ht,hr]
    simp only [Hc,hR,yo,Alg.wBit,width]
  have hk₄:R.length≤4:=by rw [hR,← hc];exact Nat.lt_succ_iff.mp h.1
  obtain ⟨_,hrow,hrest⟩:=MK he hk₄ hv
  rwa [hrow,hrest]
private theorem Mi {x:Q0} {p:Nat} {R:Q1} {r:Q0}
    (hp:p≤x.length) (he:x.drop p=Hc (Alg.Vp x) R++r)
    (hR:GO (Alg.Vp x) R):
    Qd x p∧row x p=R∧x.drop (past x p)=r:=by
  have hv: ∀ v∈R,v<2^Alg.wBit x:=
    fun v hv=>(hR.2.2 v hv).trans (Nat.lt_log2_self (n:=Alg.Vp x))
  obtain ⟨hc,hrow,hr⟩:=MK he hR.1 hv
  have hlen:=congrArg Ye he
  simp only [Yx,Zg,Hc,Ja] at hlen
  have h3:(bits 3 R.length).length=3:=by simp [bits]
  rw [h3,show width (Alg.Vp x)=Alg.wBit x by rfl] at hlen
  refine ⟨⟨by rw [hc];exact Nat.lt_succ_iff.mpr hR.1,?_,?_,?_⟩,hrow,hr⟩
  · unfold past
    rw [hc]
    omega
  · rw [hrow]
    exact (ki.ww _).mpr hR.2.1
  · rw [hrow]
    exact (Jh _ _).mpr hR.2.2
private theorem JM (n:Nat) (R:Q1):
    (Hc n R).length=3+R.length*width n:=by
  simp only [Hc,Zg,Ja]
  simp [bits]
private theorem BP (n:Nat) (R:Q2):R.length≤(R.flatMap (Hc n)).length:=by
  induction R with
  | nil=>simp
  | cons a R ih=>
    simp only [Zf,Zx,Zg,JM]
    omega
private theorem Gk (x:Q0) (h:Alg.Vp x<x.length):
    x=Ze (Alg.Vp x) UT++UU::x.drop (Alg.Vp x+1):=by
  induction x with
  | nil=>simp [Alg.Vp] at h
  | cons b x ih=>
    cases b with
    | false=>simp [Alg.Vp]
    | true=>
      have he:Alg.Vp (UT::x)=Alg.Vp x+1:=by simp [Alg.Vp]
      rw [he] at h ⊢
      have hh:=ih (by simpa only [Zf,Nat.add_lt_add_iff_right] using h)
      simpa only [Uj,Yd,List.drop_succ_cons] using
        congrArg (List.cons UT) hh
private theorem Jz (n:Nat) (R:Q2):
    Alg.Vp (pack n R)=n∧(pack n R).drop (n+1)=R.flatMap (Hc n):=by
  have he:pack n R=Ze n UT++UU::R.flatMap (Hc n):=by
    simp [pack,yo]
  constructor
  · simp only [Alg.Vp,he]
    rw [UG (by simp),Ui]
    simp
  · unfold pack
    rw [List.drop_left' (by simp)]
private theorem LB (x:Q0) (i:Nat):
    let st:=(Kd x)^[i] (first x, [])
    st.1≠0→
      Alg.Vp x<x.length∧well (Alg.Vp x) st.2∧
        x.drop (Alg.Vp x+1)=st.2.flatMap (Hc (Alg.Vp x))++x.drop st.1:=by
  induction i with
  | zero=>
    simp only [UH,id_eq,first]
    split_ifs with h
    · intro _
      exact ⟨h,by simp [well],rfl⟩
    · simp
  | succ i ih=>
    dsimp only at ih ⊢
    rw [qM]
    generalize (Kd x)^[i] (first x, [])=st at ih ⊢
    rw [Kd]
    split_ifs with h₀ h₁ h₂
    · exact ih
    · exact ih
    · intro _
      obtain ⟨hn,hR,hrest⟩:=ih h₀
      refine ⟨hn,?_,?_⟩
      · intro T hT
        rcases yN.mp hT with hT | hT
        · exact hR T hT
        · rcases Yu.mp hT with rfl
          exact LI h₂
      · rw [hrest,XI h₂]
        simp only [ZD,Zx,List.flatMap_nil,
          List.append_nil,yo]
    · simp
private theorem Xh (x:Q0) (s:Q2) (i:Nat):
    (Kd x)^[i] (x.length,s)=(x.length,s):=by
  induction i with
  | zero=>rfl
  | succ i ih=>rw [qM,ih];simp [Kd]
private theorem Me (x:Q0) (R:Q2) (i p:Nat) (s:Q2)
    (hp₀:p≠0) (hp:p≤x.length) (hR:well (Alg.Vp x) R)
    (he:x.drop p=R.flatMap (Hc (Alg.Vp x))) (hi:R.length≤ i):
    (Kd x)^[i] (p,s)=(x.length,s++R):=by
  induction R generalizing i p s with
  | nil=>
    have hl:=congrArg Ye he
    simp only [Yx,List.flatMap_nil,ZC] at hl
    have e:p=x.length:=by omega
    subst p
    simpa only [List.append_nil] using Xh x s i
  | cons R S ih=>
    cases i with
    | zero=>simp at hi
    | succ i=>
      have hp' :p≠x.length:=by
        have hl:=congrArg Ye he
        simp only [Yx,Zx,Zg,JM] at hl
        omega
      have he' :x.drop p=Hc (Alg.Vp x) R++S.flatMap (Hc (Alg.Vp x)):=by
        simpa only [Zx] using he
      obtain ⟨hg,hr,ht⟩:=Mi hp he' (hR R (by simp))
      rw [ze]
      simp only [Kd,hp₀,hp',hg,if_false,if_true,hr]
      have hpast:past x p≠0:=by unfold past;omega
      have LJ:well (Alg.Vp x) S:=fun T hT=>hR T (List.mem_cons_of_mem _ hT)
      have hle:=Nat.lt_succ_iff.mp hg.2.1
      rw [ih i (past x p) (s++ [R]) hpast hle LJ ht (by simpa using hi)]
      simp [yo]
theorem KR (x:Q0) (n:Nat) (R:Q2):
    Hf x= [n]::R↔well n R∧pack n R=x:=by
  constructor
  · intro h
    unfold Hf at h
    dsimp only at h
    split_ifs at h with h₀ h₁
    obtain ⟨hn,hR⟩:Alg.Vp x=n∧(Ka x).2=R:=by simpa using h
    obtain ⟨hh,hw,ht⟩:=LB x x.length h₀
    change well (Alg.Vp x) (Ka x).2 at hw
    change x.drop (Alg.Vp x+1)=
      (Ka x).2.flatMap (Hc (Alg.Vp x))++x.drop (Ka x).1 at ht
    rw [h₁,hR,List.drop_length,List.append_nil] at ht
    have hs:=Gk x hh
    rw [ht,hn] at hs
    refine ⟨by rwa [hR,hn] at hw,?_⟩
    simpa [pack,yo] using hs.symm
  · rintro ⟨h,rfl⟩
    let x:=pack n R
    have hx:Alg.Vp x=n:=(Jz n R).1
    have hdrop:x.drop (n+1)=R.flatMap (Hc n):=(Jz n R).2
    have hlen:n<x.length:=by
      simp only [x,pack,Zg,Yj,Uk]
      omega
    have hfirst:first x=n+1:=by simp [first,hx,hlen]
    have hfuel:R.length≤x.length:=by
      have hh:=BP n R
      have hh' :=congrArg Ye hdrop
      simp only [Yx] at hh'
      omega
    have hRun:Ka x=(x.length,R):=by
      unfold Ka
      rw [hfirst]
      simpa using Me x R x.length (n+1) [] (by omega) (by omega)
        (by rw [hx];exact h) (by rw [hx];exact hdrop) hfuel
    change Hf x= [n]::R
    simp [Hf,hRun,hx,show x.length≠0 by omega]
theorem Jo (x:Q0):
    Hf x= []↔ ¬ ∃ n R,well n R∧pack n R=x:=by
  constructor
  · rintro h ⟨n,R,hR⟩
    have e:=(KR x n R).mpr hR
    simp [h] at e
  · intro h
    unfold Hf
    dsimp only
    split_ifs with h₀ h₁
    · rfl
    · have hs:Hf x= [Alg.Vp x]::(Ka x).2:=by
        unfold Hf
        dsimp only
        rw [ite_eq_right h₀,ite_eq_left h₁]
      exact (h ⟨Alg.Vp x,(Ka x).2,(KR _ _ _).mp hs⟩).elim
    · rfl
end Vd
end Direct
section Direct
open DC DC.Alg DC.ki
open DC.Lib.qC DC.Lib.ve
open DC.Lib.j4 DC.Lib.R
def HW (extra:Q2) (digits:Q1):Q2:=
  (zg extra.length).flatMap fun i=>Vf (gg extra i) (g digits i)
def Vt (extra:Q2) (digits:Q1) (kind:Nat):Nat:=
  ((zg extra.length).map fun i=>
    if (Vf (gg extra i) (g digits i)).length=kind then 1 else 0).sum
lemma MR {extra:Q0→Q2} {digits:Q0→Q1} (he:LLR extra) (hd:qS digits):
    LLR (fun w=>HW (extra w) (digits w)):=
  jT (fun i w=>Vf (gg (extra w) i) (g (digits w) i)) (vr he)
    (KE (vw (zK he) qs) (qO (zm hd) qs))
lemma Wk {extra:Q0→Q2} {digits:Q0→Q1} {kind:Q0→Nat}
    (he:LLR extra) (hd:qS digits) (hk:qi kind):
    qi (fun w=>Vt (extra w) (digits w) (kind w)):=
  zJ (yr (fun i w=>if (Vf (gg (extra w) i) (g (digits w) i)).length=kind w then 1 else 0)
    (vr he) (z5 (vr (KE (vw (zK he) qs) (qO (zm hd) qs))) (qz hk) (qb 1) (qb 0)))
def Wm (P:Q2):Q1:=(zg P.length).flatMap fun i=>gg P i
lemma XH {P:Q0→Q2} (hP:LLR P):qS (fun w=>Wm (P w)):=
  qcv (fun i w=>gg (P w) i) (vr hP) (vw (zK hP) qs)
def VH (n:Nat) (P:Q2):Q1:=
  (zg n).map fun u=>if Vo (Wm P) u=1 then 0 else 1
lemma XO {n:Q0→Nat} {P:Q0→Q2} (hn:qi n) (hP:LLR P):
    qS (fun w=>VH (n w) (P w)):=
  yr (fun u w=>if Vo (Wm (P w)) u=1 then 0 else 1) hn
    (z5 (Hg (zm (XH hP)) qs) (qb 1) (qb 0) (qb 1))
lemma Wx (n:Nat) (P:Q2):(VH n P).length=n∧ ∀ b∈VH n P,b≤1:=by
  constructor
  · simp [VH]
  · intro b hb
    obtain ⟨i,_,rfl⟩:=zX.mp hb
    split_ifs<;>omega
def QG (P:Q2) (u:Nat):Nat:=
  ((zg P.length).map fun i=>Vo (gg P i) u).sum
lemma Xu {P:Q0→Q2} {u:Q0→Nat} (hP:LLR P) (hu:qi u):
    qi (fun w=>QG (P w) (u w)):=
  zJ (yr (fun i w=>Vo (gg (P w) i) (u w)) (vr hP)
    (Hg (vw (zK hP) qs) (qz hu)))
def Hh (n:Nat) (P:Q2):Nat:=
  ((zg n).map fun u=>if 1<QG P u then 1 else 0).sum
lemma LR {n:Q0→Nat} {P:Q0→Q2} (hn:qi n) (hP:LLR P):
    qi (fun w=>Hh (n w) (P w)):=
  zJ (yr (fun u w=>if 1<QG (P w) u then 1 else 0) hn
    (kz (qb 1) (Xu (zK hP) qs) (qb 1) (qb 0)))
def Kr (P:Q2) (R:Q1):Nat:=
  ((zg P.length).map fun i=>
    Vo R (g (gg P i) 0)*Vo R (g (gg P i) 1)).sum
lemma Xb {P:Q0→Q2} {R:Q0→Q1} (hP:LLR P) (hR:qS R):
    qi (fun w=>Kr (P w) (R w)):=
  zJ (yr (fun i w=>Vo (R w) (g (gg (P w) i) 0)*Vo (R w) (g (gg (P w) i) 1))
    (vr hP) (let h:=vw (zK hP) qs
      vn (Hg (zm hR) (qO h (qb 0))) (Hg (zm hR) (qO h (qb 1)))))
def VJ (P B:Q2) (um:Q1):Q2:=
  (zg B.length).flatMap fun i=>
    let R:=gg B i
    if Kr P R=0 then [zc um R] else []
lemma Xx {um R:Q0→Q1} (hu:qS um) (hr:qS R):
    qS (fun w=>zc (um w) (R w)):=
  qcv (fun i w=>if g (um w) (g (R w) i)=1 then [g (R w) i] else []) (vg hr)
    (let hi:=qO (zm hr) qs;
      yD (qO (zm hu) hi) (qb 1) (qT hi) (yp []))
lemma LU {P B:Q0→Q2} {um:Q0→Q1} (hP:LLR P) (hB:LLR B) (hu:qS um):
    LLR (fun w=>VJ (P w) (B w) (um w)):=
  jT (fun i w=>if Kr (P w) (gg (B w) i)=0 then [zc (um w) (gg (B w) i)] else [])
    (vr hB) (let hr:=vw (zK hB) qs;
      uI (Xb (zK hP) hr) (qb 0) (uK (Xx (zm hu) hr)) uj)
def VM (t cols:Nat) (acc:Q2):Q2:=
  (zg cols).map fun s=>KB t (gg acc s)
lemma Wp {t cols:Q0→Nat} {acc:Q0→Q2} (ht:qi t) (hc:qi cols) (ha:LLR acc):
    LLR (fun w=>VM (t w) (cols w) (acc w)):=
  qav (fun i w=>KB (t w) (gg (acc w) i)) hc
    (MS (qz ht) (vw (zK ha) qs))
def VX (n t:Nat) (extra B acc:Q2) (digits:Q1):Q2:=
  if Vt extra digits 0=0 then
    let P:=Vx n (HW extra digits)
    if Hh n P=0 then
      let mask:=VH n P
      let R:=VJ P B mask
      let cols:=n/2+1
      if Vt extra digits 2 % 2=0 then Vl n t P.length mask R acc
      else VM t cols (Vl n t P.length mask R (VM t cols acc))
    else acc
  else acc
lemma Xc {n t:Q0→Nat} {extra B acc:Q0→Q2} {digits:Q0→Q1}
    (hn:qi n) (ht:qi t) (he:LLR extra) (hB:LLR B) (ha:LLR acc) (hd:qS digits):
    LLR (fun w=>VX (n w) (t w) (extra w) (B w) (acc w) (digits w)):=by
  have hc:=q9 (uo hn (qb 2)) (qb 1)
  have hp:=WP hn (MR he hd)
  have hm:=XO hn hp
  have hR:=LU hp hB hm
  have hF:=Kt hn ht (vr hp) hm hR ha (fun _ =>Wx _ _)
  have hN:=Kt hn ht (vr hp) hm hR (Wp ht hc ha)
    (fun _ =>Wx _ _)
  have hSign:=uI (qbt (Wk he hd (qb 2)) (qb 2)) (qb 0) hF (Wp ht hc hN)
  exact zk (uI (Wk he hd (qb 0)) (qb 0)
    (uI (LR hn hp) (qb 0) hSign ha) ha)
    (fun w=>by simp only [VX])
end Direct
section Direct
open DC DC.Alg
open DC.Lib.qC DC.Lib.ve
open DC.Lib.j4 DC.Lib.R
def VA (four:Va) (rows:Q2):Q2:=
  (zg rows.length).flatMap fun i=>
    let R:=gg rows i
    if (R.length=4)=(four=UT) then [R] else []
lemma Je {rows:Q0→Q2} (h:LLR rows) (four:Va):LLR (fun w=>VA four (rows w)):=by
  apply jT (fun i w=>let R:=gg (rows w) i;if (R.length=4)=(four=UT) then [R] else []) (vr h)
  have hr:=vw (zK h) qs
  cases four
  · exact zk (uI (vg hr) (qb 4) uj (uK hr)) (fun w=>by dsimp only;split_ifs<;>simp_all)
  · exact zk (uI (vg hr) (qb 4) (uK hr) uj) (fun w=>by dsimp only;split_ifs<;>simp_all)
def Vv (selected:Va) (rows:Q2) (chosen:Q1):Q2:=
  (zg rows.length).flatMap fun i=>
    if (Vo chosen i=1)=(selected=UT) then [gg rows i] else []
lemma Jc {rows:Q0→Q2} {chosen:Q0→Q1} (h:LLR rows) (hc:qS chosen)
    (selected:Va):LLR (fun w=>Vv selected (rows w) (chosen w)):=by
  apply jT (fun i w=>if (Vo (chosen w) i=1)=(selected=UT) then [gg (rows w) i] else []) (vr h)
  have hr:=vw (zK h) qs
  have hi:=Hg (zm hc) qs
  cases selected
  · exact zk (uI hi (qb 1) uj (uK hr)) (fun w=>by dsimp only;split_ifs<;>simp_all)
  · exact zk (uI hi (qb 1) (uK hr) uj) (fun w=>by dsimp only;split_ifs<;>simp_all)
def MN {a b:Q0→Q2} (ha:LLR a) (hb:LLR b):LLR (fun w=>a w++b w):=by
  exact zk (y9 ha hb) (fun w=>by simp [zR,ZD])
def Vw (n t b:Nat) (four small graph stack:Q2):Q0:=
  qv (zn [1,n,t,b]) (qv (zR four) (qv (zR small) (qv (zR graph) (zR stack))))
def HG (n t:Nat) (extra base acc:Q2) (digitState:Q0):Q0:=
  qv (zn [2,n,t]) (qv (zR extra) (qv (zR base) (qv (zR acc) digitState)))
def Wv {n t b:Q0→Nat} {four small graph stack:Q0→Q2}
    (hn:qi n) (ht:qi t) (hb:qi b) (hf:LLR four) (hs:LLR small)
    (hg:LLR graph) (hk:LLR stack):Lib.qF (fun w=>Vw (n w) (t w) (b w) (four w) (small w) (graph w) (stack w)):=
  qy (zI (qT (qb 1)) (zI (qT hn) (zI (qT ht) (qT hb)))) (qy hf (qy hs (qy hg hk)))
def QI {n t:Q0→Nat} {extra base acc:Q0→Q2} {idx:Q0→Q0}
    (hn:qi n) (ht:qi t) (he:LLR extra) (hb:LLR base) (ha:LLR acc) (hi:Lib.qF idx):
    Lib.qF (fun w=>HG (n w) (t w) (extra w) (base w) (acc w) (idx w)):=
  qy (zI (qT (qb 2)) (zI (qT hn) (qT ht))) (qy he (qy hb (qy ha hi)))
def VU (x:Q0):Q0:=
  let parsed:=Vd.Hf x
  if parsed.length=0 then [] else
    let n:=Vp x
    let t:=1+n*wBit x
    let R:=Vx n parsed.tail
    let small:=VA UU R
    Vw n t 0 (VA UT R) small (VF n small) [[]]
lemma initialRound_poly:Lib.qF VU:=by
  have hP:=Vd.MW
  have LJ:LLR (fun w=>(Vd.Hf w).tail):=
    zk (qG (j6 hP) (wq uv _ (UU,UU))) (fun w=>qeA _)
  have hR:=WP kM LJ
  have hS:=Je hR UU
  have h:=Wv kM (q9 (qb 1) (vn kM we)) (qb 0) (Je hR UT) hS
    (Lo kM hS) (yp (zR [[]]))
  exact zk (yQ (vr hP) (qb 0) (yp []) h) (fun w=>by simp only [VU])
def VK (w:Q0):Q0:=
  let hdr:=vK (Q9 w).1
  let n:=g hdr 1
  let t:=g hdr 2
  let tail:=(Q9 w).2
  let first:=ko (Q9 tail).1
  let tail:=(Q9 tail).2
  let second:=ko (Q9 tail).1
  let tail:=(Q9 tail).2
  let third:=ko (Q9 tail).1
  let rest:=(Q9 tail).2
  if g hdr 0=1 then
    let b:=g hdr 3
    let cr:=Vh b third (ko rest)
    if cr.1=0 then UT::Vw n t b first second third cr.2
    else if cr.1=1 then
      let chosen:=gg cr.2 0
      let D:=Vv UT second chosen
      let base:=Vv UU second chosen
      UT::HG n t (first++D) base (yM n t)
        (Vg.encode (Vg.Qf first.length D.length))
    else UT::Vw n t (b+1) first second third [[]]
  else if g hdr 0=2 then
    let idx:=Vg.decode rest
    if idx.1=0 then
      let acc:=VX n t first second third (idx.2.1++idx.2.2)
      UT::HG n t first second acc (Vg.LY rest)
    else UU::((zg (n/2+1)).flatMap fun s=>gg third s).map (fun a=>decide (a≠0))
  else [UU]
set_option maxHeartbeats 750000 in
lemma roundStep_poly:Lib.qF VK:=by
  have hh:=vv zz
  have hc:=qO hh (qb 0)
  have hn:=qO hh (qb 1)
  have ht:=qO hh (qb 2)
  have hb:=qO hh (qb 3)
  have h1:=kZ (qZ zA)
  have h2:=kZ (qZ (qo zA))
  have h3:=kZ (qZ (qo (qo zA)))
  have hr:=qo (qo (qo zA))
  have hcr:=MO hb h3 (kZ hr)
  have hcs:qi (fun w=>(Vh (g (vK (Q9 w).1) 3)
      (ko (Q9 (Q9 (Q9 (Q9 w).2).2).2).1) (ko (Q9 (Q9 (Q9 (Q9 w).2).2).2).2)).1):=
    zk (yY (qZ hcr)) (fun w=>by simp only [qk,za])
  have hcrs:LLR (fun w=>(Vh (g (vK (Q9 w).1) 3)
      (ko (Q9 (Q9 (Q9 (Q9 w).2).2).2).1) (ko (Q9 (Q9 (Q9 (Q9 w).2).2).2).2)).2):=
    zk (kZ (qo hcr)) (fun w=>by simp only [qk,yl])
  have hchosen:=vw hcrs (qb 0)
  have hd:=Jc h2 hchosen UT
  have Xk:=Jc h2 hchosen UU
  have Qz:=q9 (uo hn (qb 2)) (qb 1)
  have hinit:=qav (fun _ s=>qA (g (vK (Q9 s).1) 2) 0) Qz (ym (qz ht) (qb 0))
  have hfound:=yB UT (QI hn ht (MN h1 hd) Xk hinit
    (Vg.Gl (vr h1) (vr hd)))
  have hretry:=yB UT (Wv hn ht (q9 hb (qb 1)) h1 h2 h3 (yp (zR [[]])))
  have hcont:=yB UT (Wv hn ht hb h1 h2 h3 hcrs)
  have Jy:=yQ hcs (qb 0) hcont (yQ hcs (qb 1) hfound hretry)
  have Xl:=yY (qZ hr)
  have hhi:=vv (qZ (qo hr))
  have hlo:=vv (qo (qo hr))
  have heval:=yB UT (QI hn ht h1 h2 (Xc hn ht h1 h2 h3 (zI hhi hlo))
    (qG hr Vg.XS))
  have hout:=yB UU (qcb (qbA Qz h3))
  exact zk (yQ hc (qb 1) Jy (yQ hc (qb 2) (yQ Xl (qb 0) heval hout) (yp [UU])))
    (fun w=>by dsimp only [VK,Vg.decode,g];split_ifs<;>rfl)
end Direct
section Direct
open DC DC.Alg DC.ki
def Ki (P edge:Q1):Prop:=g edge 0∈P∨g edge 1∈P
def HR (P:Q1) (G:Q2):Prop:= ∀ e∈G,Ki P e
lemma Ho {P:Q1} {G:Q2} (hG: ∀ e∈G,e.length=2):
    (Vr P G=G.length∧HR P G)∨
    (Vr P G<G.length∧ ¬ Ki P (gg G (Vr P G))):=by
  let M:=(zg G.length).map (fun i=>Kc P (gg G i))
  have hlen:M.length=G.length:=by simp [M]
  have hget (i:Nat) (hi:i<G.length):gg M i=Kc P (gg G i):=yK _ _ _ hi
  have hmark (e:Q1) (he:e∈G):(Kc P e).length=2↔ ¬ Ki P e:=by
    have hr: ∀ a,Vo P a=0↔a ∉ P:=by
      intro a
      by_cases ha:a∈P
      · simp [ha,Vu.mpr ha]
      · have h1:Vo P a≠1:=fun h=>ha (Vu.mp h)
        have hb:Vo P a=0:=by unfold Vo at*;split_ifs at h1 ⊢ <;>first | rfl | contradiction
        simp [ha,hb]
    have hz:Vo P (g e 0)+Vo P (g e 1)=0↔ ¬ Ki P e:=by
      simp only [ZR,hr,Ki,not_or]
    unfold Kc
    by_cases h:Vo P (g e 0)+Vo P (g e 1)=0
    · rw [if_pos h,hG e he]
      exact iff_of_true rfl (hz.mp h)
    · rw [if_neg h]
      exact iff_of_false (by decide) (fun ht=>h (hz.mpr ht))
  change (vl M=G.length∧HR P G)∨(vl M<G.length∧ _)
  rcases uz M with ⟨hi,hm⟩ | ⟨hi,hm,_⟩
  · left
    refine ⟨hi.trans hlen,?_⟩
    intro e he
    rcases vI.mp he with ⟨i,hi',rfl⟩
    have hge:gg G i=G[i]:=by simp [gg,qf,hi']
    have hiM:i<M.length:=by omega
    have hm' :gg M i∈M:=by simpa [gg,qf,hiM] using qn hiM
    have hneg:=hm _ hm'
    rw [hget i hi',hge] at hneg
    exact Classical.not_not.mp (fun hh=>hneg ((hmark _ he).mpr hh))
  · right
    have hi' :vl M<G.length:=by omega
    have hge:gg G (vl M)=G[vl M]:=by simp [gg,qf,hi']
    have hG' :gg G (vl M)∈G:=hge ▸ qn hi'
    exact ⟨hi',(hmark _ hG').mp ((hget _ hi').symm ▸ hm)⟩
def HT:Q2→Prop
  | []=>True
  | P::stack=>stack.length≤P.length∧HT stack
lemma Mr {P:Q1} {tail:Q2} (h:HT (P::tail)) (u v:Nat):
    HT ((u::P)::(v::P)::tail):=by
  rcases h with ⟨hl,LJ⟩
  exact ⟨by simpa using hl,by simp only [Zf];omega,LJ⟩
lemma Ms {B:Nat} {stack:Q2} (h:HT stack) (hB: ∀ P∈stack,P.length≤B):
    stack.length≤B+1:=by
  cases stack with
  | nil=>simp
  | cons P tail=>
    have hP:=hB P (by simp)
    have LJ:=h.1
    simp only [Zf]
    omega
def QD (limit:Nat) (P:Q1):Nat:=2^(limit+1-P.length) - 1
def HQ (limit:Nat) (stack:Q2):Nat:=(stack.map (QD limit)).sum
lemma Gp {limit:Nat} {P:Q1} (h:P.length≤limit):0<QD limit P:=by
  have hp:=Yk (n:=2) (by decide) (show 1≤limit+1-P.length by omega)
  simp only [QD,pow_one] at*
  omega
lemma Xz {limit:Nat} {P:Q1} {tail:Q2} (h:P.length<limit) (u v:Nat):
    HQ limit (P::tail)=HQ limit ((u::P)::(v::P)::tail)+1:=by
  have he:limit+1-P.length=(limit-P.length)+1:=by omega
  have hp:1≤2^(limit-P.length):=Nat.one_le_two_pow
  simp only [HQ,QD,Zv,Zo,Zf,he,pow_succ,
    show limit+1-(P.length+1)=limit-P.length by omega]
  omega
lemma JZ {limit:Nat} {G stack:Q2}
    (hs:HT stack) (hb: ∀ P∈stack,P.length≤limit)
    {stack' :Q2} (h:Vh limit G stack=(0,stack')):
    HT stack' ∧(∀ P∈stack',P.length≤limit)∧HQ limit stack' <HQ limit stack:=by
  cases stack with
  | nil=>simp [Vh] at h
  | cons P tail=>
    have hp:=hb P (by simp)
    have ht: ∀ Q∈tail,Q.length≤limit:=fun Q hQ=>hb Q (by simp [hQ])
    simp only [Vh,Zf,Uu,↓reduceIte,gg,Uq,
      ZN] at h
    split_ifs at h with hc hd
    · cases h
    · obtain rfl:stack' =(g (gg G (Vr P G)) 0::P)::
          (g (gg G (Vr P G)) 1::P)::tail:=by simpa using h.symm
      refine ⟨Mr hs _ _,?_,?_⟩
      · intro Q hQ
        rcases Zk.mp hQ with rfl | hQ
        · simp only [Zf];omega
        rcases Zk.mp hQ with rfl | hQ
        · simp only [Zf];omega
        exact ht Q hQ
      · have he:=Xz (tail:=tail) hd
          (g (gg G (Vr P G)) 0) (g (gg G (Vr P G)) 1)
        omega
    · have heq:stack' =tail:=by simpa using h.symm
      subst stack'
      refine ⟨hs.2,ht,?_⟩
      have hh:=Gp hp
      change HQ limit tail<QD limit P+HQ limit tail
      omega
end Direct
section Direct
open DC DC.Alg DC.ki
def HX (G:Q2) (C:UW Nat):Prop:= ∀ e∈G,g e 0∈C∨g e 1∈C
def HM (limit:Nat) (G:Q2) (P:Q1):Prop:=
  ∃ C:UW Nat,P.toFinset ⊆ C∧C.card≤limit∧HX G C
def Hi (limit:Nat) (G stack:Q2):Prop:= ∃ P∈stack,HM limit G P
lemma Kv {G:Q2} {P:Q1}:HX G P.toFinset↔HR P G:=by
  simp only [HX,HR,Ki,yk]
lemma Jm {limit:Nat} {G:Q2} {P edge:Q1} (he:edge∈G):
    HM limit G P↔
      HM limit G (g edge 0::P)∨HM limit G (g edge 1::P):=by
  constructor
  · rintro ⟨C,hP,hC,hcov⟩
    rcases hcov edge he with h0 | h1
    · exact zw ⟨C,by simpa using (Finset.insert_subset_iff.mpr ⟨h0,hP⟩),hC,hcov⟩
    · exact zs ⟨C,by simpa using (Finset.insert_subset_iff.mpr ⟨h1,hP⟩),hC,hcov⟩
  · rintro (⟨C,hP,hC,hc⟩ | ⟨C,hP,hC,hc⟩)
    all_goals exact ⟨C,fun x hx=>hP (by simp [hx]),hC,hc⟩
lemma JX {limit:Nat} {G:Q2} {P:Q1} (hn:P.Nodup) (hfull:limit≤P.length)
    {e:Q1} (he:e∈G) (hu: ¬ Ki P e): ¬ HM limit G P:=by
  rintro ⟨C,hP,hC,hcov⟩
  have hp:P.toFinset.card=P.length:=YC hn
  have heq:P.toFinset=C:=YK hP (by omega)
  rw [← heq] at hcov
  exact hu (Kv.mp hcov e he)
lemma Qy {limit:Nat} {G stack next:Q2}
    (hg: ∀ e∈G,e.length=2) (hn: ∀ P∈stack,P.Nodup)
    (run:Vh limit G stack=(0,next)):
    Hi limit G next↔Hi limit G stack:=by
  cases stack with
  | nil=>simp [Vh] at run
  | cons P tail=>
    rcases Ho (P:=P) hg with ⟨hidx,_⟩ | ⟨hidx,hu⟩
    · simpa [Vh,hidx,gg] using run
    · let edge:=gg G (Vr P G)
      have HS:edge∈G:=by
        change gg G (Vr P G)∈G
        simpa [gg,qf,Zb hidx] using qn hidx
      have hix:Vr P G≠G.length:=Yq hidx
      by_cases hh:P.length<limit
      · have JA:next=(g edge 0::P)::(g edge 1::P)::tail:=by
          simpa [Vh,edge,gg,hix,hh] using run.symm
        rw [JA]
        simp only [Hi,Zk,exists_eq_or_imp]
        rw [Jm (P:=P) (limit:=limit) HS]
        exact or_assoc.symm
      · have JA:next=tail:=by simpa [Vh,gg,hix,hh] using run.symm
        rw [JA]
        have hac:=JX (hn P (by simp)) (YG hh) HS hu
        simp [Hi,hac]
lemma WW {limit:Nat} {G stack next:Q2}
    (hg: ∀ e∈G,e.length=2) (hn: ∀ P∈stack,P.Nodup)
    (run:Vh limit G stack=(0,next)): ∀ P∈next,P.Nodup:=by
  cases stack with
  | nil=>simp [Vh] at run
  | cons P tail=>
    rcases Ho (P:=P) hg with ⟨hidx,_⟩ | ⟨hidx,hu⟩
    · simp [Vh,hidx,gg] at run
    · let edge:=gg G (Vr P G)
      have hix:Vr P G≠G.length:=Yq hidx
      by_cases hh:P.length<limit
      · have JA:next=(g edge 0::P)::(g edge 1::P)::tail:=by
          simpa [Vh,edge,gg,hix,hh] using run.symm
        rw [JA]
        have hnP:=hn P (by simp)
        have h0:g edge 0 ∉ P:=fun h=>hu (zw h)
        have h1:g edge 1 ∉ P:=fun h=>hu (zs h)
        intro Q hQ
        rcases Zk.mp hQ with rfl | hQ
        · exact List.nodup_cons.mpr ⟨h0,hnP⟩
        rcases Zk.mp hQ with rfl | hQ
        · exact List.nodup_cons.mpr ⟨h1,hnP⟩
        exact hn Q (by simp [hQ])
      · have JA:next=tail:=by simpa [Vh,gg,hix,hh] using run.symm
        intro Q hQ
        exact hn Q (by simp [JA ▸ hQ])
lemma LH {limit:Nat} {G stack found:Q2}
    (hg: ∀ e∈G,e.length=2) (hb: ∀ P∈stack,P.length≤limit)
    (run:Vh limit G stack=(1,found)):
    ∃ P∈stack,found= [P]∧P.length≤limit∧HR P G:=by
  cases stack with
  | nil=>simp [Vh] at run
  | cons P tail=>
    rcases Ho (P:=P) hg with ⟨hidx,hc⟩ | ⟨hidx,_⟩
    · refine ⟨P,by simp,?_,hb P (by simp),hc⟩
      simpa [Vh,hidx,gg] using run.symm
    · have hix:Vr P G≠G.length:=Yq hidx
      simp [Vh,gg,hix] at run
      split_ifs at run<;>cases run
end Direct
section Direct
open DC DC.ki
open DE
private theorem Lu {α β:Type} (e:α ↪ β) (S:UW α):
    (S.map e).powerset=S.powerset.map (ys e).toEmbedding:=by
  classical
  apply Zi
  intro T
  simp only [ZM,ZF]
  constructor
  · intro ht
    let R:=S.filter (fun x=>e x∈T)
    refine ⟨R,Finset.filter_subset _ _,?_⟩
    change R.map e=T
    apply Zi
    intro a
    constructor
    · intro ha
      obtain ⟨b,hb,rfl⟩:=ZF.mp ha
      exact (zp.mp hb).2
    · intro ha
      obtain ⟨b,hb,rfl⟩:=ZF.mp (ht ha)
      exact ZF.mpr ⟨b,zp.mpr ⟨hb,ha⟩,rfl⟩
  · rintro ⟨R,hRS,rfl⟩
    exact Finset.map_subset_map.mpr hRS
lemma Lx {k n:Nat} (e:Vb k ↪ Vb n) (S:UW (Vb k)):
    VC (S.map e)=(VC S).map (ys (ys e).toEmbedding).toEmbedding:=by
  classical
  let f:=(ys e).toEmbedding
  have hf: ∀ R,f R=R.map e:=fun _ =>rfl
  unfold VC
  rw [← UN,← UN,Finset.powersetCard_map,
    Lu,Finset.filter_map]
  congr 1
  apply Finset.filter_congr
  intro P _
  change ((P.map f).Nonempty∧Dj (P.map f))↔(P.Nonempty∧Dj P)
  have hd:Dj (P.map f)↔Dj P:=by
    unfold Dj
    constructor
    · intro h p hp q hq hpq
      have hneq:f p≠f q:=f.injective.ne hpq
      have hp' :f p∈P.map f:=ZF.mpr ⟨p,hp,rfl⟩
      have hq' :f q∈P.map f:=ZF.mpr ⟨q,hq,rfl⟩
      exact (Finset.disjoint_map e).mp (h _ hp' _ hq' hneq)
    · intro h p hp q hq hpq
      obtain ⟨rp,hrp,rfl⟩:=ZF.mp hp
      obtain ⟨rq,hrq,rfl⟩:=ZF.mp hq
      exact (Finset.disjoint_map e).mpr (h _ hrp _ hrq (fun he=>hpq (congrArg f he)))
  simp [hd]
end Direct
end B
section C
namespace DC.Lib.qC.qdG
open Turing PEqualNP.Library DC.Lib.qC
lemma runLinear
 (init step:Q0→Q0)
 (hinit:Lib.qF init) (Kl:Lib.qF step)
 (PL:Q5):
 ∃ (M:Turing.TM2ComputableAux Va Va) (C:ℕ),(∀ i,Finite (M.tm.Γ i))∧
   ∀ (x out:Q0) (k:ℕ) (st:ℕ→Q0),st 0=init x→(∀ j<k,step (st j)=UT::st (j+1))→step (st k)=UU::out→(∀ j≤k,(st j).length≤PL.eval x.length)→ out.length≤PL.eval x.length→
     Nonempty (Turing.TM2OutputsInTime M.tm (x.map M.inputAlphabet.invFun) (J (out.map M.outputAlphabet.invFun))
      ((k+1)*(x.length+2)^C)):=by
 classical
 obtain ⟨c1⟩:=hinit;obtain ⟨c2⟩:=Kl;let e₀:Va→c2.tm.Γ c2.tm.k₀:=c2.inputAlphabet.invFun;let e₁:c2.tm.Γ c2.tm.k₁→Va:=c2.outputAlphabet;let Mw:FinTM2:=u2 c2.tm e₀ e₁;let φ:c1.tm.Γ c1.tm.k₁→Mw.Γ Mw.k₀:=fun s=>c1.outputAlphabet s
 let d:UZ (Mw.Γ Mw.k₀):=J UT;let Mc:FinTM2:=comp c1.tm Mw φ d
 let Maux:Turing.TM2ComputableAux Va Va:={     tm:=Mc,inputAlphabet:=c1.inputAlphabet,outputAlphabet:=Zc Va}
 let Q:Q5:=c1.time+c2.time.comp PL+Polynomial.C 6*PL+Polynomial.C 10
 obtain ⟨D,hD⟩:=j2 Q;obtain ⟨M,ha,h3⟩:=Lib.qb9.qaL Maux;refine ⟨M,D,ha,fun x out k st h5 hst h7 hL h9=>?_⟩
 apply h3 x out ((k+1)*(x.length+2)^D)
 have h6:∀ z:Q0,∃ (s:ℕ) (m:UV (c2.tm.Γ c2.tm.k₁)),
  s≤c2.time.eval z.length∧
  (flip bind (zd c2.tm.m))^[s] (J (initList c2.tm (z.map e₀)))=
    J (haltList c2.tm m)∧m.map e₁=step z:=by
  intro z;refine ⟨(c2.outputsFun z).steps,(step z).map c2.outputAlphabet.invFun,(c2.outputsFun z).steps_le_m,(c2.outputsFun z).evals_in_steps,?_⟩
  rw [Zl]
  conv_rhs=>rw [← yy (step z)]
  exact Zm fun y _=>c2.outputAlphabet.right_inv y
 obtain ⟨n2,hn2,h2⟩:=qa0 e₀ e₁ step c2.time h6 k st out
  (PL.eval x.length) hst h7 hL h9
 have r1:=c1.outputsFun x
 have hφ:((init x).map c1.outputAlphabet.invFun).map φ=st 0:=by
  rw [h5,Zl]
  conv_rhs=>rw [← yy (init x)]
  exact Zm fun y _=>c1.outputAlphabet.right_inv y
 rw [← hφ] at h2
 obtain ⟨nt,hnt,-,ht⟩:=qa7 φ d (fun h=>by simp [d] at h)
  (x.map c1.inputAlphabet.invFun) ((init x).map c1.outputAlphabet.invFun) out
  r1.steps n2 r1.evals_in_steps h2
 have hlen1:((init x).map c1.outputAlphabet.invFun).length≤PL.eval x.length:=by rw [zM,← h5];exact hL 0 (Zs _)
 have h4:nt≤(k+1)*(x.length+2)^D:=by
  have hQ:Q.eval x.length=c1.time.eval x.length+c2.time.eval (PL.eval x.length)+
   6*PL.eval x.length+10:=by
   simp [Q,zO,z9,Uf]
  have hr1:r1.steps≤c1.time.eval x.length:=r1.steps_le_m
  have h8:nt≤(k+1)*Q.eval x.length:=by
   have h1:r1.steps+(2*((init x).map c1.outputAlphabet.invFun).length+2)+
    (2*PL.eval x.length+2)≤(k+1)*(c1.time.eval x.length+4*PL.eval x.length+7):=by
    have hle:r1.steps+(2*((init x).map c1.outputAlphabet.invFun).length+2)+
     (2*PL.eval x.length+2)≤c1.time.eval x.length+4*PL.eval x.length+7:=by omega
    exact hle.trans (UP _ (Nat.succ_pos k))
   have h2':(k+1)*(c2.time.eval (PL.eval x.length)+2*PL.eval x.length+3)+
    (k+1)*(c1.time.eval x.length+4*PL.eval x.length+7)=
    (k+1)*Q.eval x.length:=by
    rw [hQ,← Nat.mul_add];congr 1;omega
   omega
  exact h8.trans (ZA _ (hD x.length))
 have h0:out.map Maux.outputAlphabet.invFun=out:=yy out;refine ⟨{          steps:=nt,evals_in_steps:=?_,steps_le_m:=h4}⟩
 change (flip Option.bind (zd Mc.m))^[nt]
  (J (initList Mc (x.map c1.inputAlphabet.invFun)))=
  J (haltList Mc (out.map Maux.outputAlphabet.invFun))
 rw [h0];exact ht
end DC.Lib.qC.qdG
section Direct
open DC DC.Alg DC.ki
lemma Ww {R:Q1} {a:Nat}:Vo R a=0↔a ∉ R:=by
  by_cases ha:a∈R
  · rw [Vu.mpr ha]
    exact iff_of_false (by decide) (fun h=>h ha)
  · have hn:Vo R a≠1:=fun h=>ha (Vu.mp h)
    have hz:Vo R a=0:=by
      unfold Vo at hn ⊢
      split_ifs at hn ⊢ <;>first | rfl | contradiction
    exact iff_of_true hz ha
lemma WA (n:Nat) (R S:Q1):Wf n R S=(qx n R ∩ qx n S).card:=by
  let good:=fun a:Nat=>decide (a∈R∧a∈S)
  have hsum (l:Q1):((l.map (fun a=>Vo R a*Vo S a)).sum)=(l.filter good).length:=by
    induction l with
    | nil=>rfl
    | cons a l ih=>
      by_cases hr:a∈R<;>by_cases hs:a∈S
      · simp [good,hr,hs,Vu.mpr hr,Vu.mpr hs,ih,YH]
      · simp [good,hr,hs,Ww.mpr hs,ih]
      · simp [good,hr,hs,Ww.mpr hr,ih]
      · simp [good,hr,hs,Ww.mpr hr,ih]
  let L:=(zg n).filter good
  have hL:qx n L=qx n R ∩ qx n S:=by
    apply Zi
    intro u
    simp [L,zB,good,u.isLt]
  change ((zg n).map _).sum= _
  rw [hsum,← hL]
  exact (zF (List.Nodup.filter _ List.nodup_range) (fun a ha=>zE.mp (Ux ha))).symm
lemma QH {n:Nat} {R S:Q1}
    (hr:R.Nodup) (hs:S.Nodup) (hR: ∀ a∈R,a<n) (hS: ∀ a∈S,a<n):
    Hr n R S=1↔qx n R=qx n S:=by
  have hrl:=zF hr hR
  have hsl:=zF hs hS
  unfold Hr
  rw [← hrl,← hsl,WA]
  constructor
  · intro h
    split_ifs at h with hl hi
    · have he:=YK (UB:qx n R ∩ qx n S ⊆ qx n R) hi.ge
      have hs' :qx n R ⊆ qx n S:=he ▸ UL
      exact YK hs' hl.ge
  · intro h
    simp [h]
private def Xr (n:Nat) (L:Q2):Prop:=
  ∀ row∈L,row.Pairwise (· < ·)∧ ∀ a∈row,a<n
private def kept (n:Nat) (L:Q2):Q1:=
  (zg L.length).filter fun i=>decide (((zg i).map fun j=>Hr n (gg L i) (gg L j)).sum=0)
private lemma Gg (n:Nat) (L:Q2):VZ n L=(kept n L).map (gg L):=by
  unfold VZ kept
  generalize zg L.length=xs
  induction xs with
  | nil=>rfl
  | cons i xs ih=>
    by_cases hi:((zg i).map fun j=>Hr n (gg L i) (gg L j)).sum=0
    · simp only [Zx,Yr,hi,↓reduceIte,decide_true,Zv,
        YU,ih]
    · simp only [Zx,Yr,hi,↓reduceIte,decide_false,Ut,
        Yw,ih]
private lemma Mm {n:Nat} {L:Q2} (hL:Xr n L) (i:Nat):
    i∈kept n L↔i<L.length∧ ∀ j< i,qx n (gg L i)≠qx n (gg L j):=by
  have hs: ∀ A:UV Nat,A.sum=0↔ ∀ x∈A,x=0:=by
    intro A;induction A with
    | nil=>simp
    | cons a A ih=>simp [ZR,ih]
  have hmem {r:Nat} (hr:r<L.length):gg L r∈L:=by
    simpa [gg,qf,Zb hr] using qn hr
  simp only [kept,ZS,zE,decide_eq_true_eq,and_congr_right_iff]
  intro hi
  have hrow:=hL _ (hmem hi)
  rw [hs]
  constructor
  · intro h j hj he
    have hjr:=hL _ (hmem (hj.trans hi))
    have hf:=(QH (qK hrow.1) (qK hjr.1) hrow.2 hjr.2).mpr he
    have hv:=h _ (zX.mpr ⟨j,zE.mpr hj,rfl⟩)
    omega
  · intro h a ha
    obtain ⟨j,hj,rfl⟩:=zX.mp ha
    have hj' :=zE.mp hj
    have hjr:=hL _ (hmem (hj'.trans hi))
    have hv:=(QH (qK hrow.1) (qK hjr.1) hrow.2 hjr.2).not.mpr (h j hj')
    unfold Hr at hv ⊢
    split_ifs at hv ⊢ <;>first | rfl | contradiction
lemma Ju {n:Nat} {L:Q2}
    (hL: ∀ row∈L,row.Pairwise (· < ·)∧ ∀ a∈row,a<n):
    qR n (VZ n L)=qR n L∧
    ((VZ n L).map (qx n)).Nodup∧
    ∀ row∈VZ n L,row∈L:=by
  classical
  rw [Gg]
  have hinj: ∀ i∈kept n L,i<L.length:=fun i hi=>((Mm hL i).mp hi).1
  have hmem {i:Nat} (hi:i<L.length):gg L i∈L:=by
    simpa [gg,qf,Zb hi] using qn hi
  have hkept:(kept n L).Pairwise (· < ·):=List.pairwise_lt_range.sublist (yn ..)
  refine ⟨?_,?_,?_⟩
  · apply Zi
    intro S
    constructor
    · intro h
      obtain ⟨row,hr,rfl⟩:=zj.mp h
      obtain ⟨i,hi,rfl⟩:=zX.mp hr
      exact zj.mpr ⟨_,hmem (hinj i hi),rfl⟩
    · intro h
      obtain ⟨row,hr,he⟩:=zj.mp h
      obtain ⟨i,hi,hgi⟩:=vI.mp hr
      have hex: ∃ j,j<L.length∧qx n (gg L j)=S:=by
        refine ⟨i,hi,?_⟩
        rw [← he,← hgi]
        simp [gg,qf,hi]
      let j:=Nat.find hex
      have hj:=Nat.find_spec hex
      have hkeep:j∈kept n L:=(Mm hL j).mpr ⟨hj.1,fun k hk hq=>
        Nat.find_min hex hk ⟨hk.trans hj.1,hq.symm.trans hj.2⟩⟩
      exact zj.mpr ⟨_,zX.mpr ⟨j,hkeep,rfl⟩,hj.2⟩
  · rw [Zl,UK]
    intro i j he
    apply Fin.ext
    have hi' :i.val<(kept n L).length:=by simpa using i.isLt
    have hj' :j.val<(kept n L).length:=by simpa using j.isLt
    have hq:qx n (gg L (kept n L)[i.val])=qx n (gg L (kept n L)[j.val]):=by simpa using he
    have HY {a b:Nat} (ha:a<(kept n L).length) (hb:b<(kept n L).length) (hab:a<b):
        qx n (gg L (kept n L)[b])≠qx n (gg L (kept n L)[a]):=
      ((Mm hL _).mp (qn hb)).2 _ (List.pairwise_iff_getElem.mp hkept a b ha hb hab)
    rcases lt_trichotomy i.val j.val with h | h | h
    · exact (HY hi' hj' h hq.symm).elim
    · exact h
    · exact (HY hj' hi' h hq).elim
  · intro row h
    obtain ⟨i,hi,rfl⟩:=zX.mp h
    exact hmem (hinj i hi)
end Direct
section Direct
open DC DC.Alg DC.ki
structure VO (limit:Nat) (stack:Q2):Prop where
  shape:HT stack
  depth: ∀ P∈stack,P.length≤limit
  nodup: ∀ P∈stack,P.Nodup
def VS (limit:Nat) (G stack:Q2) (r:Nat):Q2:=
  (fun S=>(Vh limit G S).2)^[r] stack
private lemma Wg (limit:Nat) (G stack:Q2) (r:Nat):
    VS limit G stack (r+1)=VS limit G (Vh limit G stack).2 r:=by
  exact YN _ _ _
private lemma QN {limit:Nat} {G stack:Q2}
    (hG: ∀ e∈G,e.length=2) (hi:VO limit stack)
    (h:(Vh limit G stack).1≠0):
    ((Vh limit G stack).1=1∧
      HR (gg (Vh limit G stack).2 0) G∧
      (gg (Vh limit G stack).2 0).length≤limit)∨
    ((Vh limit G stack).1=2∧ ¬ Hi limit G stack):=by
  cases stack with
  | nil=>exact zs ⟨rfl,by simp [Hi]⟩
  | cons P tail=>
    rcases Ho (P:=P) hG with ⟨heq,hcov⟩ | ⟨hlt,_⟩
    · left
      rw [show Vh limit G (P::tail)=(1,[P]) by simp [Vh,gg,heq]]
      exact ⟨rfl,hcov,hi.depth P (by simp)⟩
    · have heq:=Yq hlt
      exfalso
      apply h
      simp only [Vh,gg,Zf,Uu,↓reduceIte,
        Uq,heq]
      split_ifs<;>rfl
theorem Gf {limit:Nat} {G stack:Q2}
    (hG: ∀ e∈G,e.length=2) (hi:VO limit stack):
    ∃ r≤HQ limit stack,
      (∀ j≤r,VO limit (VS limit G stack j))∧
      (∀ j<r,(Vh limit G (VS limit G stack j)).1=0)∧
      let fin:=Vh limit G (VS limit G stack r)
      ((fin.1=1∧HR (gg fin.2 0) G∧(gg fin.2 0).length≤limit)∨
        (fin.1=2∧ ¬ Hi limit G stack)):=by
  generalize hm:HQ limit stack=fuel
  induction fuel using Uz generalizing stack with
  | ind fuel ih=>
    by_cases h:(Vh limit G stack).1=0
    · let rest:=(Vh limit G stack).2
      have Kl:Vh limit G stack=(0,rest):=by
        exact Prod.ext h rfl
      obtain ⟨Lr,hdepth,hlt⟩:=JZ hi.shape hi.depth Kl
      have JA:VO limit rest:=⟨Lr,hdepth,WW hG hi.nodup Kl⟩
      obtain ⟨r,hr,hrs,htr,hres⟩:=ih (HQ limit rest) (hm ▸ hlt) JA rfl
      refine ⟨r+1,by omega,?_,?_,?_⟩
      · intro j hj
        cases j with
        | zero=>exact hi
        | succ j=>rw [Wg];exact hrs j (by omega)
      · intro j hj
        cases j with
        | zero=>exact h
        | succ j=>rw [Wg];exact htr j (by omega)
      · dsimp only at hres ⊢
        rw [Wg]
        exact hres.imp id (fun hx=>⟨hx.1,fun hc=>hx.2 ((Qy hG hi.nodup Kl).mpr hc)⟩)
    · refine ⟨0,Zs _,?_,?_,QN hG hi h⟩
      · intro j hj
        have he:j=0:=by omega
        subst j
        exact hi
      · intro j hj
        exact (Nat.not_lt_zero j hj).elim
lemma Lp (B:Nat):VO B [[]]:=by
  constructor
  · simp [HT]
  · intro P hP
    obtain rfl:=Yu.mp hP
    exact Zs _
  · intro P hP
    obtain rfl:=Yu.mp hP
    exact List.nodup_nil
lemma Xe (limit:Nat) (G:Q2):
    Hi limit G [[]]↔ ∃ C:UW Nat,C.card≤limit∧HX G C:=by
  simp [Hi,HM]
end Direct
section Direct
open DC DC.Alg DC.ki
open DC.jC
def Vq (n:Nat):Nat:=n/2+1
def VT (t:Nat) (w:Q1):ZMod (2^t):=qV w
structure Vn (n t:Nat) (a:Q2):Prop where
  count:a.length=Vq n
  word: ∀ i<Vq n,(gg a i).length=t∧ ∀ b∈gg a i,b≤1
lemma QA (n t:Nat):Vn n t (yM n t):=by
  constructor
  · simp [yM,Vq]
  · intro s hs
    rw [yM,yK _ _ _ (show s<n/2+1 from hs)]
    exact ⟨zl _ _,zS _ _⟩
lemma Qs (n t:Nat) {s:Nat} (hs:s<Vq n):
    VT t (gg (yM n t) s)=0:=by
  rw [yM,yK _ _ _ (show s<n/2+1 from hs),VT,vz]
  simp
lemma KP {n t:Nat} {a:Q2} (ha:Vn n t a):
    Vn n t (VM t (Vq n) a):=by
  constructor
  · simp [VM]
  · intro s hs
    rw [VM,yK _ _ _ hs]
    obtain ⟨hl,hb,_⟩:=Jg (ha.word s hs).1 (ha.word s hs).2
    exact ⟨hl,hb⟩
lemma KF {n t:Nat} {a:Q2} (ha:Vn n t a) {s:Nat}
    (hs:s<Vq n):
    VT t (gg (VM t (Vq n) a) s)= - VT t (gg a s):=by
  rw [VM,yK _ _ _ hs]
  obtain ⟨_,_,h⟩:=Jg (ha.word s hs).1 (ha.word s hs).2
  have hm:=congrArg (fun v:Nat=>(v:ZMod (2^t))) h
  simp only [ZMod.natCast_mod,Nat.cast_add,Nat.cast_zero] at hm
  exact eq_neg_of_add_eq_zero_left hm
lemma Qv {n t shift:Nat} {um:Q1} {F acc:Q2}
    (h:acc.length=Vq n):(Vl n t shift um F acc).length=Vq n:=by
  by_cases hh:n<F.length
  · simp [Vl,hh,h]
  by_cases hd:(kD n um F).dead=1
  · simp [Vl,hh,hd,h]
  by_cases hc:yT n (kD n um F).um (kD n um F).F=1<;>
    simp [Vl,Hd,hh,hd,hc,h,Vq]
def Kp (n shift:Nat) (um:Q1) (F:Q2) (s:Nat):Nat:=
  if s<shift then 0 else (q7 (qL n um) (qR n F) (s-shift)).card
lemma KV {n t shift:Nat} {um:Q1} {F acc:Q2}
    (hF:ua n (qL n um) (qR n F) ⟨0,0,um,F⟩) (ha:Vn n t acc):
    Vn n t (Vl n t shift um F acc)∧
    ∀ s<Vq n,VT t (gg (Vl n t shift um F acc) s)=
      VT t (gg acc s)+(Kp n shift um F s:ZMod (2^t)):=by
  have hs' (s:Nat) (hs:s<Vq n):=WM (shift:=shift) hF hs (ha.word s hs).1 (ha.word s hs).2
  refine ⟨⟨Qv ha.count,fun s hs=>⟨(hs' s hs).1,(hs' s hs).2.1⟩⟩,fun s hs=> ?_⟩
  unfold VT Kp
  rw [(hs' s hs).2.2,ZMod.natCast_mod,Nat.cast_add]
def HN (n:Nat) (extra:Q2) (digits:Q1):Q2:=Vx n (HW extra digits)
def HB (n:Nat) (extra:Q2) (digits:Q1):Prop:=
  Vt extra digits 0=0∧Hh n (HN n extra digits)=0
instance (n:Nat) (extra:Q2) (digits:Q1):Decidable (HB n extra digits):=by
  unfold HB
  infer_instance
def Kn (n:Nat) (extra B:Q2) (digits:Q1) (s:Nat):Int:=
  if HB n extra digits then
    let P:=HN n extra digits
    let um:=VH n P
    let F:=VJ P B um
    (if Vt extra digits 2 % 2=0 then 1 else -1)*(Kp n P.length um F s:Int)
  else 0
lemma Xd {n t:Nat} {extra B acc:Q2} {digits:Q1}
    (hR:HB n extra digits→
      let P:=HN n extra digits
      let um:=VH n P
      let F:=VJ P B um
      ua n (qL n um) (qR n F) ⟨0,0,um,F⟩)
    (ha:Vn n t acc):
    Vn n t (VX n t extra B acc digits)∧
    ∀ s<Vq n,VT t (gg (VX n t extra B acc digits) s)=
      VT t (gg acc s)+(Kn n extra B digits s:ZMod (2^t)):=by
  let P:=HN n extra digits
  let um:=VH n P
  let F:=VJ P B um
  by_cases hv:Vt extra digits 0=0
  · by_cases hp:Hh n P=0
    · have hReady:HB n extra digits:=⟨hv,hp⟩
      have hF:=hR hReady
      have hpin:Hh n (Vx n (HW extra digits))=0:=hp
      by_cases hs:Vt extra digits 2 % 2=0
      · have he:VX n t extra B acc digits=Vl n t P.length um F acc:=by
          simp only [VX,hv,hpin,hs,↓reduceIte,P,um,F,HN]
        rw [he]
        obtain ⟨hf,hval⟩:=KV (shift:=P.length) hF ha
        refine ⟨hf,fun s hs' => ?_⟩
        rw [hval s hs']
        simp [Kn,hReady,hs,P]
      · have he:VX n t extra B acc digits=
            VM t (Vq n) (Vl n t P.length um F (VM t (Vq n) acc)):=by
          simp only [VX,hv,hpin,hs,↓reduceIte,P,um,F,HN,Vq]
        rw [he]
        obtain ⟨hf,hval⟩:=KV (shift:=P.length) hF (KP ha)
        refine ⟨KP hf,fun s hs' => ?_⟩
        rw [KF hf hs',hval s hs',KF ha hs']
        simp only [Kn,hReady,hs,↓reduceIte,Int.cast_mul,Int.cast_neg,Int.cast_one,Int.cast_natCast]
        ring
    · have hbad: ¬ HB n extra digits:=fun h=>hp h.2
      have hpin: ¬ Hh n (Vx n (HW extra digits))=0:=hp
      have he:VX n t extra B acc digits=acc:=by
        simp only [VX,hv,hpin,↓reduceIte]
      rw [he]
      exact ⟨ha,fun s hs=>by simp [Kn,hbad]⟩
  · have hbad: ¬ HB n extra digits:=fun h=>hv h.1
    unfold VX
    rw [if_neg hv]
    exact ⟨ha,fun s hs=>by simp [Kn,hbad]⟩
end Direct
section Direct
open DC DC.Alg DC.ki
open DE
def WI (n:Nat) (R:Q1) (hb: ∀ a∈R,a<n) (hn:R.Nodup):Vb R.length ↪ Vb n where
  toFun i:=⟨R[i.val],hb _ (qn i.isLt)⟩
  inj' i j he:=(UQ.mp hn) (congrArg Fin.val he)
lemma Lw (n:Nat) (R:Q1) (hb: ∀ a∈R,a<n) (hn:R.Nodup):
    zq.map (WI n R hb hn)=qx n R:=by
  apply Zi
  intro u
  rw [ZF,zB]
  constructor
  · rintro ⟨i,_,rfl⟩
    exact qn i.isLt
  · intro hu
    obtain ⟨i,hi,hget⟩:=YM.mp hu
    exact ⟨⟨i,hi⟩,Zr _,Fin.ext hget⟩
private lemma JG {d:Nat} (hd:9≤d):Vk d= []:=by
  simp [Vk,show d≠0 by omega,show d≠1 by omega,show d≠2 by omega,
    show d≠3 by omega,show d≠4 by omega,show d≠5 by omega,show d≠6 by omega,
    show d≠7 by omega,show d≠8 by omega]
private lemma Wo {d i:Nat} (hi:i<(Vk d).length):
    g (gg (Vk d) i) 0<Hs d∧
    g (gg (Vk d) i) 1<Hs d:=by
  have hd:d<9:=by
    by_contra h
    rw [JG (by omega)] at hi
    simp at hi
  have hlen:(Vk d).length≤2:=by unfold Vk;split_ifs<;>decide
  have hi2:=hi.trans_le hlen
  interval_cases d<;>interval_cases i<;>decide
lemma WN {n:Nat} {R:Q1} (hb: ∀ a∈R,a<n) (hn:R.Nodup) (d:Nat):
    qR n (Vf R d)=
      (qR R.length (Vf (zg R.length) d)).map
        (ys (WI n R hb hn)).toEmbedding:=by
  let k:=R.length
  let E:=WI n R hb hn
  let S:=Vk d
  let code:Q1→Nat→Q1:=fun U i=> [g U (g (gg S i) 0),g U (g (gg S i) 1)]
  by_cases h:R.length<Hs d
  · simp [Vf,h,qR]
  have hcoords (i:Nat) (hi:i<S.length):
      qx n (code R i)=(qx k (code (zg k) i)).map E:=by
    obtain ⟨h0,h1⟩:=Wo (d:=d) hi
    let a:=g (gg S i) 0
    let b:=g (gg S i) 1
    have ha:a<k:=by dsimp [a,k,S];omega
    have hb' :b<k:=by dsimp [b,k,S];omega
    have hva:g R a=(E ⟨a,ha⟩).val:=by
      change R[a]?.getD 0=R[a]'ha
      simp only [Zb ha,ZX]
    have hvb:g R b=(E ⟨b,hb'⟩).val:=by
      change R[b]?.getD 0=R[b]'hb'
      simp only [Zb hb',ZX]
    have hra:g (zg k) a=a:=by simp [g,qf,ha]
    have hrb:g (zg k) b=b:=by simp [g,qf,hb']
    change qx n [g R a,g R b]=(qx k [g (zg k) a,g (zg k) b]).map E
    rw [hva,hvb,hra,hrb,jK]
    have hslots:qx k [a,b]={(⟨a,ha⟩:Vb k),(⟨b,hb'⟩:Vb k)}:=jK (a:=⟨a,ha⟩) (b:=⟨b,hb'⟩)
    rw [hslots]
    simp
  change qR n (Vf R d)=
    (qR k (Vf (zg k) d)).map (ys E).toEmbedding
  unfold Vf
  simp only [ZK,if_neg h,if_neg (show ¬ k<Hs d from h)]
  apply Zi
  intro P
  constructor
  · intro hP
    obtain ⟨r,hr,rfl⟩:=zj.mp hP
    obtain ⟨i,hi,rfl⟩:=zX.mp hr
    have hib:=zE.mp hi
    refine ZF.mpr ⟨qx k (code (zg k) i),?_,(hcoords i hib).symm⟩
    exact zj.mpr ⟨code (zg k) i,zX.mpr ⟨i,hi,rfl⟩,rfl⟩
  · intro hP
    obtain ⟨Q,hQ,rfl⟩:=ZF.mp hP
    obtain ⟨r,hr,rfl⟩:=zj.mp hQ
    obtain ⟨i,hi,rfl⟩:=zX.mp hr
    exact zj.mpr ⟨code R i,zX.mpr ⟨i,hi,rfl⟩,hcoords i (zE.mp hi)⟩
def VL (n:Nat) (R:Q1):UV (Q4 n):=
  (zg (if R.length=4 then 9 else 3)).filterMap fun d=>
    let P:=Vf R d
    if P.isEmpty then Z else J (qR n P)
private lemma MP {R S:Q1} (h:R.length=S.length) (d:Nat):
    (Vf R d).isEmpty=(Vf S d).isEmpty:=by
  unfold Vf
  rw [h]
  split_ifs<;>simp
lemma Ws {n:Nat} {R:Q1} (hb: ∀ a∈R,a<n) (hn:R.Nodup) (hk:R.length≤4):
    (VL n R).Nodup∧(VL n R).toFinset=VC (qx n R):=by
  let k:=R.length
  let f:=(ys (ys (WI n R hb hn)).toEmbedding).toEmbedding
  have heq:VL n R=(VL k (zg k)).map f:=by
    unfold VL
    simp only [ZK,List.map_filterMap,Function.comp_apply]
    apply List.filterMap_congr
    intro d _
    rw [MP (show R.length=(zg k).length by simp [k]) d]
    split_ifs<;>simp [WN hb hn d,f,k]
  have hs:(VL k (zg k)).Nodup∧
      (VL k (zg k)).toFinset=VC (zq:UW (Vb k)):=by
    have hall (v:Nat) (hv:v≤4):(VL v (zg v)).Nodup∧
        (VL v (zg v)).toFinset=VC (zq:UW (Vb v)):=by
      clear heq
      interval_cases v<;>decide
    exact hall k hk
  rw [heq]
  refine ⟨hs.1.map f.injective,?_⟩
  rw [← Lw n R hb hn,Lx]
  have ht:(Zd f (VL k (zg k))).toFinset=
      (VL k (zg k)).toFinset.map f:=by
    apply Zi
    intro P
    simp only [yk,zX,ZF]
  rw [ht,hs.2]
end Direct
section Direct
open DC
lemma reject_round {x:Q0}
    (h: ¬ ∃ n rows,Vd.well n rows∧Vd.pack n rows=x):
    VU x= []∧VK (VU x)= [UU]:=by
  have hp:=(Vd.Jo x).mpr h
  have hi:VU x= []:=by simp [VU,hp]
  refine ⟨hi,?_⟩
  rw [hi]
  rfl
lemma absorb_round_cost (A B C:Nat):
    ∃ D:Nat,∀ (m rd scale:Nat),rd+1≤A*(m+1)^B*scale→
      (rd+1)*(m+2)^C≤D*(m+1)^D*scale:=by
  let D:=max (A*2^C) (B+C)
  refine ⟨D,fun m rd scale h=> ?_⟩
  have hpow:(m+2)^C≤2^C*(m+1)^C:=by
    rw [← mul_pow]
    exact Yb (by omega) C
  calc
    _ ≤(A*(m+1)^B*scale)*(2^C*(m+1)^C):=Yc h hpow
    _ =(A*2^C)*(m+1)^(B+C)*scale:=by rw [pow_add];ring
    _ ≤D*(m+1)^D*scale:=by
      exact yz scale (Yc (le_max_left _ _)
        (Yk (by omega) (le_max_right _ _)))
end Direct
section Direct
open DC DC.Alg
open DC.Lib.R DC.Lib.ve
open Vg (Hj Vy)
def Vm (q d r:Nat):Q1:=(Hj q d r).2.1++(Hj q d r).2.2
def VW (n t q d:Nat) (extra base:Q2):Nat→Q2
  | 0=>yM n t
  | r+1=>VX n t extra base (VW n t q d extra base r) (Vm q d r)
def VQ (n t q d:Nat) (extra base:Q2) (r:Nat):Q0:=
  HG n t extra base (VW n t q d extra base r)
    (Vg.encode (Hj q d r))
lemma MZ (n t q d:Nat) (extra base:Q2):
    VQ n t q d extra base 0=HG n t extra base (yM n t)
      (Vg.encode (Vg.Qf q d)):=by
  rw [VQ,VW,Vg.Gc]
lemma MY (n t q d:Nat) (extra base:Q2) {r:Nat} (hr:r<Vy q d):
    VK (VQ n t q d extra base r)=UT::VQ n t q d extra base (r+1):=by
  have Xl:(Hj q d r).1=0:=by simp [Hj,hr,Vg.live]
  simp [VK,VQ,HG,qk,zU,yl,g,
    Vg.QP,Xl,VW,Vm,
    Vg.XT,Vg.Gb]
lemma Ji (n t q d:Nat) (extra base:Q2):
    VK (VQ n t q d extra base (Vy q d))=
      UU::Zd (fun a=>decide (a≠0))
        ((zg (Vq n)).flatMap fun s=>gg (VW n t q d extra base (Vy q d)) s):=by
  have Xl:(Hj q d (Vy q d)).1=1:=by
    simp [Hj,Vg.Mj]
  simp [VK,VQ,HG,qk,zU,yl,g,
    Vg.QP,Xl,Vq]
lemma Wz {n t q d:Nat} {extra base:Q2}
    (hR: ∀ r<Vy q d,HB n extra (Vm q d r)→
      let P:=HN n extra (Vm q d r)
      let um:=VH n P
      let F:=VJ P base um
      DC.ki.ua n (DC.ki.qL n um)
        (DC.ki.qR n F) ⟨0,0,um,F⟩):
    ∀ r≤Vy q d,Vn n t (VW n t q d extra base r)∧
      ∀ s<Vq n,VT t (gg (VW n t q d extra base r) s)=
        ((∑ j∈ZL r,Kn n extra base (Vm q d j) s:Int):ZMod (2^t)):=by
  intro r
  induction r with
  | zero=>
    intro _
    refine ⟨QA n t,fun s hs=> ?_⟩
    simpa [VW] using Qs n t hs
  | succ r ih=>
    intro hr
    obtain ⟨hf,hv⟩:=ih (Nat.le_of_succ_le hr)
    obtain ⟨hf',hv'⟩:=Xd (hR r (Nat.lt_of_succ_le hr)) hf
    refine ⟨hf',fun s hs=> ?_⟩
    change VT t (gg (VX n t extra base (VW n t q d extra base r) (Vm q d r)) s)= _
    rw [hv' s hs,hv s hs,YD,Int.cast_add]
lemma Xm {n t:Nat} {acc:Q2} {val:Nat→Nat}
    (ha:Vn n t acc)
    (hv: ∀ s<Vq n,VT t (gg acc s)=(val s:ZMod (2^t))):
    ((zg (Vq n)).flatMap fun s=>gg acc s).map (fun a=>decide (a≠0))=
      (zg (Vq n)).flatMap (fun s=>Vd.bits t (val s)):=by
  rw [List.map_flatMap]
  refine List.flatMap_congr fun s hs=> ?_
  have hs' :=zE.mp hs
  obtain ⟨hl,hb⟩:=ha.word s hs'
  have hz:=congrArg ZMod.val (hv s hs')
  simp only [VT,ZMod.val_natCast] at hz
  have hlt:qV (gg acc s)<2^t:=by rw [← hl];exact wS _ hb
  rw [Yf hlt] at hz
  exact qah t (val s) (gg acc s) hl hb hz
end Direct
section Direct
open DC DC.Alg DC.ki
open DC.Lib.qC DC.Lib.ve
open DC.Lib.j4 DC.Lib.R
inductive Vj (ok:Q0→Prop):Nat→Q0→Q0→Prop where
  | nil (s:Q0):Vj ok 0 s s
  | cons {k:Nat} {s next last:Q0}:ok s→VK s=UT::next→
      Vj ok k next last→Vj ok (k+1) s last
theorem Vj.trans {ok:Q0→Prop} {a b:Nat} {s mid last:Q0}
    (h:Vj ok a s mid) (h' :Vj ok b mid last):
    Vj ok (a+b) s last:=by
  induction h with
  | nil=>simpa using h'
  | cons hv hs _ ih=>simpa only [Nat.succ_add] using Vj.cons hv hs (ih h')
def HA (n t d:Nat) (four small graph:Q2) (s:Q0):Prop:=
  ∃ b≤d,∃ stack:Q2,s=Vw n t b four small graph stack∧
    stack.length≤d+1∧ ∀ P∈stack,P.length≤d∧ ∀ i∈P,i<small.length
def Wt (n t:Nat) (four small:Q2) (chosen:Q1):Q0:=
  HG n t (four++Vv UT small chosen) (Vv UU small chosen) (yM n t)
    (Vg.encode (Vg.Qf four.length (Vv UT small chosen).length))
lemma Kq (n t b:Nat) (four small graph stack:Q2):
    VK (Vw n t b four small graph stack)=
      let cr:=Vh b graph stack
      if cr.1=0 then UT::Vw n t b four small graph cr.2
      else if cr.1=1 then UT::Wt n t four small (gg cr.2 0)
      else UT::Vw n t (b+1) four small graph [[]]:=by
  simp only [VK,Vw,Wt,qk,zU,yl,g,
    Uq,List.getD_cons_succ,↓reduceIte]
private def VY (m:Nat) (stack:Q2):Prop:=
  ∀ P∈stack,∀ i∈P,i< m
private lemma Xj (m:Nat):VY m [[]]:=by
  simp [VY]
private lemma WY {m limit:Nat} {G stack next:Q2}
    (hG: ∀ e∈G,e.length=2)
    (he: ∀ e∈G,g e 0< m∧g e 1< m)
    (hs:VY m stack) (hr:Vh limit G stack=(0,next)):
    VY m next:=by
  cases stack with
  | nil=>simp [Vh] at hr
  | cons P tail=>
    rcases Ho (P:=P) hG with ⟨hx,_⟩ | ⟨hx,_⟩
    · simp [Vh,gg,hx] at hr
    · let edge:=gg G (Vr P G)
      have HS:edge∈G:=by
        simpa [edge,gg,qf,Zb hx] using qn hx
      have hp:=hs P (by simp)
      have ht:VY m tail:=fun Q hQ=>hs Q (by simp [hQ])
      have hne:=Yq hx
      by_cases hb:P.length<limit
      · have hn:next=(g edge 0::P)::(g edge 1::P)::tail:=by
          simpa [Vh,edge,gg,hne,hb] using hr.symm
        rw [hn]
        intro Q hQ i hi
        rcases Zk.mp hQ with rfl | hQ
        · rcases Zk.mp hi with rfl | hi
          · exact (he edge HS).1
          · exact hp i hi
        rcases Zk.mp hQ with rfl | hQ
        · rcases Zk.mp hi with rfl | hi
          · exact (he edge HS).2
          · exact hp i hi
        exact ht Q hQ i hi
      · have hn:next=tail:=by simpa [Vh,gg,hne,hb] using hr.symm
        simpa only [hn] using ht
private lemma Ky {n t b d:Nat} {four small graph stack:Q2}
    (hb:b≤d) (hs:VO b stack) (hr:VY small.length stack):
    HA n t d four small graph (Vw n t b four small graph stack):=
  ⟨b,hb,stack,rfl,(Ms hs.shape hs.depth).trans (Nat.succ_le_succ hb),
    fun P hP=>⟨(hs.depth P hP).trans hb,hr P hP⟩⟩
private lemma LG {n t b d:Nat} {four small graph stack:Q2} {r:Nat}
    (hb:b≤d) (hg: ∀ e∈graph,e.length=2)
    (he: ∀ e∈graph,g e 0<small.length∧g e 1<small.length)
    (Lq:VY small.length stack)
    (hInv: ∀ j≤r,VO b (VS b graph stack j))
    (Kl: ∀ j<r,(Vh b graph (VS b graph stack j)).1=0):
    Vj (HA n t d four small graph) r
      (Vw n t b four small graph stack)
      (Vw n t b four small graph (VS b graph stack r))∧
    VY small.length (VS b graph stack r):=by
  induction r with
  | zero=>exact ⟨.nil _,Lq⟩
  | succ r ih=>
    obtain ⟨JB,hr⟩:=ih (fun j hj=>hInv j (by omega)) (fun j hj=>Kl j (by omega))
    have MG:=Kl r (Nat.lt_succ_self r)
    have hs:VS b graph stack (r+1)=
        (Vh b graph (VS b graph stack r)).2:=
      Function.iterate_succ_apply' _ _ _
    have ht:=Ky (n:=n) (t:=t) (four:=four)
      (small:=small) (graph:=graph) hb (hInv r (Nat.le_succ r)) hr
    have hround:VK (Vw n t b four small graph (VS b graph stack r))=
        UT::Vw n t b four small graph (VS b graph stack (r+1)):=by
      rw [Kq,hs]
      simp [MG]
    refine ⟨by simpa only using JB.trans (Vj.cons ht hround (.nil _)),?_⟩
    exact WY hg he hr (Prod.ext MG hs.symm)
private theorem KX {n t b d:Nat} {four small graph:Q2}
    (hb:b≤d) (hg: ∀ e∈graph,e.length=2)
    (he: ∀ e∈graph,g e 0<small.length∧g e 1<small.length)
    (hw: ∃ W:UW Nat,W.card≤d∧HX graph W):
    ∃ r≤2^(d+2) - 2^(b+1),∃ chosen:Q1,
      chosen.Nodup∧(∀ i∈chosen,i<small.length)∧chosen.length≤d∧
      HX graph chosen.toFinset∧
      Vj (HA n t d four small graph) r
        (Vw n t b four small graph [[]]) (Wt n t four small chosen):=by
  obtain ⟨r,hr,hi,hs,hf⟩:=Gf (G:=graph) hg (Lp b)
  dsimp only at hf
  let stack:=VS b graph [[]] r
  obtain ⟨JB,Lq⟩:=LG (n:=n) (t:=t) (four:=four)
    (small:=small) hb hg he (Xj small.length) hi hs
  have hstate:=Ky (n:=n) (t:=t) (four:=four)
    (small:=small) (graph:=graph) hb (hi r le_rfl) Lq
  have hcost:r+1≤2^(b+1):=by
    have hp:0<2^(b+1):=by positivity
    simp only [HQ,QD,Zv,List.map_nil,Zo,YB,
      ZC,Nat.sub_zero,ZJ] at hr
    omega
  have hpow:2^(b+2)≤2^(d+2):=Yk (by decide) (by omega)
  rw [show b+2=(b+1)+1 by omega,pow_succ] at hpow
  rcases hf with ⟨hone,_,_⟩ | ⟨htwo,hn⟩
  · change (Vh b graph stack).1=1 at hone
    obtain ⟨P,hP,hout,hlen,hcov⟩:=LH hg (hi r le_rfl).depth (Prod.ext hone rfl)
    have Kl:VK (Vw n t b four small graph stack)=
        UT::Wt n t four small P:=by
      change (Vh b graph stack).2= [P] at hout
      rw [Kq]
      simp [hone,hout,gg]
    exact ⟨r+1,by omega,P,(hi r le_rfl).nodup P hP,Lq P hP,hlen.trans hb,
      Kv.mpr hcov,JB.trans (Vj.cons hstate Kl (.nil _))⟩
  · have hlt:b<d:=by
      by_contra! hge
      obtain ⟨W,hW,hc⟩:=hw
      exact hn ((Xe b graph).mpr ⟨W,hW.trans hge,hc⟩)
    change (Vh b graph stack).1=2 at htwo
    have Kl:VK (Vw n t b four small graph stack)=
        UT::Vw n t (b+1) four small graph [[]]:=by
      rw [Kq]
      simp [htwo]
    obtain ⟨u,hu,P,hnP,hrP,hlP,hcP,htP⟩:=KX (n:=n) (t:=t)
      (four:=four) (small:=small) (b:=b+1) hlt hg he hw
    rw [pow_succ (2:Nat) (b+1)] at hu
    exact ⟨r+(u+1),by omega,P,hnP,hrP,hlP,hcP,
      JB.trans (Vj.cons hstate Kl htP)⟩
termination_by d-b
decreasing_by omega
theorem Mh {n t d:Nat} {four small graph:Q2}
    (hg: ∀ e∈graph,e.length=2)
    (he: ∀ e∈graph,g e 0<small.length∧g e 1<small.length)
    (hw: ∃ W:UW Nat,W.card≤d∧HX graph W):
    ∃ r≤4*2^d,∃ chosen:Q1,
      chosen.Nodup∧(∀ i∈chosen,i<small.length)∧chosen.length≤d∧
      HX graph chosen.toFinset∧
      Vj (HA n t d four small graph) r
        (Vw n t 0 four small graph [[]]) (Wt n t four small chosen):=by
  obtain ⟨r,hr,P,hP⟩:=KX (n:=n) (t:=t) (four:=four)
    (small:=small) (Zs d) hg he hw
  refine ⟨r,hr.trans ((Nat.sub_le _ _).trans_eq ?_),P,hP⟩
  rw [pow_add,ZG];rfl
end Direct
section Direct
open DC DC.Alg DC.ki
lemma Kj {L:Q2} {i:Nat} (hi:i<L.length):gg L i∈L:=by
  simpa [gg,qf,Zb hi] using qn hi
lemma QR {L:Q2} {R:Q1} (h:R∈L): ∃ i<L.length,gg L i=R:=by
  obtain ⟨i,hi,hr⟩:=YM.mp h
  exact ⟨i,hi,by simpa [gg,qf,Zb hi] using hr⟩
lemma HZ {n bound:Nat} {L:Q2}
    (hL: ∀ R∈L,R.length≤bound∧R.Nodup∧ ∀ a∈R,a<n):
    qR n (Vx n L)=qR n L∧
    ((Vx n L).map (qx n)).Nodup∧
    ∀ R∈Vx n L,R.length≤bound∧R.Pairwise (· < ·)∧ ∀ a∈R,a<n:=by
  let sorted:=(zg L.length).map (fun i=>VD n (gg L i))
  have hs: ∀ R∈sorted,R.Pairwise (· < ·)∧ ∀ a∈R,a<n:=by
    intro R hR
    obtain ⟨i,hi,rfl⟩:=zX.mp hR
    exact ⟨QJ _ _,fun _ ha=>(WS.mp ha).1⟩
  have he:qR n sorted=qR n L:=by
    apply Zi
    intro S
    constructor
    · intro h
      obtain ⟨R,hR,rfl⟩:=zj.mp h
      obtain ⟨i,hi,rfl⟩:=zX.mp hR
      rw [KC]
      exact zj.mpr ⟨_,Kj (zE.mp hi),rfl⟩
    · intro h
      obtain ⟨R,hR,rfl⟩:=zj.mp h
      obtain ⟨i,hi,hr⟩:=QR hR
      refine zj.mpr ⟨VD n (gg L i),zX.mpr ⟨i,zE.mpr hi,rfl⟩,?_⟩
      rw [KC,hr]
  obtain ⟨hset,hn,hm⟩:=Ju hs
  refine ⟨hset.trans he,hn,?_⟩
  intro R hR
  have ht:=hm R hR
  obtain ⟨i,hi,rfl⟩:=zX.mp ht
  obtain ⟨hlen,hnd,hlt⟩:=hL _ (Kj (zE.mp hi))
  refine ⟨?_,hs _ ht⟩
  have Kk:=zF (qK (hs _ ht).1) (hs _ ht).2
  rw [KC,zF hnd hlt] at Kk
  exact Kk.symm.trans_le hlen
lemma Hu {n:Nat} {L:Q2} {edge:Q1}:edge∈VF n L↔
    ∃ i<L.length,∃ j<L.length,i≠j∧1<(qx n (gg L i) ∩ qx n (gg L j)).card∧edge= [i,j]:=by
  unfold VF
  constructor
  · intro he
    obtain ⟨i,hi,he⟩:=Zt.mp he
    obtain ⟨j,hj,he⟩:=Zt.mp he
    split_ifs at he with hEq hO
    · simp at he
    · exact ⟨i,zE.mp hi,j,zE.mp hj,hEq,by simpa [WA] using hO,
        Yu.mp he⟩
    · simp at he
  · rintro ⟨i,hi,j,hj,hne,ho,rfl⟩
    exact Zt.mpr ⟨i,zE.mpr hi,Zt.mpr
      ⟨j,zE.mpr hj,by rw [if_neg hne,if_pos ((WA n _ _).symm ▸ ho)];simp⟩⟩
lemma Jr {n:Nat} {L:Q2} {e:Q1} (h:e∈VF n L):e.length=2:=by
  obtain ⟨_,_,_,_,_,_,rfl⟩:=Hu.mp h
  rfl
lemma Ld {n:Nat} {L:Q2} {D:Q4 n}
    (hn:(L.map (qx n)).Nodup)
    (hlin: ∀ R∈qR n L \ D,∀ S∈qR n L \ D,R≠S→(R ∩ S).card≤1):
    ∃ C:UW Nat,C.card≤D.card∧HX (VF n L) C:=by
  let C:=(ZL L.length).filter fun i=>qx n (gg L i)∈D
  have hmem (i:Nat) (hi:i<L.length):i∈C↔qx n (gg L i)∈D:=by
    simp [C,hi]
  have hinj {i j:Nat} (hi:i<L.length) (hj:j<L.length) (h:qx n (gg L i)=qx n (gg L j)):i=j:=by
    have hnd:=UK.mp hn
    have hi' :i<(L.map (qx n)).length:=by simpa using hi
    have hj' :j<(L.map (qx n)).length:=by simpa using hj
    apply congrArg Fin.val (hnd (a₁:=⟨i,hi'⟩) (a₂:=⟨j,hj'⟩) _)
    simpa [gg,qf,Zb hi,Zb hj] using h
  refine ⟨C,?_,?_⟩
  · apply Finset.card_le_card_of_injOn (fun i=>qx n (gg L i))
    · intro i hi;exact (zp.mp hi).2
    · intro i hi j hj h
      exact hinj (Yi.mp (zp.mp hi).1)
        (Yi.mp (zp.mp hj).1) h
  · intro edge he
    obtain ⟨i,hi,j,hj,hn,hov,rfl⟩:=Hu.mp he
    change i∈C∨j∈C
    by_contra hc
    push_neg at hc
    have hi' :qx n (gg L i)∈qR n L \ D:=Zh.mpr
      ⟨zj.mpr ⟨_,Kj hi,rfl⟩,fun h=>hc.1 ((hmem i hi).mpr h)⟩
    have hj' :qx n (gg L j)∈qR n L \ D:=Zh.mpr
      ⟨zj.mpr ⟨_,Kj hj,rfl⟩,fun h=>hc.2 ((hmem j hj).mpr h)⟩
    exact (Nat.not_le_of_lt hov) (hlin _ hi' _ hj' (fun h=>hn (hinj hi hj h)))
lemma KK {L:Q2} {C:Q1} {b:Va} {R:Q1}:
    R∈Vv b L C↔ ∃ i<L.length,((i∈C)=(b=UT))∧gg L i=R:=by
  unfold Vv
  constructor
  · intro h
    obtain ⟨i,hi,hr⟩:=Zt.mp h
    split_ifs at hr with hsel
    · refine ⟨i,zE.mp hi,?_,(Yu.mp hr).symm⟩
      rw [← Vu]
      exact hsel
    · simp at hr
  · rintro ⟨i,hi,hsel,rfl⟩
    exact Zt.mpr ⟨i,zE.mpr hi,by simp [Vu,hsel]⟩
lemma JL {n:Nat} {L:Q2} {C:Q1}
    (hC:HR C (VF n L)):
    ∀ R∈qR n (Vv UU L C),∀ T∈qR n (Vv UU L C),R≠T→(R ∩ T).card≤1:=by
  rintro R hR T hT hne
  obtain ⟨r,hr,rfl⟩:=zj.mp hR
  obtain ⟨t,ht,rfl⟩:=zj.mp hT
  obtain ⟨i,hi,hic,rfl⟩:=KK.mp hr
  obtain ⟨j,hj,hjc,rfl⟩:=KK.mp ht
  by_contra h
  have HS: [i,j]∈VF n L:=Hu.mpr
    ⟨i,hi,j,hj,fun he=>hne (by rw [he]),by omega,rfl⟩
  have hc:i∈C∨j∈C:=hC _ HS
  simp_all
end Direct
section Direct
open DC DC.Alg DC.ki
lemma LW (L:Q2):(zg L.length).map (gg L)=L:=by
  apply Yz (by simp)
  intro i hi hj
  simp [gg,qf,Zb hj]
private lemma Jx {α β:Type} (L:UV α) (p:α→Va) (f:α→β):
    (L.flatMap fun i=>if p i then [f i] else [])=(L.filter p).map f:=by
  induction L with
  | nil=>rfl
  | cons a L ih=>cases hp:p a<;>simp [hp,ih]
lemma VV (four:Va) (L:Q2):
    VA four L=L.filter (fun R=>decide ((R.length=4)=(four=UT))):=by
  unfold VA
  conv_rhs=>rw [← LW L,List.filter_map]
  simpa only [decide_eq_true_eq,Function.comp_def] using
    Jx (zg L.length) (fun i=>decide (((gg L i).length=4)=(four=UT))) (gg L)
lemma MQ {n:Nat} {L:Q2} (hL: ∀ R∈L,R.length≤4∧R.Nodup∧ ∀ v∈R,v<n):
    qR n (VA UU L)=(qR n L).filter (fun R=>R.card≤3)∧
    qR n (VA UT L)=(qR n L).filter (fun R=> ¬ R.card≤3):=by
  constructor<;>apply Zi<;>intro S
  all_goals rw [VV]<;>constructor
  · intro h
    obtain ⟨R,hr,rfl⟩:=zj.mp h
    obtain ⟨hR,hsel⟩:=ZS.mp hr
    have hh:=hL R hR
    have hl:=zF hh.2.1 hh.2.2
    have hn:R.length≠4:=by simpa using hsel
    exact zp.mpr ⟨zj.mpr ⟨_,hR,rfl⟩,by omega⟩
  · intro h
    obtain ⟨hr,Kk⟩:=zp.mp h
    obtain ⟨R,hR,rfl⟩:=zj.mp hr
    have hh:=hL R hR
    have hl:=zF hh.2.1 hh.2.2
    have hn:R.length≠4:=by omega
    exact zj.mpr ⟨_,ZS.mpr ⟨hR,by simp [hn]⟩,rfl⟩
  · intro h
    obtain ⟨R,hr,rfl⟩:=zj.mp h
    obtain ⟨hR,hsel⟩:=ZS.mp hr
    have hh:=hL R hR
    have hl:=zF hh.2.1 hh.2.2
    have hn:R.length=4:=by simpa using hsel
    exact zp.mpr ⟨zj.mpr ⟨_,hR,rfl⟩,by omega⟩
  · intro h
    obtain ⟨hr,Kk⟩:=zp.mp h
    obtain ⟨R,hR,rfl⟩:=zj.mp hr
    have hh:=hL R hR
    have hl:=zF hh.2.1 hh.2.2
    have hn:R.length=4:=by omega
    exact zj.mpr ⟨_,ZS.mpr ⟨hR,by simp [hn]⟩,rfl⟩
lemma Qb (selected:Va) (L:Q2) (C:Q1):
    Vv selected L C=((zg L.length).filter (fun i=>decide ((i∈C)=(selected=UT)))).map (gg L):=by
  unfold Vv
  simpa only [decide_eq_true_eq,Vu] using Jx (zg L.length)
    (fun i=>decide ((i∈C)=(selected=UT))) (gg L)
lemma He (b:Va) (L:Q2) (C:Q1):(Vv b L C).Sublist L:=by
  rw [Qb]
  conv_rhs=>rw [← LW L]
  exact (yn ..).map _
lemma LD {L:Q2} {C:Q1} (hC: ∀ i∈C,i<L.length) (hn:C.Nodup):
    (Vv UT L C).length=C.length:=by
  rw [Qb,ZU]
  let I:=(zg L.length).filter (fun i=>decide ((i∈C)=(UT=UT)))
  change I.length=C.length
  have hI:I.Nodup:=List.nodup_range.filter _
  have hto:I.toFinset=C.toFinset:=by
    apply Zi
    intro i
    simp only [yk,I,ZS,zE,decide_eq_true_eq]
    exact ⟨fun hi=>Eq.mpr hi.2 trivial,fun hi=>⟨hC i hi,propext ⟨fun _ =>trivial,fun _ =>hi⟩⟩⟩
  rw [← YC hI,← YC hn,hto]
lemma Mg (n:Nat) (L:Q2) (C:Q1):
    qR n (Vv UU L C) ∪ qR n (Vv UT L C)=qR n L:=by
  apply Zi
  intro S
  constructor
  · intro h
    rcases Zy.mp h with h | h
    · obtain ⟨R,hR,rfl⟩:=zj.mp h
      exact zj.mpr ⟨_,List.Sublist.mem hR (He UU L C),rfl⟩
    · obtain ⟨R,hR,rfl⟩:=zj.mp h
      exact zj.mpr ⟨_,List.Sublist.mem hR (He UT L C),rfl⟩
  · intro h
    obtain ⟨R,hr,rfl⟩:=zj.mp h
    obtain ⟨i,hi,rfl⟩:=QR hr
    by_cases hC:i∈C
    · exact Zy.mpr (zs (zj.mpr ⟨_,KK.mpr ⟨i,hi,by simp [hC],rfl⟩,rfl⟩))
    · exact Zy.mpr (zw (zj.mpr ⟨_,KK.mpr ⟨i,hi,by simp [hC],rfl⟩,rfl⟩))
end Direct
section Direct
open DC DC.Alg DC.ki
open Vg (Hj Vy live)
lemma Wu {b:Nat} {L:Q1} (hb:0<b) (hL: ∀ x∈L,x<b):
    zb b L<b^L.length:=by
  induction L with
  | nil=>simp [zb]
  | cons x xs ih=>
    have hx:=hL x (by simp)
    have hxs:=ih (fun a ha=>hL a (by simp [ha]))
    have hm:=ZA b (Nat.succ_le_of_lt hxs)
    simp only [zb,Zf,pow_succ,Nat.mul_succ] at*
    rw [ZG (b^xs.length) b]
    omega
def Kf (q i:Nat):Nat:=if i<q then 9 else 3
abbrev VE (q d:Nat):= ∀ i:Vb (q+d),Vb (Kf q i.val)
lemma Hx (q d:Nat) {r:Nat} (hr:r<Vy q d):
    (Vm q d r).length=q+d∧
    ∀ i<q+d,g (Vm q d r) i<Kf q i:=by
  have hhi:=kk 9 q (r/3^d) (by decide)
  have hlo:=kk 3 d (r%3^d) (by decide)
  simp only [Vm,Hj,if_pos hr,live]
  refine ⟨by simp [hhi.1,hlo.1],?_⟩
  intro i hi
  by_cases hq:i<q
  · have hh:i<(zL 9 q (r/3^d)).length:=by rw [hhi.1];exact hq
    have hget:g (zL 9 q (r/3^d)++zL 3 d (r%3^d)) i=(zL 9 q (r/3^d))[i]:=by
      simp [g,qf,UR hh,Zb hh]
    rw [hget,Kf,if_pos hq]
    exact hhi.2.1 _ (qn hh)
  · have hh:(zL 9 q (r/3^d)).length≤ i:=by rw [hhi.1];omega
    have hl:i-q<(zL 3 d (r%3^d)).length:=by rw [hlo.1];omega
    have hget:g (zL 9 q (r/3^d)++zL 3 d (r%3^d)) i=(zL 3 d (r%3^d))[i-q]:=by
      simp [g,qf,US hh,hhi.1,Zb hl]
    rw [hget,Kf,if_neg hq]
    exact hlo.2.1 _ (qn hl)
def Ha (q d:Nat) (r:Vb (Vy q d)):VE q d:=
  fun i=>⟨g (Vm q d r.val) i.val,(Hx q d r.isLt).2 i.val i.isLt⟩
def Vs {q d:Nat} (a:VE q d):Q1:=
  List.ofFn (fun i:Vb q=>(a (Fin.castAdd d i)).val)
def VG {q d:Nat} (a:VE q d):Q1:=
  List.ofFn (fun i:Vb d=>(a (Fin.natAdd q i)).val)
lemma Wn {q d:Nat} (a:VE q d): ∀ x∈Vs a,x<9:=by
  intro x hx
  obtain ⟨i,rfl⟩:=List.mem_ofFn.mp hx
  simpa [Kf,i.isLt] using (a (Fin.castAdd d i)).isLt
lemma Kw {q d:Nat} (a:VE q d): ∀ x∈VG a,x<3:=by
  intro x hx
  obtain ⟨i,rfl⟩:=List.mem_ofFn.mp hx
  simpa [Kf,show ¬ q+i.val<q by omega] using (a (Fin.natAdd q i)).isLt
def KJ {q d:Nat} (a:VE q d):Vb (Vy q d):=by
  let A:=zb 9 (Vs a)
  let B:=zb 3 (VG a)
  have hA:A<9^q:=by simpa [A,Vs] using Wu (by decide) (Wn a)
  have hB:B<3^d:=by simpa [B,VG] using Wu (by decide) (Kw a)
  have hpos:0<(3:Nat)^d:=by positivity
  have he:(B+3^d*A)/3^d=A:=by rw [YW _ _ hpos,Us hB,zero_add]
  refine ⟨B+3^d*A,?_⟩
  rw [Vy,← yg hpos,he]
  exact hA
lemma Mo {q d:Nat} (a:VE q d):
    Vm q d (KJ a).val=Vs a++VG a:=by
  let A:=zb 9 (Vs a)
  let B:=zb 3 (VG a)
  have hB:B<3^d:=by simpa [B,VG] using Wu (by decide) (Kw a)
  have he:(B+3^d*A)/3^d=A:=by
    rw [YW _ _ (by positivity),Us hB,zero_add]
  have hm:(B+3^d*A) % 3^d=B:=by rw [Yy,Yf hB]
  have hr:=(KJ a).isLt
  simp only [Vm,Hj,if_pos hr,live]
  change zL 9 q ((B+3^d*A)/3^d)++zL 3 d ((B+3^d*A) % 3^d)= _
  rw [he,hm]
  have hh:=kE 9 (Vs a) (by decide) (Wn a)
  have hl:=kE 3 (VG a) (by decide) (Kw a)
  simpa [Vs,VG,A,B] using congrArg₂ List.append hh hl
lemma WD (q d:Nat):
    Function.RightInverse (@KJ q d) (Ha q d):=by
  intro a
  funext i
  apply Fin.ext
  change g (Vm q d (KJ a).val) i.val=(a i).val
  rw [Mo]
  by_cases hi:i.val<q
  · have hh:i.val<(Vs a).length:=by simpa [Vs] using hi
    change ((Vs a++VG a)[i.val]?).getD 0= _
    rw [UR hh,Zb hh]
    simp only [ZX,Vs,List.getElem_ofFn]
    exact congrArg (fun j:Vb (q+d)=>(a j).val) (Fin.ext rfl)
  · have hh:(Vs a).length≤ i.val:=by simp [Vs];omega
    have hk:i.val-q<(VG a).length:=by simp [VG];omega
    have hlen:(Vs a).length=q:=by simp [Vs]
    change ((Vs a++VG a)[i.val]?).getD 0= _
    rw [US hh,hlen,Zb hk]
    simp only [ZX,VG,List.getElem_ofFn]
    apply congrArg (fun j:Vb (q+d)=>(a j).val)
    apply Fin.ext
    simp only [Fin.val_natAdd]
    omega
lemma WZ (q d:Nat):Function.Injective (Ha q d):=by
  intro r s he
  have hd:Vm q d r.val=Vm q d s.val:=by
    have hl:=(Hx q d r.isLt).1.trans (Hx q d s.isLt).1.symm
    apply Yz hl
    intro i hi hj
    have hik:i<q+d:=by rw [← (Hx q d r.isLt).1];exact hi
    have h:=congrArg (fun a:VE q d=>(a ⟨i,hik⟩).val) he
    simpa [Ha,g,qf,Zb hi,Zb hj] using h
  let A:=zL 9 q (r.val/3^d)
  let A' :=zL 9 q (s.val/3^d)
  let B:=zL 3 d (r.val %3^d)
  let B' :=zL 3 d (s.val %3^d)
  simp only [Vm,Hj,if_pos r.isLt,if_pos s.isLt,live] at hd
  change A++B=A' ++B' at hd
  have hA:=(kk 9 q (r.val/3^d) (by decide)).1
  have hA' :=(kk 9 q (s.val/3^d) (by decide)).1
  have hhi:A=A' :=by
    have hleft:(A++B).take q=A:=by
      rw [← hA]
      exact List.take_left
    have hright:(A' ++B').take q=A' :=by
      rw [← hA']
      exact List.take_left
    exact hleft.symm.trans ((congrArg (List.take q) hd).trans hright)
  have hlo:B=B' :=by
    rw [hhi] at hd
    exact List.append_cancel_left hd
  have hpos:0<(3:Nat)^d:=by positivity
  have hr:=(yg hpos).2 r.isLt
  have hs:=(yg hpos).2 s.isLt
  have hva:r.val/3^d=s.val/3^d:=calc
    _ =zb 9 A:=((kk 9 q (r.val/3^d) (by decide)).2.2 hr).symm
    _ =zb 9 A' :=congrArg (zb 9) hhi
    _ = _ :=(kk 9 q (s.val/3^d) (by decide)).2.2 hs
  have hvb:r.val %3^d=s.val %3^d:=calc
    _ =zb 3 B:=((kk 3 d (r.val %3^d) (by decide)).2.2 (Nat.mod_lt _ hpos)).symm
    _ =zb 3 B' :=congrArg (zb 3) hlo
    _ = _ :=(kk 3 d (s.val %3^d) (by decide)).2.2 (Nat.mod_lt _ hpos)
  apply Fin.ext
  calc
    r.val=r.val % 3^d+3^d*(r.val/3^d):=(YE _ _).symm
    _ =s.val % 3^d+3^d*(s.val/3^d):=by rw [hva,hvb]
    _ =s.val:=YE _ _
noncomputable def Bv (q d:Nat):Vb (Vy q d) ≃ VE q d:=
  Uc (Ha q d) ⟨WZ q d,(WD q d).surjective⟩
end Direct
section Direct
open DC DC.Alg DC.ki
private lemma BB {L:Q2} {i:Nat} (hi:i<L.length):gg L i=L[i]:=by
  simp [gg,Zb hi]
private lemma BT {L:Q1} {i:Nat} (hi:i<L.length):g L i=L[i]:=by
  simp [g,Zb hi]
private lemma Qh (L:Q2):(zg L.length).map (gg L)=L:=by
  apply Yz
  · simp
  · intro i hi hj
    simpa only [Uo,Up] using BB (L:=L) hj
private lemma Bb (L:Q1):(zg L.length).map (g L)=L:=by
  apply Yz
  · simp
  · intro i hi hj
    simpa only [Uo,Up] using BT (L:=L) hj
private lemma MI (L:Q1):L.sum=0↔ ∀ a∈L,a=0:=by
  induction L with
  | nil=>simp
  | cons a L ih=>simp [ZR,ih]
private lemma LM {R:Q1} {a:Nat}:Vo R a=0↔a ∉ R:=by
  by_cases hm:a∈R
  · simp [Vu.mpr hm,hm]
  · have hn:Vo R a≠1:=fun h=>hm (Vu.mp h)
    have hz:Vo R a=0:=by
      unfold Vo at hn ⊢
      split_ifs at hn ⊢ <;>first | rfl | contradiction
    simp [hz,hm]
lemma WO (n:Nat) (P:Q2):
    qL n (VH n P)=zq \ (qR n P).biUnion id:=by
  classical
  have hflat:Wm P=P.flatMap id:=by
    have h:=congrArg (List.flatMap (id:Q1→Q1)) (Qh P)
    rw [YV] at h
    unfold Wm
    exact h
  ext u
  have hi:u.val<(VH n P).length:=by simp [VH]
  simp only [qL,zp,Zr,true_and,Zh,BT hi]
  have hm:(VH n P)[u.val]=if Vo (Wm P) u.val=1 then 0 else 1:=by
    simp [VH]
  rw [hm]
  have hu:u∈(qR n P).biUnion id↔u.val∈Wm P:=by
    rw [hflat,Zt,Yt]
    exact ⟨fun ⟨S,hs,hu⟩=>by
      obtain ⟨R,hr,rfl⟩:=zj.mp hs
      exact ⟨R,hr,zB.mp hu⟩,
      fun ⟨R,hr,hu⟩=>⟨qx n R,zj.mpr ⟨R,hr,rfl⟩,zB.mpr hu⟩⟩
  rw [hu]
  by_cases h:u.val∈Wm P<;>simp [h,Vu]
private lemma QW (um R:Q1):
    zc um R=R.filter (fun a=>decide (g um a=1)):=by
  have h:=congrArg (List.flatMap (fun a=>if g um a=1 then [a] else [])) (Bb R)
  rw [YV] at h
  unfold zc
  rw [h]
  clear h
  induction R with
  | nil=>rfl
  | cons a R ih=>
    by_cases ha:g um a=1
    · simp only [Zx,if_pos ha,YU,Yr,
        decide_eq_true ha,Bool.true_eq,ih,if_true]
    · simp only [Zx,if_neg ha,Yw,Yr,
        decide_eq_false ha,Ut,if_false,ih]
lemma HF (n:Nat) (um R:Q1):
    qx n (zc um R)=qx n R ∩ qL n um:=by
  ext u
  simp [QW,zB,qL]
lemma Ku {n:Nat} {P:Q2} {R:Q1}
    (hp: ∀ S∈P,S.length=2∧ ∀ a∈S,a<n):
    Kr P R=0↔ ¬ ∃ e∈qR n P,e ⊆ qx n R:=by
  let f:Q1→Nat:=fun S=>Vo R (g S 0)*Vo R (g S 1)
  have hm:((zg P.length).map (fun i=>f (gg P i)))=P.map f:=by
    have h:=congrArg (Zd f) (Qh P)
    rw [Zl] at h
    exact h
  change ((zg P.length).map (fun i=>f (gg P i))).sum=0↔ _
  rw [hm,MI]
  have hs (S:Q1) (hS:S∈P):f S≠0↔qx n S ⊆ qx n R:=by
    obtain ⟨hlen,hb⟩:=hp S hS
    have hk:qx n S ⊆ qx n R↔ ∀ a∈S,a∈R:=by
      constructor
      · intro h a ha
        let u:Vb n:=⟨a,hb a ha⟩
        exact zB.mp (h (x:=u) (zB.mpr ha))
      · intro h a ha
        exact zB.mpr (h _ (zB.mp ha))
    obtain ⟨a,b,rfl⟩: ∃ a b:Nat,S= [a,b]:=by
      cases S with
      | nil=>simp at hlen
      | cons a S=>
        cases S with
        | nil=>simp at hlen
        | cons b S=>
          have hh:S.length=0:=by
            change S.length+1+1=2 at hlen
            omega
          have he:S= []:=UM.mp hh
          exact ⟨a,b,by rw [he]⟩
    rw [hk]
    simp [f,LM,g]
  constructor
  · intro h ⟨e,he,hsub⟩
    obtain ⟨S,hS,rfl⟩:=zj.mp he
    exact (hs S hS).mpr hsub (h _ (zX.mpr ⟨S,hS,rfl⟩))
  · intro h x hx
    obtain ⟨S,hS,rfl⟩:=zX.mp hx
    by_contra hn
    exact h ⟨qx n S,zj.mpr ⟨S,hS,rfl⟩,(hs S hS).mp hn⟩
private lemma Qi (P B:Q2) (um:Q1):
    VJ P B um=(B.filter (fun R=>decide (Kr P R=0))).map (zc um):=by
  have h:=congrArg (List.flatMap (fun R=>if Kr P R=0 then [zc um R] else [])) (Qh B)
  rw [YV] at h
  unfold VJ
  rw [h]
  clear h
  induction B with
  | nil=>rfl
  | cons R B ih=>by_cases hR:Kr P R=0<;>simp [hR,ih]
lemma QZ {n:Nat} {P B:Q2}
    (hp: ∀ S∈P,S.length=2∧ ∀ a∈S,a<n):
    qR n (VJ P B (VH n P))=
      ((qR n B).filter (fun R=> ¬ ∃ e∈qR n P,e ⊆ R)).image
        (fun R=>R \ (qR n P).biUnion id):=by
  classical
  have hsh (R:Q1):qx n (zc (VH n P) R)=qx n R \ (qR n P).biUnion id:=by
    rw [HF,WO]
    ext u
    simp
  rw [Qi]
  ext S
  constructor
  · intro h
    obtain ⟨T,hT,rfl⟩:=zj.mp h
    obtain ⟨R,hR,rfl⟩:=zX.mp hT
    have ⟨hB,hz⟩:=ZS.mp hR
    exact Zn.mpr ⟨qx n R,zp.mpr
      ⟨zj.mpr ⟨R,hB,rfl⟩,(Ku hp).mp (of_decide_eq_true hz)⟩,(hsh R).symm⟩
  · intro h
    obtain ⟨T,hT,rfl⟩:=Zn.mp h
    obtain ⟨hT,hz⟩:=zp.mp hT
    obtain ⟨R,hR,rfl⟩:=zj.mp hT
    exact zj.mpr ⟨zc (VH n P) R,zX.mpr ⟨R,ZS.mpr
      ⟨hR,decide_eq_true ((Ku hp).mpr hz)⟩,rfl⟩,hsh R⟩
set_option maxHeartbeats 800000 in
lemma HP {n:Nat} {P B:Q2}
    (hb: ∀ R∈B,R.Pairwise (· < ·)∧(∀ a∈R,a<n)∧R.length≤3)
    (hlin: ∀ R∈qR n B,∀ S∈qR n B,R≠S→(R ∩ S).card≤1)
    (Qe:(B.map (qx n)).Nodup):
    let um:=VH n P
    let F:=VJ P B um
    ua n (qL n um) (qR n F) ⟨0,0,um,F⟩:=by
  classical
  let um:=VH n P
  let B' :=B.filter (fun R=>decide (Kr P R=0))
  let F:=VJ P B um
  change ua n (qL n um) (qR n F) ⟨0,0,um,F⟩
  have hF:F=B'.map (zc um):=Qi ..
  have hpre: ∀ T∈F,∃ R∈B,T=zc um R:=by
    rw [hF]
    intro T hT
    obtain ⟨R,hR,rfl⟩:=zX.mp hT
    exact ⟨R,Ux hR,rfl⟩
  have hsub (R:Q1):qx n (zc um R) ⊆ qx n R:=by
    rw [HF]
    exact UB
  obtain ⟨hl,hm⟩:=Wx n P
  refine ⟨hl,hm,by simp,fun _ =>⟨?_,?_,?_,by simp⟩⟩
  · intro T hT
    obtain ⟨R,hR,rfl⟩:=hpre T hT
    obtain ⟨hs,hbd,hlen⟩:=hb R hR
    have hsl:(zc um R).Sublist R:=by rw [QW];exact yn ..
    refine ⟨hs.sublist hsl,fun a ha=>hbd a (hsl.subset ha),?_,hsl.length_le.trans hlen⟩
    rw [HF]
    exact UL
  · intro S hS T hT hne
    obtain ⟨S',hS',rfl⟩:=zj.mp hS
    obtain ⟨T',hT',rfl⟩:=zj.mp hT
    obtain ⟨R,hR,rfl⟩:=hpre S' hS'
    obtain ⟨V,hV,rfl⟩:=hpre T' hT'
    have hRV:qx n R≠qx n V:=by
      intro he
      apply hne
      simp only [HF,he]
    exact (Zz (Finset.inter_subset_inter (hsub R) (hsub V))).trans
      (hlin _ (zj.mpr ⟨R,hR,rfl⟩) _ (zj.mpr ⟨V,hV,rfl⟩) hRV)
  · change (∀ R∈F,2≤R.length)→ ∀ i<F.length,∀ j<F.length,
      i≠j→qx n (gg F i)≠qx n (gg F j)
    intro hall i hi j hj hne he
    have hi' :i<B'.length:=by simpa [hF] using hi
    have hj' :j<B'.length:=by simpa [hF] using hj
    have hget (k:Nat) (hk:k<F.length) (hk' :k<B'.length):
        gg F k=zc um B'[k]:=by
      rw [BB hk]
      simp [hF]
    rw [hget i hi hi',hget j hj hj'] at he
    have hKi:B'[i]∈B:=Ux (Ue hi')
    have hKj:B'[j]∈B:=Ux (Ue hj')
    have ht:zc um B'[i]∈F:=by
      rw [hF]
      exact zX.mpr ⟨B'[i],Ue hi',rfl⟩
    have hp:2≤(zc um B'[i]).length:=hall _ ht
    have hz:2≤(qx n (zc um B'[i])).card:=by
      have hf:=hb _ hKi
      have hsl:(zc um B'[i]).Sublist B'[i]:=by rw [QW];exact yn ..
      rw [zF ((qK hf.1).sublist hsl) (fun a ha=>hf.2.1 a (hsl.subset ha))]
      exact hp
    have hk:qx n B'[i]=qx n B'[j]:=by
      by_contra hn
      have hle:=hlin _ (zj.mpr ⟨_,hKi,rfl⟩) _ (zj.mpr ⟨_,hKj,rfl⟩) hn
      have hsj:qx n (zc um B'[i]) ⊆ qx n B'[j]:=by
        rw [he]
        exact hsub B'[j]
      have Kk:=Zz (Um (hsub B'[i]) hsj)
      omega
    have hsub' :B'.Sublist B:=yn ..
    have hnod:(B'.map (qx n)).Nodup:=Qe.sublist (hsub'.map _)
    have hia:i<(B'.map (qx n)).length:=by simpa using hi'
    have hja:j<(B'.map (qx n)).length:=by simpa using hj'
    exact hne ((hnod.getElem_inj_iff (hi:=hia) (hj:=hja)).mp (by simpa using hk))
private lemma Ls {n:Nat} (P:Q2) (u:Vb n)
    (Qe:(P.map (qx n)).Nodup):
    QG P u.val=((qR n P).filter (fun e=>u∈e)).card:=by
  let f:Q1→Nat:=fun e=>Vo e u.val
  let p:Q1→Va:=fun e=>decide (u.val∈e)
  have hmap:=congrArg (Zd f) (Qh P)
  rw [Zl] at hmap
  have hsum (L:Q2):(L.map f).sum=(L.filter p).length:=by
    induction L with
    | nil=>rfl
    | cons e L ih=>
      by_cases he:u.val∈e
      · simp [f,p,he,Vu.mpr he,ih,YH]
      · simp [f,p,he,LM.mpr he,ih]
  change ((zg P.length).map (f ∘ gg P)).sum= _
  rw [hmap,hsum]
  have heq:((qR n P).filter (fun e=>u∈e))=((P.filter p).map (qx n)).toFinset:=by
    ext e
    simp only [zp,yk,zX,ZS,p,
      decide_eq_true_eq]
    constructor
    · rintro ⟨h,hu⟩
      obtain ⟨R,hR,rfl⟩:=zj.mp h
      exact ⟨R,⟨hR,zB.mp hu⟩,rfl⟩
    · rintro ⟨R,⟨hR,hu⟩,rfl⟩
      exact ⟨zj.mpr ⟨R,hR,rfl⟩,zB.mpr hu⟩
  have hs:(P.filter p).Sublist P:=yn ..
  rw [heq,YC (Qe.sublist (hs.map _)),ZU]
lemma WH {n:Nat} {P:Q2} (Qe:(P.map (qx n)).Nodup):
    Hh n P=0↔DE.Dj (qR n P):=by
  classical
  have MG:Hh n P=0↔ ∀ u:Vb n,QG P u.val≤1:=by
    unfold Hh
    rw [MI]
    constructor
    · intro h u
      have hz:=h _ (zX.mpr ⟨u.val,zE.mpr u.isLt,rfl⟩)
      split_ifs at hz<;>omega
    · intro h x hx
      obtain ⟨u,hu,rfl⟩:=zX.mp hx
      exact if_neg (not_lt_of_ge (h ⟨u,zE.mp hu⟩))
  rw [MG]
  simp only [Ls P _ Qe,Finset.card_le_one]
  constructor
  · intro h e he f hf hne
    apply ZI.mpr
    intro u hue huf
    exact hne (h u e (zp.mpr ⟨he,hue⟩) f (zp.mpr ⟨hf,huf⟩))
  · intro h u e he f hf
    obtain ⟨he,hue⟩:=zp.mp he
    obtain ⟨hf,huf⟩:=zp.mp hf
    by_contra hne
    exact ZI.mp (h e he f hf hne) hue huf
end Direct
section Direct
section LA
open Finset
def KO (n:Nat) (R:UW Nat):UW (Vb n):=
  univ.filter (fun u=>u.val∈R)
@[simp] theorem Wc {n:Nat} {R:UW Nat} {u:Vb n}:
    u∈KO n R↔u.val∈R:=by simp [KO]
noncomputable def Hl (n:Nat) (H:UW (UW Nat)):UW (UW (Vb n)):=
  H.image (KO n)
lemma QU {n:Nat} {R:UW Nat} (h: ∀ a∈R,a<n):
    (KO n R).image Fin.val=R:=by
  ext a
  constructor
  · rintro ha
    obtain ⟨u,hu,rfl⟩:=mem_image.mp ha
    exact Wc.mp hu
  · intro ha
    exact mem_image.mpr ⟨⟨a,h a ha⟩,Wc.mpr ha,rfl⟩
lemma JF {n:Nat} {R:UW Nat} (h: ∀ a∈R,a<n):
    (KO n R).card=R.card:=by
  calc
    (KO n R).card=((KO n R).image Fin.val).card:=
      (card_image_of_injective _ Fin.val_injective).symm
    _ =R.card:=congrArg Zu (QU h)
private lemma Qg {n:Nat} {H:UW (UW Nat)}
    (h: ∀ R∈H,∀ a∈R,a<n):Set.InjOn (KO n) H:=by
  intro R hR S hS e
  change R∈H at hR
  change S∈H at hS
  rw [← QU (h R hR),← QU (h S hS),e]
lemma QV {n:Nat} {H:UW (UW Nat)} (h: ∀ R∈H,∀ a∈R,a<n):
    (Hl n H).card=H.card:=card_image_of_injOn (Qg h)
lemma Xo {n:Nat} {H:UW (UW Nat)} (h: ∀ R∈H,∀ a∈R,a<n)
    (k:Nat):
    (Hl n H).filter (fun R=>R.card≤k)=Hl n (H.filter (fun R=>R.card≤k)):=by
  ext X
  simp only [Hl,mem_filter,mem_image]
  constructor
  · rintro ⟨⟨R,hR,rfl⟩,Kk⟩
    exact ⟨R,⟨hR,JF (h R hR) ▸ Kk⟩,rfl⟩
  · rintro ⟨R,⟨hR,Kk⟩,rfl⟩
    exact ⟨⟨R,hR,rfl⟩,by simpa only [JF (h R hR)] using Kk⟩
lemma XL {n:Nat} {H D:UW (UW Nat)}
    (h: ∀ R∈H,∀ a∈R,a<n) (hd:D ⊆ H):
    Hl n (H \ D)=Hl n H \ Hl n D:=by
  ext X
  simp only [Hl,mem_sdiff,mem_image]
  constructor
  · rintro ⟨R,⟨hR,hn⟩,rfl⟩
    refine ⟨⟨R,hR,rfl⟩,?_⟩
    rintro ⟨S,hS,e⟩
    have he:S=R:=Qg h (hd hS) hR e
    exact hn (he ▸ hS)
  · rintro ⟨⟨R,hR,rfl⟩,hn⟩
    exact ⟨R,⟨hR,fun hR' =>hn ⟨R,hR',rfl⟩⟩,rfl⟩
lemma Xp {n:Nat} {H:UW (UW Nat)}
    (h: ∀ R∈H,∀ a∈R,a<n)
    (hl: ∀ R∈H,∀ S∈H,R≠S→(R ∩ S).card≤1):
    ∀ X∈Hl n H,∀ Y∈Hl n H,X≠Y→(X ∩ Y).card≤1:=by
  intro X hX Y hY hne
  obtain ⟨R,hR,rfl⟩:=mem_image.mp hX
  obtain ⟨S,hS,rfl⟩:=mem_image.mp hY
  have hi:KO n R ∩ KO n S=KO n (R ∩ S):=by
    ext u
    simp
  rw [hi,JF (R:=R ∩ S) (fun a ha=>h R hR a (mem_inter.mp ha).1)]
  exact hl R hR S hS (fun hr=>hne (congrArg (KO n) hr))
open Classical in
noncomputable def WK (n:Nat) (H:UW (UW Nat)) (s:Nat):=
  {P:Equiv.Perm (Vb n)//Function.Involutive P∧
    (∀ R∈H,∃ u:Vb n,u.val∈R∧(P u).val∈R∧P u≠u)∧
    (univ.filter (fun u:Vb n=>P u≠u)).card=2*s}
private abbrev Kh (n:Nat):=UW (UW (Vb n))
private def XU {n:Nat} (H M:Kh n) (s:Nat):Prop:=
  (∀ e∈M,∀ f∈M,e≠f→Disjoint e f)∧
  (∀ e∈M,e.card=2∧e ⊆ univ)∧
  (∀ R∈H,∃ e∈M,e ⊆ R)∧M.card=s
private def Kb {n:Nat} (P:Equiv.Perm (Vb n)):UW (Vb n):=
  univ.filter (fun u=>P u≠u)
private noncomputable def Hw {n:Nat} (P:Equiv.Perm (Vb n)):Kh n:=
  (Kb P).image (fun u=>{u,P u})
private theorem JU {n:Nat} {P:Equiv.Perm (Vb n)}
    (hi:Function.Involutive P) {e:UW (Vb n)} {x:Vb n}
    (he:e∈Hw P) (hx:x∈e):P x≠x∧e={x,P x}:=by
  obtain ⟨u,hu,rfl⟩:=mem_image.mp he
  have hne:P u≠u:=by simpa [Kb] using hu
  simp only [mem_insert,mem_singleton] at hx
  rcases hx with rfl | rfl
  · exact ⟨hne,rfl⟩
  · rw [hi u]
    exact ⟨hne.symm,pair_comm _ _⟩
private theorem LL {n:Nat} {P:Equiv.Perm (Vb n)}
    {e:UW (Vb n)} (he:e∈Hw P):e.card=2:=by
  obtain ⟨u,hu,rfl⟩:=mem_image.mp he
  have hne:P u≠u:=by simpa [Kb] using hu
  exact card_pair hne.symm
private theorem Xn {n:Nat} {P:Equiv.Perm (Vb n)}
    (hi:Function.Involutive P): ∀ e∈Hw P,∀ f∈Hw P,
      e≠f→Disjoint e f:=by
  intro e he f hf hne
  refine disjoint_left.mpr (fun x hxe hxf=>hne ?_)
  exact (JU hi he hxe).2.trans (JU hi hf hxf).2.symm
private theorem Xq {n:Nat} {M:Kh n}
    (hd: ∀ e∈M,∀ f∈M,e≠f→Disjoint e f)
    (he: ∀ e∈M,e.card=2):(M.biUnion id).card=2*M.card:=by
  have hh:(M:Set (UW (Vb n))).PairwiseDisjoint id:=hd
  rw [card_biUnion hh]
  calc
    _ = ∑ e∈M,(2:Nat):=sum_congr rfl he
    _ =2*M.card:=by simp [ZG]
private theorem Ba {n:Nat} {P:Equiv.Perm (Vb n)}
    (hi:Function.Involutive P):(Hw P).biUnion id=Kb P:=by
  ext x
  simp only [mem_biUnion,Kb,mem_filter,mem_univ,true_and,id_eq]
  constructor
  · rintro ⟨e,he,hx⟩
    exact (JU hi he hx).1
  · intro hx
    exact ⟨{x,P x},mem_image.mpr ⟨x,by simp [Kb,hx],rfl⟩,by simp⟩
private def JS {n:Nat} (M:Kh n) (x y:Vb n):Prop:=
  y≠x∧{x,y}∈M
open Classical in
private noncomputable def VP {n:Nat} (M:Kh n) (x:Vb n):Vb n:=
  if h: ∃ y,JS M x y then h.choose else x
private theorem XK {n:Nat} {M:Kh n}
    (hd: ∀ e∈M,∀ f∈M,e≠f→Disjoint e f)
    {x y z:Vb n} (hy:JS M x y) (hz:JS M x z):y=z:=by
  classical
  have he:({x,y}:UW (Vb n))={x,z}:=by
    by_contra h
    exact disjoint_left.mp (hd _ hy.2 _ hz.2 h) (by simp:x∈({x,y}:UW (Vb n))) (by simp)
  have hm:y∈({x,z}:UW (Vb n)):=he ▸ (by simp:y∈({x,y}:UW (Vb n)))
  simpa [hy.1] using hm
private theorem QB {n:Nat} {M:Kh n}
    (hd: ∀ e∈M,∀ f∈M,e≠f→Disjoint e f)
    {x y:Vb n} (hy:JS M x y):VP M x=y:=by
  unfold VP
  split
  · rename_i h
    exact XK hd h.choose_spec hy
  · rename_i h
    exact (h ⟨y,hy⟩).elim
private theorem JE {n:Nat} {M:Kh n} {x:Vb n}
    (h:VP M x≠x):JS M x (VP M x):=by
  classical
  by_cases hm: ∃ y,JS M x y
  · simpa only [VP,dif_pos hm] using hm.choose_spec
  · exact (h (by simp only [VP,dif_neg hm])).elim
private theorem Km {n:Nat} {M:Kh n}
    (hd: ∀ e∈M,∀ f∈M,e≠f→Disjoint e f):
    Function.Involutive (VP M):=by
  intro x
  by_cases h:VP M x=x
  · exact (congrArg (VP M) h).trans h
  · have hm:=JE h
    exact QB hd ⟨Ne.symm h,by simpa only [pair_comm x (VP M x)] using hm.2⟩
private noncomputable def Bo {n:Nat} (M:Kh n)
    (hd: ∀ e∈M,∀ f∈M,e≠f→Disjoint e f):Equiv.Perm (Vb n) where
  toFun:=VP M
  invFun:=VP M
  left_inv:=Km hd
  right_inv:=Km hd
private theorem Gm {n:Nat} {M:Kh n}
    (hd: ∀ e∈M,∀ f∈M,e≠f→Disjoint e f) (he: ∀ e∈M,e.card=2):
    Hw (Bo M hd)=M:=by
  ext e
  constructor
  · intro he'
    obtain ⟨x,hx,rfl⟩:=mem_image.mp he'
    change x∈univ.filter (fun u=>VP M u≠u) at hx
    have hm:=(mem_filter.mp hx).2
    exact (JE hm).2
  · intro he'
    obtain ⟨x,y,hxy,rfl⟩:=card_eq_two.mp (he e he')
    have hp:VP M x=y:=QB hd ⟨hxy.symm,he'⟩
    refine mem_image.mpr ⟨x,?_,?_⟩
    · change x∈univ.filter (fun u=>VP M u≠u)
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      rw [hp]
      exact hxy.symm
    · change ({x,VP M x}:UW (Vb n))={x,y}
      rw [hp]
private theorem GJ {n:Nat} {P Q:Equiv.Perm (Vb n)}
    (hp:Function.Involutive P) (hq:Function.Involutive Q)
    (h:Hw P=Hw Q):P=Q:=by
  apply Equiv.ext
  intro x
  have sub: ∀ {A B:Equiv.Perm (Vb n)},Function.Involutive B→
      Hw A=Hw B→A x≠x→B x≠x∧A x=B x:=by
    intro A B hb hab ha
    have he:({x,A x}:UW (Vb n))∈Hw B:=
      hab ▸ mem_image.mpr ⟨x,by simp [Kb,ha],rfl⟩
    obtain ⟨hne,heq⟩:=JU hb he (by simp:x∈({x,A x}:UW (Vb n)))
    have hm:A x∈({x,B x}:UW (Vb n)):=
      heq ▸ (by simp:A x∈({x,A x}:UW (Vb n)))
    exact ⟨hne,by simpa [ha] using hm⟩
  by_cases hpx:P x=x
  · by_cases hqx:Q x=x
    · exact hpx.trans hqx.symm
    · exact ((sub hp h.symm hqx).1 hpx).elim
  · exact (sub hq h hpx).2
private theorem XZ {n:Nat} {P:Equiv.Perm (Vb n)}
    (R:UW Nat):
    (∃ u:Vb n,u.val∈R∧(P u).val∈R∧P u≠u)↔
      ∃ e∈Hw P,e ⊆ KO n R:=by
  constructor
  · rintro ⟨x,hx,hpx,hne⟩
    refine ⟨{x,P x},mem_image.mpr ⟨x,by simp [Kb,hne],rfl⟩,?_⟩
    intro y hy
    simp only [mem_insert,mem_singleton] at hy
    rcases hy with rfl | rfl
    · exact Wc.mpr hx
    · exact Wc.mpr hpx
  · rintro ⟨e,he,hsub⟩
    obtain ⟨x,hx,rfl⟩:=mem_image.mp he
    exact ⟨x,Wc.mp (hsub (by simp)),Wc.mp (hsub (by simp)),
      by simpa [Kb] using hx⟩
theorem JD (n:Nat) (H:UW (UW Nat)) (s:Nat):
    zZ (WK n H s)=
      zZ {M:UW (UW (Vb n))//
        (∀ e∈M,∀ f∈M,e≠f→Disjoint e f)∧
        (∀ e∈M,e.card=2∧e ⊆ univ)∧
        (∀ R∈Hl n H,∃ e∈M,e ⊆ R)∧M.card=s}:=by
  classical
  change zZ (WK n H s)=zZ {M//XU (Hl n H) M s}
  have hc (P:Equiv.Perm (Vb n)) (hi:Function.Involutive P):
      (Kb P).card=2*(Hw P).card:=
    (congrArg Zu (Ba hi)).symm.trans
      (Xq (Xn hi) (fun _ he=>LL he))
  let f:WK n H s→{M//XU (Hl n H) M s}:=fun ⟨P,hi,hh,hs⟩=>
    ⟨Hw P,Xn hi,(fun _ he=>⟨LL he,subset_univ _⟩),
      (fun _ hR=>by
        obtain ⟨R,hRH,rfl⟩:=mem_image.mp hR
        exact (XZ R).mp (hh R hRH)),by
        change (Kb P).card=2*s at hs
        have:=hc P hi
        omega⟩
  apply ZH (Uc f ⟨?_,?_⟩)
  · intro P Q hpq
    apply Za
    exact GJ P.property.1 Q.property.1 (congrArg Zq hpq)
  · rintro ⟨M,hd,he,hh,hs⟩
    let P:=Bo M hd
    have hi:Function.Involutive P:=Km hd
    have hm:Hw P=M:=Gm hd (fun e hm=>(he e hm).1)
    refine ⟨⟨P,hi,?_,?_⟩,?_⟩
    · intro R hR
      apply (XZ R).mpr
      rw [hm]
      exact hh _ (mem_image.mpr ⟨R,hR,rfl⟩)
    · change (Kb P).card=2*s
      rw [hc P hi,hm,hs]
    · exact Za hm
theorem invCount_lt_field (n:Nat) (H:UW (UW Nat)) (s:Nat):
    zZ (WK n H s)<2^(1+n*(n.log2+1)):=by
  classical
  let f:WK n H s→(Vb n→Vb n):=fun p=>p.val
  have hf:Function.Injective f:=by
    intro p q h
    apply Za
    exact Equiv.ext (fun x=>congrFun h x)
  calc
    _ ≤zZ (Vb n→Vb n):=Nat.card_le_card_of_injective f hf
    _ =n^n:=by rw [Nat.card_fun];simp [Zp]
    _ ≤(2^(n.log2+1))^n:=Yb Nat.lt_log2_self.le _
    _ =2^(n*(n.log2+1)):=by rw [← pow_mul,ZG (n.log2+1) n]
    _ < _ :=by
      rw [YH 1,pow_succ]
      have:=pow_pos (by decide:0<(2:Nat)) (n*(n.log2+1))
      omega
end LA
end Direct
section Direct
open DC DC.Alg DC.ki
open DC.Lib.R DC.Lib.ve
open DC.Lib.qC
private lemma JP {xs:UV Nat} {k:Nat} (h: ∀ x∈xs,x≤k):
    xs.sum≤xs.length*k:=by
  induction xs with
  | nil=>simp
  | cons x xs ih=>
    have hx:=h x (by simp)
    have hs:=ih (fun y hy=>h y (by simp [hy]))
    simp only [Zo,Zf,YF,Nat.one_mul]
    omega
private lemma Kz {α β:Type} (f:α→UV β) (xs:UV α) {k:Nat}
    (h: ∀ x∈xs,(f x).length≤k):
    (xs.flatMap f).length≤xs.length*k:=by
  rw [List.length_flatMap]
  have hs:=JP (xs:=xs.map (fun x=>(f x).length)) (k:=k) (by
    intro v hv
    obtain ⟨x,hx,rfl⟩:=zX.mp hv
    exact h x hx)
  simpa only [ZU] using hs
private lemma Jl {α β:Type} (f:α→UV β) (xs:UV α) {k:Nat}
    (h: ∀ x∈xs,k≤(f x).length):
    xs.length*k≤(xs.flatMap f).length:=by
  induction xs with
  | nil=>simp
  | cons x xs ih=>
    have hx:=h x (by simp)
    have hs:=ih (fun y hy=>h y (by simp [hy]))
    simp only [Zx,Zg,Zf,YF,Nat.one_mul]
    omega
lemma WU {S:Q2} {a l v:Nat} (ha:S.length≤a)
    (h: ∀ R∈S,R.length≤l∧ ∀ x∈R,x≤v):
    (zR S).length≤a*(1+2*(l*(v+1))):=by
  have hs:(S.map (fun R=>R.length+R.sum)).sum≤S.length*(l*(v+1)):=by
    have hb: ∀ x∈S.map (fun R=>R.length+R.sum),x≤l*(v+1):=by
      intro x hx
      obtain ⟨R,hR,rfl⟩:=zX.mp hx
      obtain ⟨hl,hv⟩:=h R hR
      have hsum:=JP hv
      have hh:=yz (v+1) hl
      rw [Nat.mul_add,Nat.mul_one] at hh
      omega
    simpa only [ZU] using JP hb
  calc
    (zR S).length≤S.length+2*(S.map (fun R=>R.length+R.sum)).sum:=kp S
    _ ≤S.length+2*(S.length*(l*(v+1))):=by omega
    _ =S.length*(1+2*(l*(v+1))):=by ring
    _ ≤a*(1+2*(l*(v+1))):=yz _ ha
private lemma Ly (m:Nat):
    1≤ m+1∧m+1≤(m+1)^2∧(m+1)^2≤(m+1)^3:=by
  have h₁:1≤ m+1:=by omega
  have h₂:=yz (m+1) h₁
  have h₃:=yz ((m+1)^2) h₁
  refine ⟨h₁,by simpa [pow_two] using h₂,?_⟩
  calc
    (m+1)^2=1*(m+1)^2:=(Nat.one_mul _).symm
    _ ≤(m+1)*(m+1)^2:=h₃
    _ =(m+1)^3:=by ring
private lemma Hq {m:Nat} {S:Q2} (ha:S.length≤(m+1)^2)
    (h: ∀ R∈S,R.length≤4∧ ∀ x∈R,x≤ m):
    (zR S).length≤9*(m+1)^3:=by
  obtain ⟨h₁,_,_⟩:=Ly m
  have hk:1+2*(4*(m+1))≤9*(m+1):=by omega
  calc
    (zR S).length≤(m+1)^2*(1+2*(4*(m+1))):=WU ha h
    _ ≤(m+1)^2*(9*(m+1)):=ZA _ hk
    _ =9*(m+1)^3:=by ring
theorem QM {m n t d:Nat} {four small graph:Q2} {s:Q0}
    (hn:n≤ m) (ht:t≤(m+1)^2) (hd:d≤ m)
    (hf:four.length≤ m) (hs:small.length≤ m) (hg:graph.length≤ m^2)
    (GE: ∀ R∈four,R.length≤4∧ ∀ x∈R,x<n)
    (HY: ∀ R∈small,R.length≤4∧ ∀ x∈R,x<n)
    (hgraph: ∀ e∈graph,e.length=2∧ ∀ x∈e,x<small.length)
    (h:HA n t d four small graph s):s.length≤128*(m+1)^3:=by
  obtain ⟨b,hb,stack,rfl,hstack,Lq⟩:=h
  obtain ⟨h₁,h₂,h₃⟩:=Ly m
  have hg' :=(Yb (show m≤ m+1 by omega) 2)
  have hf' :=Hq (m:=m) (S:=four) (by omega) (fun R hR=>
    ⟨(GE R hR).1,fun x hx=>(Yl ((GE R hR).2 x hx)).trans hn⟩)
  have hs' :=Hq (m:=m) (S:=small) (by omega) (fun R hR=>
    ⟨(HY R hR).1,fun x hx=>(Yl ((HY R hR).2 x hx)).trans hn⟩)
  have hG:=Hq (hg.trans hg') (fun e he=>
    ⟨by rw [(hgraph e he).1];decide,
      fun x hx=>(Yl ((hgraph e he).2 x hx)).trans hs⟩)
  have hSt₀:(zR stack).length≤(m+1)*(1+2*((m+1)*(m+1))):=
    WU (a:=m+1) (l:=m+1) (v:=m) (by omega) fun P hP=>
      ⟨(Lq P hP).1.trans (by omega),fun i hi=>
        (Yl ((Lq P hP).2 i hi)).trans hs⟩
  have hSt:(zR stack).length≤3*(m+1)^3:=by
    calc
      _ ≤(m+1)*(1+2*((m+1)*(m+1))):=hSt₀
      _ =(m+1)+2*(m+1)^3:=by ring
      _ ≤3*(m+1)^3:=by omega
  simp only [Vw,zW,vy,Zf,ZC,Zo,YB]
  omega
lemma WB {n t:Nat} {a:Q2} (ha:Vn n t a)
    {w:Q1} (hw:w∈a):w.length=t∧ ∀ b∈w,b≤1:=by
  obtain ⟨i,hi,hrow⟩:=YM.mp hw
  have hg:gg a i=w:=by
    simpa [gg,qf,Zb hi] using hrow
  have h:=ha.word i (ha.count ▸ hi)
  rwa [hg] at h
theorem LQ {m n t q d r:Nat} {extra base:Q2}
    (hn:n≤ m) (ht:t≤(m+1)^2) (hq:q≤ m) (hd:d≤ m)
    (he:extra.length≤2*m) (hb:base.length≤2*m)
    (QS: ∀ R∈extra,R.length≤4∧ ∀ x∈R,x<n)
    (Xk: ∀ R∈base,R.length≤4∧ ∀ x∈R,x<n)
    (ha:Vn n t (VW n t q d extra base r)):
    (VQ n t q d extra base r).length≤128*(m+1)^3:=by
  obtain ⟨h₁,h₂,h₃⟩:=Ly m
  have hm:2*m≤(m+1)^2:=by
    nlinarith [Zs (m*m)]
  have he' :=Hq (he.trans hm) (fun R hR=>
    ⟨(QS R hR).1,fun x hx=>(Yl ((QS R hR).2 x hx)).trans hn⟩)
  have hb' :=Hq (hb.trans hm) (fun R hR=>
    ⟨(Xk R hR).1,fun x hx=>(Yl ((Xk R hR).2 x hx)).trans hn⟩)
  have hc:Vq n≤ m+1:=by
    unfold Vq
    have:=Nat.div_le_self n 2
    omega
  have ha₀:=WU (l:=(m+1)^2) (v:=1) (ha.count.le.trans hc) (fun w hw=>
    ⟨(WB ha hw).1.le.trans ht,(WB ha hw).2⟩)
  have ha' :(zR (VW n t q d extra base r)).length≤5*(m+1)^3:=by
    calc
      _ ≤(m+1)*(1+2*((m+1)^2*(1+1))):=ha₀
      _ =(m+1)+4*(m+1)^3:=by ring
      _ ≤5*(m+1)^3:=by omega
  have JB:=Vg.Bz q d r
  rw [Vg.MH] at JB
  simp only [VQ,HG,zW,vy,Zf,ZC,Zo,YB]
  omega
lemma QT {n t:Nat} {a:Q2} (ha:Vn n t a):
    (((zg (Vq n)).flatMap fun s=>gg a s).map (fun x=>decide (x≠0))).length=Vq n*t:=by
  rw [ZU]
  calc
    _ =(zg (Vq n)).length*t:=by
      apply Nat.le_antisymm
      · exact Kz _ _ fun s hs=>(ha.word s (zE.mp hs)).1.le
      · exact Jl _ _ fun s hs=>(ha.word s (zE.mp hs)).1.ge
    _ = _ :=by rw [ZK]
lemma KW {m n:Nat} (hn:n≤ m):
    1+n*Vd.width n≤(m+1)^2:=by
  have hw:Vd.width n≤ m+1:=by
    unfold Vd.width
    have:=Nat.log2_le_self n
    omega
  calc
    _ ≤1+m*(m+1):=Nat.add_le_add_left (Yc hn hw) _
    _ ≤(m+1)^2:=by nlinarith [Zs m]
lemma HH (n:Nat) (rows:Q2):
    n≤(Vd.pack n rows).length∧rows.length≤(Vd.pack n rows).length:=by
  have hr:=Jl (Vd.Hc n) rows (k:=1) (by
    intro R _
    simp [Vd.Hc,Vd.bits]<;>omega)
  simp only [Vd.pack,Zg,Yj,Zf,ZC]
  omega
lemma KY (n:Nat) (rows:Q2):(Vx n rows).length≤rows.length:=by
  let sorted:=(zg rows.length).map (fun i=>VD n (gg rows i))
  have h:=Kz
    (fun i=>if ((zg i).map (fun j=>Hr n (gg sorted i) (gg sorted j))).sum=0
      then [gg sorted i] else []) (zg sorted.length) (k:=1) (by
    intro i _
    split_ifs<;>simp)
  simpa only [Vx,VZ,sorted,ZK,ZU,Nat.mul_one] using h
lemma JR (n:Nat) (rows:Q2):(VF n rows).length≤rows.length^2:=by
  unfold VF
  refine (Kz _ _ (k:=rows.length) ?_).trans_eq (by simp [pow_two])
  intro i _
  refine (Kz _ _ (k:=1) ?_).trans_eq (by simp)
  intro j _
  split_ifs<;>simp
private lemma HL (b:Va) (rows:Q2):
    (VA b rows).Sublist rows:=by
  rw [VV]
  exact yn ..
theorem Wy {n d:Nat} {rows:Q2} {s:Q0}
    (hw:Vd.well n rows)
    (hd:d≤(Vd.pack n rows).length):
    let R:=Vx n rows
    let four:=VA UT R
    let small:=VA UU R
    HA n (1+n*Vd.width n) d four small (VF n small) s→
    s.length≤128*((Vd.pack n rows).length+1)^3:=by
  intro R four small h
  obtain ⟨hn,HE⟩:=HH n rows
  have hR:R.length≤(Vd.pack n rows).length:=
    (KY n rows).trans HE
  have hf:four.Sublist R:=HL UT R
  have hs:small.Sublist R:=HL UU R
  have HY:=hs.length_le.trans hR
  have hg:=(JR n small).trans (Yb HY 2)
  have hv:=(HZ (bound:=4) hw).2.2
  refine QM hn (KW hn) hd (hf.length_le.trans hR)
    HY hg (fun row hr=>⟨(hv row (hf.subset hr)).1,(hv row (hf.subset hr)).2.2⟩)
    (fun row hr=>⟨(hv row (hs.subset hr)).1,(hv row (hs.subset hr)).2.2⟩) ?_ h
  intro e he
  obtain ⟨i,hi,j,hj,_,_,rfl⟩:=Hu.mp he
  exact ⟨rfl,by intro x hx;simp at hx;rcases hx with rfl | rfl<;>assumption⟩
theorem QE {n r:Nat} {rows:Q2} {chosen:Q1}
    (hw:Vd.well n rows):
    let R:=Vx n rows
    let four:=VA UT R
    let small:=VA UU R
    let selected:=Vv UT small chosen
    let base:=Vv UU small chosen
    let extra:=four++selected
    let t:=1+n*Vd.width n
    Vn n t (VW n t four.length selected.length extra base r)→
    (VQ n t four.length selected.length extra base r).length≤
      128*((Vd.pack n rows).length+1)^3:=by
  intro R four small selected base extra t ha
  obtain ⟨hn,HE⟩:=HH n rows
  have hR:R.length≤(Vd.pack n rows).length:=
    (KY n rows).trans HE
  have hf:four.Sublist R:=HL UT R
  have hs:small.Sublist R:=HL UU R
  have hd:selected.Sublist R:=(He UT small chosen).trans hs
  have hb:base.Sublist R:=(He UU small chosen).trans hs
  have hq:=hf.length_le.trans hR
  have hsel:=hd.length_le.trans hR
  have Xk:=hb.length_le.trans hR
  have hv:=(HZ (bound:=4) hw).2.2
  have he:extra.length≤2*(Vd.pack n rows).length:=by
    change (four++selected).length≤ _
    rw [Zg]
    omega
  refine LQ hn (KW hn) hq hsel he (by omega) ?_ ?_ ha
  · intro row hr
    change row∈four++selected at hr
    have hm:=(yN.mp hr).elim (fun h=>hf.subset h) (fun h=>hd.subset h)
    exact ⟨(hv row hm).1,(hv row hm).2.2⟩
  · intro row hr
    exact ⟨(hv row (hb.subset hr)).1,(hv row (hb.subset hr)).2.2⟩
lemma Qa {m n t:Nat} {a:Q2} (hn:n≤ m)
    (ht:t≤(m+1)^2) (ha:Vn n t a):
    (((zg (Vq n)).flatMap fun s=>gg a s).map (fun x=>decide (x≠0))).length≤
      (m+1)^3:=by
  have hc:Vq n≤ m+1:=by
    unfold Vq
    have:=Nat.div_le_self n 2
    omega
  rw [QT ha]
  exact (Yc hc ht).trans_eq (by ring)
end Direct
section Direct
open DC DC.Alg DC.ki
open DE
private lemma Jn {α β:Type} {f:α→UZ β} {L:UV α}
    (hn:(L.filterMap f).Nodup) {x y:α} {p:β} (hx:x∈L) (hy:y∈L)
    (hfx:f x=J p) (hfy:f y=J p):x=y:=by
  induction L with
  | nil=>simp at hx
  | cons a L ih=>
    cases ha:f a with
    | none=>
      simp only [ZY,ha,Option.toList_none,Yw] at hn
      have hxs:x∈L:=(Zk.mp hx).resolve_left (by intro h;subst x;simp [ha] at hfx)
      have hys:y∈L:=(Zk.mp hy).resolve_left (by intro h;subst y;simp [ha] at hfy)
      exact ih hn hxs hys
    | some b=>
      simp only [ZY,ha,Ug,YU,List.nodup_cons] at hn
      rcases Zk.mp hx with rfl | hxs
      · rcases Zk.mp hy with rfl | hys
        · rfl
        · have he:b=p:=Option.some.inj (ha.symm.trans hfx)
          exact False.elim (hn.1 (he ▸ Uy.mpr ⟨y,hys,hfy⟩))
      · rcases Zk.mp hy with rfl | hys
        · have he:b=p:=Option.some.inj (ha.symm.trans hfy)
          exact False.elim (hn.1 (he ▸ Uy.mpr ⟨x,hxs,hfx⟩))
        · exact ih hn.2 hxs hys
def Ks (n:Nat) (R:Q1) (d:Nat):UZ (Q4 n):=
  if (Vf R d).isEmpty then Z else J (qR n (Vf R d))
def VI (R:Q1):Nat:=if R.length=4 then 9 else 3
lemma XP {n:Nat} {R:Q1} {d:Nat} {P:Q4 n}
    (hb: ∀ v∈R,v<n) (hn:R.Nodup) (hl:R.length≤4)
    (hd:d<VI R) (hp:Ks n R d=J P):P∈VC (qx n R):=by
  rw [← (Ws hb hn hl).2]
  apply yk.mpr
  exact Uy.mpr ⟨d,zE.mpr hd,hp⟩
lemma QF {n:Nat} {R:Q1} {P:Q4 n}
    (hb: ∀ v∈R,v<n) (hn:R.Nodup) (hl:R.length≤4)
    (hp:P∈VC (qx n R)): ∃! d:Vb (VI R),Ks n R d.val=J P:=by
  obtain ⟨hd,hmain⟩:=Ws hb hn hl
  rw [← hmain,yk] at hp
  obtain ⟨d,hd',hp⟩:=Uy.mp hp
  refine ⟨⟨d,zE.mp hd'⟩,hp,fun e he=> ?_⟩
  apply Fin.ext
  exact Jn hd (zE.mpr e.isLt) hd' he hp
private lemma JH {d i:Nat} (hi:i<(Vk d).length):
    g (gg (Vk d) i) 0<g (gg (Vk d) i) 1:=by
  have hd:d<9:=by
    by_contra h
    have hz:Vk d= []:=by
      simp [Vk,show d≠0 by omega,show d≠1 by omega,show d≠2 by omega,
        show d≠3 by omega,show d≠4 by omega,show d≠5 by omega,show d≠6 by omega,
        show d≠7 by omega,show d≠8 by omega]
    rw [hz] at hi
    simp at hi
  have hi' :i<2:=hi.trans_le (by unfold Vk;split_ifs<;>decide)
  interval_cases d<;>interval_cases i<;>first | decide | (simp [Vk] at hi)
lemma Lb {n:Nat} {R:Q1} {d:Nat}
    (hb: ∀ v∈R,v<n) (hn:R.Nodup):
    ∀ row∈Vf R d,row.length=2∧row.Nodup∧ ∀ v∈row,v<n:=by
  intro row hr
  unfold Vf at hr
  split_ifs at hr with h
  · simp at hr
  obtain ⟨i,hi,rfl⟩:=zX.mp hr
  have hi' :=zE.mp hi
  obtain ⟨h0,h1⟩:=Wo (d:=d) hi'
  let a:=g (gg (Vk d) i) 0
  let b:=g (gg (Vk d) i) 1
  have ha:a<R.length:=h0.trans_le (YG h)
  have hc:b<R.length:=h1.trans_le (YG h)
  have hab:a<b:=JH hi'
  have hua:g R a=R[a]:=by simp [g,qf,Zb ha]
  have hub:g R b=R[b]:=by simp [g,qf,Zb hc]
  have hne:R[a]≠R[b]:=by
    intro he
    have hh:=congrArg Fin.val ((UQ.mp hn) (a₁:=⟨a,ha⟩) (a₂:=⟨b,hc⟩) he)
    exact (Yq hab) hh
  change [g R a,g R b].length=2∧ [g R a,g R b].Nodup∧ ∀ v∈ [g R a,g R b],v<n
  rw [hua,hub]
  simp [hne,hb _ (qn ha),hb _ (qn hc)]
lemma La {n:Nat} {R:Q1} {d:Nat}
    (hb: ∀ v∈R,v<n) (hn:R.Nodup) (hl:R.length≤4) (hd:d<9):
    (qR n (Vf R d)).card=(Vf R d).length:=by
  rw [WN hb hn,Finset.card_map]
  let k:=R.length
  have hlen:(Vf R d).length=(Vf (zg k) d).length:=by
    unfold Vf
    simp only [ZK,k]
    split_ifs<;>simp
  rw [hlen]
  have hk:k≤4:=hl
  change (qR k (Vf (zg k) d)).card= _
  interval_cases k<;>interval_cases d<;>decide
end Direct
section Direct
open DC DC.Alg DC.ki
open DE
open Vg (Vy)
open scoped BigOperators Classical
def HJ (n:Nat) (extra:Q2) {q d:Nat} (r:Vb (Vy q d))
    (i:Vb (q+d)):UZ (Q4 n):=
  Ks n (gg extra i.val) ((Ha q d r i).val)
def VR (n:Nat) (extra:Q2) {q d:Nat} (r:Vb (Vy q d)):
    Vb (q+d)→Q4 n:=
  fun i=>(HJ n extra r i).getD ∅
def VN (n:Nat) (extra:Q2) {q d:Nat} (r:Vb (Vy q d)):Prop:=
  ∀ i,HJ n extra r i=J (VR n extra r i)
lemma Xf {n q d:Nat} {extra:Q2}
    (hlen:extra.length=q+d)
    (HE: ∀ R∈extra,R.length≤4∧R.Nodup∧ ∀ v∈R,v<n)
    (hrad: ∀ i:Vb (q+d),VI (gg extra i.val)=Kf q i.val)
    (F:(Vb (q+d)→Q4 n)→Int):
    (∑ r:Vb (Vy q d),if VN n extra r then F (VR n extra r) else 0)=
      ∑ a∈zq.filter (fun a:Vb (q+d)→Q4 n=>
        ∀ i,a i∈VC (qx n (gg extra i.val))),F a:=by
  classical
  let R (i:Vb (q+d)):=gg extra i.val
  have hrow (i:Vb (q+d)):(R i).length≤4∧(R i).Nodup∧ ∀ v∈R i,v<n:=by
    have hi:i.val<extra.length:=hlen.symm ▸ i.isLt
    apply HE
    simpa [R,gg,qf,hi] using qn hi
  have hmem (r:Vb (Vy q d)) (hr:VN n extra r) (i:Vb (q+d)):
      VR n extra r i∈VC (qx n (R i)):=by
    obtain ⟨hl,hn,hb⟩:=hrow i
    have hd:(Ha q d r i).val<VI (R i):=by
      rw [show VI (R i)=Kf q i.val from hrad i]
      exact (Ha q d r i).isLt
    exact XP hb hn hl hd (hr i)
  have hrank (a:Vb (q+d)→Q4 n) (ha: ∀ i,a i∈VC (qx n (R i))):
      ∃! r:Vb (Vy q d),∀ i,HJ n extra r i=J (a i):=by
    have hlocal (i:Vb (q+d)):
        ∃! k:Vb (VI (R i)),Ks n (R i) k.val=J (a i):=by
      obtain ⟨hl,hn,hb⟩:=hrow i
      exact QF hb hn hl (ha i)
    let k (i:Vb (q+d)):Vb (VI (R i)):=Classical.choose (hlocal i)
    let A:VE q d:=fun i=>⟨(k i).val,hrad i ▸ (k i).isLt⟩
    let e:=Bv q d
    let r:=e.symm A
    have he:e r=A:=e.apply_symm_apply A
    refine ⟨r,?_,?_⟩
    · intro i
      change Ks n (R i) ((e r) i).val=J (a i)
      rw [he]
      exact (Classical.choose_spec (hlocal i)).1
    · intro s hs
      apply e.injective
      rw [he]
      funext i
      apply Fin.ext
      let j:Vb (VI (R i)):=⟨((e s) i).val,(hrad i).symm ▸ ((e s) i).isLt⟩
      have hj:Ks n (R i) j.val=J (a i):=hs i
      have hk:j.val=(k i).val:=congrArg (fun x:Vb (VI (R i))=>x.val)
        ((Classical.choose_spec (hlocal i)).2 j hj)
      exact hk
  rw [← yX]
  refine Finset.sum_bij (fun r _ =>VR n extra r) ?_ ?_ ?_ ?_
  · intro r hr
    exact zp.mpr ⟨Zr _,hmem r (zp.mp hr).2⟩
  · intro r hr s hs heq
    have hv:=(zp.mp hr).2
    have hw:=(zp.mp hs).2
    obtain ⟨t,_,ht⟩:=hrank (VR n extra r) (hmem r hv)
    have hs' : ∀ i,HJ n extra s i=J (VR n extra r i):=by
      intro i
      simpa only [heq] using hw i
    exact (ht r hv).trans (ht s hs').symm
  · intro a ha
    obtain ⟨r,hr,_⟩:=hrank a (zp.mp ha).2
    have heq:VR n extra r=a:=by
      funext i
      simp [VR,hr i]
    have hv:VN n extra r:=by
      intro i
      rw [heq]
      exact hr i
    exact ⟨r,zp.mpr ⟨Zr _,hv⟩,heq⟩
  · intros
    rfl
end Direct
section Direct
open DC DC.Alg DC.ki
open DC.jC DE
open Vg (Vy)
open scoped Classical
private theorem GV (xs:UV Nat):xs.sum=0↔ ∀ a∈xs,a=0:=by
  induction xs with
  | nil=>simp
  | cons a xs ih=>simp [ZR,ih]
lemma Js {extra:Q2} {digits:Q1} {kind:Nat}:
    Vt extra digits kind=0↔
    ∀ i<extra.length,(Vf (gg extra i) (g digits i)).length≠kind:=by
  unfold Vt
  rw [GV]
  constructor
  · intro h i hi he
    have hs:=h _ (zX.mpr ⟨i,zE.mpr hi,rfl⟩)
    rw [if_pos he] at hs
    omega
  · intro h a ha
    obtain ⟨i,hi,rfl⟩:=zX.mp ha
    exact if_neg (h i (zE.mp hi))
lemma Wq {n q d:Nat} {extra:Q2} (hlen:extra.length=q+d) (r:Vb (Vy q d)):
    VN n extra r↔Vt extra (Vm q d r.val) 0=0:=by
  rw [Js]
  constructor
  · intro h i hi MG
    let j:Vb (q+d):=⟨i,hlen ▸ hi⟩
    have hh:=h j
    have hempty:=UM.mp MG
    have he:HJ n extra r j=Z:=by
      change Ks n (gg extra i) (g (Vm q d r.val) i)=Z
      unfold Ks
      rw [hempty]
      rfl
    rw [he] at hh
    cases hh
  · intro h i
    have hi:i.val<extra.length:=by rw [hlen];exact i.isLt
    have hne:=h i.val hi
    let P:=Vf (gg extra i.val) (g (Vm q d r.val) i.val)
    have hP:P.isEmpty=UU:=by
      cases hx:P with
      | nil=>exact False.elim (hne (congrArg Ye hx))
      | cons _ _ =>rfl
    have hsome:HJ n extra r i=J (qR n P):=by
      change (if P.isEmpty then Z else J (qR n P))=J (qR n P)
      simp only [hP,Ut,↓reduceIte]
    simpa [VR,hsome] using hsome
lemma KU {n q d:Nat} {extra:Q2} {r:Vb (Vy q d)}
    (hv:VN n extra r) (i:Vb (q+d)):
    VR n extra r i=qR n (Vf (gg extra i.val) (g (Vm q d r.val) i.val)):=by
  have h:=hv i
  unfold HJ Ks Ha at h
  split_ifs at h
  exact (Option.some.inj h).symm
lemma JK {n:Nat} {extra:Q2} {digits:Q1}
    (QS: ∀ R∈extra,R.Nodup∧ ∀ a∈R,a<n):
    ∀ pair∈HW extra digits,pair.length=2∧pair.Nodup∧ ∀ a∈pair,a<n:=by
  intro pair GH
  obtain ⟨i,hi,hp⟩:=Zt.mp GH
  obtain ⟨hnd,hb⟩:=QS _ (Kj (zE.mp hi))
  exact Lb hb hnd pair hp
lemma Jf {n:Nat} {extra:Q2} {digits:Q1}
    (QS: ∀ R∈extra,R.Nodup∧ ∀ a∈R,a<n):
    qR n (HN n extra digits)=qR n (HW extra digits)∧
    ((HN n extra digits).map (qx n)).Nodup∧
    ∀ e∈HN n extra digits,e.length=2∧ ∀ a∈e,a<n:=by
  obtain ⟨hset,Qe,HE⟩:=HZ (n:=n) (bound:=2)
    (L:=HW extra digits) (fun e he=>let hh:=JK QS e he;⟨hh.1.le,hh.2⟩)
  refine ⟨hset,Qe,fun e he=> ?_⟩
  have Lr:=HE e he
  have hE:qx n e∈qR n (HW extra digits):=hset ▸ (zj.mpr ⟨e,he,rfl⟩)
  obtain ⟨f,hf,hef⟩:=zj.mp hE
  have hF:=JK QS f hf
  have h₁:=zF (qK Lr.2.1) Lr.2.2
  have h₂:=zF hF.2.1 hF.2.2
  refine ⟨?_,Lr.2.2⟩
  rw [← h₁,← hef,h₂,hF.1]
lemma XN {n q d:Nat} {extra:Q2} {r:Vb (Vy q d)}
    (hlen:extra.length=q+d) (hv:VN n extra r)
    (QS: ∀ R∈extra,R.Nodup∧ ∀ a∈R,a<n):
    qR n (HN n extra (Vm q d r.val))=zq.biUnion (VR n extra r):=by
  rw [(Jf QS).1]
  apply Zi
  intro e
  constructor
  · intro he
    obtain ⟨pair,hp,rfl⟩:=zj.mp he
    obtain ⟨i,hi,hp⟩:=Zt.mp hp
    let j:Vb (q+d):=⟨i,hlen ▸ zE.mp hi⟩
    apply Yt.mpr
    use j,Zr _
    rw [KU hv]
    exact zj.mpr ⟨_,hp,rfl⟩
  · intro he
    obtain ⟨i,_,hi⟩:=Yt.mp he
    rw [KU hv] at hi
    obtain ⟨pair,hp,rfl⟩:=zj.mp hi
    have hib:i.val<extra.length:=by rw [hlen];exact i.isLt
    exact zj.mpr ⟨_,Zt.mpr ⟨i.val,zE.mpr hib,hp⟩,rfl⟩
private lemma Lv (k:Nat) (p:Nat→Prop) [DecidablePred p]:
    ((zg k).map (fun i=>if p i then 1 else 0)).sum=((ZL k).filter p).card:=by
  rw [yU]
  induction k with
  | zero=>simp
  | succ k ih=>
    rw [zP,ZQ,Zw,yi,ZE,YD,ih]
lemma Jp {n q d:Nat} {extra:Q2} {r:Vb (Vy q d)}
    (hlen:extra.length=q+d) (hv:VN n extra r)
    (HE: ∀ R∈extra,R.length≤4∧R.Nodup∧ ∀ a∈R,a<n):
    Vt extra (Vm q d r.val) 2=
      (zq.filter fun i:Vb (q+d)=>(VR n extra r i).card=2).card:=by
  classical
  unfold Vt
  rw [hlen,Lv,yU,yU]
  rw [← Ur]
  apply Zj rfl
  intro i _
  rw [KU hv]
  have hib:i.val<extra.length:=by rw [hlen];exact i.isLt
  obtain ⟨hl,hnd,hb⟩:=HE _ (Kj hib)
  have hd:g (Vm q d r.val) i.val<9:=by
    have hh:=(Hx q d r.isLt).2 i.val i.isLt
    unfold Kf at hh
    split_ifs at hh<;>omega
  rw [La hb hnd hl hd]
private lemma BF (k:Nat):((-1:Int)^k)=if k % 2=0 then 1 else -1:=by
  calc
    _ =(-1:Int)^(k % 2+2*(k/2)):=by rw [YE]
    _ =(-1:Int)^(k % 2):=by rw [pow_add,pow_mul];simp
    _ = _ :=by rcases UF k with h|h<;>simp [h]
noncomputable def HV {n m:Nat} (B:Q4 n) (s:Nat) (a:Vb m→Q4 n):Int:=by
  classical
  exact let P:=zq.biUnion a
    if Dj P∧P.card≤ s then (-1:Int)^((zq.filter fun i=>(a i).card=2).card)*
      ((q7 (zq \ P.biUnion id)
        ((B.filter (fun R=> ¬ ∃ e∈P,e ⊆ R)).image (fun R=>R \ P.biUnion id)) (s-P.card)).card:Int)
    else 0
lemma XR {n q d:Nat} {extra base:Q2} (hlen:extra.length=q+d)
    (HE: ∀ R∈extra,R.length≤4∧R.Nodup∧ ∀ a∈R,a<n)
    (r:Vb (Vy q d)) (s:Nat):
    Kn n extra base (Vm q d r.val) s=
      if VN n extra r then HV (qR n base) s (VR n extra r) else 0:=by
  classical
  let digits:=Vm q d r.val
  let P:=HN n extra digits
  let W:=zq.biUnion (VR n extra r)
  by_cases hv:VN n extra r
  · have hc:=(Wq hlen r).mp hv
    have hex: ∀ R∈extra,R.Nodup∧ ∀ a∈R,a<n:=fun R hR=>(HE R hR).2
    have hP:qR n P=W:=XN hlen hv hex
    obtain ⟨_,Qe,hrowsP⟩:=Jf (digits:=digits) hex
    have hpc:P.length=W.card:=(HI (by
      intro i hi j hj hn he
      have hi' :i<(P.map (qx n)).length:=by simpa using hi
      have hj' :j<(P.map (qx n)).length:=by simpa using hj
      apply hn
      apply congrArg Fin.val ((UQ.mp Qe) (a₁:=⟨i,hi'⟩) (a₂:=⟨j,hj'⟩) _)
      simpa [gg,qf,Zb hi,Zb hj] using he)).trans (congrArg Zu hP)
    have hcond:HB n extra digits↔Dj W:=by
      unfold HB
      simp only [show Vt extra digits 0=0 from hc,true_and]
      change Hh n P=0↔Dj W
      rw [WH Qe,hP]
    rw [if_pos hv]
    change Kn n extra base digits s= _
    unfold Kn HV
    by_cases hD:Dj W
    · rw [if_pos (hcond.mpr hD)]
      change _ =if Dj W∧W.card≤ s then _ else 0
      by_cases hs:W.card≤ s
      · rw [if_pos (show Dj W∧W.card≤ s from ⟨hD,hs⟩)]
        change (if Vt extra digits 2 % 2=0 then 1 else -1)*
          (Kp n P.length (VH n P) (VJ P base (VH n P)) s:Int)= _
        rw [← BF,Jp hlen hv HE,Kp,hpc,if_neg (YZ hs),
          WO,QZ hrowsP,hP]
      · rw [if_neg (show ¬(Dj W∧W.card≤ s) from fun h=>hs h.2)]
        change _ *(Kp n P.length (VH n P) (VJ P base (VH n P)) s:Int)= _
        rw [Kp,hpc,if_pos (Nat.lt_of_not_ge hs)]
        simp
    · rw [if_neg (fun h=>hD (hcond.mp h))]
      change 0=if Dj W∧W.card≤ s then _ else 0
      rw [if_neg (fun h=>hD h.1)]
  · have h0: ¬ HB n extra (Vm q d r.val):=fun h=>hv ((Wq hlen r).mpr h.1)
    simp [Kn,h0,hv]
end Direct
section Direct
open DC DC.Alg DC.ki
open DC.jC DE
open Vg (Vy)
lemma Qj {n:Nat} (U:Q3 n) (F:Q4 n) (s:Nat):
    zZ {M:Q4 n//(∀ e∈M,∀ f∈M,e≠f→Disjoint e f)∧
      (∀ e∈M,e.card=2∧e ⊆ U)∧
      (∀ R∈F,∃ e∈M,e ⊆ R)∧M.card=s}=(q7 U F s).card:=by
  rw [← k2]
  apply ZH
  exact Equiv.subtypeEquivRight (fun _ =>by tauto)
lemma Gt {n m:Nat} {extra:Q2} (hlen:extra.length=m):
    (zq.image (fun i:Vb m=>qx n (gg extra i.val)))=qR n extra:=by
  apply Zi
  intro R
  rw [Zn,zj]
  constructor
  · rintro ⟨i,_,rfl⟩
    exact ⟨_,Kj (by rw [hlen];exact i.isLt),rfl⟩
  · rintro ⟨r,hr,rfl⟩
    obtain ⟨i,hi,rfl⟩:=QR hr
    exact ⟨⟨i,by rw [← hlen];exact hi⟩,Zr _,rfl⟩
lemma Lt {n t q d:Nat} {extra base:Q2}
    (hlen:extra.length=q+d)
    (he: ∀ R∈extra,R.length≤4∧R.Nodup∧ ∀ v∈R,v<n)
    (hrad: ∀ i:Vb (q+d),VI (gg extra i.val)=Kf q i.val)
    (hb: ∀ R∈base,R.Pairwise (· < ·)∧(∀ a∈R,a<n)∧R.length≤3)
    (hk:(base.map (qx n)).Nodup)
    (hlin: ∀ R∈qR n base,∀ S∈qR n base,R≠S→(R ∩ S).card≤1):
    let acc:=VW n t q d extra base (Vy q d)
    Vn n t acc∧
    ∀ s<Vq n,VT t (gg acc s)=
      ((q7 zq (qR n base ∪ qR n extra) s).card:ZMod (2^t)):=by
  classical
  have Xk: ∀ R∈qR n base,R ⊆ zq∧R.card≤3:=by
    intro R hR
    obtain ⟨row,hr,rfl⟩:=zj.mp hR
    obtain ⟨hs,hb',hl⟩:=hb row hr
    exact ⟨Finset.subset_univ _,(zF (qK hs) hb').trans_le hl⟩
  let ex (i:Vb (q+d)):=qx n (gg extra i.val)
  have hex: ∀ i,ex i ⊆ zq∧(ex i).card≤4:=by
    intro i
    have hi:i.val<extra.length:=by rw [hlen];exact i.isLt
    obtain ⟨hl,hn,hb⟩:=he _ (Kj hi)
    exact ⟨Finset.subset_univ _,(zF hn hb).trans_le hl⟩
  have hR: ∀ r<Vy q d,HB n extra (Vm q d r)→
      let P:=HN n extra (Vm q d r)
      let um:=VH n P
      let F:=VJ P base um
      ua n (qL n um) (qR n F) ⟨0,0,um,F⟩:=by
    intro r hr _
    exact HP hb hlin hk
  obtain ⟨hf,hv⟩:=Wz (t:=t) hR (Vy q d) le_rfl
  refine ⟨hf,fun s hs=> ?_⟩
  have hsum:(∑ j∈ZL (Vy q d),Kn n extra base (Vm q d j) s:Int)=
      ((q7 zq (qR n base ∪ qR n extra) s).card:Int):=by
    have h904:=(DE.main n (q+d) zq (qR n base) ex Xk hlin hex).2.2 s
    have hformula:((q7 zq (qR n base ∪ qR n extra) s).card:Int)=
        ∑ a∈zq.filter (fun a:Vb (q+d)→Q4 n=> ∀ i,a i∈VC (ex i)),
          HV (qR n base) s a:=by
      have hset:zq.image ex=qR n extra:=Gt hlen
      rw [← hset]
      simpa only [Qj,HV,VC,Dj] using h904
    rw [← Ur]
    simp_rw [XR hlen he]
    rw [Xf hlen he hrad]
    exact hformula.symm
  rw [hv s hs,hsum,Int.cast_natCast]
lemma QY {n t q d:Nat} {extra base:Q2}
    (hlen:extra.length=q+d)
    (he: ∀ R∈extra,R.length≤4∧R.Nodup∧ ∀ v∈R,v<n)
    (hrad: ∀ i:Vb (q+d),VI (gg extra i.val)=Kf q i.val)
    (hb: ∀ R∈base,R.Pairwise (· < ·)∧(∀ a∈R,a<n)∧R.length≤3)
    (hk:(base.map (qx n)).Nodup)
    (hlin: ∀ R∈qR n base,∀ S∈qR n base,R≠S→(R ∩ S).card≤1):
    VK (VQ n t q d extra base (Vy q d))=
      UU::((zg (Vq n)).flatMap
        (fun s=>Vd.bits t (q7 zq (qR n base ∪ qR n extra) s).card)):=by
  obtain ⟨hf,hv⟩:=Lt (t:=t) hlen he hrad hb hk hlin
  rw [Ji,Xm hf hv]
end Direct
section Direct
open DC DC.Alg DC.ki
open Vg (Vy)
lemma Vj.weaken {pre post:Q0→Prop} {k:Nat} {a b:Q0}
    (h:Vj pre k a b) (hh: ∀ s,pre s→post s):Vj post k a b:=by
  induction h with
  | nil=>exact .nil _
  | cons hpre Kl _ ih=>exact .cons (hh _ hpre) Kl ih
def KG (w:Q0):Q0:=(VK w).tail
lemma Vj.index {pre:Q0→Prop} {k:Nat} {a b:Q0} (h:Vj pre k a b):
    KG^[k] a=b∧
    ∀ j<k,pre (KG^[j] a)∧VK (KG^[j] a)=UT::(KG^[j+1] a):=by
  induction h with
  | nil=>exact ⟨rfl,fun _ hj=>(Nat.not_lt_zero _ hj).elim⟩
  | @cons k a next b hpre Kl _ ih=>
    have hn:KG a=next:=by simp [KG,Kl]
    refine ⟨by rw [YN,hn,ih.1],?_⟩
    intro j hj
    cases j with
    | zero=>exact ⟨hpre,by simpa [KG,Kl] using Kl⟩
    | succ j=>
      rw [YN,YN (n:=j+1),hn]
      exact ih.2 j (by omega)
lemma Jq {pre:Q0→Prop} (st:Nat→Q0) (k:Nat)
    (hp: ∀ j<k,pre (st j)) (hs: ∀ j<k,VK (st j)=UT::st (j+1)):
    Vj pre k (st 0) (st k):=by
  induction k with
  | zero=>exact .nil _
  | succ k ih=>
    have h:=ih (fun j hj=>hp j (by omega)) (fun j hj=>hs j (by omega))
    exact h.trans (.cons (hp k (by omega)) (hs k (by omega)) (.nil _))
lemma Bu (n:Nat) (L S:Q2):qR n (L++S)=qR n L ∪ qR n S:=by
  apply Zi
  intro R
  simp only [zj,Zy,yN]
  constructor
  · rintro ⟨v,hL | hS,he⟩
    · exact zw ⟨v,hL,he⟩
    · exact zs ⟨v,hS,he⟩
  · rintro (⟨v,hL,he⟩ | ⟨v,hS,he⟩)
    · exact ⟨v,zw hL,he⟩
    · exact ⟨v,zs hS,he⟩
lemma BW (n:Nat) (rows:Q2):qR n rows=Hl n (rows.map YX).toFinset:=by
  apply Zi
  intro R
  simp only [zj,Hl,Zn,yk,zX]
  have h (r:Q1):qx n r=KO n r.toFinset:=by ext u;simp [zB]
  constructor
  · rintro ⟨row,hr,rfl⟩
    exact ⟨row.toFinset,⟨row,hr,rfl⟩,(h row).symm⟩
  · rintro ⟨_,⟨row,hr,rfl⟩,rfl⟩
    exact ⟨row,hr,h row⟩
lemma JO {n:Nat} {L:Q2}
    (hL: ∀ R∈L,R.length≤4∧R.Pairwise (· < ·)∧ ∀ a∈R,a<n):
    ∀ R∈VA UU L,R.Pairwise (· < ·)∧(∀ a∈R,a<n)∧R.length≤3:=by
  intro R hR
  obtain ⟨hmem,hsel⟩:=ZS.mp (VV UU L ▸ hR)
  obtain ⟨h4,hp,hb⟩:=hL R hmem
  have hne:R.length≠4:=by simpa using hsel
  exact ⟨hp,hb,by omega⟩
lemma Qr {n:Nat} {L:Q2}
    (hL: ∀ R∈L,R.length≤4∧R.Pairwise (· < ·)∧ ∀ a∈R,a<n):
    ∀ R∈VA UT L,R.length=4∧R.Nodup∧ ∀ a∈R,a<n:=by
  intro R hR
  obtain ⟨hmem,hsel⟩:=ZS.mp (VV UT L ▸ hR)
  obtain ⟨_,hp,hb⟩:=hL R hmem
  exact ⟨by simpa using hsel,qK hp,hb⟩
lemma Lg {four selected:Q2}
    (hf: ∀ R∈four,R.length=4) (hs: ∀ R∈selected,R.length≤3):
    ∀ i:Vb (four.length+selected.length),VI (gg (four++selected) i.val)=Kf four.length i.val:=by
  intro i
  by_cases hi:i.val<four.length
  · have hg:gg (four++selected) i.val=four[i.val]:=by
      simp only [gg,qf,UR hi,Zb hi,ZX]
    rw [hg,VI,Kf,if_pos hi,if_pos (hf _ (qn hi))]
  · have hh:four.length≤ i.val:=YG hi
    have hj:i.val-four.length<selected.length:=by have:=i.isLt;omega
    have hg:gg (four++selected) i.val=selected[i.val-four.length]:=by
      simp only [gg,qf,US hh,Zb hj,ZX]
    rw [hg,VI,Kf,if_neg hi,if_neg (by have:=hs _ (qn hj);omega)]
noncomputable def JC (x:Q0):Q0:=
  match Vd.Hf x with
  | []=> []
  | hdr::rows=>
    let n:=hdr.headD 0
    let H:=(rows.map YX).toFinset
    let w:=1+n*Vd.width n
    (zg (Vq n)).flatMap (fun s=>Vd.bits w (zZ (WK n H s)))
lemma XJ {n:Nat} {rows:Q2} (hw:Vd.well n rows):
    JC (Vd.pack n rows)=(zg (Vq n)).flatMap
      (fun s=>Vd.bits (1+n*Vd.width n) (zZ (WK n (rows.map YX).toFinset s))):=by
  have hp:=(Vd.KR (Vd.pack n rows) n rows).mpr ⟨hw,rfl⟩
  simp [JC,hp]
lemma LK {n:Nat} {rows:Q2} (hw:Vd.well n rows):
    let L:=Vx n rows
    let four:=VA UT L
    let small:=VA UU L
    VU (Vd.pack n rows)=
      Vw n (1+n*Vd.width n) 0 four small (VF n small) [[]]:=by
  let x:=Vd.pack n rows
  have hp:=(Vd.KR x n rows).mpr ⟨hw,rfl⟩
  have hn:Vp x=n:=by
    have he:x=Ze n UT++UU::rows.flatMap (Vd.Hc n):=by
      simp [x,Vd.pack,yo]
    simp only [Vp,he]
    rw [UG (by simp),Ui]
    simp
  change VU x= _
  simp [VU,hp,hn,wBit,Vd.width]
set_option maxHeartbeats 1250000 in
lemma successfulTrace {n:Nat} {rows:Q2} (hw:Vd.well n rows):
    let x:=Vd.pack n rows
    let H:=(rows.map YX).toFinset
    let smallSet:=H.filter (fun R=>R.card≤3)
    let q:=H.card-smallSet.card
    ∀ D ⊆ smallSet,(∀ R∈smallSet \ D,∀ S∈smallSet \ D,R≠S→(R ∩ S).card≤1)→
    ∃ k:Nat,∃ st:Nat→Q0,
      st 0=VU x∧
      (∀ j<k,VK (st j)=UT::st (j+1))∧
      VK (st k)=UU::JC x∧
      (∀ j≤k,(st j).length≤128*(x.length+1)^3)∧
      (JC x).length≤128*(x.length+1)^3∧
      k+1≤6*(9^q*3^D.card):=by
  classical
  intro x H smallSet q D hD hlin
  let t:=1+n*Vd.width n
  let L:=Vx n rows
  let four:=VA UT L
  let small:=VA UU L
  let G:=VF n small
  have hH: ∀ R∈H,∀ a∈R,a<n:=by
    intro R hR a ha
    obtain ⟨r,hr,rfl⟩:=zX.mp (yk.mp hR)
    exact (hw r hr).2.2 a (yk.mp ha)
  obtain ⟨hset,Qe,HE⟩:=HZ hw
  have hL:qR n L=Hl n H:=hset.trans (BW n rows)
  have hformat: ∀ R∈L,R.length≤4∧R.Nodup∧ ∀ a∈R,a<n:=fun R hR=>
    ⟨(HE R hR).1,qK (HE R hR).2.1,(HE R hR).2.2⟩
  obtain ⟨HY,GE⟩:=MQ hformat
  have hsmall' :qR n small=Hl n smallSet:=by
    rw [HY,hL,Xo hH]
  have hfourLen:four.length=q:=by
    have hsub:four.Sublist L:=by
      change (VA UT L).Sublist L
      rw [VV]
      exact yn ..
    have hnd:=(hsub.map (qx n)).nodup Qe
    have Mk:(qR n four).card=four.length:=by
      rw [qR,YC hnd,ZU]
    have htot:(qR n L).card=H.card:=by rw [hL,QV hH]
    have hsCard:(qR n small).card=smallSet.card:=by
      rw [hsmall']
      exact QV (fun R hR=>hH R (zp.mp hR).1)
    have hc:=Finset.card_filter_add_card_filter_not (s:=qR n L) (p:=fun R=>R.card≤3)
    rw [← HY,← GE,Mk,hsCard,htot] at hc
    change four.length=H.card-smallSet.card
    omega
  have hD' :D ⊆ H:=fun R hR=>(zp.mp (hD hR)).1
  have hDH:=QV (fun R hR=>hH R (hD' hR))
  have hlin' : ∀ R∈qR n small \ Hl n D,∀ S∈qR n small \ Hl n D,R≠S→(R ∩ S).card≤1:=by
    rw [hsmall',← XL (fun R hR=>hH R (zp.mp hR).1) hD]
    exact Xp (fun R hR=>hH R (zp.mp (Zh.mp hR).1).1) hlin
  have hsSub:small.Sublist L:=by
    change (VA UU L).Sublist L
    rw [VV]
    exact yn ..
  obtain ⟨W,hW,Jy⟩:=Ld ((hsSub.map (qx n)).nodup Qe) hlin'
  have heG: ∀ e∈G,g e 0<small.length∧g e 1<small.length:=by
    intro e he
    obtain ⟨i,hi,j,hj,_,_,rfl⟩:=Hu.mp he
    exact ⟨hi,hj⟩
  obtain ⟨r,hr,P,hnP,hP,hPC,hCP,JB⟩:=Mh (n:=n) (t:=t) (four:=four) (small:=small)
    (fun _ he=>Jr he) heG ⟨W,hW.trans_eq hDH,Jy⟩
  let B:=Vv UU small P
  let selected:=Vv UT small P
  let extra:=four++selected
  let rd:=Vy four.length selected.length
  have hsubB:B.Sublist small:=He UU small P
  have hsubS:selected.Sublist small:=He UT small P
  have hBl:=JL (Kv.mp hCP)
  have hBk:=((hsubB.trans hsSub).map (qx n)).nodup Qe
  have hB: ∀ R∈B,R.Pairwise (· < ·)∧(∀ a∈R,a<n)∧R.length≤3:=
    fun R hR=>JO HE R (List.Sublist.mem hR hsubB)
  have hS: ∀ R∈selected,R.Pairwise (· < ·)∧(∀ a∈R,a<n)∧R.length≤3:=
    fun R hR=>JO HE R (List.Sublist.mem hR hsubS)
  have hEx: ∀ R∈extra,R.length≤4∧R.Nodup∧ ∀ a∈R,a<n:=by
    intro R hR
    rcases yN.mp hR with h | h
    · exact ⟨(Qr HE R h).1.le,(Qr HE R h).2⟩
    · exact ⟨(hS R h).2.2.trans (by decide),qK (hS R h).1,(hS R h).2.1⟩
  have hrad:=Lg (fun R hr=>(Qr HE R hr).1) (fun R hr=>(hS R hr).2.2)
  have hsplit:qR n B ∪ qR n extra=Hl n H:=by
    have hU:=Mg n small P
    have hUF:qR n small ∪ qR n four=qR n L:=by
      rw [HY,GE,Finset.filter_union_filter_not_eq]
    calc
      _ =qR n B ∪ (qR n four ∪ qR n selected):=by change _ ∪ qR n (four++selected)= _;rw [Bu]
      _ =(qR n B ∪ qR n selected) ∪ qR n four:=by ac_rfl
      _ =qR n small ∪ qR n four:=by rw [hU]
      _ = _ :=hUF.trans hL
  have hhalt:VK (VQ n t four.length selected.length extra B rd)=UU::JC x:=by
    have hfin:=QY (n:=n) (t:=t) (q:=four.length) (d:=selected.length)
      (extra:=extra) (base:=B) Zg hEx hrad hB hBk hBl
    rw [show rd=Vy four.length selected.length from rfl,hfin,hsplit,XJ hw]
    congr 1
    apply List.flatMap_congr
    intro s hs
    rw [JD,Qj]
  have hDlen:D.card≤x.length:=by
    have hHL:H.card≤rows.length:=by simpa [H] using List.toFinset_card_le (rows.map YX)
    exact (Zz hD').trans (hHL.trans (HH n rows).2)
  obtain ⟨hacc,_⟩:=Wz (t:=t) (q:=four.length) (d:=selected.length) (extra:=extra) (base:=B)
    (fun _ _ _ =>HP hB hBl hBk) rd le_rfl
  let ok:=fun s:Q0=>s.length≤128*(x.length+1)^3
  have hcover' :Vj ok r (VU x) (VQ n t four.length selected.length extra B 0):=by
    rw [LK hw,MZ]
    exact JB.weaken (fun _ hs=>Wy hw hDlen hs)
  have hfmt (j:Nat) (hj:j≤rd):Vn n t (VW n t four.length selected.length extra B j):=
    (Wz (fun _ _ _ =>HP hB hBl hBk) j hj).1
  have hspace (j:Nat) (hj:j≤rd):ok (VQ n t four.length selected.length extra B j):=
    QE hw (chosen:=P) (hfmt j hj)
  have hp:Vj ok rd (VQ n t four.length selected.length extra B 0)
      (VQ n t four.length selected.length extra B rd):=
    Jq _ _ (fun j hj=>hspace j hj.le) (fun j hj=>MY _ _ _ _ _ _ hj)
  obtain ⟨heq,hst⟩:=(hcover'.trans hp).index
  refine ⟨r+rd,fun j=>KG^[j] (VU x),rfl,fun j hj=>(hst j hj).2,
    by dsimp only;rw [heq];exact hhalt,?_,?_,?_⟩
  · intro j hj
    rcases lt_or_eq_of_le hj with h | rfl
    · exact (hst j h).1
    · dsimp only
      rw [heq]
      exact hspace rd le_rfl
  · have ho:=Ji n t four.length selected.length extra B
    rw [hhalt] at ho
    have he:=List.cons.inj ho |>.2
    rw [he]
    have hb:=Qa (m:=x.length) (HH n rows).1
      (KW (HH n rows).1) hacc
    exact hb.trans (UP _ (by decide:0<(128:Nat)))
  · have hsel:selected.length≤D.card:=by
      change (Vv UT small P).length≤D.card
      rw [LD hP hnP]
      exact hPC
    have hrd:rd≤9^q*3^D.card:=by
      unfold rd Vy
      rw [hfourLen]
      exact ZA _ (Yk (by decide) hsel)
    have hpow:2^D.card≤3^D.card:=Yb (by decide) _
    have hscl:3^D.card≤9^q*3^D.card:=UP _ (by positivity)
    have hh:1≤9^q*3^D.card:=Nat.succ_le_of_lt (Nat.mul_pos (by positivity) (by positivity))
    omega
end Direct
end C
end PEqualNP.Outside.L_lib_905
set_option maxHeartbeats 2000000 in
theorem PEqualNP.Outside.L_lib_905 :
  let bits := fun (w v : Nat) => (List.range w).map (fun j => v.testBit j)
  let width := fun n : Nat => n.log2+1
  let pack := fun (n : Nat) (rows : List (List Nat)) => List.replicate n true ++ [false] ++
    rows.flatMap (fun R => bits 3 R.length ++ R.flatMap (bits (width n)))
  let well := fun (n : Nat) (rows : List (List Nat)) => ∀ R ∈ rows,
    R.length ≤ 4 ∧ R.Nodup ∧ ∀ v ∈ R, v < n
  let linear := fun H : Finset (Finset Nat) => ∀ R ∈ H, ∀ S ∈ H, R ≠ S → (R ∩ S).card ≤ 1
  ∃ (f : List Bool → List Bool) (M : Turing.TM2ComputableAux Bool Bool) (C : Nat),
    (∀ i, Finite (M.tm.Γ i)) ∧
    let runs := fun (x : List Bool) (t : Nat) => Nonempty (Turing.TM2OutputsInTime M.tm
      (x.map M.inputAlphabet.invFun) (some ((f x).map M.outputAlphabet.invFun)) t)
    (∀ x : List Bool, (¬ ∃ n rows, well n rows ∧ pack n rows = x) →
      f x = [] ∧ runs x (C*(x.length+1)^C)) ∧
    ∀ n rows, well n rows →
      let H := (rows.map List.toFinset).toFinset
      let small := H.filter (fun R => R.card ≤ 3)
      let q := H.card-small.card
      let count := fun s : Nat => Nat.card {P : Equiv.Perm (Fin n) // Function.Involutive P ∧
        (∀ R ∈ H, ∃ u : Fin n, u.val ∈ R ∧ (P u).val ∈ R ∧ P u ≠ u) ∧
        (Finset.univ.filter (fun u : Fin n => P u ≠ u)).card = 2*s}
      let x := pack n rows
      let field := 1+n*width n
      (∀ s, count s < 2^field) ∧
      f x = (List.range (n/2+1)).flatMap (fun s => bits field (count s)) ∧
      ∀ D ⊆ small, linear (small \ D) → runs x (C*(x.length+1)^C*9^q*3^D.card) := by
  classical
  dsimp only
  let PL : Polynomial Nat := Polynomial.C 128 * (Polynomial.X + 1)^3
  have hPL (m : Nat) : PL.eval m = 128*(m+1)^3 := by simp [PL]
  obtain ⟨M,c,hFin,hTime⟩ := PEqualNP.Outside.L_lib_905.DC.Lib.qC.qdG.runLinear
    PEqualNP.Outside.L_lib_905.VU PEqualNP.Outside.L_lib_905.VK
    PEqualNP.Outside.L_lib_905.initialRound_poly PEqualNP.Outside.L_lib_905.roundStep_poly PL
  obtain ⟨C,hCost⟩ := PEqualNP.Outside.L_lib_905.absorb_round_cost 6 0 c
  refine ⟨PEqualNP.Outside.L_lib_905.JC,M,C,hFin,?_,?_⟩
  · intro x hx
    have hr := PEqualNP.Outside.L_lib_905.reject_round (x := x) hx
    have hf : PEqualNP.Outside.L_lib_905.JC x = [] := by
      unfold PEqualNP.Outside.L_lib_905.JC
      rw [(PEqualNP.Outside.L_lib_905.Vd.Jo x).mpr hx]
    refine ⟨hf,?_⟩
    rw [hf]
    obtain ⟨h⟩ := hTime x [] 0 (fun _ => []) hr.1.symm
      (fun _ hj => (Nat.not_lt_zero _ hj).elim)
      (by simpa [hr.1] using hr.2)
      (fun _ _ => Nat.zero_le _) (Nat.zero_le _)
    refine ⟨{ h with steps_le_m := h.steps_le_m.trans ?_ }⟩
    simpa using hCost x.length 0 1 (by simp)
  · intro n rows hw
    refine ⟨fun s => PEqualNP.Outside.L_lib_905.invCount_lt_field n _ s,
      PEqualNP.Outside.L_lib_905.XJ hw,?_⟩
    intro D hD hlin
    obtain ⟨k,st,h0,Kl,hend,hspace,hout,hwork⟩ :=
      PEqualNP.Outside.L_lib_905.successfulTrace hw D hD hlin
    let x := PEqualNP.Outside.L_lib_905.Vd.pack n rows
    obtain ⟨h⟩ := hTime x (PEqualNP.Outside.L_lib_905.JC x) k st h0 Kl hend
      (fun j hj => (hPL x.length).symm ▸ hspace j hj) ((hPL x.length).symm ▸ hout)
    refine ⟨{ h with steps_le_m := h.steps_le_m.trans ?_ }⟩
    have hh := hCost x.length k _ (by simpa using hwork)
    simpa [x, PEqualNP.Outside.L_lib_905.Vd.pack,
      PEqualNP.Outside.L_lib_905.Vd.Hc, PEqualNP.Outside.L_lib_905.Vd.bits,
      PEqualNP.Outside.L_lib_905.Vd.width, Nat.mul_assoc] using hh
