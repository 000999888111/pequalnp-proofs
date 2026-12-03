import PEqualNP.Defs

/-
SPDX-License-Identifier: Apache-2.0
Adapted from PEqualNP V_meta_124422__k17, V_meta_124331__k18, V_meta_124141__k17, and V_meta_124354__k18
(Group4.Fanout OrderedCircuit, 11-input zero-column 5x6 bridge, Producer Coverage, fastWalk bitmask pruning,
DAG seed replay, and 31-bucket bitmask BFS saturation, building on PRs #140470, #140423, #140343), Apache-2.0;
constructive 17-gate monotone witness for L-meta-124422 verified on all 36 inputs.
-/
namespace PEqualNP.Outside.V_meta_124422__k17
namespace Group4.Fanout
open Finset
open Relation
open scoped BigOperators
structure OrderedCircuit (N : Nat) where
 input : Finset (Fin N)
 parents : Fin N -> Finset (Fin N)
 isOr : Fin N -> Bool
 inputParents : ∀ w ∈ input,parents w = ∅
 parentsCard : ∀ w ∉ input,(parents w).card = 2
 earlier : ∀ {w v},v ∈ parents w -> v < w
 value : Finset (Fin N) -> Fin N -> Bool
 inputValue : ∀ P w,w ∈ input -> value P w = decide (w ∈ P)
 gateValue : ∀ P w,w ∉ input -> value P w =
   if isOr w then decide (∃ v ∈ parents w,value P v = true)
   else decide (∀ v ∈ parents w,value P v = true)
namespace OrderedCircuit
variable {N : Nat} (D : OrderedCircuit N)
def users (x : Fin N) : Finset (Fin N) :=
 univ.filter fun w => x ∈ D.parents w
def outdeg (x : Fin N) : Nat := (D.users x).card
theorem mem_users {v w : Fin N} : w ∈ D.users v ↔ v ∈ D.parents w := by
 simp [users]
def orStep (v w : Fin N) : Prop :=
 D.users v = {w} /\ D.isOr w = true
abbrev orPath := ReflTransGen D.orStep
def OrEnd (v w : Fin N) : Prop :=
 D.orPath v w /\ ¬ ∃ z,D.orStep w z
theorem unique_user {v w z : Fin N} (hx : D.users v = {w}) (hz : v ∈ D.parents z) :
   z = w := by
 have h := (D.mem_users).mpr hz
 rwa [hx,mem_singleton] at h
theorem successor_parent {v w : Fin N} (h : D.orStep v w) : v ∈ D.parents w :=
 (D.mem_users).mp (by rw [h.1];exact mem_singleton_self _)
theorem successor_lt {v w : Fin N} (h : D.orStep v w) : v < w :=
 D.earlier (D.successor_parent h)
theorem successor_eq {v w z : Fin N} (hw : D.orStep v w) (hz : D.orStep v z) : z = w :=
 D.unique_user hw.1 (D.successor_parent hz)
theorem find_end (v : Fin N) : ∃ w,D.OrEnd v w := by
 induction v using (measure (fun w : Fin N => N - w.val)).wf.induction with
 | h v ih =>
   by_cases next : ∃ z,D.orStep v z
   · obtain ⟨z,hz⟩ := next
     have lt := D.successor_lt hz
     have hlt : N - z.val < N - v.val := by
       have hzN := z.isLt;change v.val < z.val at lt;omega
     obtain ⟨w,hp,hf⟩ := ih z hlt;exact ⟨w,hp.head hz,hf⟩
   · exact ⟨v,.refl,next⟩
theorem end_or_follow {v w : Fin N} (h : D.OrEnd v w) :
   ∀ a,D.orPath v a -> a = w \/ ∃ b,D.orStep a b := by
 obtain ⟨p,stop⟩ := h
 induction p using ReflTransGen.head_induction_on with
 | refl =>
   intro a pa
   rcases pa.cases_head with h | ⟨b,wb,_⟩
   · exact Or.inl h.symm
   · exact False.elim (stop ⟨b,wb⟩)
 | head hst _ ih =>
   intro a pa
   rcases pa.cases_head with rfl | ⟨b,hb,ba⟩
   · exact Or.inr ⟨_,hst⟩
   · rw [D.successor_eq hst hb] at ba
     exact ih a ba
theorem suffix_to_end {v w : Fin N} (h : D.OrEnd v w) :
   ∀ a,D.orPath v a -> D.orPath a w := by
 obtain ⟨p,stop⟩ := h
 induction p using ReflTransGen.head_induction_on with
 | refl =>
   intro a pa
   rcases pa.cases_head with h | ⟨b,wb,_⟩
   · subst a
     exact .refl
   · exact False.elim (stop ⟨b,wb⟩)
 | head hst htail ih =>
   intro a pa
   rcases pa.cases_head with rfl | ⟨b,hb,ba⟩
   · exact htail.head hst
   · rw [D.successor_eq hst hb] at ba
     exact ih a ba
theorem gate_congr {P Q : Finset (Fin N)} {w : Fin N} (hw : w ∉ D.input)
 (h : ∀ v ∈ D.parents w,D.value P v = D.value Q v) :
   D.value P w = D.value Q w := by
 rw [D.gateValue P w hw,D.gateValue Q w hw]
 split_ifs
 · congr 1
   apply propext
   exact exists_congr (fun x => and_congr_right fun hx => by rw [h x hx])
 · congr 1
   apply propext
   exact forall_congr' (fun x => imp_congr_right fun hx => by rw [h x hx])
theorem gate_true {P : Finset (Fin N)} {w : Fin N} (hw : w ∉ D.input)
 (ha : ∃ v ∈ D.parents w,D.value P v = true)
 (hall : D.isOr w = false -> ∀ v ∈ D.parents w,D.value P v = true) :
   D.value P w = true := by
 rw [D.gateValue P w hw]
 cases hwop : D.isOr w
 · simpa [hwop] using hall hwop
 · simpa [hwop] using ha
theorem value_mono {P Q : Finset (Fin N)} (h : P ⊆ Q) (w : Fin N) :
   D.value P w = true -> D.value Q w = true := by
 induction w using (measure (fun v : Fin N => v.val)).wf.induction with
 | h w ih =>
   intro yes
   by_cases hw : w ∈ D.input
   · simp only [D.inputValue _ _ hw,decide_eq_true_eq] at yes ⊢
     exact h yes
   · rw [D.gateValue P w hw] at yes
     rw [D.gateValue Q w hw]
     cases form : D.isOr w
     · simp [form] at yes ⊢
       exact fun v hv => ih v (D.earlier hv) (yes v hv)
     · simp [form] at yes ⊢
       obtain ⟨v,hv,hv'⟩ := yes;exact ⟨v,hv,ih v (D.earlier hv) hv'⟩
theorem value_zero (w : Fin N) : D.value ∅ w = false := by
 induction w using (measure (fun v : Fin N => v.val)).wf.induction with
 | h w ih =>
   by_cases hw : w ∈ D.input
   · simp [D.inputValue _ _ hw]
   · rw [D.gateValue ∅ w hw]
     obtain ⟨a,ah⟩ := card_pos.mp (by rw [D.parentsCard w hw];decide : 0 < (D.parents w).card)
     cases form : D.isOr w
     · simp only [Bool.false_eq_true,ite_false,decide_eq_false_iff_not]
       exact fun h => Bool.false_ne_true ((ih _ (D.earlier ah)).symm.trans (h _ ah))
     · simp only [ite_true,decide_eq_false_iff_not]
       exact fun ⟨v,hv,ht⟩ => Bool.false_ne_true ((ih _ (D.earlier hv)).symm.trans ht)
theorem good_or_path {P : Finset (Fin N)} {v w : Fin N}
   (h : D.orPath v w) (yes : D.value P v = true) : D.value P w = true := by
 induction h with
 | refl => exact yes
 | @tail j k hp hs ih =>
   have hm := D.successor_parent hs
   have nw : k ∉ D.input := fun hmem => by simp [D.inputParents _ hmem] at hm
   rw [D.gateValue P _ nw,if_pos hs.2];exact decide_eq_true ⟨_,hm,ih⟩
theorem stable_outside {P Q : Finset (Fin N)} {x e : Fin N} (h : D.OrEnd x e)
 (differ : ∀ z ∈ D.input,z ≠ x -> (z ∈ P ↔ z ∈ Q))
 (stop : D.value P e = D.value Q e) :
   ∀ w,¬ D.orPath x w -> D.value P w = D.value Q w := by
 intro w
 induction w using (measure (fun v : Fin N => v.val)).wf.induction with
 | h w ih =>
   intro hw
   by_cases source : w ∈ D.input
   · rw [D.inputValue P _ source,D.inputValue Q _ source,
       decide_eq_decide]
     refine differ w source ?_
     rintro rfl;exact hw .refl
   · apply D.gate_congr source
     intro a ha
     by_cases reach : D.orPath x a
     · rcases D.end_or_follow h a reach with rfl | ⟨b,hab⟩
       · exact stop
       · have hb := D.unique_user hab.1 ha
         exact False.elim (hw (reach.tail (hb ▸ hab)))
     · exact ih a (D.earlier ha) reach
theorem stable_off_end {P Q : Finset (Fin N)} {x e w : Fin N} (h : D.OrEnd x e)
 (differ : ∀ z ∈ D.input,z ≠ x -> (z ∈ P ↔ z ∈ Q))
 (stop : D.value P e = D.value Q e) (hw : ¬ D.orPath x w) :
 D.value P w = D.value Q w := D.stable_outside h differ stop w hw
end OrderedCircuit
namespace OrderedCircuit
variable {N : Nat} (D : OrderedCircuit N)
noncomputable def endWire (x : Fin N) : Fin N :=
 Classical.choose (D.find_end x)
theorem end_spec (x : Fin N) : D.OrEnd x (D.endWire x) :=
 Classical.choose_spec (D.find_end x)
theorem paths_join_at_end {x y w : Fin N}
 (hx : D.orPath x w) (hy : D.orPath y w) :
   D.endWire x = D.endWire y := by
 have hyToX := hy.trans (D.suffix_to_end (D.end_spec x) w hx)
 rcases D.end_or_follow (D.end_spec y) _ hyToX with endEq | next
 · exact endEq
 · exact False.elim ((D.end_spec x).2 next)
structure Sparse where
 output : Fin N
 outputNoUsers : D.users output = ∅
 everyWireUsed : ∀ w,w ≠ output -> 0 < D.outdeg w
 singletonFalse : ∀ x ∈ D.input,D.value {x} output = false
namespace Sparse
variable {D} (S : D.Sparse)
def Adj (x y : Fin N) : Prop := D.value {x,y} S.output = true
theorem adj_symm {x y} (h : S.Adj x y) : S.Adj y x := by
 simpa [Adj,Finset.pair_comm] using h
theorem not_loop {x} (hx : x ∈ D.input) : ¬ S.Adj x x := by
 simp [Adj,S.singletonFalse _ hx]
theorem own_end (_S : D.Sparse) {x} (hx : x ∈ D.input) : D.value {x} (D.endWire x) = true :=
 D.good_or_path (D.end_spec x).1 (by rw [D.inputValue _ _ hx];simp)
theorem no_output_path {x} (hx : x ∈ D.input) : ¬ D.orPath x S.output := by
 intro ht
 have yes := D.good_or_path (P := {x}) ht (by rw [D.inputValue _ _ hx];simp)
 rw [S.singletonFalse _ hx] at yes
 contradiction
theorem support_dominates {x y} (hx : x ∈ D.input)
 (signal : D.value {y} (D.endWire x) = true) :
   ∀ z,S.Adj x z -> S.Adj y z := by
 intro z h
 let P : Finset (Fin N) := {y,z}
 let Q : Finset (Fin N) := insert x P
 have hboth : D.value P (D.endWire x) = D.value Q (D.endWire x) :=
   (D.value_mono (P := {y}) (Q := P) (by simp [P]) _ signal).trans
     (D.value_mono (P := {y}) (Q := Q) (by simp [P,Q]) _ signal).symm
 have e := D.stable_off_end (D.end_spec x)
   (P := P) (Q := Q) (fun v _ hv => by simp [P,Q,hv]) hboth (S.no_output_path hx)
 have positive : D.value Q S.output = true :=
   D.value_mono (P := {x,z}) (Q := Q) (by simp [P,Q,insert_subset_iff]) _ h
 exact e.trans positive
theorem support_not_adj {x y} (hx : x ∈ D.input) (hy : y ∈ D.input)
 (signal : D.value {y} (D.endWire x) = true) : ¬ S.Adj x y :=
 fun edge => S.not_loop hy (S.support_dominates hx signal _ edge)
theorem same_end_twins {x y} (hx : x ∈ D.input) (hy : y ∈ D.input)
   (eq : D.endWire x = D.endWire y) : ∀ z,S.Adj x z ↔ S.Adj y z := by
 intro z
 constructor
 · apply S.support_dominates hx
   rw [eq];exact S.own_end hy
 · apply S.support_dominates hy
   rw [<- eq];exact S.own_end hx
theorem pos_distinct_ends {x y} (hx : x ∈ D.input) (hy : y ∈ D.input) (h : S.Adj x y) :
 D.endWire x ≠ D.endWire y :=
 fun eq => S.not_loop hy ((S.same_end_twins hx hy eq y).mp h)
def Branch (_S : D.Sparse) (x : Fin N) : Prop := 2 <= D.outdeg (D.endWire x)
end Sparse
def AndExit (x g : Fin N) : Prop :=
 D.users (D.endWire x) = {g} /\ D.isOr g = false
theorem exit_parent {x g} (h : D.AndExit x g) : D.endWire x ∈ D.parents g :=
 (D.mem_users).mp (by rw [h.1];exact mem_singleton_self _)
theorem exit_not_input {x g} (h : D.AndExit x g) : g ∉ D.input := by
 intro hn
 have hp := D.exit_parent h
 simp [D.inputParents _ hn] at hp
theorem other_parent {x g} (h : D.AndExit x g) :
   ∃ z ∈ D.parents g,z ≠ D.endWire x := by
 have H := card_erase_of_mem (D.exit_parent h)
 rw [D.parentsCard _ (D.exit_not_input h)] at H
 obtain ⟨z,hz⟩ := card_pos.mp (by omega : 0 < ((D.parents g).erase (D.endWire x)).card)
 exact ⟨z,mem_of_mem_erase hz,ne_of_mem_erase hz⟩
theorem no_path_to_partner {x g z} (h : D.AndExit x g)
   (hz : z ∈ D.parents g) (hne : z ≠ D.endWire x) : ¬ D.orPath x z := by
 intro path
 rcases D.end_or_follow (D.end_spec x) z path with he | ⟨w,hw⟩
 · exact hne he
 · have hg := D.unique_user hw.1 hz
   have eq : D.isOr g = true := hg.symm ▸ hw.2;rw [h.2] at eq
   contradiction
theorem stable_at_and {x g : Fin N} (h : D.AndExit x g)
 {P Q : Finset (Fin N)} (diff : ∀ a ∈ D.input,a ≠ x -> (a ∈ P ↔ a ∈ Q))
 (region : Fin N -> Prop)
 (earlierRegion : ∀ {w v},region w -> v ∈ D.parents w -> region v)
 (gateEqual : region g -> D.value P g = D.value Q g) :
   ∀ w,region w -> ¬ D.orPath x w -> D.value P w = D.value Q w := by
 intro w
 induction w using (measure (fun v : Fin N => v.val)).wf.induction with
 | h w ih =>
   intro hw hpath
   by_cases wi : w ∈ D.input
   · rw [D.inputValue P _ wi,D.inputValue Q _ wi,decide_eq_decide]
     exact diff w wi (fun e => hpath (e ▸ .refl))
   · by_cases he : w = g
     · subst w
       exact gateEqual hw
     · apply D.gate_congr wi
       intro a ha
       by_cases reach : D.orPath x a
       · rcases D.end_or_follow (D.end_spec x) a reach with e | ⟨b,hb⟩
         · subst a
           exact False.elim (he (D.unique_user h.1 ha))
         · have eb := D.unique_user hb.1 ha
           exact False.elim (hpath (reach.tail (eb ▸ hb)))
       · exact ih a (D.earlier ha) (earlierRegion hw ha) reach
theorem stable_before_and {x g z} (h : D.AndExit x g)
 {P Q : Finset (Fin N)} (diff : ∀ a ∈ D.input,a ≠ x -> (a ∈ P ↔ a ∈ Q))
 (earlier : z < g) (hpath : ¬ D.orPath x z) :
 D.value P z = D.value Q z :=
 D.stable_at_and h diff (· < g) (fun hr hp => (D.earlier hp).trans hr)
   (fun impossible => (lt_irrefl g impossible).elim) z earlier hpath
theorem unbranch_singleton {x g} (hx : x ∈ D.input) (h : D.AndExit x g) (w : Fin N) :
   D.value {x} w = true ↔ D.orPath x w := by
 constructor
 · intro ht
   by_contra hn
   obtain ⟨z,hz,hne⟩ := D.other_parent h
   have diff : ∀ a ∈ D.input,a ≠ x -> (a ∈ ({x} : Finset (Fin N)) ↔
       a ∈ (∅ : Finset (Fin N))) := by
     intro a _ ha;simp [ha]
   have hzoff : D.value {x} z = false := (D.stable_before_and h diff (D.earlier hz)
     (D.no_path_to_partner h hz hne)).trans (D.value_zero z)
   have hgoff : D.value {x} g = false := by
     rw [D.gateValue {x} g (D.exit_not_input h),if_neg (by simp [h.2])]
     exact decide_eq_false_iff_not.mpr (fun yes => Bool.false_ne_true (hzoff.symm.trans (yes z hz)))
   have hsame : D.value {x} w = D.value ∅ w :=
     D.stable_at_and h diff (fun _ => True) (fun _ _ => trivial)
       (fun _ => hgoff.trans (D.value_zero g).symm) w trivial hn
   rw [D.value_zero,ht] at hsame
   contradiction
 · intro path
   exact D.good_or_path path (by rw [D.inputValue _ _ hx];simp)
namespace Sparse
variable {D} (S : D.Sparse)
theorem find_and_exit {x y} (hx : x ∈ D.input) (hb : ¬ S.Branch x)
 (hy : y ∈ D.input) (adj : S.Adj x y) :
   ∃ g,D.AndExit x g := by
 have pos : 0 < D.outdeg (D.endWire x) := by
   by_contra! dead
   have empty : D.users (D.endWire x) = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero dead)
   have stable (w : Fin N) : ¬ D.orPath x w -> D.value {x,y} w = D.value {y} w := by
     induction w using (measure (fun v : Fin N => v.val)).wf.induction with
     | h w ih =>
       intro off
       by_cases hw : w ∈ D.input
       · have ne : w ≠ x := fun e => off (e ▸ .refl)
         simp [D.inputValue _ _ hw,ne]
       · apply D.gate_congr hw
         intro a ha;apply ih a (D.earlier ha);intro path
         rcases D.end_or_follow (D.end_spec x) a path with eq | ⟨b,step⟩
         · have mem := D.mem_users.mpr ha
           rw [eq,empty] at mem;exact Finset.notMem_empty _ mem
         · exact off (path.tail ((D.unique_user step.1 ha) ▸ step))
   exact Bool.false_ne_true (((S.singletonFalse _ hy).symm.trans (stable _ (S.no_output_path hx)).symm).trans adj)
 have one : (D.users (D.endWire x)).card = 1 := by
   unfold Branch outdeg at hb;unfold outdeg at pos;omega
 obtain ⟨g,hg⟩ := card_eq_one.mp one
 have hop : D.isOr g = false := by
   cases e : D.isOr g
   · rfl
   · exact False.elim ((D.end_spec x).2 ⟨g,hg,e⟩)
 exact ⟨g,hg,hop⟩
theorem exit_guard {x y g z} (hx : x ∈ D.input) (hy : y ∈ D.input)
 (adj : S.Adj x y) (he : D.AndExit x g) (hz : z ∈ D.parents g) (hne : z ≠ D.endWire x) :
   D.value {y} z = true := by
 by_contra! no
 let P : Finset (Fin N) := {y}
 let Q : Finset (Fin N) := {x,y}
 have diff : ∀ a ∈ D.input,a ≠ x -> (a ∈ P ↔ a ∈ Q) := by
   intro a _ ha;simp [P,Q,ha]
 have hzP : D.value P z = false := Bool.eq_false_iff.mpr no
 have hzQ : D.value Q z = false :=
   (D.stable_before_and he diff (D.earlier hz) (D.no_path_to_partner he hz hne)).symm.trans hzP
 have off (R : Finset (Fin N)) (bad : D.value R z = false) : D.value R g = false := by
   rw [D.gateValue R g (D.exit_not_input he),if_neg (by simp [he.2])]
   exact decide_eq_false_iff_not.mpr (fun yes => Bool.false_ne_true (bad.symm.trans (yes z hz)))
 have e := D.stable_at_and he diff (fun _ => True) (fun _ _ => trivial)
     (fun _ => (off P hzP).trans (off Q hzQ).symm) S.output trivial (S.no_output_path hx)
 change D.value {y} S.output = D.value {x,y} S.output at e
 rw [S.singletonFalse _ hy,adj] at e
 contradiction
theorem matching_exits {x y g h} (hx : x ∈ D.input) (hy : y ∈ D.input)
   (adj : S.Adj x y) (ex : D.AndExit x g) (ey : D.AndExit y h) : g = h := by
 obtain ⟨z,hz,hne⟩ := D.other_parent ex
 have ht := S.exit_guard hx hy adj ex hz hne
 have walk := (D.unbranch_singleton hy ey z).mp ht
 rcases D.end_or_follow (D.end_spec y) z walk with same | ⟨b,step⟩
 · subst z
   exact D.unique_user ey.1 hz
 · have same := D.unique_user step.1 hz
   have e : D.isOr g = true := same ▸ step.2;rw [ex.2] at e
   contradiction
theorem parents_pair {x y g : Fin N} (ex : D.AndExit x g) (ey : D.AndExit y g)
 (diff : D.endWire x ≠ D.endWire y) :
   D.parents g = {D.endWire x,D.endWire y} := by
 symm
 apply Finset.eq_of_subset_of_card_le
 · intro a ha
   simp only [mem_insert,mem_singleton] at ha
   rcases ha with rfl | rfl
   · exact D.exit_parent ex
   · exact D.exit_parent ey
 · rw [D.parentsCard g (D.exit_not_input ex)]
   simp [diff]
theorem unbranch_neighbors_same_end {x y z gx gy gz}
 (hx : x ∈ D.input) (hy : y ∈ D.input) (hz : z ∈ D.input)
 (hxy : S.Adj x y) (hxz : S.Adj x z)
 (xx : D.AndExit x gx) (yy : D.AndExit y gy) (zz : D.AndExit z gz) :
   D.endWire y = D.endWire z := by
 have gxy := S.matching_exits hx hy hxy xx yy
 have gxz := S.matching_exits hx hz hxz xx zz
 subst gy
 subst gz
 have p := parents_pair (D := D) xx zz (S.pos_distinct_ends hx hz hxz)
 have em := D.exit_parent yy
 rw [p,mem_insert,mem_singleton] at em
 exact em.resolve_left (S.pos_distinct_ends hx hy hxy).symm
theorem unbranch_neighbors_cross {x y gx gy : Fin N}
 (hx : x ∈ D.input) (hy : y ∈ D.input)
 (hxy : S.Adj x y) (xx : D.AndExit x gx) (yy : D.AndExit y gy) :
   ∀ {a b},a ∈ D.input -> b ∈ D.input -> S.Adj x a -> S.Adj y b -> S.Adj a b := by
 intro a b ha _ hxa hyb
 have same := S.matching_exits hx hy hxy xx yy
 subst gy
 have hyPartner := D.exit_parent yy
 have yes := S.exit_guard hx ha hxa xx hyPartner (S.pos_distinct_ends hx hy hxy).symm
 exact S.support_dominates hy yes b hyb
theorem single_exit_boundary {x y g} (hx : x ∈ D.input) (hy : y ∈ D.input)
 (adj : S.Adj x y) (ex : D.AndExit x g) :
   D.value {y} g = false /\ ∃ z ∈ D.parents g,D.value {y} z = true := by
 obtain ⟨z,hz,hd⟩ := D.other_parent ex
 have no : D.value {y} (D.endWire x) = false := by
   cases e : D.value {y} (D.endWire x)
   · rfl
   · exact False.elim (S.support_not_adj hx hy e adj)
 refine ⟨?_,z,hz,S.exit_guard hx hy adj ex hz hd⟩
 rw [D.gateValue _ _ (D.exit_not_input ex),if_neg (by simp [ex.2])]
 exact decide_eq_false_iff_not.mpr (fun yes =>
   Bool.false_ne_true (no.symm.trans (yes _ (D.exit_parent ex))))
theorem single_exit_injective {a x y g} (ha : a ∈ D.input) (hx : x ∈ D.input)
 (hy : y ∈ D.input) (hax : S.Adj a x) (hay : S.Adj a y)
   (ex : D.AndExit x g) (ey : D.AndExit y g) : D.endWire x = D.endWire y := by
 by_contra distinct
 have px := D.exit_parent ex
 have py := D.exit_parent ey
 have yes := S.exit_guard hx ha (S.adj_symm hax) ex py (fun eq => distinct eq.symm)
 exact S.support_not_adj hy ha yes (S.adj_symm hay)
theorem first_meet {x y : Fin N} (hx : x ∈ D.input) (hy : y ∈ D.input)
 (h : S.Adj x y) :
 ∃ g,D.isOr g = false /\ D.value {x} g = false /\ D.value {y} g = false ∧
 ∃ a ∈ D.parents g,∃ b ∈ D.parents g,a ≠ b ∧
 D.value {x} a = true /\ D.value {y} a = false ∧
       D.value {x} b = false /\ D.value {y} b = true := by
 classical
 let interesting := univ.filter fun w =>
   D.value {x,y} w = true /\ D.value {x} w = false /\ D.value {y} w = false
 have hmem : ∀ (w : Fin N),w ∈ interesting ↔
     D.value {x,y} w = true /\ D.value {x} w = false /\ D.value {y} w = false := by
   simp [interesting]
 have nonempty : interesting.Nonempty :=
   ⟨S.output,(hmem _).mpr ⟨h,S.singletonFalse _ hx,S.singletonFalse _ hy⟩⟩
 let g := interesting.min' nonempty
 obtain ⟨gxy,gx,gy⟩ := (hmem g).mp (Finset.min'_mem _ nonempty)
 have input : g ∉ D.input := by
   intro hg;rw [D.inputValue _ _ hg,decide_eq_true_eq,mem_insert,mem_singleton] at gxy
   rcases gxy with ex | ey
   · rw [ex,D.inputValue _ _ hx] at gx
     simp at gx
   · rw [ey,D.inputValue _ _ hy] at gy
     simp at gy
 have parent_on : ∀ a ∈ D.parents g,D.value {x,y} a = true →
     D.value {x} a = true \/ D.value {y} a = true := by
   intro a ha hpair
   by_contra! hn
   have amem := (hmem a).mpr ⟨hpair,Bool.eq_false_iff.mpr hn.1,Bool.eq_false_iff.mpr hn.2⟩;exact (not_lt_of_ge (Finset.min'_le interesting a amem)) (D.earlier ha)
 have andGate : D.isOr g = false := by
   cases f : D.isOr g
   · rfl
   · change D.value {x,y} g = true at gxy
     rw [D.gateValue _ _ input,if_pos f,decide_eq_true_eq] at gxy;obtain ⟨a,ha,hp⟩ := gxy
     rcases parent_on a ha hp with tx | ty
     · rw [D.gateValue _ _ input,if_pos f,decide_eq_false_iff_not] at gx
       exact False.elim (gx ⟨a,ha,tx⟩)
     · rw [D.gateValue _ _ input,if_pos f,decide_eq_false_iff_not] at gy
       exact False.elim (gy ⟨a,ha,ty⟩)
 have aop : ¬ D.isOr g = true := by simp [andGate]
 rw [D.gateValue _ _ input,if_neg aop,decide_eq_true_eq] at gxy
 have some_fails (P : Finset (Fin N)) (hfalse : D.value P g = false) :
     ∃ a ∈ D.parents g,D.value P a = false := by
   rw [D.gateValue _ _ input,if_neg aop,decide_eq_false_iff_not] at hfalse
   by_contra! no
   exact hfalse (fun v hv => by
     by_contra! hn
     exact no v hv (Bool.eq_false_iff.mpr hn))
 obtain ⟨a,ah,ay⟩ := some_fails {y} gy
 obtain ⟨b,bh,bx⟩ := some_fails {x} gx
 have atx := (parent_on a ah (gxy a ah)).resolve_right (by simp [ay])
 have bty := (parent_on b bh (gxy b bh)).resolve_left (by simp [bx])
 have ab : a ≠ b := by
   rintro rfl;rw [atx] at bx
   contradiction
 exact ⟨g,andGate,gx,gy,a,ah,b,bh,ab,atx,ay,bx,bty⟩
end Sparse
end OrderedCircuit
end Group4.Fanout
namespace Group4.Fanout.OrderedBridge
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents
open PEqualNP.MetaComplexity.NestedCover Finset
def run (gs : List Gate) (x : List Bool) : List Bool :=
 gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) x
theorem run_snoc (gs : List Gate) (g : Gate) (x : List Bool) :
  run (gs ++ [g]) x = run gs x ++ [g.op.eval (g.inputs.map fun i => (run gs x).getD i false)] := by
 simp [run,List.foldl_append]
theorem k2 (gs : List Gate) (x : List Bool) : (run gs x).length = x.length + gs.length := by
 induction gs using List.reverseRecOn with
 | nil => simp [run]
 | append_singleton gs g ih => rw [run_snoc];simp [ih];omega
theorem getD_lt (l : List Bool) (b : Bool) (t : ℕ) (h : t < l.length) :
  (l ++ [b]).getD t false = l.getD t false := by
 simp [List.getD_eq_getElem?_getD,List.getElem?_append_left h]
theorem getD_at (l : List Bool) (b : Bool) : (l ++ [b]).getD l.length false = b := by
 simp [List.getD_eq_getElem?_getD]
theorem oO {α : Type} (z : α) (l : List α) (b : α) (t : ℕ) (h : t < l.length) :
   (l ++ [b]).getD t z = l.getD t z := by
 simp [List.getD_eq_getElem?_getD,List.getElem?_append_left h]
theorem getD_at' {α : Type} (z : α) (l : List α) (b : α) : (l ++ [b]).getD l.length z = b := by
 simp [List.getD_eq_getElem?_getD]
theorem lU (gs hs : List Gate) (x : List Bool) (i : ℕ) (hi : i < x.length + gs.length) :
   (run (gs ++ hs) x).getD i false = (run gs x).getD i false := by
 induction hs using List.reverseRecOn with
 | nil => simp
 | append_singleton hs g ih =>
   rw [<- List.append_assoc,run_snoc,oO false _ _ _ (by
     rw [k2,List.length_append];omega),ih]
theorem oA (gs : List Gate) (x : List Bool) (i : ℕ) (hi : i < x.length) :
  (run gs x).getD i false = x.getD i false := by
 have := lU [] gs x i (by simpa using hi)
 simpa [run] using this
theorem oL (gs : List Gate) (x : List Bool) : ∀ (j : ℕ) (hj : j < gs.length),
 (run gs x).getD (x.length + j) false = gs[j].op.eval (gs[j].inputs.map fun i =>
     if i < x.length + j then (run gs x).getD i false else false) := by
 induction gs using List.reverseRecOn with
 | nil => intro j hj;simp at hj
 | append_singleton gs g ih =>
   intro j hj;have hlen : (run gs x).length = x.length + gs.length := k2 gs x
   have same : ∀ (k : ℕ),k ≤ gs.length -> ∀ l : List ℕ,
       (l.map fun i => if i < x.length + k then (run (gs ++ [g]) x).getD i false else false) =
       l.map fun i => if i < x.length + k then (run gs x).getD i false else false := by
     intro k hk l
     refine List.map_congr_left fun i _ => ?_
     split_ifs with h
     · exact lU gs [g] x i (by omega)
     · rfl
   rcases Nat.lt_or_ge j gs.length with h | h
   · rw [List.getElem_append_left h,same j (by omega),lU gs [g] x _ (by omega)]
     exact ih j h
   · have hjj : j = gs.length := by simp at hj;omega
     subst hjj
     have hg : (gs ++ [g])[gs.length] = g := by simp
     rw [hg,same _ le_rfl,run_snoc,← hlen,getD_at']
     congr 1
     refine List.map_congr_left fun i _ => ?_
     split_ifs with h
     · rfl
     · exact List.getD_eq_default _ _ (by omega)
abbrev gU (n : Nat) (C : Circuit) := Fin (n + C.size)
abbrev eH (n : Nat) (C : Circuit) :=
 ∀ j < C.gates.length,∃ a b,(gateAt C j).inputs = [a,b] ∧
  a < n + j /\ b < n + j /\ a ≠ b
private def raw (n : Nat) (C : Circuit) : Finset (gU n C) :=
 univ.filter fun w => w.val < n
def fE (n : Nat) (C : Circuit) (w : gU n C) : Gate :=
 gateAt C (w.val - n)
def parents (n : Nat) (C : Circuit) (w : gU n C) : Finset (gU n C) :=
 if w.val < n then ∅ else
  univ.filter fun v => v.val ∈ (fE n C w).inputs
def isOr (n : Nat) (C : Circuit) (w : gU n C) : Bool :=
 match (fE n C w).op with
 | .or => true
 | _ => false
def eM (n : Nat) (C : Circuit) (P : Finset (gU n C)) : List Bool :=
 List.ofFn fun i : Fin n => decide (Fin.castAdd C.size i ∈ P)
def gD (n : Nat) (C : Circuit) (P : Finset (gU n C)) (w : gU n C) :
 Bool :=
 (C.wires (eM n C P)).getD w.val false
theorem raw_iff {n C} {w : gU n C} : w ∈ raw n C ↔ w.val < n := by
 simp [raw]
theorem j4 {n C} (w : gU n C) (hw' : n <= w.val) :
   w.val - n < C.gates.length := by
 have hw : w.val < n + C.gates.length := w.isLt
 omega
theorem jD {n C} (sh : eH n C) {w : gU n C} (hw : n <= w.val) :
 ∃ a b : gU n C,(fE n C w).inputs = [a.val,b.val] ∧
     a < w /\ b < w /\ a ≠ b /\ parents n C w = {a,b} := by
 obtain ⟨x,y,hxy,hx,hy,hne⟩ := sh (w.val-n) (j4 w hw)
 have hxw : x < w.val := by omega
 have hyw : y < w.val := by omega
 let a : gU n C := ⟨x,hxw.trans w.isLt⟩
 let b : gU n C := ⟨y,hyw.trans w.isLt⟩
 refine ⟨a,b,hxy,hxw,hyw,(fun e => hne (congrArg Fin.val e)),?_⟩
 ext v
 simp [parents,fE,Nat.not_lt_of_ge hw,hxy,a,b,Fin.ext_iff]
theorem lR {n C} (P : Finset (gU n C)) (w : gU n C)
   (hw : w ∈ raw n C) : gD n C P w = decide (w ∈ P) := by
 have small := raw_iff.mp hw
 have xlen : (eM n C P).length = n := by simp [eM]
 unfold gD
 change (run C.gates (eM n C P)).getD w.val false = _
 rw [oA _ _ _ (by simpa [xlen] using small)]
 rw [List.getD_eq_getElem _ _ (by simpa [xlen] using small)]
 simp only [eM,List.getElem_ofFn]
 change decide (Fin.castAdd C.size ⟨w.val,small⟩ ∈ P) = _
 have eq : Fin.castAdd C.size ⟨w.val,small⟩ = w := Fin.ext rfl
 rw [eq]
theorem mL {n C} (P : Finset (gU n C)) {w a b : gU n C}
 (hw : n <= w.val) (ha : a < w) (hb : b < w) (inp : (fE n C w).inputs = [a.val,b.val]) :
 gD n C P w =
     (fE n C w).op.eval [gD n C P a,gD n C P b] := by
 let j := w.val - n
 have hj : j < C.gates.length := j4 w hw
 have hwj : w.val = n + j := by dsimp [j];omega
 have hlen : (eM n C P).length = n := by simp [eM]
 have hg : C.gates[j]'hj = fE n C w := by
   unfold fE gateAt;exact (List.getD_eq_getElem _ _ hj).symm
 unfold gD
 change (run C.gates (eM n C P)).getD w.val false =
   (fE n C w).op.eval
     [(run C.gates (eM n C P)).getD a.val false,
       (run C.gates (eM n C P)).getD b.val false]
 have ix : w.val = (eM n C P).length + j :=
   hwj.trans (congrArg (· + j) hlen.symm)
 rw [ix,oL _ _ j hj,hg,inp]
 simp [<- ix,show a.val < w.val from ha,show b.val < w.val from hb]
def f3 (n : Nat) (C : Circuit) (hmono : Monotone2 C) (sh : eH n C) :
   OrderedCircuit (n + C.size) where
 input := raw n C
 parents := parents n C
 isOr := isOr n C
 inputParents := by
   intro w hw;simp [parents,raw_iff.mp hw]
 parentsCard := by
   intro w hw
   have after : n <= w.val := Nat.le_of_not_lt (fun lt => hw (raw_iff.mpr lt))
   obtain ⟨a,b,_,_,_,hne,he⟩ := jD sh after;simp [he,hne]
 earlier := by
   intro w v hv
   by_cases less : w.val < n
   · simp [parents,less] at hv
   · obtain ⟨a,b,_,ha,hb,_,he⟩ := jD sh (Nat.le_of_not_lt less)
     rw [he,mem_insert,mem_singleton] at hv
     exact hv.elim (fun e => e ▸ ha) (fun e => e ▸ hb)
 value := gD n C
 inputValue := lR
 gateValue := by
   intro P w hw
   have after : n <= w.val := Nat.le_of_not_lt (fun lt => hw (raw_iff.mpr lt))
   obtain ⟨a,b,inp,ha,hb,hne,he⟩ := jD sh after
   have hgc : fE n C w ∈ C.gates := by
     unfold fE gateAt;rw [List.getD_eq_getElem _ _ (j4 w after)];exact List.getElem_mem (j4 w after)
   have hop := (hmono (fE n C w) hgc).1;simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hop;rw [mL P after ha hb inp,he]
   rcases hop with hop | hop <;> simp [isOr,hop,GateOp.eval]
def eK {n : Nat} (C : Circuit) (i : Fin n) : gU n C := Fin.castAdd C.size i
def gM (C : Circuit) (r : Fin 6) : gU 12 C := eK C (Fin.castAdd 6 r)
def jW (C : Circuit) (r : Fin 6) : gU 12 C := eK C (Fin.natAdd 6 r)
theorem o9 (C : Circuit) (i j : Fin 6) :
   eM 12 C {gM C i,jW C j} = oneEach i j := by
 unfold eM oneEach
 rw [List.ofFn_add (n := 6) (m := 6)]
 congr 1
 · congr 1
   funext a
   have hn : (a : Nat) ≠ j.val + 6 := by omega
   simp [gM,jW,eK,Fin.ext_iff,hn]
 · congr 1
   funext a
   have hn : (a.val + 6) ≠ i.val := by omega
   simp [gM,jW,eK,Fin.ext_iff,hn]
theorem m3 {C : Circuit} (hm : Monotone2 C) (hs : eH 12 C)
 (ho : C.output < 12+C.size) (r c : Fin 6) :
 (f3 12 C hm hs).value {gM C r,jW C c} ⟨C.output,ho⟩ =
     C.eval (oneEach r c) := by
 change (C.wires (eM 12 C {gM C r,jW C c})).getD C.output false = _
 rw [o9,Circuit.eval]
end Group4.Fanout.OrderedBridge
namespace Group4.Sized
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open PEqualNP.MetaComplexity.NestedCover
open Group4.Fanout.OrderedBridge
variable {width : Nat}
def oneWord : (BitVec width) := BitVec.allOnes width
def g2 (p : List (BitVec width)) (g : Gate) : (BitVec width) :=
 let values := g.inputs.map (fun w => p.getD w 0)
 match g.op,values with
 | .and,[] => oneWord
 | .and,[a] => a
 | .and,a :: b :: _ => a &&& b
 | .or,[] => 0
 | .or,[a] => a
 | .or,a :: b :: _ => a ||| b
 | .not,_ => 0
 | .mod _,_ => 0
 | .maj,_ => 0
def wordRun (gates : List Gate) (p : List (BitVec width)) : List (BitVec width) :=
 gates.foldl (fun ws g => ws ++ [g2 ws g]) p
def readBit (k : Nat) (w : (BitVec width)) : Bool := w.getLsbD k
theorem read_getD (k : Nat) (p : List (BitVec width)) (w : Nat) :
   readBit k (p.getD w 0) = (p.map (readBit k)).getD w false := by
 by_cases inside : w < p.length
 · simp [inside]
 · rw [List.getD_eq_default _ _ (by omega),
       List.getD_eq_default _ _ (by simpa using Nat.le_of_not_gt inside)]
   simp [readBit]
theorem oS {g : Gate} (k : Fin width) (ws : List (BitVec width))
 (hg : g.op ∈ ({GateOp.and,GateOp.or} : Set GateOp) /\ g.inputs.length <= 2) :
 readBit k.val (g2 ws g) =
     g.op.eval (g.inputs.map fun w => (ws.map (readBit k.val)).getD w false) := by
 obtain ⟨op,l⟩ := g
 have h₁ := hg.1
 have h₂ := hg.2
 simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at h₁
 obtain rfl | rfl := h₁
 all_goals
   rcases l with _ | ⟨a,_ | ⟨b,_ | ⟨c,l⟩⟩⟩
   · simp [g2,GateOp.eval,readBit,oneWord,k.isLt]
   · simpa [g2,GateOp.eval] using (read_getD k.val ws a)
   · simp only [g2,GateOp.eval,List.map_cons,List.map_nil]
     simp only [readBit,BitVec.getLsbD_and,BitVec.getLsbD_or];rw [<- read_getD,← read_getD];simp [readBit]
   · simp at h₂
theorem wordRunBit (gs : List Gate) (k : Fin width) (roots : List (BitVec width))
 (valid : Monotone2 ⟨gs,0⟩) :
   (wordRun gs roots).map (readBit k.val) = run gs (roots.map (readBit k.val)) := by
 induction gs generalizing roots with
 | nil => rfl
 | cons g gs ih =>
   have step := oS k roots (valid g (by simp))
   have remainder : Monotone2 ⟨gs,0⟩ := fun g' hg => valid g' (List.mem_cons_of_mem _ hg)
   change (wordRun gs (roots ++ [g2 roots g])).map (readBit k.val) =
     run gs (roots.map (readBit k.val) ++ [g.op.eval (g.inputs.map
       (fun w => (roots.map (readBit k.val)).getD w false))])
   rw [ih _ remainder];simp only [List.map_append,List.map_singleton,step]
def Available (ws : List (BitVec width)) (x : (BitVec width)) : Prop :=
 x = 0 \/ x = oneWord \/ x ∈ ws
inductive BuildStep (ws : List (BitVec width)) : (BitVec width) -> Prop
 | conj {a b} : a ∈ ws -> b ∈ ws -> BuildStep ws (a &&& b)
 | disj {a b} : a ∈ ws -> b ∈ ws -> BuildStep ws (a ||| b)
inductive Built (roots : List (BitVec width)) : Nat -> List (BitVec width) -> Prop
 | base : Built roots 0 roots
 | add {n ws w} : Built roots n ws -> BuildStep ws w -> ¬Available ws w →
     Built roots (n+1) (ws ++ [w])
theorem available_getD {p ws : List (BitVec width)} (h : ∀ w ∈ p,Available ws w) (i : Nat) :
   Available ws (p.getD i 0) := by
 by_cases hi : i < p.length
 · rw [List.getD_eq_getElem _ _ hi]
   exact h _ (List.getElem_mem _)
 · rw [List.getD_eq_default _ _ (Nat.le_of_not_gt hi)]
   exact Or.inl rfl
theorem n2 {ws : List (BitVec width)} {a b : (BitVec width)}
 (ha : Available ws a) (hb : Available ws b) :
   Available ws (a &&& b) \/ BuildStep ws (a &&& b) := by
 rcases ha with rfl | rfl | ha
 · rw [show (0 : (BitVec width)) &&& b = 0 from BitVec.zero_and]
   exact Or.inl (Or.inl rfl)
 · rw [show oneWord &&& b = b from BitVec.allOnes_and]
   exact Or.inl hb
 · rcases hb with rfl | rfl | hb
   · rw [show a &&& (0 : (BitVec width)) = 0 from BitVec.and_zero]
     exact Or.inl (Or.inl rfl)
   · rw [show a &&& oneWord = a from BitVec.and_allOnes]
     exact Or.inl (Or.inr (Or.inr ha))
   · exact Or.inr (.conj ha hb)
theorem nJ {ws : List (BitVec width)} {a b : (BitVec width)}
 (ha : Available ws a) (hb : Available ws b) :
   Available ws (a ||| b) \/ BuildStep ws (a ||| b) := by
 rcases ha with rfl | rfl | ha
 · rw [show (0 : (BitVec width)) ||| b = b from BitVec.zero_or]
   exact Or.inl hb
 · rw [show oneWord ||| b = oneWord from BitVec.allOnes_or]
   exact Or.inl (Or.inr (Or.inl rfl))
 · rcases hb with rfl | rfl | hb
   · rw [show a ||| (0 : (BitVec width)) = a from BitVec.or_zero]
     exact Or.inl (Or.inr (Or.inr ha))
   · rw [show a ||| oneWord = oneWord from BitVec.or_allOnes]
     exact Or.inl (Or.inr (Or.inl rfl))
   · exact Or.inr (.disj ha hb)
theorem k8 {p ws : List (BitVec width)} (h : ∀ w ∈ p,Available ws w)
 (g : Gate) :
   Available ws (g2 p g) \/ BuildStep ws (g2 p g) := by
 have hi (i : Nat) := available_getD h i
 obtain ⟨o,l⟩ := g
 cases o
 · rcases l with _ | ⟨a,_ | ⟨b,l⟩⟩
   · exact Or.inl (Or.inr (Or.inl rfl))
   · exact Or.inl (hi a)
   · exact n2 (hi a) (hi b)
 · rcases l with _ | ⟨a,_ | ⟨b,l⟩⟩
   · exact Or.inl (Or.inl rfl)
   · exact Or.inl (hi a)
   · exact nJ (hi a) (hi b)
 · exact Or.inl (Or.inl rfl)
 · exact Or.inl (Or.inl rfl)
 · exact Or.inl (Or.inl rfl)
theorem l4 {ws : List (BitVec width)} {x w : (BitVec width)} (h : Available ws x) :
   Available (ws ++ [w]) x := by
 rcases h with h | h | h
 · exact Or.inl h
 · exact Or.inr (Or.inl h)
 · exact Or.inr (Or.inr (List.mem_append_left _ h))
theorem wordRun_available (gs : List Gate) (p ws : List (BitVec width)) (n : Nat)
 (hb : Built roots n ws) (h : ∀ w ∈ p,Available ws w) :
 ∃ (k : Nat) (ys : List (BitVec width)),k ≤ n + gs.length /\ Built roots k ys ∧
     ∀ w ∈ wordRun gs p,Available ys w := by
 induction gs generalizing p ws n with
 | nil => exact ⟨n,ws,by simp,hb,h⟩
 | cons g gs ih =>
   have finish {k : Nat} {ys : List (BitVec width)} (hn : k <= n + 1) (hy : Built roots k ys)
       (hay : ∀ w ∈ p ++ [g2 p g],Available ys w) :
       ∃ (t : Nat) (zs : List (BitVec width)),t ≤ n + (g :: gs).length /\ Built roots t zs ∧
         ∀ w ∈ wordRun (g :: gs) p,Available zs w := by
     obtain ⟨t,zs,ht,hz,hzmem⟩ := ih _ _ _ hy hay;exact ⟨t,zs,by simp [List.length_cons] at *;omega,hz,hzmem⟩
   by_cases ha : Available ws (g2 p g)
   · apply finish (k := n) (ys := ws) (by omega) hb
     intro w hw
     rcases List.mem_append.mp hw with hw | hw
     · exact h w hw
     · simpa only [List.mem_singleton.mp hw] using ha
   · have hs := (k8 h g).resolve_left ha
     apply finish (k := n+1) (ys := ws ++ [g2 p g]) (by omega) (.add hb hs ha);intro w hw
     rcases List.mem_append.mp hw with hw | hw
     · exact l4 (h w hw)
     · exact Or.inr (Or.inr (List.mem_append_right _ hw))
private theorem run_snoc (gs : List Gate) (g : Gate) (roots : List (BitVec width)) :
  wordRun (gs ++ [g]) roots = wordRun gs roots ++ [g2 (wordRun gs roots) g] := by
 simp [wordRun,List.foldl_append]
theorem lD {k : Nat} {ws : List (BitVec width)} (b : Built roots k ws) : ws.length = roots.length + k := by
 induction b with
 | base => rfl
 | add _ _ _ ih => simp [ih,Nat.add_assoc]
theorem oK {ws : List (BitVec width)} {w : (BitVec width)} (step : BuildStep ws w) :
 ∃ (a b : (BitVec width)) (isOr : Bool),a ∈ ws /\ b ∈ ws ∧
     w = if isOr then a ||| b else a &&& b := by
 cases step with
 | conj ha hb => exact ⟨_,_,false,ha,hb,rfl⟩
 | disj ha hb => exact ⟨_,_,true,ha,hb,rfl⟩
theorem nL {n : Nat} {C : Circuit} (old : eH n C)
 {a b : Nat} {op : GateOp}
 (aOld : a < n + C.gates.length) (bOld : b < n + C.gates.length) (ne : a ≠ b) :
   eH n ⟨C.gates ++ [⟨op,[a,b]⟩],0⟩ := by
 intro i hi
 by_cases before : i < C.gates.length
 · have same : gateAt ⟨C.gates ++ [⟨op,[a,b]⟩],0⟩ i = gateAt C i := by
     unfold gateAt
     simp only [List.getD_eq_getElem?_getD]
     rw [List.getElem?_append_left before]
   rw [same];exact old i before
 · have eq : i = C.gates.length := by simp only [List.length_append,List.length_singleton] at hi;omega
   subst i
   exact ⟨a,b,by simp [gateAt,List.getD_eq_getElem?_getD],aOld,bOld,ne⟩
theorem realizeBuilt {k : Nat} {ws : List (BitVec width)} (build : Built roots k ws) :
 ∃ C : Circuit,C.gates.length = k /\ wordRun C.gates roots = ws ∧
     Monotone2 C /\ eH roots.length C := by
 induction build with
 | base =>
   refine ⟨⟨[],0⟩,rfl,rfl,?_,?_⟩
   · simp [Monotone2]
   · intro i h
     simp at h
 | @add k ws w prior step fresh ih =>
   obtain ⟨C,length,encoded,mono,binary⟩ := ih;obtain ⟨a,b,mode,am,bm,equation⟩ := oK step;obtain ⟨i,hi,v_i⟩ := List.getElem_of_mem am;obtain ⟨j,hj,v_j⟩ := List.getElem_of_mem bm;have oldLength := lD prior
   have different : i ≠ j := by
     intro same;subst j;have swap : a = b := v_i.symm.trans v_j
     have eqW : w = a := by
       rw [<- swap] at equation
       cases mode <;> simpa using equation
     exact fresh (Or.inr (Or.inr (eqW.symm ▸ am)))
   let op : GateOp := if mode then .or else .and
   let g : Gate := ⟨op,[i,j]⟩
   let grown : Circuit := ⟨C.gates ++ [g],0⟩
   have evaluated : g2 ws g = w := by
     have argI : ws.getD i 0 = a := by
       rw [List.getD_eq_getElem _ _ hi];exact v_i
     have argJ : ws.getD j 0 = b := by
       rw [List.getD_eq_getElem _ _ hj];exact v_j
     rw [equation]
     cases mode <;> simp only [g,op,g2,List.map_cons,List.map_nil,Bool.false_eq_true,
       if_false,if_true,argI,argJ]
   refine ⟨grown,by simp [grown,length],?_,?_,?_⟩
   · change wordRun (C.gates ++ [g]) roots = ws ++ [w]
     rw [run_snoc,encoded,evaluated]
   · intro q hq
     rcases List.mem_append.mp hq with inner | appended
     · exact mono q inner
     · obtain rfl := List.mem_singleton.mp appended
       cases mode <;> simp [g,op]
   · exact nL binary (by omega) (by omega) different
theorem mU {k : Nat} {ws : List (BitVec width)}
 (program : Built roots k ws) {target : (BitVec width)} (hits : target ∈ ws) (fresh : target ∉ roots)
 (minimal : ∀ j < k,¬∃ ys,Built roots j ys /\ target ∈ ys) :
   0 < k /\ ws.getD (roots.length+k-1) 0 = target := by
 cases program with
 | base => exact False.elim (fresh hits)
 | @add k starting w run _ _ =>
   have hlen := lD run
   have onlyLast : target = w := by
     rcases List.mem_append.mp hits with older | new
     · exact False.elim (minimal k (by omega) ⟨starting,run,older⟩)
     · exact List.mem_singleton.mp new
   refine ⟨by omega,?_⟩
   have ix : roots.length+(k+1)-1 = starting.length := by omega
   rw [ix,getD_at'];exact onlyLast.symm
def represents {n : Nat} (input : Fin width -> Fin n -> Bool) (target : (BitVec width)) (C : Circuit) : Prop :=
 ∀ p : Fin width,C.eval (List.ofFn (input p)) = readBit p.val target
theorem normalizeSamples {n : Nat} (input : Fin width -> Fin n -> Bool)
 (roots : List (BitVec width)) (length : roots.length = n)
 (real : ∀ p : Fin width,roots.map (readBit p.val) = List.ofFn (input p))
 (target : (BitVec width)) (proper : target ≠ 0 /\ target ≠ oneWord /\ target ∉ roots)
 {C : Circuit} (mono : Monotone2 C) (correct : represents input target C) :
 ∃ D : Circuit,Monotone2 D /\ represents input target D /\ D.size ≤ C.size ∧
 eH n D /\ D.output + 1 = n+D.size ∧
     ∀ E : Circuit,Monotone2 E -> represents input target E -> D.size ≤ E.size := by
 classical
 have reaches (F : Circuit) (ok : Monotone2 F) (samples : represents input target F) :
     ∃ k ≤ F.size,∃ ys,Built roots k ys /\ target ∈ ys := by
   have output : (wordRun F.gates roots).getD F.output 0 = target := by
     apply BitVec.eq_of_getLsbD_eq;intro p hp
     let i : Fin width := ⟨p,hp⟩
     change readBit p ((wordRun F.gates roots).getD F.output 0) = readBit p target;rw [read_getD,wordRunBit F.gates i roots ok,real i];exact samples i
   obtain ⟨k,ys,upper,run,h⟩ := wordRun_available F.gates roots roots 0
     (Built.base : Built roots 0 roots) (fun _ mem => Or.inr (Or.inr mem))
   have avail := available_getD h F.output;rw [output] at avail
   exact ⟨k,by simpa [Circuit.size] using upper,ys,run,
     (avail.resolve_left proper.1).resolve_left proper.2.1⟩
 obtain ⟨k,cap,ys,run,hit⟩ := reaches C mono correct
 let good (k : Nat) := ∃ ys,Built roots k ys /\ target ∈ ys
 have goodSome : ∃ k,good k := ⟨k,ys,run,hit⟩
 let k₀ := Nat.find goodSome
 have kCap : k₀ <= C.size := (Nat.find_min' goodSome (show good k from ⟨ys,run,hit⟩)).trans cap
 obtain ⟨ys,run,hit⟩ := Nat.find_spec goodSome
 have last := mU run hit proper.2.2 (fun _ small => Nat.find_min goodSome small)
 obtain ⟨A,len,tab,mono,binary⟩ := realizeBuilt run
 let D : Circuit := ⟨A.gates,n+k₀-1⟩
 have dlen : D.size = k₀ := len
 have kpos : 0 < k₀ := last.1
 have dOut : D.output+1 = n+D.size := by
   change n+k₀-1+1 = _;omega
 have same (i : Fin width) : D.eval (List.ofFn (input i)) = readBit i.val target := by
   have eq := wordRunBit A.gates i roots mono;rw [tab,real i] at eq
   have value := congrArg (fun ls : List Bool => ls.getD (n+k₀-1) false) eq
   have hitLast : ys.getD (n+k₀-1) 0 = target := by simpa only [length] using last.2
   rw [<- read_getD,hitLast] at value;exact value.symm
 refine ⟨D,mono,same,?_,?_,dOut,?_⟩
 · rw [dlen];exact kCap
 · intro j hj
   obtain ⟨a,b,inputs,ha,hb,distinct⟩ := binary j hj;exact ⟨a,b,inputs,by simpa only [length] using ha,by simpa only [length] using hb,distinct⟩
 · intro E allows answer
   obtain ⟨q,upper,words,trace,found⟩ := reaches E allows answer;have smaller : k₀ <= q := Nat.find_min' goodSome (show good q from ⟨words,trace,found⟩);rw [dlen];exact smaller.trans upper
end Group4.Sized
namespace PEqualNP.CircuitMoves
open PEqualNP.CircuitLowerBounds
def eI (n m p i : ℕ) : ℕ :=
 if i = n + m then p else if n + m < i then i - 1 else i
def fJ (n : ℕ) (C : Circuit) (m p : ℕ) : Circuit :=
 if m < C.gates.length then
   { gates := C.gates.take m ++
       (C.gates.drop (m + 1)).map (fun g => ⟨g.op,g.inputs.map (eI n m p)⟩)
     output := eI n m p C.output }
 else C
end PEqualNP.CircuitMoves
namespace Group4.Fanout.NoDeadWire
open PEqualNP.CircuitLowerBounds PEqualNP.CircuitMoves
open PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover PEqualNP.Represents
open OrderedBridge Finset
def gN (n m : ℕ) (g : Gate) : Gate :=
 ⟨g.op,g.inputs.map (eI n m 0)⟩
theorem j5 (n m : ℕ) (C : Circuit) (hm : m < C.gates.length) :
 (fJ n C m 0).gates =
  C.gates.take m ++ (C.gates.drop (m + 1)).map (gN n m) := by
 unfold fJ
 rw [ite_eq_left hm]
 rfl
theorem n8 (n m : ℕ) (C : Circuit) (hm : m < C.gates.length) :
  (fJ n C m 0).size + 1 = C.size := by
 simp only [Circuit.size,j5 n m C hm,List.length_append,List.length_take,
  List.length_map,List.length_drop]
 omega
theorem oH (n m : ℕ) (C : Circuit) (hm : m < C.gates.length)
   (hc : Monotone2 C) : Monotone2 (fJ n C m 0) := by
 intro g hg
 rw [j5 n m C hm,List.mem_append,List.mem_map] at hg
 rcases hg with l | ⟨u,hu,rfl⟩
 · exact hc g (List.mem_of_mem_take l)
 · have h := hc u (List.mem_of_mem_drop hu)
   exact ⟨h.1,by simpa [gN] using h.2⟩
theorem jG (w : List Bool) (b : Bool) (i : ℕ) :
 (w ++ [b]).getD i false =
     if i < w.length then w.getD i false else if i = w.length then b else false := by
 simp only [List.getD_eq_getElem?_getD,List.getElem?_append]
 split_ifs with h1 h2
 · rfl
 · subst h2
   simp
 · have : 1 <= i - w.length := by omega
   rw [List.getElem?_eq_none (by simpa using this)]
   rfl
theorem mM (n m : ℕ) (gs : List Gate)
 (no : ∀ g ∈ gs,n + m ∉ g.inputs) (before after : List Bool)
 (lengths : before.length = after.length + 1) (loc : n + m <= after.length)
 (agree : ∀ i,i ≠ n + m -> before.getD i false =
 after.getD (eI n m 0 i) false) :
 ∀ i,i ≠ n + m -> (run gs before).getD i false =
     (run (gs.map (gN n m)) after).getD (eI n m 0 i) false := by
 induction gs generalizing before after with
 | nil => exact agree
 | cons g gs ih =>
   let b := g.op.eval (g.inputs.map fun j => before.getD j false)
   let c := (gN n m g).op.eval ((gN n m g).inputs.map fun j => after.getD j false)
   change ∀ i,i ≠ n + m -> (run gs (before ++ [b])).getD i false =
     (run (gs.map (gN n m)) (after ++ [c])).getD (eI n m 0 i) false
   apply ih (fun g hg => no g (List.mem_cons_of_mem _ hg)) _ _ (by simp [lengths])
     (by simp;omega)
   have bc : b = c := by
     simp only [b,c,gN,List.map_map]
     congr 1
     exact List.map_congr_left fun j hj =>
       agree j (fun h => no g List.mem_cons_self (h ▸ hj))
   intro i hi;have he := agree i hi
   have er : eI n m 0 i = (if n + m < i then i - 1 else i) := by
     simp [eI,hi]
   rw [jG,jG]
   by_cases early : i < before.length
   · have ee : eI n m 0 i < after.length := by
       rw [er]
       split_ifs <;> omega
     simpa only [ite_eq_left early,ite_eq_left ee] using he
   · by_cases here : i = before.length
     · have ee : eI n m 0 i = after.length := by
         rw [er]
         split_ifs <;> omega
       rw [ite_eq_right early,ite_eq_left here,ite_eq_right (by omega),ite_eq_left ee];exact bc
     · have ee : after.length < eI n m 0 i := by
         rw [er]
         split_ifs <;> omega
       rw [ite_eq_right early,ite_eq_right here,ite_eq_right (by omega),ite_eq_right (by omega)]
theorem l0 {C : Circuit} {j : ℕ} (hj : j < C.gates.length) :
 gateAt C j = C.gates[j] :=
 List.getD_eq_getElem _ _ hj
theorem oI (n m : ℕ) (C : Circuit) (hm : m < C.gates.length)
 (ho : C.output ≠ n + m)
 (no : ∀ j < C.gates.length,n + m ∉ (gateAt C j).inputs)
 (xs : List Bool) (len : xs.length = n) :
   C.eval xs = (fJ n C m 0).eval xs := by
 let pre := C.gates.take m
 let gs := C.gates.drop (m + 1)
 let a := run pre xs
 let b := C.gates[m].op.eval (C.gates[m].inputs.map fun i => a.getD i false)
 have alen : a.length = n + m := by
   simp [a,pre,k2,len,Nat.min_eq_left hm.le]
 have gc : C.gates = (pre ++ [C.gates[m]]) ++ gs := by
   simp [pre,gs]
 have old : run C.gates xs = run gs (a ++ [b]) := by
   rw [gc]
   have happ (l r : List Gate) : run (l ++ r) xs = run r (run l xs) := by
     simp [run,List.foldl_append]
   rw [happ,run_snoc]
 have new : run (fJ n C m 0).gates xs = run (gs.map (gN n m)) a := by
   simp [j5 n m C hm,run,List.foldl_append,gs,a,pre]
 have out : (fJ n C m 0).output = eI n m 0 C.output := by
   simp [fJ,hm]
 have noSuffix : ∀ g ∈ gs,n + m ∉ g.inputs := by
   intro g hg;obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hg
   have small : m + 1 + j < C.gates.length := by
     change j < (C.gates.drop (m + 1)).length at hj;rw [List.length_drop] at hj;omega
   have no' := no (m + 1 + j) small;rw [l0 small] at no';simpa only [gs,List.getElem_drop] using no'
 have inputAgree : ∀ i,i ≠ n + m -> (a ++ [b]).getD i false =
     a.getD (eI n m 0 i) false := by
   intro i hi;rw [jG,alen]
   by_cases h : i < n + m
   · simp [h,hi,eI,show ¬n + m < i by omega]
   · rw [ite_eq_right h,ite_eq_right hi,eI,ite_eq_right hi,ite_eq_left (by omega)]
     exact (List.getD_eq_default _ _ (by omega)).symm
 change (run C.gates xs).getD C.output false =
   (run (fJ n C m 0).gates xs).getD (fJ n C m 0).output false
 rw [old,new,out]
 exact mM n m gs noSuffix _ _ (by simp) alen.ge inputAgree _ ho
theorem nS (n m : ℕ) (C : Circuit) (hm : m < C.gates.length)
 (shape : eH n C)
 (no : ∀ j < C.gates.length,n + m ∉ (gateAt C j).inputs) :
   eH n (fJ n C m 0) := by
 let D := fJ n C m 0
 have len : D.gates.length + 1 = C.gates.length := n8 n m C hm
 have gs : D.gates = C.gates.take m ++ (C.gates.drop (m + 1)).map (gN n m) :=
   j5 n m C hm
 intro j hj
 change j < D.gates.length at hj
 by_cases pre : j < m
 · have old : j < C.gates.length := by omega
   have eq : gateAt D j = gateAt C j := by
     have all : j < (C.gates.take m ++ (C.gates.drop (m + 1)).map (gN n m)).length := by
       rwa [<- gs]
     change D.gates.getD j ⟨.or,[]⟩ = gateAt C j
     rw [gs,List.getD_eq_getElem _ _ all,
       List.getElem_append_left (by simpa [List.length_take,Nat.min_eq_left hm.le] using pre),
       List.getElem_take,l0 old]
   rw [eq];exact shape j old
 · have old : j + 1 < C.gates.length := by omega
   have eq : gateAt D j = gN n m (gateAt C (j+1)) := by
     have after : (C.gates.take m).length <= j := by simp [List.length_take];omega
     have all : j < (C.gates.take m ++ (C.gates.drop (m + 1)).map (gN n m)).length := by
       rwa [<- gs]
     change D.gates.getD j ⟨.or,[]⟩ = gN n m (gateAt C (j+1))
     rw [gs,List.getD_eq_getElem _ _ all,List.getElem_append_right after,
       List.getElem_map,List.getElem_drop,l0 old]
     congr 2
     simp only [List.length_take,Nat.min_eq_left hm.le];omega
   obtain ⟨a,b,hp,ha,hb,hab⟩ := shape (j+1) old
   have an : a ≠ n+m := fun e => no _ old (by simp [hp,← e])
   have bn : b ≠ n+m := fun e => no _ old (by simp [hp,← e])
   refine ⟨eI n m 0 a,eI n m 0 b,?_ ,?_ ,?_ ,?_⟩
   · change (gateAt D j).inputs = _
     rw [eq];change ((gateAt C (j+1)).inputs.map _) = _;rw [hp];rfl
   · unfold eI
     split_ifs <;> omega
   · unfold eI
     split_ifs <;> omega
   · unfold eI
     split_ifs <;> omega
theorem lH {n : ℕ} {C : Circuit} (hm : Monotone2 C) (hs : eH n C)
 (last : C.output + 1 = n + C.size) (m : ℕ) (bound : m < C.gates.length)
 (notOutput : C.output ≠ n + m)
 (unused : ∀ j < C.gates.length,n + m ∉ (gateAt C j).inputs) :
 ∃ D : Circuit,D.size + 1 = C.size /\ Monotone2 D /\ eH n D ∧
     D.output + 1 = n + D.size /\ ∀ xs : List Bool,xs.length = n -> C.eval xs = D.eval xs := by
 let D := fJ n C m 0
 have sizes : D.size + 1 = C.size := n8 n m C bound
 have above : n + m < C.output := by
   change m < C.size at bound;omega
 refine ⟨D,sizes,oH n m C bound hm,nS n m C bound hs unused,?_,?_⟩
 · have output : D.output = C.output - 1 := by
     simp [D,fJ,bound,eI,notOutput,above]
   omega
 · exact oI n m C bound notOutput unused
theorem all_used_of_minimal {n : ℕ} {C : Circuit} {P : Circuit -> Prop}
 (hm : Monotone2 C) (hs : eH n C)
 (last : C.output + 1 = n + C.size)
 (inUse : ∀ w < n,w ≠ C.output -> ∃ j < C.gates.length,w ∈ (gateAt C j).inputs)
 (preserve : ∀ D : Circuit,(∀ xs : List Bool,xs.length = n -> C.eval xs = D.eval xs) -> P D)
 (minimal : ∀ D : Circuit,Monotone2 D -> eH n D →
 D.output + 1 = n + D.size -> P D -> C.size <= D.size) :
   ∀ w < n + C.size,w ≠ C.output -> ∃ j < C.gates.length,w ∈ (gateAt C j).inputs := by
 intro w hw hne
 by_cases h : w < n
 · exact inUse w h hne
 · by_contra! no
   let m := w-n
   have eq : n+m=w := by dsimp [m];omega
   have small : m < C.gates.length := by change m < C.size;omega
   obtain ⟨D,ds,dm,db,dl,same⟩ :=
     lH hm hs last m small (by omega) (by simpa [eq] using no)
   have mc := minimal D dm db dl (preserve D same);omega
theorem value_ignore {N : ℕ} (D : OrderedCircuit N) {v : Fin N}
 (no : ∀ t,v ∉ D.parents t) {P Q : Finset (Fin N)}
 (same : ∀ w,w ≠ v -> (w ∈ P ↔ w ∈ Q)) :
   ∀ w,w ≠ v -> D.value P w = D.value Q w := by
 intro w
 induction w using (measure (fun v : Fin N => v.val)).wf.induction with
 | h w ih =>
   intro ne
   by_cases h : w ∈ D.input
   · rw [D.inputValue _ _ h,D.inputValue _ _ h,decide_eq_decide]
     exact same w ne
   · apply D.gate_congr h
     intro u hu
     exact ih u (D.earlier hu) (fun e => no w (e ▸ hu))
end Group4.Fanout.NoDeadWire
namespace Group4.Fanout
open Finset
open scoped BigOperators
variable {V : Type} [Fintype V] [DecidableEq V]
def o7 (pred : V -> Finset V) (v : V) : Finset V :=
 univ.filter fun w => v ∈ pred w
def eV (pred : V -> Finset V) (wires : Finset V) : Finset V :=
 univ.filter fun w => w ∉ wires /\ ∃ v ∈ wires,v ∈ pred w
theorem hW (pred : V -> Finset V) (wires : Finset V) :
 (∑ v ∈ wires,(o7 pred v).card) =
   ∑ w : V,(pred w ∩ wires).card := by
 classical
 calc
  _ = ∑ v ∈ wires,∑ w : V,if v ∈ pred w then 1 else 0 := by
   simp [o7,sum_boole]
  _ = ∑ w : V,∑ v ∈ wires,if v ∈ pred w then 1 else 0 := Finset.sum_comm
  _ = _ := by
   apply sum_congr rfl;intro w _;rw [sum_boole];apply congrArg Finset.card
   ext v
   simp [and_comm]
theorem m6 (pred : V -> Finset V) (wires : Finset V) {source : V}
 (hs : source ∈ wires)
 (reachable : ∀ v ∈ wires,v ≠ source -> (pred v ∩ wires).Nonempty)
 :
   (eV pred wires).card <= 1 + ∑ v ∈ wires,((o7 pred v).card - 1) := by
 classical
 let boundary := eV pred wires
 have dis : Disjoint wires boundary := by
   rw [Finset.disjoint_left];intro w hw hb;exact (Finset.mem_filter.mp hb).2.1 hw
 have boundaryCard : boundary.card <= ∑ v ∈ boundary,(pred v ∩ wires).card := by
   have h := sum_le_sum (s := boundary) (f := fun _ => 1) (g := fun v => (pred v ∩ wires).card)
     (fun a ha => by
       obtain ⟨a',ha',hpred⟩ := (Finset.mem_filter.mp ha).2.2
       exact card_pos.mpr ⟨a',mem_inter.mpr ⟨hpred,ha'⟩⟩)
   simpa using h
 have wiresCard : wires.card - 1 <= ∑ v ∈ wires,(pred v ∩ wires).card := by
   have h := sum_le_sum (s := wires.erase source) (f := fun _ => 1)
     (g := fun v => (pred v ∩ wires).card)
     (fun v hv => card_pos.mpr (reachable v (mem_of_mem_erase hv) (ne_of_mem_erase hv)))
   have k := sum_le_sum_of_subset (f := fun v => (pred v ∩ wires).card) (erase_subset source wires)
   simpa [card_erase_of_mem hs] using h.trans k
 have both := sum_le_sum_of_subset (f := fun v => (pred v ∩ wires).card)
   (subset_univ (wires ∪ boundary))
 rw [sum_union dis,← hW pred wires] at both
 have outSum : (∑ v ∈ wires,(o7 pred v).card) ≤
     (∑ v ∈ wires,((o7 pred v).card - 1)) + wires.card := by
   rw [card_eq_sum_ones wires,← sum_add_distrib]
   exact sum_le_sum (fun w _ => by omega)
 have : (eV pred wires).card = boundary.card := rfl
 have positive : 0 < wires.card := card_pos.mpr ⟨source,hs⟩
 omega
end Group4.Fanout
namespace Group4.Fanout
open Finset
open scoped BigOperators
theorem mem_leaving_iff {V : Type} [Fintype V] [DecidableEq V]
 {pred : V -> Finset V} {A : Finset V} {w : V} :
   w ∈ eV pred A ↔ w ∉ A /\ ∃ v ∈ A,v ∈ pred w := by
 simp [eV]
namespace OrderedCircuit
variable {N : Nat} {D : OrderedCircuit N}
theorem fN {g a b : Fin N} (ha : a ∈ D.parents g)
 (hb : b ∈ D.parents g) (hne : a ≠ b) :
   D.parents g = {a,b} := by
 have hgi : g ∉ D.input := fun h => by simp [D.inputParents _ h] at ha
 symm
 apply Finset.eq_of_subset_of_card_le
 · intro v hv
   simp only [mem_insert,mem_singleton] at hv
   rcases hv with rfl | rfl
   · exact ha
   · exact hb
 · rw [D.parentsCard _ hgi]
   simp [hne]
namespace Sparse
variable (S : D.Sparse)
noncomputable def excess (_S : D.Sparse) : Nat :=
 ∑ w : Fin N,(D.outdeg w - 1)
theorem excess_count (hn : 0 < N) :
   S.excess + (N - 1) = 2 * (N - D.input.card) := by
 classical
 have hsum := hW D.parents (univ : Finset (Fin N))
 change (∑ w : Fin N,D.outdeg w) = _ at hsum
 simp only [inter_univ] at hsum
 have gateDec : ∀ w,(D.parents w).card = if w ∈ D.input then 0 else 2 := by
   intro w
   by_cases hw : w ∈ D.input
   · simp [hw,D.inputParents _ hw]
   · simp [hw,D.parentsCard _ hw]
 have totalOut : (∑ w : Fin N,D.outdeg w) = 2 * (N - D.input.card) := by
   rw [hsum]
   simp_rw [gateDec]
   rw [sum_ite];simp [filter_notMem_eq_sdiff,card_sdiff_of_subset (subset_univ _),Nat.mul_comm]
 let nonoutput : Finset (Fin N) := univ.erase S.output
 have output0 : D.outdeg S.output = 0 := by simp [outdeg,S.outputNoUsers]
 have hrem1 := sum_erase_add univ (fun w : Fin N => D.outdeg w - 1)
   (mem_univ S.output)
 have hrem2 := sum_erase_add univ D.outdeg (mem_univ S.output)
 simp only [output0,Nat.zero_sub,Nat.add_zero] at hrem1 hrem2
 have hs : (∑ x ∈ nonoutput,(D.outdeg x - 1)) + nonoutput.card =
     ∑ x ∈ nonoutput,D.outdeg x := by
   rw [card_eq_sum_ones nonoutput,← sum_add_distrib];apply sum_congr rfl;intro w hw;have pos := S.everyWireUsed w (ne_of_mem_erase hw)
   simpa using Nat.sub_add_cancel (show 1 <= D.outdeg w by omega)
 have hnon : nonoutput.card = N - 1 := by simp [nonoutput]
 unfold excess
 rw [←hrem1,←hnon,hs,hrem2,totalOut]
def active (_S : D.Sparse) (x : Fin N) : Finset (Fin N) :=
 univ.filter fun w => D.value {x} w = true
theorem active_eq {x w} : w ∈ S.active x ↔ D.value {x} w = true := by
 simp [active]
theorem active_parent {x} (hx : x ∈ D.input) :
   ∀ w ∈ S.active x,w ≠ x -> (D.parents w ∩ S.active x).Nonempty := by
 intro w hw hne
 have val := S.active_eq.mp hw
 have hin : w ∉ D.input := by
   intro q;simpa [D.inputValue _ _ q,hne] using val
 rw [D.gateValue _ _ hin] at val
 cases p : D.isOr w
 · simp [p] at val
   obtain ⟨v,hv⟩ := card_pos.mp (by rw [D.parentsCard _ hin];decide : 0 < (D.parents w).card);exact ⟨v,mem_inter.mpr ⟨hv,S.active_eq.mpr (val _ hv)⟩⟩
 · simp [p] at val
   obtain ⟨v,hv,yes⟩ := val;exact ⟨v,mem_inter.mpr ⟨hv,S.active_eq.mpr yes⟩⟩
theorem boundary_le_branch_excess {x} (hx : x ∈ D.input) (T : Finset (Fin N))
 (ht : ∀ w ∈ T,2 ≤ D.outdeg w) :
 (eV D.parents (S.active x)).card ≤
     1 + (S.active x ∩ T).card + (S.excess - T.card) := by
 classical
 have hxact : x ∈ S.active x := by
   simp [active,D.inputValue _ _ hx]
 have general := m6 D.parents (S.active x)
   (source := x) hxact (S.active_parent hx)
 change (eV D.parents (S.active x)).card ≤
   1 + ∑ w ∈ S.active x,(D.outdeg w - 1) at general
 let fee (w : Fin N) : Nat := if w ∈ T then 1 else 0
 let remainder (w : Fin N) : Nat := D.outdeg w - 1 - fee w
 have split (A : Finset (Fin N)) :
     (∑ w ∈ A,(D.outdeg w - 1)) = (A ∩ T).card + ∑ w ∈ A,remainder w := by
   have pieces (w : Fin N) : D.outdeg w - 1 = fee w + remainder w := by
     by_cases hT : w ∈ T
     · have pos := ht w hT
       simp only [fee,hT,ite_true,remainder];omega
     · simp [fee,hT,remainder]
   simp_rw [pieces]
   rw [sum_add_distrib]
   have check : A.filter (fun w => w ∈ T) = A ∩ T := by
     ext w
     simp
   congr 1
   simp only [fee,sum_boole,check,Nat.cast_id]
 have limits := sum_le_sum_of_subset (f := remainder) (subset_univ (S.active x))
 have total := split univ
 change S.excess = _ at total
 rw [univ_inter] at total
 rw [split] at general
 omega
instance decidableAdj (v w) : Decidable (S.Adj v w) := by
 unfold Adj
 infer_instance
noncomputable instance decidableBranch (w) : Decidable (S.Branch w) := by
 unfold Branch
 infer_instance
noncomputable def branchReps (R : Finset (Fin N)) : Finset (Fin N) :=
 R.filter S.Branch
noncomputable def unbranchReps (R : Finset (Fin N)) : Finset (Fin N) :=
 R.filter fun w => ¬ S.Branch w
def dominates (R : Finset (Fin N)) (v w : Fin N) : Prop :=
 ∀ z ∈ R,S.Adj w z -> S.Adj v z
instance decidableDominates (R) (v w) : Decidable (S.dominates R v w) := by
 unfold dominates
 infer_instance
noncomputable def dominated (R : Finset (Fin N)) (v : Fin N) : Finset (Fin N) :=
 ((S.branchReps R).erase v).filter (S.dominates R v)
noncomputable def unbranchNbrs (R : Finset (Fin N)) (v : Fin N) : Finset (Fin N) :=
 (S.unbranchReps R).filter (S.Adj v)
noncomputable def branchWires (R : Finset (Fin N)) : Finset (Fin N) :=
 (S.branchReps R).image D.endWire
theorem branch_count_le_excess {R : Finset (Fin N)}
 (separate : ∀ {v w},v ∈ R -> w ∈ R -> D.endWire v = D.endWire w -> v = w) :
   (S.branchReps R).card <= S.excess := by
 classical
 let T := S.branchWires R
 have same : T.card = (S.branchReps R).card := by
   apply card_image_of_injOn;intro a ha b hb hab;exact separate ((mem_filter.mp ha).1) ((mem_filter.mp hb).1) hab
 have paid : T.card <= ∑ w ∈ T,(D.outdeg w - 1) := by
   rw [card_eq_sum_ones T];apply sum_le_sum;intro w hw;obtain ⟨v,hv,rfl⟩ := mem_image.mp hw;have take : 2 <= D.outdeg (D.endWire v) := (mem_filter.mp hv).2;omega
 rw [←same]
 exact paid.trans (sum_le_sum_of_subset (f := fun w => D.outdeg w - 1) (subset_univ T))
theorem active_branch_card {R : Finset (Fin N)} (sub : R ⊆ D.input) {x : Fin N} :
   (S.active x ∩ S.branchWires R).card <= 1 + (S.dominated R x).card := by
 classical
 have inc : S.active x ∩ S.branchWires R ⊆ (insert x (S.dominated R x)).image D.endWire := by
   intro w hw;obtain ⟨v,hv,rfl⟩ := mem_image.mp (mem_inter.mp hw).2;have vi : v ∈ D.input := sub ((mem_filter.mp hv).1);have sig := S.active_eq.mp (mem_inter.mp hw).1
   have dom : S.dominates R x v := fun z _ hvz => S.support_dominates vi sig z hvz
   apply mem_image.mpr
   refine ⟨v,?_,rfl⟩
   by_cases e : v = x
   · simp [e]
   · exact mem_insert_of_mem (mem_filter.mpr ⟨mem_erase.mpr ⟨e,hv⟩,dom⟩)
 exact (card_le_card inc).trans (card_image_le.trans ((card_insert_le _ _).trans (by omega)))
theorem branch_compact_capacity {R : Finset (Fin N)} (sub : R ⊆ D.input)
 {v : Fin N} (hv : v ∈ R) :
 (eV D.parents (S.active v)).card ≤
     2 + (S.dominated R v).card + (S.excess - (S.branchWires R).card) := by
 have hT : ∀ w ∈ S.branchWires R,2 ≤ D.outdeg w := by
   intro w hw;obtain ⟨x,hx,rfl⟩ := mem_image.mp hw;exact (mem_filter.mp hx).2
 have hi := S.boundary_le_branch_excess (sub hv) _ hT
 have hc := S.active_branch_card sub (x := v)
 omega
def needsNewExit (R : Finset (Fin N)) (v : Fin N) : Prop :=
 ∃ p ∈ S.branchReps R,S.Adj v p /\ ∀ u ∈ S.unbranchNbrs R v,¬ S.dominates R p u
noncomputable instance decidableNeedsNewExit (R) (v) :
  Decidable (S.needsNewExit R v) := by
 unfold needsNewExit
 infer_instance
theorem branch_exit_requirement {R : Finset (Fin N)} (sub : R ⊆ D.input)
 (separate : ∀ {v w},v ∈ R -> w ∈ R -> D.endWire v = D.endWire w -> v = w)
 {v : Fin N} (hv : v ∈ R) :
 (S.unbranchNbrs R v).card + (if S.needsNewExit R v then 1 else 0) ≤
     (eV D.parents (S.active v)).card := by
 classical
 let U := S.unbranchNbrs R v
 let L := eV D.parents (S.active v)
 have hvI := sub hv
 have parts (u : Fin N) (hu : u ∈ U) : u ∈ R /\ ¬S.Branch u /\ S.Adj v u := by
   obtain ⟨h₁,h₂⟩ := mem_filter.mp hu;obtain ⟨hu,hn⟩ := mem_filter.mp h₁;exact ⟨hu,hn,h₂⟩
 have found (u : Fin N) (hu : u ∈ U) : ∃ g,D.AndExit u g :=
   S.find_and_exit (sub (parts u hu).1) (parts u hu).2.1 hvI (S.adj_symm (parts u hu).2.2)
 let ex (u : Fin N) : Fin N := if h : u ∈ U then Classical.choose (found u h) else v
 have hx (u : Fin N) (hu : u ∈ U) : D.AndExit u (ex u) := by
   simp only [ex,dif_pos hu];exact Classical.choose_spec (found u hu)
 have hsub : U.image ex ⊆ L := by
   intro w hw;obtain ⟨u,hu,rfl⟩ := mem_image.mp hw;have hi := parts u hu;obtain ⟨off,z,hz,on⟩ := S.single_exit_boundary (sub hi.1) hvI (S.adj_symm hi.2.2) (hx u hu);apply mem_leaving_iff.mpr
   refine ⟨?_,z,S.active_eq.mpr on,hz⟩
   intro yes;exact Bool.false_ne_true (off.symm.trans (S.active_eq.mp yes))
 have hsame : (U.image ex).card = U.card := by
   apply card_image_of_injOn;intro a ha b hb hab;have hA := parts a ha;have hB := parts b hb;apply separate hA.1 hB.1;have exB : D.AndExit b (ex a) := hab.symm ▸ hx b hb;exact S.single_exit_injective hvI (sub hA.1) (sub hB.1) hA.2.2 hB.2.2 (hx a ha) exB
 change U.card + (if S.needsNewExit R v then 1 else 0) <= L.card
 by_cases need : S.needsNewExit R v
 · rw [if_pos need]
   obtain ⟨p,hp,hvp,hn⟩ := need;have hpI : p ∈ D.input := sub ((mem_filter.mp hp).1);obtain ⟨g,_,off,_,a,ha,b,hb,diff,ona,_,_,onb⟩ := S.first_meet hvI hpI hvp
   have hg : g ∈ L := by
     apply mem_leaving_iff.mpr
     refine ⟨?_,a,S.active_eq.mpr ona,ha⟩
     intro yes;exact Bool.false_ne_true (off.symm.trans (S.active_eq.mp yes))
   have fresh : g ∉ U.image ex := by
     intro same;obtain ⟨u,hu,eq⟩ := mem_image.mp same;have exit : D.AndExit u g := eq ▸ hx u hu;have m := D.exit_parent exit;rw [fN ha hb diff,mem_insert,mem_singleton] at m;have uh := parts u hu
     rcases m with ea | eb
     · have vu : D.value {v} (D.endWire u) = true := ea.symm ▸ ona
       exact S.support_not_adj (sub uh.1) hvI vu (S.adj_symm uh.2.2)
     · have pu : D.value {p} (D.endWire u) = true := eb.symm ▸ onb
       apply (hn _ hu)
       exact fun z _ huz => S.support_dominates (sub uh.1) pu z huz
   have ct := card_le_card (insert_subset hg hsub);rw [card_insert_of_notMem fresh,hsame] at ct;exact ct
 · have facts := card_le_card hsub
   rw [hsame] at facts;simpa [need] using facts
theorem branch_graph_necessary {R : Finset (Fin N)} (sub : R ⊆ D.input)
 (separate : ∀ {v w},v ∈ R -> w ∈ R -> D.endWire v = D.endWire w -> v = w)
 {v : Fin N} (hv : v ∈ R) :
 (S.unbranchNbrs R v).card + (if S.needsNewExit R v then 1 else 0) ≤
     2 + (S.dominated R v).card + (S.excess - (S.branchReps R).card) := by
 have hi := S.branch_exit_requirement sub separate hv
 have hc := S.branch_compact_capacity sub hv
 have eq : (S.branchWires R).card = (S.branchReps R).card := by
   apply card_image_of_injOn;intro a ha b hb hab;exact separate ((mem_filter.mp ha).1) ((mem_filter.mp hb).1) hab
 rw [eq] at hc
 exact hi.trans hc
end Sparse
end OrderedCircuit
end Group4.Fanout
namespace Group4.Finite
abbrev Matching := List (Nat × Nat)
abbrev Graph := List Nat
def f1 (xs : List Nat) : Nat := xs.foldl (fun acc i => acc ||| (1 <<< i)) 0
def fR (n w : Nat) : Nat := (List.range n).countP w.testBit
def eW (n w : Nat) : List Nat := (List.range n).filter w.testBit
def locate (classes : List Nat) (v : Nat) : Nat := (classes.findIdx? (fun s => s.testBit v)).getD 0
def k9 (n : Nat) : Nat := (1 <<< n)-1
def neighborhoods (graph : Graph) (v : Nat) : Nat := graph.getD v 0
def gI (n v : Nat) : Nat := k9 n ^^^ (1 <<< v)
def eJ (g z : Graph) (b r : Nat) : Bool :=
 (neighborhoods g r &&& (neighborhoods z b ||| (1 <<< b))) == 0
def pays (g z : Graph) (u limit : Nat) : Bool :=
 let n := g.length
 let b := k9 n ^^^ u
 let bCount := fR n b
 bCount <= limit && (eW n b).all fun v =>
  let peers := ((eW n (b &&& gI n v)).filter (eJ g z v)).length
  let demand := eW n (neighborhoods g v &&& u)
  let branchEdge := (eW n (neighborhoods g v &&& b)).any (fun w =>
   demand.all (fun j => !eJ g z w j))
  demand.length + (if branchEdge then 1 else 0) <= 2 + (limit-bCount) + peers
def arcMasks (n : Nat) (arcs : List (Nat × Nat)) : Graph :=
 (List.range n).map (fun i => arcs.foldl
   (fun acc (a,b) => if a == i then acc ||| (1 <<< b)
     else if b == i then acc ||| (1 <<< a) else acc) 0)
def fD (g : Graph) : Graph :=
 g.map (fun mask => k9 g.length ^^^ mask)
end Group4.Finite
namespace Group4.Finite
theorem fH (p q : Nat) : (1 <<< p).testBit q = decide (q = p) := by
 apply Bool.eq_iff_iff.mpr
 simp only [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq,
  Nat.testBit_one_eq_true_iff_self_eq_zero]
 omega
theorem members_mem {n m q : Nat} : q ∈ eW n m ↔ q < n /\ m.testBit q = true := by
 simp [eW]
theorem iN (n m : Nat) : (eW n m).length = fR n m := by
 simp [eW,fR,List.countP_eq_length_filter]
theorem nI (l : List Nat) (i acc : Nat) :
   (l.foldl (fun acc a => acc ||| (1 <<< a)) acc).testBit i =
     (acc.testBit i || decide (i ∈ l)) := by
 induction l generalizing acc with
 | nil => simp
 | cons a l ih =>
   rw [List.foldl_cons,ih,Nat.testBit_or,fH];simp [Bool.or_assoc]
theorem fK (l : List Nat) (i : Nat) : (f1 l).testBit i = decide (i ∈ l) := by
 simp [f1,nI]
def touch (i acc : Nat) (e : Nat × Nat) : Nat :=
 if e.1 = i then acc ||| (1 <<< e.2) else if e.2 = i then acc ||| (1 <<< e.1) else acc
def fW (i j : Nat) (e : Nat × Nat) : Prop :=
 (e.1 = i /\ e.2 = j) \/ (e.2 = i /\ e.1 = j)
private instance endpointDecidable (i j : Nat) (e : Nat × Nat) :
  Decidable (fW i j e) := by
 unfold fW
 infer_instance
theorem o8 (i j acc : Nat) (e : Nat × Nat) :
   (touch i acc e).testBit j = (acc.testBit j || decide (fW i j e)) := by
 rcases e with ⟨a,b⟩
 change ((if a=i then acc ||| (1 <<< b) else if b=i then acc ||| (1 <<< a) else acc).testBit j) =
   (acc.testBit j || decide (fW i j (a,b)))
 by_cases h₁ : a = i
 · have eq : (j=b) ↔ fW i j (a,b) := by
     unfold fW
     dsimp
     omega
   rw [if_pos h₁,Nat.testBit_or,fH,decide_eq_decide.mpr eq]
 · by_cases h₂ : b = i
   · have eq : (j=a) ↔ fW i j (a,b) := by
       unfold fW
       dsimp
       omega
     rw [if_neg h₁,if_pos h₂,Nat.testBit_or,fH,decide_eq_decide.mpr eq]
   · have neq : ¬ fW i j (a,b) := by
       unfold fW
       dsimp
       omega
     simp [h₁,h₂,neq]
theorem n3 (l : List (Nat × Nat)) (i j acc : Nat) :
 (l.foldl (touch i) acc).testBit j =
     (acc.testBit j || l.any (fun e => decide (fW i j e))) := by
 induction l generalizing acc with
 | nil => simp
 | cons e t ih =>
   rw [List.foldl_cons,ih,o8,Bool.or_assoc,List.any_cons]
theorem arcs_testBit {n i j : Nat} (l : List (Nat × Nat)) (h : i < n) :
 (neighborhoods (arcMasks n l) i).testBit j = true ↔
     ∃ e ∈ l,(e.1 = i /\ e.2 = j) \/ (e.2 = i /\ e.1 = j) := by
 have g : neighborhoods (arcMasks n l) i = l.foldl (touch i) 0 := by
   unfold neighborhoods;rw [List.getD_eq_getElem _ _ (by simp [arcMasks,h])]
   simp [arcMasks] <;> (congr 1 <;> rfl)
 simp [g,n3,fW]
end Group4.Finite
namespace Group4.Finite
def arc (g : Graph) (p q : Nat) : Bool := (neighborhoods g p).testBit q
def g1 (g z : Graph) (p q : Nat) : Bool :=
 arc g p q && !(eW g.length (neighborhoods g p)).all (fun u =>
   (neighborhoods g q &&& (neighborhoods z u ||| (1 <<< u))) == 0)
def conflictMasks (g z : Graph) : Graph :=
 (List.range g.length).map fun p =>
   f1 ((List.range g.length).filter fun q => g1 g z p q || g1 g z q p)
def j8 (g forbidden : Graph) (p chosen : Nat) : Bool :=
 let ns := neighborhoods g p &&& chosen
 (neighborhoods forbidden p &&& chosen) == 0 &&
  (ns == 0 ||
   ((ns &&& (ns - 1)) == 0 && (neighborhoods g ns.log2 &&& chosen) == 0))
def grow (g forbidden : Graph) : Nat -> Nat -> Nat -> Nat -> List Nat
 | 0,_,_,chosen => [chosen]
 | rem+1,p,skip,chosen =>
   (if j8 g forbidden p chosen then
     grow g forbidden rem (p+1) skip (chosen ||| (1 <<< p))
   else []) ++
   (if skip = 0 then [] else grow g forbidden rem (p+1) (skip-1) chosen)
def passingFast (g z : Graph) (cap : Nat) : List Nat :=
 (grow g (conflictMasks g z) g.length 0 cap 0).filter (fun u => pays g z u cap)
def i5 (bits : List Bool) (p chosen : Nat) : Nat :=
 match bits with
 | [] => chosen
 | use :: rest => i5 rest (p+1) (if use then chosen ||| (1 <<< p) else chosen)
def gB (g bad : Graph) (bits : List Bool) (p chosen : Nat) : Prop :=
 match bits with
 | [] => True
 | use :: rest =>
   if use then
     j8 g bad p chosen = true /\ gB g bad rest (p+1) (chosen ||| (1 <<< p))
   else gB g bad rest (p+1) chosen
theorem mV (g bad : Graph) (bits : List Bool) (p chosen skip : Nat)
 (budget : bits.count false <= skip)
 (follows : gB g bad bits p chosen) :
   i5 bits p chosen ∈ grow g bad bits.length p skip chosen := by
 induction bits generalizing p chosen skip with
 | nil => simp [i5,grow]
 | cons x xs ih =>
   cases x
   · have positive : skip ≠ 0 := by simp at budget;omega
     simp only [List.count_cons_self,List.length_cons] at budget ⊢;simp only [i5,grow,Bool.false_eq_true,↓reduceIte,if_neg positive];apply List.mem_append_right;apply ih
     · omega
     · simpa [gB] using follows
   · have h : j8 g bad p chosen = true ∧
         gB g bad xs (p+1) (chosen ||| (1 <<< p)) := by
       simpa [gB] using follows
     simp only [List.count_cons,Bool.false_eq_true,beq_false,List.length_cons] at budget ⊢;simp only [i5,grow,↓reduceIte,if_pos h.1];apply List.mem_append_left;apply ih
     · simpa using budget
     · exact h.2
end Group4.Finite
namespace Group4.Finite
theorem iP {m : Nat} {l : List Nat}
   (h : ∀ i ∈ l,m.testBit i = false) : m &&& f1 l = 0 := by
 apply Nat.eq_of_testBit_eq
 intro i
 rw [Nat.testBit_and,fK]
 by_cases p : i ∈ l
 · simp [p,h i p]
 · simp [p]
theorem lL {m : Nat} {l : List Nat} {q : Nat}
 (hq : q ∈ l) (on : m.testBit q = true)
 (unique : ∀ i ∈ l,m.testBit i = true -> i=q) :
   m &&& f1 l = 1 <<< q := by
 apply Nat.eq_of_testBit_eq
 intro i
 apply Bool.eq_iff_iff.mpr
 rw [Nat.testBit_and,fK,fH]
 simp only [Bool.and_eq_true,decide_eq_true_eq]
 exact ⟨fun ⟨h₁,h₂⟩ => unique i h₂ h₁,fun e => e.symm ▸ ⟨on,hq⟩⟩
theorem kC (g forbidden : Graph) (p : Nat) (selected : List Nat)
 (compatible : ∀ q ∈ selected,(neighborhoods forbidden p).testBit q = false)
 (oneNbr : ∀ q ∈ selected,∀ r ∈ selected,arc g p q = true -> arc g p r = true -> q=r)
 (disconnected : ∀ q ∈ selected,arc g p q = true -> ∀ r ∈ selected,arc g q r = false) :
   j8 g forbidden p (f1 selected) = true := by
 have noBad := iP compatible
 unfold j8
 dsimp
 rw [noBad]
 by_cases h : ∃ q ∈ selected,arc g p q = true
 · obtain ⟨q,hq,hx⟩ := h
   have sq := lL hq hx (fun r hr hy => oneNbr _ hr _ hq hy hx)
   have sg : (1 <<< q : Nat) &&& ((1 <<< q) - 1) = 0 := by
     simp [Nat.shiftLeft_eq]
   have ln : (1 <<< q : Nat).log2 = q := by simp [Nat.shiftLeft_eq,Nat.log2_two_pow]
   have qnone := iP (disconnected q hq hx);simp [sq,sg,ln,qnone]
 · have zero : neighborhoods g p &&& f1 selected = 0 := by
     apply iP;intro q hq;apply Bool.eq_false_iff.mpr;intro yes;exact h ⟨q,hq,yes⟩
   simp [zero]
def eL : Nat -> List Bool -> List Nat
 | _,[] => []
 | p,b::bs => if b then p :: eL (p+1) bs else eL (p+1) bs
theorem mT (a b : List Nat) : f1 (a++b) = f1 a ||| f1 b := by
 apply Nat.eq_of_testBit_eq
 intro i
 apply Bool.eq_iff_iff.mpr
 simp [fK]
theorem kW (p : Nat) : f1 [p] = 1 <<< p := by
 simp [f1]
theorem iB (l : List Nat) (p : Nat) : f1 (l++[p]) = f1 l ||| (1 <<< p) := by
 rw [mT,kW]
theorem l2 (bits : List Bool) (p : Nat) (prior : List Nat) :
   i5 bits p (f1 prior) = f1 (prior ++ eL p bits) := by
 induction bits generalizing p prior with
 | nil => simp [i5,eL]
 | cons b tail ih =>
   cases b
   · simp [i5,eL,ih]
   · simp only [i5,eL,ite_true,← iB,ih]
     rw [List.append_assoc];rfl
theorem jB (g bad : Graph) (bits : List Bool) (p : Nat) (prior : List Nat)
 (R : Nat -> Prop) (prev : ∀ q ∈ prior,q < p /\ R q)
 (future : ∀ q ∈ eL p bits,R q)
 (can : ∀ r,R r -> ∀ known : List Nat,(∀ q ∈ known,q < r /\ R q) →
 j8 g bad r (f1 known) = true) :
   gB g bad bits p (f1 prior) := by
 induction bits generalizing p prior with
 | nil => trivial
 | cons b tail ih =>
   cases b
   · change gB g bad tail (p+1) (f1 prior)
     apply ih
     · intro q hq
       obtain ⟨hq',hRq⟩ := prev q hq;exact ⟨by omega,hRq⟩
     · exact future
   · change j8 g bad p (f1 prior) = true ∧
       gB g bad tail (p+1) (f1 prior ||| (1 <<< p))
     have hp : R p := future p (by simp [eL])
     refine ⟨can p hp prior prev,?_⟩
     rw [<- iB];apply ih
     · intro q hq
       rcases List.mem_append.mp hq with h | h
       · obtain ⟨h0,hR⟩ := prev q h
         exact ⟨by omega,hR⟩
       · obtain rfl := List.mem_singleton.mp h
         exact ⟨Nat.lt_succ_self _,hp⟩
     · exact fun q hq => future q (by simp [eL,hq])
theorem kZ (g bad : Graph) (bits : List Bool) (cap : Nat)
 (R : Nat -> Prop) (budget : bits.count false <= cap)
 (future : ∀ q ∈ eL 0 bits,R q)
 (can : ∀ p,R p -> ∀ prior : List Nat,(∀ q ∈ prior,q < p /\ R q) →
 j8 g bad p (f1 prior) = true) :
  f1 (eL 0 bits) ∈ grow g bad bits.length 0 cap 0 := by
 have steps := jB g bad bits 0 [] R (by simp) future can
 have yes := mV g bad bits 0 (f1 []) cap budget steps
 rw [l2] at yes
 simpa [f1] using yes
theorem iW (p count : Nat) (f : Nat -> Bool) :
   eL p ((List.range' p count).map f) = (List.range' p count).filter f := by
 induction count generalizing p with
 | zero => rfl
 | succ k ih =>
   rw [List.range',List.map_cons,List.filter_cons]
   by_cases h : f p = true <;> simp [eL,h,ih]
theorem kD (n u : Nat) :
   ((List.range n).map u.testBit).count false = fR n (k9 n ^^^ u) := by
 simp only [List.count_eq_countP,List.countP_map,fR]
 apply List.countP_congr
 intro j hj
 have lt := List.mem_range.mp hj
 have fullBit : (k9 n).testBit j = true := by simp [k9,Nat.shiftLeft_eq,lt]
 rw [Nat.testBit_xor,fullBit,Bool.true_xor]
 change (u.testBit j == false) = true ↔ (!u.testBit j) = true
 cases u.testBit j <;> decide
theorem m5 {n u : Nat} (outside : ∀ i,n ≤ i -> u.testBit i = false) :
   f1 (eW n u) = u := by
 apply Nat.eq_of_testBit_eq
 intro i
 apply Bool.eq_iff_iff.mpr
 rw [fK,decide_eq_true_eq,members_mem]
 constructor
 · exact And.right
 · intro h
   by_cases ih : i<n
   · exact ⟨ih,h⟩
   · rw [outside i (Nat.le_of_not_lt ih)] at h
     contradiction
theorem passingFast_of_cap {g z : Graph} {u cap : Nat}
 (outside : ∀ i,g.length ≤ i -> u.testBit i = false)
 (budget : fR g.length (k9 g.length ^^^ u) <= cap)
 (can : ∀ p,p < g.length -> u.testBit p = true →
 ∀ known : List Nat,(∀ q ∈ known,q < p /\ q < g.length /\ u.testBit q = true) →
 j8 g (conflictMasks g z) p (f1 known) = true)
 (payment : pays g z u cap = true) :
   u ∈ passingFast g z cap := by
 let n := g.length
 let bs := (List.range n).map u.testBit
 have hselected : eL 0 bs = eW n u := by
   simp only [bs,eW,List.range_eq_range'];exact iW 0 n u.testBit
 have hfuel : bs.count false <= cap := by
   exact (kD n u).trans_le budget
 have selection : ∀ q ∈ eL 0 bs,q<n /\ u.testBit q = true := by
   intro q hq;rw [hselected] at hq;exact members_mem.mp hq
 have h := kZ g (conflictMasks g z) bs cap
   (fun q => q<n /\ u.testBit q = true) hfuel selection
   (fun p hp known prev => can p hp.1 hp.2 known prev)
 have length : bs.length = g.length := by simp [bs,n]
 rw [hselected,m5 outside,length] at h
 exact List.mem_filter.mpr ⟨h,payment⟩
end Group4.Finite
namespace Group4.Finite
theorem k3 {g z : Graph} {p q : Nat}
 (rowBound : ∀ j,g.length ≤ j -> arc g q j = false)
 (compatible : arc g p q = true →
 ∀ a b,a < g.length -> b < g.length →
 arc g p a = true -> arc g q b = true -> arc z a b = false /\ a ≠ b) :
   g1 g z p q = false := by
 by_cases hit : arc g p q = true
 · have all :
       (eW g.length (neighborhoods g p)).all
         (fun u => (neighborhoods g q &&& (neighborhoods z u ||| (1 <<< u))) == 0) = true := by
     apply List.all_eq_true.mpr;intro a ha;obtain ⟨hr,onA⟩ := members_mem.mp ha;apply beq_iff_eq.mpr;apply Nat.eq_of_testBit_eq;intro b;simp only [Nat.testBit_and,Nat.testBit_or,fH,Nat.testBit_zero]
     by_cases hb : b < g.length
     · by_cases onB : arc g q b = true
       · obtain ⟨off,ne⟩ := compatible hit a b hr hb onA onB
         have bne : b ≠ a := fun e => ne e.symm
         simp [show (neighborhoods z a).testBit b = false from off,bne]
       · have no : (neighborhoods g q).testBit b = false := Bool.eq_false_iff.mpr onB
         simp [no]
     · have no : (neighborhoods g q).testBit b = false := rowBound b (Nat.le_of_not_lt hb)
       simp [no]
   unfold g1;rw [hit,all];rfl
 · have no := Bool.eq_false_iff.mpr hit
   simp [g1,no]
theorem iU {g z : Graph} {p q : Nat} (hp : p < g.length)
 (h1 : g1 g z p q = false) (h2 : g1 g z q p = false) :
   (neighborhoods (conflictMasks g z) p).testBit q = false := by
 unfold neighborhoods
 rw [List.getD_eq_getElem _ _ (by simp [conflictMasks,hp])]
 simp [conflictMasks,fK,h1,h2]
end Group4.Finite
namespace Group4.Finite
theorem gW {g z G Z : Graph}
 (keptTrue : ∀ a b,arc g a b = true -> arc G a b = true)
 (keptFalse : ∀ a b,arc z a b = true -> arc Z a b = true)
 {v r : Nat} (strong : eJ G Z v r = true) :
   eJ g z v r = true := by
 have final : neighborhoods G r &&& (neighborhoods Z v ||| (1 <<< v)) = 0 :=
   beq_iff_eq.mp strong
 apply beq_iff_eq.mpr
 apply Nat.eq_of_testBit_eq
 intro bit
 simp only [Nat.testBit_and,Nat.testBit_or,Nat.zero_testBit]
 apply Bool.eq_false_iff.mpr
 intro bad
 obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp bad
 have L := keptTrue r bit left
 unfold arc at L
 have R : ((neighborhoods Z v).testBit bit || (1 <<< v).testBit bit) = true := by
   apply Bool.or_eq_true_iff.mpr;exact (Bool.or_eq_true_iff.mp right).imp (keptFalse v bit) id
 have truth := Bool.and_eq_true_iff.mpr ⟨L,R⟩
 rw [<- Nat.testBit_or,← Nat.testBit_and,final,Nat.zero_testBit] at truth
 contradiction
theorem iM (n mask : Nat) : (eW n mask).Nodup :=
 (List.nodup_range (n := n)).filter _
theorem lY {g z G Z : Graph} (same : g.length = G.length)
 (keptTrue : ∀ a b,arc g a b = true -> arc G a b = true)
 (keptFalse : ∀ a b,arc z a b = true -> arc Z a b = true)
   {u cap : Nat} (bound : pays G Z u cap = true) : pays g z u cap = true := by
 let n := G.length
 let b := k9 n ^^^ u
 let bCount := fR n b
 simp only [pays,Bool.and_eq_true,decide_eq_true_eq,same] at bound ⊢
 refine ⟨bound.1,List.all_eq_true.mpr ?_⟩
 intro v vb
 have bv := of_decide_eq_true (List.all_eq_true.mp bound.2 v vb)
 let d := eW n (neighborhoods g v &&& u)
 let D := eW n (neighborhoods G v &&& u)
 let p := (eW n (b &&& gI n v)).filter (eJ g z v)
 let P := (eW n (b &&& gI n v)).filter (eJ G Z v)
 let extra (g z : Graph) (l : List Nat) :=
   (eW n (neighborhoods g v &&& b)).any fun w =>
     l.all fun j => !eJ g z w j
 have adjSubset (mask : Nat) :
     eW n (neighborhoods g v &&& mask) ⊆
       eW n (neighborhoods G v &&& mask) := by
   intro a ha;rw [members_mem,Nat.testBit_and,Bool.and_eq_true] at ha ⊢;exact ⟨ha.1,keptTrue v a ha.2.1,ha.2.2⟩
 have ds : d ⊆ D := adjSubset u
 have nd : d.Nodup := iM _ _
 have bigNodup : D.Nodup := iM _ _
 have pNodup : P.Nodup := (iM _ _).filter _
 have peer_included : P ⊆ p := by
   intro a ha;obtain ⟨mem,dom⟩ := List.mem_filter.mp ha;exact List.mem_filter.mpr ⟨mem,gW keptTrue keptFalse dom⟩
 have peer_count := pNodup.length_le_of_subset peer_included
 have deg_count := nd.length_le_of_subset ds
 have strictCount :
     d.length + (if extra g z d then 1 else 0) ≤
       D.length + (if extra G Z D then 1 else 0) := by
   by_cases eq : d.length = D.length
   · have memEq : ∀ a ∈ D,a ∈ d := by
       have inc : d.toFinset ⊆ D.toFinset := fun a h =>
         List.mem_toFinset.mpr (ds (List.mem_toFinset.mp h))
       have card : D.toFinset.card <= d.toFinset.card := by
         rw [List.toFinset_card_of_nodup nd,List.toFinset_card_of_nodup bigNodup,eq]
       have eqF := Finset.eq_of_subset_of_card_le inc card;intro a ha;rw [<- List.mem_toFinset,eqF];exact List.mem_toFinset.mpr ha
     by_cases fresh : extra g z d = true
     · obtain ⟨w,hw,yes⟩ := List.any_eq_true.mp fresh
       have new : extra G Z D = true := List.any_eq_true.mpr ⟨w,adjSubset b hw,by
         apply List.all_eq_true.mpr;intro j hj;have no := List.all_eq_true.mp yes j (memEq j hj)
         cases e : eJ G Z w j
         · rfl
         · have := gW keptTrue keptFalse e
           simp [this] at no⟩
       simp [eq,fresh,new]
     · simp [eq,fresh]
   · have lt : d.length < D.length := by omega
     split_ifs <;> omega
 change (D.length + (if extra G Z D then 1 else 0) <= 2+(cap-bCount)+P.length) at bv
 apply decide_eq_true
 change (d.length + (if extra g z d then 1 else 0) <= 2+(cap-bCount)+p.length)
 omega
end Group4.Finite
namespace Group4.Fanout
open Finset OrderedCircuit
open Group4.Finite
structure Numbered {N : Nat} {D : OrderedCircuit N} (S : D.Sparse) (n : Nat) where
 classWire : Fin n -> Fin N
 classWire_raw : ∀ q,classWire q ∈ D.input
 classWire_end_injective : Function.Injective (D.endWire ∘ classWire)
namespace Numbered
variable {N n : Nat} {D : OrderedCircuit N} {S : D.Sparse} (K : Numbered S n)
set_option maxHeartbeats 1500000 in
abbrev Class (_K : Numbered S n) := Fin n
set_option maxHeartbeats 1500000 in
noncomputable def classBank : Finset (Fin N) := Finset.univ.image K.classWire
set_option maxHeartbeats 1500000 in
theorem classBank_subset : K.classBank ⊆ D.input := by
 intro w hw
 obtain ⟨q,_,rfl⟩ := mem_image.mp hw
 exact K.classWire_raw q
set_option maxHeartbeats 1500000 in
theorem classBank_end_unique {v w : Fin N} (hv : v ∈ K.classBank) (hw : w ∈ K.classBank)
   (eq : D.endWire v = D.endWire w) : v = w := by
 obtain ⟨p,_,rfl⟩ := mem_image.mp hv
 obtain ⟨q,_,rfl⟩ := mem_image.mp hw
 exact congrArg K.classWire (K.classWire_end_injective eq)
set_option maxHeartbeats 1500000 in
abbrev classAdj (v w : K.Class) : Prop :=
 S.Adj (K.classWire v) (K.classWire w)
set_option maxHeartbeats 1500000 in
noncomputable def neighbors (v : K.Class) : List Nat :=
 ((List.finRange n).filter fun w => decide (K.classAdj v w)).map Fin.val
set_option maxHeartbeats 1500000 in
theorem neighbor_mem (v w : K.Class) : w.val ∈ K.neighbors v ↔ K.classAdj v w := by
 unfold neighbors
 rw [List.mem_map]
 constructor
 · rintro ⟨c,hc,e⟩
   have h := List.mem_filter.mp hc;exact (Fin.ext e : c = w) ▸ of_decide_eq_true h.2
 · intro h
   exact ⟨w,List.mem_filter.mpr ⟨by simp,decide_eq_true h⟩,rfl⟩
set_option maxHeartbeats 1500000 in
noncomputable def actualGraph : Graph :=
 List.ofFn fun v : K.Class => f1 (K.neighbors v)
set_option maxHeartbeats 1500000 in
theorem graph_length : K.actualGraph.length = n := by
 simp [actualGraph]
set_option maxHeartbeats 1500000 in
theorem graph_bit (v w : K.Class) :
  (neighborhoods K.actualGraph v.val).testBit w.val = true ↔ K.classAdj v w := by
 unfold neighborhoods
 rw [List.getD_eq_getElem _ _ (by rw [K.graph_length];exact v.isLt)]
 simp only [actualGraph,List.getElem_ofFn,fK,decide_eq_true_eq]
 exact K.neighbor_mem v w
set_option maxHeartbeats 1500000 in
theorem class_adj_symm (v w : K.Class) : K.classAdj v w ↔ K.classAdj w v :=
 ⟨S.adj_symm,S.adj_symm⟩
set_option maxHeartbeats 1500000 in
theorem not_class_loop (v : K.Class) : ¬ K.classAdj v v :=
 S.not_loop (K.classWire_raw v)
set_option maxHeartbeats 1500000 in
noncomputable def unbranchMask : Nat :=
 f1 (((List.finRange n).filter
  fun w => decide (¬ S.Branch (K.classWire w))).map Fin.val)
set_option maxHeartbeats 1500000 in
theorem unbranch_mask_bit (u : K.Class) :
   K.unbranchMask.testBit u.val = true ↔ ¬ S.Branch (K.classWire u) := by
 simp only [unbranchMask,fK,decide_eq_true_eq]
 rw [List.mem_map]
 constructor
 · rintro ⟨v,hv,e⟩
   exact (Fin.ext e : v = u) ▸ of_decide_eq_true (List.mem_filter.mp hv).2
 · intro h
   exact ⟨u,List.mem_filter.mpr ⟨by simp,decide_eq_true h⟩,rfl⟩
set_option maxHeartbeats 1500000 in
theorem classWire_injective : Function.Injective K.classWire :=
 fun _ _ eq => K.classWire_end_injective (congrArg D.endWire eq)
set_option maxHeartbeats 1500000 in
theorem count_class_predicate (mask : Nat) (pred : Fin N -> Prop) [DecidablePred pred]
 (spec : ∀ v : K.Class,mask.testBit v.val = true ↔ pred (K.classWire v)) :
   fR n mask = (K.classBank.filter pred).card := by
 let chosen : Finset (Fin n) := univ.filter fun v => pred (K.classWire v)
 let integers := eW n mask
 have equalFirst : integers.toFinset = chosen.image Fin.val := by
   ext w
   rw [List.mem_toFinset,mem_image]
   constructor
   · intro hw
     obtain ⟨hi,hit⟩ := members_mem.mp hw
     let v : Fin n := ⟨w,hi⟩
     exact ⟨v,mem_filter.mpr ⟨mem_univ _,(spec v).mp hit⟩,rfl⟩
   · rintro ⟨v,hv,rfl⟩
     exact members_mem.mpr ⟨v.isLt,(spec v).mpr (mem_filter.mp hv).2⟩
 have equalLast : chosen.image K.classWire = K.classBank.filter pred := by
   ext w
   change w ∈ chosen.image K.classWire ↔ w ∈ (univ.image K.classWire).filter pred;simp only [mem_image,mem_filter,mem_univ,true_and]
   constructor
   · rintro ⟨v,hv,rfl⟩
     exact ⟨⟨v,rfl⟩,(mem_filter.mp hv).2⟩
   · rintro ⟨⟨v,rfl⟩,h⟩
     exact ⟨v,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩
 have norm : integers.Nodup := (List.nodup_range (n := n)).filter _
 calc
   fR n mask = integers.length := (iN _ _).symm
   _ = integers.toFinset.card := (List.toFinset_card_of_nodup norm).symm
   _ = (chosen.image Fin.val).card := by rw [equalFirst]
   _ = chosen.card := card_image_of_injective _ Fin.val_injective
   _ = (chosen.image K.classWire).card := (card_image_of_injective _ K.classWire_injective).symm
   _ = (K.classBank.filter pred).card := by rw [equalLast]
set_option maxHeartbeats 1500000 in
theorem branch_mask_bit (v : K.Class) :
 ((k9 n) ^^^ K.unbranchMask).testBit v.val = true ↔
     S.Branch (K.classWire v) := by
 have hi : (k9 n).testBit v.val = true := by
   simp [k9,Nat.shiftLeft_eq,v.isLt]
 rw [Nat.testBit_xor,hi,Bool.true_xor]
 calc
   _ ↔ ¬ K.unbranchMask.testBit v.val = true := by
     cases K.unbranchMask.testBit v.val <;> decide
   _ ↔ _ := by simp [K.unbranch_mask_bit]
set_option maxHeartbeats 1500000 in
theorem count_branch_mask :
 fR n
 (k9 n ^^^ K.unbranchMask) =
 (S.branchReps K.classBank).card :=
 K.count_class_predicate _ S.Branch K.branch_mask_bit
set_option maxHeartbeats 1500000 in
theorem nR {n j : Nat} (h : j<n) : (k9 n).testBit j = true := by
 simp [k9,Nat.shiftLeft_eq,h]
set_option maxHeartbeats 1500000 in
theorem complement_graph_bit (v w : K.Class) :
   (neighborhoods (fD K.actualGraph) v.val).testBit w.val = true ↔ ¬ K.classAdj v w := by
 have hv : v.val < K.actualGraph.length := by rw [K.graph_length];exact v.isLt
 unfold neighborhoods
 rw [List.getD_eq_getElem _ _ (by simpa [fD] using hv)]
 simp only [fD,List.getElem_map]
 rw [Nat.testBit_xor,nR (by rw [K.graph_length];exact w.isLt),Bool.true_xor]
 have hx := K.graph_bit v w
 unfold neighborhoods at hx
 rw [List.getD_eq_getElem _ _ hv] at hx
 cases e : K.actualGraph[v.val].testBit w.val <;> simp [e] at hx ⊢
 · exact hx
 · simp [hx]
set_option maxHeartbeats 1500000 in
theorem graph_off_scope (v : K.Class) (w : Nat) (h : n <= w) :
  (neighborhoods K.actualGraph v.val).testBit w = false := by
 unfold neighborhoods
 rw [List.getD_eq_getElem _ _ (by rw [K.graph_length];exact v.isLt)]
 simp only [actualGraph,List.getElem_ofFn,fK,decide_eq_false_iff_not]
 intro hit
 obtain ⟨w',_,eq⟩ := List.mem_map.mp hit
 have lt := w'.isLt
 rw [eq] at lt
 omega
set_option maxHeartbeats 1500000 in
theorem actual_possible_iff (v r : K.Class) :
 eJ K.actualGraph (fD K.actualGraph) v.val r.val = true ↔
     S.dominates K.classBank (K.classWire v) (K.classWire r) := by
 unfold eJ
 rw [beq_iff_eq]
 constructor
 · intro e q hq hrq
   obtain ⟨w,_,rfl⟩ := mem_image.mp hq;have yes := (K.graph_bit r w).mpr hrq
   have bad := congrArg (fun x : Nat => x.testBit w.val) e
   rw [Nat.testBit_and,Nat.testBit_or,yes,Bool.true_and,Nat.zero_testBit] at bad;have off := (Bool.or_eq_false_iff.mp bad).1
   by_contra ne
   exact Bool.false_ne_true (off.symm.trans ((K.complement_graph_bit v w).mpr ne))
 · intro condition
   apply Nat.eq_of_testBit_eq;intro w;simp only [Nat.testBit_and,Nat.testBit_or,fH,Nat.zero_testBit]
   by_cases inScope : w < n
   · let q : K.Class := ⟨w,inScope⟩
     by_cases hit : K.classAdj r q
     · have h := condition _ (mem_image_of_mem _ (mem_univ q)) hit
       have no : (neighborhoods (fD K.actualGraph) v.val).testBit w = false :=
         Bool.eq_false_iff.mpr (fun h' => (K.complement_graph_bit v q).mp h' h)
       have neq : w ≠ v.val := by
         intro e;have E : q = v := Fin.ext e;rw [E] at h;exact K.not_class_loop v h
       simp [no,neq]
     · have off : (neighborhoods K.actualGraph r.val).testBit w = false :=
         Bool.eq_false_iff.mpr (fun h => hit ((K.graph_bit r q).mp h))
       simp [off]
   · simp [K.graph_off_scope r w (Nat.le_of_not_lt inScope)]
set_option maxHeartbeats 1500000 in
theorem mF (l : List Nat) (nodup : l.Nodup)
   {n : Nat} (scope : ∀ w ∈ l,w<n) : fR n (f1 l) = l.length := by
 let p := eW n (f1 l)
 have eq : ∀ w,w ∈ p ↔ w ∈ l := by
   intro w;change w ∈ eW n (f1 l) ↔ w ∈ l;rw [members_mem,fK,decide_eq_true_eq]
   exact ⟨And.right,fun h => ⟨scope w h,h⟩⟩
 have np : p.Nodup := (List.nodup_range (n := n)).filter _
 have len : p.length = l.length := Nat.le_antisymm
   (np.length_le_of_subset fun w h => (eq w).mp h)
   (nodup.length_le_of_subset fun w h => (eq w).mpr h)
 exact (iN n (f1 l)).symm.trans len
set_option maxHeartbeats 1500000 in
theorem demand_count (v : K.Class) :
 (eW n
 (neighborhoods K.actualGraph v.val &&& K.unbranchMask)).length =
   (S.unbranchNbrs K.classBank (K.classWire v)).card := by
 rw [iN]
 have e := K.count_class_predicate (neighborhoods K.actualGraph v.val &&& K.unbranchMask)
  (fun w => ¬ S.Branch w /\ S.Adj (K.classWire v) w) (fun a => by
   rw [Nat.testBit_and,Bool.and_eq_true,K.graph_bit,K.unbranch_mask_bit]
   exact ⟨fun ⟨h₁,h₂⟩ => ⟨h₂,h₁⟩,fun ⟨h₁,h₂⟩ => ⟨h₂,h₁⟩⟩)
 rw [e]
 simp [Sparse.unbranchNbrs,Sparse.unbranchReps,Finset.filter_filter]
set_option maxHeartbeats 1500000 in
theorem other_bit (v w : K.Class) :
   (gI n v.val).testBit w.val = true ↔ w ≠ v := by
 have hi := nR w.isLt
 unfold gI
 rw [Nat.testBit_xor,hi,Bool.true_xor,fH]
 by_cases h : w = v
 · simp [h]
 · have h' : w.val ≠ v.val := fun e => h (Fin.ext e)
   simp [h,h']
set_option maxHeartbeats 1500000 in
theorem peer_count (v : K.Class) (b : Nat)
 (branch : ∀ w : K.Class,b.testBit w.val = true ↔ S.Branch (K.classWire w)) :
 ((eW n (b &&& gI n v.val)).filter
 (eJ K.actualGraph (fD K.actualGraph) v.val)).length =
   (S.dominated K.classBank (K.classWire v)).card := by
 let list := (eW n (b &&& gI n v.val)).filter
  (eJ K.actualGraph (fD K.actualGraph) v.val)
 have nd : list.Nodup := ((List.nodup_range (n := n)).filter _).filter _
 have scope : ∀ w ∈ list,w<n := fun w h => (members_mem.mp (List.mem_filter.mp h).1).1
 have count := mF list nd scope
 have matchesBit (w : K.Class) : (f1 list).testBit w.val = true ↔
   (S.Branch (K.classWire w) /\ K.classWire w ≠ K.classWire v) ∧
   S.dominates K.classBank (K.classWire v) (K.classWire w) := by
  rw [fK,decide_eq_true_eq,List.mem_filter,members_mem,
   Nat.testBit_and,Bool.and_eq_true,branch,K.other_bit,K.actual_possible_iff]
  have one : w ≠ v ↔ K.classWire w ≠ K.classWire v :=
   ⟨fun h e => h (K.classWire_injective e),fun h e => h (congrArg K.classWire e)⟩
  rw [one]
  exact ⟨fun ⟨⟨_,p⟩,d⟩ => ⟨p,d⟩,fun ⟨p,d⟩ => ⟨⟨w.isLt,p⟩,d⟩⟩
 change list.length = _
 rw [←count,K.count_class_predicate _ (fun w =>
  (S.Branch w /\ w ≠ K.classWire v) /\ S.dominates K.classBank (K.classWire v) w) matchesBit]
 congr 1
 ext w
 simp only [Sparse.dominated,Sparse.branchReps,Finset.mem_filter,Finset.mem_erase]
 exact ⟨fun ⟨inBank,⟨isBranch,other⟩,dom⟩ => ⟨⟨other,inBank,isBranch⟩,dom⟩,
  fun ⟨⟨other,inBank,isBranch⟩,dom⟩ => ⟨inBank,⟨isBranch,other⟩,dom⟩⟩
set_option maxHeartbeats 1500000 in
theorem actual_pays {cap : Nat} (bound : S.excess <= cap) :
   pays K.actualGraph (fD K.actualGraph) K.unbranchMask cap = true := by
 classical
 let b := k9 n ^^^ K.unbranchMask
 have bcount : fR n b = (S.branchReps K.classBank).card := K.count_branch_mask
 have hclass (w : K.Class) : K.classWire w ∈ K.classBank :=
   mem_image_of_mem _ (mem_univ w)
 have hbranch := S.branch_count_le_excess K.classBank_end_unique
 simp only [pays,K.graph_length,Bool.and_eq_true,decide_eq_true_eq]
 refine ⟨bcount.trans_le (hbranch.trans bound),List.all_eq_true.mpr ?_⟩
 intro index hi
 let v : K.Class := ⟨index,(members_mem.mp hi).1⟩
 let demand := eW n (neighborhoods K.actualGraph v.val &&& K.unbranchMask)
 let peers := ((eW n (b &&& gI n v.val)).filter
   (eJ K.actualGraph (fD K.actualGraph) v.val)).length
 let extra := (eW n (neighborhoods K.actualGraph v.val &&& b)).any (fun w =>
   demand.all fun j => !eJ K.actualGraph (fD K.actualGraph) w j)
 apply decide_eq_true
 change demand.length + (if extra then 1 else 0) <= 2 + (cap-fR n b) + peers
 have needed := S.branch_graph_necessary K.classBank_subset K.classBank_end_unique (hclass v)
 have extra_necessary (hex : extra = true) : S.needsNewExit K.classBank (K.classWire v) := by
   obtain ⟨j,hj,yes⟩ := List.any_eq_true.mp hex;obtain ⟨hj',hit⟩ := members_mem.mp hj;rw [Nat.testBit_and,Bool.and_eq_true] at hit
   let w : K.Class := ⟨j,hj'⟩
   refine ⟨K.classWire w,mem_filter.mpr ⟨hclass w,(K.branch_mask_bit w).mp hit.2⟩,
     (K.graph_bit v w).mp hit.1,?_⟩
   intro u hu dom;obtain ⟨hu,huAdj⟩ := mem_filter.mp hu;obtain ⟨hu,huBranch⟩ := mem_filter.mp hu;obtain ⟨a,_,rfl⟩ := mem_image.mp hu
   have amem : a.val ∈ demand := by
     apply members_mem.mpr
     refine ⟨a.isLt,?_⟩
     rw [Nat.testBit_and,Bool.and_eq_true];exact ⟨(K.graph_bit v a).mpr huAdj,(K.unbranch_mask_bit a).mpr huBranch⟩
   have fail := List.all_eq_true.mp yes a.val amem;have success := (K.actual_possible_iff w a).mpr dom;change (!eJ K.actualGraph (fD K.actualGraph) w.val a.val) = true at fail;simp [success] at fail
 have extra_le : (if extra then (1 : Nat) else 0) ≤
     (if S.needsNewExit K.classBank (K.classWire v) then 1 else 0) := by
   by_cases h : extra = true
   · simp [h,extra_necessary h]
   · simp [h]
 have peerEq : peers = (S.dominated K.classBank (K.classWire v)).card :=
   K.peer_count v b K.branch_mask_bit
 rw [bcount,K.demand_count v,peerEq]
 omega
set_option maxHeartbeats 1500000 in
theorem unbranch_outside (i : Nat) (hi : n <= i) :
  K.unbranchMask.testBit i = false := by
 unfold unbranchMask
 rw [fK,decide_eq_false_iff_not]
 intro h
 obtain ⟨v,_,eq⟩ := List.mem_map.mp h
 have lt := v.isLt
 rw [eq] at lt
 omega
set_option maxHeartbeats 1500000 in
theorem class_unbranch_unique {v w r : K.Class}
 (hv : ¬ S.Branch (K.classWire v))
 (hw : ¬ S.Branch (K.classWire w))
 (hr : ¬ S.Branch (K.classWire r))
   (hvw : K.classAdj v w) (hvr : K.classAdj v r) : w = r := by
 obtain ⟨_,vg⟩ := S.find_and_exit (K.classWire_raw v) hv (K.classWire_raw w) hvw
 obtain ⟨_,wg⟩ := S.find_and_exit (K.classWire_raw w) hw (K.classWire_raw v) (S.adj_symm hvw)
 obtain ⟨_,rg⟩ := S.find_and_exit (K.classWire_raw r) hr (K.classWire_raw v) (S.adj_symm hvr)
 apply K.classWire_end_injective
 exact S.unbranch_neighbors_same_end
   (K.classWire_raw v) (K.classWire_raw w) (K.classWire_raw r) hvw hvr vg wg rg
set_option maxHeartbeats 1500000 in
theorem class_unbranch_cross {v w : K.Class}
 (hv : ¬ S.Branch (K.classWire v))
 (hw : ¬ S.Branch (K.classWire w))
 (hvw : K.classAdj v w) {a b : K.Class}
   (hva : K.classAdj v a) (hwb : K.classAdj w b) : K.classAdj a b := by
 obtain ⟨_,vg⟩ := S.find_and_exit (K.classWire_raw v) hv (K.classWire_raw w) hvw
 obtain ⟨_,wg⟩ := S.find_and_exit (K.classWire_raw w) hw (K.classWire_raw v) (S.adj_symm hvw)
 exact S.unbranch_neighbors_cross (K.classWire_raw v) (K.classWire_raw w)
   hvw vg wg (K.classWire_raw a) (K.classWire_raw b) hva hwb
set_option maxHeartbeats 1500000 in
theorem passing_of_arcs {g z : Graph} (width : g.length = n)
 (outside : ∀ (v : K.Class) j,g.length ≤ j -> arc g v.val j = false)
 (on : ∀ v w : K.Class,arc g v.val w.val = true -> K.classAdj v w)
 (off : ∀ v w : K.Class,arc z v.val w.val = true -> ¬ K.classAdj v w)
 {cap : Nat} (bound : S.excess <= cap) (payment : pays g z K.unbranchMask cap = true) :
   K.unbranchMask ∈ passingFast g z cap := by
 apply passingFast_of_cap _ _ _ payment
 · intro i h
   rw [width] at h;exact K.unbranch_outside i h
 · rw [width,K.count_branch_mask]
   exact (S.branch_count_le_excess K.classBank_end_unique).trans bound
 · intro p hp useP selected prior
   let v : K.Class := ⟨p,width ▸ hp⟩
   have vUn := (K.unbranch_mask_bit v).mp useP
   have idx (q : Nat) (hq : q ∈ selected) : q < n :=
     width ▸ (prior q hq).2.1
   let point (q : Nat) (hq : q ∈ selected) : K.Class := ⟨q,idx q hq⟩
   have pointUn (q : Nat) (hq : q ∈ selected) : ¬ S.Branch (K.classWire (point q hq)) :=
     (K.unbranch_mask_bit (point q hq)).mp (prior q hq).2.2
   have noConflict (a b : K.Class) (aUn : ¬ S.Branch (K.classWire a))
       (bUn : ¬ S.Branch (K.classWire b)) : g1 g z a.val b.val = false := by
     apply k3 (outside b);intro hab i j hi hj hai hbj
     let x : K.Class := ⟨i,width ▸ hi⟩
     let y : K.Class := ⟨j,width ▸ hj⟩
     have hxy := K.class_unbranch_cross aUn bUn (on a b hab) (on a x hai) (on b y hbj)
     refine ⟨Bool.eq_false_iff.mpr (fun yes => off x y yes hxy),?_⟩
     intro eq;have coincide : y = x := Fin.ext eq.symm;rw [coincide] at hxy;exact K.not_class_loop x hxy
   apply kC
   · intro q hq
     exact iU hp
       (noConflict v (point q hq) vUn (pointUn q hq))
       (noConflict (point q hq) v (pointUn q hq) vUn)
   · intro q hq r hr hpq hpr
     exact congrArg (fun w : K.Class => w.val) (K.class_unbranch_unique vUn (pointUn q hq) (pointUn r hr)
       (on v (point q hq) hpq) (on v (point r hr) hpr))
   · intro q hq hpq r hr
     apply Bool.eq_false_iff.mpr;intro hqr
     have eq := K.class_unbranch_unique (pointUn q hq) vUn (pointUn r hr)
       ((K.class_adj_symm v (point q hq)).mp (on v (point q hq) hpq))
       (on (point q hq) (point r hr) hqr)
     have contradictionEq : p = r := congrArg (fun w : K.Class => w.val) eq
     have earlier := (prior r hr).1;omega
end Numbered
end Group4.Fanout
namespace Target
open Group4.Fanout
open Group4.Finite (Matching Graph locate arcMasks neighborhoods arcs_testBit
 arc passingFast conflictMasks lY fD)
open Finset
def table : Nat := 250331997
def f0 (r c : Nat) : Bool := table.testBit (6*r+c)
def rowRange : List Nat := List.range 5
def colRange : List Nat := List.range 6
def range12 : List Nat := List.range 11
def h9 (m : Matching) (r c : Nat) : Bool :=
 !f0 r c && m.all (fun (p,q) => c != q && (f0 p c == f0 r q))
def fG : Nat -> Nat -> Matching -> List Matching
 | 0,_,m => [m]
 | k+1,r,m =>
   fG k (r+1) m ++ colRange.flatMap (fun c =>
     if h9 m r c then fG k (r+1) (m ++ [(r,c)]) else [])
def matchings : List Matching := fG 5 0 []
def classes (m : Matching) : List Nat :=
 let paired := m.map (fun (i,j) => (1 <<< i) ||| (1 <<< (5+j)))
 let used := paired.foldl (· ||| ·) 0
 paired ++ ((range12.filter (fun r => !used.testBit r)).map (fun r => 1 <<< r))
def iE (m : Matching) (label : Bool) : List (Nat × Nat) :=
 let reps := classes m
 rowRange.flatMap (fun r => colRange.filterMap (fun c =>
  if f0 r c == label then some (locate reps r,locate reps (5+c)) else none))
def eG (m : Matching) (label : Bool) : Graph :=
 arcMasks (classes m).length (iE m label)
def possible (cap : Nat) : List Matching :=
 matchings.filter fun m => !(passingFast (eG m true) (eG m false) cap).isEmpty
def jQ (left right : Nat × Nat) : Prop :=
 right.2 ≠ left.2 /\ f0 left.1 right.2 = f0 right.1 left.2
def n5 (lo span : Nat) (past future : Matching) : Prop :=
 (∀ a ∈ future,lo ≤ a.1 /\ a.1 < lo + span /\ a.2 < 6 /\ f0 a.1 a.2 = false) ∧
 future.Pairwise (fun a b => a.1 < b.1 /\ jQ a b) ∧
 ∀ a ∈ past,∀ b ∈ future,jQ a b
theorem j2 (span lo : Nat) (past future : Matching)
   (valid : n5 lo span past future) : past ++ future ∈ fG span lo past := by
 induction span generalizing lo past future with
 | zero =>
   cases future with
   | nil => simp [fG]
   | cons a tail =>
     have needs := valid.1 a (by simp);omega
 | succ span ih =>
   rcases future with _ | ⟨head,tail⟩
   · rw [fG]
     apply List.mem_append_left;exact ih (lo+1) past [] (by simp [n5])
   · have headSpec := valid.1 head (by simp)
     have split := List.pairwise_cons.mp valid.2.1
     by_cases atHead : head.1 = lo
     · rw [fG]
       apply List.mem_append_right;apply List.mem_flatMap.mpr
       refine ⟨head.2,List.mem_range.mpr headSpec.2.2.1,?_⟩
       have oldCompatible := fun a m => valid.2.2 a m head (by simp)
       have good : h9 past lo head.2 = true := by
         simp only [h9,Bool.and_eq_true]
         refine ⟨by simpa [<- atHead] using headSpec.2.2.2,?_⟩
         apply List.all_eq_true.mpr;intro a m;obtain ⟨ne,eq⟩ := oldCompatible a m;simpa [Bool.and_eq_true,← atHead] using And.intro ne eq
       rw [if_pos good]
       have entry : (lo,head.2) = head := by exact Prod.ext atHead.symm rfl
       rw [entry];change (past ++ ([head] ++ tail)) ∈ fG span (lo+1) (past ++ [head]);rw [<- List.append_assoc];apply ih (lo+1) (past ++ [head]) tail
       refine ⟨?_,split.2,?_⟩
       · intro b hb
         have h := valid.1 b (List.mem_cons_of_mem _ hb);have strict := (split.1 b hb).1;exact ⟨by omega,by omega,h.2.2⟩
       · intro a ma b mb
         rcases List.mem_append.mp ma with old | hit
         · exact valid.2.2 a old b (List.mem_cons_of_mem _ mb)
         · obtain rfl := List.mem_singleton.mp hit
           exact (split.1 b mb).2
     · rw [fG]
       apply List.mem_append_left;apply ih (lo+1) past (head :: tail)
       refine ⟨?_,valid.2⟩
       intro b mb;have h := valid.1 b mb
       have bottom : lo+1 <= b.1 := by
         rcases List.mem_cons.mp mb with rfl | ht
         · omega
         · have strict := (split.1 b ht).1
           omega
       exact ⟨bottom,by omega,h.2.2⟩
theorem nM {pairs : Matching} (valid : n5 0 5 [] pairs) : pairs ∈ matchings := by
 simpa [matchings] using j2 5 0 [] pairs valid
def fM (m : Matching) (q : Nat) : Nat :=
 (range12.find? (fun x => locate (classes m) x == q)).getD 0
def jL (m : Matching) (v w : Nat) : Bool :=
 v == w || m.any fun p => (v == p.1 && w == 5+p.2) || (w == p.1 && v == 5+p.2)
def mK (m : Matching) : Bool :=
 (range12.all fun v => decide (locate (classes m) v < (classes m).length)) &&
 (range12.all fun v => range12.all fun w =>
  (locate (classes m) v == locate (classes m) w) == jL m v w) &&
 ((List.range (classes m).length).all fun q =>
  decide (fM m q < 11) &&
   (locate (classes m) (fM m q) == q))
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem kP : matchings.all mK = true := by
 decide +kernel
theorem j7 {m : Matching} (hm : m ∈ matchings) : mK m = true :=
 List.all_eq_true.mp kP m hm
theorem iI {m : Matching} (hm : m ∈ matchings) {v : Nat} (hv : v < 11) :
   locate (classes m) v < (classes m).length := by
 have h := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (j7 hm)).1).1
 exact of_decide_eq_true (List.all_eq_true.mp h v (List.mem_range.mpr hv))
theorem mJ {m : Matching} (hm : m ∈ matchings) {v w : Nat}
 (hv : v < 11) (hw : w < 11) :
 locate (classes m) v = locate (classes m) w ↔
     v = w \/ ∃ p ∈ m,(v = p.1 /\ w = 5+p.2) \/ (w = p.1 /\ v = 5+p.2) := by
 have h₁ := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (j7 hm)).1).2
 have h₂ := List.all_eq_true.mp (List.all_eq_true.mp h₁ v (List.mem_range.mpr hv)) w
   (List.mem_range.mpr hw)
 have h := beq_iff_eq.mp h₂
 calc
   _ ↔ ((locate (classes m) v == locate (classes m) w) = true) := beq_iff_eq.symm
   _ ↔ _ := by rw [h];simp [jL,Bool.and_eq_true]
theorem gP {m : Matching} (hm : m ∈ matchings) {q : Nat}
 (hq : q < (classes m).length) :
   fM m q < 11 /\ locate (classes m) (fM m q) = q := by
 have h₁ := (Bool.and_eq_true_iff.mp (j7 hm)).2
 have h₂ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp h₁ q (List.mem_range.mpr hq))
 exact ⟨of_decide_eq_true h₂.1,beq_iff_eq.mp h₂.2⟩
theorem forcedArcs_mem {m : Matching} {label : Bool} {a b : Nat} :
 (a,b) ∈ iE m label ↔ ∃ r < 5,∃ c < 6,f0 r c = label ∧
     locate (classes m) r = a /\ locate (classes m) (5+c) = b := by
 unfold iE
 rw [List.mem_flatMap]
 constructor
 · rintro ⟨r,hr,hm⟩
   obtain ⟨c,hc,he⟩ := List.mem_filterMap.mp hm;have rr := List.mem_range.mp hr;have cc := List.mem_range.mp hc
   by_cases h : f0 r c = label
   · have ec : locate (classes m) r = a /\ locate (classes m) (5+c) = b := by
       simpa [h] using he
     exact ⟨r,rr,c,cc,h,ec.1,ec.2⟩
   · simp [h] at he
 · rintro ⟨r,hr,c,hc,h,hea,heb⟩
   refine ⟨r,List.mem_range.mpr hr,?_⟩
   exact List.mem_filterMap.mpr ⟨c,List.mem_range.mpr hc,by simp [h,hea,heb]⟩
theorem iD (m : Matching) (label : Bool) :
  (eG m label).length = (classes m).length := by
 simp [eG,arcMasks]
theorem i1 {m : Matching} (hm : m ∈ matchings) {label i j}
 (hi : i < (classes m).length) (hj : (classes m).length <= j) :
   (neighborhoods (eG m label) i).testBit j = false := by
 apply Bool.eq_false_iff.mpr
 intro on
 obtain ⟨⟨a,b⟩,he,side⟩ := (arcs_testBit (iE m label) hi).mp on
 obtain ⟨r,hr,c,hc,_,ea,eb⟩ := forcedArcs_mem.mp he
 rcases side with ⟨_,x⟩ | ⟨_,x⟩
 · change b = j at x
   have idx : locate (classes m) (5+c) < (classes m).length :=
     iI hm (by omega)
   rw [eb,x] at idx;omega
 · change a = j at x
   have idx : locate (classes m) r < (classes m).length :=
     iI hm (by omega)
   rw [ea,x] at idx;omega
theorem iK {m : Matching} (hm : m ∈ matchings) {label i j}
 (on : (neighborhoods (eG m label) i).testBit j = true) :
   i < (classes m).length /\ j < (classes m).length := by
 have hi : i < (classes m).length := by
   by_contra! h
   unfold neighborhoods at on
   have o := List.getD_eq_default (eG m label) 0 (n := i)
     (by simpa [iD] using h)
   rw [o,Nat.zero_testBit] at on
   contradiction
 refine ⟨hi,?_⟩
 by_contra! hj
 rw [i1 hm hi hj] at on
 contradiction
section EndMatching
variable {α : Type}
noncomputable def hH (left : Fin 5 -> α) (right : Fin 6 -> α) (r : Fin 5) : Option (Fin 6) := by
 classical
 exact if h : ∃ c,left r = right c then some (Classical.choose h) else none
private noncomputable def entryFromEnds (left : Fin 5 -> α) (right : Fin 6 -> α) (r : Fin 5) : Option (Nat × Nat) :=
 (hH left right r).map fun c => (r.val,c.val)
noncomputable def fQ (left : Fin 5 -> α) (right : Fin 6 -> α) : Matching :=
 (List.finRange 5).filterMap (entryFromEnds left right)
theorem nX {left : Fin 5 -> α} {right : Fin 6 -> α} {r c}
   (h : hH left right r = some c) : left r = right c := by
 unfold hH at h
 split_ifs at h with has
 · have eq := Option.some.inj h
   rw [←eq];exact Classical.choose_spec has
theorem mS {left : Fin 5 -> α} {right : Fin 6 -> α} {r c}
 (inj : Function.Injective right) (eq : left r = right c) :
   hH left right r = some c := by
 have has : ∃ c',left r = right c' := ⟨c,eq⟩
 unfold hH
 rw [dif_pos has]
 exact congrArg some (inj ((Classical.choose_spec has).symm.trans eq))
theorem iL {left : Fin 5 -> α} {right : Fin 6 -> α} {r p}
 (h : entryFromEnds left right r = some p) :
   ∃ c : Fin 6,p = (r.val,c.val) /\ left r = right c := by
 cases eq : hH left right r with
 | none => simp [entryFromEnds,eq] at h
 | some c =>
   have pe : (r.val,c.val) = p := by simpa [entryFromEnds,eq] using h
   exact ⟨c,pe.symm,nX eq⟩
theorem kV {left : Fin 5 -> α} {right : Fin 6 -> α} (inj : Function.Injective right)
   (r : Fin 5) (c : Fin 6) : (r.val,c.val) ∈ fQ left right ↔ left r = right c := by
 constructor
 · intro h
   obtain ⟨r',_,hr⟩ := List.mem_filterMap.mp h;obtain ⟨c',indices,eq⟩ := iL hr;have rr : r = r' := Fin.ext (congrArg Prod.fst indices);have cc : c = c' := Fin.ext (congrArg Prod.snd indices);simpa [rr,cc] using eq
 · intro h
   apply List.mem_filterMap.mpr
   refine ⟨r,by simp,?_⟩
   simp [entryFromEnds,mS inj h]
theorem matching_ready {left : Fin 5 -> α} {right : Fin 6 -> α}
 (rowInj : Function.Injective left)
 (zero : ∀ r c,left r = right c -> f0 r.val c.val = false)
 (cross : ∀ r r' c c',left r = right c -> left r' = right c' →
 f0 r.val c'.val = f0 r'.val c.val) :
   n5 0 5 [] (fQ left right) := by
 refine ⟨?_,?_,by simp⟩
 · intro p hp
   obtain ⟨r,_,ok⟩ := List.mem_filterMap.mp hp;obtain ⟨c,rfl,eq⟩ := iL ok;exact ⟨Nat.zero_le _,by simpa using r.isLt,c.isLt,zero _ _ eq⟩
 · unfold fQ
   refine List.Pairwise.filterMap _ ?_ (List.pairwise_lt_finRange 5)
   intro r r' strict p hp p' hp';obtain ⟨c,rfl,eq⟩ := iL hp;obtain ⟨c',rfl,eq'⟩ := iL hp'
   refine ⟨strict,?_,cross _ _ _ _ eq eq'⟩
   intro same;have hh : c' = c := Fin.ext same;have rr := rowInj (eq.trans ((congrArg right hh.symm).trans eq'.symm));exact (ne_of_lt strict) rr
variable {N : Nat} {D : OrderedCircuit N} (S : D.Sparse)
variable {left : Fin 5 -> Fin N} {right : Fin 6 -> Fin N}
variable (leftInput : ∀ r,left r ∈ D.input) (rightInput : ∀ c,right c ∈ D.input)
variable (agreesPairs : ∀ r c,S.Adj (left r) (right c) ↔ f0 r.val c.val = true)
theorem mO :
  ∀ r r' : Fin 5,r ≠ r' -> ∃ c : Fin 6,f0 r.val c.val ≠ f0 r'.val c.val := by
 decide +kernel
theorem mZ :
  ∀ c c' : Fin 6,c ≠ c' -> ∃ r : Fin 5,f0 r.val c.val ≠ f0 r.val c'.val := by
 decide +kernel
include leftInput agreesPairs in
theorem iG : Function.Injective (D.endWire ∘ left) := by
 intro r r' same
 by_contra ne
 obtain ⟨c,bad⟩ := mO r r' ne
 apply bad
 apply Bool.eq_iff_iff.mpr
 rw [<- agreesPairs r c,← agreesPairs r' c]
 exact S.same_end_twins (leftInput r) (leftInput r') same (right c)
include rightInput agreesPairs in
theorem iH : Function.Injective (D.endWire ∘ right) := by
 intro c c' same
 by_contra ne
 obtain ⟨r,bad⟩ := mZ c c' ne
 apply bad
 apply Bool.eq_iff_iff.mpr
 rw [<- agreesPairs r c,← agreesPairs r c']
 have eq := S.same_end_twins (rightInput c) (rightInput c') same (left r)
 exact ⟨fun h => S.adj_symm (eq.mp (S.adj_symm h)),
  fun h => S.adj_symm (eq.mpr (S.adj_symm h))⟩
include leftInput rightInput agreesPairs in
theorem mA (r : Fin 5) (c : Fin 6) (eq : D.endWire (left r) = D.endWire (right c)) :
  f0 r.val c.val = false := by
 apply Bool.eq_false_iff.mpr
 intro yes
 exact S.pos_distinct_ends (leftInput r) (rightInput c) ((agreesPairs r c).mpr yes) eq
include leftInput rightInput agreesPairs in
theorem lI (r r' : Fin 5) (c c' : Fin 6)
 (eq : D.endWire (left r) = D.endWire (right c))
 (eq' : D.endWire (left r') = D.endWire (right c')) :
  f0 r.val c'.val = f0 r'.val c.val := by
 apply Bool.eq_iff_iff.mpr
 rw [<- agreesPairs r c',← agreesPairs r' c]
 have a := S.same_end_twins (leftInput r) (rightInput c) eq (right c')
 have b := S.same_end_twins (leftInput r') (rightInput c') eq' (right c)
 exact ⟨fun h => b.mpr (S.adj_symm (a.mp h)),
  fun h => a.mpr (S.adj_symm (b.mp h))⟩
include leftInput rightInput agreesPairs in
theorem o0 : n5 0 5 [] (fQ (D.endWire ∘ left) (D.endWire ∘ right)) :=
 matching_ready (iG S leftInput agreesPairs)
  (mA S leftInput rightInput agreesPairs)
  (lI S leftInput rightInput agreesPairs)
include rightInput agreesPairs in
theorem l1 (r : Fin 5) (c : Fin 6) :
 (r.val,c.val) ∈ fQ (D.endWire ∘ left) (D.endWire ∘ right) ↔
 D.endWire (left r) = D.endWire (right c) :=
 kV (iH S rightInput agreesPairs) r c
end EndMatching
structure Realization {N : Nat} {D : OrderedCircuit N} (S : D.Sparse) where
 wire : Fin 11 -> Fin N
 wire_input : ∀ v,wire v ∈ D.input
 table_agreement : ∀ (r : Fin 5) (c : Fin 6),
   S.Adj (wire (Fin.castAdd 6 r)) (wire (Fin.natAdd 5 c)) ↔ f0 r.val c.val = true
namespace Realization
variable {N : Nat} {D : OrderedCircuit N} {S : D.Sparse} (K : Realization S)
abbrev row (r : Fin 5) : Fin N := K.wire (Fin.castAdd 6 r)
abbrev col (c : Fin 6) : Fin N := K.wire (Fin.natAdd 5 c)
noncomputable def matching : Matching :=
 fQ (D.endWire ∘ K.row) (D.endWire ∘ K.col)
theorem matching_ready : n5 0 5 [] K.matching :=
 o0 S (fun r => K.wire_input _) (fun c => K.wire_input _) K.table_agreement
theorem matching_mem (r : Fin 5) (c : Fin 6) :
 (r.val,c.val) ∈ K.matching ↔ D.endWire (K.row r) = D.endWire (K.col c) :=
 l1 S (fun c => K.wire_input _) K.table_agreement r c
theorem endpoints_rows_injective : Function.Injective (D.endWire ∘ K.row) :=
 iG S (fun r => K.wire_input _) K.table_agreement
theorem endpoints_cols_injective : Function.Injective (D.endWire ∘ K.col) :=
 iH S (fun r => K.wire_input _) K.table_agreement
theorem matching_listed : K.matching ∈ matchings := nM K.matching_ready
theorem iX (v : Fin 11) (hv : v.val < 5) :
 v = Fin.castAdd 6 (⟨v.val,hv⟩ : Fin 5) := Fin.ext rfl
theorem j6 (v : Fin 11) (hv : ¬ v.val < 5) :
  v = Fin.natAdd 5 (⟨v.val-5,by have := v.isLt;omega⟩ : Fin 6) := by
 apply Fin.ext
 simp
 omega
theorem endpoints_same_raw_iff (v w : Fin 11) :
 D.endWire (K.wire v) = D.endWire (K.wire w) ↔
 v = w \/ ∃ p ∈ K.matching,
       (v.val = p.1 /\ w.val = 5+p.2) \/ (w.val = p.1 /\ v.val = 5+p.2) := by
 constructor
 · intro eq
   by_cases vR : v.val < 5 <;> by_cases wR : w.val < 5
   · left
     rw [iX v vR,iX w wR] at eq;apply Fin.ext
     exact congrArg (fun q : Fin 5 => q.val) (K.endpoints_rows_injective eq)
   · right
     rw [iX v vR,j6 w wR] at eq;have hw := w.isLt;have yes := (K.matching_mem ⟨v.val,vR⟩ ⟨w.val-5,by omega⟩).mpr eq;exact ⟨(v.val,w.val-5),yes,Or.inl ⟨rfl,by omega⟩⟩
   · right
     rw [j6 v vR,iX w wR] at eq;have hv := v.isLt;have yes := (K.matching_mem ⟨w.val,wR⟩ ⟨v.val-5,by omega⟩).mpr eq.symm;exact ⟨(w.val,v.val-5),yes,Or.inr ⟨rfl,by omega⟩⟩
   · left
     rw [j6 v vR,j6 w wR] at eq;have h : v.val - 5 = w.val - 5 := congrArg Fin.val (K.endpoints_cols_injective eq);exact Fin.ext (by omega)
 · rintro (rfl | ⟨p,hp,hpair⟩)
   · rfl
   · obtain ⟨_,pr,pc,_⟩ := K.matching_ready.1 p hp
     let r : Fin 5 := ⟨p.1,by simpa using pr⟩
     let c : Fin 6 := ⟨p.2,pc⟩
     have same := (K.matching_mem r c).mp hp
     rcases hpair with ⟨rv,wv⟩ | ⟨wv,rv⟩
     · have eq1 : v = Fin.castAdd 6 r := Fin.ext rv
       have eq2 : w = Fin.natAdd 5 c := Fin.ext (by simpa [c,Nat.add_comm] using wv);simpa only [eq1,eq2] using same
     · have eq1 : w = Fin.castAdd 6 r := Fin.ext wv
       have eq2 : v = Fin.natAdd 5 c := Fin.ext (by simpa [c,Nat.add_comm] using rv);simpa only [eq1,eq2] using same.symm
theorem endpoints_class_eq (v w : Fin 11) :
 D.endWire (K.wire v) = D.endWire (K.wire w) ↔
  locate (classes K.matching) v.val = locate (classes K.matching) w.val := by
 rw [K.endpoints_same_raw_iff,mJ K.matching_listed v.isLt w.isLt]
 simp only [Fin.ext_iff]
abbrev Class := Fin (classes K.matching).length
noncomputable def classIndex (v : Fin 11) : K.Class :=
 ⟨locate (classes K.matching) v.val,iI K.matching_listed v.isLt⟩
noncomputable def classRaw (q : K.Class) : Fin 11 :=
 ⟨fM K.matching q.val,
  (gP K.matching_listed q.isLt).1⟩
theorem classIndex_raw (q : K.Class) : K.classIndex (K.classRaw q) = q :=
 Fin.ext (gP K.matching_listed q.isLt).2
theorem classRaw_end (v : Fin 11) :
  D.endWire (K.wire (K.classRaw (K.classIndex v))) = D.endWire (K.wire v) := by
 apply (K.endpoints_class_eq _ _).mpr
 exact congrArg Fin.val (K.classIndex_raw (K.classIndex v))
noncomputable def numbered : Numbered S (classes K.matching).length where
 classWire q := K.wire (K.classRaw q)
 classWire_raw q := K.wire_input (K.classRaw q)
 classWire_end_injective := by
   intro p q eq;have same := (K.endpoints_class_eq _ _).mp eq;have idx : K.classIndex (K.classRaw p) = K.classIndex (K.classRaw q) := Fin.ext same
   rwa [K.classIndex_raw,K.classIndex_raw] at idx
theorem class_adj_on_original (v w : Fin 11) :
 K.numbered.classAdj (K.classIndex v) (K.classIndex w) ↔
   S.Adj (K.wire v) (K.wire w) := by
 have first := S.same_end_twins (K.numbered.classWire_raw _) (K.wire_input v) (K.classRaw_end v)
  (K.numbered.classWire (K.classIndex w))
 have second := S.same_end_twins (K.numbered.classWire_raw _) (K.wire_input w) (K.classRaw_end w)
  (K.wire v)
 exact first.trans ⟨fun h => S.adj_symm (second.mp (S.adj_symm h)),
  fun h => S.adj_symm (second.mpr (S.adj_symm h))⟩
theorem graph_sample_bit (r : Fin 5) (c : Fin 6) :
 (neighborhoods K.numbered.actualGraph (K.classIndex (Fin.castAdd 6 r)).val).testBit
  (K.classIndex (Fin.natAdd 5 c)).val = f0 r.val c.val := by
 apply Bool.eq_iff_iff.mpr
 rw [K.numbered.graph_bit]
 exact (K.class_adj_on_original _ _).trans (K.table_agreement r c)
theorem forced_arc_correct {label : Bool} {v w : K.Class}
 (h : (neighborhoods (eG K.matching label) v.val).testBit w.val = true) :
   (neighborhoods K.numbered.actualGraph v.val).testBit w.val = label := by
 obtain ⟨e,he,side⟩ := (arcs_testBit (iE K.matching label) v.isLt).mp h
 rcases e with ⟨a,b⟩
 obtain ⟨r,hr,c,hc,entry,ea,eb⟩ := forcedArcs_mem.mp he
 let rr : Fin 5 := ⟨r,hr⟩
 let cc : Fin 6 := ⟨c,hc⟩
 have aidx : (K.classIndex (Fin.castAdd 6 rr)).val = a := ea
 have bidx : (K.classIndex (Fin.natAdd 5 cc)).val = b := eb
 have direct := K.graph_sample_bit rr cc
 rw [aidx,bidx] at direct
 have ev : (neighborhoods K.numbered.actualGraph a).testBit b = label := direct.trans entry
 rcases side with ⟨x,y⟩ | ⟨x,y⟩
 · change a = v.val at x
   change b = w.val at y
   rwa [x,y] at ev
 · change b = v.val at x
   change a = w.val at y;rw [x,y] at ev;apply Bool.eq_iff_iff.mpr;rw [<- ev,K.numbered.graph_bit,K.numbered.graph_bit];exact K.numbered.class_adj_symm _ _
theorem forced_passing {cap : Nat} (bound : S.excess <= cap) :
   K.numbered.unbranchMask ∈ passingFast (eG K.matching true) (eG K.matching false) cap := by
 have width := iD K.matching true
 have htrue : ∀ a b,arc (eG K.matching true) a b = true →
     arc K.numbered.actualGraph a b = true := by
   intro a b h;obtain ⟨ha,hb⟩ := iK K.matching_listed h;exact K.forced_arc_correct (v := ⟨a,ha⟩) (w := ⟨b,hb⟩) h
 have hfalse : ∀ a b,arc (eG K.matching false) a b = true →
     arc (fD K.numbered.actualGraph) a b = true := by
   intro a b h;obtain ⟨ha,hb⟩ := iK K.matching_listed h
   let v : K.Class := ⟨a,ha⟩
   let w : K.Class := ⟨b,hb⟩
   apply (K.numbered.complement_graph_bit v w).mpr;intro adj;have no := K.forced_arc_correct (v := v) (w := w) h;have yes := (K.numbered.graph_bit v w).mpr adj;rw [no] at yes
   contradiction
 have payment := lY (width.trans K.numbered.graph_length.symm) htrue hfalse
   (K.numbered.actual_pays bound)
 apply K.numbered.passing_of_arcs width _ _ _ bound payment
 · intro v j hj
   rw [width] at hj;exact i1 K.matching_listed v.isLt hj
 · intro v w h
   exact (K.numbered.graph_bit v w).mp (htrue _ _ h)
 · intro v w h
   exact (K.numbered.complement_graph_bit v w).mp (hfalse _ _ h)
end Realization
end Target
namespace Target
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents
open PEqualNP.MetaComplexity.NestedCover
open Group4.Fanout
open Group4.Finite (Matching Graph passingFast grow conflictMasks pays)
structure ProducerRow18 where
 matching : Matching
 positive : Graph
 negative : Graph
 conflict : Graph
 masks : List Nat
def ProducerRow18.check (row : ProducerRow18) : Bool :=
 decide (eG row.matching true = row.positive ∧
  eG row.matching false = row.negative ∧
  conflictMasks row.positive row.negative = row.conflict ∧
  (grow row.positive row.conflict row.positive.length 0 6 0).filter
   (fun u => pays row.positive row.negative u 6) = row.masks)
def ProducerRow18.cases (row : ProducerRow18) : List (Matching × Nat) :=
 row.masks.map fun u => (row.matching,u)
theorem ProducerRow18.mask_mem {N : Nat} {D : OrderedCircuit N} {S : D.Sparse}
 (K : Realization S) (cap : S.excess <= 6) {row : ProducerRow18}
 (same : row.matching = K.matching) (j7 : row.check = true) :
   K.numbered.unbranchMask ∈ row.masks := by
 obtain ⟨positive,negative,incompat,payment⟩ :=
   of_decide_eq_true (show decide _ = true from j7)
 rw [same] at positive negative
 have hit := K.forced_passing cap
 unfold passingFast at hit
 rwa [positive,negative,incompat,payment] at hit
def decW (k raw cur sh : Nat) (acc : List Nat) : Nat × Nat × List Nat :=
 match k with
 | 0 => (cur,sh,acc)
 | j + 1 =>
   let d := raw &&& 31
   let cur' := cur ||| ((d &&& 15) <<< sh)
   if d < 16 then decW j (raw >>> 5) 0 0 (cur' :: acc)
   else decW j (raw >>> 5) cur' (sh + 4) acc
def o5 : Nat -> List Nat -> Nat -> Nat -> List Nat -> List Nat
 | _,[],_,_,acc => acc
 | lastK,[w],cur,sh,acc => (decW lastK w cur sh acc).2.2
 | lastK,w :: ws,cur,sh,acc =>
   let r := decW 100 w cur sh acc
   o5 lastK ws r.1 r.2.1 r.2.2
def decVW (lastK : Nat) (ws : List Nat) : List Nat :=
 (o5 lastK ws 0 0 []).reverse
def decPairs : Nat -> List Nat -> List (Nat × Nat) × List Nat
 | 0,r => ([],r)
 | k + 1,a :: b :: r =>
   let q := decPairs k r
   ((a,b) :: q.1,q.2)
 | _ + 1,_ => ([],[])
def o6 : Nat -> List Nat -> List (Matching × List Nat)
 | 0,_ => []
 | k + 1,nm :: r =>
   let p := decPairs nm r
   match p.2 with
   | np :: r2 => (p.1,r2.take np) :: o6 k (r2.drop np)
   | [] => []
 | _ + 1,[] => []
def p8 (k lastK : Nat) (ws : List Nat) : List (Matching × List Nat) :=
 o6 k (decVW lastK ws)
def producerMaskMenu : List (Matching × List Nat) := p8 29 14 [0xe0b41969c2cb505204420da01f4032c0f018703c16832d0b2d5108110836807d00d301b6034e148410c42b5052a88a408bd01fa02b50dc14aa5210269c820,0x8260382e01c0a8aa0689a0e8ba303c148510c47148721a948218443540d0741301c170460384e054550344d0745d052144311c521c86a42086110c32c0f01,0x888432844e807d0344532108508853884a1086d00fa020088111a0e81e04c1702a30912a4a410c81186d00fa01a50348904320441b403e808032044a81a0e,0x186340e681e0c0308041b403e80f019505c0f07c15832b06156ac84080429c87390ec3f10200aa0683a0381e02a0a4488a268a49928aae2104328461a4436,0x48d621942100c380f0324c92500ca108062c0f02a0c842142100c741f04508402540d07407046058560381e05455188e0b8ae0a4888629464390d48410c20,0x88d221842500d300e03c5062500c21280618d05c0f0601940215a429c84500490140d00c07040b041504a08623710821942101150740705c0580e0780c932,0x1301c1700e07844941]
def producerMasks (matching : Matching) : List Nat :=
 (producerMaskMenu.lookup matching).getD []
def g8 (matching : Matching) : ProducerRow18 :=
 let positive := eG matching true
 let negative := eG matching false
 ⟨matching,positive,negative,conflictMasks positive negative,producerMasks matching⟩
def rows18 : List ProducerRow18 := matchings.map g8
theorem oM : matchings = rows18.map ProducerRow18.matching := by
 simp [rows18,List.map_map,Function.comp_def,g8]
def fB (matching : Matching) : Bool :=
 decide (passingFast (eG matching true) (eG matching false) 6 =
  producerMasks matching)
def eT (start : Nat) : List Matching :=
 (matchings.drop start).take 15
theorem pA : (eT 0).all fB = true := by decide +kernel
theorem p7 : (eT 15).all fB = true := by decide +kernel
theorem p6 : (eT 30).all fB = true := by decide +kernel
theorem p5 : (eT 45).all fB = true := by decide +kernel
theorem pB : matchings = eT 0 ++ eT 15 ++ eT 30 ++ eT 45 := by decide +kernel
theorem iZ : matchings.all fB = true := by
 rw [pB]
 simp only [List.all_append,Bool.and_self,pA,p7,p6,p5]
theorem lV : rows18.all ProducerRow18.check = true := by
 rw [rows18,List.all_map]
 apply List.all_eq_true.mpr
 intro matching member
 have result := List.all_eq_true.mp iZ matching member
 simp only [fB,decide_eq_true_eq] at result
 simpa [g8,ProducerRow18.check,passingFast] using result
def producerCases18 : List (Matching × Nat) := rows18.flatMap ProducerRow18.cases
theorem kE {N : Nat} {D : OrderedCircuit N} {S : D.Sparse}
 (K : Realization S) (cap : S.excess <= 6) :
   (K.matching,K.numbered.unbranchMask) ∈ producerCases18 := by
 have listed := K.matching_listed
 rw [oM] at listed
 obtain ⟨row,member,same⟩ := List.mem_map.mp listed
 have mask := row.mask_mem K cap same (List.all_eq_true.mp lV row member)
 apply List.mem_flatMap.mpr
 refine ⟨row,member,List.mem_map.mpr ?_⟩
 exact ⟨_,mask,by rw [same]⟩
end Target
namespace Group4.Fanout.OrderedCircuit.Sparse
open Finset
variable {N : Nat} {D : OrderedCircuit N} (S : D.Sparse)
def OnSide (_ : D.Sparse) (gate vertex parent : Fin N) : Prop :=
 D.isOr gate = false /\ parent ∈ D.parents gate /\ D.value {vertex} parent = true ∧
   ∀ other ∈ D.parents gate,other ≠ parent -> D.value {vertex} other = false
theorem side_unique {g v a b : Fin N} (ha : S.OnSide g v a) (hb : S.OnSide g v b) : a = b := by
 by_contra ne
 have notB := ha.2.2.2 b hb.2.1 (Ne.symm ne)
 exact Bool.false_ne_true (notB.symm.trans hb.2.2.1)
theorem side_of_parents {g v a b : Fin N} (hg : D.isOr g = false)
 (ha : a ∈ D.parents g) (hb : b ∈ D.parents g) (neq : a ≠ b)
 (yes : D.value {v} a = true) (no : D.value {v} b = false) :
   S.OnSide g v a := by
 refine ⟨hg,ha,yes,?_⟩
 intro w hw hn
 rw [fN ha hb neq,mem_insert,mem_singleton] at hw
 exact (hw.resolve_left hn) ▸ no
theorem pair_crosses {v w : Fin N} (hv : v ∈ D.input) (hw : w ∈ D.input) (h : S.Adj v w) :
   ∃ g a b,a ≠ b /\ S.OnSide g v a /\ S.OnSide g w b := by
 obtain ⟨g,op,_,_,a,ha,b,hb,ne,vA,wA,vB,wB⟩ := S.first_meet hv hw h
 exact ⟨g,a,b,ne,S.side_of_parents op ha hb ne vA vB,
   S.side_of_parents op hb ha ne.symm wB wA⟩
theorem pin_occupies_side {u g : Fin N} (hu : u ∈ D.input) (exit : D.AndExit u g) :
   S.OnSide g u (D.endWire u) := by
 refine ⟨exit.2,D.exit_parent exit,S.own_end hu,?_⟩
 intro w hw hne
 apply Bool.eq_false_iff.mpr
 intro yes
 exact D.no_path_to_partner exit hw hne ((D.unbranch_singleton hu exit w).mp yes)
theorem pin_neighbors_cross {u v g : Fin N} (hu : u ∈ D.input) (hv : v ∈ D.input)
 (edge : S.Adj u v) (exit : D.AndExit u g) :
   ∃ parent,parent ≠ D.endWire u /\ S.OnSide g v parent := by
 obtain ⟨z,hz,ne⟩ := D.other_parent exit
 have zero : D.value {v} (D.endWire u) = false := by
   apply Bool.eq_false_iff.mpr;intro yes;exact (S.support_not_adj hu hv yes) edge
 exact ⟨z,ne,S.side_of_parents exit.2 hz (D.exit_parent exit) ne
   (S.exit_guard hu hv edge exit hz ne) zero⟩
theorem pin_own_side_dominates {u v g : Fin N} (hu : u ∈ D.input)
 (h : S.OnSide g v (D.endWire u)) :
 ∀ w,S.Adj u w -> S.Adj v w := S.support_dominates hu h.2.2.1
theorem onSide_boundary {g v a : Fin N} (side : S.OnSide g v a) :
   g ∈ eV D.parents (S.active v) := by
 rcases side with ⟨op,ha,active,other⟩
 have gi : g ∉ D.input := by
   intro gi;simp [D.inputParents _ gi] at ha
 have ne : ∃ b ∈ D.parents g,b ≠ a := by
   have card := D.parentsCard _ gi
   obtain ⟨b,hb⟩ := card_pos.mp (show 0 < ((D.parents g).erase a).card by
     rw [card_erase_of_mem ha,card]
     decide)
   exact ⟨b,mem_of_mem_erase hb,ne_of_mem_erase hb⟩
 obtain ⟨b,hb,bne⟩ := ne
 have off : g ∉ S.active v := by
   intro live;have yes := S.active_eq.mp live;rw [D.gateValue _ _ gi,if_neg (by simp [op]),decide_eq_true_eq] at yes;exact Bool.false_ne_true ((other b hb bne).symm.trans (yes b hb))
 simp only [eV,mem_filter,mem_univ,true_and]
 exact ⟨off,a,S.active_eq.mpr active,ha⟩
theorem cut_budget {v : Fin N} (hv : v ∈ D.input) (branch : Finset (Fin N))
 (eachBranch : ∀ w ∈ branch,2 ≤ D.outdeg w) (gates : Finset (Fin N))
 (counted : ∀ g ∈ gates,∃ parent,S.OnSide g v parent) :
   gates.card <= 1 + (S.active v ∩ branch).card + (S.excess - branch.card) := by
 apply Nat.le_trans _ (S.boundary_le_branch_excess hv branch eachBranch)
 apply card_le_card
 intro g hg
 obtain ⟨p,hp⟩ := counted g hg
 exact S.onSide_boundary hp
end Group4.Fanout.OrderedCircuit.Sparse
namespace Group4.CutCheck
structure Cut where
 posA : Nat
 posB : Nat
 negA : Nat
 negB : Nat
 pinA : Nat
 pinB : Nat
deriving DecidableEq
def flip (c : Cut) : Cut :=
 ⟨c.posB,c.posA,c.negB,c.negA,c.pinB,c.pinA⟩
def i6 (v : Nat) (c : Cut) : Cut :=
 if c.posA.testBit v then c else flip c
def touches (v : Nat) (c : Cut) : Bool := (c.posA ||| c.posB).testBit v
def nP (a b : Cut) : Option Cut :=
 let r : Cut := ⟨a.posA ||| b.posA,a.posB ||| b.posB,a.negA ||| b.negA,
   a.negB ||| b.negB,a.pinA ||| b.pinA,a.pinB ||| b.pinB⟩
 if (r.posA &&& r.posB) != 0 || (r.posA &&& r.negA) != 0 || (r.posB &&& r.negB) != 0 ||
     (a.pinA != 0 && b.pinA != 0) || (a.pinB != 0 && b.pinB != 0)
 then none else some r
def i9 {α : Type} : List α -> List (α × List α)
 | [] => []
 | h :: t => (h,t) :: (i9 t).map fun (x,rest) => (x,h :: rest)
def gV {α : Type} : List α -> List (α × α × List α)
 | [] => []
 | a :: rest =>
   (i9 rest).map (fun (b,gI) => (a,b,gI)) ++
   (gV rest).map (fun (b,c,gI) => (b,c,a :: gI))
def next (v : Nat) (cuts : List Cut) : List (List Cut) :=
 let used := cuts.filter (touches v)
 let other := cuts.filter (fun c => !touches v c)
 (gV used).filterMap fun (a,b,rest) =>
  (nP (i6 v a) (i6 v b)).map fun output => output :: (rest ++ other)
def jO (cap : List Nat) (cuts : List Cut) (v : Nat) : Nat :=
 ((cuts.filter (touches v)).length - cap.getD v 0)
theorem jY {α : Type} (prior after : List α) (chosen : α) :
   (chosen,prior ++ after) ∈ i9 (prior ++ chosen :: after) := by
 induction prior with
 | nil => simp [i9]
 | cons a rest ih =>
   rw [List.cons_append,List.cons_append,i9];apply List.mem_cons_of_mem;exact List.mem_map.mpr ⟨(chosen,rest ++ after),ih,rfl⟩
theorem hX {α : Type} (prior between after : List α) (a b : α) :
 (a,b,prior ++ between ++ after) ∈
     gV (prior ++ a :: (between ++ b :: after)) := by
 induction prior with
 | nil =>
   apply List.mem_append_left;exact List.mem_map.mpr ⟨(b,between ++ after),jY between after b,rfl⟩
 | cons x rest ih =>
   rw [List.cons_append,List.cons_append,List.cons_append,gV];apply List.mem_append_right;exact List.mem_map.mpr ⟨(a,b,rest ++ between ++ after),ih,rfl⟩
end Group4.CutCheck
namespace Group4.CutCheck
def lQ (a b : Cut) : Bool :=
 if a.posA ≠ b.posA then decide (a.posA < b.posA)
 else if a.posB ≠ b.posB then decide (a.posB < b.posB)
 else if a.negA ≠ b.negA then decide (a.negA < b.negA)
 else decide (a.negB <= b.negB)
def insert (x : Cut) : List Cut -> List Cut
 | [] => [x]
 | y :: ys => if lQ x y then x :: y :: ys else y :: insert x ys
def fX (cuts : List Cut) : List Cut :=
 cuts.foldr (fun c rest => let d := flip c;insert (if lQ c d then c else d) rest) []
end Group4.CutCheck
namespace Group4.CutCheck
structure Model (cap : List Nat) where
 side : Nat -> Nat -> Bool -> Bool
 opposite : ∀ gate v,side gate v false = true -> side gate v true = false
 capacity : ∀ (v : Nat) (gates : List Nat),gates.Nodup →
   (∀ g ∈ gates,∃ b,side g v b = true) -> gates.length ≤ cap.getD v 0
structure Paints {cap : List Nat} (M : Model cap) (c : Cut) (g : Nat) (o : Bool) : Prop where
 left : ∀ v,c.posA.testBit v = true -> M.side g v o = true
 right : ∀ v,c.posB.testBit v = true -> M.side g v (!o) = true
 forbidsLeft : ∀ v,c.negA.testBit v = true -> M.side g v o = false
 forbidsRight : ∀ v,c.negB.testBit v = true -> M.side g v (!o) = false
def kR (c : Cut) : Prop := c.pinA = 0 /\ c.pinB = 0
def g6 {cap : List Nat} (M : Model cap) (board : List Cut) : Prop :=
 ∀ c ∈ board,kR c /\ ∃ code : Nat × Bool,Paints M c code.1 code.2
private theorem noDouble {cap : List Nat} (M : Model cap)
 {g v : Nat} {o : Bool} (a : M.side g v o = true)
   (b : M.side g v (!o) = true) : False := by
 cases o
 · exact Bool.false_ne_true ((M.opposite g v a).symm.trans b)
 · exact Bool.false_ne_true ((M.opposite g v b).symm.trans a)
private theorem paintedFlip {cap : List Nat} {M : Model cap} {g : Nat} {o : Bool}
   {c : Cut} (h : Paints M c g o) : Paints M (flip c) g (!o) := by
 refine ⟨h.right,?_,h.forbidsRight,?_⟩
 · simpa [flip] using h.left
 · simpa [flip] using h.forbidsLeft
theorem j0 {cap : List Nat} {M : Model cap} {g v : Nat} {o : Bool}
 {c : Cut} (h : Paints M c g o) (touch : touches v c = true) :
   ∃ color : Bool,Paints M (i6 v c) g color /\ M.side g v color = true := by
 rw [touches,Nat.testBit_or,Bool.or_eq_true] at touch
 by_cases yes : c.posA.testBit v = true
 · exact ⟨o,by simpa [i6,yes] using h,h.left _ yes⟩
 · have other := touch.resolve_left yes
   exact ⟨!o,by simpa [i6,yes] using paintedFlip h,h.right _ other⟩
theorem nA {c : Cut} (base : kR c) (v : Nat) : kR (i6 v c) := by
 rcases base with ⟨a,b⟩
 by_cases has : c.posA.testBit v = true <;> simp [i6,has,kR,flip,a,b]
private theorem noOverlap {p q : Nat}
 (separate : ∀ v,p.testBit v = true -> q.testBit v = true -> False) :
   p &&& q = 0 := by
 apply Nat.eq_of_testBit_eq
 intro v
 simp only [Nat.testBit_and,Nat.zero_testBit]
 cases hp : p.testBit v <;> cases hq : q.testBit v <;> first
 | rfl
 | exact False.elim (separate v hp hq)
private theorem paintedMerge {cap : List Nat} {M : Model cap} {g : Nat} {o : Bool}
 {a b : Cut} (ha : Paints M a g o) (hb : Paints M b g o)
   (pa : kR a) (pb : kR b) : ∃ r,nP a b = some r /\ kR r /\ Paints M r g o := by
 let r : Cut := ⟨a.posA ||| b.posA,a.posB ||| b.posB,a.negA ||| b.negA,
   a.negB ||| b.negB,a.pinA ||| b.pinA,a.pinB ||| b.pinB⟩
 have all : Paints M r g o := by
   constructor
   · intro v h
     simp only [r,Nat.testBit_or,Bool.or_eq_true] at h;exact h.elim (ha.left v) (hb.left v)
   · intro v h
     simp only [r,Nat.testBit_or,Bool.or_eq_true] at h;exact h.elim (ha.right v) (hb.right v)
   · intro v h
     simp only [r,Nat.testBit_or,Bool.or_eq_true] at h;exact h.elim (ha.forbidsLeft v) (hb.forbidsLeft v)
   · intro v h
     simp only [r,Nat.testBit_or,Bool.or_eq_true] at h;exact h.elim (ha.forbidsRight v) (hb.forbidsRight v)
 have cross : r.posA &&& r.posB = 0 := noOverlap
   (fun v x y => noDouble M (all.left v x) (all.right v y))
 have absentA : r.posA &&& r.negA = 0 := noOverlap
   (fun v x y => Bool.false_ne_true ((all.forbidsLeft v y).symm.trans (all.left v x)))
 have absentB : r.posB &&& r.negB = 0 := noOverlap
   (fun v x y => Bool.false_ne_true ((all.forbidsRight v y).symm.trans (all.right v x)))
 refine ⟨r,?_,?_,all⟩
 · change
     (if (r.posA &&& r.posB) != 0 || (r.posA &&& r.negA) != 0 || (r.posB &&& r.negB) != 0 ||
       (a.pinA != 0 && b.pinA != 0) || (a.pinB != 0 && b.pinB != 0)
     then none else some r) = some r
   simp [cross,absentA,absentB,pa.1,pa.2]
 · simp [r,kR,pa.1,pa.2,pb.1,pb.2]
theorem nZ {x a : Cut} {board : List Cut}
   (h : x ∈ insert a board) : x = a \/ x ∈ board := by
 induction board with
 | nil => simpa [insert] using h
 | cons y ys ih =>
   unfold insert at h
   split at h
   · exact List.mem_cons.mp h
   · rcases List.mem_cons.mp h with same | later
     · exact Or.inr (same ▸ List.mem_cons_self)
     · rcases ih later with head | rest
       · exact Or.inl head
       · exact Or.inr (List.mem_cons_of_mem _ rest)
theorem fC {cap : List Nat} {M : Model cap} {board : List Cut}
   (h : g6 M board) : g6 M (fX board) := by
 induction board with
 | nil => intro x hx;cases hx
 | cons a list ih =>
   have tail : g6 M list := fun c hc => h c (List.mem_cons_of_mem _ hc)
   intro c hc
   change c ∈ insert (if lQ a (flip a) then a else flip a) (fX list) at hc
   rcases nZ hc with new | old
   · obtain ⟨pins,s,actual⟩ := h a List.mem_cons_self
     rw [new]
     by_cases earlier : lQ a (flip a) = true
     · simpa [earlier] using h a List.mem_cons_self
     · simp only [earlier,ite_false]
       exact ⟨⟨pins.2,pins.1⟩,⟨s.1,!s.2⟩,paintedFlip actual⟩
   · exact ih tail c old
private theorem collision {α β : Type} [DecidableEq β] (f : α -> β) (l : List α)
 (duplicated : ¬(l.map f).Nodup) :
   ∃ pre mid post a b,l = pre ++ a :: (mid ++ b :: post) /\ f a = f b := by
 induction l with
 | nil => exact False.elim (duplicated List.nodup_nil)
 | cons a old ih =>
   by_cases ha : f a ∈ old.map f
   · obtain ⟨b,inB,eq⟩ := List.mem_map.mp ha
     obtain ⟨mid,post,form⟩ := List.append_of_mem inB;exact ⟨[],mid,post,a,b,by simp [form],eq.symm⟩
   · have rest : ¬List.Nodup (old.map f) := by
       intro yes;exact duplicated (List.nodup_cons.mpr ⟨ha,yes⟩)
     obtain ⟨pre,mid,post,b,c,form,eq⟩ := ih rest;exact ⟨a::pre,mid,post,b,c,by simp [form],eq⟩
theorem lS {cap : List Nat} (M : Model cap) {board : List Cut} {v : Nat}
 (possible : g6 M board) (over : 0 < jO cap board v) :
   ∃ child ∈ next v board,g6 M child := by
 classical
 let used := board.filter (touches v)
 let code (c : Cut) : Nat × Bool :=
   if h : c ∈ board then Classical.choose (possible c h).2 else (0,false)
 have paint (c : Cut) (hc : c ∈ board) : Paints M c (code c).1 (code c).2 := by
   have chosen := Classical.choose_spec (possible c hc).2;simpa [code,hc] using chosen
 have isOn (c : Cut) (hc : c ∈ used) : ∃ o,M.side (code c).1 v o = true := by
   have test := List.mem_filter.mp hc;obtain ⟨color,_,positive⟩ := j0 (paint c test.1) test.2;exact ⟨color,positive⟩
 let batch := used.map (fun c => (code c).1)
 have duplicate : ¬batch.Nodup := by
   intro no
   have less := M.capacity v batch no (by
     intro g hg;obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hg
     exact isOn c hc)
   have hf : batch.length = used.length := by simp [batch]
   change 0 < used.length - cap.getD v 0 at over;omega
 obtain ⟨pre,mid,post,a,b,shape,same⟩ := collision (fun c => (code c).1) used duplicate
 have ha : a ∈ used := by simp [shape]
 have hb : b ∈ used := by simp [shape]
 have aTest := List.mem_filter.mp ha
 have bTest := List.mem_filter.mp hb
 obtain ⟨oa,pa,ta⟩ := j0 (paint a aTest.1) aTest.2
 obtain ⟨ob,pb,tb⟩ := j0 (paint b bTest.1) bTest.2
 rw [<- same] at pb tb
 have color : oa = ob := by
   cases oa <;> cases ob
   · rfl
   · exact False.elim (noDouble M (o := false) ta tb)
   · exact False.elim (noDouble M (o := true) ta tb)
   · rfl
 rw [<- color] at pb
 obtain ⟨out,existsMerge,outZero,outPainted⟩ := paintedMerge pa pb
   (nA (possible a aTest.1).1 v) (nA (possible b bTest.1).1 v)
 let other := board.filter (fun c => !touches v c)
 let tail := pre ++ mid ++ post
 refine ⟨out :: (tail ++ other),?_,?_⟩
 · apply List.mem_filterMap.mpr
   refine ⟨(a,b,tail),?_,?_⟩
   · change (a,b,tail) ∈ gV used
     rw [shape];exact hX pre mid post a b
   · change ((nP (i6 v a) (i6 v b)).map (fun c => c :: (tail ++ other))) =
       some (out :: (tail ++ other))
     rw [existsMerge];rfl
 · intro c hc
   rcases List.mem_cons.mp hc with rfl | rest
   · exact ⟨outZero,⟨(code a).1,oa⟩,outPainted⟩
   · apply possible
     rcases List.mem_append.mp rest with before | elsewhere
     · have enters : c ∈ used := by
         change c ∈ (pre ++ mid) ++ post at before;rw [shape]
         rcases List.mem_append.mp before with earlier | later
         · rcases List.mem_append.mp earlier with first | middle
           · exact List.mem_append_left _ first
           · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_left _ middle))
         · exact List.mem_append_right _ (List.mem_cons_of_mem _
             (List.mem_append_right _ (List.mem_cons_of_mem _ later)))
       exact (List.mem_filter.mp enters).1
     · exact (List.mem_filter.mp elsewhere).1
end Group4.CutCheck
namespace Group4.CutCheck
open Finset
open Group4.Finite
open Group4.Fanout
open OrderedCircuit
def fL (n : Nat) (p : Nat -> Bool) : Nat :=
 f1 ((List.range n).filter p)
theorem rootMask_bit {n v : Nat} {p : Nat -> Bool} :
   (fL n p).testBit v = true ↔ v < n /\ p v = true := by
 simp [fL,fK]
def f6 (graph : Graph) (a b : Nat) : Bool :=
 (neighborhoods graph a).testBit b
def j9 (graph : Graph) (u : Nat) (a b : Nat) : Bool :=
 decide (a < b) && (!u.testBit a && (!u.testBit b && f6 graph a b))
def lP (a b : Nat) : Cut := ⟨1 <<< a,1 <<< b,0,0,0,0⟩
def hI (zeros : Graph) (a b : Nat) : Bool :=
 (a == b) || f6 zeros a b
def lX (n : Nat) (graph zeros : Graph) (u a b : Nat) : Bool :=
 (u.testBit b && decide (b ≠ a)) ||
  (List.range n).any (fun z => f6 graph a z && hI zeros b z)
def kU (n : Nat) (graph : Graph) (u a : Nat) : Bool :=
 (List.range n).any fun b => u.testBit b && f6 graph a b
def oN (n : Nat) (graph zeros : Graph) (u a : Nat) : Cut :=
 ⟨1 <<< a,fL n (f6 graph a),fL n (lX n graph zeros u a),
  if kU n graph u a then fL n (hI zeros a) else 0,0,0⟩
def kJ (n : Nat) (graph zeros : Graph) (u : Nat) : List Cut :=
 ((List.range n).flatMap fun a =>
  (List.range n).filterMap fun b =>
   if j9 graph u a b then some (lP a b) else none) ++
  ((List.range n).filterMap fun a =>
   if u.testBit a then some (oN n graph zeros u a) else none)
theorem lW {n u : Nat} {graph zeros : Graph} {c : Cut}
 (member : c ∈ kJ n graph zeros u) :
 (∃ a b : Fin n,j9 graph u a.val b.val = true /\ c = lP a.val b.val) ∨
     (∃ a : Fin n,u.testBit a.val = true /\ c = oN n graph zeros u a.val) := by
 rcases List.mem_append.mp member with edge | pin
 · obtain ⟨a,ha,hit⟩ := List.mem_flatMap.mp edge
   obtain ⟨b,hb,found⟩ := List.mem_filterMap.mp hit;have aLt : a < n := List.mem_range.mp ha;have bLt : b < n := List.mem_range.mp hb
   by_cases h : j9 graph u a b = true
   · exact Or.inl ⟨⟨a,aLt⟩,⟨b,bLt⟩,h,by simpa [h,eq_comm] using found⟩
   · simp [h] at found
 · obtain ⟨a,ha,found⟩ := List.mem_filterMap.mp pin
   have aLt : a < n := List.mem_range.mp ha
   by_cases h : u.testBit a = true
   · exact Or.inr ⟨⟨a,aLt⟩,h,by simpa [h,eq_comm] using found⟩
   · simp [h] at found
def gE (n u : Nat) : Nat :=
 (List.range n).countP (fun w => !u.testBit w)
def fZ (n : Nat) (graph zeros : Graph) (u v w : Nat) : Bool :=
 !u.testBit w && (List.range n).all (fun z => !f6 graph w z || !hI zeros v z)
def lN (n maxExcess : Nat) (graph zeros : Graph) (u v : Nat) : Nat :=
 if u.testBit v then 1 else
  1 + (maxExcess - gE n u) + (List.range n).countP (fZ n graph zeros u v)
def jE (n maxExcess : Nat) (graph zeros : Graph) (u : Nat) : List Nat :=
 (List.range n).map (lN n maxExcess graph zeros u)
theorem nF {n v : Nat} (maxExcess : Nat) (graph zeros : Graph) (u : Nat) (h : v < n) :
   (jE n maxExcess graph zeros u).getD v 0 = lN n maxExcess graph zeros u v := by
 rw [List.getD_eq_getElem _ _ (by simpa [jE] using h)]
 simp [jE]
theorem iT (n : Nat) (p : Nat -> Bool) :
   (List.range n).countP p = ((univ : Finset (Fin n)).filter (fun v => p v.val = true)).card := by
 let marks := (List.range n).filter p
 let indices := (univ : Finset (Fin n)).filter (fun v => p v.val = true)
 have eq : marks.toFinset = indices.image Fin.val := by
   ext j
   rw [List.mem_toFinset,mem_image]
   constructor
   · intro h
     obtain ⟨h1,h2⟩ : j < n /\ p j = true := by simpa [marks] using h
     exact ⟨⟨j,h1⟩,by simp [indices,h2],rfl⟩
   · rintro ⟨j,h,rfl⟩
     have k : p j.val = true := (mem_filter.mp h).2;simp [marks,j.isLt,k]
 have unique : marks.Nodup := (List.nodup_range (n := n)).filter _
 calc
   (List.range n).countP p = marks.length := by simp [marks,List.countP_eq_length_filter]
   _ = marks.toFinset.card := (List.toFinset_card_of_nodup unique).symm
   _ = (indices.image Fin.val).card := by rw [eq]
   _ = indices.card := card_image_of_injective _ Fin.val_injective
section Actual
variable {N n : Nat} {D : OrderedCircuit N} (S : D.Sparse)
noncomputable def eZ (D : OrderedCircuit N) (g p : Fin N) : Bool := by
 classical
 exact decide (∃ a ∈ D.parents g,a < p)
theorem gS {g p q : Fin N} (hp : p ∈ D.parents g)
   (hq : q ∈ D.parents g) (ne : p ≠ q) : eZ D g q = !eZ D g p := by
 classical
 unfold eZ
 rw [fN hp hq ne]
 by_cases less : p < q
 · have notLess : ¬ q < p := not_lt_of_ge (le_of_lt less)
   simp [less,notLess]
 · have reverse : q < p := lt_of_le_of_ne (le_of_not_gt less) ne.symm
   simp [less,reverse]
noncomputable def eY (rep : Fin n -> Fin N) (g v : Nat) (b : Bool) : Bool := by
 classical
 exact if hg : g < N then
  if hv : v < n then
   decide (∃ p,S.OnSide ⟨g,hg⟩ (rep ⟨v,hv⟩) p /\ eZ D ⟨g,hg⟩ p = b)
  else false
 else false
theorem eS (rep : Fin n -> Fin N) (g : Fin N) (v : Fin n) (b : Bool) :
 eY S rep g.val v.val b = true ↔
  ∃ p,S.OnSide g (rep v) p /\ eZ D g p = b := by
 simp [eY,g.isLt,v.isLt]
theorem g5 (rep : Fin n -> Fin N) {g v : Nat} {b : Bool}
   (h : eY S rep g v b = true) : g < N /\ v < n := by
 by_cases gOk : g < N
 · by_cases vOk : v < n
   · exact ⟨gOk,vOk⟩
   · simp [eY,gOk,vOk] at h
 · simp [eY,gOk] at h
theorem i2 (rep : Fin n -> Fin N) (g v : Nat)
  (h : eY S rep g v false = true) : eY S rep g v true = false := by
 obtain ⟨gOk,vOk⟩ := g5 S rep h
 let g' : Fin N := ⟨g,gOk⟩
 let v' : Fin n := ⟨v,vOk⟩
 obtain ⟨a,sideA,colorA⟩ := (eS S rep g' v' false).mp h
 apply Bool.eq_false_iff.mpr
 intro both
 obtain ⟨b,sideB,colorB⟩ := (eS S rep g' v' true).mp both
 have e := S.side_unique sideA sideB
 rw [<- e,colorA] at colorB
 contradiction
theorem jC {v ex g p : Fin N} (vi : v ∈ D.input)
   (exit : D.AndExit v ex) (on : S.OnSide g v p) : g = ex := by
 have path := (D.unbranch_singleton vi exit p).mp on.2.2.1
 rcases D.end_or_follow (D.end_spec v) p path with last | ⟨next,hnext⟩
 · rw [last] at on
   exact D.unique_user exit.1 on.2.1
 · have eq := D.unique_user hnext.1 on.2.1
   have op := on.1;rw [eq,hnext.2] at op
   contradiction
theorem mP (rep : Fin n -> Fin N) (input : ∀ v,rep v ∈ D.input)
 (separate : Function.Injective (fun v => D.endWire (rep v)))
 (neighbors : ∀ a : Fin n,∃ b : Fin n,S.Adj (rep a) (rep b))
 (graph zeros : Graph) (u maxExcess : Nat)
 (edgeSpec : ∀ a b : Fin n,f6 graph a.val b.val = true -> S.Adj (rep a) (rep b))
 (noEdge : ∀ a b : Fin n,f6 zeros a.val b.val = true -> ¬ S.Adj (rep a) (rep b))
 (unbranchSpec : ∀ a : Fin n,u.testBit a.val = true ↔ ¬ S.Branch (rep a))
 (excessBound : S.excess <= maxExcess) (v : Fin n) (gates : Finset (Fin N))
 (counted : ∀ g ∈ gates,∃ p,S.OnSide g (rep v) p) :
   gates.card <= (jE n maxExcess graph zeros u).getD v.val 0 := by
 classical
 rw [nF _ _ _ _ v.isLt]
 by_cases noFork : u.testBit v.val = true
 · obtain ⟨w,adj⟩ := neighbors v
   obtain ⟨ex,hex⟩ := S.find_and_exit (input v) ((unbranchSpec v).mp noFork) (input w) adj
   have sub : gates ⊆ {ex} := by
     intro g hg;obtain ⟨p,hp⟩ := counted g hg;exact Finset.mem_singleton.mpr (jC S (input v) hex hp)
   have count := card_le_card sub;simpa [lN,noFork] using count
 · let forked := (univ : Finset (Fin n)).filter (fun w => !u.testBit w.val = true)
   let terminal (w : Fin n) := D.endWire (rep w)
   let branch := forked.image terminal
   have cardBranch : branch.card = gE n u := by
     rw [card_image_of_injective forked separate]
     exact (iT n (fun w => !u.testBit w)).symm
   have each : ∀ w ∈ branch,2 ≤ D.outdeg w := by
     intro w hw;obtain ⟨j,hj,rfl⟩ := mem_image.mp hw;have off : !u.testBit j.val = true := (mem_filter.mp hj).2
     have warm : S.Branch (rep j) := by
       by_contra no
       rw [(unbranchSpec j).mpr no] at off
       contradiction
     exact warm
   let sources := (univ : Finset (Fin n)).filter (fun w => fZ n graph zeros u v.val w.val = true)
   have inclusion : S.active (rep v) ∩ branch ⊆ sources.image terminal := by
     intro w hw;obtain ⟨j,hj,rfl⟩ := mem_image.mp (mem_inter.mp hw).2;have sig := S.active_eq.mp (mem_inter.mp hw).1
     have dominates (z : Fin n) (edge : f6 graph j.val z.val = true) :
         (!hI zeros v.val z.val) = true := by
       cases off : hI zeros v.val z.val
       · rfl
       exfalso
       have on := S.support_dominates (input j) sig (rep z) (edgeSpec j z edge)
       rcases Bool.or_eq_true_iff.mp off with same | known
       · have eq : v = z := Fin.ext (beq_iff_eq.mp same)
         exact S.not_loop (input z) (eq ▸ on)
       · exact noEdge v z known on
     exact mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,by
       unfold fZ;rw [Bool.and_eq_true]
       refine ⟨(mem_filter.mp hj).2,List.all_eq_true.mpr ?_⟩
       intro z hz
       let z' : Fin n := ⟨z,List.mem_range.mp hz⟩
       by_cases alt : f6 graph j.val z = true
       · exact Bool.or_eq_true_iff.mpr (Or.inr (dominates z' alt))
       · simp [Bool.eq_false_iff.mpr alt]⟩,rfl⟩
   have sigCount : (S.active (rep v) ∩ branch).card <= (List.range n).countP (fZ n graph zeros u v.val) := by
     exact (card_le_card inclusion).trans ((card_image_le).trans
       ((iT n (fZ n graph zeros u v.val)).symm.le))
   have spend := S.cut_budget (input v) branch each gates counted
   have extra : S.excess - branch.card <= maxExcess - gE n u := by
     rw [cardBranch];exact Nat.sub_le_sub_right excessBound _
   simp only [lN,noFork,Bool.false_eq_true,ite_false];omega
end Actual
end Group4.CutCheck
namespace Group4.CutCheck
open Finset
open Group4.Finite
open Group4.Fanout
open OrderedCircuit
section Actual
variable {N n : Nat} {D : OrderedCircuit N} (S : D.Sparse)
theorem i3 (rep : Fin n -> Fin N) (cap : List Nat)
 (bound : ∀ v : Fin n,∀ gates : Finset (Fin N),
 (∀ g ∈ gates,∃ p,S.OnSide g (rep v) p) -> gates.card ≤ cap.getD v.val 0)
 (v : Nat) (gates : List Nat) (unique : gates.Nodup)
 (hit : ∀ g ∈ gates,∃ b,eY S rep g v b = true) :
   gates.length <= cap.getD v 0 := by
 classical
 by_cases vOk : v < n
 · let j : Fin n := ⟨v,vOk⟩
   have bounded (g : Nat) (hg : g ∈ gates) : g < N := by
     obtain ⟨b,hb⟩ := hit g hg;exact (g5 S rep hb).1
   let actual := (univ : Finset (Fin N)).filter fun g => g.val ∈ gates
   have mapEq : actual.image Fin.val = gates.toFinset := by
     ext k
     rw [mem_image,List.mem_toFinset]
     constructor
     · rintro ⟨g,hg,rfl⟩
       exact (mem_filter.mp hg).2
     · intro hk
       let g : Fin N := ⟨k,bounded k hk⟩
       exact ⟨g,mem_filter.mpr ⟨mem_univ _,hk⟩,rfl⟩
   have count : actual.card = gates.length := by
     rw [<- List.toFinset_card_of_nodup unique,← mapEq,
       card_image_of_injective actual Fin.val_injective]
   have used := bound j actual (by
     intro g hg;obtain ⟨b,ok⟩ := hit g.val (mem_filter.mp hg).2;obtain ⟨p,on,_⟩ := (eS S rep g j b).mp ok
     exact ⟨p,on⟩)
   simpa [count,j] using used
 · cases gates with
   | nil => exact Nat.zero_le _
   | cons g gates =>
     obtain ⟨b,ok⟩ := hit g List.mem_cons_self;exact (vOk (g5 S rep ok).2).elim
noncomputable def kL (rep : Fin n -> Fin N) (input : ∀ v,rep v ∈ D.input)
 (separate : Function.Injective (fun v => D.endWire (rep v)))
 (neighbors : ∀ a : Fin n,∃ b : Fin n,S.Adj (rep a) (rep b))
 (graph zeros : Graph) (u maxExcess : Nat)
 (edgeSpec : ∀ a b : Fin n,f6 graph a.val b.val = true -> S.Adj (rep a) (rep b))
 (noEdge : ∀ a b : Fin n,f6 zeros a.val b.val = true -> ¬ S.Adj (rep a) (rep b))
 (unbranchSpec : ∀ a : Fin n,u.testBit a.val = true ↔ ¬ S.Branch (rep a))
   (excessBound : S.excess <= maxExcess) : Model (jE n maxExcess graph zeros u) where
 side := eY S rep
 opposite := i2 S rep
 capacity := i3 S rep _
   (mP S rep input separate neighbors graph zeros u maxExcess edgeSpec noEdge unbranchSpec excessBound)
theorem k4 {a v : Nat} (h : (1 <<< a).testBit v = true) : v = a := by
 rw [fH] at h
 exact of_decide_eq_true h
theorem kI (rep : Fin n -> Fin N) (input : ∀ v,rep v ∈ D.input)
 (separate : Function.Injective (fun v => D.endWire (rep v)))
 (neighbors : ∀ a : Fin n,∃ b : Fin n,S.Adj (rep a) (rep b))
 (graph zeros : Graph) (u maxExcess : Nat)
 (edgeSpec : ∀ a b : Fin n,f6 graph a.val b.val = true -> S.Adj (rep a) (rep b))
 (noEdge : ∀ a b : Fin n,f6 zeros a.val b.val = true -> ¬ S.Adj (rep a) (rep b))
 (unbranchSpec : ∀ a : Fin n,u.testBit a.val = true ↔ ¬ S.Branch (rep a))
 (excessBound : S.excess <= maxExcess) :
 g6 (kL S rep input separate neighbors graph zeros u maxExcess edgeSpec noEdge unbranchSpec
     excessBound) (kJ n graph zeros u) := by
 intro cut member
 rcases lW member with ⟨a,b,yes,rfl⟩ | ⟨a,unbranched,rfl⟩
 · have on : f6 graph a.val b.val = true := by
     simp only [j9,Bool.and_eq_true] at yes;exact yes.2.2.2
   obtain ⟨g,x,y,ne,hx,hy⟩ := S.pair_crosses (input a) (input b) (edgeSpec a b on)
   refine ⟨⟨rfl,rfl⟩,⟨g.val,eZ D g x⟩,⟨?_,?_,?_,?_⟩⟩
   · intro v vbit
     have same : v = a.val := k4 vbit;subst v;exact (eS S rep g a _).mpr ⟨x,hx,rfl⟩
   · intro v vbit
     have same : v = b.val := k4 vbit;subst v;exact (eS S rep g b _).mpr ⟨y,hy,gS hx.2.1 hy.2.1 ne⟩
   · intro v absent
     simp [lP] at absent
   · intro v absent
     simp [lP] at absent
 · obtain ⟨w,adj⟩ := neighbors a
   obtain ⟨g,exit⟩ := S.find_and_exit (input a) ((unbranchSpec a).mp unbranched) (input w) adj
   let endParent := D.endWire (rep a)
   have own : S.OnSide g (rep a) endParent := S.pin_occupies_side (input a) exit
   refine ⟨⟨rfl,rfl⟩,⟨g.val,eZ D g endParent⟩,⟨?_,?_,?_,?_⟩⟩
   · intro v vbit
     have same : v = a.val := k4 vbit;subst v;exact (eS S rep g a _).mpr ⟨endParent,own,rfl⟩
   · intro v vbit
     obtain ⟨vlt,neighbor⟩ := rootMask_bit.mp vbit
     let b : Fin n := ⟨v,vlt⟩
     obtain ⟨p,other,on⟩ := S.pin_neighbors_cross (input a) (input b)
       (edgeSpec a b neighbor) exit
     exact (eS S rep g b _).mpr ⟨p,on,gS own.2.1 on.2.1 other.symm⟩
   · intro v vbit
     obtain ⟨vlt,forbidden⟩ := rootMask_bit.mp vbit
     let b : Fin n := ⟨v,vlt⟩
     apply Bool.eq_false_iff.mpr;intro pos;obtain ⟨p,active,color⟩ := (eS S rep g b (eZ D g endParent)).mp pos
     have equality : p = endParent := by
       by_contra nonsame
       have reverse : endParent ≠ p := fun same => nonsame same.symm
       have oth := gS own.2.1 active.2.1 reverse
       have impossible : eZ D g endParent = !eZ D g endParent :=
         color.symm.trans oth
       cases eval : eZ D g endParent <;> simp [eval] at impossible
     have onEnd : S.OnSide g (rep b) (D.endWire (rep a)) := by
       rw [equality] at active;exact active
     unfold lX at forbidden;rw [Bool.or_eq_true] at forbidden
     rcases forbidden with alt | alt
     · rw [Bool.and_eq_true] at alt
       have noBranch : u.testBit b.val = true := alt.1;have neVal : b.val ≠ a.val := of_decide_eq_true alt.2;obtain ⟨w',adj'⟩ := neighbors b;obtain ⟨gb,exitb⟩ := S.find_and_exit (input b) ((unbranchSpec b).mp noBranch) (input w') adj'
       have path := (D.unbranch_singleton (input b) exitb (D.endWire (rep a))).mp onEnd.2.2.1;have ends := D.paths_join_at_end (D.end_spec (rep a)).1 path;exact neVal (congrArg Fin.val (separate ends).symm)
     · obtain ⟨w,wmem,collision⟩ := List.any_eq_true.mp alt
       let c : Fin n := ⟨w,List.mem_range.mp wmem⟩
       rw [Bool.and_eq_true] at collision;obtain ⟨aEdge,bAbsent⟩ := collision;have reached := S.pin_own_side_dominates (input a) onEnd (rep c) (edgeSpec a c aEdge)
       rcases Bool.or_eq_true_iff.mp bAbsent with same | known
       · have eq : b = c := Fin.ext (beq_iff_eq.mp same)
         exact S.not_loop (input c) (eq ▸ reached)
       · exact noEdge b c known reached
   · intro v absent
     change (if kU n graph u a.val then fL n (hI zeros a.val)
       else 0).testBit v = true at absent
     by_cases paired : kU n graph u a.val = true
     · rw [if_pos paired] at absent
       obtain ⟨vlt,off⟩ := rootMask_bit.mp absent
       let c : Fin n := ⟨v,vlt⟩
       obtain ⟨j,mem,hit⟩ := List.any_eq_true.mp paired
       let b : Fin n := ⟨j,List.mem_range.mp mem⟩
       have edge := edgeSpec a b (Bool.and_eq_true_iff.mp hit).2
       obtain ⟨gb,otherExit⟩ := S.find_and_exit (input b)
         ((unbranchSpec b).mp (Bool.and_eq_true_iff.mp hit).1) (input a) (S.adj_symm edge)
       have sameGate := S.matching_exits (input a) (input b) edge exit otherExit;subst gb;have ends := S.pos_distinct_ends (input a) (input b) edge;apply Bool.eq_false_iff.mpr;intro on;obtain ⟨p,active,color⟩ := (eS S rep g c _).mp on
       have otherParent : p ≠ endParent := by
         intro eq;rw [eq] at color
         cases val : eZ D g endParent <;> simp [val] at color
       have memP := active.2.1;rw [Sparse.parents_pair (D := D) exit otherExit ends,mem_insert,mem_singleton] at memP;have sameParent := memP.resolve_left otherParent;have signal : D.value {rep c} (D.endWire (rep b)) = true := sameParent ▸ active.2.2.1
       have adj := S.support_dominates (input b) signal (rep a) (S.adj_symm edge)
       rcases Bool.or_eq_true_iff.mp off with same | known
       · have eq : a = c := Fin.ext (beq_iff_eq.mp same)
         exact S.not_loop (input c) (eq ▸ adj)
       · exact noEdge a c known (S.adj_symm adj)
     · simp [paired] at absent
end Actual
end Group4.CutCheck
namespace Group4.Fanout.OrderedCircuit.Sparse
open Finset
open scoped BigOperators
variable {N : Nat} {D : OrderedCircuit N} (S : D.Sparse)
def activeExcess (x : Fin N) : Nat :=
 ∑ w ∈ S.active x,(D.outdeg w - 1)
def TightBoundary (x : Fin N) : Prop :=
 (eV D.parents (S.active x)).card = 1 + S.activeExcess x
theorem mC (A : Finset (Fin N)) (used : ∀ w ∈ A,1 ≤ D.outdeg w) :
 (∑ g : Fin N,(D.parents g ∩ A).card) =
  (∑ w ∈ A,(D.outdeg w - 1)) + A.card := by
 rw [<- hW D.parents A]
 change (∑ w ∈ A,D.outdeg w) = _
 rw [card_eq_sum_ones A,← sum_add_distrib]
 exact sum_congr rfl fun w hw => (Nat.sub_add_cancel (used w hw)).symm
def LiveInput (_shape : D.Sparse) (x : Fin N) : Prop :=
 x ∈ D.input
theorem live_is_input {x : Fin N} (hx : S.LiveInput x) : x ∈ D.input :=
 hx
theorem active_used {x : Fin N} (hx : S.LiveInput x) {w : Fin N}
   (hw : w ∈ S.active x) : 1 <= D.outdeg w := by
 have hn : w ≠ S.output := by
   intro eq;have on := S.active_eq.mp hw;rw [eq,S.singletonFalse x (S.live_is_input hx)] at on
   contradiction
 exact S.everyWireUsed w hn
theorem hC {A : Finset (Fin N)} {g : Fin N}
   (h : g ∈ eV D.parents A) : g ∉ A /\ ∃ p ∈ A,p ∈ D.parents g := by
 simpa only [eV,mem_filter,mem_univ,true_and] using h
theorem tight_parent_count {x g : Fin N} (hx : S.LiveInput x)
 (t : S.TightBoundary x) (hg : g ∈ S.active x) :
   (D.parents g ∩ S.active x).card <= 1 := by
 classical
 by_cases eq : g = x
 · subst g
   simp [D.inputParents _ (S.live_is_input hx)]
 let A := S.active x
 let B := eV D.parents A
 let f (w : Fin N) := (D.parents w ∩ A).card
 have xIn : x ∈ A := S.active_eq.mpr (by simp [D.inputValue _ _ (S.live_is_input hx)])
 have takeA (w : Fin N) (hw : w ∈ A.erase x) : 1 <= f w :=
   card_pos.mpr (S.active_parent (S.live_is_input hx) w (mem_of_mem_erase hw) (ne_of_mem_erase hw))
 have takeB (w : Fin N) (hw : w ∈ B) : 1 <= f w := by
   obtain ⟨_,p,hp,hread⟩ := hC (D := D) hw;exact card_pos.mpr ⟨p,mem_inter.mpr ⟨hread,hp⟩⟩
 have dis : Disjoint (A.erase x) B := by
   rw [Finset.disjoint_left];intro w ha hb;exact (hC (D := D) hb).1 (mem_of_mem_erase ha)
 by_contra! failure
 have strict : A.card - 1 < ∑ w ∈ A.erase x,f w := by
   have grow := Finset.sum_lt_sum (s := A.erase x) (f := fun _ => 1) (g := f)
     takeA ⟨g,mem_erase.mpr ⟨eq,hg⟩,failure⟩
   simpa [card_erase_of_mem xIn] using grow
 have bCount : B.card <= ∑ w ∈ B,f w := by
   simpa using Finset.sum_le_sum (s := B) (f := fun _ => 1) (g := f) takeB
 have fit := Finset.sum_le_sum_of_subset (f := f) (subset_univ (A.erase x ∪ B))
 rw [sum_union dis] at fit
 have total : ∑ w : Fin N,f w = S.activeExcess x + A.card :=
   mC A (fun w hw => S.active_used hx hw)
 have budget : B.card = 1 + S.activeExcess x := t
 have Apos : 0 < A.card := card_pos.mpr ⟨x,xIn⟩
 omega
theorem iC {g p : Fin N} (read : p ∈ D.parents g) : g ∉ D.input := by
 intro h
 simpa [D.inputParents _ h] using read
theorem active_or_of_tight {x g : Fin N} (hx : S.LiveInput x) (t : S.TightBoundary x)
   (gInput : g ∉ D.input) (on : g ∈ S.active x) : D.isOr g = true := by
 by_contra! hop
 have no : D.isOr g = false := Bool.eq_false_iff.mpr hop
 have all : D.parents g ⊆ S.active x := by
   have value := S.active_eq.mp on;rw [D.gateValue _ _ gInput] at value;intro p hp
   exact S.active_eq.mpr ((by simpa [no] using value :
     ∀ q ∈ D.parents g,D.value {x} q = true) p hp)
 have one := S.tight_parent_count hx t on
 rw [inter_eq_left.mpr all,D.parentsCard _ gInput] at one
 omega
theorem tight_onSide {x g p : Fin N} (hx : S.LiveInput x) (t : S.TightBoundary x)
 (op : D.isOr g = false) (read : p ∈ D.parents g) (active : p ∈ S.active x) :
   S.OnSide g x p := by
 refine ⟨op,read,S.active_eq.mp active,?_⟩
 intro q hq diff
 apply Bool.eq_false_iff.mpr
 intro qon
 have inputs := fN read hq diff.symm
 have gInput := iC read
 have on : D.value {x} g = true := D.gate_true gInput ⟨p,read,S.active_eq.mp active⟩ (by
   intro _;rw [inputs];intro w hw
   rcases mem_insert.mp hw with rfl | hw
   · exact S.active_eq.mp active
   · have eq : w = q := mem_singleton.mp hw
     subst w
     exact qon)
 exact Bool.false_ne_true (op.symm.trans (S.active_or_of_tight hx t gInput (S.active_eq.mpr on)))
end Group4.Fanout.OrderedCircuit.Sparse
namespace Group4.Fanout.OrderedCircuit.Sparse
open Finset
open scoped BigOperators
variable {N : Nat} {D : OrderedCircuit N} (S : D.Sparse)
private def otherExcess (D : OrderedCircuit N) (T : Finset (Fin N)) (w : Fin N) : Nat :=
 D.outdeg w - 1 - (if w ∈ T then 1 else 0)
private theorem split_excess (A T : Finset (Fin N)) (hT : ∀ w ∈ T,2 ≤ D.outdeg w) :
   (∑ w ∈ A,(D.outdeg w - 1)) = (A ∩ T).card + ∑ w ∈ A,otherExcess D T w := by
 have split (w : Fin N) : (D.outdeg w - 1) =
     (if w ∈ T then 1 else 0) + otherExcess D T w := by
   by_cases hit : w ∈ T
   · have pos := hT w hit
     simp only [otherExcess,hit,ite_true];omega
   · simp [otherExcess,hit]
 simp_rw [split]
 rw [sum_add_distrib]
 simp
theorem boundary_le_active_excess {x : Fin N} (hx : x ∈ D.input) :
   (eV D.parents (S.active x)).card <= 1 + S.activeExcess x := by
 have xIn : x ∈ S.active x := S.active_eq.mpr (by simp [D.inputValue _ _ hx])
 exact m6 D.parents (S.active x) xIn (S.active_parent hx)
set_option maxHeartbeats 1500000 in
theorem saturated_boundary (T allowed : Finset (Fin N)) {cap : Nat}
 (within : S.excess ≤ cap) (hT : ∀ w ∈ T,2 ≤ D.outdeg w)
 {v : Fin N} (input : v ∈ D.input)
 (limited : S.active v ∩ T ⊆ allowed)
 (enough : 1 + allowed.card + (cap - T.card) <= (eV D.parents (S.active v)).card) :
 S.TightBoundary v /\ allowed ⊆ S.active v ∧
     ∑ w ∈ S.active v,otherExcess D T w = cap - T.card := by
 have globalSplit := split_excess univ T hT
 rw [univ_inter] at globalSplit
 change S.excess = _ at globalSplit
 have localSplit : S.activeExcess v = (S.active v ∩ T).card +
     ∑ w ∈ S.active v,otherExcess D T w := split_excess (S.active v) T hT
 have fees := sum_le_sum_of_subset (f := otherExcess D T) (subset_univ (S.active v))
 have counts := card_le_card limited
 have boundary := S.boundary_le_active_excess input
 have exactCount : (S.active v ∩ T).card = allowed.card := by omega
 have equal : S.active v ∩ T = allowed := eq_of_subset_of_card_le limited exactCount.ge
 refine ⟨by unfold TightBoundary;omega,?_,by omega⟩
 intro w hw
 rw [<- equal] at hw
 exact (mem_inter.mp hw).1
theorem common_residual_branch (T X : Finset (Fin N)) {cap : Nat} (count : T.card < cap)
 (within : S.excess ≤ cap) (hT : ∀ w ∈ T,2 ≤ D.outdeg w)
 (nonempty : X.Nonempty)
 (each : ∀ v ∈ X,S.TightBoundary v ∧
 ∑ w ∈ S.active v,otherExcess D T w = cap - T.card) :
   ∃ p,2 ≤ D.outdeg p /\ ∀ v ∈ X,p ∈ S.active v /\ S.TightBoundary v := by
 obtain ⟨a,ha⟩ := nonempty
 have globalSplit := split_excess univ T hT
 rw [univ_inter] at globalSplit
 change S.excess = _ at globalSplit
 have paid : ∃ p ∈ S.active a,0 < otherExcess D T p := by
   by_contra! none
   have zero : ∑ w ∈ S.active a,otherExcess D T w = 0 :=
     sum_eq_zero fun w hw => Nat.eq_zero_of_le_zero (none w hw)
   have := (each a ha).2;omega
 obtain ⟨p,_,positive⟩ := paid
 refine ⟨p,by unfold otherExcess at positive;omega,?_⟩
 intro v hv
 refine ⟨?_,(each v hv).1⟩
 by_contra absent
 have spent := sum_le_sum_of_subset (f := otherExcess D T)
   (subset_univ (insert p (S.active v)))
 rw [sum_insert absent,(each v hv).2] at spent
 omega
end Group4.Fanout.OrderedCircuit.Sparse
namespace Group4.Fanout.OrderedCircuit.Sparse
open Finset
open scoped BigOperators
variable {N : Nat} {D : OrderedCircuit N} (S : D.Sparse)
theorem tight_group_boundaries (X : Finset (Fin N)) (p : Fin N)
 (nonempty : X.Nonempty) (input : ∀ x ∈ X,S.LiveInput x)
 (branch : 2 <= D.outdeg p)
 (each : ∀ x ∈ X,p ∈ S.active x /\ S.TightBoundary x) :
 ∃ g h,g ≠ h ∧
 (∃ a,∀ x ∈ X,S.OnSide g x a) ∧
     (∃ a,∀ x ∈ X,S.OnSide h x a) := by
 classical
 obtain ⟨seed,seedIn⟩ := nonempty
 let A : Finset (Fin N) := univ.filter fun w => ∀ x ∈ X,w ∈ S.active x
 let B := eV D.parents A
 let f (w : Fin N) := (D.parents w ∩ A).card
 have parts {w : Fin N} (hw : w ∈ A) (x : Fin N) (hx : x ∈ X) :
     w ∈ S.active x := (mem_filter.mp hw).2 x hx
 have pIn : p ∈ A := mem_filter.mpr ⟨mem_univ _,fun x hx => (each x hx).1⟩
 have f_le_one (g : Fin N) : f g <= 1 := by
   by_contra! big
   obtain ⟨a,ha⟩ := card_pos.mp (show 0 < f g by omega)
   have gI : 0 < ((D.parents g ∩ A).erase a).card := by
     rw [card_erase_of_mem ha];exact Nat.sub_pos_of_lt big
   obtain ⟨b,hb⟩ := card_pos.mp gI;have hA := mem_inter.mp ha;have hB := mem_inter.mp (mem_of_mem_erase hb);have pair := fN hA.1 hB.1 (ne_of_mem_erase hb).symm;have gInput := iC hA.1
   have gOn : g ∈ S.active seed := S.active_eq.mpr (D.gate_true gInput
     ⟨a,hA.1,S.active_eq.mp (parts hA.2 seed seedIn)⟩ (by
       intro _;rw [pair];intro w hw
       rcases mem_insert.mp hw with rfl | hw
       · exact S.active_eq.mp (parts hA.2 seed seedIn)
       · have eq : w = b := mem_singleton.mp hw
         subst w
         exact S.active_eq.mp (parts hB.2 seed seedIn)))
   have small := S.tight_parent_count (input seed seedIn) (each seed seedIn).2 gOn
   have subsets : D.parents g ∩ A ⊆ D.parents g ∩ S.active seed := by
     intro z hz;exact mem_inter.mpr ⟨(mem_inter.mp hz).1,parts (mem_inter.mp hz).2 seed seedIn⟩
   exact (not_lt_of_ge ((card_le_card subsets).trans small)) big
 let least := A.min' ⟨p,pIn⟩
 have leastIn : least ∈ A := A.min'_mem _
 have zero : f least = 0 := by
   apply card_eq_zero.mpr;apply eq_empty_of_forall_notMem;intro w hw;have fine := mem_inter.mp hw;have le : least <= w := A.min'_le _ fine.2;exact (not_lt_of_ge le) (D.earlier fine.1)
 have dis : Disjoint (A.erase least) B := by
   rw [Finset.disjoint_left];intro w wa wb;exact (hC (D := D) wb).1 (mem_of_mem_erase wa)
 have sub := subset_univ (A.erase least ∪ B)
 have sumSub : (∑ w ∈ A.erase least ∪ B,f w) = ∑ w : Fin N,f w := by
   apply sum_subset sub;intro w _ hn
   by_cases wIn : w ∈ A
   · have eq : w = least := by
       by_contra different
       exact hn (mem_union_left _ (mem_erase.mpr ⟨different,wIn⟩))
     simpa [eq] using zero
   · apply card_eq_zero.mpr
     apply eq_empty_of_forall_notMem;intro v hv;have edge := mem_inter.mp hv;apply hn
     exact mem_union_right _ (by
       simpa only [B,eV,mem_filter,mem_univ,true_and] using
         (show w ∉ A /\ ∃ y ∈ A,y ∈ D.parents w from ⟨wIn,v,edge.2,edge.1⟩))
 have upper := Finset.sum_le_sum (s := A.erase least ∪ B) (f := f) (g := fun _ => 1)
   (fun w _ => f_le_one w)
 rw [sumSub,← card_eq_sum_ones,card_union_of_disjoint dis,card_erase_of_mem leastIn] at upper
 have expense : 1 <= ∑ w ∈ A,(D.outdeg w - 1) := by
   have paid := single_le_sum (s := A) (f := fun v => D.outdeg v - 1) (fun _ _ => Nat.zero_le _) pIn
   omega
 have total := mC A (fun w hw => S.active_used (input seed seedIn) (parts hw seed seedIn))
 change (∑ g : Fin N,f g) = _ at total
 have positive : 0 < A.card := card_pos.mpr ⟨p,pIn⟩
 have many : 2 <= B.card := by omega
 obtain ⟨g,hg⟩ := card_pos.mp (show 0 < B.card by omega)
 obtain ⟨h,hh⟩ := card_pos.mp (show 0 < (B.erase g).card by rw [card_erase_of_mem hg];omega)
 have onSide (v : Fin N) (hv : v ∈ B) :
     ∃ a,∀ x ∈ X,S.OnSide v x a := by
   obtain ⟨out,a,inside,read⟩ := hC (D := D) hv;have vInput := iC read
   have isAnd : D.isOr v = false := by
     apply Bool.eq_false_iff.mpr;intro isOr;apply out
     refine mem_filter.mpr ⟨mem_univ _,?_⟩
     intro x hx;apply S.active_eq.mpr;apply D.gate_true vInput ⟨a,read,S.active_eq.mp (parts inside x hx)⟩;intro conflict;rw [isOr] at conflict
     contradiction
   exact ⟨a,fun x hx => S.tight_onSide (input x hx) (each x hx).2 isAnd read (parts inside x hx)⟩
 exact ⟨g,h,(ne_of_mem_erase hh).symm,onSide g hg,onSide h (mem_of_mem_erase hh)⟩
end Group4.Fanout.OrderedCircuit.Sparse
namespace Target.Producer
open Group4 Group4.Fanout Group4.CutCheck Group4.Finite
abbrev Pair := Nat × Nat
def nU (board : List Cut) : List (List Cut) :=
 (gV board).flatMap fun (a,b,tail) =>
  [b,CutCheck.flip b].filterMap (fun v => (nP a v).map fun w => fX (w :: tail))
def kO : Nat -> List Cut -> List (List Cut)
 | 0,b => [b]
 | n+1,b => b :: (nU b).flatMap (kO n)
structure Constraint where
 posL : Nat
 posR : Nat
 pureL : Nat
 pureR : Nat
 negL : Nat
 negR : Nat
deriving DecidableEq
def Constraint.empty : Constraint := ⟨0,0,0,0,0,0⟩
def allows (c : Constraint) (v x : Nat) : Bool :=
 (!c.posL.testBit v || x.testBit 0) && (!c.posR.testBit v || x.testBit 1) &&
 (!c.pureL.testBit v || x == 1) && (!c.pureR.testBit v || x == 2) &&
 (!c.negL.testBit v || x != 1) && (!c.negR.testBit v || x != 2)
def column (v : Nat) : List Constraint -> Nat -> List (List Nat)
 | [],_ => [[]]
 | c :: more,k =>
   (List.range 4).flatMap fun x =>
     if allows c v x && (x==0 || k>0) then
       (column v more (if x==0 then k else k-1)).map (x :: ·)
     else []
def used : List Nat -> Nat
 | [] => 0
 | x::xs => (if x==0 then 0 else 1)+used xs
def gT (rows : List Constraint) : List (Nat × Nat) -> List (List (List Nat))
 | [] => [[]]
 | vk::gI => (column vk.1 rows vk.2).flatMap fun c =>
   (gT rows gI).map (c :: ·)
def h4 (arcs : List (Nat × Nat)) (cols : List (List Nat)) : Bool :=
 arcs.all fun (i,j) => (cols.getD j []).zip (cols.getD i []) |>.all fun (a,b) =>
  a &&& b == a
def h8 (m : Nat) (cols : List (List Nat)) : Bool :=
 (List.range m).all fun w => cols.any fun col => col.getD w 0 != 0
def jV (caps : List (Nat × Nat)) (arcs : List (Nat × Nat)) (seed : List Constraint)
 (slack : Nat) : List (List (List Nat)) :=
 (List.range (slack+1)).flatMap fun extra =>
  let rows := seed ++ List.replicate extra Constraint.empty
  (gT rows caps).filter (fun mat => h4 arcs mat && h8 rows.length mat)
abbrev Arcs := List (Nat × Nat)
def gJ (n : Nat) (arcs : Arcs) (bits : Nat) : Nat :=
 bits ||| fL n (fun v => arcs.any fun vw => vw.1==v && bits.testBit vw.2)
def lE (n : Nat) (arcs : Arcs) (c : Cut) : Constraint :=
 ⟨gJ n arcs c.posA,gJ n arcs c.posB,c.posA,c.posB,c.negA,c.negB⟩
def spare (n u : Nat) := 6 - gE n u
def eO (n u : Nat) (arcs : Arcs) (v : Nat) :=
 (if u.testBit v then 1 else 2 + spare n u) + arcs.countP (fun vw=>vw.1==v)
def demand (qs : List Constraint) (v : Nat) := qs.countP (fun c => (c.posL ||| c.posR).testBit v)
def gY (cols : List (List Nat)) (j : Nat) : Pair :=
 (fL cols.length (fun v => ((cols.getD v []).getD j 0).testBit 0),
  fL cols.length (fun v => ((cols.getD v []).getD j 0).testBit 1))
def eP (m : Finite.Matching) (mask : Nat) : Nat :=
 fL 30 fun i => mask.testBit (Finite.locate (classes m) (i/6)) ||
  mask.testBit (Finite.locate (classes m) (5+(i % 6)))
def f5 (p : Pair) : Pair := (min p.1 p.2,max p.1 p.2)
def fT (x : Pair) : List Pair -> List Pair
 | [] => [x]
 | y::ys => if x.1 < y.1 || (x.1 == y.1 && x.2 <= y.2) then x::y::ys
     else y::fT x ys
def fY (ps : List Pair) : List Pair := ps.foldr fT []
def physical (m : Finite.Matching) (cols : List (List Nat)) : List Pair :=
 let rows := (cols.head?.getD []).length
 fY ((List.range rows).map fun j =>
  let (a,b) := gY cols j
  f5 (eP m a,eP m b))
def gO (xs : List Nat) : Nat := xs.countP (fun x => x == 1 || x == 2)
def jP (n u : Nat) (arcs : Arcs) (cols : List (List Nat)) (v : Nat) : Bool :=
 !u.testBit v && decide (eO n u arcs v <= gO (cols.getD v []))
def eU (n u : Nat) (a : Arcs) (v s : Nat) : Bool :=
 if s == n then decide (0 < spare n u) else s == v || a.contains (v,s)
def fO (n u : Nat) (arcs : Arcs) (cols : List (List Nat)) (s : Nat) : List Nat :=
 (List.range n).filter fun v => jP n u arcs cols v && eU n u arcs v s
def gA (vs : List Nat) (cols : List (List Nat)) (j : Nat) : Bool :=
 [1,2].any fun color => vs.all fun v => (cols.getD v []).getD j 0 == color
def gQ (n u : Nat) (arcs : Arcs) (cols : List (List Nat)) : Bool :=
 let rows := (cols.head?.getD []).length
 (List.range (n+1)).all fun s =>
   let vs := fO n u arcs cols s
   vs.isEmpty || decide (∃ i : Fin rows,∃ j : Fin rows,i ≠ j ∧
     gA vs cols i.val = true /\ gA vs cols j.val = true)
def gC (n u : Nat) (arcs : Arcs) (cols : List (List Nat)) (s : Nat) : List Nat :=
 (List.range n).filter fun v => (!u.testBit v &&
  decide (eO n u arcs v <= used (cols.getD v []))) && eU n u arcs v s
def gH (vs : List Nat) (cols : List (List Nat)) (j : Nat) (bit : Bool) : Bool :=
 vs.all fun v => ((cols.getD v []).getD j 0).testBit (if bit then 1 else 0)
def h5 (n u : Nat) (arcs : Arcs) (cols : List (List Nat)) : Bool :=
 let rows := (cols.head?.getD []).length
 (List.range (n+1)).all fun s =>
   let vs := gC n u arcs cols s
   vs.isEmpty || decide (∃ i : Fin rows,∃ a : Bool,∃ j : Fin rows,∃ b : Bool,
     (i ≠ j \/ a ≠ b) /\ gH vs cols i.val a = true /\ gH vs cols j.val b = true)
def oF (n : Nat) := (List.range n).map (fun i => 2^i)
def f7 (cols : List (List Nat)) := (List.range (cols.head?.getD []).length).map (gY cols)
def fV (n : Nat) (rows : List (Nat × Nat)) := 0 :: (oF n ++ rows.map (fun p => p.1 &&& p.2))
def maskNeeds (n : Nat) (rows : List (Nat × Nat)) :=
 ((rows.flatMap (fun p => [p.1,p.2])).filter (fun w => !(fV n rows).contains w)).dedup
def fF (p : Nat × Nat) : Bool := p.1 != 0 && p.2 != 0 && (p.1 &&& p.2) == 0
def iA (pool : List Nat) (w : Nat) : Bool :=
 pool.any fun a => decide (a < w) && (pool.any fun b => decide (b < w) && (a ||| b) == w)
def submasksFuel : Nat -> Nat -> List Nat
 | 0,w => (List.range (w + 1)).filter (fun a => (a ||| w) == w)
 | _ + 1,0 => [0]
 | k + 1,w + 1 =>
   let rest := submasksFuel k ((w + 1) / 2)
   let evens := rest.map (2 * ·)
   if (w + 1).testBit 0 then evens ++ rest.map (fun x => 2 * x + 1) else evens
def k0 (w : Nat) : List Nat :=
 (submasksFuel 16 w).filter (fun a => decide (0 < a) && decide (a < w))
def iO (seeds known : List Nat) (a b : Nat) : List Nat :=
 ((a :: b :: known).filter (fun x => !seeds.contains x)).dedup
def fI (seeds : List Nat) (budget : Nat) : Nat -> List Nat -> Bool
 | 0,known => decide (known.length <= budget)
 | fuel + 1,known =>
   decide (known.length <= budget) &&
     match known.find? (fun w => !iA (seeds ++ known) w) with
     | none => true
     | some w =>
       if known.length == budget then false
       else
         let sw := k0 w
         if known.length + 1 == budget then
           let pool := (seeds ++ known).filter (fun a => decide (0 < a) && decide (a < w) && ((a ||| w) == w))
           pool.any fun a => sw.any fun b =>
             (a ||| b) == w && fI seeds budget fuel (iO seeds known a b)
         else
           sw.any fun a => sw.any fun b =>
             decide (a < b) && (a ||| b) == w && fI seeds budget fuel (iO seeds known a b)
def j3 (cap n : Nat) (cols : List (List Nat)) : Bool :=
 let rows := f7 cols
 let base := rows.length + rows.countP fF
 let known := maskNeeds n rows
 decide (base + known.length <= cap+n) &&
  (if cap+n < base + known.length + 4 then
   fI (fV n rows) (cap+n-base) 4 known else true)
def hQ (n : Nat) (g z : Finite.Graph) (u : Nat) : Arcs :=
 (List.range n).flatMap fun v => (List.range n).filterMap fun w =>
  if v != w && !u.testBit v && fZ n g z u v w then some (v,w) else none
def o3 (arcs : Arcs) : Bool :=
 arcs.all fun (v,w) => !(arcs.contains (w,v)) && arcs.all (fun (x,y) => x != w || arcs.contains (v,y))
def j1 (m : Finite.Matching) (u : Nat) : List Arcs :=
 (hQ (classes m).length (eG m true) (eG m false) u).sublists.filter o3
end Target.Producer
namespace ProducerOrder
abbrev Pair := Nat × Nat
inductive Closure (history : List Nat) : Nat -> Prop where
 | zero : Closure history 0
 | prev {v} : v ∈ history -> Closure history v
 | join {a b} : Closure history a -> Closure history b -> Closure history (a ||| b)
 | meet {a b} : Closure history a -> Closure history b -> Closure history (a &&& b)
theorem Closure.zeroAt {ws : List Nat} {w p : Nat} (g : Closure ws w)
   (empty : ∀ a ∈ ws,a.testBit p = false) : w.testBit p = false := by
 induction g with
 | zero => simp
 | prev mem => exact empty _ mem
 | join _ _ x y => simp [Nat.testBit_or,x,y]
 | meet _ _ x y => simp [Nat.testBit_and,x,y]
theorem Closure.monoAt {ws : List Nat} {w p n : Nat} (g : Closure ws w)
 (inc : ∀ a ∈ ws,a.testBit p = true -> a.testBit n = true) :
   w.testBit p = true -> w.testBit n = true := by
 induction g with
 | zero => simp
 | prev mem => exact inc _ mem
 | join _ _ x y => simp only [Nat.testBit_or,Bool.or_eq_true];exact Or.imp x y
 | meet _ _ x y => simp only [Nat.testBit_and,Bool.and_eq_true];exact And.imp x y
inductive Generated : List Pair -> List Nat -> Prop where
 | nil : Generated [] []
 | gate {old s a b u v} : Generated old s -> Closure s u -> Closure s v →
   Generated ((a,b)::old) (((a ||| u) &&& (b ||| v))::s)
def iV (p n : Nat) : List Pair -> Bool × Bool
 | [] => (false,true)
 | (a,b)::more =>
   let (was,good) := iV p n more
   let possible := was || (a.testBit p && b.testBit p)
   let keeps := (!a.testBit p || a.testBit n) && (!b.testBit p || b.testBit n)
   (possible,good && (!possible || keeps))
theorem kF {ss : List Pair} {words : List Nat} (g : Generated ss words) (p n : Nat) :
 ((iV p n ss).1 = false -> ∀ w ∈ words,w.testBit p = false) ∧
   ((iV p n ss).2 = true -> ∀ w ∈ words,w.testBit p = true -> w.testBit n = true) := by
 induction g with
 | nil => simp
 | @gate old h a b u v g lu rv ih =>
   rcases e : iV p n old with ⟨was,good⟩
   simp only [e] at ih
   let z := (a ||| u) &&& (b ||| v)
   have zero (notWas : was = false) (no : (a.testBit p && b.testBit p) = false) :
       z.testBit p = false := by
     have x := lu.zeroAt (ih.1 notWas);have y := rv.zeroAt (ih.1 notWas);simpa [z,Nat.testBit_and,Nat.testBit_or,x,y] using no
   have mono (hg : good = true) (keepA : a.testBit p = true -> a.testBit n = true)
       (keepB : b.testBit p = true -> b.testBit n = true) :
       z.testBit p = true -> z.testBit n = true := by
     have x := lu.monoAt (ih.2 hg);have y := rv.monoAt (ih.2 hg);simp only [z,Nat.testBit_and,Nat.testBit_or,Bool.and_eq_true,Bool.or_eq_true];exact And.imp (Or.imp keepA x) (Or.imp keepB y)
   simp only [iV,e]
   constructor
   · intro impossible w hw
     have h0 : was = false /\ (a.testBit p && b.testBit p) = false := by simpa using impossible
     rcases List.mem_cons.mp hw with rfl | rest
     · exact zero h0.1 h0.2
     · exact ih.1 h0.1 _ rest
   · intro ok w hw
     simp only [Bool.and_eq_true] at ok;have good0 : good = true := ok.1
     rcases List.mem_cons.mp hw with rfl | rest
     · by_cases can : (was || (a.testBit p && b.testBit p)) = true
       · have keep := ok.2
         simp only [can,Bool.not_true,Bool.false_or,Bool.and_eq_true] at keep;apply mono good0
         · cases aa : a.testBit p <;> simp_all
         · cases bb : b.testBit p <;> simp_all
       · have h0 : was = false /\ (a.testBit p && b.testBit p) = false := by simpa using can
         intro on;have off := zero h0.1 h0.2;change z.testBit p = true at on;rw [off] at on
         contradiction
     · exact ih.2 good0 _ rest
end ProducerOrder
namespace ProducerWire
open Group4.Fanout
open Target ProducerOrder Finset
def bits (f : Nat -> Bool) : Nat -> Nat
 | 0 => 0
 | n+1 => bits f n ||| (if f n then 2^n else 0)
theorem bits_test (f : Nat -> Bool) (n i : Nat) :
   (bits f n).testBit i = (decide (i < n) && f i) := by
 induction n with
 | zero => simp [bits]
 | succ n ih =>
   rw [bits,Nat.testBit_or,ih]
   rcases Nat.lt_trichotomy i n with h | h | h
   · have h1 : i < n+1 := by omega
     have h2 : n ≠ i := by omega
     cases f n <;> simp [h,h1,h2]
   · subst i
     cases f n <;> simp
   · have h1 : ¬ i < n+1 := by omega
     have h0 : ¬ i < n := by omega
     have h2 : n ≠ i := by omega
     cases f n <;> simp [h1,h0,h2]
def packed (f : Fin 5 -> Fin 6 -> Bool) : Nat :=
 bits (fun k => f ⟨k / 6 % 5,Nat.mod_lt _ (by decide)⟩ ⟨k % 6,Nat.mod_lt _ (by decide)⟩) 30
theorem iQ (f g : Fin 5 -> Fin 6 -> Bool) :
   packed (fun r c => f r c || g r c) = packed f ||| packed g := by
 apply Nat.eq_of_testBit_eq
 intro i
 simp only [packed,Nat.testBit_or,bits_test]
 cases decide (i < 30) <;> simp
theorem lZ (f g : Fin 5 -> Fin 6 -> Bool) :
  packed (fun r c => f r c && g r c) = packed f &&& packed g := by
 apply Nat.eq_of_testBit_eq
 intro i
 simp only [packed,Nat.testBit_and,bits_test]
 cases decide (i < 30) <;> simp
theorem packed_zero : packed (fun _ _ => false) = 0 := by decide +kernel
variable {N : Nat} {D : OrderedCircuit N} {S : D.Sparse} (K : Realization S)
def reading (w : Fin N) : Nat := packed (fun r c => D.value {K.row r,K.col c} w)
def raw (w : Fin N) : Nat := packed (fun r c => D.value {K.row r} w || D.value {K.col c} w)
theorem l9 (w : Fin N) : raw K w ||| reading K w = reading K w := by
 rw [raw,reading,←iQ]
 congr 1
 funext r c
 have a : D.value {K.row r} w = true -> D.value {K.row r,K.col c} w = true :=
   D.value_mono (by simp) w
 have b : D.value {K.col c} w = true -> D.value {K.row r,K.col c} w = true :=
   D.value_mono (by simp) w
 cases h : D.value {K.row r} w <;> cases j : D.value {K.col c} w <;> simp_all
theorem oE {w : Fin N} (hw : w ∈ D.input) : raw K w = reading K w := by
 unfold raw reading
 congr 1
 funext r c
 simp [D.inputValue _ _ hw]
theorem nW : raw K S.output = 0 := by
 unfold raw
 convert packed_zero using 2
 funext r c
 simp [S.singletonFalse _ (K.wire_input _)]
theorem m2 : reading K S.output = 250331997 := by
 have eqn : (fun r c => D.value {K.row r,K.col c} S.output) =
     (fun r c => f0 r.val c.val) := by
   funext r c
   exact Bool.eq_iff_iff.mpr (K.table_agreement r c)
 rw [reading,eqn]
 decide +kernel
noncomputable def gG (w : Fin N) : Fin N × Fin N :=
 if h : w ∉ D.input then
  let ex := Finset.card_eq_two.mp (D.parentsCard w h)
  (ex.choose,ex.choose_spec.choose)
 else (w,w)
theorem i7 {w : Fin N} (hw : w ∉ D.input) :
   D.parents w = {(gG (D:=D) w).1,(gG (D:=D) w).2} := by
 simpa [gG,hw] using ((Finset.card_eq_two.mp (D.parentsCard w hw)).choose_spec.choose_spec).2
noncomputable def sides (w : Fin N) : Fin N × Fin N :=
 let p := gG (D:=D) w
 if raw K p.1 <= raw K p.2 then p else (p.2,p.1)
theorem sides_parents {w : Fin N} (hw : w ∉ D.input) :
   D.parents w = {(sides K w).1,(sides K w).2} := by
 by_cases h : raw K (gG (D:=D) w).1 <= raw K (gG (D:=D) w).2
 · simpa [sides,h] using i7 (D:=D) hw
 · simpa [sides,h,Finset.pair_comm] using i7 (D:=D) hw
theorem nE (w : Fin N) : raw K (sides K w).1 <= raw K (sides K w).2 := by
 by_cases h : raw K (gG (D:=D) w).1 <= raw K (gG (D:=D) w).2
 · simpa [sides,h] using h
 · simpa [sides,h] using le_of_not_ge h
noncomputable def pairWord (w : Fin N) : Pair := (raw K (sides K w).1,raw K (sides K w).2)
theorem m4 {w : Fin N} (hw : w ∉ D.input) (P : Finset (Fin N)) :
   D.value P w = if D.isOr w then D.value P (sides K w).1 || D.value P (sides K w).2
     else D.value P (sides K w).1 && D.value P (sides K w).2 := by
 rw [D.gateValue P w hw,sides_parents K hw]
 cases D.isOr w <;> simp
theorem iY {w : Fin N} (hw : w ∉ D.input) :
   reading K w = if D.isOr w then reading K (sides K w).1 ||| reading K (sides K w).2
     else reading K (sides K w).1 &&& reading K (sides K w).2 := by
 cases form : D.isOr w
 · change reading K w = reading K _ &&& reading K _
   simp only [reading,←lZ];apply congrArg packed
   funext r c
   simpa only [form,Bool.false_eq_true,ite_false] using m4 K hw {K.row r,K.col c}
 · change reading K w = reading K _ ||| reading K _
   simp only [reading,←iQ];apply congrArg packed
   funext r c
   simpa only [form,ite_true] using m4 K hw {K.row r,K.col c}
theorem oW {w : Fin N} (hw : w ∉ D.input) (isOr : D.isOr w = true) :
   raw K w = raw K (sides K w).1 ||| raw K (sides K w).2 := by
 simp only [raw,←iQ]
 congr 1
 funext r c
 simp only [m4 K hw,isOr,ite_true]
 ac_rfl
end ProducerWire
namespace ProducerEnd
open Group4.Fanout
open Finset
open scoped BigOperators
variable {N : Nat} {D : OrderedCircuit N} (S : D.Sparse)
private def otherExcess (D : OrderedCircuit N) (T : Finset (Fin N)) (w : Fin N) : Nat :=
 D.outdeg w - 1 - (if w ∈ T then 1 else 0)
private theorem split_excess (A T : Finset (Fin N)) (hT : ∀ w ∈ T,2 ≤ D.outdeg w) :
   (∑ w ∈ A,(D.outdeg w - 1)) = (A ∩ T).card + ∑ w ∈ A,otherExcess D T w := by
 have split (w : Fin N) : (D.outdeg w - 1) =
     (if w ∈ T then 1 else 0) + otherExcess D T w := by
   by_cases hit : w ∈ T
   · have pos := hT w hit
     simp only [otherExcess,hit,ite_true];omega
   · simp [otherExcess,hit]
 simp_rw [split]
 rw [sum_add_distrib]
 simp
theorem kX (T : Finset (Fin N)) {slack : Nat} (spends : S.excess <= T.card + slack)
 (branch : ∀ w ∈ T,2 ≤ D.outdeg w) {x : Fin N} (hx : x ∈ D.input)
 (J : Finset (Fin N)) (joins : ∀ w ∈ J,w ∈ (S.active x).erase x ∧
 2 <= (D.parents w ∩ S.active x).card) :
   (eV D.parents (S.active x)).card + J.card <= 1 + (S.active x ∩ T).card + slack := by
 classical
 let A := S.active x
 let L := eV D.parents A
 have memL (v : Fin N) : v ∈ L ↔ v ∉ A /\ ∃ q ∈ A,q ∈ D.parents v := by simp [L,eV]
 have root : x ∈ A := by simp [A,OrderedCircuit.Sparse.active,D.inputValue _ _ hx]
 have tally := sum_le_sum (s := (univ : Finset (Fin N)))
   (f := fun v => (if v ∈ A.erase x then 1 else 0) + (if v ∈ J then 1 else 0) +
       (if v ∈ L then 1 else 0)) (g := fun v => (D.parents v ∩ A).card) (by
     intro v _
     by_cases hv : v ∈ A.erase x
     · have va := mem_of_mem_erase hv
       have notL : v ∉ L := fun h => ((memL v).mp h).1 va
       by_cases j : v ∈ J
       · simpa [hv,j,notL] using (joins v j).2
       · have pos := Finset.card_pos.mpr (S.active_parent hx v va (ne_of_mem_erase hv))
         simpa [hv,j,notL] using pos
     · have nj : v ∉ J := fun j => hv (joins v j).1
       by_cases lv : v ∈ L
       · obtain ⟨a,ha,hp⟩ := ((memL v).mp lv).2
         have pos : 0 < (D.parents v ∩ A).card := card_pos.mpr ⟨a,mem_inter.mpr ⟨hp,ha⟩⟩;simpa [hv,nj,lv] using pos
       · simp [hv,nj,lv])
 simp only [sum_add_distrib,sum_boole,filter_mem_eq_inter,univ_inter,Nat.cast_id,card_erase_of_mem root] at tally
 rw [<- hW D.parents A] at tally
 change _ <= ∑ w ∈ A,D.outdeg w at tally
 have globalSplit := split_excess (D := D) univ T branch
 rw [univ_inter] at globalSplit
 change S.excess = _ at globalSplit
 have localSplit := split_excess (D := D) A T branch
 have fees := sum_le_sum_of_subset (f := otherExcess D T) (subset_univ A)
 have total : (∑ w ∈ A,D.outdeg w) <= A.card + (A ∩ T).card + slack := by
   have le : (∑ w ∈ A,D.outdeg w) <= ∑ w ∈ A,(1 + (D.outdeg w - 1)) := by
     exact sum_le_sum (fun w _ => by omega)
   simp only [sum_add_distrib,sum_const,smul_eq_mul,mul_one] at le;omega
 have nonempty : 0 < A.card := card_pos.mpr ⟨x,root⟩
 change L.card + J.card <= 1 + (A ∩ T).card + slack
 omega
theorem singletonHeredity {x y a h : Fin N} (trigger : D.value {y} (D.endWire x) = true)
 (parent : a ∈ D.parents h) (isAnd : D.isOr h = false)
   (active : D.value {x} a = true) : D.value {y} a = true := by
 classical
 by_cases path : D.orPath x a
 · rcases D.end_or_follow (D.end_spec x) a path with eq | ⟨b,hb⟩
   · rwa [eq]
   · have hb' := D.unique_user hb.1 parent
     have impossible := hb.2;rw [<- hb',isAnd] at impossible
     contradiction
 · have sup : ({x} : Finset (Fin N)) ⊆ {x,y} := by simp
   have sup' : ({y} : Finset (Fin N)) ⊆ {x,y} := by simp
   have eq : D.value {x,y} (D.endWire x) = D.value {y} (D.endWire x) := by
     rw [D.value_mono sup' _ trigger,trigger]
   have same := D.stable_off_end (P := {x,y}) (Q := {y}) (D.end_spec x)
     (fun z _ ne => by simp [ne]) eq path
   exact same ▸ D.value_mono sup _ active
end ProducerEnd
namespace ProducerWire
open Group4.Fanout
open Group4.Finite
open Target ProducerEnd
def physical (m : Matching) (b : Nat) : Nat := packed (fun r c =>
 b.testBit (locate (classes m) r.val) || b.testBit (locate (classes m) (5+c.val)))
variable {N : Nat} {D : OrderedCircuit N} {S : D.Sparse} (K : Realization S)
theorem parent_class_value {h w : Fin N} (parent : w ∈ D.parents h) (isAnd : D.isOr h = false)
 (i : Fin 11) :
   D.value {K.wire i} w = D.value {K.numbered.classWire (K.classIndex i)} w := by
 apply Bool.eq_iff_iff.mpr
 have ends := K.classRaw_end i
 change D.endWire (K.numbered.classWire (K.classIndex i)) = D.endWire (K.wire i) at ends
 constructor
 · apply singletonHeredity (D:=D) (x:=K.wire i) (y:=K.numbered.classWire (K.classIndex i)) _ parent isAnd
   rw [←ends];exact S.own_end (K.numbered.classWire_raw _)
 · apply singletonHeredity (D:=D) (x:=K.numbered.classWire (K.classIndex i)) (y:=K.wire i) _ parent isAnd
   rw [ends];exact S.own_end (K.wire_input i)
theorem raw_of_mask {h w : Fin N} (parent : w ∈ D.parents h) (isAnd : D.isOr h = false)
 (b : Nat) (spec : ∀ v : K.Class,b.testBit v.val = D.value {K.numbered.classWire v} w) :
   raw K w = physical K.matching b := by
 unfold raw physical
 apply congrArg packed
 funext r c
 have x := (parent_class_value K parent isAnd (Fin.castAdd 6 r)).trans (spec (K.classIndex (Fin.castAdd 6 r))).symm
 have y := (parent_class_value K parent isAnd (Fin.natAdd 5 c)).trans (spec (K.classIndex (Fin.natAdd 5 c))).symm
 exact congrArg₂ (· || ·) x y
end ProducerWire
namespace ProducerOrder
inductive Shape where
 | zero | left | right | both | either
 deriving DecidableEq
def Shape.word (a b : Nat) : Shape -> Nat
 | .zero => 0
 | .left => a
 | .right => b
 | .both => a &&& b
 | .either => a ||| b
def combine : Bool -> Shape -> Shape -> Shape
 | false,.zero,.zero => .zero
 | false,.zero,.left => .zero
 | false,.zero,.right => .zero
 | false,.zero,.both => .zero
 | false,.zero,.either => .zero
 | false,.left,.zero => .zero
 | false,.left,.left => .left
 | false,.left,.right => .both
 | false,.left,.both => .both
 | false,.left,.either => .left
 | false,.right,.zero => .zero
 | false,.right,.left => .both
 | false,.right,.right => .right
 | false,.right,.both => .both
 | false,.right,.either => .right
 | false,.both,.zero => .zero
 | false,.both,.left => .both
 | false,.both,.right => .both
 | false,.both,.both => .both
 | false,.both,.either => .both
 | false,.either,.zero => .zero
 | false,.either,.left => .left
 | false,.either,.right => .right
 | false,.either,.both => .both
 | false,.either,.either => .either
 | true,.zero,.zero => .zero
 | true,.zero,.left => .left
 | true,.zero,.right => .right
 | true,.zero,.both => .both
 | true,.zero,.either => .either
 | true,.left,.zero => .left
 | true,.left,.left => .left
 | true,.left,.right => .either
 | true,.left,.both => .left
 | true,.left,.either => .either
 | true,.right,.zero => .right
 | true,.right,.left => .either
 | true,.right,.right => .right
 | true,.right,.both => .right
 | true,.right,.either => .either
 | true,.both,.zero => .both
 | true,.both,.left => .left
 | true,.both,.right => .right
 | true,.both,.both => .both
 | true,.both,.either => .either
 | true,.either,.zero => .either
 | true,.either,.left => .either
 | true,.either,.right => .either
 | true,.either,.both => .either
 | true,.either,.either => .either
theorem kN (op : Bool) (a b : Nat) (x y : Shape) :
   (combine op x y).word a b = if op then x.word a b ||| y.word a b
     else x.word a b &&& y.word a b := by
 apply Nat.eq_of_testBit_eq
 intro i
 cases op <;> cases x <;> cases y <;>
   simp only [combine,Shape.word,Nat.testBit_and,Nat.testBit_or,ite_true,ite_false,Bool.false_eq_true,Nat.zero_testBit]
 all_goals cases a.testBit i <;> cases b.testBit i <;> decide
theorem nK {ws : List Nat} {a b w : Nat} (raw : ∀ v ∈ ws,v = a \/ v = b)
   (h : Closure ws w) : ∃ k : Shape,w = k.word a b := by
 induction h with
 | zero => exact ⟨.zero,rfl⟩
 | prev m => rcases raw _ m with rfl | rfl
             · exact ⟨.left,rfl⟩
             · exact ⟨.right,rfl⟩
 | join _ _ u v =>
   obtain ⟨x,rfl⟩ := u;obtain ⟨y,rfl⟩ := v;exact ⟨combine true x y,(kN true a b x y).symm⟩
 | meet _ _ u v =>
   obtain ⟨x,rfl⟩ := u;obtain ⟨y,rfl⟩ := v;exact ⟨combine false x y,(kN false a b x y).symm⟩
def small : List Nat -> List Nat
 | [] => [0]
 | [a] => [0,a]
 | a::b::_ => [0,a,b,a &&& b,a ||| b]
theorem m8 {ws : List Nat} (len : ws.length <= 2) {w : Nat} (h : Closure ws w) :
   w ∈ small ws := by
 rcases ws with _ | ⟨a,_ | ⟨b,tail⟩⟩
 · obtain ⟨k,hk⟩ := nK (a:=0) (b:=0) (by simp) h
   cases k <;> simpa [small,Shape.word] using hk
 · obtain ⟨k,hk⟩ := nK (a:=a) (b:=a) (by simp) h
   cases k <;> simp_all [small,Shape.word]
 · have tl : tail = [] := by simpa using len
   subst tail;obtain ⟨k,rfl⟩ := nK (a:=a) (b:=b) (by simp) h
   cases k <;> simp [small,Shape.word]
theorem Generated.length_eq {rs : List Pair} {ws : List Nat} (g : Generated rs ws) :
   ws.length = rs.length := by induction g <;> simp_all
end ProducerOrder
namespace ProducerWire
open Group4.Fanout
open Target ProducerOrder Finset
variable {N : Nat} {D : OrderedCircuit N} {S : D.Sparse} (K : Realization S)
noncomputable def producers : Finset (Fin N) :=
 univ.filter fun w => w ∉ D.input /\ D.isOr w = false ∧
  (raw K (sides K w).1 ≠ 0 \/ raw K (sides K w).2 ≠ 0)
noncomputable def reverseWires : List (Fin N) := (producers K).sort (· >= ·)
noncomputable def chronological : List Pair := ((reverseWires K).map (pairWord K)).reverse
theorem hN {w : Fin N} (hw : w ∉ D.input) :
   (sides K w).1 < w /\ (sides K w).2 < w := by
 constructor <;> apply D.earlier <;> rw [sides_parents K hw] <;> simp
theorem m9 (w : Fin N) (history : List (Fin N))
 (covers : ∀ i ∈ producers K,i ≤ w -> i ∈ history) :
   ∃ x,Closure (history.map (reading K)) x /\ reading K w = raw K w ||| x := by
 induction w using (measure (fun v : Fin N => v.val)).wf.induction with
 | h w ih =>
   by_cases input : w ∈ D.input
   · exact ⟨0,.zero,by simp [oE K input]⟩
   by_cases used : w ∈ producers K
   · exact ⟨_,.prev (List.mem_map.mpr ⟨_,covers w used le_rfl,rfl⟩),(l9 K w).symm⟩
   let a := (sides K w).1
   let b := (sides K w).2
   have ea : a < w := (hN K input).1;have eb : b < w := (hN K input).2
   obtain ⟨x,cx,ax⟩ := ih a ea (fun i hi hle => covers i hi (hle.trans ea.le))
   obtain ⟨y,cy,byy⟩ := ih b eb (fun i hi hle => covers i hi (hle.trans eb.le))
   cases op : D.isOr w
   · have empty : raw K a = 0 /\ raw K b = 0 := by
       simpa [producers,input,op,a,b] using used
     have val : reading K w = x &&& y := by
       rw [iY K input];simp only [op,Bool.false_eq_true,ite_false];change reading K a &&& reading K b = _;rw [ax,byy,empty.1,empty.2,Nat.zero_or,Nat.zero_or]
     refine ⟨_,.meet cx cy,?_⟩
     rw [←val];exact (l9 K w).symm
   · refine ⟨_,.join cx cy,?_⟩
     rw [iY K input,oW K input op];simp only [op,ite_true]
     change reading K a ||| reading K b = (raw K a ||| raw K b) ||| (x ||| y)
     rw [ax,byy]
     ac_rfl
theorem mW (ws : List (Fin N))
   (all : ∀ w ∈ ws,w ∈ producers K) (sorted : ws.Pairwise (· > ·))
   (initial : ∀ w ∈ ws,∀ j ∈ producers K,j < w -> j ∈ ws) :
   Generated (ws.map (pairWord K)) (ws.map (reading K)) := by
 induction ws with
 | nil => exact .nil
 | cons w rest ih =>
   have known := all w (by simp)
   have spec : w ∉ D.input /\ D.isOr w = false ∧
       (raw K (sides K w).1 ≠ 0 \/ raw K (sides K w).2 ≠ 0) := by
     simpa [producers] using known
   obtain ⟨below,ord⟩ := List.pairwise_cons.mp sorted
   have earlier (j : Fin N) (hj : j ∈ producers K) (lt : j < w) : j ∈ rest := by
     rcases List.mem_cons.mp (initial w (by simp) j hj lt) with eq | mem
     · exact (lt.ne eq).elim
     · exact mem
   have prior := ih (fun v hv => all v (by simp [hv])) ord (fun v hv j hj hlt =>
     earlier j hj (hlt.trans (below v hv)))
   have left := (hN K spec.1).1;have right := (hN K spec.1).2
   obtain ⟨x,cx,ax⟩ := m9 K (sides K w).1 rest (fun j hj hle => earlier j hj (lt_of_le_of_lt hle left))
   obtain ⟨y,cy,byy⟩ := m9 K (sides K w).2 rest (fun j hj hle => earlier j hj (lt_of_le_of_lt hle right))
   have value := iY K spec.1;simp only [spec.2.1,Bool.false_eq_true,ite_false,ax,byy] at value;simp only [List.map_cons,pairWord,value];exact Generated.gate prior cx cy
theorem generated : Generated (chronological K).reverse ((reverseWires K).map (reading K)) := by
 rw [chronological,List.reverse_reverse]
 apply mW
 · intro w hw
   simpa [reverseWires] using hw
 · exact (producers K).sortedGT_sort.pairwise
 · intro w hw j hj lt
   simpa [reverseWires] using hj
theorem final_in_closure : Closure ((reverseWires K).map (reading K)) 250331997 := by
 obtain ⟨x,cx,eq⟩ := m9 K S.output (reverseWires K)
   (fun j hj _ => by simpa [reverseWires] using hj)
 rw [nW,m2,Nat.zero_or] at eq
 exact eq ▸ cx
end ProducerWire
namespace ProducerNormal
open Group4.Fanout
open Finset
variable {N : Nat} (D : OrderedCircuit N)
end ProducerNormal
namespace Target.Producer
open Group4
open CutCheck
private theorem noDouble {cap : List Nat} (M : Model cap)
 {g v : Nat} {o : Bool} (a : M.side g v o = true)
   (b : M.side g v (!o) = true) : False := by
 cases o
 · exact Bool.false_ne_true ((M.opposite g v a).symm.trans b)
 · exact Bool.false_ne_true ((M.opposite g v b).symm.trans a)
private theorem paintedFlip {cap : List Nat} {M : Model cap} {g : Nat} {o : Bool}
   {c : Cut} (h : Paints M c g o) : Paints M (CutCheck.flip c) g (!o) := by
 refine ⟨h.right,?_,h.forbidsRight,?_⟩
 · simpa [CutCheck.flip] using h.left
 · simpa [CutCheck.flip] using h.forbidsLeft
private theorem noOverlap {p q : Nat}
 (separate : ∀ v,p.testBit v = true -> q.testBit v = true -> False) :
   p &&& q = 0 := by
 apply Nat.eq_of_testBit_eq
 intro v
 simp only [Nat.testBit_and,Nat.zero_testBit]
 cases hp : p.testBit v <;> cases hq : q.testBit v <;> first
 | rfl
 | exact False.elim (separate v hp hq)
private theorem paintedMerge {cap : List Nat} {M : Model cap} {g : Nat} {o : Bool}
 {a b : Cut} (ha : Paints M a g o) (hb : Paints M b g o)
   (pa : kR a) (pb : kR b) : ∃ r,nP a b = some r /\ kR r /\ Paints M r g o := by
 let r : Cut := ⟨a.posA ||| b.posA,a.posB ||| b.posB,a.negA ||| b.negA,
   a.negB ||| b.negB,a.pinA ||| b.pinA,a.pinB ||| b.pinB⟩
 have all : Paints M r g o := by
   constructor
   · intro v h
     simp only [r,Nat.testBit_or,Bool.or_eq_true] at h;exact h.elim (ha.left v) (hb.left v)
   · intro v h
     simp only [r,Nat.testBit_or,Bool.or_eq_true] at h;exact h.elim (ha.right v) (hb.right v)
   · intro v h
     simp only [r,Nat.testBit_or,Bool.or_eq_true] at h;exact h.elim (ha.forbidsLeft v) (hb.forbidsLeft v)
   · intro v h
     simp only [r,Nat.testBit_or,Bool.or_eq_true] at h;exact h.elim (ha.forbidsRight v) (hb.forbidsRight v)
 have cross : r.posA &&& r.posB = 0 := noOverlap
   (fun v x y => noDouble M (all.left v x) (all.right v y))
 have absentA : r.posA &&& r.negA = 0 := noOverlap
   (fun v x y => Bool.false_ne_true ((all.forbidsLeft v y).symm.trans (all.left v x)))
 have absentB : r.posB &&& r.negB = 0 := noOverlap
   (fun v x y => Bool.false_ne_true ((all.forbidsRight v y).symm.trans (all.right v x)))
 refine ⟨r,?_,?_,all⟩
 · change
     (if (r.posA &&& r.posB) != 0 || (r.posA &&& r.negA) != 0 || (r.posB &&& r.negB) != 0 ||
       (a.pinA != 0 && b.pinA != 0) || (a.pinB != 0 && b.pinB != 0)
     then none else some r) = some r
   simp [cross,absentA,absentB,pa.1,pa.2]
 · simp [r,kR,pa.1,pa.2,pb.1,pb.2]
private theorem collision {α β : Type} [DecidableEq β] (f : α -> β) (l : List α)
 (duplicated : ¬(l.map f).Nodup) :
   ∃ pre mid post a b,l = pre ++ a :: (mid ++ b :: post) /\ f a = f b := by
 induction l with
 | nil => exact False.elim (duplicated List.nodup_nil)
 | cons a old ih =>
   by_cases ha : f a ∈ old.map f
   · obtain ⟨b,inB,eq⟩ := List.mem_map.mp ha
     obtain ⟨mid,post,form⟩ := List.append_of_mem inB;exact ⟨[],mid,post,a,b,by simp [form],eq.symm⟩
   · have rest : ¬List.Nodup (old.map f) := by
       intro yes;exact duplicated (List.nodup_cons.mpr ⟨ha,yes⟩)
     obtain ⟨pre,mid,post,b,c,form,eq⟩ := ih rest;exact ⟨a::pre,mid,post,b,c,by simp [form],eq⟩
def hK {cap : List Nat} (M : Model cap) (board : List Cut) : Prop :=
 ∃ code : Cut -> Nat × Bool,(board.map (fun c => (code c).1)).Nodup ∧
   ∀ c ∈ board,kR c /\ Paints M c (code c).1 (code c).2
theorem jR {cap : List Nat} {M : Model cap} {board : List Cut}
 (possible : g6 M board) : hK M board ∨
   ∃ child ∈ nU board,child.length < board.length /\ g6 M child := by
 classical
 let code (c : Cut) : Nat × Bool :=
   if hc : c ∈ board then (possible c hc).2.choose else (0,false)
 have paint (c : Cut) (mem : c ∈ board) : Paints M c (code c).1 (code c).2 := by
   simpa [code,mem] using (possible c mem).2.choose_spec
 by_cases sep : (board.map (fun c => (code c).1)).Nodup
 · exact Or.inl ⟨code,sep,fun c m => ⟨(possible c m).1,paint c m⟩⟩
 right
 obtain ⟨pre,mid,post,a,b,shape,same⟩ := collision _ _ sep
 let tail := pre ++ mid ++ post
 have ma : a ∈ board := by simp [shape]
 have mb : b ∈ board := by simp [shape]
 have rest {v : Cut} (h : v ∈ tail) : v ∈ board := by simp [tail] at h;simp [shape];tauto
 have common : ∃ z ∈ [b,CutCheck.flip b],kR z /\ Paints M z (code a).1 (code a).2 := by
   by_cases eq : (code a).2 = (code b).2
   · exact ⟨b,by simp,(possible b mb).1,same.symm ▸ eq.symm ▸ paint b mb⟩
   · have opp : (!(code b).2) = (code a).2 := by cases A : (code a).2 <;> cases B : (code b).2 <;> simp_all
     exact ⟨CutCheck.flip b,by simp,⟨(possible b mb).1.2,(possible b mb).1.1⟩,
       same.symm ▸ opp ▸ paintedFlip (paint b mb)⟩
 obtain ⟨z,mz,bare,pz⟩ := common
 obtain ⟨w,mer,bw,pw⟩ := paintedMerge (paint a ma) pz (possible a ma).1 bare
 refine ⟨fX (w::tail),List.mem_flatMap.mpr ⟨(a,b,tail),?_,?_⟩,?_,?_⟩
 · rw [shape]
   exact hX pre mid post a b
 · apply List.mem_filterMap.mpr
   exact ⟨z,mz,by simpa [mer]⟩
 · have ins (x : Cut) (l : List Cut) : (CutCheck.insert x l).length = l.length + 1 := by
     induction l with
     | nil => rfl
     | cons a l ih =>
       unfold CutCheck.insert;split <;> simp [ih]
   have can (l : List Cut) : (fX l).length = l.length := by
     induction l with
     | nil => rfl
     | cons a l ih => simpa [fX,ins] using ih
   simp [can,shape,tail,List.length_append];omega
 · apply fC
   intro c mc
   rcases List.mem_cons.mp mc with rfl|h
   · exact ⟨bw,code a,pw⟩
   · exact possible c (rest h)
theorem kB {cap : List Nat} {M : Model cap} {board : List Cut} (p : g6 M board)
   {fuel : Nat} (room : board.length ≤ fuel) : ∃ b ∈ kO fuel board,hK M b := by
 induction fuel generalizing board with
 | zero =>
   have z : board = [] := List.length_eq_zero_iff.mp (by omega);subst board
   exact ⟨[],by simp [kO],fun c => (0,false),by simp,by simp⟩
 | succ n ih =>
   rcases jR p with distinct|⟨child,mc,smaller,g⟩
   · exact ⟨board,List.mem_cons_self,distinct⟩
   · obtain ⟨r,mr,codes⟩ := ih g (by omega)
     exact ⟨r,List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨_,mc,mr⟩),codes⟩
end Target.Producer
namespace Target.Producer
open Group4
open CutCheck
end Target.Producer
namespace Target.Producer
open Finset
open Group4
theorem lK {v k : Nat} {rows : List Constraint} {xs : List Nat}
 (fit : List.Forall₂ (fun c x => x < 4 /\ allows c v x = true) rows xs)
   (budget : used xs <= k) : xs ∈ column v rows k := by
 induction fit generalizing k with
 | nil => simp [column]
 | @cons c x cs xs ok tail ih =>
   simp only [used] at budget
   have has : x=0 \/ k>0 := by by_cases eq : x = 0 <;> simp_all <;> omega
   have rest : used xs <= (if x==0 then k else k-1) := by by_cases eq : x = 0 <;> simp_all <;> omega
   apply List.mem_flatMap.mpr
   refine ⟨x,List.mem_range.mpr ok.1,?_⟩
   have yes : (allows c v x && (x==0 || decide (k>0))) = true := by simpa [ok.2] using has
   simp only [yes,ite_true];exact List.mem_map.mpr ⟨xs,ih rest,rfl⟩
theorem l3 {rows : List Constraint} {caps : List (Nat × Nat)} {cs : List (List Nat)}
 (fit : List.Forall₂ (fun vk c => c ∈ column vk.1 rows vk.2) caps cs) :
   cs ∈ gT rows caps := by
 induction fit with
 | nil => simp [gT]
 | cons ok _ ih =>
   exact List.mem_flatMap.mpr ⟨_,ok,List.mem_map.mpr ⟨_,ih,rfl⟩⟩
theorem lJ {caps arcs seed slack extra cs}
 (size : extra <= slack)
 (fits : List.Forall₂ (fun vk c => c ∈ column vk.1 (seed ++ List.replicate extra Constraint.empty) vk.2) caps cs)
 (arcsOk : h4 arcs cs = true) (bits : h8 (seed.length+extra) cs = true) :
   cs ∈ jV caps arcs seed slack := by
 apply List.mem_flatMap.mpr
 refine ⟨extra,List.mem_range.mpr (by omega),List.mem_filter.mpr ⟨l3 fits,?_⟩⟩
 simpa [arcsOk] using bits
end Target.Producer
namespace Target.Producer
open Group4
open CutCheck
open Target
open ProducerOrder
theorem lF (x : Pair) (ps : List Pair) : (fT x ps).Perm (x::ps) := by
 induction ps with
 | nil => exact .refl _
 | cons y ys ih =>
   unfold fT
   split
   · exact .refl _
   · exact (List.Perm.cons y ih).trans (List.Perm.swap _ _ _)
theorem kG (ps : List Pair) : (fY ps).Perm ps := by
 induction ps with
 | nil => exact .refl _
 | cons x tail ih => exact (lF x (fY tail)).trans (List.Perm.cons x ih)
open Finset
theorem hG : ∀ (fuel w a : Nat),a ≤ w -> a ||| w = w -> a ∈ submasksFuel fuel w
 | 0,w,a,hle,hor =>
   List.mem_filter.mpr ⟨List.mem_range.mpr (by omega),beq_iff_eq.mpr hor⟩
 | _ + 1,0,a,hle,_ => by
   have ha : a = 0 := by omega
   subst ha;simp [submasksFuel]
 | k + 1,w + 1,a,hle,hor => by
   have hdiv : (a / 2) ||| ((w + 1) / 2) = (w + 1) / 2 := by
     apply Nat.eq_of_testBit_eq;intro i
     have hi := congrArg (fun x => x.testBit (i + 1)) hor
     rw [Nat.testBit_or,Nat.testBit_succ,Nat.testBit_succ] at hi;rw [Nat.testBit_or];exact hi
   have hrec : a / 2 ∈ submasksFuel k ((w + 1) / 2) :=
     hG k ((w + 1) / 2) (a / 2) (by omega) hdiv
   rcases (show a % 2 = 0 \/ a % 2 = 1 by omega) with h0 | h1
   · have ha : a = 2 * (a / 2) := by omega
     rw [ha]
     change 2 * (a / 2) ∈ (let rest := submasksFuel k ((w + 1) / 2);let evens := rest.map (2 * ·);if (w + 1).testBit 0 then evens ++ rest.map (fun x => 2 * x + 1) else evens)
     dsimp only
     cases hw : (w + 1).testBit 0 with
     | true => simp only [ite_true,List.mem_append,List.mem_map];exact Or.inl ⟨a / 2,hrec,rfl⟩
     | false => simp only [Bool.false_eq_true,ite_false,List.mem_map];exact ⟨a / 2,hrec,rfl⟩
   · have ha0 : a.testBit 0 = true := by simp [Nat.testBit_zero,h1]
     have hw : (w + 1).testBit 0 = true := by
       have hi := congrArg (fun x => x.testBit 0) hor
       rw [Nat.testBit_or,ha0,Bool.true_or] at hi;exact hi.symm
     have ha : a = 2 * (a / 2) + 1 := by omega
     rw [ha]
     change 2 * (a / 2) + 1 ∈ (let rest := submasksFuel k ((w + 1) / 2);let evens := rest.map (2 * ·);if (w + 1).testBit 0 then evens ++ rest.map (fun x => 2 * x + 1) else evens)
     dsimp only;simp only [hw,ite_true,List.mem_append,List.mem_map];exact Or.inr ⟨a / 2,hrec,rfl⟩
theorem find?_pred {α : Type} {p : α -> Bool} : ∀ {xs : List α} {x : α},xs.find? p = some x -> p x = true
 | [],_,h => by cases h
 | y :: ys,x,h => by
   simp only [List.find?] at h
   cases hp : p y with
   | true => simp [hp] at h;subst h;exact hp
   | false => simp [hp] at h;exact find?_pred h
theorem jN (seeds : List Nat) (U : Finset Nat) (budget : Nat) (bound : U.card <= budget)
   (joins : ∀ w ∈ U,∃ a ∈ seeds.toFinset ∪ U,∃ b ∈ seeds.toFinset ∪ U,a<w /\ b<w /\ a ||| b = w) :
   ∀ fuel known,known.Nodup -> known.toFinset ⊆ U -> fI seeds budget fuel known = true := by
 intro fuel
 induction fuel with
 | zero =>
   intro known nd sub;apply decide_eq_true;rw [<- List.toFinset_card_of_nodup nd];exact (card_le_card sub).trans bound
 | succ fuel ih =>
   intro known nd sub;unfold fI;apply Bool.and_eq_true_iff.mpr
   constructor
   · apply decide_eq_true
     rw [<- List.toFinset_card_of_nodup nd];exact (card_le_card sub).trans bound
   · split
     next => rfl
     next w eq =>
       have hw : w ∈ known := List.mem_of_find?_eq_some eq
       have hnot : iA (seeds ++ known) w = false := by
         have hp := find?_pred eq
         cases hr : iA (seeds ++ known) w <;> simp [hr] at hp ⊢
       obtain ⟨a,ma,b,mb,la,lb,val⟩ := joins w (sub (List.mem_toFinset.mpr hw))
       have hne : a ≠ b := by intro h;subst h;rw [Nat.or_self] at val;omega
       have hpos_a : 0 < a := by
         by_contra h
         have h0 : a = 0 := by omega
         rw [h0,Nat.zero_or] at val;omega
       have hpos_b : 0 < b := by
         by_contra h
         have h0 : b = 0 := by omega
         have hz : a ||| 0 = a := Nat.eq_of_testBit_eq fun i => by simp [Nat.testBit_or,Nat.zero_testBit]
         rw [h0,hz] at val;omega
       have hba_val : b ||| a = w := by
         rw [<- val];exact Nat.eq_of_testBit_eq fun i => by simp [Nat.testBit_or,Bool.or_comm]
       have aw : a ||| w = w := by rw [<- val,← Nat.or_assoc,Nat.or_self]
       have bw : b ||| w = w := by rw [<- val,Nat.or_left_comm b a b,Nat.or_self]
       have sa : a ∈ k0 w :=
         List.mem_filter.mpr ⟨hG 16 w a (by omega) aw,Bool.and_eq_true_iff.mpr ⟨decide_eq_true hpos_a,decide_eq_true la⟩⟩
       have sb : b ∈ k0 w :=
         List.mem_filter.mpr ⟨hG 16 w b (by omega) bw,Bool.and_eq_true_iff.mpr ⟨decide_eq_true hpos_b,decide_eq_true lb⟩⟩
       have hsub_ins : ∀ x y,x ∈ seeds.toFinset ∪ U -> y ∈ seeds.toFinset ∪ U -> (iO seeds known x y).toFinset ⊆ U := by
         intro x y hx hy z hz;obtain ⟨mem,off⟩ := List.mem_filter.mp (List.mem_dedup.mp (List.mem_toFinset.mp hz))
         have notSeed : z ∉ seeds.toFinset := by
           intro on;have yes := List.contains_iff_mem.mpr (List.mem_toFinset.mp on);change (!seeds.contains z) = true at off;rw [yes] at off;contradiction
         rcases List.mem_cons.mp mem with e | rest
         · exact e ▸ (mem_union.mp hx).resolve_left (e ▸ notSeed)
         rcases List.mem_cons.mp rest with e | rem
         · exact e ▸ (mem_union.mp hy).resolve_left (e ▸ notSeed)
         · exact sub (List.mem_toFinset.mpr rem)
       cases hfull : (known.length == budget) with
       | true =>
         have hlen : known.length = budget := beq_iff_eq.mp hfull
         have hcard : U.card <= known.toFinset.card := by rw [List.toFinset_card_of_nodup nd,hlen];exact bound
         have heqU : known.toFinset = U := Finset.eq_of_subset_of_card_le sub hcard
         have ha_p : a ∈ seeds ++ known := by
           rw [<- heqU] at ma
           rcases mem_union.mp ma with h1 | h2
           · exact List.mem_append_left _ (List.mem_toFinset.mp h1)
           · exact List.mem_append_right _ (List.mem_toFinset.mp h2)
         have hb_p : b ∈ seeds ++ known := by
           rw [<- heqU] at mb
           rcases mem_union.mp mb with h1 | h2
           · exact List.mem_append_left _ (List.mem_toFinset.mp h1)
           · exact List.mem_append_right _ (List.mem_toFinset.mp h2)
         have hru : iA (seeds ++ known) w = true := by
           unfold iA
           exact List.any_eq_true.mpr ⟨a,ha_p,Bool.and_eq_true_iff.mpr ⟨decide_eq_true la,
             List.any_eq_true.mpr ⟨b,hb_p,Bool.and_eq_true_iff.mpr ⟨decide_eq_true lb,beq_iff_eq.mpr val⟩⟩⟩⟩
         rw [hru] at hnot;contradiction
       | false =>
         simp only [Bool.false_eq_true,ite_false]
         cases hone : (known.length + 1 == budget) with
         | true =>
           simp only [ite_true];have hlen1 : known.length + 1 = budget := beq_iff_eq.mp hone
           have hor : a ∈ seeds ++ known \/ b ∈ seeds ++ known := by
             by_cases ha_in : a ∈ seeds ++ known
             · exact Or.inl ha_in
             by_cases hb_in : b ∈ seeds ++ known
             · exact Or.inr hb_in
             exfalso
             have haU : a ∈ U := (mem_union.mp ma).resolve_left (fun hs => ha_in (List.mem_append_left _ (List.mem_toFinset.mp hs)))
             have hbU : b ∈ U := (mem_union.mp mb).resolve_left (fun hs => hb_in (List.mem_append_left _ (List.mem_toFinset.mp hs)))
             have haK : a ∉ known.toFinset := fun hk => ha_in (List.mem_append_right _ (List.mem_toFinset.mp hk))
             have hbK : b ∉ known.toFinset := fun hk => hb_in (List.mem_append_right _ (List.mem_toFinset.mp hk))
             have hna : a ∉ insert b known.toFinset := by
               intro hm;rcases Finset.mem_insert.mp hm with rfl | hk
               · exact hne rfl
               · exact haK hk
             have hct := card_le_card (insert_subset haU (insert_subset hbU sub));rw [card_insert_of_notMem hna,card_insert_of_notMem hbK,List.toFinset_card_of_nodup nd] at hct;omega
           rcases hor with ha_p | hb_p
           · exact List.any_eq_true.mpr ⟨a,
               List.mem_filter.mpr ⟨ha_p,Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨decide_eq_true hpos_a,decide_eq_true la⟩,beq_iff_eq.mpr aw⟩⟩,
               List.any_eq_true.mpr ⟨b,sb,Bool.and_eq_true_iff.mpr ⟨beq_iff_eq.mpr val,ih _ (List.nodup_dedup _) (hsub_ins a b ma mb)⟩⟩⟩
           · exact List.any_eq_true.mpr ⟨b,
               List.mem_filter.mpr ⟨hb_p,Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨decide_eq_true hpos_b,decide_eq_true lb⟩,beq_iff_eq.mpr bw⟩⟩,
               List.any_eq_true.mpr ⟨a,sa,Bool.and_eq_true_iff.mpr ⟨beq_iff_eq.mpr hba_val,ih _ (List.nodup_dedup _) (hsub_ins b a mb ma)⟩⟩⟩
         | false =>
           simp only [Bool.false_eq_true,ite_false]
           rcases Nat.lt_or_gt_of_ne hne with hab | hba
           · exact List.any_eq_true.mpr ⟨a,sa,List.any_eq_true.mpr ⟨b,sb,
               Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨decide_eq_true hab,beq_iff_eq.mpr val⟩,
                 ih _ (List.nodup_dedup _) (hsub_ins a b ma mb)⟩⟩⟩
           · exact List.any_eq_true.mpr ⟨b,sb,List.any_eq_true.mpr ⟨a,sa,
               Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨decide_eq_true hba,beq_iff_eq.mpr hba_val⟩,
                 ih _ (List.nodup_dedup _) (hsub_ins b a mb ma)⟩⟩⟩
end Target.Producer
namespace Target.Producer
open Group4
open Fanout Finset ProducerEnd
variable {N : Nat} {D : OrderedCircuit N} (S : D.Sparse)
def gL (x g : Fin N) : Prop :=
 D.isOr g = false /\ ∃ p ∈ D.parents g,D.value {x} p = true
theorem kK {x g : Fin N} (hit : gL (D:=D) x g) : g ∉ D.input := by
 intro inp
 obtain ⟨_,p,mem,_⟩ := hit
 simp [D.inputParents g inp] at mem
theorem oJ (T : Finset (Fin N)) {slack : Nat} (sat : S.excess <= T.card + slack)
 (forks : ∀ t ∈ T,2 ≤ D.outdeg t) {x : Fin N} (inp : x ∈ D.input) (gates : Finset (Fin N))
 (hit : ∀ g ∈ gates,gL (D:=D) x g) :
   gates.card <= 1+(S.active x ∩ T).card + slack := by
 classical
 let A := S.active x
 let J := gates ∩ A
 let L := eV D.parents A
 have meets (g : Fin N) (mem : g ∈ J) :
     g ∈ (S.active x).erase x /\ 2 <= (D.parents g ∩ S.active x).card := by
   obtain ⟨mg,inside⟩ := mem_inter.mp mem;have h := hit g mg;have notInput := kK h
   have neq : g ≠ x := fun eq => notInput (eq ▸ inp)
   have on := S.active_eq.mp inside;rw [D.gateValue _ _ notInput] at on
   have all : D.parents g ⊆ S.active x := by
     simp [h.1] at on;intro p mp;exact S.active_eq.mpr (on p mp)
   exact ⟨mem_erase.mpr ⟨neq,inside⟩,by rw [Finset.inter_eq_left.mpr all,D.parentsCard _ notInput]⟩
 have budget := kX S T sat forks inp J meets
 have leaves : gates \ A ⊆ L := by
   intro g mg;obtain ⟨atG,off⟩ := mem_sdiff.mp mg;obtain ⟨_,p,mp,on⟩ := hit g atG;simpa [L,eV] using (show g ∉ A /\ ∃ p ∈ A,p ∈ D.parents g from ⟨off,p,S.active_eq.mpr on,mp⟩)
 have less := card_le_card leaves
 have total := Finset.card_sdiff_add_card_inter gates A
 change L.card + (gates ∩ A).card <= _ at budget
 omega
theorem nN {x g w : Fin N} (inp : x ∈ D.input) (exit : D.AndExit x w)
   (hit : gL (D:=D) x g) : g=w := by
 obtain ⟨op,p,mp,on⟩ := hit
 have path := (D.unbranch_singleton inp exit p).mp on
 rcases D.end_or_follow (D.end_spec x) p path with last|⟨q,mq⟩
 · rw [last] at mp
   exact D.unique_user exit.1 mp
 · have eq := D.unique_user mq.1 mp
   rw [eq,mq.2] at op
   contradiction
theorem mE {x w : Fin N} (inp : x ∈ D.input) (exit : D.AndExit x w)
   (gs : Finset (Fin N)) (h : ∀ g ∈ gs,gL (D:=D) x g) : gs.card ≤ 1 := by
 have sub : gs ⊆ {w} := by intro g mem;simpa using nN inp exit (h g mem)
 simpa using Finset.card_le_card sub
end Target.Producer
namespace Target.Producer
open Group4
open Fanout Finset ProducerEnd
variable {N : Nat} {D : OrderedCircuit N} (S : D.Sparse)
def jX (x y : Fin N) : Prop := D.value {x} (D.endWire y)=true
theorem nV {x : Fin N} (inp : x ∈ D.input) (w : Fin N) (on : w ∈ S.active x) :
   D.orPath x w \/ D.endWire x <= w := by
 induction w using (measure (fun y : Fin N => y.val)).wf.induction with
 | h w ih =>
   by_cases eq : w=x
   · exact Or.inl (eq ▸ .refl)
   obtain ⟨p,mem⟩ := S.active_parent inp w on eq;obtain ⟨mp,act⟩ := mem_inter.mp mem
   rcases ih p (D.earlier mp) act with path | le
   · rcases D.end_or_follow (D.end_spec x) p path with eqEnd|⟨g,hg⟩
     · exact Or.inr (eqEnd ▸ (D.earlier mp).le)
     · exact Or.inl (path.tail ((D.unique_user hg.1 mp) ▸ hg))
   · exact Or.inr (le.trans (D.earlier mp).le)
include S in
theorem nC {x y : Fin N} (inp : x ∈ D.input)
   (on : jX (D:=D) x y) : D.endWire x <= D.endWire y := by
 rcases nV S inp _ (S.active_eq.mpr on) with path|le
 · exact le_of_eq (D.paths_join_at_end path (D.end_spec y).1)
 · exact le
theorem nB {x y z : Fin N} (xy : jX (D:=D) x y) (yz : jX (D:=D) y z) :
   jX (D:=D) x z := by
 by_cases path : D.orPath y (D.endWire z)
 · have eq := D.paths_join_at_end path (D.end_spec z).1
   simpa [jX,←eq] using xy
 · have xp : ({x} : Finset (Fin N)) ⊆ {x,y} := by simp
   have yp : ({y} : Finset (Fin N)) ⊆ {x,y} := by simp
   have agree : D.value {x,y} (D.endWire y) = D.value {x} (D.endWire y) :=
     (D.value_mono xp _ xy).trans xy.symm
   have eq := D.stable_off_end (P:={x,y}) (Q:={x}) (D.end_spec y)
     (fun v _ ne => by simp [ne]) agree path
   exact eq.symm.trans (D.value_mono yp _ yz)
end Target.Producer
namespace Target.Producer
open Group4
open Fanout Finset CutCheck Target
theorem chance {n g z u v w} :
 (v,w) ∈ hQ n g z u ↔ v<n /\ w<n /\ v ≠ w /\ u.testBit v=false ∧
     fZ n g z u v w = true := by
 simp only [hQ,List.mem_flatMap,List.mem_filterMap,List.mem_range]
 constructor
 · rintro ⟨a,ha,b,hb,entry⟩
   split at entry
   next hit =>
     obtain ⟨rfl,rfl⟩ : a=v /\ b=w := by simpa using entry
     have good := hit;simp only [Bool.and_eq_true,bne_iff_ne,Bool.not_eq_true'] at good;exact ⟨ha,hb,good.1.1,good.1.2,good.2⟩
   next => contradiction
 · rintro ⟨ha,hb,ne,un,eligible⟩
   exact ⟨v,ha,w,hb,by simp [ne,un,eligible]⟩
variable {N : Nat} {D : OrderedCircuit N} {S : D.Sparse} (K : Realization S)
abbrev fP (a : K.Class) := S.Branch (K.numbered.classWire a)
abbrev hZ (a b : K.Class) := jX (D:=D) (K.numbered.classWire a) (K.numbered.classWire b)
theorem g9 {v : K.Class} : K.numbered.unbranchMask.testBit v.val = false ↔ fP K v := by
 classical
 have bit := K.numbered.unbranch_mask_bit v
 cases h : K.numbered.unbranchMask.testBit v.val <;> simp_all [fP]
theorem eligible {a b : K.Class} (branch : fP K b) (act : hZ K a b) :
 fZ (classes K.matching).length (eG K.matching true) (eG K.matching false)
     K.numbered.unbranchMask a.val b.val = true := by
 have un : (!K.numbered.unbranchMask.testBit b.val) = true := by
   simp [(g9 K).mpr branch]
 apply Bool.and_eq_true_iff.mpr ⟨un,List.all_eq_true.mpr ?_⟩
 intro j mem
 let t : K.Class := ⟨j,List.mem_range.mp mem⟩
 by_cases on : f6 (eG K.matching true) b.val j=true
 · have edge := (K.numbered.graph_bit b t).mp (K.forced_arc_correct (w:=t) on)
   have dom : K.numbered.classAdj a t :=
     S.support_dominates (K.numbered.classWire_raw b) act _ edge
   have ne : a.val ≠ j := by
     intro h;have eq : a=t := Fin.ext h;exact S.not_loop (K.numbered.classWire_raw a) (eq ▸ dom)
   have off : f6 (eG K.matching false) a.val j = false := by
     apply Bool.eq_false_iff.mpr;intro z;have h := K.forced_arc_correct (label:=false) (v:=a) (w:=t) z;rw [(K.numbered.graph_bit a t).mpr dom] at h
     contradiction
   simp [on,hI,ne,off]
 · simp [on]
noncomputable def eF : Arcs := by
 classical
 let n := (classes K.matching).length
 exact (hQ n (eG K.matching true) (eG K.matching false) K.numbered.unbranchMask).filter fun (v,w) =>
  if vi : v<n then if wi : w<n then decide (hZ K ⟨v,vi⟩ ⟨w,wi⟩) else false else false
theorem g7 {a b : K.Class} : (a.val,b.val) ∈ eF K ↔
   a≠b /\ fP K a /\ fP K b /\ hZ K a b := by
 classical
 simp only [eF,List.mem_filter,chance,dif_pos a.isLt,dif_pos b.isLt,decide_eq_true_eq]
 have ua := K.numbered.unbranch_mask_bit a
 have ub := K.numbered.unbranch_mask_bit b
 constructor
 · rintro ⟨⟨_,_,ne,un,el⟩,active⟩
   have notB := (Bool.and_eq_true_iff.mp el).1
   exact ⟨fun eq => ne (congrArg Fin.val eq),(g9 K).mp un,(g9 K).mp (by simpa using notB),active⟩
 · rintro ⟨ne,ba,bb,act⟩
   exact ⟨⟨a.isLt,b.isLt,fun eq => ne (Fin.ext eq),(g9 K).mpr ba,eligible K bb act⟩,act⟩
theorem gR {v w : Nat} (h : (v,w) ∈ eF K) :
   v < (classes K.matching).length /\ w < (classes K.matching).length := by
 obtain ⟨ch,_⟩ := List.mem_filter.mp h
 have bounds := chance.mp ch
 exact ⟨bounds.1,bounds.2.1⟩
theorem hV : eF K ∈ j1 K.matching K.numbered.unbranchMask := by
 classical
 apply List.mem_filter.mpr
 constructor
 · exact List.mem_sublists.mpr (List.filter_sublist ..)
 · apply List.all_eq_true.mpr
   rintro ⟨v,w⟩ edge;obtain ⟨vb,wb⟩ := gR K edge
   let a : K.Class := ⟨v,vb⟩
   let b : K.Class := ⟨w,wb⟩
   obtain ⟨ne,ba,bb,act⟩ := (g7 K (a:=a) (b:=b)).mp edge
   have slt {x y : K.Class} (h : hZ K x y) (diff : x ≠ y) :
       D.endWire (K.numbered.classWire x) < D.endWire (K.numbered.classWire y) :=
     lt_of_le_of_ne (nC S (K.numbered.classWire_raw x) h)
       (fun eq => diff (K.numbered.classWire_end_injective eq))
   apply Bool.and_eq_true_iff.mpr
   constructor
   · simp only [Bool.not_eq_true',Bool.eq_false_iff]
     intro mem;obtain ⟨_,_,_,other⟩ := (g7 K (a:=b) (b:=a)).mp (List.contains_iff_mem.mp mem);exact (not_lt_of_ge (slt act ne).le) (slt other ne.symm)
   · apply List.all_eq_true.mpr
     rintro ⟨x,y⟩ elem
     by_cases eq : x=w
     · subst x
       obtain ⟨_,yb⟩ := gR K elem
       let c : K.Class := ⟨y,yb⟩
       obtain ⟨diff,_,bc,second⟩ := (g7 K (a:=b) (b:=c)).mp elem
       have neq : a ≠ c := by
         intro e
         exact (ne_of_lt ((slt act ne).trans (slt second diff))) (congrArg (fun t : K.Class => D.endWire (K.numbered.classWire t)) e)
       have secondHit := (g7 K (a:=a) (b:=c)).mpr ⟨neq,ba,bc,nB act second⟩;simpa using (List.contains_iff_mem.mpr secondHit)
     · simp [eq]
end Target.Producer
namespace Target.Producer
open Group4
open Fanout Finset CutCheck Target
variable {N : Nat} {D : OrderedCircuit N} {S : D.Sparse} (K : Realization S)
noncomputable def iJ : Finset K.Class := by classical exact univ.filter (fP K)
noncomputable def gX : Finset (Fin N) := (iJ K).image (D.endWire ∘ K.numbered.classWire)
theorem jS {t : Fin N} (m : t ∈ gX K) : 2 <= D.outdeg t := by
 classical
 obtain ⟨v,vt,rfl⟩ := mem_image.mp m
 exact (mem_filter.mp vt).2
theorem iF (bound : S.excess <= 6) : 6 <= (gX K).card + spare (classes K.matching).length K.numbered.unbranchMask := by
 classical
 let n := (classes K.matching).length
 let p (i : Nat) := !K.numbered.unbranchMask.testBit i
 let marks := (List.range n).filter p
 have eq : marks.toFinset = (iJ K).image Fin.val := by
   ext i
   constructor
   · intro h
     have inR := List.mem_filter.mp (List.mem_toFinset.mp h : i ∈ marks)
     let q : K.Class := ⟨i,List.mem_range.mp inR.1⟩
     apply mem_image.mpr
     refine ⟨q,mem_filter.mpr ⟨mem_univ _,(g9 K).mp ?_⟩,rfl⟩
     simpa [p,q] using inR.2
   · intro h
     obtain ⟨q,m,rfl⟩ := mem_image.mp h;apply List.mem_toFinset.mpr;apply List.mem_filter.mpr;exact ⟨List.mem_range.mpr q.isLt,by simp [p,(g9 K).mpr (mem_filter.mp m).2]⟩
 have nodup : marks.Nodup := (List.nodup_range (n:=n)).filter _
 have count : 6 <= gE n K.numbered.unbranchMask + spare n K.numbered.unbranchMask := by
   unfold spare;omega
 change 6 <= (List.range n).countP p + spare (classes K.matching).length K.numbered.unbranchMask at count
 rw [List.countP_eq_length_filter] at count
 change 6 <= marks.length + spare (classes K.matching).length K.numbered.unbranchMask at count
 rw [←List.toFinset_card_of_nodup nodup,eq,card_image_of_injective _ Fin.val_injective] at count
 simpa only [gX,card_image_of_injective _ K.numbered.classWire_end_injective] using count
theorem k5 : ∀ r : Fin 5,∃ c : Fin 6,
   f0 r.val c.val = true := by decide +kernel
theorem k6 : ∀ c : Fin 6,∃ r : Fin 5,
   f0 r.val c.val = true := by decide +kernel
theorem mX {N : Nat} {D : OrderedCircuit N} {S : D.Sparse}
   (K : Realization S) (a : K.Class) : ∃ b : K.Class,K.numbered.classAdj a b := by
 let v := K.classRaw a
 have eq : K.classIndex v = a := K.classIndex_raw a
 by_cases isRow : v.val < 5
 · let r : Fin 5 := ⟨v.val,isRow⟩
   have vr : v = Fin.castAdd 6 r := Fin.ext rfl;obtain ⟨c,edge⟩ := k5 r
   refine ⟨K.classIndex (Fin.natAdd 5 c),?_⟩
   rw [<- eq,vr];exact (K.class_adj_on_original _ _).mpr ((K.table_agreement r c).mpr edge)
 · let c : Fin 6 := ⟨v.val-5,by have := v.isLt;omega⟩
   have vc : v = Fin.natAdd 5 c := by
     apply Fin.ext;simp [c];omega
   obtain ⟨r,edge⟩ := k6 c
   refine ⟨K.classIndex (Fin.castAdd 6 r),?_⟩
   rw [<- eq,vc];exact (K.class_adj_on_original _ _).mpr (S.adj_symm ((K.table_agreement r c).mpr edge))
theorem lB (_cap : S.excess ≤ 6) (a : K.Class) : ∃ b : K.Class,K.numbered.classAdj a b :=
 mX K a
theorem l8 (cap : S.excess <= 6) (a : K.Class) (gates : Finset (Fin N))
 (hit : ∀ g ∈ gates,gL (D:=D) (K.numbered.classWire a) g) :
   gates.card <= eO (classes K.matching).length K.numbered.unbranchMask (eF K) a.val := by
 classical
 by_cases ba : fP K a
 · let W : Finset K.Class := (iJ K).filter fun b => hZ K a b
   have same : S.active (K.numbered.classWire a) ∩ gX K = W.image (D.endWire ∘ K.numbered.classWire) := by
     ext w
     constructor
     · intro m
       obtain ⟨v,mv,rfl⟩ := mem_image.mp (mem_inter.mp m).2;exact mem_image.mpr ⟨v,mem_filter.mpr ⟨mv,S.active_eq.mp (mem_inter.mp m).1⟩,rfl⟩
     · intro m
       obtain ⟨v,hv,rfl⟩ := mem_image.mp m;obtain ⟨f,on⟩ := mem_filter.mp hv;exact mem_inter.mpr ⟨S.active_eq.mpr on,mem_image.mpr ⟨v,f,rfl⟩⟩
   have within := oJ S (gX K) (cap.trans (iF K cap)) (fun _ h => jS K h)
     (K.numbered.classWire_raw a) gates hit
   rw [same,card_image_of_injective _ K.numbered.classWire_end_injective] at within
   let ls := (eF K).filter fun vw => vw.1==a.val
   have sub : (W.erase a).image (fun b => (a.val,b.val)) ⊆ ls.toFinset := by
     intro p h;obtain ⟨b,hb,rfl⟩ := mem_image.mp h;obtain ⟨ne,inW⟩ := mem_erase.mp hb;obtain ⟨br,active⟩ := mem_filter.mp inW;have arc := (g7 K (a:=a) (b:=b)).mpr ⟨ne.symm,ba,(mem_filter.mp br).2,active⟩;exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨arc,by simp⟩)
   have inject : Function.Injective (fun b : K.Class => (a.val,b.val)) := fun _ _ h => Fin.ext (congrArg Prod.snd h)
   have le := (card_le_card sub).trans ls.toFinset_card_le;rw [card_image_of_injective _ inject] at le
   have compare : W.card <= (W.erase a).card+1 := by
     by_cases ha : a ∈ W <;> simp [ha,Finset.card_erase_of_mem] <;> omega
   unfold eO;rw [(g9 K).mpr ba,List.countP_eq_length_filter];change gates.card <= 2 + spare (classes K.matching).length K.numbered.unbranchMask + ls.length;omega
 · have no : K.numbered.unbranchMask.testBit a.val=true := (K.numbered.unbranch_mask_bit a).mpr ba
   have someNeighbor := lB K cap a;obtain ⟨b,adj⟩ := someNeighbor;obtain ⟨e,ex⟩ := S.find_and_exit (K.numbered.classWire_raw a) ba (K.numbered.classWire_raw b) adj;have le := mE (K.numbered.classWire_raw a) ex gates hit;simp [eO,no];omega
end Target.Producer
namespace Target.Producer
open Group4
open Fanout Finset CutCheck Target
variable {N : Nat} {D : OrderedCircuit N} {S : D.Sparse} (K : Realization S)
noncomputable def kQ := (List.range (classes K.matching).length).map (eO (classes K.matching).length K.numbered.unbranchMask (eF K))
theorem p9 (a : K.Class) : (kQ K).getD a.val 0 =
  eO (classes K.matching).length K.numbered.unbranchMask (eF K) a.val := by
 rw [List.getD_eq_getElem _ _ (by simpa [kQ] using a.isLt)]
 simp [kQ]
noncomputable def f2 (bound : S.excess <= 6) : Model (kQ K) where
 side := eY S K.numbered.classWire
 opposite := i2 S K.numbered.classWire
 capacity := i3 S K.numbered.classWire (kQ K) (by
   intro v gs hit
   rw [p9]
   apply l8 K bound v gs
   intro g mem
   obtain ⟨p,h⟩ := hit g mem
   exact ⟨h.1,p,h.2.1,h.2.2.1⟩)
end Target.Producer
namespace Target.Producer
open Group4
open Target
open ProducerWire (packed bits raw pairWord sides sides_parents)
open Fanout
theorem gF (m : Finite.Matching) (b : Nat) :
   ProducerWire.physical m b = eP m b := by
 apply Nat.eq_of_testBit_eq
 intro i
 apply Bool.eq_iff_iff.mpr
 rw [eP,CutCheck.rootMask_bit]
 simp only [ProducerWire.physical,packed,ProducerWire.bits_test,
   Bool.and_eq_true,decide_eq_true_eq]
 by_cases lt : i < 30
 · have sm : i / 6 < 5 := by omega
   simp [lt,Nat.mod_eq_of_lt sm]
 · simp [lt]
variable {N : Nat} {D : OrderedCircuit N} {S : D.Sparse} (K : Realization S)
theorem n6 {g p : Fin N} (par : p ∈ D.parents g) (op : D.isOr g = false)
 (b : Nat) (bs : ∀ q : K.Class,b.testBit q.val = D.value {K.numbered.classWire q} p) :
 raw K p = eP K.matching b :=
 (ProducerWire.raw_of_mask K par op b bs).trans (gF _ _)
theorem jJ (f : Fin 5 -> Fin 6 -> Bool) :
   packed f ≠ 0 ↔ ∃ r c,f r c = true := by
 constructor
 · contrapose!
   intro none
   have eq : f = fun _ _ => false := by funext r c;simpa using none r c
   rw [eq];exact ProducerWire.packed_zero
 · rintro ⟨r,c,yes⟩ no
   let k := 6*r.val+c.val
   have bit := congrArg (fun n : Nat => n.testBit k) no
   have bound : k < 30 := by dsimp [k];omega
   have rr : (⟨k/6 % 5,Nat.mod_lt _ (by decide)⟩ : Fin 5) = r := by ext;dsimp [k];omega
   have cc : (⟨k % 6,Nat.mod_lt _ (by decide)⟩ : Fin 6) = c := by ext;dsimp [k];omega
   simp only [packed,ProducerWire.bits_test,Nat.zero_testBit,bound,
     decide_true,Bool.true_and,rr,cc,yes] at bit
   contradiction
theorem jH {g p : Fin N} (par : p ∈ D.parents g) (op : D.isOr g = false) :
   raw K p ≠ 0 ↔ ∃ q : K.Class,D.value {K.numbered.classWire q} p = true := by
 rw [raw,jJ]
 constructor
 · rintro ⟨r,c,on⟩
   simp only [Bool.or_eq_true] at on
   rcases on with a | b
   · exact ⟨_,(ProducerWire.parent_class_value K par op (Fin.castAdd 6 r)).symm.trans a⟩
   · exact ⟨_,(ProducerWire.parent_class_value K par op (Fin.natAdd 5 c)).symm.trans b⟩
 · rintro ⟨q,on⟩
   let j := K.classRaw q
   have val : D.value {K.wire j} p = true := on
   by_cases lt : j.val < 5
   · let r := (⟨j.val,lt⟩ : Fin 5)
     have e : Fin.castAdd 6 r = j := Fin.ext rfl;exact ⟨r,0,Bool.or_eq_true_iff.mpr (Or.inl (by simpa [Realization.row,e] using val))⟩
   · let c := (⟨j.val-5,by have := j.isLt;omega⟩ : Fin 6)
     have e : Fin.natAdd 5 c = j := by apply Fin.ext;simp [c];omega
     refine ⟨0,c,Bool.or_eq_true_iff.mpr (Or.inr ?_)⟩
     change D.value {K.wire (Fin.natAdd 5 c)} p = true;rw [e];exact val
theorem fA (g : Fin N) :
   g ∈ ProducerWire.producers K ↔ ∃ q : K.Class,gL (D:=D) (K.numbered.classWire q) g := by
 simp only [ProducerWire.producers,Finset.mem_filter,Finset.mem_univ,true_and]
 constructor
 · rintro ⟨gate,op,h⟩
   have pr := sides_parents K gate
   rcases h with h | h
   · have hp : (sides K g).1 ∈ D.parents g := by rw [pr];simp
     obtain ⟨q,on⟩ := (jH K hp op).mp h;exact ⟨q,op,_,hp,on⟩
   · have hp : (sides K g).2 ∈ D.parents g := by rw [pr];simp
     obtain ⟨q,on⟩ := (jH K hp op).mp h;exact ⟨q,op,_,hp,on⟩
 · rintro ⟨q,h⟩
   have gate := kK h;obtain ⟨op,p,hp,on⟩ := h;have nz := (jH K hp op).mpr ⟨q,on⟩
   refine ⟨gate,op,?_⟩
   rw [sides_parents K gate] at hp;simp only [Finset.mem_insert,Finset.mem_singleton] at hp
   rcases hp with rfl | rfl
   · exact Or.inl nz
   · exact Or.inr nz
end Target.Producer
namespace Target.Producer
open Group4
open Fanout Finset CutCheck Target ProducerWire
variable {N : Nat} {D : OrderedCircuit N} {S : D.Sparse} (K : Realization S)
noncomputable def chosen (g : Fin N) (o : Bool) : Fin N :=
 let lr := sides K g
 if eZ D g lr.1 = o then lr.1 else lr.2
theorem eR {g : Fin N} (inp : g ∉ D.input) (o : Bool) :
 chosen K g o ∈ D.parents g /\ eZ D g (chosen K g o) = o ∧
   chosen K g (!o) ≠ chosen K g o /\ D.parents g = {chosen K g o,chosen K g (!o)} := by
 classical
 let a := (sides K g).1
 let b := (sides K g).2
 have pars : D.parents g={a,b} := sides_parents K inp
 have diff : a ≠ b := by
   intro eq;have count := D.parentsCard g inp;simp [pars,eq] at count
 have wa : a ∈ D.parents g := by rw [pars];simp
 have wb : b ∈ D.parents g := by rw [pars];simp
 have color := gS (D:=D) wa wb diff
 change (if eZ D g a = o then a else b) ∈ D.parents g /\ _
 cases x : eZ D g a <;> cases o <;>
   simp [chosen,←show (sides K g).1=a from rfl,←show (sides K g).2=b from rfl] at *
 all_goals first | exact ⟨wa,(by simpa [a] using x),diff.symm,pars⟩ | skip
 all_goals simp_all [a,b,Finset.pair_comm]
 all_goals exact fun e => diff e.symm
theorem lO {g : Fin N} (inp : g ∉ D.input) (op : D.isOr g=false) (v : K.Class) (o : Bool) :
 eY S K.numbered.classWire g.val v.val o = true ↔
 D.value {K.numbered.classWire v} (chosen K g o)=true ∧
     D.value {K.numbered.classWire v} (chosen K g (!o))=false := by
 rw [eS]
 have ⟨pa,ca,ne,parents⟩ := eR K inp o
 have ⟨pb,cb,_,_⟩ := eR K inp (!o)
 constructor
 · rintro ⟨p,h,code⟩
   have mem := h.2.1;rw [parents,Finset.mem_insert,Finset.mem_singleton] at mem
   have eq : p=chosen K g o := mem.resolve_right (by intro e;rw [e,cb] at code;cases o <;> contradiction)
   subst p;exact ⟨h.2.2.1,h.2.2.2 _ pb ne⟩
 · rintro ⟨yes,no⟩
   refine ⟨_,⟨op,pa,yes,?_⟩,ca⟩
   intro p mem diff;rw [parents,Finset.mem_insert,Finset.mem_singleton] at mem;exact (mem.resolve_left diff) ▸ no
def gZ (a b : Bool) : Nat := (if a then 1 else 0) + (if b then 2 else 0)
noncomputable def label (g : Fin N × Bool) (v : K.Class) : Nat :=
 gZ (D.value {K.numbered.classWire v} (chosen K g.1 g.2))
   (D.value {K.numbered.classWire v} (chosen K g.1 (!g.2)))
theorem f8 (g : Fin N × Bool) (v : K.Class) :
 (label K g v).testBit 0 = D.value {K.numbered.classWire v} (chosen K g.1 g.2) ∧
   (label K g v).testBit 1 = D.value {K.numbered.classWire v} (chosen K g.1 (!g.2)) /\ label K g v < 4 := by
 unfold label
 cases D.value {K.numbered.classWire v} (chosen K g.1 g.2) <;>
   cases D.value {K.numbered.classWire v} (chosen K g.1 (!g.2)) <;> decide
theorem hE {g : Fin N} (inp : g ∉ D.input) (op : D.isOr g=false) (v : K.Class) (o : Bool) :
 (eY S K.numbered.classWire g.val v.val o = true ↔ label K (g,o) v = 1) ∧
   (eY S K.numbered.classWire g.val v.val (!o) = true ↔ label K (g,o) v = 2) := by
 rw [lO K inp op v o,lO K inp op v (!o)]
 simp only [Bool.not_not,label]
 cases D.value {K.numbered.classWire v} (chosen K g o) <;>
   cases D.value {K.numbered.classWire v} (chosen K g (!o)) <;> decide
theorem k7 {g : Fin N × Bool} (inp : g.1 ∉ D.input) (op : D.isOr g.1=false) (v : K.Class) :
   label K g v ≠ 0 ↔ gL (D:=D) (K.numbered.classWire v) g.1 := by
 obtain ⟨pl,_,_,ps⟩ := eR K inp g.2
 unfold gL label
 simp only [op,true_and,ps,Finset.mem_insert,Finset.mem_singleton]
 constructor
 · intro h
   by_cases l : D.value {K.numbered.classWire v} (chosen K g.1 g.2)=true
   · exact ⟨_,Or.inl rfl,l⟩
   · refine ⟨_,Or.inr rfl,?_⟩
     cases r : D.value {K.numbered.classWire v} (chosen K g.1 (!g.2)) <;> simp_all [gZ]
 · rintro ⟨p,eq,on⟩
   rcases eq with rfl|rfl <;> simp [gZ,on]
   all_goals split <;> decide
theorem kY {b : Nat} {v : K.Class} {g : Fin N} {p : Fin N}
 (par : p ∈ D.parents g) (op : D.isOr g=false)
 (base : ∀ a : K.Class,b.testBit a.val = true -> D.value {K.numbered.classWire a} p = true)
 (yes : (gJ (classes K.matching).length (eF K) b).testBit v.val=true) :
   D.value {K.numbered.classWire v} p = true := by
 rcases Bool.or_eq_true_iff.mp (by simpa only [gJ,Nat.testBit_or] using yes) with own|prev
 · exact base v own
 · obtain ⟨_,matchAny⟩ := rootMask_bit.mp prev
   obtain ⟨⟨i,j⟩,arc,hit⟩ := List.any_eq_true.mp matchAny;obtain ⟨src,hitTarget⟩ := Bool.and_eq_true_iff.mp hit;have iv : i=v.val := beq_iff_eq.mp src;subst i
   let w : K.Class := ⟨j,(gR K arc).2⟩
   have activation := ((g7 K (a:=v) (b:=w)).mp arc).2.2.2;exact ProducerEnd.singletonHeredity activation par op (base w hitTarget)
theorem oB {g : Fin N} (inp : g ∉ D.input) (op : D.isOr g=false)
 {u : Bool} {bound : S.excess <= 6} {c : Cut} (h : Paints (f2 K bound) c g.val u) (v : K.Class) :
   allows (lE (classes K.matching).length (eF K) c) v.val (label K (g,u) v) = true := by
 let n := (classes K.matching).length
 have p1 (w : K.Class) (p : c.posA.testBit w.val = true) : label K (g,u) w=1 :=
   (hE K inp op w u).1.mp (h.left _ p)
 have p2 (w : K.Class) (p : c.posB.testBit w.val = true) : label K (g,u) w=2 :=
   (hE K inp op w u).2.mp (h.right _ p)
 have left (p : (gJ n (eF K) c.posA).testBit v.val = true) :
     (label K (g,u) v).testBit 0 = true := by
   rw [(f8 K (g,u) v).1];apply kY K (eR K inp u).1 op _ p;intro w hw;rw [←(f8 K (g,u) w).1,p1 w hw];decide
 have right (p : (gJ n (eF K) c.posB).testBit v.val = true) :
     (label K (g,u) v).testBit 1 = true := by
   rw [(f8 K (g,u) v).2.1];apply kY K (eR K inp (!u)).1 op _ p;intro w hw;rw [←(f8 K (g,u) w).2.1,p2 w hw];decide
 have nl (p : c.negA.testBit v.val = true) : label K (g,u) v ≠ 1 := by
   intro eq;have y := (hE K inp op v u).1.mpr eq;exact Bool.false_ne_true ((h.forbidsLeft _ p).symm.trans y)
 have nr (p : c.negB.testBit v.val = true) : label K (g,u) v ≠ 2 := by
   intro eq;exact Bool.false_ne_true ((h.forbidsRight _ p).symm.trans ((hE K inp op v u).2.mpr eq))
 simp only [allows,lE,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',beq_iff_eq,bne_iff_ne]
 simp only [n] at left right
 grind
end Target.Producer
namespace Target.Producer
open Group4
open Fanout Finset CutCheck Target ProducerWire ProducerOrder
variable {N : Nat} {D : OrderedCircuit N} {S : D.Sparse} (K : Realization S)
noncomputable def eN (rs : List (Fin N × Bool)) : List (List Nat) :=
 List.ofFn (fun v : K.Class => rs.map fun g => label K g v)
theorem iS (rs : List (Fin N × Bool)) (v : K.Class) :
  (eN K rs).getD v.val [] = rs.map (fun g => label K g v) := by
 rw [List.getD_eq_getElem _ _ (by simpa [eN] using v.isLt)]
 simp [eN]
theorem hJ (rs : List (Fin N × Bool)) (v : K.Class) (j : Fin rs.length) :
  ((eN K rs).getD v.val []).getD j.val 0 = label K rs[j.val] v := by
 rw [iS,List.getD_eq_getElem _ _ (by simpa using j.isLt)]
 simp
theorem i4 (rs : List (Fin N × Bool)) : ((eN K rs).head?.getD []).length = rs.length := by
 have pos := (K.classIndex 0).isLt
 have n0 : 0 < (classes K.matching).length := by omega
 have e := iS K rs ⟨0,n0⟩
 simpa [List.getD_eq_getElem?_getD,List.head?_eq_getElem?] using congrArg List.length e
theorem mB (rs : List (Fin N × Bool))
 (valid : ∀ g ∈ rs,g.1 ∈ producers K) :
   (Target.Producer.physical K.matching (eN K rs)).Perm (rs.map (fun g => pairWord K g.1)) := by
 let cols := eN K rs
 have same (j : Fin rs.length) :
     (let (a,b) := gY cols j.val;f5 (eP K.matching a,eP K.matching b)) =
     pairWord K rs[j.val].1 := by
   let g := rs[j.val].1
   let o := rs[j.val].2
   have isProd := valid rs[j.val] (List.getElem_mem j.isLt);obtain ⟨inp,op,_⟩ := (Finset.mem_filter.mp isProd).2
   let dl := (gY cols j.val).1
   let dr := (gY cols j.val).2
   have sz : cols.length = (classes K.matching).length := by simp [cols,eN]
   have lc : raw K (chosen K g o) = eP K.matching dl := by
     apply n6 K (eR K inp o).1 op;intro v;apply Bool.eq_iff_iff.mpr;change (fL cols.length _).testBit v.val = true ↔ _;rw [rootMask_bit,sz,hJ];simp [v.isLt,(f8 K rs[j.val] v).1,g,o]
   have rc : raw K (chosen K g (!o)) = eP K.matching dr := by
     apply n6 K (eR K inp (!o)).1 op;intro v;apply Bool.eq_iff_iff.mpr;change (fL cols.length _).testBit v.val = true ↔ _;rw [rootMask_bit,sz,hJ];simp [v.isLt,(f8 K rs[j.val] v).2.1,g,o]
   change f5 (eP K.matching dl,eP K.matching dr) = pairWord K g;rw [←lc,←rc];have ord := nE K g
   by_cases h : eZ D g (sides K g).1=o
   · have ne : eZ D g (sides K g).1 ≠ !o := by rw [h];cases o <;> decide
     simp [f5,pairWord,chosen,h,ne,min_eq_left ord,max_eq_right ord]
   · have yes : eZ D g (sides K g).1 = !o := by
       have gen (x y : Bool) : x ≠ y -> x = !y := by cases x <;> cases y <;> decide
       exact gen _ _ h
     simp [f5,pairWord,chosen,h,yes,min_eq_right ord,max_eq_left ord]
 unfold Target.Producer.physical
 rw [i4]
 apply (kG _).trans
 apply List.Perm.of_eq
 apply List.ext_getElem
 · simp
 · intro j hj hj'
   have inR : j<rs.length := by simpa using hj'
   simpa [List.getElem_map,cols] using same ⟨j,inR⟩
end Target.Producer
namespace Target.Producer
open Group4
open Fanout CutCheck Target ProducerWire ProducerEnd
theorem nQ (a b c d : Bool) (ac : a = true -> c = true) (bd : b = true -> d = true) :
  gZ a b &&& gZ c d = gZ a b := by
 revert a b c d
 decide +kernel
variable {N : Nat} {D : OrderedCircuit N} {S : D.Sparse} (K : Realization S)
theorem mR (rs : List (Fin N × Bool)) (valid : ∀ g ∈ rs,g.1 ∈ producers K) :
   h4 (eF K) (eN K rs) = true := by
 apply List.all_eq_true.mpr
 rintro ⟨i,j⟩ arc
 let a : K.Class := ⟨i,(gR K arc).1⟩
 let b : K.Class := ⟨j,(gR K arc).2⟩
 have act := ((g7 K (a:=a) (b:=b)).mp arc).2.2.2
 change (((eN K rs).getD b.val []).zip ((eN K rs).getD a.val [])).all _ = true
 rw [iS,iS]
 induction rs with
 | nil => simp
 | cons gate gI ih =>
   have mem := valid gate (by simp);obtain ⟨inp,op,_⟩ := (Finset.mem_filter.mp mem).2;have one := singletonHeredity act (eR K inp gate.2).1 op;have two := singletonHeredity act (eR K inp (!gate.2)).1 op;have step : label K gate b &&& label K gate a = label K gate b := nQ _ _ _ _ one two
   have rest := ih (fun g hg => valid g (by simp [hg]))
   simp [step,rest]
theorem kM (rs : List (Fin N × Bool)) (valid : ∀ g ∈ rs,g.1 ∈ producers K) :
   h8 rs.length (eN K rs) = true := by
 apply List.all_eq_true.mpr
 intro j hj
 have hj' := List.mem_range.mp hj
 let gate := rs[j]'hj'
 have mem : gate.1 ∈ producers K := valid gate (List.getElem_mem hj')
 obtain ⟨q,hq⟩ := (fA K gate.1).mp mem
 have inp := kK hq
 obtain ⟨_,p,par,yes⟩ := hq
 have pair := (eR K inp gate.2).2.2.2
 rw [pair,Finset.mem_insert,Finset.mem_singleton] at par
 let col := rs.map fun g => label K g q
 have isin : col ∈ eN K rs := List.mem_ofFn.mpr ⟨q,rfl⟩
 apply List.any_eq_true.mpr
 refine ⟨col,isin,?_⟩
 have elem : col.getD j 0 = label K gate q := by
   rw [List.getD_eq_getElem _ _ (by simpa [col] using hj')];simp [col,gate]
 rw [elem]
 apply bne_iff_ne.mpr
 intro zero
 rcases par with left | right
 · rw [left] at yes
   have e := (f8 K gate q).1;rw [yes,zero] at e
   contradiction
 · rw [right] at yes
   have e := (f8 K gate q).2.1;rw [yes,zero] at e
   contradiction
end Target.Producer
namespace Target.Producer
open Group4
open Fanout Finset CutCheck Target ProducerWire
variable {N : Nat} {D : OrderedCircuit N} {S : D.Sparse} (K : Realization S)
theorem l5 {A : Type} (f : A -> Nat) (xs : List A) : used (xs.map f) = (xs.filter (fun a => f a != 0)).length := by
 induction xs with
 | nil => rfl
 | cons a xs ih =>
   by_cases zero : f a=0 <;> simp [used,zero,ih,Nat.add_comm]
theorem l6 (xs ys : List Nat) : used (xs++ys)=used xs+used ys := by
 induction xs with
 | nil => simp [used]
 | cons a xs ih => simp [used,ih,Nat.add_assoc]
theorem n9 (bound : S.excess <= 6) (rs : List (Fin N × Bool))
 (nd : (rs.map Prod.fst).Nodup) (prods : ∀ g ∈ rs,g.1 ∈ producers K) (v : K.Class) :
  used (rs.map (fun g => label K g v)) <= eO (classes K.matching).length K.numbered.unbranchMask (eF K) v.val := by
 classical
 let ls := (rs.filter (fun g => label K g v != 0)).map Prod.fst
 have unique : ls.Nodup := nd.sublist (List.filter_sublist.map Prod.fst)
 have good (g : Fin N) (mem : g ∈ ls.toFinset) : gL (D:=D) (K.numbered.classWire v) g := by
  obtain ⟨p,hit,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp mem : g ∈ ls);obtain ⟨mr,on⟩ := List.mem_filter.mp hit;obtain ⟨ni,op,_⟩ := (Finset.mem_filter.mp (prods p mr)).2;exact (k7 K ni op v).mp (bne_iff_ne.mp on)
 have h := l8 K bound v ls.toFinset good
 rw [List.toFinset_card_of_nodup unique] at h
 simpa [l5,ls] using h
def hD (c : Constraint) (v : Nat) : Bool := (c.posL ||| c.posR).testBit v
theorem payment (v : Nat) {ts : List Constraint} {xs : List Nat}
 (ok : List.Forall₂ (fun t x => allows t v x = true) ts xs) :
   demand ts v <= used xs := by
 induction ok with
 | nil => simp [demand,used]
 | @cons a x as xs hit rest ih =>
   have claim : hD a v = true -> x≠0 := by
     intro att zero;subst x;simp [allows] at hit;simp [hD,Nat.testBit_or,hit] at att
   change (a::as).countP (fun c => hD c v) <= _
   simp only [List.countP_cons,used]
   change as.countP (fun c => hD c v) <= _ at ih
   by_cases empty : x=0
   · have no : hD a v=false := Bool.eq_false_iff.mpr (fun h => claim h empty)
     simp [no,empty,ih]
   · cases w : hD a v <;> simp [empty,w] <;> omega
theorem oG (rs : List (Fin N × Bool)) (prods : ∀ g ∈ rs,g.1 ∈ producers K) :
   rs.length <= ((List.ofFn fun v : K.Class => used (rs.map (fun g => label K g v))) : List Nat).sum := by
 induction rs with
 | nil => simp [used]
 | cons g rs ih =>
   have pg := prods g List.mem_cons_self;obtain ⟨v,hit⟩ := (fA K _).mp pg;obtain ⟨ni,op,_⟩ := (Finset.mem_filter.mp pg).2;have nonzero := (k7 K ni op v).mpr hit
   have old := ih (fun x h => prods x (List.mem_cons_of_mem _ h))
   simp only [List.length_cons,List.map_cons,used,List.sum_ofFn] at old ⊢;rw [Finset.sum_add_distrib]
   have cost : (1 : Nat) <= ∑ i : K.Class,if label K g i==0 then 0 else 1 := by
     exact le_trans (by simp [nonzero] : 1 <= (if label K g v==0 then 0 else 1))
       (Finset.single_le_sum (f:=fun i => if label K g i==0 then 0 else 1) (fun _ _ => Nat.zero_le _) (mem_univ v))
   simpa [Nat.add_comm] using Nat.add_le_add cost old
end Target.Producer
namespace Target.Producer
open Group4
open Fanout Finset CutCheck Target ProducerWire
variable {N : Nat} {D : OrderedCircuit N} {S : D.Sparse} (K : Realization S)
structure Roster (cuts : List Cut) where
 first : List (Fin N × Bool)
 more : List (Fin N × Bool)
 nodups : ((first ++ more).map Prod.fst).Nodup
 sameGates : ((first ++ more).map Prod.fst).Perm (reverseWires K)
 producers : ∀ g ∈ first ++ more,g.1 ∈ ProducerWire.producers K
 painted : ∀ v : K.Class,
   List.Forall₂ (fun c g => allows (lE (classes K.matching).length (eF K) c) v.val (label K g v)=true) cuts first
theorem oV {cap : S.excess <= 6} {cuts : List Cut} (ids : hK (f2 K cap) cuts)
   (inScope : ∀ c∈cuts,∃ v : K.Class,touches v.val c = true) : Nonempty (Roster K cuts) := by
 classical
 obtain ⟨code,separate,paint⟩ := ids
 have inGate (c : Cut) (mc : c ∈ cuts) :
     ∃ g : Fin N,g.val=(code c).1 /\ g∈producers K := by
   obtain ⟨v,took⟩ := inScope c mc;have pa := (paint c mc).2
   have active : ∃ o,eY S K.numbered.classWire (code c).1 v.val o = true := by
     rcases Bool.or_eq_true_iff.mp (by simpa only [touches,Nat.testBit_or] using took) with l|r
     · exact ⟨_,pa.left _ l⟩
     · exact ⟨_,pa.right _ r⟩
   obtain ⟨o,h⟩ := active
   let g : Fin N := ⟨(code c).1,(g5 S K.numbered.classWire h).1⟩
   obtain ⟨p,side,_⟩ := (eS S K.numbered.classWire g v o).mp h;exact ⟨g,rfl,(fA K _).mpr ⟨v,side.1,p,side.2.1,side.2.2.1⟩⟩
 let tag (c : Cut) : Fin N × Bool :=
   (if h : c∈cuts then (inGate c h).choose else K.wire 0,(code c).2)
 have ident (c : Cut) (h : c∈cuts) : (tag c).1.val = (code c).1 /\ (tag c).1∈producers K := by
   simpa [tag,h] using (inGate c h).choose_spec
 let front := cuts.map tag
 let gs := front.map Prod.fst
 have distinct : gs.Nodup := by
   apply List.Nodup.of_map Fin.val
   rw [show gs.map Fin.val = cuts.map (fun c => (code c).1) by
     simp only [gs,front,List.map_map];exact List.map_congr_left fun c h => (ident c h).1]
   exact separate
 have present {g : Fin N} (mem : g∈gs) : g∈producers K := by
   obtain ⟨p,hit,rfl⟩ := List.mem_map.mp mem;obtain ⟨c,mc,rfl⟩ := List.mem_map.mp hit;exact (ident c mc).2
 let extras := ((producers K) \ gs.toFinset).sort (· <= ·)
 let longer := extras.map (fun g => (g,false))
 have allgs : (front++longer).map Prod.fst = gs++extras := by simp [gs,longer,Function.comp_def]
 have newMem (g : Fin N) : g∈extras ↔ g∈producers K /\ g∉gs := by simp [extras]
 have nd : (gs++extras).Nodup := by
   apply List.nodup_append.mpr
   exact ⟨distinct,Finset.sort_nodup _ _,fun x hx y hy eq => ((newMem _).mp hy).2 (eq ▸ hx)⟩
 have same : (gs++extras).Perm (reverseWires K) := by
   apply (List.perm_ext_iff_of_nodup nd (Finset.sort_nodup _ _)).mpr;intro x;simp only [List.mem_append,reverseWires,Finset.mem_sort,newMem]
   tauto
 refine ⟨⟨front,longer,allgs ▸ nd,allgs ▸ same,?_,?_⟩⟩
 · intro g m
   have hit := (same.mem_iff).mp (show g.1∈gs++extras by rw [←allgs];exact List.mem_map.mpr ⟨_,m,rfl⟩)
   simpa [reverseWires] using hit
 · intro v
   apply List.forall₂_iff_get.mpr
   refine ⟨by simp [front],?_⟩
   intro i hi hr
   let c := cuts[i]
   have cm : c∈cuts := List.getElem_mem hi;have p := (paint c cm).2;have real := ident c cm;obtain ⟨gate,op,_⟩ := (mem_filter.mp real.2).2;have p' : Paints (f2 K cap) c (tag c).1.val (tag c).2 := real.1 ▸ p;simpa [front,c] using oB K gate op p' v
end Target.Producer
namespace Target.Producer
open Group4
open Fanout Finset CutCheck Target ProducerWire
variable {N : Nat} {D : OrderedCircuit N} {S : D.Sparse} (K : Realization S)
theorem nG {a b : Nat} (h : ∀ i,a.testBit i=true -> b.testBit i=true -> False) :
   a &&& b = 0 := by
 apply Nat.eq_of_testBit_eq
 intro i
 simp only [Nat.testBit_and,Nat.zero_testBit]
 cases l : a.testBit i <;> cases r : b.testBit i <;> first | rfl | exact (h _ l r).elim
theorem p4 {qs : List Cut} (bound : S.excess <= 6) (r : Roster K qs) (v : K.Class) :
 demand (qs.map (lE (classes K.matching).length (eF K))) v.val ≤
     eO (classes K.matching).length K.numbered.unbranchMask (eF K) v.val := by
 have allowed := r.painted v
 have hp := payment v.val (List.forall₂_map_left_iff.mpr (List.forall₂_map_right_iff.mpr allowed) :
   List.Forall₂ (fun t x => allows t v.val x = true) (qs.map (lE _ _)) (r.first.map fun g => label K g v))
 have cap := n9 K bound _ r.nodups r.producers v
 rw [List.map_append,l6] at cap
 omega
theorem mH {cap : S.excess <= 6} {qs : List Cut} (ids : hK (f2 K cap) qs) :
 ((qs.map (lE (classes K.matching).length (eF K))).any (fun t =>
     t.posL &&& t.pureR != 0 || t.posR &&& t.pureL != 0)) = false := by
 classical
 obtain ⟨code,_,paint⟩ := ids
 apply Bool.eq_false_iff.mpr
 intro bad
 obtain ⟨t,mem,wrong⟩ := List.any_eq_true.mp bad
 obtain ⟨c,hc,rfl⟩ := List.mem_map.mp mem
 have h := (paint c hc).2
 let n := (classes K.matching).length
 have no (pos pure : Nat) (o : Bool) (co : Bool)
     (base : ∀ i,pos.testBit i=true -> eY S K.numbered.classWire (code c).1 i o = true)
     (single : ∀ i,pure.testBit i=true -> eY S K.numbered.classWire (code c).1 i co = true)
     (opposite : co = !o) : gJ n (eF K) pos &&& pure = 0 := by
   apply nG;intro i inheritedI own;have real := single i own;obtain ⟨gi,vi⟩ := g5 S K.numbered.classWire real
   let g : Fin N := ⟨(code c).1,gi⟩
   let v : K.Class := ⟨i,vi⟩
   obtain ⟨q,pureSide,_⟩ := (eS S K.numbered.classWire g v co).mp real;have ni := kK (D:=D) (x:=K.numbered.classWire v) ⟨pureSide.1,q,pureSide.2.1,pureSide.2.2.1⟩;have conj := (lO K ni pureSide.1 v co).mp real
   have refute : D.value {K.numbered.classWire v} (chosen K g o)=false := by
     simpa [opposite] using conj.2
   have yep : D.value {K.numbered.classWire v} (chosen K g o)=true := by
     apply kY K (eR K ni o).1 pureSide.1 _ inheritedI;intro a hit;exact ((lO K ni pureSide.1 a o).mp (base a.val hit)).1
   exact Bool.false_ne_true (refute.symm.trans yep)
 have l := no c.posA c.posB _ _ h.left h.right rfl
 have r := no c.posB c.posA _ _ h.right h.left (by simp)
 simpa [lE,n,l,r] using wrong
theorem lG {qs : List Cut} (bound : S.excess <= 6) (r : Roster K qs) :
 (((List.range (classes K.matching).length).map (fun v => (v,eO (classes K.matching).length K.numbered.unbranchMask (eF K) v))).any
     (fun (v,c) => demand (qs.map (lE (classes K.matching).length (eF K))) v > c)) = false := by
 apply Bool.eq_false_iff.mpr
 intro wrong
 obtain ⟨_,inR,greater⟩ := List.any_eq_true.mp wrong
 obtain ⟨v,mem,rfl⟩ := List.mem_map.mp inR
 exact Nat.not_lt_of_ge (p4 K bound r ⟨v,List.mem_range.mp mem⟩) (of_decide_eq_true greater)
end Target.Producer
namespace Target.Producer
open Group4
open Fanout Finset CutCheck Target ProducerWire
variable {N : Nat} {D : OrderedCircuit N} {S : D.Sparse} (K : Realization S) {qs : List Cut}
noncomputable def hO {N : Nat} {D : OrderedCircuit N} {S : D.Sparse} (K : Realization S) :=
 (List.range (classes K.matching).length).map (fun v => (v,eO (classes K.matching).length K.numbered.unbranchMask (eF K) v))
noncomputable def fS {N : Nat} {D : OrderedCircuit N} {S : D.Sparse} (K : Realization S) (qs : List Cut) :=
 qs.map (lE (classes K.matching).length (eF K))
def clear {N : Nat} {D : OrderedCircuit N} {S : D.Sparse} (K : Realization S) (qs : List Cut) :=
 ((fS K qs).any (fun t => t.posL &&& t.pureR != 0 || t.posR &&& t.pureL != 0) ||
  (hO K).any (fun (v,c) => demand (fS K qs) v > c)) = false
theorem n7 (R : Roster K qs) (v : K.Class) :
 List.Forall₂ (fun t x => x < 4 /\ allows t v.val x = true)
     (fS K qs) (R.first.map (fun g => label K g v)) := by
 have p := R.painted v
 apply List.forall₂_iff_get.mpr
 refine ⟨by simpa [fS] using p.length_eq,?_⟩
 intro i a b
 have iq : i < qs.length := by simpa [fS] using a
 have ir : i < R.first.length := by simpa using b
 have good := p.get iq ir
 simpa [fS] using And.intro (f8 K R.first[i] v).2.2 good
theorem oP (v : K.Class) (xs : List (Fin N × Bool)) :
 List.Forall₂ (fun t x => x < 4 /\ allows t v.val x = true)
     (List.replicate xs.length Constraint.empty) (xs.map (fun g => label K g v)) := by
 induction xs with
 | nil => exact .nil
 | cons g xs ih =>
   simp only [List.length_cons,List.replicate_succ,List.map_cons];apply List.Forall₂.cons _ ih;exact ⟨(f8 K g v).2.2,by simp [allows,Constraint.empty]⟩
theorem kT (R : Roster K qs) (bound : S.excess <= 6) :
 eN K (R.first++R.more) ∈ jV (hO K) (eF K) (fS K qs)
     (((hO K).map (fun (v,c) => c - demand (fS K qs) v)).sum) := by
 let rs := R.first++R.more
 have lengths : qs.length = R.first.length := (R.painted (K.classIndex 0)).length_eq
 have cap (v : K.Class) := n9 K bound rs R.nodups R.producers v
 have fee (v : K.Class) : demand (fS K qs) v.val <= used (R.first.map (fun g => label K g v)) :=
   payment v.val ((n7 K R v).imp fun _ _ ⟨_,h⟩ => h)
 have spare (v : K.Class) : used (R.more.map (fun g => label K g v)) ≤
     eO (classes K.matching).length K.numbered.unbranchMask (eF K) v.val - demand (fS K qs) v.val := by
   have total := cap v;rw [show rs = R.first ++ R.more from rfl,List.map_append,l6] at total;have owed := fee v;omega
 have slack_eq : ((hO K).map (fun (v,c) => c - demand (fS K qs) v)) =
     List.ofFn (fun v : K.Class => eO (classes K.matching).length K.numbered.unbranchMask (eF K) v.val - demand (fS K qs) v.val) := by
   apply List.ext_getElem <;> simp [hO]
 have extra := oG K R.more (fun g hg => R.producers g (by simp [hg]))
 apply lJ (extra := R.more.length)
 · rw [slack_eq,List.sum_ofFn]
   rw [List.sum_ofFn] at extra
   exact extra.trans (Finset.sum_le_sum (fun i _ => spare i))
 · apply List.forall₂_iff_get.mpr
   refine ⟨by simp [eN,hO],?_⟩
   intro i h₁ h₂
   have hi : i < (classes K.matching).length := by simpa [hO] using h₁
   let v : K.Class := ⟨i,hi⟩
   have f := List.rel_append (n7 K R v) (oP K v R.more)
   have cf := lK f (k := eO (classes K.matching).length K.numbered.unbranchMask (eF K) v.val)
     (by simpa [rs] using cap v)
   simpa [hO,eN,rs,v] using cf
 · exact mR K rs R.producers
 · simpa [fS,lengths,rs] using kM K rs R.producers
open OrderedCircuit
theorem mQ (R : Roster K qs) (v : K.Class) :
 gO ((eN K (R.first ++ R.more)).getD v.val []) ≤
     (eV D.parents (S.active (K.numbered.classWire v))).card := by
 classical
 let rs := R.first ++ R.more
 let keep (p : Fin N × Bool) := label K p v == 1 || label K p v == 2
 let ls := (rs.filter keep).map Prod.fst
 have unique : ls.Nodup := R.nodups.sublist (List.filter_sublist.map Prod.fst)
 have incl : ls.toFinset ⊆ eV D.parents (S.active (K.numbered.classWire v)) := by
   intro g hg;obtain ⟨p,hp,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hg : g ∈ ls);obtain ⟨pr,yes⟩ := List.mem_filter.mp hp;obtain ⟨ni,op,_⟩ := (mem_filter.mp (R.producers p pr)).2;have lab := hE K ni op v p.2
   have side : ∃ o,eY S K.numbered.classWire p.1.val v.val o = true := by
     rcases Bool.or_eq_true_iff.mp yes with one | two
     · exact ⟨p.2,lab.1.mpr (beq_iff_eq.mp one)⟩
     · exact ⟨!p.2,lab.2.mpr (beq_iff_eq.mp two)⟩
   obtain ⟨o,ho⟩ := side;obtain ⟨a,pa,_⟩ := (eS S K.numbered.classWire p.1 v o).mp ho;exact S.onSide_boundary pa
 have bound := card_le_card incl
 rw [List.toFinset_card_of_nodup unique] at bound
 rw [iS,gO,List.countP_map,List.countP_eq_length_filter]
 simpa only [ls,rs,keep,Function.comp_def,List.length_map] using bound
theorem jT (v : K.Class) (ba : fP K v) :
 (S.active (K.numbered.classWire v) ∩ gX K).card ≤
     1 + (eF K).countP (fun vw => vw.1 == v.val) := by
 classical
 let W := (iJ K).filter (hZ K v)
 have same : S.active (K.numbered.classWire v) ∩ gX K = W.image (D.endWire ∘ K.numbered.classWire) := by
   ext w
   constructor
   · intro m
     obtain ⟨i,mi,rfl⟩ := mem_image.mp (mem_inter.mp m).2;exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mi,S.active_eq.mp (mem_inter.mp m).1⟩,rfl⟩
   · intro m
     obtain ⟨i,hi,rfl⟩ := mem_image.mp m;obtain ⟨f,on⟩ := mem_filter.mp hi;exact mem_inter.mpr ⟨S.active_eq.mpr on,mem_image.mpr ⟨i,f,rfl⟩⟩
 let ls := (eF K).filter fun vw => vw.1 == v.val
 have sub : (W.erase v).image (fun b => (v.val,b.val)) ⊆ ls.toFinset := by
   intro p h;obtain ⟨b,hb,rfl⟩ := mem_image.mp h;obtain ⟨ne,inW⟩ := mem_erase.mp hb;obtain ⟨br,act⟩ := mem_filter.mp inW;have edge := (g7 K (a:=v) (b:=b)).mpr ⟨ne.symm,ba,(mem_filter.mp br).2,act⟩;exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨edge,by simp⟩)
 have inj : Function.Injective (fun b : K.Class => (v.val,b.val)) := fun _ _ e => Fin.ext (congrArg Prod.snd e)
 have le := (card_le_card sub).trans ls.toFinset_card_le
 rw [card_image_of_injective _ inj] at le
 have compare : W.card <= (W.erase v).card+1 := by
   by_cases h : v ∈ W <;> simp [h,Finset.card_erase_of_mem] <;> omega
 rw [same,card_image_of_injective _ K.numbered.classWire_end_injective,List.countP_eq_length_filter]
 change W.card <= 1 + ls.length
 omega
theorem kA (R : Roster K qs) (cap : S.excess <= 6) (v : K.Class)
 (crit : jP (classes K.matching).length K.numbered.unbranchMask (eF K) (eN K (R.first ++ R.more)) v.val = true) :
 S.TightBoundary (K.numbered.classWire v) ∧
 ∑ w ∈ S.active (K.numbered.classWire v),(D.outdeg w - 1 - (if w ∈ gX K then 1 else 0)) =
     (gX K).card + spare (classes K.matching).length K.numbered.unbranchMask - (gX K).card := by
 classical
 obtain ⟨fork,enough⟩ := Bool.and_eq_true_iff.mp crit
 have off : K.numbered.unbranchMask.testBit v.val = false := by simpa using fork
 have bound := (of_decide_eq_true enough).trans (mQ K R v)
 have ac := jT K v ((g9 K).mp off)
 simp only [eO,off,Bool.false_eq_true,ite_false] at bound
 have sat := S.saturated_boundary (gX K) (S.active (K.numbered.classWire v) ∩ gX K)
   (cap.trans (iF K cap)) (fun _ h => jS K h) (K.numbered.classWire_raw v)
   (Finset.Subset.rfl) (by omega)
 exact ⟨sat.1,sat.2.2⟩
theorem jK (R : Roster K qs) {vs : List Nat} (scope : ∀ v ∈ vs,v < (classes K.matching).length)
 {g p : Fin N} (nonempty : vs ≠ [])
 (paint : ∀ (v : K.Class),v.val ∈ vs -> S.OnSide g (K.numbered.classWire v) p) :
 ∃ i : Fin (R.first ++ R.more).length,((R.first ++ R.more)[i.val]).1 = g ∧
     gA vs (eN K (R.first ++ R.more)) i.val = true := by
 classical
 let rs := R.first ++ R.more
 obtain ⟨v,hv⟩ := List.exists_mem_of_ne_nil vs nonempty
 let a : K.Class := ⟨v,scope v hv⟩
 have side := paint a hv
 have prod := (fA K g).mpr ⟨a,side.1,p,side.2.1,side.2.2.1⟩
 have mem : g ∈ rs.map Prod.fst := R.sameGates.mem_iff.mpr (by simpa [reverseWires] using prod)
 obtain ⟨w,hw,eq⟩ := List.mem_map.mp mem
 obtain ⟨i,hi⟩ := List.mem_iff_get.mp hw
 change rs[i.val] = w at hi
 refine ⟨i,(congrArg Prod.fst hi).trans eq,?_⟩
 obtain ⟨ni,op,_⟩ := (mem_filter.mp prod).2
 let color := eZ D g p
 have pure (v : K.Class) (mem : v.val ∈ vs) : eY S K.numbered.classWire g.val v.val color = true :=
   (eS S K.numbered.classWire g v color).mpr ⟨p,paint v mem,rfl⟩
 have test (v : Nat) (hv : v ∈ vs) : ((eN K rs).getD v []).getD i.val 0 =
     (if color = w.2 then 1 else 2) := by
   let x : K.Class := ⟨v,scope v hv⟩
   change ((eN K rs).getD x.val []).getD i.val 0 = _;rw [hJ,hi];have eqw : (g,w.2) = w := Prod.ext eq.symm rfl;rw [←eqw];have pl := hE K ni op x w.2;have pos := pure x hv
   by_cases c : color = w.2
   · simp [c,pl.1.mp (c ▸ pos)]
   · have co : color = !w.2 := (show ∀ a b : Bool,a ≠ b -> a = !b by decide) color w.2 c
     simpa only [if_neg c] using pl.2.mp (co ▸ pos)
 unfold gA
 apply List.any_eq_true.mpr
 refine ⟨if color=w.2 then 1 else 2,by split <;> simp,?_⟩
 exact List.all_eq_true.mpr (fun x hx => beq_iff_eq.mpr (test x hx))
theorem kH (R : Roster K qs) (cap : S.excess <= 6) :
 gQ (classes K.matching).length K.numbered.unbranchMask (eF K)
     (eN K (R.first ++ R.more)) = true := by
 classical
 let n := (classes K.matching).length
 let u := K.numbered.unbranchMask
 let rs := R.first ++ R.more
 let cols := eN K rs
 apply List.all_eq_true.mpr
 intro s hs
 let vs := fO n u (eF K) cols s
 apply Bool.or_eq_true_iff.mpr
 by_cases empty : vs = []
 · left;change vs.isEmpty = true;simp [empty]
 right
 change decide (∃ i : Fin (cols.head?.getD []).length,∃ j : Fin (cols.head?.getD []).length,i ≠ j /\ gA vs cols i.val = true /\ gA vs cols j.val = true) = true
 apply decide_eq_true
 have detail (v : Nat) (h : v ∈ vs) : v < n /\ jP n u (eF K) cols v = true ∧
     eU n u (eF K) v s = true := by
   obtain ⟨vr,p⟩ := List.mem_filter.mp h;exact ⟨List.mem_range.mp vr,Bool.and_eq_true_iff.mp p⟩
 let indices : Finset K.Class := univ.filter (fun a => a.val ∈ vs)
 let X := indices.image K.numbered.classWire
 have inX (a : K.Class) (h : a.val ∈ vs) : K.numbered.classWire a ∈ X :=
   mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,h⟩)
 obtain ⟨v0,vh⟩ := List.exists_mem_of_ne_nil vs empty
 let a0 : K.Class := ⟨v0,(detail v0 vh).1⟩
 have nonempty : X.Nonempty := ⟨_,inX a0 vh⟩
 have input : ∀ x ∈ X,x ∈ D.input := by
   intro x h;obtain ⟨a,_,rfl⟩ := mem_image.mp h;exact K.numbered.classWire_raw a
 have info (a : K.Class) (h : a ∈ indices) :=
   kA K R cap a (detail _ (mem_filter.mp h).2).2.1
 have origin : ∃ p,2 ≤ D.outdeg p /\ ∀ x ∈ X,p ∈ S.active x /\ S.TightBoundary x := by
   by_cases extra : s = n
   · have sp : 0 < spare n u := by
       simpa [eU,extra] using (detail _ vh).2.2
     apply S.common_residual_branch (gX K) X (cap := (gX K).card + spare n u) (by omega)
       (cap.trans (iF K cap)) (fun _ h => jS K h) nonempty
     intro x hx;obtain ⟨a,ha,rfl⟩ := mem_image.mp hx;exact info a ha
   · have sb : s < n := by have := List.mem_range.mp hs;change s < n+1 at this;omega
     let j : K.Class := ⟨s,sb⟩
     have supported (a : K.Class) (h : a.val ∈ vs) :
         fP K j /\ hZ K a j := by
       have src := (detail _ h).2.2;simp only [eU,beq_iff_eq,extra,ite_false,Bool.or_eq_true,List.contains_iff_mem] at src
       rcases src with same | arc
       · have e : j = a := Fin.ext same
         subst a;have ua := Bool.and_eq_true_iff.mp (detail _ h).2.1;exact ⟨(g9 K).mp (by simpa using ua.1),S.own_end (K.numbered.classWire_raw j)⟩
       · have b := (g7 K (a:=a) (b:=j)).mp arc
         exact ⟨b.2.2.1,b.2.2.2⟩
     refine ⟨D.endWire (K.numbered.classWire j),(supported a0 vh).1,?_⟩
     intro x hx;obtain ⟨a,ha,rfl⟩ := mem_image.mp hx;exact ⟨S.active_eq.mpr (supported a (mem_filter.mp ha).2).2,(info a ha).1⟩
 obtain ⟨p,big,each⟩ := origin
 obtain ⟨g,h,diff,⟨pg,onG⟩,⟨ph,onH⟩⟩ := S.tight_group_boundaries X p nonempty input big each
 obtain ⟨i,gi,ci⟩ := jK K R (vs:=vs) (fun v hv => (detail v hv).1) empty
   (fun a ha => onG _ (inX a ha))
 obtain ⟨j,hj,cj⟩ := jK K R (vs:=vs) (fun v hv => (detail v hv).1) empty
   (fun a ha => onH _ (inX a ha))
 have height := i4 K rs
 let ii : Fin (cols.head?.getD []).length := ⟨i.val,height.symm ▸ i.isLt⟩
 let jj : Fin (cols.head?.getD []).length := ⟨j.val,height.symm ▸ j.isLt⟩
 refine ⟨ii,jj,?_,ci,cj⟩
 intro eq
 have ij : i = j := Fin.ext (show ii.val = jj.val from congrArg Fin.val eq)
 exact diff (gi.symm.trans (ij ▸ hj))
def f9 {N : Nat} (D : OrderedCircuit N) (T : Finset (Fin N)) (w : Fin N) : Nat :=
 D.outdeg w - 1 - (if w ∈ T then 1 else 0)
theorem jF {N : Nat} {D : OrderedCircuit N} (A T : Finset (Fin N)) (hT : ∀ w ∈ T,2 ≤ D.outdeg w) :
   (∑ w ∈ A,(D.outdeg w - 1)) = (A ∩ T).card + ∑ w ∈ A,f9 D T w := by
 have split (w : Fin N) : (D.outdeg w - 1) =
     (if w ∈ T then 1 else 0) + f9 D T w := by
   by_cases hit : w ∈ T
   · have pos := hT w hit
     simp only [f9,hit,ite_true];omega
   · simp [f9,hit]
 simp_rw [split]
 rw [sum_add_distrib]
 simp
theorem mG {N : Nat} {D : OrderedCircuit N} (A : Finset (Fin N)) (used : ∀ w ∈ A,1 ≤ D.outdeg w) :
 (∑ g : Fin N,(D.parents g ∩ A).card) =
     (∑ w ∈ A,(D.outdeg w - 1)) + A.card := by
 rw [<- hW D.parents A]
 change (∑ w ∈ A,D.outdeg w) = _
 rw [card_eq_sum_ones A,← sum_add_distrib]
 exact sum_congr rfl fun w hw => (Nat.sub_add_cancel (used w hw)).symm
theorem nY {N : Nat} {D : OrderedCircuit N} (S : D.Sparse) {x : Fin N} (hx : x ∈ D.input)
 (J : Finset (Fin N)) (joins : ∀ w ∈ J,w ∈ (S.active x).erase x ∧
 2 <= (D.parents w ∩ S.active x).card) :
   (eV D.parents (S.active x)).card + J.card <= 1 + S.activeExcess x := by
 classical
 let A := S.active x
 let L := eV D.parents A
 have memL (v : Fin N) : v ∈ L ↔ v ∉ A /\ ∃ q ∈ A,q ∈ D.parents v := by simp [L,eV]
 have root : x ∈ A := by simp [A,OrderedCircuit.Sparse.active,D.inputValue _ _ hx]
 have tally := sum_le_sum (s := (univ : Finset (Fin N)))
   (f := fun v => (if v ∈ A.erase x then 1 else 0) + (if v ∈ J then 1 else 0) +
       (if v ∈ L then 1 else 0)) (g := fun v => (D.parents v ∩ A).card) (by
     intro v _
     by_cases hv : v ∈ A.erase x
     · have va := mem_of_mem_erase hv
       have notL : v ∉ L := fun h => ((memL v).mp h).1 va
       by_cases j : v ∈ J
       · simpa [hv,j,notL] using (joins v j).2
       · have pos := Finset.card_pos.mpr (S.active_parent hx v va (ne_of_mem_erase hv))
         simpa [hv,j,notL] using pos
     · have nj : v ∉ J := fun j => hv (joins v j).1
       by_cases lv : v ∈ L
       · obtain ⟨a,ha,hp⟩ := ((memL v).mp lv).2
         have pos : 0 < (D.parents v ∩ A).card := card_pos.mpr ⟨a,mem_inter.mpr ⟨hp,ha⟩⟩;simpa [hv,nj,lv] using pos
       · simp [hv,nj,lv])
 simp only [sum_add_distrib,sum_boole,filter_mem_eq_inter,univ_inter,Nat.cast_id,card_erase_of_mem root] at tally
 rw [<- hW D.parents A] at tally
 change _ <= ∑ w ∈ A,D.outdeg w at tally
 have total : (∑ w ∈ A,D.outdeg w) <= A.card + S.activeExcess x := by
   have le : (∑ w ∈ A,D.outdeg w) <= ∑ w ∈ A,(1 + (D.outdeg w - 1)) := by
     exact sum_le_sum (fun w _ => by omega)
   simp only [sum_add_distrib,sum_const,smul_eq_mul,mul_one] at le;exact le
 have nonempty : 0 < A.card := card_pos.mpr ⟨x,root⟩
 change L.card + J.card <= 1 + S.activeExcess x
 omega
theorem l7 {N : Nat} {D : OrderedCircuit N} (S : D.Sparse) {x : Fin N}
 (inp : x ∈ D.input) (gates H : Finset (Fin N))
 (hit : ∀ g ∈ gates,gL (D:=D) x g)
   (ors : ∀ g ∈ H,D.isOr g = true /\ g ∈ (S.active x).erase x ∧
       2 <= (D.parents g ∩ S.active x).card) :
   gates.card + H.card <= 1 + S.activeExcess x := by
 classical
 let A := S.active x
 let J := gates ∩ A
 let L := eV D.parents A
 have meets (g : Fin N) (mem : g ∈ J) :
     g ∈ (S.active x).erase x /\ 2 <= (D.parents g ∩ S.active x).card := by
   obtain ⟨mg,inside⟩ := mem_inter.mp mem;have h := hit g mg;have notInput := kK h
   have neq : g ≠ x := fun eq => notInput (eq ▸ inp)
   have on := S.active_eq.mp inside;rw [D.gateValue _ _ notInput] at on
   have all : D.parents g ⊆ S.active x := by
     simp [h.1] at on;intro p mp;exact S.active_eq.mpr (on p mp)
   exact ⟨mem_erase.mpr ⟨neq,inside⟩,by rw [Finset.inter_eq_left.mpr all,D.parentsCard _ notInput]⟩
 have dis : Disjoint J H := by
   rw [Finset.disjoint_left];intro g gj gh;have a := (hit g (mem_inter.mp gj).1).1;have b := (ors g gh).1;rw [a] at b
   contradiction
 have budget := nY S inp (J ∪ H) (fun w h => (mem_union.mp h).elim
   (meets w) (fun e => (ors w e).2))
 rw [card_union_of_disjoint dis] at budget
 have leaves : gates \ A ⊆ L := by
   intro g mg;obtain ⟨atG,off⟩ := mem_sdiff.mp mg;obtain ⟨_,p,mp,on⟩ := hit g atG;simpa [L,eV] using (show g ∉ A /\ ∃ p ∈ A,p ∈ D.parents g from ⟨off,p,S.active_eq.mpr on,mp⟩)
 have less := card_le_card leaves
 have total := Finset.card_sdiff_add_card_inter gates A
 change L.card + ((gates ∩ A).card + H.card) <= _ at budget
 omega
theorem nO {N : Nat} {D : OrderedCircuit N} (S : D.Sparse) {P : Fin N -> Prop} (T X : Finset (Fin N)) {cap : Nat} (count : T.card < cap)
 (within : S.excess ≤ cap) (hT : ∀ w ∈ T,2 ≤ D.outdeg w)
 (nonempty : X.Nonempty)
 (each : ∀ v ∈ X,P v ∧
 ∑ w ∈ S.active v,f9 D T w = cap - T.card) :
   ∃ p,2 ≤ D.outdeg p /\ ∀ v ∈ X,p ∈ S.active v /\ P v := by
 obtain ⟨a,ha⟩ := nonempty
 have globalSplit := jF univ T hT
 rw [univ_inter] at globalSplit
 change S.excess = _ at globalSplit
 have paid : ∃ p ∈ S.active a,0 < f9 D T p := by
   by_contra! none
   have zero : ∑ w ∈ S.active a,f9 D T w = 0 :=
     sum_eq_zero fun w hw => Nat.eq_zero_of_le_zero (none w hw)
   have := (each a ha).2;omega
 obtain ⟨p,_,positive⟩ := paid
 refine ⟨p,by unfold f9 at positive;omega,?_⟩
 intro v hv
 refine ⟨?_,(each v hv).1⟩
 by_contra absent
 have spent := sum_le_sum_of_subset (f := f9 D T)
   (subset_univ (insert p (S.active v)))
 rw [sum_insert absent,(each v hv).2] at spent
 omega
def jZ {N : Nat} {D : OrderedCircuit N} (S : D.Sparse) (x : Fin N) : Prop :=
 ∀ g : Fin N,D.isOr g = true -> (D.parents g ∩ S.active x).card ≤ 1
theorem lT (R : Roster K qs) (cap : S.excess <= 6) (v : K.Class)
 (fork : K.numbered.unbranchMask.testBit v.val = false)
 (enough : eO (classes K.matching).length K.numbered.unbranchMask (eF K) v.val ≤
 used ((eN K (R.first ++ R.more)).getD v.val [])) :
 jZ S (K.numbered.classWire v) ∧
 ∑ w ∈ S.active (K.numbered.classWire v),f9 D (gX K) w =
       (gX K).card + spare (classes K.matching).length K.numbered.unbranchMask - (gX K).card := by
 classical
 let rs := R.first ++ R.more
 let ls := (rs.filter (fun g => label K g v != 0)).map Prod.fst
 have unique : ls.Nodup := R.nodups.sublist (List.filter_sublist.map Prod.fst)
 let x := K.numbered.classWire v
 let A := S.active x
 let T := gX K
 have good (g : Fin N) (mem : g ∈ ls.toFinset) : gL (D:=D) x g := by
   obtain ⟨p,hit,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp mem : g ∈ ls);obtain ⟨mr,on⟩ := List.mem_filter.mp hit;obtain ⟨ni,op,_⟩ := (mem_filter.mp (R.producers p mr)).2;exact (k7 K ni op v).mp (bne_iff_ne.mp on)
 have size : eO (classes K.matching).length K.numbered.unbranchMask (eF K) v.val <= ls.toFinset.card := by
   rw [List.toFinset_card_of_nodup unique];rw [iS,l5] at enough;simpa only [ls,List.length_map,rs] using enough
 simp only [eO,fork,Bool.false_eq_true,ite_false] at size
 have paid := jT K v ((g9 K).mp fork)
 change (A ∩ T).card <= _ at paid
 have br (w : Fin N) (h : w ∈ T) := jS K h
 have global := jF (D:=D) univ T br
 rw [univ_inter] at global
 change S.excess = _ at global
 have loc := jF (D:=D) A T br
 change S.activeExcess x = _ at loc
 have fees := sum_le_sum_of_subset (f:=f9 D T) (subset_univ A)
 have high := cap.trans (iF K cap)
 change S.excess <= T.card + spare (classes K.matching).length K.numbered.unbranchMask at high
 have inp : x ∈ D.input := K.numbered.classWire_raw v
 have raw := l7 S inp ls.toFinset ∅ good (by simp)
 simp only [card_empty,Nat.add_zero] at raw
 constructor
 · intro g isOr
   by_contra! big
   change 1 < (D.parents g ∩ A).card at big
   obtain ⟨p,hp⟩ := card_pos.mp (show 0 < (D.parents g ∩ A).card by omega)
   obtain ⟨read,active⟩ := mem_inter.mp hp
   have ni : g ∉ D.input := by intro ig;simp [D.inputParents g ig] at read
   have on : g ∈ A := S.active_eq.mpr (D.gate_true ni ⟨p,read,S.active_eq.mp active⟩ (by simp [isOr]))
   have extra := l7 S inp ls.toFinset {g} good (by
     intro h mh;obtain rfl := mem_singleton.mp mh
     exact ⟨isOr,mem_erase.mpr ⟨fun e => ni (e ▸ inp),on⟩,big⟩)
   simp only [card_singleton] at extra;omega
 · change (∑ w ∈ A,f9 D T w) = T.card + spare (classes K.matching).length K.numbered.unbranchMask - T.card
   omega
theorem mN (X : Finset (Fin N)) (p : Fin N) (nonempty : X.Nonempty)
 (inputs : ∀ x ∈ X,x ∈ D.input) (branch : 2 ≤ D.outdeg p)
 (each : ∀ x ∈ X,p ∈ S.active x /\ jZ S x) :
 ∃ (e f : Fin N × Fin N),e ≠ f ∧
 (D.isOr e.1 = false /\ e.2 ∈ D.parents e.1 /\ ∀ x ∈ X,e.2 ∈ S.active x) ∧
     (D.isOr f.1 = false /\ f.2 ∈ D.parents f.1 /\ ∀ x ∈ X,f.2 ∈ S.active x) := by
 classical
 obtain ⟨seed,seedIn⟩ := nonempty
 let A : Finset (Fin N) := univ.filter fun w => ∀ x ∈ X,w ∈ S.active x
 have parts {w : Fin N} (hw : w ∈ A) : ∀ x ∈ X,w ∈ S.active x := (mem_filter.mp hw).2
 have pIn : p ∈ A := mem_filter.mpr ⟨mem_univ _,fun x hx => (each x hx).1⟩
 let F (w : Fin N) := (D.parents w ∩ A).card
 let first := A.min' ⟨p,pIn⟩
 have firstIn : first ∈ A := A.min'_mem _
 have zero : F first = 0 := by
   apply card_eq_zero.mpr;apply eq_empty_of_forall_notMem;intro w hw;have e := mem_inter.mp hw;exact (not_lt_of_ge (A.min'_le _ e.2)) (D.earlier e.1)
 have ors (g : Fin N) : (if D.isOr g then F g else 0) <= if g ∈ A.erase first then 1 else 0 := by
   split
   next isOr =>
     by_cases pos : 0 < F g
     · obtain ⟨w,hw⟩ := card_pos.mp pos
       obtain ⟨read,wa⟩ := mem_inter.mp hw
       have ni : g ∉ D.input := by intro ig;simp [D.inputParents g ig] at read
       have inside : g ∈ A := mem_filter.mpr ⟨mem_univ _,fun x hx => S.active_eq.mpr
         (D.gate_true ni ⟨w,read,S.active_eq.mp (parts wa x hx)⟩ (by simp [isOr]))⟩
       have neq : g ≠ first := by intro e;rw [e,zero] at pos;omega
       rw [if_pos (mem_erase.mpr ⟨neq,inside⟩)]
       have sub : D.parents g ∩ A ⊆ D.parents g ∩ S.active seed := by
         intro w hw;exact mem_inter.mpr ⟨(mem_inter.mp hw).1,parts (mem_inter.mp hw).2 seed seedIn⟩
       exact (card_le_card sub).trans ((each seed seedIn).2 g isOr)
     · have : F g = 0 := by omega
       simp [this]
   next => exact Nat.zero_le _
 have orSum := Finset.sum_le_sum (s := (univ : Finset (Fin N))) (fun w _ => ors w)
 simp only [sum_boole,filter_mem_eq_inter,univ_inter,Nat.cast_id,card_erase_of_mem firstIn] at orSum
 have expense : 1 <= ∑ w ∈ A,(D.outdeg w - 1) := by
   have bound := single_le_sum (s := A) (f := fun v => D.outdeg v - 1)
     (fun _ _ => Nat.zero_le _) pIn
   omega
 have total := mG (D:=D) A (fun w hw => S.active_used (inputs seed seedIn) (parts hw seed seedIn))
 change (∑ g : Fin N,F g) = _ at total
 have split : (∑ g : Fin N,F g) =
     (∑ g : Fin N,if D.isOr g then F g else 0) +
     (∑ g : Fin N,if D.isOr g then 0 else F g) := by
   rw [←sum_add_distrib];apply sum_congr rfl;intro w _
   cases h : D.isOr w <;> simp [h]
 let E := (univ : Finset (Fin N × Fin N)).filter fun e => D.isOr e.1 = false /\ e.2 ∈ D.parents e.1 ∩ A
 have card : E.card = ∑ g : Fin N,if D.isOr g then 0 else F g := by
   calc
     E.card = ∑ e : Fin N × Fin N,if D.isOr e.1 = false /\ e.2 ∈ D.parents e.1 ∩ A then 1 else 0 := by simp [E]
     _ = _ := by
       rw [Fintype.sum_prod_type];apply sum_congr rfl;intro g _
       cases h : D.isOr g <;> simp [h,F]
       congr 1
       ext w
       simp
 have positive : 0 < A.card := card_pos.mpr ⟨p,pIn⟩
 obtain ⟨e,he,f,hf,ne⟩ := Finset.one_lt_card.mp (show 1 < E.card by omega)
 have translate (v : Fin N × Fin N) (h : v ∈ E) := (mem_filter.mp h).2
 obtain ⟨oe,me⟩ := translate e he
 obtain ⟨of_,mf⟩ := translate f hf
 exact ⟨e,f,ne,⟨oe,(mem_inter.mp me).1,parts (mem_inter.mp me).2⟩,
   ⟨of_,(mem_inter.mp mf).1,parts (mem_inter.mp mf).2⟩⟩
noncomputable def jM (slot : Fin N × Bool) (other : Bool) : Fin N × Fin N :=
 (slot.1,chosen K slot.1 (if other then !slot.2 else slot.2))
theorem lA (R : Roster K qs) {vs : List Nat} (scope : ∀ v ∈ vs,v < (classes K.matching).length)
 {g p : Fin N} (nonempty : vs ≠ []) (op : D.isOr g = false) (read : p ∈ D.parents g)
 (paint : ∀ (v : K.Class),v.val ∈ vs -> p ∈ S.active (K.numbered.classWire v)) :
 ∃ i : Fin (R.first ++ R.more).length,∃ bit : Bool,
 jM K ((R.first ++ R.more)[i.val]) bit = (g,p) ∧
     gH vs (eN K (R.first ++ R.more)) i.val bit = true := by
 classical
 let rs := R.first ++ R.more
 obtain ⟨v,hv⟩ := List.exists_mem_of_ne_nil vs nonempty
 let a : K.Class := ⟨v,scope v hv⟩
 have prod := (fA K g).mpr ⟨a,op,p,read,S.active_eq.mp (paint a hv)⟩
 have mem : g ∈ rs.map Prod.fst := R.sameGates.mem_iff.mpr (by simpa [reverseWires] using prod)
 obtain ⟨w,hw,eq⟩ := List.mem_map.mp mem
 obtain ⟨i,hi⟩ := List.mem_iff_get.mp hw
 change rs[i.val] = w at hi
 obtain ⟨ni,_,_⟩ := (mem_filter.mp prod).2
 obtain ⟨_,_,_,pars⟩ := eR K ni w.2
 rw [pars,Finset.mem_insert,Finset.mem_singleton] at read
 have same : (g,w.2) = w := Prod.ext eq.symm rfl
 rcases read with left | right
 · refine ⟨i,false,?_,?_⟩
   · change jM K (rs[i.val]) false = _
     rw [hi,←same];exact Prod.ext rfl left.symm
   · apply List.all_eq_true.mpr
     intro v hv
     let x : K.Class := ⟨v,scope v hv⟩
     change (((eN K rs).getD x.val []).getD i.val 0).testBit 0 = true;rw [hJ,hi,←same,(f8 K (g,w.2) x).1,←left];exact S.active_eq.mp (paint x hv)
 · refine ⟨i,true,?_,?_⟩
   · change jM K (rs[i.val]) true = _
     rw [hi,←same];exact Prod.ext rfl right.symm
   · apply List.all_eq_true.mpr
     intro v hv
     let x : K.Class := ⟨v,scope v hv⟩
     change (((eN K rs).getD x.val []).getD i.val 0).testBit 1 = true;rw [hJ,hi,←same,(f8 K (g,w.2) x).2.1,←right];exact S.active_eq.mp (paint x hv)
theorem kS (R : Roster K qs) (cap : S.excess <= 6) :
 h5 (classes K.matching).length K.numbered.unbranchMask (eF K)
     (eN K (R.first ++ R.more)) = true := by
 classical
 let n := (classes K.matching).length
 let u := K.numbered.unbranchMask
 let rs := R.first ++ R.more
 let cols := eN K rs
 apply List.all_eq_true.mpr
 intro s hs
 let vs := gC n u (eF K) cols s
 apply Bool.or_eq_true_iff.mpr
 by_cases empty : vs = []
 · left;change vs.isEmpty = true;simp [empty]
 right
 change decide (∃ i : Fin (cols.head?.getD []).length,∃ a : Bool,∃ j : Fin (cols.head?.getD []).length,∃ b : Bool,(i ≠ j \/ a ≠ b) /\ gH vs cols i.val a = true /\ gH vs cols j.val b = true) = true
 apply decide_eq_true
 have detail (v : Nat) (h : v ∈ vs) : v < n /\ (!u.testBit v && decide (eO n u (eF K) v <= used (cols.getD v []))) = true ∧
     eU n u (eF K) v s = true := by
   obtain ⟨vr,p⟩ := List.mem_filter.mp h;exact ⟨List.mem_range.mp vr,Bool.and_eq_true_iff.mp p⟩
 let indices : Finset K.Class := univ.filter (fun a => a.val ∈ vs)
 let X := indices.image K.numbered.classWire
 have inX (a : K.Class) (h : a.val ∈ vs) : K.numbered.classWire a ∈ X :=
   mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,h⟩)
 obtain ⟨v0,vh⟩ := List.exists_mem_of_ne_nil vs empty
 let a0 : K.Class := ⟨v0,(detail v0 vh).1⟩
 have nonempty : X.Nonempty := ⟨_,inX a0 vh⟩
 have input : ∀ x ∈ X,x ∈ D.input := by
   intro x h;obtain ⟨a,_,rfl⟩ := mem_image.mp h;exact K.numbered.classWire_raw a
 have info (a : K.Class) (h : a ∈ indices) :=
   lT K R cap a
     (by simpa using (Bool.and_eq_true_iff.mp (detail _ (mem_filter.mp h).2).2.1).1)
     (of_decide_eq_true (Bool.and_eq_true_iff.mp (detail _ (mem_filter.mp h).2).2.1).2)
 have origin : ∃ p,2 ≤ D.outdeg p /\ ∀ x ∈ X,p ∈ S.active x /\ jZ S x := by
   by_cases extra : s = n
   · have sp : 0 < spare n u := by
       simpa [eU,extra] using (detail _ vh).2.2
     apply nO S (gX K) X (cap := (gX K).card + spare n u) (by omega)
       (cap.trans (iF K cap)) (fun _ h => jS K h) nonempty
     intro x hx;obtain ⟨a,ha,rfl⟩ := mem_image.mp hx;exact info a ha
   · have sb : s < n := by have := List.mem_range.mp hs;change s < n+1 at this;omega
     let j : K.Class := ⟨s,sb⟩
     have supported (a : K.Class) (h : a.val ∈ vs) :
         fP K j /\ hZ K a j := by
       have src := (detail _ h).2.2;simp only [eU,beq_iff_eq,extra,ite_false,Bool.or_eq_true,List.contains_iff_mem] at src
       rcases src with same | arc
       · have e : j = a := Fin.ext same
         subst a;have ua := Bool.and_eq_true_iff.mp (detail _ h).2.1;exact ⟨(g9 K).mp (by simpa using ua.1),S.own_end (K.numbered.classWire_raw j)⟩
       · have b := (g7 K (a:=a) (b:=j)).mp arc
         exact ⟨b.2.2.1,b.2.2.2⟩
     refine ⟨D.endWire (K.numbered.classWire j),(supported a0 vh).1,?_⟩
     intro x hx;obtain ⟨a,ha,rfl⟩ := mem_image.mp hx;exact ⟨S.active_eq.mpr (supported a (mem_filter.mp ha).2).2,(info a ha).1⟩
 obtain ⟨p,big,each⟩ := origin
 obtain ⟨e,f,ne,⟨oe,me,ae⟩,⟨of_,mf,af⟩⟩ := mN X p nonempty input big each
 obtain ⟨i,a,ie,ci⟩ := lA K R (vs:=vs) (fun v hv => (detail v hv).1) empty oe me
   (fun q hq => ae _ (inX q hq))
 obtain ⟨j,b,jf,cj⟩ := lA K R (vs:=vs) (fun v hv => (detail v hv).1) empty of_ mf
   (fun q hq => af _ (inX q hq))
 have height := i4 K rs
 let ii : Fin (cols.head?.getD []).length := ⟨i.val,height.symm ▸ i.isLt⟩
 let jj : Fin (cols.head?.getD []).length := ⟨j.val,height.symm ▸ j.isLt⟩
 refine ⟨ii,a,jj,b,?_,ci,cj⟩
 by_contra! same
 obtain ⟨ij,ab⟩ := same
 have eq : i = j := Fin.ext (show ii.val = jj.val from congrArg Fin.val ij)
 subst j
 subst b
 exact ne (ie.symm.trans jf)
noncomputable def eE (w : Fin N) : Nat :=
 fL (classes K.matching).length fun i => if h : i < (classes K.matching).length then
   D.value {K.numbered.classWire ⟨i,h⟩} w else false
theorem f4 (w : Fin N) (v : K.Class) :
   (eE K w).testBit v.val = D.value {K.numbered.classWire v} w := by
 apply Bool.eq_iff_iff.mpr
 simp [eE,rootMask_bit,v.isLt]
theorem g3 (w : Fin N) {i : Nat} (hi : ¬ i < (classes K.matching).length) :
   (eE K w).testBit i = false := by
 apply Bool.eq_false_iff.mpr
 intro on
 exact hi (rootMask_bit.mp on).1
theorem g4 (w : Fin N) : eE K w ≠ 0 ↔
   ∃ v : K.Class,D.value {K.numbered.classWire v} w = true := by
 constructor
 · intro non
   by_contra! no
   apply non;apply Nat.eq_of_testBit_eq;intro i
   by_cases h : i < (classes K.matching).length
   · let v : K.Class := ⟨i,h⟩
     simpa using (f4 K w v).trans (Bool.eq_false_iff.mpr (no v))
   · simpa using g3 K w h
 · rintro ⟨v,on⟩ zero
   have e := (f4 K w v).trans on;simp [zero] at e
noncomputable def eQ (g : Fin N × Bool) : Nat × Nat :=
 (eE K (chosen K g.1 g.2),eE K (chosen K g.1 (!g.2)))
theorem fU {g : Fin N} (ni : g ∉ D.input) (o : Bool) :
   eE K g = if D.isOr g then (eQ K (g,o)).1 ||| (eQ K (g,o)).2
     else (eQ K (g,o)).1 &&& (eQ K (g,o)).2 := by
 obtain ⟨_,_,_,pars⟩ := eR K ni o
 apply Nat.eq_of_testBit_eq
 intro i
 by_cases inside : i < (classes K.matching).length
 · let v : K.Class := ⟨i,inside⟩
   cases op : D.isOr g <;> simp only [op,Bool.false_eq_true,Bool.true_eq,ite_true,ite_false,
     eQ,Nat.testBit_or,Nat.testBit_and]
   all_goals
     change (eE K g).testBit v.val = _;rw [f4];simp only [show i = v.val from rfl,f4,D.gateValue _ _ ni,op,pars]
   all_goals cases l : D.value {K.numbered.classWire v} (chosen K g o) <;>
     cases r : D.value {K.numbered.classWire v} (chosen K g (!o)) <;> simp [l,r]
 · cases op : D.isOr g <;> simp [op,eQ,g3 K _ inside,Nat.testBit_or,Nat.testBit_and]
theorem jA {w : Fin N} (iw : w ∈ D.input) (raw : eE K w ≠ 0) :
   ∃ v : K.Class,w = K.numbered.classWire v /\ eE K w = 2^v.val := by
 obtain ⟨v,on⟩ := (g4 K w).mp raw
 have e : w = K.numbered.classWire v := by simpa [D.inputValue _ _ iw] using on
 refine ⟨v,e,?_⟩
 apply Nat.eq_of_testBit_eq
 intro i
 by_cases h : i < (classes K.matching).length
 · let j : K.Class := ⟨i,h⟩
   change (eE K w).testBit j.val = _;rw [f4,D.inputValue _ _ iw]
   by_cases same : j = v
   · subst v
     simp [e,Nat.testBit_two_pow,j]
   · have diff : w ≠ K.numbered.classWire j := by
       intro wj;exact same (K.numbered.classWire_injective (wj.symm.trans e))
     have neq : v.val ≠ i := fun vi => same (Fin.ext vi.symm)
     simp [diff,Nat.testBit_two_pow,neq,Ne.symm neq]
 · have ne : v.val ≠ i := by have := v.isLt;omega
   simp [g3 K w h,Nat.testBit_two_pow,ne,Ne.symm ne]
theorem mD (rs : List (Fin N × Bool)) (j : Fin rs.length) :
   gY (eN K rs) j.val = eQ K rs[j.val] := by
 have size : (eN K rs).length = (classes K.matching).length := by simp [eN]
 apply Prod.ext
 all_goals apply Nat.eq_of_testBit_eq;intro i;apply Bool.eq_iff_iff.mpr
 all_goals simp only [gY,eQ,rootMask_bit,size]
 · by_cases hi : i < (classes K.matching).length
   · let v : K.Class := ⟨i,hi⟩
     change (_ /\ (((eN K rs).getD v.val []).getD j.val 0).testBit 0 = true) ↔
       (eE K _).testBit v.val = true
     rw [hJ,f4,(f8 K rs[j.val] v).1];simp [hi]
   · simp [hi,g3 K _ hi]
 · by_cases hi : i < (classes K.matching).length
   · let v : K.Class := ⟨i,hi⟩
     change (_ /\ (((eN K rs).getD v.val []).getD j.val 0).testBit 1 = true) ↔
       (eE K _).testBit v.val = true
     rw [hJ,f4,(f8 K rs[j.val] v).2.1];simp [hi]
   · simp [hi,g3 K _ hi]
theorem h6 (rs : List (Fin N × Bool)) : f7 (eN K rs) = rs.map (eQ K) := by
 unfold f7
 rw [i4]
 apply List.ext_getElem
 · simp
 · intro i h1 h2
   have h : i < rs.length := by simpa using h1
   simpa using mD K rs ⟨i,h⟩
theorem i0 {w : Fin N} (ni : w ∉ D.input) (o : Bool) :
   w ∈ producers K ↔ D.isOr w = false /\ ((eQ K (w,o)).1 ≠ 0 \/ (eQ K (w,o)).2 ≠ 0) := by
 obtain ⟨l,_,_,ps⟩ := eR K ni o
 have r : chosen K w (!o) ∈ D.parents w := by simp [ps]
 rw [fA]
 constructor
 · rintro ⟨v,op,p,par,h⟩
   refine ⟨op,?_⟩
   rw [ps,Finset.mem_insert,Finset.mem_singleton] at par
   rcases par with rfl | rfl
   · exact Or.inl ((g4 K _).mpr ⟨v,h⟩)
   · exact Or.inr ((g4 K _).mpr ⟨v,h⟩)
 · rintro ⟨op,h⟩
   rcases h with left | right
   · obtain ⟨v,on⟩ := (g4 K _).mp left
     exact ⟨v,op,_,l,on⟩
   · obtain ⟨v,on⟩ := (g4 K _).mp right
     exact ⟨v,op,_,r,on⟩
noncomputable def eX : Finset (Fin N) := by
 classical
 exact univ.filter fun w => w ∉ D.input /\ D.isOr w = true ∧
  (eQ K (w,false)).1 ≠ eE K w /\ (eQ K (w,false)).2 ≠ eE K w
noncomputable def gK : Finset (Fin N) := by
 classical exact (producers K).filter (fun w => fF (eQ K (w,false)))
theorem nH :
   (eX K).card + (producers K).card + (gK K).card <= S.excess + (classes K.matching).length := by
 classical
 let A := univ.filter fun w => eE K w = 0
 let I := D.input
 let F (w : Fin N) := (D.parents w ∩ A).card
 have zeroUse (w : Fin N) :
     (if w ∈ eX K then 1 else 0) + (if w ∈ producers K then 1 else 0) +
     (if w ∈ gK K then 1 else 0) + F w ≤
     (if w ∈ (univ \ I) then 1 else 0) + (if w ∈ (A \ I) then 1 else 0) := by
   by_cases iw : w ∈ I
   · have off : w ∉ producers K := by intro p;exact (mem_filter.mp p).2.1 iw
     simp [F,gK,eX,I,show w ∈ D.input from iw,off,D.inputParents _ iw]
   have ni : w ∉ D.input := iw;obtain ⟨_,_,diff,pars⟩ := eR K ni false
   let a := (eQ K (w,false)).1
   let b := (eQ K (w,false)).2
   have read : F w = (if a = 0 then 1 else 0) + (if b = 0 then 1 else 0) := by
     have neq : chosen K w false ≠ chosen K w true := diff.symm;change ((D.parents w) ∩ A).card = _;rw [pars]
     by_cases h : a = 0 <;> by_cases k : b = 0
     all_goals
       simp only [a,b,eQ,Bool.not_false] at h k
       simp [A,h,k,Finset.insert_inter_of_mem,Finset.insert_inter_of_notMem,Finset.singleton_inter_of_mem,
         Finset.singleton_inter_of_notMem,neq,a,b,eQ]
   have p := i0 K ni false;change w ∈ producers K ↔ D.isOr w = false /\ (a≠0 \/ b≠0) at p;have value := fU K ni false
   change eE K w = if D.isOr w then a ||| b else a &&& b at value
   have st : w ∈ eX K ↔ D.isOr w = true /\ a ≠ eE K w /\ b ≠ eE K w := by
     simp [eX,ni,a,b]
   have ej : w ∈ gK K ↔ w ∈ producers K /\ a ≠ 0 /\ b ≠ 0 /\ a &&& b = 0 := by
     simp [gK,fF,a,b,and_assoc]
   simp only [mem_sdiff,mem_univ,true_and,iw,not_false_eq_true,and_true,ite_true,mem_filter,
     A,read,st,ej,p]
   cases op : D.isOr w <;> by_cases az : a = 0 <;> by_cases bz : b = 0
   all_goals simp_all
   all_goals split_ifs <;> omega
 have all := sum_le_sum (s := (univ : Finset (Fin N))) (fun w _ => zeroUse w)
 simp only [sum_add_distrib,sum_boole,filter_mem_eq_inter,univ_inter,Nat.cast_id] at all
 have o7 : A.card <= (∑ w : Fin N,F w) + 1 := by
   have lt := Finset.sum_le_sum (s := A.erase S.output) (f := fun _ => 1) (g := D.outdeg)
     (fun w h => S.everyWireUsed w (ne_of_mem_erase h))
   have subset := sum_le_sum_of_subset (f := D.outdeg) (erase_subset S.output A);have count : (∑ w ∈ A,D.outdeg w) = ∑ w : Fin N,F w := hW D.parents A;have erase : A.card - 1 <= (A.erase S.output).card := Finset.pred_card_le_card_erase;simp only [←card_eq_sum_ones] at lt;omega
 have inputs : (I \ A).card <= (classes K.matching).length := by
   have sub : I \ A ⊆ (univ : Finset K.Class).image K.numbered.classWire := by
     intro w hw;obtain ⟨iw,off⟩ := mem_sdiff.mp hw
     have raw : eE K w ≠ 0 := fun h => off (mem_filter.mpr ⟨mem_univ _,h⟩)
     obtain ⟨v,e,_⟩ := jA K iw raw;exact mem_image.mpr ⟨v,mem_univ _,e.symm⟩
   exact (card_le_card sub).trans (by simpa using (card_image_le (s:=(univ : Finset K.Class)) (f:=K.numbered.classWire)))
 have total := S.excess_count (Nat.zero_lt_of_lt S.output.isLt)
 change S.excess + (N-1) = 2*(N - I.card) at total
 have ia := card_sdiff_add_card_inter I A
 have ai := card_sdiff_add_card_inter A I
 rw [inter_comm A I] at ai
 rw [Finset.card_sdiff_of_subset (subset_univ I),card_univ,Fintype.card_fin] at all
 have iBound : I.card <= N := by simpa using card_le_card (subset_univ I)
 have nonzero := S.output.isLt
 omega
theorem mY (R : Roster K qs) :
   (f7 (eN K (R.first ++ R.more))).countP fF = (gK K).card := by
 classical
 let rs := R.first ++ R.more
 let ls := (rs.filter (fun p => fF (eQ K p))).map Prod.fst
 have unique : ls.Nodup := R.nodups.sublist (List.filter_sublist.map Prod.fst)
 have orient (p : Fin N × Bool) : fF (eQ K p) = fF (eQ K (p.1,false)) := by
   rcases p with ⟨g,o⟩
   cases o <;> simp [eQ,fF,Nat.and_comm,Bool.and_comm,Bool.and_left_comm,Bool.and_assoc]
 have eq : ls.toFinset = gK K := by
   ext g
   simp only [ls,List.mem_toFinset,List.mem_map,gK,mem_filter]
   constructor
   · rintro ⟨p,h,rfl⟩
     obtain ⟨pr,on⟩ := List.mem_filter.mp h;exact ⟨R.producers p pr,(orient p) ▸ on⟩
   · rintro ⟨pr,on⟩
     have m := R.sameGates.mem_iff.mpr (by simpa [reverseWires] using pr);obtain ⟨p,hp,rfl⟩ := List.mem_map.mp m;exact ⟨p,List.mem_filter.mpr ⟨hp,(orient p).symm ▸ on⟩,rfl⟩
 rw [←eq,List.toFinset_card_of_nodup unique,h6,List.countP_map,List.countP_eq_length_filter]
 simp only [ls,rs,Function.comp_def,List.length_map]
theorem jI (R : Roster K qs) :
  (f7 (eN K (R.first ++ R.more))).length = (producers K).card := by
 have h := R.sameGates.length_eq
 simpa [h6,reverseWires] using h
set_option maxHeartbeats 1500000 in
theorem hY (R : Roster K qs) (cap : S.excess <= 6) :
 let n := (classes K.matching).length
   let rows := f7 (eN K (R.first ++ R.more))
   let seeds := (fV n rows).toFinset
   ∃ U : Finset Nat,U.card ≤ (eX K).card /\ (maskNeeds n rows).toFinset ⊆ U ∧
     rows.length + rows.countP fF + U.card <= 6+n ∧
     ∀ w ∈ U,∃ a ∈ seeds ∪ U,∃ b ∈ seeds ∪ U,a<w /\ b<w /\ a ||| b = w := by
 classical
 let n := (classes K.matching).length
 let rs := R.first ++ R.more
 let rows := f7 (eN K rs)
 let seeds := (fV n rows).toFinset
 let V := (univ : Finset (Fin N)).image (eE K)
 let U := V \ seeds
 have before (w : Fin N) : eE K w ∈ seeds ∪ U := by
   by_cases hit : eE K w ∈ seeds
   · exact mem_union_left _ hit
   · exact mem_union_right _ (mem_sdiff.mpr ⟨mem_image_of_mem _ (mem_univ w),hit⟩)
 have prodSeed {g : Fin N} (p : g ∈ producers K) : eE K g ∈ seeds := by
   have mem := R.sameGates.mem_iff.mpr (by simpa [reverseWires] using p);obtain ⟨slot,hw,hg⟩ := List.mem_map.mp mem
   have gw : eQ K slot ∈ rows := by simpa [rows,rs,h6] using List.mem_map_of_mem (f:=eQ K) hw
   obtain ⟨ni,op,_⟩ := (mem_filter.mp p).2;have out := fU K ni slot.2;have eqw : (g,slot.2) = slot := Prod.ext hg.symm rfl;simp only [op,Bool.false_eq_true,ite_false,eqw] at out;apply List.mem_toFinset.mpr;simp only [fV,List.mem_cons,List.mem_append]
   right;right
   exact List.mem_map.mpr ⟨_,gw,out.symm⟩
 have generation (w : Nat) (hw : w ∈ U) :
     ∃ g ∈ eX K,eE K g = w ∧
     ∃ a ∈ seeds ∪ U,∃ b ∈ seeds ∪ U,a<w /\ b<w /\ a ||| b=w := by
   obtain ⟨known,off⟩ := mem_sdiff.mp hw;obtain ⟨v,_,xv⟩ := mem_image.mp known
   let occursAt := (univ : Finset (Fin N)).filter fun g => eE K g = w
   have yes : occursAt.Nonempty := ⟨v,mem_filter.mpr ⟨mem_univ _,xv⟩⟩
   let g := occursAt.min' yes
   have eq := (mem_filter.mp (occursAt.min'_mem yes)).2;change eE K g = w at eq
   have nz : w ≠ 0 := by intro e;exact off (by simp [seeds,fV,e])
   have ni : g ∉ D.input := by
     intro inp;obtain ⟨v,_,h⟩ := jA K inp (eq ▸ nz);apply off;apply List.mem_toFinset.mpr;simp only [fV,List.mem_cons,List.mem_append]
     right;left
     exact List.mem_map.mpr ⟨v.val,List.mem_range.mpr v.isLt,h.symm.trans eq⟩
   have nonprod : g ∉ producers K := fun p => off (eq ▸ prodSeed p)
   have a := (eR K ni false)
   let l := chosen K g false
   let r := chosen K g true
   have left : l ∈ D.parents g := a.1
   have right : r ∈ D.parents g := by simp [a.2.2.2,r]
   have diff {p : Fin N} (read : p ∈ D.parents g) : eE K p ≠ w := by
     intro h;have bound := occursAt.min'_le p (mem_filter.mpr ⟨mem_univ _,h⟩);exact (not_lt_of_ge bound) (D.earlier read)
   have val := fU K ni false
   change eE K g = if D.isOr g then eE K l ||| eE K r else eE K l &&& eE K r at val
   have op : D.isOr g = true := by
     cases h : D.isOr g
     · have ns := (i0 K ni false).not.mp nonprod
       simp only [h,true_and,not_or,ne_eq,not_not] at ns;change eE K l = 0 /\ eE K r = 0 at ns;simp [h,ns.1,ns.2,eq,nz] at val
     · rfl
   rw [op,if_pos rfl,eq] at val
   have live : g ∈ eX K := mem_filter.mpr ⟨mem_univ _,ni,op,
     (by change eE K l ≠ eE K g;rw [eq];exact diff left),
     (by change eE K r ≠ eE K g;rw [eq];exact diff right)⟩
   refine ⟨g,live,eq,_,before l,_,before r,?_,?_,val.symm⟩
   · rw [val]
     exact lt_of_le_of_ne Nat.left_le_or (fun e => diff left (e.trans val.symm))
   · rw [val]
     exact lt_of_le_of_ne Nat.right_le_or (fun e => diff right (e.trans val.symm))
 have sub : U ⊆ (eX K).image (eE K) := by
   intro w hw;obtain ⟨g,mg,eq,_⟩ := generation w hw;exact mem_image.mpr ⟨g,mg,eq⟩
 have bound := (card_le_card sub).trans card_image_le
 have ac := nH K
 have sz := jI K R
 have two := mY K R
 change rows.length = _ at sz
 change rows.countP fF = _ at two
 refine ⟨U,bound,?_,by change rows.length + rows.countP fF + U.card <= 6+n;dsimp [n];omega,?_⟩
 · intro w hw
   obtain ⟨mw,hno⟩ := List.mem_filter.mp (List.mem_dedup.mp (List.mem_toFinset.mp hw));obtain ⟨p,pr,h⟩ := List.mem_flatMap.mp mw
   obtain ⟨slot,mr,rfl⟩ := List.mem_map.mp (show p ∈ rs.map (eQ K) by simpa only [rows,h6] using pr)
   have av : w ∈ V := by
     rcases List.mem_cons.mp h with e|h
     · exact mem_image.mpr ⟨chosen K slot.1 slot.2,mem_univ _,e.symm⟩
     · have e := List.mem_singleton.mp h
       exact mem_image.mpr ⟨chosen K slot.1 (!slot.2),mem_univ _,e.symm⟩
   refine mem_sdiff.mpr ⟨av,?_⟩
   intro hit;have yes := List.contains_iff_mem.mpr (List.mem_toFinset.mp hit);change (!(fV n rows).contains w) = true at hno;change (fV n rows).contains w = true at yes;rw [yes] at hno
   contradiction
 · intro w hw
   obtain ⟨_,_,_,out⟩ := generation w hw;exact out
theorem oR (R : Roster K qs) (cap : S.excess <= 6) :
   j3 6 (classes K.matching).length (eN K (R.first ++ R.more)) = true := by
 classical
 obtain ⟨U,_,sub,bound,joins⟩ := hY K R cap
 let rows := f7 (eN K (R.first ++ R.more))
 let n := (classes K.matching).length
 let need := maskNeeds n rows
 have nd : need.Nodup := List.nodup_dedup _
 have small := card_le_card sub
 change need.toFinset.card <= U.card at small
 rw [List.toFinset_card_of_nodup nd] at small
 change rows.length + rows.countP fF + U.card <= 6+n at bound
 unfold j3
 apply Bool.and_eq_true_iff.mpr
 constructor
 · apply decide_eq_true
   change rows.length + rows.countP fF + need.length <= 6+n;omega
 · split
   · apply jN _ U _ _ joins _ need nd sub
     change U.card <= 6+n-(rows.length+rows.countP fF);omega
   · rfl
theorem nD (R : Roster K qs) (cap : S.excess <= 6) (limit fuel : Nat)
 (reject : let rows := f7 (eN K (R.first ++ R.more))
   let n := (classes K.matching).length
   fI (fV n rows) limit fuel (maskNeeds n rows) = false) :
  limit < (eX K).card := by
 by_contra! low
 obtain ⟨U,cost,sub,_,joins⟩ := hY K R cap
 have accepted := jN _ U limit (cost.trans low) joins fuel _
  (List.nodup_dedup _) sub
 dsimp only [maskNeeds] at reject
 rw [reject] at accepted
 contradiction
end Target.Producer
namespace ProducerOrder
def triMasks : List Nat := [0,128,136,160,168,170,192,200,204,224,232,234,236,238,240,248,250,252,254]
def m7 (a b c : Bool) : Nat := a.toNat + 2 * b.toNat + 4 * c.toNat
def jU (k a b c : Nat) : Nat :=
 let all := a ||| b ||| c
 let na := all ^^^ a
 let nb := all ^^^ b
 let nc := all ^^^ c
 (if k.testBit 1 then a &&& nb &&& nc else 0) |||
 (if k.testBit 2 then na &&& b &&& nc else 0) |||
 (if k.testBit 3 then a &&& b &&& nc else 0) |||
 (if k.testBit 4 then na &&& nb &&& c else 0) |||
 (if k.testBit 5 then a &&& nb &&& c else 0) |||
 (if k.testBit 6 then na &&& b &&& c else 0) |||
 (if k.testBit 7 then a &&& b &&& c else 0)
theorem g0 (k a b c p : Nat) (hz : k.testBit 0 = false) :
  (jU k a b c).testBit p = k.testBit (m7 (a.testBit p) (b.testBit p) (c.testBit p)) := by
 have I (i v : Nat) : (if k.testBit i then v else 0).testBit p = (k.testBit i && v.testBit p) := by
  cases k.testBit i <;> simp
 unfold jU
 simp only [Nat.testBit_or,I,Nat.testBit_and,Nat.testBit_xor]
 cases a.testBit p <;> cases b.testBit p <;> cases c.testBit p <;> simp [m7,hz]
theorem oQ : triMasks.all (fun k => !k.testBit 0) = true := by decide
theorem n4 : triMasks.all (fun i => triMasks.all (fun j =>
   triMasks.contains (i ||| j) && triMasks.contains (i &&& j))) = true := by decide +kernel
theorem iR {k : Nat} (h : k ∈ triMasks) : k.testBit 0 = false := by
 simpa using List.all_eq_true.mp oQ k h
theorem p3 (a b c : Bool) : Nat.testBit 170 (m7 a b c) = a := by
 cases a <;> cases b <;> cases c <;> decide
theorem oZ (a b c : Bool) : Nat.testBit 204 (m7 a b c) = b := by
 cases a <;> cases b <;> cases c <;> decide
theorem oY (a b c : Bool) : Nat.testBit 240 (m7 a b c) = c := by
 cases a <;> cases b <;> cases c <;> decide
theorem oT {w a b c : Nat} (h : Closure [a,b,c] w) :
   ∃ k ∈ triMasks,jU k a b c = w := by
 induction h with
 | zero => refine ⟨0,by decide,?_⟩;simp [jU]
 | prev mem =>
   simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
   rcases mem with rfl | rfl | rfl
   · refine ⟨170,by decide,Nat.eq_of_testBit_eq fun p => ?_⟩
     rw [g0 _ _ _ _ _ (by decide)];exact p3 _ _ _
   · refine ⟨204,by decide,Nat.eq_of_testBit_eq fun p => ?_⟩
     rw [g0 _ _ _ _ _ (by decide)];exact oZ _ _ _
   · refine ⟨240,by decide,Nat.eq_of_testBit_eq fun p => ?_⟩
     rw [g0 _ _ _ _ _ (by decide)];exact oY _ _ _
 | join _ _ x y =>
   obtain ⟨i,hi,rfl⟩ := x;obtain ⟨j,hj,rfl⟩ := y;have mem := List.contains_iff_mem.mp (Bool.and_eq_true_iff.mp (List.all_eq_true.mp (List.all_eq_true.mp n4 i hi) j hj)).1
   refine ⟨i ||| j,mem,Nat.eq_of_testBit_eq fun p => ?_⟩
   simp only [Nat.testBit_or,g0 _ _ _ _ _ (iR mem),g0 _ _ _ _ _ (iR hi),g0 _ _ _ _ _ (iR hj)]
 | meet _ _ x y =>
   obtain ⟨i,hi,rfl⟩ := x;obtain ⟨j,hj,rfl⟩ := y;have mem := List.contains_iff_mem.mp (Bool.and_eq_true_iff.mp (List.all_eq_true.mp (List.all_eq_true.mp n4 i hi) j hj)).2
   refine ⟨i &&& j,mem,Nat.eq_of_testBit_eq fun p => ?_⟩
   simp only [Nat.testBit_and,g0 _ _ _ _ _ (iR mem),g0 _ _ _ _ _ (iR hi),g0 _ _ _ _ _ (iR hj)]
def i8 : List Nat -> List Nat
 | a :: b :: c :: _ => (triMasks.map (fun k => jU k a b c)).eraseDups
 | xs => small xs
theorem o4 {ws : List Nat} (len : ws.length <= 3) {w : Nat} (h : Closure ws w) : w ∈ i8 ws := by
 rcases ws with _ | ⟨a,_ | ⟨b,_ | ⟨c,s⟩⟩⟩
 · exact m8 (by decide) h
 · exact m8 (by simp) h
 · exact m8 (by simp) h
 · have empty : s = [] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at len;omega)
   subst s;obtain ⟨k,hk,eq⟩ := oT h
   simpa [i8] using (List.mem_map.mpr ⟨k,hk,eq⟩ : w ∈ triMasks.map (fun k => jU k a b c))
def common (p neg : Nat) : List Nat -> Nat
 | [] => neg
 | w :: ws => if w.testBit p then w &&& common p neg ws else common p neg ws
theorem nT {p n neg : Nat} {ws : List Nat} (h : (common p neg ws).testBit n = true) :
   neg.testBit n = true /\ ∀ w ∈ ws,w.testBit p = true -> w.testBit n = true := by
 induction ws with
 | nil => exact ⟨h,by simp⟩
 | cons w ws ih =>
   cases v : w.testBit p
   · simp [common,v] at h
     obtain ⟨hn,hw⟩ := ih h;exact ⟨hn,by simpa [v] using hw⟩
   · simp [common,v] at h
     obtain ⟨hn,hw⟩ := ih h.2;exact ⟨hn,by simpa [v,h.1] using hw⟩
def lC (positives : List Nat) (neg : Nat) (ws : List Nat) : Bool :=
 positives.any fun p => common p neg ws != 0
theorem n1 {ps : List Nat} {neg t : Nat} (pos : ∀ p ∈ ps,t.testBit p = true)
 (off : ∀ n,neg.testBit n = true -> t.testBit n = false) {ws : List Nat}
   (yes : lC ps neg ws = true) : ¬ Closure ws t := by
 intro final
 obtain ⟨p,hp,h⟩ := List.any_eq_true.mp yes
 have ne : common p neg ws ≠ 0 := by simpa using h
 obtain ⟨n,hn⟩ : ∃ n,(common p neg ws).testBit n = true := by
   by_contra! no
   exact ne (Nat.eq_of_testBit_eq fun i => by simpa using no i)
 obtain ⟨negative,all⟩ := nT hn
 exact Bool.false_ne_true ((off n negative).symm.trans (final.monoAt all (pos p hp)))
def hU : List Pair -> List (List Nat)
 | [] => [[]]
 | (a,b)::more => (hU more).flatMap fun ws =>
     let opts := i8 ws
     let made := opts.flatMap fun u => opts.map fun v => (a ||| u) &&& (b ||| v)
     made.eraseDups.map (· :: ws)
theorem oX {rs : List Pair} {ws : List Nat} (g : Generated rs ws) (len : rs.length <= 4) :
   ws ∈ hU rs := by
 induction g with
 | nil => simp [hU]
 | @gate old s a b u v prev lu rv ih =>
   have sl : s.length <= 3 := by rw [prev.length_eq];simp only [List.length_cons] at len;omega
   refine List.mem_flatMap.mpr ⟨s,ih (by simp only [List.length_cons] at len;omega),?_⟩
   apply List.mem_map.mpr
   refine ⟨(a ||| u) &&& (b ||| v),?_,rfl⟩
   simpa using (List.mem_flatMap.mpr ⟨u,o4 sl lu,List.mem_map.mpr ⟨v,o4 sl rv,rfl⟩⟩ :
     (a ||| u) &&& (b ||| v) ∈ (i8 s).flatMap (fun x => (i8 s).map (fun y => (a ||| x) &&& (b ||| y))))
def exactFour (t width : Nat) (rev : List Pair) : Bool :=
 let all := 2 ^ width - 1
 let neg := all &&& (all ^^^ t)
 let ps := (List.range width).filter fun p => t.testBit p
 decide (rev.length <= 4) && (hU rev).all (lC ps neg)
theorem exactFour_sound {t width : Nat} {rev : List Pair}
   (yes : exactFour t width rev = true) {ws : List Nat} (generated : Generated rev ws) : ¬ Closure ws t := by
 have both := Bool.and_eq_true_iff.mp yes
 apply n1 (t := t) (fun p hp => (List.mem_filter.mp hp).2) _
   (List.all_eq_true.mp both.2 _ (oX generated (of_decide_eq_true both.1)))
 intro n h
 generalize hm : 2 ^ width - 1 = m at h
 simp only [Nat.testBit_and,Nat.testBit_xor] at h
 revert h
 cases m.testBit n <;> cases t.testBit n <;> decide
end ProducerOrder
open Group4.Fanout Group4.CutCheck Group4.Finite
open Target ProducerOrder
namespace ProducerOrder
def starts (p : Nat) (a : Pair) := a.1.testBit p && a.2.testBit p
def distinguishes (p n : Nat) (a : Pair) :=
 (a.1.testBit p && !a.1.testBit n) || (a.2.testBit p && !a.2.testBit n)
theorem oU {rs : List Pair} (p n : Nat) (off : ∀ a ∈ rs,starts p a = false) :
   (iV p n rs).1 = false := by
 induction rs with
 | nil => rfl
 | cons a rs ih =>
   rw [iV];have h := off a (by simp)
   exact Bool.or_eq_false_iff.mpr ⟨ih (fun b hb => off b (by simp [hb])),h⟩
private theorem keeps {rs : List Pair} (p n : Nat) (off : ∀ a ∈ rs,distinguishes p n a = false) :
   (iV p n rs).2 = true := by
 induction rs with
 | nil => rfl
 | cons a rs ih =>
   rw [iV];have h := off a (by simp)
   have old := ih (fun b hb => off b (by simp [hb]))
   simp only [distinguishes,Bool.or_eq_false_iff,Bool.and_eq_false_imp,Bool.not_eq_false'] at h
   have sideA : (!a.1.testBit p || a.1.testBit n) = true := by
     cases e : a.1.testBit p <;> simp [e,h.1]
   have sideB : (!a.2.testBit p || a.2.testBit n) = true := by
     cases e : a.2.testBit p <;> simp [e,h.2]
   simp [sideA,sideB,old]
def potential (rs : List Pair) : Bool :=
 (List.range 30).all fun p => !table.testBit p || (rs.any (starts p) &&
   (List.range 30).all fun n => table.testBit n || rs.any (distinguishes p n))
theorem potentialOfRealization {N : Nat} {D : OrderedCircuit N} {S : D.Sparse}
 (K : Realization S) {fam : List Pair} (perm : (ProducerWire.chronological K).Perm fam) :
   potential fam = true := by
 let ws := (ProducerWire.reverseWires K).map (ProducerWire.reading K)
 have generated := ProducerWire.generated K
 have final : Closure ws table := ProducerWire.final_in_closure K
 have physical (a : Pair) (h : a ∈ (ProducerWire.chronological K).reverse) : a ∈ fam :=
   perm.mem_iff.mp (List.mem_reverse.mp h)
 apply List.all_eq_true.mpr
 intro p _
 by_cases yes : table.testBit p = true
 · simp only [yes,Bool.not_true,Bool.false_or,Bool.and_eq_true]
   constructor
   · by_contra! no
     have allOff (a : Pair) (ha : a ∈ (ProducerWire.chronological K).reverse) : starts p a = false := by
       apply Bool.eq_false_iff.mpr;intro on;exact no (List.any_eq_true.mpr ⟨a,physical a ha,on⟩)
     have zero := (kF generated p 0).1 (oU p 0 allOff);exact Bool.false_ne_true ((final.zeroAt zero).symm.trans yes)
   · apply List.all_eq_true.mpr
     intro n _
     by_cases nz : table.testBit n = true
     · simp [nz]
     · simp only [Bool.eq_false_iff.mpr nz,Bool.false_or]
       by_contra! no
       have allOff (a : Pair) (ha : a ∈ (ProducerWire.chronological K).reverse) :
           distinguishes p n a = false := by
         apply Bool.eq_false_iff.mpr;intro on;exact no (List.any_eq_true.mpr ⟨a,physical a ha,on⟩)
       exact nz (final.monoAt ((kF generated p n).2 (keeps p n allOff)) yes)
 · simp [Bool.eq_false_iff.mpr yes]
end ProducerOrder
namespace Target.Producer
open Group4 Group4.Finite Group4.CutCheck Group4.Fanout Target
def lM (m : Matching) (qs : List Cut) : Bool :=
 qs.all fun c => (List.range (classes m).length).any fun v => Group4.CutCheck.touches v c
set_option maxHeartbeats 1000000 in
theorem h7 {N : Nat} {D : OrderedCircuit N} {S : D.Sparse}
 (K : Realization S) (bound : S.excess <= 6) :
 g6 (f2 K bound)
 (kJ (classes K.matching).length (eG K.matching true)
       (eG K.matching false) K.numbered.unbranchMask) := by
 let rep := K.numbered.classWire
 let neighbor (v : K.Class) := lB K bound v
 let G := eG K.matching true
 let Z := eG K.matching false
 have on (a b : K.Class) (h : f6 G a.val b.val = true) : S.Adj (rep a) (rep b) :=
   (K.numbered.graph_bit a b).mp (K.forced_arc_correct (label := true) (v := a) (w := b) h)
 have off (a b : K.Class) (h : f6 Z a.val b.val = true) : ¬ S.Adj (rep a) (rep b) := by
   intro e;have y := (K.numbered.graph_bit a b).mpr e;rw [K.forced_arc_correct (label := false) (v := a) (w := b) h] at y
   contradiction
 have weak := kI S rep K.numbered.classWire_raw K.numbered.classWire_end_injective
   neighbor G Z K.numbered.unbranchMask 6 on off K.numbered.unbranch_mask_bit bound
 intro c mem
 obtain ⟨bare,code,p⟩ := weak c mem
 exact ⟨bare,code,⟨p.left,p.right,p.forbidsLeft,p.forbidsRight⟩⟩
def orderEntries : List (List ProducerOrder.Pair × List Nat) := [([(4095,221565773),(50327743,1071877688),(217891596,1061942418)],[1296])]
def familyListed (fam : List ProducerOrder.Pair) : Bool :=
 orderEntries.any fun entry => entry.1 == fam
def orderChecked (e : List ProducerOrder.Pair × List Nat) : Bool :=
 e.1.permutations'.all fun order => ProducerOrder.exactFour table 30 order.reverse
theorem listedImpossible {N : Nat} {D : OrderedCircuit N} {S : D.Sparse}
 (K : Realization S) {fam : List ProducerOrder.Pair}
 (perm : (ProducerWire.chronological K).Perm fam) (hit : familyListed fam = true)
   (j7 : orderEntries.all orderChecked = true) : False := by
 obtain ⟨e,he,eq⟩ := List.any_eq_true.mp hit
 have same : e.1 = fam := beq_iff_eq.mp eq
 have present : ProducerWire.chronological K ∈ e.1.permutations' :=
   List.mem_permutations'.mpr (by simpa only [same] using perm)
 have ok := List.all_eq_true.mp (List.all_eq_true.mp j7 e he) _ present
 exact ProducerOrder.exactFour_sound ok (ProducerWire.generated K) (ProducerWire.final_in_closure K)
set_option maxHeartbeats 0 in
theorem allOrdersChecked : orderEntries.all orderChecked = true := by decide +kernel
end Target.Producer
namespace EntryBudget
abbrev w3 := Nat × Nat
abbrev vV := Nat × Nat
def q4 (offers : List vV) (foot : Nat) : List Nat :=
 match offers with
 | [] => [0]
 | (i,v)::rest =>
   let old := q4 rest foot
   if foot.testBit i then old ++ old.map (· ||| v) else old
end EntryBudget
namespace EntryBudget
theorem yK (entries : List vV) (f : Nat) : 0 ∈ q4 entries f := by
 induction entries with
 | nil => simp [q4]
 | cons e es ih =>
   rcases e with ⟨i,v⟩
   simp only [q4]
   split
   · exact List.mem_append_left _ ih
   · exact ih
theorem wN (e : vV) {es : List vV} {f w : Nat}
   (h : w ∈ q4 es f) : w ∈ q4 (e::es) f := by
 rcases e with ⟨i,v⟩
 simp only [q4]
 split
 · exact List.mem_append_left _ h
 · exact h
theorem v5 {es : List vV} {i v f w : Nat} (hf : f.testBit i = true)
   (h : w ∈ q4 es f) : w ||| v ∈ q4 ((i,v)::es) f := by
 simp only [q4,hf,ite_true,List.mem_append,List.mem_map]
 exact Or.inr ⟨w,h,rfl⟩
theorem yL (es : List vV) {f g x y : Nat} (hx : x ∈ q4 es f)
   (hy : y ∈ q4 es g) : x ||| y ∈ q4 es (f ||| g) := by
 induction es generalizing x y with
 | nil => simp_all [q4]
 | cons e es ih =>
   rcases e with ⟨i,v⟩
   have decomp {s w : Nat} (h : w ∈ q4 ((i,v)::es) s) :
       w ∈ q4 es s \/ ∃ q ∈ q4 es s,s.testBit i = true /\ w = q ||| v := by
     simp only [q4] at h
     split at h
     · rename_i b
       rcases List.mem_append.mp h with keep | add
       · exact Or.inl keep
       · obtain ⟨q,m,rfl⟩ := List.mem_map.mp add
         exact Or.inr ⟨q,m,b,rfl⟩
     · exact Or.inl h
   rcases decomp hx with keep | ⟨u,mu,hu,rfl⟩
   · rcases decomp hy with keepY | ⟨w,mw,hw,rfl⟩
     · exact wN _ (ih keep keepY)
     · rw [<- Nat.or_assoc]
       exact v5 (by simp [Nat.testBit_or,hw]) (ih keep mw)
   · rcases decomp hy with keepY | ⟨w,mw,hw,rfl⟩
     · have e : (u ||| v) ||| y = (u ||| y) ||| v := by ac_rfl
       rw [e];exact v5 (by simp [Nat.testBit_or,hu]) (ih mu keepY)
     · have e : (u ||| v) ||| (w ||| v) = (u ||| w) ||| (v ||| v) := by ac_rfl
       rw [e,Nat.or_self];exact v5 (by simp [Nat.testBit_or,hu]) (ih mu mw)
end EntryBudget
namespace EntryBudget
theorem zY {os : List vV} {i v f : Nat} (mem : (i,v) ∈ os)
   (hf : f.testBit i = true) : v ∈ q4 os f := by
 induction os with
 | nil => simp at mem
 | cons e rest ih =>
   rcases List.mem_cons.mp mem with eq | old
   · subst e
     simpa using v5 (es:=rest) (v:=v) hf (yK rest f)
   · exact wN _ (ih old)
theorem yZ {os : List vV} {i v f w : Nat} (mem : (i,v) ∈ os)
   (hf : f.testBit i = true) (hw : w ∈ q4 os f) : w ||| v ∈ q4 os f := by
 simpa using yL os hw (zY mem hf)
end EntryBudget
namespace EntryBudget
def q2 (project : Nat -> Nat) (offers : List vV) (f : Nat) : List Nat :=
 ((q4 offers f).map (fun x => project f ||| x)).dedup
def pool (project : Nat -> Nat) (rows : List w3) (offers : List vV) (built : List Nat) : List Nat :=
 (0 :: built ++ rows.flatMap (fun (a,b) =>
  (q2 project offers a).flatMap fun x => (q2 project offers b).map fun y => x &&& y)).dedup
theorem yO (p rows os bs) : 0 ∈ pool p rows os bs := by simp [pool]
theorem yV {p rows os bs v} (h : v ∈ bs) : v ∈ pool p rows os bs := by
 simp [pool,h]
theorem wD {p rows os bs a b x y} (h : (a,b) ∈ rows)
   (ha : x ∈ q2 p os a) (hb : y ∈ q2 p os b) : x &&& y ∈ pool p rows os bs := by
 apply List.mem_dedup.mpr
 apply List.mem_cons_of_mem
 apply List.mem_append_right
 exact List.mem_flatMap.mpr ⟨(a,b),h,List.mem_flatMap.mpr ⟨x,ha,List.mem_map.mpr ⟨y,hb,rfl⟩⟩⟩
end EntryBudget
namespace EntryBudget
structure State where
 offers : List vV
 built : List Nat
def q5 (p : Nat -> Nat) (rows : List w3) (s : State) (foot word : Nat) : Prop :=
 if foot = 0 then word ∈ pool p rows s.offers s.built else word ∈ q2 p s.offers foot
inductive Step (p : Nat -> Nat) (n : Nat) (rows : List w3) : State -> State -> Prop where
 | combine {s x y} (op : Bool) : x ∈ pool p rows s.offers s.built →
   y ∈ pool p rows s.offers s.built →
   (if op then x ||| y else x &&& y) ∉ pool p rows s.offers s.built →
   Step p n rows s ⟨s.offers,(if op then x ||| y else x &&& y)::s.built⟩
 | inject {s i v} : v ∈ pool p rows s.offers s.built -> v ≠ 0 -> i < n →
   (i,v) ∉ s.offers -> Step p n rows s ⟨(i,v)::s.offers,s.built⟩
inductive Path (p : Nat -> Nat) (n : Nat) (rows : List w3) : State -> Nat -> Prop where
 | start : Path p n rows ⟨[],[]⟩ 0
 | advance {a b cost} : Path p n rows a cost -> Step p n rows a b →
   Path p n rows b (cost+1)
theorem wS {p es f x} (e : vV) (h : x ∈ q2 p es f) :
   x ∈ q2 p (e::es) f := by
 obtain ⟨q,m,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp h)
 exact List.mem_dedup.mpr (List.mem_map.mpr ⟨q,wN _ m,rfl⟩)
theorem zF {p rows} {o1 o2 : List vV} {b1 b2 : List Nat} {v : Nat}
 (bs : ∀ x ∈ b1,x ∈ b2)
 (os : ∀ f x,x ∈ q2 p o1 f -> x ∈ q2 p o2 f)
   (h : v ∈ pool p rows o1 b1) : v ∈ pool p rows o2 b2 := by
 rcases List.mem_cons.mp (List.mem_dedup.mp h) with rfl | h
 · exact yO _ _ _ _
 rcases List.mem_append.mp h with old | h
 · exact yV (bs _ old)
 obtain ⟨⟨a,b⟩,m,h⟩ := List.mem_flatMap.mp h
 obtain ⟨x,mx,h⟩ := List.mem_flatMap.mp h
 obtain ⟨y,my,rfl⟩ := List.mem_map.mp h
 exact wD m (os _ _ mx) (os _ _ my)
theorem Step.keeps {p n rows s s' f v} (h : Step p n rows s s') :
   q5 p rows s f v -> q5 p rows s' f v := by
 cases h with
 | combine op hx hy fresh =>
   by_cases z : f = 0 <;> simp only [q5,z,ite_true,ite_false]
   · exact zF (fun _ m => List.mem_cons_of_mem _ m) (fun _ _ m => m)
   · exact id
 | inject hv hn hi fresh =>
   by_cases z : f = 0 <;> simp only [q5,z,ite_true,ite_false]
   · exact zF (fun _ m => m) (fun _ _ m => wS _ m)
   · exact wS _
end EntryBudget
namespace EntryBudget
def Update (p : Nat -> Nat) (n : Nat) (rows : List w3) (s s' : State) (charge : Prop) : Prop :=
 s' = s \/ charge /\ Step p n rows s s'
theorem cA {p : Nat -> Nat} {s : State} {a b x y}
   (morph : p (a ||| b) = p a ||| p b)
   (hx : x ∈ q2 p s.offers a) (hy : y ∈ q2 p s.offers b) :
   x ||| y ∈ q2 p s.offers (a ||| b) := by
 obtain ⟨u,mu,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp hx)
 obtain ⟨v,mv,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp hy)
 apply List.mem_dedup.mpr
 refine List.mem_map.mpr ⟨u ||| v,yL _ mu mv,?_⟩
 rw [morph]
 ac_rfl
theorem aX {p n rows} {s : State} {x y : Nat} (op : Bool)
 (hx : x ∈ pool p rows s.offers s.built) (hy : y ∈ pool p rows s.offers s.built) :
   let z := if op then x ||| y else x &&& y
   ∃ s',Update p n rows s s' (x ≠ 0 /\ y ≠ 0) /\ z ∈ pool p rows s'.offers s'.built := by
 dsimp only
 by_cases keep : (if op then x ||| y else x &&& y) ∈ pool p rows s.offers s.built
 · exact ⟨s,Or.inl rfl,keep⟩
 have charge : x ≠ 0 /\ y ≠ 0 := by
   have zz := yO p rows s.offers s.built
   constructor
   · intro eq;subst x;cases op <;> simp_all
   · intro eq;subst y;cases op <;> simp_all
 exact ⟨_,Or.inr ⟨charge,.combine op hx hy keep⟩,yV (List.mem_cons_self ..)⟩
theorem aK {p n rows} {s : State} {f x y i : Nat}
 (ix : i < n) (hf : f.testBit i = true)
 (hx : x ∈ q2 p s.offers f) (hy : y ∈ pool p rows s.offers s.built) :
   ∃ s',Update p n rows s s' (y ≠ 0) /\ x ||| y ∈ q2 p s'.offers f := by
 by_cases z : y = 0
 · exact ⟨s,Or.inl rfl,by simpa [z] using hx⟩
 obtain ⟨q,mq,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp hx)
 by_cases old : (i,y) ∈ s.offers
 · refine ⟨s,Or.inl rfl,List.mem_dedup.mpr (List.mem_map.mpr ⟨q ||| y,yZ old hf mq,?_⟩)⟩
   exact (Nat.or_assoc ..).symm
 · refine ⟨_,Or.inr ⟨z,.inject hy z ix old⟩,List.mem_dedup.mpr (List.mem_map.mpr
     ⟨q ||| y,v5 hf mq,?_⟩)⟩
   exact (Nat.or_assoc ..).symm
end EntryBudget
namespace EntryBudget
open Finset
theorem c6 {N : Nat} (p : Nat -> Nat) (n : Nat) (rows : List w3)
 (foot word : Fin N -> Nat) (charged : Finset (Fin N))
 (advance : ∀ w (s : State),(∀ j < w,q5 p rows s (foot j) (word j)) →
 ∃ s',Update p n rows s s' (w ∈ charged) /\ q5 p rows s' (foot w) (word w)) :
 ∃ s k,Path p n rows s k /\ k ≤ charged.card ∧
     ∀ w,q5 p rows s (foot w) (word w) := by
 classical
 have through (t : Nat) (ht : t <= N) :
     ∃ (s : State) (spent : Finset (Fin N)),Path p n rows s spent.card /\ spent ⊆ charged ∧
       (∀ j ∈ spent,j.val < t) /\ ∀ w : Fin N,w.val < t -> q5 p rows s (foot w) (word w) := by
   induction t with
   | zero =>
     exact ⟨⟨[],[]⟩,∅,by simpa using (Path.start (p:=p) (n:=n) (rows:=rows)),
       empty_subset _,by simp,by simp⟩
   | succ t ih =>
     let w : Fin N := ⟨t,by omega⟩
     obtain ⟨s,spent,path,subset,before,prior⟩ := ih (by omega)
     obtain ⟨s',update,hw⟩ := advance w s (fun j lt => prior j lt)
     have extend (pres : ∀ j : Fin N,j.val < t -> q5 p rows s' (foot j) (word j)) :
         ∀ j : Fin N,j.val < t+1 -> q5 p rows s' (foot j) (word j) := by
       intro j lt
       by_cases e : j = w
       · simpa [e] using hw
       · apply pres j
         have ne : j.val ≠ t := fun eq => e (Fin.ext eq)
         omega
     rcases update with rfl | ⟨paid,step⟩
     · exact ⟨_,spent,path,subset,fun j hj => (before j hj).trans (Nat.lt_succ_self _),extend prior⟩
     · have newWire : w ∉ spent := fun hw => Nat.lt_irrefl t (before w hw)
       refine ⟨s',insert w spent,by rw [card_insert_of_notMem newWire];exact .advance path step,
         insert_subset paid subset,?_,extend (fun j hj => step.keeps (prior j hj))⟩
       intro j hj
       rcases mem_insert.mp hj with rfl | old
       · exact Nat.lt_succ_self _
       · exact (before j old).trans (Nat.lt_succ_self _)
 obtain ⟨s,spent,path,subset,_,done⟩ := through N le_rfl
 exact ⟨s,spent.card,path,card_le_card subset,fun w => done w w.isLt⟩
end EntryBudget
namespace EntryBudget
def q1 (cells : List Nat) (w : Nat) : Nat :=
 match cells with
 | [] => 0
 | b :: bs => (if w.testBit b then 1 else 0) + 2 * q1 bs w
theorem yR (cells : List Nat) : q1 cells 0 = 0 := by
 induction cells with
 | nil => rfl
 | cons b bs ih => simp [q1,ih]
theorem qH (x y i : Nat) (hx : x <= 1) :
   (x + 2 * y).testBit i = match i with | 0 => decide (x = 1) | k + 1 => y.testBit k := by
 cases i with
 | zero =>
   have hmod : (x + 2 * y) % 2 = x := by omega
   rw [Nat.testBit_zero,hmod]
 | succ k =>
   rw [Nat.testBit_succ]
   have hdiv : (x + 2 * y) / 2 = y := by omega
   rw [hdiv]
theorem zM (cells : List Nat) (a b : Nat) :
   q1 cells (a ||| b) = q1 cells a ||| q1 cells b := by
 induction cells with
 | nil => simp [q1]
 | cons c cs ih =>
   apply Nat.eq_of_testBit_eq;intro i;simp only [q1,Nat.testBit_or,ih]
   rw [qH _ _ _ (by split <;> omega),
       qH _ _ _ (by split <;> omega),
       qH _ _ _ (by split <;> omega)]
   cases i with
   | zero => cases a.testBit c <;> cases b.testBit c <;> rfl
   | succ k => simp [Nat.testBit_or]
theorem z4 (cells : List Nat) (a b : Nat) :
   q1 cells (a &&& b) = q1 cells a &&& q1 cells b := by
 induction cells with
 | nil => simp [q1]
 | cons c cs ih =>
   apply Nat.eq_of_testBit_eq;intro i;simp only [q1,Nat.testBit_and,ih]
   rw [qH _ _ _ (by split <;> omega),
       qH _ _ _ (by split <;> omega),
       qH _ _ _ (by split <;> omega)]
   cases i with
   | zero => cases a.testBit c <;> cases b.testBit c <;> rfl
   | succ k => simp [Nat.testBit_and]
theorem qW (a z : Nat) : (1 <<< a).testBit z = decide (a = z) := by
 rw [Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow]
theorem v1 {k x i : Nat} (hx : x < 2 ^ k) (hi : k <= i) :
   x.testBit i = false := by
 exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) hi))
def qE (rows : List w3) : List Nat :=
 (rows.flatMap fun r => [r.1,r.2]).dedup
theorem vO {rows : List w3} {a b : Nat} (h : (a,b) ∈ rows) :
 a ∈ qE rows :=
 List.mem_dedup.mpr (List.mem_flatMap.mpr ⟨(a,b),h,by simp⟩)
theorem vH {rows : List w3} {a b : Nat} (h : (a,b) ∈ rows) :
 b ∈ qE rows :=
 List.mem_dedup.mpr (List.mem_flatMap.mpr ⟨(a,b),h,by simp⟩)
def wT (xs : List Nat) (acc : Nat) : Nat :=
 xs.foldl (fun m x => m ||| (1 <<< x)) acc
theorem z0 {xs : List Nat} {acc z : Nat} :
   (wT xs acc).testBit z = true ↔ z ∈ xs \/ acc.testBit z = true := by
 induction xs generalizing acc with
 | nil => simp [wT]
 | cons h t ih =>
   simp only [wT,List.foldl_cons]
   rw [show t.foldl (fun m x => m ||| (1 <<< x)) (acc ||| (1 <<< h)) = wT t (acc ||| (1 <<< h)) from rfl]
   rw [ih,Nat.testBit_or,Bool.or_eq_true,qW,decide_eq_true_eq]
   constructor
   · rintro (ht | (ha | rfl))
     · exact Or.inl (List.mem_cons_of_mem _ ht)
     · exact Or.inr ha
     · exact Or.inl (List.mem_cons_self ..)
   · rintro (hm | ha)
     · rcases List.mem_cons.mp hm with rfl | ht
       · exact Or.inr (Or.inr rfl)
       · exact Or.inl ht
     · exact Or.inr (Or.inl ha)
def wZ (xs : List Nat) : Nat := wT xs 0
theorem testBit_toMask {xs : List Nat} {z : Nat} :
   (wZ xs).testBit z = true ↔ z ∈ xs := by
 simp [wZ,z0]
abbrev BState := Nat × List Nat
def vK (p : Nat -> Nat) (rows : List w3) (s : State) : BState :=
 (wZ (pool p rows s.offers s.built),
  (qE rows).map fun f => wZ (q2 p s.offers f))
def qC : List Nat -> List Nat -> Nat -> Nat
 | f :: fs,w :: ws,k => if f == k then w else qC fs ws k
 | _,_,_ => 0
theorem vP (fs : List Nat) (g : Nat -> Nat) {k : Nat} (hk : k ∈ fs) :
   qC fs (fs.map g) k = g k := by
 induction fs with
 | nil => simp at hk
 | cons f rest ih =>
   simp only [List.map_cons,qC]
   by_cases e : f = k
   · subst e;simp
   · simp only [beq_eq_false_iff_ne.mpr e,Bool.false_eq_true,ite_false]
     rcases List.mem_cons.mp hk with rfl | hk'
     · exact absurd rfl e
     · exact ih hk'
def wX (a : BState) (v : Nat) : BState :=
 (a.1 ||| (1 <<< v),a.2)
def q6 (width m : Nat) : List Nat :=
 (List.range width).filter m.testBit
theorem mem_activeBits {width m x : Nat} :
   x ∈ q6 width m ↔ x < width /\ m.testBit x = true := by
 simp [q6]
def vN (xs : List Nat) (v acc : Nat) : Nat :=
 xs.foldl (fun a x => a ||| (1 <<< (x ||| v))) acc
theorem yH {xs : List Nat} {v acc z : Nat} :
 (vN xs v acc).testBit z = true ↔
     (∃ x ∈ xs,x ||| v = z) \/ acc.testBit z = true := by
 induction xs generalizing acc with
 | nil => simp [vN]
 | cons h t ih =>
   simp only [vN,List.foldl_cons]
   rw [show t.foldl (fun a x => a ||| (1 <<< (x ||| v))) (acc ||| (1 <<< (h ||| v))) =
     vN t v (acc ||| (1 <<< (h ||| v))) from rfl]
   rw [ih,Nat.testBit_or,Bool.or_eq_true,qW,decide_eq_true_eq]
   constructor
   · rintro (⟨x,hx,rfl⟩ | (hz | heq))
     · exact Or.inl ⟨x,List.mem_cons_of_mem _ hx,rfl⟩
     · exact Or.inr hz
     · exact Or.inl ⟨h,List.mem_cons_self ..,heq⟩
   · rintro (⟨x,hx,rfl⟩ | hz)
     · rcases List.mem_cons.mp hx with rfl | hx'
       · exact Or.inr (Or.inr rfl)
       · exact Or.inl ⟨x,hx',rfl⟩
     · exact Or.inr (Or.inl hz)
def wV (width m v : Nat) : Nat :=
 vN (q6 width m) v m
def qO (ys : List Nat) (x acc : Nat) : Nat :=
 ys.foldl (fun a y => a ||| (1 <<< (x &&& y))) acc
theorem yB {ys : List Nat} {x acc z : Nat} :
 (qO ys x acc).testBit z = true ↔
     (∃ y ∈ ys,x &&& y = z) \/ acc.testBit z = true := by
 induction ys generalizing acc with
 | nil => simp [qO]
 | cons h t ih =>
   simp only [qO,List.foldl_cons]
   rw [show t.foldl (fun a y => a ||| (1 <<< (x &&& y))) (acc ||| (1 <<< (x &&& h))) =
     qO t x (acc ||| (1 <<< (x &&& h))) from rfl]
   rw [ih,Nat.testBit_or,Bool.or_eq_true,qW,decide_eq_true_eq]
   constructor
   · rintro (⟨y,hy,rfl⟩ | (hz | heq))
     · exact Or.inl ⟨y,List.mem_cons_of_mem _ hy,rfl⟩
     · exact Or.inr hz
     · exact Or.inl ⟨h,List.mem_cons_self ..,heq⟩
   · rintro (⟨y,hy,rfl⟩ | hz)
     · rcases List.mem_cons.mp hy with rfl | hy'
       · exact Or.inr (Or.inr rfl)
       · exact Or.inl ⟨y,hy',rfl⟩
     · exact Or.inr (Or.inl hz)
def qR (xs ys : List Nat) (acc : Nat) : Nat :=
 xs.foldl (fun a x => qO ys x a) acc
theorem yA {xs ys : List Nat} {acc z : Nat} :
 (qR xs ys acc).testBit z = true ↔
     (∃ x ∈ xs,∃ y ∈ ys,x &&& y = z) \/ acc.testBit z = true := by
 induction xs generalizing acc with
 | nil => simp [qR]
 | cons h t ih =>
   simp only [qR,List.foldl_cons]
   rw [show t.foldl (fun a x => qO ys x a) (qO ys h acc) =
     qR t ys (qO ys h acc) from rfl]
   rw [ih,yB]
   constructor
   · rintro (⟨x,hx,hy⟩ | (⟨y,hy,rfl⟩ | hz))
     · exact Or.inl ⟨x,List.mem_cons_of_mem _ hx,hy⟩
     · exact Or.inl ⟨h,List.mem_cons_self ..,y,hy,rfl⟩
     · exact Or.inr hz
   · rintro (⟨x,hx,y,hy,rfl⟩ | hz)
     · rcases List.mem_cons.mp hx with rfl | hx'
       · exact Or.inr (Or.inl ⟨y,hy,rfl⟩)
       · exact Or.inl ⟨x,hx',y,hy,rfl⟩
     · exact Or.inr (Or.inr hz)
def w5 (width i : Nat) (sides : List Nat) (wides : List Nat) (rs : List w3) (acc : Nat) : Nat :=
 rs.foldl (fun a r =>
   if r.1.testBit i || r.2.testBit i then
     qR (q6 width (qC sides wides r.1))
                   (q6 width (qC sides wides r.2)) a
   else a) acc
theorem w7 {width i : Nat} {sides wides : List Nat} {rs : List w3} {acc z : Nat} :
 (w5 width i sides wides rs acc).testBit z = true ↔
 (∃ r ∈ rs,(r.1.testBit i = true \/ r.2.testBit i = true) ∧
 ∃ x < width,(qC sides wides r.1).testBit x = true ∧
 ∃ y < width,(qC sides wides r.2).testBit y = true /\ x &&& y = z) ∨
     acc.testBit z = true := by
 induction rs generalizing acc with
 | nil => simp [w5]
 | cons h t ih =>
   simp only [w5,List.foldl_cons]
   let nxt := if h.1.testBit i || h.2.testBit i then
     qR (q6 width (qC sides wides h.1))
                   (q6 width (qC sides wides h.2)) acc else acc
   rw [show t.foldl (fun a r =>
       if r.1.testBit i || r.2.testBit i then
         qR (q6 width (qC sides wides r.1))
                       (q6 width (qC sides wides r.2)) a
       else a) nxt = w5 width i sides wides t nxt from rfl]
   rw [ih]
   by_cases htch : (h.1.testBit i || h.2.testBit i) = true
   · have hnxt : nxt.testBit z = true ↔
         (∃ x < width,(qC sides wides h.1).testBit x = true ∧
          ∃ y < width,(qC sides wides h.2).testBit y = true /\ x &&& y = z) ∨
         acc.testBit z = true := by
       simp only [nxt,htch,ite_true,yA,mem_activeBits]
       constructor
       · rintro (⟨x,⟨hx,hmx⟩,y,⟨hy,hmy⟩,rfl⟩ | hz)
         · exact Or.inl ⟨x,hx,hmx,y,hy,hmy,rfl⟩
         · exact Or.inr hz
       · rintro (⟨x,hx,hmx,y,hy,hmy,rfl⟩ | hz)
         · exact Or.inl ⟨x,⟨hx,hmx⟩,y,⟨hy,hmy⟩,rfl⟩
         · exact Or.inr hz
     rw [hnxt];have htch' : h.1.testBit i = true \/ h.2.testBit i = true := Bool.or_eq_true_iff.mp htch;simp only [List.mem_cons]
     constructor
     · rintro (⟨r,hr,hrest⟩ | (⟨x,hx,hmx,y,hy,hmy,rfl⟩ | hz))
       · exact Or.inl ⟨r,Or.inr hr,hrest⟩
       · exact Or.inl ⟨h,Or.inl rfl,htch',x,hx,hmx,y,hy,hmy,rfl⟩
       · exact Or.inr hz
     · rintro (⟨r,rfl | hr,_,x,hx,hmx,y,hy,hmy,rfl⟩ | hz)
       · exact Or.inr (Or.inl ⟨x,hx,hmx,y,hy,hmy,rfl⟩)
       · exact Or.inl ⟨r,hr,‹_›,x,hx,hmx,y,hy,hmy,rfl⟩
       · exact Or.inr (Or.inr hz)
   · have hnxt : nxt = acc := by simp [nxt,htch]
     rw [hnxt];simp only [List.mem_cons]
     constructor
     · rintro (⟨r,hr,hrest⟩ | hz)
       · exact Or.inl ⟨r,Or.inr hr,hrest⟩
       · exact Or.inr hz
     · rintro (⟨r,rfl | hr,hbi,hrest⟩ | hz)
       · exact absurd (Bool.or_eq_true_iff.mpr hbi) htch
       · exact Or.inl ⟨r,hr,hbi,hrest⟩
       · exact Or.inr hz
def zA (width : Nat) (sides : List Nat) (rows : List w3) (a : BState) (i v : Nat) : BState :=
 let wides' := (sides.zip a.2).map fun fw =>
  if fw.1.testBit i then wV width fw.2 v else fw.2
 (w5 width i sides wides' rows a.1,wides')
theorem qZ {p : Nat -> Nat} {os : List vV} {i v f z : Nat} :
 z ∈ q2 p ((i,v) :: os) f ↔
     z ∈ q2 p os f \/ (f.testBit i = true /\ ∃ x ∈ q2 p os f,z = x ||| v) := by
 simp only [q2,List.mem_dedup,List.mem_map,q4]
 split
 · rename_i hbit
   constructor
   · rintro ⟨q,hq,rfl⟩
     rcases List.mem_append.mp hq with h1 | h2
     · exact Or.inl ⟨q,h1,rfl⟩
     · rcases List.mem_map.mp h2 with ⟨q',hq',rfl⟩
       exact Or.inr ⟨hbit,p f ||| q',⟨q',hq',rfl⟩,(Nat.or_assoc ..).symm⟩
   · rintro (⟨q,hq,rfl⟩ | ⟨_,x,⟨q,hq,rfl⟩,rfl⟩)
     · exact ⟨q,List.mem_append_left _ hq,rfl⟩
     · exact ⟨q ||| v,List.mem_append_right _ (List.mem_map.mpr ⟨q,hq,rfl⟩),(Nat.or_assoc ..).symm⟩
 · rename_i hbit
   simp [hbit]
theorem zB {p : Nat -> Nat} {rows : List w3} {s : State} {v : Nat} :
   vK p rows ⟨s.offers,v :: s.built⟩ = wX (vK p rows s) v := by
 unfold vK wX
 congr 1
 apply Nat.eq_of_testBit_eq
 intro z
 apply Bool.eq_iff_iff.mpr
 rw [testBit_toMask,Nat.testBit_or,Bool.or_eq_true,testBit_toMask,qW,decide_eq_true_eq]
 simp only [pool,List.mem_dedup,List.mem_cons,List.mem_append,eq_comm]
 tauto
theorem aM {α β γ : Type} (xs : List α) (f : α -> β) (g : α × β -> γ) :
   (xs.zip (xs.map f)).map g = xs.map (fun x => g (x,f x)) := by
 induction xs with
 | nil => rfl
 | cons x rest ih => simp [ih]
theorem wK {k x y : Nat} (hx : x < 2 ^ k) (hy : y < 2 ^ k) : x ||| y < 2 ^ k := by
 apply Nat.lt_pow_two_of_testBit
 intro i hi
 rw [Nat.testBit_or,v1 hx hi,v1 hy hi]
 rfl
theorem y5 {k x y : Nat} (hx : x < 2 ^ k) : x &&& y < 2 ^ k :=
 Nat.lt_of_le_of_lt Nat.and_le_left hx
theorem zN {p : Nat -> Nat} {rows : List w3} {s : State} {i v width : Nat}
 (hbnd : ∀ f ∈ qE rows,∀ x ∈ q2 p s.offers f,x < width)
 (hbnd' : ∀ f ∈ qE rows,∀ x ∈ q2 p ((i,v) :: s.offers) f,x < width) :
   vK p rows ⟨(i,v) :: s.offers,s.built⟩ = zA width (qE rows) rows (vK p rows s) i v := by
 have hw : ∀ f ∈ qE rows,wZ (q2 p ((i,v) :: s.offers) f) =
     if f.testBit i then wV width (wZ (q2 p s.offers f)) v
     else wZ (q2 p s.offers f) := by
   intro f hf;apply Nat.eq_of_testBit_eq;intro z;apply Bool.eq_iff_iff.mpr;rw [testBit_toMask,qZ]
   split
   · rename_i hbit
     rw [wV,yH,testBit_toMask];simp only [mem_activeBits,testBit_toMask,hbit,true_and]
     constructor
     · rintro (h1 | ⟨x,hx,rfl⟩)
       · exact Or.inr h1
       · exact Or.inl ⟨x,⟨hbnd f hf x hx,hx⟩,rfl⟩
     · rintro (⟨x,⟨_,hx⟩,rfl⟩ | h1)
       · exact Or.inr ⟨x,hx,rfl⟩
       · exact Or.inl h1
   · rename_i hbit
     rw [testBit_toMask];simp [hbit]
 unfold vK zA
 dsimp only
 have h2 : (qE rows).map (fun f => wZ (q2 p ((i,v) :: s.offers) f)) =
     ((qE rows).zip ((qE rows).map fun f => wZ (q2 p s.offers f))).map fun fw =>
       if fw.1.testBit i then wV width fw.2 v else fw.2 := by
   rw [aM];exact List.map_congr_left hw
 refine Prod.ext ?_ h2
 rw [<- h2]
 apply Nat.eq_of_testBit_eq
 intro z
 apply Bool.eq_iff_iff.mpr
 rw [testBit_toMask,w7,testBit_toMask]
 constructor
 · intro hz
   simp only [pool,List.mem_dedup,List.mem_cons,List.mem_append,List.mem_flatMap,List.mem_map] at hz
   rcases hz with (rfl | hbuilt) | ⟨⟨a,b⟩,hmem,x,hx,y,hy,rfl⟩
   · exact Or.inr (yO _ _ _ _)
   · exact Or.inr (yV hbuilt)
   · by_cases htch : a.testBit i = true \/ b.testBit i = true
     · left
       refine ⟨(a,b),hmem,htch,x,hbnd' a (vO hmem) x hx,?_,
               y,hbnd' b (vH hmem) y hy,?_,rfl⟩
       · rw [vP _ _ (vO hmem),testBit_toMask];exact hx
       · rw [vP _ _ (vH hmem),testBit_toMask];exact hy
     · right
       have ha0 : a.testBit i = false := by cases h : a.testBit i <;> simp_all
       have hb0 : b.testBit i = false := by cases h : b.testBit i <;> simp_all
       have hx' : x ∈ q2 p s.offers a := by simpa [qZ,ha0] using hx
       have hy' : y ∈ q2 p s.offers b := by simpa [qZ,hb0] using hy
       exact wD hmem hx' hy'
 · intro hz
   rcases hz with ⟨⟨a,b⟩,hmem,_,x,_,hx,y,_,hy,rfl⟩ | hold
   · rw [vP _ _ (vO hmem),testBit_toMask] at hx
     rw [vP _ _ (vH hmem),testBit_toMask] at hy;exact wD hmem hx hy
   · exact zF (fun _ m => m) (fun _ _ m => wS _ m) hold
def bB (a : BState) : Nat :=
 (a.2.foldl (fun h x => h * 17 + x) a.1) % 31
def w0 (buckets : List (List BState)) (a : BState) : Bool :=
 (buckets.getD (bB a) []).contains a
theorem qK {buckets : List (List BState)} {a : BState}
   (h : w0 buckets a = true) : a ∈ buckets.flatten := by
 have hm : a ∈ buckets.getD (bB a) [] := List.contains_iff_mem.mp h
 by_cases hlt : bB a < buckets.length
 · rw [List.getD_eq_getElem _ _ hlt] at hm
   exact List.mem_flatten.mpr ⟨buckets[bB a],List.getElem_mem hlt,hm⟩
 · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hlt)] at hm
   simp at hm
def yM (width n : Nat) (sides : List Nat) (rows : List w3) (a : BState) (buckets : List (List BState)) : Bool :=
 let ws := q6 width a.1
 (ws.all fun x => ws.all fun y =>
   !(x < y) ||
   ((a.1.testBit (x ||| y) || w0 buckets (wX a (x ||| y))) &&
    (a.1.testBit (x &&& y) || w0 buckets (wX a (x &&& y))))) &&
 (ws.all fun v =>
   v == 0 ||
   (List.range n).all fun i =>
     let a' := zA width sides rows a i v
     a' == a || w0 buckets a')
def a6 (width t : Nat) (wl wr : Nat) : Bool :=
 (q6 width wl).any fun x => (x &&& t) == t &&
  (q6 width wr).any fun y => (x &&& y) == t
theorem aY {width t wl wr : Nat} :
 a6 width t wl wr = true ↔
     ∃ x < width,wl.testBit x = true /\ ∃ y < width,wr.testBit y = true /\ x &&& y = t := by
 unfold a6
 simp only [List.any_eq_true,Bool.and_eq_true,beq_iff_eq,mem_activeBits];constructor
 · rintro ⟨x,⟨hx,hl⟩,_,y,⟨hy,hr⟩,hxy⟩;exact ⟨x,hx,hl,y,hy,hr,hxy⟩
 · rintro ⟨x,hx,hl,y,hy,hr,hxy⟩
   refine ⟨x,⟨hx,hl⟩,?_,y,⟨hy,hr⟩,hxy⟩
   apply Nat.eq_of_testBit_eq;intro j;rw [<- hxy,Nat.testBit_and,Nat.testBit_and]
   cases x.testBit j <;> cases y.testBit j <;> rfl
def yI (width t : Nat) (sides : List Nat) (rows : List w3) (a : BState) (i v : Nat) : Bool :=
 if !rows.any (fun r => r.1.testBit i || r.2.testBit i) then false
 else
   let wides' := (sides.zip a.2).map fun fw =>
     if fw.1.testBit i then wV width fw.2 v else fw.2
   rows.any fun r => (r.1.testBit i || r.2.testBit i) &&
     a6 width t (qC sides wides' r.1) (qC sides wides' r.2)
theorem aB {width t : Nat} {sides : List Nat} {rows : List w3} {a : BState} {i v : Nat}
 (h0 : a.1.testBit t = false) :
   yI width t sides rows a i v = (zA width sides rows a i v).1.testBit t := by
 apply Bool.eq_iff_iff.mpr;rw [zA,w7];unfold yI;dsimp only
 by_cases hr : rows.any (fun r => r.1.testBit i || r.2.testBit i) = true
 · simp only [hr,Bool.not_true,Bool.false_eq_true,ite_false,List.any_eq_true,
     Bool.and_eq_true,Bool.or_eq_true,aY,h0,or_false]
 · have hrf : rows.any (fun r => r.1.testBit i || r.2.testBit i) = false := Bool.eq_false_iff.mpr hr
   simp only [hrf,Bool.not_false,ite_true,Bool.false_eq_true,h0,or_false,false_iff];rintro ⟨r,hrm,hbi,_⟩;exact hr (List.any_eq_true.mpr ⟨r,hrm,Bool.or_eq_true_iff.mpr hbi⟩)
def v4 (width n t : Nat) (sides : List Nat) (rows : List w3) (a : BState) : Bool :=
 let ws := q6 width a.1
 a.1.testBit t ||
 (ws.any fun x => ws.any fun y => x < y && ((x ||| y) == t || (x &&& y) == t)) ||
 (ws.any fun v => v != 0 && (List.range n).any fun i =>
   yI width t sides rows a i v)
theorem wE {k n : Nat} {p : Nat -> Nat} {rows : List w3}
 (hp : ∀ f,p f < 2 ^ k) :
 ∀ {s : State} {c : Nat},Path p n rows s c →
 (∀ x ∈ pool p rows s.offers s.built,x < 2 ^ k) ∧
     (∀ f,∀ x ∈ q2 p s.offers f,x < 2 ^ k) := by
 have add_lt : ∀ {os : List vV},(∀ e ∈ os,e.2 < 2 ^ k) →
     ∀ f q,q ∈ q4 os f -> q < 2 ^ k := by
   intro os
   induction os with
   | nil =>
     intro _ f q hq;simp only [q4,List.mem_singleton] at hq;subst hq;exact Nat.two_pow_pos k
   | cons e rest ih =>
     rcases e with ⟨i,v⟩
     intro hos f q hq;have hv : v < 2 ^ k := hos (i,v) (List.mem_cons_self ..)
     have hrest : ∀ e' ∈ rest,e'.2 < 2 ^ k := fun e' he' => hos e' (List.mem_cons_of_mem _ he')
     simp only [q4] at hq
     split at hq
     · rcases List.mem_append.mp hq with h1 | h2
       · exact ih hrest f q h1
       · rcases List.mem_map.mp h2 with ⟨q',hq',rfl⟩
         exact wK (ih hrest f q' hq') hv
     · exact ih hrest f q hq
 have wide_of_offers : ∀ {os : List vV},(∀ e ∈ os,e.2 < 2 ^ k) →
     ∀ f,∀ x ∈ q2 p os f,x < 2 ^ k := by
   intro os hos f x hx
   rcases List.mem_map.mp (List.mem_dedup.mp hx) with ⟨q,hq,rfl⟩
   exact wK (hp f) (add_lt hos f q hq)
 have pool_of : ∀ {os : List vV} {bs : List Nat},
     (∀ e ∈ os,e.2 < 2 ^ k) -> (∀ b ∈ bs,b < 2 ^ k) →
     ∀ x ∈ pool p rows os bs,x < 2 ^ k := by
   intro os bs hos hbs x hx;simp only [pool,List.mem_dedup,List.mem_cons,List.mem_append,List.mem_flatMap,List.mem_map] at hx
   rcases hx with (rfl | hb) | ⟨⟨a,b⟩,_,u,hu,_,_,rfl⟩
   · exact Nat.two_pow_pos k
   · exact hbs x hb
   · exact y5 (wide_of_offers hos a u hu)
 have inv : ∀ {s : State} {c : Nat},Path p n rows s c →
     (∀ e ∈ s.offers,e.2 < 2 ^ k) /\ (∀ b ∈ s.built,b < 2 ^ k) := by
   intro s c path
   induction path with
   | start => simp
   | @advance a b r prior step ih =>
     rcases ih with ⟨hos,hbs⟩
     cases step with
     | @combine x y op hx hy _ =>
       have hx' := pool_of hos hbs x hx;have hy' := pool_of hos hbs y hy
       refine ⟨hos,fun z hz => ?_⟩
       rcases List.mem_cons.mp hz with rfl | hz'
       · cases op
         · exact y5 hx'
         · exact wK hx' hy'
       · exact hbs z hz'
     | @inject i v hv _ _ _ =>
       have hv' := pool_of hos hbs v hv
       refine ⟨fun e he => ?_,hbs⟩
       rcases List.mem_cons.mp he with rfl | he'
       · exact hv'
       · exact hos e he'
 intro s c path
 obtain ⟨hos,hbs⟩ := inv path
 exact ⟨pool_of hos hbs,wide_of_offers hos⟩
theorem zP {k n : Nat} {p : Nat -> Nat} {rows : List w3}
 (hp : ∀ f,p f < 2 ^ k) {a b : State} {c : Nat} (pa : Path p n rows a c)
 (hst : Step p n rows a b) {buckets : List (List BState)}
 (ha : vK p rows a ∈ buckets.flatten)
 (hok : yM (2 ^ k) n (qE rows) rows (vK p rows a) buckets = true) :
   vK p rows b ∈ buckets.flatten := by
 have pb : Path p n rows b (c + 1) := .advance pa hst
 obtain ⟨hpa,hwa⟩ := wE hp pa
 obtain ⟨_,hwb⟩ := wE hp pb
 obtain ⟨hcomb,hinj⟩ := Bool.and_eq_true_iff.mp hok
 cases hst with
 | @combine x y op hx hy fresh =>
   rw [zB]
   by_cases heq : x = y
   · subst heq;cases op <;> simp_all
   have hxm : x ∈ q6 (2 ^ k) (vK p rows a).1 := mem_activeBits.mpr ⟨hpa x hx,testBit_toMask.mpr hx⟩;have hym : y ∈ q6 (2 ^ k) (vK p rows a).1 := mem_activeBits.mpr ⟨hpa y hy,testBit_toMask.mpr hy⟩
   have check (u w : Nat) (hum : u ∈ q6 (2 ^ k) (vK p rows a).1)
       (hwm : w ∈ q6 (2 ^ k) (vK p rows a).1) (hlt : u < w)
       (heqv : (if op then u ||| w else u &&& w) = (if op then x ||| y else x &&& y)) :
       wX (vK p rows a) (if op then x ||| y else x &&& y) ∈ buckets.flatten := by
     have h1 := List.all_eq_true.mp hcomb u hum;have h2 := List.all_eq_true.mp h1 w hwm;simp only [hlt,decide_true,Bool.not_true,Bool.false_or,Bool.and_eq_true] at h2
     have hnf : (vK p rows a).1.testBit (if op then x ||| y else x &&& y) = false := by
       cases hc : (vK p rows a).1.testBit (if op then x ||| y else x &&& y)
       · rfl
       · exact absurd (testBit_toMask.mp hc) fresh
     cases op
     · simp only [Bool.false_eq_true,ite_false] at heqv hnf ⊢
       rw [<- heqv] at hnf ⊢;exact qK (by simpa [hnf] using h2.2)
     · simp only [ite_true] at heqv hnf ⊢
       rw [<- heqv] at hnf ⊢;exact qK (by simpa [hnf] using h2.1)
   rcases Nat.lt_or_gt_of_ne heq with hlt | hgt
   · exact check x y hxm hym hlt rfl
   · exact check y x hym hxm hgt (by cases op <;> simp [Nat.or_comm,Nat.and_comm])
 | @inject i v hv hnz hi _ =>
   rw [zN (fun f _ => hwa f) (fun f _ => hwb f)]
   have hvm : v ∈ q6 (2 ^ k) (vK p rows a).1 := mem_activeBits.mpr ⟨hpa v hv,testBit_toMask.mpr hv⟩;have h1 := List.all_eq_true.mp hinj v hvm;have hne : (v == 0) = false := beq_eq_false_iff_ne.mpr hnz;simp only [hne,Bool.false_or] at h1;have h2 := List.all_eq_true.mp h1 i (List.mem_range.mpr hi)
   rcases Bool.or_eq_true_iff.mp h2 with hsame | hmem
   · rw [beq_iff_eq.mp hsame];exact ha
   · exact qK hmem
theorem z1 {k n t : Nat} {p : Nat -> Nat} {rows : List w3}
 (hp : ∀ f,p f < 2 ^ k) {a b : State} {c : Nat} (pa : Path p n rows a c)
 (hst : Step p n rows a b) (hit : t ∈ pool p rows b.offers b.built) :
   v4 (2 ^ k) n t (qE rows) rows (vK p rows a) = true := by
 have pb : Path p n rows b (c + 1) := .advance pa hst
 obtain ⟨hpa,hwa⟩ := wE hp pa
 obtain ⟨_,hwb⟩ := wE hp pb
 have ht : (vK p rows b).1.testBit t = true := testBit_toMask.mpr hit
 unfold v4
 dsimp only
 cases hst with
 | @combine x y op hx hy _ =>
   rw [zB] at ht;simp only [wX,Nat.testBit_or,Bool.or_eq_true,qW,decide_eq_true_eq] at ht
   rcases ht with hold | heqt
   · simp [hold]
   · subst heqt
     by_cases heq : x = y
     · subst heq
       have : (if op then x ||| x else x &&& x) = x := by cases op <;> simp
       rw [this];simp only [Bool.or_eq_true]
       left;left;exact testBit_toMask.mpr hx
     simp only [Bool.or_eq_true]
     left;right
     have hxm : x ∈ q6 (2 ^ k) (vK p rows a).1 := mem_activeBits.mpr ⟨hpa x hx,testBit_toMask.mpr hx⟩;have hym : y ∈ q6 (2 ^ k) (vK p rows a).1 := mem_activeBits.mpr ⟨hpa y hy,testBit_toMask.mpr hy⟩
     rcases Nat.lt_or_gt_of_ne heq with hlt | hgt
     · refine List.any_eq_true.mpr ⟨x,hxm,List.any_eq_true.mpr ⟨y,hym,?_⟩⟩
       cases op <;> simp [hlt]
     · refine List.any_eq_true.mpr ⟨y,hym,List.any_eq_true.mpr ⟨x,hxm,?_⟩⟩
       cases op <;> simp [hgt,Nat.or_comm,Nat.and_comm]
 | @inject i v hv hnz hi _ =>
   rw [zN (fun f _ => hwa f) (fun f _ => hwb f)] at ht
   by_cases h0 : (vK p rows a).1.testBit t = true
   · simp [h0]
   · simp only [Bool.or_eq_true];right
     have hvm : v ∈ q6 (2 ^ k) (vK p rows a).1 := mem_activeBits.mpr ⟨hpa v hv,testBit_toMask.mpr hv⟩
     refine List.any_eq_true.mpr ⟨v,hvm,Bool.and_eq_true_iff.mpr ⟨by simpa using hnz,?_⟩⟩
     exact List.any_eq_true.mpr ⟨i,List.mem_range.mpr hi,(aB (Bool.eq_false_iff.mpr h0)).trans ht⟩
theorem zK {k n t : Nat} {p : Nat -> Nat} {rows : List w3}
 (hp : ∀ f,p f < 2 ^ k) {B1 : List (List BState)}
 (ha0 : w0 B1 (vK p rows ⟨[],[]⟩) = true)
 (h0 : yM (2 ^ k) n (qE rows) rows (vK p rows ⟨[],[]⟩) B1 = true)
 (hno : B1.all (fun b => b.all fun a => !v4 (2 ^ k) n t (qE rows) rows a) = true)
 {s : State} {c : Nat} (path : Path p n rows s c) (hle : c <= 2)
   (hit : t ∈ pool p rows s.offers s.built) : False := by
 let a0 := vK p rows ⟨[],[]⟩
 have ma0 : a0 ∈ B1.flatten := qK ha0
 have noHit (a : BState) (ha : a ∈ B1.flatten) : v4 (2 ^ k) n t (qE rows) rows a = false := by
   rcases List.mem_flatten.mp ha with ⟨b,hb,hab⟩
   simpa using List.all_eq_true.mp (List.all_eq_true.mp hno b hb) a hab
 cases path with
 | start =>
   have hbad := noHit a0 ma0
   have hpos : v4 (2 ^ k) n t (qE rows) rows a0 = true := by
     simp [v4,a0,vK,testBit_toMask.mpr hit]
   rw [hpos] at hbad;exact Bool.false_ne_true hbad.symm
 | @advance u s r prior st =>
   have hr : r = 0 \/ r = 1 := by omega
   have hu : vK p rows u ∈ B1.flatten := by
     rcases hr with rfl | rfl
     · cases prior;exact ma0
     · cases prior with
       | advance p0 st0 =>
         cases p0
         exact zP hp .start st0 ma0 h0
   have hpos := z1 hp prior st hit;have hbad := noHit _ hu;rw [hpos] at hbad;exact Bool.false_ne_true hbad.symm
theorem yU {p q : Nat -> Nat} {rows : List w3}
 (same : ∀ r ∈ rows,p r.1 = q r.1 /\ p r.2 = q r.2) (os : List vV) (bs : List Nat) :
   pool p rows os bs = pool q rows os bs := by
 unfold pool
 apply congrArg (fun xs : List Nat => (0 :: bs ++ xs).dedup)
 apply List.flatMap_congr
 rintro ⟨a,b⟩ m
 obtain ⟨hl,hr⟩ := same (a,b) m
 simp only [q2,hl,hr]
theorem bO {p q : Nat -> Nat} {n : Nat} {rows : List w3}
 (same : ∀ r ∈ rows,p r.1 = q r.1 /\ p r.2 = q r.2) {s : State} {c : Nat}
   (h : Path p n rows s c) : Path q n rows s c := by
 induction h with
 | start => exact .start
 | @advance a b r prior step ih =>
   apply Path.advance ih
   cases step with
   | @combine x y op hx hy fresh =>
     rw [yU same] at hx hy fresh;exact .combine op hx hy fresh
   | @inject i v hv hnz hi fresh =>
     rw [yU same] at hv;exact .inject hv hnz hi fresh
end EntryBudget
namespace EntryBudget
inductive WireRule {N : Nat} (p : Nat -> Nat) (rows : List w3) (f v : Fin N -> Nat)
   (paid : Finset (Fin N)) (w : Fin N) : Prop where
 | input : v w = p (f w) -> WireRule p rows f v paid w
 | join {a b} : a < w -> b < w -> f w = f a ||| f b -> v w = v a ||| v b →
   ((f a ≠ 0 \/ v a ≠ 0) -> (f b ≠ 0 \/ v b ≠ 0) -> (f a = 0 \/ f b = 0) -> w ∈ paid) →
   WireRule p rows f v paid w
 | dark {a b} : a < w -> b < w -> f a = 0 -> f b = 0 -> f w = 0 -> v w = v a &&& v b →
   (v a ≠ 0 -> v b ≠ 0 -> w ∈ paid) -> WireRule p rows f v paid w
 | product {a b} : a < w -> b < w -> f a ≠ 0 -> f b ≠ 0 -> f w = 0 -> v w = v a &&& v b →
   (f a,f b) ∈ rows -> WireRule p rows f v paid w
theorem Update.imp {p n rows s s' a b} (h : Update p n rows s s' a) (go : a -> b) :
 Update p n rows s s' b := h.imp_right (fun ⟨m,k⟩ => ⟨go m,k⟩)
theorem bQ {N n t fuel : Nat} {p : Nat -> Nat} {rows : List w3}
 {f v : Fin N -> Nat} {paid : Finset (Fin N)} (rules : ∀ w,WireRule p rows f v paid w)
   (pzero : p 0 = 0) (morph : ∀ a b,p (a ||| b) = p a ||| p b)
   (bit : ∀ w,f w ≠ 0 -> ∃ i < n,(f w).testBit i = true)
   (bound : paid.card <= fuel) {out : Fin N} (fz : f out = 0) (vt : v out = t) :
   ∃ s c,Path p n rows s c /\ c ≤ fuel /\ t ∈ pool p rows s.offers s.built := by
 have adv : ∀ w (s : State),(∀ j < w,q5 p rows s (f j) (v j)) →
     ∃ s',Update p n rows s s' (w ∈ paid) /\ q5 p rows s' (f w) (v w) := by
   intro w s read
   cases rules w with
   | input hv =>
     refine ⟨s,Or.inl rfl,?_⟩
     by_cases z : f w = 0
     · simpa [q5,z,hv,pzero] using yO p rows s.offers s.built
     · simp only [q5,z,ite_false,hv]
       exact List.mem_dedup.mpr (List.mem_map.mpr ⟨0,yK _ _,by simp⟩)
   | @product a b la lb fa fb fw val row =>
     have va := read a la;have vb := read b lb;simp only [q5,fa,fb,ite_false] at va vb;exact ⟨s,Or.inl rfl,by simpa [q5,fw,val] using wD (bs:=s.built) row va vb⟩
   | @dark a b la lb az bz fw val pay =>
     have va := read a la;have vb := read b lb;simp only [q5,az,bz,ite_true] at va vb;obtain ⟨s',up,mem⟩ := aX (n:=n) false va vb
     exact ⟨s',up.imp (fun ⟨x,y⟩ => pay x y),by simpa [q5,fw,val] using mem⟩
   | @join a b la lb fw val pay =>
     have va := read a la;have vb := read b lb
     by_cases az : f a = 0
     · by_cases bz : f b = 0
       · simp only [q5,az,bz,ite_true] at va vb
         obtain ⟨s',up,mem⟩ := aX (n:=n) true va vb
         refine ⟨s',up.imp (fun ⟨x,y⟩ => pay (.inr x) (.inr y) (.inl az)),?_⟩
         simpa [q5,fw,val,az,bz] using mem
       · obtain ⟨i,idx,hf⟩ := bit b bz
         simp only [q5,az,ite_true] at va;simp only [q5,bz,ite_false] at vb;obtain ⟨s',up,mem⟩ := aK idx hf vb va
         refine ⟨s',up.imp (fun x => pay (.inr x) (.inl bz) (.inl az)),?_⟩
         simpa [q5,fw,val,az,bz,Nat.or_comm] using mem
     · by_cases bz : f b = 0
       · obtain ⟨i,idx,hf⟩ := bit a az
         simp only [q5,bz,ite_true] at vb;simp only [q5,az,ite_false] at va;obtain ⟨s',up,mem⟩ := aK idx hf va vb
         refine ⟨s',up.imp (fun y => pay (.inl az) (.inr y) (.inr bz)),?_⟩
         simpa [q5,fw,val,az,bz] using mem
       · simp only [q5,az,bz,ite_false] at va vb
         have non : f a ||| f b ≠ 0 := by
           intro z;have u := Nat.left_le_or (n:=f a) (m:=f b);rw [z] at u;exact az (Nat.eq_zero_of_le_zero u)
         refine ⟨s,Or.inl rfl,?_⟩
         simpa [q5,fw,val,non] using cA (s:=s) (morph _ _) va vb
 obtain ⟨s,c,path,cost,all⟩ := c6 p n rows f v paid adv
 exact ⟨s,c,path,cost.trans bound,by simpa [q5,fz,vt] using all out⟩
end EntryBudget
namespace Group4.Fanout.OrderedCircuit.Sparse
open Finset
open scoped BigOperators
variable {N : Nat} {D : OrderedCircuit N} (S : D.Sparse)
def liveBinary (P : Finset (Fin N)) : Finset (Fin N) :=
 univ.filter fun w => D.value P w = true ∧
  ((D.parents w).filter fun v => D.value P v = true).card = 2
theorem liveBinary_card (P : Finset (Fin N)) (hit : D.value P S.output = true) :
   (liveBinary (D := D) P).card + 1 <= S.excess + P.card := by
 classical
 let A := univ.filter fun w => D.value P w = true
 let B := liveBinary (D := D) P
 let I := D.input ∩ A
 let F := fun w => (D.parents w ∩ A).card
 have act {w} : w ∈ A ↔ D.value P w = true := by simp [A]
 have out : S.output ∈ A := act.mpr hit
 have subI : I ⊆ P := by
   intro w hw;obtain ⟨wi,aw⟩ := mem_inter.mp hw;simpa [D.inputValue P w wi] using act.mp aw
 have countB {w} : w ∈ B ↔ w ∈ A /\ F w = 2 := by
   have e : (D.parents w).filter (fun v => D.value P v = true) = D.parents w ∩ A := by
     ext v
     simp [A]
   simp [B,liveBinary,e,act,F]
 have one (w) (aw : w ∈ A) (ni : w ∉ D.input) : 0 < F w := by
   have h := act.mp aw;rw [D.gateValue P w ni] at h
   obtain ⟨p,hp,v⟩ : ∃ p ∈ D.parents w,D.value P p = true := by
     split at h
     · exact of_decide_eq_true h
     · obtain ⟨p,hp⟩ := card_pos.mp (by rw [D.parentsCard w ni];decide)
       exact ⟨p,hp,of_decide_eq_true h p hp⟩
   exact card_pos.mpr ⟨p,mem_inter.mpr ⟨hp,act.mpr v⟩⟩
 have lower (w : Fin N) : (if w ∈ A then 1 else 0) + (if w ∈ B then 1 else 0) ≤
     F w + (if w ∈ I then 1 else 0) := by
   by_cases aw : w ∈ A
   · by_cases wi : w ∈ D.input
     · have z : F w = 0 := by simp [F,D.inputParents w wi]
       simp [countB,aw,I,wi,z]
     · have h := one w aw wi
       by_cases b : F w = 2 <;> simp [countB,aw,I,wi,b] <;> omega
   · simp [aw,countB]
 have total := sum_le_sum (s := (univ : Finset (Fin N))) (fun w _ => lower w)
 simp only [sum_add_distrib,sum_boole,filter_mem_eq_inter,univ_inter,Nat.cast_id] at total
 have incidence := hW D.parents A
 change (∑ v ∈ A,D.outdeg v) = ∑ w : Fin N,F w at incidence
 have zero : D.outdeg S.output = 0 := by simp [outdeg,S.outputNoUsers]
 have e := sum_erase_add A D.outdeg out
 rw [zero,Nat.add_zero] at e
 have hi := sum_le_sum (s := A.erase S.output) (f := D.outdeg)
   (g := fun w => D.outdeg w - 1 + 1) (fun w _ => by omega)
 rw [sum_add_distrib] at hi
 simp only [sum_const_nat,mul_one] at hi
 have extra := sum_le_sum_of_subset (f := fun w => D.outdeg w - 1)
   (subset_univ (A.erase S.output))
 change _ <= S.excess at extra
 have size := card_erase_add_one out
 have roots := card_le_card subI
 change B.card + 1 <= S.excess + P.card
 omega
end Group4.Fanout.OrderedCircuit.Sparse
namespace Target.Producer
open Group4 Group4.Fanout Group4.Finite Group4.CutCheck Target Finset ProducerWire EntryBudget
variable {N : Nat} {D : OrderedCircuit N} {S : D.Sparse} (K : Realization S)
noncomputable def qG : Finset (Fin N) := univ.image K.numbered.classWire
noncomputable def yN (r : Fin 5) (c : Fin 6) : Finset (Fin N) :=
 {K.numbered.classWire (K.classIndex (Fin.castAdd 6 r)),K.numbered.classWire (K.classIndex (Fin.natAdd 5 c))}
noncomputable def qB (w : Fin N) : Nat :=
 packed (fun r c => D.value (yN K r c) w)
theorem bL (r : Fin 5) (c : Fin 6) : yN K r c ⊆ qG K := by
 simp [yN,qG,insert_subset_iff]
theorem vW {w : Fin N} (nonnull : eE K w ≠ 0 \/ qB K w ≠ 0) :
   D.value (qG K) w = true := by
 rcases nonnull with singleton | pair
 · obtain ⟨j,on⟩ := (g4 K w).mp singleton
   exact D.value_mono (by simp [qG] : {K.numbered.classWire j} ⊆ qG K) w on
 · obtain ⟨r,c,on⟩ := (jJ _).mp pair
   exact D.value_mono (bL K r c) w on
theorem bR : qB K S.output = 250331997 := by
 have eq : (fun r c => D.value (yN K r c) S.output) = (fun r c => f0 r.val c.val) := by
  funext r c
  apply Bool.eq_iff_iff.mpr;exact (K.class_adj_on_original (Fin.castAdd 6 r) (Fin.natAdd 5 c)).trans (K.table_agreement r c)
 rw [qB,eq]
 decide +kernel
theorem aO : eE K S.output = 0 := by
 by_contra nz
 obtain ⟨j,on⟩ := (g4 K _).mp nz
 rw [S.singletonFalse _ (K.numbered.classWire_raw j)] at on
 contradiction
theorem aT (m : Matching) (a b : Nat) :
   eP m (a ||| b) = eP m a ||| eP m b := by
 simp only [<- gF,ProducerWire.physical,←iQ]
 apply congrArg packed
 funext r c
 simp only [Nat.testBit_or]
 ac_rfl
theorem aQ (m : Matching) : eP m 0 = 0 := by
 rw [←gF,ProducerWire.physical]
 simpa using ProducerWire.packed_zero
theorem bZ (w : Fin N) (wi : w ∈ D.input) :
   qB K w = eP K.matching (eE K w) := by
 rw [←gF,ProducerWire.physical,qB]
 apply congrArg packed
 funext r c
 let i := K.classIndex (Fin.castAdd 6 r)
 let j := K.classIndex (Fin.natAdd 5 c)
 change D.value (yN K r c) w = ((eE K w).testBit i.val || (eE K w).testBit j.val)
 rw [f4,f4]
 simp [D.inputValue _ _ wi,yN,i,j]
theorem a8 {w : Fin N} (ni : w ∉ D.input) (o : Bool) :
   qB K w = if D.isOr w then qB K (chosen K w o) ||| qB K (chosen K w (!o))
     else qB K (chosen K w o) &&& qB K (chosen K w (!o)) := by
 have pars := (eR K ni o).2.2.2
 cases op : D.isOr w
 · simp only [Bool.false_eq_true,ite_false,qB,←lZ]
   apply congrArg packed
   funext r c
   simp [D.gateValue _ _ ni,pars,op]
 · simp only [ite_true,qB,←iQ]
   apply congrArg packed
   funext r c
   simp [D.gateValue _ _ ni,pars,op]
end Target.Producer
namespace Target.Producer
open Group4 Group4.Fanout Group4.Finite Group4.CutCheck Target Finset ProducerWire EntryBudget
variable {N : Nat} {D : OrderedCircuit N} {S : D.Sparse} (K : Realization S)
noncomputable def yP : Finset (Fin N) :=
 OrderedCircuit.Sparse.liveBinary (D:=D) (qG K) \ (eX K ∪ producers K)
theorem wF {w : Fin N} (ni : w ∉ D.input) (o : Bool)
 (ha : D.value (qG K) (chosen K w o) = true)
 (hb : D.value (qG K) (chosen K w (!o)) = true) :
   w ∈ OrderedCircuit.Sparse.liveBinary (D:=D) (qG K) := by
 have e := eR K ni o
 have parents := e.2.2.2
 have diff := e.2.2.1.symm
 have on : D.value (qG K) w = true := by
   rw [D.gateValue _ _ ni,parents]
   cases D.isOr w <;> simp [ha,hb]
 have filt : ({chosen K w o,chosen K w (!o)} : Finset (Fin N)).filter (fun v => D.value (qG K) v = true) = {chosen K w o,chosen K w (!o)} := by
   apply Finset.filter_true_of_mem;intro v hv
   rcases Finset.mem_insert.mp hv with rfl | hv
   · exact ha
   · rw [Finset.mem_singleton.mp hv];exact hb
 simp only [OrderedCircuit.Sparse.liveBinary,mem_filter,mem_univ,true_and,on,parents,filt,Finset.card_pair diff]
theorem a4 : eX K ⊆ OrderedCircuit.Sparse.liveBinary (D:=D) (qG K) := by
 intro w h
 obtain ⟨ni,op,left,right⟩ := (mem_filter.mp h).2
 have val := fU K ni false
 simp only [op,ite_true] at val
 have x : (eQ K (w,false)).1 ≠ 0 := by
  intro z;exact right (by simpa [z] using val.symm)
 have y : (eQ K (w,false)).2 ≠ 0 := by
  intro z;exact left (by simpa [z] using val.symm)
 exact wF K ni false (vW K (.inl x)) (vW K (.inl y))
theorem y6 (R : Roster K qs) {w : Fin N} (hw : w ∈ producers K) :
   ∃ o,eQ K (w,o) ∈ f7 (eN K (R.first ++ R.more)) := by
 have m := R.sameGates.mem_iff.mpr (by simpa [reverseWires] using hw)
 obtain ⟨⟨g,o⟩,hg,eq⟩ := List.mem_map.mp m
 change g = w at eq
 subst g
 exact ⟨o,by rw [h6];exact List.mem_map_of_mem hg⟩
theorem bP (R : Roster K qs) (limit fuel cap : Nat) (bound : S.excess <= cap)
 (shape : (f7 (eN K (R.first ++ R.more))).all fF = true)
 (floor : limit <= (eX K).card)
 (budget : cap + (classes K.matching).length <
 2 + fuel + limit + (f7 (eN K (R.first ++ R.more))).length)
  (nonzero : qB K S.output ≠ 0) : (yP K).card <= fuel := by
 classical
 let L := OrderedCircuit.Sparse.liveBinary (D:=D) (qG K)
 let A := eX K
 let B := producers K
 have hb : B ⊆ L := by
  intro w hw;obtain ⟨o,inside⟩ := y6 K R hw;have tw := List.all_eq_true.mp shape _ inside
  have sides : (eQ K (w,o)).1 ≠ 0 /\ (eQ K (w,o)).2 ≠ 0 := by
   have both := (Bool.and_eq_true_iff.mp tw).1;simpa [Bool.and_eq_true] using both
  exact wF K (mem_filter.mp hw).2.1 o (vW K (.inl sides.1)) (vW K (.inl sides.2))
 have hab : A ∪ B ⊆ L := union_subset (a4 K) hb
 have ds : Disjoint A B := Finset.disjoint_left.mpr (fun w ha hb => by
  have one := (mem_filter.mp ha).2.2.1;have no := (mem_filter.mp hb).2.2.1;rw [one] at no
  contradiction)
 have plus := card_sdiff_add_card_eq_card hab
 rw [card_union_of_disjoint ds] at plus
 have total := S.liveBinary_card (qG K) (vW K (.inr nonzero))
 have roots : (qG K).card <= (classes K.matching).length :=
  (Finset.card_image_le.trans (by simp))
 have sz := jI K R
 change (yP K).card + (A.card+B.card) = L.card at plus
 change L.card + 1 <= _ at total
 change limit <= A.card at floor
 change _ = B.card at sz
 omega
end Target.Producer
namespace Target.Producer
open Group4 Group4.Fanout Group4.Finite Group4.CutCheck Target Finset ProducerWire EntryBudget
variable {N : Nat} {D : OrderedCircuit N} {S : D.Sparse} (K : Realization S)
theorem a7 (R : Roster K qs) (cells : List Nat) (rows : List (Nat × Nat))
 (covers : ∀ r ∈ f7 (eN K (R.first ++ R.more)),fF r = true ∧
 (r ∈ rows \/ r.swap ∈ rows)) (w : Fin N) :
 WireRule (fun f => q1 cells (eP K.matching f)) rows
     (eE K) (fun v => q1 cells (qB K v)) (yP K) w := by
 classical
 by_cases wi : w ∈ D.input
 · exact .input (congrArg (q1 cells) (bZ K w wi))
 have earlier (o : Bool) : chosen K w o < w := D.earlier (eR K wi o).1
 have live {j : Fin N} (h : eE K j ≠ 0 \/ q1 cells (qB K j) ≠ 0) :
     D.value (qG K) j = true := by
   apply vW K
   exact h.imp_right (fun nz z => nz (by simp [z,yR]))
 by_cases pr : w ∈ producers K
 · obtain ⟨o,slot⟩ := y6 K R pr
   obtain ⟨tw,mem⟩ := covers _ slot
   let a := chosen K w o
   let b := chosen K w (!o)
   have sides : (eE K a ≠ 0 /\ eE K b ≠ 0) ∧
       eE K a &&& eE K b = 0 := by
     simpa [fF,eQ,a,b,Bool.and_eq_true] using tw
   have op := (mem_filter.mp pr).2.2.1
   have fw : eE K w = 0 := by
     simpa [op,eQ,a,b,sides.2] using fU K wi o
   have vw : q1 cells (qB K w) =
       q1 cells (qB K a) &&& q1 cells (qB K b) := by
     rw [a8 K wi o];simp [op,a,b,z4]
   rcases mem with ab | ba
   · exact .product (earlier o) (earlier (!o)) sides.1.1 sides.1.2 fw vw ab
   · exact .product (earlier (!o)) (earlier o) sides.1.2 sides.1.1 fw
       (vw.trans (Nat.and_comm ..)) ba
 let a := chosen K w false
 let b := chosen K w true
 cases op : D.isOr w
 · have both : eE K a = 0 /\ eE K b = 0 := by
     simpa [op,eQ,a,b] using (i0 K wi false).not.mp pr
   have fw : eE K w = 0 := by simpa [op,eQ,a,b,both.1,both.2] using fU K wi false
   have vw : q1 cells (qB K w) =
       q1 cells (qB K a) &&& q1 cells (qB K b) := by
     rw [a8 K wi false];simp [op,a,b,z4]
   apply WireRule.dark (earlier false) (earlier true) both.1 both.2 fw vw;intro nzx nzy
   exact mem_sdiff.mpr ⟨wF K wi false (live (.inr nzx)) (live (.inr nzy)),
     by simp [eX,op,pr]⟩
 · have fw : eE K w = eE K a ||| eE K b := by
     simpa [op,eQ,a,b] using fU K wi false
   have vw : q1 cells (qB K w) =
       q1 cells (qB K a) ||| q1 cells (qB K b) := by
     rw [a8 K wi false];simp [op,a,b,zM]
   apply WireRule.join (earlier false) (earlier true) fw vw;intro ha hb z
   refine mem_sdiff.mpr ⟨wF K wi false (live ha) (live hb),?_⟩
   have notStrict : w ∉ eX K := by
     intro inc;have ne := (mem_filter.mp inc).2.2.2;change eE K a ≠ eE K w /\ eE K b ≠ eE K w at ne
     rcases z with az | bz
     · exact ne.2 (by dsimp only [a,b] at fw ⊢;rw [az,Nat.zero_or] at fw;exact fw.symm)
     · exact ne.1 (by dsimp only [a,b] at fw ⊢;rw [bz,Nat.or_zero] at fw;exact fw.symm)
   simp [notStrict,pr]
theorem yG (R : Roster K qs) (cells : List Nat) (fuel : Nat) (rows : List (Nat × Nat))
 (covers : ∀ r ∈ f7 (eN K (R.first ++ R.more)),fF r = true ∧
 (r ∈ rows \/ r.swap ∈ rows)) (bound : (yP K).card <= fuel) :
 ∃ s c,Path (fun f => q1 cells (eP K.matching f))
 (classes K.matching).length rows s c /\ c <= fuel ∧
 q1 cells 250331997 ∈
       pool (fun f => q1 cells (eP K.matching f)) rows s.offers s.built := by
 apply bQ (a7 K R cells rows covers)
   (by simp [aQ,yR])
   (fun a b => by rw [aT,zM]) _ bound (aO K)
   (congrArg (q1 cells) (bR K))
 intro w nz
 obtain ⟨q,yes⟩ := (g4 K w).mp nz
 exact ⟨q.val,q.isLt,(f4 K w q).trans yes⟩
end Target.Producer
namespace Target.Producer
open Group4 Group4.Finite Group4.CutCheck Group4.Fanout Target EntryBudget
def v2 (m : Finite.Matching) (u : Nat) (arcs : Arcs) (qs : List Cut) : List (List (List Nat)) :=
 let n := (classes m).length
 let tags := qs.map (lE n arcs)
 let caps := (List.range n).map (fun v => (v,eO n u arcs v))
 if tags.any (fun t => t.posL &&& t.pureR != 0 || t.posR &&& t.pureL != 0) ||
   caps.any (fun (v,c) => demand tags v > c) then []
 else
   let spare := (caps.map (fun (v,c) => c - demand tags v)).sum
   ((jV caps arcs tags spare).filter (fun cols => (gQ n u arcs cols && h5 n u arcs cols) && j3 6 n cols))
def cM (j v : Nat) : List Nat -> List Nat
 | [] => []
 | x :: xs => match j with | 0 => v :: xs | k + 1 => x :: cM k v xs
def cJ (wPal : List Nat) : Nat -> Nat -> List Nat -> List Nat
 | 0,_,ws => ws
 | k + 1,rem,ws =>
   if rem == 0 then ws
   else cJ wPal k (rem >>> 10) (cM ((rem &&& 15) - 1) (wPal.getD ((rem >>> 4) &&& 63) 0) ws)
def cN (h : Nat) (a : BState) : List (List BState) -> List (List BState)
 | [] => []
 | b :: bs => match h with | 0 => (a :: b) :: bs | k + 1 => b :: cN k a bs
def decB (lastK : Nat) (ws : List Nat) : List (List BState) :=
 match decVW lastK ws with
 | nb :: r1 =>
   let base := r1.take nb
   match r1.drop nb with
   | nws :: r2 =>
     let wsPal := r2.take nws
     match r2.drop nws with
     | nw :: r3 =>
       let wPal := r3.take nw
       ((r3.drop nw).foldl (fun st d =>
         let c := st.1 + d
         let a : BState := (wsPal.getD (c &&& 63) 0,cJ wPal 6 (c >>> 6) base)
         (c,cN (bB a) a st.2)) (0,List.replicate 31 [])).2
     | [] => []
   | [] => []
 | [] => []
theorem aC {α : Type} {p : α -> Bool} {x : α} {xs : List α}
   (hx : p x = true) (hxs : xs.all p = true) : (x :: xs).all p = true := by
 simp [hx,hxs]
structure EntryRecipe where
 matching : Matching
 rows : List (Nat × Nat)
 cache : List (Nat × Nat)
 cells : List Nat
 strictPred : Nat
 spare : Nat
 B1 : List (List BState)
def mkR (m : Matching) (rs : List (Nat × Nat)) (cs : List Nat)
 (sp1 sp : Nat) (b1 : List (List BState)) : EntryRecipe :=
 ⟨m,rs,(qE rs).map fun f => (f,q1 cs (eP m f)),cs,sp1,sp,b1⟩
def EntryRecipe.project (e : EntryRecipe) (f : Nat) : Nat :=
 ((e.cache.find? (fun x => x.1 == f)).map Prod.snd).getD 0
def EntryRecipe.Valid (e : EntryRecipe) : Prop :=
 let n := (classes e.matching).length;let k := e.cells.length
 let t := q1 e.cells table;let sides := qE e.rows;let a0 := vK e.project e.rows ⟨[],[]⟩
 e.cache.all (fun x => decide (x.2 < 2 ^ k)) = true ∧
 (e.rows.all fun r => q1 e.cells (eP e.matching r.1) == e.project r.1 && q1 e.cells (eP e.matching r.2) == e.project r.2) = true ∧
 w0 e.B1 a0 = true /\ yM (2 ^ k) n sides e.rows a0 e.B1 = true /\ e.spare <= 2 ∧
 e.B1.all (fun b => b.all fun a => !v4 (2 ^ k) n t sides e.rows a) = true
def ck2 (e : EntryRecipe) : Bool :=
 let n := (classes e.matching).length;let w := 2 ^ e.cells.length
 let t := q1 e.cells table;let sides := qE e.rows;let a0 := vK e.project e.rows ⟨[],[]⟩
 e.cache.all (fun x => decide (x.2 < w)) &&
 (e.rows.all fun r => q1 e.cells (eP e.matching r.1) == e.project r.1 && q1 e.cells (eP e.matching r.2) == e.project r.2) &&
 w0 e.B1 a0 && yM w n sides e.rows a0 e.B1 && decide (e.spare <= 2) &&
 e.B1.all (fun b => b.all fun a => !v4 w n t sides e.rows a)
theorem bX (e : EntryRecipe) (h : ck2 e = true) : e.Valid := by
 unfold ck2 at h;dsimp only at h;simp only [Bool.and_eq_true] at h
 exact ⟨h.1.1.1.1.1,h.1.1.1.1.2,h.1.1.1.2,h.1.1.2,of_decide_eq_true h.1.2,h.2⟩
def EntryRecipe.fits (e : EntryRecipe) (m : Matching) (rs : List (Nat × Nat)) : Bool :=
 let n := (classes m).length
 (e.matching == m && (rs.all fF)) &&
 ((rs.all fun r => e.rows.contains r || e.rows.contains r.swap) &&
 (decide (6+n < 2+e.spare+(e.strictPred+1)+rs.length) &&
   !(fI (fV n rs) e.strictPred 4 (maskNeeds n rs))))
theorem zW {N : Nat} {D : OrderedCircuit N} {S : D.Sparse}
 (K : Realization S) (bound : S.excess <= 6) (R : Roster K qs) (e : EntryRecipe)
 (fit : e.fits K.matching (f7 (eN K (R.first ++ R.more))) = true)
   (valid : e.Valid) : False := by
 let rs := f7 (eN K (R.first ++ R.more));let n := (classes K.matching).length
 obtain ⟨⟨hm,tw⟩,cover,room,fail⟩ := (show
     ((e.matching = K.matching) /\ rs.all fF = true) ∧
     (rs.all (fun r => e.rows.contains r || e.rows.contains r.swap) = true) ∧
     (6+n < 2+e.spare+(e.strictPred+1)+rs.length) ∧
     fI (fV n rs) e.strictPred 4 (maskNeeds n rs) = false from by
   simpa [EntryRecipe.fits,rs,n,Bool.and_eq_true] using fit)
 have lb := nD K R bound e.strictPred 4 fail
 have nz : qB K S.output ≠ 0 := by rw [bR];decide
 have used := bP K R (e.strictPred+1) e.spare 6 bound tw lb room nz
 have both (r) (h : r ∈ rs) : fF r = true /\ (r ∈ e.rows \/ r.swap ∈ e.rows) :=
   ⟨List.all_eq_true.mp tw r h,by simpa using List.all_eq_true.mp cover r h⟩
 obtain ⟨s,c,path,hle,hit⟩ := yG K R e.cells e.spare e.rows both used
 obtain ⟨hlt,hcache,ha0,h0,hsp2,hno1⟩ := valid
 have hp : ∀ f,e.project f < 2 ^ e.cells.length := by
   intro f;unfold EntryRecipe.project
   cases hfind : e.cache.find? (fun x => x.1 == f) with
   | none => exact Nat.two_pow_pos _
   | some x => simpa using List.all_eq_true.mp hlt x (List.mem_of_find?_eq_some hfind)
 have eq (r) (h : r ∈ e.rows) :
     q1 e.cells (eP K.matching r.1) = e.project r.1 ∧
     q1 e.cells (eP K.matching r.2) = e.project r.2 := by
   simpa [hm,Bool.and_eq_true] using List.all_eq_true.mp hcache r h
 have path' := bO (p := fun f => q1 e.cells (eP K.matching f)) (q := e.project) eq path
 have hit' : q1 e.cells table ∈ pool e.project e.rows s.offers s.built := by
   rw [<- yU (p := fun f => q1 e.cells (eP K.matching f)) (q := e.project) eq]
   exact hit
 rw [<- hm] at path'
 exact zK hp ha0 h0 hno1 path' (Nat.le_trans hle hsp2) hit'
def decMList : Nat -> List Nat -> List Matching
 | 0,_ => []
 | k + 1,n :: r => let p := decPairs n r;p.1 :: decMList k p.2
 | _ + 1,_ => []
def mLs : List Matching := decMList 29 (decVW 55 [0x803080410048410ca118865088842844508402204452086408c432044019022290430886520442210431148121020210430806420402210430886420442,0x8610940300c21280601940228024208650840410ca1080601942100c842842019421])
abbrev mAt (i : Nat) : Matching := mLs.getD i []
def bt0 : List (List BState) := decB 42 [0x53fff1124fc4c409302608c22434c51b4651122208806080c046]
def bt1 : List (List BState) := decB 59 [0xbdffffa5fef9524fe49f873f871502a0982308a1159545314751945511390500c10882206]
def bt2 : List (List BState) := decB 56 [0x5efa2afe94a8b7f24fc4dfd1502a0982308a1159545314751945511386084411020a06]
def bt3 : List (List BState) := decB 42 [0x55ffe1124fc58409302608c22434c51b4651120608441100c046]
def bt4 : List (List BState) := decB 42 [0x548421124fc3c419302608c22434c51b4651122208806020c106]
def bt5 : List (List BState) := decB 59 [0xbdffffa5fee9526fe49f85bf87150320982308911996453146d1944d1138890441100c106]
def bt6 : List (List BState) := decB 59 [0xbdffffa3fef9524fe49f873f86150320982308911996453146d1944d113a208808900c106]
def bt7 : List (List BState) := decB 43 [0xad0842249f8708069302608c22434c51b4651120602441100c106]
def bts : List (List (List BState)) := [bt0,bt1,bt2,bt3,bt4,bt5,bt6,bt7]
def cP (ms : List Matching) (bs : List (List (List BState))) : Nat -> List Nat -> List EntryRecipe
 | 0,_ => []
 | k + 1,mi :: nr :: r =>
   let p := decPairs nr r
   match p.2 with
   | nc :: r2 =>
     let cs := r2.take nc
     match r2.drop nc with
     | sp1 :: sp :: ib :: r3 => mkR (ms.getD mi []) p.1 cs sp1 sp (bs.getD ib []) :: cP ms bs k r3
     | _ => []
   | [] => []
 | _ + 1,_ => []
def bRs : List EntryRecipe := cP mLs bts 10 (decVW 3 [0x1203529061c48396414f81462188e1a9483348386516491461108ee2046690704d159418c21121c408c389062f831b418c001203529061c48357c18d80c60,0xd4a419241a328199a4918cc23b9a419261a328191a4918ca2439a4187120e1b153e0518882406a520c389072d829f028c45121cd20c389070c8a9f028c44,0x1c47])
theorem cL : bRs.all ck2 = true := by decide +kernel
theorem bV : ∀ e ∈ bRs,e.Valid :=
 fun e he => bX e (List.all_eq_true.mp cL e he)
def sMk : List ProducerOrder.Pair -> Nat
 | [] => 0
 | a :: rs => (a.1 &&& a.2) ||| sMk rs
def pMS (m a : Nat) (pa : Bool) : Nat := if pa then m &&& a else m
def rMk (p : Nat) : List ProducerOrder.Pair -> Nat
 | [] => 823409826
 | a :: rs => pMS (pMS (rMk p rs) a.1 (a.1.testBit p)) a.2 (a.2.testBit p)
def pBs : List Nat := [0,2,3,4,6,8,9,14,15,16,17,19,21,22,23,25,26,27]
theorem d0 : ∀ p ∈ pBs,p < 30 /\ table.testBit p = true := by
 intro p hp
 have h : pBs.all (fun x => decide (x < 30) && table.testBit x) = true := by decide +kernel
 simpa [Bool.and_eq_true] using List.all_eq_true.mp h p hp
theorem d1 (rs : List ProducerOrder.Pair) (p : Nat) :
   (sMk rs).testBit p = rs.any (ProducerOrder.starts p) := by
 induction rs with
 | nil => simp [sMk]
 | cons a rs ih => simp [sMk,ProducerOrder.starts,Nat.testBit_or,Nat.testBit_and,ih]
theorem d2 (p n : Nat) (rs : List ProducerOrder.Pair) :
   (rMk p rs).testBit n = ((823409826 : Nat).testBit n && !rs.any (ProducerOrder.distinguishes p n)) := by
 induction rs with
 | nil => simp [rMk]
 | cons a rs ih =>
   simp only [rMk,pMS,List.any_cons,Bool.not_or,ProducerOrder.distinguishes]
   cases h1 : a.1.testBit p <;> cases h2 : a.2.testBit p <;>
     simp [h1,h2,Nat.testBit_and,ih] <;>
     cases (823409826 : Nat).testBit n <;> cases a.1.testBit n <;> cases a.2.testBit n <;>
     cases rs.any (ProducerOrder.distinguishes p n) <;> rfl
theorem tLP : table < 2 ^ 30 := by decide +kernel
theorem nMT (n : Nat) : (823409826 : Nat).testBit n = (decide (n < 30) && !table.testBit n) := by
 have heq : (823409826 : Nat) = ((1 <<< 30) - 1) &&& (((1 <<< 30) - 1) ^^^ table) := by decide +kernel
 rw [heq,Nat.testBit_and,Nat.testBit_xor]
 have hm : (1 <<< 30) - 1 = 2 ^ 30 - 1 := by simp [Nat.shiftLeft_eq]
 rw [hm,Nat.testBit_two_pow_sub_one]
 by_cases hn : n < 30
 · cases table.testBit n <;> simp [hn]
 · simp [hn]
def qN (rs : List ProducerOrder.Pair) : Bool :=
 (table &&& sMk rs) == table && pBs.all fun p => rMk p rs == 0
theorem wP {rs : List ProducerOrder.Pair}
   (h : ProducerOrder.potential rs = true) : qN rs = true := by
 unfold qN;simp only [Bool.and_eq_true,beq_iff_eq];constructor
 · apply Nat.eq_of_testBit_eq;intro p;rw [Nat.testBit_and]
   cases hp : table.testBit p
   · rfl
   · have hlt : p < 30 := by
       by_contra hge
       have hf : table.testBit p = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le tLP (Nat.pow_le_pow_right (by omega) (Nat.le_of_not_lt hge)));rw [hf] at hp;cases hp
     have h1 := List.all_eq_true.mp h p (List.mem_range.mpr hlt);simp only [hp,Bool.not_true,Bool.false_or,Bool.and_eq_true] at h1
     have hs : (sMk rs).testBit p = true := by rw [d1];exact h1.1
     simp [hs]
 · apply List.all_eq_true.mpr;intro p hp;obtain ⟨hlt,htp⟩ := d0 p hp
   have h1 := List.all_eq_true.mp h p (List.mem_range.mpr hlt);simp only [htp,Bool.not_true,Bool.false_or,Bool.and_eq_true] at h1;rw [beq_iff_eq];apply Nat.eq_of_testBit_eq;intro n;rw [d2,nMT,Nat.zero_testBit]
   by_cases hn : n < 30
   · cases htn : table.testBit n
     · have h2 := List.all_eq_true.mp h1.2 n (List.mem_range.mpr hn)
       simp only [htn,Bool.false_or] at h2;simp [hn,h2]
     · simp [hn,htn]
   · simp [hn]
theorem wU (m a b : Nat) (pa pb : Bool) :
   pMS (pMS m a pa) b pb = pMS (pMS m b pb) a pa := by
 unfold pMS;cases pa <;> cases pb
 · rfl
 · rfl
 · rfl
 · apply Nat.eq_of_testBit_eq;intro k;simp only [ite_true,Nat.testBit_and]
   cases m.testBit k <;> cases a.testBit k <;> cases b.testBit k <;> rfl
def c7 (p m : Nat) : List ProducerOrder.Pair -> Bool
 | [] => m == 0
 | a :: rs =>
   let m' := pMS (pMS m a.1 (a.1.testBit p)) a.2 (a.2.testBit p)
   if m' == 0 then true else c7 p m' rs
theorem z5 (m r a : Nat) (pa : Bool) :
   pMS m a pa &&& r = m &&& pMS r a pa := by
 unfold pMS;cases pa
 · rfl
 · apply Nat.eq_of_testBit_eq;intro k;simp only [ite_true,Nat.testBit_and]
   cases m.testBit k <;> cases a.testBit k <;> cases r.testBit k <;> rfl
theorem bS (m a : Nat) (pa : Bool) (h : m &&& 823409826 = m) :
   pMS m a pa &&& 823409826 = pMS m a pa := by
 unfold pMS;cases pa
 · exact h
 · apply Nat.eq_of_testBit_eq;intro k
   have hk := congrArg (·.testBit k) h
   simp only [ite_true,Nat.testBit_and] at hk ⊢
   cases h1 : m.testBit k <;> cases h2 : a.testBit k <;> cases h3 : (823409826 : Nat).testBit k <;> simp_all
theorem aS (p : Nat) (rs : List ProducerOrder.Pair) :
   ∀ m : Nat,m &&& 823409826 = m -> m &&& rMk p rs = 0 -> c7 p m rs = true := by
 induction rs with
 | nil =>
   intro m hsub hm;dsimp only [rMk] at hm;rw [hsub] at hm;simp [c7,hm]
 | cons a rs ih =>
   intro m hsub hm;dsimp only [c7]
   cases hne : (pMS (pMS m a.1 (a.1.testBit p)) a.2 (a.2.testBit p) == 0)
   · simp only [Bool.false_eq_true,ite_false]
     apply ih _ (bS _ _ _ (bS _ _ _ hsub));rw [z5,z5,wU];exact hm
   · simp
def q9 (m : Finite.Matching) : List Nat :=
 let cs := classes m
 (List.range cs.length).map fun v =>
   fL 30 fun i =>
     decide (Finite.locate cs (i / 6) = v) || decide (Finite.locate cs (5 + (i % 6)) = v)
theorem bI (x : ProducerOrder.Pair) (rs : List ProducerOrder.Pair) :
   sMk (fT x rs) = (x.1 &&& x.2) ||| sMk rs := by
 induction rs with
 | nil => rfl
 | cons y ys ih =>
   unfold fT;split
   · rfl
   · simp only [sMk,ih];apply Nat.eq_of_testBit_eq;intro k;simp only [Nat.testBit_or,Nat.testBit_and]
     cases x.1.testBit k <;> cases x.2.testBit k <;> cases y.1.testBit k <;> cases y.2.testBit k <;> cases (sMk ys).testBit k <;> rfl
theorem bH (ps : List ProducerOrder.Pair) : sMk (fY ps) = sMk ps := by
 induction ps with | nil => rfl | cons x xs ih => change sMk (fT x (fY xs)) = _;rw [bI,ih];rfl
theorem bY (ps : List ProducerOrder.Pair) : sMk (ps.map f5) = sMk ps := by
 induction ps with
 | nil => rfl
 | cons x xs ih =>
   simp only [List.map_cons,sMk,f5,ih];congr 1
   by_cases h : x.1 <= x.2
   · have h1 : min x.1 x.2 = x.1 := by omega
     have h2 : max x.1 x.2 = x.2 := by omega
     rw [h1,h2]
   · have h1 : min x.1 x.2 = x.2 := by omega
     have h2 : max x.1 x.2 = x.1 := by omega
     rw [h1,h2];apply Nat.eq_of_testBit_eq;intro k;simp only [Nat.testBit_and,Bool.and_comm]
theorem bN (p : Nat) (x : ProducerOrder.Pair) (rs : List ProducerOrder.Pair) :
   rMk p (fT x rs) = pMS (pMS (rMk p rs) x.1 (x.1.testBit p)) x.2 (x.2.testBit p) := by
 induction rs with
 | nil => rfl
 | cons y ys ih =>
   unfold fT;split
   · rfl
   · change pMS (pMS (rMk p (fT x ys)) y.1 (y.1.testBit p)) y.2 (y.2.testBit p) =
       pMS (pMS (pMS (pMS (rMk p ys) y.1 (y.1.testBit p)) y.2 (y.2.testBit p)) x.1 (x.1.testBit p)) x.2 (x.2.testBit p)
     rw [ih,wU _ x.2 y.1,wU _ x.1 y.1,wU _ x.2 y.2,wU _ x.1 y.2]
theorem bM (p : Nat) (ps : List ProducerOrder.Pair) : rMk p (fY ps) = rMk p ps := by
 induction ps with | nil => rfl | cons x xs ih => change rMk p (fT x (fY xs)) = _;rw [bN,ih];rfl
theorem c3 (p : Nat) (ps : List ProducerOrder.Pair) : rMk p (ps.map f5) = rMk p ps := by
 induction ps with
 | nil => rfl
 | cons x xs ih =>
   change pMS (pMS (rMk p (xs.map f5)) (min x.1 x.2) ((min x.1 x.2).testBit p)) (max x.1 x.2) ((max x.1 x.2).testBit p) =
     pMS (pMS (rMk p xs) x.1 (x.1.testBit p)) x.2 (x.2.testBit p)
   rw [ih]
   by_cases h : x.1 <= x.2
   · have h1 : min x.1 x.2 = x.1 := by omega
     have h2 : max x.1 x.2 = x.2 := by omega
     rw [h1,h2]
   · have h1 : min x.1 x.2 = x.2 := by omega
     have h2 : max x.1 x.2 = x.1 := by omega
     rw [h1,h2];exact wU _ _ _ _ _
theorem c5 (e : Nat) : (e &&& 1 != 0) = e.testBit 0 := by
 apply Bool.eq_iff_iff.mpr;simp only [bne_iff_ne,ne_eq];constructor
 · intro hne;by_contra hf;apply hne;apply Nat.eq_of_testBit_eq;intro k
   rw [Nat.testBit_and,Nat.zero_testBit];cases k with | zero => simp [Bool.eq_false_iff.mpr hf] | succ k => simp [Nat.testBit_succ]
 · intro ht h0;have := congrArg (·.testBit 0) h0;rw [Nat.testBit_and,ht,Bool.true_and,Nat.zero_testBit] at this;exact absurd this (by decide)
theorem c4 (e : Nat) : (e &&& 2 != 0) = e.testBit 1 := by
 apply Bool.eq_iff_iff.mpr;simp only [bne_iff_ne,ne_eq];constructor
 · intro hne;by_contra hf;apply hne;apply Nat.eq_of_testBit_eq;intro k
   rw [Nat.testBit_and,Nat.zero_testBit]
   cases k with | zero => simp | succ k => cases k with | zero => simp [Bool.eq_false_iff.mpr hf] | succ k => simp [Nat.testBit_succ]
 · intro ht h0;have := congrArg (·.testBit 1) h0;rw [Nat.testBit_and,ht,Bool.true_and,Nat.zero_testBit] at this;exact absurd this (by decide)
def qT (w : Nat) : List Nat -> List ProducerOrder.Pair -> List ProducerOrder.Pair
 | e :: es,(a,b) :: rs =>
   (if e == 0 then (a,b)
    else (if e &&& 1 != 0 then a ||| w else a,if e &&& 2 != 0 then b ||| w else b)) :: qT w es rs
 | _,rs => rs
def qQ : List (List Nat) -> List Nat -> List ProducerOrder.Pair -> List ProducerOrder.Pair
 | c :: cs,w :: ws,acc => qQ cs ws (qT w c acc)
 | _,_,acc => acc
theorem qV (w : Nat) (c : List Nat) (acc : List ProducerOrder.Pair) :
   (qT w c acc).length = acc.length := by
 induction c generalizing acc with
 | nil => cases acc <;> rfl
 | cons x xs ih => cases acc with | nil => rfl | cons p ps => simp [qT,ih]
theorem wO (w : Nat) (c : List Nat) (acc : List ProducerOrder.Pair) (j : Nat)
 (hj : j < acc.length) (hjc : j < c.length) :
 (qT w c acc)[j]'(by rw [qV];exact hj) =
   (if (c[j]'hjc).testBit 0 then (acc[j]'hj).1 ||| w else (acc[j]'hj).1,
    if (c[j]'hjc).testBit 1 then (acc[j]'hj).2 ||| w else (acc[j]'hj).2) := by
 induction c generalizing acc j with
 | nil => cases hjc
 | cons x xs ih =>
   cases acc with
   | nil => cases hj
   | cons p ps =>
     rcases p with ⟨a,b⟩
     cases j with
     | zero =>
       simp only [qT,List.getElem_cons_zero]
       cases x with | zero => rfl | succ x => simp [c5,c4]
     | succ j => exact ih ps j (Nat.lt_of_succ_lt_succ hj) (Nat.lt_of_succ_lt_succ hjc)
theorem vM (cs : List (List Nat)) (ws : List Nat) (acc : List ProducerOrder.Pair) :
   (qQ cs ws acc).length = acc.length := by
 induction cs generalizing ws acc with
 | nil => cases ws <;> rfl
 | cons c cs ih =>
   cases ws with
   | nil => rfl
   | cons w ws => simp only [qQ,ih,qV]
theorem aR (cs : List (List Nat)) (ws : List Nat) (acc : List ProducerOrder.Pair)
 (hlen : cs.length = ws.length) (hR : ∀ c ∈ cs,c.length = acc.length) (j : Nat) (hj : j < acc.length) (i : Nat) :
 (((qQ cs ws acc)[j]'(by rw [vM];exact hj)).1.testBit i = true ↔
 (acc[j]'hj).1.testBit i = true ∨
 ∃ v,∃ hv : v < cs.length,((cs[v]'hv).getD j 0).testBit 0 = true /\ (ws[v]'(hlen ▸ hv)).testBit i = true) ∧
 (((qQ cs ws acc)[j]'(by rw [vM];exact hj)).2.testBit i = true ↔
 (acc[j]'hj).2.testBit i = true ∨
     ∃ v,∃ hv : v < cs.length,((cs[v]'hv).getD j 0).testBit 1 = true /\ (ws[v]'(hlen ▸ hv)).testBit i = true) := by
 induction cs generalizing ws acc with
 | nil =>
   cases ws with
   | nil => constructor <;> simp [qQ]
   | cons _ _ => simp at hlen
 | cons c cs ih =>
   cases ws with
   | nil => simp at hlen
   | cons w ws =>
     have hlen' : cs.length = ws.length := Nat.succ.inj hlen;have hcR : c.length = acc.length := hR c List.mem_cons_self
     have hj' : j < (qT w c acc).length := by rw [qV];exact hj
     have hR' : ∀ c' ∈ cs,c'.length = (qT w c acc).length := fun c' hc' => by
       rw [qV];exact hR c' (List.mem_cons_of_mem c hc')
     have hih := ih ws (qT w c acc) hlen' hR' hj';have hstep := wO w c acc j hj (hcR ▸ hj);have hcj : c.getD j 0 = c[j]'(hcR ▸ hj) := List.getD_eq_getElem _ _ (hcR ▸ hj)
     have heq : (qQ (c :: cs) (w :: ws) acc)[j]'(by rw [vM];exact hj) =
         (qQ cs ws (qT w c acc))[j]'(by rw [vM];exact hj') := rfl
     constructor
     · rw [heq,hih.1,hstep];dsimp only
       constructor
       · rintro (h0 | ⟨v,hv,hc,hw⟩)
         · cases htb : (c[j]'(hcR ▸ hj)).testBit 0
           · simp [htb] at h0;exact Or.inl h0
           · simp only [htb,ite_true,Nat.testBit_or,Bool.or_eq_true] at h0
             rcases h0 with ha | hw0
             · exact Or.inl ha
             · exact Or.inr ⟨0,Nat.zero_lt_succ _,by simp only [List.getElem_cons_zero];rw [hcj];exact htb,hw0⟩
         · exact Or.inr ⟨v + 1,Nat.succ_lt_succ hv,hc,hw⟩
       · rintro (ha | ⟨v,hv,hc,hw⟩)
         · left;cases htb : (c[j]'(hcR ▸ hj)).testBit 0 <;> simp [htb,ha,Nat.testBit_or]
         · cases v with
           | zero => left;simp only [List.getElem_cons_zero] at hc hw;rw [hcj] at hc;simp [hc,hw,Nat.testBit_or]
           | succ v => right;exact ⟨v,Nat.lt_of_succ_lt_succ hv,hc,hw⟩
     · rw [heq,hih.2,hstep];dsimp only
       constructor
       · rintro (h0 | ⟨v,hv,hc,hw⟩)
         · cases htb : (c[j]'(hcR ▸ hj)).testBit 1
           · simp [htb] at h0;exact Or.inl h0
           · simp only [htb,ite_true,Nat.testBit_or,Bool.or_eq_true] at h0
             rcases h0 with ha | hw0
             · exact Or.inl ha
             · exact Or.inr ⟨0,Nat.zero_lt_succ _,by simp only [List.getElem_cons_zero];rw [hcj];exact htb,hw0⟩
         · exact Or.inr ⟨v + 1,Nat.succ_lt_succ hv,hc,hw⟩
       · rintro (ha | ⟨v,hv,hc,hw⟩)
         · left;cases htb : (c[j]'(hcR ▸ hj)).testBit 1 <;> simp [htb,ha,Nat.testBit_or]
         · cases v with
           | zero => left;simp only [List.getElem_cons_zero] at hc hw;rw [hcj] at hc;simp [hc,hw,Nat.testBit_or]
           | succ v => right;exact ⟨v,Nat.lt_of_succ_lt_succ hv,hc,hw⟩
theorem a9 : ∀ (n j : Nat) (hj : j < (List.replicate n (0,0)).length),
 (List.replicate n (0,0))[j]'hj = (0,0)
 | 0,_,hj => by cases hj
 | _ + 1,0,_ => rfl
 | n + 1,j + 1,hj => a9 n j (Nat.lt_of_succ_lt_succ hj)
theorem yC {m : Finite.Matching} {cols : List (List Nat)} {R : Nat}
 (hlen : cols.length = (classes m).length)
 (hR : ∀ c ∈ cols,c.length = R)
 (hhead : (cols.head?.getD []).length = R) :
   qN (qQ cols (q9 m) (List.replicate R (0,0))) = qN (physical m cols) := by
 have hmap : physical m cols = fY ((qQ cols (q9 m) (List.replicate R (0,0))).map f5) := by
   unfold physical;dsimp only;congr 1;apply List.ext_getElem
   · simp [vM,hhead]
   · intro j hj1 hj2
     have hj : j < R := by simpa [hhead] using hj1
     have hrep : j < (List.replicate R (0,0)).length := by simp [hj]
     have hR' : ∀ c ∈ cols,c.length = (List.replicate R (0,0)).length := fun c hc => by simpa using hR c hc
     have hbit := aR cols (q9 m) (List.replicate R (0,0)) (by simpa [q9] using hlen) hR' j hrep;simp only [List.getElem_map,List.getElem_range];dsimp only [gY]
     congr 1;apply Prod.ext
     · apply Nat.eq_of_testBit_eq;intro i;apply Bool.eq_iff_iff.mpr
       rw [eP,rootMask_bit,(hbit i).1,a9];dsimp only;simp only [Nat.zero_testBit,Bool.false_eq_true,false_or,Bool.or_eq_true]
       constructor
       · rintro ⟨hi,h1 | h2⟩
         · rw [rootMask_bit] at h1;obtain ⟨hv,hc⟩ := h1;rw [List.getD_eq_getElem _ _ hv] at hc
           refine ⟨_,hv,hc,?_⟩
           simp only [q9,List.getElem_map,List.getElem_range];rw [rootMask_bit];exact ⟨hi,by simp⟩
         · rw [rootMask_bit] at h2;obtain ⟨hv,hc⟩ := h2;rw [List.getD_eq_getElem _ _ hv] at hc
           refine ⟨_,hv,hc,?_⟩
           simp only [q9,List.getElem_map,List.getElem_range];rw [rootMask_bit];exact ⟨hi,by simp⟩
       · rintro ⟨v,hv,hc,hw⟩
         have hw' : (fL 30 fun k => decide (Finite.locate (classes m) (k / 6) = v) || decide (Finite.locate (classes m) (5 + (k % 6)) = v)).testBit i = true := by simpa [q9] using hw
         rw [rootMask_bit] at hw';refine ⟨hw'.1,?_⟩
         simp only [Bool.or_eq_true,decide_eq_true_eq] at hw'
         rcases hw'.2 with h1 | h2
         · left;rw [h1,rootMask_bit];exact ⟨hv,by rw [List.getD_eq_getElem _ _ hv];exact hc⟩
         · right;rw [h2,rootMask_bit];exact ⟨hv,by rw [List.getD_eq_getElem _ _ hv];exact hc⟩
     · apply Nat.eq_of_testBit_eq;intro i;apply Bool.eq_iff_iff.mpr
       dsimp only;rw [eP,rootMask_bit,(hbit i).2,a9];dsimp only;simp only [Nat.zero_testBit,Bool.false_eq_true,false_or,Bool.or_eq_true]
       constructor
       · rintro ⟨hi,h1 | h2⟩
         · rw [rootMask_bit] at h1;obtain ⟨hv,hc⟩ := h1;rw [List.getD_eq_getElem _ _ hv] at hc
           refine ⟨_,hv,hc,?_⟩
           simp only [q9,List.getElem_map,List.getElem_range];rw [rootMask_bit];exact ⟨hi,by simp⟩
         · rw [rootMask_bit] at h2;obtain ⟨hv,hc⟩ := h2;rw [List.getD_eq_getElem _ _ hv] at hc
           refine ⟨_,hv,hc,?_⟩
           simp only [q9,List.getElem_map,List.getElem_range];rw [rootMask_bit];exact ⟨hi,by simp⟩
       · rintro ⟨v,hv,hc,hw⟩
         have hw' : (fL 30 fun k => decide (Finite.locate (classes m) (k / 6) = v) || decide (Finite.locate (classes m) (5 + (k % 6)) = v)).testBit i = true := by simpa [q9] using hw
         rw [rootMask_bit] at hw';refine ⟨hw'.1,?_⟩
         simp only [Bool.or_eq_true,decide_eq_true_eq] at hw'
         rcases hw'.2 with h1 | h2
         · left;rw [h1,rootMask_bit];exact ⟨hv,by rw [List.getD_eq_getElem _ _ hv];exact hc⟩
         · right;rw [h2,rootMask_bit];exact ⟨hv,by rw [List.getD_eq_getElem _ _ hv];exact hc⟩
 rw [hmap];unfold qN;simp only [bH,bY,bM,c3]
def v6 (rs : List ProducerOrder.Pair) : Bool :=
 (table &&& sMk rs) == table && pBs.all fun p => c7 p 823409826 rs
theorem vL {rs : List ProducerOrder.Pair}
   (h : qN rs = true) : v6 rs = true := by
 unfold qN at h;unfold v6
 simp only [Bool.and_eq_true,beq_iff_eq] at h ⊢
 refine ⟨h.1,List.all_eq_true.mpr fun p hp => ?_⟩
 have hr0 : rMk p rs = 0 := beq_iff_eq.mp (List.all_eq_true.mp h.2 p hp)
 exact aS p rs 823409826 (by decide) (by rw [hr0];decide)
theorem bF (w1 w2 : Nat) (c1 c2 : List Nat) (acc : List ProducerOrder.Pair)
 (h1 : c1.length = acc.length) (h2 : c2.length = acc.length) :
   qT w1 c1 (qT w2 c2 acc) = qT w2 c2 (qT w1 c1 acc) := by
 apply List.ext_getElem
 · simp [qV]
 · intro j hj1 hj2
   have hj : j < acc.length := by simpa [qV] using hj1
   have hj_2 : j < (qT w2 c2 acc).length := by rw [qV];exact hj
   have hj_1 : j < (qT w1 c1 acc).length := by rw [qV];exact hj
   rw [wO w1 c1 (qT w2 c2 acc) j hj_2 (h1 ▸ hj),
       wO w2 c2 acc j hj (h2 ▸ hj),
       wO w2 c2 (qT w1 c1 acc) j hj_1 (h2 ▸ hj),
       wO w1 c1 acc j hj (h1 ▸ hj)]
   dsimp only;apply Prod.ext
   · cases (c1[j]'(h1 ▸ hj)).testBit 0 <;> cases (c2[j]'(h2 ▸ hj)).testBit 0 <;>
     simp only [ite_true,ite_false]
     all_goals (try rfl)
     all_goals (apply Nat.eq_of_testBit_eq;intro k;simp only [Nat.testBit_or];cases (acc[j]'hj).1.testBit k <;> cases w1.testBit k <;> cases w2.testBit k <;> rfl)
   · cases (c1[j]'(h1 ▸ hj)).testBit 1 <;> cases (c2[j]'(h2 ▸ hj)).testBit 1 <;>
     simp only [ite_true,ite_false]
     all_goals (try rfl)
     all_goals (apply Nat.eq_of_testBit_eq;intro k;simp only [Nat.testBit_or];cases (acc[j]'hj).2.testBit k <;> cases w1.testBit k <;> cases w2.testBit k <;> rfl)
def hasTwoBits: Nat→Bool
 | 0=>false
 | k+1=>((k+1)&&&k) != 0
def w9: Nat→Nat→Bool
 | 0,0=>false
 | 0,b+1=>((b+1)&&&b) != 0
 | a+1,0=>((a+1)&&&a) != 0
 | _+1,_+1=>true
theorem y9 {m i j: Nat} (hlt: i < j)
   (hi: m.testBit i=true) (hj: m.testBit j=true): (m - 1).testBit j=true:= by
 have hmod_bit: (m % 2 ^ j).testBit i=true:= by
   rw [Nat.testBit_mod_two_pow];simp [hlt,hi]
 have hmod_pos: 0 < m % 2 ^ j:= by
   by_contra h0
   have hz: m % 2 ^ j=0:= by omega
   rw [hz,Nat.zero_testBit] at hmod_bit;cases hmod_bit
 have hmod_lt: m % 2 ^ j < 2 ^ j:=Nat.mod_lt m (Nat.two_pow_pos j)
 have hsub: m - 1=2 ^ j * (m / 2 ^ j)+(m % 2 ^ j - 1):= by
   have hdm:=Nat.div_add_mod m (2 ^ j);omega
 have hdiv: (m - 1) / 2 ^ j=m / 2 ^ j:= by
   rw [hsub,Nat.mul_add_div (Nat.two_pow_pos j),Nat.div_eq_of_lt (show m % 2 ^ j - 1 < 2 ^ j by omega),Nat.add_zero]
 rw [Nat.testBit_eq_decide_div_mod_eq,hdiv,← Nat.testBit_eq_decide_div_mod_eq];exact hj
theorem vQ {m i j: Nat} (hij: i≠j)
   (hi: m.testBit i=true) (hj: m.testBit j=true): hasTwoBits m=true:= by
 cases m with
 | zero=>rw [Nat.zero_testBit] at hi;cases hi
 | succ k =>
   have haux: ∀ {a b: Nat},a < b→(k+1).testBit a=true→(k+1).testBit b=true→(k+1)&&&k≠0:= by
     intro a b hlt ha hb h0
     have hbit: ((k+1)&&&k).testBit b=true:= by
       have hsub: k=(k+1) - 1:= by omega
       rw [Nat.testBit_and,hb,hsub,y9 hlt ha hb];rfl
     rw [h0,Nat.zero_testBit] at hbit;cases hbit
   have hne: (k+1)&&&k≠0:= by
     rcases Nat.lt_or_gt_of_ne hij with hlt | hlt
     · exact haux hlt hi hj
     · exact haux hlt hj hi
   simp [hasTwoBits,hne]
theorem y4 {a b i j: Nat} (ha: a.testBit i=true) (hb: b.testBit j=true) :
   w9 a b=true:= by
 cases a with
 | zero=>rw [Nat.zero_testBit] at ha;cases ha
 | succ a' =>
   cases b with
   | zero=>rw [Nat.zero_testBit] at hb;cases hb
   | succ b'=>rfl
theorem zO {a b i j: Nat} (hij: i≠j) (hi: a.testBit i=true) (hj: a.testBit j=true) :
   w9 a b=true:= by
 have h2:=vQ hij hi hj
 cases a with
 | zero=>rw [Nat.zero_testBit] at hi;cases hi
 | succ a' =>
   cases b with
   | zero=>simpa [w9,hasTwoBits] using h2
   | succ b'=>rfl
theorem zD {a b i j: Nat} (hij: i≠j) (hi: b.testBit i=true) (hj: b.testBit j=true) :
   w9 a b=true:= by
 have h2:=vQ hij hi hj
 cases a with
 | zero =>
   cases b with
   | zero=>rw [Nat.zero_testBit] at hi;cases hi
   | succ b'=>simpa [w9,hasTwoBits] using h2
 | succ a' =>
   cases b with
   | zero=>rw [Nat.zero_testBit] at hi;cases hi
   | succ b'=>rfl
def qF (p: Nat→Bool): List Nat→Nat
 | []=>0
 | x::xs=>(if p x then 1 else 0)+2 * qF p xs
theorem qA (p: Nat→Bool) (xs: List Nat) (j: Nat) :
   (qF p xs).testBit j=(if j < xs.length then p (xs.getD j 0) else false):= by
 induction xs generalizing j with
 | nil=>simp [qF]
 | cons x xs ih =>
   cases j with
   | zero =>
     simp only [qF,Nat.testBit_zero,List.length_cons,Nat.zero_lt_succ,ite_true,List.getD_cons_zero]
     cases p x <;> simp
   | succ k =>
     have hdiv: ((if p x then 1 else 0)+2 * qF p xs) / 2=qF p xs:= by
       cases p x <;> simp;omega
     simp only [qF,Nat.testBit_succ,hdiv,ih,List.length_cons,Nat.succ_lt_succ_iff,List.getD_cons_succ]
theorem wM {a b: Nat} (h: ∀ j,a.testBit j=true→b.testBit j=true) :
   a&&&b=a:= by
 apply Nat.eq_of_testBit_eq;intro j;rw [Nat.testBit_and]
 cases ha: a.testBit j
 · rfl
 · simp [h j ha]
theorem vX {a R: Nat} (h: ∀ j < R,a.testBit j=true) :
   a&&&((1 <<< R) - 1)=(1 <<< R) - 1:= by
 have hm: (1 <<< R) - 1=2 ^ R - 1:= by simp [Nat.shiftLeft_eq]
 rw [hm];apply Nat.eq_of_testBit_eq;intro j
 rw [Nat.testBit_and,Nat.testBit_two_pow_sub_one]
 by_cases hj: j < R
 · simp [hj,h j hj]
 · simp [hj]
theorem v8 {R j: Nat} (hj: j < R): ((1 <<< R) - 1).testBit j=true:= by
 have hm: (1 <<< R) - 1=2 ^ R - 1:= by simp [Nat.shiftLeft_eq]
 rw [hm,Nat.testBit_two_pow_sub_one];simp [hj]
structure ColInfo where
 col  : List Nat
 rmask: Nat
 p1   : Nat
 p2   : Nat
 b0   : Nat
 b1   : Nat
 crit : Bool
 sat  : Bool
def q7 (n u: Nat) (arcs: Arcs) (v: Nat) (col: List Nat): ColInfo :=
 let br:= !u.testBit v
 let cap:=eO n u arcs v
 { col:=col
   rmask:=qF (· != 0) col
   p1:=qF (·==1) col
   p2:=qF (·==2) col
   b0:=qF (fun x=>x.testBit 0) col
   b1:=qF (fun x=>x.testBit 1) col
   crit:=br&&Nat.ble cap (gO col)
   sat:=br&&Nat.ble cap (used col) }
def bC (d: List ColInfo): Nat:=d.foldl (fun acc ci=>acc|||ci.rmask) 0
theorem z7 (d: List ColInfo) (init j: Nat) :
 (d.foldl (fun acc ci=>acc|||ci.rmask) init).testBit j =
   (init.testBit j||d.any (fun ci=>ci.rmask.testBit j)):= by
 induction d generalizing init with
 | nil=>simp
 | cons ci rest ih =>
   simp only [List.foldl_cons,ih,Nat.testBit_or,List.any_cons,Bool.or_assoc]
def v3 (lo : Nat) : Nat -> Nat -> Nat
 | 0,_ => 0
 | k + 1,m => (if m.testBit (lo + k) then 1 else 0) + v3 lo k m
def q3 (lo : Nat) : Nat -> Nat -> Nat
 | 0,_ => 0
 | k + 1,m => (if m.testBit (lo + k) then 0 else 1) + q3 lo k m
theorem v9 (lo : Nat) : ∀ k a b,
   q3 lo k a <= q3 lo k (a ||| b) + v3 lo k b
 | 0,_,_ => Nat.le_refl 0
 | k + 1,a,b => by
   simp only [q3,v3,Nat.testBit_or]
   have ih := v9 lo k a b
   cases a.testBit (lo + k) <;> cases b.testBit (lo + k) <;> simp <;> omega
theorem qP (lo : Nat) : ∀ k m,
 (∀ j,j < k -> m.testBit (lo + j) = true) -> q3 lo k m = 0
 | 0,_,_ => rfl
 | k + 1,m,h => by
   simp only [q3,h k (Nat.lt_succ_self k),ite_true,Nat.zero_add]
   exact qP lo k m (fun j hj => h j (Nat.lt_succ_of_lt hj))
theorem w8 (lo : Nat) : ∀ k,q3 lo k 0 = k
 | 0 => rfl
 | k + 1 => by
   simp only [q3,Nat.zero_testBit,Bool.false_eq_true,ite_false]
   rw [w8 lo k];omega
def zH (lo extra : Nat) (d : List ColInfo) : Nat :=
 d.foldl (fun acc ci => let v := v3 lo extra ci.rmask;if acc < v then v else acc) 0
theorem aV (lo extra : Nat) (d : List ColInfo) (init : Nat) :
   init <= d.foldl (fun acc ci => let v := v3 lo extra ci.rmask;if acc < v then v else acc) init := by
 induction d generalizing init with
 | nil => exact Nat.le_refl _
 | cons ci rest ih =>
   simp only [List.foldl_cons]
   have h1 : init <= (let v := v3 lo extra ci.rmask;if init < v then v else init) := by
     dsimp only;split <;> omega
   exact Nat.le_trans h1 (ih _)
theorem aI {lo extra : Nat} {d : List ColInfo} {ci : ColInfo} (h : ci ∈ d) :
   v3 lo extra ci.rmask <= zH lo extra d := by
 unfold zH
 suffices ∀ init,v3 lo extra ci.rmask ≤
     d.foldl (fun acc x => let v := v3 lo extra x.rmask;if acc < v then v else acc) init from this 0
 induction d with
 | nil => cases h
 | cons x rest ih =>
   intro init;simp only [List.foldl_cons]
   rcases List.mem_cons.mp h with rfl | hr
   · have h1 : v3 lo extra ci.rmask ≤
         (let v := v3 lo extra ci.rmask;if init < v then v else init) := by
       dsimp only;split <;> omega
     exact Nat.le_trans h1 (aV lo extra rest _)
   · exact ih hr _
def vZ (d : List ColInfo) : Nat := d.foldl (fun acc ci => acc ||| ci.b0) 0
def vY (d : List ColInfo) : Nat := d.foldl (fun acc ci => acc ||| ci.b1) 0
theorem zV (d : List ColInfo) (init j : Nat) :
   (d.foldl (fun acc ci => acc ||| ci.b0) init).testBit j =
   (init.testBit j || d.any (fun ci => ci.b0.testBit j)) := by
 induction d generalizing init with
 | nil => simp
 | cons ci rest ih => simp only [List.foldl_cons,ih,Nat.testBit_or,List.any_cons,Bool.or_assoc]
theorem zU (d : List ColInfo) (init j : Nat) :
   (d.foldl (fun acc ci => acc ||| ci.b1) init).testBit j =
   (init.testBit j || d.any (fun ci => ci.b1.testBit j)) := by
 induction d generalizing init with
 | nil => simp
 | cons ci rest ih => simp only [List.foldl_cons,ih,Nat.testBit_or,List.any_cons,Bool.or_assoc]
def w6 (arcs : Arcs) (ub0 ub1 : List Nat) : Nat -> List (List ColInfo) -> List (List ColInfo)
 | _,[] => []
 | b,d :: rest =>
   (d.filter fun ci =>
     arcs.all fun (a,b') =>
       if b' == b && decide (a < ub0.length) then
         let m0 := ub0.getD a 0
         let m1 := ub1.getD a 0
         (ci.b0 &&& m0 == ci.b0) && (ci.b1 &&& m1 == ci.b1)
       else true) :: w6 arcs ub0 ub1 (b + 1) rest
def qL (arcs : Arcs) (doms : List (List ColInfo)) : List (List ColInfo) :=
 w6 arcs (doms.map vZ) (doms.map vY) 0 doms
def qS {α : Type} : Nat -> List α -> List (Nat × α)
 | _,[] => []
 | k,x :: xs => (k,x) :: qS (k + 1) xs
theorem wY {α : Type} : ∀ {k : Nat} {xs : List α} {v : Nat} {x : α},
 (v,x) ∈ qS k xs -> ∃ j,∃ hj : j < xs.length,v = k + j /\ xs[j]'hj = x
 | _,[],_,_,hm => by cases hm
 | k,a :: as,v,x,hm => by
   rcases List.mem_cons.mp hm with h0 | h1
   · cases h0;exact ⟨0,Nat.zero_lt_succ _,(Nat.add_zero k).symm,rfl⟩
   · obtain ⟨j,hj,hv,hx⟩ := wY h1
     exact ⟨j + 1,Nat.succ_lt_succ hj,by omega,hx⟩
theorem vG {α : Type} : ∀ {k : Nat} {xs : List α} (j : Nat) (hj : j < xs.length),
 (k + j,xs[j]'hj) ∈ qS k xs
 | _,[],_,hj => by cases hj
 | k,a :: as,0,_ => by simp [qS]
 | k,a :: as,j + 1,hj => by
   have h := vG (k := k + 1) j (Nat.lt_of_succ_lt_succ hj)
   have heq : k + 1 + j = k + (j + 1) := by omega
   rw [heq] at h;exact List.mem_cons_of_mem _ h
theorem zZ {α β : Type} {R : α -> β -> Prop} {xs : List α} {ys : List β}
 (h : List.Forall₂ R xs ys) (k : Nat) :
   List.Forall₂ (fun p q => p.1 = q.1 /\ R p.2 q.2) (qS k xs) (qS k ys) := by
 induction h generalizing k with
 | nil => exact List.Forall₂.nil
 | cons hxy _ ih => exact List.Forall₂.cons ⟨rfl,hxy⟩ (ih (k + 1))
theorem yW {α β : Type} {R : α -> β -> Prop} {xs : List α} {ys ys' : List β}
 (h : List.Forall₂ R xs ys) (hp : ys'.Perm ys) :
   ∃ xs',xs'.Perm xs /\ List.Forall₂ R xs' ys' := by
 induction hp generalizing xs with
 | nil => cases h;exact ⟨[],List.Perm.refl _,List.Forall₂.nil⟩
 | cons y _ ih =>
   cases h with
   | cons hxy hrest =>
     obtain ⟨xs',hpx,hfx⟩ := ih hrest;exact ⟨_ :: xs',hpx.cons _,List.Forall₂.cons hxy hfx⟩
 | swap y1 y2 l =>
   cases h with
   | cons h1 hrest =>
     cases hrest with
     | cons h2 htail =>
       exact ⟨_ :: _ :: _,List.Perm.swap _ _ _,List.Forall₂.cons h2 (List.Forall₂.cons h1 htail)⟩
 | trans _ _ ih1 ih2 =>
   obtain ⟨xs1,hp1,hf1⟩ := ih2 h;obtain ⟨xs2,hp2,hf2⟩ := ih1 hf1;exact ⟨xs2,hp2.trans hp1,hf2⟩
def aU (p : Nat × List ColInfo) : List (Nat × List ColInfo) -> List (Nat × List ColInfo)
 | [] => [p]
 | q :: qs => if p.2.length <= q.2.length then p :: q :: qs else q :: aU p qs
def w4 : List (Nat × List ColInfo) -> List (Nat × List ColInfo)
 | [] => []
 | p :: ps => aU p (w4 ps)
theorem bA (p : Nat × List ColInfo) (qs : List (Nat × List ColInfo)) :
   (aU p qs).Perm (p :: qs) := by
 induction qs with
 | nil => exact List.Perm.refl _
 | cons q qs ih =>
   unfold aU;split
   · exact List.Perm.refl _
   · exact (ih.cons q).trans (List.Perm.swap p q qs)
theorem aG (ps : List (Nat × List ColInfo)) : (w4 ps).Perm ps := by
 induction ps with
 | nil => exact List.Perm.refl _
 | cons p ps ih => exact (bA p _).trans (ih.cons p)
def vS (v : Nat) : List (Nat × ColInfo) -> Option ColInfo
 | [] => none
 | (k,ci) :: rest => if k == v then some ci else vS v rest
theorem z8 {v : Nat} {ps : List (Nat × ColInfo)} {ci : ColInfo}
   (h : vS v ps = some ci) : (v,ci) ∈ ps := by
 induction ps with
 | nil => cases h
 | cons p rest ih =>
   rcases p with ⟨k,c⟩;simp only [vS] at h
   split at h
   · rename_i heq;cases h;rw [beq_iff_eq.mp heq];exact List.mem_cons_self
   · exact List.mem_cons_of_mem _ (ih h)
theorem aD {v : Nat} {c : ColInfo} {ps : List (Nat × ColInfo)}
 (hm : (v,c) ∈ ps) (huniq : ∀ c',(v,c') ∈ ps -> c' = c) :
   vS v ps = some c := by
 induction ps with
 | nil => cases hm
 | cons p rest ih =>
   rcases p with ⟨k,c0⟩;simp only [vS]
   split
   · rename_i heq
     have hk : k = v := beq_iff_eq.mp heq;subst hk;congr 1;exact huniq c0 List.mem_cons_self
   · rename_i hne
     rcases List.mem_cons.mp hm with h0 | h1
     · cases h0;simp at hne
     · exact ih h1 (fun c' hc' => huniq c' (List.mem_cons_of_mem _ hc'))
def qX : List (Nat × ColInfo) -> List Nat -> List ProducerOrder.Pair -> List ProducerOrder.Pair
 | [],_,acc => acc
 | p :: rest,cw,acc => qX rest cw (qT (cw.getD p.1 0) p.2.col acc)
theorem aA {ps1 ps2 : List (Nat × ColInfo)} (hp : ps1.Perm ps2) (cw : List Nat)
 {acc : List ProducerOrder.Pair} (hR : ∀ p ∈ ps1,p.2.col.length = acc.length) :
   qX ps1 cw acc = qX ps2 cw acc := by
 induction hp generalizing acc with
 | nil => rfl
 | cons p _ ih =>
   simp only [qX]
   exact ih (fun q hq => by rw [qV];exact hR q (List.mem_cons_of_mem p hq))
 | swap p1 p2 ps =>
   simp only [qX]
   rw [bF (cw.getD p1.1 0) (cw.getD p2.1 0) p1.2.col p2.2.col acc
       (hR p1 (List.mem_cons_of_mem p2 List.mem_cons_self))
       (hR p2 List.mem_cons_self)]
 | trans h1 _ ih1 ih2 =>
   exact (ih1 hR).trans (ih2 (fun q hq => hR q (h1.mem_iff.mpr hq)))
theorem aE {ws : List Nat} {k : Nat} (hk : k < ws.length) :
   ws.drop k = ws.getD k 0 :: ws.drop (k + 1) := by
 induction ws generalizing k with
 | nil => cases hk
 | cons w ws ih =>
   cases k with
   | zero => rfl
   | succ k => exact ih (Nat.lt_of_succ_lt_succ hk)
theorem zG (cis : List ColInfo) (cw : List Nat) :
 ∀ (k : Nat) (acc : List ProducerOrder.Pair),k + cis.length ≤ cw.length →
     qX (qS k cis) cw acc = qQ (cis.map ColInfo.col) (cw.drop k) acc := by
 induction cis with
 | nil => intro k acc _;simp [qS,qX,qQ]
 | cons c cs ih =>
   intro k acc hkl
   have hk : k < cw.length := by simp at hkl;omega
   rw [aE hk];simp only [qS,qX,List.map_cons,qQ];exact ih (k + 1) (qT (cw.getD k 0) c.col acc) (by simp at hkl;omega)
def wG (n : Nat) (ps : List (Nat × ColInfo)) : List (List Nat) :=
 (List.range n).map fun v => match vS v ps with | some ci => ci.col | none => []
def q0 (lo extra : Nat) :
 List (Nat × List ColInfo) -> List (Nat × List ColInfo × Nat × Nat) × Nat × Nat
 | [] => ([],0,0)
 | (v,d) :: ds =>
   let r := q0 lo extra ds
   ((v,d,r.2.1,r.2.2) :: r.1,bC d ||| r.2.1,zH lo extra d + r.2.2)
theorem vJ (ps : List (Nat × ColInfo)) (init j : Nat) :
   (ps.foldl (fun acc p => acc ||| p.2.rmask) init).testBit j =
   (init.testBit j || ps.any (fun p => p.2.rmask.testBit j)) := by
 induction ps generalizing init with
 | nil => simp
 | cons p rest ih => simp only [List.foldl_cons,ih,Nat.testBit_or,List.any_cons,Bool.or_assoc]
theorem vT {lo extra : Nat} {ps : List (Nat × ColInfo)} {doms : List (Nat × List ColInfo)}
 (fit : List.Forall₂ (fun p d => p.1 = d.1 /\ p.2 ∈ d.2) ps doms) {p : Nat × ColInfo} (hp : p ∈ ps) (j : Nat)
   (hbit : p.2.rmask.testBit j = true) : (q0 lo extra doms).2.1.testBit j = true := by
 induction fit with
 | nil => cases hp
 | @cons x d xs ds hx _ ih =>
   rcases d with ⟨vd,dd⟩
   simp only [q0,Nat.testBit_or,Bool.or_eq_true]
   rcases List.mem_cons.mp hp with rfl | hr
   · left;rw [bC,z7,Bool.or_eq_true];exact Or.inr (List.any_eq_true.mpr ⟨p.2,hx.2,hbit⟩)
   · right;exact ih hr
theorem vD {lo extra : Nat} {xs : List (Nat × ColInfo)} {ds : List (Nat × List ColInfo)}
 (fit : List.Forall₂ (fun p d => p.1 = d.1 /\ p.2 ∈ d.2) xs ds) (cov : Nat) :
 q3 lo extra cov ≤
     q3 lo extra (xs.foldl (fun acc p => acc ||| p.2.rmask) cov) + (q0 lo extra ds).2.2 := by
 induction fit generalizing cov with
 | nil => simp [q0]
 | @cons x d xrest drest hx _ ih =>
   rcases d with ⟨vd,dd⟩
   simp only [List.foldl_cons,q0];have h1 := v9 lo extra cov x.2.rmask
   have h2 := ih (cov ||| x.2.rmask)
   have h3 := aI (lo := lo) (extra := extra) hx.2;dsimp only at h3;omega
def yY (arcs : Arcs) (v : Nat) (ci : ColInfo) (past : List (Nat × ColInfo)) : Bool :=
 match arcs with
 | [] => true
 | _ => arcs.all fun (a,b) =>
   if a == v then
     match vS b past with
     | none => true
     | some pb => (pb.b0 &&& ci.b0) == pb.b0 && (pb.b1 &&& ci.b1) == pb.b1
   else if b == v then
     match vS a past with
     | none => true
     | some pa => (ci.b0 &&& pa.b0) == ci.b0 && (ci.b1 &&& pa.b1) == ci.b1
   else true
def fastWalk (arcs : Arcs) (useSp : Bool) (fullMask lo extra : Nat) (finish : List (Nat × ColInfo) -> Bool) :
 List (Nat × List ColInfo × Nat × Nat) -> List (Nat × ColInfo) -> Nat -> Nat -> Nat -> Nat -> Nat -> Bool
 | [],past,cov,_,_,_,_ =>
   if (cov &&& fullMask) != fullMask then true else finish past
 | (v,dom,remMask,remPop) :: rest,past,cov,cp1,cp2,tb0,tb1 =>
   dom.all fun ci =>
     if !yY arcs v ci past then true
     else
       let ncov := cov ||| ci.rmask
       if ((ncov ||| remMask) &&& fullMask) != fullMask then true
       else if decide (remPop < extra) && decide (remPop < q3 lo extra ncov) then true
       else if useSp && ci.crit then
         let ncp1 := cp1 &&& ci.p1;let ncp2 := cp2 &&& ci.p2
         if !hasTwoBits (ncp1 ||| ncp2) then true
         else if useSp && ci.sat then
           let ntb0 := tb0 &&& ci.b0;let ntb1 := tb1 &&& ci.b1
           if !w9 ntb0 ntb1 then true
           else fastWalk arcs useSp fullMask lo extra finish rest ((v,ci) :: past) ncov ncp1 ncp2 ntb0 ntb1
         else fastWalk arcs useSp fullMask lo extra finish rest ((v,ci) :: past) ncov ncp1 ncp2 tb0 tb1
       else if useSp && ci.sat then
         let ntb0 := tb0 &&& ci.b0;let ntb1 := tb1 &&& ci.b1
         if !w9 ntb0 ntb1 then true
         else fastWalk arcs useSp fullMask lo extra finish rest ((v,ci) :: past) ncov cp1 cp2 ntb0 ntb1
       else fastWalk arcs useSp fullMask lo extra finish rest ((v,ci) :: past) ncov cp1 cp2 tb0 tb1
theorem qM {cb ca: List Nat} {R: Nat}
 (hlb: cb.length=R) (hla: ca.length=R)
 (hzip: (cb.zip ca).all (fun (x,y)=>x&&&y==x)=true) (bit: Nat) :
 qF (fun x=>x.testBit bit) cb&&&qF (fun x=>x.testBit bit) ca =
   qF (fun x=>x.testBit bit) cb:= by
 apply wM;intro j hj
 rw [qA] at hj ⊢
 split at hj
 · rename_i hlt
   have hlt': j < ca.length:= by omega
   rw [if_pos hlt']
   have hmem: (cb[j]'hlt,ca[j]'hlt')∈cb.zip ca:= by
     rw [List.mem_iff_getElem];exact ⟨j,by simp [hlt,hlt'],by simp⟩
   have heq:=beq_iff_eq.mp (List.all_eq_true.mp hzip _ hmem);rw [List.getD_eq_getElem _ _ hlt] at hj;rw [List.getD_eq_getElem _ _ hlt']
   have htb: (cb[j]'hlt&&&ca[j]'hlt').testBit bit=(cb[j]'hlt).testBit bit:=congrArg (·.testBit bit) heq
   rw [Nat.testBit_and,hj,Bool.true_and] at htb;exact htb
 · cases hj
theorem yX {n u R lo extra : Nat} {arcs : Arcs} {finish : List (Nat × ColInfo) -> Bool}
 {aC : List ColInfo} {aP : List (Nat × ColInfo)}
 (hloR : lo + extra = R) (hL : aC.length = n)
 (hP : aP.Perm (qS 0 aC))
 (hM : ∀ v (hv : v < n),aC[v]'(hL ▸ hv) = q7 n u arcs v (aC[v]'(hL ▸ hv)).col)
 (hR : ∀ ci ∈ aC,ci.col.length = R)
 (harcs : h4 arcs (aC.map ColInfo.col) = true)
 (hne : h8 R (aC.map ColInfo.col) = true)
 (hsh : gQ n u arcs (aC.map ColInfo.col) = true)
 (htch : h5 n u arcs (aC.map ColInfo.col) = true) :
 ∀ {past tail : List (Nat × ColInfo)} {doms : List (Nat × List ColInfo)} {cov cp1 cp2 tb0 tb1 : Nat},
 past.reverse ++ tail = aP →
 List.Forall₂ (fun p d => p.1 = d.1 /\ p.2 ∈ d.2) tail doms →
 (∀ p ∈ past,∀ j,p.2.rmask.testBit j = true -> cov.testBit j = true) →
 (∀ j < R,(∀ p ∈ past,(decide (0 < spare n u) && p.2.crit) = true -> p.2.p1.testBit j = true) -> cp1.testBit j = true) →
 (∀ j < R,(∀ p ∈ past,(decide (0 < spare n u) && p.2.crit) = true -> p.2.p2.testBit j = true) -> cp2.testBit j = true) →
 (∀ j < R,(∀ p ∈ past,(decide (0 < spare n u) && p.2.sat) = true -> p.2.b0.testBit j = true) -> tb0.testBit j = true) →
 (∀ j < R,(∀ p ∈ past,(decide (0 < spare n u) && p.2.sat) = true -> p.2.b1.testBit j = true) -> tb1.testBit j = true) →
 fastWalk arcs (decide (0 < spare n u)) ((1 <<< R) - 1) lo extra finish (q0 lo extra doms).1 past cov cp1 cp2 tb0 tb1 = true →
     ∃ res : List (Nat × ColInfo),res.Perm (qS 0 aC) /\ finish res = true := by
 have hPm : ∀ p ∈ aP,∃ hv : p.1 < n,aC[p.1]'(hL ▸ hv) = p.2 := by
   intro ⟨k,c⟩ hm;obtain ⟨j,hj,hk,hc⟩ := wY (hP.mem_iff.mp hm)
   have hkj : k = j := by omega
   subst hkj;exact ⟨hL ▸ hj,hc⟩
 intro past tail doms cov cp1 cp2 tb0 tb1 hS hfit hcov hcp1 hcp2 htb0 htb1 ok
 induction hfit generalizing past cov cp1 cp2 tb0 tb1 with
 | nil =>
   have hrev : past.reverse = aP := by simpa using hS
   have hCF : (cov &&& ((1 <<< R) - 1)) = (1 <<< R) - 1 := by
     apply vX;intro j hj;have hrow := List.all_eq_true.mp hne j (List.mem_range.mpr hj);obtain ⟨c,hc,hnz⟩ := List.any_eq_true.mp hrow;rw [List.mem_map] at hc;obtain ⟨ci,hci,rfl⟩ := hc;obtain ⟨k,hk,heq⟩ := List.getElem_of_mem hci;have hlen : ci.col.length = R := hR ci hci
     have hrm : ci.rmask = qF (· != 0) ci.col := by
       have := hM k (hL ▸ hk);rw [heq] at this;exact congrArg ColInfo.rmask this
     have hkp : (k,ci) ∈ past := by
       have h1 : (0 + k,aC[k]'hk) ∈ qS 0 aC := vG (k := 0) k hk;have h2 : (k,ci) ∈ aP := hP.mem_iff.mpr (by simpa [heq] using h1);rw [<- hrev] at h2;exact List.mem_reverse.mp h2
     apply hcov (k,ci) hkp j;rw [hrm,qA,if_pos (by omega)];exact hnz
   simp only [q0,fastWalk,hCF,bne_self_eq_false,Bool.false_eq_true,ite_false] at ok;exact ⟨past,(List.reverse_perm past).symm.trans (hrev ▸ hP),ok⟩
 | @cons p d xs ds hx hfit ih =>
   rcases p with ⟨v,x⟩;rcases d with ⟨vd,dd⟩
   have hvd : vd = v := hx.1.symm;subst vd;simp only [q0,fastWalk] at ok;have hstep := List.all_eq_true.mp ok x hx.2;have hvx_all : (v,x) ∈ aP := hS ▸ List.mem_append_right _ List.mem_cons_self;obtain ⟨hv_lt,hx_eq⟩ := hPm (v,x) hvx_all
   have hAS : yY arcs v x past = true := by
     unfold yY
     cases harcs_eq : arcs with
     | nil => rfl
     | cons a0 as0 =>
       dsimp only;rw [<- harcs_eq];apply List.all_eq_true.mpr;intro ⟨a,b⟩ hab;dsimp only;have hpair := List.all_eq_true.mp harcs (a,b) hab;dsimp only at hpair
       have get_col : ∀ k (hk : k < n),(aC.map ColInfo.col).getD k [] = (aC[k]'(hL ▸ hk)).col := by
         intro k hk
         have hk2 : k < (aC.map ColInfo.col).length := by simp [hL,hk]
         rw [List.getD_eq_getElem _ _ hk2,List.getElem_map]
       split
       · rename_i h1
         have ha_eq : a = v := beq_iff_eq.mp h1;rw [ha_eq] at hpair
         cases hfc : vS b past with
         | none => rfl
         | some pb =>
           have hpb_all : (b,pb) ∈ aP := hS ▸ List.mem_append_left _ (List.mem_reverse.mpr (z8 hfc));obtain ⟨hb_lt,hpb_eq⟩ := hPm (b,pb) hpb_all;dsimp only at hpb_eq hx_eq ⊢;rw [<- hpb_eq,← hx_eq];rw [get_col b hb_lt,get_col v hv_lt] at hpair
           have hb0 := congrArg ColInfo.b0 (hM b hb_lt);have ha0 := congrArg ColInfo.b0 (hM v hv_lt);have hb1 := congrArg ColInfo.b1 (hM b hb_lt);have ha1 := congrArg ColInfo.b1 (hM v hv_lt);rw [hb0,ha0,hb1,ha1,q7,q7];dsimp only;have hlb : (aC[b]'(hL ▸ hb_lt)).col.length = R := hR _ (List.getElem_mem _)
           have hla : (aC[v]'(hL ▸ hv_lt)).col.length = R := hR _ (List.getElem_mem _);rw [qM hlb hla hpair 0,qM hlb hla hpair 1];simp
       · split
         · rename_i _ h2
           have hb_eq : b = v := beq_iff_eq.mp h2;rw [hb_eq] at hpair
           cases hfc : vS a past with
           | none => rfl
           | some pa =>
             have hpa_all : (a,pa) ∈ aP := hS ▸ List.mem_append_left _ (List.mem_reverse.mpr (z8 hfc));obtain ⟨ha_lt,hpa_eq⟩ := hPm (a,pa) hpa_all;dsimp only at hpa_eq hx_eq ⊢;rw [<- hpa_eq,← hx_eq];rw [get_col v hv_lt,get_col a ha_lt] at hpair
             have hb0 := congrArg ColInfo.b0 (hM v hv_lt);have ha0 := congrArg ColInfo.b0 (hM a ha_lt);have hb1 := congrArg ColInfo.b1 (hM v hv_lt);have ha1 := congrArg ColInfo.b1 (hM a ha_lt);rw [hb0,ha0,hb1,ha1,q7,q7];dsimp only;have hlb : (aC[v]'(hL ▸ hv_lt)).col.length = R := hR _ (List.getElem_mem _)
             have hla : (aC[a]'(hL ▸ ha_lt)).col.length = R := hR _ (List.getElem_mem _);rw [qM hlb hla hpair 0,qM hlb hla hpair 1];simp
         · rfl
   simp only [hAS,Bool.not_true,Bool.false_eq_true,ite_false] at hstep
   have hncov : ∀ p ∈ ((v,x) :: past),∀ j,p.2.rmask.testBit j = true -> (cov ||| x.rmask).testBit j = true := by
     intro p hp j hbit;rw [Nat.testBit_or,Bool.or_eq_true]
     rcases List.mem_cons.mp hp with rfl | hpr
     · exact Or.inr hbit
     · exact Or.inl (hcov p hpr j hbit)
   have hS' : ((v,x) :: past).reverse ++ xs = aP := by
     simpa [List.reverse_cons,List.append_assoc] using hS
   have hfull1 : (((cov ||| x.rmask) ||| (q0 lo extra ds).2.1) &&& ((1 <<< R) - 1)) = (1 <<< R) - 1 := by
     apply vX;intro j hj;rw [Nat.testBit_or,Bool.or_eq_true];have hrow := List.all_eq_true.mp hne j (List.mem_range.mpr hj);obtain ⟨c,hc,hnz⟩ := List.any_eq_true.mp hrow;rw [List.mem_map] at hc;obtain ⟨ci,hci,rfl⟩ := hc;obtain ⟨k,hk,heq⟩ := List.getElem_of_mem hci;have hlen : ci.col.length = R := hR ci hci
     have hrm : ci.rmask = qF (· != 0) ci.col := by
       have := hM k (hL ▸ hk);rw [heq] at this;exact congrArg ColInfo.rmask this
     have hbit : ci.rmask.testBit j = true := by rw [hrm,qA,if_pos (by omega)];exact hnz
     have hkp : (k,ci) ∈ ((v,x) :: past).reverse ++ xs := by
       rw [hS'];exact hP.mem_iff.mpr (by simpa [heq] using vG (k := 0) k hk)
     rcases List.mem_append.mp hkp with hp' | ht
     · left;exact hncov (k,ci) (List.mem_reverse.mp hp') j hbit
     · right;exact vT (lo := lo) (extra := extra) hfit ht j hbit
   simp only [hfull1,bne_self_eq_false,Bool.false_eq_true,ite_false] at hstep
   have hpop_ok : q3 lo extra (cov ||| x.rmask) <= (q0 lo extra ds).2.2 := by
     have hb := vD (lo := lo) (extra := extra) hfit (cov ||| x.rmask)
     have hz : q3 lo extra (xs.foldl (fun acc p => acc ||| p.2.rmask) (cov ||| x.rmask)) = 0 := by
       apply qP;intro j hj
       have hjR : lo + j < R := by omega
       have hrow := List.all_eq_true.mp hne (lo + j) (List.mem_range.mpr hjR);obtain ⟨c,hc,hnz⟩ := List.any_eq_true.mp hrow;rw [List.mem_map] at hc;obtain ⟨ci,hci,rfl⟩ := hc;obtain ⟨k,hk,heq⟩ := List.getElem_of_mem hci;have hlen : ci.col.length = R := hR ci hci
       have hrm : ci.rmask = qF (· != 0) ci.col := by
         have := hM k (hL ▸ hk);rw [heq] at this;exact congrArg ColInfo.rmask this
       have hbit : ci.rmask.testBit (lo + j) = true := by rw [hrm,qA,if_pos (by omega)];exact hnz
       have hkp : (k,ci) ∈ ((v,x) :: past).reverse ++ xs := by
         rw [hS'];exact hP.mem_iff.mpr (by simpa [heq] using vG (k := 0) k hk)
       rw [vJ,Bool.or_eq_true]
       rcases List.mem_append.mp hkp with hp' | ht
       · left;exact hncov (k,ci) (List.mem_reverse.mp hp') (lo + j) hbit
       · right;exact List.any_eq_true.mpr ⟨(k,ci),ht,hbit⟩
     omega
   have hnp : decide ((q0 lo extra ds).2.2 < q3 lo extra (cov ||| x.rmask)) = false := decide_eq_false (by omega)
   simp only [hnp,Bool.and_false,Bool.false_eq_true,ite_false] at hstep
   have hRE : ((aC.map ColInfo.col).head?.getD []).length = R := by
     cases hc : aC with
     | nil => rw [hc] at hL;simp at hL;omega
     | cons c0 cs => simp [hR c0 (hc ▸ List.mem_cons_self)]
   have mI : ∀ p ∈ ((v,x) :: past),∃ k,∃ hk : k < n,aC[k]'(hL ▸ hk) = p.2 := by
     intro p hp;have hmem : p ∈ aP := hS' ▸ List.mem_append_left xs (List.mem_reverse.mpr hp);obtain ⟨hk,heq⟩ := hPm p hmem;exact ⟨p.1,hk,heq⟩
   have hSB : ∀ {cp1' cp2' : Nat},
       (∀ j < R,(∀ p ∈ ((v,x) :: past),(decide (0 < spare n u) && p.2.crit) = true -> p.2.p1.testBit j = true) -> cp1'.testBit j = true) →
       (∀ j < R,(∀ p ∈ ((v,x) :: past),(decide (0 < spare n u) && p.2.crit) = true -> p.2.p2.testBit j = true) -> cp2'.testBit j = true) →
       (if (decide (0 < spare n u) && x.sat) = true then
         if !w9 (tb0 &&& x.b0) (tb1 &&& x.b1) then true
         else fastWalk arcs (decide (0 < spare n u)) ((1 <<< R) - 1) lo extra finish (q0 lo extra ds).1 ((v,x) :: past)
                (cov ||| x.rmask) cp1' cp2' (tb0 &&& x.b0) (tb1 &&& x.b1)
        else fastWalk arcs (decide (0 < spare n u)) ((1 <<< R) - 1) lo extra finish (q0 lo extra ds).1 ((v,x) :: past)
               (cov ||| x.rmask) cp1' cp2' tb0 tb1) = true →
       ∃ res : List (Nat × ColInfo),res.Perm (qS 0 aC) /\ finish res = true := by
     intro cp1' cp2' hcp1' hcp2' hbr
     by_cases hxs : (decide (0 < spare n u) && x.sat) = true
     · rw [if_pos hxs] at hbr
       have hntb0 : ∀ j < R,(∀ p ∈ ((v,x) :: past),(decide (0 < spare n u) && p.2.sat) = true -> p.2.b0.testBit j = true) →
           (tb0 &&& x.b0).testBit j = true := by
         intro j hj hall
         rw [Nat.testBit_and,htb0 j hj (fun p hp h => hall p (List.mem_cons_of_mem _ hp) h),
             hall (v,x) List.mem_cons_self hxs];rfl
       have hntb1 : ∀ j < R,(∀ p ∈ ((v,x) :: past),(decide (0 < spare n u) && p.2.sat) = true -> p.2.b1.testBit j = true) →
           (tb1 &&& x.b1).testBit j = true := by
         intro j hj hall
         rw [Nat.testBit_and,htb1 j hj (fun p hp h => hall p (List.mem_cons_of_mem _ hp) h),
             hall (v,x) List.mem_cons_self hxs];rfl
       have htok : w9 (tb0 &&& x.b0) (tb1 &&& x.b1) = true := by
         have hsp : decide (0 < spare n u) = true := (Bool.and_eq_true _ _).mp hxs |>.1
         have hxsat : x.sat = true := (Bool.and_eq_true _ _).mp hxs |>.2
         have htch_n := List.all_eq_true.mp htch n (List.mem_range.mpr (Nat.lt_succ_self n));simp only [Bool.or_eq_true,decide_eq_true_eq] at htch_n
         have hXT : v ∈ gC n u arcs (aC.map ColInfo.col) n := by
           simp only [gC,List.mem_filter,List.mem_range,Bool.and_eq_true]
           refine ⟨hv_lt,?_,by simp [eU,hsp]⟩
           have hmk := hM v hv_lt;rw [hx_eq] at hmk;have hst := congrArg ColInfo.sat hmk;rw [hst,q7] at hxsat;dsimp only at hxsat;rw [Bool.and_eq_true,Nat.ble_eq] at hxsat
           have hcE : (aC.map ColInfo.col).getD v [] = x.col := by
             have h2 : v < (aC.map ColInfo.col).length := by simp [hL,hv_lt]
             rw [List.getD_eq_getElem _ _ h2,List.getElem_map,hx_eq]
           rw [hcE];simp [hxsat.1,hxsat.2]
         have hNT : (gC n u arcs (aC.map ColInfo.col) n).isEmpty = false :=
           List.isEmpty_eq_false_iff_exists_mem.mpr ⟨v,hXT⟩
         rcases htch_n with hemp | ⟨i,a,j,b,hne_ij,hi,hj⟩
         · rw [hNT] at hemp;cases hemp
         · have hiR : i.val < R := hRE ▸ i.isLt
           have hjR : j.val < R := hRE ▸ j.isLt
           have cTg : ∀ p ∈ ((v,x) :: past),(decide (0 < spare n u) && p.2.sat) = true →
               ∃ k,∃ hk : k < n,aC[k]'(hL ▸ hk) = p.2 /\ k ∈ gC n u arcs (aC.map ColInfo.col) n := by
             intro p hp hcs;obtain ⟨k,hk,heq⟩ := mI p hp;have hmk := hM k hk;rw [heq] at hmk;have hst := congrArg ColInfo.sat hmk;have hcs2 := ((Bool.and_eq_true _ _).mp hcs).2;rw [hst,q7] at hcs2;dsimp only at hcs2;rw [Bool.and_eq_true,Nat.ble_eq] at hcs2
             have hcE : (aC.map ColInfo.col).getD k [] = p.2.col := by
               have h2 : k < (aC.map ColInfo.col).length := by simp [hL,hk]
               rw [List.getD_eq_getElem _ _ h2,List.getElem_map,heq]
             refine ⟨k,hk,heq,?_⟩
             simp only [gC,List.mem_filter,List.mem_range,Bool.and_eq_true]
             refine ⟨hk,?_,by simp [eU,hsp]⟩
             rw [hcE];simp [hcs2.1,hcs2.2]
           have touch0 : ∀ r (hr : r < R),
               gH (gC n u arcs (aC.map ColInfo.col) n) (aC.map ColInfo.col) r false = true →
               (tb0 &&& x.b0).testBit r = true := by
             intro r hr hp;apply hntb0 r hr;intro p hpm hcs;obtain ⟨k,hk,heq,hkg⟩ := cTg p hpm hcs;have hmk := hM k hk;rw [heq] at hmk;have hb0 := congrArg ColInfo.b0 hmk;have hlen := hR p.2 (heq ▸ List.getElem_mem (hL ▸ hk))
             have hcE : (aC.map ColInfo.col).getD k [] = p.2.col := by
               have h2 : k < (aC.map ColInfo.col).length := by simp [hL,hk]
               rw [List.getD_eq_getElem _ _ h2,List.getElem_map,heq]
             rw [hb0,q7];dsimp only;rw [qA,if_pos (by omega)];have := List.all_eq_true.mp hp k hkg;rw [hcE] at this;exact this
           have touch1 : ∀ r (hr : r < R),
               gH (gC n u arcs (aC.map ColInfo.col) n) (aC.map ColInfo.col) r true = true →
               (tb1 &&& x.b1).testBit r = true := by
             intro r hr hp;apply hntb1 r hr;intro p hpm hcs;obtain ⟨k,hk,heq,hkg⟩ := cTg p hpm hcs;have hmk := hM k hk;rw [heq] at hmk;have hb1 := congrArg ColInfo.b1 hmk;have hlen := hR p.2 (heq ▸ List.getElem_mem (hL ▸ hk))
             have hcE : (aC.map ColInfo.col).getD k [] = p.2.col := by
               have h2 : k < (aC.map ColInfo.col).length := by simp [hL,hk]
               rw [List.getD_eq_getElem _ _ h2,List.getElem_map,heq]
             rw [hb1,q7];dsimp only;rw [qA,if_pos (by omega)];have := List.all_eq_true.mp hp k hkg;rw [hcE] at this;exact this
           cases a <;> cases b
           · exact zO (Fin.val_ne_of_ne (hne_ij.resolve_right (by decide))) (touch0 i.val hiR hi) (touch0 j.val hjR hj)
           · exact y4 (touch0 i.val hiR hi) (touch1 j.val hjR hj)
           · exact y4 (touch0 j.val hjR hj) (touch1 i.val hiR hi)
           · exact zD (Fin.val_ne_of_ne (hne_ij.resolve_right (by decide))) (touch1 i.val hiR hi) (touch1 j.val hjR hj)
       simp only [htok,Bool.not_true,Bool.false_eq_true,ite_false] at hbr;exact ih hS' hncov hcp1' hcp2' hntb0 hntb1 hbr
     · rw [if_neg hxs] at hbr
       exact ih hS' hncov hcp1' hcp2'
         (fun j hj hall => htb0 j hj (fun p hp h => hall p (List.mem_cons_of_mem _ hp) h))
         (fun j hj hall => htb1 j hj (fun p hp h => hall p (List.mem_cons_of_mem _ hp) h))
         hbr
   by_cases hxc : (decide (0 < spare n u) && x.crit) = true
   · rw [if_pos hxc] at hstep
     have hncp1 : ∀ j < R,(∀ p ∈ ((v,x) :: past),(decide (0 < spare n u) && p.2.crit) = true -> p.2.p1.testBit j = true) →
         (cp1 &&& x.p1).testBit j = true := by
       intro j hj hall
       rw [Nat.testBit_and,hcp1 j hj (fun p hp h => hall p (List.mem_cons_of_mem _ hp) h),
           hall (v,x) List.mem_cons_self hxc];rfl
     have hncp2 : ∀ j < R,(∀ p ∈ ((v,x) :: past),(decide (0 < spare n u) && p.2.crit) = true -> p.2.p2.testBit j = true) →
         (cp2 &&& x.p2).testBit j = true := by
       intro j hj hall
       rw [Nat.testBit_and,hcp2 j hj (fun p hp h => hall p (List.mem_cons_of_mem _ hp) h),
           hall (v,x) List.mem_cons_self hxc];rfl
     have htwo : hasTwoBits ((cp1 &&& x.p1) ||| (cp2 &&& x.p2)) = true := by
       have hsp : decide (0 < spare n u) = true := (Bool.and_eq_true _ _).mp hxc |>.1
       have hxcrit : x.crit = true := (Bool.and_eq_true _ _).mp hxc |>.2
       have hsh_n := List.all_eq_true.mp hsh n (List.mem_range.mpr (Nat.lt_succ_self n));simp only [Bool.or_eq_true,decide_eq_true_eq] at hsh_n
       have hXC : v ∈ fO n u arcs (aC.map ColInfo.col) n := by
         simp only [fO,List.mem_filter,List.mem_range,Bool.and_eq_true]
         refine ⟨hv_lt,?_,by simp [eU,hsp]⟩
         have hmk := hM v hv_lt;rw [hx_eq] at hmk;have hcr := congrArg ColInfo.crit hmk;rw [hcr,q7] at hxcrit;dsimp only at hxcrit;rw [Bool.and_eq_true,Nat.ble_eq] at hxcrit
         have hcE : (aC.map ColInfo.col).getD v [] = x.col := by
           have h2 : v < (aC.map ColInfo.col).length := by simp [hL,hv_lt]
           rw [List.getD_eq_getElem _ _ h2,List.getElem_map,hx_eq]
         rw [jP,hcE];simp [hxcrit.1,hxcrit.2]
       have hNC : (fO n u arcs (aC.map ColInfo.col) n).isEmpty = false :=
         List.isEmpty_eq_false_iff_exists_mem.mpr ⟨v,hXC⟩
       rcases hsh_n with hemp | ⟨i,j,hne_ij,hi,hj⟩
       · rw [hNC] at hemp;cases hemp
       · have hiR : i.val < R := hRE ▸ i.isLt
         have hjR : j.val < R := hRE ▸ j.isLt
         have pI : ∀ r (hr : r < R),
             gA (fO n u arcs (aC.map ColInfo.col) n) (aC.map ColInfo.col) r = true →
             ((cp1 &&& x.p1) ||| (cp2 &&& x.p2)).testBit r = true := by
           intro r hr hp;simp only [gA,List.any_cons,List.any_nil,Bool.or_false,Bool.or_eq_true,List.all_eq_true] at hp;rw [Nat.testBit_or,Bool.or_eq_true]
           have cCg : ∀ p ∈ ((v,x) :: past),(decide (0 < spare n u) && p.2.crit) = true →
               ∃ k,∃ hk : k < n,aC[k]'(hL ▸ hk) = p.2 /\ k ∈ fO n u arcs (aC.map ColInfo.col) n := by
             intro p hpm hcc;obtain ⟨k,hk,heq⟩ := mI p hpm;have hmk := hM k hk;rw [heq] at hmk;have hcr := congrArg ColInfo.crit hmk;have hcc2 := ((Bool.and_eq_true _ _).mp hcc).2;rw [hcr,q7] at hcc2;dsimp only at hcc2;rw [Bool.and_eq_true,Nat.ble_eq] at hcc2
             have hcE : (aC.map ColInfo.col).getD k [] = p.2.col := by
               have h2 : k < (aC.map ColInfo.col).length := by simp [hL,hk]
               rw [List.getD_eq_getElem _ _ h2,List.getElem_map,heq]
             refine ⟨k,hk,heq,?_⟩
             simp only [fO,List.mem_filter,List.mem_range,Bool.and_eq_true]
             refine ⟨hk,?_,by simp [eU,hsp]⟩
             rw [jP,hcE];simp [hcc2.1,hcc2.2]
           rcases hp with h1 | h2
           · left;apply hncp1 r hr;intro p hpm hcc
             obtain ⟨k,hk,heq,hkg⟩ := cCg p hpm hcc;have hmk := hM k hk;rw [heq] at hmk;have hp1 := congrArg ColInfo.p1 hmk;have hlen := hR p.2 (heq ▸ List.getElem_mem (hL ▸ hk))
             have hcE : (aC.map ColInfo.col).getD k [] = p.2.col := by
               have h2 : k < (aC.map ColInfo.col).length := by simp [hL,hk]
               rw [List.getD_eq_getElem _ _ h2,List.getElem_map,heq]
             rw [hp1,q7];dsimp only;rw [qA,if_pos (by omega)];have := h1 k hkg;rwa [hcE] at this
           · right;apply hncp2 r hr;intro p hpm hcc
             obtain ⟨k,hk,heq,hkg⟩ := cCg p hpm hcc;have hmk := hM k hk;rw [heq] at hmk;have hp2 := congrArg ColInfo.p2 hmk;have hlen := hR p.2 (heq ▸ List.getElem_mem (hL ▸ hk))
             have hcE : (aC.map ColInfo.col).getD k [] = p.2.col := by
               have h2 : k < (aC.map ColInfo.col).length := by simp [hL,hk]
               rw [List.getD_eq_getElem _ _ h2,List.getElem_map,heq]
             rw [hp2,q7];dsimp only;rw [qA,if_pos (by omega)];have := h2 k hkg;rwa [hcE] at this
         exact vQ (Fin.val_ne_of_ne hne_ij) (pI i.val hiR hi) (pI j.val hjR hj)
     simp only [htwo,Bool.not_true,Bool.false_eq_true,ite_false] at hstep;exact hSB hncp1 hncp2 hstep
   · rw [if_neg hxc] at hstep
     exact hSB
       (fun j hj hall => hcp1 j hj (fun p hp h => hall p (List.mem_cons_of_mem _ hp) h))
       (fun j hj hall => hcp2 j hj (fun p hp h => hall p (List.mem_cons_of_mem _ hp) h))
       hstep
theorem zJ {v: Nat} {rows: List Constraint} {k: Nat} {c: List Nat}
   (hc: c∈column v rows k): c.length=rows.length:= by
 induction rows generalizing k c with
 | nil=>simp [column] at hc;subst hc;rfl
 | cons r more ih =>
   simp only [column,List.mem_flatMap] at hc;obtain ⟨x,_,hx⟩:=hc
   split at hx
   · simp only [List.mem_map] at hx
     obtain ⟨c',hc',rfl⟩:=hx;simp [ih hc']
   · cases hx
private structure R0 where
 c : List Nat
 r : Nat
 p1 : Nat
 p2 : Nat
 b0 : Nat
 b1 : Nat
 pc : Nat
 us : Nat
def rC (x : Nat) (z : R0) : R0 := match x with
 | 0 => ⟨0::z.c,2*z.r,2*z.p1,2*z.p2,2*z.b0,2*z.b1,z.pc,z.us⟩
 | 1 => ⟨1::z.c,1+2*z.r,1+2*z.p1,2*z.p2,1+2*z.b0,2*z.b1,1+z.pc,1+z.us⟩
 | 2 => ⟨2::z.c,1+2*z.r,2*z.p1,1+2*z.p2,2*z.b0,1+2*z.b1,1+z.pc,1+z.us⟩
 | _ => ⟨3::z.c,1+2*z.r,2*z.p1,2*z.p2,1+2*z.b0,1+2*z.b1,z.pc,1+z.us⟩
def mR0 (q : List Nat) : R0 :=
 ⟨q,qF (· != 0) q,qF (· == 1) q,qF (· == 2) q,qF (fun x => x.testBit 0) q,qF (fun x => x.testBit 1) q,gO q,used q⟩
def rNz (a1 a2 a3 : Bool) (z : R0) : List R0 :=
 (if a1 then [rC 1 z] else [])++(if a2 then [rC 2 z] else [])++(if a3 then [rC 3 z] else [])
def rSh (v : Nat) : List Constraint -> Nat -> List R0
 | [],_ => [⟨[],0,0,0,0,0,0,0⟩]
 | c::m,0 => if allows c v 0 then (rSh v m 0).map (rC 0) else []
 | c::m,k+1 =>
   let a1:=allows c v 1;let a2:=allows c v 2;let a3:=allows c v 3
   (if allows c v 0 then (rSh v m (k+1)).map (rC 0) else [])++(if a1||a2||a3 then (rSh v m k).flatMap (rNz a1 a2 a3) else [])
def cCF (n u : Nat) (arcs : Arcs) (v : Nat) (rs : List Constraint) (k : Nat) : List ColInfo :=
 let br:= !u.testBit v;let cap:=eO n u arcs v
 (rSh v rs k).map fun z => ⟨z.c,z.r,z.p1,z.p2,z.b0,z.b1,br&&Nat.ble cap z.pc,br&&Nat.ble cap z.us⟩
theorem cZ {v : Nat} {rs : List Constraint} : ∀ {k : Nat} {q : List Nat},q ∈ column v rs k -> mR0 q ∈ rSh v rs k := by
 induction rs with
 | nil => intro k q hq;simp only [column,List.mem_singleton] at hq;subst hq;simp [rSh,mR0,qF,gO,used]
 | cons c m ih =>
   intro k q hq;simp only [column,List.mem_flatMap] at hq;obtain ⟨x,hx,hs⟩:=hq
   have hx4 : x=0∨x=1∨x=2∨x=3 := by simp only [List.mem_range] at hx;omega
   cases k with
   | zero =>
     rcases hx4 with rfl|rfl|rfl|rfl
     · simp only [beq_self_eq_true,Bool.true_or,Bool.and_true] at hs
       split at hs
       · rename_i h0;simp only [rSh,h0,ite_true,List.mem_map] at hs ⊢;obtain ⟨tl,htl,rfl⟩:=hs;exact ⟨mR0 tl,ih htl,by simp [rC,mR0,qF,gO,used]⟩
       · cases hs
     all_goals simp at hs
   | succ k1 =>
     rw [rSh,List.mem_append]
     rcases hx4 with rfl|rfl|rfl|rfl
     · left;simp only [beq_self_eq_true,Bool.true_or,Bool.and_true] at hs
       split at hs
       · rename_i h0;simp only [h0,ite_true,List.mem_map] at hs ⊢;obtain ⟨tl,htl,rfl⟩:=hs;exact ⟨mR0 tl,ih htl,by simp [rC,mR0,qF,gO,used]⟩
       · cases hs
     all_goals
       right;split at hs
       · rename_i hc;have ha:=(Bool.and_eq_true _ _ |>.mp hc).1
         simp only [ha,Bool.true_or,Bool.or_true,ite_true,List.mem_flatMap,List.mem_map] at hs ⊢;obtain ⟨tl,htl,rfl⟩:=hs
         exact ⟨mR0 tl,ih htl,by simp [rNz,rC,mR0,qF,gO,used];repeat' (first|constructor|decide|omega)⟩
       · cases hs
theorem e0 {n u v k : Nat} {arcs : Arcs} {rs : List Constraint} {q : List Nat} (h : q ∈ column v rs k) : q7 n u arcs v q ∈ cCF n u arcs v rs k :=
 List.mem_map.mpr ⟨mR0 q,cZ h,rfl⟩
def q8 (n u: Nat) (arcs: Arcs) (rows: List Constraint) (caps: List (Nat×Nat)): List (List ColInfo) :=
 caps.map fun vk=>cCF n u arcs vk.1 rows vk.2
theorem yE {n u: Nat} {arcs: Arcs} {rows: List Constraint}
 {caps: List (Nat×Nat)} {cols: List (List Nat)} (h: cols∈gT rows caps) :
 ∃ cis: List ColInfo,∃ hlen: cis.length=caps.length,
 cis.map ColInfo.col=cols ∧
 (∀ i (hi: i < caps.length),cis[i]'(hlen▸hi)=q7 n u arcs (caps[i]'hi).1 (cis[i]'(hlen▸hi)).col) ∧
 (∀ ci∈cis,ci.col.length=rows.length) ∧
     List.Forall₂ (·∈·) cis (q8 n u arcs rows caps):= by
 induction caps generalizing cols with
 | nil =>
   simp only [gT,List.mem_singleton] at h;subst h
   exact ⟨[],rfl,rfl,(fun _ hi=>by cases hi),(fun _ hc=>by cases hc),List.Forall₂.nil⟩
 | cons vk rest ih =>
   simp only [gT,List.mem_flatMap,List.mem_map] at h;obtain ⟨col,hcol,cs,hcs,rfl⟩:=h;obtain ⟨cis,hlen,hmap,hmk,hR,hfit⟩:=ih hcs
   let ci0:=q7 n u arcs vk.1 col
   refine ⟨ci0::cis,by simp [hlen],?_,?_,?_,?_⟩
   · simp [ci0,q7,hmap]
   · intro i hi
     cases i with
     | zero=>simp [ci0,q7]
     | succ j =>
       have hj: j < rest.length:=Nat.lt_of_succ_lt_succ hi;simpa using hmk j hj
   · intro ci hci
     rcases List.mem_cons.mp hci with rfl | hr
     · exact zJ hcol
     · exact hR ci hr
   · exact List.Forall₂.cons (e0 hcol) hfit
theorem yJ {n u R : Nat} {arcs : Arcs} {cis : List ColInfo} {doms : List (List ColInfo)}
 (hlen : cis.length = n)
 (hmk : ∀ v (hv : v < n),cis[v]'(hlen ▸ hv) = q7 n u arcs v (cis[v]'(hlen ▸ hv)).col)
 (hR : ∀ ci ∈ cis,ci.col.length = R)
 (harcs : h4 arcs (cis.map ColInfo.col) = true)
   (hfit : List.Forall₂ (· ∈ ·) cis doms) :
   List.Forall₂ (· ∈ ·) cis (qL arcs doms) := by
 have hdlen : doms.length = n := by
   have hle : cis.length = doms.length := by
     clear hlen hmk hR harcs
     induction hfit with
     | nil => rfl
     | cons _ _ ih => simp [ih]
   omega
 have get_mem : ∀ {xs : List ColInfo} {ds : List (List ColInfo)},
     List.Forall₂ (· ∈ ·) xs ds -> ∀ k (hk1 : k < xs.length) (hk2 : k < ds.length),xs[k]'hk1 ∈ ds[k]'hk2 := by
   intro xs ds hf
   induction hf with
   | nil => intro k hk1 _;simp at hk1
   | cons hx _ ih =>
     intro k hk1 hk2
     cases k with
     | zero => exact hx
     | succ k => exact ih k (Nat.lt_of_succ_lt_succ hk1) (Nat.lt_of_succ_lt_succ hk2)
 have haux : ∀ (b : Nat) (xs : List ColInfo) (ds : List (List ColInfo)),
     List.Forall₂ (· ∈ ·) xs ds →
     (∀ i (hi : i < xs.length),∃ hbi : b + i < n,xs[i]'hi = cis[b + i]'(hlen ▸ hbi)) →
     List.Forall₂ (· ∈ ·) xs (w6 arcs (doms.map vZ) (doms.map vY) b ds) := by
   intro b xs ds hf hidx
   induction hf generalizing b with
   | nil => exact .nil
   | @cons ci d xrest drest hmem _ ih =>
     obtain ⟨hb0_lt,hci_eq⟩ := hidx 0 (Nat.zero_lt_succ _)
     have hb_n : b < n := by omega
     have hci : ci = cis[b]'(hlen ▸ hb_n) := by simpa using hci_eq
     refine .cons (List.mem_filter.mpr ⟨hmem,?_⟩) (ih (b + 1) fun i hi => ?_)
     · apply List.all_eq_true.mpr;intro ⟨a,b'⟩ hab;dsimp only
       split
       · rename_i hcond
         simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,List.length_map] at hcond
         rcases hcond with ⟨hb_eq,ha_d⟩
         rw [hb_eq] at hab;have ha_n : a < n := hdlen ▸ ha_d;have hpair := List.all_eq_true.mp harcs (a,b) hab;dsimp only at hpair
         have hca_col : (cis.map ColInfo.col).getD a [] = (cis[a]'(hlen ▸ ha_n)).col := by
           have h1 : a < (cis.map ColInfo.col).length := by simp [hlen,ha_n]
           rw [List.getD_eq_getElem _ _ h1,List.getElem_map]
         have hcb_col : (cis.map ColInfo.col).getD b [] = (cis[b]'(hlen ▸ hb_n)).col := by
           have h1 : b < (cis.map ColInfo.col).length := by simp [hlen,hb_n]
           rw [List.getD_eq_getElem _ _ h1,List.getElem_map]
         rw [hca_col,hcb_col] at hpair;have hlb : (cis[b]'(hlen ▸ hb_n)).col.length = R := hR _ (List.getElem_mem _);have hla : (cis[a]'(hlen ▸ ha_n)).col.length = R := hR _ (List.getElem_mem _);have hb0 := congrArg ColInfo.b0 (hmk b hb_n);have ha0 := congrArg ColInfo.b0 (hmk a ha_n)
         have hb1 := congrArg ColInfo.b1 (hmk b hb_n);have ha1 := congrArg ColInfo.b1 (hmk a ha_n)
         have hsub0 : ci.b0 &&& (cis[a]'(hlen ▸ ha_n)).b0 = ci.b0 := by
           rw [hci,hb0,ha0,q7,q7];dsimp only;exact qM hlb hla hpair 0
         have hsub1 : ci.b1 &&& (cis[a]'(hlen ▸ ha_n)).b1 = ci.b1 := by
           rw [hci,hb1,ha1,q7,q7];dsimp only;exact qM hlb hla hpair 1
         have hm0 : (doms.map vZ).getD a 0 = vZ (doms[a]'(hdlen ▸ ha_n)) := by
           have h1 : a < (doms.map vZ).length := by simp [hdlen,ha_n]
           rw [List.getD_eq_getElem _ _ h1,List.getElem_map]
         have hm1 : (doms.map vY).getD a 0 = vY (doms[a]'(hdlen ▸ ha_n)) := by
           have h1 : a < (doms.map vY).length := by simp [hdlen,ha_n]
           rw [List.getD_eq_getElem _ _ h1,List.getElem_map]
         rw [hm0,hm1,Bool.and_eq_true,beq_iff_eq,beq_iff_eq]
         refine ⟨wM fun j hj => ?_,wM fun j hj => ?_⟩
         · have hja : (cis[a]'(hlen ▸ ha_n)).b0.testBit j = true := by
             have := congrArg (·.testBit j) hsub0;rw [Nat.testBit_and,hj,Bool.true_and] at this;exact this
           rw [vZ,zV,Bool.or_eq_true];exact Or.inr (List.any_eq_true.mpr ⟨_,get_mem hfit a (hlen ▸ ha_n) (hdlen ▸ ha_n),hja⟩)
         · have hja : (cis[a]'(hlen ▸ ha_n)).b1.testBit j = true := by
             have := congrArg (·.testBit j) hsub1;rw [Nat.testBit_and,hj,Bool.true_and] at this;exact this
           rw [vY,zU,Bool.or_eq_true]
           exact Or.inr (List.any_eq_true.mpr ⟨_,get_mem hfit a (hlen ▸ ha_n) (hdlen ▸ ha_n),hja⟩)
       · rfl
     · obtain ⟨hbi,heq⟩ := hidx (i + 1) (Nat.succ_lt_succ hi)
       have hsub_i : (b + 1) + i = b + (i + 1) := by omega
       exact ⟨by omega,by simpa [hsub_i] using heq⟩
 exact haux 0 cis doms hfit fun i hi => ⟨by omega,by simp⟩
def bE (n u : Nat) (arcs : Arcs) (rows : List Constraint) :
 List (Nat × Nat) -> Option (List (List ColInfo))
 | [] => some []
 | vk :: rest =>
   let d := cCF n u arcs vk.1 rows vk.2
   if d.isEmpty then none else
   match bE n u arcs rows rest with
   | none => none
   | some ds => some (d :: ds)
theorem bD (n u : Nat) (arcs : Arcs) (rows : List Constraint) :
 ∀ {cis : List ColInfo} {caps : List (Nat × Nat)},
     List.Forall₂ (· ∈ ·) cis (q8 n u arcs rows caps) →
     bE n u arcs rows caps = some (q8 n u arcs rows caps)
 | [],[],_ => rfl
 | [],_ :: _,h => by cases h
 | _ :: _,[],h => by cases h
 | ci :: _,vk :: caps,h => by
   cases h with
   | cons hmem hrest =>
     have hne : (cCF n u arcs vk.1 rows vk.2).isEmpty = false :=
       List.isEmpty_eq_false_iff_exists_mem.mpr ⟨ci,hmem⟩
     have ih := bD n u arcs rows hrest
     simp only [bE,hne,Bool.false_eq_true,ite_false,ih];rfl
theorem wW {α : Type} : ∀ {xs : List α} {ds : List (List α)},
   List.Forall₂ (· ∈ ·) xs ds -> ds.any List.isEmpty = false
 | [],[],_ => rfl
 | [],_ :: _,h => by cases h
 | _ :: _,[],h => by cases h
 | x :: _,d :: _,h => by
   cases h with
   | cons hmem hrest =>
     have h1 : d.isEmpty = false := List.isEmpty_eq_false_iff_exists_mem.mpr ⟨x,hmem⟩
     simp only [List.any_cons,h1,Bool.false_or]
     exact wW hrest
def aSB (cw : List Nat) (m : Matching) (u : Nat) (arcs : Arcs) (qs : List Cut) : Bool :=
 let n := (classes m).length
 let tags := qs.map (lE n arcs)
 let caps := (List.range n).map (fun v => (v,eO n u arcs v))
 if tags.any (fun t => t.posL &&& t.pureR != 0 || t.posR &&& t.pureL != 0) ||
   caps.any (fun (v,c) => demand tags v > c) then true
 else
   let sp := (caps.map (fun (v,c) => c - demand tags v)).sum
   let useSp := decide (0 < spare n u)
   let lo := tags.length
   (List.range (sp + 1)).all fun extra =>
     let rows := tags ++ List.replicate extra Constraint.empty
     let R := rows.length
     let fullMask := (1 <<< R) - 1
     match bE n u arcs rows caps with
     | none => true
     | some ds0 =>
       let ds := if arcs.isEmpty then ds0 else qL arcs ds0
       if ds.any List.isEmpty then true
       else
         let sdoms := w4 (qS 0 ds)
         match q0 lo extra sdoms with
         | (pairs,totalRem,totalPop) =>
           if (totalRem &&& fullMask) != fullMask then true
           else if totalPop < extra then true
           else
             fastWalk arcs useSp fullMask lo extra (fun past =>
               !v6 (qX past cw (List.replicate R (0,0))) ||
               let mat := wG n past
               !(gQ n u arcs mat && h5 n u arcs mat && j3 6 n mat) || (familyListed (physical m mat) || bRs.any (fun e => e.fits m (f7 mat))))
               pairs [] 0 fullMask fullMask fullMask fullMask
theorem yF {arcs : Arcs} {useSp : Bool} {fullMask lo extra : Nat}
 {finish : List (Nat × ColInfo) -> Bool} {doms : List (Nat × List ColInfo)}
   (ok : (match q0 lo extra doms with
     | (pairs,totalRem,totalPop) =>
       if (totalRem &&& fullMask) != fullMask then true
       else if totalPop < extra then true
       else fastWalk arcs useSp fullMask lo extra finish pairs [] 0 fullMask fullMask fullMask fullMask) = true)
   (ht : ((q0 lo extra doms).2.1 &&& fullMask) = fullMask)
   (hp : extra <= (q0 lo extra doms).2.2) :
   fastWalk arcs useSp fullMask lo extra finish (q0 lo extra doms).1 [] 0 fullMask fullMask fullMask fullMask = true := by
 generalize hd : q0 lo extra doms = dr at ok ht hp ⊢
 rcases dr with ⟨pairs,totalRem,totalPop⟩;dsimp only at ok ht hp ⊢;rw [ht] at ok
 simp only [bne_self_eq_false,Bool.false_eq_true,ite_false] at ok
 rw [if_neg (by omega)] at ok;exact ok
theorem aF {n u : Nat} {arcs : Arcs} {rows : List Constraint} {caps : List (Nat × Nat)}
 {useSp : Bool} {fullMask lo extra : Nat} {finish : List (Nat × ColInfo) -> Bool}
 {cis : List ColInfo}
   (ok : (match bE n u arcs rows caps with
     | none => true
     | some ds0 =>
       let ds := if arcs.isEmpty then ds0 else qL arcs ds0
       if ds.any List.isEmpty then true
       else
         let sdoms := w4 (qS 0 ds)
         match q0 lo extra sdoms with
         | (pairs,totalRem,totalPop) =>
           if (totalRem &&& fullMask) != fullMask then true
           else if totalPop < extra then true
           else fastWalk arcs useSp fullMask lo extra finish pairs [] 0 fullMask fullMask fullMask fullMask) = true)
   (hfit0 : List.Forall₂ (· ∈ ·) cis (q8 n u arcs rows caps))
   (hfit : List.Forall₂ (· ∈ ·) cis (if arcs.isEmpty then q8 n u arcs rows caps else qL arcs (q8 n u arcs rows caps)))
   (ht : ((q0 lo extra (w4 (qS 0 (if arcs.isEmpty then q8 n u arcs rows caps else qL arcs (q8 n u arcs rows caps))))).2.1 &&& fullMask) = fullMask)
   (hp : extra <= (q0 lo extra (w4 (qS 0 (if arcs.isEmpty then q8 n u arcs rows caps else qL arcs (q8 n u arcs rows caps))))).2.2) :
   fastWalk arcs useSp fullMask lo extra finish (q0 lo extra (w4 (qS 0 (if arcs.isEmpty then q8 n u arcs rows caps else qL arcs (q8 n u arcs rows caps))))).1 [] 0 fullMask fullMask fullMask fullMask = true := by
 rw [bD n u arcs rows hfit0] at ok
 dsimp only at ok
 rw [wW hfit] at ok
 simp only [Bool.false_eq_true,ite_false] at ok
 exact yF ok ht hp
theorem aSB_sound {cw : List Nat} {m : Matching} {u : Nat} {arcs : Arcs} {qs : List Cut}
 (hcw : cw = q9 m) (ok : aSB cw m u arcs qs = true) :
 (v2 m u arcs qs).all (fun cols =>
     (!qN (physical m cols) || familyListed (physical m cols)) ||
     bRs.any (fun e => e.fits m (f7 cols))) = true := by
 subst hcw
 unfold aSB at ok;unfold v2;dsimp only at ok ⊢
 split at ok
 · rename_i hbad;rw [if_pos hbad];rfl
 · rename_i hgood;rw [if_neg hgood];apply List.all_eq_true.mpr;intro cols hcols
   by_cases hpot : qN (physical m cols) = true
   · obtain ⟨hcand,hkeep⟩ := List.mem_filter.mp hcols
     simp only [jV,List.mem_flatMap,List.mem_range,List.mem_filter,Bool.and_eq_true] at hcand
     obtain ⟨extra,hex,hm,ha,hne⟩ := hcand
     have wok := List.all_eq_true.mp ok extra (List.mem_range.mpr hex)
     let n := (classes m).length;let tags := qs.map (lE n arcs);let lo := tags.length
     let rows := tags ++ List.replicate extra Constraint.empty
     let caps := (List.range n).map (fun v => (v,eO n u arcs v))
     have hloR : lo + extra = rows.length := by simp [rows,lo]
     obtain ⟨cis,hlen,hmap,hmk,hR,hfit0⟩ := yE (n := n) (u := u) (arcs := arcs) hm
     have hlen_n : cis.length = n := by simpa [caps] using hlen
     have hmk_n : ∀ v (hv : v < n),cis[v]'(hlen_n ▸ hv) = q7 n u arcs v (cis[v]'(hlen_n ▸ hv)).col := by
       intro v hv;have hv' : v < caps.length := by simpa [caps] using hv
       have := hmk v hv';have hf : (caps[v]'hv').1 = v := by simp [caps]
       simpa [hf] using this
     have harcs' : h4 arcs (cis.map ColInfo.col) = true := hmap.symm ▸ ha
     have hfit : List.Forall₂ (· ∈ ·) cis (if arcs.isEmpty then q8 n u arcs rows caps else qL arcs (q8 n u arcs rows caps)) := by
       split
       · exact hfit0
       · exact yJ hlen_n hmk_n hR harcs' hfit0
     simp only [Bool.and_eq_true] at hkeep
     have hne' : h8 rows.length (cis.map ColInfo.col) = true := hmap.symm ▸ hne
     have hsh' : gQ n u arcs (cis.map ColInfo.col) = true := hmap.symm ▸ hkeep.1.1
     have htch' : h5 n u arcs (cis.map ColInfo.col) = true := hmap.symm ▸ hkeep.1.2
     let sdoms := w4 (qS 0 ((if arcs.isEmpty then q8 n u arcs rows caps else qL arcs (q8 n u arcs rows caps))))
     obtain ⟨allPairs,hall_perm,hfit_s⟩ := yW (zZ hfit 0) (aG (qS 0 ((if arcs.isEmpty then q8 n u arcs rows caps else qL arcs (q8 n u arcs rows caps)))))
     have htot : ((q0 lo extra sdoms).2.1 &&& ((1 <<< rows.length) - 1)) = (1 <<< rows.length) - 1 := by
       apply vX;intro j hj
       obtain ⟨c,hcm,hnz⟩ := List.any_eq_true.mp (List.all_eq_true.mp hne' j (List.mem_range.mpr hj))
       rw [List.mem_map] at hcm;obtain ⟨ci,hci,rfl⟩ := hcm
       obtain ⟨k,hk0,heq⟩ := List.getElem_of_mem hci
       have hlc : ci.col.length = rows.length := hR ci hci
       have hrm : ci.rmask = qF (· != 0) ci.col := by
         have := hmk_n k (hlen_n ▸ hk0);rw [heq] at this;exact congrArg ColInfo.rmask this
       have hb : ci.rmask.testBit j = true := by rw [hrm,qA,if_pos (by omega)];exact hnz
       have hkp : (k,ci) ∈ allPairs := hall_perm.mem_iff.mpr (by simpa [heq] using vG (k := 0) k hk0)
       exact vT (lo := lo) (extra := extra) hfit_s hkp j hb
     have htot_pop : extra <= (q0 lo extra sdoms).2.2 := by
       have hb := vD (lo := lo) (extra := extra) hfit_s 0
       rw [w8] at hb
       have hz : q3 lo extra (allPairs.foldl (fun acc p => acc ||| p.2.rmask) 0) = 0 := by
         apply qP;intro j hj
         have hjR : lo + j < rows.length := by omega
         obtain ⟨c,hcm,hnz⟩ := List.any_eq_true.mp (List.all_eq_true.mp hne' (lo + j) (List.mem_range.mpr hjR))
         rw [List.mem_map] at hcm;obtain ⟨ci,hci,rfl⟩ := hcm
         obtain ⟨k,hk0,heq⟩ := List.getElem_of_mem hci
         have hlc : ci.col.length = rows.length := hR ci hci
         have hrm : ci.rmask = qF (· != 0) ci.col := by
           have := hmk_n k (hlen_n ▸ hk0);rw [heq] at this;exact congrArg ColInfo.rmask this
         have hb0 : ci.rmask.testBit (lo + j) = true := by rw [hrm,qA,if_pos (by omega)];exact hnz
         have hkp : (k,ci) ∈ allPairs := hall_perm.mem_iff.mpr (by simpa [heq] using vG (k := 0) k hk0)
         rw [vJ,Bool.or_eq_true];exact Or.inr (List.any_eq_true.mpr ⟨(k,ci),hkp,hb0⟩)
       rw [hz,Nat.zero_add] at hb;exact hb
     obtain ⟨past,hpast,hfin⟩ := yX hloR hlen_n hall_perm hmk_n hR harcs' hne' hsh' htch'
       (past := []) (tail := allPairs) rfl hfit_s (fun _ h0 => by cases h0)
       (fun j hj _ => v8 hj) (fun j hj _ => v8 hj)
       (fun j hj _ => v8 hj) (fun j hj _ => v8 hj)
       (aF wok hfit0 hfit htot htot_pop)
     have hlen_c : cols.length = (classes m).length := by rw [<- hmap,List.length_map,hlen_n]
     have hR_c : ∀ c ∈ cols,c.length = rows.length := by
       intro c hcm;rw [<- hmap,List.mem_map] at hcm;obtain ⟨ci,hci,rfl⟩ := hcm;exact hR ci hci
     have hhead : (cols.head?.getD []).length = rows.length := by
       cases hcs : cols with
       | nil =>
         cases hrl : rows.length with
         | zero => rfl
         | succ r0 =>
           have hrow := List.all_eq_true.mp hne 0 (List.mem_range.mpr (by rw [hrl];exact Nat.zero_lt_succ _))
           rw [hcs] at hrow;simp at hrow
       | cons c0 cs0 =>
         have hm0 : c0 ∈ cols := by rw [hcs];exact List.mem_cons_self
         simp [hR_c c0 hm0]
     have hrs : qX past (q9 m) (List.replicate rows.length (0,0)) =
         qQ cols (q9 m) (List.replicate rows.length (0,0)) := by
       have h1 := aA hpast (q9 m) (acc := List.replicate rows.length (0,0)) (fun ⟨_,c⟩ hp => by
         obtain ⟨j,hj,_,hc⟩ := wY (hpast.mem_iff.mp hp)
         rw [<- hc];simp [hR _ (List.getElem_mem hj),rows,tags])
       have h2 := zG cis (q9 m) 0 (List.replicate rows.length (0,0)) (by simp [q9,hlen_n,n])
       simpa [hmap] using h1.trans h2
     have hmat : wG n past = cols := by
       rw [<- hmap];apply List.ext_getElem
       · simp [wG,hlen_n]
       · intro v hv1 hv2
         have hvn : v < n := by simpa [wG] using hv1
         have hvc : (v,cis[v]'(hlen_n ▸ hvn)) ∈ past :=
           hpast.mem_iff.mpr (by simpa using vG (k := 0) v (hlen_n ▸ hvn))
         have hfc : vS v past = some (cis[v]'(hlen_n ▸ hvn)) :=
           aD hvc (fun c' hc' => by
             obtain ⟨j,hj,hvj,hc⟩ := wY (hpast.mem_iff.mp hc')
             have heq : j = v := by omega
             subst heq;exact hc.symm)
         simp only [wG,List.getElem_map,List.getElem_range,hfc]
     have hpf : v6 (qQ cols (q9 m) (List.replicate rows.length (0,0))) = true :=
       vL (by rw [yC hlen_c hR_c hhead];exact hpot)
     rw [hrs,hmat] at hfin
     simpa [hpot,hpf,hkeep.1.1,hkeep.1.2,hkeep.2,Bool.or_assoc] using hfin
   · simp [hpot]
def selectMask {α : Type} : Nat -> List α -> List α
 | _,[] => []
 | m,x :: xs => if m &&& 1 == 1 then x :: selectMask (m >>> 1) xs else selectMask (m >>> 1) xs
theorem wH {α : Type} {m : Nat} {xs : List α} {x : α} (h : x ∈ selectMask m xs) : x ∈ xs := by
 induction xs generalizing m with
 | nil => simp [selectMask] at h
 | cons a rest ih =>
   simp only [selectMask] at h
   split at h
   · rcases List.mem_cons.mp h with rfl | hr
     · exact List.mem_cons_self
     · exact List.mem_cons_of_mem a (ih hr)
   · exact List.mem_cons_of_mem a (ih h)
inductive BMap (α : Type) where
 | empty
 | node (val : Option α) (l r : BMap α)
def BMap.get {α : Type} : BMap α -> Nat -> Option α
 | .empty,_ => none
 | .node v l r,k =>
   if k == 0 then v
   else if k &&& 1 == 1 then l.get (k >>> 1) else r.get (k >>> 1)
def BMap.setAux {α : Type} : Nat -> BMap α -> Nat -> α -> BMap α
 | 0,m,_,_ => m
 | fuel + 1,.empty,k,x =>
   if k == 0 then .node (some x) .empty .empty
   else if k &&& 1 == 1 then .node none (BMap.setAux fuel .empty (k >>> 1) x) .empty
   else .node none .empty (BMap.setAux fuel .empty (k >>> 1) x)
 | fuel + 1,.node v l r,k,x =>
   if k == 0 then .node (some x) l r
   else if k &&& 1 == 1 then .node v (BMap.setAux fuel l (k >>> 1) x) r
   else .node v l (BMap.setAux fuel r (k >>> 1) x)
def BMap.All {α : Type} (P : α -> Prop) : BMap α -> Prop
 | .empty => True
 | .node v l r => (∀ x,v = some x -> P x) /\ l.All P /\ r.All P
theorem BMap.get_mem {α : Type} {P : α -> Prop} {m : BMap α} (hm : m.All P) {k : Nat} {y : α}
   (h : m.get k = some y) : P y := by
 induction m generalizing k with
 | empty => simp [BMap.get] at h
 | node v l r ihl ihr =>
   simp only [BMap.get] at h
   split at h
   · exact hm.1 y h
   · split at h
     · exact ihl hm.2.1 h
     · exact ihr hm.2.2 h
theorem BMap.setAux_all {α : Type} {P : α -> Prop} {fuel : Nat} {m : BMap α} {k : Nat} {x : α}
   (hm : m.All P) (hx : P x) : (BMap.setAux fuel m k x).All P := by
 induction fuel generalizing m k with
 | zero => exact hm
 | succ fuel ih =>
   cases m with
   | empty =>
     simp only [BMap.setAux]
     split
     · exact ⟨fun _ h => by injection h with e;exact e ▸ hx,trivial,trivial⟩
     · split
       · exact ⟨(fun _ h => by cases h),ih (m := .empty) trivial,trivial⟩
       · exact ⟨(fun _ h => by cases h),trivial,ih (m := .empty) trivial⟩
   | node v l r =>
     simp only [BMap.setAux]
     split
     · exact ⟨fun _ h => by injection h with e;exact e ▸ hx,hm.2.1,hm.2.2⟩
     · split
       · exact ⟨hm.1,ih hm.2.1,hm.2.2⟩
       · exact ⟨hm.1,hm.2.1,ih hm.2.2⟩
abbrev SeedBoard := List Cut
abbrev qY := List Nat × (Nat × BMap SeedBoard)
def wJ (step : SeedBoard -> qY -> Option qY) :
 List SeedBoard -> qY -> Option qY
 | [],input => some input
 | b :: more,input => (step b input).bind (wJ step more)
def vI (cap : List Nat) (leafCheck : SeedBoard -> Bool) :
 Nat -> SeedBoard -> qY -> Option qY
 | 0,_,_ => none
 | _,_,([],_) => none
 | fuel + 1,board,(v :: todo,(sz,known)) =>
   if v = 15 then
     if (kO board.length board).eraseDups.all leafCheck then
       let sz' := sz + 1
       some (todo,(sz',BMap.setAux 10 known sz' board))
     else none
   else if v < 15 then
     if jO cap board v = 0 then none
     else (wJ (vI cap leafCheck fuel) ((CutCheck.next v board).map fX)
         (todo,(sz,known))).map (fun out =>
           let sz' := out.2.1 + 1
           (out.1,(sz',BMap.setAux 10 out.2.2 sz' board)))
   else
     if known.get (v - 15) == some board then some (todo,(sz,known)) else none
def z3 (width digits mask length : Nat) (limbs : List Nat) : List Nat :=
 (limbs.flatMap fun w => (List.range digits).map fun i => (w >>> (width * i)) &&& mask).take length
def yS : List Nat -> List Nat -> List Nat
 | [],_ => []
 | v :: tape,refs =>
   if v = 14 then (16 + refs.headD 0) :: yS tape refs.tail
   else v :: yS tape refs
def qI (length : Nat) (limbs : List Nat) (refCount : Nat) (refs : List Nat) : List Nat :=
 yS (z3 4 16 15 length limbs) (z3 9 6 511 refCount refs)
theorem zE
 {Good : SeedBoard -> Prop} {step : SeedBoard -> qY -> Option qY}
 (step_sound : ∀ {b before after},step b before = some after →
 before.2.2.All Good -> Good b /\ after.2.2.All Good)
 {boards : List SeedBoard} {input out : qY}
 (ok : wJ step boards input = some out)
 (previous : input.2.2.All Good) :
   (∀ b ∈ boards,Good b) /\ out.2.2.All Good := by
 induction boards generalizing input with
 | nil =>
   change some input = some out at ok
   have same := Option.some.inj ok
   subst out
   exact ⟨by simp,previous⟩
 | cons first tail ih =>
   simp only [wJ] at ok
   cases h : step first input with
   | none => simp [h] at ok
   | some mid =>
     rw [h] at ok
     have head := step_sound h previous
     have rest := ih ok head.2
     exact ⟨fun b hb => (List.mem_cons.mp hb).elim (fun eq => eq ▸ head.1) (rest.1 b),rest.2⟩
def qD {cap : List Nat} (model : Model cap) (leafCheck : SeedBoard -> Bool)
 (b : SeedBoard) : Prop := g6 model b -> ∃ q,leafCheck q = true /\ hK model q
theorem zR {cap : List Nat} (M : Model cap) {leafCheck : SeedBoard -> Bool}
 {fuel : Nat} {board : SeedBoard} {input out : qY}
 (accept : vI cap leafCheck fuel board input = some out)
 (previous : input.2.2.All (qD M leafCheck)) :
   qD M leafCheck board /\ out.2.2.All (qD M leafCheck) := by
 induction fuel generalizing board input out with
 | zero => simp [vI] at accept
 | succ fuel ih =>
   obtain ⟨todo,sz,known⟩ := input
   cases todo with
   | nil => simp [vI] at accept
   | cons v stream =>
     simp only [vI] at accept
     split at accept
     · split at accept
       · rename_i leaf
         have localCover : qD M leafCheck board := by
           intro feasible
           obtain ⟨q,hq,good⟩ := kB feasible (le_refl board.length)
           exact ⟨q,List.all_eq_true.mp leaf q (List.mem_eraseDups.mpr hq),good⟩
         injection accept with e
         subst out
         exact ⟨localCover,BMap.setAux_all previous localCover⟩
       · contradiction
     · split at accept
       · split at accept
         · contradiction
         · rename_i nonzero
           cases h : wJ (vI cap leafCheck fuel) ((CutCheck.next v board).map fX)
               (stream,(sz,known)) with
           | none => simp [h] at accept
           | some mid =>
             rw [h] at accept
             have stepGood := zE (fun ok old => ih ok old) h previous
             have localCover : qD M leafCheck board := by
               intro feasible
               obtain ⟨child,hc,hr⟩ := lS M feasible (Nat.pos_of_ne_zero nonzero)
               exact stepGood.1 _ (List.mem_map_of_mem hc) (fC hr)
             injection accept with e
             subst out
             exact ⟨localCover,BMap.setAux_all stepGood.2 localCover⟩
       · split at accept
         · rename_i present
           have heq : known.get (v - 15) = some board := beq_iff_eq.mp present
           injection accept with e
           subst out
           exact ⟨BMap.get_mem previous heq,previous⟩
         · contradiction
def y0 (cap : List Nat) (leafCheck : SeedBoard -> Bool) (board : SeedBoard) (trace : List Nat) : Bool :=
 match vI cap leafCheck (board.length + 1) board (trace,(0,.empty)) with
 | some (rest,_) => rest.isEmpty
 | none => false
theorem wC {cap : List Nat} (M : Model cap) {leafCheck : SeedBoard -> Bool}
 {board : SeedBoard} {trace : List Nat} (ok : y0 cap leafCheck board trace = true) :
   qD M leafCheck board := by
 unfold y0 at ok
 generalize h : vI cap leafCheck (board.length + 1) board (trace,(0,.empty)) = out at ok
 cases out with
 | none => contradiction
 | some st => exact (zR M h trivial).1
def vU (m : Matching) (u : Nat) : SeedBoard :=
 fX (kJ (classes m).length (eG m true) (eG m false) u)
def nx (v : Nat) (b : SeedBoard) : List SeedBoard := (CutCheck.next v b).map fX
theorem zQ {cap : List Nat} (M : Model cap) {leafCheck : SeedBoard -> Bool}
 {b : SeedBoard} (v : Nat) (hex : jO cap b v ≠ 0)
 (hch : ∀ c ∈ nx v b,qD M leafCheck c) :
   qD M leafCheck b := fun hfeas => by
 obtain ⟨child,hc,hr⟩ := lS M hfeas (Nat.pos_of_ne_zero hex)
 exact hch (fX child) (List.mem_map_of_mem hc) (fC hr)
def y7 (cap : List Nat) (lf : SeedBoard -> Bool) (ch : List SeedBoard) (ps : List (Nat × List Nat)) : Bool :=
 ps.all fun p => y0 cap lf (ch.getD p.1 []) p.2
theorem sSA {cap : List Nat} (M : Model cap) {lf : SeedBoard -> Bool}
 {b : SeedBoard} (v : Nat) (hex : jO cap b v ≠ 0) {qs : List (List (Nat × List Nat))}
 (hcov : (List.range (nx v b).length).all (fun k => qs.any (fun ps => ps.any (fun p => p.1 == k))) = true)
 (hall : qs.all (y7 cap lf (nx v b)) = true) : qD M lf b :=
 zQ M v hex fun c hc => by
   obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem hc
   rw [<- List.getD_eq_getElem _ [] hj]
   obtain ⟨ps,hps,hmem⟩ := List.any_eq_true.mp (List.all_eq_true.mp hcov j (List.mem_range.mpr hj))
   obtain ⟨p,hp,heq⟩ := List.any_eq_true.mp hmem
   have hk : p.1 = j := beq_iff_eq.mp heq
   rw [<- hk]
   exact wC M (List.all_eq_true.mp (List.all_eq_true.mp hall ps hps) p hp)
def bW (go : SeedBoard -> List Nat × List SeedBoard -> List Nat × List SeedBoard) :
 List SeedBoard -> List Nat × List SeedBoard -> List Nat × List SeedBoard
 | [],st => st
 | b :: bs,st => bW go bs (go b st)
def cF : Nat -> SeedBoard -> List Nat × List SeedBoard -> List Nat × List SeedBoard
 | 0,_,st => st
 | _,_,([],acc) => ([],acc)
 | fuel + 1,board,(v :: todo,acc) =>
   if v == 15 then (todo,(kO board.length board).eraseDups ++ acc)
   else if v < 15 then bW (cF fuel) ((CutCheck.next v board).map fX) (todo,acc)
   else (todo,acc)
def vF (b : SeedBoard) (tr : List Nat) : List SeedBoard :=
 (cF (tr.length + 1) b (tr,[])).2.eraseDups
theorem vE {cap : List Nat} (M : Model cap) {lf : SeedBoard -> Bool}
 {b : SeedBoard} {tr : List Nat} {ls : List SeedBoard}
 (h1 : y0 cap (fun q => ls.any (fun x => decide (x = q))) b tr = true)
   (h2 : ls.all lf = true) : qD M lf b := fun hf => by
 obtain ⟨q,hq,ids⟩ := wC M h1 hf
 obtain ⟨q',hq',heq⟩ := List.any_eq_true.mp hq
 exact ⟨q,of_decide_eq_true heq ▸ List.all_eq_true.mp h2 q' hq',ids⟩
def uC (n mask : Nat) : List Nat :=
 (List.range n).map fun v => (mask >>> (3 * v)) &&& 7
def uA (code : Nat) : Arcs :=
 (List.range (code &&& 15)).map fun i =>
  let b := (code >>> (4 + 8 * i)) &&& 255
  (b >>> 4,b &&& 15)
abbrev t1 (l w : Nat) : List Nat := qI l [w] 0 []
abbrev z (l : Nat) : List Nat := qI l [0] 0 []
abbrev rt := qI
inductive OptSpec where
 | cover (higherMask : Nat) (keepMask : Nat) (trace : List Nat)
 | dag (arcCode : Nat) (keepMask : Nat) (trace : List Nat)
abbrev oC := OptSpec.cover
abbrev oD := OptSpec.dag
def optCaps (m : Matching) (u : Nat) (a : Arcs) : List Nat :=
 let n := (classes m).length
 (List.range n).map (eO n u a)
abbrev dRn (m : Matching) (u ac : Nat) (ls : List SeedBoard) (q : SeedBoard) (tr : List Nat) : Prop :=
 y0 (optCaps m u (uA ac)) (fun x => ls.any (fun y => decide (y = x))) q tr = true
def OptSpec.covers (m : Matching) (u : Nat) (a : Arcs) : OptSpec -> Bool
 | .cover hm _ _ =>
   let n := (classes m).length
   let higher := uC n hm
   (List.range n).all fun v =>
     decide ((optCaps m u a).getD v 0 <= higher.getD v 0)
 | .dag ac _ _ => decide (uA ac = a)
def OptSpec.check (m : Matching) (u : Nat) (root : SeedBoard) : OptSpec -> Bool
 | .cover hm km tr =>
   y0 (uC (classes m).length hm) (fun _ => false) (selectMask km root) tr
 | .dag ac km tr =>
   let a := uA ac
   let cw := q9 m
   y0 (optCaps m u a) (fun q => aSB cw m u a q && lM m q) (selectMask km root) tr
inductive CaseSpec where
 | relaxed (higherMask : Nat) (keepMask : Nat) (trace : List Nat)
 | perOpt (opts : List OptSpec)
def CaseSpec.check (c : Matching × Nat) : CaseSpec -> Bool
 | .relaxed hm km tr =>
   let m := c.1;let u := c.2;let n := (classes m).length;let higher := uC n hm
   (j1 m u).all (fun a => (List.range n).all fun v =>
     decide ((optCaps m u a).getD v 0 <= higher.getD v 0)) &&
   y0 higher (fun _ => false) (selectMask km (vU m u)) tr
 | .perOpt os =>
   let m := c.1;let u := c.2
   (j1 m u).all (fun a => os.any fun s => s.covers m u a) &&
   os.all (OptSpec.check m u (vU m u))
theorem cLI {N : Nat} {D : OrderedCircuit N} {S : D.Sparse}
 (K : Realization S) (bound : S.excess <= 6) (hm km : Nat)
 (hle : ((List.range (classes K.matching).length).all fun v =>
 decide ((optCaps K.matching K.numbered.unbranchMask (eF K)).getD v 0 <= (uC (classes K.matching).length hm).getD v 0)) = true)
 (hcov : ∀ M' : Model (uC (classes K.matching).length hm),
 qD M' (fun _ => false) (selectMask km (vU K.matching K.numbered.unbranchMask))) :
   False := by
 let n := (classes K.matching).length;let u := K.numbered.unbranchMask;let higher := uC n hm
 have hroot : g6 (f2 K bound) (vU K.matching u) := fC (h7 K bound)
 let M' : Model higher := {
   side := (f2 K bound).side,
   opposite := (f2 K bound).opposite,
   capacity := fun v gates hnd hit => by
     by_cases hv : v < n
     · exact ((f2 K bound).capacity v gates hnd hit).trans
         (of_decide_eq_true (List.all_eq_true.mp hle v (List.mem_range.mpr hv)))
     · have c1 := (f2 K bound).capacity v gates hnd hit
       have hcap : ((List.range n).map (eO n u (eF K))).getD v 0 = 0 := by
         rw [List.getD_eq_default];simp;omega
       change gates.length <= ((List.range n).map (eO n u (eF K))).getD v 0 at c1
       rw [hcap] at c1;omega
 }
 obtain ⟨_,hf,_⟩ := hcov M' fun c hc => by
   obtain ⟨bare,code,p⟩ := hroot c (wH hc)
   exact ⟨bare,code,⟨p.left,p.right,p.forbidsLeft,p.forbidsRight⟩⟩
 simp at hf
theorem dZ {N : Nat} {D : OrderedCircuit N} {S : D.Sparse}
 (K : Realization S) (bound : S.excess <= 6) (hm km : Nat) (tr : List Nat)
 (hle : ((List.range (classes K.matching).length).all fun v =>
 decide ((optCaps K.matching K.numbered.unbranchMask (eF K)).getD v 0 <= (uC (classes K.matching).length hm).getD v 0)) = true)
 (hok : y0 (uC (classes K.matching).length hm) (fun _ => false) (selectMask km (vU K.matching K.numbered.unbranchMask)) tr = true) :
 False := cLI K bound hm km hle fun M' => wC M' hok
theorem dLI {N : Nat} {D : OrderedCircuit N} {S : D.Sparse}
 (K : Realization S) (bound : S.excess <= 6) {qs : SeedBoard}
 (hq : aSB (q9 K.matching) K.matching K.numbered.unbranchMask (eF K) qs = true /\ lM K.matching qs = true)
   (ids : hK (f2 K bound) qs) : False := by
 obtain ⟨R⟩ := oV K ids (fun cut cutIn => by
   obtain ⟨v,hv,ht⟩ := List.any_eq_true.mp (List.all_eq_true.mp hq.2 cut cutIn)
   exact ⟨⟨v,List.mem_range.mp hv⟩,ht⟩)
 let arcs := eF K;let rs := R.first ++ R.more;let cols := eN K rs
 have clean : clear K qs := by unfold clear fS hO;rw [mH K ids,lG K bound R];rfl
 have included : cols ∈ v2 K.matching K.numbered.unbranchMask arcs qs := by
   unfold clear fS hO at clean;unfold v2;dsimp only [arcs]
   simp only [clean,Bool.false_eq_true,ite_false]
   exact List.mem_filter.mpr ⟨kT K R bound,Bool.and_eq_true_iff.mpr
     ⟨Bool.and_eq_true_iff.mpr ⟨kH K R bound,kS K R bound⟩,oR K R bound⟩⟩
 have order : (ProducerWire.chronological K).Perm (physical K.matching cols) := by
   have pr := mB K rs R.producers
   have pg := R.sameGates.map (ProducerWire.pairWord K)
   simp only [List.map_map] at pg
   exact ((List.reverse_perm _).trans pg.symm).trans pr.symm
 have check := List.all_eq_true.mp (aSB_sound rfl hq.1) cols included
 by_cases known : familyListed (physical K.matching cols) = true
 · exact listedImpossible K order known allOrdersChecked
 have hpot := wP (ProducerOrder.potentialOfRealization K order)
 have keep : bRs.any (fun e => e.fits K.matching (f7 cols)) = true := by simpa [hpot,known] using check
 obtain ⟨e,inside,pass⟩ := List.any_eq_true.mp keep
 exact zW K bound R e pass (bV e inside)
private theorem OptSpec.excludes {N : Nat} {D : OrderedCircuit N} {S : D.Sparse}
 (K : Realization S) (bound : S.excess <= 6) {s : OptSpec}
 (hcov : s.covers K.matching K.numbered.unbranchMask (eF K) = true)
   (hsok : s.check K.matching K.numbered.unbranchMask (vU K.matching K.numbered.unbranchMask) = true) : False := by
 have hroot : g6 (f2 K bound) (vU K.matching K.numbered.unbranchMask) := fC (h7 K bound)
 cases s with
 | cover hm km tr => exact dZ K bound hm km tr hcov hsok
 | dag ac km tr =>
   have ha : uA ac = eF K := of_decide_eq_true hcov
   simp only [OptSpec.check,ha] at hsok
   obtain ⟨qs,hq,ids⟩ := wC (f2 K bound) hsok (fun c hc => hroot c (wH hc))
   simp only [Bool.and_eq_true] at hq
   exact dLI K bound hq ids
theorem CaseSpec.excludes {N : Nat} {D : OrderedCircuit N} {S : D.Sparse}
 (K : Realization S) (bound : S.excess <= 6) {spec : CaseSpec}
   (ok : spec.check (K.matching,K.numbered.unbranchMask) = true) : False := by
 cases spec with
 | relaxed hm km tr =>
   simp only [CaseSpec.check,Bool.and_eq_true] at ok
   exact dZ K bound hm km tr (List.all_eq_true.mp ok.1 (eF K) (hV K)) ok.2
 | perOpt os =>
   simp only [CaseSpec.check,Bool.and_eq_true] at ok
   obtain ⟨s,hs,hcov⟩ := List.any_eq_true.mp (List.all_eq_true.mp ok.1 (eF K) (hV K))
   exact OptSpec.excludes K bound hcov (List.all_eq_true.mp ok.2 s hs)
theorem cSC {N : Nat} {D : OrderedCircuit N} {S : D.Sparse}
 (K : Realization S) (bound : S.excess <= 6)
 {m : Matching} {u : Nat} (hm : K.matching = m) (hu : K.numbered.unbranchMask = u)
 {hiMask km : Nat} {rest : List OptSpec}
   (hcov_all : (j1 m u).all (fun a => ((List.range (classes m).length).all fun v => decide ((optCaps m u a).getD v 0 <= (uC (classes m).length hiMask).getD v 0)) || rest.any fun s => s.covers m u a) = true)
   (hrest : rest.all (OptSpec.check m u (vU m u)) = true)
   (hbig : ∀ M' : Model (uC (classes m).length hiMask),qD M' (fun _ => false) (selectMask km (vU m u))) :
   False := by
 subst hm;subst hu
 rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp hcov_all (eF K) (hV K)) with hle | hsome
 · exact cLI K bound hiMask km hle hbig
 · obtain ⟨s,hs,hcov⟩ := List.any_eq_true.mp hsome
   exact OptSpec.excludes K bound hcov (List.all_eq_true.mp hrest s hs)
theorem cSD {N : Nat} {D : OrderedCircuit N} {S : D.Sparse}
 (K : Realization S) (bound : S.excess <= 6)
 {m : Matching} {u : Nat} (hm : K.matching = m) (hu : K.numbered.unbranchMask = u)
 {arcCode km : Nat} {rest : List OptSpec}
   (hcov_all : (j1 m u).all (fun a => decide (uA arcCode = a) || rest.any fun s => s.covers m u a) = true)
   (hrest : rest.all (OptSpec.check m u (vU m u)) = true)
   (hbig : ∀ M' : Model (optCaps m u (uA arcCode)),qD M' (fun q => aSB (q9 m) m u (uA arcCode) q && lM m q) (selectMask km (vU m u))) :
   False := by
 subst hm;subst hu
 rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp hcov_all (eF K) (hV K)) with heq | hsome
 · have ha : uA arcCode = eF K := of_decide_eq_true heq
   have hroot : g6 (f2 K bound) (vU K.matching K.numbered.unbranchMask) := fC (h7 K bound)
   let M' : Model (optCaps K.matching K.numbered.unbranchMask (uA arcCode)) := {
     side := (f2 K bound).side,
     opposite := (f2 K bound).opposite,
     capacity := fun v gates hnd hit => by rw [ha];exact (f2 K bound).capacity v gates hnd hit
   }
   obtain ⟨qs,hq,code,hnd,hp⟩ := hbig M' (fun c hc => by
     obtain ⟨bare,cd,p⟩ := hroot c (wH hc)
     exact ⟨bare,cd,⟨p.left,p.right,p.forbidsLeft,p.forbidsRight⟩⟩)
   simp only [Bool.and_eq_true,ha] at hq
   exact dLI K bound hq ⟨code,hnd,fun c hc => let ⟨b,p⟩ := hp c hc;⟨b,⟨p.left,p.right,p.forbidsLeft,p.forbidsRight⟩⟩⟩
 · obtain ⟨s,hs,hcov⟩ := List.any_eq_true.mp hsome
   exact OptSpec.excludes K bound hcov (List.all_eq_true.mp hrest s hs)
def CK (cases : List (Matching × Nat)) (specs : List CaseSpec) : Bool :=
 cases.length == specs.length && (cases.zip specs).all (fun p => p.2.check p.1)
theorem kb {N : Nat} {D : OrderedCircuit N} {S : D.Sparse}
 (K : Realization S) (bound : S.excess <= 6) {cs : List (Matching × Nat)} {ss : List CaseSpec}
   (ok : CK cs ss = true) (hm : (K.matching,K.numbered.unbranchMask) ∈ cs) : False := by
 simp only [CK,Bool.and_eq_true,beq_iff_eq] at ok
 obtain ⟨i,hi,heq⟩ := List.getElem_of_mem hm
 have his : i < ss.length := ok.1 ▸ hi
 have hmem : (cs[i]'hi,ss[i]'his) ∈ cs.zip ss := by
   rw [List.mem_iff_getElem];exact ⟨i,by simp [hi,his],by simp⟩
 exact CaseSpec.excludes K bound (by simpa [heq] using List.all_eq_true.mp ok.2 _ hmem)
def zI (mode : Nat) : List Nat -> List Nat × List Nat
 | l :: r =>
   match mode with
   | 0 => (qI l [0] 0 [],r)
   | 1 => match r with | w :: r' => (qI l [w] 0 [],r') | [] => ([],[])
   | 2 => match r with | nw :: r' => (qI l (r'.take nw) 0 [],r'.drop nw) | [] => ([],[])
   | _ => match r with
     | nw :: r' =>
       match r'.drop nw with
       | sl :: ns :: r2 => (qI l (r'.take nw) sl (r2.take ns),r2.drop ns)
       | _ => ([],[])
     | [] => ([],[])
 | [] => ([],[])
def aL : Nat -> List Nat -> List (List Nat)
 | 0,_ => []
 | k + 1,mode :: r =>
   let p := zI mode r
   p.1 :: aL k p.2
 | _ + 1,[] => []
def decTrs (k lastK : Nat) (ws : List Nat) : List (List Nat) :=
 aL k (decVW lastK ws)
def cO (trP : List (List Nat)) (mode : Nat) (r : List Nat) : List Nat × List Nat :=
 if mode == 4 then
   match r with | idx :: r' => (trP.getD idx [],r') | [] => ([],[])
 else zI mode r
def bT (trP : List (List Nat)) : Nat -> List Nat -> List OptSpec × List Nat
 | 0,r => ([],r)
 | k + 1,tag :: a :: km :: r =>
   let isDag := decide (5 <= tag)
   let mode := if isDag then tag - 5 else tag
   let p := cO trP mode r
   let o := if isDag then OptSpec.dag a km p.1 else OptSpec.cover a km p.1
   let q := bT trP k p.2
   (o :: q.1,q.2)
 | _ + 1,_ => ([],[])
def cD (trP : List (List Nat)) : Nat -> List Nat -> List CaseSpec
 | 0,_ => []
 | k + 1,tag :: r =>
   if tag == 0 then
     match r with
     | hm :: km :: tm :: r' =>
       let p := cO trP tm r'
       CaseSpec.relaxed hm km p.1 :: cD trP k p.2
     | _ => []
   else
     let q := bT trP tag r
     CaseSpec.perOpt q.1 :: cD trP k q.2
 | _ + 1,[] => []
def decS (trP : List (List Nat)) (k lastK : Nat) (ws : List Nat) : List CaseSpec :=
 cD trP k (decVW lastK ws)
def bU (ms : List Matching) : Nat -> List Nat -> List (Matching × Nat)
 | 0,_ => []
 | k + 1,i :: u :: r => (ms.getD i [],u) :: bU ms k r
 | _ + 1,_ => []
def decCL (ms : List Matching) (k lastK : Nat) (ws : List Nat) : List (Matching × Nat) :=
 bU ms k (decVW lastK ws)
def cC : Nat -> List Nat -> List (Nat × List Nat)
 | 0,_ => []
 | k + 1,ci :: mode :: r =>
   let p := zI mode r
   (ci,p.1) :: cC k p.2
 | _ + 1,_ => []
def cK (k lastK : Nat) (ws : List Nat) : List (Nat × List Nat) :=
 cC k (decVW lastK ws)
abbrev cE (m : Matching) (u ac : Nat) (r : List OptSpec) : Bool :=
 (j1 m u).all (fun a => decide (uA ac = a) || r.any fun s => s.covers m u a)
abbrev e6 (n : Nat) (bs : List (List (Nat × List Nat))) : Bool :=
 (List.range n).all (fun k => bs.any (fun ps => ps.any (fun p => p.1 == k)))
def trP : List (List Nat) := decTrs 54 64 [0xf47d1ffe310a8678082ffd2702845180c2798824085f0bda25088211c841240410806108421743f0842d10a0678882488827084d110430104c108a2208421,0xa5e650bff6852f3384374050108e020bff0ffe11b55210c21284423747d1fc3d1fc231bd82e19242086368c6328c6318c60e0bff1a1022808248421008dd1,0xbbbde8fbde8fbde0fa3e8fbd1f7bd18fa3e0fa3e8fa3e8fa3ffc63118b637ffffb47fffda30605ff8c2c508a11089d1f46d28c4281bff28902ffde70285f0,0xfca51107631c603086378c6348c6318c60e09094a52f4a5254a5294944418887280c2e85311a4750c221d84711e4250806d09429087210844308521084081,0x23bd1f3a3f8c6f0fc610842f6908341bff3bc8a17fe778c0c11422113a3e8d251885031c2308703485e13c4310a42024bbd2f7a5ff4bfe17ff297a5ef4bf2,0x7c3f08daa7092620bff1ffe30384d2104d3104b5104610bbfffc6f0fc21085ed20bc6284a10b4301]
def dLf (m : Matching) (u ac : Nat) : SeedBoard -> Bool := let cw := q9 m;let a := uA ac;fun q => aSB cw m u a q && lM m q
abbrev CB := y7
def cl0 := decCL mLs 9 35 [0x69c38ad430a5530bd028fd028ad429b8514aa534e44]
def s0 := decS trP 9 51 [0xa0694a6e55d914985034b5372ae88528b2ca6376ae48f1622cb6356ae48914a2cbc374ae4832923427298cdb9b2247481396c669cd91a38c09cbc336c6c83,0xc5278c5318c6293808311fb3855a9aa56431c2e31cb1a5d29ba564113e90c48afee919bd239866867fef0a62475f7c8cde90cccc1e0e900cad4d4abb21434,0xaec840c031a5574a6e95911e1c424bb5354ac88228b2ca6376ac48f1622cb6356ac48914a2cbc374ac483591b0a2a54d533a02c8fa2654ddbd30302172298,0x3fff8c0a3fe8f5a5615999f010ff23d6159183d1fe61b5792af08a17a01c5792]
theorem b0 : CK cl0 s0 = true := by decide +kernel
theorem d9v : cE (mAt 7) 360 0 [] = true := by decide +kernel
def d9t := selectMask 8149 (vU (mAt 7) 360)
def d9tr := qI 28 [0xf1fff1ffff170003,0xe0fffff1ffff] 1 [0x16]
def d9l := vF d9t d9tr
theorem d9c : dRn (mAt 7) 360 0 d9l d9t d9tr := by decide +kernel
set_option maxHeartbeats 0 in
theorem d9o : d9l.all (dLf (mAt 7) 360 0) = true := by decide +kernel
def dD := [((mAt 7),360)]
def cl1 := decCL mLs 2 8 [0xfa070d307]
def s1 := decS trP 2 98 [0x843d0fc210844a4f87b9e9eb4ac2b3407508844e87e1024210f43f084291106a1ef2a7ac2b24083fec4f5a56450f43ce5434ace5999141a6201b5652cc885,0x9d23485850942589421086430846148431084227159def43def43d0f7bd0f3bd0f7a1ef43f087a1f742108421ef7bd0f7bce87bd0f43de87bd0f41df8421e,0x110a42411ba1e8421e87ff18428170ff914e280042e853f0a44271fb20408968e85c9461fc569384a23e4730f42f49623a1e23887a1684b10e87d0dc238]
theorem b1 : CK cl1 s1 = true := by decide +kernel
def c12r : List OptSpec := [oD 561 16281 (rt 98 [0xe0ee0000000041,0xe0ee00e0e00000ee,0xe0ee0e00ee00004e,0xfe7ff770e0e0000e,0xe0e00e0ee7ee7fe7,0xee0eeee0e0ee0eee,238] 43 [0x607020040600,0xf0182c1a0b,739768388299277,0x4a23100803a1e,0x5229148a44a21,0x542916874562b,0x602b0f0c0602e,51])]
theorem eA : (j1 (mAt 7) 352).all (fun a => ((List.range (classes (mAt 7)).length).all fun v => decide ((optCaps (mAt 7) 352 a).getD v 0 <= (uC (classes (mAt 7)).length 21275794).getD v 0)) || c12r.any fun s => s.covers (mAt 7) 352 a) = true := by decide +kernel
theorem eB : c12r.all (OptSpec.check (mAt 7) 352 (vU (mAt 7) 352)) = true := by decide +kernel
def e1 := selectMask 16317 (vU (mAt 7) 352)
def c12h := nx 7 e1
theorem eC : jO (uC 9 21275794) e1 7 ≠ 0 := by decide +kernel
def cY := cK 3 34 [0xbf9d1f461087afe84217bc5d0f4210842118fbd1f45d7f5e1085ef1f5fd7840f78c6748fa37bfaf0840f0842f7bde718c7c1bde1e84210bde718d24b55860,0xf4ee794e51ac398af25e2725687f15c4650918540c6318c437f7a3e8def7bc6f7bdc31f5e318c6f7bcfde8f83ef7a1e843de87a10845de87bd0842118c631,0xbc0f7a4fd1bdfd7842103c210bdef79c631f44f787a10842f79c631a48c5c8c2ea5bb3cc738ddab35da5e97235a5752e2b52ec6599f29ca7d1e9f653c6f15,0xf47d1f5fcebc210bc210bde37bc62e8fa37bde37bde31a4e49448621f09c95e3085791a4262386318c631bf8308423e84210846318c4f4bdef78421ebc210,0xe0e11a4350a421485881b06218c631bfa3084230842018c631bd3debfafe8ba108c6378c631bdfdebbafe8c2108c637f43de81ef49faf78c6e7f5ef18def4,0x5acc399a5268f4ef1ee39cbda782fa5e8da19a4fd0]
theorem e5 : CB (uC 9 21275794) (fun _ => false) c12h cY = true := by decide +kernel
def cX := cK 3 79 [0x8fa3ef41de84210f7a108c637f79de84210f4210843deb86318dfd7f461084631b9e7ebde318defe8fa3eb9e1085ef1bdee18fa3e8def1bde319ca8736463,0xf47de87bd0f3a10842178421ef4210b9fd7f5e1085ef38c6349149d19053c6a18b5244f4b31a43b8bda7a3c2768e61b85712c9210dc398a721285081b0631,0xbde318ce9262f63297d1ac6b0bd2508f8929c6109d2328f891c4230a42128c8d1842588c21684c81c3a3ef7a1e843de840febfbd087a10bdfd7f40f79c631,0x8dfd0f7a108421081efe8fa3ef5e1084210b9ef1bfaf0bde319d3d13de318fa3e8def1f7afe74210bde31f46f78c633746f7bc631f47d1bdef175ef18fa37,0xbc618c5294948768d21484e10f426817dd1f7bd0f421ef06318c637f5fdef5e218c6f7f5fd1f42118c6e7bcfd1f7a1ef43de842018c6318dfdebfafe8ba31,0x22938ea14ee2be6ea7d9ef3cc7bd783a16ec7d9cc2faaf8f8b423f8df1ad560ad4fd1fc670cda993c2948f21fc5b12f1312]
theorem e4 : CB (uC 9 21275794) (fun _ => false) c12h cX = true := by decide +kernel
def cW := cK 3 45 [0x77a10843d0842108c62e8c2108c210f42118dfc1f47def43d0842108422e842108463e8fa3ef7a0e8421084211f5ef0bde219d2318fa37bde318d24736066,0xbdc31a4631f47debfbd0840f78c63e8faf78c6349c949b8ce4aca18fc3109f8f89c215c6295a4a24e4a918e2f48fa380fa3486614a46d0990370c631f47de,0xbfbde87a10f41d085ef7f47d7bdef7b863ef47de8faf7f7a1ef3a1e87a1085efe8fafe75fde87bd08421e842103c210bdfd1f5efef420e84210bdefebc210,0xdc2d29c538a7652c6718d4f2894e11f6378bda733da708771da5b52d1a52e4710de2b88ec948fe1e85e12f438194330ac2588521148e2ef47de8f8f7bfa3e,0x74210843debfafe0c2108c637f43de842103de74f47d7bdfdebbbd7f42108421784217f1ef38c63e8c6f7bc634925181a0bf4fabf97737a6715c1b15acb38,0x85ad3b9b539c6f0ce2bc96c949461fc5b12f4642a43f0be2708c21238b2e8fbd0f7bce842108c63ef47d1f7a0ef43d0843d0f42108fbce842108c6fef43de,0x5bc6b1a733496d56a6656cc399d4b28f533296354c6a594427d8fb1e]
theorem e3 : CB (uC 9 21275794) (fun _ => false) c12h cW = true := by decide +kernel
def cV := cK 1 82 [0xbfbd077a10843d084210f7afe3fa30842318dfd0f7a103de74f47d1f7aeef4210bde37bc633f5fc18def7f47d1f5ef1bde21f47d1f5ef1bde319d24b56c69,0x1f23e87f17e4b1198690ec2d08521884d2393afebfbd1842110c6f18c637bcfd1f7a1e77bd0842118c7de8fa3e743de87a1087a1e8421177a1087a1084231,0x1b2bc5b2b7a708739bc5666c5792cc6b8ce2b6352b096633c5a94f1a94cca718e3129f1109fa3e87795f4ee6c4b71ac3509d251]
theorem e2 : CB (uC 9 21275794) (fun _ => false) c12h cV = true := by decide +kernel
theorem eD : e6 c12h.length [cY,cX,cW,cV] = true := by decide +kernel
def cU := [((mAt 7),352)]
def cl2 := decCL mLs 20 63 [0x2421c8432c207840788169019690e40b286a0368003e80032c00780061c007801680196802c81a0]
def s2 := decS trP 20 70 [0xc87ed9ed1487c3efc0929e82166a2b7352ce42246458c6e59c90c28d458e6a59890673ec598ce55c904ff8b5da4ab9218bb16e329572400722dc692ac484,0x186318c6378c6318c60e08fbb0e6349564019036a8b5d8caba009321631b96344592391639a9634413fff95a7038ffb3da96918501fb64b4521f8fbf35229,0xcd4f6a5a460c87ccd8f68a4e7bdef7bde37bdef7bc6020c434d6c34e6e5990860085d087e10b4c2875ae7c5ed1c4d019aa9515b19967441a2951631996644,0x2189b1ee3295624188217429ffce148852becc538a1a386034a6a999104484a1108dd0f4210f43f1842816bfe29c50d7fc32a6eddd904fffe3fffe309a87c,0x8a4321fb67b4521f0fbf024a19bea2cc672a68820ffe2d7692a688b4d45b8ca54d106245478c6e59890c286c78e6a59890473ec798ce558904ff8f5da4ab1,0xac308cc36e6a5991043222551e3199664019032a8f5d8cab20083190b18dcb1a22c91a8b1cd4b1a209ffffe569c103fecf6a5a461407ed92d1487e3efcd4,0x2436cf194bb900687f9af6acaf1ad1243dcf1cce51204f73d732f4480354f5cce39210d010652a86d8dcb32]
theorem b2 : CK cl2 s2 = true := by decide +kernel
def cl3 := decCL mLs 4 12 [0x148228843108e21]
def s3 := decS trP 4 56 [0xbcaf240770ec2d896a3315a1684611a42908896e8fa3e8fff18fa3e8fdd1fc6318c6368c631f45d1f7ff6f47dffda3195062f8ffb35e282069b373378e483,0xd5b1a21052207b737356ec40288bdb35ed595e35a2482a6c9d8d3b920454d9631a672400a192c634ec4840f21684c23707d1f47fffdbfffda31a08311ff66,0x84269fbf69ca900a43fd9af3a4af341a901871e26356e68290c704e6a9cd103516cdc]
theorem b3 : CK cl3 s3 = true := by decide +kernel
def cl4 := decCL mLs 1 3 [0x2e81]
def s4 := decS trP 1 8 [0xd83bd8121]
set_option maxHeartbeats 0 in
theorem b4 : CK cl4 s4 = true := by decide +kernel
def cl5 := decCL mLs 3 9 [0x1a053408e81]
def s5 := decS trP 3 83 [0xc82accb18d2ba00a81fecd58d64914c37f86b14803388e39b57641921084023747d1f47ff8c68158ff535e28206b337336aec82]
theorem b5 : CK cl5 s5 = true := by decide +kernel
def cl6 := decCL mLs 1 3 [0x2a81]
def s6 := decS trP 1 60 [0x8fa3e8c63e8fe218fbde8fa3ef47de8fa2e8c63e8fa3f8c631b7bce8fa3ef47de8fa3e8c62e8fa3f8c631f7bd1f47ce8c63e8fa3e8fe318da6e6f07fe8102,0x8fa3e8fa3e8fff18c7c1f46318fbde8fbd1f47ce8fa31f463e8fa31fc621b7bde8fbde8fbd1f7a2e8fbd1f7a3ef463e8fa2e8fa3e8fbf1fc631f7bc1f47de,0xe5311f8f51f4618c72788f47c8f21ec5792c43e1d43d0c629c8e21d0f21c85b128431090613842109420189acef7a3ef7a3ef7a2e8fa3ef47def463e8fa2e,0xdaed5b4b319f33cac538ad256ccf19c53a9c5291fe3f0c72923da948f31ec5f93ba253c47f8f52f49dcde9de3c8779794ee6b4e31b635cae25f2da5c8d719,0x15477e8e914b796cce59dd3b0b51bab4e73ce29c85b6ca5b138e710e4ad0642d29c33887215]
set_option maxHeartbeats 0 in
theorem b6 : CK cl6 s6 = true := by decide +kernel
def cl7 := decCL mLs 4 12 [0x46021c053808a81]
def s7 := decS trP 4 18 [0x8fe31347d1fc6318c63ffc7c1f47f18c3d1f47f185a4526c3ff9ab1ac90635ad695ad6b5ad6b5a5110621efc5dccbd31003a88e399776418c8ca9b9ab5640,0x805c32ff62eca59d003720f772c632ee801a4612f1352f4390b72548e0708ca12c4690842037ba3e8c7d18fa300fa3f8c6de8fa31f46310c2318c7ff8fa3e,0x190b044e97a518c6d294a52]
theorem b7 : CK cl7 s7 = true := by decide +kernel
theorem e7 : cE (mAt 1) 176 0 [] = true := by decide +kernel
def d3 := selectMask 3567 (vU (mAt 1) 176)
def d46tr := qI 157 [0x11e1e1ffff211064,0xee11ee1e1f1ffff2,0xffffe2fffff21ee1,0x1ee1fff21fff2110,0x1ee1e1e1fffe211e,0xfe1fe1ffef2fff21,0x1ff1111112ee1ee1,0x1e1e1fe1f11e1e1e,0xffe201eff0eff021,0xe1e1ffefe2eff] 39 [0x1a0f0683c0804,0x5827078481e11,0x34340d0d0142c,0x8245218f47a0a,0xaa55279389c45,0x26a0095c9e57,0x190de01]
def d46l := vF d3 d46tr
theorem e9 : dRn (mAt 1) 176 0 d46l d3 d46tr := by decide +kernel
set_option maxHeartbeats 0 in
theorem e8 : d46l.all (dLf (mAt 1) 176 0) = true := by decide +kernel
def cT := [((mAt 1),176)]
def cl8 := decCL mLs 4 12 [0x3402e8053008e01]
def s8 := decS trP 4 15 [0x97e528c610b317b4ffe6ac6b242210088d6b7ad191ad6f5a51b5a56b5a51808374cbe2cc699d0c08a445d8d33220c318c631b46318c63070555b9399a7640,0x9421e87a1ef4bde93bde97a3e8c63ef47d1f063194a1294a10f7a1e83bd1ffe5e8fa3ffcbd1f0bd2f7e5f94a5e97e528861e8fa5e97bf2fca5e887de97a5f,0xac23e8643686613843108424b249de87bd0f4bd2f0bd1f47de8c7d1f47de88652f43d2f4bd28c6318863194bd0f4bd2f7bd1f07d18cbd1f47de8c63290a52,0x8c65c8521b2ca108ca9c8578bc5332bc69ccf21b5c210952148649394a18fc2f89e0f09f63e87a1394723b4690ee2b0ada322da5887f18e4e11c0e51dc398,0xa42108048e8fa3f8c7d1f47f18c02f0ff63a4501e43d0a625484210099d1f47f18fa3e8be319c631f47d1fc6338083b0ff60409d6ade79ce69de5b4da4330,0xc82a54d4d5bb200b11]
theorem b8 : CK cl8 s8 = true := by decide +kernel
def cl9 := decCL mLs 1 3 [0x2a01]
def s9 := decS trP 1 41 [0x9fa76b4e7e17bd3f4fdef5bde8c63634fd6b4e72f7a7e9fad61dbd6b4e7eb7adeb7bd374fd18c6739ce76b4a5e17bd2b5ad2b5ad694a100d033b06fff8102,0xf7a7ef5bd694adef0bdef7a3e8c652b5a7eb3adef4bd28c6328c632b3bd2f7a5e8fe318ca56b3a7e97a5e95bd68c636b1ad694bd2f4ad694a73f3bd2f7a5e,0xf07def47def463ef7a3e886d3f7ad69ce5e9fa76b0e7e97bd3f4ed6b4edeb1a73f4fd3f7a3e8fe31f3a3ef47d18fa3e8c6d3f1bd1f7a31b5ad39ca5e83bd3,0xd4a11842369e4989e61d87696d4e44c4af1bc33cada5b2e25c8ce1884f5280fd1dc3589e23c8c4528c61984790f4261a1e6ef43de83bd2f7a5ef4fd3f7bde,0xac399a061cc7e97d4a15a634596311ae35585ab65c2b68573b86ad7d2316e4f39ee3d0bc1d2bc65c8d71ae57ad857b2ac730dcab95d2b996e3186794ba3d4,0xf47d1f47ff8c6c20fc37f44748a17e3eb7e9fe5acd2d9c06f4d6ab6d7735d62618535f9df50cda56f2e1afcb71e4612ad9bcc5691d6734e67019fb3ba7f56,0x3e4790f0610bc2788521084049747d1f47ff8c7d1f47c1ffe31]
theorem b9 : CK cl9 s9 = true := by decide +kernel
def dY := decCL mLs 8 22 [0x1890f12292451486291c52948729]
def s10 := decS trP 8 9 [0xd481da39ab6340090b347356cc40120a5b3c634ce401b0ff335e292065b47336ee482090db4c652ce401a1fe6bdab1acd243dd31ccbd1200d54d732ee483,0xd0178ae25a8d43c8761684e10e42a253a3e8fa3e8fdff8c7d1f47d1f47fffc43e8fa31ffe318c6318c062cbfe6bdab1acd0476cf1ccad3201d83d732aec83,0x3236678ca55]
theorem b10 : CK dY s10 = true := by decide +kernel
def dX := decCL mLs 1 3 [0x2e89]
def s11 := decS trP 1 8 [0xd83dd8121]
set_option maxHeartbeats 0 in
theorem b11 : CK dX s11 = true := by decide +kernel
def dW := decCL mLs 3 9 [0x1a253448e89]
def s12 := decS trP 3 89 [0x3212b32c634ae802a07fb35635924530efe1ac5200e6238e6d5d9061842908420123a3e8fa3e8ffff8c68171ff535e2820ab337336aec82]
theorem b12 : CK dW s12 = true := by decide +kernel
def dV := decCL mLs 34 15 [0x83c3e83cd178a6f14e2e0da0d0fa0d3418e830f06130c2e182a318c24585606d0587d05869458691586d0507d052a093412e8253048e095c121c24544aa89,0xaa1886910c0368860e]
def s13 := decS trP 34 25 [0xffed18d04191fdb02021b907bb9e31967401915337356ac802a8f7d1d22968710e42788521084047747d1f47ff8c7c18fe31f47d1f47ff8c6c20ec7fc8102,0x90056237c195376eec0320a1b16356cc804944611cb48a6ad99006455c54de3bb00c8686c5d8d33a006e44d6e6e6699900788721685824745d1f47dfffedf,0x8c6f3842852546fff836acad5d00728d21184e90b428133af7bbafe8c6f7bd3d7f4637b9e318faf18c6f1bde9390c5419ffd0dab2b6720158898d834a6a99,0x86f8df2ba9509885e1f85f13f47c2f46f0ce21c85a181860e87a1e3def7bdfd7f5fd18defe75fdebc631bde7087a1e75e31bdefebdfd7bfae78c637bc6f7,0xf7afebfbc28c6318c7d2f7bd18c7c18c632f7a3ef47d18c7c18c6318c63295fd2f4bc18c631946318ca57bd26f75463ffe41a5354cc80f9fff3844e3ed806,0xf4bdef47d18c622f7a3ef47de8c6318fa2194bd7f4bde8c63ef462294af7a7afebfbde97a21f463e97bde8fbd18c622f7a3ef47d1f46318fa2194af294af7,0xea5d8cf16e52d188f52843d8a725a8dc548ce1984391942ce2c5de97bc2f5efe97bd7f7afef47ce8c6318fa318c6f7f4bc7bdfd7bca5ebfafef4bc18fa31,0x9ef3cc6e96eb312cc659d637a8f59e8fe1acdf12a5a02e57d0be6d8d7a165621884e1d86713a23d3f46b0ce3189dd1094230cc212b4f42f4f10e43d09425d,0xe07db9eb4ac6b3406028d4959d33920ae4becd5953392011535674cc4841c4415cd19a52b900a74fdb1d0c698e4f928e61cc6030e6253fe7f584afd7c2fa,0x3d635920f7bcaf7946090ffc6ae65e98401e6115ccbbb20c582275d36374ac8032079946692ae80d85b11c43d0884ae9fa7e8de63f47f38c63e8ce718de42,0x84a112068e87a1ef47de8def7bf8f795fd7bd3d1f7a5e979d795e9297a3e97bd2bc8f494bd2f4af494a3184083f8dfff1ab3967400042e8dff1bca01407fd,0xf4a9494a31841eec0c77ef894d533203ff09c4a3edc060a2108482377a1e87e1f8422159f3702024e4ac4a43b18c2b88723854650c42988fa1054330a623c,0xa7a9ebfaf7952f7bd09e8fbd2f4af7a4af7bc85e8fa5ef4a94a5e5ea7897a5252f4bd2bde528c5de8fbd1a5294f47de978549529297a3e97bd2bc89494bd2,0xf4857bfa34f53de94a94a50918fa1ef47de8fbd4f50f7bd2f7bca94f47de9785ebde92f53d4bd2929783e97bd2a52f2a52929785e952929463e87bd1f783e,0x8fe5687399c4fe8b53128e338a6a7b37a7b8cb1be57d2d1392b4618c5276874768da12c53128464a86614c47909422c261de87bd0f783ef4694a53d1bfafe,0xa66400c48bf0654ddbbb00676ac29dd42b2f636197b32a4b53cc758e861ac5e9394713f5faca5fb3c47d4f6af957adc9d23b87316a3315bcbf1be374acd56,0xc5041c0c3e9f476a6e99880a299298ddb9923c30992d8d5b992249325b9ba7324194518b298cdbb9224348b2d8cd3b9234318b2dccdb3920c31216360d29a,0x1723285023747fe7de318fa3fffef18c67010687f740808b240d63114a9aa764016481f6432a6ef1d81b0b623086a15095d3f4fd18e073f4fd38c6339ce73,0xa5a769a1f180c3ee9ed4b48c70cea6e7315c90c19d530de2b9211ffa4487d64f59d63599891a4ee53e3a1a5656ce4290c2a1b5654ce4802c221b5656cc484,0xc8421008dde8fe3e8fe3180561f7cf6]
set_option maxHeartbeats 0 in
theorem b13 : CK dV s13 = true := by decide +kernel
def dU := decCL mLs 5 18 [0x510c4d10c5218932189431]
def s14 := decS trP 5 73 [0xe4bb9210d09844e8fa3fffef188541ff4f6bd696a56768d6c800421f47f18cc270ef67b5eb4b52b1ad5070cea6cd2d5c90c19d51d9dab92007147696ac485,0x8ca13c43908420253bd2f4bdf90bd2f4bf2fca5ffcafe90bf297bd2fcbd2fca5788c580ff67ac6b241cf7bdef7bcaf7bdef7944418877f35792f444064d15,0x8dfd1f46310fa3effff28c6fef47d17ffff947fffca318fa3f7fff28c7d1f47f18de90293cdfec0808481ccd19a4b3900b41fdcf5a56359a558af25e8c050,0x2d9032d6cdcddb3101312a5a92e9a90c4610c42908d05e8c61bc4a90842030c1d1f4631f7a3e8fffe7ca3fffe51]
theorem b14 : CK dU s14 = true := by decide +kernel
def dT := decCL mLs 5 20 [0x1c0313c031150311483124431]
def s15 := decS trP 5 95 [0x97e5e93e528c7d1f47ff94637a18bf5ff67ad2b1acd08840223defebca87bdfd7a4af7a5ef7a4a220dd1dd92b3a672315d1dd9ab2a67240061335674cc484,0xac3d8af2728dc3a86a13c4790a42450f1d1f4631f7a3e8fa5e93bd29465294a31bfa3e88631f47de97a5e94a31bbbd1f47d2f4bdf97e5288a5294631f47de,0xfca518fa31ffe518dc83d9ff502042c109db9b9bc56401422113a5e95e929402918fbd37378c6806c4e9784e67843509e2708d2562725687615e4e51c8f51,0xfca31b90763ff83845029c3f0be2569403e8ea1a84e91d43e1e43d0ac23c87a121862e8fa3e8fbd2fc9d297a52fca518fa3e8f83e97a5e97ff297bd2fc9d2,0x489950dcce33201b94947a3d47f0f627495a1f0fa3185f11a4250a8dee97a5ef07de8fe31946318ca5e8ba3ef4bde97e528ca529063ef47d1ffe51]
theorem b15 : CK dT s15 = true := by decide +kernel
def dS := decCL mLs 1 4 [0x74031]
def s16 := decS trP 1 22 [0x5a1fbc38452f9fe728987af00c2]
theorem b16 : CK dS s16 = true := by decide +kernel
def dR := decCL mLs 1 4 [0x34031]
def s17 := decS trP 1 82 [0xbc21ebfafebf9ff87bf0bde729fa5ef49d3f4fffbfbd7f5fdfbddd7f5ff7fdef09ce5ef4dd3fffd7ffef09fff7f5cfebfaf7fdef09ce528c549f0fd9f8102,0xac2501da5087a16a4ed1986d19c2d88421284143cba3e8fa3ef4a7e9fa43f7afef5fdebfbf0f7fe7f43d0843d0f43d085cf3f7bdef43def43def41dff5ffe,0xc74708a037e5a1382bd49cbb0f6354a7130ac2598ca14e4aa39473184310a4233452328fe1f84a53f1f918c7d0fc23e8743a9d6398731194305c4b90de350,0xb8962340fa1b85f13a4690d0a1384b108425080dee97a5ff4bf297bc2f7a5ff4bfe97ff297bc2f7a5efcbfe97ff29422317075]
set_option maxHeartbeats 0 in
theorem b17 : CK dR s17 = true := by decide +kernel
def dQ := decCL mLs 3 12 [0x1d8321f83254031]
def s18 := decS trP 3 2 [0xcdf37b4d287fcf9bda4973fe8cded24b9ff3da2943fe8cdf37c4d287fcf9be24973fe7c452e7fd19be64973fe7cc5257603cb7332a6c8d090b2a0b9bc6640,0xbf919be6f8b4e890042e84e10c44272ff2196399a5343293b00cedccd29a208958067ac66d4d10887fd19be6f8bda8943fe7cdf17b4d287fcf8bda4943fe8,0x107]
theorem b18 : CK dQ s18 = true := by decide +kernel
def dP := decCL mLs 6 23 [0xac20cac20c2a268853906439c832]
def s19 := decS trP 6 88 [0xca3055399a63441061582b18cdb1a20c0113a1e87e1088507eecf69da480044e87a1f842f10a4fdd8ed140b87fe4d38a5fffca3031ffa3da26170ffc8125,0x386750de33a562421b61c7694ac4860c6a1cc654ac48339f62cc672ae4827fc5aed255c90c6d8b7194ab92005916e349562423ff2bce303877f89f169c8c5,0x11702c6374a6884940629e458e6a94d044ffce441ff27b52d230ba3fe4968a45d1ff46a452ffd3ffa4e481ff27b44cffd2779187fc80c5]
theorem b19 : CK dP s19 = true := by decide +kernel
def dO := decCL mLs 8 28 [0xf0330da020fa021e04195042e083c10f82]
def s20 := decS trP 8 18 [0xfc2108da420e83ff9f17b471340be1ffcf68e24917c3ff9f11c49288402277edff7e168c82a0ffc7c5ed240bc1ffcf68a45e0ffe7c45250ee03b7332b4c87,0x41ff33e2d48e26629b101539a9574410b501631b957440c6348c630924fd98b1cd4ab2090640eb22d7632ae804c4a10e422123bfffc7dffc60ffc3d0843d0,0xa4ef240bfa91a9130a10e8750bc278842168404873a3f8fa3f8c69e8fa3f887de8fe3e8fe31a427690c511dfb33da287c614bced240efd980c527ff1a42f2,0xeec827fe11b147cf9f17b4710950c71c6a2b6332cec801c603c6332ccc8a16223c6332ee8847fff1ffff19c943be627b52d233e379da461dfb025a267d3ff,0xac6860c2f520f7a156399564110f3015bb9956441c07ff8af58cab2211ff94e257732289942c4434a6a9991042085df847f18c6149856ff8a2852e2195376,0x1ff8c210b5503edcf8b62d7]
theorem b20 : CK dO s20 = true := by decide +kernel
def dN := decCL mLs 8 27 [0xa434446188d2346461c8c31a0661cd033]
def s21 := decS trP 8 90 [0x200d53d7338e4841842e8fff3b46300a5fda9af58c9024d201a6734ac8850a3900d631a56411bff1b107fd163133fff9c6061fe66ac4cf8feb681877d80c3,0x8fa3f8c63e8fe31b48a4887ff35635920c6b5ad6b5a56b5ad6b4a220c5ff17772f44400d2a38ee5dc9061a1fe6bdab2bc6b4490f73c733944813dcf5ccbd1,0xd9e31b772016c81f7cb194bb901392b4210842708e07086a1584690d420263df18c631f47d1fc634f45d18c6de8fa318fa31fc4368c631ffe3e8fa3f8c49e,0x10ba56fda50a4c297fcd795e139a0d498c3ea131aa73610e13c37354c6c8a254dcd5b9a21052b4a52a4a5294a5170457d8bb2a672009032]
theorem b21 : CK dN s21 = true := by decide +kernel
def dM := decCL mLs 1 3 [0x2b83]
def s22 := decS trP 1 11 [0x3ff19903fe00c1]
set_option maxHeartbeats 0 in
theorem b22 : CK dM s22 = true := by decide +kernel
def dL := decCL mLs 3 8 [0x60d1c18b83]
def s23 := decS trP 3 98 [0xc40f7058ca55d01ffffed4ffff6a4581ff8d58d6467fe34b143fd86b130036c0e3b957641921084023747d1f47ff8c66158bfe35e28206dc37372aec82]
theorem b23 : CK dL s23 = true := by decide +kernel
def dK := decCL mLs 4 12 [0xe063c0c541aa83]
def s24 := decS trP 4 18 [0xf47d1ffe318907d17fa38a0588d83a86e17c4b11d434684612c4210b420373a3e8fe3f8c7ce8fbd1f7e3ff47ff8c7ce8fbd1f7e3ff47ff8c6c31685ff0102,0x84f14a42d0c0a1085e10c46d0c9a1084f10a465083a1084610a42108185277bde8fbdef47de8bbd1f47def47d1f47de8bbd1f7a31f7a3ef47df8bfd1f47d1,0x8c7d1f47d1fbe31f47d1ffa3f8c6de8ba3effede8fbffb463298c5f1ffc6bc50417706e6671d9066212d837356acc0a85311c42a2e4630ae230962190fa1a,0x813b19774408f702c632ce8801ca058c65d91081e42d09846e0fa3e8ffffb7fffb463310623ff8d795e480ce1985311d4361b42d08c2308521012c318c631,0x511eec6bdab2bc6b44907b]
set_option maxHeartbeats 0 in
theorem b24 : CK dK s24 = true := by decide +kernel
theorem dA : cE (mAt 3) 168 0 [] = true := by decide +kernel
def cS := selectMask 4090 (vU (mAt 3) 168)
def d143tr := qI 131 [0xf41fff4fff421163,0xe1e1eefff2effff2,0x1fffff21fffff211,0xfff21fff2114ee1e,0xe1e1ffff211e1e1e,0xe1efff2fff211ee1,0xe1f112ee1ee1ef1f,0x1e1e1e1ef11e1e1e,0x111] 30 [0x4a080a0381c0a,0x762d190b44a1e,0x94441d070761c,0x451251209844,0xc572b8180451]
def d143l := vF cS d143tr
theorem dC : dRn (mAt 3) 168 0 d143l cS d143tr := by decide +kernel
set_option maxHeartbeats 0 in
theorem dB : d143l.all (dLf (mAt 3) 168 0) = true := by decide +kernel
def cI := [((mAt 3),168)]
def dJ := decCL mLs 5 15 [0x1a037406380d1818b03]
def s25 := decS trP 5 4 [0x8c631a5252b31797fe66ac6b242210088d6b7ad2a1ad6f5a92b5a96b5a92888373fe02cca59d0c0a9405d94b3220c508844e8fa36a462140d7bc139a97640,0xf7a3ef4bd2f4bd2907de97a5e97a528c634a3bd2f7a5ef53dea7bd1f07d18d2318c69497a94f3a3f8fe318d29e97a94f3a3e8c694f53dea7bd1f87d1fc634,0xcc2588c2150da1b8471284350aac91753d4f7bd2f3a5ef4bd1f4631f7a3e8ba318ca5494a54a7bd4f13de8fbd1ffe5ef4bf2f0bf2947ff97a3e97e5290634,0xcfa9f472b294e34c6f149af15c4ad9ad332a7d54a7e54cc71884f4184770a42dc9da151ca1587316a5291b1a10fc630dc2b895c7a8ee1cc5a93e4763943f0,0x81a9ab76600ca1784f10c4210804ce8fa3f747f18fa3e8ffd1fc634106a1fec7143e9ffd211387f3018429109af9b99b766034e798f29dd5b2dd5bb3a6754,0x31073]
theorem b25 : CK dJ s25 = true := by decide +kernel
def dI := decCL mLs 1 3 [0x2a03]
def s26 := decS trP 1 46 [0xb46318c6d6b58d4a7a1ef4bde953d4f4434a7a5ef53dea7ad6b50318d292f529eb5ad4a789ea7a918c6318d2929785ef4ad6b4ad6b5a52841ee887bef8102,0xf47d1f4634b5a5ea7896b53deb7bde8da94f789ea7e318c6d4f47d68c434a4a50f7a9ef53d6f79d1f4636b5bd4f7adeb79d1f7a3f946368c636b789eb4631,0xc4af997336a75369e23d84b96847a6846d1b4274aca3d26a558c318e4e51b8a50f42f08f21e84d84c39d0f7a1ef7a5ef4a9ea4431a53d2f7adeb7bd4f5096,0xf6c7142fd3a53509737ecc1f4cc29494e1e85e0184314a423f87f14d2694d4f39ee39eb5dd2bc673cee1cd5b8ca5352ee630ddab35c29e96f32e66d3c27d4,0x8fa5f94a518d3d1f7a4e97a5e94a318d29ef4bce97bd4f7a9ef47d18d2218d292f529e8fe318d28e97a94f7a31a53d4f7a8e8fa3f8c6918c69494ac946c3d,0x8505a8d61e8531584383c4a919431097a3516a3886b1384790ba21885210c4310a205e753d4f7bd2f7a4ef4a318fa3e8c632952429529ef53d4f47d1ffe4e,0x558d79ae5649f5652cc67ccfa783c2938eb30e5fd3d9ed3c47308c25a]
theorem b26 : CK dI s26 = true := by decide +kernel
def dH := decCL mLs 22 84 [0x54037740371c0375c037160370e0371e0370c8374c837486e30dc380d83c0d8320d9320d921b0b01a8f01a8a81a8c351d0341f034]
def s27 := decS trP 22 72 [0xac822611574c694c64075d603b7334ac886b09fff8f18cdab2089f1fc616307f93e2f6918390ffe88ded248721ffcf68a4390ffe7c45250f604b7332aec85,0x2061217698ea5988190b044e8fa3294a5295e310b461ef626e6e59901fffc2f289c7bb9ed131e5118f7137332eec221c472c1b1ba5644246702379937354,0xe9ff356290e9ff35e2913e08ee655d90a1a9093a9639a63407c2d6b5a76b5ad69c9c1ffcb2899ff9fe72ac101fecd5898a10be16f5ad3b5a169caa1707ff,0x687381c736e6c830915b4c672ec40c216e78ce9cc8086ec0ddccb3220e07ffcf18cb3220910842011bff0f43d0ffa1f842350bdff35ed59203a7fcf1b5649,0xe6e5990024376078c65d901ffb4883af8d7898721d708e665dd904c216f02c634e680ffca040fb66acab231a14089d0b4bd687e50b5ad6b4c21807ff15628,0x61119c0b1aa66406103ae0a9bb776014ad294a7294a52945c10d77837334cc80fffedfb4a083ef20304242ce08]
theorem b27 : CK dH s27 = true := by decide +kernel
def dG := decCL mLs 7 23 [0x1038150381070a0e021c0621c0c38]
def s28 := decS trP 7 66 [0x74edff5a74f92dff5a93fda9ffda93908397fcd5956484420111ad6f5a7435adeb5276b52d6b5272106effb777864628442274bd2a4e520a1ff0c776e6463,0xac8c6a09f86ee70d84387e031dcb9b20c73b4e73a4e739ce72704fe8b654ec40fffe36ffe3694d6ff9ab2ac8c38be2dcde39231f10c736ee4831721884023,0x7420f906ca95900733fc0909094a52d4a5274a52949c841888ff83654e680fffe16ffe169516ff9ab2]
theorem b28 : CK dG s28 = true := by decide +kernel
theorem d7 : cE (mAt 24) 40 0 [] = true := by decide +kernel
def cR := selectMask 1006 (vU (mAt 24) 40)
def d179tr := qI 28 [0xf6fff64ff6fff642,0xff6ff64ff6ff] 0 []
def d179l := vF cR d179tr
theorem d9 : dRn (mAt 24) 40 0 d179l cR d179tr := by decide +kernel
set_option maxHeartbeats 0 in
theorem d8 : d179l.all (dLf (mAt 24) 40 0) = true := by decide +kernel
def cH := [((mAt 24),40)]
def dF := decCL mLs 1 3 [0x2038]
def s29 := decS trP 1 30 [0x84a5296a5292a5294a4a220c447ee1b297640]
theorem b29 : CK dF s29 = true := by decide +kernel
theorem d4 : cE (mAt 24) 48 0 [] = true := by decide +kernel
def cQ := selectMask 1006 (vU (mAt 24) 48)
def d181tr := qI 29 [0xff63ff6ff6fff632,0xf6ff63ff6ff6f] 0 []
def d181l := vF cQ d181tr
theorem d6 : dRn (mAt 24) 48 0 d181l cQ d181tr := by decide +kernel
set_option maxHeartbeats 0 in
theorem d5 : d181l.all (dLf (mAt 24) 48 0) = true := by decide +kernel
def cG := [((mAt 24),48)]
def dE := decCL mLs 23 92 [0x4c03c1c03c5c03c0e03c1e03c4483c50781887830f1300ec380ec3c0ed41d8621d86340e85c0e83c0e856907229c8392403814038340380c038]
def s30 := decS trP 23 20 [0x9cc74f4fd3fd273b5bdea7896b5ad69d2d6b5292979d2f4a94a4a94a52528c4320c681fff40404730e7e0484639ce769ce729ce739ca020c447c6db1a7640,0xa4bd3f4dd3fd3d4f53d4a5bd4a78d4a4e7e9fa7e9fbd4f5096f5bf4b5a7394bd1f785ef4bd4f52d6a53d2f789ef53de9ce76a7adeb7876b5292f5bd6f5bf3,0xb7a5e97a52f59d2f4bd294a529dadea79d694a56f5a739cad6f49d2f4bd39fa73fced6b5852a523ef4bde97adeb4c73b5bd2f7a9ea7a9ef4dd39dbd6f5ad4,0x9631ea591ca5e15cc21395205a4f91f43d4ad27536a708da16c5712e0e92ac3f8bf2768ec5a87a1ac4790b42ef2e5de8f9d1f7bd4f7a9e97a56b485ea7ade,0x8eb57ac651cc398b0694a5a538c731d66c194b31a5250ac254b2397ccb39f53d2bd5dab52728ee1d85b05c4750ec370ae2bf5c2b887616c4e95a2394f4ab1,0xd5b1a03ff3c46067fe88b5e72b4cc1e2a3055b19a73442a2b065319b73440c4978b2d8cdb1a2107420f902ca9d900fd94a5dc46d7e86d4ce6b996bb5e6bc1,0x48eaff9af1489f037732aec840cc8cc963a963403ce512047ad9639a66200ec82c5838ec6959006426b23c7352ac808b40611f342d7632ac801890578aed4,0xd003820ef02c652e68018103589631a76200c08aa9632a73200ec858585dcd33201eb1810279e8b1ccb32000227c3d0f43f0846a15bfe6bdab240eaff9ab1,0x13a5e95a7294429187fe81399a66407fff3848c7bcc0608486ec0b18cbb2022108482377a1e87e1f8424158f7735e281c875c1b99977641076414a62eca9c,0x1ca302059bb0bb1a764014221]
theorem b30 : CK dE s30 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem zX : producerCases18 = [cl0,dD,cl1,cU,cl2,cl3,cl4,cl5,cl6,cl7,cT,cl8,cl9,dY,dX,dW,dV,dU,dT,dS,dR,dQ,dP,dO,dN,dM,dL,dK,cI,dJ,dI,dH,dG,cH,dF,cG,dE].flatten := by decide +kernel
set_option maxRecDepth 65000 in
theorem noSmall {N : Nat} {D : OrderedCircuit N} {S : D.Sparse}
 (K : Realization S) (bound : S.excess <= 6)
   (mem : (K.matching,K.numbered.unbranchMask) ∈ producerCases18) : False := by
 rw [zX] at mem
 obtain ⟨blk,hblk,hmem⟩ := List.mem_flatten.mp mem
 simp only [List.mem_cons,List.not_mem_nil,or_false] at hblk
 rcases hblk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
 · exact kb K bound b0 hmem
 · simp only [dD,List.mem_singleton,Prod.mk.injEq] at hmem;exact cSD K bound hmem.1 hmem.2 d9v rfl (fun M => vE M d9c d9o)
 · exact kb K bound b1 hmem
 · simp only [cU,List.mem_singleton,Prod.mk.injEq] at hmem;exact cSC K bound hmem.1 hmem.2 eA eB (fun M => sSA M 7 eC eD (aC e5 (aC e4 (aC e3 (aC e2 (rfl))))))
 · exact kb K bound b2 hmem
 · exact kb K bound b3 hmem
 · exact kb K bound b4 hmem
 · exact kb K bound b5 hmem
 · exact kb K bound b6 hmem
 · exact kb K bound b7 hmem
 · simp only [cT,List.mem_singleton,Prod.mk.injEq] at hmem;exact cSD K bound hmem.1 hmem.2 e7 rfl (fun M => vE M e9 e8)
 · exact kb K bound b8 hmem
 · exact kb K bound b9 hmem
 · exact kb K bound b10 hmem
 · exact kb K bound b11 hmem
 · exact kb K bound b12 hmem
 · exact kb K bound b13 hmem
 · exact kb K bound b14 hmem
 · exact kb K bound b15 hmem
 · exact kb K bound b16 hmem
 · exact kb K bound b17 hmem
 · exact kb K bound b18 hmem
 · exact kb K bound b19 hmem
 · exact kb K bound b20 hmem
 · exact kb K bound b21 hmem
 · exact kb K bound b22 hmem
 · exact kb K bound b23 hmem
 · exact kb K bound b24 hmem
 · simp only [cI,List.mem_singleton,Prod.mk.injEq] at hmem;exact cSD K bound hmem.1 hmem.2 dA rfl (fun M => vE M dC dB)
 · exact kb K bound b25 hmem
 · exact kb K bound b26 hmem
 · exact kb K bound b27 hmem
 · exact kb K bound b28 hmem
 · simp only [cH,List.mem_singleton,Prod.mk.injEq] at hmem;exact cSD K bound hmem.1 hmem.2 d7 rfl (fun M => vE M d9 d8)
 · exact kb K bound b29 hmem
 · simp only [cG,List.mem_singleton,Prod.mk.injEq] at hmem;exact cSD K bound hmem.1 hmem.2 d4 rfl (fun M => vE M d6 d5)
 · exact kb K bound b30 hmem
end Target.Producer
namespace Target
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents
open PEqualNP.MetaComplexity.NestedCover
open Group4.Fanout OrderedBridge Finset
abbrev y8 (i j : Fin 6) : Bool := Nat.testBit 13111227907 (6 * i.val + j.val)
def targetWord : BitVec 36 := 13111227907
def roots12 : List (BitVec 36) :=
 [63,4032,258048,16515072,1056964608,67645734912,
  1090785345,2181570690,4363141380,8726282760,17452565520,34905131040]
def roots11 : List (BitVec 36) :=
 [63,4032,258048,16515072,1056964608,67645734912,
  1090785345,2181570690,4363141380,8726282760,17452565520]
def replayRoots12 : List (BitVec 36) :=
 [63,4032,258048,16515072,1056964608,67645734912,
  1090785345,2181570690,4363141380,8726282760,17452565520,0]
def wQ (i : Fin 5) : Fin 6 := ([0,1,2,3,4] : List (Fin 6)).getD i.val 0
def y3 (p : Fin 36) (i : Fin 12) : Bool :=
 decide (i.val = p.val / 6 \/ i.val = 6 + p.val % 6)
def qJ (p : Fin 36) (i : Fin 11) : Bool :=
 if h : i.val < 6 then decide (i.val = p.val / 6)
 else decide ((wQ ⟨i.val - 6,by have := i.isLt;omega⟩).val = p.val % 6)
def wI (r c : Fin 6) : Fin 36 :=
 ⟨6*r.val+c.val,by omega⟩
theorem z2 : ∀ (r c : Fin 6),
   Group4.Sized.readBit (wI r c).val targetWord = y8 r c := by decide +kernel
theorem z9 : ∀ (r c : Fin 6),List.ofFn (y3 (wI r c)) = oneEach r c := by
 decide +kernel
theorem aZ : ∀ p : Fin 36,
   roots12.map (Group4.Sized.readBit p.val) = List.ofFn (y3 p) := by decide +kernel
theorem zL : ∀ p : Fin 36,
   roots11.map (Group4.Sized.readBit p.val) = List.ofFn (qJ p) := by decide +kernel
theorem a5 (p : Fin 36) : ∃ (r c : Fin 6),wI r c = p := by
 let r : Fin 6 := ⟨p.val / 6,by omega⟩
 let c : Fin 6 := ⟨p.val % 6,by omega⟩
 refine ⟨r,c,Fin.ext ?_⟩
 change 6*(p.val/6)+p.val % 6 = p.val
 omega
theorem exactSamples12 {C : Circuit} :
   Group4.Sized.represents y3 targetWord C ↔ Represents y8 C := by
 constructor
 · intro good r c
   have value := good (wI r c)
   rwa [z9,z2] at value
 · intro good p
   obtain ⟨r,c,rfl⟩ := a5 p
   rw [z9,z2]
   exact good r c
theorem c8 {C : Circuit} (h : Monotone2 C) (correct : Represents y8 C) :
 ∃ D : Circuit,Monotone2 D /\ Represents y8 D /\ D.size ≤ C.size ∧
     eH 12 D /\ D.output + 1 = 12+D.size := by
 obtain ⟨D,legal,answer,budget,binary,last,_⟩ :=
   Group4.Sized.normalizeSamples y3 roots12 (by decide +kernel) aZ targetWord
     (by decide +kernel) h (exactSamples12.mpr correct)
 exact ⟨D,legal,exactSamples12.mp answer,budget,binary,last⟩
theorem bJ : ∀ (r c : Fin 6),c.val ≠ 5 →
   replayRoots12.map (Group4.Sized.readBit (wI r c).val) = oneEach r c := by decide +kernel
theorem bK (D : Circuit) (r : Fin 6) :
 replayRoots12.map (Group4.Sized.readBit (wI r ⟨5,by decide⟩).val) =
     eM 12 D {gM D r} := by
 have h1 : eM 12 D {gM D r} = List.ofFn (fun i : Fin 12 => decide (i.val = r.val)) := by
   unfold eM
   congr 1
   funext i
   simp [gM,eK,Fin.ext_iff]
 rw [h1]
 clear h1 D
 revert r
 decide +kernel
theorem zC : ∀ (r : Fin 6),y8 r ⟨5,by decide⟩ = false := by decide +kernel
theorem cB {C : Circuit} (hm : Monotone2 C) (hr : Represents y8 C) :
   ∃ E : Circuit,Monotone2 E /\ Group4.Sized.represents qJ targetWord E /\ E.size ≤ C.size := by
 obtain ⟨D,legal,answer,dsz,binary,last⟩ := c8 hm hr
 have input11 : ∀ x ∈ replayRoots12,Group4.Sized.Available roots11 x := by
   intro x hx
   simp only [replayRoots12,List.mem_cons,List.not_mem_nil,or_false] at hx
   rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
     unfold Group4.Sized.Available <;> decide +kernel
 have target : (Group4.Sized.wordRun D.gates replayRoots12).getD D.output 0 = targetWord := by
   apply BitVec.eq_of_getLsbD_eq
   intro p hp
   let i : Fin 36 := ⟨p,hp⟩
   obtain ⟨r,c,rc⟩ := a5 i
   change Group4.Sized.readBit i.val ((Group4.Sized.wordRun D.gates replayRoots12).getD D.output 0) =
     Group4.Sized.readBit i.val targetWord
   rw [<- rc,Group4.Sized.read_getD,Group4.Sized.wordRunBit D.gates (wI r c) replayRoots12 legal,z2]
   by_cases hc : c.val = 5
   · have hc5 : c = ⟨5,by decide⟩ := Fin.ext hc
     subst hc5
     rw [bK D r,zC r]
     change (f3 12 D legal binary).value {gM D r} ⟨D.output,by omega⟩ = false
     by_contra hne
     have hon : (f3 12 D legal binary).value {gM D r} ⟨D.output,by omega⟩ = true := by
       cases h : (f3 12 D legal binary).value {gM D r} ⟨D.output,by omega⟩
       · exact False.elim (hne h)
       · rfl
     have hpair := (f3 12 D legal binary).value_mono
       (by intro x hx;simp only [mem_singleton] at hx;simp [hx] :
         ({gM D r} : Finset (gU 12 D)) ⊆ {gM D r,jW D ⟨5,by decide⟩})
       ⟨D.output,by omega⟩ hon
     rw [m3 legal binary (by omega),answer r ⟨5,by decide⟩,zC r] at hpair
     exact Bool.false_ne_true hpair
   · rw [bJ r c hc]
     exact answer r c
 obtain ⟨k,ws,hk,build,available⟩ :=
   Group4.Sized.wordRun_available D.gates replayRoots12 roots11 0 .base input11
 have avail := Group4.Sized.available_getD available D.output
 rw [target] at avail
 have proper : targetWord ≠ 0 /\ targetWord ≠ Group4.Sized.oneWord := by decide +kernel
 obtain ⟨idx,bound,hit⟩ := List.mem_iff_getElem.mp ((avail.resolve_left proper.1).resolve_left proper.2)
 obtain ⟨A,len,tab,mono,_⟩ := Group4.Sized.realizeBuilt build
 refine ⟨⟨A.gates,idx⟩,mono,?_,?_⟩
 · intro i
   have eq := Group4.Sized.wordRunBit A.gates i roots11 mono
   rw [tab,zL i] at eq
   have val := congrArg (fun ls : List Bool => ls.getD idx false) eq
   have output : ws.getD idx 0 = targetWord := by
     rw [List.getD_eq_getElem _ _ bound,hit]
   rw [<- Group4.Sized.read_getD,output] at val
   exact val.symm
 · change A.gates.length <= C.gates.length
   change D.gates.length <= C.gates.length at dsz
   omega
theorem c9 {C : Circuit} (h : Monotone2 C)
 (correct : Group4.Sized.represents qJ targetWord C) :
 ∃ D : Circuit,Monotone2 D /\ Group4.Sized.represents qJ targetWord D /\ D.size ≤ C.size ∧
 eH 11 D /\ D.output + 1 = 11+D.size ∧
     ∀ E : Circuit,Monotone2 E -> Group4.Sized.represents qJ targetWord E -> D.size ≤ E.size := by
 exact Group4.Sized.normalizeSamples qJ roots11 (by decide +kernel) zL targetWord
   (by decide +kernel) h correct
theorem raw_iff11 {C : Circuit} {mono : Monotone2 C} {binary : eH 11 C}
   {w : gU 11 C} : w ∈ (f3 11 C mono binary).input ↔ w.val < 11 := by
 change w ∈ univ.filter (fun x : gU 11 C => x.val < 11) ↔ _
 simp
theorem wL {C : Circuit} {mono : Monotone2 C} {binary : eH 11 C}
 (v : Fin 11) : eK C v ∈ (f3 11 C mono binary).input :=
 raw_iff11.mpr v.isLt
theorem yT {C : Circuit} {mono : Monotone2 C} {binary : eH 11 C} :
   (f3 11 C mono binary).input.card = 11 := by
 have e : (f3 11 C mono binary).input = (univ : Finset (Fin 11)).image (eK C) := by
   ext w
   rw [raw_iff11,mem_image]
   simp only [mem_univ,true_and]
   exact ⟨fun h => ⟨⟨w.val,h⟩,Fin.ext rfl⟩,fun ⟨v,eq⟩ => eq ▸ v.isLt⟩
 rw [e,card_image_of_injective]
 · simp
 · exact fun _ _ eq => Fin.ext (congrArg (fun w : gU 11 C => w.val) eq)
theorem z6 (D : Circuit) (r : Fin 6) (c : Fin 5) :
 eM 11 D {eK D (Fin.castAdd 5 r),eK D (Fin.natAdd 6 c)} =
     List.ofFn (qJ (wI r (wQ c))) := by
 have h1 : eM 11 D {eK D (Fin.castAdd 5 r),eK D (Fin.natAdd 6 c)} =
     List.ofFn (fun i : Fin 11 => decide (i = Fin.castAdd 5 r \/ i = Fin.natAdd 6 c)) := by
   unfold eM
   congr 1
   funext i
   simp [eK,Fin.ext_iff]
 rw [h1]
 clear h1 D
 revert r c
 decide +kernel
theorem yD (D : Circuit) (r : Fin 6) :
 eM 11 D {eK D (Fin.castAdd 5 r)} =
     List.ofFn (qJ (wI r ⟨5,by decide⟩)) := by
 have h1 : eM 11 D {eK D (Fin.castAdd 5 r)} =
     List.ofFn (fun i : Fin 11 => decide (i = Fin.castAdd 5 r)) := by
   unfold eM
   congr 1
   funext i
   simp [eK,Fin.ext_iff]
 rw [h1]
 clear h1 D
 revert r
 decide +kernel
theorem v7 {D : Circuit} (hm : Monotone2 D) (hs : eH 11 D)
 (ho : D.output < 11 + D.size)
 (rep : Group4.Sized.represents qJ targetWord D) (r : Fin 6) (c : Fin 5) :
 (f3 11 D hm hs).value
 {eK D (Fin.castAdd 5 r),eK D (Fin.natAdd 6 c)} ⟨D.output,ho⟩ =
     y8 r (wQ c) := by
 change (D.wires (eM 11 D {eK D (Fin.castAdd 5 r),eK D (Fin.natAdd 6 c)})).getD D.output false = _
 rw [z6,← Circuit.eval,rep (wI r (wQ c)),z2]
theorem aJ : ∀ c : Fin 5,∃ r : Fin 6,y8 r (wQ c) = false := by decide +kernel
theorem aN : ∀ r : Fin 6,∃ c : Fin 5,y8 r (wQ c) = true := by decide +kernel
theorem aW : ∀ c : Fin 5,∃ r : Fin 6,y8 r (wQ c) = true := by decide +kernel
theorem vC {D : Circuit} (hm : Monotone2 D) (hs : eH 11 D)
 (ho : D.output < 11 + D.size) (rep : Group4.Sized.represents qJ targetWord D) :
 ∀ v ∈ (f3 11 D hm hs).input,
     (f3 11 D hm hs).value {v} ⟨D.output,ho⟩ = false := by
 intro v hv
 have hv11 := raw_iff11.mp hv
 by_cases hr : v.val < 6
 · let r : Fin 6 := ⟨v.val,hr⟩
   have hv_eq : v = eK D (Fin.castAdd 5 r) := Fin.ext rfl
   rw [hv_eq]
   change (D.wires (eM 11 D {eK D (Fin.castAdd 5 r)})).getD D.output false = false
   rw [yD,← Circuit.eval,rep (wI r ⟨5,by decide⟩),z2,zC r]
 · let c : Fin 5 := ⟨v.val - 6,by omega⟩
   have hv_eq : v = eK D (Fin.natAdd 6 c) := Fin.ext (by change v.val = 6 + (v.val - 6);omega)
   obtain ⟨r,hzero⟩ := aJ c
   by_contra hne
   have hon : (f3 11 D hm hs).value {v} ⟨D.output,ho⟩ = true := by
     cases h : (f3 11 D hm hs).value {v} ⟨D.output,ho⟩
     · exact False.elim (hne h)
     · rfl
   have hpair := (f3 11 D hm hs).value_mono
     (by intro x hx;simp only [mem_singleton] at hx;rw [hx,hv_eq];simp :
       ({v} : Finset (gU 11 D)) ⊆ {eK D (Fin.castAdd 5 r),eK D (Fin.natAdd 6 c)})
     ⟨D.output,ho⟩ hon
   rw [v7 hm hs ho rep r c,hzero] at hpair
   exact Bool.false_ne_true hpair
theorem aH {D : Circuit} (hm : Monotone2 D) (hs : eH 11 D)
 (ho : D.output < 11 + D.size) (rep : Group4.Sized.represents qJ targetWord D)
 (w : ℕ) (small : w < 11) (wo : w ≠ D.output) :
   ∃ j < D.gates.length,w ∈ (gateAt D j).inputs := by
 let O := f3 11 D hm hs
 let v : gU 11 D := ⟨w,by omega⟩
 let o : gU 11 D := ⟨D.output,ho⟩
 have ne : o ≠ v := fun e => wo (congrArg Fin.val e).symm
 have one := vC hm hs ho rep
 by_contra! hn
 have no : ∀ t,v ∉ O.parents t := by
   intro t hit
   have ht : ¬ t.val < 11 := by
     intro h
     rw [O.inputParents _ (raw_iff11.mpr h)] at hit
     simp at hit
   have hit' : v.val ∈ (gateAt D (t.val - 11)).inputs := by
     change v ∈ (if t.val < 11 then ∅
       else Finset.univ.filter (fun u : gU 11 D => u.val ∈ (gateAt D (t.val - 11)).inputs)) at hit
     split at hit
     · simp at hit
     · simpa using hit
   have lim := t.isLt
   change t.val < 11 + D.gates.length at lim
   exact hn _ (by omega) hit'
 have compare (a b : gU 11 D) (h1 : v = a) : O.value {a,b} o = O.value {b} o := by
   apply NoDeadWire.value_ignore O no _ o ne
   intro u hu
   have ux : u ≠ a := fun eq => hu (eq.trans h1.symm)
   simp [ux]
 by_cases h : w < 6
 · let r : Fin 6 := ⟨w,h⟩
   obtain ⟨c,h1⟩ := aN r
   have e := compare (eK D (Fin.castAdd 5 r)) (eK D (Fin.natAdd 6 c)) (Fin.ext rfl)
   rw [v7 hm hs ho rep r c,h1,one _ (wL (Fin.natAdd 6 c))] at e
   cases e
 · let c : Fin 5 := ⟨w - 6,by omega⟩
   obtain ⟨r,h1⟩ := aW c
   have e := compare (eK D (Fin.natAdd 6 c)) (eK D (Fin.castAdd 5 r))
     (Fin.ext (by change w = 6 + (w - 6);omega))
   rw [Finset.pair_comm,v7 hm hs ho rep r c,h1,
     one _ (wL (Fin.castAdd 5 r))] at e
   cases e
def bG {D : Circuit} (hm : Monotone2 D) (hs : eH 11 D)
 (last : D.output + 1 = 11 + D.size)
 (used : ∀ w < 11 + D.size,w ≠ D.output →
 ∃ j < D.gates.length,w ∈ (gateAt D j).inputs)
 (rep : Group4.Sized.represents qJ targetWord D) :
   (f3 11 D hm hs).Sparse where
 output := ⟨D.output,by omega⟩
 outputNoUsers := by
   apply eq_empty_of_forall_notMem
   intro v hp
   have p := (OrderedCircuit.mem_users _).mp hp
   have q := (f3 11 D hm hs).earlier p
   change D.output < v.val at q
   have w := v.isLt
   omega
 everyWireUsed := by
   intro v h
   have hne : v.val ≠ D.output := fun eq => h (Fin.ext eq)
   obtain ⟨j,hj,hread⟩ := used v.val v.isLt hne
   let t : gU 11 D := ⟨11 + j,by simp [Circuit.size];omega⟩
   apply card_pos.mpr
   refine ⟨t,(OrderedCircuit.mem_users _).mpr ?_⟩
   change v ∈ parents 11 D t
   simp [parents,fE,t,hread]
 singletonFalse := vC hm hs (by omega) rep
def qU (v : Fin 11) : Fin 11 :=
 if h : v.val < 5 then Fin.natAdd 6 ⟨v.val,h⟩
 else Fin.castAdd 5 ⟨v.val - 5,by have := v.isLt;omega⟩
theorem zS (r : Fin 5) :
  qU (Fin.castAdd 6 r) = Fin.natAdd 6 r := by
 simp [qU,r.isLt]
theorem zT (c : Fin 6) :
  qU (Fin.natAdd 5 c) = Fin.castAdd 5 c := by
 simp [qU]
theorem yQ : ∀ (r : Fin 5) (c : Fin 6),
   y8 c (wQ r) = f0 r.val c.val := by decide +kernel
set_option maxHeartbeats 800000 in
theorem lower {C : Circuit} (mono : Monotone2 C) (rep : Represents y8 C) : 17 <= C.size := by
 obtain ⟨E,emono,erep,esz⟩ := cB mono rep
 obtain ⟨D,legal,answer,dsz,binary,last,minimal⟩ := c9 emono erep
 have used : ∀ w < 11 + D.size,w ≠ D.output →
     ∃ j < D.gates.length,w ∈ (gateAt D j).inputs := by
   refine NoDeadWire.all_used_of_minimal legal binary last
     (P := Group4.Sized.represents qJ targetWord) ?_ ?_ ?_
   · exact aH legal binary (by omega) answer
   · intro F same p
     exact (same _ (by simp)).symm.trans (answer p)
   · intro F hm _ _ hF
     exact minimal F hm hF
 let S := bG legal binary last used answer
 let K : Realization S := {
   wire := fun v => eK D (qU v)
   wire_input := fun v => wL (qU v)
   table_agreement := by
     intro r c
     change (f3 11 D legal binary).value
       {eK D (qU (Fin.castAdd 6 r)),eK D (qU (Fin.natAdd 5 c))}
       ⟨D.output,by omega⟩ = true ↔ f0 r.val c.val = true
     rw [zS,zT,Finset.pair_comm]
     rw [v7 legal binary (by omega) answer c r,yQ]
 }
 have bound : ¬ S.excess <= 6 := fun h => Producer.noSmall K h (kE K h)
 have count := S.excess_count (by omega : 0 < 11 + D.size)
 rw [yT] at count
 omega
end Target
namespace Witness
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def uC0 : Circuit := ⟨[⟨.and,[3,9]⟩,⟨.or,[3,9]⟩,⟨.or,[1,8]⟩,⟨.or,[5,10]⟩,⟨.and,[4,6]⟩,⟨.or,[7,12]⟩,⟨.or,[6,17]⟩,⟨.and,[0,18]⟩,⟨.or,[14,16]⟩,⟨.or,[4,15]⟩,⟨.or,[2,19]⟩,⟨.or,[13,22]⟩,⟨.or,[18,21]⟩,⟨.and,[23,24]⟩,⟨.or,[21,23]⟩,⟨.or,[20,25]⟩,⟨.and,[26,27]⟩],28⟩
set_option maxHeartbeats 0 in
theorem upper :
 ∃ C : Circuit,Monotone2 C /\ NestedCover.ReadsBack 12 C /\ C.size ≤ 17 ∧
 PEqualNP.Represents.Represents
       (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 13111227907 (6 * i.val + j.val)) C := by
 refine ⟨uC0,?_,by decide +kernel,by decide,by decide +kernel⟩
 intro g hg
 simp only [uC0,List.mem_cons,List.not_mem_nil,or_false] at hg
 rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
end Witness
end PEqualNP.Outside.V_meta_124422__k17
theorem PEqualNP.Outside.V_meta_124422__k17 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 17 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 13111227907 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 13111227907 (6 * i.val + j.val)) C →
  17 ≤ C.size) := by
  exact ⟨PEqualNP.Outside.V_meta_124422__k17.Witness.upper, (fun _ mono _ rep => PEqualNP.Outside.V_meta_124422__k17.Target.lower mono rep)⟩
