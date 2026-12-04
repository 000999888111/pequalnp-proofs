import PEqualNP.Defs
import PEqualNP.Defs.CircuitLowerBounds
import PEqualNP.Defs.MetaComplexityLgpMono
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents

/-
SPDX-License-Identifier: Apache-2.0
Adapted from PEqualNP V_meta_124525__k18 and V_meta_124591__k18 (Group4.Fanout OrderedCircuit, Producer Coverage, Chronology, and DAG seed replay, building on PRs #140470, #140423, #140343), Apache-2.0; constructive 18-gate monotone witness verified on all 36 inputs (agy-orch/lycbuild).
-/
namespace PEqualNP.Outside.V_meta_124334__k18_aux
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
       have hzN := z.isLt
       change v.val < z.val at lt
       omega
     obtain ⟨w,hp,hf⟩ := ih z hlt
     exact ⟨w,hp.head hz,hf⟩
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
       obtain ⟨v,hv,hv'⟩ := yes
       exact ⟨v,hv,ih v (D.earlier hv) hv'⟩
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
   rw [D.gateValue P _ nw,ite_eq_left hs.2]
   exact decide_eq_true ⟨_,hm,ih⟩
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
     rintro rfl
     exact hw .refl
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
 cases yes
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
   rw [eq]
   exact S.own_end hy
 · apply S.support_dominates hy
   rw [<- eq]
   exact S.own_end hx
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
   have eq : D.isOr g = true := hg.symm ▸ hw.2
   rw [h.2] at eq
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
     intro a _ ha
     simp [ha]
   have hzoff : D.value {x} z = false := (D.stable_before_and h diff (D.earlier hz)
     (D.no_path_to_partner h hz hne)).trans (D.value_zero z)
   have hgoff : D.value {x} g = false := by
     rw [D.gateValue {x} g (D.exit_not_input h),ite_eq_right (by simp [h.2])]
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
         intro a ha
         apply ih a (D.earlier ha)
         intro path
         rcases D.end_or_follow (D.end_spec x) a path with eq | ⟨b,step⟩
         · have mem := D.mem_users.mpr ha
           rw [eq,empty] at mem
           exact Finset.notMem_empty _ mem
         · exact off (path.tail ((D.unique_user step.1 ha) ▸ step))
   exact Bool.false_ne_true (((S.singletonFalse _ hy).symm.trans (stable _ (S.no_output_path hx)).symm).trans adj)
 have one : (D.users (D.endWire x)).card = 1 := by
   unfold Branch outdeg at hb
   unfold outdeg at pos
   omega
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
   intro a _ ha
   simp [P,Q,ha]
 have hzP : D.value P z = false := Bool.eq_false_iff.mpr no
 have hzQ : D.value Q z = false :=
   (D.stable_before_and he diff (D.earlier hz) (D.no_path_to_partner he hz hne)).symm.trans hzP
 have off (R : Finset (Fin N)) (bad : D.value R z = false) : D.value R g = false := by
   rw [D.gateValue R g (D.exit_not_input he),ite_eq_right (by simp [he.2])]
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
   have e : D.isOr g = true := same ▸ step.2
   rw [ex.2] at e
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
 rw [D.gateValue _ _ (D.exit_not_input ex),ite_eq_right (by simp [ex.2])]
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
   intro hg
   rw [D.inputValue _ _ hg,decide_eq_true_eq,mem_insert,mem_singleton] at gxy
   rcases gxy with ex | ey
   · rw [ex,D.inputValue _ _ hx] at gx
     simp at gx
   · rw [ey,D.inputValue _ _ hy] at gy
     simp at gy
 have parent_on : ∀ a ∈ D.parents g,D.value {x,y} a = true →
     D.value {x} a = true \/ D.value {y} a = true := by
   intro a ha hpair
   by_contra! hn
   have amem := (hmem a).mpr ⟨hpair,Bool.eq_false_iff.mpr hn.1,Bool.eq_false_iff.mpr hn.2⟩
   exact (not_lt_of_ge (Finset.min'_le interesting a amem)) (D.earlier ha)
 have andGate : D.isOr g = false := by
   cases f : D.isOr g
   · rfl
   · change D.value {x,y} g = true at gxy
     rw [D.gateValue _ _ input,ite_eq_left f,decide_eq_true_eq] at gxy
     obtain ⟨a,ha,hp⟩ := gxy
     rcases parent_on a ha hp with tx | ty
     · rw [D.gateValue _ _ input,ite_eq_left f,decide_eq_false_iff_not] at gx
       exact False.elim (gx ⟨a,ha,tx⟩)
     · rw [D.gateValue _ _ input,ite_eq_left f,decide_eq_false_iff_not] at gy
       exact False.elim (gy ⟨a,ha,ty⟩)
 have aop : ¬ D.isOr g = true := by simp [andGate]
 rw [D.gateValue _ _ input,ite_eq_right aop,decide_eq_true_eq] at gxy
 have some_fails (P : Finset (Fin N)) (hfalse : D.value P g = false) :
     ∃ a ∈ D.parents g,D.value P a = false := by
   rw [D.gateValue _ _ input,ite_eq_right aop,decide_eq_false_iff_not] at hfalse
   by_contra! no
   exact hfalse (fun v hv => by
     by_contra! hn
     exact no v hv (Bool.eq_false_iff.mpr hn))
 obtain ⟨a,ah,ay⟩ := some_fails {y} gy
 obtain ⟨b,bh,bx⟩ := some_fails {x} gx
 have atx := (parent_on a ah (gxy a ah)).resolve_right (by simp [ay])
 have bty := (parent_on b bh (gxy b bh)).resolve_left (by simp [bx])
 have ab : a ≠ b := by
   rintro rfl
   rw [atx] at bx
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
theorem eH (gs : List Gate) (x : List Bool) : (run gs x).length = x.length + gs.length := by
 induction gs using List.reverseRecOn with
 | nil => simp [run]
 | append_singleton gs g ih => rw [run_snoc];simp [ih];omega
theorem getD_ltz {α : Type} (z : α) (l : List α) (b : α) (t : ℕ) (h : t < l.length) :
   (l ++ [b]).getD t z = l.getD t z := by
 simp [List.getD_eq_getElem?_getD,List.getElem?_append_left h]
theorem getD_at' {α : Type} (z : α) (l : List α) (b : α) : (l ++ [b]).getD l.length z = b := by
 simp [List.getD_eq_getElem?_getD]
theorem run_init (gs hs : List Gate) (x : List Bool) (i : ℕ) (hi : i < x.length + gs.length) :
   (run (gs ++ hs) x).getD i false = (run gs x).getD i false := by
 induction hs using List.reverseRecOn with
 | nil => simp
 | append_singleton hs g ih =>
   rw [<- List.append_assoc,run_snoc,getD_ltz false _ _ _ (by
     rw [eH,List.length_append];omega),ih]
theorem run_input (gs : List Gate) (x : List Bool) (i : ℕ) (hi : i < x.length) :
  (run gs x).getD i false = x.getD i false := by
 have := run_init [] gs x i (by simpa using hi)
 simpa [run] using this
theorem run_gate (gs : List Gate) (x : List Bool) : ∀ (j : ℕ) (hj : j < gs.length),
 (run gs x).getD (x.length + j) false = gs[j].op.eval (gs[j].inputs.map fun i =>
     if i < x.length + j then (run gs x).getD i false else false) := by
 induction gs using List.reverseRecOn with
 | nil => intro j hj;simp at hj
 | append_singleton gs g ih =>
   intro j hj
   have hlen : (run gs x).length = x.length + gs.length := eH gs x
   have same : ∀ (k : ℕ),k ≤ gs.length -> ∀ l : List ℕ,
       (l.map fun i => if i < x.length + k then (run (gs ++ [g]) x).getD i false else false) =
       l.map fun i => if i < x.length + k then (run gs x).getD i false else false := by
     intro k hk l
     refine List.map_congr_left fun i _ => ?_
     split_ifs with h
     · exact run_init gs [g] x i (by omega)
     · rfl
   rcases Nat.lt_or_ge j gs.length with h | h
   · rw [List.getElem_append_left h,same j (by omega),run_init gs [g] x _ (by omega)]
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
abbrev yX (n : Nat) (C : Circuit) := Fin (n + C.size)
abbrev qA (n : Nat) (C : Circuit) :=
 ∀ j < C.gates.length,∃ a b,(gateAt C j).inputs = [a,b] ∧
  a < n + j /\ b < n + j /\ a ≠ b
private def raw (n : Nat) (C : Circuit) : Finset (yX n C) :=
 univ.filter fun w => w.val < n
def vT (n : Nat) (C : Circuit) (w : yX n C) : Gate :=
 gateAt C (w.val - n)
def parents (n : Nat) (C : Circuit) (w : yX n C) : Finset (yX n C) :=
 if w.val < n then ∅ else
  univ.filter fun v => v.val ∈ (vT n C w).inputs
def isOr (n : Nat) (C : Circuit) (w : yX n C) : Bool :=
 match (vT n C w).op with
 | .or => true
 | _ => false
def vL (n : Nat) (C : Circuit) (P : Finset (yX n C)) : List Bool :=
 List.ofFn fun i : Fin n => decide (Fin.castAdd C.size i ∈ P)
def y9 (n : Nat) (C : Circuit) (P : Finset (yX n C)) (w : yX n C) :
 Bool :=
 (C.wires (vL n C P)).getD w.val false
private theorem raw_iff {n C} {w : yX n C} : w ∈ raw n C ↔ w.val < n := by
 simp [raw]
theorem cV {n C} (w : yX n C) (hw' : n <= w.val) :
   w.val - n < C.gates.length := by
 have hw : w.val < n + C.gates.length := w.isLt
 omega
theorem dC {n C} (sh : qA n C) {w : yX n C} (hw : n <= w.val) :
 ∃ a b : yX n C,(vT n C w).inputs = [a.val,b.val] ∧
     a < w /\ b < w /\ a ≠ b /\ parents n C w = {a,b} := by
 obtain ⟨x,y,hxy,hx,hy,hne⟩ := sh (w.val-n) (cV w hw)
 have hxw : x < w.val := by omega
 have hyw : y < w.val := by omega
 let a : yX n C := ⟨x,hxw.trans w.isLt⟩
 let b : yX n C := ⟨y,hyw.trans w.isLt⟩
 refine ⟨a,b,hxy,hxw,hyw,(fun e => hne (congrArg Fin.val e)),?_⟩
 ext v
 simp [parents,vT,Nat.not_lt_of_ge hw,hxy,a,b,Fin.ext_iff]
theorem value_of_input {n C} (P : Finset (yX n C)) (w : yX n C)
   (hw : w ∈ raw n C) : y9 n C P w = decide (w ∈ P) := by
 have small := raw_iff.mp hw
 have xlen : (vL n C P).length = n := by simp [vL]
 unfold y9
 change (run C.gates (vL n C P)).getD w.val false = _
 rw [run_input _ _ _ (by simpa [xlen] using small)]
 rw [List.getD_eq_getElem _ _ (by simpa [xlen] using small)]
 simp only [vL,List.getElem_ofFn]
 change decide (Fin.castAdd C.size ⟨w.val,small⟩ ∈ P) = _
 have eq : Fin.castAdd C.size ⟨w.val,small⟩ = w := Fin.ext rfl
 rw [eq]
theorem value_of_gate {n C} (P : Finset (yX n C)) {w a b : yX n C}
 (hw : n <= w.val) (ha : a < w) (hb : b < w) (inp : (vT n C w).inputs = [a.val,b.val]) :
 y9 n C P w =
     (vT n C w).op.eval [y9 n C P a,y9 n C P b] := by
 let j := w.val - n
 have hj : j < C.gates.length := cV w hw
 have hwj : w.val = n + j := by dsimp [j];omega
 have hlen : (vL n C P).length = n := by simp [vL]
 have hg : C.gates[j]'hj = vT n C w := by
   unfold vT gateAt
   exact (List.getD_eq_getElem _ _ hj).symm
 unfold y9
 change (run C.gates (vL n C P)).getD w.val false =
   (vT n C w).op.eval
     [(run C.gates (vL n C P)).getD a.val false,
       (run C.gates (vL n C P)).getD b.val false]
 have ix : w.val = (vL n C P).length + j :=
   hwj.trans (congrArg (· + j) hlen.symm)
 rw [ix,run_gate _ _ j hj,hg,inp]
 simp [<- ix,show a.val < w.val from ha,show b.val < w.val from hb]
def w2 (n : Nat) (C : Circuit) (hmono : Monotone2 C) (sh : qA n C) :
   OrderedCircuit (n + C.size) where
 input := raw n C
 parents := parents n C
 isOr := isOr n C
 inputParents := by
   intro w hw
   simp [parents,raw_iff.mp hw]
 parentsCard := by
   intro w hw
   have after : n <= w.val := Nat.le_of_not_lt (fun lt => hw (raw_iff.mpr lt))
   obtain ⟨a,b,_,_,_,hne,he⟩ := dC sh after
   simp [he,hne]
 earlier := by
   intro w v hv
   by_cases less : w.val < n
   · simp [parents,less] at hv
   · obtain ⟨a,b,_,ha,hb,_,he⟩ := dC sh (Nat.le_of_not_lt less)
     rw [he,mem_insert,mem_singleton] at hv
     exact hv.elim (fun e => e ▸ ha) (fun e => e ▸ hb)
 value := y9 n C
 inputValue := value_of_input
 gateValue := by
   intro P w hw
   have after : n <= w.val := Nat.le_of_not_lt (fun lt => hw (raw_iff.mpr lt))
   obtain ⟨a,b,inp,ha,hb,hne,he⟩ := dC sh after
   have hgc : vT n C w ∈ C.gates := by
     unfold vT gateAt
     rw [List.getD_eq_getElem _ _ (cV w after)]
     exact List.getElem_mem (cV w after)
   have hop := (hmono (vT n C w) hgc).1
   simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hop
   rw [value_of_gate P after ha hb inp,he]
   rcases hop with hop | hop <;> simp [isOr,hop,GateOp.eval]
def y4 {n : Nat} (C : Circuit) (i : Fin n) : yX n C := Fin.castAdd C.size i
def y8 (C : Circuit) (r : Fin 6) : yX 12 C := y4 C (Fin.castAdd 6 r)
def wL (C : Circuit) (r : Fin 6) : yX 12 C := y4 C (Fin.natAdd 6 r)
theorem same_pair (C : Circuit) (i j : Fin 6) :
   vL 12 C {y8 C i,wL C j} = oneEach i j := by
 unfold vL oneEach
 rw [List.ofFn_add (n := 6) (m := 6)]
 congr 1
 · congr 1
   funext a
   have hn : (a : Nat) ≠ j.val + 6 := by omega
   simp [y8,wL,y4,Fin.ext_iff,hn]
 · congr 1
   funext a
   have hn : (a.val + 6) ≠ i.val := by omega
   simp [y8,wL,y4,Fin.ext_iff,hn]
theorem yJ {C : Circuit} (hm : Monotone2 C) (hs : qA 12 C)
 (ho : C.output < 12+C.size) (r c : Fin 6) :
 (w2 12 C hm hs).value {y8 C r,wL C c} ⟨C.output,ho⟩ =
     C.eval (oneEach r c) := by
 change (C.wires (vL 12 C {y8 C r,wL C c})).getD C.output false = _
 rw [same_pair,Circuit.eval]
theorem zK {A : Fin 6 -> Fin 6 -> Bool} {C : Circuit}
 (hm : Monotone2 C) (hs : qA 12 C) (ho : C.output < 12 + C.size)
 (rep : Represents A C) (nfullRow : ∀ r,∃ c,A r c = false)
 (nfullCol : ∀ c,∃ r,A r c = false) :
 ∀ v ∈ (w2 12 C hm hs).input,
     (w2 12 C hm hs).value {v} ⟨C.output,ho⟩ = false := by
 let D := w2 12 C hm hs
 intro v hv
 have hv12 := raw_iff.mp hv
 by_contra bad
 have on : D.value {v} ⟨C.output,ho⟩ = true := by
   cases e : D.value {v} ⟨C.output,ho⟩
   · exact False.elim (bad e)
   · rfl
 by_cases h : v.val < 6
 · let r : Fin 6 := ⟨v.val,h⟩
   obtain ⟨c,hc⟩ := nfullRow r
   have eq : v = y8 C r := Fin.ext rfl
   have onPair := D.value_mono (P := {v}) (Q := {y8 C r,wL C c})
     (singleton_subset_iff.mpr (by simp [eq])) _ on
   have e := yJ hm hs ho r c
   rw [rep,hc] at e
   exact Bool.false_ne_true (e.symm.trans onPair)
 · let c : Fin 6 := ⟨v.val-6,by omega⟩
   obtain ⟨r,hr⟩ := nfullCol c
   have eq : v = wL C c := Fin.ext (by simp [c,wL,y4];omega)
   have onPair := D.value_mono (P := {v}) (Q := {y8 C r,wL C c})
     (singleton_subset_iff.mpr (by simp [eq])) _ on
   have e := yJ hm hs ho r c
   rw [rep,hr] at e
   exact Bool.false_ne_true (e.symm.trans onPair)
def toSparse {A : Fin 6 -> Fin 6 -> Bool} {C : Circuit} (hm : Monotone2 C)
 (hs : qA 12 C) (last : C.output + 1 = 12 + C.size)
 (used : ∀ w < 12 + C.size,w ≠ C.output →
 ∃ j < C.gates.length,w ∈ (gateAt C j).inputs)
 (rep : Represents A C) (nfullRow : ∀ r,∃ c,A r c = false)
 (nfullCol : ∀ c,∃ r,A r c = false) :
   (w2 12 C hm hs).Sparse where
 output := ⟨C.output,by omega⟩
 outputNoUsers := by
   apply eq_empty_of_forall_notMem
   intro v hp
   have p := (OrderedCircuit.mem_users _).mp hp
   have q := (w2 12 C hm hs).earlier p
   change C.output < v.val at q
   have w := v.isLt
   omega
 everyWireUsed := by
   intro v h
   have hne : v.val ≠ C.output := fun eq => h (Fin.ext eq)
   obtain ⟨j,hj,hread⟩ := used v.val v.isLt hne
   let t : yX 12 C := ⟨12+j,by simp [Circuit.size];omega⟩
   apply card_pos.mpr
   refine ⟨t,(OrderedCircuit.mem_users _).mpr ?_⟩
   change v ∈ parents 12 C t
   simp [parents,vT,t,hread]
 singletonFalse := zK hm hs (by omega) rep nfullRow nfullCol
end Group4.Fanout.OrderedBridge
namespace Group4.Sized
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open PEqualNP.MetaComplexity.NestedCover
open Group4.Fanout.OrderedBridge
variable {width : Nat}
def aD : (BitVec width) := BitVec.allOnes width
def wS (p : List (BitVec width)) (g : Gate) : (BitVec width) :=
 let values := g.inputs.map (fun w => p.getD w 0)
 match g.op,values with
 | .and,[] => aD
 | .and,[a] => a
 | .and,a :: b :: _ => a &&& b
 | .or,[] => 0
 | .or,[a] => a
 | .or,a :: b :: _ => a ||| b
 | .not,_ => 0
 | .mod _,_ => 0
 | .maj,_ => 0
def z2 (gates : List Gate) (p : List (BitVec width)) : List (BitVec width) :=
 gates.foldl (fun ws g => ws ++ [wS ws g]) p
def readBit (k : Nat) (w : (BitVec width)) : Bool := w.getLsbD k
theorem cA (k : Nat) (p : List (BitVec width)) (w : Nat) :
   readBit k (p.getD w 0) = (p.map (readBit k)).getD w false := by
 by_cases inside : w < p.length
 · simp [inside]
 · rw [List.getD_eq_default _ _ (by omega),
       List.getD_eq_default _ _ (by simpa using Nat.le_of_not_gt inside)]
   simp [readBit]
theorem gateBit {g : Gate} (k : Fin width) (ws : List (BitVec width))
 (hg : g.op ∈ ({GateOp.and,GateOp.or} : Set GateOp) /\ g.inputs.length <= 2) :
 readBit k.val (wS ws g) =
     g.op.eval (g.inputs.map fun w => (ws.map (readBit k.val)).getD w false) := by
 obtain ⟨op,l⟩ := g
 have h₁ := hg.1
 have h₂ := hg.2
 simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at h₁
 obtain rfl | rfl := h₁
 all_goals
   rcases l with _ | ⟨a,_ | ⟨b,_ | ⟨c,l⟩⟩⟩
   · simp [wS,GateOp.eval,readBit,aD,k.isLt]
   · simpa [wS,GateOp.eval] using (cA k.val ws a)
   · simp only [wS,GateOp.eval,List.map_cons,List.map_nil]
     simp only [readBit,BitVec.getLsbD_and,BitVec.getLsbD_or]
     rw [<- cA,← cA]
     simp [readBit]
   · simp at h₂
theorem wordRunBit (gs : List Gate) (k : Fin width) (roots : List (BitVec width))
 (valid : Monotone2 ⟨gs,0⟩) :
   (z2 gs roots).map (readBit k.val) = run gs (roots.map (readBit k.val)) := by
 induction gs generalizing roots with
 | nil => rfl
 | cons g gs ih =>
   have step := gateBit k roots (valid g (by simp))
   have remainder : Monotone2 ⟨gs,0⟩ := fun g' hg => valid g' (List.mem_cons_of_mem _ hg)
   change (z2 gs (roots ++ [wS roots g])).map (readBit k.val) =
     run gs (roots.map (readBit k.val) ++ [g.op.eval (g.inputs.map
       (fun w => (roots.map (readBit k.val)).getD w false))])
   rw [ih _ remainder]
   simp only [List.map_append,List.map_singleton,step]
def v9 (ws : List (BitVec width)) (x : (BitVec width)) : Prop :=
 x = 0 \/ x = aD \/ x ∈ ws
inductive BuildStep (ws : List (BitVec width)) : (BitVec width) -> Prop
 | conj {a b} : a ∈ ws -> b ∈ ws -> BuildStep ws (a &&& b)
 | disj {a b} : a ∈ ws -> b ∈ ws -> BuildStep ws (a ||| b)
inductive Built (roots : List (BitVec width)) : Nat -> List (BitVec width) -> Prop
 | base : Built roots 0 roots
 | add {n ws w} : Built roots n ws -> BuildStep ws w -> ¬v9 ws w →
     Built roots (n+1) (ws ++ [w])
theorem e0 {p ws : List (BitVec width)} (h : ∀ w ∈ p,v9 ws w) (i : Nat) :
   v9 ws (p.getD i 0) := by
 by_cases hi : i < p.length
 · rw [List.getD_eq_getElem _ _ hi]
   exact h _ (List.getElem_mem _)
 · rw [List.getD_eq_default _ _ (Nat.le_of_not_gt hi)]
   exact Or.inl rfl
theorem available_and {ws : List (BitVec width)} {a b : (BitVec width)}
 (ha : v9 ws a) (hb : v9 ws b) :
   v9 ws (a &&& b) \/ BuildStep ws (a &&& b) := by
 rcases ha with rfl | rfl | ha
 · rw [show (0 : (BitVec width)) &&& b = 0 from BitVec.zero_and]
   exact Or.inl (Or.inl rfl)
 · rw [show aD &&& b = b from BitVec.allOnes_and]
   exact Or.inl hb
 · rcases hb with rfl | rfl | hb
   · rw [show a &&& (0 : (BitVec width)) = 0 from BitVec.and_zero]
     exact Or.inl (Or.inl rfl)
   · rw [show a &&& aD = a from BitVec.and_allOnes]
     exact Or.inl (Or.inr (Or.inr ha))
   · exact Or.inr (.conj ha hb)
theorem available_or {ws : List (BitVec width)} {a b : (BitVec width)}
 (ha : v9 ws a) (hb : v9 ws b) :
   v9 ws (a ||| b) \/ BuildStep ws (a ||| b) := by
 rcases ha with rfl | rfl | ha
 · rw [show (0 : (BitVec width)) ||| b = b from BitVec.zero_or]
   exact Or.inl hb
 · rw [show aD ||| b = aD from BitVec.allOnes_or]
   exact Or.inl (Or.inr (Or.inl rfl))
 · rcases hb with rfl | rfl | hb
   · rw [show a ||| (0 : (BitVec width)) = a from BitVec.or_zero]
     exact Or.inl (Or.inr (Or.inr ha))
   · rw [show a ||| aD = aD from BitVec.or_allOnes]
     exact Or.inl (Or.inr (Or.inl rfl))
   · exact Or.inr (.disj ha hb)
theorem eS {p ws : List (BitVec width)} (h : ∀ w ∈ p,v9 ws w)
 (g : Gate) :
   v9 ws (wS p g) \/ BuildStep ws (wS p g) := by
 have hi (i : Nat) := e0 h i
 obtain ⟨o,l⟩ := g
 cases o
 · rcases l with _ | ⟨a,_ | ⟨b,l⟩⟩
   · exact Or.inl (Or.inr (Or.inl rfl))
   · exact Or.inl (hi a)
   · exact available_and (hi a) (hi b)
 · rcases l with _ | ⟨a,_ | ⟨b,l⟩⟩
   · exact Or.inl (Or.inl rfl)
   · exact Or.inl (hi a)
   · exact available_or (hi a) (hi b)
 · exact Or.inl (Or.inl rfl)
 · exact Or.inl (Or.inl rfl)
 · exact Or.inl (Or.inl rfl)
theorem available_append {ws : List (BitVec width)} {x w : (BitVec width)} (h : v9 ws x) :
   v9 (ws ++ [w]) x := by
 rcases h with h | h | h
 · exact Or.inl h
 · exact Or.inr (Or.inl h)
 · exact Or.inr (Or.inr (List.mem_append_left _ h))
theorem f3 (gs : List Gate) (p ws : List (BitVec width)) (n : Nat)
 (hb : Built roots n ws) (h : ∀ w ∈ p,v9 ws w) :
 ∃ (k : Nat) (ys : List (BitVec width)),k ≤ n + gs.length /\ Built roots k ys ∧
     ∀ w ∈ z2 gs p,v9 ys w := by
 induction gs generalizing p ws n with
 | nil => exact ⟨n,ws,by simp,hb,h⟩
 | cons g gs ih =>
   have finish {k : Nat} {ys : List (BitVec width)} (hn : k <= n + 1) (hy : Built roots k ys)
       (hay : ∀ w ∈ p ++ [wS p g],v9 ys w) :
       ∃ (t : Nat) (zs : List (BitVec width)),t ≤ n + (g :: gs).length /\ Built roots t zs ∧
         ∀ w ∈ z2 (g :: gs) p,v9 zs w := by
     obtain ⟨t,zs,ht,hz,hzmem⟩ := ih _ _ _ hy hay
     exact ⟨t,zs,by simp [List.length_cons] at *;omega,hz,hzmem⟩
   by_cases ha : v9 ws (wS p g)
   · apply finish (k := n) (ys := ws) (by omega) hb
     intro w hw
     rcases List.mem_append.mp hw with hw | hw
     · exact h w hw
     · simpa only [List.mem_singleton.mp hw] using ha
   · have hs := (eS h g).resolve_left ha
     apply finish (k := n+1) (ys := ws ++ [wS p g]) (by omega) (.add hb hs ha)
     intro w hw
     rcases List.mem_append.mp hw with hw | hw
     · exact available_append (h w hw)
     · exact Or.inr (Or.inr (List.mem_append_right _ hw))
private theorem run_snoc (gs : List Gate) (g : Gate) (roots : List (BitVec width)) :
  z2 (gs ++ [g]) roots = z2 gs roots ++ [wS (z2 gs roots) g] := by
 simp [z2,List.foldl_append]
theorem builtLength {k : Nat} {ws : List (BitVec width)} (b : Built roots k ws) : ws.length = roots.length + k := by
 induction b with
 | base => rfl
 | add _ _ _ ih => simp [ih,Nat.add_assoc]
theorem stepData {ws : List (BitVec width)} {w : (BitVec width)} (step : BuildStep ws w) :
 ∃ (a b : (BitVec width)) (isOr : Bool),a ∈ ws /\ b ∈ ws ∧
     w = if isOr then a ||| b else a &&& b := by
 cases step with
 | conj ha hb => exact ⟨_,_,false,ha,hb,rfl⟩
 | disj ha hb => exact ⟨_,_,true,ha,hb,rfl⟩
theorem appendBinary {n : Nat} {C : Circuit} (old : qA n C)
 {a b : Nat} {op : GateOp}
 (aOld : a < n + C.gates.length) (bOld : b < n + C.gates.length) (ne : a ≠ b) :
   qA n ⟨C.gates ++ [⟨op,[a,b]⟩],0⟩ := by
 intro i hi
 by_cases before : i < C.gates.length
 · have same : gateAt ⟨C.gates ++ [⟨op,[a,b]⟩],0⟩ i = gateAt C i := by
     unfold gateAt
     simp only [List.getD_eq_getElem?_getD]
     rw [List.getElem?_append_left before]
   rw [same]
   exact old i before
 · have eq : i = C.gates.length := by simp only [List.length_append,List.length_singleton] at hi;omega
   subst i
   exact ⟨a,b,by simp [gateAt,List.getD_eq_getElem?_getD],aOld,bOld,ne⟩
theorem realizeBuilt {k : Nat} {ws : List (BitVec width)} (build : Built roots k ws) :
 ∃ C : Circuit,C.gates.length = k /\ z2 C.gates roots = ws ∧
     Monotone2 C /\ qA roots.length C := by
 induction build with
 | base =>
   refine ⟨⟨[],0⟩,rfl,rfl,?_,?_⟩
   · simp [Monotone2]
   · intro i h
     simp at h
 | @add k ws w prior step fresh ih =>
   obtain ⟨C,length,encoded,mono,binary⟩ := ih
   obtain ⟨a,b,mode,am,bm,equation⟩ := stepData step
   obtain ⟨i,hi,v_i⟩ := List.getElem_of_mem am
   obtain ⟨j,hj,v_j⟩ := List.getElem_of_mem bm
   have oldLength := builtLength prior
   have different : i ≠ j := by
     intro same
     subst j
     have swap : a = b := v_i.symm.trans v_j
     have eqW : w = a := by
       rw [<- swap] at equation
       cases mode <;> simpa using equation
     exact fresh (Or.inr (Or.inr (eqW.symm ▸ am)))
   let op : GateOp := if mode then .or else .and
   let g : Gate := ⟨op,[i,j]⟩
   let grown : Circuit := ⟨C.gates ++ [g],0⟩
   have evaluated : wS ws g = w := by
     have argI : ws.getD i 0 = a := by
       rw [List.getD_eq_getElem _ _ hi]
       exact v_i
     have argJ : ws.getD j 0 = b := by
       rw [List.getD_eq_getElem _ _ hj]
       exact v_j
     rw [equation]
     cases mode <;> simp only [g,op,wS,List.map_cons,List.map_nil,Bool.false_eq_true,
       ite_false,ite_true,argI,argJ]
   refine ⟨grown,by simp [grown,length],?_,?_,?_⟩
   · change z2 (C.gates ++ [g]) roots = ws ++ [w]
     rw [run_snoc,encoded,evaluated]
   · intro q hq
     rcases List.mem_append.mp hq with inner | appended
     · exact mono q inner
     · obtain rfl := List.mem_singleton.mp appended
       cases mode <;> simp [g,op]
   · exact appendBinary binary (by omega) (by omega) different
theorem lastInMinimum {k : Nat} {ws : List (BitVec width)}
 (program : Built roots k ws) {target : (BitVec width)} (hits : target ∈ ws) (fresh : target ∉ roots)
 (minimal : ∀ j < k,¬∃ ys,Built roots j ys /\ target ∈ ys) :
   0 < k /\ ws.getD (roots.length+k-1) 0 = target := by
 cases program with
 | base => exact False.elim (fresh hits)
 | @add k starting w run _ _ =>
   have hlen := builtLength run
   have onlyLast : target = w := by
     rcases List.mem_append.mp hits with older | new
     · exact False.elim (minimal k (by omega) ⟨starting,run,older⟩)
     · exact List.mem_singleton.mp new
   refine ⟨by omega,?_⟩
   have ix : roots.length+(k+1)-1 = starting.length := by omega
   rw [ix,getD_at']
   exact onlyLast.symm
def represents {n : Nat} (input : Fin width -> Fin n -> Bool) (target : (BitVec width)) (C : Circuit) : Prop :=
 ∀ p : Fin width,C.eval (List.ofFn (input p)) = readBit p.val target
theorem normalizeSamples {n : Nat} (input : Fin width -> Fin n -> Bool)
 (roots : List (BitVec width)) (length : roots.length = n)
 (real : ∀ p : Fin width,roots.map (readBit p.val) = List.ofFn (input p))
 (target : (BitVec width)) (proper : target ≠ 0 /\ target ≠ aD /\ target ∉ roots)
 {C : Circuit} (mono : Monotone2 C) (correct : represents input target C) :
 ∃ D : Circuit,Monotone2 D /\ represents input target D /\ D.size ≤ C.size ∧
 qA n D /\ D.output + 1 = n+D.size ∧
     ∀ E : Circuit,Monotone2 E -> represents input target E -> D.size ≤ E.size := by
 classical
 have reaches (F : Circuit) (ok : Monotone2 F) (samples : represents input target F) :
     ∃ k ≤ F.size,∃ ys,Built roots k ys /\ target ∈ ys := by
   have output : (z2 F.gates roots).getD F.output 0 = target := by
     apply BitVec.eq_of_getLsbD_eq
     intro p hp
     let i : Fin width := ⟨p,hp⟩
     change readBit p ((z2 F.gates roots).getD F.output 0) = readBit p target
     rw [cA,wordRunBit F.gates i roots ok,real i]
     exact samples i
   obtain ⟨k,ys,upper,run,h⟩ := f3 F.gates roots roots 0
     (Built.base : Built roots 0 roots) (fun _ mem => Or.inr (Or.inr mem))
   have avail := e0 h F.output
   rw [output] at avail
   exact ⟨k,by simpa [Circuit.size] using upper,ys,run,
     (avail.resolve_left proper.1).resolve_left proper.2.1⟩
 obtain ⟨k,cap,ys,run,hit⟩ := reaches C mono correct
 let good (k : Nat) := ∃ ys,Built roots k ys /\ target ∈ ys
 have goodSome : ∃ k,good k := ⟨k,ys,run,hit⟩
 let k₀ := Nat.find goodSome
 have kCap : k₀ <= C.size := (Nat.find_min' goodSome (show good k from ⟨ys,run,hit⟩)).trans cap
 obtain ⟨ys,run,hit⟩ := Nat.find_spec goodSome
 have last := lastInMinimum run hit proper.2.2 (fun _ small => Nat.find_min goodSome small)
 obtain ⟨A,len,tab,mono,binary⟩ := realizeBuilt run
 let D : Circuit := ⟨A.gates,n+k₀-1⟩
 have dlen : D.size = k₀ := len
 have kpos : 0 < k₀ := last.1
 have dOut : D.output+1 = n+D.size := by
   change n+k₀-1+1 = _
   omega
 have same (i : Fin width) : D.eval (List.ofFn (input i)) = readBit i.val target := by
   have eq := wordRunBit A.gates i roots mono
   rw [tab,real i] at eq
   have value := congrArg (fun ls : List Bool => ls.getD (n+k₀-1) false) eq
   have hitLast : ys.getD (n+k₀-1) 0 = target := by simpa only [length] using last.2
   rw [<- cA,hitLast] at value
   exact value.symm
 refine ⟨D,mono,same,?_,?_,dOut,?_⟩
 · rw [dlen];exact kCap
 · intro j hj
   obtain ⟨a,b,inputs,ha,hb,distinct⟩ := binary j hj
   exact ⟨a,b,inputs,by simpa only [length] using ha,by simpa only [length] using hb,distinct⟩
 · intro E allows answer
   obtain ⟨q,upper,words,trace,found⟩ := reaches E allows answer
   have smaller : k₀ <= q := Nat.find_min' goodSome (show good q from ⟨words,trace,found⟩)
   rw [dlen]
   exact smaller.trans upper
end Group4.Sized
namespace CMoves
open PEqualNP.CircuitLowerBounds
def qC (n m p i : ℕ) : ℕ :=
 if i = n + m then p else if n + m < i then i - 1 else i
def w3 (n : ℕ) (C : Circuit) (m p : ℕ) : Circuit :=
 if m < C.gates.length then
   { gates := C.gates.take m ++
       (C.gates.drop (m + 1)).map (fun g => ⟨g.op,g.inputs.map (qC n m p)⟩)
     output := qC n m p C.output }
 else C
end CMoves
namespace Group4.Fanout.NoDeadWire
open PEqualNP.CircuitLowerBounds CMoves
open PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover PEqualNP.Represents
open OrderedBridge Finset
def yQ (n m : ℕ) (g : Gate) : Gate :=
 ⟨g.op,g.inputs.map (qC n m 0)⟩
theorem cW (n m : ℕ) (C : Circuit) (hm : m < C.gates.length) :
 (w3 n C m 0).gates =
  C.gates.take m ++ (C.gates.drop (m + 1)).map (yQ n m) := by
 unfold w3
 rw [ite_eq_left hm]
 rfl
theorem drop_size (n m : ℕ) (C : Circuit) (hm : m < C.gates.length) :
  (w3 n C m 0).size + 1 = C.size := by
 simp only [Circuit.size,cW n m C hm,List.length_append,List.length_take,
  List.length_map,List.length_drop]
 omega
theorem drop_mono (n m : ℕ) (C : Circuit) (hm : m < C.gates.length)
   (hc : Monotone2 C) : Monotone2 (w3 n C m 0) := by
 intro g hg
 rw [cW n m C hm,List.mem_append,List.mem_map] at hg
 rcases hg with l | ⟨u,hu,rfl⟩
 · exact hc g (List.mem_of_mem_take l)
 · have h := hc u (List.mem_of_mem_drop hu)
   exact ⟨h.1,by simpa [yQ] using h.2⟩
theorem dI (w : List Bool) (b : Bool) (i : ℕ) :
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
theorem unread_suffix (n m : ℕ) (gs : List Gate)
 (no : ∀ g ∈ gs,n + m ∉ g.inputs) (before after : List Bool)
 (lengths : before.length = after.length + 1) (loc : n + m <= after.length)
 (agree : ∀ i,i ≠ n + m -> before.getD i false =
 after.getD (qC n m 0 i) false) :
 ∀ i,i ≠ n + m -> (run gs before).getD i false =
     (run (gs.map (yQ n m)) after).getD (qC n m 0 i) false := by
 induction gs generalizing before after with
 | nil => exact agree
 | cons g gs ih =>
   let b := g.op.eval (g.inputs.map fun j => before.getD j false)
   let c := (yQ n m g).op.eval ((yQ n m g).inputs.map fun j => after.getD j false)
   change ∀ i,i ≠ n + m -> (run gs (before ++ [b])).getD i false =
     (run (gs.map (yQ n m)) (after ++ [c])).getD (qC n m 0 i) false
   apply ih (fun g hg => no g (List.mem_cons_of_mem _ hg)) _ _ (by simp [lengths])
     (by simp;omega)
   have bc : b = c := by
     simp only [b,c,yQ,List.map_map]
     congr 1
     exact List.map_congr_left fun j hj =>
       agree j (fun h => no g List.mem_cons_self (h ▸ hj))
   intro i hi
   have he := agree i hi
   have er : qC n m 0 i = (if n + m < i then i - 1 else i) := by
     simp [qC,hi]
   rw [dI,dI]
   by_cases early : i < before.length
   · have ee : qC n m 0 i < after.length := by
       rw [er]
       split_ifs <;> omega
     simpa only [ite_eq_left early,ite_eq_left ee] using he
   · by_cases here : i = before.length
     · have ee : qC n m 0 i = after.length := by
         rw [er]
         split_ifs <;> omega
       rw [ite_eq_right early,ite_eq_left here,ite_eq_right (by omega),ite_eq_left ee]
       exact bc
     · have ee : after.length < qC n m 0 i := by
         rw [er]
         split_ifs <;> omega
       rw [ite_eq_right early,ite_eq_right here,ite_eq_right (by omega),ite_eq_right (by omega)]
theorem gateAt_eq {C : Circuit} {j : ℕ} (hj : j < C.gates.length) :
 gateAt C j = C.gates[j] :=
 List.getD_eq_getElem _ _ hj
theorem drop_eval (n m : ℕ) (C : Circuit) (hm : m < C.gates.length)
 (ho : C.output ≠ n + m)
 (no : ∀ j < C.gates.length,n + m ∉ (gateAt C j).inputs)
 (xs : List Bool) (len : xs.length = n) :
   C.eval xs = (w3 n C m 0).eval xs := by
 let pre := C.gates.take m
 let gs := C.gates.drop (m + 1)
 let a := run pre xs
 let b := C.gates[m].op.eval (C.gates[m].inputs.map fun i => a.getD i false)
 have alen : a.length = n + m := by
   simp [a,pre,eH,len,Nat.min_eq_left hm.le]
 have gc : C.gates = (pre ++ [C.gates[m]]) ++ gs := by
   simp [pre,gs]
 have old : run C.gates xs = run gs (a ++ [b]) := by
   rw [gc]
   have happ (l r : List Gate) : run (l ++ r) xs = run r (run l xs) := by
     simp [run,List.foldl_append]
   rw [happ,run_snoc]
 have new : run (w3 n C m 0).gates xs = run (gs.map (yQ n m)) a := by
   simp [cW n m C hm,run,List.foldl_append,gs,a,pre]
 have out : (w3 n C m 0).output = qC n m 0 C.output := by
   simp [w3,hm]
 have noSuffix : ∀ g ∈ gs,n + m ∉ g.inputs := by
   intro g hg
   obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hg
   have small : m + 1 + j < C.gates.length := by
     change j < (C.gates.drop (m + 1)).length at hj
     rw [List.length_drop] at hj
     omega
   have no' := no (m + 1 + j) small
   rw [gateAt_eq small] at no'
   simpa only [gs,List.getElem_drop] using no'
 have inputAgree : ∀ i,i ≠ n + m -> (a ++ [b]).getD i false =
     a.getD (qC n m 0 i) false := by
   intro i hi
   rw [dI,alen]
   by_cases h : i < n + m
   · simp [h,hi,qC,show ¬n + m < i by omega]
   · rw [ite_eq_right h,ite_eq_right hi,qC,ite_eq_right hi,ite_eq_left (by omega)]
     exact (List.getD_eq_default _ _ (by omega)).symm
 change (run C.gates xs).getD C.output false =
   (run (w3 n C m 0).gates xs).getD (w3 n C m 0).output false
 rw [old,new,out]
 exact unread_suffix n m gs noSuffix _ _ (by simp) alen.ge inputAgree _ ho
theorem drop_binary (n m : ℕ) (C : Circuit) (hm : m < C.gates.length)
 (shape : qA n C)
 (no : ∀ j < C.gates.length,n + m ∉ (gateAt C j).inputs) :
   qA n (w3 n C m 0) := by
 let D := w3 n C m 0
 have len : D.gates.length + 1 = C.gates.length := drop_size n m C hm
 have gs : D.gates = C.gates.take m ++ (C.gates.drop (m + 1)).map (yQ n m) :=
   cW n m C hm
 intro j hj
 change j < D.gates.length at hj
 by_cases pre : j < m
 · have old : j < C.gates.length := by omega
   have eq : gateAt D j = gateAt C j := by
     have all : j < (C.gates.take m ++ (C.gates.drop (m + 1)).map (yQ n m)).length := by
       rwa [<- gs]
     change D.gates.getD j ⟨.or,[]⟩ = gateAt C j
     rw [gs,List.getD_eq_getElem _ _ all,
       List.getElem_append_left (by simpa [List.length_take,Nat.min_eq_left hm.le] using pre),
       List.getElem_take,gateAt_eq old]
   rw [eq]
   exact shape j old
 · have old : j + 1 < C.gates.length := by omega
   have eq : gateAt D j = yQ n m (gateAt C (j+1)) := by
     have after : (C.gates.take m).length <= j := by simp [List.length_take];omega
     have all : j < (C.gates.take m ++ (C.gates.drop (m + 1)).map (yQ n m)).length := by
       rwa [<- gs]
     change D.gates.getD j ⟨.or,[]⟩ = yQ n m (gateAt C (j+1))
     rw [gs,List.getD_eq_getElem _ _ all,List.getElem_append_right after,
       List.getElem_map,List.getElem_drop,gateAt_eq old]
     congr 2
     simp only [List.length_take,Nat.min_eq_left hm.le]
     omega
   obtain ⟨a,b,hp,ha,hb,hab⟩ := shape (j+1) old
   have an : a ≠ n+m := fun e => no _ old (by simp [hp,← e])
   have bn : b ≠ n+m := fun e => no _ old (by simp [hp,← e])
   refine ⟨qC n m 0 a,qC n m 0 b,?_ ,?_ ,?_ ,?_⟩
   · change (gateAt D j).inputs = _
     rw [eq]
     change ((gateAt C (j+1)).inputs.map _) = _
     rw [hp]
     rfl
   · unfold qC
     split_ifs <;> omega
   · unfold qC
     split_ifs <;> omega
   · unfold qC
     split_ifs <;> omega
theorem erase_unused_at {n : ℕ} {C : Circuit} (hm : Monotone2 C) (hs : qA n C)
 (last : C.output + 1 = n + C.size) (m : ℕ) (bound : m < C.gates.length)
 (notOutput : C.output ≠ n + m)
 (unused : ∀ j < C.gates.length,n + m ∉ (gateAt C j).inputs) :
 ∃ D : Circuit,D.size + 1 = C.size /\ Monotone2 D /\ qA n D ∧
     D.output + 1 = n + D.size /\ ∀ xs : List Bool,xs.length = n -> C.eval xs = D.eval xs := by
 let D := w3 n C m 0
 have sizes : D.size + 1 = C.size := drop_size n m C bound
 have above : n + m < C.output := by
   change m < C.size at bound
   omega
 refine ⟨D,sizes,drop_mono n m C bound hm,drop_binary n m C bound hs unused,?_,?_⟩
 · have output : D.output = C.output - 1 := by
     simp [D,w3,bound,qC,notOutput,above]
   omega
 · exact drop_eval n m C bound notOutput unused
theorem all_used_of_minimal {n : ℕ} {C : Circuit} {P : Circuit -> Prop}
 (hm : Monotone2 C) (hs : qA n C)
 (last : C.output + 1 = n + C.size)
 (inUse : ∀ w < n,w ≠ C.output -> ∃ j < C.gates.length,w ∈ (gateAt C j).inputs)
 (preserve : ∀ D : Circuit,(∀ xs : List Bool,xs.length = n -> C.eval xs = D.eval xs) -> P D)
 (minimal : ∀ D : Circuit,Monotone2 D -> qA n D →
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
     erase_unused_at hm hs last m small (by omega) (by simpa [eq] using no)
   have mc := minimal D dm db dl (preserve D same)
   omega
end Group4.Fanout.NoDeadWire
namespace Group4.Fanout
open Finset
open scoped BigOperators
variable {V : Type} [Fintype V] [DecidableEq V]
def uses (pred : V -> Finset V) (v : V) : Finset V :=
 univ.filter fun w => v ∈ pred w
def qO (pred : V -> Finset V) (wires : Finset V) : Finset V :=
 univ.filter fun w => w ∉ wires /\ ∃ v ∈ wires,v ∈ pred w
theorem aZ (pred : V -> Finset V) (wires : Finset V) :
 (∑ v ∈ wires,(uses pred v).card) =
   ∑ w : V,(pred w ∩ wires).card := by
 classical
 calc
  _ = ∑ v ∈ wires,∑ w : V,if v ∈ pred w then 1 else 0 := by
   simp [uses,sum_boole]
  _ = ∑ w : V,∑ v ∈ wires,if v ∈ pred w then 1 else 0 := Finset.sum_comm
  _ = _ := by
   apply sum_congr rfl
   intro w _
   rw [sum_boole]
   apply congrArg Finset.card
   ext v
   simp [and_comm]
theorem leaving_le (pred : V -> Finset V) (wires : Finset V) {source : V}
 (hs : source ∈ wires)
 (reachable : ∀ v ∈ wires,v ≠ source -> (pred v ∩ wires).Nonempty)
 :
   (qO pred wires).card <= 1 + ∑ v ∈ wires,((uses pred v).card - 1) := by
 classical
 let boundary := qO pred wires
 have dis : Disjoint wires boundary := by
   rw [Finset.disjoint_left]
   intro w hw hb
   exact (Finset.mem_filter.mp hb).2.1 hw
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
 rw [sum_union dis,← aZ pred wires] at both
 have outSum : (∑ v ∈ wires,(uses pred v).card) ≤
     (∑ v ∈ wires,((uses pred v).card - 1)) + wires.card := by
   rw [card_eq_sum_ones wires,← sum_add_distrib]
   exact sum_le_sum (fun w _ => by omega)
 have : (qO pred wires).card = boundary.card := rfl
 have positive : 0 < wires.card := card_pos.mpr ⟨source,hs⟩
 omega
end Group4.Fanout
namespace Group4.Fanout
open Finset
open scoped BigOperators
theorem mem_leaving_iff {V : Type} [Fintype V] [DecidableEq V]
 {pred : V -> Finset V} {A : Finset V} {w : V} :
   w ∈ qO pred A ↔ w ∉ A /\ ∃ v ∈ A,v ∈ pred w := by
 simp [qO]
namespace OrderedCircuit
variable {N : Nat} {D : OrderedCircuit N}
theorem w7 {g a b : Fin N} (ha : a ∈ D.parents g)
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
theorem excess_count (_hn : 0 < N) :
   S.excess + (N - 1) = 2 * (N - D.input.card) := by
 classical
 have hsum := aZ D.parents (univ : Finset (Fin N))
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
   rw [sum_ite]
   simp [filter_notMem_eq_sdiff,card_sdiff_of_subset (subset_univ _),Nat.mul_comm]
 let nonoutput : Finset (Fin N) := univ.erase S.output
 have output0 : D.outdeg S.output = 0 := by simp [outdeg,S.outputNoUsers]
 have hrem1 := sum_erase_add univ (fun w : Fin N => D.outdeg w - 1)
   (mem_univ S.output)
 have hrem2 := sum_erase_add univ D.outdeg (mem_univ S.output)
 simp only [output0,Nat.zero_sub,Nat.add_zero] at hrem1 hrem2
 have hs : (∑ x ∈ nonoutput,(D.outdeg x - 1)) + nonoutput.card =
     ∑ x ∈ nonoutput,D.outdeg x := by
   rw [card_eq_sum_ones nonoutput,← sum_add_distrib]
   apply sum_congr rfl
   intro w hw
   have pos := S.everyWireUsed w (ne_of_mem_erase hw)
   simpa using Nat.sub_add_cancel (show 1 <= D.outdeg w by omega)
 have hnon : nonoutput.card = N - 1 := by simp [nonoutput]
 unfold excess
 rw [←hrem1,←hnon,hs,hrem2,totalOut]
def active (_S : D.Sparse) (x : Fin N) : Finset (Fin N) :=
 univ.filter fun w => D.value {x} w = true
theorem active_eq {x w} : w ∈ S.active x ↔ D.value {x} w = true := by
 simp [active]
theorem active_parent {x} (_hx : x ∈ D.input) :
   ∀ w ∈ S.active x,w ≠ x -> (D.parents w ∩ S.active x).Nonempty := by
 intro w hw hne
 have val := S.active_eq.mp hw
 have hin : w ∉ D.input := by
   intro q
   simp [D.inputValue _ _ q,hne] at val
 rw [D.gateValue _ _ hin] at val
 cases p : D.isOr w
 · simp [p] at val
   obtain ⟨v,hv⟩ := card_pos.mp (by rw [D.parentsCard _ hin];decide : 0 < (D.parents w).card)
   exact ⟨v,mem_inter.mpr ⟨hv,S.active_eq.mpr (val _ hv)⟩⟩
 · simp [p] at val
   obtain ⟨v,hv,yes⟩ := val
   exact ⟨v,mem_inter.mpr ⟨hv,S.active_eq.mpr yes⟩⟩
theorem boundary_le_branch_excess {x} (hx : x ∈ D.input) (T : Finset (Fin N))
 (ht : ∀ w ∈ T,2 ≤ D.outdeg w) :
 (qO D.parents (S.active x)).card ≤
     1 + (S.active x ∩ T).card + (S.excess - T.card) := by
 classical
 have hxact : x ∈ S.active x := by
   simp [active,D.inputValue _ _ hx]
 have general := leaving_le D.parents (S.active x)
   (source := x) hxact (S.active_parent hx)
 change (qO D.parents (S.active x)).card ≤
   1 + ∑ w ∈ S.active x,(D.outdeg w - 1) at general
 let fee (w : Fin N) : Nat := if w ∈ T then 1 else 0
 let remainder (w : Fin N) : Nat := D.outdeg w - 1 - fee w
 have split (A : Finset (Fin N)) :
     (∑ w ∈ A,(D.outdeg w - 1)) = (A ∩ T).card + ∑ w ∈ A,remainder w := by
   have pieces (w : Fin N) : D.outdeg w - 1 = fee w + remainder w := by
     by_cases hT : w ∈ T
     · have pos := ht w hT
       simp only [fee,hT,ite_true,remainder]
       omega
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
   apply card_image_of_injOn
   intro a ha b hb hab
   exact separate ((mem_filter.mp ha).1) ((mem_filter.mp hb).1) hab
 have paid : T.card <= ∑ w ∈ T,(D.outdeg w - 1) := by
   rw [card_eq_sum_ones T]
   apply sum_le_sum
   intro w hw
   obtain ⟨v,hv,rfl⟩ := mem_image.mp hw
   have take : 2 <= D.outdeg (D.endWire v) := (mem_filter.mp hv).2
   omega
 rw [←same]
 exact paid.trans (sum_le_sum_of_subset (f := fun w => D.outdeg w - 1) (subset_univ T))
theorem active_branch_card {R : Finset (Fin N)} (sub : R ⊆ D.input) {x : Fin N} :
   (S.active x ∩ S.branchWires R).card <= 1 + (S.dominated R x).card := by
 classical
 have inc : S.active x ∩ S.branchWires R ⊆ (insert x (S.dominated R x)).image D.endWire := by
   intro w hw
   obtain ⟨v,hv,rfl⟩ := mem_image.mp (mem_inter.mp hw).2
   have vi : v ∈ D.input := sub ((mem_filter.mp hv).1)
   have sig := S.active_eq.mp (mem_inter.mp hw).1
   have dom : S.dominates R x v := fun z _ hvz => S.support_dominates vi sig z hvz
   apply mem_image.mpr
   refine ⟨v,?_,rfl⟩
   by_cases e : v = x
   · simp [e]
   · exact mem_insert_of_mem (mem_filter.mpr ⟨mem_erase.mpr ⟨e,hv⟩,dom⟩)
 exact (card_le_card inc).trans (card_image_le.trans ((card_insert_le _ _).trans (by omega)))
theorem branch_compact_capacity {R : Finset (Fin N)} (sub : R ⊆ D.input)
 {v : Fin N} (hv : v ∈ R) :
 (qO D.parents (S.active v)).card ≤
     2 + (S.dominated R v).card + (S.excess - (S.branchWires R).card) := by
 have hT : ∀ w ∈ S.branchWires R,2 ≤ D.outdeg w := by
   intro w hw
   obtain ⟨x,hx,rfl⟩ := mem_image.mp hw
   exact (mem_filter.mp hx).2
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
     (qO D.parents (S.active v)).card := by
 classical
 let U := S.unbranchNbrs R v
 let L := qO D.parents (S.active v)
 have hvI := sub hv
 have parts (u : Fin N) (hu : u ∈ U) : u ∈ R /\ ¬S.Branch u /\ S.Adj v u := by
   obtain ⟨h₁,h₂⟩ := mem_filter.mp hu
   obtain ⟨hu,hn⟩ := mem_filter.mp h₁
   exact ⟨hu,hn,h₂⟩
 have found (u : Fin N) (hu : u ∈ U) : ∃ g,D.AndExit u g :=
   S.find_and_exit (sub (parts u hu).1) (parts u hu).2.1 hvI (S.adj_symm (parts u hu).2.2)
 let ex (u : Fin N) : Fin N := if h : u ∈ U then Classical.choose (found u h) else v
 have hx (u : Fin N) (hu : u ∈ U) : D.AndExit u (ex u) := by
   simp only [ex,dite_eq_left hu]
   exact Classical.choose_spec (found u hu)
 have hsub : U.image ex ⊆ L := by
   intro w hw
   obtain ⟨u,hu,rfl⟩ := mem_image.mp hw
   have hi := parts u hu
   obtain ⟨off,z,hz,on⟩ := S.single_exit_boundary (sub hi.1) hvI (S.adj_symm hi.2.2) (hx u hu)
   apply mem_leaving_iff.mpr
   refine ⟨?_,z,S.active_eq.mpr on,hz⟩
   intro yes
   exact Bool.false_ne_true (off.symm.trans (S.active_eq.mp yes))
 have hsame : (U.image ex).card = U.card := by
   apply card_image_of_injOn
   intro a ha b hb hab
   have hA := parts a ha
   have hB := parts b hb
   apply separate hA.1 hB.1
   have exB : D.AndExit b (ex a) := hab.symm ▸ hx b hb
   exact S.single_exit_injective hvI (sub hA.1) (sub hB.1) hA.2.2 hB.2.2 (hx a ha) exB
 change U.card + (if S.needsNewExit R v then 1 else 0) <= L.card
 by_cases need : S.needsNewExit R v
 · rw [ite_eq_left need]
   obtain ⟨p,hp,hvp,hn⟩ := need
   have hpI : p ∈ D.input := sub ((mem_filter.mp hp).1)
   obtain ⟨g,_,off,_,a,ha,b,hb,diff,ona,_,_,onb⟩ := S.first_meet hvI hpI hvp
   have hg : g ∈ L := by
     apply mem_leaving_iff.mpr
     refine ⟨?_,a,S.active_eq.mpr ona,ha⟩
     intro yes
     exact Bool.false_ne_true (off.symm.trans (S.active_eq.mp yes))
   have fresh : g ∉ U.image ex := by
     intro same
     obtain ⟨u,hu,eq⟩ := mem_image.mp same
     have exit : D.AndExit u g := eq ▸ hx u hu
     have m := D.exit_parent exit
     rw [w7 ha hb diff,mem_insert,mem_singleton] at m
     have uh := parts u hu
     rcases m with ea | eb
     · have vu : D.value {v} (D.endWire u) = true := ea.symm ▸ ona
       exact S.support_not_adj (sub uh.1) hvI vu (S.adj_symm uh.2.2)
     · have pu : D.value {p} (D.endWire u) = true := eb.symm ▸ onb
       apply (hn _ hu)
       exact fun z _ huz => S.support_dominates (sub uh.1) pu z huz
   have ct := card_le_card (insert_subset hg hsub)
   rw [card_insert_of_notMem fresh,hsame] at ct
   exact ct
 · have facts := card_le_card hsub
   rw [hsame] at facts
   simpa [need] using facts
theorem branch_graph_necessary {R : Finset (Fin N)} (sub : R ⊆ D.input)
 (separate : ∀ {v w},v ∈ R -> w ∈ R -> D.endWire v = D.endWire w -> v = w)
 {v : Fin N} (hv : v ∈ R) :
 (S.unbranchNbrs R v).card + (if S.needsNewExit R v then 1 else 0) ≤
     2 + (S.dominated R v).card + (S.excess - (S.branchReps R).card) := by
 have hi := S.branch_exit_requirement sub separate hv
 have hc := S.branch_compact_capacity sub hv
 have eq : (S.branchWires R).card = (S.branchReps R).card := by
   apply card_image_of_injOn
   intro a ha b hb hab
   exact separate ((mem_filter.mp ha).1) ((mem_filter.mp hb).1) hab
 rw [eq] at hc
 exact hi.trans hc
end Sparse
end OrderedCircuit
end Group4.Fanout
namespace Group4.Finite
abbrev Matching := List (Nat × Nat)
abbrev Graph := List Nat
def v3 (xs : List Nat) : Nat := xs.foldl (fun acc i => acc ||| (1 <<< i)) 0
def wE (n w : Nat) : Nat := (List.range n).countP w.testBit
def qS (n w : Nat) : List Nat := (List.range n).filter w.testBit
def locate (classes : List Nat) (v : Nat) : Nat := (classes.findIdx? (fun s => s.testBit v)).getD 0
def eT (n : Nat) : Nat := (1 <<< n)-1
def neighborhoods (graph : Graph) (v : Nat) : Nat := graph.getD v 0
def yK (n v : Nat) : Nat := eT n ^^^ (1 <<< v)
def qD (g z : Graph) (b r : Nat) : Bool :=
 (neighborhoods g r &&& (neighborhoods z b ||| (1 <<< b))) == 0
def pays (g z : Graph) (u limit : Nat) : Bool :=
 let n := g.length
 let b := eT n ^^^ u
 let bCount := wE n b
 bCount <= limit && (qS n b).all fun v =>
  let peers := ((qS n (b &&& yK n v)).filter (qD g z v)).length
  let demand := qS n (neighborhoods g v &&& u)
  let branchEdge := (qS n (neighborhoods g v &&& b)).any (fun w =>
   demand.all (fun j => !qD g z w j))
  demand.length + (if branchEdge then 1 else 0) <= 2 + (limit-bCount) + peers
def arcMasks (n : Nat) (arcs : List (Nat × Nat)) : Graph :=
 (List.range n).map (fun i => arcs.foldl
   (fun acc (a,b) => if a == i then acc ||| (1 <<< b)
     else if b == i then acc ||| (1 <<< a) else acc) 0)
def vS (g : Graph) : Graph :=
 g.map (fun mask => eT g.length ^^^ mask)
end Group4.Finite
namespace Group4.Finite
theorem vZ (p q : Nat) : (1 <<< p).testBit q = decide (q = p) := by
 apply Bool.eq_iff_iff.mpr
 simp only [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq,
  Nat.testBit_one_eq_true_iff_self_eq_zero]
 omega
theorem members_mem {n m q : Nat} : q ∈ qS n m ↔ q < n /\ m.testBit q = true := by
 simp [qS]
theorem bZ (n m : Nat) : (qS n m).length = wE n m := by
 simp [qS,wE,List.countP_eq_length_filter]
theorem maskFold_bit (l : List Nat) (i acc : Nat) :
   (l.foldl (fun acc a => acc ||| (1 <<< a)) acc).testBit i =
     (acc.testBit i || decide (i ∈ l)) := by
 induction l generalizing acc with
 | nil => simp
 | cons a l ih =>
   rw [List.foldl_cons,ih,Nat.testBit_or,vZ]
   simp [Bool.or_assoc]
theorem w4 (l : List Nat) (i : Nat) : (v3 l).testBit i = decide (i ∈ l) := by
 simp [v3,maskFold_bit]
def touch (i acc : Nat) (e : Nat × Nat) : Nat :=
 if e.1 = i then acc ||| (1 <<< e.2) else if e.2 = i then acc ||| (1 <<< e.1) else acc
def wM (i j : Nat) (e : Nat × Nat) : Prop :=
 (e.1 = i /\ e.2 = j) \/ (e.2 = i /\ e.1 = j)
private instance endpointDecidable (i j : Nat) (e : Nat × Nat) :
  Decidable (wM i j e) := by
 unfold wM
 infer_instance
theorem touch_bit (i j acc : Nat) (e : Nat × Nat) :
   (touch i acc e).testBit j = (acc.testBit j || decide (wM i j e)) := by
 rcases e with ⟨a,b⟩
 change ((if a=i then acc ||| (1 <<< b) else if b=i then acc ||| (1 <<< a) else acc).testBit j) =
   (acc.testBit j || decide (wM i j (a,b)))
 by_cases h₁ : a = i
 · have eq : (j=b) ↔ wM i j (a,b) := by
     unfold wM
     dsimp
     omega
   rw [ite_eq_left h₁,Nat.testBit_or,vZ,decide_eq_decide.mpr eq]
 · by_cases h₂ : b = i
   · have eq : (j=a) ↔ wM i j (a,b) := by
       unfold wM
       dsimp
       omega
     rw [ite_eq_right h₁,ite_eq_left h₂,Nat.testBit_or,vZ,decide_eq_decide.mpr eq]
   · have neq : ¬ wM i j (a,b) := by
       unfold wM
       dsimp
       omega
     simp [h₁,h₂,neq]
theorem arcs_fold_bit (l : List (Nat × Nat)) (i j acc : Nat) :
 (l.foldl (touch i) acc).testBit j =
     (acc.testBit j || l.any (fun e => decide (wM i j e))) := by
 induction l generalizing acc with
 | nil => simp
 | cons e t ih =>
   rw [List.foldl_cons,ih,touch_bit,Bool.or_assoc,List.any_cons]
theorem arcs_testBit {n i j : Nat} (l : List (Nat × Nat)) (h : i < n) :
 (neighborhoods (arcMasks n l) i).testBit j = true ↔
     ∃ e ∈ l,(e.1 = i /\ e.2 = j) \/ (e.2 = i /\ e.1 = j) := by
 have g : neighborhoods (arcMasks n l) i = l.foldl (touch i) 0 := by
   unfold neighborhoods
   rw [List.getD_eq_getElem _ _ (by simp [arcMasks,h])]
   simp [arcMasks]; congr 1
 simp [g,arcs_fold_bit,wM]
end Group4.Finite
namespace Group4.Finite
def arc (g : Graph) (p q : Nat) : Bool := (neighborhoods g p).testBit q
def wP (g z : Graph) (p q : Nat) : Bool :=
 arc g p q && !(qS g.length (neighborhoods g p)).all (fun u =>
   (neighborhoods g q &&& (neighborhoods z u ||| (1 <<< u))) == 0)
def conflictMasks (g z : Graph) : Graph :=
 (List.range g.length).map fun p =>
   v3 ((List.range g.length).filter fun q => wP g z p q || wP g z q p)
def cZ (g forbidden : Graph) (p chosen : Nat) : Bool :=
 let ns := neighborhoods g p &&& chosen
 (neighborhoods forbidden p &&& chosen) == 0 &&
  (ns == 0 ||
   ((ns &&& (ns - 1)) == 0 && (neighborhoods g ns.log2 &&& chosen) == 0))
def grow (g forbidden : Graph) : Nat -> Nat -> Nat -> Nat -> List Nat
 | 0,_,_,chosen => [chosen]
 | rem+1,p,skip,chosen =>
   (if cZ g forbidden p chosen then
     grow g forbidden rem (p+1) skip (chosen ||| (1 <<< p))
   else []) ++
   (if skip = 0 then [] else grow g forbidden rem (p+1) (skip-1) chosen)
def passingFast (g z : Graph) (cap : Nat) : List Nat :=
 (grow g (conflictMasks g z) g.length 0 cap 0).filter (fun u => pays g z u cap)
def aV (bits : List Bool) (p chosen : Nat) : Nat :=
 match bits with
 | [] => chosen
 | use :: rest => aV rest (p+1) (if use then chosen ||| (1 <<< p) else chosen)
def y7 (g bad : Graph) (bits : List Bool) (p chosen : Nat) : Prop :=
 match bits with
 | [] => True
 | use :: rest =>
   if use then
     cZ g bad p chosen = true /\ y7 g bad rest (p+1) (chosen ||| (1 <<< p))
   else y7 g bad rest (p+1) chosen
theorem grow_complete (g bad : Graph) (bits : List Bool) (p chosen skip : Nat)
 (budget : bits.count false <= skip)
 (follows : y7 g bad bits p chosen) :
   aV bits p chosen ∈ grow g bad bits.length p skip chosen := by
 induction bits generalizing p chosen skip with
 | nil => simp [aV,grow]
 | cons x xs ih =>
   cases x
   · have positive : skip ≠ 0 := by simp at budget;omega
     simp only [List.count_cons_self,List.length_cons] at budget ⊢
     simp only [aV,grow,Bool.false_eq_true,↓reduceIte,ite_eq_right positive]
     apply List.mem_append_right
     apply ih
     · omega
     · simpa [y7] using follows
   · have h : cZ g bad p chosen = true ∧
         y7 g bad xs (p+1) (chosen ||| (1 <<< p)) := by
       simpa [y7] using follows
     simp only [List.count_cons,beq_false,List.length_cons] at budget ⊢
     simp only [aV,grow,↓reduceIte,ite_eq_left h.1]
     apply List.mem_append_left
     apply ih
     · simpa using budget
     · exact h.2
end Group4.Finite
namespace Group4.Finite
theorem c6 {m : Nat} {l : List Nat}
   (h : ∀ i ∈ l,m.testBit i = false) : m &&& v3 l = 0 := by
 apply Nat.eq_of_testBit_eq
 intro i
 rw [Nat.testBit_and,w4]
 by_cases p : i ∈ l
 · simp [p,h i p]
 · simp [p]
theorem and_mask_single {m : Nat} {l : List Nat} {q : Nat}
 (hq : q ∈ l) (on : m.testBit q = true)
 (unique : ∀ i ∈ l,m.testBit i = true -> i=q) :
   m &&& v3 l = 1 <<< q := by
 apply Nat.eq_of_testBit_eq
 intro i
 apply Bool.eq_iff_iff.mpr
 rw [Nat.testBit_and,w4,vZ]
 simp only [Bool.and_eq_true,decide_eq_true_eq]
 exact ⟨fun ⟨h₁,h₂⟩ => unique i h₂ h₁,fun e => e.symm ▸ ⟨on,hq⟩⟩
theorem eZ (g forbidden : Graph) (p : Nat) (selected : List Nat)
 (compatible : ∀ q ∈ selected,(neighborhoods forbidden p).testBit q = false)
 (oneNbr : ∀ q ∈ selected,∀ r ∈ selected,arc g p q = true -> arc g p r = true -> q=r)
 (disconnected : ∀ q ∈ selected,arc g p q = true -> ∀ r ∈ selected,arc g q r = false) :
   cZ g forbidden p (v3 selected) = true := by
 have noBad := c6 compatible
 unfold cZ
 dsimp
 rw [noBad]
 by_cases h : ∃ q ∈ selected,arc g p q = true
 · obtain ⟨q,hq,hx⟩ := h
   have sq := and_mask_single hq hx (fun r hr hy => oneNbr _ hr _ hq hy hx)
   have sg : (1 <<< q : Nat) &&& ((1 <<< q) - 1) = 0 := by
     simp [Nat.shiftLeft_eq]
   have ln : (1 <<< q : Nat).log2 = q := by simp [Nat.shiftLeft_eq,Nat.log2_two_pow]
   have qnone := c6 (disconnected q hq hx)
   simp [sq,sg,ln,qnone]
 · have zero : neighborhoods g p &&& v3 selected = 0 := by
     apply c6
     intro q hq
     apply Bool.eq_false_iff.mpr
     intro yes
     exact h ⟨q,hq,yes⟩
   simp [zero]
def qF : Nat -> List Bool -> List Nat
 | _,[] => []
 | p,b::bs => if b then p :: qF (p+1) bs else qF (p+1) bs
theorem maskOf_append (a b : List Nat) : v3 (a++b) = v3 a ||| v3 b := by
 apply Nat.eq_of_testBit_eq
 intro i
 apply Bool.eq_iff_iff.mpr
 simp [w4]
theorem maskOf_singleton (p : Nat) : v3 [p] = 1 <<< p := by
 simp [v3]
theorem bB (l : List Nat) (p : Nat) : v3 (l++[p]) = v3 l ||| (1 <<< p) := by
 rw [maskOf_append,maskOf_singleton]
theorem consume_selected (bits : List Bool) (p : Nat) (prior : List Nat) :
   aV bits p (v3 prior) = v3 (prior ++ qF p bits) := by
 induction bits generalizing p prior with
 | nil => simp [aV,qF]
 | cons b tail ih =>
   cases b
   · simp [aV,qF,ih]
   · simp only [aV,qF,ite_true,← bB,ih]
     rw [List.append_assoc]
     rfl
theorem dA (g bad : Graph) (bits : List Bool) (p : Nat) (prior : List Nat)
 (R : Nat -> Prop) (prev : ∀ q ∈ prior,q < p /\ R q)
 (future : ∀ q ∈ qF p bits,R q)
 (can : ∀ r,R r -> ∀ known : List Nat,(∀ q ∈ known,q < r /\ R q) →
 cZ g bad r (v3 known) = true) :
   y7 g bad bits p (v3 prior) := by
 induction bits generalizing p prior with
 | nil => trivial
 | cons b tail ih =>
   cases b
   · change y7 g bad tail (p+1) (v3 prior)
     apply ih
     · intro q hq
       obtain ⟨hq',hRq⟩ := prev q hq
       exact ⟨by omega,hRq⟩
     · exact future
   · change cZ g bad p (v3 prior) = true ∧
       y7 g bad tail (p+1) (v3 prior ||| (1 <<< p))
     have hp : R p := future p (by simp [qF])
     refine ⟨can p hp prior prev,?_⟩
     rw [<- bB]
     apply ih
     · intro q hq
       rcases List.mem_append.mp hq with h | h
       · obtain ⟨h0,hR⟩ := prev q h
         exact ⟨by omega,hR⟩
       · obtain rfl := List.mem_singleton.mp h
         exact ⟨Nat.lt_succ_self _,hp⟩
     · exact fun q hq => future q (by simp [qF,hq])
theorem grow_of_selected (g bad : Graph) (bits : List Bool) (cap : Nat)
 (R : Nat -> Prop) (budget : bits.count false <= cap)
 (future : ∀ q ∈ qF 0 bits,R q)
 (can : ∀ p,R p -> ∀ prior : List Nat,(∀ q ∈ prior,q < p /\ R q) →
 cZ g bad p (v3 prior) = true) :
  v3 (qF 0 bits) ∈ grow g bad bits.length 0 cap 0 := by
 have steps := dA g bad bits 0 [] R (by simp) future can
 have yes := grow_complete g bad bits 0 (v3 []) cap budget steps
 rw [consume_selected] at yes
 simpa [v3] using yes
theorem cM (p count : Nat) (f : Nat -> Bool) :
   qF p ((List.range' p count).map f) = (List.range' p count).filter f := by
 induction count generalizing p with
 | zero => rfl
 | succ k ih =>
   rw [List.range',List.map_cons,List.filter_cons]
   by_cases h : f p = true <;> simp [qF,h,ih]
theorem f0 (n u : Nat) :
   ((List.range n).map u.testBit).count false = wE n (eT n ^^^ u) := by
 simp only [List.count_eq_countP,List.countP_map,wE]
 apply List.countP_congr
 intro j hj
 have lt := List.mem_range.mp hj
 have fullBit : (eT n).testBit j = true := by simp [eT,Nat.shiftLeft_eq,lt]
 rw [Nat.testBit_xor,fullBit,Bool.true_xor]
 change (u.testBit j == false) = true ↔ (!u.testBit j) = true
 cases u.testBit j <;> decide
theorem maskOf_members {n u : Nat} (outside : ∀ i,n ≤ i -> u.testBit i = false) :
   v3 (qS n u) = u := by
 apply Nat.eq_of_testBit_eq
 intro i
 apply Bool.eq_iff_iff.mpr
 rw [w4,decide_eq_true_eq,members_mem]
 constructor
 · exact And.right
 · intro h
   by_cases ih : i<n
   · exact ⟨ih,h⟩
   · rw [outside i (Nat.le_of_not_lt ih)] at h
     contradiction
theorem passingFast_of_cap {g z : Graph} {u cap : Nat}
 (outside : ∀ i,g.length ≤ i -> u.testBit i = false)
 (budget : wE g.length (eT g.length ^^^ u) <= cap)
 (can : ∀ p,p < g.length -> u.testBit p = true →
 ∀ known : List Nat,(∀ q ∈ known,q < p /\ q < g.length /\ u.testBit q = true) →
 cZ g (conflictMasks g z) p (v3 known) = true)
 (payment : pays g z u cap = true) :
   u ∈ passingFast g z cap := by
 let n := g.length
 let bs := (List.range n).map u.testBit
 have hselected : qF 0 bs = qS n u := by
   simp only [bs,qS,List.range_eq_range']
   exact cM 0 n u.testBit
 have hfuel : bs.count false <= cap := by
   exact (f0 n u).trans_le budget
 have selection : ∀ q ∈ qF 0 bs,q<n /\ u.testBit q = true := by
   intro q hq
   rw [hselected] at hq
   exact members_mem.mp hq
 have h := grow_of_selected g (conflictMasks g z) bs cap
   (fun q => q<n /\ u.testBit q = true) hfuel selection
   (fun p hp known prev => can p hp.1 hp.2 known prev)
 have length : bs.length = g.length := by simp [bs,n]
 rw [hselected,maskOf_members outside,length] at h
 exact List.mem_filter.mpr ⟨h,payment⟩
end Group4.Finite
namespace Group4.Finite
theorem eM {g z : Graph} {p q : Nat}
 (rowBound : ∀ j,g.length ≤ j -> arc g q j = false)
 (compatible : arc g p q = true →
 ∀ a b,a < g.length -> b < g.length →
 arc g p a = true -> arc g q b = true -> arc z a b = false /\ a ≠ b) :
   wP g z p q = false := by
 by_cases hit : arc g p q = true
 · have all :
       (qS g.length (neighborhoods g p)).all
         (fun u => (neighborhoods g q &&& (neighborhoods z u ||| (1 <<< u))) == 0) = true := by
     apply List.all_eq_true.mpr
     intro a ha
     obtain ⟨hr,onA⟩ := members_mem.mp ha
     apply beq_iff_eq.mpr
     apply Nat.eq_of_testBit_eq
     intro b
     simp only [Nat.testBit_and,Nat.testBit_or,vZ]
     by_cases hb : b < g.length
     · by_cases onB : arc g q b = true
       · obtain ⟨off,ne⟩ := compatible hit a b hr hb onA onB
         have bne : b ≠ a := fun e => ne e.symm
         simp [show (neighborhoods z a).testBit b = false from off,bne]
       · have no : (neighborhoods g q).testBit b = false := Bool.eq_false_iff.mpr onB
         simp [no]
     · have no : (neighborhoods g q).testBit b = false := rowBound b (Nat.le_of_not_lt hb)
       simp [no]
   unfold wP
   rw [hit,all]
   rfl
 · have no := Bool.eq_false_iff.mpr hit
   simp [wP,no]
theorem cH {g z : Graph} {p q : Nat} (hp : p < g.length)
 (h1 : wP g z p q = false) (h2 : wP g z q p = false) :
   (neighborhoods (conflictMasks g z) p).testBit q = false := by
 unfold neighborhoods
 rw [List.getD_eq_getElem _ _ (by simp [conflictMasks,hp])]
 simp [conflictMasks,w4,h1,h2]
end Group4.Finite
namespace Group4.Finite
theorem zB {g z G Z : Graph}
 (keptTrue : ∀ a b,arc g a b = true -> arc G a b = true)
 (keptFalse : ∀ a b,arc z a b = true -> arc Z a b = true)
 {v r : Nat} (strong : qD G Z v r = true) :
   qD g z v r = true := by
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
   apply Bool.or_eq_true_iff.mpr
   exact (Bool.or_eq_true_iff.mp right).imp (keptFalse v bit) id
 have truth := Bool.and_eq_true_iff.mpr ⟨L,R⟩
 rw [<- Nat.testBit_or,← Nat.testBit_and,final,Nat.zero_testBit] at truth
 contradiction
theorem bY (n mask : Nat) : (qS n mask).Nodup :=
 (List.nodup_range (n := n)).filter _
theorem pays_relax {g z G Z : Graph} (same : g.length = G.length)
 (keptTrue : ∀ a b,arc g a b = true -> arc G a b = true)
 (keptFalse : ∀ a b,arc z a b = true -> arc Z a b = true)
   {u cap : Nat} (bound : pays G Z u cap = true) : pays g z u cap = true := by
 let n := G.length
 let b := eT n ^^^ u
 let bCount := wE n b
 simp only [pays,Bool.and_eq_true,decide_eq_true_eq,same] at bound ⊢
 refine ⟨bound.1,List.all_eq_true.mpr ?_⟩
 intro v vb
 have bv := of_decide_eq_true (List.all_eq_true.mp bound.2 v vb)
 let d := qS n (neighborhoods g v &&& u)
 let D := qS n (neighborhoods G v &&& u)
 let p := (qS n (b &&& yK n v)).filter (qD g z v)
 let P := (qS n (b &&& yK n v)).filter (qD G Z v)
 let extra (g z : Graph) (l : List Nat) :=
   (qS n (neighborhoods g v &&& b)).any fun w =>
     l.all fun j => !qD g z w j
 have adjSubset (mask : Nat) :
     qS n (neighborhoods g v &&& mask) ⊆
       qS n (neighborhoods G v &&& mask) := by
   intro a ha
   rw [members_mem,Nat.testBit_and,Bool.and_eq_true] at ha ⊢
   exact ⟨ha.1,keptTrue v a ha.2.1,ha.2.2⟩
 have ds : d ⊆ D := adjSubset u
 have nd : d.Nodup := bY _ _
 have bigNodup : D.Nodup := bY _ _
 have pNodup : P.Nodup := (bY _ _).filter _
 have peer_included : P ⊆ p := by
   intro a ha
   obtain ⟨mem,dom⟩ := List.mem_filter.mp ha
   exact List.mem_filter.mpr ⟨mem,zB keptTrue keptFalse dom⟩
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
       have eqF := Finset.eq_of_subset_of_card_le inc card
       intro a ha
       rw [<- List.mem_toFinset,eqF]
       exact List.mem_toFinset.mpr ha
     by_cases fresh : extra g z d = true
     · obtain ⟨w,hw,yes⟩ := List.any_eq_true.mp fresh
       have new : extra G Z D = true := List.any_eq_true.mpr ⟨w,adjSubset b hw,by
         apply List.all_eq_true.mpr
         intro j hj
         have no := List.all_eq_true.mp yes j (memEq j hj)
         cases e : qD G Z w j
         · rfl
         · have := zB keptTrue keptFalse e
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
   have h := List.mem_filter.mp hc
   exact (Fin.ext e : c = w) ▸ of_decide_eq_true h.2
 · intro h
   exact ⟨w,List.mem_filter.mpr ⟨by simp,decide_eq_true h⟩,rfl⟩
set_option maxHeartbeats 1500000 in
noncomputable def actualGraph : Graph :=
 List.ofFn fun v : K.Class => v3 (K.neighbors v)
set_option maxHeartbeats 1500000 in
theorem graph_length : K.actualGraph.length = n := by
 simp [actualGraph]
set_option maxHeartbeats 1500000 in
theorem graph_bit (v w : K.Class) :
  (neighborhoods K.actualGraph v.val).testBit w.val = true ↔ K.classAdj v w := by
 unfold neighborhoods
 rw [List.getD_eq_getElem _ _ (by rw [K.graph_length];exact v.isLt)]
 simp only [actualGraph,List.getElem_ofFn,w4,decide_eq_true_eq]
 exact K.neighbor_mem v w
set_option maxHeartbeats 1500000 in
theorem class_adj_symm (v w : K.Class) : K.classAdj v w ↔ K.classAdj w v :=
 ⟨S.adj_symm,S.adj_symm⟩
set_option maxHeartbeats 1500000 in
theorem not_class_loop (v : K.Class) : ¬ K.classAdj v v :=
 S.not_loop (K.classWire_raw v)
set_option maxHeartbeats 1500000 in
noncomputable def unbranchMask : Nat :=
 v3 (((List.finRange n).filter
  fun w => decide (¬ S.Branch (K.classWire w))).map Fin.val)
set_option maxHeartbeats 1500000 in
theorem unbranch_mask_bit (u : K.Class) :
   K.unbranchMask.testBit u.val = true ↔ ¬ S.Branch (K.classWire u) := by
 simp only [unbranchMask,w4,decide_eq_true_eq]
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
   wE n mask = (K.classBank.filter pred).card := by
 let chosen : Finset (Fin n) := univ.filter fun v => pred (K.classWire v)
 let integers := qS n mask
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
   change w ∈ chosen.image K.classWire ↔ w ∈ (univ.image K.classWire).filter pred
   simp only [mem_image,mem_filter,mem_univ,true_and]
   constructor
   · rintro ⟨v,hv,rfl⟩
     exact ⟨⟨v,rfl⟩,(mem_filter.mp hv).2⟩
   · rintro ⟨⟨v,rfl⟩,h⟩
     exact ⟨v,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩
 have norm : integers.Nodup := (List.nodup_range (n := n)).filter _
 calc
   wE n mask = integers.length := (bZ _ _).symm
   _ = integers.toFinset.card := (List.toFinset_card_of_nodup norm).symm
   _ = (chosen.image Fin.val).card := by rw [equalFirst]
   _ = chosen.card := card_image_of_injective _ Fin.val_injective
   _ = (chosen.image K.classWire).card := (card_image_of_injective _ K.classWire_injective).symm
   _ = (K.classBank.filter pred).card := by rw [equalLast]
set_option maxHeartbeats 1500000 in
theorem branch_mask_bit (v : K.Class) :
 ((eT n) ^^^ K.unbranchMask).testBit v.val = true ↔
     S.Branch (K.classWire v) := by
 have hi : (eT n).testBit v.val = true := by
   simp [eT,Nat.shiftLeft_eq,v.isLt]
 rw [Nat.testBit_xor,hi,Bool.true_xor]
 calc
   _ ↔ ¬ K.unbranchMask.testBit v.val = true := by
     cases K.unbranchMask.testBit v.val <;> decide
   _ ↔ _ := by simp [K.unbranch_mask_bit]
set_option maxHeartbeats 1500000 in
theorem count_branch_mask :
 wE n
 (eT n ^^^ K.unbranchMask) =
 (S.branchReps K.classBank).card :=
 K.count_class_predicate _ S.Branch K.branch_mask_bit
set_option maxHeartbeats 1500000 in
theorem full_bit {n j : Nat} (h : j<n) : (eT n).testBit j = true := by
 simp [eT,Nat.shiftLeft_eq,h]
set_option maxHeartbeats 1500000 in
theorem complement_graph_bit (v w : K.Class) :
   (neighborhoods (vS K.actualGraph) v.val).testBit w.val = true ↔ ¬ K.classAdj v w := by
 have hv : v.val < K.actualGraph.length := by rw [K.graph_length];exact v.isLt
 unfold neighborhoods
 rw [List.getD_eq_getElem _ _ (by simpa [vS] using hv)]
 simp only [vS,List.getElem_map]
 rw [Nat.testBit_xor,full_bit (by rw [K.graph_length];exact w.isLt),Bool.true_xor]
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
 simp only [actualGraph,List.getElem_ofFn,w4,decide_eq_false_iff_not]
 intro hit
 obtain ⟨w',_,eq⟩ := List.mem_map.mp hit
 have lt := w'.isLt
 rw [eq] at lt
 omega
set_option maxHeartbeats 1500000 in
theorem actual_possible_iff (v r : K.Class) :
 qD K.actualGraph (vS K.actualGraph) v.val r.val = true ↔
     S.dominates K.classBank (K.classWire v) (K.classWire r) := by
 unfold qD
 rw [beq_iff_eq]
 constructor
 · intro e q hq hrq
   obtain ⟨w,_,rfl⟩ := mem_image.mp hq
   have yes := (K.graph_bit r w).mpr hrq
   have bad := congrArg (fun x : Nat => x.testBit w.val) e
   rw [Nat.testBit_and,Nat.testBit_or,yes,Bool.true_and,Nat.zero_testBit] at bad
   have off := (Bool.or_eq_false_iff.mp bad).1
   by_contra ne
   exact Bool.false_ne_true (off.symm.trans ((K.complement_graph_bit v w).mpr ne))
 · intro condition
   apply Nat.eq_of_testBit_eq
   intro w
   simp only [Nat.testBit_and,Nat.testBit_or,vZ,Nat.zero_testBit]
   by_cases inScope : w < n
   · let q : K.Class := ⟨w,inScope⟩
     by_cases hit : K.classAdj r q
     · have h := condition _ (mem_image_of_mem _ (mem_univ q)) hit
       have no : (neighborhoods (vS K.actualGraph) v.val).testBit w = false :=
         Bool.eq_false_iff.mpr (fun h' => (K.complement_graph_bit v q).mp h' h)
       have neq : w ≠ v.val := by
         intro e
         have E : q = v := Fin.ext e
         rw [E] at h
         exact K.not_class_loop v h
       simp [no,neq]
     · have off : (neighborhoods K.actualGraph r.val).testBit w = false :=
         Bool.eq_false_iff.mpr (fun h => hit ((K.graph_bit r q).mp h))
       simp [off]
   · simp [K.graph_off_scope r w (Nat.le_of_not_lt inScope)]
set_option maxHeartbeats 1500000 in
theorem count_of_nodup (l : List Nat) (nodup : l.Nodup)
   {n : Nat} (scope : ∀ w ∈ l,w<n) : wE n (v3 l) = l.length := by
 let p := qS n (v3 l)
 have eq : ∀ w,w ∈ p ↔ w ∈ l := by
   intro w
   change w ∈ qS n (v3 l) ↔ w ∈ l
   rw [members_mem,w4,decide_eq_true_eq]
   exact ⟨And.right,fun h => ⟨scope w h,h⟩⟩
 have np : p.Nodup := (List.nodup_range (n := n)).filter _
 have len : p.length = l.length := Nat.le_antisymm
   (np.length_le_of_subset fun w h => (eq w).mp h)
   (nodup.length_le_of_subset fun w h => (eq w).mpr h)
 exact (bZ n (v3 l)).symm.trans len
set_option maxHeartbeats 1500000 in
theorem demand_count (v : K.Class) :
 (qS n
 (neighborhoods K.actualGraph v.val &&& K.unbranchMask)).length =
   (S.unbranchNbrs K.classBank (K.classWire v)).card := by
 rw [bZ]
 have e := K.count_class_predicate (neighborhoods K.actualGraph v.val &&& K.unbranchMask)
  (fun w => ¬ S.Branch w /\ S.Adj (K.classWire v) w) (fun a => by
   rw [Nat.testBit_and,Bool.and_eq_true,K.graph_bit,K.unbranch_mask_bit]
   exact ⟨fun ⟨h₁,h₂⟩ => ⟨h₂,h₁⟩,fun ⟨h₁,h₂⟩ => ⟨h₂,h₁⟩⟩)
 rw [e]
 simp [Sparse.unbranchNbrs,Sparse.unbranchReps,Finset.filter_filter]
set_option maxHeartbeats 1500000 in
theorem other_bit (v w : K.Class) :
   (yK n v.val).testBit w.val = true ↔ w ≠ v := by
 have hi := full_bit w.isLt
 unfold yK
 rw [Nat.testBit_xor,hi,Bool.true_xor,vZ]
 by_cases h : w = v
 · simp [h]
 · have h' : w.val ≠ v.val := fun e => h (Fin.ext e)
   simp [h,h']
set_option maxHeartbeats 1500000 in
theorem peer_count (v : K.Class) (b : Nat)
 (branch : ∀ w : K.Class,b.testBit w.val = true ↔ S.Branch (K.classWire w)) :
 ((qS n (b &&& yK n v.val)).filter
 (qD K.actualGraph (vS K.actualGraph) v.val)).length =
   (S.dominated K.classBank (K.classWire v)).card := by
 let list := (qS n (b &&& yK n v.val)).filter
  (qD K.actualGraph (vS K.actualGraph) v.val)
 have nd : list.Nodup := ((List.nodup_range (n := n)).filter _).filter _
 have scope : ∀ w ∈ list,w<n := fun w h => (members_mem.mp (List.mem_filter.mp h).1).1
 have count := count_of_nodup list nd scope
 have matchesBit (w : K.Class) : (v3 list).testBit w.val = true ↔
   (S.Branch (K.classWire w) /\ K.classWire w ≠ K.classWire v) ∧
   S.dominates K.classBank (K.classWire v) (K.classWire w) := by
  rw [w4,decide_eq_true_eq,List.mem_filter,members_mem,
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
   pays K.actualGraph (vS K.actualGraph) K.unbranchMask cap = true := by
 classical
 let b := eT n ^^^ K.unbranchMask
 have bcount : wE n b = (S.branchReps K.classBank).card := K.count_branch_mask
 have hclass (w : K.Class) : K.classWire w ∈ K.classBank :=
   mem_image_of_mem _ (mem_univ w)
 have hbranch := S.branch_count_le_excess K.classBank_end_unique
 simp only [pays,K.graph_length,Bool.and_eq_true,decide_eq_true_eq]
 refine ⟨bcount.trans_le (hbranch.trans bound),List.all_eq_true.mpr ?_⟩
 intro index hi
 let v : K.Class := ⟨index,(members_mem.mp hi).1⟩
 let demand := qS n (neighborhoods K.actualGraph v.val &&& K.unbranchMask)
 let peers := ((qS n (b &&& yK n v.val)).filter
   (qD K.actualGraph (vS K.actualGraph) v.val)).length
 let extra := (qS n (neighborhoods K.actualGraph v.val &&& b)).any (fun w =>
   demand.all fun j => !qD K.actualGraph (vS K.actualGraph) w j)
 apply decide_eq_true
 change demand.length + (if extra then 1 else 0) <= 2 + (cap-wE n b) + peers
 have needed := S.branch_graph_necessary K.classBank_subset K.classBank_end_unique (hclass v)
 have extra_necessary (hex : extra = true) : S.needsNewExit K.classBank (K.classWire v) := by
   obtain ⟨j,hj,yes⟩ := List.any_eq_true.mp hex
   obtain ⟨hj',hit⟩ := members_mem.mp hj
   rw [Nat.testBit_and,Bool.and_eq_true] at hit
   let w : K.Class := ⟨j,hj'⟩
   refine ⟨K.classWire w,mem_filter.mpr ⟨hclass w,(K.branch_mask_bit w).mp hit.2⟩,
     (K.graph_bit v w).mp hit.1,?_⟩
   intro u hu dom
   obtain ⟨hu,huAdj⟩ := mem_filter.mp hu
   obtain ⟨hu,huBranch⟩ := mem_filter.mp hu
   obtain ⟨a,_,rfl⟩ := mem_image.mp hu
   have amem : a.val ∈ demand := by
     apply members_mem.mpr
     refine ⟨a.isLt,?_⟩
     rw [Nat.testBit_and,Bool.and_eq_true]
     exact ⟨(K.graph_bit v a).mpr huAdj,(K.unbranch_mask_bit a).mpr huBranch⟩
   have fail := List.all_eq_true.mp yes a.val amem
   have success := (K.actual_possible_iff w a).mpr dom
   change (!qD K.actualGraph (vS K.actualGraph) w.val a.val) = true at fail
   simp [success] at fail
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
 rw [w4,decide_eq_false_iff_not]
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
   rw [width] at h
   exact K.unbranch_outside i h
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
       (bUn : ¬ S.Branch (K.classWire b)) : wP g z a.val b.val = false := by
     apply eM (outside b)
     intro hab i j hi hj hai hbj
     let x : K.Class := ⟨i,width ▸ hi⟩
     let y : K.Class := ⟨j,width ▸ hj⟩
     have hxy := K.class_unbranch_cross aUn bUn (on a b hab) (on a x hai) (on b y hbj)
     refine ⟨Bool.eq_false_iff.mpr (fun yes => off x y yes hxy),?_⟩
     intro eq
     have coincide : y = x := Fin.ext eq.symm
     rw [coincide] at hxy
     exact K.not_class_loop x hxy
   apply eZ
   · intro q hq
     exact cH hp
       (noConflict v (point q hq) vUn (pointUn q hq))
       (noConflict (point q hq) v (pointUn q hq) vUn)
   · intro q hq r hr hpq hpr
     exact congrArg (fun w : K.Class => w.val) (K.class_unbranch_unique vUn (pointUn q hq) (pointUn r hr)
       (on v (point q hq) hpq) (on v (point r hr) hpr))
   · intro q hq hpq r hr
     apply Bool.eq_false_iff.mpr
     intro hqr
     have eq := K.class_unbranch_unique (pointUn q hq) vUn (pointUn r hr)
       ((K.class_adj_symm v (point q hq)).mp (on v (point q hq) hpq))
       (on (point q hq) (point r hr) hqr)
     have contradictionEq : p = r := congrArg (fun w : K.Class => w.val) eq
     have earlier := (prior r hr).1
     omega
end Numbered
end Group4.Fanout
namespace Target
open Group4.Fanout
open Group4.Finite (Matching Graph locate arcMasks neighborhoods arcs_testBit
 arc passingFast conflictMasks pays_relax vS)
open Finset
def table : Nat := 9566867956
def v8 (r c : Nat) : Bool := table.testBit (6*r+c)
def rowRange : List Nat := List.range 6
def colRange : List Nat := List.range 6
def range12 : List Nat := List.range 12
def zM (m : Matching) (r c : Nat) : Bool :=
 !v8 r c && m.all (fun (p,q) => c != q && (v8 p c == v8 r q))
def vV : Nat -> Nat -> Matching -> List Matching
 | 0,_,m => [m]
 | k+1,r,m =>
   vV k (r+1) m ++ colRange.flatMap (fun c =>
     if zM m r c then vV k (r+1) (m ++ [(r,c)]) else [])
def matchings : List Matching := vV 6 0 []
def classes (m : Matching) : List Nat :=
 let paired := m.map (fun (i,j) => (1 <<< i) ||| (1 <<< (6+j)))
 let used := paired.foldl (· ||| ·) 0
 paired ++ ((range12.filter (fun r => !used.testBit r)).map (fun r => 1 <<< r))
def bF (m : Matching) (label : Bool) : List (Nat × Nat) :=
 let reps := classes m
 rowRange.flatMap (fun r => colRange.filterMap (fun c =>
  if v8 r c == label then some (locate reps r,locate reps (6+c)) else none))
def q5 (m : Matching) (label : Bool) : Graph :=
 arcMasks (classes m).length (bF m label)
def possible (cap : Nat) : List Matching :=
 matchings.filter fun m => !(passingFast (q5 m true) (q5 m false) cap).isEmpty
def dY (left right : Nat × Nat) : Prop :=
 right.2 ≠ left.2 /\ v8 left.1 right.2 = v8 right.1 left.2
def ready (lo span : Nat) (past future : Matching) : Prop :=
 (∀ a ∈ future,lo ≤ a.1 /\ a.1 < lo + span /\ a.2 < 6 /\ v8 a.1 a.2 = false) ∧
 future.Pairwise (fun a b => a.1 < b.1 /\ dY a b) ∧
 ∀ a ∈ past,∀ b ∈ future,dY a b
theorem cU (span lo : Nat) (past future : Matching)
   (valid : ready lo span past future) : past ++ future ∈ vV span lo past := by
 induction span generalizing lo past future with
 | zero =>
   cases future with
   | nil => simp [vV]
   | cons a tail =>
     have needs := valid.1 a (by simp)
     omega
 | succ span ih =>
   rcases future with _ | ⟨head,tail⟩
   · rw [vV]
     apply List.mem_append_left
     exact ih (lo+1) past [] (by simp [ready])
   · have headSpec := valid.1 head (by simp)
     have split := List.pairwise_cons.mp valid.2.1
     by_cases atHead : head.1 = lo
     · rw [vV]
       apply List.mem_append_right
       apply List.mem_flatMap.mpr
       refine ⟨head.2,List.mem_range.mpr headSpec.2.2.1,?_⟩
       have oldCompatible := fun a m => valid.2.2 a m head (by simp)
       have good : zM past lo head.2 = true := by
         simp only [zM,Bool.and_eq_true]
         refine ⟨by simpa [<- atHead] using headSpec.2.2.2,?_⟩
         apply List.all_eq_true.mpr
         intro a m
         obtain ⟨ne,eq⟩ := oldCompatible a m
         simpa [Bool.and_eq_true,← atHead] using And.intro ne eq
       rw [ite_eq_left good]
       have entry : (lo,head.2) = head := by exact Prod.ext atHead.symm rfl
       rw [entry]
       change (past ++ ([head] ++ tail)) ∈ vV span (lo+1) (past ++ [head])
       rw [<- List.append_assoc]
       apply ih (lo+1) (past ++ [head]) tail
       refine ⟨?_,split.2,?_⟩
       · intro b hb
         have h := valid.1 b (List.mem_cons_of_mem _ hb)
         have strict := (split.1 b hb).1
         exact ⟨by omega,by omega,h.2.2⟩
       · intro a ma b mb
         rcases List.mem_append.mp ma with old | hit
         · exact valid.2.2 a old b (List.mem_cons_of_mem _ mb)
         · obtain rfl := List.mem_singleton.mp hit
           exact (split.1 b mb).2
     · rw [vV]
       apply List.mem_append_left
       apply ih (lo+1) past (head :: tail)
       refine ⟨?_,valid.2⟩
       intro b mb
       have h := valid.1 b mb
       have bottom : lo+1 <= b.1 := by
         rcases List.mem_cons.mp mb with rfl | ht
         · omega
         · have strict := (split.1 b ht).1
           omega
       exact ⟨bottom,by omega,h.2.2⟩
theorem allMatchings {pairs : Matching} (valid : ready 0 6 [] pairs) : pairs ∈ matchings := by
 simpa [matchings] using cU 6 0 [] pairs valid
def w6 (m : Matching) (q : Nat) : Nat :=
 (range12.find? (fun x => locate (classes m) x == q)).getD 0
def dR (m : Matching) (v w : Nat) : Bool :=
 v == w || m.any fun p => (v == p.1 && w == 6+p.2) || (w == p.1 && v == 6+p.2)
def classCheck (m : Matching) : Bool :=
 (range12.all fun v => decide (locate (classes m) v < (classes m).length)) &&
 (range12.all fun v => range12.all fun w =>
  (locate (classes m) v == locate (classes m) w) == dR m v w) &&
 ((List.range (classes m).length).all fun q =>
  decide (w6 m q < 12) &&
   (locate (classes m) (w6 m q) == q))
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem fN : matchings.all classCheck = true := by
 decide +kernel
theorem bV {m : Matching} (hm : m ∈ matchings) : classCheck m = true :=
 List.all_eq_true.mp fN m hm
theorem bK {m : Matching} (hm : m ∈ matchings) {v : Nat} (hv : v < 12) :
   locate (classes m) v < (classes m).length := by
 have h := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (bV hm)).1).1
 exact of_decide_eq_true (List.all_eq_true.mp h v (List.mem_range.mpr hv))
theorem class_index_eq {m : Matching} (hm : m ∈ matchings) {v w : Nat}
 (hv : v < 12) (hw : w < 12) :
 locate (classes m) v = locate (classes m) w ↔
     v = w \/ ∃ p ∈ m,(v = p.1 /\ w = 6+p.2) \/ (w = p.1 /\ v = 6+p.2) := by
 have h₁ := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (bV hm)).1).2
 have h₂ := List.all_eq_true.mp (List.all_eq_true.mp h₁ v (List.mem_range.mpr hv)) w
   (List.mem_range.mpr hw)
 have h := beq_iff_eq.mp h₂
 calc
   _ ↔ ((locate (classes m) v == locate (classes m) w) = true) := beq_iff_eq.symm
   _ ↔ _ := by rw [h];simp [dR,Bool.and_eq_true]
theorem yU {m : Matching} (hm : m ∈ matchings) {q : Nat}
 (hq : q < (classes m).length) :
   w6 m q < 12 /\ locate (classes m) (w6 m q) = q := by
 have h₁ := (Bool.and_eq_true_iff.mp (bV hm)).2
 have h₂ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp h₁ q (List.mem_range.mpr hq))
 exact ⟨of_decide_eq_true h₂.1,beq_iff_eq.mp h₂.2⟩
theorem forcedArcs_mem {m : Matching} {label : Bool} {a b : Nat} :
 (a,b) ∈ bF m label ↔ ∃ r < 6,∃ c < 6,v8 r c = label ∧
     locate (classes m) r = a /\ locate (classes m) (6+c) = b := by
 unfold bF
 rw [List.mem_flatMap]
 constructor
 · rintro ⟨r,hr,hm⟩
   obtain ⟨c,hc,he⟩ := List.mem_filterMap.mp hm
   have rr := List.mem_range.mp hr
   have cc := List.mem_range.mp hc
   by_cases h : v8 r c = label
   · have ec : locate (classes m) r = a /\ locate (classes m) (6+c) = b := by
       simpa [h] using he
     exact ⟨r,rr,c,cc,h,ec.1,ec.2⟩
   · simp [h] at he
 · rintro ⟨r,hr,c,hc,h,hea,heb⟩
   refine ⟨r,List.mem_range.mpr hr,?_⟩
   exact List.mem_filterMap.mpr ⟨c,List.mem_range.mpr hc,by simp [h,hea,heb]⟩
theorem bE (m : Matching) (label : Bool) :
  (q5 m label).length = (classes m).length := by
 simp [q5,arcMasks]
theorem aN {m : Matching} (hm : m ∈ matchings) {label i j}
 (hi : i < (classes m).length) (hj : (classes m).length <= j) :
   (neighborhoods (q5 m label) i).testBit j = false := by
 apply Bool.eq_false_iff.mpr
 intro on
 obtain ⟨⟨a,b⟩,he,side⟩ := (arcs_testBit (bF m label) hi).mp on
 obtain ⟨r,hr,c,hc,_,ea,eb⟩ := forcedArcs_mem.mp he
 rcases side with ⟨_,x⟩ | ⟨_,x⟩
 · change b = j at x
   have idx : locate (classes m) (6+c) < (classes m).length :=
     bK hm (by omega)
   rw [eb,x] at idx
   omega
 · change a = j at x
   have idx : locate (classes m) r < (classes m).length :=
     bK hm (by omega)
   rw [ea,x] at idx
   omega
theorem bT {m : Matching} (hm : m ∈ matchings) {label i j}
 (on : (neighborhoods (q5 m label) i).testBit j = true) :
   i < (classes m).length /\ j < (classes m).length := by
 have hi : i < (classes m).length := by
   by_contra! h
   unfold neighborhoods at on
   have o := List.getD_eq_default (q5 m label) 0 (n := i)
     (by simpa [bE] using h)
   rw [o,Nat.zero_testBit] at on
   contradiction
 refine ⟨hi,?_⟩
 by_contra! hj
 rw [aN hm hi hj] at on
 contradiction
section EndMatching
variable {α : Type}
noncomputable def zZ (left : Fin 6 -> α) (right : Fin 6 -> α) (r : Fin 6) : Option (Fin 6) := by
 classical
 exact if h : ∃ c,left r = right c then some (Classical.choose h) else none
private noncomputable def entryFromEnds (left : Fin 6 -> α) (right : Fin 6 -> α) (r : Fin 6) : Option (Nat × Nat) :=
 (zZ left right r).map fun c => (r.val,c.val)
noncomputable def wD (left : Fin 6 -> α) (right : Fin 6 -> α) : Matching :=
 (List.finRange 6).filterMap (entryFromEnds left right)
theorem mate_sound {left : Fin 6 -> α} {right : Fin 6 -> α} {r c}
   (h : zZ left right r = some c) : left r = right c := by
 unfold zZ at h
 split_ifs at h with has
 · have eq := Option.some.inj h
   rw [←eq]
   exact Classical.choose_spec has
theorem mate_complete {left : Fin 6 -> α} {right : Fin 6 -> α} {r c}
 (inj : Function.Injective right) (eq : left r = right c) :
   zZ left right r = some c := by
 have has : ∃ c',left r = right c' := ⟨c,eq⟩
 unfold zZ
 rw [dite_eq_left has]
 exact congrArg some (inj ((Classical.choose_spec has).symm.trans eq))
theorem bU {left : Fin 6 -> α} {right : Fin 6 -> α} {r p}
 (h : entryFromEnds left right r = some p) :
   ∃ c : Fin 6,p = (r.val,c.val) /\ left r = right c := by
 cases eq : zZ left right r with
 | none => simp [entryFromEnds,eq] at h
 | some c =>
   have pe : (r.val,c.val) = p := by simpa [entryFromEnds,eq] using h
   exact ⟨c,pe.symm,mate_sound eq⟩
theorem g3 {left : Fin 6 -> α} {right : Fin 6 -> α} (inj : Function.Injective right)
   (r : Fin 6) (c : Fin 6) : (r.val,c.val) ∈ wD left right ↔ left r = right c := by
 constructor
 · intro h
   obtain ⟨r',_,hr⟩ := List.mem_filterMap.mp h
   obtain ⟨c',indices,eq⟩ := bU hr
   have rr : r = r' := Fin.ext (congrArg Prod.fst indices)
   have cc : c = c' := Fin.ext (congrArg Prod.snd indices)
   simpa [rr,cc] using eq
 · intro h
   apply List.mem_filterMap.mpr
   refine ⟨r,by simp,?_⟩
   simp [entryFromEnds,mate_complete inj h]
theorem matching_ready {left : Fin 6 -> α} {right : Fin 6 -> α}
 (rowInj : Function.Injective left)
 (zero : ∀ r c,left r = right c -> v8 r.val c.val = false)
 (cross : ∀ r r' c c',left r = right c -> left r' = right c' →
 v8 r.val c'.val = v8 r'.val c.val) :
   ready 0 6 [] (wD left right) := by
 refine ⟨?_,?_,by simp⟩
 · intro p hp
   obtain ⟨r,_,ok⟩ := List.mem_filterMap.mp hp
   obtain ⟨c,rfl,eq⟩ := bU ok
   exact ⟨Nat.zero_le _,by simp,c.isLt,zero _ _ eq⟩
 · unfold wD
   refine List.Pairwise.filterMap _ ?_ (List.pairwise_lt_finRange 6)
   intro r r' strict p hp p' hp'
   obtain ⟨c,rfl,eq⟩ := bU hp
   obtain ⟨c',rfl,eq'⟩ := bU hp'
   refine ⟨strict,?_,cross _ _ _ _ eq eq'⟩
   intro same
   have hh : c' = c := Fin.ext same
   have rr := rowInj (eq.trans ((congrArg right hh.symm).trans eq'.symm))
   exact (ne_of_lt strict) rr
variable {N : Nat} {D : OrderedCircuit N} (S : D.Sparse)
variable {left : Fin 6 -> Fin N} {right : Fin 6 -> Fin N}
variable (leftInput : ∀ r,left r ∈ D.input) (rightInput : ∀ c,right c ∈ D.input)
variable (agreesPairs : ∀ r c,S.Adj (left r) (right c) ↔ v8 r.val c.val = true)
theorem rows_distinct :
  ∀ r r' : Fin 6,r ≠ r' -> ∃ c : Fin 6,v8 r.val c.val ≠ v8 r'.val c.val := by
 decide +kernel
theorem cols_distinct :
  ∀ c c' : Fin 6,c ≠ c' -> ∃ r : Fin 6,v8 r.val c.val ≠ v8 r.val c'.val := by
 decide +kernel
include leftInput agreesPairs in
theorem bI : Function.Injective (D.endWire ∘ left) := by
 intro r r' same
 by_contra ne
 obtain ⟨c,bad⟩ := rows_distinct r r' ne
 apply bad
 apply Bool.eq_iff_iff.mpr
 rw [<- agreesPairs r c,← agreesPairs r' c]
 exact S.same_end_twins (leftInput r) (leftInput r') same (right c)
include rightInput agreesPairs in
theorem bJ : Function.Injective (D.endWire ∘ right) := by
 intro c c' same
 by_contra ne
 obtain ⟨r,bad⟩ := cols_distinct c c' ne
 apply bad
 apply Bool.eq_iff_iff.mpr
 rw [<- agreesPairs r c,← agreesPairs r c']
 have eq := S.same_end_twins (rightInput c) (rightInput c') same (left r)
 exact ⟨fun h => S.adj_symm (eq.mp (S.adj_symm h)),
  fun h => S.adj_symm (eq.mpr (S.adj_symm h))⟩
include leftInput rightInput agreesPairs in
theorem end_match_zero (r : Fin 6) (c : Fin 6) (eq : D.endWire (left r) = D.endWire (right c)) :
  v8 r.val c.val = false := by
 apply Bool.eq_false_iff.mpr
 intro yes
 exact S.pos_distinct_ends (leftInput r) (rightInput c) ((agreesPairs r c).mpr yes) eq
include leftInput rightInput agreesPairs in
theorem end_match_cross (r r' : Fin 6) (c c' : Fin 6)
 (eq : D.endWire (left r) = D.endWire (right c))
 (eq' : D.endWire (left r') = D.endWire (right c')) :
  v8 r.val c'.val = v8 r'.val c.val := by
 apply Bool.eq_iff_iff.mpr
 rw [<- agreesPairs r c',← agreesPairs r' c]
 have a := S.same_end_twins (leftInput r) (rightInput c) eq (right c')
 have b := S.same_end_twins (leftInput r') (rightInput c') eq' (right c)
 exact ⟨fun h => b.mpr (S.adj_symm (a.mp h)),
  fun h => a.mpr (S.adj_symm (b.mp h))⟩
include leftInput rightInput agreesPairs in
theorem ends_ready : ready 0 6 [] (wD (D.endWire ∘ left) (D.endWire ∘ right)) :=
 matching_ready (bI S leftInput agreesPairs)
  (end_match_zero S leftInput rightInput agreesPairs)
  (end_match_cross S leftInput rightInput agreesPairs)
include rightInput agreesPairs in
theorem end_matching_mem (r : Fin 6) (c : Fin 6) :
 (r.val,c.val) ∈ wD (D.endWire ∘ left) (D.endWire ∘ right) ↔
 D.endWire (left r) = D.endWire (right c) :=
 g3 (bJ S rightInput agreesPairs) r c
end EndMatching
structure Realization {N : Nat} {D : OrderedCircuit N} (S : D.Sparse) where
 wire : Fin 12 -> Fin N
 wire_input : ∀ v,wire v ∈ D.input
 table_agreement : ∀ (r : Fin 6) (c : Fin 6),
   S.Adj (wire (Fin.castAdd 6 r)) (wire (Fin.natAdd 6 c)) ↔ v8 r.val c.val = true
namespace Realization
variable {N : Nat} {D : OrderedCircuit N} {S : D.Sparse} (K : Realization S)
abbrev row (r : Fin 6) : Fin N := K.wire (Fin.castAdd 6 r)
abbrev col (c : Fin 6) : Fin N := K.wire (Fin.natAdd 6 c)
noncomputable def matching : Matching :=
 wD (D.endWire ∘ K.row) (D.endWire ∘ K.col)
theorem matching_ready : ready 0 6 [] K.matching :=
 ends_ready S (fun _ => K.wire_input _) (fun _ => K.wire_input _) K.table_agreement
theorem matching_mem (r : Fin 6) (c : Fin 6) :
 (r.val,c.val) ∈ K.matching ↔ D.endWire (K.row r) = D.endWire (K.col c) :=
 end_matching_mem S (fun _ => K.wire_input _) K.table_agreement r c
theorem endpoints_rows_injective : Function.Injective (D.endWire ∘ K.row) :=
 bI S (fun _ => K.wire_input _) K.table_agreement
theorem endpoints_cols_injective : Function.Injective (D.endWire ∘ K.col) :=
 bJ S (fun _ => K.wire_input _) K.table_agreement
theorem matching_listed : K.matching ∈ matchings := allMatchings K.matching_ready
theorem cP (v : Fin 12) (hv : v.val < 6) :
 v = Fin.castAdd 6 (⟨v.val,hv⟩ : Fin 6) := Fin.ext rfl
theorem cX (v : Fin 12) (hv : ¬ v.val < 6) :
  v = Fin.natAdd 6 (⟨v.val-6,by have := v.isLt;omega⟩ : Fin 6) := by
 apply Fin.ext
 simp
 omega
theorem endpoints_same_raw_iff (v w : Fin 12) :
 D.endWire (K.wire v) = D.endWire (K.wire w) ↔
 v = w \/ ∃ p ∈ K.matching,
       (v.val = p.1 /\ w.val = 6+p.2) \/ (w.val = p.1 /\ v.val = 6+p.2) := by
 constructor
 · intro eq
   by_cases vR : v.val < 6 <;> by_cases wR : w.val < 6
   · left
     rw [cP v vR,cP w wR] at eq
     apply Fin.ext
     exact congrArg (fun q : Fin 6 => q.val) (K.endpoints_rows_injective eq)
   · right
     rw [cP v vR,cX w wR] at eq
     have hw := w.isLt
     have yes := (K.matching_mem ⟨v.val,vR⟩ ⟨w.val-6,by omega⟩).mpr eq
     exact ⟨(v.val,w.val-6),yes,Or.inl ⟨rfl,by omega⟩⟩
   · right
     rw [cX v vR,cP w wR] at eq
     have hv := v.isLt
     have yes := (K.matching_mem ⟨w.val,wR⟩ ⟨v.val-6,by omega⟩).mpr eq.symm
     exact ⟨(w.val,v.val-6),yes,Or.inr ⟨rfl,by omega⟩⟩
   · left
     rw [cX v vR,cX w wR] at eq
     have h : v.val - 6 = w.val - 6 := congrArg Fin.val (K.endpoints_cols_injective eq)
     exact Fin.ext (by omega)
 · rintro (rfl | ⟨p,hp,hpair⟩)
   · rfl
   · obtain ⟨_,pr,pc,_⟩ := K.matching_ready.1 p hp
     let r : Fin 6 := ⟨p.1,by simpa using pr⟩
     let c : Fin 6 := ⟨p.2,pc⟩
     have same := (K.matching_mem r c).mp hp
     rcases hpair with ⟨rv,wv⟩ | ⟨wv,rv⟩
     · have eq1 : v = Fin.castAdd 6 r := Fin.ext rv
       have eq2 : w = Fin.natAdd 6 c := Fin.ext (by simpa [c,Nat.add_comm] using wv)
       simpa only [eq1,eq2] using same
     · have eq1 : w = Fin.castAdd 6 r := Fin.ext wv
       have eq2 : v = Fin.natAdd 6 c := Fin.ext (by simpa [c,Nat.add_comm] using rv)
       simpa only [eq1,eq2] using same.symm
theorem endpoints_class_eq (v w : Fin 12) :
 D.endWire (K.wire v) = D.endWire (K.wire w) ↔
  locate (classes K.matching) v.val = locate (classes K.matching) w.val := by
 rw [K.endpoints_same_raw_iff,class_index_eq K.matching_listed v.isLt w.isLt]
 simp only [Fin.ext_iff]
abbrev Class := Fin (classes K.matching).length
noncomputable def classIndex (v : Fin 12) : K.Class :=
 ⟨locate (classes K.matching) v.val,bK K.matching_listed v.isLt⟩
noncomputable def classRaw (q : K.Class) : Fin 12 :=
 ⟨w6 K.matching q.val,
  (yU K.matching_listed q.isLt).1⟩
theorem classIndex_raw (q : K.Class) : K.classIndex (K.classRaw q) = q :=
 Fin.ext (yU K.matching_listed q.isLt).2
theorem classRaw_end (v : Fin 12) :
  D.endWire (K.wire (K.classRaw (K.classIndex v))) = D.endWire (K.wire v) := by
 apply (K.endpoints_class_eq _ _).mpr
 exact congrArg Fin.val (K.classIndex_raw (K.classIndex v))
noncomputable def numbered : Numbered S (classes K.matching).length where
 classWire q := K.wire (K.classRaw q)
 classWire_raw q := K.wire_input (K.classRaw q)
 classWire_end_injective := by
   intro p q eq
   have same := (K.endpoints_class_eq _ _).mp eq
   have idx : K.classIndex (K.classRaw p) = K.classIndex (K.classRaw q) := Fin.ext same
   rwa [K.classIndex_raw,K.classIndex_raw] at idx
theorem class_adj_on_original (v w : Fin 12) :
 K.numbered.classAdj (K.classIndex v) (K.classIndex w) ↔
   S.Adj (K.wire v) (K.wire w) := by
 have first := S.same_end_twins (K.numbered.classWire_raw _) (K.wire_input v) (K.classRaw_end v)
  (K.numbered.classWire (K.classIndex w))
 have second := S.same_end_twins (K.numbered.classWire_raw _) (K.wire_input w) (K.classRaw_end w)
  (K.wire v)
 exact first.trans ⟨fun h => S.adj_symm (second.mp (S.adj_symm h)),
  fun h => S.adj_symm (second.mpr (S.adj_symm h))⟩
theorem graph_sample_bit (r : Fin 6) (c : Fin 6) :
 (neighborhoods K.numbered.actualGraph (K.classIndex (Fin.castAdd 6 r)).val).testBit
  (K.classIndex (Fin.natAdd 6 c)).val = v8 r.val c.val := by
 apply Bool.eq_iff_iff.mpr
 rw [K.numbered.graph_bit]
 exact (K.class_adj_on_original _ _).trans (K.table_agreement r c)
theorem forced_arc_correct {label : Bool} {v w : K.Class}
 (h : (neighborhoods (q5 K.matching label) v.val).testBit w.val = true) :
   (neighborhoods K.numbered.actualGraph v.val).testBit w.val = label := by
 obtain ⟨e,he,side⟩ := (arcs_testBit (bF K.matching label) v.isLt).mp h
 rcases e with ⟨a,b⟩
 obtain ⟨r,hr,c,hc,entry,ea,eb⟩ := forcedArcs_mem.mp he
 let rr : Fin 6 := ⟨r,hr⟩
 let cc : Fin 6 := ⟨c,hc⟩
 have aidx : (K.classIndex (Fin.castAdd 6 rr)).val = a := ea
 have bidx : (K.classIndex (Fin.natAdd 6 cc)).val = b := eb
 have direct := K.graph_sample_bit rr cc
 rw [aidx,bidx] at direct
 have ev : (neighborhoods K.numbered.actualGraph a).testBit b = label := direct.trans entry
 rcases side with ⟨x,y⟩ | ⟨x,y⟩
 · change a = v.val at x
   change b = w.val at y
   rwa [x,y] at ev
 · change b = v.val at x
   change a = w.val at y
   rw [x,y] at ev
   apply Bool.eq_iff_iff.mpr
   rw [<- ev,K.numbered.graph_bit,K.numbered.graph_bit]
   exact K.numbered.class_adj_symm _ _
theorem forced_passing {cap : Nat} (bound : S.excess <= cap) :
   K.numbered.unbranchMask ∈ passingFast (q5 K.matching true) (q5 K.matching false) cap := by
 have width := bE K.matching true
 have htrue : ∀ a b,arc (q5 K.matching true) a b = true →
     arc K.numbered.actualGraph a b = true := by
   intro a b h
   obtain ⟨ha,hb⟩ := bT K.matching_listed h
   exact K.forced_arc_correct (v := ⟨a,ha⟩) (w := ⟨b,hb⟩) h
 have hfalse : ∀ a b,arc (q5 K.matching false) a b = true →
     arc (vS K.numbered.actualGraph) a b = true := by
   intro a b h
   obtain ⟨ha,hb⟩ := bT K.matching_listed h
   let v : K.Class := ⟨a,ha⟩
   let w : K.Class := ⟨b,hb⟩
   apply (K.numbered.complement_graph_bit v w).mpr
   intro adj
   have no := K.forced_arc_correct (v := v) (w := w) h
   have yes := (K.numbered.graph_bit v w).mpr adj
   rw [no] at yes
   contradiction
 have payment := pays_relax (width.trans K.numbered.graph_length.symm) htrue hfalse
   (K.numbered.actual_pays bound)
 apply K.numbered.passing_of_arcs width _ _ _ bound payment
 · intro v j hj
   rw [width] at hj
   exact aN K.matching_listed v.isLt hj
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
 decide (q5 row.matching true = row.positive ∧
  q5 row.matching false = row.negative ∧
  conflictMasks row.positive row.negative = row.conflict ∧
  (grow row.positive row.conflict row.positive.length 0 6 0).filter
   (fun u => pays row.positive row.negative u 6) = row.masks)
def ProducerRow18.cases (row : ProducerRow18) : List (Matching × Nat) :=
 row.masks.map fun u => (row.matching,u)
theorem ProducerRow18.mask_mem {N : Nat} {D : OrderedCircuit N} {S : D.Sparse}
 (K : Realization S) (cap : S.excess <= 6) {row : ProducerRow18}
 (same : row.matching = K.matching) (bV : row.check = true) :
   K.numbered.unbranchMask ∈ row.masks := by
 obtain ⟨positive,negative,incompat,payment⟩ :=
   of_decide_eq_true (show decide _ = true from bV)
 rw [same] at positive negative
 have hit := K.forced_passing cap
 unfold passingFast at hit
 rwa [positive,negative,incompat,payment] at hit
def producerMaskMenu : List (Matching × List Nat) := [
 ([(3,5),(4,2)],[992,960]),
 ([(2,1),(3,5),(4,2)],[41,289,306,354,184,56,152,232,104,168,200,432,304,400,480,352,416,448]),
 ([(1,3),(2,1),(4,0)],[41,42,60,44,56,432,176,480,224]),
 ([(1,3),(2,1),(4,2)],[41,417,161,42,162,120,56,104,496,240,432,176,464,480,224]),
 ([(1,3),(2,1),(3,0)],[41,42,60,44,420,164,56,480,224]),
 ([(1,4),(3,5),(4,2)],[35,49,289,488,232,360,104,456,328,480,224,448]),
 ([(1,5)],[738]),
 ([(1,5),(4,0)],[992]),
 ([(1,5),(4,2)],[992,960]),
 ([(1,5),(3,4),(4,2)],[35,98,488,360,480]),
 ([(1,5),(2,1),(4,0)],[305,42,60,44,56,168,304,480,352,448]),
 ([(1,5),(2,1),(4,2)],[305,417,42,290,120,56,88,232,104,168,200,368,304,336,480,352,416,448]),
 ([(0,0),(1,5)],[992]),
 ([(0,1),(3,4),(4,2)],[49,225,97,193,58,354,98,56,424,168,480,448]),
 ([(0,1),(3,4),(4,2),(5,0)],[9,33,138,50,208]),
 ([(0,1),(3,5),(4,2)],[49,225,97,161,193,354,312,56,424,168,304,480,352,416,448]),
 ([(0,1),(3,5),(4,2),(5,0)],[9,33,65,138,136,176,208,160,192]),
 ([(0,1),(1,4),(4,2)],[41,225,97,161,193,58,42,418,162,368,112,480,448]),
 ([(0,1),(1,4),(3,5)],[353,97,321,42,290]),
 ([(0,1),(1,4),(3,5),(4,2)],[49,17,225,97,161,33,193,65,129,38,50,18,162,34,130,100,36,68,104,40,48,224,96,160,192]),
 ([(0,1),(1,5),(4,2)],[41,225,97,161,193,418,312,296,368,112,480,352,416,448]),
 ([(0,1),(1,5),(3,4)],[353,100]),
 ([(0,1),(1,5),(3,4),(4,2)],[49,225,97,161,33,193,129,38,162,34,130,52,100,36,68,104,40,48,224,96,160,192]),
 ([(0,3),(3,4),(4,2)],[41,225,193,58,298,354,98,56,296,176,480,224,416,448]),
 ([(0,3),(3,5)],[225,992,736]),
 ([(0,3),(3,5),(5,4)],[193,452,196]),
 ([(0,3),(3,5),(4,2)],[41,225,97,161,193,298,354,98,312,56,296,432,176,480,224,352,416,448]),
 ([(0,3),(2,4),(4,2)],[41,225,193,58,42,162,312,296,368,112,480,224,416,448])]
def producerMasks (matching : Matching) : List Nat :=
 (producerMaskMenu.lookup matching).getD []
def wZ (matching : Matching) : ProducerRow18 :=
 let positive := q5 matching true
 let negative := q5 matching false
 ⟨matching,positive,negative,conflictMasks positive negative,producerMasks matching⟩
def rows18 : List ProducerRow18 := matchings.map wZ
theorem roster18 : matchings = rows18.map ProducerRow18.matching := by
 simp [rows18,List.map_map,Function.comp_def,wZ]
def qQ (matching : Matching) : Bool :=
 decide (passingFast (q5 matching true) (q5 matching false) 6 =
  producerMasks matching)
def q7 (start : Nat) : List Matching :=
 (matchings.drop start).take 15
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem e9 :
   (q7 0).all qQ = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem dP :
   (q7 15).all qQ = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem dO :
   (q7 30).all qQ = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem dN :
   (q7 45).all qQ = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem dM :
   (q7 60).all qQ = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem dL :
   (q7 75).all qQ = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem dK :
   (q7 90).all qQ = true := by decide +kernel
theorem cQ : matchings =
 q7 0 ++
 q7 15 ++
 q7 30 ++
 q7 45 ++
 q7 60 ++
 q7 75 ++
     q7 90 := by
 have hlen : matchings.length <= 105 := by decide +kernel
 have hdrop : matchings.drop 105 = [] := List.drop_eq_nil_iff.mpr hlen
 have s : ∀ (k : Nat),(matchings.drop k).take 15 ++ matchings.drop (k + 15) = matchings.drop k := fun k => by
   have hd : (matchings.drop k).drop 15 = matchings.drop (k + 15) := by simp [List.drop_drop]
   rw [<- hd,List.take_append_drop]
 have h90 : (matchings.drop 90).take 15 = matchings.drop 90 := by
   have h := s 90;rw [hdrop,List.append_nil] at h;exact h
 have s75 : (matchings.drop 75).take 15 ++ matchings.drop 90 = matchings.drop 75 := s 75
 have s60 : (matchings.drop 60).take 15 ++ matchings.drop 75 = matchings.drop 60 := s 60
 have s45 : (matchings.drop 45).take 15 ++ matchings.drop 60 = matchings.drop 45 := s 45
 have s30 : (matchings.drop 30).take 15 ++ matchings.drop 45 = matchings.drop 30 := s 30
 have s15 : (matchings.drop 15).take 15 ++ matchings.drop 30 = matchings.drop 15 := s 15
 unfold q7;symm
 simp only [List.append_assoc,h90,s75,s60,s45,s30,s15,List.drop_zero,List.take_append_drop]
theorem cR : matchings.all qQ = true := by
 rw [cQ]
 simp only [List.all_append,Bool.and_self,e9,dP,dO,dN,dM,dL,dK]
theorem rows_checked18 : rows18.all ProducerRow18.check = true := by
 rw [rows18,List.all_map]
 apply List.all_eq_true.mpr
 intro matching member
 have result := List.all_eq_true.mp cR matching member
 simp only [qQ,decide_eq_true_eq] at result
 simpa [wZ,ProducerRow18.check,passingFast] using result
def producerCases18 : List (Matching × Nat) := rows18.flatMap ProducerRow18.cases
theorem f2 {N : Nat} {D : OrderedCircuit N} {S : D.Sparse}
 (K : Realization S) (cap : S.excess <= 6) :
   (K.matching,K.numbered.unbranchMask) ∈ producerCases18 := by
 have listed := K.matching_listed
 rw [roster18] at listed
 obtain ⟨row,member,same⟩ := List.mem_map.mp listed
 have mask := row.mask_mem K cap same (List.all_eq_true.mp rows_checked18 row member)
 apply List.mem_flatMap.mpr
 refine ⟨row,member,List.mem_map.mpr ?_⟩
 exact ⟨_,mask,by rw [same]⟩
end Target
namespace Group4.Fanout.NoDeadWire
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover PEqualNP.Represents
open OrderedBridge Finset
theorem d6 {N : ℕ} (D : OrderedCircuit N) {v : Fin N}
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
theorem zY {C : Circuit} {hm : Monotone2 C} {hs : qA 12 C}
   (w : yX 12 C) (small : w.val < 12) : w ∈ (w2 12 C hm hs).input := by
 change w ∈ Finset.univ.filter (fun t : yX 12 C => t.val < 12)
 simp [small]
theorem bX {C : Circuit} {hm : Monotone2 C} {hs : qA 12 C}
 {w t : yX 12 C} (h : w ∈ (w2 12 C hm hs).parents t) :
   w.val ∈ (gateAt C (t.val - 12)).inputs := by
 change w ∈ (if t.val < 12 then ∅
   else Finset.univ.filter (fun v : yX 12 C => v.val ∈ (gateAt C (t.val - 12)).inputs)) at h
 split at h
 · simp at h
 · simpa using h
theorem producer_every_input {A : Fin 6 -> Fin 6 -> Bool} {C : Circuit}
 (hm : Monotone2 C) (hs : qA 12 C)
 (ho : C.output < 12 + C.size)
 (rep : Represents A C)
 (rowOff : ∀ r,∃ c,A r c = false) (colOff : ∀ c,∃ r,A r c = false)
 (rowOn : ∀ r,∃ c,A r c = true) (colOn : ∀ c,∃ r,A r c = true)
 (w : ℕ) (small : w < 12) (wo : w ≠ C.output) :
   ∃ j < C.gates.length,w ∈ (gateAt C j).inputs := by
 let D := w2 12 C hm hs
 let v : yX 12 C := ⟨w,by omega⟩
 let o : yX 12 C := ⟨C.output,ho⟩
 have ne : o ≠ v := fun e => wo (congrArg Fin.val e).symm
 have one := zK hm hs ho rep rowOff colOff
 by_contra! hn
 have no : ∀ t,v ∉ D.parents t := by
   intro t hit
   have ht : ¬ t.val < 12 := by
     intro h
     rw [D.inputParents _ (zY t h)] at hit
     simp at hit
   have hit' := bX (hm := hm) (hs := hs) hit
   have lim := t.isLt
   change t.val < 12 + C.gates.length at lim
   exact hn _ (by omega) hit'
 have compare (a b : yX 12 C) (h1 : v = a) :
     D.value {a,b} o = D.value {b} o := by
   apply d6 D no _ o ne
   intro u hu
   have ux : u ≠ a := fun eq => hu (eq.trans h1.symm)
   simp [ux]
 by_cases r : w < 6
 · let i : Fin 6 := ⟨w,r⟩
   obtain ⟨j,yes⟩ := rowOn i
   have val := yJ hm hs ho i j
   rw [rep,yes] at val
   have sing := one (wL C j) (zY _ (by simp [wL,y4];omega))
   have same := compare (y8 C i) (wL C j) (Fin.ext rfl)
   exact Bool.false_ne_true ((sing.symm.trans same.symm).trans val)
 · let j : Fin 6 := ⟨w-6,by omega⟩
   obtain ⟨i,yes⟩ := colOn j
   have val := yJ hm hs ho i j
   rw [rep,yes] at val
   have sing := one (y8 C i) (zY _ (by simp [y8,y4];omega))
   have e : v = wL C j := Fin.ext (by simp [v,wL,y4,j];omega)
   have same := compare (wL C j) (y8 C i) e
   have perm : ({wL C j,y8 C i} : Finset (yX 12 C)) =
       {y8 C i,wL C j} := by rw [Finset.pair_comm]
   rw [perm] at same
   exact Bool.false_ne_true ((sing.symm.trans same.symm).trans val)
end Group4.Fanout.NoDeadWire
namespace Target
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents
open PEqualNP.MetaComplexity.NestedCover
open Group4.Fanout OrderedBridge Finset
abbrev w5 (i j : Fin 6) : Bool := Nat.testBit 9566867956 (6 * i.val + j.val)
private theorem raw_iff {C : Circuit} {mono : Monotone2 C} {binary : qA 12 C}
   {w : yX 12 C} : w ∈ (w2 12 C mono binary).input ↔ w.val < 12 := by
 change w ∈ univ.filter (fun x : yX 12 C => x.val < 12) ↔ _
 simp
theorem lifted_input {C : Circuit} {mono : Monotone2 C} {binary : qA 12 C}
 (v : Fin 12) : y4 C v ∈ (w2 12 C mono binary).input :=
 raw_iff.mpr v.isLt
theorem fX {C : Circuit} {mono : Monotone2 C} {binary : qA 12 C} :
   (w2 12 C mono binary).input.card = 12 := by
 have e : (w2 12 C mono binary).input = (univ : Finset (Fin 12)).image (y4 C) := by
   ext w
   rw [raw_iff,mem_image]
   simp only [mem_univ,true_and]
   exact ⟨fun h => ⟨⟨w.val,h⟩,Fin.ext rfl⟩,fun ⟨v,eq⟩ => eq ▸ v.isLt⟩
 rw [e,card_image_of_injective]
 · simp
 · exact fun _ _ eq => Fin.ext (congrArg (fun w : yX 12 C => w.val) eq)
def eF : BitVec 36 := 9566867956
def roots : List (BitVec 36) :=
 [63,4032,258048,16515072,1056964608,67645734912,
  1090785345,2181570690,4363141380,8726282760,17452565520,34905131040]
def fP (p : Fin 36) (i : Fin 12) : Bool :=
 decide (i.val = p.val / 6 \/ i.val = 6 + p.val % 6)
def sample (r c : Fin 6) : Fin 36 :=
 ⟨6*r.val+c.val,by omega⟩
theorem reprBit : ∀ (r c : Fin 6),
   Group4.Sized.readBit (sample r c).val eF = w5 r c := by decide +kernel
theorem filters_at : ∀ (r c : Fin 6),List.ofFn (fP (sample r c)) = oneEach r c := by
 decide +kernel
theorem rootsRead : ∀ p : Fin 36,
   roots.map (Group4.Sized.readBit p.val) = List.ofFn (fP p) := by decide +kernel
theorem sampleHits (p : Fin 36) : ∃ (r c : Fin 6),sample r c = p := by
 let r : Fin 6 := ⟨p.val / 6,by omega⟩
 let c : Fin 6 := ⟨p.val % 6,by omega⟩
 refine ⟨r,c,Fin.ext ?_⟩
 change 6*(p.val/6)+p.val % 6 = p.val
 omega
theorem exactSamples {C : Circuit} :
   Group4.Sized.represents fP eF C ↔ Represents w5 C := by
 constructor
 · intro good r c
   have value := good (sample r c)
   rwa [filters_at,reprBit] at value
 · intro good p
   obtain ⟨r,c,rfl⟩ := sampleHits p
   rw [filters_at,reprBit]
   exact good r c
theorem normal {C : Circuit} (h : Monotone2 C) (correct : Represents w5 C) :
 ∃ D : Circuit,Monotone2 D /\ Represents w5 D /\ D.size ≤ C.size ∧
 qA 12 D /\ D.output + 1 = 12+D.size ∧
     ∀ E : Circuit,Monotone2 E -> Represents w5 E -> D.size ≤ E.size := by
 obtain ⟨D,legal,answer,budget,binary,last,best⟩ :=
   Group4.Sized.normalizeSamples fP roots (by decide +kernel) rootsRead eF
     (by decide +kernel) h (exactSamples.mpr correct)
 exact ⟨D,legal,exactSamples.mp answer,budget,binary,last,
   fun E hm hr => best E hm (exactSamples.mpr hr)⟩
set_option maxHeartbeats 800000 in
theorem physicalProducerLower18
 (reject : ∀ {N : Nat} {D : OrderedCircuit N} {S : D.Sparse}
 (K : Realization S),S.excess <= 6 →
 (K.matching,K.numbered.unbranchMask) ∈ producerCases18 -> False)
 (C : Circuit) (mono : Monotone2 C) (_reads : ReadsBack 12 C)
   (rep : Represents w5 C) : 18 <= C.size := by
 by_contra! small
 obtain ⟨D,legal,answer,size,binary,last,minimal⟩ := normal mono rep
 have used : ∀ w < 12 + D.size,w ≠ D.output →
     ∃ j < D.gates.length,w ∈ (gateAt D j).inputs := by
   refine NoDeadWire.all_used_of_minimal legal binary last (P := Represents w5) ?_ ?_ ?_
   · exact NoDeadWire.producer_every_input legal binary (by omega) answer
       (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
   · intro E same r c
     exact (same _ (by simp [oneEach])).symm.trans (answer r c)
   · intro E hm _ _ hE
     exact minimal E hm hE
 let S := toSparse legal binary last used answer (by decide +kernel) (by decide +kernel)
 let K : Realization S := {
   wire := y4 D
   wire_input := fun v => lifted_input v
   table_agreement := by
     intro r c
     change (w2 12 D legal binary).value {y8 D r,wL D c}
       ⟨D.output,by omega⟩ = true ↔ v8 r.val c.val = true
     rw [yJ legal binary,answer r c]
     rfl
 }
 have count := S.excess_count (by omega : 0 < 12 + D.size)
 rw [fX] at count
 have cap : S.excess <= 6 := by omega
 exact reject K cap (f2 K cap)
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
 rw [w7 ha hb neq,mem_insert,mem_singleton] at hw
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
   apply Bool.eq_false_iff.mpr
   intro yes
   exact (S.support_not_adj hu hv yes) edge
 exact ⟨z,ne,S.side_of_parents exit.2 hz (D.exit_parent exit) ne
   (S.exit_guard hu hv edge exit hz ne) zero⟩
theorem pin_own_side_dominates {u v g : Fin N} (hu : u ∈ D.input)
 (h : S.OnSide g v (D.endWire u)) :
 ∀ w,S.Adj u w -> S.Adj v w := S.support_dominates hu h.2.2.1
theorem onSide_boundary {g v a : Fin N} (side : S.OnSide g v a) :
   g ∈ qO D.parents (S.active v) := by
 rcases side with ⟨op,ha,active,other⟩
 have gi : g ∉ D.input := by
   intro gi
   simp [D.inputParents _ gi] at ha
 have ne : ∃ b ∈ D.parents g,b ≠ a := by
   have card := D.parentsCard _ gi
   obtain ⟨b,hb⟩ := card_pos.mp (show 0 < ((D.parents g).erase a).card by
     rw [card_erase_of_mem ha,card]
     decide)
   exact ⟨b,mem_of_mem_erase hb,ne_of_mem_erase hb⟩
 obtain ⟨b,hb,bne⟩ := ne
 have off : g ∉ S.active v := by
   intro live
   have yes := S.active_eq.mp live
   rw [D.gateValue _ _ gi,ite_eq_right (by simp [op]),decide_eq_true_eq] at yes
   exact Bool.false_ne_true ((other b hb bne).symm.trans (yes b hb))
 simp only [qO,mem_filter,mem_univ,true_and]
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
def aW (v : Nat) (c : Cut) : Cut :=
 if c.posA.testBit v then c else flip c
def touches (v : Nat) (c : Cut) : Bool := (c.posA ||| c.posB).testBit v
def merge (a b : Cut) : Option Cut :=
 let r : Cut := ⟨a.posA ||| b.posA,a.posB ||| b.posB,a.negA ||| b.negA,
   a.negB ||| b.negB,a.pinA ||| b.pinA,a.pinB ||| b.pinB⟩
 if (r.posA &&& r.posB) != 0 || (r.posA &&& r.negA) != 0 || (r.posB &&& r.negB) != 0 ||
     (a.pinA != 0 && b.pinA != 0) || (a.pinB != 0 && b.pinB != 0)
 then none else some r
def b7 {α : Type} : List α -> List (α × List α)
 | [] => []
 | h :: t => (h,t) :: (b7 t).map fun (x,rest) => (x,h :: rest)
def zA {α : Type} : List α -> List (α × α × List α)
 | [] => []
 | a :: rest =>
   (b7 rest).map (fun (b,yK) => (a,b,yK)) ++
   (zA rest).map (fun (b,c,yK) => (b,c,a :: yK))
def next (v : Nat) (cuts : List Cut) : List (List Cut) :=
 let used := cuts.filter (touches v)
 let other := cuts.filter (fun c => !touches v c)
 (zA used).filterMap fun (a,b,rest) =>
  (merge (aW v a) (aW v b)).map fun output => output :: (rest ++ other)
def cE (cap : List Nat) (cuts : List Cut) (v : Nat) : Nat :=
 ((cuts.filter (touches v)).length - cap.getD v 0)
theorem e7 {α : Type} (prior after : List α) (chosen : α) :
   (chosen,prior ++ after) ∈ b7 (prior ++ chosen :: after) := by
 induction prior with
 | nil => simp [b7]
 | cons a rest ih =>
   rw [List.cons_append,List.cons_append,b7]
   apply List.mem_cons_of_mem
   exact List.mem_map.mpr ⟨(chosen,rest ++ after),ih,rfl⟩
theorem aG {α : Type} (prior between after : List α) (a b : α) :
 (a,b,prior ++ between ++ after) ∈
     zA (prior ++ a :: (between ++ b :: after)) := by
 induction prior with
 | nil =>
   apply List.mem_append_left
   exact List.mem_map.mpr ⟨(b,between ++ after),e7 between after b,rfl⟩
 | cons x rest ih =>
   rw [List.cons_append,List.cons_append,List.cons_append,zA]
   apply List.mem_append_right
   exact List.mem_map.mpr ⟨(a,b,rest ++ between ++ after),ih,rfl⟩
end Group4.CutCheck
namespace Group4.CutCheck
def noLater (a b : Cut) : Bool :=
 if a.posA ≠ b.posA then decide (a.posA < b.posA)
 else if a.posB ≠ b.posB then decide (a.posB < b.posB)
 else if a.negA ≠ b.negA then decide (a.negA < b.negA)
 else decide (a.negB <= b.negB)
def insert (x : Cut) : List Cut -> List Cut
 | [] => [x]
 | y :: ys => if noLater x y then x :: y :: ys else y :: insert x ys
def vG (cuts : List Cut) : List Cut :=
 cuts.foldr (fun c rest => let d := flip c;insert (if noLater c d then c else d) rest) []
def f4 (step : List Cut -> List Nat -> Option (List Nat)) :
 List (List Cut) -> List Nat -> Option (List Nat)
 | [],history => some history
 | current :: rest,history => (step current history).bind (f4 step rest)
def check (cap : List Nat) : Nat -> List Cut -> List Nat -> Option (List Nat)
 | 0,_,_ => none
 | _+1,_,[] => none
 | fuel+1,board,v :: history =>
   if cE cap board v == 0 then none
   else f4 (check cap fuel) ((next v board).map vG) history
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
def fQ (c : Cut) : Prop := c.pinA = 0 /\ c.pinB = 0
def wI {cap : List Nat} (M : Model cap) (board : List Cut) : Prop :=
 ∀ c ∈ board,fQ c /\ ∃ code : Nat × Bool,Paints M c code.1 code.2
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
theorem cT {cap : List Nat} {M : Model cap} {g v : Nat} {o : Bool}
 {c : Cut} (h : Paints M c g o) (touch : touches v c = true) :
   ∃ color : Bool,Paints M (aW v c) g color /\ M.side g v color = true := by
 rw [touches,Nat.testBit_or,Bool.or_eq_true] at touch
 by_cases yes : c.posA.testBit v = true
 · exact ⟨o,by simpa [aW,yes] using h,h.left _ yes⟩
 · have other := touch.resolve_left yes
   exact ⟨!o,by simpa [aW,yes] using paintedFlip h,h.right _ other⟩
theorem bareAlign {c : Cut} (base : fQ c) (v : Nat) : fQ (aW v c) := by
 rcases base with ⟨a,b⟩
 by_cases has : c.posA.testBit v = true <;> simp [aW,has,fQ,flip,a,b]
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
   (pa : fQ a) (pb : fQ b) : ∃ r,merge a b = some r /\ fQ r /\ Paints M r g o := by
 let r : Cut := ⟨a.posA ||| b.posA,a.posB ||| b.posB,a.negA ||| b.negA,
   a.negB ||| b.negB,a.pinA ||| b.pinA,a.pinB ||| b.pinB⟩
 have all : Paints M r g o := by
   constructor
   · intro v h
     simp only [r,Nat.testBit_or,Bool.or_eq_true] at h
     exact h.elim (ha.left v) (hb.left v)
   · intro v h
     simp only [r,Nat.testBit_or,Bool.or_eq_true] at h
     exact h.elim (ha.right v) (hb.right v)
   · intro v h
     simp only [r,Nat.testBit_or,Bool.or_eq_true] at h
     exact h.elim (ha.forbidsLeft v) (hb.forbidsLeft v)
   · intro v h
     simp only [r,Nat.testBit_or,Bool.or_eq_true] at h
     exact h.elim (ha.forbidsRight v) (hb.forbidsRight v)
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
 · simp [r,fQ,pa.1,pa.2,pb.1,pb.2]
theorem insert_mem {x a : Cut} {board : List Cut}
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
theorem z6 {cap : List Nat} {M : Model cap} {board : List Cut}
   (h : wI M board) : wI M (vG board) := by
 induction board with
 | nil => intro x hx;cases hx
 | cons a list ih =>
   have tail : wI M list := fun c hc => h c (List.mem_cons_of_mem _ hc)
   intro c hc
   change c ∈ insert (if noLater a (flip a) then a else flip a) (vG list) at hc
   rcases insert_mem hc with new | old
   · obtain ⟨pins,s,actual⟩ := h a List.mem_cons_self
     rw [new]
     by_cases earlier : noLater a (flip a) = true
     · simpa [earlier] using h a List.mem_cons_self
     · simp only [earlier]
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
     obtain ⟨mid,post,form⟩ := List.append_of_mem inB
     exact ⟨[],mid,post,a,b,by simp [form],eq.symm⟩
   · have rest : ¬List.Nodup (old.map f) := by
       intro yes
       exact duplicated (List.nodup_cons.mpr ⟨ha,yes⟩)
     obtain ⟨pre,mid,post,b,c,form,eq⟩ := ih rest
     exact ⟨a::pre,mid,post,b,c,by simp [form],eq⟩
theorem stepCovers {cap : List Nat} (M : Model cap) {board : List Cut} {v : Nat}
 (possible : wI M board) (over : 0 < cE cap board v) :
   ∃ child ∈ next v board,wI M child := by
 classical
 let used := board.filter (touches v)
 let code (c : Cut) : Nat × Bool :=
   if h : c ∈ board then Classical.choose (possible c h).2 else (0,false)
 have paint (c : Cut) (hc : c ∈ board) : Paints M c (code c).1 (code c).2 := by
   have chosen := Classical.choose_spec (possible c hc).2
   simpa [code,hc] using chosen
 have isOn (c : Cut) (hc : c ∈ used) : ∃ o,M.side (code c).1 v o = true := by
   have test := List.mem_filter.mp hc
   obtain ⟨color,_,positive⟩ := cT (paint c test.1) test.2
   exact ⟨color,positive⟩
 let batch := used.map (fun c => (code c).1)
 have duplicate : ¬batch.Nodup := by
   intro no
   have less := M.capacity v batch no (by
     intro g hg
     obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hg
     exact isOn c hc)
   have hf : batch.length = used.length := by simp [batch]
   change 0 < used.length - cap.getD v 0 at over
   omega
 obtain ⟨pre,mid,post,a,b,shape,same⟩ := collision (fun c => (code c).1) used duplicate
 have ha : a ∈ used := by simp [shape]
 have hb : b ∈ used := by simp [shape]
 have aTest := List.mem_filter.mp ha
 have bTest := List.mem_filter.mp hb
 obtain ⟨oa,pa,ta⟩ := cT (paint a aTest.1) aTest.2
 obtain ⟨ob,pb,tb⟩ := cT (paint b bTest.1) bTest.2
 rw [<- same] at pb tb
 have color : oa = ob := by
   cases oa <;> cases ob
   · rfl
   · exact False.elim (noDouble M (o := false) ta tb)
   · exact False.elim (noDouble M (o := true) ta tb)
   · rfl
 rw [<- color] at pb
 obtain ⟨out,existsMerge,outZero,outPainted⟩ := paintedMerge pa pb
   (bareAlign (possible a aTest.1).1 v) (bareAlign (possible b bTest.1).1 v)
 let other := board.filter (fun c => !touches v c)
 let tail := pre ++ mid ++ post
 refine ⟨out :: (tail ++ other),?_,?_⟩
 · apply List.mem_filterMap.mpr
   refine ⟨(a,b,tail),?_,?_⟩
   · change (a,b,tail) ∈ zA used
     rw [shape]
     exact aG pre mid post a b
   · change ((merge (aW v a) (aW v b)).map (fun c => c :: (tail ++ other))) =
       some (out :: (tail ++ other))
     rw [existsMerge]
     rfl
 · intro c hc
   rcases List.mem_cons.mp hc with rfl | rest
   · exact ⟨outZero,⟨(code a).1,oa⟩,outPainted⟩
   · apply possible
     rcases List.mem_append.mp rest with before | elsewhere
     · have enters : c ∈ used := by
         change c ∈ (pre ++ mid) ++ post at before
         rw [shape]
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
def vI (n : Nat) (p : Nat -> Bool) : Nat :=
 v3 ((List.range n).filter p)
theorem rootMask_bit {n v : Nat} {p : Nat -> Bool} :
   (vI n p).testBit v = true ↔ v < n /\ p v = true := by
 simp [vI,w4]
def vJ (graph : Graph) (a b : Nat) : Bool :=
 (neighborhoods graph a).testBit b
def d0 (graph : Graph) (u : Nat) (a b : Nat) : Bool :=
 decide (a < b) && (!u.testBit a && (!u.testBit b && vJ graph a b))
def pairCut (a b : Nat) : Cut := ⟨1 <<< a,1 <<< b,0,0,0,0⟩
def a5 (zeros : Graph) (a b : Nat) : Bool :=
 (a == b) || vJ zeros a b
def pinBlocked (n : Nat) (graph zeros : Graph) (u a b : Nat) : Bool :=
 (u.testBit b && decide (b ≠ a)) ||
  (List.range n).any (fun z => vJ graph a z && a5 zeros b z)
def fZ (n : Nat) (graph : Graph) (u a : Nat) : Bool :=
 (List.range n).any fun b => u.testBit b && vJ graph a b
def pinCut (n : Nat) (graph zeros : Graph) (u a : Nat) : Cut :=
 ⟨1 <<< a,vI n (vJ graph a),vI n (pinBlocked n graph zeros u a),
  if fZ n graph u a then vI n (a5 zeros a) else 0,0,0⟩
def c9 (n : Nat) (graph zeros : Graph) (u : Nat) : List Cut :=
 ((List.range n).flatMap fun a =>
  (List.range n).filterMap fun b =>
   if d0 graph u a b then some (pairCut a b) else none) ++
  ((List.range n).filterMap fun a =>
   if u.testBit a then some (pinCut n graph zeros u a) else none)
theorem rootCuts_cases {n u : Nat} {graph zeros : Graph} {c : Cut}
 (member : c ∈ c9 n graph zeros u) :
 (∃ a b : Fin n,d0 graph u a.val b.val = true /\ c = pairCut a.val b.val) ∨
     (∃ a : Fin n,u.testBit a.val = true /\ c = pinCut n graph zeros u a.val) := by
 rcases List.mem_append.mp member with edge | pin
 · obtain ⟨a,ha,hit⟩ := List.mem_flatMap.mp edge
   obtain ⟨b,hb,found⟩ := List.mem_filterMap.mp hit
   have aLt : a < n := List.mem_range.mp ha
   have bLt : b < n := List.mem_range.mp hb
   by_cases h : d0 graph u a b = true
   · exact Or.inl ⟨⟨a,aLt⟩,⟨b,bLt⟩,h,by simpa [h,eq_comm] using found⟩
   · simp [h] at found
 · obtain ⟨a,ha,found⟩ := List.mem_filterMap.mp pin
   have aLt : a < n := List.mem_range.mp ha
   by_cases h : u.testBit a = true
   · exact Or.inr ⟨⟨a,aLt⟩,h,by simpa [h,eq_comm] using found⟩
   · simp [h] at found
def yA (n u : Nat) : Nat :=
 (List.range n).countP (fun w => !u.testBit w)
def wN (n : Nat) (graph zeros : Graph) (u v w : Nat) : Bool :=
 !u.testBit w && (List.range n).all (fun z => !vJ graph w z || !a5 zeros v z)
def rootCap (n maxExcess : Nat) (graph zeros : Graph) (u v : Nat) : Nat :=
 if u.testBit v then 1 else
  1 + (maxExcess - yA n u) + (List.range n).countP (wN n graph zeros u v)
def dF (n maxExcess : Nat) (graph zeros : Graph) (u : Nat) : List Nat :=
 (List.range n).map (rootCap n maxExcess graph zeros u)
theorem rootCaps_get {n v : Nat} (maxExcess : Nat) (graph zeros : Graph) (u : Nat) (h : v < n) :
   (dF n maxExcess graph zeros u).getD v 0 = rootCap n maxExcess graph zeros u v := by
 rw [List.getD_eq_getElem _ _ (by simpa [dF] using h)]
 simp [dF]
theorem cG (n : Nat) (p : Nat -> Bool) :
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
     have k : p j.val = true := (mem_filter.mp h).2
     simp [marks,j.isLt,k]
 have unique : marks.Nodup := (List.nodup_range (n := n)).filter _
 calc
   (List.range n).countP p = marks.length := by simp [marks,List.countP_eq_length_filter]
   _ = marks.toFinset.card := (List.toFinset_card_of_nodup unique).symm
   _ = (indices.image Fin.val).card := by rw [eq]
   _ = indices.card := card_image_of_injective _ Fin.val_injective
section Actual
variable {N n : Nat} {D : OrderedCircuit N} (S : D.Sparse)
noncomputable def qZ (D : OrderedCircuit N) (g p : Fin N) : Bool := by
 classical
 exact decide (∃ a ∈ D.parents g,a < p)
theorem z3 {g p q : Fin N} (hp : p ∈ D.parents g)
   (hq : q ∈ D.parents g) (ne : p ≠ q) : qZ D g q = !qZ D g p := by
 classical
 unfold qZ
 rw [w7 hp hq ne]
 by_cases less : p < q
 · have notLess : ¬ q < p := not_lt_of_ge (le_of_lt less)
   simp [less,notLess]
 · have reverse : q < p := lt_of_le_of_ne (le_of_not_gt less) ne.symm
   simp [less,reverse]
noncomputable def qX (rep : Fin n -> Fin N) (g v : Nat) (b : Bool) : Bool := by
 classical
 exact if hg : g < N then
  if hv : v < n then
   decide (∃ p,S.OnSide ⟨g,hg⟩ (rep ⟨v,hv⟩) p /\ qZ D ⟨g,hg⟩ p = b)
  else false
 else false
theorem qK (rep : Fin n -> Fin N) (g : Fin N) (v : Fin n) (b : Bool) :
 qX S rep g.val v.val b = true ↔
  ∃ p,S.OnSide g (rep v) p /\ qZ D g p = b := by
 simp [qX,g.isLt,v.isLt]
theorem wV (rep : Fin n -> Fin N) {g v : Nat} {b : Bool}
   (h : qX S rep g v b = true) : g < N /\ v < n := by
 by_cases gOk : g < N
 · by_cases vOk : v < n
   · exact ⟨gOk,vOk⟩
   · simp [qX,gOk,vOk] at h
 · simp [qX,gOk] at h
theorem aO (rep : Fin n -> Fin N) (g v : Nat)
  (h : qX S rep g v false = true) : qX S rep g v true = false := by
 obtain ⟨gOk,vOk⟩ := wV S rep h
 let g' : Fin N := ⟨g,gOk⟩
 let v' : Fin n := ⟨v,vOk⟩
 obtain ⟨a,sideA,colorA⟩ := (qK S rep g' v' false).mp h
 apply Bool.eq_false_iff.mpr
 intro both
 obtain ⟨b,sideB,colorB⟩ := (qK S rep g' v' true).mp both
 have e := S.side_unique sideA sideB
 rw [<- e,colorA] at colorB
 contradiction
theorem dB {v ex g p : Fin N} (vi : v ∈ D.input)
   (exit : D.AndExit v ex) (on : S.OnSide g v p) : g = ex := by
 have path := (D.unbranch_singleton vi exit p).mp on.2.2.1
 rcases D.end_or_follow (D.end_spec v) p path with last | ⟨next,hnext⟩
 · rw [last] at on
   exact D.unique_user exit.1 on.2.1
 · have eq := D.unique_user hnext.1 on.2.1
   have op := on.1
   rw [eq,hnext.2] at op
   contradiction
theorem root_capacity (rep : Fin n -> Fin N) (input : ∀ v,rep v ∈ D.input)
 (separate : Function.Injective (fun v => D.endWire (rep v)))
 (neighbors : ∀ a : Fin n,∃ b : Fin n,S.Adj (rep a) (rep b))
 (graph zeros : Graph) (u maxExcess : Nat)
 (edgeSpec : ∀ a b : Fin n,vJ graph a.val b.val = true -> S.Adj (rep a) (rep b))
 (noEdge : ∀ a b : Fin n,vJ zeros a.val b.val = true -> ¬ S.Adj (rep a) (rep b))
 (unbranchSpec : ∀ a : Fin n,u.testBit a.val = true ↔ ¬ S.Branch (rep a))
 (excessBound : S.excess <= maxExcess) (v : Fin n) (gates : Finset (Fin N))
 (counted : ∀ g ∈ gates,∃ p,S.OnSide g (rep v) p) :
   gates.card <= (dF n maxExcess graph zeros u).getD v.val 0 := by
 classical
 rw [rootCaps_get _ _ _ _ v.isLt]
 by_cases noFork : u.testBit v.val = true
 · obtain ⟨w,adj⟩ := neighbors v
   obtain ⟨ex,hex⟩ := S.find_and_exit (input v) ((unbranchSpec v).mp noFork) (input w) adj
   have sub : gates ⊆ {ex} := by
     intro g hg
     obtain ⟨p,hp⟩ := counted g hg
     exact Finset.mem_singleton.mpr (dB S (input v) hex hp)
   have count := card_le_card sub
   simpa [rootCap,noFork] using count
 · let forked := (univ : Finset (Fin n)).filter (fun w => !u.testBit w.val = true)
   let terminal (w : Fin n) := D.endWire (rep w)
   let branch := forked.image terminal
   have cardBranch : branch.card = yA n u := by
     rw [card_image_of_injective forked separate]
     exact (cG n (fun w => !u.testBit w)).symm
   have each : ∀ w ∈ branch,2 ≤ D.outdeg w := by
     intro w hw
     obtain ⟨j,hj,rfl⟩ := mem_image.mp hw
     have off : !u.testBit j.val = true := (mem_filter.mp hj).2
     have warm : S.Branch (rep j) := by
       by_contra no
       rw [(unbranchSpec j).mpr no] at off
       contradiction
     exact warm
   let sources := (univ : Finset (Fin n)).filter (fun w => wN n graph zeros u v.val w.val = true)
   have inclusion : S.active (rep v) ∩ branch ⊆ sources.image terminal := by
     intro w hw
     obtain ⟨j,hj,rfl⟩ := mem_image.mp (mem_inter.mp hw).2
     have sig := S.active_eq.mp (mem_inter.mp hw).1
     have dominates (z : Fin n) (edge : vJ graph j.val z.val = true) :
         (!a5 zeros v.val z.val) = true := by
       cases off : a5 zeros v.val z.val
       · rfl
       exfalso
       have on := S.support_dominates (input j) sig (rep z) (edgeSpec j z edge)
       rcases Bool.or_eq_true_iff.mp off with same | known
       · have eq : v = z := Fin.ext (beq_iff_eq.mp same)
         exact S.not_loop (input z) (eq ▸ on)
       · exact noEdge v z known on
     exact mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,by
       unfold wN
       rw [Bool.and_eq_true]
       refine ⟨(mem_filter.mp hj).2,List.all_eq_true.mpr ?_⟩
       intro z hz
       let z' : Fin n := ⟨z,List.mem_range.mp hz⟩
       by_cases alt : vJ graph j.val z = true
       · exact Bool.or_eq_true_iff.mpr (Or.inr (dominates z' alt))
       · simp [Bool.eq_false_iff.mpr alt]⟩,rfl⟩
   have sigCount : (S.active (rep v) ∩ branch).card <= (List.range n).countP (wN n graph zeros u v.val) := by
     exact (card_le_card inclusion).trans ((card_image_le).trans
       ((cG n (wN n graph zeros u v.val)).symm.le))
   have spend := S.cut_budget (input v) branch each gates counted
   have extra : S.excess - branch.card <= maxExcess - yA n u := by
     rw [cardBranch]
     exact Nat.sub_le_sub_right excessBound _
   simp only [rootCap,noFork,Bool.false_eq_true,ite_false]
   omega
end Actual
end Group4.CutCheck
namespace Group4.CutCheck
open Finset
open Group4.Finite
open Group4.Fanout
open OrderedCircuit
section Actual
variable {N n : Nat} {D : OrderedCircuit N} (S : D.Sparse)
theorem aQ (rep : Fin n -> Fin N) (cap : List Nat)
 (bound : ∀ v : Fin n,∀ gates : Finset (Fin N),
 (∀ g ∈ gates,∃ p,S.OnSide g (rep v) p) -> gates.card ≤ cap.getD v.val 0)
 (v : Nat) (gates : List Nat) (unique : gates.Nodup)
 (hit : ∀ g ∈ gates,∃ b,qX S rep g v b = true) :
   gates.length <= cap.getD v 0 := by
 classical
 by_cases vOk : v < n
 · let j : Fin n := ⟨v,vOk⟩
   have bounded (g : Nat) (hg : g ∈ gates) : g < N := by
     obtain ⟨b,hb⟩ := hit g hg
     exact (wV S rep hb).1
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
     intro g hg
     obtain ⟨b,ok⟩ := hit g.val (mem_filter.mp hg).2
     obtain ⟨p,on,_⟩ := (qK S rep g j b).mp ok
     exact ⟨p,on⟩)
   simpa [count,j] using used
 · cases gates with
   | nil => exact Nat.zero_le _
   | cons g gates =>
     obtain ⟨b,ok⟩ := hit g List.mem_cons_self
     exact (vOk (wV S rep ok).2).elim
noncomputable def fG (rep : Fin n -> Fin N) (input : ∀ v,rep v ∈ D.input)
 (separate : Function.Injective (fun v => D.endWire (rep v)))
 (neighbors : ∀ a : Fin n,∃ b : Fin n,S.Adj (rep a) (rep b))
 (graph zeros : Graph) (u maxExcess : Nat)
 (edgeSpec : ∀ a b : Fin n,vJ graph a.val b.val = true -> S.Adj (rep a) (rep b))
 (noEdge : ∀ a b : Fin n,vJ zeros a.val b.val = true -> ¬ S.Adj (rep a) (rep b))
 (unbranchSpec : ∀ a : Fin n,u.testBit a.val = true ↔ ¬ S.Branch (rep a))
   (excessBound : S.excess <= maxExcess) : Model (dF n maxExcess graph zeros u) where
 side := qX S rep
 opposite := aO S rep
 capacity := aQ S rep _
   (root_capacity S rep input separate neighbors graph zeros u maxExcess edgeSpec noEdge unbranchSpec excessBound)
theorem eN {a v : Nat} (h : (1 <<< a).testBit v = true) : v = a := by
 rw [vZ] at h
 exact of_decide_eq_true h
theorem fA (rep : Fin n -> Fin N) (input : ∀ v,rep v ∈ D.input)
 (separate : Function.Injective (fun v => D.endWire (rep v)))
 (neighbors : ∀ a : Fin n,∃ b : Fin n,S.Adj (rep a) (rep b))
 (graph zeros : Graph) (u maxExcess : Nat)
 (edgeSpec : ∀ a b : Fin n,vJ graph a.val b.val = true -> S.Adj (rep a) (rep b))
 (noEdge : ∀ a b : Fin n,vJ zeros a.val b.val = true -> ¬ S.Adj (rep a) (rep b))
 (unbranchSpec : ∀ a : Fin n,u.testBit a.val = true ↔ ¬ S.Branch (rep a))
 (excessBound : S.excess <= maxExcess) :
 wI (fG S rep input separate neighbors graph zeros u maxExcess edgeSpec noEdge unbranchSpec
     excessBound) (c9 n graph zeros u) := by
 intro cut member
 rcases rootCuts_cases member with ⟨a,b,yes,rfl⟩ | ⟨a,unbranched,rfl⟩
 · have on : vJ graph a.val b.val = true := by
     simp only [d0,Bool.and_eq_true] at yes
     exact yes.2.2.2
   obtain ⟨g,x,y,ne,hx,hy⟩ := S.pair_crosses (input a) (input b) (edgeSpec a b on)
   refine ⟨⟨rfl,rfl⟩,⟨g.val,qZ D g x⟩,⟨?_,?_,?_,?_⟩⟩
   · intro v vbit
     have same : v = a.val := eN vbit
     subst v
     exact (qK S rep g a _).mpr ⟨x,hx,rfl⟩
   · intro v vbit
     have same : v = b.val := eN vbit
     subst v
     exact (qK S rep g b _).mpr ⟨y,hy,z3 hx.2.1 hy.2.1 ne⟩
   · intro v absent
     simp [pairCut] at absent
   · intro v absent
     simp [pairCut] at absent
 · obtain ⟨w,adj⟩ := neighbors a
   obtain ⟨g,exit⟩ := S.find_and_exit (input a) ((unbranchSpec a).mp unbranched) (input w) adj
   let endParent := D.endWire (rep a)
   have own : S.OnSide g (rep a) endParent := S.pin_occupies_side (input a) exit
   refine ⟨⟨rfl,rfl⟩,⟨g.val,qZ D g endParent⟩,⟨?_,?_,?_,?_⟩⟩
   · intro v vbit
     have same : v = a.val := eN vbit
     subst v
     exact (qK S rep g a _).mpr ⟨endParent,own,rfl⟩
   · intro v vbit
     obtain ⟨vlt,neighbor⟩ := rootMask_bit.mp vbit
     let b : Fin n := ⟨v,vlt⟩
     obtain ⟨p,other,on⟩ := S.pin_neighbors_cross (input a) (input b)
       (edgeSpec a b neighbor) exit
     exact (qK S rep g b _).mpr ⟨p,on,z3 own.2.1 on.2.1 other.symm⟩
   · intro v vbit
     obtain ⟨vlt,forbidden⟩ := rootMask_bit.mp vbit
     let b : Fin n := ⟨v,vlt⟩
     apply Bool.eq_false_iff.mpr
     intro pos
     obtain ⟨p,active,color⟩ := (qK S rep g b (qZ D g endParent)).mp pos
     have equality : p = endParent := by
       by_contra nonsame
       have reverse : endParent ≠ p := fun same => nonsame same.symm
       have oth := z3 own.2.1 active.2.1 reverse
       have impossible : qZ D g endParent = !qZ D g endParent :=
         color.symm.trans oth
       cases eval : qZ D g endParent <;> simp [eval] at impossible
     have onEnd : S.OnSide g (rep b) (D.endWire (rep a)) := by
       rw [equality] at active
       exact active
     unfold pinBlocked at forbidden
     rw [Bool.or_eq_true] at forbidden
     rcases forbidden with alt | alt
     · rw [Bool.and_eq_true] at alt
       have noBranch : u.testBit b.val = true := alt.1
       have neVal : b.val ≠ a.val := of_decide_eq_true alt.2
       obtain ⟨w',adj'⟩ := neighbors b
       obtain ⟨gb,exitb⟩ := S.find_and_exit (input b) ((unbranchSpec b).mp noBranch) (input w') adj'
       have path := (D.unbranch_singleton (input b) exitb (D.endWire (rep a))).mp onEnd.2.2.1
       have ends := D.paths_join_at_end (D.end_spec (rep a)).1 path
       exact neVal (congrArg Fin.val (separate ends).symm)
     · obtain ⟨w,wmem,collision⟩ := List.any_eq_true.mp alt
       let c : Fin n := ⟨w,List.mem_range.mp wmem⟩
       rw [Bool.and_eq_true] at collision
       obtain ⟨aEdge,bAbsent⟩ := collision
       have reached := S.pin_own_side_dominates (input a) onEnd (rep c) (edgeSpec a c aEdge)
       rcases Bool.or_eq_true_iff.mp bAbsent with same | known
       · have eq : b = c := Fin.ext (beq_iff_eq.mp same)
         exact S.not_loop (input c) (eq ▸ reached)
       · exact noEdge b c known reached
   · intro v absent
     change (if fZ n graph u a.val then vI n (a5 zeros a.val)
       else 0).testBit v = true at absent
     by_cases paired : fZ n graph u a.val = true
     · rw [ite_eq_left paired] at absent
       obtain ⟨vlt,off⟩ := rootMask_bit.mp absent
       let c : Fin n := ⟨v,vlt⟩
       obtain ⟨j,mem,hit⟩ := List.any_eq_true.mp paired
       let b : Fin n := ⟨j,List.mem_range.mp mem⟩
       have edge := edgeSpec a b (Bool.and_eq_true_iff.mp hit).2
       obtain ⟨gb,otherExit⟩ := S.find_and_exit (input b)
         ((unbranchSpec b).mp (Bool.and_eq_true_iff.mp hit).1) (input a) (S.adj_symm edge)
       have sameGate := S.matching_exits (input a) (input b) edge exit otherExit
       subst gb
       have ends := S.pos_distinct_ends (input a) (input b) edge
       apply Bool.eq_false_iff.mpr
       intro on
       obtain ⟨p,active,color⟩ := (qK S rep g c _).mp on
       have otherParent : p ≠ endParent := by
         intro eq
         rw [eq] at color
         cases val : qZ D g endParent <;> simp [val] at color
       have memP := active.2.1
       rw [Sparse.parents_pair (D := D) exit otherExit ends,mem_insert,mem_singleton] at memP
       have sameParent := memP.resolve_left otherParent
       have signal : D.value {rep c} (D.endWire (rep b)) = true := sameParent ▸ active.2.2.1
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
 (qO D.parents (S.active x)).card = 1 + S.activeExcess x
theorem edge_count (A : Finset (Fin N)) (used : ∀ w ∈ A,1 ≤ D.outdeg w) :
 (∑ g : Fin N,(D.parents g ∩ A).card) =
  (∑ w ∈ A,(D.outdeg w - 1)) + A.card := by
 rw [<- aZ D.parents A]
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
   intro eq
   have on := S.active_eq.mp hw
   rw [eq,S.singletonFalse x (S.live_is_input hx)] at on
   contradiction
 exact S.everyWireUsed w hn
theorem zN {A : Finset (Fin N)} {g : Fin N}
   (h : g ∈ qO D.parents A) : g ∉ A /\ ∃ p ∈ A,p ∈ D.parents g := by
 simpa only [qO,mem_filter,mem_univ,true_and] using h
theorem tight_parent_count {x g : Fin N} (hx : S.LiveInput x)
 (t : S.TightBoundary x) (hg : g ∈ S.active x) :
   (D.parents g ∩ S.active x).card <= 1 := by
 classical
 by_cases eq : g = x
 · subst g
   simp [D.inputParents _ (S.live_is_input hx)]
 let A := S.active x
 let B := qO D.parents A
 let f (w : Fin N) := (D.parents w ∩ A).card
 have xIn : x ∈ A := S.active_eq.mpr (by simp [D.inputValue _ _ (S.live_is_input hx)])
 have takeA (w : Fin N) (hw : w ∈ A.erase x) : 1 <= f w :=
   card_pos.mpr (S.active_parent (S.live_is_input hx) w (mem_of_mem_erase hw) (ne_of_mem_erase hw))
 have takeB (w : Fin N) (hw : w ∈ B) : 1 <= f w := by
   obtain ⟨_,p,hp,hread⟩ := zN (D := D) hw
   exact card_pos.mpr ⟨p,mem_inter.mpr ⟨hread,hp⟩⟩
 have dis : Disjoint (A.erase x) B := by
   rw [Finset.disjoint_left]
   intro w ha hb
   exact (zN (D := D) hb).1 (mem_of_mem_erase ha)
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
   edge_count A (fun w hw => S.active_used hx hw)
 have budget : B.card = 1 + S.activeExcess x := t
 have Apos : 0 < A.card := card_pos.mpr ⟨x,xIn⟩
 omega
theorem bD {g p : Fin N} (read : p ∈ D.parents g) : g ∉ D.input := by
 intro h
 simp [D.inputParents _ h] at read
theorem active_or_of_tight {x g : Fin N} (hx : S.LiveInput x) (t : S.TightBoundary x)
   (gInput : g ∉ D.input) (on : g ∈ S.active x) : D.isOr g = true := by
 by_contra! hop
 have no : D.isOr g = false := Bool.eq_false_iff.mpr hop
 have all : D.parents g ⊆ S.active x := by
   have value := S.active_eq.mp on
   rw [D.gateValue _ _ gInput] at value
   intro p hp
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
 have inputs := w7 read hq diff.symm
 have gInput := bD read
 have on : D.value {x} g = true := D.gate_true gInput ⟨p,read,S.active_eq.mp active⟩ (by
   intro _
   rw [inputs]
   intro w hw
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
     simp only [otherExcess,hit,ite_true]
     omega
   · simp [otherExcess,hit]
 simp_rw [split]
 rw [sum_add_distrib]
 simp
theorem boundary_le_active_excess {x : Fin N} (hx : x ∈ D.input) :
   (qO D.parents (S.active x)).card <= 1 + S.activeExcess x := by
 have xIn : x ∈ S.active x := S.active_eq.mpr (by simp [D.inputValue _ _ hx])
 exact leaving_le D.parents (S.active x) xIn (S.active_parent hx)
set_option maxHeartbeats 1500000 in
theorem saturated_boundary (T allowed : Finset (Fin N)) {cap : Nat}
 (within : S.excess ≤ cap) (hT : ∀ w ∈ T,2 ≤ D.outdeg w)
 {v : Fin N} (input : v ∈ D.input)
 (limited : S.active v ∩ T ⊆ allowed)
 (enough : 1 + allowed.card + (cap - T.card) <= (qO D.parents (S.active v)).card) :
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
   have := (each a ha).2
   omega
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
 let B := qO D.parents A
 let f (w : Fin N) := (D.parents w ∩ A).card
 have parts {w : Fin N} (hw : w ∈ A) (x : Fin N) (hx : x ∈ X) :
     w ∈ S.active x := (mem_filter.mp hw).2 x hx
 have pIn : p ∈ A := mem_filter.mpr ⟨mem_univ _,fun x hx => (each x hx).1⟩
 have f_le_one (g : Fin N) : f g <= 1 := by
   by_contra! big
   obtain ⟨a,ha⟩ := card_pos.mp (show 0 < f g by omega)
   have yK : 0 < ((D.parents g ∩ A).erase a).card := by
     rw [card_erase_of_mem ha]
     exact Nat.sub_pos_of_lt big
   obtain ⟨b,hb⟩ := card_pos.mp yK
   have hA := mem_inter.mp ha
   have hB := mem_inter.mp (mem_of_mem_erase hb)
   have pair := w7 hA.1 hB.1 (ne_of_mem_erase hb).symm
   have gInput := bD hA.1
   have gOn : g ∈ S.active seed := S.active_eq.mpr (D.gate_true gInput
     ⟨a,hA.1,S.active_eq.mp (parts hA.2 seed seedIn)⟩ (by
       intro _
       rw [pair]
       intro w hw
       rcases mem_insert.mp hw with rfl | hw
       · exact S.active_eq.mp (parts hA.2 seed seedIn)
       · have eq : w = b := mem_singleton.mp hw
         subst w
         exact S.active_eq.mp (parts hB.2 seed seedIn)))
   have small := S.tight_parent_count (input seed seedIn) (each seed seedIn).2 gOn
   have subsets : D.parents g ∩ A ⊆ D.parents g ∩ S.active seed := by
     intro z hz
     exact mem_inter.mpr ⟨(mem_inter.mp hz).1,parts (mem_inter.mp hz).2 seed seedIn⟩
   exact (not_lt_of_ge ((card_le_card subsets).trans small)) big
 let least := A.min' ⟨p,pIn⟩
 have leastIn : least ∈ A := A.min'_mem _
 have zero : f least = 0 := by
   apply card_eq_zero.mpr
   apply eq_empty_of_forall_notMem
   intro w hw
   have fine := mem_inter.mp hw
   have le : least <= w := A.min'_le _ fine.2
   exact (not_lt_of_ge le) (D.earlier fine.1)
 have dis : Disjoint (A.erase least) B := by
   rw [Finset.disjoint_left]
   intro w wa wb
   exact (zN (D := D) wb).1 (mem_of_mem_erase wa)
 have sub := subset_univ (A.erase least ∪ B)
 have sumSub : (∑ w ∈ A.erase least ∪ B,f w) = ∑ w : Fin N,f w := by
   apply sum_subset sub
   intro w _ hn
   by_cases wIn : w ∈ A
   · have eq : w = least := by
       by_contra different
       exact hn (mem_union_left _ (mem_erase.mpr ⟨different,wIn⟩))
     simpa [eq] using zero
   · apply card_eq_zero.mpr
     apply eq_empty_of_forall_notMem
     intro v hv
     have edge := mem_inter.mp hv
     apply hn
     exact mem_union_right _ (by
       simpa only [B,qO,mem_filter,mem_univ,true_and] using
         (show w ∉ A /\ ∃ y ∈ A,y ∈ D.parents w from ⟨wIn,v,edge.2,edge.1⟩))
 have upper := Finset.sum_le_sum (s := A.erase least ∪ B) (f := f) (g := fun _ => 1)
   (fun w _ => f_le_one w)
 rw [sumSub,← card_eq_sum_ones,card_union_of_disjoint dis,card_erase_of_mem leastIn] at upper
 have expense : 1 <= ∑ w ∈ A,(D.outdeg w - 1) := by
   have paid := single_le_sum (s := A) (f := fun v => D.outdeg v - 1) (fun _ _ => Nat.zero_le _) pIn
   omega
 have total := edge_count A (fun w hw => S.active_used (input seed seedIn) (parts hw seed seedIn))
 change (∑ g : Fin N,f g) = _ at total
 have positive : 0 < A.card := card_pos.mpr ⟨p,pIn⟩
 have many : 2 <= B.card := by omega
 obtain ⟨g,hg⟩ := card_pos.mp (show 0 < B.card by omega)
 obtain ⟨h,hh⟩ := card_pos.mp (show 0 < (B.erase g).card by rw [card_erase_of_mem hg];omega)
 have onSide (v : Fin N) (hv : v ∈ B) :
     ∃ a,∀ x ∈ X,S.OnSide v x a := by
   obtain ⟨out,a,inside,read⟩ := zN (D := D) hv
   have vInput := bD read
   have isAnd : D.isOr v = false := by
     apply Bool.eq_false_iff.mpr
     intro isOr
     apply out
     refine mem_filter.mpr ⟨mem_univ _,?_⟩
     intro x hx
     apply S.active_eq.mpr
     apply D.gate_true vInput ⟨a,read,S.active_eq.mp (parts inside x hx)⟩
     intro conflict
     rw [isOr] at conflict
     contradiction
   exact ⟨a,fun x hx => S.tight_onSide (input x hx) (each x hx).2 isAnd read (parts inside x hx)⟩
 exact ⟨g,h,(ne_of_mem_erase hh).symm,onSide g hg,onSide h (mem_of_mem_erase hh)⟩
end Group4.Fanout.OrderedCircuit.Sparse
namespace Target.Producer
open Group4 Group4.Fanout Group4.CutCheck Group4.Finite
abbrev Pair := Nat × Nat
def coalesce (board : List Cut) : List (List Cut) :=
 (zA board).flatMap fun (a,b,tail) =>
  [b,CutCheck.flip b].filterMap (fun v => (merge a v).map fun w => vG (w :: tail))
def cY : Nat -> List Cut -> List (List Cut)
 | 0,b => [b]
 | n+1,b => b :: (coalesce b).flatMap (cY n)
def overloaded (cap : List Nat) (b : List Cut) : Option Nat :=
 ((List.range cap.length).filter fun v => cE cap b v != 0).foldl (fun best v =>
   match best with
   | none => some v
   | some w => if (CutCheck.next v b).length < (CutCheck.next w b).length then some v else best) none
def firstStep (cap : List Nat) (b : List Cut) : List (List Cut) :=
 match overloaded cap b with
 | none => [b]
 | some v => if cE cap b v = 0 then [b] else (CutCheck.next v b).map vG
def frontier (cap : List Nat) : Nat -> List (List Cut) -> List (List Cut)
 | 0,bs => bs
 | k+1,bs =>
   let next := (bs.flatMap (firstStep cap)).eraseDups
   if next == bs then bs else frontier cap k next
def seeds (cap : List Nat) (b : List Cut) : List (List Cut) :=
 ((frontier cap b.length [vG b]).flatMap fun q => cY q.length q).eraseDups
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
def a9 (v : Nat) : List Constraint -> Nat -> List (List Nat)
 | [],_ => [[]]
 | c :: more,k =>
   (List.range 4).flatMap fun x =>
     if allows c v x && (x==0 || k>0) then
       (a9 v more (if x==0 then k else k-1)).map (x :: ·)
     else []
def used : List Nat -> Nat
 | [] => 0
 | x::xs => (if x==0 then 0 else 1)+used xs
def z8 (rows : List Constraint) : List (Nat × Nat) -> List (List (List Nat))
 | [] => [[]]
 | vk::yK => (a9 vk.1 rows vk.2).flatMap fun c =>
   (z8 rows yK).map (c :: ·)
def zG (arcs : List (Nat × Nat)) (cols : List (List Nat)) : Bool :=
 arcs.all fun (i,j) => (cols.getD j []).zip (cols.getD i []) |>.all fun (a,b) =>
  a &&& b == a
def zL (m : Nat) (cols : List (List Nat)) : Bool :=
 (List.range m).all fun w => cols.any fun col => col.getD w 0 != 0
def e5 (caps : List (Nat × Nat)) (arcs : List (Nat × Nat)) (seed : List Constraint)
 (slack : Nat) : List (List (List Nat)) :=
 (List.range (slack+1)).flatMap fun extra =>
  let rows := seed ++ List.replicate extra Constraint.empty
  (z8 rows caps).filter (fun mat => zG arcs mat && zL rows.length mat)
abbrev Arcs := List (Nat × Nat)
def yM (n : Nat) (arcs : Arcs) (bits : Nat) : Nat :=
 bits ||| vI n (fun v => arcs.any fun vw => vw.1==v && bits.testBit vw.2)
def eE (n : Nat) (arcs : Arcs) (c : Cut) : Constraint :=
 ⟨yM n arcs c.posA,yM n arcs c.posB,c.posA,c.posB,c.negA,c.negB⟩
def vH (n u : Nat) := 6 - yA n u
def qE (n u : Nat) (arcs : Arcs) (v : Nat) :=
 (if u.testBit v then 1 else 2 + vH n u) + arcs.countP (fun vw=>vw.1==v)
def demand (qs : List Constraint) (v : Nat) := qs.countP (fun c => (c.posL ||| c.posR).testBit v)
def v1 (cols : List (List Nat)) (j : Nat) : Pair :=
 (vI cols.length (fun v => ((cols.getD v []).getD j 0).testBit 0),
  vI cols.length (fun v => ((cols.getD v []).getD j 0).testBit 1))
def w0 (m : Finite.Matching) (mask : Nat) : Nat :=
 vI 36 fun i => mask.testBit (Finite.locate (classes m) (i/6)) ||
  mask.testBit (Finite.locate (classes m) (6+(i % 6)))
def qU (p : Pair) : Pair := (min p.1 p.2,max p.1 p.2)
def wG (x : Pair) : List Pair -> List Pair
 | [] => [x]
 | y::ys => if x.1 < y.1 || (x.1 == y.1 && x.2 <= y.2) then x::y::ys
     else y::wG x ys
def vU (ps : List Pair) : List Pair := ps.foldr wG []
def physical (m : Finite.Matching) (cols : List (List Nat)) : List Pair :=
 let rows := (cols.head?.getD []).length
 vU ((List.range rows).map fun j =>
  let (a,b) := v1 cols j
  qU (w0 m a,w0 m b))
def yR (xs : List Nat) : Nat := xs.countP (fun x => x == 1 || x == 2)
def dX (n u : Nat) (arcs : Arcs) (cols : List (List Nat)) (v : Nat) : Bool :=
 !u.testBit v && decide (qE n u arcs v <= yR (cols.getD v []))
def qM (n u : Nat) (a : Arcs) (v s : Nat) : Bool :=
 if s == n then decide (0 < vH n u) else s == v || a.contains (v,s)
def vY (n u : Nat) (arcs : Arcs) (cols : List (List Nat)) (s : Nat) : List Nat :=
 (List.range n).filter fun v => dX n u arcs cols v && qM n u arcs v s
def wQ (vs : List Nat) (cols : List (List Nat)) (j : Nat) : Bool :=
 [1,2].any fun color => vs.all fun v => (cols.getD v []).getD j 0 == color
def yB (n u : Nat) (arcs : Arcs) (cols : List (List Nat)) : Bool :=
 let rows := (cols.head?.getD []).length
 (List.range (n+1)).all fun s =>
   let vs := vY n u arcs cols s
   vs.isEmpty || decide (∃ i : Fin rows,∃ j : Fin rows,i ≠ j ∧
     wQ vs cols i.val = true /\ wQ vs cols j.val = true)
def v6 (n u : Nat) (arcs : Arcs) (cols : List (List Nat)) (s : Nat) : List Nat :=
 (List.range n).filter fun v => (!u.testBit v &&
  decide (qE n u arcs v <= used (cols.getD v []))) && qM n u arcs v s
def v2 (vs : List Nat) (cols : List (List Nat)) (j : Nat) (bit : Bool) : Bool :=
 vs.all fun v => ((cols.getD v []).getD j 0).testBit (if bit then 1 else 0)
def yP (n u : Nat) (arcs : Arcs) (cols : List (List Nat)) : Bool :=
 let rows := (cols.head?.getD []).length
 (List.range (n+1)).all fun s =>
   let vs := v6 n u arcs cols s
   vs.isEmpty || decide (∃ i : Fin rows,∃ a : Bool,∃ j : Fin rows,∃ b : Bool,
     (i ≠ j \/ a ≠ b) /\ v2 vs cols i.val a = true /\ v2 vs cols j.val b = true)
def maskStock (n : Nat) := (List.range n).map (fun i => 2^i)
def vE (cols : List (List Nat)) := (List.range (cols.head?.getD []).length).map (v1 cols)
def y3 (n : Nat) (rows : List (Nat × Nat)) := 0 :: (maskStock n ++ rows.map (fun p => p.1 &&& p.2))
def maskNeeds (n : Nat) (rows : List (Nat × Nat)) :=
 ((rows.flatMap (fun p => [p.1,p.2])).filter (fun w => !(y3 n rows).contains w)).dedup
def wJ (p : Nat × Nat) : Bool := p.1 != 0 && p.2 != 0 && (p.1 &&& p.2) == 0
def qP (pool : List Nat) (w : Nat) : Bool :=
 pool.any fun a => decide (a < w) && (pool.any fun b => decide (b < w) && (a ||| b) == w)
def zV (w : Nat) : List Nat := (List.range w).filter (fun a => (a ||| w) == w)
def q9 (seeds known : List Nat) (a b : Nat) : List Nat :=
 ((a :: b :: known).filter (fun x => !seeds.contains x)).dedup
def v4 (seeds : List Nat) (budget : Nat) : Nat -> List Nat -> Bool
 | 0,known => decide (known.length <= budget)
 | fuel+1,known =>
   decide (known.length <= budget) &&
     match known.find? (fun w => !qP (seeds ++ known) w) with
     | none => true
     | some w => (zV w).any fun a => (zV w).any fun b =>
         (a ||| b) == w && v4 seeds budget fuel (q9 seeds known a b)
def bA (cap n : Nat) (cols : List (List Nat)) : Bool :=
 let rows := vE cols
 let base := rows.length + rows.countP wJ
 let known := maskNeeds n rows
 decide (base + known.length <= cap+n) &&
  (if cap+n < base + known.length + 4 then
   v4 (y3 n rows) (cap+n-base) 4 known else true)
def aB (n : Nat) (g z : Finite.Graph) (u : Nat) : Arcs :=
 (List.range n).flatMap fun v => (List.range n).filterMap fun w =>
  if v != w && !u.testBit v && wN n g z u v w then some (v,w) else none
def consistent (arcs : Arcs) : Bool :=
 arcs.all fun (v,w) => !(arcs.contains (w,v)) && arcs.all (fun (x,y) => x != w || arcs.contains (v,y))
def options (m : Finite.Matching) (u : Nat) : List Arcs :=
 (aB (classes m).length (q5 m true) (q5 m false) u).sublists.filter consistent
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
def survey (p n : Nat) : List Pair -> Bool × Bool
 | [] => (false,true)
 | (a,b)::more =>
   let (was,good) := survey p n more
   let possible := was || (a.testBit p && b.testBit p)
   let keeps := (!a.testBit p || a.testBit n) && (!b.testBit p || b.testBit n)
   (possible,good && (!possible || keeps))
theorem survey_sound {ss : List Pair} {words : List Nat} (g : Generated ss words) (p n : Nat) :
 ((survey p n ss).1 = false -> ∀ w ∈ words,w.testBit p = false) ∧
   ((survey p n ss).2 = true -> ∀ w ∈ words,w.testBit p = true -> w.testBit n = true) := by
 induction g with
 | nil => simp
 | @gate old h a b u v g lu rv ih =>
   rcases e : survey p n old with ⟨was,good⟩
   simp only [e] at ih
   let z := (a ||| u) &&& (b ||| v)
   have zero (notWas : was = false) (no : (a.testBit p && b.testBit p) = false) :
       z.testBit p = false := by
     have x := lu.zeroAt (ih.1 notWas)
     have y := rv.zeroAt (ih.1 notWas)
     simpa [z,Nat.testBit_and,Nat.testBit_or,x,y] using no
   have mono (hg : good = true) (keepA : a.testBit p = true -> a.testBit n = true)
       (keepB : b.testBit p = true -> b.testBit n = true) :
       z.testBit p = true -> z.testBit n = true := by
     have x := lu.monoAt (ih.2 hg)
     have y := rv.monoAt (ih.2 hg)
     simp only [z,Nat.testBit_and,Nat.testBit_or,Bool.and_eq_true,Bool.or_eq_true]
     exact And.imp (Or.imp keepA x) (Or.imp keepB y)
   simp only [survey,e]
   constructor
   · intro impossible w hw
     have h0 : was = false /\ (a.testBit p && b.testBit p) = false := by simpa using impossible
     rcases List.mem_cons.mp hw with rfl | rest
     · exact zero h0.1 h0.2
     · exact ih.1 h0.1 _ rest
   · intro ok w hw
     simp only [Bool.and_eq_true] at ok
     have good0 : good = true := ok.1
     rcases List.mem_cons.mp hw with rfl | rest
     · by_cases can : (was || (a.testBit p && b.testBit p)) = true
       · have keep := ok.2
         simp only [can,Bool.not_true,Bool.false_or,Bool.and_eq_true] at keep
         apply mono good0
         · cases aa : a.testBit p <;> simp_all
         · cases bb : b.testBit p <;> simp_all
       · have h0 : was = false /\ (a.testBit p && b.testBit p) = false := by simpa using can
         intro on
         have off := zero h0.1 h0.2
         change z.testBit p = true at on
         rw [off] at on
         contradiction
     · exact ih.2 good0 _ rest
def tagCheck (rev : List Pair) (tag : Nat) : Bool :=
 let p := tag / 36
 let n := tag % 36
 Nat.testBit 9566867956 p && !Nat.testBit 9566867956 n && (survey p n rev).2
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
def packed (f : Fin 6 -> Fin 6 -> Bool) : Nat :=
 bits (fun k => f ⟨k / 6 % 6,Nat.mod_lt _ (by decide)⟩ ⟨k % 6,Nat.mod_lt _ (by decide)⟩) 36
theorem g0 (f g : Fin 6 -> Fin 6 -> Bool) :
   packed (fun r c => f r c || g r c) = packed f ||| packed g := by
 apply Nat.eq_of_testBit_eq
 intro i
 simp only [packed,Nat.testBit_or,bits_test]
 cases decide (i < 36) <;> simp
theorem packed_and (f g : Fin 6 -> Fin 6 -> Bool) :
  packed (fun r c => f r c && g r c) = packed f &&& packed g := by
 apply Nat.eq_of_testBit_eq
 intro i
 simp only [packed,Nat.testBit_and,bits_test]
 cases decide (i < 36) <;> simp
theorem packed_zero : packed (fun _ _ => false) = 0 := by decide +kernel
variable {N : Nat} {D : OrderedCircuit N} {S : D.Sparse} (K : Realization S)
def qN (w : Fin N) : Nat := packed (fun r c => D.value {K.row r,K.col c} w)
def raw (w : Fin N) : Nat := packed (fun r c => D.value {K.row r} w || D.value {K.col c} w)
theorem raw_reading (w : Fin N) : raw K w ||| qN K w = qN K w := by
 rw [raw,qN,←g0]
 congr 1
 funext r c
 have a : D.value {K.row r} w = true -> D.value {K.row r,K.col c} w = true :=
   D.value_mono (by simp) w
 have b : D.value {K.col c} w = true -> D.value {K.row r,K.col c} w = true :=
   D.value_mono (by simp) w
 cases h : D.value {K.row r} w <;> cases j : D.value {K.col c} w <;> simp_all
theorem raw_input {w : Fin N} (hw : w ∈ D.input) : raw K w = qN K w := by
 unfold raw qN
 congr 1
 funext r c
 simp [D.inputValue _ _ hw]
theorem output_raw : raw K S.output = 0 := by
 unfold raw
 convert packed_zero using 2
 funext r c
 simp [S.singletonFalse _ (K.wire_input _)]
theorem output_reading : qN K S.output = 9566867956 := by
 have eqn : (fun r c => D.value {K.row r,K.col c} S.output) =
     (fun r c => v8 r.val c.val) := by
   funext r c
   exact Bool.eq_iff_iff.mpr (K.table_agreement r c)
 rw [qN,eqn]
 decide +kernel
noncomputable def yE (w : Fin N) : Fin N × Fin N :=
 if h : w ∉ D.input then
  let ex := Finset.card_eq_two.mp (D.parentsCard w h)
  (ex.choose,ex.choose_spec.choose)
 else (w,w)
theorem aY {w : Fin N} (hw : w ∉ D.input) :
   D.parents w = {(yE (D:=D) w).1,(yE (D:=D) w).2} := by
 simpa [yE,hw] using ((Finset.card_eq_two.mp (D.parentsCard w hw)).choose_spec.choose_spec).2
noncomputable def sides (w : Fin N) : Fin N × Fin N :=
 let p := yE (D:=D) w
 if raw K p.1 <= raw K p.2 then p else (p.2,p.1)
theorem sides_parents {w : Fin N} (hw : w ∉ D.input) :
   D.parents w = {(sides K w).1,(sides K w).2} := by
 by_cases h : raw K (yE (D:=D) w).1 <= raw K (yE (D:=D) w).2
 · simpa [sides,h] using aY (D:=D) hw
 · simpa [sides,h,Finset.pair_comm] using aY (D:=D) hw
theorem sides_sorted (w : Fin N) : raw K (sides K w).1 <= raw K (sides K w).2 := by
 by_cases h : raw K (yE (D:=D) w).1 <= raw K (yE (D:=D) w).2
 · simp [sides,h]
 · simpa [sides,h] using le_of_not_ge h
noncomputable def pairWord (w : Fin N) : Pair := (raw K (sides K w).1,raw K (sides K w).2)
theorem op_value {w : Fin N} (hw : w ∉ D.input) (P : Finset (Fin N)) :
   D.value P w = if D.isOr w then D.value P (sides K w).1 || D.value P (sides K w).2
     else D.value P (sides K w).1 && D.value P (sides K w).2 := by
 rw [D.gateValue P w hw,sides_parents K hw]
 cases D.isOr w <;> simp
theorem aT {w : Fin N} (hw : w ∉ D.input) :
   qN K w = if D.isOr w then qN K (sides K w).1 ||| qN K (sides K w).2
     else qN K (sides K w).1 &&& qN K (sides K w).2 := by
 cases form : D.isOr w
 · change qN K w = qN K _ &&& qN K _
   simp only [qN,←packed_and]
   apply congrArg packed
   funext r c
   simpa only [form,Bool.false_eq_true,ite_false] using op_value K hw {K.row r,K.col c}
 · change qN K w = qN K _ ||| qN K _
   simp only [qN,←g0]
   apply congrArg packed
   funext r c
   simpa only [form,ite_true] using op_value K hw {K.row r,K.col c}
theorem raw_or {w : Fin N} (hw : w ∉ D.input) (isOr : D.isOr w = true) :
   raw K w = raw K (sides K w).1 ||| raw K (sides K w).2 := by
 simp only [raw,←g0]
 congr 1
 funext r c
 simp only [op_value K hw,isOr,ite_true]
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
     simp only [otherExcess,hit,ite_true]
     omega
   · simp [otherExcess,hit]
 simp_rw [split]
 rw [sum_add_distrib]
 simp
theorem joinsAndBoundary (T : Finset (Fin N)) {slack : Nat} (spends : S.excess <= T.card + slack)
 (branch : ∀ w ∈ T,2 ≤ D.outdeg w) {x : Fin N} (hx : x ∈ D.input)
 (J : Finset (Fin N)) (joins : ∀ w ∈ J,w ∈ (S.active x).erase x ∧
 2 <= (D.parents w ∩ S.active x).card) :
   (qO D.parents (S.active x)).card + J.card <= 1 + (S.active x ∩ T).card + slack := by
 classical
 let A := S.active x
 let L := qO D.parents A
 have memL (v : Fin N) : v ∈ L ↔ v ∉ A /\ ∃ q ∈ A,q ∈ D.parents v := by simp [L,qO]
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
         have pos : 0 < (D.parents v ∩ A).card := card_pos.mpr ⟨a,mem_inter.mpr ⟨hp,ha⟩⟩
         simpa [hv,nj,lv] using pos
       · simp [hv,nj,lv])
 simp only [sum_add_distrib,sum_boole,filter_mem_eq_inter,univ_inter,Nat.cast_id,card_erase_of_mem root] at tally
 rw [<- aZ D.parents A] at tally
 change _ <= ∑ w ∈ A,D.outdeg w at tally
 have globalSplit := split_excess (D := D) univ T branch
 rw [univ_inter] at globalSplit
 change S.excess = _ at globalSplit
 have localSplit := split_excess (D := D) A T branch
 have fees := sum_le_sum_of_subset (f := otherExcess D T) (subset_univ A)
 have total : (∑ w ∈ A,D.outdeg w) <= A.card + (A ∩ T).card + slack := by
   have le : (∑ w ∈ A,D.outdeg w) <= ∑ w ∈ A,(1 + (D.outdeg w - 1)) := by
     exact sum_le_sum (fun w _ => by omega)
   simp only [sum_add_distrib,sum_const,smul_eq_mul,mul_one] at le
   omega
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
     have impossible := hb.2
     rw [<- hb',isAnd] at impossible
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
 b.testBit (locate (classes m) r.val) || b.testBit (locate (classes m) (6+c.val)))
variable {N : Nat} {D : OrderedCircuit N} {S : D.Sparse} (K : Realization S)
theorem parent_class_value {h w : Fin N} (parent : w ∈ D.parents h) (isAnd : D.isOr h = false)
 (i : Fin 12) :
   D.value {K.wire i} w = D.value {K.numbered.classWire (K.classIndex i)} w := by
 apply Bool.eq_iff_iff.mpr
 have ends := K.classRaw_end i
 change D.endWire (K.numbered.classWire (K.classIndex i)) = D.endWire (K.wire i) at ends
 constructor
 · apply singletonHeredity (D:=D) (x:=K.wire i) (y:=K.numbered.classWire (K.classIndex i)) _ parent isAnd
   rw [←ends]
   exact S.own_end (K.numbered.classWire_raw _)
 · apply singletonHeredity (D:=D) (x:=K.numbered.classWire (K.classIndex i)) (y:=K.wire i) _ parent isAnd
   rw [ends]
   exact S.own_end (K.wire_input i)
theorem raw_of_mask {h w : Fin N} (parent : w ∈ D.parents h) (isAnd : D.isOr h = false)
 (b : Nat) (spec : ∀ v : K.Class,b.testBit v.val = D.value {K.numbered.classWire v} w) :
   raw K w = physical K.matching b := by
 unfold raw physical
 apply congrArg packed
 funext r c
 have x := (parent_class_value K parent isAnd (Fin.castAdd 6 r)).trans (spec (K.classIndex (Fin.castAdd 6 r))).symm
 have y := (parent_class_value K parent isAnd (Fin.natAdd 6 c)).trans (spec (K.classIndex (Fin.natAdd 6 c))).symm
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
theorem fL (op : Bool) (a b : Nat) (x y : Shape) :
   (combine op x y).word a b = if op then x.word a b ||| y.word a b
     else x.word a b &&& y.word a b := by
 apply Nat.eq_of_testBit_eq
 intro i
 cases op <;> cases x <;> cases y <;>
   simp only [combine,Shape.word,Nat.testBit_and,Nat.testBit_or,ite_true,ite_false,Bool.false_eq_true,Nat.zero_testBit]
 all_goals cases a.testBit i <;> cases b.testBit i <;> decide
theorem asShape {ws : List Nat} {a b w : Nat} (raw : ∀ v ∈ ws,v = a \/ v = b)
   (h : Closure ws w) : ∃ k : Shape,w = k.word a b := by
 induction h with
 | zero => exact ⟨.zero,rfl⟩
 | prev m => rcases raw _ m with rfl | rfl
             · exact ⟨.left,rfl⟩
             · exact ⟨.right,rfl⟩
 | join _ _ u v =>
   obtain ⟨x,rfl⟩ := u
   obtain ⟨y,rfl⟩ := v
   exact ⟨combine true x y,(fL true a b x y).symm⟩
 | meet _ _ u v =>
   obtain ⟨x,rfl⟩ := u
   obtain ⟨y,rfl⟩ := v
   exact ⟨combine false x y,(fL false a b x y).symm⟩
def small : List Nat -> List Nat
 | [] => [0]
 | [a] => [0,a]
 | a::b::_ => [0,a,b,a &&& b,a ||| b]
theorem in_small {ws : List Nat} (len : ws.length <= 2) {w : Nat} (h : Closure ws w) :
   w ∈ small ws := by
 rcases ws with _ | ⟨a,_ | ⟨b,tail⟩⟩
 · obtain ⟨k,hk⟩ := asShape (a:=0) (b:=0) (by simp) h
   cases k <;> simpa [small,Shape.word] using hk
 · obtain ⟨k,hk⟩ := asShape (a:=a) (b:=a) (by simp) h
   cases k <;> simp_all [small,Shape.word]
 · have tl : tail = [] := by simpa using len
   subst tail
   obtain ⟨k,rfl⟩ := asShape (a:=a) (b:=b) (by simp) h
   cases k <;> simp [small,Shape.word]
def completions : List Pair -> List (List Nat)
 | [] => [[]]
 | (a,b)::older => (completions older).flatMap fun ws =>
     (small ws).flatMap fun u => (small ws).map fun v => (((a ||| u) &&& (b ||| v))::ws)
theorem Generated.length_eq {rs : List Pair} {ws : List Nat} (g : Generated rs ws) :
   ws.length = rs.length := by induction g <;> simp_all
def flatCheck (words : List Nat) (tag : Nat) : Bool :=
 let p := tag / 36
 let n := tag % 36
 Nat.testBit 9566867956 p && !Nat.testBit 9566867956 n &&
   words.all fun w => !w.testBit p || w.testBit n
end ProducerOrder
namespace ProducerOrder
inductive Cert where
 | single : Nat -> Cert
 | multiple : List Nat -> Cert
def paired {α β : Type} (test : α -> β -> Bool) : List α -> List β -> Bool
 | [],[] => true
 | a::as,b::bs => test a b && paired test as bs
 | _,_ => false
theorem paired_sound {α β : Type} {test : α -> β -> Bool} {xs : List α} {ys : List β}
   (yes : paired test xs ys = true) {a : α} (mem : a ∈ xs) : ∃ b,test a b = true := by
 induction xs generalizing ys with
 | nil => simp at mem
 | cons x xs ih =>
   cases ys with
   | nil => simp [paired] at yes
   | cons y ys =>
     simp only [paired,Bool.and_eq_true] at yes
     rcases List.mem_cons.mp mem with rfl | rest
     · exact ⟨y,yes.1⟩
     · exact ih yes.2 rest
def Cert.checkRev (rev : List Pair) : Cert -> Bool
 | .single k => tagCheck rev k
 | .multiple tags => decide (rev.length <= 3) && paired flatCheck (completions rev) tags
structure FamRow where
 family : List Pair
 certs : List Cert
def FamRow.check (r : FamRow) : Bool :=
 paired (fun order c => c.checkRev order.reverse) r.family.permutations' r.certs
end ProducerOrder
namespace ProducerWire
open Group4.Fanout
open Target ProducerOrder Finset
variable {N : Nat} {D : OrderedCircuit N} {S : D.Sparse} (K : Realization S)
noncomputable def producers : Finset (Fin N) :=
 univ.filter fun w => w ∉ D.input /\ D.isOr w = false ∧
  (raw K (sides K w).1 ≠ 0 \/ raw K (sides K w).2 ≠ 0)
noncomputable def v5 : List (Fin N) := (producers K).sort (· >= ·)
noncomputable def chronological : List Pair := ((v5 K).map (pairWord K)).reverse
theorem aA {w : Fin N} (hw : w ∉ D.input) :
   (sides K w).1 < w /\ (sides K w).2 < w := by
 constructor <;> apply D.earlier <;> rw [sides_parents K hw] <;> simp
end ProducerWire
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
   (pa : fQ a) (pb : fQ b) : ∃ r,merge a b = some r /\ fQ r /\ Paints M r g o := by
 let r : Cut := ⟨a.posA ||| b.posA,a.posB ||| b.posB,a.negA ||| b.negA,
   a.negB ||| b.negB,a.pinA ||| b.pinA,a.pinB ||| b.pinB⟩
 have all : Paints M r g o := by
   constructor
   · intro v h
     simp only [r,Nat.testBit_or,Bool.or_eq_true] at h
     exact h.elim (ha.left v) (hb.left v)
   · intro v h
     simp only [r,Nat.testBit_or,Bool.or_eq_true] at h
     exact h.elim (ha.right v) (hb.right v)
   · intro v h
     simp only [r,Nat.testBit_or,Bool.or_eq_true] at h
     exact h.elim (ha.forbidsLeft v) (hb.forbidsLeft v)
   · intro v h
     simp only [r,Nat.testBit_or,Bool.or_eq_true] at h
     exact h.elim (ha.forbidsRight v) (hb.forbidsRight v)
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
 · simp [r,fQ,pa.1,pa.2,pb.1,pb.2]
private theorem collision {α β : Type} [DecidableEq β] (f : α -> β) (l : List α)
 (duplicated : ¬(l.map f).Nodup) :
   ∃ pre mid post a b,l = pre ++ a :: (mid ++ b :: post) /\ f a = f b := by
 induction l with
 | nil => exact False.elim (duplicated List.nodup_nil)
 | cons a old ih =>
   by_cases ha : f a ∈ old.map f
   · obtain ⟨b,inB,eq⟩ := List.mem_map.mp ha
     obtain ⟨mid,post,form⟩ := List.append_of_mem inB
     exact ⟨[],mid,post,a,b,by simp [form],eq.symm⟩
   · have rest : ¬List.Nodup (old.map f) := by
       intro yes
       exact duplicated (List.nodup_cons.mpr ⟨ha,yes⟩)
     obtain ⟨pre,mid,post,b,c,form,eq⟩ := ih rest
     exact ⟨a::pre,mid,post,b,c,by simp [form],eq⟩
def bL {cap : List Nat} (M : Model cap) (board : List Cut) : Prop :=
 ∃ code : Cut -> Nat × Bool,(board.map (fun c => (code c).1)).Nodup ∧
   ∀ c ∈ board,fQ c /\ Paints M c (code c).1 (code c).2
theorem dZ {cap : List Nat} {M : Model cap} {board : List Cut}
 (possible : wI M board) : bL M board ∨
   ∃ child ∈ coalesce board,child.length < board.length /\ wI M child := by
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
 have common : ∃ z ∈ [b,CutCheck.flip b],fQ z /\ Paints M z (code a).1 (code a).2 := by
   by_cases eq : (code a).2 = (code b).2
   · exact ⟨b,by simp,(possible b mb).1,same.symm ▸ eq.symm ▸ paint b mb⟩
   · have opp : (!(code b).2) = (code a).2 := by cases A : (code a).2 <;> cases B : (code b).2 <;> simp_all
     exact ⟨CutCheck.flip b,by simp,⟨(possible b mb).1.2,(possible b mb).1.1⟩,
       same.symm ▸ opp ▸ paintedFlip (paint b mb)⟩
 obtain ⟨z,mz,bare,pz⟩ := common
 obtain ⟨w,mer,bw,pw⟩ := paintedMerge (paint a ma) pz (possible a ma).1 bare
 refine ⟨vG (w::tail),List.mem_flatMap.mpr ⟨(a,b,tail),?_,?_⟩,?_,?_⟩
 · rw [shape]
   exact aG pre mid post a b
 · apply List.mem_filterMap.mpr
   exact ⟨z,mz,by simp [mer]⟩
 · have ins (x : Cut) (l : List Cut) : (CutCheck.insert x l).length = l.length + 1 := by
     induction l with
     | nil => rfl
     | cons a l ih =>
       unfold CutCheck.insert;split <;> simp [ih]
   have can (l : List Cut) : (vG l).length = l.length := by
     induction l with
     | nil => rfl
     | cons a l ih => simpa [vG,ins] using ih
   simp [can,shape,tail,List.length_append]
   omega
 · apply z6
   intro c mc
   rcases List.mem_cons.mp mc with rfl|h
   · exact ⟨bw,code a,pw⟩
   · exact possible c (rest h)
theorem eY {cap : List Nat} {M : Model cap} {board : List Cut} (p : wI M board)
   {fuel : Nat} (room : board.length ≤ fuel) : ∃ b ∈ cY fuel board,bL M b := by
 induction fuel generalizing board with
 | zero =>
   have z : board = [] := List.length_eq_zero_iff.mp (by omega)
   subst board
   exact ⟨[],by simp [cY],fun c => (0,false),by simp,by simp⟩
 | succ n ih =>
   rcases dZ p with distinct|⟨child,mc,smaller,g⟩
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
theorem column_complete {v k : Nat} {rows : List Constraint} {xs : List Nat}
 (fit : List.Forall₂ (fun c x => x < 4 /\ allows c v x = true) rows xs)
   (budget : used xs <= k) : xs ∈ a9 v rows k := by
 induction fit generalizing k with
 | nil => simp [a9]
 | @cons c x cs xs ok tail ih =>
   simp only [used] at budget
   have has : x=0 \/ k>0 := by by_cases eq : x = 0 <;> simp_all; omega
   have rest : used xs <= (if x==0 then k else k-1) := by by_cases eq : x = 0 <;> simp_all; omega
   apply List.mem_flatMap.mpr
   refine ⟨x,List.mem_range.mpr ok.1,?_⟩
   have yes : (allows c v x && (x==0 || decide (k>0))) = true := by simpa [ok.2] using has
   simp only [yes,ite_true]
   exact List.mem_map.mpr ⟨xs,ih rest,rfl⟩
theorem columns_complete {rows : List Constraint} {caps : List (Nat × Nat)} {cs : List (List Nat)}
 (fit : List.Forall₂ (fun vk c => c ∈ a9 vk.1 rows vk.2) caps cs) :
   cs ∈ z8 rows caps := by
 induction fit with
 | nil => simp [z8]
 | cons ok _ ih =>
   exact List.mem_flatMap.mpr ⟨_,ok,List.mem_map.mpr ⟨_,ih,rfl⟩⟩
theorem completed_cover {caps arcs seed slack extra cs}
 (size : extra <= slack)
 (fits : List.Forall₂ (fun vk c => c ∈ a9 vk.1 (seed ++ List.replicate extra Constraint.empty) vk.2) caps cs)
 (arcsOk : zG arcs cs = true) (bits : zL (seed.length+extra) cs = true) :
   cs ∈ e5 caps arcs seed slack := by
 apply List.mem_flatMap.mpr
 refine ⟨extra,List.mem_range.mpr (by omega),List.mem_filter.mpr ⟨columns_complete fits,?_⟩⟩
 simpa [arcsOk] using bits
end Target.Producer
namespace Target.Producer
open Group4
open CutCheck
open Target
open ProducerOrder
theorem insertPair_perm (x : Pair) (ps : List Pair) : (wG x ps).Perm (x::ps) := by
 induction ps with
 | nil => exact .refl _
 | cons y ys ih =>
   unfold wG
   split
   · exact .refl _
   · exact (List.Perm.cons y ih).trans (List.Perm.swap _ _ _)
theorem f6 (ps : List Pair) : (vU ps).Perm ps := by
 induction ps with
 | nil => exact .refl _
 | cons x tail ih => exact (insertPair_perm x (vU tail)).trans (List.Perm.cons x ih)
open Finset
theorem feasible_sound (seeds : List Nat) (U : Finset Nat) (budget : Nat) (bound : U.card <= budget)
   (joins : ∀ w ∈ U,∃ a ∈ seeds.toFinset ∪ U,∃ b ∈ seeds.toFinset ∪ U,a<w /\ b<w /\ a ||| b = w) :
   ∀ fuel known,known.Nodup -> known.toFinset ⊆ U -> v4 seeds budget fuel known = true := by
 intro fuel
 induction fuel with
 | zero =>
   intro known nd sub
   apply decide_eq_true
   rw [←List.toFinset_card_of_nodup nd]
   exact (card_le_card sub).trans bound
 | succ fuel ih =>
   intro known nd sub
   unfold v4
   apply Bool.and_eq_true_iff.mpr
   constructor
   · apply decide_eq_true
     rw [←List.toFinset_card_of_nodup nd]
     exact (card_le_card sub).trans bound
   · split
     next => rfl
     next w eq =>
       have hw : w ∈ known := List.mem_of_find?_eq_some eq
       obtain ⟨a,ma,b,mb,la,lb,val⟩ := joins w (sub (List.mem_toFinset.mpr hw))
       have aw : a ||| w = w := by rw [←val,←Nat.or_assoc,Nat.or_self]
       have bw : b ||| w = w := by rw [←val,Nat.or_left_comm b a b,Nat.or_self]
       have sa : a ∈ zV w := List.mem_filter.mpr ⟨List.mem_range.mpr la,beq_iff_eq.mpr aw⟩
       have sb : b ∈ zV w := List.mem_filter.mpr ⟨List.mem_range.mpr lb,beq_iff_eq.mpr bw⟩
       apply List.any_eq_true.mpr
       refine ⟨a,sa,List.any_eq_true.mpr ⟨b,sb,Bool.and_eq_true_iff.mpr ⟨beq_iff_eq.mpr val,?_⟩⟩⟩
       apply ih _ (List.nodup_dedup _)
       intro x hx
       obtain ⟨mem,off⟩ := List.mem_filter.mp (List.mem_dedup.mp (List.mem_toFinset.mp hx))
       have notSeed : x ∉ seeds.toFinset := by
         intro on
         have yes := List.contains_iff_mem.mpr (List.mem_toFinset.mp on)
         change (!seeds.contains x) = true at off
         rw [yes] at off
         contradiction
       rcases List.mem_cons.mp mem with e | rest
       · exact e ▸ (mem_union.mp ma).resolve_left (e ▸ notSeed)
       rcases List.mem_cons.mp rest with e | rem
       · exact e ▸ (mem_union.mp mb).resolve_left (e ▸ notSeed)
       · exact sub (List.mem_toFinset.mpr rem)
end Target.Producer
namespace Target.Producer
open Group4
open Fanout Finset ProducerEnd
variable {N : Nat} {D : OrderedCircuit N} (S : D.Sparse)
def yO (x g : Fin N) : Prop :=
 D.isOr g = false /\ ∃ p ∈ D.parents g,D.value {x} p = true
theorem fD {x g : Fin N} (hit : yO (D:=D) x g) : g ∉ D.input := by
 intro inp
 obtain ⟨_,p,mem,_⟩ := hit
 simp [D.inputParents g inp] at mem
theorem countsRaw (T : Finset (Fin N)) {slack : Nat} (sat : S.excess <= T.card + slack)
 (forks : ∀ t ∈ T,2 ≤ D.outdeg t) {x : Fin N} (inp : x ∈ D.input) (gates : Finset (Fin N))
 (hit : ∀ g ∈ gates,yO (D:=D) x g) :
   gates.card <= 1+(S.active x ∩ T).card + slack := by
 classical
 let A := S.active x
 let J := gates ∩ A
 let L := qO D.parents A
 have meets (g : Fin N) (mem : g ∈ J) :
     g ∈ (S.active x).erase x /\ 2 <= (D.parents g ∩ S.active x).card := by
   obtain ⟨mg,inside⟩ := mem_inter.mp mem
   have h := hit g mg
   have notInput := fD h
   have neq : g ≠ x := fun eq => notInput (eq ▸ inp)
   have on := S.active_eq.mp inside
   rw [D.gateValue _ _ notInput] at on
   have all : D.parents g ⊆ S.active x := by
     simp [h.1] at on
     intro p mp
     exact S.active_eq.mpr (on p mp)
   exact ⟨mem_erase.mpr ⟨neq,inside⟩,by rw [Finset.inter_eq_left.mpr all,D.parentsCard _ notInput]⟩
 have budget := joinsAndBoundary S T sat forks inp J meets
 have leaves : gates \ A ⊆ L := by
   intro g mg
   obtain ⟨atG,off⟩ := mem_sdiff.mp mg
   obtain ⟨_,p,mp,on⟩ := hit g atG
   simpa [L,qO] using (show g ∉ A /\ ∃ p ∈ A,p ∈ D.parents g from ⟨off,p,S.active_eq.mpr on,mp⟩)
 have less := card_le_card leaves
 have total := Finset.card_sdiff_add_card_inter gates A
 change L.card + (gates ∩ A).card <= _ at budget
 omega
theorem unbranchRaw {x g w : Fin N} (inp : x ∈ D.input) (exit : D.AndExit x w)
   (hit : yO (D:=D) x g) : g=w := by
 obtain ⟨op,p,mp,on⟩ := hit
 have path := (D.unbranch_singleton inp exit p).mp on
 rcases D.end_or_follow (D.end_spec x) p path with last|⟨q,mq⟩
 · rw [last] at mp
   exact D.unique_user exit.1 mp
 · have eq := D.unique_user mq.1 mp
   rw [eq,mq.2] at op
   contradiction
theorem countsUnbranch {x w : Fin N} (inp : x ∈ D.input) (exit : D.AndExit x w)
   (gs : Finset (Fin N)) (h : ∀ g ∈ gs,yO (D:=D) x g) : gs.card ≤ 1 := by
 have sub : gs ⊆ {w} := by intro g mem;simpa using unbranchRaw inp exit (h g mem)
 simpa using Finset.card_le_card sub
end Target.Producer
namespace Target.Producer
open Group4
open Fanout Finset ProducerEnd
variable {N : Nat} {D : OrderedCircuit N} (S : D.Sparse)
def e6 (x y : Fin N) : Prop := D.value {x} (D.endWire y)=true
theorem activeAfter {x : Fin N} (inp : x ∈ D.input) (w : Fin N) (on : w ∈ S.active x) :
   D.orPath x w \/ D.endWire x <= w := by
 induction w using (measure (fun y : Fin N => y.val)).wf.induction with
 | h w ih =>
   by_cases eq : w=x
   · exact Or.inl (eq ▸ .refl)
   obtain ⟨p,mem⟩ := S.active_parent inp w on eq
   obtain ⟨mp,act⟩ := mem_inter.mp mem
   rcases ih p (D.earlier mp) act with path | le
   · rcases D.end_or_follow (D.end_spec x) p path with eqEnd|⟨g,hg⟩
     · exact Or.inr (eqEnd ▸ (D.earlier mp).le)
     · exact Or.inl (path.tail ((D.unique_user hg.1 mp) ▸ hg))
   · exact Or.inr (le.trans (D.earlier mp).le)
include S in
theorem triggerOrder {x y : Fin N} (inp : x ∈ D.input)
   (on : e6 (D:=D) x y) : D.endWire x <= D.endWire y := by
 rcases activeAfter S inp _ (S.active_eq.mpr on) with path|le
 · exact le_of_eq (D.paths_join_at_end path (D.end_spec y).1)
 · exact le
theorem triggerTrans {x y z : Fin N} (xy : e6 (D:=D) x y) (yz : e6 (D:=D) y z) :
   e6 (D:=D) x z := by
 by_cases path : D.orPath y (D.endWire z)
 · have eq := D.paths_join_at_end path (D.end_spec z).1
   simpa [e6,←eq] using xy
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
 (v,w) ∈ aB n g z u ↔ v<n /\ w<n /\ v ≠ w /\ u.testBit v=false ∧
     wN n g z u v w = true := by
 simp only [aB,List.mem_flatMap,List.mem_filterMap,List.mem_range]
 constructor
 · rintro ⟨a,ha,b,hb,entry⟩
   split at entry
   next hit =>
     obtain ⟨rfl,rfl⟩ : a=v /\ b=w := by simpa using entry
     have good := hit
     simp only [Bool.and_eq_true,bne_iff_ne,Bool.not_eq_true'] at good
     exact ⟨ha,hb,good.1.1,good.1.2,good.2⟩
   next => contradiction
 · rintro ⟨ha,hb,ne,un,eligible⟩
   exact ⟨v,ha,w,hb,by simp [ne,un,eligible]⟩
variable {N : Nat} {D : OrderedCircuit N} {S : D.Sparse} (K : Realization S)
abbrev wC (a : K.Class) := S.Branch (K.numbered.classWire a)
abbrev aI (a b : K.Class) := e6 (D:=D) (K.numbered.classWire a) (K.numbered.classWire b)
theorem y5 {v : K.Class} : K.numbered.unbranchMask.testBit v.val = false ↔ wC K v := by
 classical
 have bit := K.numbered.unbranch_mask_bit v
 cases h : K.numbered.unbranchMask.testBit v.val <;> simp_all [wC]
theorem eligible {a b : K.Class} (branch : wC K b) (act : aI K a b) :
 wN (classes K.matching).length (q5 K.matching true) (q5 K.matching false)
     K.numbered.unbranchMask a.val b.val = true := by
 have un : (!K.numbered.unbranchMask.testBit b.val) = true := by
   simp [(y5 K).mpr branch]
 apply Bool.and_eq_true_iff.mpr ⟨un,List.all_eq_true.mpr ?_⟩
 intro j mem
 let t : K.Class := ⟨j,List.mem_range.mp mem⟩
 by_cases on : vJ (q5 K.matching true) b.val j=true
 · have edge := (K.numbered.graph_bit b t).mp (K.forced_arc_correct (w:=t) on)
   have dom : K.numbered.classAdj a t :=
     S.support_dominates (K.numbered.classWire_raw b) act _ edge
   have ne : a.val ≠ j := by
     intro h
     have eq : a=t := Fin.ext h
     exact S.not_loop (K.numbered.classWire_raw a) (eq ▸ dom)
   have off : vJ (q5 K.matching false) a.val j = false := by
     apply Bool.eq_false_iff.mpr
     intro z
     have h := K.forced_arc_correct (label:=false) (v:=a) (w:=t) z
     rw [(K.numbered.graph_bit a t).mpr dom] at h
     contradiction
   simp [on,a5,ne,off]
 · simp [on]
noncomputable def q3 : Arcs := by
 classical
 let n := (classes K.matching).length
 exact (aB n (q5 K.matching true) (q5 K.matching false) K.numbered.unbranchMask).filter fun (v,w) =>
  if vi : v<n then if wi : w<n then decide (aI K ⟨v,vi⟩ ⟨w,wi⟩) else false else false
theorem wX {a b : K.Class} : (a.val,b.val) ∈ q3 K ↔
   a≠b /\ wC K a /\ wC K b /\ aI K a b := by
 classical
 simp only [q3,List.mem_filter,chance,dite_eq_left a.isLt,dite_eq_left b.isLt,decide_eq_true_eq]
 have ua := K.numbered.unbranch_mask_bit a
 have ub := K.numbered.unbranch_mask_bit b
 constructor
 · rintro ⟨⟨_,_,ne,un,el⟩,active⟩
   have notB := (Bool.and_eq_true_iff.mp el).1
   exact ⟨fun eq => ne (congrArg Fin.val eq),(y5 K).mp un,(y5 K).mp (by simpa using notB),active⟩
 · rintro ⟨ne,ba,bb,act⟩
   exact ⟨⟨a.isLt,b.isLt,fun eq => ne (Fin.ext eq),(y5 K).mpr ba,eligible K bb act⟩,act⟩
theorem z1 {v w : Nat} (h : (v,w) ∈ q3 K) :
   v < (classes K.matching).length /\ w < (classes K.matching).length := by
 obtain ⟨ch,_⟩ := List.mem_filter.mp h
 have bounds := chance.mp ch
 exact ⟨bounds.1,bounds.2.1⟩
theorem eC : q3 K ∈ options K.matching K.numbered.unbranchMask := by
 classical
 apply List.mem_filter.mpr
 constructor
 · exact List.mem_sublists.mpr (List.filter_sublist ..)
 · apply List.all_eq_true.mpr
   rintro ⟨v,w⟩ edge
   obtain ⟨vb,wb⟩ := z1 K edge
   let a : K.Class := ⟨v,vb⟩
   let b : K.Class := ⟨w,wb⟩
   obtain ⟨ne,ba,bb,act⟩ := (wX K (a:=a) (b:=b)).mp edge
   have slt {x y : K.Class} (h : aI K x y) (diff : x ≠ y) :
       D.endWire (K.numbered.classWire x) < D.endWire (K.numbered.classWire y) :=
     lt_of_le_of_ne (triggerOrder S (K.numbered.classWire_raw x) h)
       (fun eq => diff (K.numbered.classWire_end_injective eq))
   apply Bool.and_eq_true_iff.mpr
   constructor
   · simp only [Bool.not_eq_true',Bool.eq_false_iff]
     intro mem
     obtain ⟨_,_,_,other⟩ := (wX K (a:=b) (b:=a)).mp (List.contains_iff_mem.mp mem)
     exact (not_lt_of_ge (slt act ne).le) (slt other ne.symm)
   · apply List.all_eq_true.mpr
     rintro ⟨x,y⟩ elem
     by_cases eq : x=w
     · subst x
       obtain ⟨_,yb⟩ := z1 K elem
       let c : K.Class := ⟨y,yb⟩
       obtain ⟨diff,_,bc,second⟩ := (wX K (a:=b) (b:=c)).mp elem
       have neq : a ≠ c := by
         intro e
         exact (ne_of_lt ((slt act ne).trans (slt second diff))) (congrArg (fun t : K.Class => D.endWire (K.numbered.classWire t)) e)
       have secondHit := (wX K (a:=a) (b:=c)).mpr ⟨neq,ba,bc,triggerTrans act second⟩
       simpa using (List.contains_iff_mem.mpr secondHit)
     · simp [eq]
end Target.Producer
namespace Target.Producer
open Group4
open Fanout Finset CutCheck Target
variable {N : Nat} {D : OrderedCircuit N} {S : D.Sparse} (K : Realization S)
noncomputable def bS : Finset K.Class := by classical exact univ.filter (wC K)
noncomputable def zE : Finset (Fin N) := (bS K).image (D.endWire ∘ K.numbered.classWire)
theorem e1 {t : Fin N} (m : t ∈ zE K) : 2 <= D.outdeg t := by
 classical
 obtain ⟨v,vt,rfl⟩ := mem_image.mp m
 exact (mem_filter.mp vt).2
theorem bH (_bound : S.excess <= 6) : 6 <= (zE K).card + vH (classes K.matching).length K.numbered.unbranchMask := by
 classical
 let n := (classes K.matching).length
 let p (i : Nat) := !K.numbered.unbranchMask.testBit i
 let marks := (List.range n).filter p
 have eq : marks.toFinset = (bS K).image Fin.val := by
   ext i
   constructor
   · intro h
     have inR := List.mem_filter.mp (List.mem_toFinset.mp h : i ∈ marks)
     let q : K.Class := ⟨i,List.mem_range.mp inR.1⟩
     apply mem_image.mpr
     refine ⟨q,mem_filter.mpr ⟨mem_univ _,(y5 K).mp ?_⟩,rfl⟩
     simpa [p,q] using inR.2
   · intro h
     obtain ⟨q,m,rfl⟩ := mem_image.mp h
     apply List.mem_toFinset.mpr
     apply List.mem_filter.mpr
     exact ⟨List.mem_range.mpr q.isLt,by simp [p,(y5 K).mpr (mem_filter.mp m).2]⟩
 have nodup : marks.Nodup := (List.nodup_range (n:=n)).filter _
 have count : 6 <= yA n K.numbered.unbranchMask + vH n K.numbered.unbranchMask := by
   unfold vH
   omega
 change 6 <= (List.range n).countP p + vH (classes K.matching).length K.numbered.unbranchMask at count
 rw [List.countP_eq_length_filter] at count
 change 6 <= marks.length + vH (classes K.matching).length K.numbered.unbranchMask at count
 rw [←List.toFinset_card_of_nodup nodup,eq,card_image_of_injective _ Fin.val_injective] at count
 simpa only [zE,card_image_of_injective _ K.numbered.classWire_end_injective] using count
theorem eP : ∀ r : Fin 6,∃ c : Fin 6,
   v8 r.val c.val = true := by decide +kernel
theorem eQ : ∀ c : Fin 6,∃ r : Fin 6,
   v8 r.val c.val = true := by decide +kernel
theorem fullNeighbors {N : Nat} {D : OrderedCircuit N} {S : D.Sparse}
   (K : Realization S) (a : K.Class) : ∃ b : K.Class,K.numbered.classAdj a b := by
 let v := K.classRaw a
 have eq : K.classIndex v = a := K.classIndex_raw a
 by_cases isRow : v.val < 6
 · let r : Fin 6 := ⟨v.val,isRow⟩
   have vr : v = Fin.castAdd 6 r := Fin.ext rfl
   obtain ⟨c,edge⟩ := eP r
   refine ⟨K.classIndex (Fin.natAdd 6 c),?_⟩
   rw [<- eq,vr]
   exact (K.class_adj_on_original _ _).mpr ((K.table_agreement r c).mpr edge)
 · let c : Fin 6 := ⟨v.val-6,by have := v.isLt;omega⟩
   have vc : v = Fin.natAdd 6 c := by
     apply Fin.ext
     simp [c]
     omega
   obtain ⟨r,edge⟩ := eQ c
   refine ⟨K.classIndex (Fin.castAdd 6 r),?_⟩
   rw [<- eq,vc]
   exact (K.class_adj_on_original _ _).mpr (S.adj_symm ((K.table_agreement r c).mpr edge))
theorem hasNeighbor (_cap : S.excess ≤ 6) (a : K.Class) : ∃ b : K.Class,K.numbered.classAdj a b :=
 fullNeighbors K a
theorem rowCapacity (cap : S.excess <= 6) (a : K.Class) (gates : Finset (Fin N))
 (hit : ∀ g ∈ gates,yO (D:=D) (K.numbered.classWire a) g) :
   gates.card <= qE (classes K.matching).length K.numbered.unbranchMask (q3 K) a.val := by
 classical
 by_cases ba : wC K a
 · let W : Finset K.Class := (bS K).filter fun b => aI K a b
   have same : S.active (K.numbered.classWire a) ∩ zE K = W.image (D.endWire ∘ K.numbered.classWire) := by
     ext w
     constructor
     · intro m
       obtain ⟨v,mv,rfl⟩ := mem_image.mp (mem_inter.mp m).2
       exact mem_image.mpr ⟨v,mem_filter.mpr ⟨mv,S.active_eq.mp (mem_inter.mp m).1⟩,rfl⟩
     · intro m
       obtain ⟨v,hv,rfl⟩ := mem_image.mp m
       obtain ⟨f,on⟩ := mem_filter.mp hv
       exact mem_inter.mpr ⟨S.active_eq.mpr on,mem_image.mpr ⟨v,f,rfl⟩⟩
   have within := countsRaw S (zE K) (cap.trans (bH K cap)) (fun _ h => e1 K h)
     (K.numbered.classWire_raw a) gates hit
   rw [same,card_image_of_injective _ K.numbered.classWire_end_injective] at within
   let ls := (q3 K).filter fun vw => vw.1==a.val
   have sub : (W.erase a).image (fun b => (a.val,b.val)) ⊆ ls.toFinset := by
     intro p h
     obtain ⟨b,hb,rfl⟩ := mem_image.mp h
     obtain ⟨ne,inW⟩ := mem_erase.mp hb
     obtain ⟨br,active⟩ := mem_filter.mp inW
     have arc := (wX K (a:=a) (b:=b)).mpr ⟨ne.symm,ba,(mem_filter.mp br).2,active⟩
     exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨arc,by simp⟩)
   have inject : Function.Injective (fun b : K.Class => (a.val,b.val)) := fun _ _ h => Fin.ext (congrArg Prod.snd h)
   have le := (card_le_card sub).trans ls.toFinset_card_le
   rw [card_image_of_injective _ inject] at le
   have compare : W.card <= (W.erase a).card+1 := by
     by_cases ha : a ∈ W <;> simp [ha,Finset.card_erase_of_mem]; omega
   unfold qE
   rw [(y5 K).mpr ba,List.countP_eq_length_filter]
   change gates.card <= 2 + vH (classes K.matching).length K.numbered.unbranchMask + ls.length
   omega
 · have no : K.numbered.unbranchMask.testBit a.val=true := (K.numbered.unbranch_mask_bit a).mpr ba
   have someNeighbor := hasNeighbor K cap a
   obtain ⟨b,adj⟩ := someNeighbor
   obtain ⟨e,ex⟩ := S.find_and_exit (K.numbered.classWire_raw a) ba (K.numbered.classWire_raw b) adj
   have le := countsUnbranch (K.numbered.classWire_raw a) ex gates hit
   simp [qE,no]
   omega
end Target.Producer
namespace Target.Producer
open Group4
open Fanout Finset CutCheck Target
variable {N : Nat} {D : OrderedCircuit N} {S : D.Sparse} (K : Realization S)
noncomputable def fO := (List.range (classes K.matching).length).map (qE (classes K.matching).length K.numbered.unbranchMask (q3 K))
theorem capAt (a : K.Class) : (fO K).getD a.val 0 =
  qE (classes K.matching).length K.numbered.unbranchMask (q3 K) a.val := by
 rw [List.getD_eq_getElem _ _ (by simp [fO])]
 simp [fO]
noncomputable def v7 (bound : S.excess <= 6) : Model (fO K) where
 side := qX S K.numbered.classWire
 opposite := aO S K.numbered.classWire
 capacity := aQ S K.numbered.classWire (fO K) (by
   intro v gs hit
   rw [capAt]
   apply rowCapacity K bound v gs
   intro g mem
   obtain ⟨p,h⟩ := hit g mem
   exact ⟨h.1,p,h.2.1,h.2.2.1⟩)
end Target.Producer
namespace Target.Producer
open Group4
open Target
open ProducerWire (packed bits raw pairWord sides sides_parents)
open Fanout
theorem fE (m : Finite.Matching) (b : Nat) :
   ProducerWire.physical m b = w0 m b := by
 apply Nat.eq_of_testBit_eq
 intro i
 apply Bool.eq_iff_iff.mpr
 rw [w0,CutCheck.rootMask_bit]
 simp only [ProducerWire.physical,packed,ProducerWire.bits_test,
   Bool.and_eq_true,decide_eq_true_eq]
 by_cases lt : i < 36
 · have sm : i / 6 < 6 := by omega
   simp [lt,Nat.mod_eq_of_lt sm]
 · simp [lt]
variable {N : Nat} {D : OrderedCircuit N} {S : D.Sparse} (K : Realization S)
theorem raw_known {g p : Fin N} (par : p ∈ D.parents g) (op : D.isOr g = false)
 (b : Nat) (bs : ∀ q : K.Class,b.testBit q.val = D.value {K.numbered.classWire q} p) :
 raw K p = w0 K.matching b :=
 (ProducerWire.raw_of_mask K par op b bs).trans (fE _ _)
theorem packed_nonzero (f : Fin 6 -> Fin 6 -> Bool) :
   packed f ≠ 0 ↔ ∃ r c,f r c = true := by
 constructor
 · contrapose!
   intro none
   have eq : f = fun _ _ => false := by funext r c;simpa using none r c
   rw [eq]
   exact ProducerWire.packed_zero
 · rintro ⟨r,c,yes⟩ no
   let k := 6*r.val+c.val
   have bit := congrArg (fun n : Nat => n.testBit k) no
   have bound : k < 36 := by dsimp [k];omega
   have rr : (⟨k/6 % 6,Nat.mod_lt _ (by decide)⟩ : Fin 6) = r := by ext;dsimp [k];omega
   have cc : (⟨k % 6,Nat.mod_lt _ (by decide)⟩ : Fin 6) = c := by ext;dsimp [k];omega
   simp only [packed,ProducerWire.bits_test,Nat.zero_testBit,bound,
     decide_true,Bool.true_and,rr,cc,yes] at bit
   contradiction
theorem dJ {g p : Fin N} (par : p ∈ D.parents g) (op : D.isOr g = false) :
   raw K p ≠ 0 ↔ ∃ q : K.Class,D.value {K.numbered.classWire q} p = true := by
 rw [raw,packed_nonzero]
 constructor
 · rintro ⟨r,c,on⟩
   simp only [Bool.or_eq_true] at on
   rcases on with a | b
   · exact ⟨_,(ProducerWire.parent_class_value K par op (Fin.castAdd 6 r)).symm.trans a⟩
   · exact ⟨_,(ProducerWire.parent_class_value K par op (Fin.natAdd 6 c)).symm.trans b⟩
 · rintro ⟨q,on⟩
   let j := K.classRaw q
   have val : D.value {K.wire j} p = true := on
   by_cases lt : j.val < 6
   · let r := (⟨j.val,lt⟩ : Fin 6)
     have e : Fin.castAdd 6 r = j := Fin.ext rfl
     exact ⟨r,0,Bool.or_eq_true_iff.mpr (Or.inl (by simpa [Realization.row,e] using val))⟩
   · let c := (⟨j.val-6,by have := j.isLt;omega⟩ : Fin 6)
     have e : Fin.natAdd 6 c = j := by apply Fin.ext;simp [c];omega
     refine ⟨0,c,Bool.or_eq_true_iff.mpr (Or.inr ?_)⟩
     change D.value {K.wire (Fin.natAdd 6 c)} p = true
     rw [e]
     exact val
theorem vQ (g : Fin N) :
   g ∈ ProducerWire.producers K ↔ ∃ q : K.Class,yO (D:=D) (K.numbered.classWire q) g := by
 simp only [ProducerWire.producers,Finset.mem_filter,Finset.mem_univ,true_and]
 constructor
 · rintro ⟨gate,op,h⟩
   have pr := sides_parents K gate
   rcases h with h | h
   · have hp : (sides K g).1 ∈ D.parents g := by rw [pr];simp
     obtain ⟨q,on⟩ := (dJ K hp op).mp h
     exact ⟨q,op,_,hp,on⟩
   · have hp : (sides K g).2 ∈ D.parents g := by rw [pr];simp
     obtain ⟨q,on⟩ := (dJ K hp op).mp h
     exact ⟨q,op,_,hp,on⟩
 · rintro ⟨q,h⟩
   have gate := fD h
   obtain ⟨op,p,hp,on⟩ := h
   have nz := (dJ K hp op).mpr ⟨q,on⟩
   refine ⟨gate,op,?_⟩
   rw [sides_parents K gate] at hp
   simp only [Finset.mem_insert,Finset.mem_singleton] at hp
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
 if qZ D g lr.1 = o then lr.1 else lr.2
theorem qV {g : Fin N} (inp : g ∉ D.input) (o : Bool) :
 chosen K g o ∈ D.parents g /\ qZ D g (chosen K g o) = o ∧
   chosen K g (!o) ≠ chosen K g o /\ D.parents g = {chosen K g o,chosen K g (!o)} := by
 classical
 let a := (sides K g).1
 let b := (sides K g).2
 have pars : D.parents g={a,b} := sides_parents K inp
 have diff : a ≠ b := by
   intro eq
   have count := D.parentsCard g inp
   simp [pars,eq] at count
 have wa : a ∈ D.parents g := by rw [pars];simp
 have wb : b ∈ D.parents g := by rw [pars];simp
 have color := z3 (D:=D) wa wb diff
 change (if qZ D g a = o then a else b) ∈ D.parents g /\ _
 cases x : qZ D g a <;> cases o <;>
   simp [chosen,←show (sides K g).1=a from rfl,←show (sides K g).2=b from rfl] at *
 all_goals simp_all [Finset.pair_comm]
 all_goals exact fun e => diff e.symm
theorem pure_eq {g : Fin N} (inp : g ∉ D.input) (op : D.isOr g=false) (v : K.Class) (o : Bool) :
 qX S K.numbered.classWire g.val v.val o = true ↔
 D.value {K.numbered.classWire v} (chosen K g o)=true ∧
     D.value {K.numbered.classWire v} (chosen K g (!o))=false := by
 rw [qK]
 have ⟨pa,ca,ne,parents⟩ := qV K inp o
 have ⟨pb,cb,_,_⟩ := qV K inp (!o)
 constructor
 · rintro ⟨p,h,code⟩
   have mem := h.2.1
   rw [parents,Finset.mem_insert,Finset.mem_singleton] at mem
   have eq : p=chosen K g o := mem.resolve_right (by intro e;rw [e,cb] at code;cases o <;> contradiction)
   subst p
   exact ⟨h.2.2.1,h.2.2.2 _ pb ne⟩
 · rintro ⟨yes,no⟩
   refine ⟨_,⟨op,pa,yes,?_⟩,ca⟩
   intro p mem diff
   rw [parents,Finset.mem_insert,Finset.mem_singleton] at mem
   exact (mem.resolve_left diff) ▸ no
def zF (a b : Bool) : Nat := (if a then 1 else 0) + (if b then 2 else 0)
noncomputable def label (g : Fin N × Bool) (v : K.Class) : Nat :=
 zF (D.value {K.numbered.classWire v} (chosen K g.1 g.2))
   (D.value {K.numbered.classWire v} (chosen K g.1 (!g.2)))
theorem vK (g : Fin N × Bool) (v : K.Class) :
 (label K g v).testBit 0 = D.value {K.numbered.classWire v} (chosen K g.1 g.2) ∧
   (label K g v).testBit 1 = D.value {K.numbered.classWire v} (chosen K g.1 (!g.2)) /\ label K g v < 4 := by
 unfold label
 cases D.value {K.numbered.classWire v} (chosen K g.1 g.2) <;>
   cases D.value {K.numbered.classWire v} (chosen K g.1 (!g.2)) <;> decide
theorem zX {g : Fin N} (inp : g ∉ D.input) (op : D.isOr g=false) (v : K.Class) (o : Bool) :
 (qX S K.numbered.classWire g.val v.val o = true ↔ label K (g,o) v = 1) ∧
   (qX S K.numbered.classWire g.val v.val (!o) = true ↔ label K (g,o) v = 2) := by
 rw [pure_eq K inp op v o,pure_eq K inp op v (!o)]
 simp only [Bool.not_not,label]
 cases D.value {K.numbered.classWire v} (chosen K g o) <;>
   cases D.value {K.numbered.classWire v} (chosen K g (!o)) <;> decide
theorem eR {g : Fin N × Bool} (inp : g.1 ∉ D.input) (op : D.isOr g.1=false) (v : K.Class) :
   label K g v ≠ 0 ↔ yO (D:=D) (K.numbered.classWire v) g.1 := by
 obtain ⟨pl,_,_,ps⟩ := qV K inp g.2
 unfold yO label
 simp only [op,true_and,ps,Finset.mem_insert,Finset.mem_singleton]
 constructor
 · intro h
   by_cases l : D.value {K.numbered.classWire v} (chosen K g.1 g.2)=true
   · exact ⟨_,Or.inl rfl,l⟩
   · refine ⟨_,Or.inr rfl,?_⟩
     cases r : D.value {K.numbered.classWire v} (chosen K g.1 (!g.2)) <;> simp_all [zF]
 · rintro ⟨p,eq,on⟩
   rcases eq with rfl|rfl <;> simp [zF,on]
theorem inherited {b : Nat} {v : K.Class} {g : Fin N} {p : Fin N}
 (par : p ∈ D.parents g) (op : D.isOr g=false)
 (base : ∀ a : K.Class,b.testBit a.val = true -> D.value {K.numbered.classWire a} p = true)
 (yes : (yM (classes K.matching).length (q3 K) b).testBit v.val=true) :
   D.value {K.numbered.classWire v} p = true := by
 rcases Bool.or_eq_true_iff.mp (by simpa only [yM,Nat.testBit_or] using yes) with own|prev
 · exact base v own
 · obtain ⟨_,matchAny⟩ := rootMask_bit.mp prev
   obtain ⟨⟨i,j⟩,arc,hit⟩ := List.any_eq_true.mp matchAny
   obtain ⟨src,hitTarget⟩ := Bool.and_eq_true_iff.mp hit
   have iv : i=v.val := beq_iff_eq.mp src
   subst i
   let w : K.Class := ⟨j,(z1 K arc).2⟩
   have activation := ((wX K (a:=v) (b:=w)).mp arc).2.2.2
   exact ProducerEnd.singletonHeredity activation par op (base w hitTarget)
theorem rowAllows {g : Fin N} (inp : g ∉ D.input) (op : D.isOr g=false)
 {u : Bool} {bound : S.excess <= 6} {c : Cut} (h : Paints (v7 K bound) c g.val u) (v : K.Class) :
   allows (eE (classes K.matching).length (q3 K) c) v.val (label K (g,u) v) = true := by
 let n := (classes K.matching).length
 have p1 (w : K.Class) (p : c.posA.testBit w.val = true) : label K (g,u) w=1 :=
   (zX K inp op w u).1.mp (h.left _ p)
 have p2 (w : K.Class) (p : c.posB.testBit w.val = true) : label K (g,u) w=2 :=
   (zX K inp op w u).2.mp (h.right _ p)
 have left (p : (yM n (q3 K) c.posA).testBit v.val = true) :
     (label K (g,u) v).testBit 0 = true := by
   rw [(vK K (g,u) v).1]
   apply inherited K (qV K inp u).1 op _ p
   intro w hw
   rw [←(vK K (g,u) w).1,p1 w hw]
   decide
 have right (p : (yM n (q3 K) c.posB).testBit v.val = true) :
     (label K (g,u) v).testBit 1 = true := by
   rw [(vK K (g,u) v).2.1]
   apply inherited K (qV K inp (!u)).1 op _ p
   intro w hw
   rw [←(vK K (g,u) w).2.1,p2 w hw]
   decide
 have nl (p : c.negA.testBit v.val = true) : label K (g,u) v ≠ 1 := by
   intro eq
   have y := (zX K inp op v u).1.mpr eq
   exact Bool.false_ne_true ((h.forbidsLeft _ p).symm.trans y)
 have nr (p : c.negB.testBit v.val = true) : label K (g,u) v ≠ 2 := by
   intro eq
   exact Bool.false_ne_true ((h.forbidsRight _ p).symm.trans ((zX K inp op v u).2.mpr eq))
 simp only [allows,eE,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',beq_iff_eq,bne_iff_ne]
 simp only [n] at left right
 grind
end Target.Producer
namespace Target.Producer
open Group4
open Fanout Finset CutCheck Target ProducerWire ProducerOrder
variable {N : Nat} {D : OrderedCircuit N} {S : D.Sparse} (K : Realization S)
noncomputable def qJ (rs : List (Fin N × Bool)) : List (List Nat) :=
 List.ofFn (fun v : K.Class => rs.map fun g => label K g v)
theorem cF (rs : List (Fin N × Bool)) (v : K.Class) :
  (qJ K rs).getD v.val [] = rs.map (fun g => label K g v) := by
 rw [List.getD_eq_getElem _ _ (by simp [qJ])]
 simp [qJ]
theorem a6 (rs : List (Fin N × Bool)) (v : K.Class) (j : Fin rs.length) :
  ((qJ K rs).getD v.val []).getD j.val 0 = label K rs[j.val] v := by
 rw [cF,List.getD_eq_getElem _ _ (by simp)]
 simp
theorem aU (rs : List (Fin N × Bool)) : ((qJ K rs).head?.getD []).length = rs.length := by
 have pos := (K.classIndex 0).isLt
 have n0 : 0 < (classes K.matching).length := by omega
 have e := cF K rs ⟨0,n0⟩
 simpa [List.getD_eq_getElem?_getD,List.head?_eq_getElem?] using congrArg List.length e
end Target.Producer
namespace Target.Producer
open Group4
open Fanout CutCheck Target ProducerWire ProducerEnd
theorem labelSubset (a b c d : Bool) (ac : a = true -> c = true) (bd : b = true -> d = true) :
  zF a b &&& zF c d = zF a b := by
 revert a b c d
 decide +kernel
variable {N : Nat} {D : OrderedCircuit N} {S : D.Sparse} (K : Realization S)
theorem matrices_arcs (rs : List (Fin N × Bool)) (valid : ∀ g ∈ rs,g.1 ∈ producers K) :
   zG (q3 K) (qJ K rs) = true := by
 apply List.all_eq_true.mpr
 rintro ⟨i,j⟩ arc
 let a : K.Class := ⟨i,(z1 K arc).1⟩
 let b : K.Class := ⟨j,(z1 K arc).2⟩
 have act := ((wX K (a:=a) (b:=b)).mp arc).2.2.2
 change (((qJ K rs).getD b.val []).zip ((qJ K rs).getD a.val [])).all _ = true
 rw [cF,cF]
 induction rs with
 | nil => simp
 | cons gate yK ih =>
   have mem := valid gate (by simp)
   obtain ⟨inp,op,_⟩ := (Finset.mem_filter.mp mem).2
   have one := singletonHeredity act (qV K inp gate.2).1 op
   have two := singletonHeredity act (qV K inp (!gate.2)).1 op
   have step : label K gate b &&& label K gate a = label K gate b := labelSubset _ _ _ _ one two
   have rest := ih (fun g hg => valid g (by simp [hg]))
   simp [step,rest]
theorem fH (rs : List (Fin N × Bool)) (valid : ∀ g ∈ rs,g.1 ∈ producers K) :
   zL rs.length (qJ K rs) = true := by
 apply List.all_eq_true.mpr
 intro j hj
 have hj' := List.mem_range.mp hj
 let gate := rs[j]'hj'
 have mem : gate.1 ∈ producers K := valid gate (List.getElem_mem hj')
 obtain ⟨q,hq⟩ := (vQ K gate.1).mp mem
 have inp := fD hq
 obtain ⟨_,p,par,yes⟩ := hq
 have pair := (qV K inp gate.2).2.2.2
 rw [pair,Finset.mem_insert,Finset.mem_singleton] at par
 let col := rs.map fun g => label K g q
 have isin : col ∈ qJ K rs := List.mem_ofFn.mpr ⟨q,rfl⟩
 apply List.any_eq_true.mpr
 refine ⟨col,isin,?_⟩
 have elem : col.getD j 0 = label K gate q := by
   rw [List.getD_eq_getElem _ _ (by simpa [col] using hj')]
   simp [col,gate]
 rw [elem]
 apply bne_iff_ne.mpr
 intro zero
 rcases par with left | right
 · rw [left] at yes
   have e := (vK K gate q).1
   rw [yes,zero] at e
   cases e
 · rw [right] at yes
   have e := (vK K gate q).2.1
   rw [yes,zero] at e
   cases e
end Target.Producer
namespace Target.Producer
open Group4
open Fanout Finset CutCheck Target ProducerWire
variable {N : Nat} {D : OrderedCircuit N} {S : D.Sparse} (K : Realization S)
theorem used_filter {A : Type} (f : A -> Nat) (xs : List A) : used (xs.map f) = (xs.filter (fun a => f a != 0)).length := by
 induction xs with
 | nil => rfl
 | cons a xs ih =>
   by_cases zero : f a=0 <;> simp [used,zero,ih,Nat.add_comm]
theorem used_append (xs ys : List Nat) : used (xs++ys)=used xs+used ys := by
 induction xs with
 | nil => simp [used]
 | cons a xs ih => simp [used,ih,Nat.add_assoc]
theorem columnCap (bound : S.excess <= 6) (rs : List (Fin N × Bool))
 (nd : (rs.map Prod.fst).Nodup) (prods : ∀ g ∈ rs,g.1 ∈ producers K) (v : K.Class) :
  used (rs.map (fun g => label K g v)) <= qE (classes K.matching).length K.numbered.unbranchMask (q3 K) v.val := by
 classical
 let ls := (rs.filter (fun g => label K g v != 0)).map Prod.fst
 have unique : ls.Nodup := nd.sublist (List.filter_sublist.map Prod.fst)
 have good (g : Fin N) (mem : g ∈ ls.toFinset) : yO (D:=D) (K.numbered.classWire v) g := by
  obtain ⟨p,hit,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp mem : g ∈ ls)
  obtain ⟨mr,on⟩ := List.mem_filter.mp hit
  obtain ⟨ni,op,_⟩ := (Finset.mem_filter.mp (prods p mr)).2
  exact (eR K ni op v).mp (bne_iff_ne.mp on)
 have h := rowCapacity K bound v ls.toFinset good
 rw [List.toFinset_card_of_nodup unique] at h
 simpa [used_filter,ls] using h
def zW (c : Constraint) (v : Nat) : Bool := (c.posL ||| c.posR).testBit v
theorem payment (v : Nat) {ts : List Constraint} {xs : List Nat}
 (ok : List.Forall₂ (fun t x => allows t v x = true) ts xs) :
   demand ts v <= used xs := by
 induction ok with
 | nil => simp [demand,used]
 | @cons a x as xs hit rest ih =>
   have claim : zW a v = true -> x≠0 := by
     intro att zero
     subst x
     simp [allows] at hit
     simp [zW,Nat.testBit_or,hit] at att
   change (a::as).countP (fun c => zW c v) <= _
   simp only [List.countP_cons,used]
   change as.countP (fun c => zW c v) <= _ at ih
   by_cases empty : x=0
   · have no : zW a v=false := Bool.eq_false_iff.mpr (fun h => claim h empty)
     simp [no,empty,ih]
   · cases w : zW a v <;> simp [empty] <;> omega
theorem extraPaid (rs : List (Fin N × Bool)) (prods : ∀ g ∈ rs,g.1 ∈ producers K) :
   rs.length <= ((List.ofFn fun v : K.Class => used (rs.map (fun g => label K g v))) : List Nat).sum := by
 induction rs with
 | nil => simp [used]
 | cons g rs ih =>
   have pg := prods g List.mem_cons_self
   obtain ⟨v,hit⟩ := (vQ K _).mp pg
   obtain ⟨ni,op,_⟩ := (Finset.mem_filter.mp pg).2
   have nonzero := (eR K ni op v).mpr hit
   have old := ih (fun x h => prods x (List.mem_cons_of_mem _ h))
   simp only [List.length_cons,List.map_cons,used,List.sum_ofFn] at old ⊢
   rw [Finset.sum_add_distrib]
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
 sameGates : ((first ++ more).map Prod.fst).Perm (v5 K)
 producers : ∀ g ∈ first ++ more,g.1 ∈ ProducerWire.producers K
 painted : ∀ v : K.Class,
   List.Forall₂ (fun c g => allows (eE (classes K.matching).length (q3 K) c) v.val (label K g v)=true) cuts first
theorem roster {cap : S.excess <= 6} {cuts : List Cut} (ids : bL (v7 K cap) cuts)
   (inScope : ∀ c∈cuts,∃ v : K.Class,touches v.val c = true) : Nonempty (Roster K cuts) := by
 classical
 obtain ⟨code,separate,paint⟩ := ids
 have inGate (c : Cut) (mc : c ∈ cuts) :
     ∃ g : Fin N,g.val=(code c).1 /\ g∈producers K := by
   obtain ⟨v,took⟩ := inScope c mc
   have pa := (paint c mc).2
   have active : ∃ o,qX S K.numbered.classWire (code c).1 v.val o = true := by
     rcases Bool.or_eq_true_iff.mp (by simpa only [touches,Nat.testBit_or] using took) with l|r
     · exact ⟨_,pa.left _ l⟩
     · exact ⟨_,pa.right _ r⟩
   obtain ⟨o,h⟩ := active
   let g : Fin N := ⟨(code c).1,(wV S K.numbered.classWire h).1⟩
   obtain ⟨p,side,_⟩ := (qK S K.numbered.classWire g v o).mp h
   exact ⟨g,rfl,(vQ K _).mpr ⟨v,side.1,p,side.2.1,side.2.2.1⟩⟩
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
   obtain ⟨p,hit,rfl⟩ := List.mem_map.mp mem
   obtain ⟨c,mc,rfl⟩ := List.mem_map.mp hit
   exact (ident c mc).2
 let extras := ((producers K) \ gs.toFinset).sort (· <= ·)
 let longer := extras.map (fun g => (g,false))
 have allgs : (front++longer).map Prod.fst = gs++extras := by simp [gs,longer,Function.comp_def]
 have newMem (g : Fin N) : g∈extras ↔ g∈producers K /\ g∉gs := by simp [extras]
 have nd : (gs++extras).Nodup := by
   apply List.nodup_append.mpr
   exact ⟨distinct,Finset.sort_nodup _ _,fun x hx y hy eq => ((newMem _).mp hy).2 (eq ▸ hx)⟩
 have same : (gs++extras).Perm (v5 K) := by
   apply (List.perm_ext_iff_of_nodup nd (Finset.sort_nodup _ _)).mpr
   intro x
   simp only [List.mem_append,Finset.mem_sort,newMem]
   tauto
 refine ⟨⟨front,longer,allgs ▸ nd,allgs ▸ same,?_,?_⟩⟩
 · intro g m
   have hit := (same.mem_iff).mp (show g.1∈gs++extras by rw [←allgs];exact List.mem_map.mpr ⟨_,m,rfl⟩)
   simpa [v5] using hit
 · intro v
   apply List.forall₂_iff_get.mpr
   refine ⟨by simp [front],?_⟩
   intro i hi hr
   let c := cuts[i]
   have cm : c∈cuts := List.getElem_mem hi
   have p := (paint c cm).2
   have real := ident c cm
   obtain ⟨gate,op,_⟩ := (mem_filter.mp real.2).2
   have p' : Paints (v7 K cap) c (tag c).1.val (tag c).2 := real.1 ▸ p
   simpa [front,c] using rowAllows K gate op p' v
end Target.Producer
namespace Target.Producer
open Group4
open Fanout Finset CutCheck Target ProducerWire
variable {N : Nat} {D : OrderedCircuit N} {S : D.Sparse} (K : Realization S)
theorem noOverlapNat {a b : Nat} (h : ∀ i,a.testBit i=true -> b.testBit i=true -> False) :
   a &&& b = 0 := by
 apply Nat.eq_of_testBit_eq
 intro i
 simp only [Nat.testBit_and,Nat.zero_testBit]
 cases l : a.testBit i <;> cases r : b.testBit i <;> first | rfl | exact (h _ l r).elim
theorem price {qs : List Cut} (bound : S.excess <= 6) (r : Roster K qs) (v : K.Class) :
 demand (qs.map (eE (classes K.matching).length (q3 K))) v.val ≤
     qE (classes K.matching).length K.numbered.unbranchMask (q3 K) v.val := by
 have allowed := r.painted v
 have hp := payment v.val (List.forall₂_map_left_iff.mpr (List.forall₂_map_right_iff.mpr allowed) :
   List.Forall₂ (fun t x => allows t v.val x = true) (qs.map (eE _ _)) (r.first.map fun g => label K g v))
 have cap := columnCap K bound _ r.nodups r.producers v
 rw [List.map_append,used_append] at cap
 omega
theorem conflictsClear {cap : S.excess <= 6} {qs : List Cut} (ids : bL (v7 K cap) qs) :
 ((qs.map (eE (classes K.matching).length (q3 K))).any (fun t =>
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
     (base : ∀ i,pos.testBit i=true -> qX S K.numbered.classWire (code c).1 i o = true)
     (single : ∀ i,pure.testBit i=true -> qX S K.numbered.classWire (code c).1 i co = true)
     (opposite : co = !o) : yM n (q3 K) pos &&& pure = 0 := by
   apply noOverlapNat
   intro i inheritedI own
   have real := single i own
   obtain ⟨gi,vi⟩ := wV S K.numbered.classWire real
   let g : Fin N := ⟨(code c).1,gi⟩
   let v : K.Class := ⟨i,vi⟩
   obtain ⟨q,pureSide,_⟩ := (qK S K.numbered.classWire g v co).mp real
   have ni := fD (D:=D) (x:=K.numbered.classWire v) ⟨pureSide.1,q,pureSide.2.1,pureSide.2.2.1⟩
   have conj := (pure_eq K ni pureSide.1 v co).mp real
   have refute : D.value {K.numbered.classWire v} (chosen K g o)=false := by
     simpa [opposite] using conj.2
   have yep : D.value {K.numbered.classWire v} (chosen K g o)=true := by
     apply inherited K (qV K ni o).1 pureSide.1 _ inheritedI
     intro a hit
     exact ((pure_eq K ni pureSide.1 a o).mp (base a.val hit)).1
   exact Bool.false_ne_true (refute.symm.trans yep)
 have l := no c.posA c.posB _ _ h.left h.right rfl
 have r := no c.posB c.posA _ _ h.right h.left (by simp)
 simp [eE,n,l,r] at wrong
theorem fullBudgetGuard {qs : List Cut} (bound : S.excess <= 6) (r : Roster K qs) :
 (((List.range (classes K.matching).length).map (fun v => (v,qE (classes K.matching).length K.numbered.unbranchMask (q3 K) v))).any
     (fun (v,c) => demand (qs.map (eE (classes K.matching).length (q3 K))) v > c)) = false := by
 apply Bool.eq_false_iff.mpr
 intro wrong
 obtain ⟨_,inR,greater⟩ := List.any_eq_true.mp wrong
 obtain ⟨v,mem,rfl⟩ := List.mem_map.mp inR
 exact Nat.not_lt_of_ge (price K bound r ⟨v,List.mem_range.mp mem⟩) (of_decide_eq_true greater)
end Target.Producer
namespace Target.Producer
open Group4
open Fanout Finset CutCheck Target ProducerWire
variable {N : Nat} {D : OrderedCircuit N} {S : D.Sparse} (K : Realization S) {qs : List Cut}
noncomputable def bP {N : Nat} {D : OrderedCircuit N} {S : D.Sparse} (K : Realization S) :=
 (List.range (classes K.matching).length).map (fun v => (v,qE (classes K.matching).length K.numbered.unbranchMask (q3 K) v))
noncomputable def wY {N : Nat} {D : OrderedCircuit N} {S : D.Sparse} (K : Realization S) (qs : List Cut) :=
 qs.map (eE (classes K.matching).length (q3 K))
def clear {N : Nat} {D : OrderedCircuit N} {S : D.Sparse} (K : Realization S) (qs : List Cut) :=
 ((wY K qs).any (fun t => t.posL &&& t.pureR != 0 || t.posR &&& t.pureL != 0) ||
  (bP K).any (fun (v,c) => demand (wY K qs) v > c)) = false
theorem fitsFirst (R : Roster K qs) (v : K.Class) :
 List.Forall₂ (fun t x => x < 4 /\ allows t v.val x = true)
     (wY K qs) (R.first.map (fun g => label K g v)) := by
 have p := R.painted v
 apply List.forall₂_iff_get.mpr
 refine ⟨by simpa [wY] using p.length_eq,?_⟩
 intro i a b
 have iq : i < qs.length := by simpa [wY] using a
 have ir : i < R.first.length := by simpa using b
 have good := p.get iq ir
 simpa [wY] using And.intro (vK K R.first[i] v).2.2 good
theorem fitsMore (v : K.Class) (xs : List (Fin N × Bool)) :
 List.Forall₂ (fun t x => x < 4 /\ allows t v.val x = true)
     (List.replicate xs.length Constraint.empty) (xs.map (fun g => label K g v)) := by
 induction xs with
 | nil => exact .nil
 | cons g xs ih =>
   simp only [List.length_cons,List.replicate_succ,List.map_cons]
   apply List.Forall₂.cons _ ih
   exact ⟨(vK K g v).2.2,by simp [allows,Constraint.empty]⟩
theorem fV (R : Roster K qs) (bound : S.excess <= 6) :
 qJ K (R.first++R.more) ∈ e5 (bP K) (q3 K) (wY K qs)
     (((bP K).map (fun (v,c) => c - demand (wY K qs) v)).sum) := by
 let rs := R.first++R.more
 have lengths : qs.length = R.first.length := (R.painted (K.classIndex 0)).length_eq
 have cap (v : K.Class) := columnCap K bound rs R.nodups R.producers v
 have fee (v : K.Class) : demand (wY K qs) v.val <= used (R.first.map (fun g => label K g v)) :=
   payment v.val ((fitsFirst K R v).imp fun _ _ ⟨_,h⟩ => h)
 have vH (v : K.Class) : used (R.more.map (fun g => label K g v)) ≤
     qE (classes K.matching).length K.numbered.unbranchMask (q3 K) v.val - demand (wY K qs) v.val := by
   have total := cap v
   rw [show rs = R.first ++ R.more from rfl,List.map_append,used_append] at total
   have owed := fee v
   omega
 have slack_eq : ((bP K).map (fun (v,c) => c - demand (wY K qs) v)) =
     List.ofFn (fun v : K.Class => qE (classes K.matching).length K.numbered.unbranchMask (q3 K) v.val - demand (wY K qs) v.val) := by
   apply List.ext_getElem <;> simp [bP]
 have extra := extraPaid K R.more (fun g hg => R.producers g (by simp [hg]))
 apply completed_cover (extra := R.more.length)
 · rw [slack_eq,List.sum_ofFn]
   rw [List.sum_ofFn] at extra
   exact extra.trans (Finset.sum_le_sum (fun i _ => vH i))
 · apply List.forall₂_iff_get.mpr
   refine ⟨by simp [qJ,bP],?_⟩
   intro i h₁ h₂
   have hi : i < (classes K.matching).length := by simpa [bP] using h₁
   let v : K.Class := ⟨i,hi⟩
   have f := List.rel_append (fitsFirst K R v) (fitsMore K v R.more)
   have cf := column_complete f (k := qE (classes K.matching).length K.numbered.unbranchMask (q3 K) v.val)
     (by simpa [rs] using cap v)
   simpa [bP,qJ,rs,v] using cf
 · exact matrices_arcs K rs R.producers
 · simpa [wY,lengths,rs] using fH K rs R.producers
open OrderedCircuit
theorem pure_boundary (R : Roster K qs) (v : K.Class) :
 yR ((qJ K (R.first ++ R.more)).getD v.val []) ≤
     (qO D.parents (S.active (K.numbered.classWire v))).card := by
 classical
 let rs := R.first ++ R.more
 let keep (p : Fin N × Bool) := label K p v == 1 || label K p v == 2
 let ls := (rs.filter keep).map Prod.fst
 have unique : ls.Nodup := R.nodups.sublist (List.filter_sublist.map Prod.fst)
 have incl : ls.toFinset ⊆ qO D.parents (S.active (K.numbered.classWire v)) := by
   intro g hg
   obtain ⟨p,hp,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hg : g ∈ ls)
   obtain ⟨pr,yes⟩ := List.mem_filter.mp hp
   obtain ⟨ni,op,_⟩ := (mem_filter.mp (R.producers p pr)).2
   have lab := zX K ni op v p.2
   have side : ∃ o,qX S K.numbered.classWire p.1.val v.val o = true := by
     rcases Bool.or_eq_true_iff.mp yes with one | two
     · exact ⟨p.2,lab.1.mpr (beq_iff_eq.mp one)⟩
     · exact ⟨!p.2,lab.2.mpr (beq_iff_eq.mp two)⟩
   obtain ⟨o,ho⟩ := side
   obtain ⟨a,pa,_⟩ := (qK S K.numbered.classWire p.1 v o).mp ho
   exact S.onSide_boundary pa
 have bound := card_le_card incl
 rw [List.toFinset_card_of_nodup unique] at bound
 rw [cF,yR,List.countP_map,List.countP_eq_length_filter]
 simpa only [ls,rs,keep,Function.comp_def,List.length_map] using bound
theorem e3 (v : K.Class) (ba : wC K v) :
 (S.active (K.numbered.classWire v) ∩ zE K).card ≤
     1 + (q3 K).countP (fun vw => vw.1 == v.val) := by
 classical
 let W := (bS K).filter (aI K v)
 have same : S.active (K.numbered.classWire v) ∩ zE K = W.image (D.endWire ∘ K.numbered.classWire) := by
   ext w
   constructor
   · intro m
     obtain ⟨i,mi,rfl⟩ := mem_image.mp (mem_inter.mp m).2
     exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mi,S.active_eq.mp (mem_inter.mp m).1⟩,rfl⟩
   · intro m
     obtain ⟨i,hi,rfl⟩ := mem_image.mp m
     obtain ⟨f,on⟩ := mem_filter.mp hi
     exact mem_inter.mpr ⟨S.active_eq.mpr on,mem_image.mpr ⟨i,f,rfl⟩⟩
 let ls := (q3 K).filter fun vw => vw.1 == v.val
 have sub : (W.erase v).image (fun b => (v.val,b.val)) ⊆ ls.toFinset := by
   intro p h
   obtain ⟨b,hb,rfl⟩ := mem_image.mp h
   obtain ⟨ne,inW⟩ := mem_erase.mp hb
   obtain ⟨br,act⟩ := mem_filter.mp inW
   have edge := (wX K (a:=v) (b:=b)).mpr ⟨ne.symm,ba,(mem_filter.mp br).2,act⟩
   exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨edge,by simp⟩)
 have inj : Function.Injective (fun b : K.Class => (v.val,b.val)) := fun _ _ e => Fin.ext (congrArg Prod.snd e)
 have le := (card_le_card sub).trans ls.toFinset_card_le
 rw [card_image_of_injective _ inj] at le
 have compare : W.card <= (W.erase v).card+1 := by
   by_cases h : v ∈ W <;> simp [h,Finset.card_erase_of_mem]; omega
 rw [same,card_image_of_injective _ K.numbered.classWire_end_injective,List.countP_eq_length_filter]
 change W.card <= 1 + ls.length
 omega
theorem eW (R : Roster K qs) (cap : S.excess <= 6) (v : K.Class)
 (crit : dX (classes K.matching).length K.numbered.unbranchMask (q3 K) (qJ K (R.first ++ R.more)) v.val = true) :
 S.TightBoundary (K.numbered.classWire v) ∧
 ∑ w ∈ S.active (K.numbered.classWire v),(D.outdeg w - 1 - (if w ∈ zE K then 1 else 0)) =
     (zE K).card + vH (classes K.matching).length K.numbered.unbranchMask - (zE K).card := by
 classical
 obtain ⟨fork,enough⟩ := Bool.and_eq_true_iff.mp crit
 have off : K.numbered.unbranchMask.testBit v.val = false := by simpa using fork
 have bound := (of_decide_eq_true enough).trans (pure_boundary K R v)
 have ac := e3 K v ((y5 K).mp off)
 simp only [qE,off,Bool.false_eq_true,ite_false] at bound
 have sat := S.saturated_boundary (zE K) (S.active (K.numbered.classWire v) ∩ zE K)
   (cap.trans (bH K cap)) (fun _ h => e1 K h) (K.numbered.classWire_raw v)
   (Finset.Subset.rfl) (by omega)
 exact ⟨sat.1,sat.2.2⟩
theorem dQ (R : Roster K qs) {vs : List Nat} (scope : ∀ v ∈ vs,v < (classes K.matching).length)
 {g p : Fin N} (nonempty : vs ≠ [])
 (paint : ∀ (v : K.Class),v.val ∈ vs -> S.OnSide g (K.numbered.classWire v) p) :
 ∃ i : Fin (R.first ++ R.more).length,((R.first ++ R.more)[i.val]).1 = g ∧
     wQ vs (qJ K (R.first ++ R.more)) i.val = true := by
 classical
 let rs := R.first ++ R.more
 obtain ⟨v,hv⟩ := List.exists_mem_of_ne_nil vs nonempty
 let a : K.Class := ⟨v,scope v hv⟩
 have side := paint a hv
 have prod := (vQ K g).mpr ⟨a,side.1,p,side.2.1,side.2.2.1⟩
 have mem : g ∈ rs.map Prod.fst := R.sameGates.mem_iff.mpr (by simpa [v5] using prod)
 obtain ⟨w,hw,eq⟩ := List.mem_map.mp mem
 obtain ⟨i,hi⟩ := List.mem_iff_get.mp hw
 change rs[i.val] = w at hi
 refine ⟨i,(congrArg Prod.fst hi).trans eq,?_⟩
 obtain ⟨ni,op,_⟩ := (mem_filter.mp prod).2
 let color := qZ D g p
 have pure (v : K.Class) (mem : v.val ∈ vs) : qX S K.numbered.classWire g.val v.val color = true :=
   (qK S K.numbered.classWire g v color).mpr ⟨p,paint v mem,rfl⟩
 have test (v : Nat) (hv : v ∈ vs) : ((qJ K rs).getD v []).getD i.val 0 =
     (if color = w.2 then 1 else 2) := by
   let x : K.Class := ⟨v,scope v hv⟩
   change ((qJ K rs).getD x.val []).getD i.val 0 = _
   rw [a6,hi]
   have eqw : (g,w.2) = w := Prod.ext eq.symm rfl
   rw [←eqw]
   have pl := zX K ni op x w.2
   have pos := pure x hv
   by_cases c : color = w.2
   · simp [c,pl.1.mp (c ▸ pos)]
   · have co : color = !w.2 := (show ∀ a b : Bool,a ≠ b -> a = !b by decide) color w.2 c
     simpa only [ite_eq_right c] using pl.2.mp (co ▸ pos)
 unfold wQ
 apply List.any_eq_true.mpr
 refine ⟨if color=w.2 then 1 else 2,by split <;> simp,?_⟩
 exact List.all_eq_true.mpr (fun x hx => beq_iff_eq.mpr (test x hx))
theorem f7 (R : Roster K qs) (cap : S.excess <= 6) :
 yB (classes K.matching).length K.numbered.unbranchMask (q3 K)
     (qJ K (R.first ++ R.more)) = true := by
 classical
 let n := (classes K.matching).length
 let u := K.numbered.unbranchMask
 let rs := R.first ++ R.more
 let cols := qJ K rs
 apply List.all_eq_true.mpr
 intro s hs
 let vs := vY n u (q3 K) cols s
 apply Bool.or_eq_true_iff.mpr
 by_cases empty : vs = []
 · left;change vs.isEmpty = true;simp [empty]
 right
 change decide (∃ i : Fin (cols.head?.getD []).length,∃ j : Fin (cols.head?.getD []).length,i ≠ j /\ wQ vs cols i.val = true /\ wQ vs cols j.val = true) = true
 apply decide_eq_true
 have detail (v : Nat) (h : v ∈ vs) : v < n /\ dX n u (q3 K) cols v = true ∧
     qM n u (q3 K) v s = true := by
   obtain ⟨vr,p⟩ := List.mem_filter.mp h
   exact ⟨List.mem_range.mp vr,Bool.and_eq_true_iff.mp p⟩
 let indices : Finset K.Class := univ.filter (fun a => a.val ∈ vs)
 let X := indices.image K.numbered.classWire
 have inX (a : K.Class) (h : a.val ∈ vs) : K.numbered.classWire a ∈ X :=
   mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,h⟩)
 obtain ⟨v0,vh⟩ := List.exists_mem_of_ne_nil vs empty
 let a0 : K.Class := ⟨v0,(detail v0 vh).1⟩
 have nonempty : X.Nonempty := ⟨_,inX a0 vh⟩
 have input : ∀ x ∈ X,x ∈ D.input := by
   intro x h
   obtain ⟨a,_,rfl⟩ := mem_image.mp h
   exact K.numbered.classWire_raw a
 have info (a : K.Class) (h : a ∈ indices) :=
   eW K R cap a (detail _ (mem_filter.mp h).2).2.1
 have origin : ∃ p,2 ≤ D.outdeg p /\ ∀ x ∈ X,p ∈ S.active x /\ S.TightBoundary x := by
   by_cases extra : s = n
   · have sp : 0 < vH n u := by
       simpa [qM,extra] using (detail _ vh).2.2
     apply S.common_residual_branch (zE K) X (cap := (zE K).card + vH n u) (by omega)
       (cap.trans (bH K cap)) (fun _ h => e1 K h) nonempty
     intro x hx
     obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
     exact info a ha
   · have sb : s < n := by have := List.mem_range.mp hs;change s < n+1 at this;omega
     let j : K.Class := ⟨s,sb⟩
     have supported (a : K.Class) (h : a.val ∈ vs) :
         wC K j /\ aI K a j := by
       have src := (detail _ h).2.2
       simp only [qM,beq_iff_eq,extra,ite_false,Bool.or_eq_true,List.contains_iff_mem] at src
       rcases src with same | arc
       · have e : j = a := Fin.ext same
         subst a
         have ua := Bool.and_eq_true_iff.mp (detail _ h).2.1
         exact ⟨(y5 K).mp (by simpa using ua.1),S.own_end (K.numbered.classWire_raw j)⟩
       · have b := (wX K (a:=a) (b:=j)).mp arc
         exact ⟨b.2.2.1,b.2.2.2⟩
     refine ⟨D.endWire (K.numbered.classWire j),(supported a0 vh).1,?_⟩
     intro x hx
     obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
     exact ⟨S.active_eq.mpr (supported a (mem_filter.mp ha).2).2,(info a ha).1⟩
 obtain ⟨p,big,each⟩ := origin
 obtain ⟨g,h,diff,⟨pg,onG⟩,⟨ph,onH⟩⟩ := S.tight_group_boundaries X p nonempty input big each
 obtain ⟨i,gi,ci⟩ := dQ K R (vs:=vs) (fun v hv => (detail v hv).1) empty
   (fun a ha => onG _ (inX a ha))
 obtain ⟨j,hj,cj⟩ := dQ K R (vs:=vs) (fun v hv => (detail v hv).1) empty
   (fun a ha => onH _ (inX a ha))
 have height := aU K rs
 let ii : Fin (cols.head?.getD []).length := ⟨i.val,height.symm ▸ i.isLt⟩
 let jj : Fin (cols.head?.getD []).length := ⟨j.val,height.symm ▸ j.isLt⟩
 refine ⟨ii,jj,?_,ci,cj⟩
 intro eq
 have ij : i = j := Fin.ext (show ii.val = jj.val from congrArg Fin.val eq)
 exact diff (gi.symm.trans (ij ▸ hj))
def vP {N : Nat} (D : OrderedCircuit N) (T : Finset (Fin N)) (w : Fin N) : Nat :=
 D.outdeg w - 1 - (if w ∈ T then 1 else 0)
theorem dG {N : Nat} {D : OrderedCircuit N} (A T : Finset (Fin N)) (hT : ∀ w ∈ T,2 ≤ D.outdeg w) :
   (∑ w ∈ A,(D.outdeg w - 1)) = (A ∩ T).card + ∑ w ∈ A,vP D T w := by
 have split (w : Fin N) : (D.outdeg w - 1) =
     (if w ∈ T then 1 else 0) + vP D T w := by
   by_cases hit : w ∈ T
   · have pos := hT w hit
     simp only [vP,hit,ite_true]
     omega
   · simp [vP,hit]
 simp_rw [split]
 rw [sum_add_distrib]
 simp
theorem countWireEdges {N : Nat} {D : OrderedCircuit N} (A : Finset (Fin N)) (used : ∀ w ∈ A,1 ≤ D.outdeg w) :
 (∑ g : Fin N,(D.parents g ∩ A).card) =
     (∑ w ∈ A,(D.outdeg w - 1)) + A.card := by
 rw [<- aZ D.parents A]
 change (∑ w ∈ A,D.outdeg w) = _
 rw [card_eq_sum_ones A,← sum_add_distrib]
 exact sum_congr rfl fun w hw => (Nat.sub_add_cancel (used w hw)).symm
theorem localJoins {N : Nat} {D : OrderedCircuit N} (S : D.Sparse) {x : Fin N} (hx : x ∈ D.input)
 (J : Finset (Fin N)) (joins : ∀ w ∈ J,w ∈ (S.active x).erase x ∧
 2 <= (D.parents w ∩ S.active x).card) :
   (qO D.parents (S.active x)).card + J.card <= 1 + S.activeExcess x := by
 classical
 let A := S.active x
 let L := qO D.parents A
 have memL (v : Fin N) : v ∈ L ↔ v ∉ A /\ ∃ q ∈ A,q ∈ D.parents v := by simp [L,qO]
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
         have pos : 0 < (D.parents v ∩ A).card := card_pos.mpr ⟨a,mem_inter.mpr ⟨hp,ha⟩⟩
         simpa [hv,nj,lv] using pos
       · simp [hv,nj,lv])
 simp only [sum_add_distrib,sum_boole,filter_mem_eq_inter,univ_inter,Nat.cast_id,card_erase_of_mem root] at tally
 rw [<- aZ D.parents A] at tally
 change _ <= ∑ w ∈ A,D.outdeg w at tally
 have total : (∑ w ∈ A,D.outdeg w) <= A.card + S.activeExcess x := by
   have le : (∑ w ∈ A,D.outdeg w) <= ∑ w ∈ A,(1 + (D.outdeg w - 1)) := by
     exact sum_le_sum (fun w _ => by omega)
   simp only [sum_add_distrib,sum_const,smul_eq_mul,mul_one] at le
   exact le
 have nonempty : 0 < A.card := card_pos.mpr ⟨x,root⟩
 change L.card + J.card <= 1 + S.activeExcess x
 omega
theorem touchBudget {N : Nat} {D : OrderedCircuit N} (S : D.Sparse) {x : Fin N}
 (inp : x ∈ D.input) (gates H : Finset (Fin N))
 (hit : ∀ g ∈ gates,yO (D:=D) x g)
   (ors : ∀ g ∈ H,D.isOr g = true /\ g ∈ (S.active x).erase x ∧
       2 <= (D.parents g ∩ S.active x).card) :
   gates.card + H.card <= 1 + S.activeExcess x := by
 classical
 let A := S.active x
 let J := gates ∩ A
 let L := qO D.parents A
 have meets (g : Fin N) (mem : g ∈ J) :
     g ∈ (S.active x).erase x /\ 2 <= (D.parents g ∩ S.active x).card := by
   obtain ⟨mg,inside⟩ := mem_inter.mp mem
   have h := hit g mg
   have notInput := fD h
   have neq : g ≠ x := fun eq => notInput (eq ▸ inp)
   have on := S.active_eq.mp inside
   rw [D.gateValue _ _ notInput] at on
   have all : D.parents g ⊆ S.active x := by
     simp [h.1] at on
     intro p mp
     exact S.active_eq.mpr (on p mp)
   exact ⟨mem_erase.mpr ⟨neq,inside⟩,by rw [Finset.inter_eq_left.mpr all,D.parentsCard _ notInput]⟩
 have dis : Disjoint J H := by
   rw [Finset.disjoint_left]
   intro g gj gh
   have a := (hit g (mem_inter.mp gj).1).1
   have b := (ors g gh).1
   rw [a] at b
   cases b
 have budget := localJoins S inp (J ∪ H) (fun w h => (mem_union.mp h).elim
   (meets w) (fun e => (ors w e).2))
 rw [card_union_of_disjoint dis] at budget
 have leaves : gates \ A ⊆ L := by
   intro g mg
   obtain ⟨atG,off⟩ := mem_sdiff.mp mg
   obtain ⟨_,p,mp,on⟩ := hit g atG
   simpa [L,qO] using (show g ∉ A /\ ∃ p ∈ A,p ∈ D.parents g from ⟨off,p,S.active_eq.mpr on,mp⟩)
 have less := card_le_card leaves
 have total := Finset.card_sdiff_add_card_inter gates A
 change L.card + ((gates ∩ A).card + H.card) <= _ at budget
 omega
theorem touchCommon {N : Nat} {D : OrderedCircuit N} (S : D.Sparse) {P : Fin N -> Prop} (T X : Finset (Fin N)) {cap : Nat} (count : T.card < cap)
 (within : S.excess ≤ cap) (hT : ∀ w ∈ T,2 ≤ D.outdeg w)
 (nonempty : X.Nonempty)
 (each : ∀ v ∈ X,P v ∧
 ∑ w ∈ S.active v,vP D T w = cap - T.card) :
   ∃ p,2 ≤ D.outdeg p /\ ∀ v ∈ X,p ∈ S.active v /\ P v := by
 obtain ⟨a,ha⟩ := nonempty
 have globalSplit := dG univ T hT
 rw [univ_inter] at globalSplit
 change S.excess = _ at globalSplit
 have paid : ∃ p ∈ S.active a,0 < vP D T p := by
   by_contra! none
   have zero : ∑ w ∈ S.active a,vP D T w = 0 :=
     sum_eq_zero fun w hw => Nat.eq_zero_of_le_zero (none w hw)
   have := (each a ha).2
   omega
 obtain ⟨p,_,positive⟩ := paid
 refine ⟨p,by unfold vP at positive;omega,?_⟩
 intro v hv
 refine ⟨?_,(each v hv).1⟩
 by_contra absent
 have spent := sum_le_sum_of_subset (f := vP D T)
   (subset_univ (insert p (S.active v)))
 rw [sum_insert absent,(each v hv).2] at spent
 omega
def eD {N : Nat} {D : OrderedCircuit N} (S : D.Sparse) (x : Fin N) : Prop :=
 ∀ g : Fin N,D.isOr g = true -> (D.parents g ∩ S.active x).card ≤ 1
theorem saturatedTouch (R : Roster K qs) (cap : S.excess <= 6) (v : K.Class)
 (fork : K.numbered.unbranchMask.testBit v.val = false)
 (enough : qE (classes K.matching).length K.numbered.unbranchMask (q3 K) v.val ≤
 used ((qJ K (R.first ++ R.more)).getD v.val [])) :
 eD S (K.numbered.classWire v) ∧
 ∑ w ∈ S.active (K.numbered.classWire v),vP D (zE K) w =
       (zE K).card + vH (classes K.matching).length K.numbered.unbranchMask - (zE K).card := by
 classical
 let rs := R.first ++ R.more
 let ls := (rs.filter (fun g => label K g v != 0)).map Prod.fst
 have unique : ls.Nodup := R.nodups.sublist (List.filter_sublist.map Prod.fst)
 let x := K.numbered.classWire v
 let A := S.active x
 let T := zE K
 have good (g : Fin N) (mem : g ∈ ls.toFinset) : yO (D:=D) x g := by
   obtain ⟨p,hit,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp mem : g ∈ ls)
   obtain ⟨mr,on⟩ := List.mem_filter.mp hit
   obtain ⟨ni,op,_⟩ := (mem_filter.mp (R.producers p mr)).2
   exact (eR K ni op v).mp (bne_iff_ne.mp on)
 have size : qE (classes K.matching).length K.numbered.unbranchMask (q3 K) v.val <= ls.toFinset.card := by
   rw [List.toFinset_card_of_nodup unique]
   rw [cF,used_filter] at enough
   simpa only [ls,List.length_map,rs] using enough
 simp only [qE,fork,Bool.false_eq_true,ite_false] at size
 have paid := e3 K v ((y5 K).mp fork)
 change (A ∩ T).card <= _ at paid
 have br (w : Fin N) (h : w ∈ T) := e1 K h
 have global := dG (D:=D) univ T br
 rw [univ_inter] at global
 change S.excess = _ at global
 have loc := dG (D:=D) A T br
 change S.activeExcess x = _ at loc
 have fees := sum_le_sum_of_subset (f:=vP D T) (subset_univ A)
 have high := cap.trans (bH K cap)
 change S.excess <= T.card + vH (classes K.matching).length K.numbered.unbranchMask at high
 have inp : x ∈ D.input := K.numbered.classWire_raw v
 have raw := touchBudget S inp ls.toFinset ∅ good (by simp)
 simp only [card_empty,Nat.add_zero] at raw
 constructor
 · intro g isOr
   by_contra! big
   change 1 < (D.parents g ∩ A).card at big
   obtain ⟨p,hp⟩ := card_pos.mp (show 0 < (D.parents g ∩ A).card by omega)
   obtain ⟨read,active⟩ := mem_inter.mp hp
   have ni : g ∉ D.input := by intro ig;simp [D.inputParents g ig] at read
   have on : g ∈ A := S.active_eq.mpr (D.gate_true ni ⟨p,read,S.active_eq.mp active⟩ (by simp [isOr]))
   have extra := touchBudget S inp ls.toFinset {g} good (by
     intro h mh
     obtain rfl := mem_singleton.mp mh
     exact ⟨isOr,mem_erase.mpr ⟨fun e => ni (e ▸ inp),on⟩,big⟩)
   simp only [card_singleton] at extra
   omega
 · change (∑ w ∈ A,vP D T w) = T.card + vH (classes K.matching).length K.numbered.unbranchMask - T.card
   omega
theorem sharedTouches (X : Finset (Fin N)) (p : Fin N) (nonempty : X.Nonempty)
 (inputs : ∀ x ∈ X,x ∈ D.input) (branch : 2 ≤ D.outdeg p)
 (each : ∀ x ∈ X,p ∈ S.active x /\ eD S x) :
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
   apply card_eq_zero.mpr
   apply eq_empty_of_forall_notMem
   intro w hw
   have e := mem_inter.mp hw
   exact (not_lt_of_ge (A.min'_le _ e.2)) (D.earlier e.1)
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
       rw [ite_eq_left (mem_erase.mpr ⟨neq,inside⟩)]
       have sub : D.parents g ∩ A ⊆ D.parents g ∩ S.active seed := by
         intro w hw
         exact mem_inter.mpr ⟨(mem_inter.mp hw).1,parts (mem_inter.mp hw).2 seed seedIn⟩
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
 have total := countWireEdges (D:=D) A (fun w hw => S.active_used (inputs seed seedIn) (parts hw seed seedIn))
 change (∑ g : Fin N,F g) = _ at total
 have split : (∑ g : Fin N,F g) =
     (∑ g : Fin N,if D.isOr g then F g else 0) +
     (∑ g : Fin N,if D.isOr g then 0 else F g) := by
   rw [←sum_add_distrib]
   apply sum_congr rfl
   intro w _
   cases h : D.isOr w <;> simp
 let E := (univ : Finset (Fin N × Fin N)).filter fun e => D.isOr e.1 = false /\ e.2 ∈ D.parents e.1 ∩ A
 have card : E.card = ∑ g : Fin N,if D.isOr g then 0 else F g := by
   calc
     E.card = ∑ e : Fin N × Fin N,if D.isOr e.1 = false /\ e.2 ∈ D.parents e.1 ∩ A then 1 else 0 := by simp [E]
     _ = _ := by
       rw [Fintype.sum_prod_type]
       apply sum_congr rfl
       intro g _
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
noncomputable def dS (slot : Fin N × Bool) (other : Bool) : Fin N × Fin N :=
 (slot.1,chosen K slot.1 (if other then !slot.2 else slot.2))
theorem locateTouch (R : Roster K qs) {vs : List Nat} (scope : ∀ v ∈ vs,v < (classes K.matching).length)
 {g p : Fin N} (nonempty : vs ≠ []) (op : D.isOr g = false) (read : p ∈ D.parents g)
 (paint : ∀ (v : K.Class),v.val ∈ vs -> p ∈ S.active (K.numbered.classWire v)) :
 ∃ i : Fin (R.first ++ R.more).length,∃ bit : Bool,
 dS K ((R.first ++ R.more)[i.val]) bit = (g,p) ∧
     v2 vs (qJ K (R.first ++ R.more)) i.val bit = true := by
 classical
 let rs := R.first ++ R.more
 obtain ⟨v,hv⟩ := List.exists_mem_of_ne_nil vs nonempty
 let a : K.Class := ⟨v,scope v hv⟩
 have prod := (vQ K g).mpr ⟨a,op,p,read,S.active_eq.mp (paint a hv)⟩
 have mem : g ∈ rs.map Prod.fst := R.sameGates.mem_iff.mpr (by simpa [v5] using prod)
 obtain ⟨w,hw,eq⟩ := List.mem_map.mp mem
 obtain ⟨i,hi⟩ := List.mem_iff_get.mp hw
 change rs[i.val] = w at hi
 obtain ⟨ni,_,_⟩ := (mem_filter.mp prod).2
 obtain ⟨_,_,_,pars⟩ := qV K ni w.2
 rw [pars,Finset.mem_insert,Finset.mem_singleton] at read
 have same : (g,w.2) = w := Prod.ext eq.symm rfl
 rcases read with left | right
 · refine ⟨i,false,?_,?_⟩
   · change dS K (rs[i.val]) false = _
     rw [hi,←same]
     exact Prod.ext rfl left.symm
   · apply List.all_eq_true.mpr
     intro v hv
     let x : K.Class := ⟨v,scope v hv⟩
     change (((qJ K rs).getD x.val []).getD i.val 0).testBit 0 = true
     rw [a6,hi,←same,(vK K (g,w.2) x).1,←left]
     exact S.active_eq.mp (paint x hv)
 · refine ⟨i,true,?_,?_⟩
   · change dS K (rs[i.val]) true = _
     rw [hi,←same]
     exact Prod.ext rfl right.symm
   · apply List.all_eq_true.mpr
     intro v hv
     let x : K.Class := ⟨v,scope v hv⟩
     change (((qJ K rs).getD x.val []).getD i.val 0).testBit 1 = true
     rw [a6,hi,←same,(vK K (g,w.2) x).2.1,←right]
     exact S.active_eq.mp (paint x hv)
theorem fS (R : Roster K qs) (cap : S.excess <= 6) :
 yP (classes K.matching).length K.numbered.unbranchMask (q3 K)
     (qJ K (R.first ++ R.more)) = true := by
 classical
 let n := (classes K.matching).length
 let u := K.numbered.unbranchMask
 let rs := R.first ++ R.more
 let cols := qJ K rs
 apply List.all_eq_true.mpr
 intro s hs
 let vs := v6 n u (q3 K) cols s
 apply Bool.or_eq_true_iff.mpr
 by_cases empty : vs = []
 · left;change vs.isEmpty = true;simp [empty]
 right
 change decide (∃ i : Fin (cols.head?.getD []).length,∃ a : Bool,∃ j : Fin (cols.head?.getD []).length,∃ b : Bool,(i ≠ j \/ a ≠ b) /\ v2 vs cols i.val a = true /\ v2 vs cols j.val b = true) = true
 apply decide_eq_true
 have detail (v : Nat) (h : v ∈ vs) : v < n /\ (!u.testBit v && decide (qE n u (q3 K) v <= used (cols.getD v []))) = true ∧
     qM n u (q3 K) v s = true := by
   obtain ⟨vr,p⟩ := List.mem_filter.mp h
   exact ⟨List.mem_range.mp vr,Bool.and_eq_true_iff.mp p⟩
 let indices : Finset K.Class := univ.filter (fun a => a.val ∈ vs)
 let X := indices.image K.numbered.classWire
 have inX (a : K.Class) (h : a.val ∈ vs) : K.numbered.classWire a ∈ X :=
   mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,h⟩)
 obtain ⟨v0,vh⟩ := List.exists_mem_of_ne_nil vs empty
 let a0 : K.Class := ⟨v0,(detail v0 vh).1⟩
 have nonempty : X.Nonempty := ⟨_,inX a0 vh⟩
 have input : ∀ x ∈ X,x ∈ D.input := by
   intro x h
   obtain ⟨a,_,rfl⟩ := mem_image.mp h
   exact K.numbered.classWire_raw a
 have info (a : K.Class) (h : a ∈ indices) :=
   saturatedTouch K R cap a
     (by simpa using (Bool.and_eq_true_iff.mp (detail _ (mem_filter.mp h).2).2.1).1)
     (of_decide_eq_true (Bool.and_eq_true_iff.mp (detail _ (mem_filter.mp h).2).2.1).2)
 have origin : ∃ p,2 ≤ D.outdeg p /\ ∀ x ∈ X,p ∈ S.active x /\ eD S x := by
   by_cases extra : s = n
   · have sp : 0 < vH n u := by
       simpa [qM,extra] using (detail _ vh).2.2
     apply touchCommon S (zE K) X (cap := (zE K).card + vH n u) (by omega)
       (cap.trans (bH K cap)) (fun _ h => e1 K h) nonempty
     intro x hx
     obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
     exact info a ha
   · have sb : s < n := by have := List.mem_range.mp hs;change s < n+1 at this;omega
     let j : K.Class := ⟨s,sb⟩
     have supported (a : K.Class) (h : a.val ∈ vs) :
         wC K j /\ aI K a j := by
       have src := (detail _ h).2.2
       simp only [qM,beq_iff_eq,extra,ite_false,Bool.or_eq_true,List.contains_iff_mem] at src
       rcases src with same | arc
       · have e : j = a := Fin.ext same
         subst a
         have ua := Bool.and_eq_true_iff.mp (detail _ h).2.1
         exact ⟨(y5 K).mp (by simpa using ua.1),S.own_end (K.numbered.classWire_raw j)⟩
       · have b := (wX K (a:=a) (b:=j)).mp arc
         exact ⟨b.2.2.1,b.2.2.2⟩
     refine ⟨D.endWire (K.numbered.classWire j),(supported a0 vh).1,?_⟩
     intro x hx
     obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
     exact ⟨S.active_eq.mpr (supported a (mem_filter.mp ha).2).2,(info a ha).1⟩
 obtain ⟨p,big,each⟩ := origin
 obtain ⟨e,f,ne,⟨oe,me,ae⟩,⟨of_,mf,af⟩⟩ := sharedTouches X p nonempty input big each
 obtain ⟨i,a,ie,ci⟩ := locateTouch K R (vs:=vs) (fun v hv => (detail v hv).1) empty oe me
   (fun q hq => ae _ (inX q hq))
 obtain ⟨j,b,jf,cj⟩ := locateTouch K R (vs:=vs) (fun v hv => (detail v hv).1) empty of_ mf
   (fun q hq => af _ (inX q hq))
 have height := aU K rs
 let ii : Fin (cols.head?.getD []).length := ⟨i.val,height.symm ▸ i.isLt⟩
 let jj : Fin (cols.head?.getD []).length := ⟨j.val,height.symm ▸ j.isLt⟩
 refine ⟨ii,a,jj,b,?_,ci,cj⟩
 by_contra! same
 obtain ⟨ij,ab⟩ := same
 have eq : i = j := Fin.ext (show ii.val = jj.val from congrArg Fin.val ij)
 subst j
 subst b
 exact ne (ie.symm.trans jf)
noncomputable def q2 (w : Fin N) : Nat :=
 vI (classes K.matching).length fun i => if h : i < (classes K.matching).length then
   D.value {K.numbered.classWire ⟨i,h⟩} w else false
theorem vW (w : Fin N) (v : K.Class) :
   (q2 K w).testBit v.val = D.value {K.numbered.classWire v} w := by
 apply Bool.eq_iff_iff.mpr
 simp [q2,rootMask_bit,v.isLt]
theorem wT (w : Fin N) {i : Nat} (hi : ¬ i < (classes K.matching).length) :
   (q2 K w).testBit i = false := by
 apply Bool.eq_false_iff.mpr
 intro on
 exact hi (rootMask_bit.mp on).1
theorem zP (w : Fin N) : q2 K w ≠ 0 ↔
   ∃ v : K.Class,D.value {K.numbered.classWire v} w = true := by
 constructor
 · intro non
   by_contra! no
   apply non
   apply Nat.eq_of_testBit_eq
   intro i
   by_cases h : i < (classes K.matching).length
   · let v : K.Class := ⟨i,h⟩
     simpa using (vW K w v).trans (Bool.eq_false_iff.mpr (no v))
   · simpa using wT K w h
 · rintro ⟨v,on⟩ zero
   have e := (vW K w v).trans on
   simp [zero] at e
noncomputable def vF (g : Fin N × Bool) : Nat × Nat :=
 (q2 K (chosen K g.1 g.2),q2 K (chosen K g.1 (!g.2)))
theorem bG {g : Fin N} (ni : g ∉ D.input) (o : Bool) :
   q2 K g = if D.isOr g then (vF K (g,o)).1 ||| (vF K (g,o)).2
     else (vF K (g,o)).1 &&& (vF K (g,o)).2 := by
 obtain ⟨_,_,_,pars⟩ := qV K ni o
 apply Nat.eq_of_testBit_eq
 intro i
 by_cases inside : i < (classes K.matching).length
 · let v : K.Class := ⟨i,inside⟩
   cases op : D.isOr g <;> simp only [Bool.false_eq_true,ite_true,ite_false,
     vF,Nat.testBit_or,Nat.testBit_and]
   all_goals
     change (q2 K g).testBit v.val = _
     rw [vW]
     simp only [show i = v.val from rfl,vW,D.gateValue _ _ ni,op,pars]
   all_goals cases l : D.value {K.numbered.classWire v} (chosen K g o) <;>
     cases r : D.value {K.numbered.classWire v} (chosen K g (!o)) <;> simp [l,r]
 · cases op : D.isOr g <;> simp [vF,wT K _ inside,Nat.testBit_or,Nat.testBit_and]
theorem d2 {w : Fin N} (iw : w ∈ D.input) (raw : q2 K w ≠ 0) :
   ∃ v : K.Class,w = K.numbered.classWire v /\ q2 K w = 2^v.val := by
 obtain ⟨v,on⟩ := (zP K w).mp raw
 have e : w = K.numbered.classWire v := by simpa [D.inputValue _ _ iw] using on
 refine ⟨v,e,?_⟩
 apply Nat.eq_of_testBit_eq
 intro i
 by_cases h : i < (classes K.matching).length
 · let j : K.Class := ⟨i,h⟩
   change (q2 K w).testBit j.val = _
   rw [vW,D.inputValue _ _ iw]
   by_cases same : j = v
   · subst v
     simp [e,j]
   · have diff : w ≠ K.numbered.classWire j := by
       intro wj
       exact same (K.numbered.classWire_injective (wj.symm.trans e))
     have neq : v.val ≠ i := fun vi => same (Fin.ext vi.symm)
     simp [diff,neq]
 · have ne : v.val ≠ i := by have := v.isLt;omega
   simp [wT K w h,ne]
theorem dW (rs : List (Fin N × Bool)) (j : Fin rs.length) :
   v1 (qJ K rs) j.val = vF K rs[j.val] := by
 have size : (qJ K rs).length = (classes K.matching).length := by simp [qJ]
 apply Prod.ext
 all_goals apply Nat.eq_of_testBit_eq;intro i;apply Bool.eq_iff_iff.mpr
 all_goals simp only [v1,vF,rootMask_bit,size]
 · by_cases hi : i < (classes K.matching).length
   · let v : K.Class := ⟨i,hi⟩
     change (_ /\ (((qJ K rs).getD v.val []).getD j.val 0).testBit 0 = true) ↔
       (q2 K _).testBit v.val = true
     rw [a6,vW,(vK K rs[j.val] v).1]
     simp [hi]
   · simp [hi,wT K _ hi]
 · by_cases hi : i < (classes K.matching).length
   · let v : K.Class := ⟨i,hi⟩
     change (_ /\ (((qJ K rs).getD v.val []).getD j.val 0).testBit 1 = true) ↔
       (q2 K _).testBit v.val = true
     rw [a6,vW,(vK K rs[j.val] v).2.1]
     simp [hi]
   · simp [hi,wT K _ hi]
theorem aS (rs : List (Fin N × Bool)) : vE (qJ K rs) = rs.map (vF K) := by
 unfold vE
 rw [aU]
 apply List.ext_getElem
 · simp
 · intro i h1 h2
   have h : i < rs.length := by simpa using h1
   simpa using dW K rs ⟨i,h⟩
theorem d3 {w : Fin N} (ni : w ∉ D.input) (o : Bool) :
   w ∈ producers K ↔ D.isOr w = false /\ ((vF K (w,o)).1 ≠ 0 \/ (vF K (w,o)).2 ≠ 0) := by
 obtain ⟨l,_,_,ps⟩ := qV K ni o
 have r : chosen K w (!o) ∈ D.parents w := by simp [ps]
 rw [vQ]
 constructor
 · rintro ⟨v,op,p,par,h⟩
   refine ⟨op,?_⟩
   rw [ps,Finset.mem_insert,Finset.mem_singleton] at par
   rcases par with rfl | rfl
   · exact Or.inl ((zP K _).mpr ⟨v,h⟩)
   · exact Or.inr ((zP K _).mpr ⟨v,h⟩)
 · rintro ⟨op,h⟩
   rcases h with left | right
   · obtain ⟨v,on⟩ := (zP K _).mp left
     exact ⟨v,op,_,l,on⟩
   · obtain ⟨v,on⟩ := (zP K _).mp right
     exact ⟨v,op,_,r,on⟩
noncomputable def y6 : Finset (Fin N) := by
 classical
 exact univ.filter fun w => w ∉ D.input /\ D.isOr w = true ∧
  (vF K (w,false)).1 ≠ q2 K w /\ (vF K (w,false)).2 ≠ q2 K w
noncomputable def yN : Finset (Fin N) := by
 classical exact (producers K).filter (fun w => wJ (vF K (w,false)))
theorem mass_account :
   (y6 K).card + (producers K).card + (yN K).card <= S.excess + (classes K.matching).length := by
 classical
 let A := univ.filter fun w => q2 K w = 0
 let I := D.input
 let F (w : Fin N) := (D.parents w ∩ A).card
 have zeroUse (w : Fin N) :
     (if w ∈ y6 K then 1 else 0) + (if w ∈ producers K then 1 else 0) +
     (if w ∈ yN K then 1 else 0) + F w ≤
     (if w ∈ (univ \ I) then 1 else 0) + (if w ∈ (A \ I) then 1 else 0) := by
   by_cases iw : w ∈ I
   · have off : w ∉ producers K := by intro p;exact (mem_filter.mp p).2.1 iw
     simp [F,yN,y6,I,show w ∈ D.input from iw,off,D.inputParents _ iw]
   have ni : w ∉ D.input := iw
   obtain ⟨_,_,diff,pars⟩ := qV K ni false
   let a := (vF K (w,false)).1
   let b := (vF K (w,false)).2
   have read : F w = (if a = 0 then 1 else 0) + (if b = 0 then 1 else 0) := by
     have neq : chosen K w false ≠ chosen K w true := diff.symm
     change ((D.parents w) ∩ A).card = _
     rw [pars]
     by_cases h : a = 0 <;> by_cases k : b = 0
     all_goals
       simp only [a,b,vF,Bool.not_false] at h k
       simp [A,h,k,Finset.insert_inter_of_mem,Finset.insert_inter_of_notMem,
         Finset.singleton_inter_of_notMem,neq,a,b,vF]
   have p := d3 K ni false
   change w ∈ producers K ↔ D.isOr w = false /\ (a≠0 \/ b≠0) at p
   have value := bG K ni false
   change q2 K w = if D.isOr w then a ||| b else a &&& b at value
   have st : w ∈ y6 K ↔ D.isOr w = true /\ a ≠ q2 K w /\ b ≠ q2 K w := by
     simp [y6,ni,a,b]
   have ej : w ∈ yN K ↔ w ∈ producers K /\ a ≠ 0 /\ b ≠ 0 /\ a &&& b = 0 := by
     simp [yN,wJ,a,b,and_assoc]
   simp only [mem_sdiff,mem_univ,true_and,iw,not_false_eq_true,and_true,ite_true,mem_filter,
     A,read,st,ej,p]
   cases op : D.isOr w <;> by_cases az : a = 0 <;> by_cases bz : b = 0
   all_goals simp_all
   split_ifs <;> omega
 have all := sum_le_sum (s := (univ : Finset (Fin N))) (fun w _ => zeroUse w)
 simp only [sum_add_distrib,sum_boole,filter_mem_eq_inter,univ_inter,Nat.cast_id] at all
 have uses : A.card <= (∑ w : Fin N,F w) + 1 := by
   have lt := Finset.sum_le_sum (s := A.erase S.output) (f := fun _ => 1) (g := D.outdeg)
     (fun w h => S.everyWireUsed w (ne_of_mem_erase h))
   have subset := sum_le_sum_of_subset (f := D.outdeg) (erase_subset S.output A)
   have count : (∑ w ∈ A,D.outdeg w) = ∑ w : Fin N,F w := aZ D.parents A
   have erase : A.card - 1 <= (A.erase S.output).card := Finset.pred_card_le_card_erase
   simp only [←card_eq_sum_ones] at lt
   omega
 have inputs : (I \ A).card <= (classes K.matching).length := by
   have sub : I \ A ⊆ (univ : Finset K.Class).image K.numbered.classWire := by
     intro w hw
     obtain ⟨iw,off⟩ := mem_sdiff.mp hw
     have raw : q2 K w ≠ 0 := fun h => off (mem_filter.mpr ⟨mem_univ _,h⟩)
     obtain ⟨v,e,_⟩ := d2 K iw raw
     exact mem_image.mpr ⟨v,mem_univ _,e.symm⟩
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
theorem counted_joins (R : Roster K qs) :
   (vE (qJ K (R.first ++ R.more))).countP wJ = (yN K).card := by
 classical
 let rs := R.first ++ R.more
 let ls := (rs.filter (fun p => wJ (vF K p))).map Prod.fst
 have unique : ls.Nodup := R.nodups.sublist (List.filter_sublist.map Prod.fst)
 have orient (p : Fin N × Bool) : wJ (vF K p) = wJ (vF K (p.1,false)) := by
   rcases p with ⟨g,o⟩
   cases o <;> simp [vF,wJ,Nat.and_comm,Bool.and_comm,Bool.and_assoc]
 have eq : ls.toFinset = yN K := by
   ext g
   simp only [ls,List.mem_toFinset,List.mem_map,yN,mem_filter]
   constructor
   · rintro ⟨p,h,rfl⟩
     obtain ⟨pr,on⟩ := List.mem_filter.mp h
     exact ⟨R.producers p pr,(orient p) ▸ on⟩
   · rintro ⟨pr,on⟩
     have m := R.sameGates.mem_iff.mpr (by simpa [v5] using pr)
     obtain ⟨p,hp,rfl⟩ := List.mem_map.mp m
     exact ⟨p,List.mem_filter.mpr ⟨hp,(orient p).symm ▸ on⟩,rfl⟩
 rw [←eq,List.toFinset_card_of_nodup unique,aS,List.countP_map,List.countP_eq_length_filter]
 simp only [ls,rs,Function.comp_def,List.length_map]
theorem projected_size (R : Roster K qs) :
  (vE (qJ K (R.first ++ R.more))).length = (producers K).card := by
 have h := R.sameGates.length_eq
 simpa [aS,v5] using h
set_option maxHeartbeats 1500000 in
theorem e2 (R : Roster K qs) (cap : S.excess <= 6) :
 let n := (classes K.matching).length
   let rows := vE (qJ K (R.first ++ R.more))
   let seeds := (y3 n rows).toFinset
   ∃ U : Finset Nat,(maskNeeds n rows).toFinset ⊆ U ∧
     rows.length + rows.countP wJ + U.card <= 6+n ∧
     ∀ w ∈ U,∃ a ∈ seeds ∪ U,∃ b ∈ seeds ∪ U,a<w /\ b<w /\ a ||| b = w := by
 classical
 let n := (classes K.matching).length
 let rs := R.first ++ R.more
 let rows := vE (qJ K rs)
 let seeds := (y3 n rows).toFinset
 let V := (univ : Finset (Fin N)).image (q2 K)
 let U := V \ seeds
 have before (w : Fin N) : q2 K w ∈ seeds ∪ U := by
   by_cases hit : q2 K w ∈ seeds
   · exact mem_union_left _ hit
   · exact mem_union_right _ (mem_sdiff.mpr ⟨mem_image_of_mem _ (mem_univ w),hit⟩)
 have prodSeed {g : Fin N} (p : g ∈ producers K) : q2 K g ∈ seeds := by
   have mem := R.sameGates.mem_iff.mpr (by simpa [v5] using p)
   obtain ⟨slot,hw,hg⟩ := List.mem_map.mp mem
   have gw : vF K slot ∈ rows := by simpa [rows,rs,aS] using List.mem_map_of_mem (f:=vF K) hw
   obtain ⟨ni,op,_⟩ := (mem_filter.mp p).2
   have out := bG K ni slot.2
   have eqw : (g,slot.2) = slot := Prod.ext hg.symm rfl
   simp only [op,Bool.false_eq_true,ite_false,eqw] at out
   apply List.mem_toFinset.mpr
   simp only [y3,List.mem_cons,List.mem_append]
   right;right
   exact List.mem_map.mpr ⟨_,gw,out.symm⟩
 have generation (w : Nat) (hw : w ∈ U) :
     ∃ g ∈ y6 K,q2 K g = w ∧
     ∃ a ∈ seeds ∪ U,∃ b ∈ seeds ∪ U,a<w /\ b<w /\ a ||| b=w := by
   obtain ⟨known,off⟩ := mem_sdiff.mp hw
   obtain ⟨v,_,xv⟩ := mem_image.mp known
   let occursAt := (univ : Finset (Fin N)).filter fun g => q2 K g = w
   have yes : occursAt.Nonempty := ⟨v,mem_filter.mpr ⟨mem_univ _,xv⟩⟩
   let g := occursAt.min' yes
   have eq := (mem_filter.mp (occursAt.min'_mem yes)).2
   change q2 K g = w at eq
   have nz : w ≠ 0 := by intro e;exact off (by simp [seeds,y3,e])
   have ni : g ∉ D.input := by
     intro inp
     obtain ⟨v,_,h⟩ := d2 K inp (eq ▸ nz)
     apply off
     apply List.mem_toFinset.mpr
     simp only [y3,List.mem_cons,List.mem_append]
     right;left
     exact List.mem_map.mpr ⟨v.val,List.mem_range.mpr v.isLt,h.symm.trans eq⟩
   have nonprod : g ∉ producers K := fun p => off (eq ▸ prodSeed p)
   have a := (qV K ni false)
   let l := chosen K g false
   let r := chosen K g true
   have left : l ∈ D.parents g := a.1
   have right : r ∈ D.parents g := by simp [a.2.2.2,r]
   have diff {p : Fin N} (read : p ∈ D.parents g) : q2 K p ≠ w := by
     intro h
     have bound := occursAt.min'_le p (mem_filter.mpr ⟨mem_univ _,h⟩)
     exact (not_lt_of_ge bound) (D.earlier read)
   have val := bG K ni false
   change q2 K g = if D.isOr g then q2 K l ||| q2 K r else q2 K l &&& q2 K r at val
   have op : D.isOr g = true := by
     cases h : D.isOr g
     · have ns := (d3 K ni false).not.mp nonprod
       simp only [h,true_and,not_or,ne_eq,not_not] at ns
       change q2 K l = 0 /\ q2 K r = 0 at ns
       simp [h,ns.1,ns.2,eq,nz] at val
     · rfl
   rw [op,ite_eq_left rfl,eq] at val
   have live : g ∈ y6 K := mem_filter.mpr ⟨mem_univ _,ni,op,
     (by change q2 K l ≠ q2 K g;rw [eq];exact diff left),
     (by change q2 K r ≠ q2 K g;rw [eq];exact diff right)⟩
   refine ⟨g,live,eq,_,before l,_,before r,?_,?_,val.symm⟩
   · rw [val]
     exact lt_of_le_of_ne Nat.left_le_or (fun e => diff left (e.trans val.symm))
   · rw [val]
     exact lt_of_le_of_ne Nat.right_le_or (fun e => diff right (e.trans val.symm))
 have sub : U ⊆ (y6 K).image (q2 K) := by
   intro w hw
   obtain ⟨g,mg,eq,_⟩ := generation w hw
   exact mem_image.mpr ⟨g,mg,eq⟩
 have bound := (card_le_card sub).trans card_image_le
 have ac := mass_account K
 have sz := projected_size K R
 have two := counted_joins K R
 change rows.length = _ at sz
 change rows.countP wJ = _ at two
 refine ⟨U,?_,by change rows.length + rows.countP wJ + U.card <= 6+n;dsimp [n];omega,?_⟩
 · intro w hw
   obtain ⟨mw,hno⟩ := List.mem_filter.mp (List.mem_dedup.mp (List.mem_toFinset.mp hw))
   obtain ⟨p,pr,h⟩ := List.mem_flatMap.mp mw
   obtain ⟨slot,mr,rfl⟩ := List.mem_map.mp (show p ∈ rs.map (vF K) by simpa only [rows,aS] using pr)
   have av : w ∈ V := by
     rcases List.mem_cons.mp h with e|h
     · exact mem_image.mpr ⟨chosen K slot.1 slot.2,mem_univ _,e.symm⟩
     · have e := List.mem_singleton.mp h
       exact mem_image.mpr ⟨chosen K slot.1 (!slot.2),mem_univ _,e.symm⟩
   refine mem_sdiff.mpr ⟨av,?_⟩
   intro hit
   have yes := List.contains_iff_mem.mpr (List.mem_toFinset.mp hit)
   change (!(y3 n rows).contains w) = true at hno
   change (y3 n rows).contains w = true at yes
   rw [yes] at hno
   cases hno
 · intro w hw
   obtain ⟨_,_,_,out⟩ := generation w hw
   exact out
theorem mass_ok (R : Roster K qs) (cap : S.excess <= 6) :
   bA 6 (classes K.matching).length (qJ K (R.first ++ R.more)) = true := by
 classical
 obtain ⟨U,sub,bound,joins⟩ := e2 K R cap
 let rows := vE (qJ K (R.first ++ R.more))
 let n := (classes K.matching).length
 let need := maskNeeds n rows
 have nd : need.Nodup := List.nodup_dedup _
 have small := card_le_card sub
 change need.toFinset.card <= U.card at small
 rw [List.toFinset_card_of_nodup nd] at small
 change rows.length + rows.countP wJ + U.card <= 6+n at bound
 unfold bA
 apply Bool.and_eq_true_iff.mpr
 constructor
 · apply decide_eq_true
   change rows.length + rows.countP wJ + need.length <= 6+n
   omega
 · split
   · apply feasible_sound _ U _ _ joins _ need nd sub
     change U.card <= 6+n-(rows.length+rows.countP wJ)
     omega
   · rfl
end Target.Producer
namespace ProducerOrder
def triMasks : List Nat := [0,128,136,160,168,170,192,200,204,224,232,234,236,238,240,248,250,252,254]
def index3 (a b c : Bool) : Nat := a.toNat + 2 * b.toNat + 4 * c.toNat
def e4 (k a b c : Nat) : Nat :=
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
theorem wO (k a b c p : Nat) (hz : k.testBit 0 = false) :
  (e4 k a b c).testBit p = k.testBit (index3 (a.testBit p) (b.testBit p) (c.testBit p)) := by
 have I (i v : Nat) : (if k.testBit i then v else 0).testBit p = (k.testBit i && v.testBit p) := by
  cases k.testBit i <;> simp
 unfold e4
 simp only [Nat.testBit_or,I,Nat.testBit_and,Nat.testBit_xor]
 cases a.testBit p <;> cases b.testBit p <;> cases c.testBit p <;> simp [index3,hz]
theorem triZero : triMasks.all (fun k => !k.testBit 0) = true := by decide
theorem triClosed : triMasks.all (fun i => triMasks.all (fun j =>
   triMasks.contains (i ||| j) && triMasks.contains (i &&& j))) = true := by decide +kernel
theorem cC {k : Nat} (h : k ∈ triMasks) : k.testBit 0 = false := by
 simpa using List.all_eq_true.mp triZero k h
theorem tri_a (a b c : Bool) : Nat.testBit 170 (index3 a b c) = a := by
 cases a <;> cases b <;> cases c <;> decide
theorem tri_b (a b c : Bool) : Nat.testBit 204 (index3 a b c) = b := by
 cases a <;> cases b <;> cases c <;> decide
theorem tri_c (a b c : Bool) : Nat.testBit 240 (index3 a b c) = c := by
 cases a <;> cases b <;> cases c <;> decide
theorem asThree {w a b c : Nat} (h : Closure [a,b,c] w) :
   ∃ k ∈ triMasks,e4 k a b c = w := by
 induction h with
 | zero => refine ⟨0,by decide,?_⟩;simp [e4]
 | prev mem =>
   simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
   rcases mem with rfl | rfl | rfl
   · refine ⟨170,by decide,Nat.eq_of_testBit_eq fun p => ?_⟩
     rw [wO _ _ _ _ _ (by decide)]
     exact tri_a _ _ _
   · refine ⟨204,by decide,Nat.eq_of_testBit_eq fun p => ?_⟩
     rw [wO _ _ _ _ _ (by decide)]
     exact tri_b _ _ _
   · refine ⟨240,by decide,Nat.eq_of_testBit_eq fun p => ?_⟩
     rw [wO _ _ _ _ _ (by decide)]
     exact tri_c _ _ _
 | join _ _ x y =>
   obtain ⟨i,hi,rfl⟩ := x
   obtain ⟨j,hj,rfl⟩ := y
   have mem := List.contains_iff_mem.mp (Bool.and_eq_true_iff.mp (List.all_eq_true.mp (List.all_eq_true.mp triClosed i hi) j hj)).1
   refine ⟨i ||| j,mem,Nat.eq_of_testBit_eq fun p => ?_⟩
   simp only [Nat.testBit_or,wO _ _ _ _ _ (cC mem),wO _ _ _ _ _ (cC hi),wO _ _ _ _ _ (cC hj)]
 | meet _ _ x y =>
   obtain ⟨i,hi,rfl⟩ := x
   obtain ⟨j,hj,rfl⟩ := y
   have mem := List.contains_iff_mem.mp (Bool.and_eq_true_iff.mp (List.all_eq_true.mp (List.all_eq_true.mp triClosed i hi) j hj)).2
   refine ⟨i &&& j,mem,Nat.eq_of_testBit_eq fun p => ?_⟩
   simp only [Nat.testBit_and,wO _ _ _ _ _ (cC mem),wO _ _ _ _ _ (cC hi),wO _ _ _ _ _ (cC hj)]
def yF : List Nat -> List Nat
 | a :: b :: c :: _ => (triMasks.map (fun k => e4 k a b c)).eraseDups
 | xs => small xs
theorem inThree {ws : List Nat} (len : ws.length <= 3) {w : Nat} (h : Closure ws w) : w ∈ yF ws := by
 rcases ws with _ | ⟨a,_ | ⟨b,_ | ⟨c,s⟩⟩⟩
 · exact in_small (by decide) h
 · exact in_small (by simp) h
 · exact in_small (by simp) h
 · have empty : s = [] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at len;omega)
   subst s
   obtain ⟨k,hk,eq⟩ := asThree h
   simpa [yF] using (List.mem_map.mpr ⟨k,hk,eq⟩ : w ∈ triMasks.map (fun k => e4 k a b c))
def common (p neg : Nat) : List Nat -> Nat
 | [] => neg
 | w :: ws => if w.testBit p then w &&& common p neg ws else common p neg ws
theorem common_spec {p n neg : Nat} {ws : List Nat} (h : (common p neg ws).testBit n = true) :
   neg.testBit n = true /\ ∀ w ∈ ws,w.testBit p = true -> w.testBit n = true := by
 induction ws with
 | nil => exact ⟨h,by simp⟩
 | cons w ws ih =>
   cases v : w.testBit p
   · simp [common,v] at h
     obtain ⟨hn,hw⟩ := ih h
     exact ⟨hn,by simpa [v] using hw⟩
   · simp [common,v] at h
     obtain ⟨hn,hw⟩ := ih h.2
     exact ⟨hn,by simpa [v,h.1] using hw⟩
def dT (positives : List Nat) (neg : Nat) (ws : List Nat) : Bool :=
 positives.any fun p => common p neg ws != 0
theorem eB {ps : List Nat} {neg t : Nat} (pos : ∀ p ∈ ps,t.testBit p = true)
 (off : ∀ n,neg.testBit n = true -> t.testBit n = false) {ws : List Nat}
   (yes : dT ps neg ws = true) : ¬ Closure ws t := by
 intro final
 obtain ⟨p,hp,h⟩ := List.any_eq_true.mp yes
 have ne : common p neg ws ≠ 0 := by simpa using h
 obtain ⟨n,hn⟩ : ∃ n,(common p neg ws).testBit n = true := by
   by_contra! no
   exact ne (Nat.eq_of_testBit_eq fun i => by simpa using no i)
 obtain ⟨negative,all⟩ := common_spec hn
 exact Bool.false_ne_true ((off n negative).symm.trans (final.monoAt all (pos p hp)))
def aE : List Pair -> List (List Nat)
 | [] => [[]]
 | (a,b)::more => (aE more).flatMap fun ws =>
     let opts := yF ws
     let us := (opts.map (a ||| ·)).eraseDups
     let vs := (opts.map (b ||| ·)).eraseDups
     let made := us.flatMap fun x => vs.map fun y => x &&& y
     made.eraseDups.map (· :: ws)
theorem inFour {rs : List Pair} {ws : List Nat} (g : Generated rs ws) (len : rs.length <= 4) :
   ws ∈ aE rs := by
 induction g with
 | nil => simp [aE]
 | @gate old s a b u v prev lu rv ih =>
   have sl : s.length <= 3 := by rw [prev.length_eq];simp only [List.length_cons] at len;omega
   refine List.mem_flatMap.mpr ⟨s,ih (by simp only [List.length_cons] at len;omega),?_⟩
   apply List.mem_map.mpr
   refine ⟨(a ||| u) &&& (b ||| v),?_,rfl⟩
   have hu : a ||| u ∈ ((yF s).map (a ||| ·)).eraseDups :=
     List.mem_eraseDups.mpr (List.mem_map.mpr ⟨u,inThree sl lu,rfl⟩)
   have hv : b ||| v ∈ ((yF s).map (b ||| ·)).eraseDups :=
     List.mem_eraseDups.mpr (List.mem_map.mpr ⟨v,inThree sl rv,rfl⟩)
   exact List.mem_eraseDups.mpr (List.mem_flatMap.mpr ⟨a ||| u,hu,List.mem_map.mpr ⟨b ||| v,hv,rfl⟩⟩)
def stepBlocked (a b : Nat) (ps : List Nat) (neg : Nat) (ws : List Nat) : Bool :=
 ps.any fun p =>
  let c := common p neg ws
  let c1 := if a.testBit p then c &&& a else c
  (if b.testBit p then c1 &&& b else c1) != 0
theorem f5 {a b : Nat} {ps : List Nat} {neg t : Nat}
 (pos : ∀ p ∈ ps,t.testBit p = true) (off : ∀ n,neg.testBit n = true -> t.testBit n = false)
 {ws : List Nat} {u v : Nat} (lu : Closure ws u) (rv : Closure ws v)
   (yes : stepBlocked a b ps neg ws = true) : ¬ Closure (((a ||| u) &&& (b ||| v)) :: ws) t := by
 intro final
 obtain ⟨p,hp,h⟩ := List.any_eq_true.mp yes
 have ne : (let c := common p neg ws;let c1 := if a.testBit p then c &&& a else c;if b.testBit p then c1 &&& b else c1) ≠ 0 := by simpa using h
 obtain ⟨n,hn⟩ : ∃ n,(let c := common p neg ws;let c1 := if a.testBit p then c &&& a else c;if b.testBit p then c1 &&& b else c1).testBit n = true := by
   by_contra! no;exact ne (Nat.eq_of_testBit_eq fun i => by simpa using no i)
 have hcm : (common p neg ws).testBit n = true := by
   dsimp only at hn;by_cases ha : a.testBit p = true <;> by_cases hb : b.testBit p = true <;> simp [ha,hb,Nat.testBit_and] at hn
   · exact hn.1.1
   · exact hn.1
   · exact hn.1
   · exact hn
 obtain ⟨negative,all⟩ := common_spec hcm
 have hall : ∀ w ∈ ((a ||| u) &&& (b ||| v)) :: ws,w.testBit p = true -> w.testBit n = true := by
   intro w hw hwp;rcases List.mem_cons.mp hw with rfl | hmem
   · simp only [Nat.testBit_and,Nat.testBit_or,Bool.and_eq_true,Bool.or_eq_true] at hwp ⊢;constructor
     · by_cases ha : a.testBit p = true
       · left;dsimp only at hn;by_cases hb : b.testBit p = true <;> simp [ha,hb,Nat.testBit_and] at hn
         · exact hn.1.2
         · exact hn.2
       · right;exact lu.monoAt all (hwp.1.elim (fun h1 => absurd h1 ha) id)
     · by_cases hb : b.testBit p = true
       · left;dsimp only at hn;by_cases ha : a.testBit p = true <;> simp [ha,hb,Nat.testBit_and] at hn
         · exact hn.2
         · exact hn.2
       · right;exact rv.monoAt all (hwp.2.elim (fun h1 => absurd h1 hb) id)
   · exact all w hmem hwp
 exact Bool.false_ne_true ((off n negative).symm.trans (final.monoAt hall (pos p hp)))
def eG (a b : Nat) (ps : List Nat) (neg : Nat) (ws : List Nat) : Bool :=
 stepBlocked a b ps neg ws ||
   (let opts := yF ws;let oa := (opts.map (a ||| ·)).eraseDups;let ob := (opts.map (b ||| ·)).eraseDups
    oa.all fun x => ob.all fun y => dT ps neg ((x &&& y) :: ws))
theorem fU {a b : Nat} {ps : List Nat} {neg t : Nat}
 (pos : ∀ p ∈ ps,t.testBit p = true) (off : ∀ n,neg.testBit n = true -> t.testBit n = false)
 {ws : List Nat} (hlen : ws.length <= 3) {u v : Nat} (lu : Closure ws u) (rv : Closure ws v)
   (yes : eG a b ps neg ws = true) : ¬ Closure (((a ||| u) &&& (b ||| v)) :: ws) t := by
 unfold eG at yes;rcases Bool.or_eq_true_iff.mp yes with hfast | hfull
 · exact f5 pos off lu rv hfast
 · dsimp only at hfull
   have hu : (a ||| u) ∈ ((yF ws).map (a ||| ·)).eraseDups := by simpa using List.mem_map.mpr ⟨u,inThree hlen lu,rfl⟩
   have hv : (b ||| v) ∈ ((yF ws).map (b ||| ·)).eraseDups := by simpa using List.mem_map.mpr ⟨v,inThree hlen rv,rfl⟩
   exact eB pos off (List.all_eq_true.mp (List.all_eq_true.mp hfull _ hu) _ hv)
def exactFour (t width : Nat) (rev : List Pair) : Bool :=
 let all := 2 ^ width - 1;let neg := all &&& (all ^^^ t);let ps := (List.range width).filter fun p => t.testBit p
 match rev with
 | [] => dT ps neg []
 | (a,b) :: more => decide (more.length <= 3) && (aE more).all (eG a b ps neg)
theorem exactFour_sound {t width : Nat} {rev : List Pair}
   (yes : exactFour t width rev = true) {ws : List Nat} (generated : Generated rev ws) : ¬ Closure ws t := by
 have hoff : ∀ n,((2 ^ width - 1) &&& ((2 ^ width - 1) ^^^ t)).testBit n = true -> t.testBit n = false := by
   intro n h;generalize hm : 2 ^ width - 1 = m at h;simp only [Nat.testBit_and,Nat.testBit_xor] at h;revert h;cases m.testBit n <;> cases t.testBit n <;> decide
 cases generated with
 | nil => exact eB (t := t) (fun p hp => (List.mem_filter.mp hp).2) hoff yes
 | @gate old s a b u v prev lu rv =>
   unfold exactFour at yes;dsimp only at yes;have both := Bool.and_eq_true_iff.mp yes
   exact fU (fun p hp => (List.mem_filter.mp hp).2) hoff (by rw [prev.length_eq];exact of_decide_eq_true both.1) lu rv (List.all_eq_true.mp both.2 s (inFour prev (by have := of_decide_eq_true both.1;omega)))
end ProducerOrder
namespace Chronology
open PEqualNP.Outside.V_meta_124334__k18_aux.ProducerOrder
def target : Nat := 9566867956
def pairs : Array Pair := #[(258048,8726282760),
 (5352997124,34913257504),
 (5353238788,43637443112),
 (8575021567,17452568528),
 (8726282760,67645992960),
 (10908070591,40802081125),
 (10908070591,68719368549),
 (13945062156,34913384480),
 (43637443112,68704006404)]
def decode (indices : List Nat) : List Pair := indices.map fun i => pairs[i]!
def checkTag (rev : List Pair) (tag : Nat) : Bool :=
 let p := tag / 36;let n := tag % 36
 target.testBit p && !target.testBit n && (survey p n rev).2
theorem tagExcludes {rev : List Pair} {tag : Nat} (bV : checkTag rev tag = true)
   {words : List Nat} (g : Generated rev words) : ¬ Closure words target := by
 intro final
 simp only [checkTag,Bool.and_eq_true,Bool.not_eq_true'] at bV
 obtain ⟨⟨pos,neg⟩,good⟩ := bV
 have yes := final.monoAt ((survey_sound g (tag / 36) (tag % 36)).2 good) pos
 simp_all
def fY (order : List Pair) (tag : Nat) : Bool :=
 if tag == 0 then exactFour target 36 order.reverse else checkTag order.reverse tag
theorem permCheck_sound {order : List Pair} {tag : Nat} (ok : fY order tag = true)
   {words : List Nat} (g : Generated order.reverse words) : ¬ Closure words target := by
 unfold fY at ok
 split at ok
 · exact exactFour_sound ok g
 · exact tagExcludes ok g
def b8 (r : List Nat × List Nat) : Bool :=
 paired fY (decode r.1).permutations' r.2
def mixRows0 : List (List Nat × List Nat) := [
 ([0,1,3,6],[72,72,72,72,72,72,72,72,432,432,0,0,72,72,72,72,432,0,0,0,432,0,0,0])]
set_option maxHeartbeats 0 in
theorem mixOk0 : mixRows0.all b8 = true := by decide +kernel
def mixRows1 : List (List Nat × List Nat) := [
 ([1,3,4,5],[72,72,72,432,72,72,72,432,72,72,432,432,72,72,0,0,72,0,0,0,72,0,0,0])]
set_option maxHeartbeats 0 in
theorem mixOk1 : mixRows1.all b8 = true := by decide +kernel
def mixRows2 : List (List Nat × List Nat) := [
 ([2,3,6],[72,72,0,72,0,0]),
 ([3,5,8],[575,575,575,72,72,72])]
set_option maxHeartbeats 0 in
theorem mixOk2 : mixRows2.all b8 = true := by decide +kernel
def mixRows3 : List (List Nat × List Nat) := [
 ([3,6,7],[0,0,0,72,72,72])]
set_option maxHeartbeats 0 in
theorem mixOk3 : mixRows3.all b8 = true := by decide +kernel
def mixRows : List (List Nat × List Nat) := mixRows0 ++ mixRows1 ++ mixRows2 ++ mixRows3
theorem mixChecked : mixRows.all b8 = true := by
 simp only [mixRows,List.all_append,mixOk0,mixOk1,mixOk2,mixOk3,Bool.and_self]
def families : List (List Pair) := mixRows.map (fun r => decode r.1)
def familiesArr : Array (List Pair) := families.toArray
theorem familiesArr_get_mem {i : Nat} (hi : i < familiesArr.size) : familiesArr[i]! ∈ families := by
 rw [getElem!_pos familiesArr i hi]
 have hi2 : i < families.length := by simpa [familiesArr] using hi
 simp [familiesArr]
theorem excludes_family {family chronological : List Pair} (hf : family ∈ families)
 (order : chronological.Perm family) {words : List Nat} (g : Generated chronological.reverse words) :
   ¬ Closure words target := by
 obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hf
 have hc := List.all_eq_true.mp mixChecked r hr
 obtain ⟨tag,good⟩ := paired_sound hc (List.mem_permutations'.mpr order)
 exact permCheck_sound good g
end Chronology
namespace Target.Producer
open Group4 Group4.Fanout Group4.CutCheck Group4.Finite Target ProducerWire ProducerOrder Finset
open scoped BigOperators
theorem y0 {α : Type} {p : α -> Bool} {xs : List α} {a : α}
   (ha : a ∈ xs) (hp : p a = true) : 1 <= xs.countP p := by
 induction xs with
 | nil => cases ha
 | cons x xs ih =>
   rw [List.countP_cons]
   rcases List.mem_cons.mp ha with rfl | hr
   · simp [hp]
   · have h1 := ih hr;split <;> omega
theorem yV {α : Type} {p : α -> Bool} {xs : List α} (hnd : xs.Nodup)
 {a b : α} (ha : a ∈ xs) (hb : b ∈ xs) (hne : a ≠ b) (hpa : p a = true) (hpb : p b = true) :
   2 <= xs.countP p := by
 induction xs with
 | nil => cases ha
 | cons x xs ih =>
   rw [List.nodup_cons] at hnd
   rw [List.countP_cons]
   rcases List.mem_cons.mp ha with rfl | ha'
   · rcases List.mem_cons.mp hb with rfl | hb'
     · exact absurd rfl hne
     · have h1 := y0 hb' hpb;simp only [hpa,ite_true];omega
   · rcases List.mem_cons.mp hb with rfl | hb'
     · have h1 := y0 ha' hpa;simp only [hpb,ite_true];omega
     · have h1 := ih hnd.2 ha' hb';split <;> omega
def zI (n u : Nat) (arcs : Arcs) (cols : List (List Nat)) : Bool :=
 let rows := (cols.head?.getD []).length
 (List.range (n + 1)).all fun s =>
   let vs := vY n u arcs cols s
   vs.isEmpty || Nat.ble 2 ((List.range rows).countP (wQ vs cols))
theorem cL {n u : Nat} {arcs : Arcs} {cols : List (List Nat)}
   (h : yB n u arcs cols = true) : zI n u arcs cols = true := by
 unfold yB at h;unfold zI;dsimp only at h ⊢
 apply List.all_eq_true.mpr;intro s hs
 have h1 := List.all_eq_true.mp h s hs
 simp only [Bool.or_eq_true,decide_eq_true_eq] at h1 ⊢
 rcases h1 with hemp | ⟨i,j,hne,hi,hj⟩
 · exact Or.inl hemp
 · right;rw [Nat.ble_eq]
   exact yV List.nodup_range (List.mem_range.mpr i.isLt)
     (List.mem_range.mpr j.isLt) (Fin.val_ne_of_ne hne) hi hj
def zU (n u : Nat) (arcs : Arcs) (cols : List (List Nat)) : Bool :=
 let rows := (cols.head?.getD []).length
 (List.range (n + 1)).all fun s =>
   let vs := v6 n u arcs cols s
   vs.isEmpty || Nat.ble 2 (
     (List.range rows).countP (fun j => v2 vs cols j false) +
     (List.range rows).countP (fun j => v2 vs cols j true))
theorem d4 {n u : Nat} {arcs : Arcs} {cols : List (List Nat)}
   (h : yP n u arcs cols = true) : zU n u arcs cols = true := by
 unfold yP at h;unfold zU;dsimp only at h ⊢
 apply List.all_eq_true.mpr;intro s hs
 have h1 := List.all_eq_true.mp h s hs
 simp only [Bool.or_eq_true,decide_eq_true_eq] at h1 ⊢
 rcases h1 with hemp | ⟨i,a,j,b,hne,hi,hj⟩
 · exact Or.inl hemp
 · right;rw [Nat.ble_eq]
   cases a <;> cases b
   · have hij : i ≠ j := hne.resolve_right (by decide)
     have := yV (p := fun k => v2 (v6 n u arcs cols s) cols k false)
       List.nodup_range (List.mem_range.mpr i.isLt) (List.mem_range.mpr j.isLt)
       (Fin.val_ne_of_ne hij) hi hj
     omega
   · have h1 := y0 (p := fun k => v2 (v6 n u arcs cols s) cols k false)
       (List.mem_range.mpr i.isLt) hi
     have h2 := y0 (p := fun k => v2 (v6 n u arcs cols s) cols k true)
       (List.mem_range.mpr j.isLt) hj
     omega
   · have h1 := y0 (p := fun k => v2 (v6 n u arcs cols s) cols k true)
       (List.mem_range.mpr i.isLt) hi
     have h2 := y0 (p := fun k => v2 (v6 n u arcs cols s) cols k false)
       (List.mem_range.mpr j.isLt) hj
     omega
   · have hij : i ≠ j := hne.resolve_right (by decide)
     have := yV (p := fun k => v2 (v6 n u arcs cols s) cols k true)
       List.nodup_range (List.mem_range.mpr i.isLt) (List.mem_range.mpr j.isLt)
       (Fin.val_ne_of_ne hij) hi hj
     omega
def hasTwoBits: Nat→Bool
 | 0=>false
 | k+1=>((k+1)&&&k) != 0
def aR: Nat→Nat→Bool
 | 0,0=>false
 | 0,b+1=>((b+1)&&&b) != 0
 | a+1,0=>((a+1)&&&a) != 0
 | _+1,_+1=>true
theorem d5 {m i j: Nat} (hlt: i < j)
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
theorem zO {m i j: Nat} (hij: i≠j)
   (hi: m.testBit i=true) (hj: m.testBit j=true): hasTwoBits m=true:= by
 cases m with
 | zero=>rw [Nat.zero_testBit] at hi;cases hi
 | succ k =>
   have haux: ∀ {a b: Nat},a < b→(k+1).testBit a=true→(k+1).testBit b=true→(k+1)&&&k≠0:= by
     intro a b hlt ha hb h0
     have hbit: ((k+1)&&&k).testBit b=true:= by
       have hsub: k=(k+1) - 1:= by omega
       rw [Nat.testBit_and,hb,hsub,d5 hlt ha hb];rfl
     rw [h0,Nat.zero_testBit] at hbit;cases hbit
   have hne: (k+1)&&&k≠0:= by
     rcases Nat.lt_or_gt_of_ne hij with hlt | hlt
     · exact haux hlt hi hj
     · exact haux hlt hj hi
   simp [hasTwoBits,hne]
theorem d1 {a b i j: Nat} (ha: a.testBit i=true) (hb: b.testBit j=true) :
   aR a b=true:= by
 cases a with
 | zero=>rw [Nat.zero_testBit] at ha;cases ha
 | succ a' =>
   cases b with
   | zero=>rw [Nat.zero_testBit] at hb;cases hb
   | succ b'=>rfl
theorem touchOk_of_left {a b i j: Nat} (hij: i≠j) (hi: a.testBit i=true) (hj: a.testBit j=true) :
   aR a b=true:= by
 have h2:=zO hij hi hj
 cases a with
 | zero=>rw [Nat.zero_testBit] at hi;cases hi
 | succ a' =>
   cases b with
   | zero=>simpa [aR,hasTwoBits] using h2
   | succ b'=>rfl
theorem fT {a b i j: Nat} (hij: i≠j) (hi: b.testBit i=true) (hj: b.testBit j=true) :
   aR a b=true:= by
 have h2:=zO hij hi hj
 cases a with
 | zero =>
   cases b with
   | zero=>rw [Nat.zero_testBit] at hi;cases hi
   | succ b'=>simpa [aR,hasTwoBits] using h2
 | succ a' =>
   cases b with
   | zero=>rw [Nat.zero_testBit] at hi;cases hi
   | succ b'=>rfl
def vN (p: Nat→Bool): List Nat→Nat
 | []=>0
 | x::xs=>(if p x then 1 else 0)+2 * vN p xs
theorem qR (p: Nat→Bool) (xs: List Nat) (j: Nat) :
   (vN p xs).testBit j=(if j < xs.length then p (xs.getD j 0) else false):= by
 induction xs generalizing j with
 | nil=>simp [vN]
 | cons x xs ih =>
   cases j with
   | zero =>
     simp only [vN,Nat.testBit_zero,List.length_cons,Nat.zero_lt_succ,ite_true,List.getD_cons_zero]
     cases p x <;> simp
   | succ k =>
     have hdiv: ((if p x then 1 else 0)+2 * vN p xs) / 2=vN p xs:= by
       cases p x <;> simp;omega
     simp only [vN,Nat.testBit_succ,hdiv,ih,List.length_cons,Nat.succ_lt_succ_iff,List.getD_cons_succ]
theorem bC {a b: Nat} (h: ∀ j,a.testBit j=true→b.testBit j=true) :
   a&&&b=a:= by
 apply Nat.eq_of_testBit_eq;intro j;rw [Nat.testBit_and]
 cases ha: a.testBit j
 · rfl
 · simp [h j ha]
theorem a4 {a R: Nat} (h: ∀ j < R,a.testBit j=true) :
   a&&&((1 <<< R) - 1)=(1 <<< R) - 1:= by
 have hm: (1 <<< R) - 1=2 ^ R - 1:= by simp [Nat.shiftLeft_eq]
 rw [hm];apply Nat.eq_of_testBit_eq;intro j
 rw [Nat.testBit_and,Nat.testBit_two_pow_sub_one]
 by_cases hj: j < R
 · simp [hj,h j hj]
 · simp [hj]
theorem yT {R j: Nat} (hj: j < R): ((1 <<< R) - 1).testBit j=true:= by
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
def qH (n u: Nat) (arcs: Arcs) (v: Nat) (col: List Nat): ColInfo :=
 let br:= !u.testBit v
 let cap:=qE n u arcs v
 { col:=col
   rmask:=vN (· != 0) col
   p1:=vN (·==1) col
   p2:=vN (·==2) col
   b0:=vN (fun x=>x.testBit 0) col
   b1:=vN (fun x=>x.testBit 1) col
   crit:=br&&Nat.ble cap (yR col)
   sat:=br&&Nat.ble cap (used col) }
def domUnion (d: List ColInfo): Nat:=d.foldl (fun acc ci=>acc|||ci.rmask) 0
theorem fI (d: List ColInfo) (init j: Nat) :
 (d.foldl (fun acc ci=>acc|||ci.rmask) init).testBit j =
   (init.testBit j||d.any (fun ci=>ci.rmask.testBit j)):= by
 induction d generalizing init with
 | nil=>simp
 | cons ci rest ih =>
   simp only [List.foldl_cons,ih,Nat.testBit_or,List.any_cons,Bool.or_assoc]
def yH (lo : Nat) : Nat -> Nat -> Nat
 | 0,_ => 0
 | k + 1,m => (if m.testBit (lo + k) then 1 else 0) + yH lo k m
def qG (lo : Nat) : Nat -> Nat -> Nat
 | 0,_ => 0
 | k + 1,m => (if m.testBit (lo + k) then 0 else 1) + qG lo k m
theorem yY (lo : Nat) : ∀ k a b,
   qG lo k a <= qG lo k (a ||| b) + yH lo k b
 | 0,_,_ => Nat.le_refl 0
 | k + 1,a,b => by
   simp only [qG,yH,Nat.testBit_or]
   have ih := yY lo k a b
   cases a.testBit (lo + k) <;> cases b.testBit (lo + k) <;> simp <;> omega
theorem wF (lo : Nat) : ∀ k m,
 (∀ j,j < k -> m.testBit (lo + j) = true) -> qG lo k m = 0
 | 0,_,_ => rfl
 | k + 1,m,h => by
   simp only [qG,h k (Nat.lt_succ_self k),ite_true,Nat.zero_add]
   exact wF lo k m (fun j hj => h j (Nat.lt_succ_of_lt hj))
theorem aL (lo : Nat) : ∀ k,qG lo k 0 = k
 | 0 => rfl
 | k + 1 => by
   simp only [qG,Nat.zero_testBit,Bool.false_eq_true,ite_false]
   rw [aL lo k];omega
def domMaxPop (lo extra : Nat) (d : List ColInfo) : Nat :=
 d.foldl (fun acc ci => let v := yH lo extra ci.rmask;if acc < v then v else acc) 0
theorem foldl_max_le (lo extra : Nat) (d : List ColInfo) (init : Nat) :
   init <= d.foldl (fun acc ci => let v := yH lo extra ci.rmask;if acc < v then v else acc) init := by
 induction d generalizing init with
 | nil => exact Nat.le_refl _
 | cons ci rest ih =>
   simp only [List.foldl_cons]
   have h1 : init <= (let v := yH lo extra ci.rmask;if init < v then v else init) := by
     dsimp only;split <;> omega
   exact Nat.le_trans h1 (ih _)
theorem domMaxPop_mem {lo extra : Nat} {d : List ColInfo} {ci : ColInfo} (h : ci ∈ d) :
   yH lo extra ci.rmask <= domMaxPop lo extra d := by
 unfold domMaxPop
 suffices ∀ init,yH lo extra ci.rmask ≤
     d.foldl (fun acc x => let v := yH lo extra x.rmask;if acc < v then v else acc) init from this 0
 induction d with
 | nil => cases h
 | cons x rest ih =>
   intro init
   simp only [List.foldl_cons]
   rcases List.mem_cons.mp h with rfl | hr
   · have h1 : yH lo extra ci.rmask ≤
         (let v := yH lo extra ci.rmask;if init < v then v else init) := by
       dsimp only;split <;> omega
     exact Nat.le_trans h1 (foldl_max_le lo extra rest _)
   · exact ih hr _
def a8 (d : List ColInfo) : Nat := d.foldl (fun acc ci => acc ||| ci.b0) 0
def a7 (d : List ColInfo) : Nat := d.foldl (fun acc ci => acc ||| ci.b1) 0
theorem foldl_lor_b0_tb (d : List ColInfo) (init j : Nat) :
   (d.foldl (fun acc ci => acc ||| ci.b0) init).testBit j =
   (init.testBit j || d.any (fun ci => ci.b0.testBit j)) := by
 induction d generalizing init with
 | nil => simp
 | cons ci rest ih => simp only [List.foldl_cons,ih,Nat.testBit_or,List.any_cons,Bool.or_assoc]
theorem foldl_lor_b1_tb (d : List ColInfo) (init j : Nat) :
   (d.foldl (fun acc ci => acc ||| ci.b1) init).testBit j =
   (init.testBit j || d.any (fun ci => ci.b1.testBit j)) := by
 induction d generalizing init with
 | nil => simp
 | cons ci rest ih => simp only [List.foldl_cons,ih,Nat.testBit_or,List.any_cons,Bool.or_assoc]
def aK (arcs : Arcs) (ub0 ub1 : List Nat) : Nat -> List (List ColInfo) -> List (List ColInfo)
 | _,[] => []
 | b,d :: rest =>
   (d.filter fun ci =>
     arcs.all fun (a,b') =>
       if b' == b && decide (a < ub0.length) then
         let m0 := ub0.getD a 0
         let m1 := ub1.getD a 0
         (ci.b0 &&& m0 == ci.b0) && (ci.b1 &&& m1 == ci.b1)
       else true) :: aK arcs ub0 ub1 (b + 1) rest
def vX (arcs : Arcs) (doms : List (List ColInfo)) : List (List ColInfo) :=
 aK arcs (doms.map a8) (doms.map a7) 0 doms
def yD {α : Type} : Nat -> List α -> List (Nat × α)
 | _,[] => []
 | k,x :: xs => (k,x) :: yD (k + 1) xs
theorem zT {α : Type} : ∀ {k : Nat} {xs : List α} {v : Nat} {x : α},
 (v,x) ∈ yD k xs -> ∃ j,∃ hj : j < xs.length,v = k + j /\ xs[j]'hj = x
 | _,[],_,_,hm => by cases hm
 | k,a :: as,v,x,hm => by
   rcases List.mem_cons.mp hm with h0 | h1
   · cases h0;exact ⟨0,Nat.zero_lt_succ _,(Nat.add_zero k).symm,rfl⟩
   · obtain ⟨j,hj,hv,hx⟩ := zT h1
     exact ⟨j + 1,Nat.succ_lt_succ hj,by omega,hx⟩
theorem wW {α : Type} : ∀ {k : Nat} {xs : List α} (j : Nat) (hj : j < xs.length),
 (k + j,xs[j]'hj) ∈ yD k xs
 | _,[],_,hj => by cases hj
 | k,a :: as,0,_ => by simp [yD]
 | k,a :: as,j + 1,hj => by
   have h := wW (k := k + 1) j (Nat.lt_of_succ_lt_succ hj)
   have heq : k + 1 + j = k + (j + 1) := by omega
   rw [heq] at h;exact List.mem_cons_of_mem _ h
theorem zipIdx_forall2 {α β : Type} {R : α -> β -> Prop} {xs : List α} {ys : List β}
 (h : List.Forall₂ R xs ys) (k : Nat) :
   List.Forall₂ (fun p q => p.1 = q.1 /\ R p.2 q.2) (yD k xs) (yD k ys) := by
 induction h generalizing k with
 | nil => exact List.Forall₂.nil
 | cons hxy _ ih => exact List.Forall₂.cons ⟨rfl,hxy⟩ (ih (k + 1))
theorem eU {α β : Type} {R : α -> β -> Prop} {xs : List α} {ys ys' : List β}
 (h : List.Forall₂ R xs ys) (hp : ys'.Perm ys) :
   ∃ xs',xs'.Perm xs /\ List.Forall₂ R xs' ys' := by
 induction hp generalizing xs with
 | nil => cases h;exact ⟨[],List.Perm.refl _,List.Forall₂.nil⟩
 | cons y _ ih =>
   cases h with
   | cons hxy hrest =>
     obtain ⟨xs',hpx,hfx⟩ := ih hrest
     exact ⟨_ :: xs',hpx.cons _,List.Forall₂.cons hxy hfx⟩
 | swap y1 y2 l =>
   cases h with
   | cons h1 hrest =>
     cases hrest with
     | cons h2 htail =>
       exact ⟨_ :: _ :: _,List.Perm.swap _ _ _,List.Forall₂.cons h2 (List.Forall₂.cons h1 htail)⟩
 | trans _ _ ih1 ih2 =>
   obtain ⟨xs1,hp1,hf1⟩ := ih2 h
   obtain ⟨xs2,hp2,hf2⟩ := ih1 hf1
   exact ⟨xs2,hp2.trans hp1,hf2⟩
def insDom (p : Nat × List ColInfo) : List (Nat × List ColInfo) -> List (Nat × List ColInfo)
 | [] => [p]
 | q :: qs => if p.2.length <= q.2.length then p :: q :: qs else q :: insDom p qs
def aF : List (Nat × List ColInfo) -> List (Nat × List ColInfo)
 | [] => []
 | p :: ps => insDom p (aF ps)
theorem insDom_perm (p : Nat × List ColInfo) (qs : List (Nat × List ColInfo)) :
   (insDom p qs).Perm (p :: qs) := by
 induction qs with
 | nil => exact List.Perm.refl _
 | cons q qs ih =>
   unfold insDom;split
   · exact List.Perm.refl _
   · exact (ih.cons q).trans (List.Perm.swap p q qs)
theorem sortDoms_perm (ps : List (Nat × List ColInfo)) : (aF ps).Perm ps := by
 induction ps with
 | nil => exact List.Perm.refl _
 | cons p ps ih => exact (insDom_perm p _).trans (ih.cons p)
def zQ (v : Nat) : List (Nat × ColInfo) -> Option ColInfo
 | [] => none
 | (k,ci) :: rest => if k == v then some ci else zQ v rest
theorem fJ {v : Nat} {ps : List (Nat × ColInfo)} {ci : ColInfo}
   (h : zQ v ps = some ci) : (v,ci) ∈ ps := by
 induction ps with
 | nil => cases h
 | cons p rest ih =>
   rcases p with ⟨k,c⟩;simp only [zQ] at h
   split at h
   · rename_i heq;cases h;rw [beq_iff_eq.mp heq];exact List.mem_cons_self
   · exact List.mem_cons_of_mem _ (ih h)
theorem findCol_of_mem {v : Nat} {c : ColInfo} {ps : List (Nat × ColInfo)}
 (hm : (v,c) ∈ ps) (huniq : ∀ c',(v,c') ∈ ps -> c' = c) :
   zQ v ps = some c := by
 induction ps with
 | nil => cases hm
 | cons p rest ih =>
   rcases p with ⟨k,c0⟩;simp only [zQ]
   split
   · rename_i heq
     have hk : k = v := beq_iff_eq.mp heq
     subst hk;congr 1;exact huniq c0 List.mem_cons_self
   · rename_i hne
     rcases List.mem_cons.mp hm with h0 | h1
     · cases h0;simp at hne
     · exact ih h1 (fun c' hc' => huniq c' (List.mem_cons_of_mem _ hc'))
def aX (n : Nat) (ps : List (Nat × ColInfo)) : List (List Nat) :=
 (List.range n).map fun v => match zQ v ps with | some ci => ci.col | none => []
def q6 (lo extra : Nat) :
 List (Nat × List ColInfo) -> List (Nat × List ColInfo × Nat × Nat) × Nat × Nat
 | [] => ([],0,0)
 | (v,d) :: ds =>
   let r := q6 lo extra ds
   ((v,d,r.2.1,r.2.2) :: r.1,domUnion d ||| r.2.1,domMaxPop lo extra d + r.2.2)
theorem zC (ps : List (Nat × ColInfo)) (init j : Nat) :
   (ps.foldl (fun acc p => acc ||| p.2.rmask) init).testBit j =
   (init.testBit j || ps.any (fun p => p.2.rmask.testBit j)) := by
 induction ps generalizing init with
 | nil => simp
 | cons p rest ih => simp only [List.foldl_cons,ih,Nat.testBit_or,List.any_cons,Bool.or_assoc]
theorem zR {lo extra : Nat} {ps : List (Nat × ColInfo)} {doms : List (Nat × List ColInfo)}
 (fit : List.Forall₂ (fun p d => p.1 = d.1 /\ p.2 ∈ d.2) ps doms) {p : Nat × ColInfo} (hp : p ∈ ps) (j : Nat)
   (hbit : p.2.rmask.testBit j = true) : (q6 lo extra doms).2.1.testBit j = true := by
 induction fit with
 | nil => cases hp
 | @cons x d xs ds hx _ ih =>
   rcases d with ⟨vd,dd⟩
   simp only [q6,Nat.testBit_or,Bool.or_eq_true]
   rcases List.mem_cons.mp hp with rfl | hr
   · left;rw [domUnion,fI,Bool.or_eq_true];exact Or.inr (List.any_eq_true.mpr ⟨p.2,hx.2,hbit⟩)
   · right;exact ih hr
theorem yZ {lo extra : Nat} {xs : List (Nat × ColInfo)} {ds : List (Nat × List ColInfo)}
 (fit : List.Forall₂ (fun p d => p.1 = d.1 /\ p.2 ∈ d.2) xs ds) (cov : Nat) :
 qG lo extra cov ≤
     qG lo extra (xs.foldl (fun acc p => acc ||| p.2.rmask) cov) + (q6 lo extra ds).2.2 := by
 induction fit generalizing cov with
 | nil => simp [q6]
 | @cons x d xrest drest hx _ ih =>
   rcases d with ⟨vd,dd⟩
   simp only [List.foldl_cons,q6]
   have h1 := yY lo extra cov x.2.rmask
   have h2 := ih (cov ||| x.2.rmask)
   have h3 := domMaxPop_mem (lo := lo) (extra := extra) hx.2
   dsimp only at h3;omega
def f1 (arcs : Arcs) (v : Nat) (ci : ColInfo) (past : List (Nat × ColInfo)) : Bool :=
 match arcs with
 | [] => true
 | _ => arcs.all fun (a,b) =>
   if a == v then
     match zQ b past with
     | none => true
     | some pb => (pb.b0 &&& ci.b0) == pb.b0 && (pb.b1 &&& ci.b1) == pb.b1
   else if b == v then
     match zQ a past with
     | none => true
     | some pa => (ci.b0 &&& pa.b0) == ci.b0 && (ci.b1 &&& pa.b1) == ci.b1
   else true
def wU (arcs : Arcs) (useSp : Bool) (fM lo extra : Nat) (finish : List (Nat × ColInfo) -> Bool) :
 List (Nat × List ColInfo × Nat × Nat) -> List (Nat × ColInfo) -> Nat -> Nat -> Nat -> Nat -> Nat -> Bool
 | [],past,cov,_,_,_,_ =>
   if (cov &&& fM) != fM then true else finish past
 | (v,dom,rM,rP) :: rest,past,cov,cp1,cp2,tb0,tb1 =>
   dom.all fun ci =>
     if !f1 arcs v ci past then true
     else
       let ncov := cov ||| ci.rmask
       if ((ncov ||| rM) &&& fM) != fM then true
       else if decide (rP < extra) && decide (rP < qG lo extra ncov) then true
       else if useSp && ci.crit then
         let ncp1 := cp1 &&& ci.p1;let ncp2 := cp2 &&& ci.p2
         if !hasTwoBits (ncp1 ||| ncp2) then true
         else if useSp && ci.sat then
           let ntb0 := tb0 &&& ci.b0;let ntb1 := tb1 &&& ci.b1
           if !aR ntb0 ntb1 then true
           else wU arcs useSp fM lo extra finish rest ((v,ci) :: past) ncov ncp1 ncp2 ntb0 ntb1
         else wU arcs useSp fM lo extra finish rest ((v,ci) :: past) ncov ncp1 ncp2 tb0 tb1
       else if useSp && ci.sat then
         let ntb0 := tb0 &&& ci.b0;let ntb1 := tb1 &&& ci.b1
         if !aR ntb0 ntb1 then true
         else wU arcs useSp fM lo extra finish rest ((v,ci) :: past) ncov cp1 cp2 ntb0 ntb1
       else wU arcs useSp fM lo extra finish rest ((v,ci) :: past) ncov cp1 cp2 tb0 tb1
theorem w1 {cb ca: List Nat} {R: Nat}
 (hlb: cb.length=R) (hla: ca.length=R)
 (hzip: (cb.zip ca).all (fun (x,y)=>x&&&y==x)=true) (bit: Nat) :
 vN (fun x=>x.testBit bit) cb&&&vN (fun x=>x.testBit bit) ca =
   vN (fun x=>x.testBit bit) cb:= by
 apply bC;intro j hj
 rw [qR] at hj ⊢
 split at hj
 · rename_i hlt
   have hlt': j < ca.length:= by omega
   rw [ite_eq_left hlt']
   have hmem: (cb[j]'hlt,ca[j]'hlt')∈cb.zip ca:= by
     rw [List.mem_iff_getElem];exact ⟨j,by simp [hlt,hlt'],by simp⟩
   have heq:=beq_iff_eq.mp (List.all_eq_true.mp hzip _ hmem)
   rw [List.getD_eq_getElem _ _ hlt] at hj
   rw [List.getD_eq_getElem _ _ hlt']
   have htb: (cb[j]'hlt&&&ca[j]'hlt').testBit bit=(cb[j]'hlt).testBit bit:=congrArg (·.testBit bit) heq
   rw [Nat.testBit_and,hj,Bool.true_and] at htb;exact htb
 · cases hj
theorem eV {n u R lo extra : Nat} {arcs : Arcs} {finish : List (Nat × ColInfo) -> Bool}
 {aC : List ColInfo} {aP : List (Nat × ColInfo)}
 (hloR : lo + extra = R) (hL : aC.length = n)
 (hP : aP.Perm (yD 0 aC))
 (hM : ∀ v (hv : v < n),aC[v]'(hL ▸ hv) = qH n u arcs v (aC[v]'(hL ▸ hv)).col)
 (hR : ∀ ci ∈ aC,ci.col.length = R)
 (harcs : zG arcs (aC.map ColInfo.col) = true)
 (hne : zL R (aC.map ColInfo.col) = true)
 (hsh : yB n u arcs (aC.map ColInfo.col) = true)
 (htch : yP n u arcs (aC.map ColInfo.col) = true) :
 ∀ {past tail : List (Nat × ColInfo)} {doms : List (Nat × List ColInfo)} {cov cp1 cp2 tb0 tb1 : Nat},
 past.reverse ++ tail = aP →
 List.Forall₂ (fun p d => p.1 = d.1 /\ p.2 ∈ d.2) tail doms →
 (∀ p ∈ past,∀ j,p.2.rmask.testBit j = true -> cov.testBit j = true) →
 (∀ j < R,(∀ p ∈ past,(decide (0 < vH n u) && p.2.crit) = true -> p.2.p1.testBit j = true) -> cp1.testBit j = true) →
 (∀ j < R,(∀ p ∈ past,(decide (0 < vH n u) && p.2.crit) = true -> p.2.p2.testBit j = true) -> cp2.testBit j = true) →
 (∀ j < R,(∀ p ∈ past,(decide (0 < vH n u) && p.2.sat) = true -> p.2.b0.testBit j = true) -> tb0.testBit j = true) →
 (∀ j < R,(∀ p ∈ past,(decide (0 < vH n u) && p.2.sat) = true -> p.2.b1.testBit j = true) -> tb1.testBit j = true) →
 wU arcs (decide (0 < vH n u)) ((1 <<< R) - 1) lo extra finish (q6 lo extra doms).1 past cov cp1 cp2 tb0 tb1 = true →
     ∃ res : List (Nat × ColInfo),res.Perm (yD 0 aC) /\ finish res = true := by
 have hPm : ∀ p ∈ aP,∃ hv : p.1 < n,aC[p.1]'(hL ▸ hv) = p.2 := by
   intro ⟨k,c⟩ hm
   obtain ⟨j,hj,hk,hc⟩ := zT (hP.mem_iff.mp hm)
   have hkj : k = j := by omega
   subst hkj;exact ⟨hL ▸ hj,hc⟩
 intro past tail doms cov cp1 cp2 tb0 tb1 hS hfit hcov hcp1 hcp2 htb0 htb1 ok
 induction hfit generalizing past cov cp1 cp2 tb0 tb1 with
 | nil =>
   have hrev : past.reverse = aP := by simpa using hS
   have hCF : (cov &&& ((1 <<< R) - 1)) = (1 <<< R) - 1 := by
     apply a4;intro j hj
     have hrow := List.all_eq_true.mp hne j (List.mem_range.mpr hj)
     obtain ⟨c,hc,hnz⟩ := List.any_eq_true.mp hrow
     rw [List.mem_map] at hc;obtain ⟨ci,hci,rfl⟩ := hc
     obtain ⟨k,hk,heq⟩ := List.getElem_of_mem hci
     have hlen : ci.col.length = R := hR ci hci
     have hrm : ci.rmask = vN (· != 0) ci.col := by
       have := hM k (hL ▸ hk);rw [heq] at this;exact congrArg ColInfo.rmask this
     have hkp : (k,ci) ∈ past := by
       have h1 : (0 + k,aC[k]'hk) ∈ yD 0 aC := wW (k := 0) k hk
       have h2 : (k,ci) ∈ aP := hP.mem_iff.mpr (by simpa [heq] using h1)
       rw [<- hrev] at h2;exact List.mem_reverse.mp h2
     apply hcov (k,ci) hkp j;rw [hrm,qR,ite_eq_left (by omega)];exact hnz
   simp only [q6,wU,hCF,bne_self_eq_false,Bool.false_eq_true,ite_false] at ok
   exact ⟨past,(List.reverse_perm past).symm.trans (hrev ▸ hP),ok⟩
 | @cons p d xs ds hx hfit ih =>
   rcases p with ⟨v,x⟩;rcases d with ⟨vd,dd⟩
   have hvd : vd = v := hx.1.symm;subst vd
   simp only [q6,wU] at ok
   have hstep := List.all_eq_true.mp ok x hx.2
   have hvx_all : (v,x) ∈ aP := hS ▸ List.mem_append_right _ List.mem_cons_self
   obtain ⟨hv_lt,hx_eq⟩ := hPm (v,x) hvx_all
   have hAS : f1 arcs v x past = true := by
     unfold f1
     cases harcs_eq : arcs with
     | nil => rfl
     | cons a0 as0 =>
       dsimp only;rw [<- harcs_eq];apply List.all_eq_true.mpr;intro ⟨a,b⟩ hab;dsimp only
       have hpair := List.all_eq_true.mp harcs (a,b) hab;dsimp only at hpair
       have get_col : ∀ k (hk : k < n),(aC.map ColInfo.col).getD k [] = (aC[k]'(hL ▸ hk)).col := by
         intro k hk
         have hk2 : k < (aC.map ColInfo.col).length := by simp [hL,hk]
         rw [List.getD_eq_getElem _ _ hk2,List.getElem_map]
       split
       · rename_i h1
         have ha_eq : a = v := beq_iff_eq.mp h1;rw [ha_eq] at hpair
         cases hfc : zQ b past with
         | none => rfl
         | some pb =>
           have hpb_all : (b,pb) ∈ aP := hS ▸ List.mem_append_left _ (List.mem_reverse.mpr (fJ hfc))
           obtain ⟨hb_lt,hpb_eq⟩ := hPm (b,pb) hpb_all
           dsimp only at hpb_eq hx_eq ⊢;rw [<- hpb_eq,← hx_eq];rw [get_col b hb_lt,get_col v hv_lt] at hpair
           have hb0 := congrArg ColInfo.b0 (hM b hb_lt);have ha0 := congrArg ColInfo.b0 (hM v hv_lt)
           have hb1 := congrArg ColInfo.b1 (hM b hb_lt);have ha1 := congrArg ColInfo.b1 (hM v hv_lt)
           rw [hb0,ha0,hb1,ha1,qH,qH];dsimp only
           have hlb : (aC[b]'(hL ▸ hb_lt)).col.length = R := hR _ (List.getElem_mem _)
           have hla : (aC[v]'(hL ▸ hv_lt)).col.length = R := hR _ (List.getElem_mem _)
           rw [w1 hlb hla hpair 0,w1 hlb hla hpair 1];simp
       · split
         · rename_i _ h2
           have hb_eq : b = v := beq_iff_eq.mp h2;rw [hb_eq] at hpair
           cases hfc : zQ a past with
           | none => rfl
           | some pa =>
             have hpa_all : (a,pa) ∈ aP := hS ▸ List.mem_append_left _ (List.mem_reverse.mpr (fJ hfc))
             obtain ⟨ha_lt,hpa_eq⟩ := hPm (a,pa) hpa_all
             dsimp only at hpa_eq hx_eq ⊢;rw [<- hpa_eq,← hx_eq];rw [get_col v hv_lt,get_col a ha_lt] at hpair
             have hb0 := congrArg ColInfo.b0 (hM v hv_lt);have ha0 := congrArg ColInfo.b0 (hM a ha_lt)
             have hb1 := congrArg ColInfo.b1 (hM v hv_lt);have ha1 := congrArg ColInfo.b1 (hM a ha_lt)
             rw [hb0,ha0,hb1,ha1,qH,qH];dsimp only
             have hlb : (aC[v]'(hL ▸ hv_lt)).col.length = R := hR _ (List.getElem_mem _)
             have hla : (aC[a]'(hL ▸ ha_lt)).col.length = R := hR _ (List.getElem_mem _)
             rw [w1 hlb hla hpair 0,w1 hlb hla hpair 1];simp
         · rfl
   simp only [hAS,Bool.not_true,Bool.false_eq_true,ite_false] at hstep
   have hncov : ∀ p ∈ ((v,x) :: past),∀ j,p.2.rmask.testBit j = true -> (cov ||| x.rmask).testBit j = true := by
     intro p hp j hbit
     rw [Nat.testBit_or,Bool.or_eq_true]
     rcases List.mem_cons.mp hp with rfl | hpr
     · exact Or.inr hbit
     · exact Or.inl (hcov p hpr j hbit)
   have hS' : ((v,x) :: past).reverse ++ xs = aP := by
     simpa [List.reverse_cons,List.append_assoc] using hS
   have hfull1 : (((cov ||| x.rmask) ||| (q6 lo extra ds).2.1) &&& ((1 <<< R) - 1)) = (1 <<< R) - 1 := by
     apply a4;intro j hj
     rw [Nat.testBit_or,Bool.or_eq_true]
     have hrow := List.all_eq_true.mp hne j (List.mem_range.mpr hj)
     obtain ⟨c,hc,hnz⟩ := List.any_eq_true.mp hrow
     rw [List.mem_map] at hc;obtain ⟨ci,hci,rfl⟩ := hc
     obtain ⟨k,hk,heq⟩ := List.getElem_of_mem hci
     have hlen : ci.col.length = R := hR ci hci
     have hrm : ci.rmask = vN (· != 0) ci.col := by
       have := hM k (hL ▸ hk);rw [heq] at this;exact congrArg ColInfo.rmask this
     have hbit : ci.rmask.testBit j = true := by rw [hrm,qR,ite_eq_left (by omega)];exact hnz
     have hkp : (k,ci) ∈ ((v,x) :: past).reverse ++ xs := by
       rw [hS'];exact hP.mem_iff.mpr (by simpa [heq] using wW (k := 0) k hk)
     rcases List.mem_append.mp hkp with hp' | ht
     · left;exact hncov (k,ci) (List.mem_reverse.mp hp') j hbit
     · right;exact zR (lo := lo) (extra := extra) hfit ht j hbit
   simp only [hfull1,bne_self_eq_false,Bool.false_eq_true,ite_false] at hstep
   have hpop_ok : qG lo extra (cov ||| x.rmask) <= (q6 lo extra ds).2.2 := by
     have hb := yZ (lo := lo) (extra := extra) hfit (cov ||| x.rmask)
     have hz : qG lo extra (xs.foldl (fun acc p => acc ||| p.2.rmask) (cov ||| x.rmask)) = 0 := by
       apply wF;intro j hj
       have hjR : lo + j < R := by omega
       have hrow := List.all_eq_true.mp hne (lo + j) (List.mem_range.mpr hjR)
       obtain ⟨c,hc,hnz⟩ := List.any_eq_true.mp hrow
       rw [List.mem_map] at hc;obtain ⟨ci,hci,rfl⟩ := hc
       obtain ⟨k,hk,heq⟩ := List.getElem_of_mem hci
       have hlen : ci.col.length = R := hR ci hci
       have hrm : ci.rmask = vN (· != 0) ci.col := by
         have := hM k (hL ▸ hk);rw [heq] at this;exact congrArg ColInfo.rmask this
       have hbit : ci.rmask.testBit (lo + j) = true := by rw [hrm,qR,ite_eq_left (by omega)];exact hnz
       have hkp : (k,ci) ∈ ((v,x) :: past).reverse ++ xs := by
         rw [hS'];exact hP.mem_iff.mpr (by simpa [heq] using wW (k := 0) k hk)
       rw [zC,Bool.or_eq_true]
       rcases List.mem_append.mp hkp with hp' | ht
       · left;exact hncov (k,ci) (List.mem_reverse.mp hp') (lo + j) hbit
       · right;exact List.any_eq_true.mpr ⟨(k,ci),ht,hbit⟩
     omega
   have hnp : decide ((q6 lo extra ds).2.2 < qG lo extra (cov ||| x.rmask)) = false := decide_eq_false (by omega)
   simp only [hnp,Bool.and_false,Bool.false_eq_true,ite_false] at hstep
   have hRE : ((aC.map ColInfo.col).head?.getD []).length = R := by
     cases hc : aC with
     | nil => rw [hc] at hL;simp at hL;omega
     | cons c0 cs => simp [hR c0 (hc ▸ List.mem_cons_self)]
   have mI : ∀ p ∈ ((v,x) :: past),∃ k,∃ hk : k < n,aC[k]'(hL ▸ hk) = p.2 := by
     intro p hp
     have hmem : p ∈ aP := hS' ▸ List.mem_append_left xs (List.mem_reverse.mpr hp)
     obtain ⟨hk,heq⟩ := hPm p hmem
     exact ⟨p.1,hk,heq⟩
   have hSB : ∀ {cp1' cp2' : Nat},
       (∀ j < R,(∀ p ∈ ((v,x) :: past),(decide (0 < vH n u) && p.2.crit) = true -> p.2.p1.testBit j = true) -> cp1'.testBit j = true) →
       (∀ j < R,(∀ p ∈ ((v,x) :: past),(decide (0 < vH n u) && p.2.crit) = true -> p.2.p2.testBit j = true) -> cp2'.testBit j = true) →
       (if (decide (0 < vH n u) && x.sat) = true then
         if !aR (tb0 &&& x.b0) (tb1 &&& x.b1) then true
         else wU arcs (decide (0 < vH n u)) ((1 <<< R) - 1) lo extra finish (q6 lo extra ds).1 ((v,x) :: past)
                (cov ||| x.rmask) cp1' cp2' (tb0 &&& x.b0) (tb1 &&& x.b1)
        else wU arcs (decide (0 < vH n u)) ((1 <<< R) - 1) lo extra finish (q6 lo extra ds).1 ((v,x) :: past)
               (cov ||| x.rmask) cp1' cp2' tb0 tb1) = true →
       ∃ res : List (Nat × ColInfo),res.Perm (yD 0 aC) /\ finish res = true := by
     intro cp1' cp2' hcp1' hcp2' hbr
     by_cases hxs : (decide (0 < vH n u) && x.sat) = true
     · rw [ite_eq_left hxs] at hbr
       have hntb0 : ∀ j < R,(∀ p ∈ ((v,x) :: past),(decide (0 < vH n u) && p.2.sat) = true -> p.2.b0.testBit j = true) →
           (tb0 &&& x.b0).testBit j = true := by
         intro j hj hall
         rw [Nat.testBit_and,htb0 j hj (fun p hp h => hall p (List.mem_cons_of_mem _ hp) h),
             hall (v,x) List.mem_cons_self hxs];rfl
       have hntb1 : ∀ j < R,(∀ p ∈ ((v,x) :: past),(decide (0 < vH n u) && p.2.sat) = true -> p.2.b1.testBit j = true) →
           (tb1 &&& x.b1).testBit j = true := by
         intro j hj hall
         rw [Nat.testBit_and,htb1 j hj (fun p hp h => hall p (List.mem_cons_of_mem _ hp) h),
             hall (v,x) List.mem_cons_self hxs];rfl
       have htok : aR (tb0 &&& x.b0) (tb1 &&& x.b1) = true := by
         have hsp : decide (0 < vH n u) = true := (Bool.and_eq_true _ _).mp hxs |>.1
         have hxsat : x.sat = true := (Bool.and_eq_true _ _).mp hxs |>.2
         have htch_n := List.all_eq_true.mp htch n (List.mem_range.mpr (Nat.lt_succ_self n))
         simp only [Bool.or_eq_true,decide_eq_true_eq] at htch_n
         have hXT : v ∈ v6 n u arcs (aC.map ColInfo.col) n := by
           simp only [v6,List.mem_filter,List.mem_range,Bool.and_eq_true]
           refine ⟨hv_lt,?_,by simp [qM,hsp]⟩
           have hmk := hM v hv_lt;rw [hx_eq] at hmk
           have hst := congrArg ColInfo.sat hmk
           rw [hst,qH] at hxsat;dsimp only at hxsat
           rw [Bool.and_eq_true,Nat.ble_eq] at hxsat
           have hcE : (aC.map ColInfo.col).getD v [] = x.col := by
             have h2 : v < (aC.map ColInfo.col).length := by simp [hL,hv_lt]
             rw [List.getD_eq_getElem _ _ h2,List.getElem_map,hx_eq]
           rw [hcE];simp [hxsat.1,hxsat.2]
         have hNT : (v6 n u arcs (aC.map ColInfo.col) n).isEmpty = false :=
           List.isEmpty_eq_false_iff_exists_mem.mpr ⟨v,hXT⟩
         rcases htch_n with hemp | ⟨i,a,j,b,hne_ij,hi,hj⟩
         · rw [hNT] at hemp;cases hemp
         · have hiR : i.val < R := hRE ▸ i.isLt
           have hjR : j.val < R := hRE ▸ j.isLt
           have cTg : ∀ p ∈ ((v,x) :: past),(decide (0 < vH n u) && p.2.sat) = true →
               ∃ k,∃ hk : k < n,aC[k]'(hL ▸ hk) = p.2 /\ k ∈ v6 n u arcs (aC.map ColInfo.col) n := by
             intro p hp hcs
             obtain ⟨k,hk,heq⟩ := mI p hp
             have hmk := hM k hk;rw [heq] at hmk
             have hst := congrArg ColInfo.sat hmk
             have hcs2 := ((Bool.and_eq_true _ _).mp hcs).2
             rw [hst,qH] at hcs2;dsimp only at hcs2
             rw [Bool.and_eq_true,Nat.ble_eq] at hcs2
             have hcE : (aC.map ColInfo.col).getD k [] = p.2.col := by
               have h2 : k < (aC.map ColInfo.col).length := by simp [hL,hk]
               rw [List.getD_eq_getElem _ _ h2,List.getElem_map,heq]
             refine ⟨k,hk,heq,?_⟩
             simp only [v6,List.mem_filter,List.mem_range,Bool.and_eq_true]
             refine ⟨hk,?_,by simp [qM,hsp]⟩
             rw [hcE];simp [hcs2.1,hcs2.2]
           have touch0 : ∀ r (hr : r < R),
               v2 (v6 n u arcs (aC.map ColInfo.col) n) (aC.map ColInfo.col) r false = true →
               (tb0 &&& x.b0).testBit r = true := by
             intro r hr hp;apply hntb0 r hr;intro p hpm hcs
             obtain ⟨k,hk,heq,hkg⟩ := cTg p hpm hcs
             have hmk := hM k hk;rw [heq] at hmk
             have hb0 := congrArg ColInfo.b0 hmk
             have hlen := hR p.2 (heq ▸ List.getElem_mem (hL ▸ hk))
             have hcE : (aC.map ColInfo.col).getD k [] = p.2.col := by
               have h2 : k < (aC.map ColInfo.col).length := by simp [hL,hk]
               rw [List.getD_eq_getElem _ _ h2,List.getElem_map,heq]
             rw [hb0,qH];dsimp only;rw [qR,ite_eq_left (by omega)]
             have := List.all_eq_true.mp hp k hkg;rw [hcE] at this;exact this
           have touch1 : ∀ r (hr : r < R),
               v2 (v6 n u arcs (aC.map ColInfo.col) n) (aC.map ColInfo.col) r true = true →
               (tb1 &&& x.b1).testBit r = true := by
             intro r hr hp;apply hntb1 r hr;intro p hpm hcs
             obtain ⟨k,hk,heq,hkg⟩ := cTg p hpm hcs
             have hmk := hM k hk;rw [heq] at hmk
             have hb1 := congrArg ColInfo.b1 hmk
             have hlen := hR p.2 (heq ▸ List.getElem_mem (hL ▸ hk))
             have hcE : (aC.map ColInfo.col).getD k [] = p.2.col := by
               have h2 : k < (aC.map ColInfo.col).length := by simp [hL,hk]
               rw [List.getD_eq_getElem _ _ h2,List.getElem_map,heq]
             rw [hb1,qH];dsimp only;rw [qR,ite_eq_left (by omega)]
             have := List.all_eq_true.mp hp k hkg;rw [hcE] at this;exact this
           cases a <;> cases b
           · exact touchOk_of_left (Fin.val_ne_of_ne (hne_ij.resolve_right (by decide))) (touch0 i.val hiR hi) (touch0 j.val hjR hj)
           · exact d1 (touch0 i.val hiR hi) (touch1 j.val hjR hj)
           · exact d1 (touch0 j.val hjR hj) (touch1 i.val hiR hi)
           · exact fT (Fin.val_ne_of_ne (hne_ij.resolve_right (by decide))) (touch1 i.val hiR hi) (touch1 j.val hjR hj)
       simp only [htok,Bool.not_true,Bool.false_eq_true,ite_false] at hbr
       exact ih hS' hncov hcp1' hcp2' hntb0 hntb1 hbr
     · rw [ite_eq_right hxs] at hbr
       exact ih hS' hncov hcp1' hcp2'
         (fun j hj hall => htb0 j hj (fun p hp h => hall p (List.mem_cons_of_mem _ hp) h))
         (fun j hj hall => htb1 j hj (fun p hp h => hall p (List.mem_cons_of_mem _ hp) h))
         hbr
   by_cases hxc : (decide (0 < vH n u) && x.crit) = true
   · rw [ite_eq_left hxc] at hstep
     have hncp1 : ∀ j < R,(∀ p ∈ ((v,x) :: past),(decide (0 < vH n u) && p.2.crit) = true -> p.2.p1.testBit j = true) →
         (cp1 &&& x.p1).testBit j = true := by
       intro j hj hall
       rw [Nat.testBit_and,hcp1 j hj (fun p hp h => hall p (List.mem_cons_of_mem _ hp) h),
           hall (v,x) List.mem_cons_self hxc];rfl
     have hncp2 : ∀ j < R,(∀ p ∈ ((v,x) :: past),(decide (0 < vH n u) && p.2.crit) = true -> p.2.p2.testBit j = true) →
         (cp2 &&& x.p2).testBit j = true := by
       intro j hj hall
       rw [Nat.testBit_and,hcp2 j hj (fun p hp h => hall p (List.mem_cons_of_mem _ hp) h),
           hall (v,x) List.mem_cons_self hxc];rfl
     have htwo : hasTwoBits ((cp1 &&& x.p1) ||| (cp2 &&& x.p2)) = true := by
       have hsp : decide (0 < vH n u) = true := (Bool.and_eq_true _ _).mp hxc |>.1
       have hxcrit : x.crit = true := (Bool.and_eq_true _ _).mp hxc |>.2
       have hsh_n := List.all_eq_true.mp hsh n (List.mem_range.mpr (Nat.lt_succ_self n))
       simp only [Bool.or_eq_true,decide_eq_true_eq] at hsh_n
       have hXC : v ∈ vY n u arcs (aC.map ColInfo.col) n := by
         simp only [vY,List.mem_filter,List.mem_range,Bool.and_eq_true]
         refine ⟨hv_lt,?_,by simp [qM,hsp]⟩
         have hmk := hM v hv_lt;rw [hx_eq] at hmk
         have hcr := congrArg ColInfo.crit hmk
         rw [hcr,qH] at hxcrit;dsimp only at hxcrit
         rw [Bool.and_eq_true,Nat.ble_eq] at hxcrit
         have hcE : (aC.map ColInfo.col).getD v [] = x.col := by
           have h2 : v < (aC.map ColInfo.col).length := by simp [hL,hv_lt]
           rw [List.getD_eq_getElem _ _ h2,List.getElem_map,hx_eq]
         rw [dX,hcE];simp [hxcrit.1,hxcrit.2]
       have hNC : (vY n u arcs (aC.map ColInfo.col) n).isEmpty = false :=
         List.isEmpty_eq_false_iff_exists_mem.mpr ⟨v,hXC⟩
       rcases hsh_n with hemp | ⟨i,j,hne_ij,hi,hj⟩
       · rw [hNC] at hemp;cases hemp
       · have hiR : i.val < R := hRE ▸ i.isLt
         have hjR : j.val < R := hRE ▸ j.isLt
         have pI : ∀ r (hr : r < R),
             wQ (vY n u arcs (aC.map ColInfo.col) n) (aC.map ColInfo.col) r = true →
             ((cp1 &&& x.p1) ||| (cp2 &&& x.p2)).testBit r = true := by
           intro r hr hp
           simp only [wQ,List.any_cons,List.any_nil,Bool.or_false,Bool.or_eq_true,List.all_eq_true] at hp
           rw [Nat.testBit_or,Bool.or_eq_true]
           have cCg : ∀ p ∈ ((v,x) :: past),(decide (0 < vH n u) && p.2.crit) = true →
               ∃ k,∃ hk : k < n,aC[k]'(hL ▸ hk) = p.2 /\ k ∈ vY n u arcs (aC.map ColInfo.col) n := by
             intro p hpm hcc
             obtain ⟨k,hk,heq⟩ := mI p hpm
             have hmk := hM k hk;rw [heq] at hmk
             have hcr := congrArg ColInfo.crit hmk
             have hcc2 := ((Bool.and_eq_true _ _).mp hcc).2
             rw [hcr,qH] at hcc2;dsimp only at hcc2
             rw [Bool.and_eq_true,Nat.ble_eq] at hcc2
             have hcE : (aC.map ColInfo.col).getD k [] = p.2.col := by
               have h2 : k < (aC.map ColInfo.col).length := by simp [hL,hk]
               rw [List.getD_eq_getElem _ _ h2,List.getElem_map,heq]
             refine ⟨k,hk,heq,?_⟩
             simp only [vY,List.mem_filter,List.mem_range,Bool.and_eq_true]
             refine ⟨hk,?_,by simp [qM,hsp]⟩
             rw [dX,hcE];simp [hcc2.1,hcc2.2]
           rcases hp with h1 | h2
           · left;apply hncp1 r hr;intro p hpm hcc
             obtain ⟨k,hk,heq,hkg⟩ := cCg p hpm hcc
             have hmk := hM k hk;rw [heq] at hmk
             have hp1 := congrArg ColInfo.p1 hmk
             have hlen := hR p.2 (heq ▸ List.getElem_mem (hL ▸ hk))
             have hcE : (aC.map ColInfo.col).getD k [] = p.2.col := by
               have h2 : k < (aC.map ColInfo.col).length := by simp [hL,hk]
               rw [List.getD_eq_getElem _ _ h2,List.getElem_map,heq]
             rw [hp1,qH];dsimp only;rw [qR,ite_eq_left (by omega)]
             have := h1 k hkg;rwa [hcE] at this
           · right;apply hncp2 r hr;intro p hpm hcc
             obtain ⟨k,hk,heq,hkg⟩ := cCg p hpm hcc
             have hmk := hM k hk;rw [heq] at hmk
             have hp2 := congrArg ColInfo.p2 hmk
             have hlen := hR p.2 (heq ▸ List.getElem_mem (hL ▸ hk))
             have hcE : (aC.map ColInfo.col).getD k [] = p.2.col := by
               have h2 : k < (aC.map ColInfo.col).length := by simp [hL,hk]
               rw [List.getD_eq_getElem _ _ h2,List.getElem_map,heq]
             rw [hp2,qH];dsimp only;rw [qR,ite_eq_left (by omega)]
             have := h2 k hkg;rwa [hcE] at this
         exact zO (Fin.val_ne_of_ne hne_ij) (pI i.val hiR hi) (pI j.val hjR hj)
     simp only [htwo,Bool.not_true,Bool.false_eq_true,ite_false] at hstep
     exact hSB hncp1 hncp2 hstep
   · rw [ite_eq_right hxc] at hstep
     exact hSB
       (fun j hj hall => hcp1 j hj (fun p hp h => hall p (List.mem_cons_of_mem _ hp) h))
       (fun j hj hall => hcp2 j hj (fun p hp h => hall p (List.mem_cons_of_mem _ hp) h))
       hstep
theorem column_length_eq {v: Nat} {rows: List Constraint} {k: Nat} {c: List Nat}
   (hc: c∈a9 v rows k): c.length=rows.length:= by
 induction rows generalizing k c with
 | nil=>simp [a9] at hc;subst hc;rfl
 | cons r more ih =>
   simp only [a9,List.mem_flatMap] at hc
   obtain ⟨x,_,hx⟩:=hc
   split at hx
   · simp only [List.mem_map] at hx
     obtain ⟨c',hc',rfl⟩:=hx
     simp [ih hc']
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
 ⟨q,vN (· != 0) q,vN (· == 1) q,vN (· == 2) q,vN (fun x => x.testBit 0) q,vN (fun x => x.testBit 1) q,yR q,used q⟩
def rNz (a1 a2 a3 : Bool) (z : R0) : List R0 :=
 (if a1 then [rC 1 z] else [])++(if a2 then [rC 2 z] else [])++(if a3 then [rC 3 z] else [])
def rSh (v : Nat) : List Constraint -> Nat -> List R0
 | [],_ => [⟨[],0,0,0,0,0,0,0⟩]
 | c::m,0 => if allows c v 0 then (rSh v m 0).map (rC 0) else []
 | c::m,k+1 =>
   let a1:=allows c v 1;let a2:=allows c v 2;let a3:=allows c v 3
   (if allows c v 0 then (rSh v m (k+1)).map (rC 0) else [])++(if a1||a2||a3 then (rSh v m k).flatMap (rNz a1 a2 a3) else [])
def cCF (n u : Nat) (arcs : Arcs) (v : Nat) (rs : List Constraint) (k : Nat) : List ColInfo :=
 let br:= !u.testBit v;let cap:=qE n u arcs v
 (rSh v rs k).map fun z => ⟨z.c,z.r,z.p1,z.p2,z.b0,z.b1,br&&Nat.ble cap z.pc,br&&Nat.ble cap z.us⟩
theorem rSh_m {v : Nat} {rs : List Constraint} : ∀ {k : Nat} {q : List Nat},q ∈ a9 v rs k -> mR0 q ∈ rSh v rs k := by
 induction rs with
 | nil => intro k q hq;simp only [a9,List.mem_singleton] at hq;subst hq;simp [rSh,mR0,vN,yR,used]
 | cons c m ih =>
   intro k q hq;simp only [a9,List.mem_flatMap] at hq;obtain ⟨x,hx,hs⟩:=hq
   have hx4 : x=0∨x=1∨x=2∨x=3 := by simp only [List.mem_range] at hx;omega
   cases k with
   | zero =>
     rcases hx4 with rfl|rfl|rfl|rfl
     · simp only [beq_self_eq_true,Bool.true_or,Bool.and_true] at hs
       split at hs
       · rename_i h0;simp only [rSh,h0,ite_true,List.mem_map] at hs ⊢;obtain ⟨tl,htl,rfl⟩:=hs;exact ⟨mR0 tl,ih htl,by simp [rC,mR0,vN,yR,used]⟩
       · cases hs
     all_goals simp at hs
   | succ k1 =>
     rw [rSh,List.mem_append]
     rcases hx4 with rfl|rfl|rfl|rfl
     · left;simp only [beq_self_eq_true,Bool.true_or,Bool.and_true] at hs
       split at hs
       · rename_i h0;simp only [h0,ite_true,List.mem_map] at hs ⊢;obtain ⟨tl,htl,rfl⟩:=hs;exact ⟨mR0 tl,ih htl,by simp [rC,mR0,vN,yR,used]⟩
       · cases hs
     all_goals
       right;split at hs
       · rename_i hc;have ha:=(Bool.and_eq_true _ _ |>.mp hc).1
         simp only [ha,Bool.true_or,Bool.or_true,ite_true,List.mem_flatMap,List.mem_map] at hs ⊢;obtain ⟨tl,htl,rfl⟩:=hs
         exact ⟨mR0 tl,ih htl,by simp [rNz,rC,mR0,vN,yR,used];repeat' (first|constructor|omega)⟩
       · cases hs
theorem cCF_m {n u v k : Nat} {arcs : Arcs} {rs : List Constraint} {q : List Nat} (h : q ∈ a9 v rs k) : qH n u arcs v q ∈ cCF n u arcs v rs k :=
 List.mem_map.mpr ⟨mR0 q,rSh_m h,rfl⟩
def qW (n u: Nat) (arcs: Arcs) (rows: List Constraint) (caps: List (Nat×Nat)): List (List ColInfo) :=
 caps.map fun vk=>cCF n u arcs vk.1 rows vk.2
theorem d8 {n u: Nat} {arcs: Arcs} {rows: List Constraint}
 {caps: List (Nat×Nat)} {cols: List (List Nat)} (h: cols∈z8 rows caps) :
 ∃ cis: List ColInfo,∃ hlen: cis.length=caps.length,
 cis.map ColInfo.col=cols ∧
 (∀ i (hi: i < caps.length),cis[i]'(hlen▸hi)=qH n u arcs (caps[i]'hi).1 (cis[i]'(hlen▸hi)).col) ∧
 (∀ ci∈cis,ci.col.length=rows.length) ∧
     List.Forall₂ (·∈·) cis (qW n u arcs rows caps):= by
 induction caps generalizing cols with
 | nil =>
   simp only [z8,List.mem_singleton] at h;subst h
   exact ⟨[],rfl,rfl,(fun _ hi=>by cases hi),(fun _ hc=>by cases hc),List.Forall₂.nil⟩
 | cons vk rest ih =>
   simp only [z8,List.mem_flatMap,List.mem_map] at h
   obtain ⟨col,hcol,cs,hcs,rfl⟩:=h
   obtain ⟨cis,hlen,hmap,hmk,hR,hfit⟩:=ih hcs
   let ci0:=qH n u arcs vk.1 col
   refine ⟨ci0::cis,by simp [hlen],?_,?_,?_,?_⟩
   · simp [ci0,qH,hmap]
   · intro i hi
     cases i with
     | zero=>simp [ci0,qH]
     | succ j =>
       have hj: j < rest.length:=Nat.lt_of_succ_lt_succ hi
       simpa using hmk j hj
   · intro ci hci
     rcases List.mem_cons.mp hci with rfl | hr
     · exact column_length_eq hcol
     · exact hR ci hr
   · exact List.Forall₂.cons (cCF_m hcol) hfit
theorem dU {n u R : Nat} {arcs : Arcs} {cis : List ColInfo} {doms : List (List ColInfo)}
 (hlen : cis.length = n)
 (hmk : ∀ v (hv : v < n),cis[v]'(hlen ▸ hv) = qH n u arcs v (cis[v]'(hlen ▸ hv)).col)
 (hR : ∀ ci ∈ cis,ci.col.length = R)
 (harcs : zG arcs (cis.map ColInfo.col) = true)
   (hfit : List.Forall₂ (· ∈ ·) cis doms) :
   List.Forall₂ (· ∈ ·) cis (vX arcs doms) := by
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
     List.Forall₂ (· ∈ ·) xs (aK arcs (doms.map a8) (doms.map a7) b ds) := by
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
         rw [hb_eq] at hab
         have ha_n : a < n := hdlen ▸ ha_d
         have hpair := List.all_eq_true.mp harcs (a,b) hab;dsimp only at hpair
         have hca_col : (cis.map ColInfo.col).getD a [] = (cis[a]'(hlen ▸ ha_n)).col := by
           have h1 : a < (cis.map ColInfo.col).length := by simp [hlen,ha_n]
           rw [List.getD_eq_getElem _ _ h1,List.getElem_map]
         have hcb_col : (cis.map ColInfo.col).getD b [] = (cis[b]'(hlen ▸ hb_n)).col := by
           have h1 : b < (cis.map ColInfo.col).length := by simp [hlen,hb_n]
           rw [List.getD_eq_getElem _ _ h1,List.getElem_map]
         rw [hca_col,hcb_col] at hpair
         have hlb : (cis[b]'(hlen ▸ hb_n)).col.length = R := hR _ (List.getElem_mem _)
         have hla : (cis[a]'(hlen ▸ ha_n)).col.length = R := hR _ (List.getElem_mem _)
         have hb0 := congrArg ColInfo.b0 (hmk b hb_n)
         have ha0 := congrArg ColInfo.b0 (hmk a ha_n)
         have hb1 := congrArg ColInfo.b1 (hmk b hb_n)
         have ha1 := congrArg ColInfo.b1 (hmk a ha_n)
         have hsub0 : ci.b0 &&& (cis[a]'(hlen ▸ ha_n)).b0 = ci.b0 := by
           rw [hci,hb0,ha0,qH,qH];dsimp only
           exact w1 hlb hla hpair 0
         have hsub1 : ci.b1 &&& (cis[a]'(hlen ▸ ha_n)).b1 = ci.b1 := by
           rw [hci,hb1,ha1,qH,qH];dsimp only
           exact w1 hlb hla hpair 1
         have hm0 : (doms.map a8).getD a 0 = a8 (doms[a]'(hdlen ▸ ha_n)) := by
           have h1 : a < (doms.map a8).length := by simp [hdlen,ha_n]
           rw [List.getD_eq_getElem _ _ h1,List.getElem_map]
         have hm1 : (doms.map a7).getD a 0 = a7 (doms[a]'(hdlen ▸ ha_n)) := by
           have h1 : a < (doms.map a7).length := by simp [hdlen,ha_n]
           rw [List.getD_eq_getElem _ _ h1,List.getElem_map]
         rw [hm0,hm1,Bool.and_eq_true,beq_iff_eq,beq_iff_eq]
         refine ⟨bC fun j hj => ?_,bC fun j hj => ?_⟩
         · have hja : (cis[a]'(hlen ▸ ha_n)).b0.testBit j = true := by
             have := congrArg (·.testBit j) hsub0;rw [Nat.testBit_and,hj,Bool.true_and] at this;exact this
           rw [a8,foldl_lor_b0_tb,Bool.or_eq_true]
           exact Or.inr (List.any_eq_true.mpr ⟨_,get_mem hfit a (hlen ▸ ha_n) (hdlen ▸ ha_n),hja⟩)
         · have hja : (cis[a]'(hlen ▸ ha_n)).b1.testBit j = true := by
             have := congrArg (·.testBit j) hsub1;rw [Nat.testBit_and,hj,Bool.true_and] at this;exact this
           rw [a7,foldl_lor_b1_tb,Bool.or_eq_true]
           exact Or.inr (List.any_eq_true.mpr ⟨_,get_mem hfit a (hlen ▸ ha_n) (hdlen ▸ ha_n),hja⟩)
       · rfl
     · obtain ⟨hbi,heq⟩ := hidx (i + 1) (Nat.succ_lt_succ hi)
       have hsub_i : (b + 1) + i = b + (i + 1) := by omega
       exact ⟨by omega,by simpa [hsub_i] using heq⟩
 exact haux 0 cis doms hfit fun i hi => ⟨by omega,by simp⟩
def cChNe (n u : Nat) (arcs : Arcs) (rows : List Constraint) :
 List (Nat × Nat) -> Option (List (List ColInfo))
 | [] => some []
 | vk :: rest =>
   let d := cCF n u arcs vk.1 rows vk.2
   if d.isEmpty then none else
   match cChNe n u arcs rows rest with
   | none => none
   | some ds => some (d :: ds)
theorem cChNe_eq (n u : Nat) (arcs : Arcs) (rows : List Constraint) :
 ∀ {cis : List ColInfo} {caps : List (Nat × Nat)},
     List.Forall₂ (· ∈ ·) cis (qW n u arcs rows caps) →
     cChNe n u arcs rows caps = some (qW n u arcs rows caps)
 | [],[],_ => rfl
 | [],_ :: _,h => by cases h
 | _ :: _,[],h => by cases h
 | ci :: _,vk :: caps,h => by
   cases h with
   | cons hmem hrest =>
     have hne : (cCF n u arcs vk.1 rows vk.2).isEmpty = false :=
       List.isEmpty_eq_false_iff_exists_mem.mpr ⟨ci,hmem⟩
     have ih := cChNe_eq n u arcs rows hrest
     simp only [cChNe,hne,Bool.false_eq_true,ite_false,ih];rfl
theorem cD {α : Type} : ∀ {xs : List α} {ds : List (List α)},
   List.Forall₂ (· ∈ ·) xs ds -> ds.any List.isEmpty = false
 | [],[],_ => rfl
 | [],_ :: _,h => by cases h
 | _ :: _,[],h => by cases h
 | x :: _,d :: _,h => by
   cases h with
   | cons hmem hrest =>
     have h1 : d.isEmpty = false := List.isEmpty_eq_false_iff_exists_mem.mpr ⟨x,hmem⟩
     simp only [List.any_cons,h1,Bool.false_or]
     exact cD hrest
theorem d9 {arcs : Arcs} {useSp : Bool} {fM lo extra : Nat}
 {finish : List (Nat × ColInfo) -> Bool} {doms : List (Nat × List ColInfo)}
   (ok : (match q6 lo extra doms with
     | (pairs,tR,tP) =>
       if (tR &&& fM) != fM then true
       else if tP < extra then true
       else wU arcs useSp fM lo extra finish pairs [] 0 fM fM fM fM) = true)
   (ht : ((q6 lo extra doms).2.1 &&& fM) = fM)
   (hp : extra <= (q6 lo extra doms).2.2) :
   wU arcs useSp fM lo extra finish (q6 lo extra doms).1 [] 0 fM fM fM fM = true := by
 generalize hd : q6 lo extra doms = dr at ok ht hp ⊢
 rcases dr with ⟨pairs,tR,tP⟩;dsimp only at ok ht hp ⊢;rw [ht] at ok
 simp only [bne_self_eq_false,Bool.false_eq_true,ite_false] at ok
 rw [ite_eq_right (by omega)] at ok;exact ok
theorem walkOpt_sound {n u : Nat} {arcs : Arcs} {rows : List Constraint} {caps : List (Nat × Nat)}
 {useSp : Bool} {fM lo extra : Nat} {finish : List (Nat × ColInfo) -> Bool}
 {cis : List ColInfo}
   (ok : (match cChNe n u arcs rows caps with
     | none => true
     | some ds0 =>
       let ds := if arcs.isEmpty then ds0 else vX arcs ds0
       if ds.any List.isEmpty then true
       else
         let sdoms := aF (yD 0 ds)
         match q6 lo extra sdoms with
         | (pairs,tR,tP) =>
           if (tR &&& fM) != fM then true
           else if tP < extra then true
           else wU arcs useSp fM lo extra finish pairs [] 0 fM fM fM fM) = true)
   (hfit0 : List.Forall₂ (· ∈ ·) cis (qW n u arcs rows caps))
   (hfit : List.Forall₂ (· ∈ ·) cis (if arcs.isEmpty then qW n u arcs rows caps else vX arcs (qW n u arcs rows caps)))
   (ht : ((q6 lo extra (aF (yD 0 (if arcs.isEmpty then qW n u arcs rows caps else vX arcs (qW n u arcs rows caps))))).2.1 &&& fM) = fM)
   (hp : extra <= (q6 lo extra (aF (yD 0 (if arcs.isEmpty then qW n u arcs rows caps else vX arcs (qW n u arcs rows caps))))).2.2) :
   wU arcs useSp fM lo extra finish (q6 lo extra (aF (yD 0 (if arcs.isEmpty then qW n u arcs rows caps else vX arcs (qW n u arcs rows caps))))).1 [] 0 fM fM fM fM = true := by
 rw [cChNe_eq n u arcs rows hfit0] at ok
 dsimp only at ok
 rw [cD hfit] at ok
 simp only [Bool.false_eq_true,ite_false] at ok
 exact d9 ok ht hp
def vC (pool : List Nat) (w : Nat) : Bool :=
 let ps := pool.filter (fun a => Nat.blt a w && Nat.beq (Nat.lor a w) w)
 ps.any fun a => ps.any fun b => Nat.beq (Nat.lor a b) w
theorem e8 (pool : List Nat) (w : Nat)
   (h : qP pool w = true) : vC pool w = true := by
 unfold qP at h
 simp only [List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
 obtain ⟨a,ha,haw,b,hb,hbw,hab⟩ := h
 have hwa : (a ||| w) = w := by rw [<- hab,← Nat.or_assoc,Nat.or_self]
 have hwb : (b ||| w) = w := by rw [<- hab,Nat.or_comm a b,← Nat.or_assoc,Nat.or_self]
 have hblt : ∀ x y,x < y -> Nat.blt x y = true := fun x y hxy => Nat.blt_eq.mpr hxy
 unfold vC
 simp only [List.any_eq_true,List.mem_filter,Bool.and_eq_true,Nat.beq_eq]
 exact ⟨a,⟨ha,hblt a w haw,hwa⟩,b,⟨hb,hblt b w hbw,hwb⟩,hab⟩
theorem eK (pool : List Nat) (w : Nat)
  (h : vC pool w = true) : qP pool w = true := by
 unfold vC at h
 simp only [List.any_eq_true,List.mem_filter,Bool.and_eq_true,Nat.beq_eq,Nat.blt_eq] at h
 obtain ⟨a,⟨ha,haw,_⟩,b,⟨hb,hbw,_⟩,hab⟩ := h
 unfold qP
 simp only [List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq]
 exact ⟨a,ha,haw,b,hb,hbw,hab⟩
theorem bQ (pool : List Nat) (w : Nat) :
   vC pool w = qP pool w := by
 cases h : qP pool w
 · cases hf : vC pool w
   · rfl
   · exact absurd (eK pool w hf) (by simp [h])
 · exact e8 pool w h
def c7 : Nat -> Nat -> List Nat
 | 0,_ => [0]
 | n+1,w =>
   let rest := (c7 n (w / 2)).map (fun x => Nat.mul x 2)
   if Nat.beq (Nat.mod w 2) 0 then rest else rest ++ rest.map (fun x => Nat.add x 1)
theorem cK : ∀ (n w a : Nat),a < 2 ^ n -> (a ||| w) = w -> a ∈ c7 n w
 | 0,_,a,ha,_ => by
   have : a = 0 := by omega
   subst this;simp [c7]
 | n+1,w,a,ha,haw => by
   have ha2 : a / 2 < 2 ^ n := by
     rw [Nat.pow_succ] at ha;omega
   have haw2 : (a / 2 ||| w / 2) = w / 2 := by
     apply Nat.eq_of_testBit_eq;intro i
     have h := congrArg (fun x => x.testBit (i + 1)) haw
     simpa [Nat.testBit_or,Nat.testBit_div_two] using h
   have ih := cK n (w / 2) (a / 2) ha2 haw2
   have hmem_rest : a / 2 * 2 ∈ (c7 n (w / 2)).map (fun x => Nat.mul x 2) :=
     List.mem_map.mpr ⟨a / 2,ih,rfl⟩
   unfold c7
   by_cases ha0 : a % 2 = 0
   · have haeq : a = a / 2 * 2 := by omega
     rw [haeq]
     split
     · exact hmem_rest
     · exact List.mem_append_left _ hmem_rest
   · have ha1 : a % 2 = 1 := by omega
     have hw1 : w % 2 = 1 := by
       have h0 := congrArg (fun x => x.testBit 0) haw
       rw [Nat.testBit_or] at h0
       have hat : a.testBit 0 = true := by rw [Nat.testBit_zero];simp [ha1]
       rw [hat,Bool.true_or] at h0
       have hwt : w.testBit 0 = true := h0.symm
       rw [Nat.testBit_zero] at hwt
       exact of_decide_eq_true hwt
     have hne0 : Nat.beq (Nat.mod w 2) 0 = false := by
       change (w % 2 == 0) = false;simp [hw1]
     rw [hne0]
     simp only [Bool.false_eq_true,↓reduceIte]
     have haeq : a = a / 2 * 2 + 1 := by omega
     rw [haeq]
     exact List.mem_append_right _ (List.mem_map.mpr ⟨a / 2 * 2,hmem_rest,rfl⟩)
def yG (n w : Nat) : List Nat :=
 (c7 n w).filter (fun a => Nat.blt 0 a && Nat.blt a w)
def g2 (xs : List Nat) (x : Nat) : Bool :=
 xs.any (fun y => Nat.beq y x)
def unions1 (ps : List Nat) (w : Nat) : List Nat :=
 let rec go : List Nat -> List Nat
   | [] => []
   | x :: xs =>
     let cur := xs.filterMap (fun y =>
       let u := Nat.lor x y
       if Nat.blt u w && !g2 ps u then some u else none)
     cur ++ go xs
 (go ps).dedup
theorem unions1_mem {ps : List Nat} {w x y : Nat}
 (hx : x ∈ ps) (hy : y ∈ ps) (hne : x ≠ y)
   (hlt : (x ||| y) < w) (hnot : (x ||| y) ∉ ps) :
   (x ||| y) ∈ unions1 ps w := by
 unfold unions1
 rw [List.mem_dedup]
 have hmn : g2 ps (x ||| y) = false := by
   cases h : g2 ps (x ||| y)
   · rfl
   · exfalso;unfold g2 at h
     simp only [List.any_eq_true,Nat.beq_eq] at h
     obtain ⟨z,hz,rfl⟩ := h;exact hnot hz
 have aux : ∀ (l : List Nat),x ∈ l -> y ∈ l -> x ≠ y -> (x ||| y) ∈ unions1.go ps w l := by
   intro l
   induction l with
   | nil => intro hx;cases hx
   | cons hd tl ih =>
     intro hx' hy' hne'
     unfold unions1.go
     rcases List.mem_cons.mp hx' with rfl | hxt
     · rcases List.mem_cons.mp hy' with rfl | hyt
       · exact absurd rfl hne'
       · apply List.mem_append_left
         rw [List.mem_filterMap]
         refine ⟨y,hyt,?_⟩
         have hblt : Nat.blt (x ||| y) w = true := Nat.blt_eq.mpr hlt
         change (if Nat.blt (x ||| y) w && !g2 ps (x ||| y) then some (x ||| y) else none) = some (x ||| y)
         rw [hblt,hmn];rfl
     · rcases List.mem_cons.mp hy' with rfl | hyt
       · apply List.mem_append_left
         rw [List.mem_filterMap]
         refine ⟨x,hxt,?_⟩
         have hcomm : (y ||| x) = (x ||| y) := Nat.or_comm y x
         have hblt : Nat.blt (y ||| x) w = true := Nat.blt_eq.mpr (hcomm ▸ hlt)
         change (if Nat.blt (y ||| x) w && !g2 ps (y ||| x) then some (y ||| x) else none) = some (x ||| y)
         rw [hblt,hcomm,hmn];rfl
       · exact List.mem_append_right _ (ih hxt hyt hne')
 exact aux ps hx hy hne
def wH (n : Nat) (seeds : List Nat) (budget : Nat) : Nat -> List Nat -> Bool
 | 0,known => Nat.ble known.length budget
 | fuel+1,known =>
   Nat.ble known.length budget &&
     let pool := seeds ++ known
     match known.find? (fun w => !vC pool w) with
     | none => true
     | some w =>
       if Nat.blt known.length budget then
         if Nat.blt 0 fuel && Nat.beq (Nat.add known.length 1) budget then
           let psub := pool.filter (fun a => Nat.blt 0 a && Nat.blt a w && Nat.beq (Nat.lor a w) w)
           let u1 := unions1 psub w
           u1.any fun b =>
             psub.any (fun a => Nat.beq (Nat.lor a b) w) &&
             known.all (fun w' => vC (b :: pool) w')
         else
           let sw := yG n w
           sw.any fun a => sw.any fun b =>
             Nat.beq (Nat.lor a b) w &&
             (let nxt := q9 seeds known a b
              Nat.ble nxt.length budget && wH n seeds budget fuel nxt)
       else false
theorem yL {seeds known : List Nat} {a b : Nat}
 (hnd : known.Nodup) (hdisj : ∀ y ∈ known,!seeds.contains y = true)
 (hnew : a ∉ seeds ++ known \/ b ∉ seeds ++ known) :
   known.length + 1 <= (q9 seeds known a b).length := by
 unfold q9
 have step : ∀ x,x ∉ seeds ++ known -> x ∈ a :: b :: known -> known.length + 1 ≤ (((a :: b :: known).filter (fun z => !seeds.contains z)).dedup).length := by
   intro x hx hxin
   have hxs : !seeds.contains x = true := by
     cases hc : seeds.contains x
     · rfl
     · exfalso;exact hx (List.mem_append_left _ (List.contains_iff_mem.mp hc))
   have hxk : x ∉ known := fun h => hx (List.mem_append_right _ h)
   have hnd_xk : (x :: known).Nodup := List.nodup_cons.mpr ⟨hxk,hnd⟩
   have hsub : ∀ y ∈ x :: known,y ∈ (((a :: b :: known).filter (fun z => !seeds.contains z)).dedup) := by
     intro y hy
     rw [List.mem_dedup,List.mem_filter]
     rcases List.mem_cons.mp hy with rfl | hyk
     · exact ⟨hxin,hxs⟩
     · exact ⟨List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hyk),hdisj y hyk⟩
   have hcard : (x :: known).toFinset.card <= ((((a :: b :: known).filter (fun z => !seeds.contains z)).dedup)).toFinset.card :=
     Finset.card_le_card (fun y hy => List.mem_toFinset.mpr (hsub y (List.mem_toFinset.mp hy)))
   rw [List.toFinset_card_of_nodup hnd_xk,List.toFinset_card_of_nodup (List.nodup_dedup _)] at hcard
   simpa using hcard
 rcases hnew with ha | hb
 · exact step a ha List.mem_cons_self
 · exact step b hb (List.mem_cons_of_mem _ List.mem_cons_self)
theorem d7 {seeds known : List Nat} {a b : Nat}
 (hnd : known.Nodup) (hdisj : ∀ y ∈ known,!seeds.contains y = true)
 (hne : a ≠ b) (ha : a ∉ seeds ++ known) (hb : b ∉ seeds ++ known) :
   known.length + 2 <= (q9 seeds known a b).length := by
 unfold q9
 have has : !seeds.contains a = true := by
   cases hc : seeds.contains a
   · rfl
   · exact absurd (List.mem_append_left _ (List.contains_iff_mem.mp hc)) ha
 have hbs : !seeds.contains b = true := by
   cases hc : seeds.contains b
   · rfl
   · exact absurd (List.mem_append_left _ (List.contains_iff_mem.mp hc)) hb
 have hak : a ∉ known := fun h => ha (List.mem_append_right _ h)
 have hbk : b ∉ known := fun h => hb (List.mem_append_right _ h)
 have hnd_abk : (a :: b :: known).Nodup :=
   List.nodup_cons.mpr ⟨by simp [hne,hak],List.nodup_cons.mpr ⟨hbk,hnd⟩⟩
 have hsub : ∀ y ∈ a :: b :: known,y ∈ (((a :: b :: known).filter (fun z => !seeds.contains z)).dedup) := by
   intro y hy
   rw [List.mem_dedup,List.mem_filter]
   rcases List.mem_cons.mp hy with rfl | hy'
   · exact ⟨List.mem_cons_self,has⟩
   · rcases List.mem_cons.mp hy' with rfl | hyk
     · exact ⟨List.mem_cons_of_mem _ List.mem_cons_self,hbs⟩
     · exact ⟨List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hyk),hdisj y hyk⟩
 have hcard : (a :: b :: known).toFinset.card <= ((((a :: b :: known).filter (fun z => !seeds.contains z)).dedup)).toFinset.card :=
   Finset.card_le_card (fun y hy => List.mem_toFinset.mpr (hsub y (List.mem_toFinset.mp hy)))
 rw [List.toFinset_card_of_nodup hnd_abk,List.toFinset_card_of_nodup (List.nodup_dedup _)] at hcard
 simpa [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using hcard
theorem wK {seeds known : List Nat} {a b x : Nat}
 (_hdisj : ∀ y ∈ known,!seeds.contains y = true) :
   x ∈ q9 seeds known a b ↔ (x = a \/ x = b \/ x ∈ known) /\ x ∉ seeds := by
 unfold q9
 rw [List.mem_dedup,List.mem_filter]
 simp only [List.mem_cons,Bool.not_eq_true']
 have hns : (seeds.contains x = false) ↔ x ∉ seeds := by
   cases hc : seeds.contains x
   · exact ⟨(fun _ hm => by rw [List.contains_iff_mem.mpr hm] at hc;cases hc),(fun _ => rfl)⟩
   · exact ⟨(fun h => by cases h),(fun hm => absurd (List.contains_iff_mem.mp hc) hm)⟩
 rw [hns]
theorem zS {seeds : List Nat} {budget : Nat} :
 ∀ {fuel : Nat} {known : List Nat},v4 seeds budget fuel known = true -> known.length ≤ budget
 | 0,known,h => by simpa [v4] using h
 | fuel+1,known,h => by
   unfold v4 at h
   exact of_decide_eq_true (Bool.and_eq_true _ _ |>.mp h).1
theorem zD (n : Nat) (seeds : List Nat) (budget : Nat) :
 ∀ (fuel : Nat) (known : List Nat),
 known.Nodup →
 (∀ y ∈ known,!seeds.contains y = true) →
 (∀ y ∈ known,y < 2 ^ n) →
 v4 seeds budget fuel known = true →
 wH n seeds budget fuel known = true
 | 0,known,_,_,_,h => by
   unfold v4 at h;unfold wH
   exact Nat.ble_eq.mpr (of_decide_eq_true h)
 | fuel+1,known,hnd,hdisj,hlt,h => by
   unfold v4 at h
   simp only [Bool.and_eq_true,decide_eq_true_eq] at h
   obtain ⟨hlen,hmatch⟩ := h
   unfold wH;dsimp only
   rw [Nat.ble_eq.mpr hlen,Bool.true_and]
   have hfeq : known.find? (fun w => !vC (seeds ++ known) w) =
               known.find? (fun w => !qP (seeds ++ known) w) := by
     congr 1;funext w;rw [bQ]
   rw [hfeq]
   cases hfind : known.find? (fun w => !qP (seeds ++ known) w) with
   | none => rfl
   | some w =>
     rw [hfind] at hmatch
     have hw_mem : w ∈ known := List.mem_of_find?_eq_some hfind
     have hw_unready : qP (seeds ++ known) w = false := by
       have hp := List.find?_some hfind
       simpa using hp
     have hw_lt : w < 2 ^ n := hlt w hw_mem
     simp only [List.any_eq_true,Bool.and_eq_true,beq_iff_eq] at hmatch
     obtain ⟨a,ha_sw,b,hb_sw,hab,hrec⟩ := hmatch
     unfold zV at ha_sw hb_sw
     simp only [List.mem_filter,List.mem_range,beq_iff_eq] at ha_sw hb_sw
     obtain ⟨haw,hwa⟩ := ha_sw
     obtain ⟨hbw,hwb⟩ := hb_sw
     have hab_ne : a ≠ b := by intro heq;subst heq;rw [Nat.or_self] at hab;omega
     have ha_pos : 0 < a := by
       by_contra h0;have : a = 0 := by omega
       subst this;rw [Nat.zero_or] at hab;omega
     have hb_pos : 0 < b := by
       by_contra h0;have : b = 0 := by omega
       subst this;rw [Nat.or_zero] at hab;omega
     have hnew : a ∉ seeds ++ known \/ b ∉ seeds ++ known := by
       by_contra hboth
       push Not at hboth
       have hr : qP (seeds ++ known) w = true := by
         unfold qP
         simp only [List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq]
         exact ⟨a,hboth.1,haw,b,hboth.2,hbw,hab⟩
       rw [hr] at hw_unready;cases hw_unready
     have hnxt_len : (q9 seeds known a b).length <= budget := zS hrec
     have hlt_b : known.length < budget := by
       have := yL hnd hdisj hnew;omega
     rw [Nat.blt_eq.mpr hlt_b];simp only [↓reduceIte]
     have hnxt_nd : (q9 seeds known a b).Nodup := List.nodup_dedup _
     have hnxt_disj : ∀ y ∈ q9 seeds known a b,!seeds.contains y = true := by
       intro y hy
       have := (wK hdisj).mp hy
       cases hc : seeds.contains y
       · rfl
       · exact absurd (List.contains_iff_mem.mp hc) this.2
     have hnxt_lt : ∀ y ∈ q9 seeds known a b,y < 2 ^ n := by
       intro y hy
       rcases ((wK hdisj).mp hy).1 with rfl | rfl | hyk
       · omega
       · omega
       · exact hlt y hyk
     split
     · rename_i hcond
       simp only [Bool.and_eq_true,Nat.blt_eq,Nat.beq_eq] at hcond
       obtain ⟨hfuel_pos,hrem1⟩ := hcond
       change known.length + 1 = budget at hrem1
       have h_one : (a ∈ seeds ++ known /\ b ∉ seeds ++ known) \/ (b ∈ seeds ++ known /\ a ∉ seeds ++ known) := by
         by_cases ha_in : a ∈ seeds ++ known
         · rcases hnew with hna | hnb
           · exact absurd ha_in hna
           · exact Or.inl ⟨ha_in,hnb⟩
         · by_cases hb_in : b ∈ seeds ++ known
           · exact Or.inr ⟨hb_in,ha_in⟩
           · have := d7 hnd hdisj hab_ne ha_in hb_in;omega
       have handle_one : ∀ (inW newW : Nat),inW ∈ seeds ++ known -> newW ∉ seeds ++ known →
           0 < inW -> inW < w -> (inW ||| w) = w -> 0 < newW -> newW < w -> (newW ||| w) = w →
           (inW ||| newW) = w →
           (∀ x,x ∈ q9 seeds known a b ↔ x = newW \/ x ∈ known) →
           (unions1 ((seeds ++ known).filter (fun z => Nat.blt 0 z && Nat.blt z w && Nat.beq (Nat.lor z w) w)) w).any (fun bb =>
             ((seeds ++ known).filter (fun z => Nat.blt 0 z && Nat.blt z w && Nat.beq (Nat.lor z w) w)).any (fun aa => Nat.beq (Nat.lor aa bb) w) &&
             known.all (fun w' => vC (bb :: (seeds ++ known)) w')) = true := by
         intro inW newW hin hnewW hin_pos hin_lt hin_w hnew_pos hnew_lt hnew_w hin_or hmem_nxt
         have hnxt_eq_b : (q9 seeds known a b).length = budget := by
           have h1 := yL hnd hdisj hnew;omega
         have hall_ready : ∀ z ∈ q9 seeds known a b,qP (seeds ++ q9 seeds known a b) z = true := by
           cases hfe : fuel with
           | zero => omega
           | succ f' =>
             rw [hfe] at hrec
             unfold v4 at hrec
             simp only [Bool.and_eq_true,decide_eq_true_eq] at hrec
             have hrec2 := hrec.2
             cases hf2 : (q9 seeds known a b).find? (fun z => !qP (seeds ++ q9 seeds known a b) z) with
             | none =>
               intro z hz
               have := List.find?_eq_none.mp hf2 z hz
               simpa using this
             | some z0 =>
               rw [hf2] at hrec2
               simp only [List.any_eq_true,Bool.and_eq_true,beq_iff_eq] at hrec2
               obtain ⟨a2,ha2,b2,hb2,hab2,hrec3⟩ := hrec2
               unfold zV at ha2 hb2
               simp only [List.mem_filter,List.mem_range,beq_iff_eq] at ha2 hb2
               have hz0_unr : qP (seeds ++ q9 seeds known a b) z0 = false := by
                 have := List.find?_some hf2;simpa using this
               have hnew2 : a2 ∉ seeds ++ q9 seeds known a b \/ b2 ∉ seeds ++ q9 seeds known a b := by
                 by_contra hb';push Not at hb'
                 have hr2 : qP (seeds ++ q9 seeds known a b) z0 = true := by
                   unfold qP
                   simp only [List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq]
                   exact ⟨a2,hb'.1,ha2.1,b2,hb'.2,hb2.1,hab2⟩
                 rw [hr2] at hz0_unr;cases hz0_unr
               have hle3 := zS hrec3
               have hgt3 := yL hnxt_nd hnxt_disj hnew2
               omega
         have hpool_eq : ∀ x,x ∈ seeds ++ q9 seeds known a b ↔ x ∈ newW :: (seeds ++ known) := by
           intro x
           simp only [List.mem_append,List.mem_cons,hmem_nxt]
           constructor
           · rintro (hs | rfl | hk)
             · exact Or.inr (Or.inl hs)
             · exact Or.inl rfl
             · exact Or.inr (Or.inr hk)
           · rintro (rfl | hs | hk)
             · exact Or.inr (Or.inl rfl)
             · exact Or.inl hs
             · exact Or.inr (Or.inr hk)
         have hnew_ready := hall_ready newW ((hmem_nxt newW).mpr (Or.inl rfl))
         unfold qP at hnew_ready
         simp only [List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at hnew_ready
         obtain ⟨x,hx_p,hx_lt,y,hy_p,hy_lt,hxy⟩ := hnew_ready
         have hx_pool : x ∈ seeds ++ known := by
           rcases List.mem_cons.mp ((hpool_eq x).mp hx_p) with rfl | hxp
           · omega
           · exact hxp
         have hy_pool : y ∈ seeds ++ known := by
           rcases List.mem_cons.mp ((hpool_eq y).mp hy_p) with rfl | hyp
           · omega
           · exact hyp
         have hxy_ne : x ≠ y := by intro e;subst e;rw [Nat.or_self] at hxy;omega
         have hx_pos : 0 < x := by
           by_contra h0
           have hx0 : x = 0 := by omega
           subst hx0;rw [Nat.zero_or] at hxy;omega
         have hy_pos : 0 < y := by
           by_contra h0
           have hy0 : y = 0 := by omega
           subst hy0;rw [Nat.or_zero] at hxy;omega
         have hx_w : (x ||| w) = w := by rw [<- hnew_w,← hxy,Nat.or_assoc,Nat.or_comm y w,← Nat.or_assoc,← Nat.or_assoc,Nat.or_self,Nat.or_assoc,Nat.or_comm w y,← Nat.or_assoc,hxy,hnew_w]
         have hy_w : (y ||| w) = w := by rw [<- hnew_w,← hxy,Nat.or_comm x y,Nat.or_assoc,Nat.or_comm x w,← Nat.or_assoc,← Nat.or_assoc,Nat.or_self,Nat.or_assoc,Nat.or_comm w x,← Nat.or_assoc,Nat.or_comm y x,hxy,hnew_w]
         let psub := (seeds ++ known).filter (fun z => Nat.blt 0 z && Nat.blt z w && Nat.beq (Nat.lor z w) w)
         have hmem_psub : ∀ z,z ∈ seeds ++ known -> 0 < z -> z < w -> (z ||| w) = w -> z ∈ psub := by
           intro z hz h0 hltz hzw
           simp only [psub,List.mem_filter,Bool.and_eq_true,Nat.blt_eq,Nat.beq_eq]
           exact ⟨hz,⟨h0,hltz⟩,hzw⟩
         have hnew_not_psub : newW ∉ psub := fun hm => hnewW (List.mem_filter.mp hm).1
         have hnew_u1 : newW ∈ unions1 psub w := by
           rw [<- hxy]
           exact unions1_mem (hmem_psub x hx_pool hx_pos (by omega) hx_w)
                             (hmem_psub y hy_pool hy_pos (by omega) hy_w)
                             hxy_ne (hxy.symm ▸ hnew_lt) (hxy.symm ▸ hnew_not_psub)
         simp only [List.any_eq_true,Bool.and_eq_true,Nat.beq_eq,List.all_eq_true]
         refine ⟨newW,hnew_u1,⟨inW,hmem_psub inW hin hin_pos hin_lt hin_w,hin_or⟩,?_⟩
         intro w' hw'
         rw [bQ]
         have hr' := hall_ready w' ((hmem_nxt w').mpr (Or.inr hw'))
         unfold qP at hr' ⊢
         simp only [List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at hr' ⊢
         obtain ⟨u,hu,hul,v,hv,hvl,huv⟩ := hr'
         exact ⟨u,(hpool_eq u).mp hu,hul,v,(hpool_eq v).mp hv,hvl,huv⟩
       rcases h_one with ⟨ha_in,hb_out⟩ | ⟨hb_in,ha_out⟩
       · apply handle_one a b ha_in hb_out ha_pos haw hwa hb_pos hbw hwb hab
         intro x;rw [wK hdisj]
         constructor
         · rintro ⟨rfl | rfl | hxk,hxs⟩
           · rcases List.mem_append.mp ha_in with has | hak
             · exact absurd has hxs
             · exact Or.inr hak
           · exact Or.inl rfl
           · exact Or.inr hxk
         · rintro (rfl | hxk)
           · exact ⟨Or.inr (Or.inl rfl),fun hs => hb_out (List.mem_append_left _ hs)⟩
           · refine ⟨Or.inr (Or.inr hxk),fun hs => ?_⟩
             have hd := hdisj x hxk
             rw [List.contains_iff_mem.mpr hs] at hd;cases hd
       · apply handle_one b a hb_in ha_out hb_pos hbw hwb ha_pos haw hwa (Nat.or_comm b a ▸ hab)
         intro x;rw [wK hdisj]
         constructor
         · rintro ⟨rfl | rfl | hxk,hxs⟩
           · exact Or.inl rfl
           · rcases List.mem_append.mp hb_in with hbs | hbk
             · exact absurd hbs hxs
             · exact Or.inr hbk
           · exact Or.inr hxk
         · rintro (rfl | hxk)
           · exact ⟨Or.inl rfl,fun hs => ha_out (List.mem_append_left _ hs)⟩
           · refine ⟨Or.inr (Or.inr hxk),fun hs => ?_⟩
             have hd := hdisj x hxk
             rw [List.contains_iff_mem.mpr hs] at hd;cases hd
     · simp only [List.any_eq_true,Bool.and_eq_true,Nat.beq_eq,Nat.ble_eq]
       have ha_f : a ∈ yG n w := by
         unfold yG
         simp only [List.mem_filter,Bool.and_eq_true,Nat.blt_eq]
         exact ⟨cK n w a (by omega) hwa,ha_pos,haw⟩
       have hb_f : b ∈ yG n w := by
         unfold yG
         simp only [List.mem_filter,Bool.and_eq_true,Nat.blt_eq]
         exact ⟨cK n w b (by omega) hwb,hb_pos,hbw⟩
       exact ⟨a,ha_f,b,hb_f,hab,hnxt_len,zD n seeds budget fuel _ hnxt_nd hnxt_disj hnxt_lt hrec⟩
def b9 (cap n : Nat) (cols : List (List Nat)) : Bool :=
 let rows := vE cols
 let base := Nat.add rows.length (rows.countP wJ)
 let known := maskNeeds n rows
 Nat.ble (Nat.add base known.length) (Nat.add cap n) &&
  (if Nat.blt (Nat.add cap n) (Nat.add (Nat.add base known.length) 4) then
   wH n (y3 n rows) (Nat.sub (Nat.add cap n) base) 4 known else true)
theorem rootMask_lt (n : Nat) (p : Nat -> Bool) : vI n p < 2 ^ n := by
 apply Nat.lt_pow_two_of_testBit
 intro i hi
 cases h : (vI n p).testBit i
 · rfl
 · exfalso
   have := (rootMask_bit (n := n) (v := i) (p := p)).mp h
   omega
theorem eA {cap n : Nat} {cols : List (List Nat)} (hlen : cols.length = n)
   (h : bA cap n cols = true) : b9 cap n cols = true := by
 unfold bA at h
 simp only [Bool.and_eq_true,decide_eq_true_eq] at h
 obtain ⟨hle,hif⟩ := h
 unfold b9;dsimp only
 have hble : Nat.ble (Nat.add (vE cols).length ((vE cols).countP wJ) + (maskNeeds n (vE cols)).length) (Nat.add cap n) = true :=
   Nat.ble_eq.mpr hle
 rw [show Nat.ble (Nat.add (Nat.add (vE cols).length ((vE cols).countP wJ)) (maskNeeds n (vE cols)).length) (Nat.add cap n) = true from hble,Bool.true_and]
 split
 · rename_i hlt_c
   have hlt_c' : cap + n < (vE cols).length + (vE cols).countP wJ + (maskNeeds n (vE cols)).length + 4 :=
     Nat.blt_eq.mp hlt_c
   simp only [hlt_c',↓reduceIte] at hif
   apply zD n (y3 n (vE cols)) _ 4 (maskNeeds n (vE cols))
   · exact List.nodup_dedup _
   · intro y hy
     unfold maskNeeds at hy
     rw [List.mem_dedup,List.mem_filter] at hy
     exact hy.2
   · intro y hy
     unfold maskNeeds at hy
     rw [List.mem_dedup,List.mem_filter,List.mem_flatMap] at hy
     obtain ⟨⟨p,hp,hyp⟩,_⟩ := hy
     unfold vE at hp
     obtain ⟨j,_,rfl⟩ := List.mem_map.mp hp
     simp only [List.mem_cons,List.not_mem_nil,or_false] at hyp
     rcases hyp with rfl | rfl
     · simpa [v1,hlen] using rootMask_lt cols.length _
     · simpa [v1,hlen] using rootMask_lt cols.length _
   · exact hif
 · rfl
theorem raw_and_eq_fp {N : Nat} {D : OrderedCircuit N} {S : D.Sparse} (K : Realization S)
 {w : Fin N} (hw : w ∉ D.input) (op : D.isOr w = false)
 (heq : q2 K (sides K w).1 = q2 K (sides K w).2) :
   raw K w = raw K (sides K w).1 /\ raw K (sides K w).1 = raw K (sides K w).2 := by
 have hpa : (sides K w).1 ∈ D.parents w := by rw [sides_parents K hw];exact Finset.mem_insert_self _ _
 have hpb : (sides K w).2 ∈ D.parents w := by rw [sides_parents K hw];exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
 have hval : ∀ i : Fin 12,D.value {K.wire i} (sides K w).1 = D.value {K.wire i} (sides K w).2 := by
   intro i
   rw [parent_class_value K hpa op i,parent_class_value K hpb op i]
   rw [<- vW K (sides K w).1 (K.classIndex i),← vW K (sides K w).2 (K.classIndex i),heq]
 have hrow : ∀ r : Fin 6,D.value {K.row r} (sides K w).1 = D.value {K.row r} (sides K w).2 :=
   fun r => hval (Fin.castAdd 6 r)
 have hcol : ∀ c : Fin 6,D.value {K.col c} (sides K w).1 = D.value {K.col c} (sides K w).2 :=
   fun c => hval (Fin.natAdd 6 c)
 constructor
 · unfold raw;apply congrArg packed;funext r c
   have hrw : D.value {K.row r} w = (D.value {K.row r} (sides K w).1 && D.value {K.row r} (sides K w).2) := by
     rw [D.gateValue _ w hw,sides_parents K hw];simp [op]
   have hcw : D.value {K.col c} w = (D.value {K.col c} (sides K w).1 && D.value {K.col c} (sides K w).2) := by
     rw [D.gateValue _ w hw,sides_parents K hw];simp [op]
   rw [hrw,hcw,hrow r,hcol c,Bool.and_self,Bool.and_self]
 · unfold raw;apply congrArg packed;funext r c
   rw [hrow r,hcol c]
theorem eO (r x y : Nat) : (r ||| x) &&& (r ||| y) = r ||| (x &&& y) := by
 apply Nat.eq_of_testBit_eq;intro i
 simp only [Nat.testBit_and,Nat.testBit_or]
 cases r.testBit i <;> cases x.testBit i <;> cases y.testBit i <;> decide
noncomputable def vO {N : Nat} {D : OrderedCircuit N} {S : D.Sparse} (K : Realization S) : Finset (Fin N) :=
 (producers K).filter fun w => q2 K (sides K w).1 ≠ q2 K (sides K w).2
noncomputable def qL {N : Nat} {D : OrderedCircuit N} {S : D.Sparse} (K : Realization S) : List (Fin N) :=
 (vO K).sort (· >= ·)
noncomputable def yW {N : Nat} {D : OrderedCircuit N} {S : D.Sparse} (K : Realization S) : List Pair :=
 ((qL K).map (pairWord K)).reverse
theorem aJ {N : Nat} {D : OrderedCircuit N} {S : D.Sparse} (K : Realization S)
 (w : Fin N) (history : List (Fin N))
 (covers : ∀ i ∈ vO K,i ≤ w -> i ∈ history) :
   ∃ x,Closure (history.map (qN K)) x /\ qN K w = raw K w ||| x := by
 induction w using (measure (fun v : Fin N => v.val)).wf.induction with
 | h w ih =>
   by_cases input : w ∈ D.input
   · exact ⟨0,.zero,by simp [raw_input K input]⟩
   by_cases used : w ∈ vO K
   · exact ⟨_,.prev (List.mem_map.mpr ⟨_,covers w used le_rfl,rfl⟩),(raw_reading K w).symm⟩
   let a := (sides K w).1
   let b := (sides K w).2
   have ea : a < w := (aA K input).1
   have eb : b < w := (aA K input).2
   obtain ⟨x,cx,ax⟩ := ih a ea (fun i hi hle => covers i hi (hle.trans ea.le))
   obtain ⟨y,cy,byy⟩ := ih b eb (fun i hi hle => covers i hi (hle.trans eb.le))
   cases op : D.isOr w
   · by_cases hprod : w ∈ producers K
     · have hfp_eq : q2 K a = q2 K b := by
         by_contra hne
         exact used (Finset.mem_filter.mpr ⟨hprod,hne⟩)
       obtain ⟨hrw,hrab⟩ := raw_and_eq_fp K input op hfp_eq
       refine ⟨x &&& y,.meet cx cy,?_⟩
       rw [aT K input];simp only [op,Bool.false_eq_true,ite_false]
       change qN K a &&& qN K b = raw K w ||| (x &&& y)
       rw [ax,byy,hrw,← hrab]
       exact eO (raw K a) x y
     · have empty : raw K a = 0 /\ raw K b = 0 := by simpa [producers,input,op,a,b] using hprod
       have val : qN K w = x &&& y := by
         rw [aT K input];simp only [op,Bool.false_eq_true,ite_false]
         change qN K a &&& qN K b = _
         rw [ax,byy,empty.1,empty.2,Nat.zero_or,Nat.zero_or]
       exact ⟨_,.meet cx cy,by rw [<- val];exact (raw_reading K w).symm⟩
   · refine ⟨_,.join cx cy,?_⟩
     rw [aT K input,raw_or K input op];simp only [op,ite_true]
     change qN K a ||| qN K b = (raw K a ||| raw K b) ||| (x ||| y)
     rw [ax,byy];ac_rfl
theorem dD {N : Nat} {D : OrderedCircuit N} {S : D.Sparse} (K : Realization S)
 (ws : List (Fin N))
   (all : ∀ w ∈ ws,w ∈ vO K) (sorted : ws.Pairwise (· > ·))
   (initial : ∀ w ∈ ws,∀ j ∈ vO K,j < w -> j ∈ ws) :
   Generated (ws.map (pairWord K)) (ws.map (qN K)) := by
 induction ws with
 | nil => exact .nil
 | cons w rest ih =>
   have known := all w List.mem_cons_self
   have hprod : w ∈ producers K := (Finset.mem_filter.mp known).1
   have spec : w ∉ D.input /\ D.isOr w = false ∧
       (raw K (sides K w).1 ≠ 0 \/ raw K (sides K w).2 ≠ 0) := by
     simpa [producers] using hprod
   obtain ⟨below,ord⟩ := List.pairwise_cons.mp sorted
   have earlier (j : Fin N) (hj : j ∈ vO K) (lt : j < w) : j ∈ rest := by
     rcases List.mem_cons.mp (initial w List.mem_cons_self j hj lt) with eq | mem
     · exact (lt.ne eq).elim
     · exact mem
   have prior := ih (fun v hv => all v (List.mem_cons_of_mem w hv)) ord (fun v hv j hj hlt =>
     earlier j hj (hlt.trans (below v hv)))
   have left := (aA K spec.1).1
   have right := (aA K spec.1).2
   obtain ⟨x,cx,ax⟩ := aJ K (sides K w).1 rest (fun j hj hle => earlier j hj (lt_of_le_of_lt hle left))
   obtain ⟨y,cy,byy⟩ := aJ K (sides K w).2 rest (fun j hj hle => earlier j hj (lt_of_le_of_lt hle right))
   have value := aT K spec.1
   simp only [spec.2.1,Bool.false_eq_true,ite_false,ax,byy] at value
   simp only [List.map_cons,pairWord,value]
   exact Generated.gate prior cx cy
theorem c8 {N : Nat} {D : OrderedCircuit N} {S : D.Sparse} (K : Realization S) :
   Generated (yW K).reverse ((qL K).map (qN K)) := by
 rw [yW,List.reverse_reverse]
 exact dD K (qL K)
   (fun w hw => by simpa [qL] using hw)
   (vO K).sortedGT_sort.pairwise
   (fun w _ j hj _ => by simpa [qL] using hj)
theorem z9 {N : Nat} {D : OrderedCircuit N} {S : D.Sparse} (K : Realization S) :
   Closure ((qL K).map (qN K)) 9566867956 := by
 obtain ⟨x,cx,eq⟩ := aJ K S.output (qL K)
   (fun j hj _ => by simpa [qL] using hj)
 rw [output_raw,output_reading,Nat.zero_or] at eq
 exact eq ▸ cx
def vD (m : Finite.Matching) (cols : List (List Nat)) : List Pair :=
 let rows := (cols.head?.getD []).length
 vU ((List.range rows).filterMap fun j =>
  let (a,b) := v1 cols j
  if a == b then none else some (qU (w0 m a,w0 m b)))
theorem eL {α β : Type} (xs : List α) (f : Nat -> Option β) (g : α -> Option β)
 (h : ∀ j (hj : j < xs.length),f j = g (xs[j]'hj)) :
   (List.range xs.length).filterMap f = xs.filterMap g := by
 have h1 : xs = (List.finRange xs.length).map (fun i : Fin xs.length => xs[i.val]'i.isLt) := by
   apply List.ext_getElem <;> simp
 have h2 : List.range xs.length = (List.finRange xs.length).map Fin.val := by
   apply List.ext_getElem <;> simp
 rw [h2];conv => rhs;rw [h1]
 rw [List.filterMap_map,List.filterMap_map]
 exact congrArg (List.filterMap · (List.finRange xs.length)) (funext fun i => h i.val i.isLt)
theorem fK {α β : Type} (xs : List α) (p : α -> Bool) (f : α -> β) :
   xs.filterMap (fun a => if p a then none else some (f a)) = (xs.filter (fun a => !p a)).map f := by
 induction xs with
 | nil => rfl
 | cons x rest ih =>
   simp only [List.filterMap_cons,List.filter_cons]
   cases hp : p x <;> simp [ih]
theorem dV {N : Nat} {D : OrderedCircuit N} {S : D.Sparse} (K : Realization S)
 (rs : List (Fin N × Bool)) (valid : ∀ g ∈ rs,g.1 ∈ producers K) :
 (vD K.matching (qJ K rs)).Perm
     ((rs.filter fun g => q2 K (sides K g.1).1 != q2 K (sides K g.1).2).map fun g => pairWord K g.1) := by
 let cols := qJ K rs
 have same (j : Fin rs.length) :
     (let (a,b) := v1 cols j.val
      if a == b then none else some (qU (w0 K.matching a,w0 K.matching b))) =
     (if q2 K (sides K rs[j.val].1).1 == q2 K (sides K rs[j.val].1).2 then none else some (pairWord K rs[j.val].1)) := by
   let g := rs[j.val].1
   let o := rs[j.val].2
   have isProd := valid rs[j.val] (List.getElem_mem j.isLt)
   obtain ⟨inp,op,_⟩ := (Finset.mem_filter.mp isProd).2
   have hdec := dW K rs j
   have hdl : (v1 cols j.val).1 = q2 K (chosen K g o) := congrArg Prod.fst hdec
   have hdr : (v1 cols j.val).2 = q2 K (chosen K g (!o)) := congrArg Prod.snd hdec
   have sz : cols.length = (classes K.matching).length := by simp [cols,qJ]
   have lc : raw K (chosen K g o) = w0 K.matching (v1 cols j.val).1 := by
     apply raw_known K (qV K inp o).1 op
     intro v;apply Bool.eq_iff_iff.mpr
     change (vI cols.length _).testBit v.val = true ↔ _
     rw [rootMask_bit,sz,a6];simp [v.isLt,(vK K rs[j.val] v).1,o]
   have rc : raw K (chosen K g (!o)) = w0 K.matching (v1 cols j.val).2 := by
     apply raw_known K (qV K inp (!o)).1 op
     intro v;apply Bool.eq_iff_iff.mpr
     change (vI cols.length _).testBit v.val = true ↔ _
     rw [rootMask_bit,sz,a6];simp [v.isLt,(vK K rs[j.val] v).2.1,o]
   dsimp only
   rw [<- lc,← rc,hdl,hdr]
   have ord := sides_sorted K g
   by_cases h : qZ D g (sides K g).1 = o
   · have ne : qZ D g (sides K g).1 ≠ !o := by rw [h];cases o <;> decide
     have h1 : chosen K g o = (sides K g).1 := by simp [chosen,h]
     have h2 : chosen K g (!o) = (sides K g).2 := by simp [chosen,ne]
     rw [h1,h2]
     dsimp only [g]
     rw [qU,pairWord,min_eq_left ord,max_eq_right ord]
   · have yes : qZ D g (sides K g).1 = !o := by
       have gen (x y : Bool) : x ≠ y -> x = !y := by cases x <;> cases y <;> decide
       exact gen _ _ h
     have h1 : chosen K g o = (sides K g).2 := by simp [chosen,h]
     have h2 : chosen K g (!o) = (sides K g).1 := by simp [chosen,yes]
     rw [h1,h2]
     have hcomm : (q2 K (sides K g).2 == q2 K (sides K g).1) =
         (q2 K (sides K g).1 == q2 K (sides K g).2) := by
       apply Bool.eq_iff_iff.mpr;rw [beq_iff_eq,beq_iff_eq,eq_comm]
     rw [hcomm]
     dsimp only [g]
     rw [qU,pairWord,min_eq_right ord,max_eq_left ord]
 unfold vD
 rw [aU]
 apply (f6 _).trans
 apply List.Perm.of_eq
 rw [eL rs _ (fun g => if q2 K (sides K g.1).1 == q2 K (sides K g.1).2 then none else some (pairWord K g.1)) (fun j hj => same ⟨j,hj⟩)]
 exact fK rs (fun g => q2 K (sides K g.1).1 == q2 K (sides K g.1).2) (fun g => pairWord K g.1)
def sMk : List ProducerOrder.Pair -> Nat
 | [] => 0
 | a :: rs => (a.1 &&& a.2) ||| sMk rs
def pMS (m a : Nat) (pa : Bool) : Nat := if pa then m &&& a else m
def rMk (p : Nat) : List ProducerOrder.Pair -> Nat
 | [] => 59152608779
 | a :: rs => pMS (pMS (rMk p rs) a.1 (a.1.testBit p)) a.2 (a.2.testBit p)
def pBs : List Nat := [20,33,4,17,6,2,12,5,7,8,14,15,19,21,25,27,28,29]
theorem pBs_m : ∀ p ∈ pBs,(9566867956 : Nat).testBit p = true := by
 intro p hp
 have h : pBs.all (fun x => (9566867956 : Nat).testBit x) = true := by decide +kernel
 exact List.all_eq_true.mp h p hp
theorem negMask_false (n : Nat) (hn : (59152608779 : Nat).testBit n = true) :
   (9566867956 : Nat).testBit n = false := by
 have h0 : (59152608779 &&& 9566867956 : Nat) = 0 := by decide
 have hb := congrArg (·.testBit n) h0
 rw [Nat.testBit_and,Nat.zero_testBit,hn,Bool.true_and] at hb
 exact hb
theorem sMk_testBit (rs : List ProducerOrder.Pair) (p : Nat) :
   (sMk rs).testBit p = rs.any (fun a => a.1.testBit p && a.2.testBit p) := by
 induction rs with
 | nil => simp [sMk]
 | cons a rs ih => simp [sMk,Nat.testBit_or,Nat.testBit_and,ih]
theorem rMk_testBit (p n : Nat) (rs : List ProducerOrder.Pair) :
 (rMk p rs).testBit n = ((59152608779 : Nat).testBit n &&
     rs.all (fun a => (!a.1.testBit p || a.1.testBit n) && (!a.2.testBit p || a.2.testBit n))) := by
 induction rs with
 | nil => simp [rMk]
 | cons a rs ih =>
   simp only [rMk,pMS,List.all_cons]
   cases h1 : a.1.testBit p <;> cases h2 : a.2.testBit p <;>
     simp [Nat.testBit_and,ih] <;>
     cases (59152608779 : Nat).testBit n <;> cases a.1.testBit n <;> cases a.2.testBit n <;>
     cases rs.all (fun x => (!x.1.testBit p || x.1.testBit n) && (!x.2.testBit p || x.2.testBit n)) <;> rfl
theorem bW (p n : Nat) (rev : List ProducerOrder.Pair)
 (h : ∀ a ∈ rev,(a.1.testBit p && a.2.testBit p) = false) :
   (ProducerOrder.survey p n rev).1 = false := by
 induction rev with
 | nil => rfl
 | cons a rest ih =>
   rcases a with ⟨x,y⟩
   have h1 := h (x,y) List.mem_cons_self
   have h2 := ih (fun z hz => h z (List.mem_cons_of_mem _ hz))
   rcases hs : ProducerOrder.survey p n rest with ⟨was,good⟩
   simp only [hs] at h2
   simp only [ProducerOrder.survey,hs,h2,h1,Bool.false_or]
theorem cJ (p n : Nat) (rev : List ProducerOrder.Pair)
   (h : ∀ a ∈ rev,((!a.1.testBit p || a.1.testBit n) && (!a.2.testBit p || a.2.testBit n)) = true) :
   (ProducerOrder.survey p n rev).2 = true := by
 induction rev with
 | nil => rfl
 | cons a rest ih =>
   rcases a with ⟨x,y⟩
   have h1 := h (x,y) List.mem_cons_self
   have h2 := ih (fun z hz => h z (List.mem_cons_of_mem _ hz))
   rcases hs : ProducerOrder.survey p n rest with ⟨was,good⟩
   simp only [hs] at h2
   simp only [ProducerOrder.survey,hs,h2,h1,Bool.or_true,Bool.true_and]
def w8 (rs : List ProducerOrder.Pair) : Bool :=
 (9566867956 &&& sMk rs) == 9566867956 && pBs.all fun p => rMk p rs == 0
theorem bO {chron rs : List ProducerOrder.Pair}
 (hperm : chron.Perm rs) {words : List Nat}
 (hg : ProducerOrder.Generated chron.reverse words)
   (hfin : ProducerOrder.Closure words 9566867956) : w8 rs = true := by
 unfold w8;simp only [Bool.and_eq_true,beq_iff_eq];constructor
 · apply Nat.eq_of_testBit_eq;intro p;rw [Nat.testBit_and]
   cases hp : (9566867956 : Nat).testBit p
   · rfl
   · simp only [Bool.true_and]
     cases hs : (sMk rs).testBit p
     · exfalso
       rw [sMk_testBit] at hs
       have hnone : ∀ a ∈ chron.reverse,(a.1.testBit p && a.2.testBit p) = false := by
         intro a ha
         have hm : a ∈ rs := hperm.mem_iff.mp (List.mem_reverse.mp ha)
         cases hc : (a.1.testBit p && a.2.testBit p)
         · rfl
         · have h1 : rs.any (fun x => x.1.testBit p && x.2.testBit p) = true :=
             List.any_eq_true.mpr ⟨a,hm,hc⟩
           rw [hs] at h1;cases h1
       have hsf := bW p 0 chron.reverse hnone
       have hall := (ProducerOrder.survey_sound hg p 0).1 hsf
       have hz := hfin.zeroAt hall
       rw [hp] at hz;cases hz
     · rfl
 · apply List.all_eq_true.mpr;intro p hp
   have htp := pBs_m p hp
   rw [beq_iff_eq];apply Nat.eq_of_testBit_eq;intro n;rw [rMk_testBit,Nat.zero_testBit]
   cases hn : (59152608779 : Nat).testBit n
   · rfl
   · simp only [Bool.true_and]
     have htn := negMask_false n hn
     cases hall : rs.all (fun a => (!a.1.testBit p || a.1.testBit n) && (!a.2.testBit p || a.2.testBit n))
     · rfl
     · exfalso
       have hrev : ∀ a ∈ chron.reverse,((!a.1.testBit p || a.1.testBit n) && (!a.2.testBit p || a.2.testBit n)) = true :=
         fun a ha => List.all_eq_true.mp hall a (hperm.mem_iff.mp (List.mem_reverse.mp ha))
       have hss := cJ p n chron.reverse hrev
       have hmono := (ProducerOrder.survey_sound hg p n).2 hss
       have htn' := hfin.monoAt hmono htp
       rw [htn] at htn';cases htn'
def fC (b0 b1 b2 b3 b4 b5 c0 c1 c2 c3 c4 c5 : Bool) : Nat :=
 ((if b0 then 63 else 0) ||| (if b1 then 4032 else 0) ||| (if b2 then 258048 else 0) |||
  (if b3 then 16515072 else 0) ||| (if b4 then 1056964608 else 0) ||| (if b5 then 67645734912 else 0)) |||
 ((if c0 then 1090785345 else 0) ||| (if c1 then 2181570690 else 0) ||| (if c2 then 4363141380 else 0) |||
  (if c3 then 8726282760 else 0) ||| (if c4 then 17452565520 else 0) ||| (if c5 then 34905131040 else 0))
theorem ite_zero_tb (b : Bool) (x i : Nat) :
  (if b then x else 0).testBit i = (b && x.testBit i) := by
 cases b <;> simp
theorem z4 {x i : Nat} (hx : x < 2 ^ 36) (hi : 36 <= i) : x.testBit i = false :=
 Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) hi))
theorem rcMask12_bit (f : Nat -> Bool) (i : Nat) :
 (fC (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) (f 6) (f 7) (f 8) (f 9) (f 10) (f 11)).testBit i =
   (decide (i < 36) && (f (i / 6) || f (6 + i % 6))) := by
 by_cases hi : i < 36
 · have hcheck : ∀ (k : Fin 36),
     (63 : Nat).testBit k.val = (k.val / 6 == 0) /\ (4032 : Nat).testBit k.val = (k.val / 6 == 1) ∧
     (258048 : Nat).testBit k.val = (k.val / 6 == 2) /\ (16515072 : Nat).testBit k.val = (k.val / 6 == 3) ∧
     (1056964608 : Nat).testBit k.val = (k.val / 6 == 4) /\ (67645734912 : Nat).testBit k.val = (k.val / 6 == 5) ∧
     (1090785345 : Nat).testBit k.val = (k.val % 6 == 0) /\ (2181570690 : Nat).testBit k.val = (k.val % 6 == 1) ∧
     (4363141380 : Nat).testBit k.val = (k.val % 6 == 2) /\ (8726282760 : Nat).testBit k.val = (k.val % 6 == 3) ∧
     (17452565520 : Nat).testBit k.val = (k.val % 6 == 4) /\ (34905131040 : Nat).testBit k.val = (k.val % 6 == 5) := by
     decide +kernel
   obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11⟩ := hcheck ⟨i,hi⟩
   have hrow : ((f 0 && (i / 6 == 0)) || (f 1 && (i / 6 == 1)) || (f 2 && (i / 6 == 2)) ||
       (f 3 && (i / 6 == 3)) || (f 4 && (i / 6 == 4)) || (f 5 && (i / 6 == 5))) = f (i / 6) := by
     have hr6 : i / 6 < 6 := by omega
     generalize i / 6 = r at hr6 ⊢
     match r,hr6 with
     | 0,_ | 1,_ | 2,_ | 3,_ | 4,_ | 5,_ => simp
     | _ + 6,h => omega
   have hcol : ((f 6 && (i % 6 == 0)) || (f 7 && (i % 6 == 1)) || (f 8 && (i % 6 == 2)) ||
       (f 9 && (i % 6 == 3)) || (f 10 && (i % 6 == 4)) || (f 11 && (i % 6 == 5))) = f (6 + i % 6) := by
     have hc6 : i % 6 < 6 := by omega
     generalize i % 6 = c at hc6 ⊢
     match c,hc6 with
     | 0,_ | 1,_ | 2,_ | 3,_ | 4,_ | 5,_ => simp
     | _ + 6,h => omega
   simp only [fC,Nat.testBit_or,ite_zero_tb,h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,
     hi,decide_true,Bool.true_and,hrow,hcol]
 · have hge : 36 <= i := Nat.le_of_not_lt hi
   simp only [fC,Nat.testBit_or,ite_zero_tb,hi,decide_false,Bool.false_and,
     z4 (by decide : (63 : Nat) < 2 ^ 36) hge,
     z4 (by decide : (4032 : Nat) < 2 ^ 36) hge,
     z4 (by decide : (258048 : Nat) < 2 ^ 36) hge,
     z4 (by decide : (16515072 : Nat) < 2 ^ 36) hge,
     z4 (by decide : (1056964608 : Nat) < 2 ^ 36) hge,
     z4 (by decide : (67645734912 : Nat) < 2 ^ 36) hge,
     z4 (by decide : (1090785345 : Nat) < 2 ^ 36) hge,
     z4 (by decide : (2181570690 : Nat) < 2 ^ 36) hge,
     z4 (by decide : (4363141380 : Nat) < 2 ^ 36) hge,
     z4 (by decide : (8726282760 : Nat) < 2 ^ 36) hge,
     z4 (by decide : (17452565520 : Nat) < 2 ^ 36) hge,
     z4 (by decide : (34905131040 : Nat) < 2 ^ 36) hge,
     Bool.and_false,Bool.or_self]
def vM (m : Finite.Matching) : List Nat :=
 let cs := classes m
 let r0 := Finite.locate cs 0;let r1 := Finite.locate cs 1;let r2 := Finite.locate cs 2
 let r3 := Finite.locate cs 3;let r4 := Finite.locate cs 4;let r5 := Finite.locate cs 5
 let c0 := Finite.locate cs 6;let c1 := Finite.locate cs 7;let c2 := Finite.locate cs 8
 let c3 := Finite.locate cs 9;let c4 := Finite.locate cs 10;let c5 := Finite.locate cs 11
 (List.range cs.length).map fun v =>
  fC (r0 == v) (r1 == v) (r2 == v) (r3 == v) (r4 == v) (r5 == v)
   (c0 == v) (c1 == v) (c2 == v) (c3 == v) (c4 == v) (c5 == v)
def orSel : List Nat -> Nat -> Nat
 | [],_ => 0
 | w :: ws,mask => (if mask.testBit 0 then w else 0) ||| orSel ws (mask >>> 1)
theorem g1 (ws : List Nat) (mask i : Nat) :
 (orSel ws mask).testBit i = true ↔
     ∃ v,∃ hv : v < ws.length,mask.testBit v = true /\ (ws[v]'hv).testBit i = true := by
 induction ws generalizing mask with
 | nil => simp [orSel]
 | cons w ws ih =>
   simp only [orSel,Nat.testBit_or,Bool.or_eq_true,ih]
   constructor
   · rintro (h0 | ⟨v,hv,hm,hw⟩)
     · cases htb : mask.testBit 0
       · simp [htb] at h0
       · simp only [htb,ite_true] at h0;exact ⟨0,Nat.zero_lt_succ _,htb,h0⟩
     · exact ⟨v + 1,Nat.succ_lt_succ hv,by rw [Nat.testBit_shiftRight,Nat.add_comm] at hm;exact hm,hw⟩
   · rintro ⟨v,hv,hm,hw⟩
     cases v with
     | zero => left;simp only [List.getElem_cons_zero] at hw;simp [hm,hw]
     | succ v => right;exact ⟨v,Nat.lt_of_succ_lt_succ hv,by rw [Nat.testBit_shiftRight,Nat.add_comm];exact hm,hw⟩
theorem bR (m : Finite.Matching) (mask : Nat)
 (hdom : ∀ v,mask.testBit v = true -> v < (classes m).length) :
   orSel (vM m) mask = w0 m mask := by
 apply Nat.eq_of_testBit_eq;intro i;apply Bool.eq_iff_iff.mpr
 rw [g1,w0,rootMask_bit]
 have hcw : ∀ (v : Nat) (hv : v < (vM m).length),
     ((vM m)[v]'hv).testBit i =
     (decide (i < 36) && (Finite.locate (classes m) (i / 6) == v || Finite.locate (classes m) (6 + i % 6) == v)) := by
   intro v hv
   simp only [vM,List.getElem_map,List.getElem_range]
   exact rcMask12_bit (fun k => Finite.locate (classes m) k == v) i
 constructor
 · rintro ⟨v,hv,hm,hw⟩
   rw [hcw v hv,Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true,beq_iff_eq,beq_iff_eq] at hw
   rcases hw.2 with h1 | h2
   · exact ⟨hw.1,by simp [h1,hm]⟩
   · exact ⟨hw.1,by simp [h2,hm]⟩
 · rintro ⟨hi,hor⟩;simp only [Bool.or_eq_true] at hor
   rcases hor with h1 | h2
   · have hlt : Finite.locate (classes m) (i / 6) < (vM m).length := by simpa [vM] using hdom _ h1
     refine ⟨Finite.locate (classes m) (i / 6),hlt,h1,?_⟩
     rw [hcw _ hlt];simp [hi]
   · have hlt : Finite.locate (classes m) (6 + i % 6) < (vM m).length := by simpa [vM] using hdom _ h2
     refine ⟨Finite.locate (classes m) (6 + i % 6),hlt,h2,?_⟩
     rw [hcw _ hlt];simp [hi]
theorem cB (m a b : Nat) (pa pb : Bool) :
   pMS (pMS m a pa) b pb = pMS (pMS m b pb) a pa := by
 unfold pMS;cases pa <;> cases pb
 · rfl
 · rfl
 · rfl
 · apply Nat.eq_of_testBit_eq;intro k;simp only [ite_true,Nat.testBit_and]
   cases m.testBit k <;> cases a.testBit k <;> cases b.testBit k <;> rfl
theorem sMk_insert (x : ProducerOrder.Pair) (rs : List ProducerOrder.Pair) :
   sMk (wG x rs) = (x.1 &&& x.2) ||| sMk rs := by
 induction rs with
 | nil => rfl
 | cons y ys ih =>
   unfold wG;split
   · rfl
   · simp only [sMk,ih];apply Nat.eq_of_testBit_eq;intro k;simp only [Nat.testBit_or,Nat.testBit_and]
     cases x.1.testBit k <;> cases x.2.testBit k <;> cases y.1.testBit k <;> cases y.2.testBit k <;> cases (sMk ys).testBit k <;> rfl
theorem sMk_sorted (ps : List ProducerOrder.Pair) : sMk (vU ps) = sMk ps := by
 induction ps with | nil => rfl | cons x xs ih => change sMk (wG x (vU xs)) = _;rw [sMk_insert,ih];rfl
theorem sMk_canon (ps : List ProducerOrder.Pair) : sMk (ps.map qU) = sMk ps := by
 induction ps with
 | nil => rfl
 | cons x xs ih =>
   simp only [List.map_cons,sMk,qU,ih];congr 1
   by_cases h : x.1 <= x.2
   · have h1 : min x.1 x.2 = x.1 := by omega
     have h2 : max x.1 x.2 = x.2 := by omega
     rw [h1,h2]
   · have h1 : min x.1 x.2 = x.2 := by omega
     have h2 : max x.1 x.2 = x.1 := by omega
     rw [h1,h2];apply Nat.eq_of_testBit_eq;intro k;simp only [Nat.testBit_and,Bool.and_comm]
theorem rMk_insert (p : Nat) (x : ProducerOrder.Pair) (rs : List ProducerOrder.Pair) :
   rMk p (wG x rs) = pMS (pMS (rMk p rs) x.1 (x.1.testBit p)) x.2 (x.2.testBit p) := by
 induction rs with
 | nil => rfl
 | cons y ys ih =>
   unfold wG;split
   · rfl
   · change pMS (pMS (rMk p (wG x ys)) y.1 (y.1.testBit p)) y.2 (y.2.testBit p) =
       pMS (pMS (pMS (pMS (rMk p ys) y.1 (y.1.testBit p)) y.2 (y.2.testBit p)) x.1 (x.1.testBit p)) x.2 (x.2.testBit p)
     rw [ih,cB _ x.2 y.1,cB _ x.1 y.1,cB _ x.2 y.2,cB _ x.1 y.2]
theorem rMk_sorted (p : Nat) (ps : List ProducerOrder.Pair) : rMk p (vU ps) = rMk p ps := by
 induction ps with | nil => rfl | cons x xs ih => change rMk p (wG x (vU xs)) = _;rw [rMk_insert,ih];rfl
theorem rMk_canon (p : Nat) (ps : List ProducerOrder.Pair) : rMk p (ps.map qU) = rMk p ps := by
 induction ps with
 | nil => rfl
 | cons x xs ih =>
   change pMS (pMS (rMk p (xs.map qU)) (min x.1 x.2) ((min x.1 x.2).testBit p)) (max x.1 x.2) ((max x.1 x.2).testBit p) =
     pMS (pMS (rMk p xs) x.1 (x.1.testBit p)) x.2 (x.2.testBit p)
   rw [ih]
   by_cases h : x.1 <= x.2
   · have h1 : min x.1 x.2 = x.1 := by omega
     have h2 : max x.1 x.2 = x.2 := by omega
     rw [h1,h2]
   · have h1 : min x.1 x.2 = x.2 := by omega
     have h2 : max x.1 x.2 = x.1 := by omega
     rw [h1,h2];exact cB _ _ _ _ _
def pMOk (p m : Nat) : List ProducerOrder.Pair -> Bool
 | [] => m == 0
 | a :: rs =>
   let m' := pMS (pMS m a.1 (a.1.testBit p)) a.2 (a.2.testBit p)
   if m' == 0 then true else pMOk p m' rs
theorem fF (m r a : Nat) (pa : Bool) :
   pMS m a pa &&& r = m &&& pMS r a pa := by
 unfold pMS;cases pa
 · rfl
 · apply Nat.eq_of_testBit_eq;intro k;simp only [ite_true,Nat.testBit_and]
   cases m.testBit k <;> cases a.testBit k <;> cases r.testBit k <;> rfl
theorem pMS_sub (m a : Nat) (pa : Bool) (h : m &&& 59152608779 = m) :
   pMS m a pa &&& 59152608779 = pMS m a pa := by
 unfold pMS;cases pa
 · exact h
 · apply Nat.eq_of_testBit_eq;intro k
   have hk := congrArg (·.testBit k) h
   simp only [ite_true,Nat.testBit_and] at hk ⊢
   cases h1 : m.testBit k <;> cases h2 : a.testBit k <;> cases h3 : (59152608779 : Nat).testBit k <;> simp_all
theorem pMOk_of_zero (p : Nat) (rs : List ProducerOrder.Pair) :
   ∀ m : Nat,m &&& 59152608779 = m -> m &&& rMk p rs = 0 -> pMOk p m rs = true := by
 induction rs with
 | nil =>
   intro m hsub hm;dsimp only [rMk] at hm;rw [hsub] at hm;simp [pMOk,hm]
 | cons a rs ih =>
   intro m hsub hm;dsimp only [pMOk]
   cases hne : (pMS (pMS m a.1 (a.1.testBit p)) a.2 (a.2.testBit p) == 0)
   · simp only [Bool.false_eq_true,ite_false]
     apply ih _ (pMS_sub _ _ _ (pMS_sub _ _ _ hsub))
     rw [fF,fF,cB];exact hm
   · simp
def yS (rs : List ProducerOrder.Pair) : Bool :=
 (pBs.all fun p => pMOk p 59152608779 rs) && (9566867956 &&& sMk rs) == 9566867956
theorem zJ {rs : List ProducerOrder.Pair}
   (h : w8 rs = true) : yS rs = true := by
 unfold w8 at h;unfold yS
 simp only [Bool.and_eq_true,beq_iff_eq] at h ⊢
 refine ⟨List.all_eq_true.mpr fun p hp => ?_,h.1⟩
 have hr0 : rMk p rs = 0 := beq_iff_eq.mp (List.all_eq_true.mp h.2 p hp)
 exact pMOk_of_zero p rs 59152608779 (by decide) (by rw [hr0];decide)
def qY (cw : List Nat) (j : Nat) : List (Nat × ColInfo) -> Bool × Nat × Nat
 | [] => (false,0,0)
 | (v,ci) :: rest =>
   let b0 := ci.b0.testBit j
   let b1 := ci.b1.testBit j
   let (df,a,b) := qY cw j rest
   if b0 == b1 then
     if b0 then let w := cw.getD v 0;(df,w ||| a,w ||| b)
     else (df,a,b)
   else
     let w := cw.getD v 0
     (true,if b0 then w ||| a else a,if b1 then w ||| b else b)
def yI (cw : List Nat) (R : Nat) (ps : List (Nat × ColInfo)) : List ProducerOrder.Pair :=
 (List.range R).filterMap fun j =>
  let (df,a,b) := qY cw j ps
  if df then some (a,b) else none
theorem cS (cw : List Nat) (j : Nat) (ps : List (Nat × ColInfo)) :
 ((qY cw j ps).1 = true ↔
 ∃ p ∈ ps,p.2.b0.testBit j ≠ p.2.b1.testBit j) ∧
 (∀ i,(qY cw j ps).2.1.testBit i = true ↔
 ∃ p ∈ ps,p.2.b0.testBit j = true /\ (cw.getD p.1 0).testBit i = true) ∧
 (∀ i,(qY cw j ps).2.2.testBit i = true ↔
     ∃ p ∈ ps,p.2.b1.testBit j = true /\ (cw.getD p.1 0).testBit i = true) := by
 induction ps with
 | nil => simp [qY]
 | cons p rest ih =>
   rcases p with ⟨v,ci⟩
   obtain ⟨ihd,iha,ihb⟩ := ih
   rcases hr : qY cw j rest with ⟨df,a,b⟩
   simp only [hr] at ihd iha ihb
   simp only [qY,hr,List.mem_cons,exists_eq_or_imp]
   cases h0 : ci.b0.testBit j <;> cases h1 : ci.b1.testBit j <;>
     simp [ihd,iha,ihb,Nat.testBit_or]
theorem map_filterMap {α β γ : Type} (xs : List α) (f : α -> Option β) (g : β -> γ) :
   (xs.filterMap f).map g = xs.filterMap (fun x => (f x).map g) := by
 induction xs with
 | nil => rfl
 | cons x xs ih => simp only [List.filterMap_cons];cases f x <;> simp [ih]
def z7 (cw : List Nat) (m : Matching) (u : Nat) (arcs : Arcs) (qs : List Cut)
 (allowed : List (List Pair)) : Bool :=
 let n := (classes m).length
 let tags := qs.map (eE n arcs)
 let caps := (List.range n).map (fun v => (v,qE n u arcs v))
 if tags.any (fun t => t.posL &&& t.pureR != 0 || t.posR &&& t.pureL != 0) ||
   caps.any (fun (v,c) => demand tags v > c) then true
 else
   let sp := (caps.map (fun (v,c) => c - demand tags v)).sum
   let useSp := decide (0 < vH n u)
   let lo := tags.length
   (List.range (sp + 1)).all fun extra =>
     let rows := tags ++ List.replicate extra Constraint.empty
     let R := rows.length
     let fullMask := (1 <<< R) - 1
     match cChNe n u arcs rows caps with
     | none => true
     | some ds0 =>
       let ds := if arcs.isEmpty then ds0 else vX arcs ds0
       if ds.any List.isEmpty then true
       else
         let sdoms := aF (yD 0 ds)
         match q6 lo extra sdoms with
         | (pairs,totalRem,totalPop) =>
           if (totalRem &&& fullMask) != fullMask then true
           else if totalPop < extra then true
           else
             wU arcs useSp fullMask lo extra (fun past =>
               let ph := yI cw R past
               !yS ph ||
               (if allowed.isEmpty then false else allowed.contains (vU (ph.map qU))) ||
               let mat := aX n past
               !(zI n u arcs mat && zU n u arcs mat) ||
               !b9 6 n mat)
               pairs [] 0 fullMask fullMask fullMask fullMask
theorem aH {cw : List Nat} {m : Matching} {u : Nat} {arcs : Arcs} {qs : List Cut}
 {allowed : List (List Pair)}
 (hcw : cw = vM m)
 (ok : z7 cw m u arcs qs allowed = true)
   (good1 : (qs.map (eE (classes m).length arcs)).any (fun t => t.posL &&& t.pureR != 0 || t.posR &&& t.pureL != 0) = false)
   (good2 : ((List.range (classes m).length).map (fun v => (v,qE (classes m).length u arcs v))).any (fun (v,c) => demand (qs.map (eE (classes m).length arcs)) v > c) = false)
   {cols : List (List Nat)}
   (hcomp : cols ∈ e5 ((List.range (classes m).length).map (fun v => (v,qE (classes m).length u arcs v))) arcs (qs.map (eE (classes m).length arcs)) (((List.range (classes m).length).map (fun v => (v,qE (classes m).length u arcs v))).map (fun (v,c) => c - demand (qs.map (eE (classes m).length arcs)) v)).sum)
   (hsh : yB (classes m).length u arcs cols = true)
   (htch : yP (classes m).length u arcs cols = true)
   (hmass : bA 6 (classes m).length cols = true)
   (hpot : w8 (vD m cols) = true) :
   vD m cols ∈ allowed := by
 subst hcw
 unfold z7 at ok
 dsimp only at ok
 simp only [good1,good2,Bool.false_or,Bool.false_eq_true,ite_false] at ok
 simp only [e5,List.mem_flatMap,List.mem_range,List.mem_filter,Bool.and_eq_true] at hcomp
 obtain ⟨extra,hextra,hmem,harcs,hne⟩ := hcomp
 have wok := List.all_eq_true.mp ok extra (List.mem_range.mpr hextra)
 let n := (classes m).length
 let tags := qs.map (eE n arcs)
 let lo := tags.length
 let rows := tags ++ List.replicate extra Constraint.empty
 let caps := (List.range n).map (fun v => (v,qE n u arcs v))
 have hloR : lo + extra = rows.length := by simp [rows,lo]
 obtain ⟨cis,hlen,hmap,hmk,hR,hfit0⟩ := d8 (n := n) (u := u) (arcs := arcs) hmem
 have hlen_n : cis.length = n := by simpa [caps] using hlen
 have hmk_n : ∀ v (hv : v < n),cis[v]'(hlen_n ▸ hv) = qH n u arcs v (cis[v]'(hlen_n ▸ hv)).col := by
   intro v hv;have hv' : v < caps.length := by simpa [caps] using hv
   have := hmk v hv';have hf : (caps[v]'hv').1 = v := by simp [caps]
   simpa [hf] using this
 have harcs' : zG arcs (cis.map ColInfo.col) = true := hmap.symm ▸ harcs
 have hfit : List.Forall₂ (· ∈ ·) cis (if arcs.isEmpty then qW n u arcs rows caps else vX arcs (qW n u arcs rows caps)) := by
   split
   · exact hfit0
   · exact dU hlen_n hmk_n hR harcs' hfit0
 have hne' : zL rows.length (cis.map ColInfo.col) = true := hmap.symm ▸ hne
 have hsh' : yB n u arcs (cis.map ColInfo.col) = true := hmap.symm ▸ hsh
 have htch' : yP n u arcs (cis.map ColInfo.col) = true := hmap.symm ▸ htch
 let sdoms := aF (yD 0 (if arcs.isEmpty then qW n u arcs rows caps else vX arcs (qW n u arcs rows caps)))
 obtain ⟨allPairs,hall_perm,hfit_s⟩ := eU (zipIdx_forall2 hfit 0) (sortDoms_perm (yD 0 (if arcs.isEmpty then qW n u arcs rows caps else vX arcs (qW n u arcs rows caps))))
 have htot : ((q6 lo extra sdoms).2.1 &&& ((1 <<< rows.length) - 1)) = (1 <<< rows.length) - 1 := by
   apply a4;intro j hj
   obtain ⟨c,hcm,hnz⟩ := List.any_eq_true.mp (List.all_eq_true.mp hne' j (List.mem_range.mpr hj))
   rw [List.mem_map] at hcm;obtain ⟨ci,hci,rfl⟩ := hcm
   obtain ⟨k,hk0,heq⟩ := List.getElem_of_mem hci
   have hlc : ci.col.length = rows.length := hR ci hci
   have hrm : ci.rmask = vN (· != 0) ci.col := by
     have := hmk_n k (hlen_n ▸ hk0);rw [heq] at this;exact congrArg ColInfo.rmask this
   have hb : ci.rmask.testBit j = true := by rw [hrm,qR,ite_eq_left (by omega)];exact hnz
   have hkp : (k,ci) ∈ allPairs := hall_perm.mem_iff.mpr (by simpa [heq] using wW (k := 0) k hk0)
   exact zR (lo := lo) (extra := extra) hfit_s hkp j hb
 have htot_pop : extra <= (q6 lo extra sdoms).2.2 := by
   have hb := yZ (lo := lo) (extra := extra) hfit_s 0
   rw [aL] at hb
   have hz : qG lo extra (allPairs.foldl (fun acc p => acc ||| p.2.rmask) 0) = 0 := by
     apply wF;intro j hj
     have hjR : lo + j < rows.length := by omega
     obtain ⟨c,hcm,hnz⟩ := List.any_eq_true.mp (List.all_eq_true.mp hne' (lo + j) (List.mem_range.mpr hjR))
     rw [List.mem_map] at hcm;obtain ⟨ci,hci,rfl⟩ := hcm
     obtain ⟨k,hk0,heq⟩ := List.getElem_of_mem hci
     have hlc : ci.col.length = rows.length := hR ci hci
     have hrm : ci.rmask = vN (· != 0) ci.col := by
       have := hmk_n k (hlen_n ▸ hk0);rw [heq] at this;exact congrArg ColInfo.rmask this
     have hb0 : ci.rmask.testBit (lo + j) = true := by rw [hrm,qR,ite_eq_left (by omega)];exact hnz
     have hkp : (k,ci) ∈ allPairs := hall_perm.mem_iff.mpr (by simpa [heq] using wW (k := 0) k hk0)
     rw [zC,Bool.or_eq_true];exact Or.inr (List.any_eq_true.mpr ⟨(k,ci),hkp,hb0⟩)
   rw [hz,Nat.zero_add] at hb;exact hb
 obtain ⟨past,hpast,hfin⟩ := eV hloR hlen_n hall_perm hmk_n hR harcs' hne' hsh' htch'
   (past := []) (tail := allPairs) rfl hfit_s (fun _ h0 => by cases h0)
   (fun j hj _ => yT hj) (fun j hj _ => yT hj)
   (fun j hj _ => yT hj) (fun j hj _ => yT hj)
   (walkOpt_sound wok hfit0 hfit htot htot_pop)
 have hlen_c : cols.length = (classes m).length := by rw [<- hmap,List.length_map,hlen_n]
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
     rw [<- hmap,List.mem_map] at hm0;obtain ⟨ci,hci,rfl⟩ := hm0;exact hR ci hci
 have hcw_len : (vM m).length = n := by simp [vM,n]
 have hph : vD m cols = vU ((yI (vM m) rows.length past).map qU) := by
   unfold vD yI;dsimp only;rw [hhead,map_filterMap]
   congr 1;apply List.filterMap_congr;intro j hj
   have hjR : j < rows.length := List.mem_range.mp hj
   have hcol_at : ∀ (v : Nat) (hv : v < n),cols.getD v [] = (cis[v]'(hlen_n ▸ hv)).col := by
     intro v hv;rw [<- hmap,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_getElem (hlen_n ▸ hv)];rfl
   have hb0_at : ∀ (v : Nat) (hv : v < n),(cis[v]'(hlen_n ▸ hv)).b0.testBit j = ((cols.getD v []).getD j 0).testBit 0 := by
     intro v hv;have hm := congrArg ColInfo.b0 (hmk_n v hv)
     dsimp only [qH] at hm
     rw [hm,qR,ite_eq_left (by rw [hR _ (List.getElem_mem _)];exact hjR),hcol_at v hv]
   have hb1_at : ∀ (v : Nat) (hv : v < n),(cis[v]'(hlen_n ▸ hv)).b1.testBit j = ((cols.getD v []).getD j 0).testBit 1 := by
     intro v hv;have hm := congrArg ColInfo.b1 (hmk_n v hv)
     dsimp only [qH] at hm
     rw [hm,qR,ite_eq_left (by rw [hR _ (List.getElem_mem _)];exact hjR),hcol_at v hv]
   let aM := (v1 cols j).1
   let bM := (v1 cols j).2
   have haM_tb : ∀ v (hv : v < n),aM.testBit v = (cis[v]'(hlen_n ▸ hv)).b0.testBit j := by
     intro v hv;simp only [aM,v1,hb0_at v hv]
     cases ht : (vI cols.length fun k => ((cols.getD k []).getD j 0).testBit 0).testBit v
     · symm;cases h2 : ((cols.getD v []).getD j 0).testBit 0
       · rfl
       · exfalso
         have h1 : (vI cols.length fun k => ((cols.getD k []).getD j 0).testBit 0).testBit v = true :=
           rootMask_bit.mpr ⟨hlen_c.symm ▸ hv,h2⟩
         rw [ht] at h1;cases h1
     · exact (rootMask_bit.mp ht).2.symm
   have hbM_tb : ∀ v (hv : v < n),bM.testBit v = (cis[v]'(hlen_n ▸ hv)).b1.testBit j := by
     intro v hv;simp only [bM,v1,hb1_at v hv]
     cases ht : (vI cols.length fun k => ((cols.getD k []).getD j 0).testBit 1).testBit v
     · symm;cases h2 : ((cols.getD v []).getD j 0).testBit 1
       · rfl
       · exfalso
         have h1 : (vI cols.length fun k => ((cols.getD k []).getD j 0).testBit 1).testBit v = true :=
           rootMask_bit.mpr ⟨hlen_c.symm ▸ hv,h2⟩
         rw [ht] at h1;cases h1
     · exact (rootMask_bit.mp ht).2.symm
   rcases hr : qY (vM m) j past with ⟨df,wa,wb⟩
   have hsp := cS (vM m) j past
   simp only [hr] at hsp
   have hdf : df = true ↔ aM ≠ bM := by
     rw [hsp.1];constructor
     · rintro ⟨⟨v,ci⟩,hpm,hne_b⟩
       obtain ⟨v0,hv0,hv_eq,rfl⟩ := zT (hpast.mem_iff.mp hpm)
       have hv0' : v = v0 := by omega
       subst hv0';have hv : v < n := hlen_n ▸ hv0
       intro heq_ab;apply hne_b
       rw [<- haM_tb v hv,← hbM_tb v hv,heq_ab]
     · intro hne_ab
       by_contra hno
       apply hne_ab;apply Nat.eq_of_testBit_eq;intro v
       by_cases hv : v < n
       · rw [haM_tb v hv,hbM_tb v hv]
         by_contra hne_v
         exact hno ⟨(v,cis[v]'(hlen_n ▸ hv)),hpast.mem_iff.mpr (by simpa using wW (k := 0) v (hlen_n ▸ hv)),hne_v⟩
       · have ha0 : aM.testBit v = false := by
           cases ht : aM.testBit v
           · rfl
           · exfalso;dsimp only [aM,v1] at ht;have := (rootMask_bit.mp ht).1;omega
         have hb0 : bM.testBit v = false := by
           cases ht : bM.testBit v
           · rfl
           · exfalso;dsimp only [bM,v1] at ht;have := (rootMask_bit.mp ht).1;omega
         rw [ha0,hb0]
   have hwa : wa = w0 m aM := by
     rw [<- bR m aM (fun v hv => by dsimp only [aM,v1] at hv;rw [rootMask_bit] at hv;omega)]
     apply Nat.eq_of_testBit_eq;intro i;apply Bool.eq_iff_iff.mpr
     rw [hsp.2.1 i,g1];constructor
     · rintro ⟨⟨v,ci⟩,hpm,hb0,hwi⟩
       obtain ⟨v0,hv0,hv_eq,rfl⟩ := zT (hpast.mem_iff.mp hpm)
       have hv0' : v = v0 := by omega
       subst hv0';have hv : v < n := hlen_n ▸ hv0;have hvc : v < (vM m).length := hcw_len.symm ▸ hv
       exact ⟨v,hvc,(haM_tb v hv).trans hb0,by simpa [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hvc] using hwi⟩
     · rintro ⟨v,hvc,hdec,hwi⟩
       have hv : v < n := hcw_len ▸ hvc
       refine ⟨(v,cis[v]'(hlen_n ▸ hv)),hpast.mem_iff.mpr (by simpa using wW (k := 0) v (hlen_n ▸ hv)),(haM_tb v hv).symm.trans hdec,?_⟩
       simpa [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hvc] using hwi
   have hwb : wb = w0 m bM := by
     rw [<- bR m bM (fun v hv => by dsimp only [bM,v1] at hv;rw [rootMask_bit] at hv;omega)]
     apply Nat.eq_of_testBit_eq;intro i;apply Bool.eq_iff_iff.mpr
     rw [hsp.2.2 i,g1];constructor
     · rintro ⟨⟨v,ci⟩,hpm,hb1,hwi⟩
       obtain ⟨v0,hv0,hv_eq,rfl⟩ := zT (hpast.mem_iff.mp hpm)
       have hv0' : v = v0 := by omega
       subst hv0';have hv : v < n := hlen_n ▸ hv0;have hvc : v < (vM m).length := hcw_len.symm ▸ hv
       exact ⟨v,hvc,(hbM_tb v hv).trans hb1,by simpa [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hvc] using hwi⟩
     · rintro ⟨v,hvc,hdec,hwi⟩
       have hv : v < n := hcw_len ▸ hvc
       refine ⟨(v,cis[v]'(hlen_n ▸ hv)),hpast.mem_iff.mpr (by simpa using wW (k := 0) v (hlen_n ▸ hv)),(hbM_tb v hv).symm.trans hdec,?_⟩
       simpa [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hvc] using hwi
   change (if aM == bM then none else some (qU (w0 m aM,w0 m bM))) =
     (if df then some (wa,wb) else none).map qU
   cases hbeq : (aM == bM)
   · have hne_ab : aM ≠ bM := fun h => by rw [h,beq_self_eq_true] at hbeq;cases hbeq
     have hdf_t : df = true := hdf.mpr hne_ab
     simp [hdf_t,hwa,hwb]
   · have heq_ab : aM = bM := beq_iff_eq.mp hbeq
     have hdf_f : df = false := by
       cases hdfv : df
       · rfl
       · exact absurd heq_ab (hdf.mp hdfv)
     simp [hdf_f]
 have hmat : aX n past = cols := by
   rw [<- hmap];apply List.ext_getElem
   · simp [aX,hlen_n]
   · intro v hv1 hv2
     have hvn : v < n := by simpa [aX] using hv1
     have hvc : (v,cis[v]'(hlen_n ▸ hvn)) ∈ past :=
       hpast.mem_iff.mpr (by simpa using wW (k := 0) v (hlen_n ▸ hvn))
     have hfc : zQ v past = some (cis[v]'(hlen_n ▸ hvn)) :=
       findCol_of_mem hvc (fun c' hc' => by
         obtain ⟨j,hj,hvj,hc⟩ := zT (hpast.mem_iff.mp hc')
         have heq : j = v := by omega
         subst heq;exact hc.symm)
     simp only [aX,List.getElem_map,List.getElem_range,hfc]
 have hpf : yS (yI (vM m) rows.length past) = true := by
   apply zJ
   have heq : w8 (yI (vM m) rows.length past) = w8 (vD m cols) := by
     rw [hph];unfold w8;simp only [sMk_sorted,sMk_canon,rMk_sorted,rMk_canon]
   rw [heq];exact hpot
 have hsf := cL hsh
 have htf := d4 htch
 have hmf := eA hlen_c hmass
 rw [hmat,hpf,← hph] at hfin
 simp only [hsf,htf,hmf,Bool.and_self,Bool.not_true,Bool.false_or,Bool.or_false] at hfin
 cases hae : allowed.isEmpty
 · simp only [hae,Bool.false_eq_true,↓reduceIte] at hfin
   exact List.contains_iff_mem.mp hfin
 · simp only [hae,↓reduceIte] at hfin;cases hfin
def touched (m : Matching) (qs : List Cut) : Bool :=
 qs.all fun c => (List.range (classes m).length).any fun v => Group4.CutCheck.touches v c
def selectMask {α : Type} : Nat -> List α -> List α
 | _,[] => []
 | m,x :: xs => if m &&& 1 == 1 then x :: selectMask (m >>> 1) xs else selectMask (m >>> 1) xs
theorem b6 {α : Type} {m : Nat} {xs : List α} {x : α} (h : x ∈ selectMask m xs) : x ∈ xs := by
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
abbrev q4 := List Cut
abbrev qI := List Nat × (Nat × BMap q4)
def z5 (step : q4 -> qI -> Option qI) :
 List q4 -> qI -> Option qI
 | [],input => some input
 | b :: more,input => (step b input).bind (z5 step more)
def yC (cap : List Nat) (leafCheck : q4 -> Bool) :
 Nat -> q4 -> qI -> Option qI
 | 0,_,_ => none
 | _,_,([],_) => none
 | fuel + 1,board,(v :: todo,(sz,known)) =>
   if v = 15 then
     if (cY board.length board).eraseDups.all leafCheck then
       let sz' := sz + 1
       some (todo,(sz',BMap.setAux 10 known sz' board))
     else none
   else if v < 15 then
     if cE cap board v = 0 then none
     else (z5 (yC cap leafCheck fuel) ((CutCheck.next v board).map vG)
         (todo,(sz,known))).map (fun out =>
           let sz' := out.2.1 + 1
           (out.1,(sz',BMap.setAux 10 out.2.2 sz' board)))
   else
     if known.get (v - 15) == some board then some (todo,(sz,known)) else none
def fB (width digits mask length : Nat) (limbs : List Nat) : List Nat :=
 (limbs.flatMap fun w => (List.range digits).map fun i => (w >>> (width * i)) &&& mask).take length
def eJ : List Nat -> List Nat -> List Nat
 | [],_ => []
 | v :: tape,refs =>
   if v = 14 then (16 + refs.headD 0) :: eJ tape refs.tail
   else v :: eJ tape refs
def q0 (length : Nat) (limbs : List Nat) (refCount : Nat) (refs : List Nat) : List Nat :=
 eJ (fB 4 16 15 length limbs) (fB 9 6 511 refCount refs)
theorem fW
 {Good : q4 -> Prop} {step : q4 -> qI -> Option qI}
 (step_sound : ∀ {b before after},step b before = some after →
 before.2.2.All Good -> Good b /\ after.2.2.All Good)
 {boards : List q4} {input out : qI}
 (ok : z5 step boards input = some out)
 (previous : input.2.2.All Good) :
   (∀ b ∈ boards,Good b) /\ out.2.2.All Good := by
 induction boards generalizing input with
 | nil =>
   change some input = some out at ok
   have same := Option.some.inj ok
   subst out
   exact ⟨by simp,previous⟩
 | cons first tail ih =>
   simp only [z5] at ok
   cases h : step first input with
   | none => simp [h] at ok
   | some mid =>
     rw [h] at ok
     have head := step_sound h previous
     have rest := ih ok head.2
     exact ⟨fun b hb => (List.mem_cons.mp hb).elim (fun eq => eq ▸ head.1) (rest.1 b),rest.2⟩
def zH {cap : List Nat} (model : Model cap) (leafCheck : q4 -> Bool)
 (b : q4) : Prop := wI model b -> ∃ q,leafCheck q = true /\ bL model q
theorem replayDag_sound {cap : List Nat} (M : Model cap) {leafCheck : q4 -> Bool}
 {fuel : Nat} {board : q4} {input out : qI}
 (accept : yC cap leafCheck fuel board input = some out)
 (previous : input.2.2.All (zH M leafCheck)) :
   zH M leafCheck board /\ out.2.2.All (zH M leafCheck) := by
 induction fuel generalizing board input out with
 | zero => simp [yC] at accept
 | succ fuel ih =>
   obtain ⟨todo,sz,known⟩ := input
   cases todo with
   | nil => simp [yC] at accept
   | cons v stream =>
     simp only [yC] at accept
     split at accept
     · split at accept
       · rename_i leaf
         have localCover : zH M leafCheck board := by
           intro feasible
           obtain ⟨q,hq,good⟩ := eY feasible (le_refl board.length)
           exact ⟨q,List.all_eq_true.mp leaf q (List.mem_eraseDups.mpr hq),good⟩
         injection accept with e
         subst out
         exact ⟨localCover,BMap.setAux_all previous localCover⟩
       · contradiction
     · split at accept
       · split at accept
         · contradiction
         · rename_i nonzero
           cases h : z5 (yC cap leafCheck fuel) ((CutCheck.next v board).map vG)
               (stream,(sz,known)) with
           | none => simp [h] at accept
           | some mid =>
             rw [h] at accept
             have stepGood := fW (fun ok old => ih ok old) h previous
             have localCover : zH M leafCheck board := by
               intro feasible
               obtain ⟨child,hc,hr⟩ := stepCovers M feasible (Nat.pos_of_ne_zero nonzero)
               exact stepGood.1 _ (List.mem_map_of_mem hc) (z6 hr)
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
theorem f9 {N : Nat} {D : OrderedCircuit N} {S : D.Sparse}
 (K : Realization S) (bound : S.excess <= 6) :
 wI (v7 K bound)
 (c9 (classes K.matching).length (q5 K.matching true)
       (q5 K.matching false) K.numbered.unbranchMask) := by
 let rep := K.numbered.classWire
 let neighbor (v : K.Class) := hasNeighbor K bound v
 let G := q5 K.matching true
 let Z := q5 K.matching false
 have on (a b : K.Class) (h : vJ G a.val b.val = true) : S.Adj (rep a) (rep b) :=
   (K.numbered.graph_bit a b).mp (K.forced_arc_correct (label:=true) (v:=a) (w:=b) h)
 have off (a b : K.Class) (h : vJ Z a.val b.val = true) : ¬ S.Adj (rep a) (rep b) := by
   intro e
   have y := (K.numbered.graph_bit a b).mpr e
   rw [K.forced_arc_correct (label:=false) (v:=a) (w:=b) h] at y
   contradiction
 have weak := fA S rep K.numbered.classWire_raw K.numbered.classWire_end_injective
   neighbor G Z K.numbered.unbranchMask 6 on off K.numbered.unbranch_mask_bit bound
 intro c mem
 obtain ⟨bare,code,p⟩ := weak c mem
 exact ⟨bare,code,⟨p.left,p.right,p.forbidsLeft,p.forbidsRight⟩⟩
def eI (cap : List Nat) (leafCheck : q4 -> Bool) (board : q4) (trace : List Nat) : Bool :=
 match yC cap leafCheck (board.length + 1) board (trace,(0,.empty)) with
 | some (rest,_) => rest.isEmpty
 | none => false
theorem cN {cap : List Nat} (M : Model cap) {leafCheck : q4 -> Bool}
 {board : q4} {trace : List Nat} (ok : eI cap leafCheck board trace = true) :
   zH M leafCheck board := by
 unfold eI at ok
 generalize h : yC cap leafCheck (board.length + 1) board (trace,(0,.empty)) = out at ok
 cases out with
 | none => contradiction
 | some st => exact (replayDag_sound M h trivial).1
def optCaps (m : Matching) (u : Nat) (a : Arcs) : List Nat :=
 let n := (classes m).length
 (List.range n).map (qE n u a)
inductive OptSpec where
 | capBound (higher : List Nat) (keepMask : Nat) (trace : List Nat)
 | dag (arcs : Arcs) (keepMask : Nat) (trace : List Nat) (allowedIdx : List Nat)
def OptSpec.covers (m : Matching) (u : Nat) (a : Arcs) : OptSpec -> Bool
 | .capBound higher _ _ =>
   let n := (classes m).length
   (List.range n).all fun v => decide ((optCaps m u a).getD v 0 <= higher.getD v 0)
 | .dag a' _ _ _ => decide (a' = a)
def w9 (step : q4 -> qI -> List q4 -> Option (qI × List q4)) :
 List q4 -> qI -> List q4 -> Option (qI × List q4)
 | [],st,acc => some (st,acc)
 | b :: more,st,acc =>
   match step b st acc with
   | some (st',acc') => w9 step more st' acc'
   | none => none
def qT (cap : List Nat) :
 Nat -> q4 -> qI -> List q4 -> Option (qI × List q4)
 | 0,_,_,_ => none
 | _,_,([],_),_ => none
 | fuel + 1,board,(v :: todo,(sz,known)),acc =>
   if v = 15 then
     let sz' := sz + 1
     some ((todo,(sz',BMap.setAux 10 known sz' board)),(cY board.length board).eraseDups ++ acc)
   else if v < 15 then
     if cE cap board v = 0 then none
     else
       match w9 (qT cap fuel) ((CutCheck.next v board).map vG) (todo,(sz,known)) acc with
       | some (out,acc') =>
         let sz' := out.2.1 + 1
         some ((out.1,(sz',BMap.setAux 10 out.2.2 sz' board)),acc')
       | none => none
   else
     if known.get (v - 15) == some board then some ((todo,(sz,known)),acc) else none
theorem cI
 {step : q4 -> qI -> List q4 -> Option (qI × List q4)}
 (hstep : ∀ b st acc out acc',step b st acc = some (out,acc') -> ∀ q ∈ acc,q ∈ acc')
 {bs : List q4} {st out : qI} {acc acc' : List q4}
   (h : w9 step bs st acc = some (out,acc')) : ∀ q ∈ acc,q ∈ acc' := by
 induction bs generalizing st acc with
 | nil =>
   simp only [w9] at h;injection h with he;injection he with _ h2;subst h2;exact fun _ hq => hq
 | cons b more ih =>
   simp only [w9] at h
   cases hs : step b st acc with
   | none => simp [hs] at h
   | some p =>
     rw [hs] at h
     exact fun q hq => ih h q (hstep b st acc p.1 p.2 hs q hq)
theorem eX {cap : List Nat} {fuel : Nat} :
   ∀ b st acc out acc',qT cap fuel b st acc = some (out,acc') -> ∀ q ∈ acc,q ∈ acc' := by
 induction fuel with
 | zero => intro b st acc out acc' h;simp [qT] at h
 | succ fuel ih =>
   intro b st acc out acc' h
   obtain ⟨todo,sz,known⟩ := st
   cases todo with
   | nil => simp [qT] at h
   | cons v stream =>
     simp only [qT] at h
     split at h
     · injection h with he;injection he with _ h2;subst h2
       exact fun q hq => List.mem_append_right _ hq
     · split at h
       · split at h
         · contradiction
         · cases hcw : w9 (qT cap fuel) ((CutCheck.next v b).map vG) (stream,(sz,known)) acc with
           | none => simp [hcw] at h
           | some p =>
             rw [hcw] at h;injection h with he;injection he with _ h2;subst h2
             exact cI ih hcw
       · split at h
         · injection h with he;injection he with _ h2;subst h2;exact fun _ hq => hq
         · contradiction
theorem bN {leafCheck : q4 -> Bool}
 {stepC : q4 -> qI -> List q4 -> Option (qI × List q4)}
 {stepR : q4 -> qI -> Option qI}
 (hmono : ∀ b st acc out acc',stepC b st acc = some (out,acc') -> ∀ q ∈ acc,q ∈ acc')
 (hstep : ∀ b st acc out acc',stepC b st acc = some (out,acc') →
 (∀ q ∈ acc',leafCheck q = true) -> stepR b st = some out)
 {bs : List q4} {st out : qI} {acc acc' : List q4}
 (h : w9 stepC bs st acc = some (out,acc'))
 (hall : ∀ q ∈ acc',leafCheck q = true) :
   z5 stepR bs st = some out := by
 induction bs generalizing st acc with
 | nil =>
   simp only [w9] at h;injection h with he;injection he with h1 _;subst h1;rfl
 | cons b more ih =>
   simp only [w9] at h
   cases hs : stepC b st acc with
   | none => simp [hs] at h
   | some p =>
     rw [hs] at h
     have hm := cI hmono h
     have hr := hstep b st acc p.1 p.2 hs (fun q hq => hall q (hm q hq))
     simp only [z5,hr,Option.bind_some]
     exact ih h
theorem dH {cap : List Nat} {leafCheck : q4 -> Bool}
 {fuel : Nat} {board : q4} {st out : qI} {acc acc' : List q4}
 (hc : qT cap fuel board st acc = some (out,acc'))
 (hall : ∀ q ∈ acc',leafCheck q = true) :
   yC cap leafCheck fuel board st = some out := by
 induction fuel generalizing board st out acc acc' with
 | zero => simp [qT] at hc
 | succ fuel ih =>
   obtain ⟨todo,sz,known⟩ := st
   cases todo with
   | nil => simp [qT] at hc
   | cons v stream =>
     simp only [qT] at hc
     simp only [yC]
     split at hc
     · rename_i hv15
       simp only [hv15,↓reduceIte]
       injection hc with he;injection he with h1 h2;subst h1;subst h2
       have hleaf : (cY board.length board).eraseDups.all leafCheck = true :=
         List.all_eq_true.mpr fun q hq => hall q (List.mem_append_left _ hq)
       simp only [hleaf,↓reduceIte]
     · rename_i hne15
       simp only [hne15,↓reduceIte]
       split at hc
       · rename_i hlt15
         simp only [hlt15,↓reduceIte]
         split at hc
         · contradiction
         · rename_i hnz
           simp only [hnz,↓reduceIte]
           cases hcw : w9 (qT cap fuel) ((CutCheck.next v board).map vG) (stream,(sz,known)) acc with
           | none => simp [hcw] at hc
           | some p =>
             rw [hcw] at hc;injection hc with he;injection he with h1 h2;subst h1;subst h2
             have hrw := bN (eX (cap := cap) (fuel := fuel))
               (fun b0 st0 acc0 out0 acc0' h0 ha0 => ih h0 ha0) hcw hall
             rw [hrw];rfl
       · rename_i hge15
         simp only [hge15,↓reduceIte]
         split at hc
         · rename_i hget
           simp only [hget,↓reduceIte]
           injection hc with he;injection he with h1 _;subst h1;rfl
         · contradiction
def cO (cap : List Nat) (board : q4) (trace : List Nat) : Option (List q4) :=
 match qT cap (board.length + 1) board (trace,(0,.empty)) [] with
 | some ((rest,_),qs) => if rest.isEmpty then some qs.eraseDups else none
 | none => none
theorem f8 {cap : List Nat} {leafCheck : q4 -> Bool}
 {board : q4} {trace : List Nat} {qs : List q4}
 (hc : cO cap board trace = some qs) (hall : qs.all leafCheck = true) :
   eI cap leafCheck board trace = true := by
 unfold cO at hc;unfold eI
 cases h : qT cap (board.length + 1) board (trace,(0,.empty)) [] with
 | none => simp [h] at hc
 | some p =>
   rw [h] at hc
   rcases p with ⟨⟨rest,sk⟩,qs'⟩
   dsimp only at hc
   split at hc
   · rename_i hemp
     injection hc with hqs;subst hqs
     have hr := dH h (fun q hq => List.all_eq_true.mp hall q (List.mem_eraseDups.mpr hq))
     rw [hr];exact hemp
   · cases hc
def dE (cap : List Nat) (leafCheck : q4 -> Bool) (board : q4) (trace : List Nat) : Bool :=
 match cO cap board trace with
 | some qs => qs.all leafCheck
 | none => false
theorem runDag_of_dedup {cap : List Nat} {leafCheck : q4 -> Bool}
 {board : q4} {trace : List Nat} (h : dE cap leafCheck board trace = true) :
   eI cap leafCheck board trace = true := by
 unfold dE at h
 cases hc : cO cap board trace with
 | none => rw [hc] at h;cases h
 | some qs => rw [hc] at h;exact f8 hc h
def OptSpec.check (cw : List Nat) (m : Matching) (u : Nat) (root : q4) : OptSpec -> Bool
 | .capBound higher km tr =>
   eI higher (fun _ => false) (selectMask km root) tr
 | .dag a km tr idxs =>
   let allowed := idxs.map (fun i => Chronology.familiesArr[i]!)
   idxs.all (fun i => decide (i < Chronology.familiesArr.size)) &&
   dE (optCaps m u a) (fun q => touched m q && z7 cw m u a q allowed) (selectMask km root) tr
inductive CaseSpec where
 | relaxed (higher : List Nat) (keepMask : Nat) (trace : List Nat)
 | perOpt (opts : List OptSpec)
def CaseSpec.check (c : Matching × Nat) : CaseSpec -> Bool
 | .relaxed higher km tr =>
   let m := c.1;let u := c.2;let n := (classes m).length
   let root := vG (c9 n (q5 m true) (q5 m false) u)
   let sub := selectMask km root
   (options m u).all (fun a => (List.range n).all fun v =>
     decide ((optCaps m u a).getD v 0 <= higher.getD v 0)) &&
   eI higher (fun _ => false) sub tr
 | .perOpt os =>
   let m := c.1;let u := c.2;let n := (classes m).length
   let cw := vM m
   let root := vG (c9 n (q5 m true) (q5 m false) u)
   (options m u).all (fun a => os.any fun s => s.covers m u a) &&
   os.all (OptSpec.check cw m u root)
theorem CaseSpec.excludes {N : Nat} {D : OrderedCircuit N} {S : D.Sparse}
 (K : Realization S) (bound : S.excess <= 6) {spec : CaseSpec}
   (ok : spec.check (K.matching,K.numbered.unbranchMask) = true) : False := by
 let m := K.matching
 let u := K.numbered.unbranchMask
 let n := (classes m).length
 let root := vG (c9 n (q5 m true) (q5 m false) u)
 have hroot : wI (v7 K bound) root := z6 (f9 K bound)
 cases spec with
 | relaxed higher km tr =>
   simp only [CaseSpec.check,Bool.and_eq_true] at ok
   have hle := List.all_eq_true.mp ok.1 (q3 K) (eC K)
   let M' : Model higher := {
     side := (v7 K bound).side
     opposite := (v7 K bound).opposite
     capacity := fun v gates hnd hit => by
       by_cases hv : v < n
       · have c1 := (v7 K bound).capacity v gates hnd hit
         have c2 := of_decide_eq_true (List.all_eq_true.mp hle v (List.mem_range.mpr hv))
         exact c1.trans c2
       · have c1 := (v7 K bound).capacity v gates hnd hit
         have hcap : ((List.range n).map (qE n u (q3 K))).getD v 0 = 0 := by
           rw [List.getD_eq_default];simp;omega
         change gates.length <= ((List.range n).map (qE n u (q3 K))).getD v 0 at c1
         rw [hcap] at c1
         omega
   }
   have hsub : wI M' (selectMask km root) := fun c hc => by
     obtain ⟨bare,code,p⟩ := hroot c (b6 hc)
     exact ⟨bare,code,⟨p.left,p.right,p.forbidsLeft,p.forbidsRight⟩⟩
   obtain ⟨_,hf,_⟩ := cN M' ok.2 hsub
   simp at hf
 | perOpt os =>
   simp only [CaseSpec.check,Bool.and_eq_true] at ok
   obtain ⟨s,hs,hcov⟩ := List.any_eq_true.mp (List.all_eq_true.mp ok.1 (q3 K) (eC K))
   have hsok := List.all_eq_true.mp ok.2 s hs
   cases s with
   | capBound higher km tr =>
     simp only [OptSpec.covers] at hcov
     simp only [OptSpec.check] at hsok
     let M' : Model higher := {
       side := (v7 K bound).side
       opposite := (v7 K bound).opposite
       capacity := fun v gates hnd hit => by
         by_cases hv : v < n
         · have c1 := (v7 K bound).capacity v gates hnd hit
           have c2 := of_decide_eq_true (List.all_eq_true.mp hcov v (List.mem_range.mpr hv))
           exact c1.trans c2
         · have c1 := (v7 K bound).capacity v gates hnd hit
           have hcap : ((List.range n).map (qE n u (q3 K))).getD v 0 = 0 := by
             rw [List.getD_eq_default];simp;omega
           change gates.length <= ((List.range n).map (qE n u (q3 K))).getD v 0 at c1
           rw [hcap] at c1
           omega
     }
     have hsub : wI M' (selectMask km root) := fun c hc => by
       obtain ⟨bare,code,p⟩ := hroot c (b6 hc)
       exact ⟨bare,code,⟨p.left,p.right,p.forbidsLeft,p.forbidsRight⟩⟩
     obtain ⟨_,hf,_⟩ := cN M' hsok hsub
     simp at hf
   | dag a km tr idxs =>
     simp only [OptSpec.covers] at hcov
     have ha : a = q3 K := of_decide_eq_true hcov
     subst ha
     simp only [OptSpec.check,Bool.and_eq_true] at hsok
     have hsub : wI (v7 K bound) (selectMask km root) := fun c hc => hroot c (b6 hc)
     obtain ⟨qs,hq,ids⟩ := cN (v7 K bound) (runDag_of_dedup hsok.2) hsub
     simp only [Bool.and_eq_true] at hq
     obtain ⟨R⟩ := roster K ids (fun cut cutIn => by
       obtain ⟨v,hv,ht⟩ := List.any_eq_true.mp (List.all_eq_true.mp hq.1 cut cutIn)
       exact ⟨⟨v,List.mem_range.mp hv⟩,ht⟩)
     have hord : (yW K).Perm (vD K.matching (qJ K (R.first ++ R.more))) := by
       let pred : Fin N -> Bool := fun w => q2 K (sides K w).1 != q2 K (sides K w).2
       have pr := dV K (R.first ++ R.more) R.producers
       have hflt1 : (((R.first ++ R.more).filter fun g => pred g.1).map Prod.fst).Perm ((v5 K).filter pred) := by
         have h := R.sameGates.filter pred
         rw [List.filter_map] at h
         exact h
       have hflt2 : ((v5 K).filter pred).Perm (qL K) := by
         apply (List.perm_ext_iff_of_nodup ((Finset.sort_nodup _ _).filter pred) (Finset.sort_nodup _ _)).mpr
         intro w;simp [vO,pred]
       have pg := (hflt1.trans hflt2).map (pairWord K)
       simp only [List.map_map] at pg
       exact ((List.reverse_perm _).trans pg.symm).trans pr.symm
     have hpot : w8 (vD K.matching (qJ K (R.first ++ R.more))) = true :=
       bO hord (c8 K) (z9 K)
     have hfam_in := aH rfl hq.2
       (conflictsClear K ids) (fullBudgetGuard K bound R)
       (fV K R bound) (f7 K R bound) (fS K R bound) (mass_ok K R bound) hpot
     obtain ⟨i,hi,heq_fam⟩ := List.mem_map.mp hfam_in
     have hilt : i < Chronology.familiesArr.size := of_decide_eq_true (List.all_eq_true.mp hsok.1 i hi)
     have hfam : vD K.matching (qJ K (R.first ++ R.more)) ∈ Chronology.families :=
       heq_fam ▸ Chronology.familiesArr_get_mem hilt
     exact Chronology.excludes_family hfam hord (c8 K) (z9 K)
def q8 (cases : List (Matching × Nat)) (specs : List CaseSpec) : Bool :=
 cases.length == specs.length && (cases.zip specs).all (fun p => p.2.check p.1)
theorem q1 {cases : List (Matching × Nat)} {specs : List CaseSpec}
 (ok : q8 cases specs = true) {c : Matching × Nat} (hc : c ∈ cases) :
   ∃ s : CaseSpec,s.check c = true := by
 simp only [q8,Bool.and_eq_true,beq_iff_eq] at ok
 obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem hc
 have his : i < specs.length := ok.1 ▸ hi
 refine ⟨specs[i]'his,?_⟩
 have hmem : (cases[i]'hi,specs[i]'his) ∈ cases.zip specs := by
   rw [List.mem_iff_getElem]
   exact ⟨i,by simp [hi,his],by simp⟩
 exact List.all_eq_true.mp ok.2 _ hmem
def caseLit0 : List (Matching × Nat) := [([(3,5),(4,2)],992),([(3,5),(4,2)],960),([(2,1),(3,5),(4,2)],41),([(2,1),(3,5),(4,2)],289),([(2,1),(3,5),(4,2)],306),([(2,1),(3,5),(4,2)],354),([(2,1),(3,5),(4,2)],184),([(2,1),(3,5),(4,2)],56),([(2,1),(3,5),(4,2)],152),([(2,1),(3,5),(4,2)],232),([(2,1),(3,5),(4,2)],104),([(2,1),(3,5),(4,2)],168)]
def specBlock0 : List CaseSpec := [
 CaseSpec.perOpt [
  OptSpec.dag [] 1485 (q0 17 [0xe01ee01ff1ff1011,0xe] 4 [0x28080801]) []],
 CaseSpec.perOpt [
  OptSpec.dag [(0,5),(1,5),(4,5)] 975 (q0 17 [0x1e1eff02eff02111,0xe] 4 [0x40100e03]) [],
  OptSpec.capBound [3,3,2,2,2,2,1,1,1,1] 772 (q0 1 [0x4] 0 []),
  OptSpec.capBound [3,2,2,2,3,2,1,1,1,1] 641 (q0 1 [0x1] 0 []),
  OptSpec.capBound [2,3,2,2,3,2,1,1,1,1] 641 (q0 1 [0x0] 0 [])],
 CaseSpec.perOpt [
  OptSpec.dag [(1,8),(2,6)] 487 (q0 5 [0xff172] 0 []) [],
  OptSpec.dag [(1,8),(2,6),(4,8)] 487 (q0 5 [0xff172] 0 []) [],
  OptSpec.dag [(1,8),(2,6),(7,4)] 495 (q0 10 [0xe2e2ff1422] 2 [0x603]) [],
  OptSpec.capBound [1,3,2,1,3,1,2,3,2] 67 (q0 1 [0x2] 0 []),
  OptSpec.capBound [1,2,3,1,3,1,2,3,2] 67 (q0 1 [0x1] 0 [])],
 CaseSpec.perOpt [
  OptSpec.dag [(2,6),(7,3)] 987 (q0 10 [0xe2f2222271] 1 [0x3]) [],
  OptSpec.dag [(2,6),(7,4)] 923 (q0 4 [0xff21] 0 []) [],
  OptSpec.dag [(2,6),(7,3),(7,4)] 987 (q0 7 [0xe2f2221] 1 [0x1]) [],
  OptSpec.capBound [1,2,3,2,2,1,2,2,1] 75 (q0 2 [0x71] 0 []),
  OptSpec.capBound [1,2,2,2,2,1,2,4,1] 23 (q0 2 [0x21] 0 [])],
 CaseSpec.perOpt [
  OptSpec.dag [(2,6)] 475 (q0 3 [0xf20] 0 []) [],
  OptSpec.dag [(2,6),(7,3)] 222 (q0 3 [0xff0] 0 []) [],
  OptSpec.capBound [3,1,3,3,1,1,3,4,1] 201 (q0 1 [0x2] 0 [])],
 CaseSpec.perOpt [
  OptSpec.dag [] 479 (q0 12 [0xe2e2e00f0022] 3 [0x100800]) [],
  OptSpec.dag [(7,3)] 927 (q0 11 [0xe0e0e0ff002] 3 [0x40000]) [],
  OptSpec.dag [(7,4)] 991 (q0 12 [0xe2e2e00f0022] 3 [0x100800]) [],
  OptSpec.dag [(7,3),(7,4)] 927 (q0 11 [0xe0e0e0ff002] 3 [0x40000]) []],
 CaseSpec.relaxed [3,4,4,1,1,1,3,1,3] 363 (q0 2 [0x20] 0 []),
 CaseSpec.relaxed [2,3,3,1,1,1,2,2,2] 787 (q0 2 [0x20] 0 []),
 CaseSpec.relaxed [3,4,4,1,1,2,3,1,3] 235 (q0 2 [0x20] 0 []),
 CaseSpec.perOpt [
  OptSpec.dag [(1,8)] 743 (q0 11 [0xe0e0e0ff002] 3 [0x40000]) [],
  OptSpec.dag [(1,8),(4,8)] 743 (q0 11 [0xe0e0e0ff002] 3 [0x40000]) [],
  OptSpec.capBound [3,3,3,1,4,1,1,1,3] 587 (q0 2 [0x21] 0 [])],
 CaseSpec.perOpt [
  OptSpec.dag [(1,8)] 3903 (q0 36 [0xe0e00ff7100022,0xeee0ee0ee0e00e0e,0xe2e2] 14 [0x10030200c0803,0x18090302c0a0b,0x2211]) [],
  OptSpec.dag [(1,8),(4,8)] 3903 (q0 36 [0xe0e00ff7100022,0xeee0ee0ee0e00e0e,0xe2e2] 14 [0x10030200c0803,0x18090302c0a0b,0x2211]) [],
  OptSpec.dag [(1,8),(7,4)] 3895 (q0 14 [0xe2e2e00ff10022] 3 [0x180c02]) [],
  OptSpec.capBound [2,2,2,1,3,1,1,3,2] 531 (q0 2 [0x21] 0 [])],
 CaseSpec.relaxed [2,3,3,1,3,1,2,1,2] 1171 (q0 2 [0x10] 0 [])]
set_option maxHeartbeats 0 in
theorem blockOk0 : q8 caseLit0 specBlock0 = true := by decide +kernel
def caseLit1 : List (Matching × Nat) := [([(2,1),(3,5),(4,2)],200),([(2,1),(3,5),(4,2)],432),([(2,1),(3,5),(4,2)],304),([(2,1),(3,5),(4,2)],400),([(2,1),(3,5),(4,2)],480),([(2,1),(3,5),(4,2)],352),([(2,1),(3,5),(4,2)],416),([(2,1),(3,5),(4,2)],448),([(1,3),(2,1),(4,0)],41),([(1,3),(2,1),(4,0)],42),([(1,3),(2,1),(4,0)],60),([(1,3),(2,1),(4,0)],44)]
def specBlock1 : List CaseSpec := [
 CaseSpec.perOpt [
  OptSpec.dag [(0,5),(1,5),(1,8),(2,5)] 503 (q0 13 [0xe2e20f0222224] 2 [0x803]) [],
  OptSpec.dag [(0,5),(1,5),(1,8),(2,5),(4,8)] 495 (q0 12 [0xe2e2e00f0022] 3 [0x100800]) [],
  OptSpec.dag [(0,5),(1,5),(1,8),(2,5),(8,5)] 503 (q0 13 [0xe2e20f0222224] 2 [0x803]) [],
  OptSpec.capBound [3,4,2,1,3,2,1,1,3] 322 (q0 1 [0x2] 0 []),
  OptSpec.capBound [3,3,3,1,3,2,1,1,3] 331 (q0 2 [0x21] 0 []),
  OptSpec.capBound [2,4,3,1,3,2,1,1,3] 385 (q0 1 [0x0] 0 [])],
 CaseSpec.perOpt [
  OptSpec.dag [(2,6)] 749 (q0 4 [0xff20] 0 []) [],
  OptSpec.capBound [3,3,3,3,1,1,3,1,1] 651 (q0 2 [0x20] 0 [])],
 CaseSpec.perOpt [
  OptSpec.dag [(2,6)] 3799 (q0 19 [0xe22f22e2f222100,0xe0e] 4 [0x50280a01]) [],
  OptSpec.dag [(2,6),(7,3)] 3773 (q0 24 [0x31f132ff31f13200,0xe0e0e0ff] 3 [0x3c0e07]) [],
  OptSpec.capBound [2,2,2,2,1,1,2,3,1] 1043 (q0 2 [0x20] 0 [])],
 CaseSpec.perOpt [
  OptSpec.dag [(0,5),(1,5),(2,5),(2,6)] 493 (q0 4 [0xff20] 0 []) [],
  OptSpec.dag [(0,5),(1,5),(2,5),(2,6),(6,5)] 493 (q0 4 [0xff20] 0 []) [],
  OptSpec.capBound [3,3,3,2,1,2,3,1,1] 395 (q0 2 [0x20] 0 []),
  OptSpec.capBound [3,2,4,2,1,2,3,1,1] 395 (q0 2 [0x10] 0 []),
  OptSpec.capBound [2,3,4,2,1,2,3,1,1] 385 (q0 1 [0x0] 0 [])],
 CaseSpec.perOpt [
  OptSpec.dag [] 1447 (q0 11 [0xe0e0e0ff002] 3 [0x40000]) []],
 CaseSpec.perOpt [
  OptSpec.dag [(7,3)] 7883 (q0 14 [0xe2e2e00ff70022] 3 [0x180c02]) [],
  OptSpec.dag [(7,4)] 7901 (q0 23 [0xff7222e2e2f22100,0xe0e0e2f] 5 [0xd068240000]) [],
  OptSpec.dag [(7,3),(7,4)] 7887 (q0 33 [0xe00e0e00f00022,0x2e2eee0ee0e0ee0e,0xe] 14 [0x1001010000200,0x1406018080a00,0x1c0e]) [],
  OptSpec.capBound [2,2,2,2,2,1,1,2,1] 3659 (q0 7 [0xe007002] 1 [0x0])],
 CaseSpec.relaxed [2,2,3,2,2,1,2,1,1] 2067 (q0 2 [0x10] 0 []),
 CaseSpec.perOpt [
  OptSpec.dag [(0,5),(2,5)] 943 (q0 12 [0xe0e2f2220001] 2 [0xa02]) [],
  OptSpec.dag [(0,5),(1,5),(2,5)] 1015 (q0 33 [0x4222e02200043,0x2e20f022e0e2f222,0xe] 5 [0x140983c1802]) [],
  OptSpec.capBound [3,3,2,2,2,2,1,1,1] 642 (q0 1 [0x2] 0 []),
  OptSpec.capBound [2,3,3,2,2,2,1,1,1] 769 (q0 1 [0x0] 0 [])],
 CaseSpec.relaxed [1,2,2,1,2,1,3,2,3] 538 (q0 2 [0x41] 0 []),
 CaseSpec.relaxed [2,1,2,1,2,1,3,2,3] 282 (q0 2 [0x40] 0 []),
 CaseSpec.perOpt [
  OptSpec.dag [] 255 (q0 8 [0xe00f1006] 1 [0x1]) [],
  OptSpec.dag [(8,7)] 255 (q0 8 [0xe00f1006] 1 [0x1]) []],
 CaseSpec.relaxed [2,2,1,1,2,1,2,2,3] 827 (q0 8 [0xe6e61066] 2 [0x201])]
set_option maxHeartbeats 0 in
theorem blockOk1 : q8 caseLit1 specBlock1 = true := by decide +kernel
def caseLit2 : List (Matching × Nat) := [([(1,3),(2,1),(4,0)],56),([(1,3),(2,1),(4,0)],432),([(1,3),(2,1),(4,0)],176),([(1,3),(2,1),(4,0)],480),([(1,3),(2,1),(4,0)],224),([(1,3),(2,1),(4,2)],41),([(1,3),(2,1),(4,2)],417),([(1,3),(2,1),(4,2)],161),([(1,3),(2,1),(4,2)],42),([(1,3),(2,1),(4,2)],162),([(1,3),(2,1),(4,2)],120),([(1,3),(2,1),(4,2)],56)]
def specBlock2 : List CaseSpec := [
 CaseSpec.relaxed [2,2,2,1,1,1,3,2,3] 1065 (q0 2 [0x10] 0 []),
 CaseSpec.relaxed [3,3,3,3,1,1,4,1,1] 915 (q0 2 [0x21] 0 []),
 CaseSpec.relaxed [2,2,2,2,1,1,3,1,2] 2067 (q0 2 [0x10] 0 []),
 CaseSpec.relaxed [3,3,3,3,3,1,1,1,1] 467 (q0 2 [0x21] 0 []),
 CaseSpec.relaxed [2,2,2,2,2,1,1,1,2] 1061 (q0 2 [0x10] 0 []),
 CaseSpec.relaxed [1,2,3,1,5,1,2,2,3] 590 (q0 2 [0x21] 0 []),
 CaseSpec.perOpt [
  OptSpec.dag [(2,6)] 442 (q0 3 [0xff1] 0 []) [],
  OptSpec.dag [(2,6),(4,6)] 498 (q0 4 [0xfff2] 0 []) [],
  OptSpec.capBound [1,3,3,3,4,1,3,1,1] 390 (q0 1 [0x2] 0 [])],
 CaseSpec.perOpt [
  OptSpec.dag [(2,6),(4,6)] 1522 (q0 17 [0xe2ee2fe2fe2ff221,0xe] 6 [0xa010280c0000]) [],
  OptSpec.dag [(2,6),(4,8)] 1402 (q0 9 [0xe1e1ff211] 2 [0x402]) [],
  OptSpec.dag [(2,6),(4,6),(4,8)] 1402 (q0 9 [0xe1e1ff211] 2 [0x402]) [],
  OptSpec.capBound [1,2,3,2,2,1,2,1,2] 142 (q0 2 [0x41] 0 []),
  OptSpec.capBound [1,2,2,2,4,1,2,1,2] 142 (q0 2 [0x21] 0 [])],
 CaseSpec.relaxed [2,1,3,1,5,1,2,2,3] 307 (q0 2 [0x20] 0 []),
 CaseSpec.perOpt [
  OptSpec.dag [(2,6),(4,6)] 894 (q0 13 [0xe0e0ff3ff3200] 2 [0xc06]) [],
  OptSpec.dag [(2,6),(4,8)] 894 (q0 13 [0xe0e0ff3ff3200] 2 [0xc06]) [],
  OptSpec.dag [(2,6),(4,6),(4,8)] 894 (q0 13 [0xe0e0ff3ff3200] 2 [0xc06]) [],
  OptSpec.capBound [2,1,3,2,2,1,2,1,2] 83 (q0 2 [0x40] 0 []),
  OptSpec.capBound [2,1,2,2,4,1,2,1,2] 529 (q0 1 [0x2] 0 [])],
 CaseSpec.perOpt [
  OptSpec.dag [] 893 (q0 8 [0xe11f1120] 1 [0x0]) [],
  OptSpec.dag [(8,7)] 893 (q0 8 [0xe11f1120] 1 [0x0]) []],
 CaseSpec.relaxed [2,2,3,1,1,1,2,2,3] 531 (q0 2 [0x10] 0 [])]
set_option maxHeartbeats 0 in
theorem blockOk2 : q8 caseLit2 specBlock2 = true := by decide +kernel
def caseLit3 : List (Matching × Nat) := [([(1,3),(2,1),(4,2)],104),([(1,3),(2,1),(4,2)],496),([(1,3),(2,1),(4,2)],240),([(1,3),(2,1),(4,2)],432),([(1,3),(2,1),(4,2)],176),([(1,3),(2,1),(4,2)],464),([(1,3),(2,1),(4,2)],480),([(1,3),(2,1),(4,2)],224),([(1,3),(2,1),(3,0)],41),([(1,3),(2,1),(3,0)],42),([(1,3),(2,1),(3,0)],60),([(1,3),(2,1),(3,0)],44)]
def specBlock3 : List CaseSpec := [
 CaseSpec.relaxed [2,2,2,1,4,1,1,2,3] 2359 (q0 8 [0xe2e21022] 2 [0x201]),
 CaseSpec.perOpt [
  OptSpec.dag [] 511 (q0 8 [0xe2e2f122] 2 [0x201]) []],
 CaseSpec.perOpt [
  OptSpec.dag [] 1917 (q0 8 [0xe11f1120] 1 [0x0]) []],
 CaseSpec.relaxed [3,3,4,3,1,1,3,1,1] 915 (q0 2 [0x21] 0 []),
 CaseSpec.relaxed [2,2,3,2,1,1,2,1,2] 531 (q0 2 [0x10] 0 []),
 CaseSpec.perOpt [
  OptSpec.dag [(1,5),(2,5)] 479 (q0 4 [0xf012] 0 []) [],
  OptSpec.capBound [3,4,3,3,1,3,1,1,1] 450 (q0 1 [0x2] 0 []),
  OptSpec.capBound [3,3,4,3,1,3,1,1,1] 337 (q0 1 [0x1] 0 [])],
 CaseSpec.perOpt [
  OptSpec.dag [] 1779 (q0 19 [0x2eee1f1e1f1f1122,0xe2e] 6 [0x1008028080002]) []],
 CaseSpec.perOpt [
  OptSpec.dag [] 7165 (q0 83 [0x4000e00111004322,0x10043000e0011100,0x1e11e111100e0011,0x100e00e11f11004e,0x2e2ee11e1e1e11e1,0xe2e] 17 [0x4420100641a02,0x6a25110885828,0x3c0b0586e33]) [],
  OptSpec.dag [(4,8)] 6623 (q0 31 [0x1122e2e2111223,0xe2e2e11ee0f0e0f] 8 [0x1a070501c0402,0x2211]) []],
 CaseSpec.relaxed [1,2,2,1,2,1,3,2,3] 86 (q0 2 [0x21] 0 []),
 CaseSpec.relaxed [2,1,2,1,2,1,3,2,3] 57 (q0 2 [0x20] 0 []),
 CaseSpec.perOpt [
  OptSpec.dag [] 255 (q0 8 [0xe00f1006] 1 [0x1]) [],
  OptSpec.dag [(8,7)] 255 (q0 8 [0xe00f1006] 1 [0x1]) []],
 CaseSpec.relaxed [2,2,1,1,2,1,3,2,3] 169 (q0 2 [0x10] 0 [])]
set_option maxHeartbeats 0 in
theorem blockOk3 : q8 caseLit3 specBlock3 = true := by decide +kernel
def caseLit4 : List (Matching × Nat) := [([(1,3),(2,1),(3,0)],420),([(1,3),(2,1),(3,0)],164),([(1,3),(2,1),(3,0)],56),([(1,3),(2,1),(3,0)],480),([(1,3),(2,1),(3,0)],224),([(1,4),(3,5),(4,2)],35),([(1,4),(3,5),(4,2)],49),([(1,4),(3,5),(4,2)],289),([(1,4),(3,5),(4,2)],488),([(1,4),(3,5),(4,2)],232),([(1,4),(3,5),(4,2)],360),([(1,4),(3,5),(4,2)],104)]
def specBlock4 : List CaseSpec := [
 CaseSpec.relaxed [3,3,1,3,3,1,4,1,1] 851 (q0 2 [0x41] 0 []),
 CaseSpec.relaxed [2,2,1,2,2,1,3,1,2] 147 (q0 2 [0x10] 0 []),
 CaseSpec.relaxed [2,2,2,1,1,1,2,2,3] 443 (q0 8 [0xe6e61066] 2 [0x201]),
 CaseSpec.relaxed [3,3,3,3,3,1,1,1,1] 485 (q0 2 [0x41] 0 []),
 CaseSpec.relaxed [2,2,2,2,2,1,1,1,2] 275 (q0 2 [0x10] 0 []),
 CaseSpec.relaxed [1,1,3,5,2,1,2,4,2] 170 (q0 2 [0x84] 0 []),
 CaseSpec.relaxed [1,2,3,5,1,1,2,3,2] 402 (q0 2 [0x81] 0 []),
 CaseSpec.relaxed [1,2,3,4,2,1,2,4,1] 1098 (q0 2 [0x41] 0 []),
 CaseSpec.relaxed [4,4,4,1,4,1,1,1,1] 318 (q0 2 [0x21] 0 []),
 CaseSpec.relaxed [3,3,3,1,3,1,1,1,3] 711 (q0 3 [0x210] 0 []),
 CaseSpec.relaxed [3,3,3,1,3,1,1,4,1] 1196 (q0 2 [0x21] 0 []),
 CaseSpec.relaxed [2,2,2,1,2,1,1,3,2] 804 (q0 2 [0x21] 0 [])]
set_option maxHeartbeats 0 in
theorem blockOk4 : q8 caseLit4 specBlock4 = true := by decide +kernel
def caseLit5 : List (Matching × Nat) := [([(1,4),(3,5),(4,2)],456),([(1,4),(3,5),(4,2)],328),([(1,4),(3,5),(4,2)],480),([(1,4),(3,5),(4,2)],224),([(1,4),(3,5),(4,2)],448),([(1,5)],738),([(1,5),(4,0)],992),([(1,5),(4,2)],992),([(1,5),(4,2)],960),([(1,5),(3,4),(4,2)],35),([(1,5),(3,4),(4,2)],98),([(1,5),(3,4),(4,2)],488)]
def specBlock5 : List CaseSpec := [
 CaseSpec.relaxed [3,4,4,1,4,3,1,1,1] 190 (q0 2 [0x21] 0 []),
 CaseSpec.relaxed [2,3,3,1,3,2,1,4,1] 909 (q0 3 [0x210] 0 []),
 CaseSpec.relaxed [3,3,3,3,3,1,1,1,1] 1236 (q0 2 [0x21] 0 []),
 CaseSpec.relaxed [2,2,2,3,2,1,1,1,2] 2581 (q0 3 [0x210] 0 []),
 CaseSpec.relaxed [2,3,3,2,3,2,1,1,1] 917 (q0 3 [0x210] 0 []),
 CaseSpec.perOpt [
  OptSpec.dag [(0,10),(2,10),(3,10),(4,8)] 1163 (q0 1 [0xf] 0 []) [],
  OptSpec.capBound [3,1,3,3,2,1,1,1,3,1,3] 1282 (q0 1 [0x4] 0 []),
  OptSpec.capBound [3,1,3,2,3,1,1,1,3,1,3] 1344 (q0 1 [0x3] 0 []),
  OptSpec.capBound [3,1,2,3,3,1,1,1,3,1,3] 1057 (q0 1 [0x2] 0 []),
  OptSpec.capBound [2,1,3,3,3,1,1,1,3,1,3] 41 (q0 1 [0x0] 0 [])],
 CaseSpec.perOpt [
  OptSpec.dag [] 381 (q0 4 [0xf103] 0 []) []],
 CaseSpec.perOpt [
  OptSpec.dag [] 1516 (q0 9 [0xee1f1f111] 2 [0x601]) []],
 CaseSpec.perOpt [
  OptSpec.dag [(1,5),(3,5),(4,5)] 997 (q0 12 [0xe0e1e1f11000] 3 [0x140201]) [],
  OptSpec.capBound [2,3,2,3,2,2,1,1,1,1] 800 (q0 1 [0x4] 0 []),
  OptSpec.capBound [2,3,2,2,3,2,1,1,1,1] 644 (q0 1 [0x3] 0 []),
  OptSpec.capBound [2,2,2,3,3,2,1,1,1,1] 800 (q0 1 [0x1] 0 [])],
 CaseSpec.relaxed [1,1,3,5,2,1,2,4,2] 171 (q0 2 [0x42] 0 []),
 CaseSpec.relaxed [2,1,2,4,2,1,1,4,2] 848 (q0 2 [0x82] 0 []),
 CaseSpec.perOpt [
  OptSpec.dag [] 383 (q0 8 [0xe2e2f022] 2 [0x201]) []]]
set_option maxHeartbeats 0 in
theorem blockOk5 : q8 caseLit5 specBlock5 = true := by decide +kernel
def caseLit6 : List (Matching × Nat) := [([(1,5),(3,4),(4,2)],360),([(1,5),(3,4),(4,2)],480),([(1,5),(2,1),(4,0)],305),([(1,5),(2,1),(4,0)],42),([(1,5),(2,1),(4,0)],60),([(1,5),(2,1),(4,0)],44),([(1,5),(2,1),(4,0)],56),([(1,5),(2,1),(4,0)],168),([(1,5),(2,1),(4,0)],304),([(1,5),(2,1),(4,0)],480),([(1,5),(2,1),(4,0)],352),([(1,5),(2,1),(4,0)],448)]
def specBlock6 : List CaseSpec := [
 CaseSpec.perOpt [
  OptSpec.dag [] 1467 (q0 9 [0xe2e2f1022] 2 [0x402]) [],
  OptSpec.dag [(7,4)] 1211 (q0 9 [0xe2e2ff122] 2 [0x402]) []],
 CaseSpec.perOpt [
  OptSpec.dag [] 1487 (q0 11 [0xe2e2fff0422] 2 [0x804]) []],
 CaseSpec.relaxed [1,3,3,3,1,1,4,3,1] 219 (q0 2 [0x21] 0 []),
 CaseSpec.relaxed [3,1,2,1,2,1,3,2,2] 239 (q0 4 [0x6420] 0 []),
 CaseSpec.perOpt [
  OptSpec.dag [] 255 (q0 5 [0xf7106] 0 []) [],
  OptSpec.dag [(0,8)] 255 (q0 7 [0xe1f1176] 1 [0x0]) []],
 CaseSpec.relaxed [3,2,1,1,2,1,2,2,2] 308 (q0 2 [0x71] 0 []),
 CaseSpec.relaxed [3,2,2,1,1,1,3,2,2] 789 (q0 2 [0x61] 0 []),
 CaseSpec.relaxed [3,2,2,1,2,1,3,1,2] 1035 (q0 2 [0x21] 0 []),
 CaseSpec.relaxed [2,2,2,2,1,1,3,2,1] 1232 (q0 2 [0x71] 0 []),
 CaseSpec.perOpt [
  OptSpec.dag [] 379 (q0 8 [0xe1e1f211] 2 [0x201]) []],
 CaseSpec.relaxed [2,2,2,2,2,1,1,2,1] 523 (q0 2 [0x10] 0 []),
 CaseSpec.relaxed [2,3,3,2,3,2,1,1,1] 203 (q0 2 [0x10] 0 [])]
set_option maxHeartbeats 0 in
theorem blockOk6 : q8 caseLit6 specBlock6 = true := by decide +kernel
def caseLit7 : List (Matching × Nat) := [([(1,5),(2,1),(4,2)],305),([(1,5),(2,1),(4,2)],417),([(1,5),(2,1),(4,2)],42),([(1,5),(2,1),(4,2)],290),([(1,5),(2,1),(4,2)],120),([(1,5),(2,1),(4,2)],56),([(1,5),(2,1),(4,2)],88),([(1,5),(2,1),(4,2)],232),([(1,5),(2,1),(4,2)],104),([(1,5),(2,1),(4,2)],168),([(1,5),(2,1),(4,2)],200),([(1,5),(2,1),(4,2)],368)]
def specBlock7 : List CaseSpec := [
 CaseSpec.relaxed [1,3,4,3,1,1,3,3,1] 235 (q0 2 [0x21] 0 []),
 CaseSpec.perOpt [
  OptSpec.dag [(2,6)] 381 (q0 4 [0xff21] 0 []) [],
  OptSpec.capBound [1,3,3,3,3,1,3,1,1] 295 (q0 2 [0x21] 0 [])],
 CaseSpec.relaxed [3,1,3,1,3,1,2,2,2] 220 (q0 2 [0x72] 0 []),
 CaseSpec.relaxed [2,1,3,2,2,1,2,2,1] 367 (q0 2 [0x74] 0 []),
 CaseSpec.perOpt [
  OptSpec.dag [] 957 (q0 8 [0xe11f7112] 1 [0x1]) [],
  OptSpec.dag [(0,8)] 1021 (q0 13 [0xe2e2e11f71122] 3 [0x140a01]) []],
 CaseSpec.relaxed [3,2,3,1,1,1,2,2,2] 616 (q0 2 [0x71] 0 []),
 CaseSpec.relaxed [3,3,3,1,1,2,1,2,3] 428 (q0 2 [0x72] 0 []),
 CaseSpec.perOpt [
  OptSpec.dag [] 765 (q0 12 [0xe2e2e11f1122] 3 [0x100800]) [],
  OptSpec.dag [(0,8)] 765 (q0 12 [0xe2e2e11f1122] 3 [0x100800]) [],
  OptSpec.dag [(4,8)] 765 (q0 12 [0xe2e2e11f1122] 3 [0x100800]) [],
  OptSpec.dag [(0,8),(4,8)] 733 (q0 11 [0xe1e1e1ff112] 3 [0x40000]) []],
 CaseSpec.relaxed [3,2,2,1,3,1,1,2,2] 1724 (q0 7 [0xe117112] 1 [0x0]),
 CaseSpec.relaxed [3,2,3,1,3,1,2,1,2] 1291 (q0 2 [0x21] 0 []),
 CaseSpec.perOpt [
  OptSpec.dag [(0,8),(1,5),(2,5),(4,5)] 445 (q0 7 [0xe11f112] 1 [0x0]) [],
  OptSpec.dag [(0,8),(1,5),(2,5),(4,8)] 428 (q0 2 [0xf2] 0 []) [],
  OptSpec.dag [(0,8),(1,5),(2,5),(4,5),(4,8)] 509 (q0 12 [0xe2e2e11f1122] 3 [0x100800]) [],
  OptSpec.capBound [3,3,3,1,2,2,1,1,3] 428 (q0 2 [0x42] 0 []),
  OptSpec.capBound [3,3,2,1,4,2,1,1,3] 386 (q0 1 [0x2] 0 []),
  OptSpec.capBound [3,2,3,1,4,2,1,1,3] 273 (q0 1 [0x1] 0 []),
  OptSpec.capBound [2,3,3,1,4,2,1,1,3] 145 (q0 1 [0x0] 0 [])],
 CaseSpec.perOpt [
  OptSpec.dag [] 2045 (q0 13 [0xe2e2e11f71122] 3 [0x140a01]) []]]
set_option maxHeartbeats 0 in
theorem blockOk7 : q8 caseLit7 specBlock7 = true := by decide +kernel
def caseLit8 : List (Matching × Nat) := [([(1,5),(2,1),(4,2)],304),([(1,5),(2,1),(4,2)],336),([(1,5),(2,1),(4,2)],480),([(1,5),(2,1),(4,2)],352),([(1,5),(2,1),(4,2)],416),([(1,5),(2,1),(4,2)],448),([(0,0),(1,5)],992),([(0,1),(3,4),(4,2)],49),([(0,1),(3,4),(4,2)],225),([(0,1),(3,4),(4,2)],97),([(0,1),(3,4),(4,2)],193),([(0,1),(3,4),(4,2)],58)]
def specBlock8 : List CaseSpec := [
 CaseSpec.relaxed [2,2,3,2,1,1,2,2,1] 1360 (q0 2 [0x71] 0 []),
 CaseSpec.relaxed [2,3,3,2,1,2,1,2,1] 920 (q0 2 [0x72] 0 []),
 CaseSpec.perOpt [
  OptSpec.dag [] 1401 (q0 11 [0xe1e1e1ff112] 3 [0x40000]) []],
 CaseSpec.relaxed [2,2,2,2,2,1,1,2,1] 1255 (q0 9 [0x321] 0 []),
 CaseSpec.relaxed [2,2,3,2,2,1,2,1,1] 2352 (q0 2 [0x41] 0 []),
 CaseSpec.perOpt [
  OptSpec.dag [(1,5),(2,5)] 1017 (q0 12 [0xe1e22f221114] 2 [0xa01]) [],
  OptSpec.dag [(1,5),(2,5),(4,5)] 895 (q0 26 [0x11002e2e0f100322,0xee2e0e0ee1] 8 [0x140a008000a01,0x1c05]) [],
  OptSpec.capBound [2,3,2,2,3,2,1,1,1] 776 (q0 1 [0x2] 0 []),
  OptSpec.capBound [2,2,3,2,3,2,1,1,1] 545 (q0 1 [0x1] 0 [])],
 CaseSpec.perOpt [
  OptSpec.dag [] 375 (q0 4 [0xf012] 0 []) []],
 CaseSpec.relaxed [1,2,3,3,1,1,2,2,4] 151 (q0 2 [0x21] 0 []),
 CaseSpec.perOpt [
  OptSpec.dag [] 367 (q0 9 [0xe2e2ff422] 2 [0x402]) [],
  OptSpec.dag [(3,8)] 367 (q0 9 [0xe2e2ff422] 2 [0x402]) [],
  OptSpec.dag [(8,1)] 363 (q0 4 [0xff42] 0 []) [],
  OptSpec.dag [(8,3)] 367 (q0 9 [0xe2e2ff422] 2 [0x402]) [],
  OptSpec.dag [(8,1),(8,3)] 363 (q0 4 [0xff42] 0 []) []],
 CaseSpec.relaxed [1,2,2,3,2,1,1,2,4] 39 (q0 2 [0x21] 0 []),
 CaseSpec.perOpt [
  OptSpec.dag [(1,5),(2,5),(4,5),(8,3)] 231 (q0 3 [0xf32] 0 []) [],
  OptSpec.dag [(1,5),(2,5),(4,5),(8,5)] 231 (q0 3 [0xf32] 0 []) [],
  OptSpec.dag [(1,5),(2,5),(4,5),(8,1),(8,5)] 231 (q0 3 [0xf32] 0 []) [],
  OptSpec.dag [(1,5),(2,5),(4,5),(8,3),(8,5)] 231 (q0 3 [0xf32] 0 []) [],
  OptSpec.dag [(1,5),(2,5),(4,5),(8,1),(8,3),(8,5)] 247 (q0 8 [0xe2e2f223] 2 [0x0]) [],
  OptSpec.capBound [1,3,3,3,3,2,1,1,2] 185 (q0 2 [0x82] 0 []),
  OptSpec.capBound [1,3,3,3,2,2,1,1,5] 224 (q0 1 [0x4] 0 []),
  OptSpec.capBound [1,3,2,3,3,2,1,1,5] 131 (q0 1 [0x2] 0 []),
  OptSpec.capBound [1,2,3,3,3,2,1,1,5] 131 (q0 1 [0x1] 0 [])],
 CaseSpec.perOpt [
  OptSpec.dag [(2,6)] 239 (q0 6 [0xfff072] 0 []) [],
  OptSpec.capBound [3,1,3,1,1,1,3,3,3] 101 (q0 1 [0x2] 0 [])]]
set_option maxHeartbeats 0 in
theorem blockOk8 : q8 caseLit8 specBlock8 = true := by decide +kernel
def caseLit9 : List (Matching × Nat) := [([(0,1),(3,4),(4,2)],354),([(0,1),(3,4),(4,2)],98),([(0,1),(3,4),(4,2)],56),([(0,1),(3,4),(4,2)],424),([(0,1),(3,4),(4,2)],168),([(0,1),(3,4),(4,2)],480),([(0,1),(3,4),(4,2)],448),([(0,1),(3,4),(4,2),(5,0)],9),([(0,1),(3,4),(4,2),(5,0)],33),([(0,1),(3,4),(4,2),(5,0)],138),([(0,1),(3,4),(4,2),(5,0)],50),([(0,1),(3,4),(4,2),(5,0)],208)]
def specBlock9 : List CaseSpec := [
 CaseSpec.perOpt [
  OptSpec.dag [] 1015 (q0 10 [0xe2e2f70422] 2 [0x603]) []],
 CaseSpec.relaxed [2,1,2,3,2,1,1,2,3] 27 (q0 2 [0x20] 0 []),
 CaseSpec.relaxed [2,2,3,1,1,1,2,2,3] 440 (q0 2 [0x72] 0 []),
 CaseSpec.relaxed [3,3,4,1,3,1,3,1,1] 343 (q0 2 [0x20] 0 []),
 CaseSpec.relaxed [2,2,3,1,2,1,2,1,3] 1099 (q0 2 [0x10] 0 []),
 CaseSpec.perOpt [
  OptSpec.dag [] 719 (q0 5 [0xfff02] 0 []) []],
 CaseSpec.relaxed [2,3,3,2,3,2,1,1,1] 331 (q0 2 [0x20] 0 []),
 CaseSpec.relaxed [1,2,2,1,3,2,2,3] 39 (q0 2 [0x21] 0 []),
 CaseSpec.relaxed [1,2,3,2,3,1,2,3] 279 (q0 2 [0x21] 0 []),
 CaseSpec.perOpt [
  OptSpec.dag [] 471 (q0 7 [0xff5f502] 0 []) []],
 CaseSpec.perOpt [
  OptSpec.dag [(2,3)] 231 (q0 3 [0xff0] 0 []) [],
  OptSpec.capBound [3,1,3,3,1,1,3,3] 197 (q0 1 [0x2] 0 [])],
 CaseSpec.relaxed [3,3,4,3,1,3,1,1] 231 (q0 2 [0x20] 0 [])]
set_option maxHeartbeats 0 in
theorem blockOk9 : q8 caseLit9 specBlock9 = true := by decide +kernel
def caseLit10 : List (Matching × Nat) := [([(0,1),(3,5),(4,2)],49),([(0,1),(3,5),(4,2)],225),([(0,1),(3,5),(4,2)],97),([(0,1),(3,5),(4,2)],161),([(0,1),(3,5),(4,2)],193),([(0,1),(3,5),(4,2)],354),([(0,1),(3,5),(4,2)],312),([(0,1),(3,5),(4,2)],56),([(0,1),(3,5),(4,2)],424),([(0,1),(3,5),(4,2)],168),([(0,1),(3,5),(4,2)],304),([(0,1),(3,5),(4,2)],480)]
def specBlock10 : List CaseSpec := [
 CaseSpec.relaxed [1,3,3,3,1,1,2,2,3] 151 (q0 2 [0x21] 0 []),
 CaseSpec.perOpt [
  OptSpec.dag [(1,8)] 373 (q0 4 [0xff42] 0 []) [],
  OptSpec.dag [(1,8),(3,8)] 501 (q0 5 [0xff452] 0 []) [],
  OptSpec.capBound [1,3,3,4,3,1,1,1,4] 279 (q0 2 [0x21] 0 [])],
 CaseSpec.relaxed [1,3,2,3,2,1,1,2,3] 815 (q0 7 [0x4144142] 0 []),
 CaseSpec.relaxed [1,3,3,3,2,1,2,1,3] 535 (q0 2 [0x21] 0 []),
 CaseSpec.perOpt [
  OptSpec.dag [(1,5),(1,8),(2,5),(4,5)] 207 (q0 3 [0xf32] 0 []) [],
  OptSpec.dag [(1,5),(1,8),(2,5),(3,8),(4,5)] 247 (q0 8 [0xe2e2f422] 2 [0x201]) [],
  OptSpec.dag [(1,5),(1,8),(2,5),(4,5),(8,5)] 207 (q0 3 [0xf32] 0 []) [],
  OptSpec.capBound [1,4,3,3,2,2,1,1,4] 196 (q0 1 [0x4] 0 []),
  OptSpec.capBound [1,4,2,3,3,2,1,1,4] 131 (q0 1 [0x2] 0 []),
  OptSpec.capBound [1,3,3,3,3,2,1,1,4] 151 (q0 2 [0x21] 0 [])],
 CaseSpec.perOpt [
  OptSpec.dag [] 1015 (q0 10 [0xe2e2f70422] 2 [0x603]) []],
 CaseSpec.perOpt [
  OptSpec.dag [(2,6)] 510 (q0 15 [0xe2e2fff7e2ff722] 3 [0x1c0402]) [],
  OptSpec.capBound [3,3,3,1,1,1,3,3,1] 226 (q0 1 [0x2] 0 [])],
 CaseSpec.relaxed [2,3,3,1,1,1,2,2,2] 440 (q0 2 [0x72] 0 []),
 CaseSpec.perOpt [
  OptSpec.dag [(2,6)] 766 (q0 15 [0xe2e2fff4e2ff422] 3 [0x1c0402]) [],
  OptSpec.capBound [3,3,3,1,3,1,3,1,1] 610 (q0 1 [0x2] 0 [])],
 CaseSpec.relaxed [2,3,3,1,2,1,2,1,2] 1208 (q0 2 [0x42] 0 []),
 CaseSpec.relaxed [2,2,3,2,1,1,2,2,1] 600 (q0 2 [0x71] 0 []),
 CaseSpec.perOpt [
  OptSpec.dag [] 1494 (q0 4 [0xff42] 0 []) []]]
set_option maxHeartbeats 0 in
theorem blockOk10 : q8 caseLit10 specBlock10 = true := by decide +kernel
def caseLit11 : List (Matching × Nat) := [([(0,1),(3,5),(4,2)],352),([(0,1),(3,5),(4,2)],416),([(0,1),(3,5),(4,2)],448),([(0,1),(3,5),(4,2),(5,0)],9),([(0,1),(3,5),(4,2),(5,0)],33),([(0,1),(3,5),(4,2),(5,0)],65),([(0,1),(3,5),(4,2),(5,0)],138),([(0,1),(3,5),(4,2),(5,0)],136),([(0,1),(3,5),(4,2),(5,0)],176),([(0,1),(3,5),(4,2),(5,0)],208),([(0,1),(3,5),(4,2),(5,0)],160),([(0,1),(3,5),(4,2),(5,0)],192)]
def specBlock11 : List CaseSpec := [
 CaseSpec.relaxed [2,2,2,2,2,1,1,2,1] 4016 (q0 7 [0xe474442] 1 [0x1]),
 CaseSpec.relaxed [2,2,3,2,2,1,2,1,1] 2136 (q0 2 [0x41] 0 []),
 CaseSpec.perOpt [
  OptSpec.dag [(2,5),(4,5)] 990 (q0 9 [0xe2f042221] 1 [0x3]) [],
  OptSpec.dag [(1,5),(2,5),(4,5)] 990 (q0 17 [0x2e2ff4f40e2f0422,0xe] 3 [0x240402]) [],
  OptSpec.capBound [2,3,3,2,2,2,1,1,1] 784 (q0 1 [0x4] 0 []),
  OptSpec.capBound [2,3,2,2,3,2,1,1,1] 642 (q0 1 [0x2] 0 [])],
 CaseSpec.relaxed [1,3,2,1,3,2,2,2] 780 (q0 2 [0x65] 0 []),
 CaseSpec.relaxed [1,3,3,2,3,1,2,2] 279 (q0 2 [0x21] 0 []),
 CaseSpec.relaxed [1,3,3,2,3,2,1,2] 279 (q0 2 [0x21] 0 []),
 CaseSpec.perOpt [
  OptSpec.dag [] 471 (q0 7 [0xff5f502] 0 []) []],
 CaseSpec.relaxed [2,2,2,1,2,2,2,1] 3120 (q0 2 [0x65] 0 []),
 CaseSpec.perOpt [
  OptSpec.dag [(2,3)] 483 (q0 3 [0xff0] 0 []) [],
  OptSpec.capBound [3,3,3,3,1,1,3,1] 418 (q0 1 [0x2] 0 [])],
 CaseSpec.perOpt [
  OptSpec.dag [(2,3)] 483 (q0 3 [0xff0] 0 []) [],
  OptSpec.capBound [3,3,3,3,1,3,1,1] 418 (q0 1 [0x2] 0 [])],
 CaseSpec.relaxed [2,2,3,2,2,1,2,1] 1112 (q0 2 [0x61] 0 []),
 CaseSpec.relaxed [2,2,3,2,2,2,1,1] 1112 (q0 2 [0x51] 0 [])]
set_option maxHeartbeats 0 in
theorem blockOk11 : q8 caseLit11 specBlock11 = true := by decide +kernel
def caseLit12 : List (Matching × Nat) := [([(0,1),(1,4),(4,2)],41),([(0,1),(1,4),(4,2)],225),([(0,1),(1,4),(4,2)],97),([(0,1),(1,4),(4,2)],161),([(0,1),(1,4),(4,2)],193),([(0,1),(1,4),(4,2)],58),([(0,1),(1,4),(4,2)],42),([(0,1),(1,4),(4,2)],418),([(0,1),(1,4),(4,2)],162),([(0,1),(1,4),(4,2)],368),([(0,1),(1,4),(4,2)],112),([(0,1),(1,4),(4,2)],480)]
def specBlock12 : List CaseSpec := [
 CaseSpec.relaxed [1,2,3,1,3,1,2,2,4] 217 (q0 2 [0x72] 0 []),
 CaseSpec.perOpt [
  OptSpec.dag [] 367 (q0 9 [0xe2e2ff322] 2 [0x402]) [],
  OptSpec.dag [(4,8)] 365 (q0 4 [0xff32] 0 []) [],
  OptSpec.dag [(8,1)] 367 (q0 9 [0xe2e2ff322] 2 [0x402]) [],
  OptSpec.dag [(8,4)] 365 (q0 4 [0xff32] 0 []) [],
  OptSpec.dag [(8,1),(8,4)] 365 (q0 4 [0xff32] 0 []) []],
 CaseSpec.perOpt [
  OptSpec.capBound [1,2,2,2,3,1,1,2,2] 419 (q0 3 [0x821] 0 []),
  OptSpec.capBound [1,2,2,2,2,1,1,2,4] 779 (q0 3 [0x421] 0 [])],
 CaseSpec.relaxed [1,2,3,2,3,1,2,1,4] 681 (q0 2 [0x32] 0 []),
 CaseSpec.perOpt [
  OptSpec.dag [(2,5),(3,5),(4,5),(8,1)] 235 (q0 3 [0xf21] 0 []) [],
  OptSpec.dag [(2,5),(3,5),(4,5),(8,5)] 235 (q0 3 [0xf21] 0 []) [],
  OptSpec.dag [(2,5),(3,5),(4,5),(4,8),(8,5)] 235 (q0 3 [0xf21] 0 []) [],
  OptSpec.dag [(2,5),(3,5),(4,5),(8,1),(8,5)] 235 (q0 3 [0xf21] 0 []) [],
  OptSpec.dag [(2,5),(3,5),(4,5),(8,4),(8,5)] 235 (q0 3 [0xf21] 0 []) [],
  OptSpec.dag [(2,5),(3,5),(4,5),(8,1),(8,4),(8,5)] 251 (q0 8 [0xe2e2f221] 2 [0x0]) [],
  OptSpec.capBound [1,2,3,3,4,2,1,1,2] 243 (q0 3 [0x821] 0 []),
  OptSpec.capBound [1,2,3,3,2,2,1,1,5] 137 (q0 1 [0x4] 0 []),
  OptSpec.capBound [1,2,3,2,4,2,1,1,5] 224 (q0 1 [0x3] 0 []),
  OptSpec.capBound [1,2,2,3,4,2,1,1,5] 131 (q0 1 [0x2] 0 [])],
 CaseSpec.perOpt [
  OptSpec.dag [(2,6)] 239 (q0 6 [0xfff072] 0 []) [],
  OptSpec.capBound [3,1,3,1,1,1,3,3,3] 101 (q0 1 [0x2] 0 [])],
 CaseSpec.relaxed [2,1,3,1,3,1,2,2,3] 440 (q0 2 [0x72] 0 []),
 CaseSpec.perOpt [
  OptSpec.dag [(2,6)] 359 (q0 3 [0xff0] 0 []) [],
  OptSpec.capBound [3,1,3,3,3,1,3,1,1] 325 (q0 1 [0x2] 0 [])],
 CaseSpec.relaxed [2,1,3,2,3,1,2,1,3] 1067 (q0 2 [0x20] 0 []),
 CaseSpec.relaxed [3,3,3,3,1,1,1,3,1] 391 (q0 2 [0x20] 0 []),
 CaseSpec.relaxed [2,2,2,2,1,1,1,2,3] 1035 (q0 2 [0x20] 0 []),
 CaseSpec.perOpt [
  OptSpec.dag [] 727 (q0 5 [0xff032] 0 []) []]]
set_option maxHeartbeats 0 in
theorem blockOk12 : q8 caseLit12 specBlock12 = true := by decide +kernel
def caseLit13 : List (Matching × Nat) := [([(0,1),(1,4),(4,2)],448),([(0,1),(1,4),(3,5)],353),([(0,1),(1,4),(3,5)],97),([(0,1),(1,4),(3,5)],321),([(0,1),(1,4),(3,5)],42),([(0,1),(1,4),(3,5)],290),([(0,1),(1,4),(3,5),(4,2)],49),([(0,1),(1,4),(3,5),(4,2)],17)]
def specBlock13 : List CaseSpec := [
 CaseSpec.relaxed [2,2,3,3,3,2,1,1,1] 395 (q0 2 [0x20] 0 []),
 CaseSpec.perOpt [
  OptSpec.dag [] 763 (q0 9 [0xe2e2f4322] 2 [0x402]) [],
  OptSpec.dag [(4,7)] 745 (q0 3 [0xf32] 0 []) [],
  OptSpec.dag [(7,4)] 731 (q0 5 [0xff342] 0 []) []],
 CaseSpec.relaxed [1,2,2,2,3,1,1,3,2] 847 (q0 2 [0x32] 0 []),
 CaseSpec.perOpt [
  OptSpec.dag [(2,5),(3,5),(4,5),(4,7),(7,5)] 363 (q0 2 [0xf2] 0 []) [],
  OptSpec.capBound [1,2,3,3,4,2,1,2,1] 361 (q0 2 [0x72] 0 []),
  OptSpec.capBound [1,2,3,3,3,2,1,4,1] 411 (q0 3 [0x421] 0 []),
  OptSpec.capBound [1,2,3,2,4,2,1,4,1] 392 (q0 1 [0x3] 0 []),
  OptSpec.capBound [1,2,2,3,4,2,1,4,1] 265 (q0 1 [0x2] 0 [])],
 CaseSpec.relaxed [2,1,2,1,4,1,2,4,2] 155 (q0 2 [0x20] 0 []),
 CaseSpec.relaxed [2,1,2,2,4,1,2,4,1] 1067 (q0 2 [0x20] 0 []),
 CaseSpec.perOpt [
  OptSpec.dag [(3,6)] 253 (q0 4 [0xff72] 0 []) [],
  OptSpec.capBound [1,3,3,3,1,1,3,3] 121 (q0 2 [0x32] 0 [])],
 CaseSpec.relaxed [1,2,3,4,1,2,3,2] 121 (q0 2 [0x72] 0 [])]
set_option maxHeartbeats 0 in
theorem blockOk13 : q8 caseLit13 specBlock13 = true := by decide +kernel
def caseLit14 : List (Matching × Nat) := [([(0,1),(1,4),(3,5),(4,2)],225)]
def specBlock14 : List CaseSpec := [
 CaseSpec.perOpt [
  OptSpec.dag [] 191 (q0 4 [0xfff3] 0 []) []]]
set_option maxHeartbeats 0 in
theorem blockOk14 : q8 caseLit14 specBlock14 = true := by decide +kernel
def caseLit15 : List (Matching × Nat) := [([(0,1),(1,4),(3,5),(4,2)],97)]
def specBlock15 : List CaseSpec := [
 CaseSpec.perOpt [
  OptSpec.dag [] 509 (q0 28 [0xff4ff43ff4fff432,0xff4fff4ff43f] 0 []) []]]
set_option maxHeartbeats 0 in
theorem blockOk15 : q8 caseLit15 specBlock15 = true := by decide +kernel
def caseLit16 : List (Matching × Nat) := [([(0,1),(1,4),(3,5),(4,2)],161),([(0,1),(1,4),(3,5),(4,2)],33)]
def specBlock16 : List CaseSpec := [
 CaseSpec.perOpt [
  OptSpec.dag [(3,6)] 349 (q0 2 [0xf2] 0 []) [],
  OptSpec.capBound [1,3,3,3,3,1,3,1] 313 (q0 2 [0x32] 0 [])],
 CaseSpec.relaxed [1,2,2,3,2,1,2,2] 761 (q0 8 [0xe2e24322] 2 [0x201])]
set_option maxHeartbeats 0 in
theorem blockOk16 : q8 caseLit16 specBlock16 = true := by decide +kernel
def caseLit17 : List (Matching × Nat) := [([(0,1),(1,4),(3,5),(4,2)],193)]
def specBlock17 : List CaseSpec := [
 CaseSpec.perOpt [
  OptSpec.dag [(2,5)] 125 (q0 3 [0xf43] 0 []) [],
  OptSpec.dag [(3,5)] 125 (q0 3 [0xf42] 0 []) [],
  OptSpec.dag [(2,5),(3,5)] 125 (q0 3 [0xff4] 0 []) [],
  OptSpec.dag [(2,5),(4,5)] 127 (q0 7 [0xe3e3f33] 2 [0x0]) [],
  OptSpec.dag [(3,5),(4,5)] 125 (q0 2 [0xf2] 0 []) [],
  OptSpec.dag [(2,5),(3,5),(4,5)] 125 (q0 1 [0xf] 0 []) [],
  OptSpec.capBound [1,3,3,3,4,3,1,1] 93 (q0 2 [0x32] 0 [])]]
set_option maxHeartbeats 0 in
theorem blockOk17 : q8 caseLit17 specBlock17 = true := by decide +kernel
def caseLit18 : List (Matching × Nat) := [([(0,1),(1,4),(3,5),(4,2)],65),([(0,1),(1,4),(3,5),(4,2)],129),([(0,1),(1,4),(3,5),(4,2)],38),([(0,1),(1,4),(3,5),(4,2)],50),([(0,1),(1,4),(3,5),(4,2)],18),([(0,1),(1,4),(3,5),(4,2)],162),([(0,1),(1,4),(3,5),(4,2)],34)]
def specBlock18 : List CaseSpec := [
 CaseSpec.perOpt [
  OptSpec.dag [(2,5),(3,5)] 911 (q0 3 [0xf41] 0 []) [],
  OptSpec.dag [(2,5),(3,5),(4,5)] 783 (q0 2 [0xf1] 0 []) [],
  OptSpec.capBound [1,2,3,2,3,2,1,2] 253 (q0 8 [0xe3e37233] 2 [0x201]),
  OptSpec.capBound [1,2,2,3,3,2,1,2] 479 (q0 9 [0xe2e273221] 2 [0x201])],
 CaseSpec.perOpt [
  OptSpec.dag [(2,5),(3,5),(3,6),(4,5)] 223 (q0 3 [0xf21] 0 []) [],
  OptSpec.dag [(2,5),(3,5),(3,6),(4,5),(6,5)] 223 (q0 3 [0xf21] 0 []) [],
  OptSpec.capBound [1,2,3,4,2,2,3,1] 185 (q0 2 [0x42] 0 []),
  OptSpec.capBound [1,2,3,3,3,2,3,1] 185 (q0 2 [0x32] 0 []),
  OptSpec.capBound [1,2,2,4,3,2,3,1] 137 (q0 1 [0x2] 0 [])],
 CaseSpec.perOpt [
  OptSpec.dag [] 127 (q0 9 [0xe3e3ff433] 2 [0x402]) [],
  OptSpec.dag [(3,6)] 247 (q0 4 [0xfff7] 0 []) []],
 CaseSpec.perOpt [
  OptSpec.dag [] 255 (q0 10 [0xe3e3ff7233] 2 [0x603]) [],
  OptSpec.dag [(3,6)] 255 (q0 26 [0xff7fff73f7fff732,0xff7f73ff7f] 0 []) []],
 CaseSpec.perOpt [
  OptSpec.dag [(2,5),(3,5),(3,6)] 207 (q0 2 [0xf0] 0 []) [],
  OptSpec.dag [(2,5),(3,5),(3,6),(6,5)] 207 (q0 2 [0xf0] 0 []) [],
  OptSpec.capBound [2,1,3,3,1,2,3,2] 79 (q0 2 [0x30] 0 []),
  OptSpec.capBound [2,1,2,4,1,2,3,2] 79 (q0 2 [0x20] 0 [])],
 CaseSpec.perOpt [
  OptSpec.dag [] 383 (q0 10 [0xe3e3ff4233] 2 [0x603]) [],
  OptSpec.dag [(3,6)] 351 (q0 4 [0xfff2] 0 []) []],
 CaseSpec.perOpt [
  OptSpec.dag [(3,6)] 1791 (q0 73 [0x7e7e7e7ff7732240,0x2ee7e7e7ff7732ff,0x72ee3ee3e3322e2e,0xe2ee2e2233e2e277,0xe3e37773e] 23 [0x1a0c068040001,0x40201028260a,0x1c0e0d87c3402,0x27158981c0e]) [0,1,2,3,4],
  OptSpec.capBound [2,1,2,2,2,1,2,2] 15 (q0 2 [0x30] 0 [])]]
set_option maxHeartbeats 0 in
theorem blockOk18 : q8 caseLit18 specBlock18 = true := by decide +kernel
def caseLit19 : List (Matching × Nat) := [([(0,1),(1,4),(3,5),(4,2)],130),([(0,1),(1,4),(3,5),(4,2)],100),([(0,1),(1,4),(3,5),(4,2)],36),([(0,1),(1,4),(3,5),(4,2)],68),([(0,1),(1,4),(3,5),(4,2)],104),([(0,1),(1,4),(3,5),(4,2)],40),([(0,1),(1,4),(3,5),(4,2)],48),([(0,1),(1,4),(3,5),(4,2)],224),([(0,1),(1,4),(3,5),(4,2)],96),([(0,1),(1,4),(3,5),(4,2)],160)]
def specBlock19 : List CaseSpec := [
 CaseSpec.perOpt [
  OptSpec.dag [(2,5),(3,5),(3,6)] 223 (q0 5 [0xff240] 0 []) [],
  OptSpec.dag [(2,5),(3,5),(3,6),(4,5)] 223 (q0 4 [0xff20] 0 []) [],
  OptSpec.dag [(2,5),(3,5),(3,6),(6,5)] 223 (q0 5 [0xff240] 0 []) [],
  OptSpec.dag [(2,5),(3,5),(3,6),(4,5),(6,5)] 223 (q0 4 [0xff20] 0 []) [],
  OptSpec.capBound [2,1,3,3,3,2,3,1] 143 (q0 2 [0x30] 0 []),
  OptSpec.capBound [2,1,2,4,3,2,3,1] 143 (q0 2 [0x20] 0 [])],
 CaseSpec.perOpt [
  OptSpec.dag [] 507 (q0 18 [0xfff7fff73f7ff734,0xf7] 0 []) []],
 CaseSpec.relaxed [2,2,1,3,2,1,2,2] 368 (q0 2 [0x74] 0 []),
 CaseSpec.perOpt [
  OptSpec.dag [(3,5),(4,5)] 463 (q0 4 [0xf710] 0 []) [],
  OptSpec.capBound [2,2,1,3,2,2,1,2] 120 (q0 2 [0x74] 0 []),
  OptSpec.capBound [2,2,1,2,3,2,1,2] 15 (q0 2 [0x30] 0 [])],
 CaseSpec.perOpt [
  OptSpec.dag [] 255 (q0 7 [0xf7ff724] 0 []) []],
 CaseSpec.relaxed [2,2,2,1,2,1,2,2] 111 (q0 4 [0x4210] 0 []),
 CaseSpec.relaxed [2,2,2,3,1,1,2,2] 480 (q0 2 [0x72] 0 []),
 CaseSpec.perOpt [
  OptSpec.dag [] 759 (q0 17 [0xf3fff3f32ff3f324,0xf] 0 []) []],
 CaseSpec.perOpt [
  OptSpec.dag [] 4083 (q0 42 [0x4222244e44222443,0xe4ee2e2f72ff722e,0xe4777444e4] 8 [0x1411070441402,0x3a15]) []],
 CaseSpec.relaxed [2,2,2,3,2,1,2,1] 1248 (q0 2 [0x42] 0 [])]
set_option maxHeartbeats 0 in
theorem blockOk19 : q8 caseLit19 specBlock19 = true := by decide +kernel
def caseLit20 : List (Matching × Nat) := [([(0,1),(1,4),(3,5),(4,2)],192),([(0,1),(1,5),(4,2)],41),([(0,1),(1,5),(4,2)],225),([(0,1),(1,5),(4,2)],97),([(0,1),(1,5),(4,2)],161),([(0,1),(1,5),(4,2)],193),([(0,1),(1,5),(4,2)],418),([(0,1),(1,5),(4,2)],312),([(0,1),(1,5),(4,2)],296),([(0,1),(1,5),(4,2)],368),([(0,1),(1,5),(4,2)],112),([(0,1),(1,5),(4,2)],480)]
def specBlock20 : List CaseSpec := [
 CaseSpec.perOpt [
  OptSpec.dag [(2,5),(4,5)] 447 (q0 10 [0xe3e3f02133] 2 [0x603]) [],
  OptSpec.dag [(3,5),(4,5)] 503 (q0 10 [0xe2e2f04322] 2 [0x603]) [],
  OptSpec.dag [(2,5),(3,5),(4,5)] 511 (q0 58 [0x33e301333f30124,0x23333301ee3e3f3f,0xff0ff023e3e3ef3f,0xeff02ffe20] 9 [0x3217050301400,0x303217]) [],
  OptSpec.capBound [2,2,3,3,2,2,1,1] 416 (q0 1 [0x4] 0 []),
  OptSpec.capBound [2,2,2,2,3,2,1,1] 278 (q0 2 [0x32] 0 [])],
 CaseSpec.relaxed [1,3,3,1,3,1,2,2,3] 217 (q0 2 [0x72] 0 []),
 CaseSpec.perOpt [
  OptSpec.dag [] 367 (q0 9 [0xe2e12f212] 2 [0x600]) [],
  OptSpec.dag [(1,8)] 381 (q0 9 [0xe2e2ff322] 2 [0x402]) [],
  OptSpec.dag [(4,8)] 367 (q0 9 [0xe2e12f212] 2 [0x600]) [],
  OptSpec.dag [(8,4)] 351 (q0 9 [0xe2e12f212] 2 [0x600]) [],
  OptSpec.dag [(1,8),(4,8)] 509 (q0 10 [0xe2e2ff3522] 2 [0x603]) []],
 CaseSpec.perOpt [
  OptSpec.dag [(1,8),(4,8)] 2029 (q0 18 [0xe2e3e7e7f7733322,0xe2] 5 [0x8040140201]) [],
  OptSpec.capBound [1,3,2,2,2,1,1,2,3] 919 (q0 4 [0x1432] 0 []),
  OptSpec.capBound [1,2,2,2,3,1,1,2,3] 261 (q0 1 [0x1] 0 [])],
 CaseSpec.relaxed [1,3,3,2,3,1,2,1,3] 535 (q0 2 [0x32] 0 []),
 CaseSpec.perOpt [
  OptSpec.dag [(1,8),(2,5),(3,5),(4,5)] 223 (q0 9 [0xe2e12f212] 2 [0x600]) [],
  OptSpec.dag [(1,8),(2,5),(3,5),(4,8)] 223 (q0 9 [0xe2e12f212] 2 [0x600]) [],
  OptSpec.dag [(1,8),(2,5),(3,5),(4,5),(4,8)] 253 (q0 9 [0xe2e2ff322] 2 [0x402]) [],
  OptSpec.capBound [1,3,3,3,2,2,1,1,4] 145 (q0 1 [0x4] 0 []),
  OptSpec.capBound [1,3,3,2,4,2,1,1,4] 196 (q0 1 [0x3] 0 []),
  OptSpec.capBound [1,3,2,3,4,2,1,1,4] 131 (q0 1 [0x2] 0 []),
  OptSpec.capBound [1,2,3,3,4,2,1,1,4] 69 (q0 1 [0x1] 0 [])],
 CaseSpec.perOpt [
  OptSpec.dag [(2,6)] 359 (q0 3 [0xff0] 0 []) [],
  OptSpec.capBound [3,1,3,3,3,1,3,1,1] 293 (q0 1 [0x2] 0 [])],
 CaseSpec.perOpt [
  OptSpec.dag [(2,6)] 507 (q0 4 [0xf072] 0 []) [],
  OptSpec.capBound [3,3,3,1,1,1,3,3,1] 226 (q0 1 [0x2] 0 [])],
 CaseSpec.perOpt [
  OptSpec.dag [(2,6)] 2035 (q0 14 [0xe7e7e2f0222771] 3 [0x140a02]) [],
  OptSpec.capBound [2,2,2,1,2,1,2,2,1] 267 (q0 2 [0x21] 0 [])],
 CaseSpec.perOpt [
  OptSpec.dag [] 2035 (q0 12 [0xe2e2ff7f7022] 2 [0xa05]) []],
 CaseSpec.relaxed [2,3,2,2,1,1,1,2,2] 1035 (q0 2 [0x20] 0 []),
 CaseSpec.perOpt [
  OptSpec.dag [] 1462 (q0 4 [0xff32] 0 []) []]]
set_option maxHeartbeats 0 in
theorem blockOk20 : q8 caseLit20 specBlock20 = true := by decide +kernel
def caseLit21 : List (Matching × Nat) := [([(0,1),(1,5),(4,2)],352),([(0,1),(1,5),(4,2)],416),([(0,1),(1,5),(4,2)],448),([(0,1),(1,5),(3,4)],353),([(0,1),(1,5),(3,4)],100),([(0,1),(1,5),(3,4),(4,2)],49)]
def specBlock21 : List CaseSpec := [
 CaseSpec.relaxed [2,2,2,2,2,1,1,2,1] 1819 (q0 9 [0x111111203] 0 []),
 CaseSpec.perOpt [
  OptSpec.dag [(2,6)] 2998 (q0 4 [0xf043] 0 []) [],
  OptSpec.capBound [2,2,2,2,2,1,2,1,1] 2136 (q0 2 [0x32] 0 [])],
 CaseSpec.perOpt [
  OptSpec.dag [(2,5),(3,5)] 1015 (q0 14 [0xe2f022e0f00341] 2 [0xa00]) [],
  OptSpec.dag [(2,5),(3,5),(4,5)] 959 (q0 25 [0x311e2e0e0f001322,0xe2e2e1e1e] 8 [0x1008018180000,0x1806]) [],
  OptSpec.capBound [2,2,3,2,3,2,1,1,1] 784 (q0 1 [0x3] 0 []),
  OptSpec.capBound [2,2,2,3,3,2,1,1,1] 642 (q0 1 [0x2] 0 [])],
 CaseSpec.perOpt [
  OptSpec.dag [] 695 (q0 5 [0xff142] 0 []) [],
  OptSpec.dag [(4,7)] 1019 (q0 12 [0xfff73ff73152] 0 []) [],
  OptSpec.dag [(7,4)] 695 (q0 5 [0xff142] 0 []) []],
 CaseSpec.relaxed [2,2,1,2,3,1,1,3,2] 1867 (q0 4 [0x8310] 0 []),
 CaseSpec.perOpt [
  OptSpec.dag [] 255 (q0 10 [0xe3e3ff7331] 2 [0x402]) [],
  OptSpec.dag [(3,6)] 255 (q0 13 [0xff7fff7fff731] 0 []) []]]
set_option maxHeartbeats 0 in
theorem blockOk21 : q8 caseLit21 specBlock21 = true := by decide +kernel
def caseLit22 : List (Matching × Nat) := [([(0,1),(1,5),(3,4),(4,2)],225)]
def specBlock22 : List CaseSpec := [
 CaseSpec.perOpt [
  OptSpec.dag [] 191 (q0 4 [0xfff3] 0 []) []]]
set_option maxHeartbeats 0 in
theorem blockOk22 : q8 caseLit22 specBlock22 = true := by decide +kernel
def caseLit23 : List (Matching × Nat) := [([(0,1),(1,5),(3,4),(4,2)],97)]
def specBlock23 : List CaseSpec := [
 CaseSpec.perOpt [
  OptSpec.dag [] 863 (q0 9 [0xfff3fff31] 0 []) []]]
set_option maxHeartbeats 0 in
theorem blockOk23 : q8 caseLit23 specBlock23 = true := by decide +kernel
def caseLit24 : List (Matching × Nat) := [([(0,1),(1,5),(3,4),(4,2)],161),([(0,1),(1,5),(3,4),(4,2)],33)]
def specBlock24 : List CaseSpec := [
 CaseSpec.perOpt [
  OptSpec.dag [] 383 (q0 12 [0xe3e3ff4f4133] 2 [0xa05]) [],
  OptSpec.dag [(3,6)] 349 (q0 1 [0xf] 0 []) []],
 CaseSpec.perOpt [
  OptSpec.dag [(3,6)] 2047 (q0 28 [0xe4ff744344433112,0xe1e1e3e3ee4e] 8 [0x40a048180c06,0x1c0e]) [],
  OptSpec.capBound [1,2,2,2,2,1,2,2] 71 (q0 2 [0x31] 0 [])]]
set_option maxHeartbeats 0 in
theorem blockOk24 : q8 caseLit24 specBlock24 = true := by decide +kernel
def caseLit25 : List (Matching × Nat) := [([(0,1),(1,5),(3,4),(4,2)],193)]
def specBlock25 : List CaseSpec := [
 CaseSpec.perOpt [
  OptSpec.dag [] 127 (q0 8 [0xe3e3f133] 2 [0x201]) [],
  OptSpec.dag [(2,5)] 127 (q0 8 [0xe3e3f133] 2 [0x201]) [],
  OptSpec.dag [(3,5)] 117 (q0 3 [0xff4] 0 []) [],
  OptSpec.dag [(4,5)] 127 (q0 8 [0xe3e3f133] 2 [0x201]) [],
  OptSpec.dag [(2,5),(3,5)] 127 (q0 10 [0xfff34ff341] 0 []) [],
  OptSpec.dag [(2,5),(4,5)] 127 (q0 8 [0xe3e3f133] 2 [0x201]) [],
  OptSpec.dag [(3,5),(4,5)] 109 (q0 1 [0xf] 0 []) [],
  OptSpec.dag [(2,5),(3,5),(4,5)] 119 (q0 3 [0xff1] 0 []) []]]
set_option maxHeartbeats 0 in
theorem blockOk25 : q8 caseLit25 specBlock25 = true := by decide +kernel
def caseLit26 : List (Matching × Nat) := [([(0,1),(1,5),(3,4),(4,2)],129),([(0,1),(1,5),(3,4),(4,2)],38),([(0,1),(1,5),(3,4),(4,2)],162),([(0,1),(1,5),(3,4),(4,2)],34),([(0,1),(1,5),(3,4),(4,2)],130),([(0,1),(1,5),(3,4),(4,2)],52)]
def specBlock26 : List CaseSpec := [
 CaseSpec.perOpt [
  OptSpec.dag [(2,5),(3,5),(3,6),(4,5)] 221 (q0 2 [0xf1] 0 []) [],
  OptSpec.dag [(2,5),(3,5),(3,6),(4,5),(6,5)] 221 (q0 2 [0xf1] 0 []) [],
  OptSpec.capBound [1,2,3,4,2,2,3,1] 167 (q0 2 [0x41] 0 []),
  OptSpec.capBound [1,2,3,3,3,2,3,1] 167 (q0 2 [0x31] 0 []),
  OptSpec.capBound [1,2,2,4,3,2,3,1] 145 (q0 1 [0x2] 0 [])],
 CaseSpec.perOpt [
  OptSpec.dag [] 127 (q0 9 [0xe3e3ff433] 2 [0x402]) [],
  OptSpec.dag [(3,6)] 119 (q0 1 [0xf] 0 []) []],
 CaseSpec.perOpt [
  OptSpec.dag [] 191 (q0 8 [0xe3e3f334] 2 [0x0]) [],
  OptSpec.dag [(3,6)] 191 (q0 5 [0xfff34] 0 []) []],
 CaseSpec.perOpt [
  OptSpec.dag [(3,6)] 1023 (q0 22 [0x3e33e3ff73332440,0xe4e4e3] 5 [0xb0580c0603]) [],
  OptSpec.capBound [2,1,2,2,2,1,2,2] 15 (q0 2 [0x30] 0 [])],
 CaseSpec.perOpt [
  OptSpec.dag [(2,5),(3,5),(3,6),(4,5)] 111 (q0 2 [0xf0] 0 []) [],
  OptSpec.dag [(2,5),(3,5),(3,6),(4,5),(6,5)] 111 (q0 2 [0xf0] 0 []) [],
  OptSpec.capBound [2,1,3,4,2,2,3,1] 84 (q0 1 [0x4] 0 []),
  OptSpec.capBound [2,1,3,3,3,2,3,1] 79 (q0 2 [0x30] 0 []),
  OptSpec.capBound [2,1,2,4,3,2,3,1] 79 (q0 2 [0x20] 0 [])],
 CaseSpec.perOpt [
  OptSpec.dag [] 255 (q0 10 [0xe3e3ff1337] 2 [0x402]) [],
  OptSpec.dag [(3,6)] 251 (q0 2 [0xf7] 0 []) []]]
set_option maxHeartbeats 0 in
theorem blockOk26 : q8 caseLit26 specBlock26 = true := by decide +kernel
def caseLit27 : List (Matching × Nat) := [([(0,1),(1,5),(3,4),(4,2)],100)]
def specBlock27 : List CaseSpec := [
 CaseSpec.perOpt [
  OptSpec.dag [] 1021 (q0 82 [0xff1fff14ffff1437,0xfff41fff1fff143e,0xff143ffff14fff4f,0x1ffff1eff1fff14f,0xff1fff1fff14ffff,0xef] 3 [0xe03e02]) []]]
set_option maxHeartbeats 0 in
theorem blockOk27 : q8 caseLit27 specBlock27 = true := by decide +kernel
def caseLit28 : List (Matching × Nat) := [([(0,1),(1,5),(3,4),(4,2)],36),([(0,1),(1,5),(3,4),(4,2)],68),([(0,1),(1,5),(3,4),(4,2)],104),([(0,1),(1,5),(3,4),(4,2)],40),([(0,1),(1,5),(3,4),(4,2)],48),([(0,1),(1,5),(3,4),(4,2)],224),([(0,1),(1,5),(3,4),(4,2)],96),([(0,1),(1,5),(3,4),(4,2)],160),([(0,1),(1,5),(3,4),(4,2)],192),([(0,3),(3,4),(4,2)],41),([(0,3),(3,4),(4,2)],225),([(0,3),(3,4),(4,2)],193)]
def specBlock28 : List CaseSpec := [
 CaseSpec.perOpt [
  OptSpec.dag [(3,6)] 1971 (q0 8 [0xe7e7f770] 2 [0x0]) [],
  OptSpec.capBound [2,2,1,2,2,1,2,2] 39 (q0 2 [0x30] 0 [])],
 CaseSpec.relaxed [2,2,1,3,3,2,1,2] 479 (q0 8 [0xe1131170] 1 [0x0]),
 CaseSpec.perOpt [
  OptSpec.dag [] 255 (q0 5 [0xff741] 0 []) []],
 CaseSpec.relaxed [2,2,2,1,2,1,2,2] 319 (q0 3 [0x720] 0 []),
 CaseSpec.perOpt [
  OptSpec.dag [(3,6)] 1013 (q0 10 [0xe7e7ff3771] 2 [0x402]) [],
  OptSpec.capBound [2,2,2,2,1,1,2,2] 269 (q0 2 [0x31] 0 [])],
 CaseSpec.perOpt [
  OptSpec.dag [] 1023 (q0 67 [0xfff1e3ff1ff13347,0xf133ee3ee3efff13,0x3efff1fe3eff1fff,0x3eee3fee3eeefff1,0xeee] 20 [0x1405078081402,0x42180b0582e16,0x36280c0744c17,0x5021]) []],
 CaseSpec.perOpt [
  OptSpec.dag [] 4095 (q0 115 [0x7e33303027711144,0xe4e1ee7e73303302,0x3ee7e7e333772011,0xe33777e733772333,0x320277e1e7e7ef37,0x3307ee02e7f3e033,0x4e1e1ee7ee7eee23,0xe4e] 31 [0x2c130383c0e05,0x32250d068341b,0x6e051a0ac5c2b,0x6e3e128b81c09,0x2c4b1a0f88247,0x4f]) []],
 CaseSpec.perOpt [
  OptSpec.dag [(3,6)] 1399 (q0 9 [0xff1ff1042] 0 []) [],
  OptSpec.capBound [2,2,2,2,2,1,2,1] 1094 (q0 2 [0x32] 0 [])],
 CaseSpec.perOpt [
  OptSpec.dag [(2,5),(4,5)] 447 (q0 13 [0xe3e3e11f11033] 3 [0x140a00]) [],
  OptSpec.dag [(3,5),(4,5)] 503 (q0 8 [0xf03f3412] 0 []) [],
  OptSpec.dag [(2,5),(3,5),(4,5)] 511 (q0 51 [0x3e3ef3f333330411,0x3ef33e33f3304e1e,0x1efff3f30ff3ee3e,0xe1e] 12 [0x1c0d0580c0a03,0x440b0c8481a12]) [],
  OptSpec.capBound [2,2,3,3,2,2,1,1] 400 (q0 1 [0x4] 0 []),
  OptSpec.capBound [2,2,2,2,3,2,1,1] 294 (q0 2 [0x32] 0 [])],
 CaseSpec.relaxed [1,2,3,1,2,1,2,2,3] 174 (q0 2 [0x21] 0 []),
 CaseSpec.perOpt [
  OptSpec.dag [] 478 (q0 9 [0xe2e2ff422] 2 [0x402]) [],
  OptSpec.dag [(8,1)] 470 (q0 4 [0xff42] 0 []) [],
  OptSpec.dag [(8,3)] 462 (q0 2 [0xf2] 0 []) [],
  OptSpec.dag [(8,1),(8,3)] 470 (q0 4 [0xff42] 0 []) []],
 CaseSpec.perOpt [
  OptSpec.dag [(1,5),(2,5),(4,5),(8,3)] 227 (q0 1 [0xf] 0 []) [],
  OptSpec.dag [(1,5),(2,5),(4,5),(8,5)] 247 (q0 8 [0xe2e2f223] 2 [0x0]) [],
  OptSpec.dag [(1,5),(2,5),(4,5),(8,1),(8,5)] 231 (q0 3 [0xf32] 0 []) [],
  OptSpec.dag [(1,5),(2,5),(4,5),(8,3),(8,5)] 231 (q0 3 [0xf32] 0 []) [],
  OptSpec.dag [(1,5),(2,5),(4,5),(8,1),(8,3),(8,5)] 247 (q0 8 [0xe2e2f223] 2 [0x0]) [],
  OptSpec.capBound [1,3,3,2,3,2,1,1,2] 245 (q0 3 [0x832] 0 []),
  OptSpec.capBound [1,3,3,2,2,2,1,1,5] 193 (q0 1 [0x4] 0 []),
  OptSpec.capBound [1,3,2,2,3,2,1,1,5] 35 (q0 1 [0x2] 0 []),
  OptSpec.capBound [1,2,3,2,3,2,1,1,5] 35 (q0 1 [0x1] 0 [])]]
set_option maxHeartbeats 0 in
theorem blockOk28 : q8 caseLit28 specBlock28 = true := by decide +kernel
def caseLit29 : List (Matching × Nat) := [([(0,3),(3,4),(4,2)],58),([(0,3),(3,4),(4,2)],298),([(0,3),(3,4),(4,2)],354),([(0,3),(3,4),(4,2)],98),([(0,3),(3,4),(4,2)],56),([(0,3),(3,4),(4,2)],296),([(0,3),(3,4),(4,2)],176),([(0,3),(3,4),(4,2)],480),([(0,3),(3,4),(4,2)],224),([(0,3),(3,4),(4,2)],416),([(0,3),(3,4),(4,2)],448),([(0,3),(3,5)],225)]
def specBlock29 : List CaseSpec := [
 CaseSpec.perOpt [
  OptSpec.dag [(2,6)] 223 (q0 11 [0xe0e0ef0f002] 3 [0x400]) [],
  OptSpec.capBound [3,1,3,1,1,1,3,3,3] 201 (q0 1 [0x2] 0 [])],
 CaseSpec.relaxed [3,1,4,1,3,1,3,3,1] 347 (q0 2 [0x20] 0 []),
 CaseSpec.relaxed [3,1,3,3,3,1,1,3,1] 299 (q0 2 [0x20] 0 []),
 CaseSpec.relaxed [2,1,2,2,2,1,1,2,3] 688 (q0 2 [0x72] 0 []),
 CaseSpec.relaxed [2,2,3,1,1,1,2,2,3] 880 (q0 2 [0x72] 0 []),
 CaseSpec.relaxed [2,2,3,1,2,1,2,2,1] 1094 (q0 2 [0x40] 0 []),
 CaseSpec.relaxed [2,2,3,2,1,1,2,1,4] 787 (q0 2 [0x10] 0 []),
 CaseSpec.perOpt [
  OptSpec.dag [] 955 (q0 9 [0xe2e2ff022] 2 [0x402]) []],
 CaseSpec.relaxed [2,2,2,2,2,1,1,1,4] 547 (q0 2 [0x21] 0 []),
 CaseSpec.relaxed [2,2,3,2,2,1,2,1,1] 1299 (q0 2 [0x10] 0 []),
 CaseSpec.relaxed [2,3,3,2,3,2,1,1,1] 403 (q0 2 [0x20] 0 []),
 CaseSpec.perOpt [
  OptSpec.dag [(1,9),(3,9),(4,8)] 942 (q0 5 [0xff142] 0 []) [],
  OptSpec.capBound [1,3,2,3,2,1,1,1,3,3] 522 (q0 1 [0x4] 0 []),
  OptSpec.capBound [1,3,2,2,3,1,1,1,3,3] 134 (q0 1 [0x3] 0 []),
  OptSpec.capBound [1,2,2,3,3,1,1,1,3,3] 522 (q0 1 [0x1] 0 [])]]
set_option maxHeartbeats 0 in
theorem blockOk29 : q8 caseLit29 specBlock29 = true := by decide +kernel
def caseLit30 : List (Matching × Nat) := [([(0,3),(3,5)],992),([(0,3),(3,5)],736),([(0,3),(3,5),(5,4)],193),([(0,3),(3,5),(5,4)],452),([(0,3),(3,5),(5,4)],196),([(0,3),(3,5),(4,2)],41),([(0,3),(3,5),(4,2)],225),([(0,3),(3,5),(4,2)],97),([(0,3),(3,5),(4,2)],161)]
def specBlock30 : List CaseSpec := [
 CaseSpec.relaxed [3,3,3,3,3,1,1,1,1,1] 987 (q0 5 [0x13] 0 []),
 CaseSpec.relaxed [2,2,2,2,3,1,1,1,3,1] 5223 (q0 7 [0x1011013] 0 []),
 CaseSpec.perOpt [
  OptSpec.dag [(1,2),(4,2),(5,8)] 439 (q0 5 [0xff153] 0 []) [],
  OptSpec.capBound [1,3,2,2,3,2,1,1,2] 261 (q0 1 [0x5] 0 []),
  OptSpec.capBound [1,3,2,2,2,3,1,1,2] 131 (q0 1 [0x4] 0 []),
  OptSpec.capBound [1,2,2,2,3,3,1,1,2] 75 (q0 2 [0x81] 0 [])],
 CaseSpec.perOpt [
  OptSpec.dag [] 491 (q0 4 [0xf014] 0 []) []],
 CaseSpec.relaxed [2,2,1,2,2,3,1,1,2] 3127 (q0 7 [0x1011014] 0 []),
 CaseSpec.relaxed [1,3,3,1,4,1,2,2,2] 342 (q0 2 [0x72] 0 []),
 CaseSpec.perOpt [
  OptSpec.dag [] 478 (q0 9 [0xe2e2ff122] 2 [0x402]) [],
  OptSpec.dag [(1,8)] 475 (q0 3 [0xf20] 0 []) [],
  OptSpec.dag [(4,8)] 462 (q0 4 [0xff12] 0 []) [],
  OptSpec.dag [(8,3)] 414 (q0 4 [0xff12] 0 []) [],
  OptSpec.dag [(1,8),(4,8)] 474 (q0 2 [0xf2] 0 []) []],
 CaseSpec.perOpt [
  OptSpec.dag [(1,8),(4,7)] 1934 (q0 7 [0xe2e2f22] 2 [0x0]) [],
  OptSpec.dag [(1,8),(4,8)] 1950 (q0 13 [0xe2e2ff7ff7122] 2 [0xc06]) [],
  OptSpec.dag [(1,8),(4,7),(4,8)] 1978 (q0 9 [0xe2e2f7322] 2 [0x402]) [],
  OptSpec.capBound [1,3,2,2,2,1,1,2,3] 1034 (q0 1 [0x4] 0 []),
  OptSpec.capBound [1,2,2,2,4,1,1,2,3] 78 (q0 2 [0x21] 0 [])],
 CaseSpec.perOpt [
  OptSpec.dag [(1,8),(2,6)] 974 (q0 5 [0xff142] 0 []) [],
  OptSpec.dag [(1,8),(2,6),(4,8)] 462 (q0 4 [0xff12] 0 []) [],
  OptSpec.capBound [1,3,2,2,3,1,2,1,3] 262 (q0 1 [0x2] 0 []),
  OptSpec.capBound [1,2,3,2,3,1,2,1,3] 262 (q0 1 [0x1] 0 [])]]
set_option maxHeartbeats 0 in
theorem blockOk30 : q8 caseLit30 specBlock30 = true := by decide +kernel
def caseLit31 : List (Matching × Nat) := [([(0,3),(3,5),(4,2)],193)]
def specBlock31 : List CaseSpec := [
 CaseSpec.perOpt [
  OptSpec.capBound [1,4,3,2,2,2,1,1,4] 133 (q0 1 [0x4] 0 []),
  OptSpec.capBound [1,4,2,2,4,2,1,1,4] 67 (q0 1 [0x2] 0 []),
  OptSpec.capBound [1,2,3,2,4,2,1,1,4] 67 (q0 1 [0x1] 0 []),
  OptSpec.dag [(1,5),(2,5),(4,5)] 239 (q0 9 [0xe2e2f1322] 2 [0x402]) [],
  OptSpec.dag [(1,5),(2,5),(4,8)] 231 (q0 4 [0xff12] 0 []) [],
  OptSpec.dag [(1,8),(2,5),(4,5)] 207 (q0 4 [0xf132] 0 []) [],
  OptSpec.dag [(1,8),(2,5),(4,8)] 231 (q0 4 [0xff12] 0 []) [],
  OptSpec.dag [(1,5),(1,8),(2,5),(4,5)] 239 (q0 8 [0xe2e2f223] 2 [0x0]) [],
  OptSpec.dag [(1,5),(1,8),(2,5),(4,8)] 231 (q0 2 [0xf2] 0 []) [],
  OptSpec.dag [(1,5),(2,5),(4,5),(4,8)] 239 (q0 9 [0xe2e2f1322] 2 [0x402]) [],
  OptSpec.dag [(1,5),(2,5),(4,5),(8,3)] 207 (q0 4 [0xf132] 0 []) [],
  OptSpec.dag [(1,5),(2,5),(4,5),(8,5)] 239 (q0 9 [0xe2e2f1322] 2 [0x402]) [],
  OptSpec.dag [(1,8),(2,5),(4,5),(4,8)] 239 (q0 9 [0xe2e2f1322] 2 [0x402]) [],
  OptSpec.dag [(1,5),(1,8),(2,5),(4,5),(4,8)] 239 (q0 8 [0xe2e2f223] 2 [0x0]) [],
  OptSpec.dag [(1,5),(1,8),(2,5),(4,5),(8,5)] 239 (q0 8 [0xe2e2f223] 2 [0x0]) [],
  OptSpec.dag [(1,5),(2,5),(4,5),(4,8),(8,5)] 239 (q0 9 [0xe2e2f1322] 2 [0x402]) [],
  OptSpec.dag [(1,5),(2,5),(4,5),(8,3),(8,5)] 239 (q0 9 [0xe2e2f1322] 2 [0x402]) [],
  OptSpec.dag [(1,5),(1,8),(2,5),(4,5),(4,8),(8,5)] 237 (q0 3 [0xf32] 0 []) []]]
set_option maxHeartbeats 0 in
theorem blockOk31 : q8 caseLit31 specBlock31 = true := by decide +kernel
def caseLit32 : List (Matching × Nat) := [([(0,3),(3,5),(4,2)],298),([(0,3),(3,5),(4,2)],354),([(0,3),(3,5),(4,2)],98),([(0,3),(3,5),(4,2)],312),([(0,3),(3,5),(4,2)],56),([(0,3),(3,5),(4,2)],296),([(0,3),(3,5),(4,2)],432),([(0,3),(3,5),(4,2)],176),([(0,3),(3,5),(4,2)],480),([(0,3),(3,5),(4,2)],224),([(0,3),(3,5),(4,2)],352),([(0,3),(3,5),(4,2)],416)]
def specBlock32 : List CaseSpec := [
 CaseSpec.perOpt [
  OptSpec.dag [(2,6)] 493 (q0 3 [0xf20] 0 []) [],
  OptSpec.dag [(2,6),(4,7)] 493 (q0 3 [0xf20] 0 []) [],
  OptSpec.capBound [3,1,3,1,4,1,3,3,1] 201 (q0 1 [0x2] 0 [])],
 CaseSpec.perOpt [
  OptSpec.dag [] 925 (q0 3 [0xf20] 0 []) [],
  OptSpec.dag [(4,7)] 925 (q0 3 [0xf20] 0 []) []],
 CaseSpec.relaxed [2,1,2,2,4,1,1,2,3] 688 (q0 2 [0x72] 0 []),
 CaseSpec.perOpt [
  OptSpec.dag [(2,6)] 510 (q0 11 [0xe2e2ef2f220] 3 [0x80000]) [],
  OptSpec.capBound [3,3,3,1,1,1,3,3,1] 450 (q0 1 [0x2] 0 [])],
 CaseSpec.relaxed [2,3,3,1,1,1,2,2,2] 880 (q0 2 [0x72] 0 []),
 CaseSpec.perOpt [
  OptSpec.dag [(2,6)] 3962 (q0 10 [0xe2ff122270] 1 [0x3]) [],
  OptSpec.dag [(2,6),(4,7)] 3962 (q0 10 [0xe2ff122270] 1 [0x3]) [],
  OptSpec.capBound [2,2,2,1,3,1,2,2,1] 1360 (q0 2 [0x72] 0 [])],
 CaseSpec.perOpt [
  OptSpec.dag [(2,6)] 495 (q0 4 [0xf021] 0 []) [],
  OptSpec.capBound [3,3,3,3,1,1,3,1,1] 395 (q0 2 [0x21] 0 [])],
 CaseSpec.relaxed [2,3,3,2,1,1,2,1,3] 787 (q0 2 [0x10] 0 []),
 CaseSpec.perOpt [
  OptSpec.dag [] 1886 (q0 18 [0xe2ffff0e2ffff022,0xe2] 3 [0x280804]) []],
 CaseSpec.perOpt [
  OptSpec.dag [(1,8),(4,8)] 3806 (q0 14 [0xe2e2e0e0f00223] 4 [0x20100000]) [],
  OptSpec.capBound [2,3,2,2,2,1,1,1,3] 3271 (q0 4 [0x4032] 0 []),
  OptSpec.capBound [2,2,2,2,3,1,1,1,3] 1059 (q0 2 [0x21] 0 [])],
 CaseSpec.relaxed [2,2,2,2,3,1,1,2,1] 7306 (q0 3 [0x320] 0 []),
 CaseSpec.relaxed [2,2,3,2,2,1,2,1,1] 1866 (q0 3 [0x320] 0 [])]
set_option maxHeartbeats 0 in
theorem blockOk32 : q8 caseLit32 specBlock32 = true := by decide +kernel
def caseLit33 : List (Matching × Nat) := [([(0,3),(3,5),(4,2)],448),([(0,3),(2,4),(4,2)],41),([(0,3),(2,4),(4,2)],225),([(0,3),(2,4),(4,2)],193),([(0,3),(2,4),(4,2)],58),([(0,3),(2,4),(4,2)],42),([(0,3),(2,4),(4,2)],162),([(0,3),(2,4),(4,2)],312),([(0,3),(2,4),(4,2)],296),([(0,3),(2,4),(4,2)],368),([(0,3),(2,4),(4,2)],112),([(0,3),(2,4),(4,2)],480)]
def specBlock33 : List CaseSpec := [
 CaseSpec.perOpt [
  OptSpec.dag [(2,5),(4,5)] 1625 (q0 3 [0xf31] 0 []) [],
  OptSpec.dag [(1,5),(2,5),(4,5)] 1864 (q0 2 [0xf3] 0 []) [],
  OptSpec.capBound [2,3,3,2,2,2,1,1,1] 1895 (q0 6 [0x432] 0 []),
  OptSpec.capBound [2,3,2,2,3,2,1,1,1] 770 (q0 1 [0x2] 0 [])],
 CaseSpec.relaxed [1,2,3,1,2,1,2,2,3] 894 (q0 2 [0x74] 0 []),
 CaseSpec.perOpt [
  OptSpec.dag [] 446 (q0 9 [0xe2e2ff122] 2 [0x402]) [],
  OptSpec.dag [(8,3)] 442 (q0 2 [0xf2] 0 []) [],
  OptSpec.dag [(8,4)] 430 (q0 4 [0xff12] 0 []) [],
  OptSpec.dag [(8,3),(8,4)] 430 (q0 4 [0xff12] 0 []) []],
 CaseSpec.perOpt [
  OptSpec.dag [(1,5),(2,5),(4,5),(8,3)] 197 (q0 1 [0xf] 0 []) [],
  OptSpec.dag [(1,5),(2,5),(4,5),(8,5)] 253 (q0 8 [0xe2e2f223] 2 [0x0]) [],
  OptSpec.dag [(1,5),(2,5),(4,5),(8,3),(8,5)] 221 (q0 3 [0xf32] 0 []) [],
  OptSpec.dag [(1,5),(2,5),(4,5),(8,4),(8,5)] 215 (q0 4 [0xff12] 0 []) [],
  OptSpec.dag [(1,5),(2,5),(4,5),(8,3),(8,4),(8,5)] 253 (q0 8 [0xe2e2f223] 2 [0x0]) [],
  OptSpec.capBound [1,3,3,2,3,2,1,1,2] 167 (q0 2 [0x82] 0 []),
  OptSpec.capBound [1,3,3,2,2,2,1,1,5] 145 (q0 1 [0x4] 0 []),
  OptSpec.capBound [1,3,2,2,3,2,1,1,5] 131 (q0 1 [0x2] 0 []),
  OptSpec.capBound [1,2,3,2,3,2,1,1,5] 69 (q0 1 [0x1] 0 [])],
 CaseSpec.perOpt [
  OptSpec.dag [(2,6)] 223 (q0 11 [0xe0e0ef0f002] 3 [0x80000]) [],
  OptSpec.capBound [3,1,3,1,1,1,3,3,3] 201 (q0 1 [0x2] 0 [])],
 CaseSpec.relaxed [2,1,3,1,2,1,2,2,3] 307 (q0 2 [0x20] 0 []),
 CaseSpec.relaxed [2,1,3,2,2,1,2,1,4] 595 (q0 2 [0x20] 0 []),
 CaseSpec.relaxed [3,3,4,1,1,1,3,3,1] 459 (q0 2 [0x20] 0 []),
 CaseSpec.relaxed [2,2,3,1,2,1,2,2,1] 275 (q0 2 [0x10] 0 []),
 CaseSpec.relaxed [3,3,3,3,1,1,1,3,1] 587 (q0 2 [0x20] 0 []),
 CaseSpec.relaxed [2,2,2,2,1,1,1,2,3] 2067 (q0 2 [0x20] 0 []),
 CaseSpec.perOpt [
  OptSpec.dag [] 927 (q0 9 [0xe0e0f0012] 2 [0x0]) []]]
set_option maxHeartbeats 0 in
theorem blockOk33 : q8 caseLit33 specBlock33 = true := by decide +kernel
def caseLit34 : List (Matching × Nat) := [([(0,3),(2,4),(4,2)],224),([(0,3),(2,4),(4,2)],416),([(0,3),(2,4),(4,2)],448)]
def specBlock34 : List CaseSpec := [
 CaseSpec.relaxed [2,2,2,2,2,1,1,1,4] 2310 (q0 2 [0x42] 0 []),
 CaseSpec.relaxed [2,2,3,2,2,1,2,1,1] 275 (q0 2 [0x10] 0 []),
 CaseSpec.relaxed [2,3,3,2,3,2,1,1,1] 659 (q0 2 [0x20] 0 [])]
set_option maxHeartbeats 0 in
theorem blockOk34 : q8 caseLit34 specBlock34 = true := by decide +kernel
theorem coverNil : ∀ c ∈ ([] : List (List (Matching × Nat))).flatten,∃ s : CaseSpec,s.check c = true := by
 intro c h;cases h
theorem qB {b : List (Matching × Nat)} {bs : List (List (Matching × Nat))}
 (hb : ∀ c ∈ b,∃ s : CaseSpec,s.check c = true)
 (hbs : ∀ c ∈ bs.flatten,∃ s : CaseSpec,s.check c = true) :
   ∀ c ∈ (b :: bs).flatten,∃ s : CaseSpec,s.check c = true := by
 intro c hc;simp only [List.flatten_cons,List.mem_append] at hc
 exact hc.elim (hb c) (hbs c)
set_option maxHeartbeats 0 in
theorem caseBlocksCover : producerCases18 = [caseLit0,caseLit1,caseLit2,caseLit3,caseLit4,caseLit5,caseLit6,caseLit7,caseLit8,caseLit9,caseLit10,caseLit11,caseLit12,caseLit13,caseLit14,caseLit15,caseLit16,caseLit17,caseLit18,caseLit19,caseLit20,caseLit21,caseLit22,caseLit23,caseLit24,caseLit25,caseLit26,caseLit27,caseLit28,caseLit29,caseLit30,caseLit31,caseLit32,caseLit33,caseLit34].flatten := by decide +kernel
theorem allCasesHaveSpec {c : Matching × Nat} (hc : c ∈ producerCases18) :
   ∃ s : CaseSpec,s.check c = true := by
 rw [caseBlocksCover] at hc
 exact (qB (fun _ h => q1 blockOk0 h) (qB (fun _ h => q1 blockOk1 h) (qB (fun _ h => q1 blockOk2 h) (qB (fun _ h => q1 blockOk3 h) (qB (fun _ h => q1 blockOk4 h) (qB (fun _ h => q1 blockOk5 h) (qB (fun _ h => q1 blockOk6 h) (qB (fun _ h => q1 blockOk7 h) (qB (fun _ h => q1 blockOk8 h) (qB (fun _ h => q1 blockOk9 h) (qB (fun _ h => q1 blockOk10 h) (qB (fun _ h => q1 blockOk11 h) (qB (fun _ h => q1 blockOk12 h) (qB (fun _ h => q1 blockOk13 h) (qB (fun _ h => q1 blockOk14 h) (qB (fun _ h => q1 blockOk15 h) (qB (fun _ h => q1 blockOk16 h) (qB (fun _ h => q1 blockOk17 h) (qB (fun _ h => q1 blockOk18 h) (qB (fun _ h => q1 blockOk19 h) (qB (fun _ h => q1 blockOk20 h) (qB (fun _ h => q1 blockOk21 h) (qB (fun _ h => q1 blockOk22 h) (qB (fun _ h => q1 blockOk23 h) (qB (fun _ h => q1 blockOk24 h) (qB (fun _ h => q1 blockOk25 h) (qB (fun _ h => q1 blockOk26 h) (qB (fun _ h => q1 blockOk27 h) (qB (fun _ h => q1 blockOk28 h) (qB (fun _ h => q1 blockOk29 h) (qB (fun _ h => q1 blockOk30 h) (qB (fun _ h => q1 blockOk31 h) (qB (fun _ h => q1 blockOk32 h) (qB (fun _ h => q1 blockOk33 h) (qB (fun _ h => q1 blockOk34 h) coverNil))))))))))))))))))))))))))))))))))) c hc
theorem noSmall {N : Nat} {D : OrderedCircuit N} {S : D.Sparse}
 (K : Realization S) (bound : S.excess <= 6)
   (mem : (K.matching,K.numbered.unbranchMask) ∈ producerCases18) : False := by
 obtain ⟨s,hs⟩ := allCasesHaveSpec mem
 exact CaseSpec.excludes K bound hs
end Target.Producer
theorem lower (C : PEqualNP.CircuitLowerBounds.Circuit)
 (hm : PEqualNP.MetaComplexity.Monotone2 C)
 (hrb : PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C)
 (hr : PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 9566867956 (6 * i.val + j.val)) C) :
 18 <= C.size :=
 Target.physicalProducerLower18 Target.Producer.noSmall C hm hrb hr
end PEqualNP.Outside.V_meta_124334__k18_aux
namespace PEqualNP.Outside.V_meta_124334__k18_aux.Witness
def witnessCircuit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or,[4,8]⟩,⟨.or,[3,11]⟩,⟨.or,[10,13]⟩,⟨.or,[9,13]⟩,⟨.or,[2,7]⟩,⟨.or,[0,9]⟩,⟨.and,[12,14]⟩,⟨.or,[6,12]⟩,⟨.or,[15,19]⟩,⟨.or,[12,14]⟩,⟨.or,[5,21]⟩,⟨.or,[1,20]⟩,⟨.and,[17,22]⟩,⟨.and,[16,23]⟩,⟨.and,[1,19]⟩,⟨.or,[24,26]⟩,⟨.or,[25,27]⟩,⟨.or,[18,28]⟩],29⟩
theorem witnessMono : PEqualNP.MetaComplexity.Monotone2 witnessCircuit := by
 intro g hg
 simp only [witnessCircuit,List.mem_cons,List.not_mem_nil,or_false] at hg
 rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
theorem fR : PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 witnessCircuit := by
 have h : ∀ j : Fin witnessCircuit.gates.length,
   ∀ i ∈ (PEqualNP.MetaComplexity.NestedCover.gateAt witnessCircuit j.val).inputs,
    i < 12 + j.val := by
  decide +kernel
 intro j hj
 exact h ⟨j,hj⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem upper : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
 PEqualNP.MetaComplexity.Monotone2 C ∧
 PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
 C.size <= 18 ∧
 PEqualNP.Represents.Represents
  (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 9566867956 (6 * i.val + j.val)) C := by
 refine ⟨witnessCircuit,witnessMono,fR,by decide,?_⟩
 decide +kernel
end PEqualNP.Outside.V_meta_124334__k18_aux.Witness
theorem PEqualNP.Outside.V_meta_124334__k18 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 18 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 9566867956 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 9566867956 (6 * i.val + j.val)) C →
  18 ≤ C.size) := by
  exact ⟨PEqualNP.Outside.V_meta_124334__k18_aux.Witness.upper, PEqualNP.Outside.V_meta_124334__k18_aux.lower⟩
